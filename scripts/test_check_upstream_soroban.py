"""Offline tests for scripts/check-upstream-soroban.py.

Run: python3 -m unittest discover -s scripts -p 'test_check_upstream_soroban.py'
"""

import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "check-upstream-soroban.py")

spec = importlib.util.spec_from_file_location("check_upstream_soroban", SCRIPT)
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)

CRATES = ["soroban-spec", "soroban-meta", "soroban-sdk", "soroban-env-host"]


def write_lock(path, versions):
    with open(path, "w", encoding="utf-8") as f:
        f.write("version = 4\n\n")
        for name, version in versions.items():
            f.write(f'[[package]]\nname = "{name}"\nversion = "{version}"\n\n')


def write_index(dir_path, crate, versions, yanked=()):
    with open(os.path.join(dir_path, crate), "w", encoding="utf-8") as f:
        for v in versions:
            f.write(json.dumps({"name": crate, "vers": v, "yanked": v in yanked}) + "\n")


class SortKey(unittest.TestCase):
    def ordered(self, versions):
        return sorted(versions, key=check.sort_key)

    def test_numeric_prerelease_identifiers_compare_as_numbers(self):
        self.assertEqual(
            self.ordered(["31.0.0-rc.10", "31.0.0-rc.2", "31.0.0-rc.1"]),
            ["31.0.0-rc.1", "31.0.0-rc.2", "31.0.0-rc.10"],
        )

    def test_release_sorts_after_its_prereleases(self):
        self.assertEqual(
            self.ordered(["30.0.0", "30.0.0-rc.1", "29.0.1"]),
            ["29.0.1", "30.0.0-rc.1", "30.0.0"],
        )

    def test_numeric_identifier_sorts_before_alphanumeric(self):
        self.assertEqual(
            self.ordered(["1.0.0-beta", "1.0.0-1", "1.0.0-alpha"]),
            ["1.0.0-1", "1.0.0-alpha", "1.0.0-beta"],
        )

    def test_components_compare_numerically(self):
        self.assertEqual(self.ordered(["10.0.0", "9.0.0", "9.10.0"]), ["9.0.0", "9.10.0", "10.0.0"])


class LockedVersions(unittest.TestCase):
    def test_highest_of_several_locked_versions(self):
        with tempfile.TemporaryDirectory() as d:
            lock = os.path.join(d, "Cargo.lock")
            with open(lock, "w", encoding="utf-8") as f:
                f.write('[[package]]\nname = "soroban-sdk"\nversion = "26.0.1"\n\n')
                f.write('[[package]]\nname = "soroban-sdk"\nversion = "30.0.0"\n\n')
                f.write('[[package]]\nname = "other"\nversion = "99.0.0"\n\n')
            self.assertEqual(check.locked_versions(lock, CRATES), {"soroban-sdk": "30.0.0"})


class ExitStatus(unittest.TestCase):
    """Runs the script end to end against a lock and an on-disk index."""

    def run_check(self, locked, published, yanked=()):
        with tempfile.TemporaryDirectory() as d:
            lock = os.path.join(d, "Cargo.lock")
            write_lock(lock, {c: locked for c in CRATES})
            index = os.path.join(d, "index")
            os.mkdir(index)
            for c in CRATES:
                write_index(index, c, published, yanked)
            out = subprocess.run(
                [sys.executable, SCRIPT, "--lock", lock, "--index-dir", index],
                capture_output=True,
                text=True,
            )
            return out.returncode, out.stdout

    def test_up_to_date_is_0(self):
        status, body = self.run_check("30.0.0", ["29.0.1", "30.0.0-rc.1", "30.0.0"])
        self.assertEqual(status, 0, body)
        self.assertIn("up to date", body)

    def test_newer_stable_is_10(self):
        status, body = self.run_check("26.0.1", ["26.0.1", "29.0.1", "30.0.0"])
        self.assertEqual(status, 10, body)
        self.assertIn("| `30.0.0` |", body)
        self.assertIn("newer stable release", body)

    def test_newer_prerelease_is_10(self):
        status, body = self.run_check("30.0.0", ["30.0.0", "31.0.0-rc.2", "31.0.0-rc.10"])
        self.assertEqual(status, 10, body)
        self.assertIn("`31.0.0-rc.10`", body)
        self.assertIn("newer pre-release", body)

    def test_prerelease_older_than_latest_stable_is_not_reported(self):
        status, body = self.run_check("30.0.0", ["30.0.0-rc.1", "30.0.0"])
        self.assertEqual(status, 0, body)
        self.assertNotIn("rc.1", body)

    def test_yanked_release_is_ignored(self):
        status, body = self.run_check("30.0.0", ["30.0.0", "31.0.0"], yanked=("31.0.0",))
        self.assertEqual(status, 0, body)
        self.assertNotIn("31.0.0", body)

    def test_crate_missing_from_lock_is_an_error(self):
        with tempfile.TemporaryDirectory() as d:
            lock = os.path.join(d, "Cargo.lock")
            write_lock(lock, {"soroban-sdk": "30.0.0"})
            out = subprocess.run(
                [sys.executable, SCRIPT, "--lock", lock, "--index-dir", d],
                capture_output=True,
                text=True,
            )
            self.assertEqual(out.returncode, 2)

    def test_body_links_the_tracker(self):
        _, body = self.run_check("26.0.1", ["30.0.0"])
        self.assertIn("#75", body)


if __name__ == "__main__":
    unittest.main()
