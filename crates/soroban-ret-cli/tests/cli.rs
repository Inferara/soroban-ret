use assert_cmd::Command;
use predicates::prelude::*;
use std::path::PathBuf;

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures")
        .join(name)
}

fn bin() -> Command {
    Command::cargo_bin("soroban-ret").expect("binary should be built")
}

#[test]
fn decompiles_to_stdout() {
    bin()
        .arg(fixture("test_add_u64.wasm"))
        .assert()
        .success()
        .stdout(predicate::str::contains("pub fn add"))
        .stdout(predicate::str::contains("#[contract]"));
}

#[test]
fn writes_to_output_file() {
    let tmp = tempfile::NamedTempFile::new().expect("tempfile");
    let path = tmp.path().to_owned();
    bin()
        .arg(fixture("test_add_u64.wasm"))
        .arg("-o")
        .arg(&path)
        .assert()
        .success()
        .stderr(predicate::str::contains("Decompiled to"));
    let written = std::fs::read_to_string(&path).expect("read output");
    assert!(
        written.contains("#[contract]"),
        "missing contract in output"
    );
}

#[test]
fn info_subcommand_prints_metadata_to_stderr() {
    bin()
        .arg("--info")
        .arg(fixture("test_udt.wasm"))
        .assert()
        .success()
        .stderr(predicate::str::contains("Contract Info:"))
        .stderr(predicate::str::contains("Functions:"))
        .stderr(predicate::str::contains("Types:"));
}

#[test]
fn spec_only_omits_function_bodies() {
    bin()
        .arg("--spec-only")
        .arg(fixture("test_add_u64.wasm"))
        .assert()
        .success()
        .stdout(predicate::str::contains("pub fn add"))
        .stdout(predicate::str::contains("a + b").not());
}

#[test]
fn generic_mode_succeeds_on_soroban_contract() {
    bin()
        .arg("--generic")
        .arg(fixture("test_empty.wasm"))
        .assert()
        .success();
}

#[test]
fn verbose_flag_initializes_debug_logger() {
    bin()
        .arg("-v")
        .arg(fixture("test_empty.wasm"))
        .assert()
        .success();
}

#[test]
fn missing_input_file_exits_nonzero() {
    bin()
        .arg("/nonexistent/path/to/contract.wasm")
        .assert()
        .failure()
        .code(1)
        .stderr(predicate::str::contains("Error reading"));
}

#[test]
fn invalid_wasm_exits_nonzero() {
    let tmp = tempfile::NamedTempFile::new().expect("tempfile");
    std::fs::write(tmp.path(), b"not a real wasm").expect("write garbage");
    bin()
        .arg(tmp.path())
        .assert()
        .failure()
        .code(1)
        .stderr(predicate::str::contains("Decompilation error"));
}

#[test]
fn invalid_wasm_with_info_exits_nonzero() {
    let tmp = tempfile::NamedTempFile::new().expect("tempfile");
    std::fs::write(tmp.path(), b"not a real wasm").expect("write garbage");
    bin()
        .arg("--info")
        .arg(tmp.path())
        .assert()
        .failure()
        .code(1)
        .stderr(predicate::str::contains("Error:"));
}

#[test]
fn output_to_unwritable_path_exits_nonzero() {
    // Writing to a directory path fails.
    let dir = tempfile::tempdir().expect("tempdir");
    bin()
        .arg(fixture("test_add_u64.wasm"))
        .arg("-o")
        .arg(dir.path())
        .assert()
        .failure()
        .code(1)
        .stderr(predicate::str::contains("Error writing"));
}

#[test]
fn info_includes_constructor_marker_for_contract_with_ctor() {
    bin()
        .arg("--info")
        .arg(fixture("test_constructor.wasm"))
        .assert()
        .success()
        .stderr(predicate::str::contains("Constructor:"));
}

#[test]
fn info_conflicts_with_generic_flag() {
    // --info short-circuits before mode selection; --generic with --info has
    // no effect, so clap is configured to surface the conflict explicitly.
    bin()
        .arg("--info")
        .arg("--generic")
        .arg(fixture("test_add_u64.wasm"))
        .assert()
        .failure()
        .stderr(predicate::str::contains("cannot be used with"));
}

#[test]
fn info_conflicts_with_spec_only_flag() {
    bin()
        .arg("--info")
        .arg("--spec-only")
        .arg(fixture("test_add_u64.wasm"))
        .assert()
        .failure()
        .stderr(predicate::str::contains("cannot be used with"));
}

#[test]
fn pre_optimize_flag_either_succeeds_or_reports_missing_tool() {
    // wasm-opt is optional. When present, the flag should succeed; when
    // absent, the CLI must fail cleanly with a discoverable message (the
    // exact text depends on whether the binary is installed locally).
    let wasm_opt_present = std::process::Command::new("wasm-opt")
        .arg("--version")
        .output()
        .is_ok();
    let assertion = bin()
        .arg("--pre-optimize")
        .arg(fixture("test_add_u64.wasm"))
        .assert();
    if wasm_opt_present {
        assertion
            .success()
            .stdout(predicate::str::contains("pub fn add"));
    } else {
        assertion
            .failure()
            .stderr(predicate::str::contains("wasm-opt"));
    }
}

#[test]
fn report_emits_valid_json_with_recovery_signals() {
    let out = bin()
        .arg(fixture("test_add_u64.wasm"))
        .arg("--report")
        .assert()
        .success()
        .get_output()
        .stdout
        .clone();
    let text = String::from_utf8(out).expect("report should be utf-8");

    // Structural checks without pulling a JSON parser into dev-deps: the payload
    // a UI consumes must carry the version, the counts, and the caveat.
    for needle in [
        "\"soroban_ret_version\"",
        "\"summary\"",
        "\"functions_total\"",
        "\"functions_fully_recovered\"",
        "\"functions_logic_lost\"",
        "\"holes\"",
        "\"unknown_value\"",
        "\"notice\"",
    ] {
        assert!(text.contains(needle), "report missing {needle}:\n{text}");
    }
    // A fully-recovered fixture must report no holes and no lost functions.
    assert!(text.contains("\"functions_logic_lost\": 0"), "{text}");
    assert!(text.contains("\"total\": 0"), "{text}");
    // Deliberately NOT a percentage — see `soroban_ret::recovery`.
    assert!(
        !text.contains("recovered_pct") && !text.contains("restoration_pct"),
        "report must expose counts, not a headline percentage:\n{text}"
    );
}

#[test]
fn report_conflicts_with_info() {
    bin()
        .arg(fixture("test_add_u64.wasm"))
        .arg("--report")
        .arg("--info")
        .assert()
        .failure();
}

/// `--spec-only` skips body lifting, so every function would be graded on its
/// return type alone: `test_add_u64` is fully recovered, yet a report built in
/// that mode claimed "1 of 3 fully recovered, 2 logic lost". Rejecting the
/// combination is the only honest answer.
#[test]
fn report_conflicts_with_spec_only() {
    bin()
        .arg(fixture("test_add_u64.wasm"))
        .arg("--report")
        .arg("--spec-only")
        .assert()
        .failure();
}

#[test]
fn without_a_contract_the_commands_say_what_to_name() {
    bin()
        .assert()
        .code(2)
        .stdout(predicate::str::contains("Usage:"));
    // Nobody is there to pick one from a list.
    bin()
        .arg("tui")
        .assert()
        .failure()
        .stderr(predicate::str::contains("link to it on stellar.expert"));
}

#[test]
fn tui_refuses_to_run_without_a_terminal() {
    bin()
        .arg("tui")
        .arg(fixture("test_add_u64.wasm"))
        .assert()
        .failure()
        .stderr(predicate::str::contains("interactive terminal"));
}

#[test]
fn mcp_answers_a_client_over_stdio() {
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, Stdio};

    let mut server = Command::new(env!("CARGO_BIN_EXE_soroban-ret"))
        .arg("mcp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("server should start");
    let mut input = server.stdin.take().unwrap();
    let mut output = BufReader::new(server.stdout.take().unwrap()).lines();
    let mut ask = |message: serde_json::Value| -> serde_json::Value {
        writeln!(input, "{message}").unwrap();
        if message.get("id").is_none() {
            return serde_json::Value::Null;
        }
        serde_json::from_str(&output.next().unwrap().unwrap()).unwrap()
    };

    let hello = ask(serde_json::json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "test", "version": "0" },
        },
    }));
    assert_eq!(hello["result"]["serverInfo"]["name"], "soroban-ret");
    ask(serde_json::json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    let tools = ask(serde_json::json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list" }));
    let mut names: Vec<_> = (tools["result"]["tools"].as_array().unwrap().iter())
        .map(|t| t["name"].as_str().unwrap())
        .collect();
    names.sort();
    assert_eq!(
        names,
        [
            "contract_overview",
            "explain_host_function",
            "list_holes",
            "read_bytecode",
            "read_rust"
        ]
    );

    let mut call = |id: u32, contract: PathBuf| {
        ask(serde_json::json!({
            "jsonrpc": "2.0", "id": id, "method": "tools/call",
            "params": { "name": "contract_overview", "arguments": { "contract": contract } },
        }))
    };
    let overview = call(3, fixture("test_auth.wasm"));
    let text = overview["result"]["content"][0]["text"].as_str().unwrap();
    assert!(text.contains("fn1: recovered"), "{text}");
    // A mistake is an answer the agent can read, and the server lives on.
    let missing = call(4, fixture("no_such_file.wasm"));
    assert_eq!(missing["result"]["isError"], true, "{missing}");

    // Closing its input ends the server.
    drop(input);
    assert!(server.wait().unwrap().success());
}

#[cfg(unix)]
#[test]
fn rex_setup_writes_where_rex_reads() {
    let folder = tempfile::tempdir().expect("tempdir");
    bin()
        .arg("rex-setup")
        .env_remove("REX_CONFIG")
        .env("XDG_CONFIG_HOME", folder.path())
        .assert()
        .success()
        .stdout(predicate::str::contains("rex config reload"));
    let read = |name| std::fs::read_to_string(folder.path().join("rex").join(name)).unwrap();
    assert_eq!(read("init.lua"), "require(\"soroban-ret\")\n");
    assert!(read("soroban-ret.lua").contains("explore_contract"));
}
