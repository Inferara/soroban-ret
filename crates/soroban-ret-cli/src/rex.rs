//! Opening the explorer from the Rex terminal: `rex-setup` adds an action to
//! the user's Rex configuration, and `contracts` lists what it offers.

use crate::explore::recent_contracts;
use serde::{Deserialize, Serialize};
use std::ffi::OsString;
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};

const ACTION: &str = include_str!("../assets/rex.lua");
const LOAD: &str = "require(\"soroban-ret\")";

/// Something `soroban-ret tui` can open.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Source {
    pub input: String,
    pub network: Option<String>,
}

#[derive(Serialize)]
struct Item {
    #[serde(flatten)]
    source: Source,
    title: String,
    subtitle: String,
}

/// Print the contracts opened lately and those built around `folder`, as JSON.
pub fn list(folder: Option<&Path>) -> Result<(), String> {
    println!("{}", serde_json::json!(items(folder, recent_contracts())));
    Ok(())
}

const HOW_TO_NAME: &str = "Name a contract to open: a .wasm file, the address of a deployed \
                           contract (C...), or a link to it on stellar.expert.";

/// Ask which contract to open, when none was named: one built in this
/// project, one opened before, or another that the user types.
pub fn pick() -> Result<Source, String> {
    let stdin = std::io::stdin();
    if !stdin.is_terminal() {
        return Err(HOW_TO_NAME.into());
    }
    let folder = std::env::current_dir().ok();
    let items = items(folder.as_deref(), recent_contracts());
    println!("{}", choices(&items));
    print!("> ");
    let _ = std::io::stdout().flush();
    let mut answer = String::new();
    stdin.read_line(&mut answer).map_err(|e| e.to_string())?;
    chosen(items, &answer).ok_or_else(|| HOW_TO_NAME.into())
}

/// The contracts to choose from inside the explorer, each with the line that
/// shows it.
pub fn offered() -> Vec<(Source, String)> {
    let folder = std::env::current_dir().ok();
    let items = items(folder.as_deref(), recent_contracts());
    let width = items.iter().map(|i| i.title.chars().count()).max();
    let width = width.unwrap_or(0).min(56);
    let shown = |item: Item| {
        let line = format!("{:<width$}  {}", item.title, item.subtitle);
        (item.source, line)
    };
    items.into_iter().map(shown).collect()
}

/// How many contracts are offered at most.
const MAX_CHOICES: usize = 15;

fn choices(items: &[Item]) -> String {
    if items.is_empty() {
        return format!(
            "{HOW_TO_NAME}\nNo contract is built in this folder yet (`stellar contract build` \
             makes one), and none was opened before."
        );
    }
    let mut text = String::from("Which contract?\n\n");
    let width = items.iter().take(MAX_CHOICES).map(|i| i.title.len()).max();
    for (n, item) in items.iter().take(MAX_CHOICES).enumerate() {
        let (title, width) = (&item.title, width.unwrap_or(0));
        text += &format!("  {:>2}  {title:<width$}  {}\n", n + 1, item.subtitle);
    }
    text + "\nType a number and press Enter. Or type a .wasm file, the address of a deployed \
            contract (C...),\nor a link to it on stellar.expert."
}

/// What an answer to the list picks; `None` for an empty one.
fn chosen(items: Vec<Item>, answer: &str) -> Option<Source> {
    let answer = answer.trim();
    let listed = |n: usize| items.into_iter().take(MAX_CHOICES).nth(n.checked_sub(1)?);
    match answer.parse() {
        Ok(n) => listed(n).map(|item| item.source),
        Err(_) => (!answer.is_empty()).then(|| Source {
            input: answer.into(),
            network: None,
        }),
    }
}

fn items(folder: Option<&Path>, recent: Vec<Source>) -> Vec<Item> {
    let mut items: Vec<Item> = Vec::new();
    let built = folder.map(built_contracts).unwrap_or_default();
    for (files, sources) in [(true, built), (false, recent)] {
        for source in sources {
            if items.iter().any(|item| item.source == source) {
                continue;
            }
            let path = Path::new(&source.input);
            let (title, place) = match &source.network {
                Some(network) => (source.input.clone(), network.clone()),
                None if path.is_file() => (
                    path.file_name()
                        .unwrap_or_default()
                        .to_string_lossy()
                        .into(),
                    path.parent().unwrap_or(path).display().to_string(),
                ),
                None => continue,
            };
            let subtitle = if files {
                place
            } else {
                format!("{place} (opened before)")
            };
            items.push(Item {
                source,
                title,
                subtitle,
            });
        }
    }
    items
}

/// The `.wasm` files in a folder, and those Cargo built there or in a folder
/// above it in the same repository. The latest come first.
fn built_contracts(folder: &Path) -> Vec<Source> {
    let above = folder.ancestors().position(|f| f.join(".git").exists());
    let mut files = Vec::new();
    for (i, folder) in folder.ancestors().take(above.unwrap_or(0) + 1).enumerate() {
        if i == 0 {
            wasm_files(folder, &mut files);
        }
        for target in ["wasm32v1-none", "wasm32-unknown-unknown"] {
            wasm_files(
                &folder.join("target").join(target).join("release"),
                &mut files,
            );
        }
    }
    files.sort_by(|a, b| b.cmp(a));
    files
        .into_iter()
        .filter_map(|(_, path)| {
            Some(Source {
                input: path.to_str()?.into(),
                network: None,
            })
        })
        .collect()
}

fn wasm_files(folder: &Path, files: &mut Vec<(std::time::SystemTime, PathBuf)>) {
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.extension().is_some_and(|e| e == "wasm")
            && let Ok(modified) = path.metadata().and_then(|m| m.modified())
        {
            files.push((modified, path));
        }
    }
}

/// Add the action to the user's Rex configuration.
pub fn set_up() -> Result<(), String> {
    let config = config_file(
        |name| std::env::var_os(name).filter(|value| !value.is_empty()),
        dirs::home_dir(),
        dirs::config_dir(),
    )
    .ok_or("this system has no configuration folder")?;
    let program = std::env::current_exe().map_err(|e| e.to_string())?;
    let program = (program.to_str())
        .ok_or_else(|| format!("{} cannot be written in Lua", program.display()))?;
    let (action, added) = install(&config, program)
        .map_err(|e| format!("Could not write beside {}: {e}", config.display()))?;
    println!("Wrote {}", action.display());
    if added {
        println!("Added {LOAD} to {}", config.display());
    }
    println!(
        "\nTo load it, run: rex config check && rex config reload\n\
         Then choose \"Explore Soroban Contract\" in the command palette."
    );
    Ok(())
}

/// Where Rex reads its configuration.
fn config_file(
    variable: impl Fn(&str) -> Option<OsString>,
    home: Option<PathBuf>,
    config: Option<PathBuf>,
) -> Option<PathBuf> {
    if let Some(file) = variable("REX_CONFIG") {
        return Some(file.into());
    }
    let folder = if cfg!(windows) {
        config?
    } else {
        // On macOS too, where `config` is another folder.
        match variable("XDG_CONFIG_HOME") {
            Some(folder) => folder.into(),
            None => home?.join(".config"),
        }
    };
    Some(folder.join("rex").join("init.lua"))
}

/// Write the action beside the configuration, and load it from there unless
/// that is done already.
fn install(config: &Path, program: &str) -> std::io::Result<(PathBuf, bool)> {
    let folder = config.parent().unwrap_or(Path::new("."));
    std::fs::create_dir_all(folder)?;
    let text = match std::fs::read_to_string(config) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
        text => text?,
    };
    let action = folder.join("soroban-ret.lua");
    let program = program.replace('\\', "\\\\").replace('"', "\\\"");
    std::fs::write(&action, ACTION.replace("@PROGRAM@", &program))?;
    if text.lines().any(|line| line.trim() == LOAD) {
        return Ok((action, false));
    }
    let gap = if text.is_empty() || text.ends_with('\n') {
        ""
    } else {
        "\n"
    };
    (std::fs::OpenOptions::new().create(true).append(true))
        .open(config)?
        .write_all(format!("{gap}{LOAD}\n").as_bytes())?;
    Ok((action, true))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_contract_is_picked_by_number_or_typed() {
        let address = "CAFJZQWSED6YAWZU3GWRTOCNPPCGBN32L7QV43XX5LZLFTK6JLN34DLN";
        let recent = || {
            vec![Source {
                input: address.into(),
                network: Some("testnet".into()),
            }]
        };
        let text = choices(&items(None, recent()));
        assert!(
            text.contains(&format!("   1  {address}  testnet (opened before)")),
            "{text}"
        );
        assert!(choices(&[]).contains("stellar contract build"));
        let pick = |answer: &str| chosen(items(None, recent()), answer);
        assert_eq!(pick("1\n"), recent().pop());
        assert_eq!(pick("2\n"), None);
        assert_eq!(pick("0\n"), None);
        assert_eq!(pick("\n"), None);
        assert_eq!(pick(" a.wasm \n").unwrap().input, "a.wasm");
    }

    #[test]
    fn the_action_is_added_once_and_the_rest_is_left_alone() {
        let folder = tempfile::tempdir().unwrap();
        let config = folder.path().join("rex").join("init.lua");
        let (_, added) = install(&config, "a").unwrap();
        assert!(added);
        std::fs::write(&config, "-- mine").unwrap();
        assert!(install(&config, "a").unwrap().1);
        let (action, added) = install(&config, r#"C:\so "ret".exe"#).unwrap();
        assert!(!added);
        let text = std::fs::read_to_string(&config).unwrap();
        assert_eq!(text, format!("-- mine\n{LOAD}\n"));
        let action = std::fs::read_to_string(action).unwrap();
        assert!(action.contains(r#"local program = "C:\\so \"ret\".exe""#));
    }

    #[cfg(unix)]
    #[test]
    fn rex_reads_its_configuration_from_the_same_place() {
        let find = |set: &[(&'static str, &'static str)]| {
            let set = set.to_vec();
            let variable = move |name: &str| {
                let found = set.iter().find(|(n, _)| *n == name);
                found.map(|(_, value)| OsString::from(value))
            };
            config_file(variable, Some("/me".into()), Some("/other".into())).unwrap()
        };
        assert_eq!(find(&[]), Path::new("/me/.config/rex/init.lua"));
        let xdg = ("XDG_CONFIG_HOME", "/xdg");
        assert_eq!(find(&[xdg]), Path::new("/xdg/rex/init.lua"));
        let own = &[("XDG_CONFIG_HOME", "/xdg"), ("REX_CONFIG", "/r.lua")];
        assert_eq!(find(own), Path::new("/r.lua"));
    }

    #[test]
    fn built_contracts_are_found_from_inside_the_repository() {
        let folder = tempfile::tempdir().unwrap();
        let inside = folder.path().join("contracts").join("token");
        let release = folder.path().join("target/wasm32v1-none/release");
        std::fs::create_dir_all(&inside).unwrap();
        std::fs::create_dir_all(&release).unwrap();
        std::fs::write(release.join("token.wasm"), "").unwrap();
        std::fs::write(release.join("token.d"), "").unwrap();
        // Outside a repository, nothing above the folder is looked at.
        assert!(built_contracts(&inside).is_empty());
        std::fs::create_dir(folder.path().join(".git")).unwrap();
        let found = built_contracts(&inside);
        assert_eq!(found.len(), 1);
        assert_eq!(Path::new(&found[0].input), release.join("token.wasm"));
    }
}
