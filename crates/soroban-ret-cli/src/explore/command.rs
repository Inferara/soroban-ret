//! The `:` command line: what can be typed, and what it means.

use super::agent::Agent;
use super::app::Focus;
use super::theme;
use crate::docs;

#[derive(Debug, PartialEq, Eq)]
pub enum Command {
    Quit,
    Help,
    /// What the contract is and what its functions do.
    Overview,
    /// Where storage is read and written.
    Storage,
    /// Open another contract; `None` to choose from a list.
    Load(Option<String>),
    /// Go to where a name is defined; `None` for the current one.
    Definition(Option<String>),
    /// List where it is used.
    References(Option<String>),
    /// Back to where the last jump started.
    Back,
    /// Go to a line of the focused pane, counted from 1.
    Line(usize),
    Function(String),
    Hole,
    Wrap(bool),
    Colors(theme::Choice),
    Show(Focus),
    Hide(Focus),
    Only(Focus),
    ClearSearch,
    /// Search the Security Portal's findings.
    Portal(String),
    /// Ask for the Security Portal API key and save it, or forget it.
    PortalKey(bool),
    /// Turn Raven on for the chat and sign in, or turn it off.
    Raven(bool),
    /// Show which tools the chat has.
    Tools,
    /// Explain a host function; `None` for the one on the current line.
    Doc(Option<String>),
    /// Ask an agent about the current function; `None` for any installed one.
    Ask {
        agent: Option<Agent>,
        question: String,
    },
    /// Forget the conversation with the agent.
    New,
    /// Show or hide the chat.
    Chat(bool),
    /// Give the chat all the room.
    OnlyChat,
    /// Copy the last answer.
    Copy,
    /// Go on with it in the agent's own interface.
    Full,
    Write {
        /// `None` for the file saved last, or one named after the contract.
        path: Option<String>,
        overwrite: bool,
        quit: bool,
    },
}

/// Names as completed, and shorter ones that vim users will try.
const NAMES: [(&str, &[&str]); 31] = [
    ("about", &["overview", "info"]),
    ("ask", &[]),
    ("back", &[]),
    ("claude", &[]),
    ("codex", &[]),
    ("colors", &["colorscheme", "colo"]),
    ("copy", &[]),
    ("def", &["definition"]),
    ("doc", &["K"]),
    ("findings", &[]),
    ("fn", &["f"]),
    ("full", &[]),
    ("help", &["h"]),
    ("hide", &[]),
    ("hole", &[]),
    ("load", &["open", "e", "edit"]),
    ("mcp", &["tools"]),
    ("new", &[]),
    ("nohlsearch", &["noh"]),
    ("nowrap", &[]),
    ("only", &["on"]),
    ("portal", &[]),
    ("quit", &["q", "q!", "qa", "qa!"]),
    ("raven", &[]),
    ("refs", &["ref", "references"]),
    ("set", &["se"]),
    ("show", &[]),
    ("storage", &[]),
    ("wrap", &[]),
    ("wq", &["x"]),
    ("write", &["w"]),
];

const CHAT: &str = "chat";
const PANES: [(&str, Focus); 3] = [
    ("bytecode", Focus::Wat),
    ("functions", Focus::Functions),
    ("rust", Focus::Rust),
];

/// Like the panes, the chat can be named by its first letters.
fn is_chat(name: &str) -> bool {
    !name.is_empty() && CHAT.starts_with(name)
}

fn pane(name: &str) -> Result<Focus, String> {
    let found = PANES
        .iter()
        .find(|(n, _)| !name.is_empty() && n.starts_with(name));
    found
        .map(|(_, pane)| *pane)
        .ok_or_else(|| "Name a pane: functions, rust, bytecode or chat".into())
}

/// The command that `word` is the name of, or a shorter name.
fn full_name(word: &str) -> Option<&'static str> {
    NAMES
        .iter()
        .find(|(name, short)| *name == word || short.contains(&word))
        .map(|(name, _)| *name)
}

/// Whether what is typed goes on with something that is defined in the Rust.
pub fn takes_symbol(line: &str) -> bool {
    let word = line.split_once(' ').and_then(|(word, _)| full_name(word));
    matches!(word, Some("def" | "refs"))
}

/// `Ok(None)` for an empty line.
pub fn parse(line: &str) -> Result<Option<Command>, String> {
    let line = line.trim();
    let (word, argument) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
    let argument = argument.trim();
    if word.is_empty() {
        return Ok(None);
    }
    if let Ok(line) = word.parse() {
        return Ok(Some(Command::Line(line)));
    }
    let (word, overwrite) = match word {
        "w!" | "write!" => ("write", true),
        "wq!" | "x!" => ("wq", true),
        _ => (word, false),
    };
    let name = full_name(word).ok_or_else(|| format!("Not a command: {word}"))?;
    let command = match (name, argument) {
        ("quit", _) => Command::Quit,
        ("new", _) => Command::New,
        ("full", _) => Command::Full,
        ("copy", _) => Command::Copy,
        ("help", _) => Command::Help,
        ("about", _) => Command::Overview,
        ("storage", _) => Command::Storage,
        ("load", _) => Command::Load((!argument.is_empty()).then(|| argument.into())),
        ("hole", _) => Command::Hole,
        ("nohlsearch", _) => Command::ClearSearch,
        ("wrap", _) | ("set", "wrap") => Command::Wrap(true),
        ("nowrap", _) | ("set", "nowrap") => Command::Wrap(false),
        ("set", _) => return Err("Only wrap and nowrap can be set".into()),
        ("colors", _) => {
            let found = theme::CHOICES.iter().find(|(name, _)| *name == argument);
            let (_, choice) = found.ok_or("Name the colors: auto, dark, light or terminal")?;
            Command::Colors(*choice)
        }
        ("show", name) if is_chat(name) => Command::Chat(true),
        ("hide", name) if is_chat(name) => Command::Chat(false),
        ("only", name) if is_chat(name) => Command::OnlyChat,
        ("show", _) => Command::Show(pane(argument)?),
        ("hide", _) => Command::Hide(pane(argument)?),
        ("only", _) => Command::Only(pane(argument)?),
        // Whatever the words are, they are searched for.
        ("findings", _) => Command::Portal(argument.into()),
        ("portal", "key" | "on") => Command::PortalKey(true),
        ("portal", "off") => Command::PortalKey(false),
        ("portal", _) => Command::Portal(argument.into()),
        ("raven", "" | "on") => Command::Raven(true),
        ("raven", "off") => Command::Raven(false),
        ("raven", _) => {
            return Err("Type :raven to turn Raven on and sign in, or :raven off".into());
        }
        ("mcp", _) => Command::Tools,
        ("def", _) => Command::Definition((!argument.is_empty()).then(|| argument.into())),
        ("refs", _) => Command::References((!argument.is_empty()).then(|| argument.into())),
        ("back", _) => Command::Back,
        ("doc", _) => Command::Doc((!argument.is_empty()).then(|| argument.into())),
        ("ask" | "claude" | "codex", _) => Command::Ask {
            agent: match name {
                "claude" => Some(Agent::Claude),
                "codex" => Some(Agent::Codex),
                _ => None,
            },
            question: argument.into(),
        },
        ("fn", "") => return Err("Name a function, for example :fn transfer".into()),
        ("fn", _) => Command::Function(argument.into()),
        _ => Command::Write {
            path: (!argument.is_empty()).then(|| argument.into()),
            overwrite,
            quit: name == "wq",
        },
    };
    Ok(Some(command))
}

/// What the word being typed could become, given the contract's functions and
/// everything that is defined in its Rust.
pub fn candidates<'a>(
    line: &str,
    functions: impl Iterator<Item = &'a str>,
    symbols: impl Iterator<Item = &'a str>,
) -> Vec<String> {
    let Some((word, argument)) = line.split_once(' ') else {
        let names = NAMES.iter().map(|(name, _)| name.to_string());
        return names.filter(|n| n.starts_with(line)).collect();
    };
    let options: Vec<&str> = match full_name(word).unwrap_or_default() {
        "fn" => functions.collect(),
        "def" | "refs" => symbols.collect(),
        "doc" => docs::all().iter().map(|d| d.name.as_str()).collect(),
        "show" | "hide" | "only" => {
            let panes = PANES.iter().map(|(name, _)| *name);
            panes.chain([CHAT]).collect()
        }
        "colors" => theme::CHOICES.iter().map(|(name, _)| *name).collect(),
        "set" => vec!["nowrap", "wrap"],
        _ => Vec::new(),
    };
    let matching = options.into_iter().filter(|o| o.starts_with(argument));
    // Fields of different types can have the same name.
    let mut seen = std::collections::HashSet::new();
    let matching = matching.filter(|name| seen.insert(*name));
    matching.map(String::from).collect()
}

/// `line` with its last word completed as far as all candidates agree.
pub fn complete(line: &str, candidates: &[String]) -> Option<String> {
    let mut common = candidates.first()?.as_str();
    for c in candidates {
        let same = common
            .char_indices()
            .zip(c.chars())
            .find(|((_, a), b)| a != b)
            .map_or(common.len().min(c.len()), |((at, _), _)| at);
        common = &common[..same];
    }
    Some(match line.split_once(' ') {
        Some((word, _)) => format!("{word} {common}"),
        None => common.to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_are_read_with_their_short_names() {
        let ok = |line: &str| parse(line).unwrap().unwrap();
        assert_eq!(ok("q!"), Command::Quit);
        assert_eq!(ok(" 42 "), Command::Line(42));
        assert_eq!(ok("hide byte"), Command::Hide(Focus::Wat));
        assert_eq!(ok("set nowrap"), Command::Wrap(false));
        assert_eq!(ok("colors dark"), Command::Colors(theme::Choice::Dark));
        assert_eq!(ok("def"), Command::Definition(None));
        assert_eq!(ok("load"), Command::Load(None));
        assert_eq!(
            ok("e CABC testnet"),
            Command::Load(Some("CABC testnet".into()))
        );
        assert_eq!(ok("refs K"), Command::References(Some("K".into())));
        assert_eq!(ok("f transfer"), Command::Function("transfer".into()));
        let write = |path: Option<&str>, overwrite, quit| Command::Write {
            path: path.map(String::from),
            overwrite,
            quit,
        };
        assert_eq!(ok("w a b.rs"), write(Some("a b.rs"), false, false));
        assert_eq!(ok("w! a b.rs"), write(Some("a b.rs"), true, false));
        assert_eq!(ok("wq"), write(None, false, true));
        assert_eq!(ok("wq!"), write(None, true, true));
        assert_eq!(parse("  "), Ok(None));
        for bad in ["nope", "fn", "hide", "hide x", "set number"] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn completion_goes_as_far_as_the_candidates_agree() {
        let functions = ["transfer", "transfer_from", "burn"];
        let run = |line: &str| {
            let found = candidates(
                line,
                functions.into_iter(),
                ["Config", "admin", "admin"].into_iter(),
            );
            complete(line, &found)
        };
        assert_eq!(run("fn t").unwrap(), "fn transfer");
        assert_eq!(run("fn b").unwrap(), "fn burn");
        assert_eq!(run("no").unwrap(), "no");
        assert_eq!(run("wri").unwrap(), "write");
        assert_eq!(run("hide f").unwrap(), "hide functions");
        assert_eq!(run("fn x"), None);
        assert_eq!(run("def a").unwrap(), "def admin");
    }

    #[test]
    fn the_chat_is_named_by_its_first_letters_like_a_pane() {
        let ok = |line: &str| parse(line).unwrap().unwrap();
        assert_eq!(ok("hide ch"), Command::Chat(false));
        assert_eq!(ok("show c"), Command::Chat(true));
        assert_eq!(ok("only chat"), Command::OnlyChat);
        assert!(parse("hide").is_err());
    }

    #[test]
    fn short_names_are_completed_like_the_full_ones() {
        let options = |line| candidates(line, ["swap"].into_iter(), ["KEY"].into_iter());
        for line in ["def K", "definition K", "ref K", "references K"] {
            assert!(takes_symbol(line));
            assert_eq!(options(line), ["KEY"], "{line}");
        }
        assert_eq!(options("f s"), ["swap"]);
        assert_eq!(options("colo da"), ["dark"]);
        assert!(options("K require_auth").contains(&"require_auth".to_string()));
        assert!(!takes_symbol("load K") && options("nothing K").is_empty());
    }
}
