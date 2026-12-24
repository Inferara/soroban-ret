//! Hands the function being read to the user's Claude Code or Codex, with this
//! binary's MCP server connected so that the agent can read the contract too.

use crate::config::{PORTAL_KEY_VARIABLE, portal_key};
use std::io::ErrorKind;
use std::process::Command;

/// The name that the portal tells its users to add it under, so that a user who
/// has does not get it twice.
const PORTAL_NAME: &str = "stellar-security-portal";
const PORTAL_MCP: &str = "https://stellarsecurityportal.com/api/mcp";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Agent {
    Claude,
    Codex,
}

impl Agent {
    pub const ALL: [Agent; 2] = [Agent::Claude, Agent::Codex];

    pub fn name(self) -> &'static str {
        match self {
            Agent::Claude => "Claude Code",
            Agent::Codex => "Codex",
        }
    }

    fn program(self) -> &'static str {
        match self {
            Agent::Claude => "claude",
            Agent::Codex => "codex",
        }
    }

    /// Arguments that connect the servers for this conversation only: nothing
    /// is written to the user's settings. The key goes by the name of its
    /// variable, since other users can see a program's arguments.
    fn arguments(self, server: &str, portal: bool, prompt: &str) -> Vec<String> {
        match self {
            Agent::Claude => {
                let mut servers = serde_json::json!({
                    "soroban-ret": { "command": server, "args": ["mcp"] },
                });
                if portal {
                    servers[PORTAL_NAME] = serde_json::json!({
                        "type": "http",
                        "url": PORTAL_MCP,
                        "headers": {
                            "Authorization": format!("Bearer ${{{PORTAL_KEY_VARIABLE}}}"),
                        },
                    });
                }
                let config = serde_json::json!({ "mcpServers": servers });
                vec![
                    prompt.to_string(),
                    // These only read, so asking about each call adds nothing.
                    "--allowedTools=mcp__soroban-ret".into(),
                    format!("--mcp-config={config}"),
                ]
            }
            Agent::Codex => {
                // JSON strings are valid TOML ones.
                let server = serde_json::json!(server);
                let mut settings = vec![
                    format!("mcp_servers.soroban-ret.command={server}"),
                    "mcp_servers.soroban-ret.args=[\"mcp\"]".into(),
                ];
                if portal {
                    settings.push(format!("mcp_servers.{PORTAL_NAME}.url=\"{PORTAL_MCP}\""));
                    settings.push(format!(
                        "mcp_servers.{PORTAL_NAME}.bearer_token_env_var=\"{PORTAL_KEY_VARIABLE}\""
                    ));
                }
                let mut arguments: Vec<String> = settings
                    .into_iter()
                    .flat_map(|setting| ["-c".into(), setting])
                    .collect();
                arguments.push(prompt.to_string());
                arguments
            }
        }
    }

    /// Run the agent in this terminal until the user leaves it. `Ok(false)`
    /// when it is not installed.
    fn run(self, prompt: &str) -> Result<bool, String> {
        let server = std::env::current_exe().map_err(|e| e.to_string())?;
        let key = portal_key();
        let arguments = self.arguments(&server.to_string_lossy(), key.is_some(), prompt);
        // npm installs a .cmd script on Windows, which needs its full name.
        let names = [
            self.program().to_string(),
            format!("{}.cmd", self.program()),
        ];
        for name in &names[..if cfg!(windows) { 2 } else { 1 }] {
            let mut command = Command::new(name);
            command.args(&arguments);
            if let Some(key) = &key {
                command.env(PORTAL_KEY_VARIABLE, key);
            }
            match command.status() {
                Ok(_) => return Ok(true),
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Err(e) => return Err(format!("Could not start {}: {e}", self.name())),
            }
        }
        Ok(false)
    }
}

/// Run the agent asked for, or the first one installed. Returns which ran.
pub fn run(wanted: Option<Agent>, prompt: &str) -> Result<Agent, String> {
    // Ctrl+C in the agent reaches every program in this terminal. With a
    // handler in place it does not end the explorer; the agent gets its own.
    #[cfg(unix)]
    let handler = signal_hook::flag::register(signal_hook::consts::SIGINT, Default::default());
    let mut result = Err(match wanted {
        Some(agent) => format!("{} is not installed", agent.name()),
        None => "Neither Claude Code nor Codex is installed".into(),
    });
    for agent in Agent::ALL {
        if wanted.is_some_and(|w| w != agent) {
            continue;
        }
        match agent.run(prompt) {
            Ok(true) => result = Ok(agent),
            Ok(false) => continue,
            Err(error) => result = Err(error),
        }
        break;
    }
    #[cfg(unix)]
    if let Ok(id) = handler {
        signal_hook::low_level::unregister(id);
    }
    result
}

/// What the agent is told. `contract` says how its tools reach the contract.
pub fn prompt(contract: &str, place: &str, question: &str) -> String {
    let question = match question.trim() {
        "" => {
            "Explain what this function does, who can call it, and what could go wrong. \
               Say which parts you checked in the bytecode, and which rest on code that was \
               not recovered."
        }
        question => question,
    };
    format!(
        "I am reading a Stellar Soroban contract in soroban-ret's terminal explorer. \
         Read it with the soroban-ret tools: {contract}. I am at {place}.\n\n{question}"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_portal_key_is_never_an_argument() {
        for agent in Agent::ALL {
            let with = agent.arguments("/bin/soroban ret", true, "Why?").join("\n");
            assert!(with.contains(PORTAL_MCP) && with.contains(PORTAL_KEY_VARIABLE));
            let without = agent
                .arguments("/bin/soroban ret", false, "Why?")
                .join("\n");
            assert!(!without.contains(PORTAL_MCP));
            assert!(without.contains("\"/bin/soroban ret\"") && without.contains("Why?"));
        }
    }
}
