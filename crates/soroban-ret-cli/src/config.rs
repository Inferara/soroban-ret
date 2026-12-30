//! The user's Security Portal API key: from the environment, or from a file
//! that `soroban-ret portal-key` writes.

use std::io::IsTerminal;
use std::path::{Path, PathBuf};

pub const PORTAL_KEY_VARIABLE: &str = "SOROBAN_RET_PORTAL_KEY";

fn key_file() -> Option<PathBuf> {
    Some(dirs::config_dir()?.join("soroban-ret").join("portal-key"))
}

pub fn portal_key() -> Option<String> {
    let usable = |key: String| Some(key.trim().to_string()).filter(|key| !key.is_empty());
    // A variable that is set to nothing does not hide the saved key.
    (std::env::var(PORTAL_KEY_VARIABLE).ok().and_then(usable))
        .or_else(|| usable(std::fs::read_to_string(key_file()?).ok()?))
}

/// Forget the saved key. `Ok(false)` when there was none.
pub fn remove_portal_key() -> Result<bool, String> {
    let path = key_file().ok_or("this system has no configuration folder")?;
    if !path.exists() {
        return Ok(false);
    }
    std::fs::remove_file(&path)
        .map(|()| true)
        .map_err(|e| format!("Could not remove {}: {e}", path.display()))
}

fn raven_file() -> Option<PathBuf> {
    Some(dirs::config_dir()?.join("soroban-ret").join("raven"))
}

/// Whether the user turned Raven on for the chat.
pub fn raven_on() -> bool {
    raven_file().is_some_and(|file| file.exists())
}

pub fn set_raven(on: bool) -> Result<(), String> {
    let path = raven_file().ok_or("this system has no configuration folder")?;
    let done = if on {
        write_private(&path, "on\n")
    } else if path.exists() {
        std::fs::remove_file(&path)
    } else {
        Ok(())
    };
    done.map_err(|e| format!("Could not save {}: {e}", path.display()))
}

/// Whether the key comes from the environment, which a saved one never
/// overrides.
pub fn portal_key_is_set() -> bool {
    std::env::var(PORTAL_KEY_VARIABLE).is_ok_and(|key| !key.trim().is_empty())
}

/// Ask for the key and keep it where only this user can read it.
pub fn save_portal_key() -> Result<(), String> {
    let key = if std::io::stdin().is_terminal() {
        eprintln!(
            "Create a key on the API keys tab of your profile at {}",
            crate::portal::URL
        );
        rpassword::prompt_password("Security Portal API key (not shown): ")
            .map_err(|e| e.to_string())?
    } else {
        std::io::read_to_string(std::io::stdin()).map_err(|e| e.to_string())?
    };
    let path = store_portal_key(&key)?;
    eprintln!("Saved to {}", path.display());
    Ok(())
}

/// Keep `key` where only this user can read it.
pub fn store_portal_key(key: &str) -> Result<PathBuf, String> {
    let path = key_file().ok_or("this system has no configuration folder")?;
    let key = key.trim();
    if key.is_empty() || key.contains(|c: char| c.is_whitespace() || c.is_control()) {
        return Err("That is not an API key: nothing was saved".into());
    }
    write_private(&path, key).map_err(|e| format!("Could not save {}: {e}", path.display()))?;
    Ok(path)
}

/// A new file takes the place of the old one, so that an old one's looser
/// permissions do not carry over, and a failure leaves the old one whole.
fn write_private(path: &Path, text: &str) -> std::io::Result<()> {
    crate::explore::view::write(path, text.as_bytes())
}
