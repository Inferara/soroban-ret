//! What the explorer looked like when it was last closed, kept in a file so
//! that it opens the same way: which panes are shown and whether lines wrap,
//! and for each contract, where the user was.

use super::app::Focus;
use super::theme;
use crate::rex::Source;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Contracts whose place is remembered, the latest first.
const MAX_PLACES: usize = 200;
const MAX_RECENT: usize = 50;

#[derive(Debug, PartialEq, Serialize, Deserialize)]
pub struct View {
    pub wrap: bool,
    /// In the order of `Focus`.
    pub shown: [bool; 3],
    #[serde(default)]
    pub chat: bool,
    #[serde(default)]
    pub colors: theme::Choice,
    places: Vec<(String, Place)>,
    /// The contracts opened lately, the latest first.
    #[serde(default)]
    pub recent: Vec<Source>,
}

/// Where the user was in a contract.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Place {
    pub focus: Focus,
    /// The function selected in the list.
    pub function: String,
    /// The function that the Rust line is counted from, since another version
    /// of the decompiler can move it. Without one, it counts from the top.
    pub rust_function: Option<String>,
    pub rust: Spot,
    pub wat: Spot,
}

/// A pane's cursor and how the pane is scrolled around it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Spot {
    pub line: usize,
    /// Lines shown above the cursor.
    pub above: usize,
    pub left: usize,
}

impl Default for View {
    fn default() -> Self {
        View {
            wrap: true,
            shown: [true; 3],
            chat: false,
            colors: theme::Choice::Auto,
            places: Vec::new(),
            recent: Vec::new(),
        }
    }
}

/// Where all of this is kept.
pub fn folder() -> Option<PathBuf> {
    let folder = dirs::state_dir().or_else(dirs::data_local_dir)?;
    Some(folder.join("soroban-ret"))
}

pub fn save(file: &Path, content: &impl Serialize) -> std::io::Result<()> {
    write(file, &serde_json::to_vec(content)?)
}

/// Replace a file that only this user can read. It is renamed into place, so
/// that two explorers closing at once cannot leave a mix of both.
pub fn write(file: &Path, content: &[u8]) -> std::io::Result<()> {
    if let Some(folder) = file.parent() {
        std::fs::create_dir_all(folder)?;
    }
    // Two threads of one program may write at once, as an agent's tools do.
    static WRITES: AtomicUsize = AtomicUsize::new(0);
    let (process, write) = (std::process::id(), WRITES.fetch_add(1, Ordering::Relaxed));
    let new = file.with_extension(format!("{process}-{write}.new"));
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create(true).truncate(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    options.open(&new)?.write_all(content)?;
    std::fs::rename(&new, file)
}

/// A file that other explorers can change too, and that only one of them can
/// go on writing.
pub struct Shared {
    file: PathBuf,
    /// What it held when it was last read or written here.
    seen: Vec<u8>,
    /// What this explorer has that is not worth saving again.
    kept: Vec<u8>,
}

impl Shared {
    pub fn load<T: Serialize + DeserializeOwned + Default>(file: PathBuf) -> (Self, T) {
        let seen = std::fs::read(&file).unwrap_or_default();
        let content: T = serde_json::from_slice(&seen).unwrap_or_default();
        let kept = serde_json::to_vec(&content).unwrap_or_default();
        (Shared { file, seen, kept }, content)
    }

    /// Save what has changed. `Ok(false)` when another explorer has changed
    /// the file meanwhile: it is then left alone.
    pub fn save(&mut self, content: &impl Serialize) -> std::io::Result<bool> {
        let content = serde_json::to_vec(content)?;
        if content == self.kept {
            return Ok(true);
        }
        if std::fs::read(&self.file).unwrap_or_default() != self.seen {
            return Ok(false);
        }
        write(&self.file, &content)?;
        self.seen.clone_from(&content);
        self.kept = content;
        Ok(true)
    }
}

impl View {
    /// The saved view, or the usual one if there is none that can be read.
    pub fn load(file: &Path) -> Self {
        let text = std::fs::read_to_string(file).unwrap_or_default();
        let view: View = serde_json::from_str(&text).unwrap_or_else(|_| {
            // Written by a later version, perhaps: it is saved over next, so
            // keep what it remembered beside it.
            if !text.trim().is_empty() {
                let _ = std::fs::write(file.with_extension("json.unread"), &text);
            }
            View::default()
        });
        if view.shown.contains(&true) {
            view
        } else {
            View::default()
        }
    }

    /// `contract` is the hash of its code.
    pub fn place(&self, contract: &str) -> Option<&Place> {
        let mut places = self.places.iter();
        places.find(|(c, _)| c == contract).map(|(_, place)| place)
    }

    pub fn set_place(&mut self, contract: String, place: Place) {
        self.places.retain(|(c, _)| *c != contract);
        self.places.insert(0, (contract, place));
        self.places.truncate(MAX_PLACES);
    }

    pub fn opened(&mut self, source: Source) {
        self.recent.retain(|s| *s != source);
        self.recent.insert(0, source);
        self.recent.truncate(MAX_RECENT);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_explorer_does_not_undo_what_another_saved() {
        let folder = std::env::temp_dir().join(format!("shared-{}", std::process::id()));
        let open = || Shared::load::<Vec<u32>>(folder.join("chat.json"));
        let (mut first, _) = open();
        let (mut second, _) = open();
        assert!(second.save(&vec![1]).unwrap());
        // It has nothing new, so it has nothing to save.
        assert!(first.save(&Vec::<u32>::new()).unwrap());
        assert_eq!(open().1, [1]);
        assert!(!first.save(&vec![2]).unwrap());
        assert!(second.save(&vec![1, 3]).unwrap());
        assert_eq!(open().1, [1, 3]);
        std::fs::remove_dir_all(folder).unwrap();
    }

    #[test]
    fn a_view_is_kept_and_a_damaged_one_ignored() {
        let folder = std::env::temp_dir().join(format!("view-{}", std::process::id()));
        let file = folder.join("deeper").join("view.json");
        assert_eq!(View::load(&file), View::default());

        let spot = Spot {
            line: 3,
            above: 1,
            left: 0,
        };
        let place = Place {
            focus: Focus::Wat,
            function: "f".into(),
            rust_function: None,
            rust: spot.clone(),
            wat: spot,
        };
        let mut view = View {
            wrap: false,
            ..View::default()
        };
        for contract in 0..=MAX_PLACES {
            view.set_place(contract.to_string(), place.clone());
        }
        let source = |n: usize| Source {
            input: n.to_string(),
            network: None,
        };
        for n in (0..=MAX_RECENT).chain([7]) {
            view.opened(source(n));
        }
        assert_eq!(view.recent[..2], [source(7), source(MAX_RECENT)]);
        assert_eq!(view.recent.len(), MAX_RECENT);
        save(&file, &view).unwrap();
        save(&file, &view).unwrap();
        let loaded = View::load(&file);
        assert_eq!(loaded, view);
        assert_eq!(loaded.place("200"), Some(&place));
        assert_eq!(loaded.place("0"), None);

        std::fs::write(&file, "{").unwrap();
        assert_eq!(View::load(&file), View::default());
        std::fs::remove_dir_all(folder).unwrap();
    }
}
