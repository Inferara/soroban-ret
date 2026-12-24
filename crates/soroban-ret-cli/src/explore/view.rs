//! What the explorer looked like when it was last closed, kept in a file so
//! that it opens the same way: which panes are shown and whether lines wrap,
//! and for each contract, where the user was.

use super::app::Focus;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

/// Contracts whose place is remembered, the latest first.
const MAX_PLACES: usize = 200;

#[derive(Debug, PartialEq, Serialize, Deserialize)]
pub struct View {
    pub wrap: bool,
    /// In the order of `Focus`.
    pub shown: [bool; 3],
    places: Vec<(String, Place)>,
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
            places: Vec::new(),
        }
    }
}

pub fn file() -> Option<PathBuf> {
    let folder = dirs::state_dir().or_else(dirs::data_local_dir)?;
    Some(folder.join("soroban-ret").join("view.json"))
}

impl View {
    /// The saved view, or the usual one if there is none that can be read.
    pub fn load(file: &Path) -> Self {
        let text = std::fs::read_to_string(file).unwrap_or_default();
        let view: View = serde_json::from_str(&text).unwrap_or_default();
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

    pub fn save(&self, file: &Path) -> std::io::Result<()> {
        if let Some(folder) = file.parent() {
            std::fs::create_dir_all(folder)?;
        }
        // Renamed into place, so that two explorers closing at once cannot
        // leave a mix of both.
        let new = file.with_extension(format!("{}.new", std::process::id()));
        std::fs::write(&new, serde_json::to_vec(self)?)?;
        std::fs::rename(&new, file)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        view.save(&file).unwrap();
        view.save(&file).unwrap();
        let loaded = View::load(&file);
        assert_eq!(loaded, view);
        assert_eq!(loaded.place("200"), Some(&place));
        assert_eq!(loaded.place("0"), None);

        std::fs::write(&file, "{").unwrap();
        assert_eq!(View::load(&file), View::default());
        std::fs::remove_dir_all(folder).unwrap();
    }
}
