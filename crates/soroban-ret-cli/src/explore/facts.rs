//! What an exported function does, read from the host calls that it reaches.

use super::link::{Anchor, Durability};
use super::wat_doc::WatExport;
use crate::docs;
use std::collections::BTreeSet;

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Facts {
    pub authorizes: bool,
    /// The kinds of storage written or deleted; `None` where the bytecode does
    /// not show the kind.
    pub writes: BTreeSet<Option<Durability>>,
    pub events: bool,
    pub calls_out: bool,
    pub upgrades: bool,
    pub deploys: bool,
    /// Puts code on the ledger without deploying a contract.
    pub uploads: bool,
    /// Calls a host function that is not known here, which could do any of
    /// these.
    pub unknown: bool,
    /// Calls a function that is chosen while running, which could do any of
    /// these too.
    pub indirect: bool,
}

/// What kind of thing a phrase about a function says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Authorizes,
    Upgrades,
    Writes,
    CallsOut,
    Deploys,
    Uploads,
    Events,
    /// It may do what is not seen here.
    Unseen,
    Nothing,
}

impl Facts {
    /// `None` when the function reaches too many host calls to list.
    pub fn of(export: &WatExport) -> Option<Self> {
        let mut facts = Facts {
            indirect: export.indirect,
            ..Facts::default()
        };
        let direct = export.anchors.as_ref()?.iter().map(|a| &a.anchor);
        let is_auth = |a: &Anchor| matches!(&*a.call, "require_auth" | "require_auth_for_args");
        // A call through the table may run any function in it: that is the
        // careful side for a write, and the wrong one for an authorization.
        let by_table = export.via_table.iter().filter(|a| !is_auth(a));
        for anchor in direct.chain(by_table) {
            match anchor.call.as_str() {
                "require_auth" | "require_auth_for_args" => facts.authorizes = true,
                "put_contract_data" | "del_contract_data" => {
                    facts.writes.insert(anchor.durability);
                }
                "contract_event" => facts.events = true,
                "call" | "try_call" => facts.calls_out = true,
                "update_current_contract_wasm" | "update_current_contract_executable_ref" => {
                    facts.upgrades = true;
                }
                "create_contract"
                | "create_asset_contract"
                | "create_contract_with_constructor"
                | "create_external_ref_contract" => facts.deploys = true,
                "upload_wasm" => facts.uploads = true,
                name => facts.unknown |= docs::find(name).is_none(),
            }
        }
        Some(facts)
    }

    /// Whether a call can leave anything changed.
    pub fn changes(&self) -> bool {
        let acts = [
            self.events,
            self.calls_out,
            self.upgrades,
            self.deploys,
            self.uploads,
            self.unknown,
            self.indirect,
        ];
        !self.writes.is_empty() || acts.contains(&true)
    }

    /// Whether a call is seen to change the contract's own data or code, or
    /// to make contracts and code, rather than only call others and publish
    /// events.
    pub fn changes_itself(&self) -> bool {
        let acts = [self.upgrades, self.deploys, self.uploads];
        !self.writes.is_empty() || acts.contains(&true)
    }

    /// Whether it may do what is not seen here.
    pub fn may_do_more(&self) -> bool {
        self.unknown || self.indirect
    }

    /// The facts as phrases, the most telling first.
    pub fn phrases(&self) -> Vec<String> {
        self.effects()
            .into_iter()
            .map(|(_, phrase)| phrase)
            .collect()
    }

    /// Each fact with its phrase.
    pub fn effects(&self) -> Vec<(Effect, String)> {
        let mut phrases = Vec::new();
        if self.authorizes {
            phrases.push((Effect::Authorizes, "requires authorization".to_string()));
        }
        if self.upgrades {
            phrases.push((Effect::Upgrades, "can replace the contract's code".into()));
        }
        if !self.writes.is_empty() {
            let kinds: Vec<&str> = (self.writes.iter().flatten())
                .map(|kind| super::storage::kind_name(*kind))
                .collect();
            // A helper that is given the kind does not show which it writes.
            let hidden = self.writes.contains(&None);
            let phrase = match (kinds.is_empty(), hidden) {
                (true, _) => "writes storage".into(),
                (false, false) => format!("writes {} storage", kinds.join(" and ")),
                (false, true) => format!(
                    "writes {} storage and storage of a kind not shown",
                    kinds.join(" and ")
                ),
            };
            phrases.push((Effect::Writes, phrase));
        }
        if self.calls_out {
            phrases.push((Effect::CallsOut, "calls other contracts".into()));
        }
        if self.deploys {
            phrases.push((Effect::Deploys, "deploys contracts".into()));
        }
        if self.uploads {
            phrases.push((Effect::Uploads, "uploads code".into()));
        }
        if self.events {
            phrases.push((Effect::Events, "publishes events".into()));
        }
        if self.unknown {
            phrases.push((
                Effect::Unseen,
                "calls a host function that is not known here".into(),
            ));
        }
        if self.indirect {
            phrases.push((
                Effect::Unseen,
                "may do more through a function chosen while running, which could not be followed"
                    .into(),
            ));
        }
        if !self.changes() {
            phrases.push((Effect::Nothing, "changes nothing".into()));
        }
        phrases
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explore::wat_doc::WatDoc;
    use std::sync::Arc;

    fn facts(fixture: &str, function: &str) -> Facts {
        let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fixtures");
        let wasm = std::fs::read(format!("{folder}/{fixture}.wasm")).unwrap();
        let wat = WatDoc::new(&wasm).unwrap();
        let export = wat.exports.iter().find(|e| e.name == function).unwrap();
        Facts::of(export).unwrap()
    }

    fn of_calls(calls: &[(&str, Option<Durability>)]) -> Facts {
        use crate::explore::link::Anchor;
        use crate::explore::wat_doc::WatAnchor;
        let anchor = |(call, durability): &(&str, Option<Durability>)| WatAnchor {
            anchor: Anchor {
                call: call.to_string(),
                durability: *durability,
                error_code: None,
            },
            line: 0,
        };
        Facts::of(&WatExport {
            name: "f".into(),
            line: 0,
            anchors: Some(calls.iter().map(anchor).collect()),
            via_table: Vec::new().into(),
            indirect: false,
        })
        .unwrap()
    }

    #[test]
    fn nothing_that_changes_the_ledger_is_called_harmless() {
        for call in [
            "update_current_contract_wasm",
            "update_current_contract_executable_ref",
        ] {
            let facts = of_calls(&[(call, None)]);
            assert!(facts.upgrades && facts.changes(), "{call}");
        }
        assert!(of_calls(&[("create_external_ref_contract", None)]).deploys);
        assert_eq!(
            of_calls(&[("upload_wasm", None)]).phrases(),
            ["uploads code"]
        );
        let new = of_calls(&[("added_in_a_later_protocol", None)]);
        assert!(new.changes() && !new.phrases().contains(&"changes nothing".to_string()));
        // A tag only names code: it is an object, and nothing on the ledger.
        for call in ["vec_len", "create_executable_tag"] {
            assert_eq!(of_calls(&[(call, None)]).phrases(), ["changes nothing"]);
        }
        // A call that could not be followed is not called harmless either,
        // and what the table's functions do counts as the function's own.
        let mut export = WatExport {
            name: "f".into(),
            line: 0,
            anchors: Some(Vec::new()),
            via_table: Vec::new().into(),
            indirect: true,
        };
        let lost = Facts::of(&export).unwrap();
        assert!(lost.may_do_more() && !lost.changes_itself());
        assert!(!lost.phrases().contains(&"changes nothing".to_string()));
        export.indirect = false;
        let by_table = |call: &str, durability| Anchor {
            call: call.into(),
            durability,
            error_code: None,
        };
        // It may not be the one that asks for authorization that runs.
        export.via_table = Arc::new([
            by_table("put_contract_data", Some(Durability::Persistent)),
            by_table("require_auth", None),
        ]);
        assert_eq!(
            Facts::of(&export).unwrap().phrases(),
            ["writes persistent storage"]
        );
        // A kind that a helper hides is not left out.
        let put = "put_contract_data";
        let mixed = of_calls(&[(put, Some(Durability::Instance)), (put, None)]);
        assert_eq!(
            mixed.phrases(),
            ["writes instance storage and storage of a kind not shown"]
        );
        assert_eq!(of_calls(&[(put, None)]).phrases(), ["writes storage"]);
    }

    #[test]
    fn host_calls_say_what_a_function_does() {
        let transfer = facts("test_events", "transfer");
        assert!(transfer.events && !transfer.authorizes);
        assert_eq!(transfer.phrases(), ["publishes events"]);
        let auth = facts("test_auth", "fn1");
        assert_eq!(
            auth.phrases(),
            ["requires authorization", "changes nothing"]
        );
    }
}
