//! What each Soroban host function does.
//!
//! `assets/host-functions.json` is the interface description that
//! soroban-env-common 30.0.1 ships as `env.json` (Apache-2.0), cut down to what
//! is shown here. Six functions have no description there; theirs are ours.

use std::sync::LazyLock;

#[derive(serde::Deserialize)]
pub struct HostFunctionDoc {
    pub name: String,
    pub module: String,
    /// Name and type of each argument.
    args: Vec<(String, String)>,
    returns: String,
    pub docs: String,
}

static DOCS: LazyLock<Vec<HostFunctionDoc>> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../assets/host-functions.json"))
        .expect("the bundled host function list is valid")
});

pub fn all() -> &'static [HostFunctionDoc] {
    &DOCS
}

pub fn find(name: &str) -> Option<&'static HostFunctionDoc> {
    DOCS.iter().find(|d| d.name == name)
}

impl HostFunctionDoc {
    pub fn signature(&self) -> String {
        let args: Vec<String> = (self.args.iter())
            .map(|(name, ty)| format!("{name}: {ty}"))
            .collect();
        format!("{}({}) -> {}", self.name, args.join(", "), self.returns)
    }

    pub fn render(&self) -> String {
        format!(
            "{}\nHost module: {}\n\n{}",
            self.signature(),
            self.module,
            self.docs
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_host_function_the_explorer_names_is_explained() {
        for (module, codes) in [
            ("x", 9),
            ("i", 36),
            ("m", 12),
            ("v", 19),
            ("l", 20),
            ("d", 2),
            ("a", 12),
        ] {
            let codes = "_0123456789abcdefghijklmnopqrstuvwxyz".chars().take(codes);
            for code in codes {
                let resolved =
                    soroban_ret::wasm::imports::resolve_host_function(module, &code.to_string());
                if let Some((_, name)) = resolved {
                    assert!(find(name).is_some(), "{module}.{code} {name}");
                }
            }
        }
        let shown = find("require_auth").unwrap().render();
        assert!(shown.starts_with("require_auth(address: AddressObject) -> Void"));
    }
}
