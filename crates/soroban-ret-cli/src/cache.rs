//! Contracts downloaded before, kept in `~/.soroban-ret`: their code by its
//! hash, and which code each address had when it was last looked up.

use crate::input::{Network, verify};
use std::io::Write;
use std::path::{Path, PathBuf};
use stellar_xdr::{Hash, ScAddress};

pub struct Cache {
    pub folder: PathBuf,
}

impl Cache {
    pub fn new() -> Option<Self> {
        let folder = dirs::home_dir()?.join(".soroban-ret");
        Some(Cache { folder })
    }

    fn code_file(&self, hash: &Hash) -> PathBuf {
        self.folder.join("wasm").join(format!("{hash}.wasm"))
    }

    fn address_file(&self, network: Network, address: &ScAddress) -> PathBuf {
        let folder = self.folder.join("contracts").join(network.name());
        folder.join(address.to_string())
    }

    /// The code with this hash, if there is an undamaged copy.
    pub fn code(&self, hash: &Hash) -> Option<Vec<u8>> {
        let wasm = std::fs::read(self.code_file(hash)).ok()?;
        verify(&wasm, hash).ok()?;
        Some(wasm)
    }

    /// The code an address had when it was last looked up.
    pub fn last(&self, network: Network, address: &ScAddress) -> Option<(Hash, Vec<u8>)> {
        let hash = std::fs::read_to_string(self.address_file(network, address)).ok()?;
        let hash: Hash = hash.trim().parse().ok()?;
        let wasm = self.code(&hash)?;
        Some((hash, wasm))
    }

    pub fn keep(
        &self,
        network: Option<Network>,
        address: &ScAddress,
        hash: &Hash,
        wasm: &[u8],
    ) -> std::io::Result<()> {
        if self.code(hash).is_none() {
            write(&self.code_file(hash), wasm)?;
        }
        match network {
            Some(network) => write(
                &self.address_file(network, address),
                hash.to_string().as_bytes(),
            ),
            None => Ok(()),
        }
    }
}

/// Write a file and rename it into place, so that nobody reads half of it.
fn write(file: &Path, content: &[u8]) -> std::io::Result<()> {
    if let Some(folder) = file.parent() {
        std::fs::create_dir_all(folder)?;
    }
    let new = file.with_extension(format!("{}.new", std::process::id()));
    std::fs::File::create(&new)?.write_all(content)?;
    std::fs::rename(&new, file)
}
