//! Where the contract comes from: a local `.wasm` file, or a contract address
//! downloaded over Stellar RPC.

use crate::rex::Source;
use clap::{Args, ValueEnum};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::time::Duration;
use stellar_xdr::{
    ContractDataDurability, ContractExecutable, Hash, LedgerEntryData, LedgerKey,
    LedgerKeyContractCode, LedgerKeyContractData, Limits, ReadXdr, ScAddress, ScVal, WriteXdr,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Network {
    Mainnet,
    Testnet,
}

impl Network {
    fn rpc_url(self) -> &'static str {
        match self {
            Network::Mainnet => "https://mainnet.sorobanrpc.com",
            Network::Testnet => "https://soroban-testnet.stellar.org",
        }
    }

    fn name(self) -> &'static str {
        match self {
            Network::Mainnet => "mainnet",
            Network::Testnet => "testnet",
        }
    }
}

#[derive(Args, Debug)]
pub struct InputArgs {
    /// WASM file, or the address (C...) of a deployed contract
    #[arg(required = true)]
    input: Option<PathBuf>,

    /// Network to download a contract address from
    #[arg(short, long, value_enum)]
    network: Option<Network>,

    /// Stellar RPC server to use instead of the network's default one
    #[arg(long, value_name = "URL")]
    rpc_url: Option<String>,
}

/// A contract's bytes and what to call it on screen.
pub struct Contract {
    pub name: String,
    /// File name for its Rust, when the user gives none.
    pub rust_file: String,
    /// How to name it to the MCP server's tools, or `None` when it came from a
    /// server that they do not know.
    pub reference: Option<String>,
    /// How to open it again, when the network alone says where it is.
    pub source: Option<Source>,
    pub wasm: Vec<u8>,
}

impl InputArgs {
    pub fn load(&self) -> Result<Contract, String> {
        let input = self.input.as_deref().ok_or("no input given")?;
        load(input, self.network, self.rpc_url.as_deref())
    }
}

/// Read the file or download the contract. An existing file always wins, so a
/// file that happens to be named like an address still opens.
pub fn load(
    input: &Path,
    network: Option<Network>,
    rpc_url: Option<&str>,
) -> Result<Contract, String> {
    let address = input
        .to_str()
        .and_then(|s| s.parse::<ScAddress>().ok())
        .filter(|a| matches!(a, ScAddress::Contract(_)));
    if let Some(address) = address.filter(|_| !input.exists()) {
        let (url, network_name) = match (rpc_url, network) {
            (Some(url), network) => (url, network.map_or("custom RPC", Network::name)),
            (None, Some(network)) => (network.rpc_url(), network.name()),
            (None, None) => {
                return Err(format!(
                    "{} is a contract address: name its network, mainnet or testnet (--network)",
                    input.display()
                ));
            }
        };
        eprintln!("Downloading {} from {network_name}...", input.display());
        let wasm = download(address, url)?;
        return Ok(Contract {
            name: format!("{} ({network_name})", input.display()),
            rust_file: format!("{}.rs", input.display()),
            reference: rpc_url.is_none().then(|| {
                format!(
                    "contract \"{}\", network \"{network_name}\"",
                    input.display()
                )
            }),
            source: rpc_url.is_none().then(|| Source {
                input: input.display().to_string(),
                network: Some(network_name.into()),
            }),
            wasm,
        });
    }
    let wasm =
        std::fs::read(input).map_err(|e| format!("Error reading {}: {e}", input.display()))?;
    Ok(Contract {
        name: input.display().to_string(),
        reference: Some(file_reference(input)),
        source: std::path::absolute(input)
            .ok()
            .and_then(|path| path.to_str().map(String::from))
            .map(|input| Source {
                input,
                network: None,
            }),
        rust_file: format!(
            "{}.rs",
            input.file_stem().unwrap_or_default().to_string_lossy()
        ),
        wasm,
    })
}

/// How to name a file to the MCP server's tools, wherever that runs.
pub fn file_reference(path: &Path) -> String {
    let path = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    format!("contract {:?}", path.to_string_lossy())
}

fn download(contract: ScAddress, url: &str) -> Result<Vec<u8>, String> {
    let instance = ledger_entry(
        url,
        &data_key(contract, ScVal::LedgerKeyContractInstance),
        "no contract with this address exists on this network, or its entry is archived",
    )?;
    let hash = match instance {
        LedgerEntryData::ContractData(data) => match data.val {
            ScVal::ContractInstance(instance) => match instance.executable {
                ContractExecutable::Wasm(hash) => hash,
                ContractExecutable::StellarAsset => {
                    return Err("this is a Stellar Asset Contract: it is built into the \
                                network and has no WASM to read"
                        .into());
                }
                ContractExecutable::ExternalRef(_) => {
                    return Err("this contract runs code referenced from another contract, \
                                which is not supported yet"
                        .into());
                }
            },
            _ => return Err("the RPC server returned an unexpected instance value".into()),
        },
        _ => return Err("the RPC server returned an unexpected ledger entry".into()),
    };

    let key = LedgerKey::ContractCode(LedgerKeyContractCode { hash: hash.clone() });
    let entry = ledger_entry(url, &key, "the contract's code is archived")?;
    let LedgerEntryData::ContractCode(code) = entry else {
        return Err("the RPC server returned an unexpected ledger entry".into());
    };
    let wasm = code.code.to_vec();
    verify(&wasm, &hash)?;
    Ok(wasm)
}

/// The ledger names code by its SHA-256, so the bytes can be checked without
/// trusting the RPC server's copy of them.
fn verify(wasm: &[u8], hash: &Hash) -> Result<(), String> {
    if Sha256::digest(wasm).as_slice() == hash.0 {
        Ok(())
    } else {
        Err("the downloaded WASM does not match the hash the contract points to".into())
    }
}

fn data_key(contract: ScAddress, key: ScVal) -> LedgerKey {
    LedgerKey::ContractData(LedgerKeyContractData {
        contract,
        key,
        durability: ContractDataDurability::Persistent,
    })
}

pub fn http_agent() -> ureq::Agent {
    ureq::Agent::config_builder()
        .timeout_global(Some(Duration::from_secs(30)))
        .tls_config(
            ureq::tls::TlsConfig::builder()
                .root_certs(ureq::tls::RootCerts::PlatformVerifier)
                .build(),
        )
        .build()
        .into()
}

fn ledger_entry(url: &str, key: &LedgerKey, missing: &str) -> Result<LedgerEntryData, String> {
    let key = key
        .to_xdr_base64(Limits::none())
        .map_err(|e| format!("encoding the ledger key: {e}"))?;
    let request = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "getLedgerEntries",
        "params": { "keys": [key] },
    });
    let response: serde_json::Value = http_agent()
        .post(url)
        .send_json(&request)
        .and_then(|mut r| r.body_mut().read_json())
        .map_err(|e| format!("request to {url} failed: {e}"))?;
    parse_entry(&response, missing)
}

fn parse_entry(response: &serde_json::Value, missing: &str) -> Result<LedgerEntryData, String> {
    if let Some(error) = response.get("error") {
        return Err(format!("the RPC server refused the request: {error}"));
    }
    let xdr = response["result"]["entries"]
        .get(0)
        .and_then(|e| e["xdr"].as_str())
        .ok_or(missing)?;
    LedgerEntryData::from_xdr_base64(xdr, Limits::len(16 * 1024 * 1024))
        .map_err(|e| format!("decoding the ledger entry: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn code_is_checked_against_its_hash() {
        let hash = Hash(Sha256::digest(b"abc").into());
        assert!(verify(b"abc", &hash).is_ok());
        assert!(verify(b"abd", &hash).is_err());
    }

    #[test]
    fn a_missing_entry_and_an_rpc_error_are_told_apart() {
        let empty = serde_json::json!({ "result": { "entries": [] } });
        assert_eq!(parse_entry(&empty, "gone").unwrap_err(), "gone");
        let error = serde_json::json!({ "error": { "message": "slow down" } });
        assert!(
            parse_entry(&error, "gone")
                .unwrap_err()
                .contains("slow down")
        );
    }
}
