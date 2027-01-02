//! Where the contract comes from: a local `.wasm` file, or a contract address
//! downloaded over Stellar RPC.

use crate::cache::Cache;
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

    pub fn name(self) -> &'static str {
        match self {
            Network::Mainnet => "mainnet",
            Network::Testnet => "testnet",
        }
    }

    pub fn named(name: &str) -> Option<Self> {
        NETWORKS.into_iter().find(|network| network.name() == name)
    }
}

#[derive(Args, Clone, Debug)]
pub struct InputArgs {
    /// WASM file, the address (C...) of a deployed contract, or a link to the
    /// contract on a block explorer such as stellar.expert
    input: Option<PathBuf>,

    /// Network to download a contract address from. Without it, mainnet is
    /// tried first and then testnet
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
    /// How to open it again, when the network alone says where it is.
    pub source: Option<Source>,
    pub wasm: Vec<u8>,
    /// Set when this is a saved copy that nobody has compared with the network
    /// yet.
    pub unchecked: Option<Deployed>,
}

impl InputArgs {
    pub fn is_given(&self) -> bool {
        self.input.is_some()
    }

    /// The same arguments for another contract.
    pub fn with(&self, source: Source) -> Self {
        let network = source.network.as_deref().and_then(Network::named);
        InputArgs {
            input: Some(source.input.into()),
            network: network.or(self.network),
            rpc_url: self.rpc_url.clone(),
        }
    }

    /// What was named, with a link to a contract read as its address.
    fn named(&self) -> Result<(PathBuf, Option<Network>), String> {
        let input = self.input.as_deref().ok_or("no input given")?;
        Ok(match input.to_str().and_then(linked) {
            Some((address, network)) => (address.into(), self.network.or(network)),
            None => (input.into(), self.network),
        })
    }

    pub fn load(&self) -> Result<Contract, String> {
        let (input, network) = self.named()?;
        load(&input, network, self.rpc_url.as_deref(), &to_stderr)
    }

    /// Like `load`, but a contract that was downloaded before opens at once.
    /// `Contract::unchecked` then says what is left to check.
    pub fn open(&self) -> Result<Contract, String> {
        self.open_saying(&to_stderr)
    }

    /// Like `open`, for a caller that has the terminal to itself.
    pub fn open_saying(&self, say: Say) -> Result<Contract, String> {
        let (input, network) = self.named()?;
        // Without a network, the one it was found on before.
        let networks = match network {
            Some(network) => vec![network],
            None => NETWORKS.to_vec(),
        };
        if let (Some(address), None, Some(cache)) = (address(&input), &self.rpc_url, Cache::new()) {
            for network in networks {
                let deployed = Deployed::new(address.clone(), network.rpc_url(), Some(network));
                if let Some((hash, wasm)) = cache.last(network, &deployed.address) {
                    let mut contract = deployed.contract(&input, wasm);
                    contract.unchecked = Some(Deployed {
                        shown: Some(hash),
                        ..deployed
                    });
                    return Ok(contract);
                }
            }
        }
        load(&input, network, self.rpc_url.as_deref(), say)
    }
}

/// Takes what is said while a contract is looked for. The flag is set for
/// what still matters once it is found.
pub type Say<'a> = &'a dyn Fn(&str, bool);

pub fn to_stderr(line: &str, _matters: bool) {
    eprintln!("{line}");
}

/// Where an address is looked for when no network is named, in this order.
const NETWORKS: [Network; 2] = [Network::Mainnet, Network::Testnet];

const NO_CONTRACT: &str =
    "no contract with this address exists on this network, or its entry is archived";

/// The contract address in a link to a block explorer, and the network if the
/// link names one, as `https://stellar.expert/explorer/public/contract/C...`.
pub fn linked(input: &str) -> Option<(&str, Option<Network>)> {
    let (_, rest) = input.split_once("://")?;
    let is_address = |part: &&str| {
        part.len() == 56 && matches!(part.parse::<ScAddress>(), Ok(ScAddress::Contract(_)))
    };
    let separator = |c: char| !c.is_ascii_alphanumeric();
    let address = rest.split(separator).find(is_address)?;
    let names = |name: &str| {
        rest.split(separator)
            .any(|part| part.eq_ignore_ascii_case(name))
    };
    let network = if names("testnet") {
        Some(Network::Testnet)
    } else if names("public") || names("mainnet") || names("pubnet") {
        Some(Network::Mainnet)
    } else {
        None
    };
    Some((address, network))
}

/// The contract address that an argument is, unless a file is named like it.
fn address(input: &Path) -> Option<ScAddress> {
    let address = input.to_str()?.parse::<ScAddress>().ok()?;
    (matches!(address, ScAddress::Contract(_)) && !input.exists()).then_some(address)
}

/// No contract's code is larger, and a file without an end is never read.
const LARGEST_FILE: u64 = 64 * 1024 * 1024;

fn read(input: &Path) -> Result<Vec<u8>, String> {
    let named = input.display();
    match std::fs::metadata(input) {
        Ok(file) if !file.is_file() => Err(format!("Error reading {named}: it is not a file")),
        Ok(file) if file.len() > LARGEST_FILE => Err(format!(
            "Error reading {named}: it is too large to be a contract"
        )),
        // What looks like an address but is not one was most likely mistyped.
        Err(_) if looks_like_address(input) => Err(format!(
            "{named} is not a contract address: check it for a mistyped character \
             (a contract's address starts with C)"
        )),
        _ => std::fs::read(input).map_err(|e| format!("Error reading {named}: {e}")),
    }
}

fn looks_like_address(input: &Path) -> bool {
    input.to_str().is_some_and(|text| {
        text.len() == 56 && text.bytes().all(|b| matches!(b, b'A'..=b'Z' | b'2'..=b'7'))
    })
}

/// Read the file, or get the contract's code as it is on the network now. An
/// existing file always wins, so a file that happens to be named like an
/// address still opens.
pub fn load(
    input: &Path,
    network: Option<Network>,
    rpc_url: Option<&str>,
    say: Say,
) -> Result<Contract, String> {
    if let Some(address) = address(input) {
        let places = match (rpc_url, network) {
            (Some(url), network) => vec![Deployed {
                network: None,
                ..Deployed::new(address, url, network)
            }],
            (None, Some(network)) => vec![Deployed::new(address, network.rpc_url(), Some(network))],
            (None, None) => (NETWORKS.iter())
                .map(|network| Deployed::new(address.clone(), network.rpc_url(), Some(*network)))
                .collect(),
        };
        let cache = Cache::new();
        let last = places.len() - 1;
        // A network that did not answer, while the next is still to be asked.
        let mut unreachable: Option<String> = None;
        for (n, deployed) in places.iter().enumerate() {
            let ask = |key: &LedgerKey, missing: &str| ledger_entry(&deployed.url, key, missing);
            let known = (cache.as_ref().zip(deployed.network))
                .and_then(|(cache, network)| cache.last(network, &deployed.address));
            let (doing, place) = match known {
                Some(_) => ("Checking", "on"),
                None => ("Downloading", "from"),
            };
            let (named, network) = (input.display(), &deployed.network_name);
            say(&format!("{doing} {named} {place} {network}..."), false);
            let wasm = match (deployed.download(cache.as_ref(), &ask), known) {
                (Ok((_, wasm)), _) => wasm,
                (Err(Failure::Unreachable(e)), Some((_, wasm))) => {
                    let line =
                        format!("Using the copy saved before, which may be out of date: {e}");
                    say(&line, true);
                    wasm
                }
                // It may be on the next network.
                (Err(Failure::Answer(e)), _) if e == NO_CONTRACT && n < last => {
                    say(&format!("It is not on {}.", deployed.network_name), false);
                    continue;
                }
                // A copy saved from the next network may still do.
                (Err(Failure::Unreachable(e)), None) if n < last => {
                    unreachable = Some(e);
                    continue;
                }
                (Err(Failure::Answer(e)), _) if e == NO_CONTRACT && unreachable.is_some() => {
                    return Err(unreachable.unwrap_or(e));
                }
                (Err(Failure::Answer(e)), _) if e == NO_CONTRACT && last > 0 => {
                    return Err(format!(
                        "No contract with this address exists on mainnet or testnet, or its \
                         entry is archived: {}",
                        input.display()
                    ));
                }
                (Err(Failure::Unreachable(e) | Failure::Answer(e)), _) => {
                    return Err(unreachable.unwrap_or(e));
                }
            };
            return Ok(deployed.contract(input, wasm));
        }
    }
    let wasm = read(input)?;
    Ok(Contract {
        name: input.display().to_string(),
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
        unchecked: None,
    })
}

/// How to name a file to the MCP server's tools, wherever that runs.
pub fn file_reference(path: &Path) -> String {
    let path = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    format!("contract {:?}", path.to_string_lossy())
}

/// A contract on a network.
pub struct Deployed {
    address: ScAddress,
    url: String,
    /// `None` when another RPC server was named, which could be on any network.
    network: Option<Network>,
    network_name: &'static str,
    /// The code that the user was given.
    shown: Option<Hash>,
}

/// Why there is no answer about a contract.
#[derive(Debug)]
enum Failure {
    /// The server could not be asked.
    Unreachable(String),
    Answer(String),
}

impl From<String> for Failure {
    fn from(error: String) -> Self {
        Failure::Answer(error)
    }
}

impl From<&str> for Failure {
    fn from(error: &str) -> Self {
        Failure::Answer(error.into())
    }
}

type Ask<'a> = &'a dyn Fn(&LedgerKey, &str) -> Result<LedgerEntryData, Failure>;

impl Deployed {
    fn new(address: ScAddress, url: &str, network: Option<Network>) -> Self {
        Deployed {
            address,
            url: url.into(),
            network,
            network_name: network.map_or("custom RPC", Network::name),
            shown: None,
        }
    }

    fn contract(&self, input: &Path, wasm: Vec<u8>) -> Contract {
        let input = input.display();
        let network = self.network.map(Network::name);
        Contract {
            name: format!("{input} ({})", self.network_name),
            rust_file: format!("{input}.rs"),
            source: network.map(|name| Source {
                input: input.to_string(),
                network: Some(name.into()),
            }),
            wasm,
            unchecked: None,
        }
    }

    /// Whether the contract has other code by now than the user was given. The
    /// new code is saved, for the next time it is opened.
    pub fn is_upgraded(&self) -> Result<bool, String> {
        let ask = |key: &LedgerKey, missing: &str| ledger_entry(&self.url, key, missing);
        match self.download(Cache::new().as_ref(), &ask) {
            Ok((hash, _)) => Ok(self.shown.as_ref() != Some(&hash)),
            Err(Failure::Unreachable(e) | Failure::Answer(e)) => Err(e),
        }
    }

    /// Ask which code the contract has now, and get that from the cache or
    /// from the network. Code is named by its hash, so it never goes stale.
    fn download(&self, cache: Option<&Cache>, ask: Ask) -> Result<(Hash, Vec<u8>), Failure> {
        let instance = ask(
            &data_key(self.address.clone(), ScVal::LedgerKeyContractInstance),
            NO_CONTRACT,
        )?;
        let hash = code_hash(instance)?;
        let wasm = match cache.and_then(|cache| cache.code(&hash)) {
            Some(wasm) => wasm,
            None => {
                let key = LedgerKey::ContractCode(LedgerKeyContractCode { hash: hash.clone() });
                let entry = ask(&key, "the contract's code is archived")?;
                let LedgerEntryData::ContractCode(code) = entry else {
                    return Err("the RPC server returned an unexpected ledger entry".into());
                };
                let wasm = code.code.to_vec();
                verify(&wasm, &hash)?;
                wasm
            }
        };
        if let Some(cache) = cache {
            // Without a saved copy, it is only downloaded again.
            let _ = cache.keep(self.network, &self.address, &hash, &wasm);
        }
        Ok((hash, wasm))
    }
}

fn code_hash(instance: LedgerEntryData) -> Result<Hash, Failure> {
    let LedgerEntryData::ContractData(data) = instance else {
        return Err("the RPC server returned an unexpected ledger entry".into());
    };
    let ScVal::ContractInstance(instance) = data.val else {
        return Err("the RPC server returned an unexpected instance value".into());
    };
    match instance.executable {
        ContractExecutable::Wasm(hash) => Ok(hash),
        ContractExecutable::StellarAsset => Err("this is a Stellar Asset Contract: it is built \
                                                 into the network and has no WASM to read"
            .into()),
        ContractExecutable::ExternalRef(_) => Err("this contract runs code referenced from \
                                                   another contract, which is not supported yet"
            .into()),
    }
}

/// The ledger names code by its SHA-256, so the bytes can be checked without
/// trusting the RPC server's copy of them.
pub fn verify(wasm: &[u8], hash: &Hash) -> Result<(), String> {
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

fn ledger_entry(url: &str, key: &LedgerKey, missing: &str) -> Result<LedgerEntryData, Failure> {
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
        .map_err(|e| Failure::Unreachable(format!("request to {url} failed: {e}")))?;
    Ok(parse_entry(&response, missing)?)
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
    fn a_link_to_a_contract_is_read_as_its_address() {
        let address = "CAFJZQWSED6YAWZU3GWRTOCNPPCGBN32L7QV43XX5LZLFTK6JLN34DLN";
        let expert = format!("https://stellar.expert/explorer/public/contract/{address}?filter=x");
        assert_eq!(linked(&expert), Some((address, Some(Network::Mainnet))));
        let lab = format!("https://lab.stellar.org/r/testnet/contract/{address}");
        assert_eq!(linked(&lab), Some((address, Some(Network::Testnet))));
        let other = format!("https://example.org/{address}/");
        assert_eq!(linked(&other), Some((address, None)));
        assert_eq!(linked("https://stellar.expert/explorer/public"), None);
        assert_eq!(linked(address), None);
        // An account is not a contract.
        let account = "GA7QYNF7SOWQ3GLR2BGMZEHXAVIRZA4KVWLTJJFC7MGXUA74P7UJVSGZ";
        assert_eq!(
            linked(&format!(
                "https://stellar.expert/explorer/public/account/{account}"
            )),
            None
        );
    }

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

    /// A ledger with one contract, which counts what it is asked.
    struct Ledger {
        code: &'static [u8],
        online: bool,
        asked: std::cell::Cell<usize>,
    }

    impl Ledger {
        fn answer(&self, key: &LedgerKey) -> Result<LedgerEntryData, Failure> {
            use stellar_xdr::{
                ContractCodeEntry, ContractCodeEntryExt, ContractDataEntry, ExtensionPoint,
                ScContractInstance,
            };
            self.asked.set(self.asked.get() + 1);
            if !self.online {
                return Err(Failure::Unreachable("offline".into()));
            }
            let hash = Hash(Sha256::digest(self.code).into());
            Ok(match key {
                LedgerKey::ContractData(data) => LedgerEntryData::ContractData(ContractDataEntry {
                    ext: ExtensionPoint::V0,
                    contract: data.contract.clone(),
                    key: data.key.clone(),
                    durability: data.durability,
                    val: ScVal::ContractInstance(ScContractInstance {
                        executable: ContractExecutable::Wasm(hash),
                        storage: None,
                    }),
                }),
                _ => LedgerEntryData::ContractCode(ContractCodeEntry {
                    ext: ContractCodeEntryExt::V0,
                    hash,
                    code: self.code.try_into().unwrap(),
                }),
            })
        }
    }

    #[test]
    fn code_is_downloaded_once_and_again_after_an_upgrade() {
        let folder = tempfile::tempdir().unwrap();
        let cache = Cache {
            folder: folder.path().into(),
        };
        let address: ScAddress = "CAFJZQWSED6YAWZU3GWRTOCNPPCGBN32L7QV43XX5LZLFTK6JLN34DLN"
            .parse()
            .unwrap();
        let deployed = Deployed::new(address.clone(), "", Some(Network::Mainnet));
        let mut ledger = Ledger {
            code: b"old",
            online: true,
            asked: 0.into(),
        };
        let get = |ledger: &Ledger| {
            ledger.asked.set(0);
            let got = deployed.download(Some(&cache), &|key, _| ledger.answer(key));
            (got.map(|(_, wasm)| wasm), ledger.asked.get())
        };
        assert!(cache.last(Network::Mainnet, &address).is_none());
        assert!(matches!(get(&ledger), (Ok(wasm), 2) if wasm == b"old"));
        assert!(matches!(get(&ledger), (Ok(wasm), 1) if wasm == b"old"));
        ledger.code = b"new";
        assert!(matches!(get(&ledger), (Ok(wasm), 2) if wasm == b"new"));

        ledger.online = false;
        assert!(matches!(get(&ledger), (Err(Failure::Unreachable(_)), 1)));
        let (hash, wasm) = cache.last(Network::Mainnet, &address).unwrap();
        assert_eq!(wasm, b"new");
        assert!(cache.last(Network::Testnet, &address).is_none());

        // A damaged copy is not used.
        let file = folder.path().join("wasm").join(format!("{hash}.wasm"));
        std::fs::write(file, "bad").unwrap();
        assert!(cache.last(Network::Mainnet, &address).is_none());
        ledger.online = true;
        assert!(matches!(get(&ledger), (Ok(wasm), 2) if wasm == b"new"));
    }

    #[test]
    fn a_mistyped_address_is_not_called_a_missing_file() {
        // The last character is changed, so the checksum is wrong.
        let mistyped = Path::new("CAFJZQWSED6YAWZU3GWRTOCNPPCGBN32L7QV43XX5LZLFTK6JLN34DLA");
        let error = read(mistyped).unwrap_err();
        assert!(error.contains("is not a contract address"), "{error}");
        let error = read(Path::new("no-such-file.wasm")).unwrap_err();
        assert!(
            error.starts_with("Error reading no-such-file.wasm"),
            "{error}"
        );
        // A folder, or anything else without an end, is never read.
        let error = read(&std::env::temp_dir()).unwrap_err();
        assert!(error.ends_with("it is not a file"), "{error}");
    }
}
