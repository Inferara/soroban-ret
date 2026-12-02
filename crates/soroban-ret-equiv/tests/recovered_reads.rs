//! Execution checks for reads recovered in contracts whose whole output does
//! not recompile yet, so the equivalence gate cannot run them.
//!
//! The functions under test are cut out of the decompiled source (with the
//! contract's type definitions), recompiled on their own, and registered
//! next to the original. Both contracts get the SAME storage, written
//! directly, and every call is compared on its typed result: the value, or
//! that both fail.
//!
//! Skipped unless `SOROBAN_RET_EQUIV=1` (it `cargo build`s for
//! `wasm32v1-none`, sharing the equivalence gate's build cache: run it after
//! that gate, never beside it).
//!
//! ```text
//! SOROBAN_RET_EQUIV=1 cargo test -p soroban-ret-equiv --test recovered_reads -- --nocapture
//! ```

use soroban_sdk::testutils::{Address as _, EnvTestConfig};
use soroban_sdk::{
    Address, Env, IntoVal, Symbol, Val, Vec as SVec, contracttype, symbol_short, vec,
};

#[contracttype]
#[derive(Clone, Debug, PartialEq)]
pub enum Asset {
    Stellar(Address),
    Other(Symbol),
}

#[contracttype]
#[derive(Clone, Debug, PartialEq)]
pub struct PriceData {
    pub price: i128,
    pub timestamp: u64,
}

/// The source of `pub fn <name>(` in `src`, up to the next function or the
/// end of the `impl`.
fn function_source<'a>(src: &'a str, name: &str) -> &'a str {
    let sig = format!("    pub fn {name}(");
    let start = src
        .find(&sig)
        .unwrap_or_else(|| panic!("missing {name}\n{src}"));
    let rest = &src[start + sig.len()..];
    let end = rest
        .find("\n    pub fn ")
        .or_else(|| rest.rfind("\n}"))
        .map_or(src.len(), |e| start + sig.len() + e);
    &src[start..end]
}

/// The decompiled contract cut down to its type definitions and `names`.
fn cut_down(src: &str, names: &[&str]) -> String {
    let head_end = src.find("impl Contract {").expect("contract impl") + "impl Contract {".len();
    let mut out = String::from(&src[..head_end]);
    for name in names {
        out.push('\n');
        out.push_str(function_source(src, name));
    }
    out.push_str("\n}\n");
    out
}

/// A price history: the last timestamp, the resolution, and the stored
/// prices' `(source, asset index, timestamp)`.
type History<'a> = (u64, u32, &'a [(u32, u32, u64)]);

/// lightecho's storage key for a price: `((source << 32 | index) << 64) |
/// timestamp`.
fn price_key(source: u32, index: u32, timestamp: u64) -> u128 {
    ((((source as u64) << 32 | index as u64) as u128) << 64) | timestamp as u128
}

/// Issue #73: lightecho's `prices` and `prices_by_source` (walk back from
/// the last timestamp by the resolution, collecting the prices found, at
/// most `min(records, 20)` steps) return what the original returns: no
/// timestamp yet, gaps in the history, a walk that reaches timestamp 0 or
/// would go below it, both `Asset` variants, a source with no prices, and
/// record counts on both sides of the cap.
#[test]
fn lightecho_price_history_matches_the_original() {
    if std::env::var("SOROBAN_RET_EQUIV").as_deref() != Ok("1") {
        eprintln!("skipping: set SOROBAN_RET_EQUIV=1 to recompile and run");
        return;
    }
    let original: &[u8] = include_bytes!("../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm");
    let src = soroban_ret::decompile(original).expect("lightecho decompiles");
    let recompiled =
        soroban_ret_equiv::recompile_to_wasm(&cut_down(&src, &["prices", "prices_by_source"]))
            .expect("the recovered functions recompile");

    // (last_timestamp, resolution, stored (source, index, timestamp)s)
    let histories: [History; 4] = [
        // No price published yet.
        (0, 100, &[]),
        // A history with a gap, reaching timestamp 0.
        (
            500,
            100,
            &[
                (0, 3, 500),
                (0, 3, 400),
                (0, 3, 200),
                (0, 3, 0),
                (0, 7, 500),
                (5, 3, 300),
            ],
        ),
        // Steps that would go below 0 stop the walk.
        (250, 100, &[(0, 3, 250), (0, 3, 150), (0, 3, 50)]),
        // More stored prices than the cap of 20.
        (
            3000,
            100,
            &[
                (0, 7, 3000),
                (0, 7, 2900),
                (0, 7, 2800),
                (0, 7, 2700),
                (0, 7, 2600),
                (0, 7, 2500),
                (0, 7, 2400),
                (0, 7, 2300),
                (0, 7, 2200),
                (0, 7, 2100),
                (0, 7, 2000),
                (0, 7, 1900),
                (0, 7, 1800),
                (0, 7, 1700),
                (0, 7, 1600),
                (0, 7, 1500),
                (0, 7, 1400),
                (0, 7, 1300),
                (0, 7, 1200),
                (0, 7, 1100),
                (0, 7, 1000),
                (0, 7, 900),
            ],
        ),
    ];

    for (last, resolution, stored) in histories {
        // A fresh ledger per history: no price of another history is read.
        let env = Env::new_with_config(EnvTestConfig {
            capture_snapshot_at_drop: false,
        });
        let sides = [
            ("original", env.register(original, ())),
            ("recompiled", env.register(recompiled.as_slice(), ())),
        ];
        let stellar = Address::generate(&env);
        let a = Asset::Stellar(stellar.clone());
        let b = Asset::Other(symbol_short!("XLM"));
        for (_, id) in &sides {
            env.as_contract(id, || {
                let st = env.storage().instance();
                st.set(&stellar, &3u32);
                st.set(&symbol_short!("XLM"), &7u32);
                st.set(
                    &soroban_sdk::String::from_str(&env, "resolution"),
                    &resolution,
                );
                st.set(
                    &soroban_sdk::String::from_str(&env, "last_timestamp"),
                    &last,
                );
                for (source, index, ts) in stored {
                    env.storage().temporary().set(
                        &price_key(*source, *index, *ts),
                        &PriceData {
                            price: (*ts as i128) * 7 - 1000 + *source as i128,
                            timestamp: *ts,
                        },
                    );
                }
            });
        }
        // Each call, with the number of prices the walk reads for it.
        let mut calls: Vec<(&str, SVec<Val>)> = Vec::new();
        let mut expected = 0;
        for (asset, index) in [(&a, 3u32), (&b, 7)] {
            for records in [0u32, 1, 3, 6, 20, 25] {
                calls.push((
                    "prices",
                    vec![&env, asset.into_val(&env), records.into_val(&env)],
                ));
                expected += walk(last, resolution, stored, 0, index, records);
                for source in [0u32, 5, 9] {
                    calls.push((
                        "prices_by_source",
                        vec![
                            &env,
                            source.into_val(&env),
                            asset.into_val(&env),
                            records.into_val(&env),
                        ],
                    ));
                    expected += walk(last, resolution, stored, source, index, records);
                }
            }
        }
        let mut found = [0usize; 2];
        for (name, args) in &calls {
            let f = Symbol::new(&env, name);
            let outcomes: Vec<String> = sides
                .iter()
                .zip(found.iter_mut())
                .map(|((_, id), found)| {
                    match env.try_invoke_contract::<Option<SVec<PriceData>>, soroban_sdk::Error>(
                        id,
                        &f,
                        args.clone(),
                    ) {
                        Ok(Ok(v)) => {
                            *found += v.as_ref().map_or(0, |v| v.len() as usize);
                            format!("{v:?}")
                        }
                        _ => "fails".to_string(),
                    }
                })
                .collect();
            // Every asset is indexed and every history is valid: no call fails.
            assert_ne!(
                outcomes[0], "fails",
                "{name}{args:?} (last {last}, resolution {resolution}) fails"
            );
            assert_eq!(
                outcomes[0], outcomes[1],
                "{name}{args:?} (last {last}, resolution {resolution}): original {} / recompiled {}",
                outcomes[0], outcomes[1]
            );
        }
        // Each side read every price the walk reaches, in this history: the
        // gap, the stop before 0 and the cap of 20 are each counted here.
        assert_eq!(
            found, [expected; 2],
            "prices read (last {last}, resolution {resolution})"
        );
        assert_eq!(
            expected > 0,
            !stored.is_empty(),
            "history {last} reads a price"
        );
    }
}

/// How many stored prices lightecho's walk reads: from `last` back by
/// `resolution`, at most `min(records, 20)` steps, stopping before a step
/// would go below 0; nothing when no price was ever published (`last` 0).
fn walk(
    last: u64,
    resolution: u32,
    stored: &[(u32, u32, u64)],
    source: u32,
    index: u32,
    records: u32,
) -> usize {
    if last == 0 {
        return 0;
    }
    let (mut steps, mut ts, mut read) = (records.min(20), last, 0);
    while steps > 0 {
        read += usize::from(stored.contains(&(source, index, ts)));
        if ts < u64::from(resolution) {
            break;
        }
        steps -= 1;
        ts -= u64::from(resolution);
    }
    read
}

/// Issue #73: lightecho's `get_asset_as_u32`, `price` and `price_by_source`
/// (an asset's index read from instance storage, then a `PriceData` read
/// from temporary storage under a `u128` key) return what the original
/// returns, for both `Asset` variants, an asset without an index, a missing
/// price and a nonzero source.
#[test]
fn lightecho_price_reads_match_the_original() {
    if std::env::var("SOROBAN_RET_EQUIV").as_deref() != Ok("1") {
        eprintln!("skipping: set SOROBAN_RET_EQUIV=1 to recompile and run");
        return;
    }
    let original: &[u8] = include_bytes!("../../../benchmark-data/mainnet/lightecho-CDOR3QD2.wasm");
    let src = soroban_ret::decompile(original).expect("lightecho decompiles");
    let names = [
        "get_asset_as_u32",
        "price",
        "price_by_source",
        "lastprice",
        "lastprice_by_source",
    ];
    let recompiled = soroban_ret_equiv::recompile_to_wasm(&cut_down(&src, &names))
        .expect("the recovered functions recompile");

    let env = Env::new_with_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    let sides = [
        ("original", env.register(original, ())),
        ("recompiled", env.register(recompiled.as_slice(), ())),
    ];

    let stellar = Address::generate(&env);
    let unindexed = Address::generate(&env);
    let a = Asset::Stellar(stellar.clone());
    let b = Asset::Other(symbol_short!("XLM"));
    let c = Asset::Stellar(unindexed);
    let prices = [
        (
            0u32,
            3u32,
            100u64,
            PriceData {
                price: -5,
                timestamp: 100,
            },
        ),
        (
            0,
            7,
            200,
            PriceData {
                price: i128::MAX,
                timestamp: 200,
            },
        ),
        (
            5,
            3,
            100,
            PriceData {
                price: 42,
                timestamp: 100,
            },
        ),
        // A price too large for the small `i128` encoding, and a timestamp
        // too large for the small `u64` one.
        (
            5,
            7,
            300,
            PriceData {
                price: 1 << 100,
                timestamp: u64::MAX,
            },
        ),
        // Under the largest timestamp, which `last_timestamp` is set to
        // below: its `Val` is an object, the decoder's other branch.
        (
            0,
            3,
            u64::MAX,
            PriceData {
                price: 7,
                timestamp: u64::MAX,
            },
        ),
    ];
    for (_, id) in &sides {
        env.as_contract(id, || {
            env.storage().instance().set(&stellar, &3u32);
            env.storage().instance().set(&symbol_short!("XLM"), &7u32);
            for (source, index, ts, p) in &prices {
                env.storage()
                    .temporary()
                    .set(&price_key(*source, *index, *ts), p);
            }
        });
    }

    // `lastprice*` read the price at the stored `last_timestamp`: first
    // without one (both trap), then at 100 (a small `u64` `Val`), at
    // `u64::MAX` (an object `Val`), and finally holding a `u32`, which the
    // `u64` decode rejects (both trap).
    let mut calls: Vec<(&str, SVec<Val>)> = Vec::new();
    let last = |calls: &mut Vec<(&str, SVec<Val>)>| {
        for asset in [&a, &b, &c] {
            calls.push(("lastprice", vec![&env, asset.into_val(&env)]));
            for source in [0u32, 5] {
                calls.push((
                    "lastprice_by_source",
                    vec![&env, source.into_val(&env), asset.into_val(&env)],
                ));
            }
        }
    };
    last(&mut calls);
    for asset in [&a, &b, &c] {
        calls.push(("get_asset_as_u32", vec![&env, asset.into_val(&env)]));
        for ts in [100u64, 200, 300, u64::MAX] {
            calls.push(("price", vec![&env, asset.into_val(&env), ts.into_val(&env)]));
            for source in [0u32, 5] {
                calls.push((
                    "price_by_source",
                    vec![
                        &env,
                        source.into_val(&env),
                        asset.into_val(&env),
                        ts.into_val(&env),
                    ],
                ));
            }
        }
    }

    let mut found = 0;
    let compared = calls.len();
    run(&env, &sides, &calls, &mut found);
    let last_ts = soroban_sdk::String::from_str(&env, "last_timestamp");
    let stored: [Val; 3] = [
        100u64.into_val(&env),
        u64::MAX.into_val(&env),
        7u32.into_val(&env),
    ];
    for value in stored {
        for (_, id) in &sides {
            env.as_contract(id, || env.storage().instance().set(&last_ts, &value));
        }
        let mut again = Vec::new();
        last(&mut again);
        run(&env, &sides, &again, &mut found);
    }
    // Both sides found every stored price the calls ask for: 8 from the
    // `price*` calls; at timestamp 100 `lastprice(a)` and
    // `lastprice_by_source(0 | 5, a)`; at `u64::MAX` `lastprice(a)` and
    // `lastprice_by_source(0, a)`; none from the `u32`.
    assert_eq!(
        found,
        2 * (8 + 3 + 2),
        "stored prices read over {compared} calls"
    );
}

/// Call each of `calls` on both sides and require the same typed outcome;
/// count the `Some` prices read into `found`.
fn run(env: &Env, sides: &[(&str, Address)], calls: &[(&str, SVec<Val>)], found: &mut usize) {
    for (name, args) in calls {
        let f = Symbol::new(env, name);
        let outcomes: Vec<String> = sides
            .iter()
            .map(|(_, id)| {
                if *name == "get_asset_as_u32" {
                    let r = env.try_invoke_contract::<Option<u32>, soroban_sdk::Error>(
                        id,
                        &f,
                        args.clone(),
                    );
                    match r {
                        Ok(Ok(v)) => format!("{v:?}"),
                        _ => "fails".to_string(),
                    }
                } else {
                    let r = env.try_invoke_contract::<Option<PriceData>, soroban_sdk::Error>(
                        id,
                        &f,
                        args.clone(),
                    );
                    match r {
                        Ok(Ok(v)) => {
                            *found += usize::from(v.is_some());
                            format!("{v:?}")
                        }
                        _ => "fails".to_string(),
                    }
                }
            })
            .collect();
        assert_eq!(
            outcomes[0], outcomes[1],
            "{name}{args:?}: original {} / recompiled {}",
            outcomes[0], outcomes[1]
        );
    }
}
