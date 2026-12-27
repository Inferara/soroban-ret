#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless the flag is set, then the amount stored.
    pub fn store_enabled(env: Env, enabled: bool, amount: u64) {
        if !enabled {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &amount);
    }

    /// The same store with no check in front of it.
    pub fn store_any(env: Env, amount: u64) {
        env.storage().persistent().set(&symbol_short!("k"), &amount);
    }
}
