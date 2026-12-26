#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless the flag is set, then the name stored.
    pub fn store_named(env: Env, enabled: bool, name: Symbol) {
        if !enabled {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
