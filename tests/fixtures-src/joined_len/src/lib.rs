#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol, Vec};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// With more than one item, a plain panic unless the flag is set. Then the name is stored.
    pub fn store_past_one(env: Env, items: Vec<u32>, enabled: bool, name: Symbol) {
        if items.len() > 1 {
            if !enabled {
                panic!()
            }
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
