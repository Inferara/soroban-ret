#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol, Vec};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless there are five items, then the name stored.
    pub fn store_for_five(env: Env, items: Vec<u32>, name: Symbol) {
        if items.len() != 5 {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
