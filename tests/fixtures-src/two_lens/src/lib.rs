#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol, Vec};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless the two lists are as long as each other. Then the name is stored.
    pub fn store_matched(env: Env, a: Vec<u32>, b: Vec<u32>, name: Symbol) {
        if a.len() != b.len() {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
