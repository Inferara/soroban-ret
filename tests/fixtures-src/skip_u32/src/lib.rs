#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol, Vec};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// Past one, a plain panic unless there are three items. Then the name is stored.
    pub fn store_past_one(env: Env, n: u32, items: Vec<u32>, name: Symbol) {
        if n > 1 {
            if items.len() != 3 {
                panic!()
            }
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
