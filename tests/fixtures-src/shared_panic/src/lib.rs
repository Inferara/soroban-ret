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

    /// A plain panic when `n` is above three and the list is not five long. Then the name is
    /// stored.
    pub fn store_past_three(env: Env, n: u32, items: Vec<u32>, name: Symbol) {
        if n > 3 {
            if items.len() != 5 {
                panic!()
            }
        }
        env.storage().persistent().set(&symbol_short!("j"), &name);
    }
}
