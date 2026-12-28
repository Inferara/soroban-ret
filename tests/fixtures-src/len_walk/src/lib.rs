#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env, Symbol, Vec};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic on a path of fewer than two, or with two neighbours the same. Then the
    /// name is stored.
    pub fn store_distinct(env: Env, path: Vec<Address>, name: Symbol) {
        if path.len() < 2 {
            panic!()
        }
        for i in 0..path.len() - 1 {
            let x = path.get(i).unwrap();
            let y = path.get(i + 1).unwrap();
            if x == y {
                panic!()
            }
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
