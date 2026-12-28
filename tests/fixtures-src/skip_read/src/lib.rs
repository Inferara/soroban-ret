#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// Past one, the stored symbol is copied. Then the name is stored.
    pub fn copy_past_one(env: Env, n: u32, name: Symbol) {
        if n > 1 {
            let x: Symbol = env.storage().persistent().get(&symbol_short!("x")).unwrap();
            env.storage().temporary().set(&symbol_short!("t"), &x);
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
