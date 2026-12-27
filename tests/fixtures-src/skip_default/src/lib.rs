#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// Below two, the stored number or 4 is copied. Then the name is stored.
    pub fn copy_below_two(env: Env, n: u32, name: Symbol) {
        if n < 2 {
            let x: u32 = env.storage().persistent().get(&symbol_short!("x")).unwrap_or(4);
            env.storage().temporary().set(&symbol_short!("t"), &x);
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
