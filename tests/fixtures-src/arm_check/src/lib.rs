#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// With `n` of 3 an entry is removed; with any other, a plain panic
    /// unless the flag is set. Then the amount is stored.
    pub fn store_checked(env: Env, n: u32, enabled: bool, amount: u64) {
        if n == 3 {
            env.storage().temporary().remove(&symbol_short!("t"));
        } else {
            if !enabled {
                panic!()
            }
        }
        env.storage().persistent().set(&symbol_short!("k"), &amount);
    }
}
