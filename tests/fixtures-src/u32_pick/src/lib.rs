#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// Two is stored past one, three otherwise.
    pub fn store_pick(env: Env, n: u32) {
        env.storage()
            .persistent()
            .set(&symbol_short!("i"), &(if n > 1 { 2u32 } else { 3u32 }));
    }
}
