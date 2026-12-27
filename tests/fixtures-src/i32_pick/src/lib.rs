#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// Two is stored at one, three otherwise.
    pub fn store_pick(env: Env, i: i32) {
        env.storage()
            .persistent()
            .set(&symbol_short!("i"), &(if i == 1 { 2u32 } else { 3u32 }));
    }
}
