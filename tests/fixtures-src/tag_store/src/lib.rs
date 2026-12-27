#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, TryFromVal, Val};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless `tag` is a `u32`, then the amount stored.
    pub fn store_for_u32(env: Env, tag: Val, amount: u128) {
        if u32::try_from_val(&env, &tag).is_err() {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &amount);
    }
}
