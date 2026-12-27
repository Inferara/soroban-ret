#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env, TryFromVal, Val};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless `count` is a `u32` and `owner` an `Address`,
    /// then the amount stored.
    pub fn store_checked(env: Env, count: Val, owner: Val, amount: i128) {
        if u32::try_from_val(&env, &count).is_err() || Address::try_from_val(&env, &owner).is_err()
        {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &amount);
    }
}
