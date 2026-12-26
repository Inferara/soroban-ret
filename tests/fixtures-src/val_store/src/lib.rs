#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env, TryFromVal, Val};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless the tagged value is a `u32`, then the amount
    /// stored.
    pub fn store_tagged(env: Env, who: Address, tag: Val, amount: i128) {
        who.require_auth();
        if u32::try_from_val(&env, &tag).is_err() {
            panic!()
        }
        env.storage().persistent().set(&who, &amount);
    }
}
