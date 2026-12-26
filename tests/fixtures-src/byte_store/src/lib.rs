#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Bytes, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless the payload starts with the version byte 5,
    /// then the amount stored.
    pub fn store_versioned(env: Env, who: Address, payload: Bytes, amount: i128) {
        who.require_auth();
        if payload.get_unchecked(0) != 5 {
            panic!()
        }
        env.storage().persistent().set(&who, &amount);
    }
}
