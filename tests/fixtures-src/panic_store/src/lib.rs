#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic on a bad amount, then the amount stored.
    pub fn store_positive(env: Env, who: Address, amount: i128) {
        who.require_auth();
        if amount <= 0 {
            panic!()
        }
        env.storage().persistent().set(&who, &amount);
    }
}
