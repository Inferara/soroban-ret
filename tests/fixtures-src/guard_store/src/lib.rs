#![no_std]
use soroban_sdk::{contract, contracterror, contractimpl, panic_with_error, Address, Env};

#[contract]
pub struct Contract;

#[contracterror]
#[derive(Debug, PartialEq)]
pub enum Error {
    NotPositive = 1,
}

#[contractimpl]
impl Contract {
    /// A contract error on a bad amount, then the amount stored.
    pub fn store_positive(env: Env, who: Address, amount: i128) {
        who.require_auth();
        if amount <= 0 {
            panic_with_error!(&env, Error::NotPositive);
        }
        env.storage().persistent().set(&who, &amount);
    }
}
