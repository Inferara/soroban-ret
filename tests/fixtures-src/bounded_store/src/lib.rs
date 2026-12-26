#![no_std]
use soroban_sdk::{contract, contracterror, contractimpl, panic_with_error, Address, Env};

#[contract]
pub struct Contract;

#[contracterror]
#[derive(Debug, PartialEq)]
pub enum Error {
    NotPositive = 1,
    TooBig = 2,
}

#[contractimpl]
impl Contract {
    /// An amount in `1..=1000`, stored.
    pub fn store_bounded(env: Env, who: Address, amount: i128) {
        who.require_auth();
        if amount <= 0 {
            panic_with_error!(&env, Error::NotPositive);
        }
        if amount > 1000 {
            panic_with_error!(&env, Error::TooBig);
        }
        env.storage().persistent().set(&who, &amount);
    }
}
