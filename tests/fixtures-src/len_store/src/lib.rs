#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env, Vec};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic unless the list holds five items, then the amount
    /// stored.
    pub fn store_for_five(env: Env, who: Address, items: Vec<u32>, amount: i128) {
        who.require_auth();
        if items.len() != 5 {
            panic!()
        }
        env.storage().persistent().set(&who, &amount);
    }
}
