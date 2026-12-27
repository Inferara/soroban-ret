#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, MuxedAddress};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic when the address carries an id, then the amount
    /// stored.
    pub fn store_plain(env: Env, who: MuxedAddress, amount: i128) {
        if who.id().is_some() {
            panic!()
        }
        env.storage().persistent().set(&symbol_short!("k"), &amount);
    }
}
