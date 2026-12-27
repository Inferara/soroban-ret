#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A plain panic while the stored flag is set, then the amount stored.
    pub fn store_unfrozen(env: Env, who: Address, amount: i128) {
        who.require_auth();
        let frozen: bool = env
            .storage()
            .persistent()
            .get(&symbol_short!("fz"))
            .unwrap_or(false);
        if frozen {
            panic!()
        }
        env.storage().persistent().set(&who, &amount);
    }
}
