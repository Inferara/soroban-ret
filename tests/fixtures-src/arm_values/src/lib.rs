#![no_std]
#![allow(deprecated)]
use soroban_sdk::{contract, contractimpl, symbol_short, Env, Symbol, Val, Vec};
const W: Symbol = symbol_short!("w");
const X: Symbol = symbol_short!("x");
const Z: Symbol = symbol_short!("z");
fn put(env: &Env, key: &Symbol, v: u32) {
    env.storage().persistent().set(key, &v);
}
fn has(env: &Env, key: &Symbol) -> bool {
    env.storage().persistent().has(key)
}
#[contract]
pub struct Values;
#[contractimpl]
impl Values {
    pub fn i128s(env: Env) {
        let v: i128 = if has(&env, &W) {
            put(&env, &X, 1);
            100
        } else {
            put(&env, &W, 2);
            200
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn i32s(env: Env) {
        let v: i32 = if has(&env, &W) {
            put(&env, &X, 1);
            -3
        } else {
            put(&env, &W, 2);
            9
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn syms(env: Env) {
        let v: Symbol = if has(&env, &W) {
            put(&env, &X, 1);
            symbol_short!("red")
        } else {
            put(&env, &W, 2);
            symbol_short!("blue")
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn u64s(env: Env, t: u64) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            3600
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn u64c(env: Env) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            3600
        } else {
            put(&env, &W, 2);
            7200
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn i64s(env: Env) {
        let v: i64 = if has(&env, &W) {
            put(&env, &X, 1);
            -5
        } else {
            put(&env, &W, 2);
            6
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn u128s(env: Env) {
        let v: u128 = if has(&env, &W) {
            put(&env, &X, 1);
            100
        } else {
            put(&env, &W, 2);
            200
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn bools(env: Env) {
        let v: bool = if has(&env, &W) {
            put(&env, &X, 1);
            true
        } else {
            put(&env, &W, 2);
            false
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn zero(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            n
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn zeros(env: Env) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            1
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn flag_num(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            (n > 5) as u32
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn flag_one(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            (n > 5) as u32
        } else {
            put(&env, &W, 2);
            1
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn flag_bool(env: Env, n: u32) {
        let v: bool = if has(&env, &W) {
            put(&env, &X, 1);
            false
        } else {
            put(&env, &W, 2);
            n > 5
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn i128p(env: Env, t: i128) {
        let v: i128 = if has(&env, &W) {
            put(&env, &X, 1);
            100
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn big(env: Env) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            72057594037927936
        } else {
            put(&env, &W, 2);
            5
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn u32max(env: Env) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            u32::MAX
        } else {
            put(&env, &W, 2);
            0
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn index(env: Env, m: Vec<Val>, n: u32) -> Val {
        m.get_unchecked(if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            n
        })
    }
    pub fn pick3(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            if n > 5 {
                0
            } else {
                3
            }
        } else {
            put(&env, &W, 2);
            n
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn both(env: Env, n: u32) -> u32 {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            4
        } else {
            put(&env, &W, 2);
            5
        };
        env.storage().persistent().set(&Z, &v);
        v + n
    }
    pub fn event(env: Env) {
        let v: i128 = if has(&env, &W) {
            put(&env, &X, 1);
            1
        } else {
            put(&env, &W, 2);
            -1
        };
        env.events().publish((symbol_short!("e"),), v);
    }
    pub fn tuple(env: Env) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            1
        } else {
            put(&env, &W, 2);
            0
        };
        env.storage().persistent().set(&Z, &(v, 9u32));
    }
    pub fn ret_sym(env: Env) -> Symbol {
        if has(&env, &W) {
            put(&env, &X, 1);
            symbol_short!("red")
        } else {
            put(&env, &W, 2);
            symbol_short!("blue")
        }
    }
    pub fn ret_i128(env: Env) -> i128 {
        if has(&env, &W) {
            put(&env, &X, 1);
            100
        } else {
            put(&env, &W, 2);
            -200
        }
    }
    pub fn ret_bool(env: Env, n: u32) -> bool {
        if has(&env, &W) {
            put(&env, &X, 1);
            true
        } else {
            put(&env, &W, 2);
            n > 7
        }
    }
    pub fn ret_i128p(env: Env, t: i128) -> i128 {
        if has(&env, &W) {
            put(&env, &X, 1);
            100
        } else {
            put(&env, &W, 2);
            t
        }
    }
    pub fn ret_u64(env: Env, t: u64) -> u64 {
        if has(&env, &W) {
            put(&env, &X, 1);
            11
        } else {
            put(&env, &W, 2);
            t
        }
    }
    pub fn ret_u32(env: Env, t: u32) -> u32 {
        if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            t
        }
    }
    pub fn nested(env: Env, t: u32) -> i32 {
        let v = if has(&env, &W) {
            put(&env, &X, 1);
            if t > 4 {
                put(&env, &Z, 1);
                -4
            } else {
                put(&env, &Z, 2);
                7
            }
        } else {
            put(&env, &W, 2);
            0
        };
        env.storage().persistent().set(&X, &v);
        v
    }
}
