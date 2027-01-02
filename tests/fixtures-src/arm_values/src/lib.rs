#![no_std]
#![allow(deprecated)]
use soroban_sdk::{
    contract, contractimpl, contracttype, symbol_short, vec, Address, Env, IntoVal, Symbol, Val,
    Vec,
};
const W: Symbol = symbol_short!("w");
const X: Symbol = symbol_short!("x");
const Z: Symbol = symbol_short!("z");
fn put(env: &Env, key: &Symbol, v: u32) {
    env.storage().persistent().set(key, &v);
}
fn has(env: &Env, key: &Symbol) -> bool {
    env.storage().persistent().has(key)
}
#[contracttype]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

#[contracttype]
pub enum Key {
    A(u32),
    B(Symbol),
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
    pub fn field(env: Env, n: u32) -> Pair {
        let a: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            7
        } else {
            put(&env, &W, 2);
            8
        };
        Pair { a, b: n }
    }
    pub fn argument(env: Env, c: Address) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            7
        } else {
            put(&env, &W, 2);
            8
        };
        env.invoke_contract::<()>(&c, &symbol_short!("f"), vec![&env, v.into_val(&env)]);
    }
    pub fn two_uses(env: Env) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            7
        } else {
            put(&env, &W, 2);
            9
        };
        env.storage().persistent().set(&Z, &v);
        env.storage().persistent().set(&X, &(v as u64));
    }
    pub fn max64(env: Env) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            u32::MAX
        } else {
            put(&env, &W, 2);
            5
        };
        env.storage().persistent().set(&Z, &(v as u64));
    }
    pub fn flag64(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            (n > 5) as u32
        };
        env.storage().persistent().set(&Z, &(v as u64));
    }
    pub fn arg64(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            7
        } else {
            put(&env, &W, 2);
            n
        };
        env.storage().persistent().set(&Z, &(v as u64));
    }
    pub fn sarg64(env: Env, n: i32) {
        let v: i32 = if has(&env, &W) {
            put(&env, &X, 1);
            -7
        } else {
            put(&env, &W, 2);
            n
        };
        env.storage().persistent().set(&Z, &(v as i64));
    }
    pub fn bits64(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            4000000000
        } else {
            put(&env, &W, 2);
            n
        };
        env.storage().persistent().set(&Z, &(v as i32 as i64));
    }
    pub fn u64to128(env: Env, t: u64) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            100
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &(v as i128));
    }
    pub fn length(env: Env, m: Vec<u32>) -> u32 {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            7
        } else {
            put(&env, &W, 2);
            m.len()
        };
        env.storage().persistent().set(&Z, &(v as u64));
        v
    }
    pub fn in_key(env: Env, n: u32) {
        let v: u32 = if has(&env, &W) {
            put(&env, &X, 1);
            0
        } else {
            put(&env, &W, 2);
            3
        };
        env.storage().persistent().set(&Key::A(v), &n);
    }

    pub fn mixed(env: Env, t: u64, n: u32) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            t
        } else {
            put(&env, &W, 2);
            n as u64
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn mixed_time(env: Env, n: u32) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            n as u64
        } else {
            put(&env, &W, 2);
            env.ledger().timestamp()
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn mixed_rev(env: Env, n: u32, t: u64) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            n as u64
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn signed(env: Env, n: i32, t: i64) {
        let v: i64 = if has(&env, &W) {
            put(&env, &X, 1);
            n as i64
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn signed_rev(env: Env, n: i32, t: i64) {
        let v: i64 = if has(&env, &W) {
            put(&env, &X, 1);
            t
        } else {
            put(&env, &W, 2);
            n as i64
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn unfit(env: Env, n: i32, t: u64) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            n as u64
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn sum_narrow(env: Env, n: u32, t: u64) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            n as u64 + 1
        } else {
            put(&env, &W, 2);
            t
        };
        env.storage().persistent().set(&Z, &v);
    }
    pub fn sum_wide(env: Env, n: u32, t: u64) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            t + 1
        } else {
            put(&env, &W, 2);
            n as u64
        };
        env.storage().persistent().set(&Z, &v);
    }

    /// A second caller keeps the decoder of the time a function.
    pub fn time_rev(env: Env, n: u32) {
        let v: u64 = if has(&env, &W) {
            put(&env, &X, 1);
            env.ledger().timestamp()
        } else {
            put(&env, &W, 2);
            n as u64
        };
        env.storage().persistent().set(&Z, &v);
    }
}
