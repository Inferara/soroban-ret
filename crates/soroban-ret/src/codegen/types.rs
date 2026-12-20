use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use stellar_xdr::{
    ScSpecEventV0, ScSpecTypeDef, ScSpecUdtEnumV0, ScSpecUdtErrorEnumV0, ScSpecUdtStructV0,
    ScSpecUdtUnionV0,
};

use crate::ir::high_level_ir::CryptoUsage;

// soroban-spec-rust 30 made its per-type generators crate-private: the only
// public entry points generate a whole contract client from a whole spec, and
// they validate that every referenced type is defined in the slice they are
// given, so they cannot generate one type at a time. The generators below
// mirror soroban-spec-rust 30.0.0's `types.rs` (Apache-2.0) and return an
// empty token stream where upstream returns an error (an identifier that is
// not valid Rust), which is what `unwrap_or_default()` on the old public API
// did.
//
// Two upstream changes between 26 and 30 carry over:
// - a type whose spec names a `lib` is generated in full, where 26 emitted
//   `type X = ::lib::X;`, a path the decompiled crate cannot resolve;
// - an event records its `data_format`. 26 dropped it, so a `vec` or
//   `single-value` event was rendered as a `map` one. The format is written
//   out only when it is not `map`, the `#[contractevent]` default, so map
//   events render exactly as before.

fn spec_ident<const N: u32>(name: &stellar_xdr::StringM<N>) -> Option<proc_macro2::Ident> {
    let s = name.to_utf8_string().ok()?;
    syn::parse_str::<proc_macro2::Ident>(&s).ok()
}

fn upstream_type_ident(spec: &ScSpecTypeDef) -> Option<TokenStream> {
    Some(match spec {
        ScSpecTypeDef::U64 => quote! { u64 },
        ScSpecTypeDef::I64 => quote! { i64 },
        ScSpecTypeDef::U32 => quote! { u32 },
        ScSpecTypeDef::I32 => quote! { i32 },
        ScSpecTypeDef::U128 => quote! { u128 },
        ScSpecTypeDef::I128 => quote! { i128 },
        ScSpecTypeDef::Bool => quote! { bool },
        ScSpecTypeDef::Void => quote! { () },
        ScSpecTypeDef::Udt(u) => {
            let ident = spec_ident(&u.name)?;
            quote! { #ident }
        }
        // Every other kind is rendered by `generate_type_ident` itself.
        other => generate_type_ident(other),
    })
}

/// Field/variant type as the upstream generator writes it (SDK types
/// `soroban_sdk::`-qualified, which `strip_export_false` then unqualifies).
fn field_type(spec: &ScSpecTypeDef) -> Option<TokenStream> {
    upstream_type_ident(spec)
}

fn struct_tokens(spec: &ScSpecUdtStructV0) -> Option<TokenStream> {
    let ident = spec_ident(&spec.name)?;
    let all_numeric = spec.fields.iter().all(|f| {
        f.name
            .to_utf8_string()
            .is_ok_and(|n| n.parse::<usize>().is_ok())
    });
    if spec.fields.iter().any(|f| f.name.to_utf8_string().is_err()) {
        return None;
    }
    if all_numeric {
        let fields = spec
            .fields
            .iter()
            .map(|f| {
                let t = field_type(&f.type_)?;
                Some(quote! { pub #t })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(quote! {
            #[soroban_sdk::contracttype]
            #[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
            pub struct #ident ( #(#fields),* );
        })
    } else {
        let fields = spec
            .fields
            .iter()
            .map(|f| {
                let f_ident = spec_ident(&f.name)?;
                let t = field_type(&f.type_)?;
                Some(quote! { pub #f_ident: #t })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(quote! {
            #[soroban_sdk::contracttype]
            #[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
            pub struct #ident { #(#fields,)* }
        })
    }
}

fn union_tokens(spec: &ScSpecUdtUnionV0) -> Option<TokenStream> {
    use stellar_xdr::ScSpecUdtUnionCaseV0;
    let ident = spec_ident(&spec.name)?;
    let variants = spec
        .cases
        .iter()
        .map(|c| match c {
            ScSpecUdtUnionCaseV0::VoidV0(v) => {
                let v_ident = spec_ident(&v.name)?;
                Some(quote! { #v_ident })
            }
            ScSpecUdtUnionCaseV0::TupleV0(t) => {
                let v_ident = spec_ident(&t.name)?;
                let v_type = t.type_.iter().map(field_type).collect::<Option<Vec<_>>>()?;
                Some(quote! { #v_ident ( #(#v_type),* ) })
            }
        })
        .collect::<Option<Vec<_>>>()?;
    Some(quote! {
        #[soroban_sdk::contracttype]
        #[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
        pub enum #ident { #(#variants,)* }
    })
}

fn int_enum_variants<'a>(
    cases: impl Iterator<Item = (&'a stellar_xdr::StringM<60>, u32)>,
) -> Option<Vec<TokenStream>> {
    cases
        .map(|(name, value)| {
            let v_ident = spec_ident(name)?;
            let v_value = proc_macro2::Literal::u32_unsuffixed(value);
            Some(quote! { #v_ident = #v_value })
        })
        .collect()
}

fn enum_tokens(spec: &ScSpecUdtEnumV0) -> Option<TokenStream> {
    let ident = spec_ident(&spec.name)?;
    let variants = int_enum_variants(spec.cases.iter().map(|c| (&c.name, c.value)))?;
    Some(quote! {
        #[soroban_sdk::contracttype]
        #[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
        pub enum #ident { #(#variants,)* }
    })
}

fn error_enum_tokens(spec: &ScSpecUdtErrorEnumV0) -> Option<TokenStream> {
    let ident = spec_ident(&spec.name)?;
    let variants = int_enum_variants(spec.cases.iter().map(|c| (&c.name, c.value)))?;
    Some(quote! {
        #[soroban_sdk::contracterror]
        #[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
        pub enum #ident { #(#variants,)* }
    })
}

fn event_tokens(spec: &ScSpecEventV0, packing: MapEventPacking) -> Option<TokenStream> {
    use stellar_xdr::{ScSpecEventDataFormat, ScSpecEventParamLocationV0};
    let ident = spec_ident(&spec.name)?;
    let topics = spec.prefix_topics.iter().map(|t| t.to_string());
    // A data field that can hold void is the only one the packing changes.
    let has_voidable_data = spec.params.iter().any(|p| {
        p.location == ScSpecEventParamLocationV0::Data
            && matches!(p.type_, ScSpecTypeDef::Option(_) | ScSpecTypeDef::Void)
    });
    let mut doc = quote! {};
    let data_format = match spec.data_format {
        ScSpecEventDataFormat::Map => match packing {
            // The generated source targets SDK 30, where a map event is
            // sparse unless declared otherwise.
            MapEventPacking::Full => quote! { , sparse = false },
            MapEventPacking::Sparse => quote! {},
            MapEventPacking::Unknown => {
                if has_voidable_data {
                    doc = quote! {
                        #[doc = " soroban-ret: not recovered whether this event leaves a `None` field out of its data (the SDK 28+ default, used here) or writes it (`sparse = false`). The contract has a sparse map event, and more than one map event."]
                    };
                }
                quote! {}
            }
        },
        ScSpecEventDataFormat::Vec => quote! { , data_format = "vec" },
        ScSpecEventDataFormat::SingleValue => quote! { , data_format = "single-value" },
    };
    let fields = spec
        .params
        .iter()
        .map(|p| {
            let p_ident = spec_ident(&p.name)?;
            let p_type = field_type(&p.type_)?;
            Some(match p.location {
                ScSpecEventParamLocationV0::TopicList => quote! {
                    #[topic]
                    pub #p_ident: #p_type
                },
                ScSpecEventParamLocationV0::Data => quote! {
                    pub #p_ident: #p_type
                },
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(quote! {
        #doc
        #[soroban_sdk::contractevent(topics = [#(#topics,)*] #data_format)]
        #[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
        pub struct #ident { #(#fields,)* }
    })
}

/// Generate a struct type definition, stripping the `soroban_sdk::` paths.
pub fn generate_struct(spec: &ScSpecUdtStructV0) -> TokenStream {
    strip_export_false(struct_tokens(spec).unwrap_or_default())
}

/// Generate a struct this contract decodes but its spec does not declare
/// (issue #66): its name is a placeholder, so it is documented as one. It is
/// a plain `#[contracttype]`: SDK 30 rejects `export = false` and exports a
/// type only when it is reachable from the contract boundary, which a type
/// that is only decoded from a call is not.
pub fn generate_placeholder_struct(spec: &ScSpecUdtStructV0, doc: &str) -> TokenStream {
    let tokens = generate_struct(spec);
    let source = tokens.to_string();
    let Some(at) = source.find("# [contracttype]") else {
        return tokens;
    };
    let doc = proc_macro2::Literal::string(doc).to_string();
    let source = format!(
        "# [doc = {doc}] # [contracttype]{}",
        &source[at + "# [contracttype]".len()..]
    );
    source.parse().unwrap_or(tokens)
}

/// Generate a union (complex enum) type definition
pub fn generate_union(spec: &ScSpecUdtUnionV0) -> TokenStream {
    strip_export_false(union_tokens(spec).unwrap_or_default())
}

/// Generate an integer enum type definition
pub fn generate_enum(spec: &ScSpecUdtEnumV0) -> TokenStream {
    strip_export_false(enum_tokens(spec).unwrap_or_default())
}

/// Generate an error enum type definition
pub fn generate_error_enum(spec: &ScSpecUdtErrorEnumV0) -> TokenStream {
    strip_export_false(error_enum_tokens(spec).unwrap_or_default())
}

/// How a contract packs the data map of its map-format `#[contractevent]`s.
///
/// soroban-sdk 28 made map events sparse by default: a field whose value is
/// void (an `Option` that is `None`) is left out of the data map, and only
/// `#[contractevent(sparse = false)]` writes every field. Events from an
/// earlier SDK always write every field. The spec does not record which; the
/// imports do: the SDK calls `sparse_map_new_from_linear_memory` for sparse
/// map events and for nothing else.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapEventPacking {
    /// Every field is written: the contract never imports the sparse map
    /// constructor (any SDK before 28, or 28+ with only `sparse = false`).
    Full,
    /// Void fields are left out: the contract imports the sparse constructor
    /// and this is its only map event.
    Sparse,
    /// The contract has a sparse map event, but more than one map event.
    Unknown,
}

impl MapEventPacking {
    /// The packing of each map event in a contract with `map_events` of them,
    /// given whether it imports `sparse_map_new_from_linear_memory`.
    pub fn for_contract(imports_sparse_map_new: bool, map_events: usize) -> Self {
        match (imports_sparse_map_new, map_events) {
            (false, _) => Self::Full,
            (true, 1) => Self::Sparse,
            (true, _) => Self::Unknown,
        }
    }
}

/// Generate an event type definition. `packing` says how the contract packs
/// map-format event data; it is ignored for vec and single-value events.
pub fn generate_event(spec: &ScSpecEventV0, packing: MapEventPacking) -> TokenStream {
    strip_export_false(event_tokens(spec, packing).unwrap_or_default())
}

/// Generate a Rust type identifier from a spec type definition.
/// Emits unqualified names for SDK types that are imported via `use soroban_sdk::{...}`.
pub fn generate_type_ident(spec: &ScSpecTypeDef) -> TokenStream {
    match spec {
        ScSpecTypeDef::Val => quote! { soroban_sdk::Val },
        ScSpecTypeDef::Symbol => quote! { Symbol },
        ScSpecTypeDef::Error => quote! { soroban_sdk::Error },
        ScSpecTypeDef::Bytes => quote! { Bytes },
        ScSpecTypeDef::Address => quote! { Address },
        ScSpecTypeDef::MuxedAddress => quote! { MuxedAddress },
        ScSpecTypeDef::String => quote! { String },
        ScSpecTypeDef::Timepoint => quote! { Timepoint },
        ScSpecTypeDef::Duration => quote! { Duration },
        ScSpecTypeDef::U256 => quote! { U256 },
        ScSpecTypeDef::I256 => quote! { I256 },
        ScSpecTypeDef::BytesN(b) => {
            let n = proc_macro2::Literal::u32_unsuffixed(b.n);
            quote! { BytesN<#n> }
        }
        ScSpecTypeDef::Vec(v) => {
            let el = generate_type_ident(&v.element_type);
            quote! { Vec<#el> }
        }
        ScSpecTypeDef::Map(m) => {
            let k = generate_type_ident(&m.key_type);
            let v = generate_type_ident(&m.value_type);
            quote! { Map<#k, #v> }
        }
        ScSpecTypeDef::Option(o) => {
            let inner = generate_type_ident(&o.value_type);
            quote! { Option<#inner> }
        }
        ScSpecTypeDef::Result(r) => {
            let ok = generate_type_ident(&r.ok_type);
            let err = generate_type_ident(&r.error_type);
            quote! { Result<#ok, #err> }
        }
        ScSpecTypeDef::Tuple(t) => {
            let elems: Vec<_> = t.value_types.iter().map(generate_type_ident).collect();
            if elems.len() == 1 {
                let elem = &elems[0];
                quote! { (#elem,) }
            } else {
                quote! { (#(#elems),*) }
            }
        }
        // Primitives, Void, Udt
        other => upstream_type_ident(other).unwrap_or_default(),
    }
}

/// Strip `export = false` and the `soroban_sdk::` path from generated attribute macros.
/// soroban-spec-rust generates `#[soroban_sdk::contracttype(export = false)]`
/// but decompiled contracts import these macros via `use soroban_sdk::{contracttype, ...}`
/// so they should appear as `#[contracttype]`, `#[contracterror]`, `#[contractevent]`.
fn strip_export_false(tokens: TokenStream) -> TokenStream {
    let source = tokens.to_string();

    // Strip export=false and soroban_sdk:: prefix in one pass (longer patterns first).
    // Handle both spacing variants that proc_macro2 may produce (with/without space before paren).
    let source = source
        .replace(
            "soroban_sdk :: contracttype (export = false)",
            "contracttype",
        )
        .replace(
            "soroban_sdk :: contracttype(export = false)",
            "contracttype",
        )
        .replace(
            "soroban_sdk :: contracterror (export = false)",
            "contracterror",
        )
        .replace(
            "soroban_sdk :: contracterror(export = false)",
            "contracterror",
        )
        // Strip remaining soroban_sdk:: prefix (cases without export=false)
        .replace("soroban_sdk :: contracttype", "contracttype")
        .replace("soroban_sdk :: contracterror", "contracterror")
        .replace("soroban_sdk :: contractevent", "contractevent")
        // Strip soroban_sdk:: from field types — these are imported via use soroban_sdk::{...}
        .replace("soroban_sdk :: ", "");

    // For events, also strip `export = false` from topic-bearing attributes
    let source = source
        .replace(", export = false)", ")")
        .replace(", export = false )", ")");

    source.parse().unwrap_or(tokens)
}

// ---------------------------------------------------------------------------
// Crypto type alias support
// ---------------------------------------------------------------------------

/// Resolve a spec type to a crypto type alias, if applicable.
fn resolve_crypto_alias(
    spec: &ScSpecTypeDef,
    crypto: &CryptoUsage,
    hint: Option<&str>,
) -> Option<TokenStream> {
    match spec {
        ScSpecTypeDef::BytesN(b) if crypto.uses_bn254 => match b.n {
            64 => Some(quote! { Bn254G1Affine }),
            128 => Some(quote! { Bn254G2Affine }),
            _ => None,
        },
        ScSpecTypeDef::BytesN(b) if crypto.uses_bls12_381 => match b.n {
            48 => Some(quote! { Bls12381Fp }),
            96 => {
                if hint.is_some_and(|h| h.to_lowercase().contains("fp2")) {
                    Some(quote! { Bls12381Fp2 })
                } else {
                    Some(quote! { Bls12381G1Affine })
                }
            }
            192 => Some(quote! { Bls12381G2Affine }),
            _ => None,
        },
        ScSpecTypeDef::U256 if crypto.uses_bn254 || crypto.uses_bls12_381 => Some(quote! { Fr }),
        _ => None,
    }
}

/// Like `generate_type_ident` but applies crypto type alias mapping.
/// Recurses into compound types (Vec, Map, Option, Result, Tuple).
pub fn generate_type_ident_crypto(
    spec: &ScSpecTypeDef,
    crypto: &CryptoUsage,
    hint: Option<&str>,
) -> TokenStream {
    // Check for direct crypto alias first
    if let Some(alias) = resolve_crypto_alias(spec, crypto, hint) {
        return alias;
    }
    // For compound types, recurse with crypto context (no hint for inner types)
    match spec {
        ScSpecTypeDef::Vec(v) => {
            let el = generate_type_ident_crypto(&v.element_type, crypto, None);
            quote! { Vec<#el> }
        }
        ScSpecTypeDef::Map(m) => {
            let k = generate_type_ident_crypto(&m.key_type, crypto, None);
            let v = generate_type_ident_crypto(&m.value_type, crypto, None);
            quote! { Map<#k, #v> }
        }
        ScSpecTypeDef::Option(o) => {
            let inner = generate_type_ident_crypto(&o.value_type, crypto, None);
            quote! { Option<#inner> }
        }
        ScSpecTypeDef::Result(r) => {
            let ok = generate_type_ident_crypto(&r.ok_type, crypto, None);
            let err = generate_type_ident_crypto(&r.error_type, crypto, None);
            quote! { Result<#ok, #err> }
        }
        ScSpecTypeDef::Tuple(t) => {
            let elems: Vec<_> = t
                .value_types
                .iter()
                .map(|ty| generate_type_ident_crypto(ty, crypto, None))
                .collect();
            if elems.len() == 1 {
                let elem = &elems[0];
                quote! { (#elem,) }
            } else {
                quote! { (#(#elems),*) }
            }
        }
        // Non-compound, non-crypto: delegate to base
        other => generate_type_ident(other),
    }
}

/// Generate a struct type definition with crypto type aliases applied to fields.
pub fn generate_struct_with_crypto(spec: &ScSpecUdtStructV0, crypto: &CryptoUsage) -> TokenStream {
    let name = format_ident!("{}", spec.name.to_utf8_string().unwrap_or_default());
    // Check if any field maps to a crypto type (which doesn't implement Ord)
    let has_unorderable_field = spec.fields.iter().any(|f| {
        let field_name_str = f.name.to_utf8_string().unwrap_or_default();
        resolve_crypto_alias(&f.type_, crypto, Some(&field_name_str)).is_some()
    });
    let fields: Vec<_> = spec
        .fields
        .iter()
        .map(|f| {
            let fname = format_ident!("{}", f.name.to_utf8_string().unwrap_or_default());
            let field_name_str = f.name.to_utf8_string().unwrap_or_default();
            let ftype = generate_type_ident_crypto(&f.type_, crypto, Some(&field_name_str));
            quote! { pub #fname: #ftype }
        })
        .collect();
    // Crypto types (Bls12381Fp, Fr, etc.) don't implement Ord/PartialOrd
    let derives = if has_unorderable_field {
        quote! { #[derive(Debug, Clone, Eq, PartialEq)] }
    } else {
        quote! { #[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)] }
    };
    quote! {
        #[contracttype]
        #derives
        pub struct #name {
            #(#fields),*
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stellar_xdr::{
        ScSpecTypeBytesN, ScSpecTypeMap, ScSpecTypeOption, ScSpecTypeResult, ScSpecTypeTuple,
        ScSpecTypeUdt, ScSpecTypeVec,
    };

    fn render(spec: &ScSpecTypeDef) -> String {
        generate_type_ident(spec).to_string().replace(' ', "")
    }

    #[test]
    fn generate_type_ident_scalars() {
        assert_eq!(render(&ScSpecTypeDef::Val), "soroban_sdk::Val");
        assert_eq!(render(&ScSpecTypeDef::Symbol), "Symbol");
        assert_eq!(render(&ScSpecTypeDef::Error), "soroban_sdk::Error");
        assert_eq!(render(&ScSpecTypeDef::Bytes), "Bytes");
        assert_eq!(render(&ScSpecTypeDef::Address), "Address");
        assert_eq!(render(&ScSpecTypeDef::MuxedAddress), "MuxedAddress");
        assert_eq!(render(&ScSpecTypeDef::String), "String");
        assert_eq!(render(&ScSpecTypeDef::Timepoint), "Timepoint");
        assert_eq!(render(&ScSpecTypeDef::Duration), "Duration");
        assert_eq!(render(&ScSpecTypeDef::U256), "U256");
        assert_eq!(render(&ScSpecTypeDef::I256), "I256");
    }

    #[test]
    fn generate_type_ident_bytesn() {
        let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 32 });
        assert_eq!(render(&t), "BytesN<32>");
        let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 64 });
        assert_eq!(render(&t), "BytesN<64>");
    }

    #[test]
    fn generate_type_ident_vec_of_u256() {
        let t = ScSpecTypeDef::Vec(Box::new(ScSpecTypeVec {
            element_type: Box::new(ScSpecTypeDef::U256),
        }));
        assert_eq!(render(&t), "Vec<U256>");
    }

    #[test]
    fn generate_type_ident_map_address_bytes() {
        let t = ScSpecTypeDef::Map(Box::new(ScSpecTypeMap {
            key_type: Box::new(ScSpecTypeDef::Address),
            value_type: Box::new(ScSpecTypeDef::Bytes),
        }));
        assert_eq!(render(&t), "Map<Address,Bytes>");
    }

    #[test]
    fn generate_type_ident_option_string() {
        let t = ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
            value_type: Box::new(ScSpecTypeDef::String),
        }));
        assert_eq!(render(&t), "Option<String>");
    }

    #[test]
    fn generate_type_ident_result_u256_error() {
        let t = ScSpecTypeDef::Result(Box::new(ScSpecTypeResult {
            ok_type: Box::new(ScSpecTypeDef::U256),
            error_type: Box::new(ScSpecTypeDef::Error),
        }));
        assert_eq!(render(&t), "Result<U256,soroban_sdk::Error>");
    }

    #[test]
    fn generate_type_ident_tuple_single_uses_trailing_comma() {
        let t = ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
            value_types: vec![ScSpecTypeDef::Address].try_into().unwrap(),
        }));
        // single-element tuple form `(T,)`
        assert_eq!(render(&t), "(Address,)");
    }

    #[test]
    fn generate_type_ident_tuple_multi() {
        let t = ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
            value_types: vec![
                ScSpecTypeDef::Address,
                ScSpecTypeDef::Bytes,
                ScSpecTypeDef::U256,
            ]
            .try_into()
            .unwrap(),
        }));
        assert_eq!(render(&t), "(Address,Bytes,U256)");
    }

    #[test]
    fn generate_type_ident_nested_vec_of_map() {
        // Vec<Map<Address, Option<U256>>>
        let inner_opt = ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
            value_type: Box::new(ScSpecTypeDef::U256),
        }));
        let inner_map = ScSpecTypeDef::Map(Box::new(ScSpecTypeMap {
            key_type: Box::new(ScSpecTypeDef::Address),
            value_type: Box::new(inner_opt),
        }));
        let outer = ScSpecTypeDef::Vec(Box::new(ScSpecTypeVec {
            element_type: Box::new(inner_map),
        }));
        assert_eq!(render(&outer), "Vec<Map<Address,Option<U256>>>");
    }

    #[test]
    fn generate_type_ident_delegates_for_udt() {
        // Udt name should appear in the output (delegates to upstream).
        let t = ScSpecTypeDef::Udt(ScSpecTypeUdt {
            name: "MyType".try_into().unwrap(),
        });
        let out = render(&t);
        assert!(out.contains("MyType"), "expected MyType in {out}");
    }

    #[test]
    fn strip_export_false_removes_contracttype_attr_with_space() {
        let input: TokenStream =
            "# [soroban_sdk :: contracttype (export = false)] pub struct Foo {}"
                .parse()
                .unwrap();
        let out = strip_export_false(input).to_string();
        assert!(
            out.contains("# [contracttype]"),
            "expected `# [contracttype]` in {out}"
        );
        assert!(!out.contains("export = false"), "stale attr in {out}");
        assert!(!out.contains("soroban_sdk ::"), "stale prefix in {out}");
    }

    #[test]
    fn strip_export_false_removes_contracterror_attr() {
        let input: TokenStream =
            "# [soroban_sdk :: contracterror (export = false)] pub enum E { A = 1 }"
                .parse()
                .unwrap();
        let out = strip_export_false(input).to_string();
        assert!(out.contains("# [contracterror]"));
        assert!(!out.contains("export = false"));
    }

    fn event_spec(format: stellar_xdr::ScSpecEventDataFormat) -> ScSpecEventV0 {
        use stellar_xdr::{ScSpecEventParamLocationV0, ScSpecEventParamV0};
        ScSpecEventV0 {
            doc: "".try_into().unwrap(),
            lib: "".try_into().unwrap(),
            name: "Transfer".try_into().unwrap(),
            prefix_topics: vec!["transfer".try_into().unwrap()].try_into().unwrap(),
            params: vec![ScSpecEventParamV0 {
                doc: "".try_into().unwrap(),
                name: "amount".try_into().unwrap(),
                type_: ScSpecTypeDef::I128,
                location: ScSpecEventParamLocationV0::Data,
            }]
            .try_into()
            .unwrap(),
            data_format: format,
        }
    }

    #[test]
    fn map_event_packing_follows_the_sparse_constructor_import() {
        use MapEventPacking::*;
        assert_eq!(MapEventPacking::for_contract(false, 0), Full);
        assert_eq!(MapEventPacking::for_contract(false, 3), Full);
        assert_eq!(MapEventPacking::for_contract(true, 1), Sparse);
        assert_eq!(MapEventPacking::for_contract(true, 2), Unknown);
    }

    #[test]
    fn map_event_writes_every_field_unless_the_contract_packs_sparse() {
        use stellar_xdr::ScSpecEventDataFormat;
        let spec = event_spec(ScSpecEventDataFormat::Map);
        let full = generate_event(&spec, MapEventPacking::Full).to_string();
        assert!(full.contains("sparse = false"), "{full}");
        assert!(!full.contains("data_format"), "{full}");
        for packing in [MapEventPacking::Sparse, MapEventPacking::Unknown] {
            let out = generate_event(&spec, packing).to_string();
            assert!(!out.contains("sparse"), "{packing:?}: {out}");
            // `amount: i128` is never void, so the packing cannot show.
            assert!(!out.contains("soroban-ret"), "{packing:?}: {out}");
        }
    }

    #[test]
    fn unknown_packing_of_an_event_with_a_void_field_is_marked() {
        use stellar_xdr::{ScSpecEventDataFormat, ScSpecEventParamLocationV0, ScSpecEventParamV0};
        let mut spec = event_spec(ScSpecEventDataFormat::Map);
        let mut params = spec.params.to_vec();
        params.push(ScSpecEventParamV0 {
            doc: "".try_into().unwrap(),
            name: "memo".try_into().unwrap(),
            type_: ScSpecTypeDef::Option(Box::new(stellar_xdr::ScSpecTypeOption {
                value_type: Box::new(ScSpecTypeDef::U64),
            })),
            location: ScSpecEventParamLocationV0::Data,
        });
        spec.params = params.try_into().unwrap();
        let unknown = generate_event(&spec, MapEventPacking::Unknown).to_string();
        assert!(unknown.contains("not recovered"), "{unknown}");
        // The doc line quotes `sparse = false`; the attribute must not carry it.
        assert!(!unknown.contains(", sparse = false"), "{unknown}");
        let sparse = generate_event(&spec, MapEventPacking::Sparse).to_string();
        assert!(
            !sparse.contains("sparse") && !sparse.contains("soroban-ret"),
            "{sparse}"
        );
        let full = generate_event(&spec, MapEventPacking::Full).to_string();
        assert!(
            full.contains("sparse = false") && !full.contains("soroban-ret"),
            "{full}"
        );
    }

    #[test]
    fn non_map_event_keeps_its_data_format() {
        use stellar_xdr::ScSpecEventDataFormat;
        let vec = generate_event(
            &event_spec(ScSpecEventDataFormat::Vec),
            MapEventPacking::Full,
        )
        .to_string();
        assert!(vec.contains(r#"data_format = "vec""#), "{vec}");
        assert!(!vec.contains("sparse"), "{vec}");
        let single = generate_event(
            &event_spec(ScSpecEventDataFormat::SingleValue),
            MapEventPacking::Sparse,
        )
        .to_string();
        assert!(
            single.contains(r#"data_format = "single-value""#),
            "{single}"
        );
    }

    #[test]
    fn type_with_a_lib_is_generated_in_full() {
        // soroban-spec-rust 26 rendered `type X = ::lib::X;` for a type whose
        // spec names a `lib`, a path the decompiled crate cannot resolve.
        let spec = ScSpecUdtStructV0 {
            doc: "".try_into().unwrap(),
            lib: "otherlib".try_into().unwrap(),
            name: "Point".try_into().unwrap(),
            fields: Default::default(),
        };
        let out = generate_struct(&spec).to_string();
        assert!(out.contains("struct Point"), "{out}");
        assert!(!out.contains("otherlib"), "{out}");
    }

    #[test]
    fn strip_export_false_strips_contractevent_export_false_inside_attr() {
        // contractevent uses `topics = [...], export = false`; the trailing
        // `, export = false` strip handles this.
        let input: TokenStream =
            "# [soroban_sdk :: contractevent (topics = [foo], export = false)] pub struct E {}"
                .parse()
                .unwrap();
        let out = strip_export_false(input).to_string();
        assert!(out.contains("contractevent"));
        assert!(!out.contains("export = false"));
        assert!(out.contains("topics = [foo]"));
    }

    #[test]
    fn strip_export_false_strips_path_from_field_types() {
        let input: TokenStream = "pub field : soroban_sdk :: Address".parse().unwrap();
        let out = strip_export_false(input).to_string();
        assert!(out.contains("Address"));
        assert!(!out.contains("soroban_sdk"), "stale path in {out}");
    }

    #[test]
    fn resolve_crypto_alias_bn254_bytesn_sizes() {
        let bn = CryptoUsage {
            uses_bn254: true,
            uses_bls12_381: false,
        };
        let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 64 });
        let out = resolve_crypto_alias(&t, &bn, None).expect("should alias");
        assert_eq!(out.to_string().replace(' ', ""), "Bn254G1Affine");

        let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 128 });
        let out = resolve_crypto_alias(&t, &bn, None).expect("should alias");
        assert_eq!(out.to_string().replace(' ', ""), "Bn254G2Affine");

        // Non-matching size returns None.
        let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 32 });
        assert!(resolve_crypto_alias(&t, &bn, None).is_none());
    }

    #[test]
    fn resolve_crypto_alias_bls_fp2_hint() {
        let bls = CryptoUsage {
            uses_bn254: false,
            uses_bls12_381: true,
        };
        // 96-byte BytesN without hint → G1Affine
        let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 96 });
        let out = resolve_crypto_alias(&t, &bls, None).expect("alias");
        assert_eq!(out.to_string().replace(' ', ""), "Bls12381G1Affine");
        // Same size with "fp2" hint → Fp2
        let out = resolve_crypto_alias(&t, &bls, Some("some_fp2_param")).expect("alias");
        assert_eq!(out.to_string().replace(' ', ""), "Bls12381Fp2");
        // 48 → Fp; 192 → G2Affine
        let t48 = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 48 });
        assert_eq!(
            resolve_crypto_alias(&t48, &bls, None)
                .unwrap()
                .to_string()
                .replace(' ', ""),
            "Bls12381Fp"
        );
        let t192 = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 192 });
        assert_eq!(
            resolve_crypto_alias(&t192, &bls, None)
                .unwrap()
                .to_string()
                .replace(' ', ""),
            "Bls12381G2Affine"
        );
    }

    #[test]
    fn resolve_crypto_alias_u256_to_fr() {
        let bls = CryptoUsage {
            uses_bn254: false,
            uses_bls12_381: true,
        };
        let out = resolve_crypto_alias(&ScSpecTypeDef::U256, &bls, None).expect("alias");
        assert_eq!(out.to_string().replace(' ', ""), "Fr");
        let none = CryptoUsage::default();
        assert!(resolve_crypto_alias(&ScSpecTypeDef::U256, &none, None).is_none());
    }

    #[test]
    fn generate_type_ident_crypto_recurses_into_vec() {
        let bn = CryptoUsage {
            uses_bn254: true,
            uses_bls12_381: false,
        };
        let inner = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 64 });
        let outer = ScSpecTypeDef::Vec(Box::new(ScSpecTypeVec {
            element_type: Box::new(inner),
        }));
        let out = generate_type_ident_crypto(&outer, &bn, None)
            .to_string()
            .replace(' ', "");
        assert_eq!(out, "Vec<Bn254G1Affine>");
    }

    #[test]
    fn generate_type_ident_crypto_falls_back_for_non_crypto() {
        let none = CryptoUsage::default();
        let out = generate_type_ident_crypto(&ScSpecTypeDef::Address, &none, None)
            .to_string()
            .replace(' ', "");
        assert_eq!(out, "Address");
    }

    #[test]
    fn generate_type_ident_crypto_recurses_into_map() {
        // Map<BytesN<64>, U256> with BN254 active: key → Bn254G1Affine, value → Fr.
        let bn = CryptoUsage {
            uses_bn254: true,
            uses_bls12_381: false,
        };
        let map = ScSpecTypeDef::Map(Box::new(ScSpecTypeMap {
            key_type: Box::new(ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 64 })),
            value_type: Box::new(ScSpecTypeDef::U256),
        }));
        let out = generate_type_ident_crypto(&map, &bn, None)
            .to_string()
            .replace(' ', "");
        assert_eq!(out, "Map<Bn254G1Affine,Fr>");
    }

    #[test]
    fn generate_type_ident_crypto_recurses_into_option() {
        let bls = CryptoUsage {
            uses_bn254: false,
            uses_bls12_381: true,
        };
        let o = ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
            value_type: Box::new(ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 48 })),
        }));
        let out = generate_type_ident_crypto(&o, &bls, None)
            .to_string()
            .replace(' ', "");
        assert_eq!(out, "Option<Bls12381Fp>");
    }

    #[test]
    fn generate_type_ident_crypto_recurses_into_result() {
        let bls = CryptoUsage {
            uses_bn254: false,
            uses_bls12_381: true,
        };
        let r = ScSpecTypeDef::Result(Box::new(ScSpecTypeResult {
            ok_type: Box::new(ScSpecTypeDef::U256),
            error_type: Box::new(ScSpecTypeDef::Error),
        }));
        let out = generate_type_ident_crypto(&r, &bls, None)
            .to_string()
            .replace(' ', "");
        assert_eq!(out, "Result<Fr,soroban_sdk::Error>");
    }

    #[test]
    fn generate_type_ident_crypto_recurses_into_tuple_single_and_multi() {
        let bn = CryptoUsage {
            uses_bn254: true,
            uses_bls12_381: false,
        };
        // Single-element tuple still emits `(T,)` trailing comma.
        let t1 = ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
            value_types: vec![ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 64 })]
                .try_into()
                .unwrap(),
        }));
        assert_eq!(
            generate_type_ident_crypto(&t1, &bn, None)
                .to_string()
                .replace(' ', ""),
            "(Bn254G1Affine,)"
        );

        // Multi-element tuple recurses element-wise.
        let t2 = ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
            value_types: vec![
                ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 64 }),
                ScSpecTypeDef::U256,
            ]
            .try_into()
            .unwrap(),
        }));
        assert_eq!(
            generate_type_ident_crypto(&t2, &bn, None)
                .to_string()
                .replace(' ', ""),
            "(Bn254G1Affine,Fr)"
        );
    }

    #[test]
    fn resolve_crypto_alias_no_alias_when_crypto_off() {
        // CryptoUsage default (no flags) → all variants return None.
        let none = CryptoUsage::default();
        for size in [32u32, 48, 64, 96, 128, 192, 256] {
            let t = ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: size });
            assert!(resolve_crypto_alias(&t, &none, None).is_none());
        }
        // Non-BytesN, non-U256 variants always None.
        assert!(resolve_crypto_alias(&ScSpecTypeDef::Address, &none, None).is_none());
    }

    fn struct_field(name: &str, ty: ScSpecTypeDef) -> stellar_xdr::ScSpecUdtStructFieldV0 {
        stellar_xdr::ScSpecUdtStructFieldV0 {
            doc: "".try_into().unwrap(),
            name: name.try_into().unwrap(),
            type_: ty,
        }
    }

    fn struct_spec(
        name: &str,
        fields: Vec<stellar_xdr::ScSpecUdtStructFieldV0>,
    ) -> stellar_xdr::ScSpecUdtStructV0 {
        stellar_xdr::ScSpecUdtStructV0 {
            doc: "".try_into().unwrap(),
            lib: "".try_into().unwrap(),
            name: name.try_into().unwrap(),
            fields: fields.try_into().unwrap(),
        }
    }

    #[test]
    fn generate_struct_with_crypto_no_crypto_field_uses_full_ord_derive() {
        let none = CryptoUsage::default();
        let spec = struct_spec(
            "Plain",
            vec![
                struct_field("a", ScSpecTypeDef::U64),
                struct_field("b", ScSpecTypeDef::Address),
            ],
        );
        let out = generate_struct_with_crypto(&spec, &none).to_string();
        // Plain struct gets the full derive including Ord/PartialOrd.
        assert!(
            out.contains("Ord") && out.contains("PartialOrd"),
            "missing Ord derive: {out}"
        );
        assert!(out.contains("pub struct Plain"));
    }

    #[test]
    fn generate_struct_with_crypto_with_crypto_field_drops_ord_derive() {
        let bls = CryptoUsage {
            uses_bn254: false,
            uses_bls12_381: true,
        };
        let spec = struct_spec(
            "WithCrypto",
            vec![
                struct_field("addr", ScSpecTypeDef::Address),
                // 48-byte BytesN → Bls12381Fp (unorderable).
                struct_field("fp", ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 48 })),
            ],
        );
        let out = generate_struct_with_crypto(&spec, &bls).to_string();
        // Crypto field present → Ord/PartialOrd dropped from the derive.
        assert!(
            !out.contains("Ord") && !out.contains("PartialOrd"),
            "should not derive Ord: {out}"
        );
        // The crypto field uses the alias type.
        assert!(out.contains("Bls12381Fp"), "missing Fp alias: {out}");
        // contracttype attr is on every Soroban type.
        assert!(out.contains("contracttype"));
    }

    #[test]
    fn generate_struct_with_crypto_fp2_field_hint() {
        // A field named with "fp2" anywhere gets the Bls12381Fp2 alias for 96-byte BytesN.
        let bls = CryptoUsage {
            uses_bn254: false,
            uses_bls12_381: true,
        };
        let spec = struct_spec(
            "T",
            vec![struct_field(
                "fp2_val",
                ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: 96 }),
            )],
        );
        let out = generate_struct_with_crypto(&spec, &bls).to_string();
        assert!(out.contains("Bls12381Fp2"), "missing Fp2 hint: {out}");
    }
}
