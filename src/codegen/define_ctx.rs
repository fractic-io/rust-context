use proc_macro2::TokenStream as TokenStream2;
use quote::{format_ident, quote};

use crate::ast::{DefineCtxInput, SecretsFetch};
use crate::codegen::shared::{gen_blocking_dep_artifacts, gen_dep_artifacts};
use crate::helpers::{chain_to_snake, collect_valid_dep_tys, to_snake, type_ident_chain};

pub fn gen_define_ctx(input: DefineCtxInput) -> TokenStream2 {
    let DefineCtxInput {
        ctx_name,
        env,
        secrets_fetch,
        secrets,
        deps,
        views,
    } = input;

    // ── ENV vars ─────────────────────────────────────────────────────────
    let env_field_defs: Vec<_> = env
        .iter()
        .map(|kv| {
            let ident = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! { pub #ident: #ty }
        })
        .collect();

    let env_inits: Vec<_> = env
        .iter()
        .map(|kv| {
            let var_name = kv.key.to_string();
            let ident = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! {
                let #ident: #ty = std::env::var(#var_name)
                    .map_err(|_| ::fractic_server_error::InitError::new(
                        concat!("missing env var `", #var_name, "`")
                    ).into())?
                    .parse()
                    .map_err(|e| ::fractic_server_error::InitError::with_debug(
                        concat!("failed to parse env var `", #var_name, "`"), &e
                    ).into())?;
            }
        })
        .collect();

    let env_getters: Vec<_> = env
        .iter()
        .map(|kv| {
            let fn_name = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! { pub fn #fn_name(&self) -> &#ty { &self.#fn_name } }
        })
        .collect();

    let env_idents: Vec<_> = env
        .iter()
        .map(|kv| {
            let ident = to_snake(&kv.key);
            quote! { #ident }
        })
        .collect();

    // Test-only init: argument definitions for env variables.
    let test_init_env_args: Vec<_> = env
        .iter()
        .map(|kv| {
            let ident = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! { #ident: #ty }
        })
        .collect();

    // ── Secrets ──────────────────────────────────────────────────────────
    let secret_field_defs: Vec<_> = secrets
        .iter()
        .map(|kv| {
            let ident = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! { pub #ident: #ty }
        })
        .collect();

    let secret_key_strs: Vec<_> = secrets
        .iter()
        .filter(|kv| !is_optional_secret(&kv.ty))
        .map(|kv| {
            let key_name = kv.key.to_string();
            quote! { #key_name }
        })
        .collect();

    let optional_secret_key_strs: Vec<_> = secrets
        .iter()
        .filter(|kv| is_optional_secret(&kv.ty))
        .map(|kv| kv.key.to_string())
        .collect();

    // Reading the env vars that name the secret, and the fields that keep their
    // values, exist only when there are secrets to fetch. Without secrets each
    // piece below is `None` and expands to nothing.
    let fetch = secrets_fetch.as_ref();
    let fetch_vars_init = fetch.map(
        |SecretsFetch {
             region_ident,
             id_ident,
         }| {
            quote! {
                let secrets_fetch_region = std::env::var(stringify!(#region_ident))
                    .map_err(|_| ::fractic_server_error::InitError::new(
                        concat!("missing env var `", stringify!(#region_ident), "`")
                    ).into())?;
                let secrets_fetch_id = std::env::var(stringify!(#id_ident))
                    .map_err(|_| ::fractic_server_error::InitError::new(
                        concat!("missing env var `", stringify!(#id_ident), "`")
                    ).into())?;
            }
        },
    );
    let fetch_field_defs = fetch.map(|_| {
        quote! {
            pub secrets_fetch_region: String,
            pub secrets_fetch_id: String,
        }
    });
    let fetch_field_inits = fetch.map(|_| quote! { secrets_fetch_region, secrets_fetch_id, });
    let fetch_field_test_inits = fetch.map(|_| {
        quote! {
            secrets_fetch_region: String::new(),
            secrets_fetch_id: String::new(),
        }
    });
    let fetch_field_debug = fetch.map(|_| {
        quote! {
            ds.field("secrets_fetch_region", &self.secrets_fetch_region);
            ds.field("secrets_fetch_id", &self.secrets_fetch_id);
        }
    });
    let secret_fetch = fetch.map(|_| {
        quote! {
            let __secrets_util =
                ::fractic_aws_secrets::SecretsUtil::new(secrets_fetch_region.clone()).await;
            let mut __secret_map = __secrets_util
                .load_secrets(&secrets_fetch_id, &[#(#secret_key_strs),*], &[#(#optional_secret_key_strs),*])
                .await
                .map_err(|e| ::fractic_server_error::InitError::with_debug("failed to load secrets", &e).into())?;
        }
    });

    let secret_inits: Vec<_> = secrets.iter().map(|kv| {
        let ident = to_snake(&kv.key);
        let ty = &kv.ty;
        let key_name = kv.key.to_string();
        let value = if is_optional_secret(ty) {
            quote! { __secret_map.remove(#key_name).unwrap_or(::fractic_aws_secrets::serde_json::Value::Null) }
        } else {
            quote! { __secret_map.remove(#key_name).ok_or_else(||
                ::fractic_server_error::InitError::new(concat!("missing secret key `", #key_name, "`")).into())? }
        };
        quote! {
            let #ident: #ty = ::fractic_aws_secrets::serde_json::from_value(#value)
                .map_err(|_| ::fractic_server_error::InitError::new(
                    concat!("failed to deserialize secret `", #key_name, "`")
                ).into())?;
        }
    }).collect();

    let secret_getters: Vec<_> = secrets
        .iter()
        .map(|kv| {
            let fn_name = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! { pub fn #fn_name(&self) -> &#ty { &self.#fn_name } }
        })
        .collect();

    let secret_idents: Vec<_> = secrets
        .iter()
        .map(|kv| {
            let ident = to_snake(&kv.key);
            quote! { #ident }
        })
        .collect();

    // Test-only init: argument definitions for secret variables.
    let test_init_secret_args: Vec<_> = secrets
        .iter()
        .map(|kv| {
            let ident = to_snake(&kv.key);
            let ty = &kv.ty;
            quote! { #ident: #ty }
        })
        .collect();

    // ── Top-level Dependencies ──────────────────────────────────────────
    let mut dep_error_tokens = Vec::<TokenStream2>::new();
    let async_dep_tys = collect_valid_dep_tys(
        deps.iter().filter(|d| !d.blocking).map(|d| &d.trait_ty),
        &mut dep_error_tokens,
    );
    let blocking_dep_tys = collect_valid_dep_tys(
        deps.iter().filter(|d| d.blocking).map(|d| &d.trait_ty),
        &mut dep_error_tokens,
    );
    let (mut dep_field_defs, mut dep_field_inits, mut dep_getters, mut dep_trait_impls) =
        gen_dep_artifacts(&ctx_name, &async_dep_tys);
    let (blocking_field_defs, blocking_field_inits, blocking_getters, blocking_trait_impls) =
        gen_blocking_dep_artifacts(&ctx_name, &blocking_dep_tys);
    dep_field_defs.extend(blocking_field_defs);
    dep_field_inits.extend(blocking_field_inits);
    dep_getters.extend(blocking_getters);
    dep_trait_impls.extend(blocking_trait_impls);

    // ── View invocations ─────────────────────────────────────────────────
    let mut view_overlay_field_defs = Vec::<TokenStream2>::new();
    let mut view_overlay_field_inits = Vec::<TokenStream2>::new();
    let mut view_overlay_impl_macro_calls = Vec::<TokenStream2>::new();
    let mut view_impl_macro_calls = Vec::<TokenStream2>::new();

    for path in &views {
        if path.segments.len() < 2 {
            let view_ident = &path.segments.first().unwrap().ident;
            let msg = format!(
                "`define_ctx!`: view path `{}` must be an absolute path (e.g. `my_crate::{}`), \
                 not a local identifier or brought into scope with a `use` statement.",
                view_ident, view_ident
            );
            view_impl_macro_calls.push(quote! { compile_error!(#msg); });
            continue;
        }
        // Split into crate-root and final segment.
        let crate_root = &path.segments.first().unwrap().ident;
        let view_ident = &path.segments.last().unwrap().ident;

        let impl_macro = format_ident!("__impl_{}_for", view_ident);
        let overlay_impls_macro = format_ident!("__overlay_impls_{}_for", view_ident);
        let overlay_struct_name = format_ident!("__{}DepsOverlay", view_ident);
        let overlay_field_ident = format_ident!("__{}_deps", to_snake(view_ident));

        view_overlay_field_defs.push(quote! {
            #[doc(hidden)]
            pub #overlay_field_ident: #crate_root::#overlay_struct_name,
        });

        view_overlay_field_inits.push(quote! {
            #overlay_field_ident: ::std::default::Default::default(),
        });

        // If the view lives in *this* crate (`crate::…`) new versions of Rust
        // don't allow calling it by its fully qualified path
        // `crate::macro_name!(…)`. A unqualified `macro_name!(…)` is required
        // instead (no further path specification is needed because
        // `#[macro_export]` puts macros in the global namespace).
        //
        // Overlay implementation:
        let overlay_call = if crate_root == "crate" {
            quote! { #overlay_impls_macro!(#ctx_name); }
        } else {
            quote! { #crate_root::#overlay_impls_macro!(#ctx_name); }
        };
        view_overlay_impl_macro_calls.push(overlay_call);
        //
        // View implementation:
        let impl_call = if crate_root == "crate" {
            quote! { #impl_macro!(#ctx_name); }
        } else {
            quote! { #crate_root::#impl_macro!(#ctx_name); }
        };
        view_impl_macro_calls.push(impl_call);
    }

    // `compile_error!`s for any invalid deps we filtered out above.
    view_impl_macro_calls.extend(dep_error_tokens);

    // ── Custom std::fmt::Debug implementation ────────────────────────────
    let debug_env_fields: Vec<_> = env.iter().map(|kv| to_snake(&kv.key)).collect();
    let debug_secret_fields: Vec<_> = secrets.iter().map(|kv| to_snake(&kv.key)).collect();
    let debug_dep_fields_async: Vec<_> = async_dep_tys
        .iter()
        .map(|ty| chain_to_snake(&type_ident_chain(ty)))
        .collect();
    let debug_dep_fields_blocking: Vec<_> = blocking_dep_tys
        .iter()
        .map(|ty| chain_to_snake(&type_ident_chain(ty)))
        .collect();

    quote! {
        pub struct #ctx_name {
            // Runtime settings.
            #(#env_field_defs,)*
            #(#secret_field_defs,)*
            #fetch_field_defs
            // Dependency slots (top-level).
            #(#dep_field_defs,)*
            // Dependency overlays injected by views.
            #(#view_overlay_field_defs)*
            // Weak self-reference for lazy builders.
            #[doc(hidden)]
            pub __weak_self: std::sync::Weak<Self>,
        }

        impl #ctx_name {
            /// Build an async-initialised, reference-counted context *without* eagerly creating deps.
            pub async fn init() -> ::std::result::Result<std::sync::Arc<Self>, ::fractic_server_error::ServerError> {
                use std::sync::Arc;

                #fetch_vars_init
                #(#env_inits)*
                #secret_fetch
                #(#secret_inits)*

                // Create `Arc` cyclically to embed Weak<Self>.
                let ctx = Arc::new_cyclic(|weak| Self {
                    #(#env_idents,)*
                    #(#secret_idents,)*
                    #fetch_field_inits
                    #(#dep_field_inits,)*
                    // Overlay fields initialised to None inside macro expansion.
                    #(#view_overlay_field_inits)*
                    __weak_self: weak.clone(),
                });

                ::std::result::Result::Ok(ctx)
            }
        }

        // Test-only init: bypass external env and secrets by providing values directly.
        #[cfg(test)]
        impl #ctx_name {
            #[allow(
                clippy::too_many_arguments,
                reason = "takes one argument per env var and secret of the context"
            )]
            pub fn init_test(
                #(#test_init_env_args,)*
                #(#test_init_secret_args,)*
            ) -> ::std::sync::Arc<Self> {
                use std::sync::Arc;
                let ctx = Arc::new_cyclic(|weak| Self {
                    #(#env_idents,)*
                    #(#secret_idents,)*
                    #fetch_field_test_inits
                    #(#dep_field_inits,)*
                    #(#view_overlay_field_inits)*
                    __weak_self: weak.clone(),
                });
                ctx
            }
        }

        // Inherent getters & overrides (env, secrets, top-level deps).
        impl #ctx_name {
            #(#env_getters)*
            #(#secret_getters)*
            #(#dep_getters)*
        }

        // Blanket accessor-trait impls for top-level deps.
        #(#dep_trait_impls)*

        // Bring in all overlay impls (fields already expanded inside struct; these add getters + trait impls).
        #(#view_overlay_impl_macro_calls)*

        // Bring in all view impls (view traits).
        #(#view_impl_macro_calls)*

        impl std::fmt::Debug for #ctx_name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let mut ds = f.debug_struct(stringify!(#ctx_name));

                // ── Env vars ---------------------------------------------------
                #(
                    ds.field(stringify!(#debug_env_fields), &self.#debug_env_fields);
                )*

                // ── Secrets source --------------------------------------------
                #fetch_field_debug

                // ── Secrets (redacted) ----------------------------------------
                #(
                    ds.field(stringify!(#debug_secret_fields), &"<redacted>");
                )*

                // ── Dependencies – show only “loaded / not loaded” ------------
                // async deps (tokio::RwLock)
                #(
                    ds.field(
                        stringify!(#debug_dep_fields_async),
                        &self.#debug_dep_fields_async
                            .try_read() // never blocks
                            .map(|g| g.is_some()) // Option<bool>
                            .unwrap_or(false),
                    );
                )*
                // blocking deps (std::sync::RwLock)
                #(
                    ds.field(
                        stringify!(#debug_dep_fields_blocking),
                        &self.#debug_dep_fields_blocking
                            .try_read() // never blocks
                            .map(|g| g.is_some()) // Result<bool, _>
                            .unwrap_or(false), // poisoned → false
                    );
                )*

                ds.finish()
            }
        }
    }
}

// Helpers.
// ----------------------------------------------------------------------------

fn is_optional_secret(ty: &syn::Type) -> bool {
    let syn::Type::Path(path) = ty else {
        return false;
    };
    if path.qself.is_some() {
        return false;
    }
    let segments = path
        .path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>();
    matches!(
        segments
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .as_slice(),
        ["Option"] | ["std", "option", "Option"] | ["core", "option", "Option"]
    )
}

// Tests.
// ----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recognizes_standard_option_paths_only() {
        for ty in [
            "Option<String>",
            "std::option::Option<String>",
            "::core::option::Option<Vec<u8>>",
        ] {
            assert!(is_optional_secret(&syn::parse_str(ty).unwrap()));
        }
        for ty in ["String", "Vec<Option<String>>", "custom::Option<String>"] {
            assert!(!is_optional_secret(&syn::parse_str(ty).unwrap()));
        }
    }
    #[test]
    fn generates_optional_and_required_loading_with_typed_deserialization() {
        let input = syn::parse_str("name: Ctx, env {}, secrets_fetch_region: REGION, secrets_fetch_id: ID, secrets { REQUIRED: String, OPTIONAL: Option<String> }, deps {}, views {}").unwrap();
        let output = gen_define_ctx(input).to_string();
        assert!(output.contains("load_secrets"));
        assert!(
            output.contains("unwrap_or (:: fractic_aws_secrets :: serde_json :: Value :: Null)")
        );
        assert!(output.contains("missing secret key `"));
        syn::parse2::<syn::File>(gen_define_ctx(syn::parse_str("name: Ctx, env {}, secrets_fetch_region: REGION, secrets_fetch_id: ID, secrets { OPTIONAL: Option<String> }, deps {}, views {}").unwrap())).unwrap();
    }
    #[test]
    fn reads_fetch_env_vars_only_when_there_are_secrets() {
        let gen = |input: &str| gen_define_ctx(syn::parse_str(input).unwrap()).to_string();
        for input in [
            "name: Ctx, env {}, secrets {}, deps {}, views {}",
            "name: Ctx, env {}, secrets_fetch_region: REGION, secrets_fetch_id: ID, secrets {}, deps {}, views {}",
        ] {
            let output = gen(input);
            assert!(!output.contains("secrets_fetch"), "{input}");
            assert!(!output.contains("std :: env :: var"), "{input}");
            assert!(!output.contains("load_secrets"), "{input}");
        }
        let output = gen("name: Ctx, env {}, secrets_fetch_region: REGION, secrets_fetch_id: ID, secrets { KEY: String }, deps {}, views {}");
        assert!(output.contains("stringify ! (REGION)"));
        assert!(output.contains("stringify ! (ID)"));
        assert!(output.contains("pub secrets_fetch_region : String"));
    }
}
