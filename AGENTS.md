# fractic-context

Procedural macros for the typed application context of every Fractic
binary: `define_ctx!` (env vars, Secrets Manager secrets, overridable
singleton dependencies, library views), `define_ctx_view!` (the subset a
library needs, with `deps_overlay` and `req_impl`),
`register_ctx_singleton!` / `register_ctx_singleton_alias!` /
`register_ctx_factory!` / `register_ctx_blocking!` /
`register_ctx_blocking_alias!`.

- The `#[proc_macro]` functions in `src/lib.rs` are the public interface.
  `README.md` is also the rustdoc front page, so `cargo test` compiles its
  examples.
- Verify macro changes by building a consumer. Generated code may only
  reference paths that resolve in the consuming crate
  (`fractic_server_error`, `fractic_aws_secrets`, `tokio`, `async_trait`,
  `std`), and the README lists the crates a consumer needs for them; keep new
  generated items behind `__`-prefixed names.
- A change to the macro grammar breaks every consumer's `define_ctx!`;
  update the README examples with it.
