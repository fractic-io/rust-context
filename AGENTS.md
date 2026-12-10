# fractic-context

Procedural macros for the typed application context of every Fractic
binary: `define_ctx!` (env vars, Secrets Manager secrets, overridable
singleton dependencies, library views), `define_ctx_view!` (the subset a
library needs, with `deps_overlay` and `req_impl`),
`register_ctx_singleton!` / `register_ctx_singleton_alias!` /
`register_ctx_factory!` / `register_ctx_blocking!` /
`register_ctx_blocking_alias!`.

- `src/lib.rs` is the public interface: a proc-macro crate exports only its
  `#[proc_macro]` functions, and each of them is a macro a client can invoke.
  Code can move behind it freely; a macro added, renamed or removed there
  changes the interface.
- `README.md` is also the crate's rustdoc front page, and its examples run
  as doctests.
- Verify macro changes by building a consumer. Generated code may only
  reference paths that resolve in the consuming crate
  (`fractic_server_error`, `fractic_aws_secrets`, `tokio`, `async_trait`,
  `std`), and the README lists the crates a consumer needs for them; keep new
  generated items behind `__`-prefixed names.
- A change to the macro grammar breaks every consumer's `define_ctx!`;
  update the README examples with it.
