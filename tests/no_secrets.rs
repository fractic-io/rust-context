use std::sync::Arc;

use fractic_context::{define_ctx, register_ctx_singleton};
use fractic_server_error::ServerError;

pub struct Greeter {
    pub greeting: &'static str,
}

define_ctx!(
    name: DepsOnlyContext,
    env {},
    secrets {},
    deps {
        crate::Greeter,
    },
    views {}
);

register_ctx_singleton!(
    DepsOnlyContext,
    Greeter,
    |_ctx: Arc<DepsOnlyContext>| async move { Ok::<_, ServerError>(Greeter { greeting: "hello" }) }
);

#[tokio::test]
async fn deps_only_context_inits_without_any_env_var() {
    let ctx = DepsOnlyContext::init().await.unwrap();
    assert_eq!(ctx.greeter().await.unwrap().greeting, "hello");
}
