# fractic-context

Macros that generate an application's context: one type that holds its
environment variables, its AWS Secrets Manager secrets and its dependencies,
which are built on first use and can be replaced in tests. A library declares
the part of a context it needs as a view, a trait the application's context
implements.

## Use

```rust
use std::sync::Arc;

use fractic_context::{define_ctx, register_ctx_singleton};
use fractic_server_error::ServerError;

pub trait UserRepository {
    fn table(&self) -> &str;
}

struct UserRepositoryImpl {
    table: String,
}

impl UserRepositoryImpl {
    fn new(ctx: &Ctx) -> Result<Self, ServerError> {
        Ok(Self { table: ctx.users_table().clone() })
    }
}

impl UserRepository for UserRepositoryImpl {
    fn table(&self) -> &str {
        &self.table
    }
}

define_ctx! {
    name: Ctx,
    env {
        USERS_TABLE: String,
    },
    secrets {},
    deps {
        dyn crate::UserRepository,
    },
    views {}
}

register_ctx_singleton!(Ctx, dyn UserRepository, |ctx: Arc<Ctx>| async move {
    UserRepositoryImpl::new(&ctx)
});

#[tokio::main]
async fn main() -> Result<(), ServerError> {
#   std::env::set_var("USERS_TABLE", "users");
    let ctx = Ctx::init().await?;
    let users = ctx.user_repository().await?;
    assert_eq!(users.table(), "users");
    Ok(())
}
```

`define_ctx!` takes `name`, `env`, `secrets`, `deps` and `views` in that
order, each of them present even when empty. It generates the struct and:

- `Ctx::init()`, which reads the environment and the secrets and returns an
  `Arc<Ctx>`. A variable that is missing or does not parse into its declared
  type (`FromStr`) fails with `InitError`.
- A getter for each variable and secret, named in snake case
  (`ctx.users_table()`), which returns a reference.
- An async getter for each dependency, named after its type
  (`ctx.user_repository()`). The first call runs the registered builder and
  later calls return the same `Arc`.
- A `Debug` implementation that prints secrets as `<redacted>`.

### Dependencies

A dependency is listed in `deps` by a path that starts at `crate` or at
another crate and leads to the module where it is registered: the context
finds the registration by that path, so a name brought into scope with `use`
is a compile error. A trait is written `dyn path::Trait` and returned as
`Arc<dyn Trait + Send + Sync>`. A struct is written as its path and returned as
`Arc<Struct>`.

The registration macros take the context type (or `dyn SomeCtxView`, see
"Views"), the dependency's type and a builder closure that receives the
`Arc` of the context:

| Macro | The builder returns | Listed in `deps` as |
| --- | --- | --- |
| `register_ctx_singleton!` | a future of `Result<T, ServerError>` | `dyn crate::Trait` or `crate::Struct` |
| `register_ctx_blocking!` | `Result<T, ServerError>`, and the getter is not async | the same after the word `blocking` |
| `register_ctx_factory!` | either of the two, from further arguments, on every call | `crate::<Name>Factory` |
| `register_ctx_singleton_alias!` | a future of `Result<Arc<T>, ServerError>` | a singleton |
| `register_ctx_blocking_alias!` | `Result<Arc<T>, ServerError>` | a blocking dependency |

For a trait, `T` is any type that implements it, except in an alias, whose
builder returns the `Arc<dyn Trait + Send + Sync>` itself. An alias makes one
dependency available under a second type, such as a trait alias of a
repository another crate registered.

`register_ctx_factory!` generates a `<Name>Factory` struct, registered as a
singleton, whose `build` takes the builder's arguments after the context.
Those arguments need written types. `build` is async when the builder is.

```rust
use std::sync::Arc;

use fractic_context::{define_ctx, register_ctx_factory};
use fractic_server_error::ServerError;

pub trait Mailer {
    fn recipient(&self) -> u64;
}

struct MailerImpl {
    user_id: u64,
}

impl Mailer for MailerImpl {
    fn recipient(&self) -> u64 {
        self.user_id
    }
}

define_ctx! {
    name: Ctx,
    env {},
    secrets {},
    deps {
        crate::MailerFactory,
    },
    views {}
}

register_ctx_factory!(Ctx, dyn Mailer, |_ctx: Arc<Ctx>, user_id: u64| {
    Ok(MailerImpl { user_id })
});

#[tokio::main]
async fn main() -> Result<(), ServerError> {
    let ctx = Ctx::init().await?;
    let mailer = ctx.mailer_factory().await?.build(42)?;
    assert_eq!(mailer.recipient(), 42);
    Ok(())
}
```

### Secrets

```rust
use fractic_context::define_ctx;

define_ctx! {
    name: Ctx,
    env {},
    secrets_fetch_region: SECRETS_REGION,
    secrets_fetch_id: SECRETS_ID,
    secrets {
        DB_URL: String,
        SENTRY_DSN: Option<String>,
    },
    deps {},
    views {}
}
# fn main() {}
```

`init()` reads the environment variables named by `secrets_fetch_region` and
`secrets_fetch_id`, and fetches the keys listed in `secrets` from that Secrets
Manager secret, which must be a JSON object. Each value is deserialised into
its declared type. Both `secrets_fetch` keys are required when `secrets` is
not empty and must be left out when it is empty: either mistake is a compile
error. With `secrets {}` nothing is fetched and neither variable is read.

A secret declared as `Option<T>` may be missing or `null`. One that is
present must still deserialise into `T`. The macro recognises `Option<T>`,
`std::option::Option<T>` and `core::option::Option<T>`, not a type alias.

### Views

A library that needs part of a context declares it with `define_ctx_view!`,
which generates a trait with the same getters. The application names the view
in `views`, and its context then implements the trait.

```rust
use std::sync::Arc;

use fractic_context::{define_ctx, define_ctx_view, register_ctx_singleton};
use fractic_server_error::ServerError;

// The library.

pub trait Storage {
    fn bucket(&self) -> &str;
}

struct StorageImpl {
    bucket: String,
}

impl Storage for StorageImpl {
    fn bucket(&self) -> &str {
        &self.bucket
    }
}

define_ctx_view! {
    name: StorageCtxView,
    env {
        STORAGE_BUCKET: String,
    },
    secrets {},
    deps_overlay {
        dyn crate::Storage,
    },
    req_impl {}
}

register_ctx_singleton!(
    dyn StorageCtxView,
    dyn Storage,
    |ctx: Arc<dyn StorageCtxView>| async move {
        Ok::<_, ServerError>(StorageImpl { bucket: ctx.storage_bucket().clone() })
    }
);

pub async fn bucket_in_use(ctx: &dyn StorageCtxView) -> Result<String, ServerError> {
    Ok(ctx.storage().await?.bucket().to_string())
}

// The application, which names a view of another crate as
// `storage_library::StorageCtxView`.

define_ctx! {
    name: Ctx,
    env {
        STORAGE_BUCKET: String,
    },
    secrets {},
    deps {},
    views {
        crate::StorageCtxView,
    }
}

#[tokio::main]
async fn main() -> Result<(), ServerError> {
#   std::env::set_var("STORAGE_BUCKET", "uploads");
    let ctx = Ctx::init().await?;
    assert_eq!(bucket_in_use(&*ctx).await?, "uploads");
    Ok(())
}
```

- The application declares every variable and secret of the view itself,
  under the same name and type. The view only reads them.
- `deps_overlay` lists dependencies the library registers for `dyn <View>`. A
  context with the view gets them without listing them in `deps`.
- `req_impl` lists other views that a context with this view must also have.
  The application names those in `views` as well.
- A view is named in `views` as `<crate>::<View>`, and the items
  `define_ctx_view!` generates are looked up at the root of that crate. A
  library that invokes the macro in a module re-exports that module's
  contents at its root (`pub use context::*;`).

### Tests

Compiled with `cfg(test)`, the crate that invokes `define_ctx!` also gets
`Ctx::init_test`, which takes the values of the variables and then of the
secrets as arguments in declared order and reads nothing, and an
`override_<dependency>` method next to each getter:

```rust,ignore
let ctx = Ctx::init_test("users".to_string());
ctx.override_user_repository(Arc::new(FakeUserRepository)).await;
```

### Dependencies of the invoking crate

The generated code names `fractic_server_error`, `tokio` and `async_trait`,
and `fractic_aws_secrets` when the context has secrets. A crate that invokes
the macros needs those crates as dependencies of its own.

## Status

Beta. The interface is the crate root: every public name is imported as
`fractic_context::<Name>`. It can still change between versions.
