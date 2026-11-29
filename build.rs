fn main() {
    println!("cargo::rustc-check-cfg=cfg(sqlite_stmt_scanstatus)");
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-env-changed=LIBSQLITE3_FLAGS");

    // libsqlite3-sys only exports the scanstatus functions in instrumented builds.
    let flags = std::env::var("LIBSQLITE3_FLAGS").unwrap_or_default();
    let mut enabled = false;
    for flag in flags.split_whitespace() {
        let name = flag.split('=').next().unwrap_or(flag);
        match name {
            "SQLITE_ENABLE_STMT_SCANSTATUS" | "-DSQLITE_ENABLE_STMT_SCANSTATUS" => enabled = true,
            "-USQLITE_ENABLE_STMT_SCANSTATUS" => enabled = false,
            _ => (),
        }
    }
    if enabled {
        println!("cargo::rustc-cfg=sqlite_stmt_scanstatus");
    }
}
