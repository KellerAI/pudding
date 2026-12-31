use pudding_cli::color::Surroundings;
use pudding_util::profile;
use std::io::{stderr, stdout};

fn main() {
    pudding_cli::exit::install_panic_hook();
    let args: Vec<String> = match std::env::args_os().skip(1).map(|a| a.into_string()).collect() {
        Ok(args) => args,
        Err(bad) => {
            eprintln!("pudding: argument {bad:?} is not valid Unicode");
            std::process::exit(pudding_cli::Exit::Environment.code());
        }
    };
    profile::init();
    let whole = profile::span("pd");
    let exit = pudding_cli::run_in(&Surroundings::detect(), &args, &mut stdout().lock(), &mut stderr());
    drop(whole);
    profile::finish();
    std::process::exit(exit.code());
}
