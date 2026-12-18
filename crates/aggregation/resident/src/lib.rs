//! Shared line protocol for the two trusted local benchmark servers.
use dispatch::TieredProver as P;
use serde_json::{Value, json};
use std::error::Error;
use std::fs::OpenOptions;
use std::io::{self, BufRead, Write};
use std::path::Path;
use std::time::Instant;

pub type Result<T> = std::result::Result<T, Box<dyn Error>>;

pub fn read_rows<const WIDTH: usize>(wire: &[u8]) -> Result<&[[u8; WIDTH]]> {
    let (rows, tail) = wire.as_chunks();
    if rows.is_empty() || !tail.is_empty() {
        return Err(format!("expected nonempty input in {WIDTH}-byte records").into());
    }
    Ok(rows)
}

pub fn write(path: impl AsRef<Path>, data: &[u8]) -> io::Result<()> {
    let mut file = OpenOptions::new().write(true).create(true).truncate(true).open(path)?;
    file.write_all(data)?;
    file.sync_all()
}

pub fn count_ns(since: Instant) -> u128 {
    since.elapsed().as_nanos()
}

fn verdict(result: Result<Value>, threads: usize) -> Value {
    match result {
        Ok(mut value) => {
            value["accepted"] = json!(true);
            value["threads"] = json!(threads);
            value
        }
        Err(error) => json!({"accepted": false, "reason": error.to_string()}),
    }
}

pub fn serve(
    init: impl FnOnce(&str) -> Result<()>,
    request_fn: impl Fn(&str, &[String], usize) -> Result<Value>,
) -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [command, role] = args.as_slice() else {
        return Err("expected server ROLE".into());
    };
    if command != "server" {
        return Err("expected server ROLE".into());
    }
    let threads = std::env::var("LEANVM_THREADS").unwrap_or_else(|_| "1".into()).parse()?;
    P::set_num_threads(threads);
    let setup = Instant::now();
    P::init();
    init(role)?;
    println!(
        "{}",
        json!({"ready": true, "setup_ns": count_ns(setup), "threads": threads})
    );
    for line in io::stdin().lock().split(b'\n') {
        let start = Instant::now();
        let mut answer = verdict(
            (|| {
                let request: Value = serde_json::from_slice(&line?)?;
                let args: Vec<String> = serde_json::from_value(request["args"].clone())?;
                let budget: usize = serde_json::from_value(request["available_bytes"].clone())?;
                request_fn(role, &args, budget)
            })(),
            threads,
        );
        answer["request_ns"] = json!(count_ns(start));
        println!("{answer}");
    }
    Ok(())
}
