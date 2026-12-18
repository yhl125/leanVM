//! Compile the fixed ML-DSA program once per build, including its advice and source locations.

#[allow(dead_code, unused_imports, unexpected_cfgs)]
#[path = "src/lib.rs"]
mod aggregation;
#[allow(dead_code, unexpected_cfgs)]
#[path = "src/image.rs"]
mod image;

fn main() {
    println!("cargo:rustc-check-cfg=cfg(embedded_mldsa)");
    println!("cargo:rustc-cfg=embedded_mldsa");
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-changed=../../guests");
    let path = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap()).join("mldsa.bin");
    std::fs::write(path, image::encode(aggregation::mldsa_guest())).unwrap();
}
