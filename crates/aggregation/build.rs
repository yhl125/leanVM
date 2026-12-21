//! Compile the common ML-DSA program, including advice and source locations.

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
    image::write("common.bin", aggregation::common_guest());
}
