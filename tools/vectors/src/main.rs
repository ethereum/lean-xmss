//! Zero-dependency leanXMSS test vector generator and checker.
//!
//!     cargo run --release -- vectors [--check]
//!     cargo run --release -- sweep --from <leaf> --count <n> [--key <name>] --out <directory>
//!     cargo run --release -- check <cases.json or directory of cases>...

use std::env;
use std::path::{Path, PathBuf};
use std::process;

mod build;
mod bytes;
mod case;
mod check;
mod cli;
mod explain;
mod json;
mod keccak;
mod scheme;
mod suites;
mod sweep;
mod threads;
mod trace;

use case::Vectors;
use cli::Command;

fn main() {
    let words: Vec<String> = env::args().skip(1).collect();
    let command = cli::parse(&words).unwrap_or_else(|error| {
        eprintln!("error: {error}");
        eprintln!("{}", cli::USAGE);
        process::exit(2);
    });
    if let Err(error) = run(command) {
        eprintln!("error: {error}");
        process::exit(1);
    }
}

fn run(command: Command) -> Result<(), String> {
    match command {
        Command::Vectors { check } => vectors(&fixtures_dir(), &vectors_dir(), check),
        Command::Sweep { window, key, out } => sweep::run(window, key.as_deref(), &out),
        Command::Check { paths } => match check::check(&paths)? {
            0 => Ok(()),
            wrong => Err(format!(
                "verify gives another answer than expected {wrong} times"
            )),
        },
    }
}

/// `vectors/`, at the root of the repository (`../../vectors` from `tools/vectors`).
/// Deliberately does not call `canonicalize()` so a symlink at `vectors/` is rejected.
pub fn vectors_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vectors")
}

/// Curated golden fixtures kept outside `vectors/` (`tools/vectors/fixtures`).
pub fn fixtures_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures")
}

fn vectors(fixtures: &Path, dir: &Path, check: bool) -> Result<(), String> {
    write_or_check(&suites::all(fixtures), dir, check)
}

fn write_or_check(vectors: &Vectors, dir: &Path, check: bool) -> Result<(), String> {
    vectors.opened_once()?;
    let written = vectors.files();
    let (cases, files) = (vectors.cases().len(), written.len());

    if !check {
        vectors.write_files(dir, &written)?;
        println!(
            "wrote {files} files to {}, for {cases} cases",
            dir.display()
        );
        return Ok(());
    }

    let differences = case::differences(&written, dir)?;
    for line in &differences {
        println!("{line}");
    }
    match differences.len() {
        0 => {
            println!(
                "{} has the {files} files that the generator writes, for {cases} cases",
                dir.display()
            );
            Ok(())
        }
        count => Err(format!(
            "{count} files of {} aren't what the generator writes: run `cargo run --release -- \
             vectors`",
            dir.display()
        )),
    }
}

#[cfg(test)]
mod vectors_tests {
    use super::*;
    use crate::case::tests::TempDir;
    use crate::suites::tests::shared;
    use std::fs;

    #[test]
    fn the_committed_vectors_are_the_written_ones() {
        assert_eq!(write_or_check(shared(), &vectors_dir(), true), Ok(()));
    }

    #[test]
    fn a_check_follows_what_is_written() {
        let dir = TempDir::new("vectors");
        let files = shared().files().len();
        let error = write_or_check(shared(), &dir.0, true).unwrap_err();
        assert!(error.starts_with(&format!("{files} files")), "{error}");
        assert_eq!(write_or_check(shared(), &dir.0, false), Ok(()));
        assert_eq!(write_or_check(shared(), &dir.0, true), Ok(()));

        let list = dir.0.join(case::CASES_JSON);
        let text = fs::read_to_string(&list).unwrap();
        fs::write(
            &list,
            text.replace("\"key\": \"range\"", "\"key\": \"pruned\""),
        )
        .unwrap();
        for path in [
            "verify/valid/bit_00/data.yaml",
            "trace/leaf_00000000.json",
            "verify/root/format.md",
        ] {
            let mut bytes = fs::read(dir.0.join(path)).unwrap();
            let at = bytes.len() / 2;
            bytes[at] ^= 1;
            fs::write(dir.0.join(path), bytes).unwrap();
        }
        let error = write_or_check(shared(), &dir.0, true).unwrap_err();
        assert!(error.starts_with("4 files"), "{error}");
        assert_eq!(write_or_check(shared(), &dir.0, false), Ok(()));
        assert_eq!(fs::read_to_string(&list).unwrap(), text);
        assert_eq!(write_or_check(shared(), &dir.0, true), Ok(()));
    }
}
