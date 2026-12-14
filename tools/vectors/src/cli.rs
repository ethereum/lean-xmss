//! Command-line parser for the leanXMSS test vector generator.

use std::path::PathBuf;

use crate::sweep::{Window, validate_key_name};

pub const USAGE: &str = "\
usage: cargo run --release -- vectors [--check]
       cargo run --release -- sweep --from <leaf> --count <n> [--key <name>] --out <directory>
       cargo run --release -- check <cases.json or directory of cases>...";

#[derive(Debug, PartialEq, Eq)]
pub enum Command {
    /// Writes every committed vector, or with `check` fails unless committed files match byte-for-byte.
    Vectors { check: bool },
    /// Writes consecutive signed leaves as 256-record binary shards.
    Sweep {
        window: Window,
        key: Option<String>,
        out: PathBuf,
    },
    /// Runs `scheme::verify` and schema/bijection/Openings checks on committed files.
    Check { paths: Vec<PathBuf> },
}

fn number(text: &str) -> Option<u64> {
    match text.strip_prefix("0x") {
        Some(digits) => u64::from_str_radix(digits, 16).ok(),
        None => text.parse().ok(),
    }
}

fn flags(words: &[String], allowed: &[&str]) -> Result<Vec<(String, String)>, String> {
    let mut flags: Vec<(String, String)> = Vec::new();
    for pair in words.chunks(2) {
        let [flag, value] = pair else {
            return Err(format!("{} needs a value", pair[0]));
        };
        if !allowed.contains(&flag.as_str()) {
            return Err(format!("unknown argument {flag}"));
        }
        if flags.iter().any(|(given, _)| given == flag) {
            return Err(format!("{flag} is given twice"));
        }
        flags.push((flag.clone(), value.clone()));
    }
    Ok(flags)
}

pub fn parse(words: &[String]) -> Result<Command, String> {
    let Some((command, rest)) = words.split_first() else {
        return Err("no command".to_string());
    };
    let value = |flags: &[(String, String)], name: &str| {
        flags
            .iter()
            .find(|(flag, _)| flag == name)
            .map(|(_, value)| value.clone())
    };
    match command.as_str() {
        "vectors" => match rest {
            [] => Ok(Command::Vectors { check: false }),
            [flag] if flag == "--check" => Ok(Command::Vectors { check: true }),
            _ => Err("vectors takes --check and nothing else".to_string()),
        },
        "sweep" => {
            let flags = flags(rest, &["--from", "--count", "--key", "--out"])?;
            let from = value(&flags, "--from").ok_or("sweep needs --from")?;
            let from = number(&from)
                .and_then(|from| u32::try_from(from).ok())
                .ok_or("bad --from")?;
            let count = value(&flags, "--count").ok_or("sweep needs --count")?;
            let count = number(&count).ok_or("bad --count")?;
            let key = value(&flags, "--key");
            if let Some(ref k) = key {
                validate_key_name(k)?;
            }
            let out = value(&flags, "--out").ok_or("sweep needs --out")?;
            Ok(Command::Sweep {
                window: Window::new(from, count)?,
                key,
                out: PathBuf::from(out),
            })
        }
        "check" => match rest {
            [] => Err("check needs a path".to_string()),
            paths => Ok(Command::Check {
                paths: paths.iter().map(PathBuf::from).collect(),
            }),
        },
        _ => Err(format!("unknown command {command}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(line: &str) -> Result<Command, String> {
        let words: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        parse(&words)
    }

    #[test]
    fn commands() {
        assert_eq!(parsed("vectors"), Ok(Command::Vectors { check: false }));
        assert_eq!(
            parsed("vectors --check"),
            Ok(Command::Vectors { check: true })
        );
        assert_eq!(
            parsed("sweep --from 0 --count 4096 --out dir"),
            Ok(Command::Sweep {
                window: Window::new(0, 4096).unwrap(),
                key: None,
                out: PathBuf::from("dir"),
            })
        );
        assert_eq!(
            parsed("sweep --from 0xfffff000 --count 0x1000 --key b --out dir"),
            Ok(Command::Sweep {
                window: Window::new(0xffff_f000, 4096).unwrap(),
                key: Some("b".to_string()),
                out: PathBuf::from("dir"),
            })
        );
        assert_eq!(
            parsed("check a/cases.json b"),
            Ok(Command::Check {
                paths: ["a/cases.json", "b"].map(PathBuf::from).to_vec(),
            })
        );
    }

    #[test]
    fn invalid_commands_are_errors() {
        for line in [
            "",
            "sign",
            "pop --out a.json",
            "--check",
            "vectors --chek",
            "vectors --check --check",
            "sweep --from 0 --count 4096",
            "sweep --from 0 --out dir",
            "sweep --count 1 --out dir",
            "sweep --from 0 --count 0 --out dir",
            "sweep --from 0x100000000 --count 1 --out dir",
            "sweep --from 0xffffffff --count 2 --out dir",
            "sweep --from 0 --count 1 --key ../bad --out dir",
            "sweep --from -1 --count 1 --out dir",
            "check",
        ] {
            assert!(parsed(line).is_err(), "{line:?}");
        }
    }
}
