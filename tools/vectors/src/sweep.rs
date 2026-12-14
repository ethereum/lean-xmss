//! Signatures at consecutive leaves of one key, written as 256-record binary shards.
//!
//! Each record matches the raw host calldata layout (`2,344` bytes):
//! `key (40) || BE32(e) (4) || message (40) || signature (2,260)`.

use std::fs;
use std::path::Path;

use crate::bytes::{hex, labeled, labeled_message};
use crate::scheme::{KEY_SIZE, Key, LEAVES, LeafIndex, MESSAGE_SIZE, SIGNATURE_SIZE, SecretKey};
use crate::threads::parallel;

/// Records per binary shard (`0.bin`, `1.bin`, ...).
pub const FILE_LEAVES: usize = 256;

/// Bytes per record: `key (40) || BE32(e) (4) || message (40) || signature (2,260)` = `2,344`.
pub const INPUT_SIZE: usize = KEY_SIZE + 4 + MESSAGE_SIZE + SIGNATURE_SIZE;
const _: () = assert!(INPUT_SIZE == 2344);

/// `count` consecutive leaves starting at `from`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    from: LeafIndex,
    count: u64,
}

impl Window {
    pub fn new(from: LeafIndex, count: u64) -> Result<Self, String> {
        if count == 0 {
            return Err("a window must have at least one leaf".to_string());
        }
        if count > LEAVES - u64::from(from) {
            return Err(format!("the tree has no {count} leaves from {from}"));
        }
        Ok(Self { from, count })
    }

    fn last(self) -> LeafIndex {
        (u64::from(self.from) + self.count - 1) as LeafIndex
    }

    fn leaves(self) -> Vec<LeafIndex> {
        (self.from..=self.last()).collect()
    }
}

/// Validates an optional `--key` name: non-empty ASCII alphanumeric/`-`/`_`/`.`.
pub fn validate_key_name(name: &str) -> Result<(), String> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    {
        return Err(format!("bad --key {name:?}"));
    }
    Ok(())
}

/// True only for canonical generator-owned shard filenames (`0.bin`, `1.bin`, ..., no leading zeros).
fn is_canonical_shard_name(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".bin") else {
        return false;
    };
    if stem.is_empty() || !stem.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    if stem.len() > 1 && stem.starts_with('0') {
        return false;
    }
    stem.parse::<usize>().is_ok()
}

fn key_of(window: Window, name: Option<&str>) -> SecretKey {
    let label = match name {
        Some(name) => format!("sweep key {name}"),
        None => "sweep key".to_string(),
    };
    SecretKey::over_parallel(&labeled(&label), window.from..=window.last())
}

fn sign(window: Window, name: Option<&str>, file_leaves: usize) -> (Key, Vec<Vec<u8>>) {
    let leaves = window.leaves();
    let secret = key_of(window, name);
    let key = secret.public_key();
    let signed = leaves
        .chunks(file_leaves)
        .map(|file| {
            let inputs = parallel(file, |&leaf| {
                let message = labeled_message(&format!("sweep leaf {leaf}"));
                let signature = secret.sign(&message, leaf).to_bytes();
                let mut record = Vec::with_capacity(INPUT_SIZE);
                record.extend_from_slice(&key);
                record.extend_from_slice(&leaf.to_be_bytes());
                record.extend_from_slice(&message);
                record.extend_from_slice(&signature);
                record
            });
            inputs.concat()
        })
        .collect();
    (key, signed)
}

/// Signs `window` and replaces only canonical numeric shard files (`0.bin`, `1.bin`, ...) in `dir`.
/// Rejects symlinked output directories or symlinked shard paths.
pub fn run(window: Window, name: Option<&str>, dir: &Path) -> Result<(), String> {
    if let Some(name) = name {
        validate_key_name(name)?;
    }
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("{}: output directory is a symlink", dir.display()));
            }
            if !meta.is_dir() {
                return Err(format!("{}: not a directory", dir.display()));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    }

    let (key, files) = sign(window, name, FILE_LEAVES);

    for entry in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let path = entry.path();
        let Some(fname) = entry.file_name().to_str().map(str::to_string) else {
            continue;
        };
        if !is_canonical_shard_name(&fname) {
            continue;
        }
        let meta = fs::symlink_metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!("{}: shard path is a symlink", path.display()));
        }
        if !meta.is_file() {
            return Err(format!(
                "{}: shard path is not a regular file",
                path.display()
            ));
        }
        fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    for (i, file) in files.iter().enumerate() {
        let out = dir.join(format!("{i}.bin"));
        fs::write(&out, file).map_err(|e| format!("{}: {e}", out.display()))?;
    }

    let leaf_at = |record: &[u8]| {
        LeafIndex::from_be_bytes(record[KEY_SIZE..KEY_SIZE + 4].try_into().unwrap())
    };
    let (first, last) = (files.first().unwrap(), files.last().unwrap());
    println!(
        "wrote the signatures at leaves {} to {} of key {} to {}",
        leaf_at(first),
        leaf_at(&last[last.len() - INPUT_SIZE..]),
        hex(&key),
        dir.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::case::tests::TempDir;
    use crate::explain::agrees;

    fn leaves_of(key: &Key, files: &[Vec<u8>]) -> Vec<LeafIndex> {
        files
            .iter()
            .flat_map(|file| {
                assert_eq!(file.len() % INPUT_SIZE, 0);
                file.chunks(INPUT_SIZE)
            })
            .map(|record| {
                let input_key = &record[0..40];
                let leaf = LeafIndex::from_be_bytes(record[40..44].try_into().unwrap());
                let message = &record[44..84];
                let signature = &record[84..2344];
                assert_eq!(input_key, key);
                assert_eq!(agrees(input_key, leaf, message, signature).fails, []);
                leaf
            })
            .collect()
    }

    #[test]
    fn windows_and_key_names() {
        assert!(Window::new(0, 0).is_err());
        assert!(Window::new(0, LEAVES).is_ok());
        assert!(Window::new(1, LEAVES).is_err());
        assert!(Window::new(1, u64::MAX).is_err());
        assert!(Window::new(2, u64::MAX).is_err());
        assert!(Window::new(u32::MAX, u64::MAX).is_err());
        assert_eq!(Window::new(u32::MAX, 1).unwrap().leaves(), [u32::MAX]);
        assert!(Window::new(u32::MAX, 2).is_err());
        assert_eq!(Window::new(5, 3).unwrap().leaves(), [5, 6, 7]);
        assert!(validate_key_name("nightly_2026-12-11").is_ok());
        for bad in ["", "a b", "../x", "a/b"] {
            assert!(validate_key_name(bad).is_err(), "{bad:?}");
        }
        assert!(is_canonical_shard_name("0.bin"));
        assert!(is_canonical_shard_name("12.bin"));
        for other in ["00.bin", "01.bin", "tag.bin", ".bin", "-1.bin", "1.txt"] {
            assert!(!is_canonical_shard_name(other), "{other:?}");
        }
    }

    #[test]
    fn a_window_across_a_subtree() {
        let window = Window::new(1019, 11).unwrap();
        let (key, whole) = sign(window, None, 3);
        assert_eq!(whole.len(), 4);
        assert_eq!(whole[3].len(), 2 * INPUT_SIZE);
        assert_eq!(leaves_of(&key, &whole), window.leaves());

        let (other, files) = sign(window, Some("other"), 3);
        assert_ne!(other, key);
        assert_eq!(leaves_of(&other, &files), window.leaves());
        assert_eq!(&files[0][44..84], &whole[0][44..84]);
    }

    #[test]
    fn a_window_at_the_end_of_the_tree() {
        let window = Window::new(u32::MAX - 2, 3).unwrap();
        let (key, files) = sign(window, None, FILE_LEAVES);
        assert_eq!(
            leaves_of(&key, &files),
            [u32::MAX - 2, u32::MAX - 1, u32::MAX]
        );
    }

    #[test]
    fn run_writes_only_numeric_shards_and_rejects_symlinks() {
        let dir = TempDir::new("sweep");
        fs::write(dir.0.join("7.bin"), "old").unwrap();
        fs::write(dir.0.join("tag.bin"), "keep-bin").unwrap();
        fs::write(dir.0.join("00.bin"), "keep-leading-zero").unwrap();
        fs::write(dir.0.join("notes.txt"), "kept").unwrap();
        let window = Window::new(0x8000_0000 - 2, 4).unwrap();
        run(window, None, &dir.0).unwrap();
        let mut names: Vec<_> = fs::read_dir(&dir.0)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, ["0.bin", "00.bin", "notes.txt", "tag.bin"]);
        assert_eq!(
            fs::read_to_string(dir.0.join("tag.bin")).unwrap(),
            "keep-bin"
        );
        assert_eq!(
            fs::read_to_string(dir.0.join("00.bin")).unwrap(),
            "keep-leading-zero"
        );
        let file = fs::read(dir.0.join("0.bin")).unwrap();
        let (key, expected) = sign(window, None, FILE_LEAVES);
        assert_eq!(vec![file], expected);
        assert_eq!(leaves_of(&key, &expected), window.leaves());

        #[cfg(unix)]
        {
            let link_parent = TempDir::new("sweep-link");
            let link = link_parent.0.join("out-link");
            std::os::unix::fs::symlink(&dir.0, &link).unwrap();
            assert!(run(Window::new(0, 1).unwrap(), None, &link).is_err());
        }
    }

    /// 16 leaves exercises `SecretKey::over_parallel`'s parallel keygen path (`>= 16`).
    #[test]
    fn sweep_is_deterministic_between_single_and_multi_thread() {
        let window = Window::new(0x1000, 16).unwrap();
        let (par_key, par_files) = sign(window, Some("det"), FILE_LEAVES);
        let seq_secret = SecretKey::over(&labeled("sweep key det"), window.from..=window.last());
        let seq_key = seq_secret.public_key();
        assert_eq!(par_key, seq_key);
        let seq_bytes: Vec<u8> = window
            .leaves()
            .into_iter()
            .flat_map(|leaf| {
                let message = labeled_message(&format!("sweep leaf {leaf}"));
                let signature = seq_secret.sign(&message, leaf).to_bytes();
                let mut record = Vec::with_capacity(INPUT_SIZE);
                record.extend_from_slice(&seq_key);
                record.extend_from_slice(&leaf.to_be_bytes());
                record.extend_from_slice(&message);
                record.extend_from_slice(&signature);
                record
            })
            .collect();
        assert_eq!(par_files, vec![seq_bytes]);
    }
}
