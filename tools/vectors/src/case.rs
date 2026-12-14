//! A leanXMSS verification case, strict v1 `data.yaml`, `cases.json` (`version: 1`),
//! `Openings` one-time-key safety enforcement, and atomic sibling-staged replacement of owned `vectors/` files.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::bytes::{hex, unhex};
use crate::explain::{Check, Explained, explain};
use crate::json::Json;
use crate::scheme::{self, Digest, Key, LeafIndex};

/// Schema version of `cases.json` and `data.yaml`.
pub const SCHEMA_VERSION: u64 = 1;

/// The list of every case, at the top of `vectors/`.
pub const CASES_JSON: &str = "cases.json";

/// Top-level paths under `vectors/` that the generator owns and replaces.
pub const OURS: [&str; 3] = [CASES_JSON, "verify", "trace"];

/// Replacement order: directories first, publishing `cases.json` last.
const PUBLISH_ORDER: [&str; 3] = ["verify", "trace", CASES_JSON];

/// Top-level paths under `vectors/` maintained outside the generator (`sums.sh`, docs).
pub const NOT_OURS: [&str; 2] = ["SHA256SUMS", "README.md"];

/// Exact case paths exempt from the one-time-key single-digest rule: the two curated
/// `known_answer` off-sum re-openings at leaf `612` (`0x00000264`).
pub const OPENING_EXCEPTIONS: [&str; 2] = [
    "verify/known_answer/verify_reject_digit_sum_159",
    "verify/known_answer/verify_reject_digit_sum_161",
];

static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Returns true only for the two exact pinned `known_answer` digit-sum re-opening paths.
pub fn is_opening_exception(path: &str) -> bool {
    OPENING_EXCEPTIONS.contains(&path)
}

/// Returns true for lowercase ASCII/digit/underscore identifiers used in suite, family, and case names.
pub fn is_plain_ident(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
}

/// Validates a canonical corpus case path `verify/<suite>/<case>` and returns `(suite, case)`.
pub fn parse_canonical_case_path(path: &str) -> Option<(&str, &str)> {
    let mut parts = path.split('/');
    let root = parts.next()?;
    let suite = parts.next()?;
    let name = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    if root != "verify" || !is_plain_ident(suite) || !is_plain_ident(name) {
        return None;
    }
    Some((suite, name))
}

/// Parses a canonical unsigned decimal `uint32` string (`0` or `[1-9][0-9]*` in `0..=u32::MAX`).
pub fn parse_canonical_u32(text: &str) -> Result<u32, String> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("invalid uint32 {text:?}"));
    }
    if text.len() > 1 && text.starts_with('0') {
        return Err(format!("leading zero in uint32 {text:?}"));
    }
    let val: u64 = text
        .parse()
        .map_err(|_| format!("uint32 overflow {text:?}"))?;
    let leaf = u32::try_from(val).map_err(|_| format!("uint32 out of range: {val}"))?;
    if leaf.to_string() != text {
        return Err(format!("non-canonical uint32 {text:?}"));
    }
    Ok(leaf)
}

/// Guard that removes a temporary directory it exclusively created on drop.
struct OwnedTempDir(PathBuf);

impl OwnedTempDir {
    fn create_in(parent: &Path, prefix: &str) -> Result<Self, String> {
        let pid = std::process::id();
        loop {
            let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
            let candidate = parent.join(format!(".{prefix}-{pid}-{seq}"));
            match fs::create_dir(&candidate) {
                Ok(()) => return Ok(Self(candidate)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("{}: {e}", candidate.display())),
            }
        }
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for OwnedTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Public key, explicit uint32 leaf index, message, and signature bytes of a case.
/// Any byte slice may have a wrong length for size-rejection cases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub key: Vec<u8>,
    pub leaf: LeafIndex,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
}

impl Input {
    pub fn new(key: &[u8], leaf: LeafIndex, message: &[u8], signature: &[u8]) -> Self {
        Self {
            key: key.to_vec(),
            leaf,
            message: message.to_vec(),
            signature: signature.to_vec(),
        }
    }

    pub fn explain(&self) -> Explained {
        explain(&self.key, self.leaf, &self.message, &self.signature)
    }

    /// What `scheme::verify` answers (Boolean).
    pub fn verify(&self) -> bool {
        scheme::verify(&self.key, self.leaf, &self.message, &self.signature)
    }

    /// Strict v1 `data.yaml`: single-quoted lowercase hex bytes, canonical decimal `leaf_index`,
    /// Boolean `output`, exact field order, LF endings, trailing newline.
    pub fn data_yaml(&self, output: bool) -> String {
        format!(
            "input:\n  public_key: '{}'\n  leaf_index: {}\n  message: '{}'\n  signature: '{}'\noutput: {}\n",
            hex(&self.key),
            self.leaf,
            hex(&self.message),
            hex(&self.signature),
            output
        )
    }

    /// Strictly parses v1 `data.yaml`, rejecting CRLF, missing/extra newlines, wrong field
    /// names/order, duplicate/unknown fields, non-canonical `leaf_index`, non-Boolean `output`,
    /// or malformed hex.
    pub fn parse_data_yaml(text: &str) -> Result<(Self, bool), String> {
        if text.contains('\r') {
            return Err("CR line ending is not allowed".to_string());
        }
        let body = text.strip_suffix('\n').ok_or("missing trailing newline")?;
        let lines: Vec<&str> = body.split('\n').collect();
        let [l0, l1, l2, l3, l4, l5] = lines[..] else {
            return Err(format!("expected 6 lines, found {}", lines.len()));
        };
        if l0 != "input:" {
            return Err(format!("expected 'input:', found {l0:?}"));
        }
        let parse_quoted_hex = |line: &str, prefix: &str| -> Result<Vec<u8>, String> {
            let rest = line
                .strip_prefix(prefix)
                .ok_or_else(|| format!("expected prefix {prefix:?}"))?;
            let inner = rest
                .strip_prefix('\'')
                .and_then(|s| s.strip_suffix('\''))
                .ok_or_else(|| format!("expected single-quoted hex value in {line:?}"))?;
            unhex(inner)
        };
        let key = parse_quoted_hex(l1, "  public_key: ")?;
        let leaf_raw = l2
            .strip_prefix("  leaf_index: ")
            .ok_or("expected '  leaf_index: '")?;
        let leaf = parse_canonical_u32(leaf_raw)?;
        let message = parse_quoted_hex(l3, "  message: ")?;
        let signature = parse_quoted_hex(l4, "  signature: ")?;
        let output = match l5 {
            "output: true" => true,
            "output: false" => false,
            _ => return Err(format!("expected boolean output line, found {l5:?}")),
        };
        Ok((
            Self {
                key,
                leaf,
                message,
                signature,
            },
            output,
        ))
    }
}

/// The kind of key that a case is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A secret key pruned to the leaf of the case.
    Pruned,
    /// A secret key over a range of leaves.
    Range,
    /// No secret key: constructed from chain starts/siblings for a chosen root.
    Built,
}

impl Kind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Pruned => "pruned",
            Self::Range => "range",
            Self::Built => "built",
        }
    }
}

/// What a case is meant to verify or fail. The generator stops unless `explain` agrees.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Meant {
    Verifies,
    Fails(Vec<Check>),
    Rejected,
}

/// A `verify` case.
#[derive(Clone, Debug)]
pub struct Case {
    /// Directory of the case relative to `vectors/` (`verify/<suite>/<name>`).
    pub path: String,
    pub suite: String,
    pub family: String,
    pub input: Input,
    pub kind: Kind,
    pub meant: Meant,
    /// Path of the valid base case that this one modifies, if any.
    pub base: Option<String>,
}

impl Case {
    pub fn new(
        suite: &str,
        family: &str,
        name: &str,
        kind: Kind,
        meant: Meant,
        input: Input,
    ) -> Self {
        assert!(
            is_plain_ident(suite) && is_plain_ident(family) && is_plain_ident(name),
            "non-plain identifier: {suite} {family} {name}"
        );
        Self {
            path: format!("verify/{suite}/{name}"),
            suite: suite.to_string(),
            family: family.to_string(),
            input,
            kind,
            meant,
            base: None,
        }
    }

    pub fn based_on(mut self, base: &Case) -> Self {
        self.base = Some(base.path.clone());
        self
    }

    /// Entry for `cases.json`, derived purely from the case bytes via `explain`.
    fn entry(&self) -> Json {
        let explained = self.input.explain();
        let fails = explained
            .fails
            .iter()
            .map(|check| Json::string(check.as_str()));
        let mut fields = vec![
            ("path", Json::string(&self.path)),
            ("suite", Json::string(&self.suite)),
            ("family", Json::string(&self.family)),
            ("leaf", Json::Number(self.input.leaf.into())),
            ("key", Json::string(self.kind.as_str())),
            ("output", Json::Bool(explained.output())),
            ("fails", Json::Array(fails.collect())),
        ];
        if let Some(base) = &self.base {
            fields.push(("base", Json::string(base)));
        }
        Json::Object(
            fields
                .into_iter()
                .map(|(name, value)| (name.to_string(), value))
                .collect(),
        )
    }
}

/// Tracks the digest signed by every `(pk, leaf)` over all root-reaching well-sized signatures
/// (including off-sum codewords). Opening two distinct digests at one `(pk, leaf)` is an error.
#[derive(Default)]
pub struct Openings {
    opened: BTreeMap<(Key, LeafIndex), (Digest, String)>,
}

impl Openings {
    /// Records an already-computed `Explained` diagnostic without re-walking the signature.
    pub fn record_explained(
        &mut self,
        name: &str,
        key_bytes: &[u8],
        leaf: LeafIndex,
        explained: &Explained,
    ) -> Result<(), String> {
        let Some(trace) = &explained.trace else {
            return Ok(());
        };
        if explained.fails.contains(&Check::Root) {
            return Ok(());
        }
        let key: Key = key_bytes.try_into().unwrap();
        let (digest, first) = self
            .opened
            .entry((key, leaf))
            .or_insert_with(|| (trace.digest, name.to_string()));
        match *digest == trace.digest {
            true => Ok(()),
            false => Err(format!(
                "{name} and {first} are signatures of two digests by the one-time key at leaf \
                 {leaf:#010x} of {}",
                hex(&key)
            )),
        }
    }

    pub fn record(&mut self, name: &str, input: &Input) -> Result<(), String> {
        let explained = input.explain();
        self.record_explained(name, &input.key, input.leaf, &explained)
    }
}

/// All cases and auxiliary files generated in a run.
#[derive(Default)]
pub struct Vectors {
    cases: Vec<Case>,
    /// Auxiliary files (`format.md`, `trace/*.json`) by path relative to `vectors/`.
    files: BTreeMap<String, Vec<u8>>,
}

impl Vectors {
    pub fn add(&mut self, case: Case) {
        let path = &case.path;
        assert!(
            self.cases.iter().all(|other| other.path != *path),
            "two cases at {path}"
        );
        let explained = case.input.explain();
        assert_eq!(
            explained.output(),
            case.input.verify(),
            "{path}: explain and scheme::verify disagree"
        );
        match &case.meant {
            Meant::Verifies => assert_eq!(explained.fails, [], "{path} has to verify"),
            Meant::Fails(checks) => assert_eq!(explained.fails, *checks, "{path}"),
            Meant::Rejected => assert!(!explained.fails.is_empty(), "{path} has to be rejected"),
        }
        if let Some(base) = &case.base {
            assert!(
                self.cases.iter().any(|other| other.path == *base),
                "{path} has no base {base}"
            );
        }
        self.cases.push(case);
    }

    pub fn add_file(&mut self, path: &str, bytes: Vec<u8>) {
        assert!(owned(path), "{path} isn't a file owned by the generator");
        assert!(
            self.files.insert(path.to_string(), bytes).is_none(),
            "two files at {path}"
        );
    }

    /// Groups cases by `(suite, family)` preserving first-seen family order and per-family order.
    pub fn group_families(&mut self) {
        let mut families: Vec<(String, String)> = Vec::new();
        for case in &self.cases {
            let family = (case.suite.clone(), case.family.clone());
            if !families.contains(&family) {
                families.push(family);
            }
        }
        let place = |case: &Case| {
            let same =
                |family: &(String, String)| family.0 == case.suite && family.1 == case.family;
            families.iter().position(same)
        };
        self.cases.sort_by_key(place);
    }

    pub fn cases(&self) -> &[Case] {
        &self.cases
    }

    #[cfg(test)]
    pub fn file(&self, path: &str) -> Option<&[u8]> {
        self.files.get(path).map(Vec::as_slice)
    }

    /// Fails if any one-time key opens two distinct digests across all cases, permitting ONLY the
    /// two exact pinned `OPENING_EXCEPTIONS` paths.
    pub fn opened_once(&self) -> Result<(), String> {
        let mut openings = Openings::default();
        self.cases
            .iter()
            .filter(|case| !is_opening_exception(&case.path))
            .try_for_each(|case| openings.record(&case.path, &case.input))
    }

    /// `cases.json` (schema version 1).
    pub fn cases_json(&self) -> String {
        let entries = self.cases.iter().map(Case::entry).collect();
        Json::object([
            ("version", Json::Number(SCHEMA_VERSION)),
            ("cases", Json::Array(entries)),
        ])
        .to_text()
    }

    /// Every file owned and written by the generator, keyed by path relative to `vectors/`.
    pub fn files(&self) -> BTreeMap<String, Vec<u8>> {
        let mut files = self.files.clone();
        for case in &self.cases {
            let text = case.input.data_yaml(case.input.verify());
            let path = format!("{}/data.yaml", case.path);
            assert!(owned(&path), "{path} isn't a file owned by the generator");
            assert!(files.insert(path, text.into_bytes()).is_none());
        }
        assert!(
            files
                .insert(CASES_JSON.to_string(), self.cases_json().into_bytes())
                .is_none()
        );
        files
    }

    /// Convenience wrapper computing `self.files()` and writing them atomically to `dir`.
    #[cfg(test)]
    pub fn write(&self, dir: &Path) -> Result<(), String> {
        let written = self.files();
        self.write_files(dir, &written)
    }

    /// Stages `written` in a unique sibling directory on the same filesystem, verifies exact
    /// staged contents, backs up existing owned entries, publishes `verify/`, `trace/`, and
    /// `cases.json` last via rename, and rolls back on any error. Rejects symlinked roots or
    /// owned entries and leaves `NOT_OURS` untouched.
    pub fn write_files(
        &self,
        dir: &Path,
        written: &BTreeMap<String, Vec<u8>>,
    ) -> Result<(), String> {
        match fs::symlink_metadata(dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!("{}: output root is a symlink", dir.display()));
                }
                if !meta.is_dir() {
                    return Err(format!("{}: output root is not a directory", dir.display()));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            Err(e) => return Err(format!("{}: {e}", dir.display())),
        }

        // Refuse to overwrite symlinked owned entries before mutating anything.
        for name in PUBLISH_ORDER {
            let live = dir.join(name);
            match fs::symlink_metadata(&live) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    return Err(format!("{}: owned path is a symlink", live.display()));
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("{}: {e}", live.display())),
            }
        }

        let parent = match dir.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        let stage = OwnedTempDir::create_in(parent, "leanxmss-vectors-stage")?;
        let backup = OwnedTempDir::create_in(parent, "leanxmss-vectors-backup")?;

        for (path, bytes) in written {
            let full = stage.path().join(path);
            if let Some(p) = full.parent() {
                fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
            }
            fs::write(&full, bytes).map_err(|e| format!("{}: {e}", full.display()))?;
        }
        let staged_diffs = differences(written, stage.path())?;
        if !staged_diffs.is_empty() {
            return Err(format!("staging verification failed: {staged_diffs:?}"));
        }

        let mut backed_up: Vec<&str> = Vec::new();
        let mut published: Vec<&str> = Vec::new();
        let swap_result: Result<(), String> = (|| {
            for &name in &PUBLISH_ORDER {
                let live = dir.join(name);
                if fs::symlink_metadata(&live).is_ok() {
                    let bak = backup.path().join(name);
                    fs::rename(&live, &bak).map_err(|e| {
                        format!("backup {} -> {}: {e}", live.display(), bak.display())
                    })?;
                    backed_up.push(name);
                }
            }
            for &name in &PUBLISH_ORDER {
                let src = stage.path().join(name);
                if fs::symlink_metadata(&src).is_ok() {
                    let dst = dir.join(name);
                    fs::rename(&src, &dst).map_err(|e| {
                        format!("publish {} -> {}: {e}", src.display(), dst.display())
                    })?;
                    published.push(name);
                }
            }
            Ok(())
        })();

        if let Err(err) = swap_result {
            // Roll back any published entries and restore every backed-up entry.
            for &name in published.iter().rev() {
                let dst = dir.join(name);
                let _ = fs::rename(&dst, stage.path().join(name));
            }
            for &name in backed_up.iter().rev() {
                let bak = backup.path().join(name);
                let dst = dir.join(name);
                let _ = fs::rename(&bak, &dst);
            }
            return Err(err);
        }
        Ok(())
    }
}

/// Whether `path` (relative to `vectors/`) is owned by the generator.
pub fn owned(path: &str) -> bool {
    OURS.iter().any(|name| {
        path == *name
            || path
                .strip_prefix(name)
                .is_some_and(|rest| rest.starts_with('/'))
    })
}

/// Rejects a symlinked root directory before reading anything inside it.
fn ensure_real_root(dir: &Path) -> Result<bool, String> {
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!("{}: output root is a symlink", dir.display()));
            }
            if !meta.is_dir() {
                return Err(format!("{}: output root is not a directory", dir.display()));
            }
            Ok(true)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("{}: {e}", dir.display())),
    }
}

/// Reads all generator-owned files under `dir`, rejecting symlinks and special files.
pub fn owned_files(dir: &Path) -> Result<BTreeMap<String, Vec<u8>>, String> {
    if !ensure_real_root(dir)? {
        return Ok(BTreeMap::new());
    }
    fn collect(
        dir: &Path,
        path: &str,
        files: &mut BTreeMap<String, Vec<u8>>,
    ) -> Result<(), String> {
        let full = dir.join(path);
        let meta = match fs::symlink_metadata(&full) {
            Ok(meta) => meta,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(format!("{}: {e}", full.display())),
        };
        if meta.file_type().is_symlink() {
            return Err(format!("{path} is a symlink"));
        }
        if meta.is_dir() {
            let mut entries: Vec<_> = fs::read_dir(&full)
                .map_err(|e| format!("{}: {e}", full.display()))?
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| format!("{}: {e}", full.display()))?;
            entries.sort_by_key(|e| e.file_name());
            for entry in entries {
                let name = entry
                    .file_name()
                    .into_string()
                    .map_err(|_| format!("non-UTF-8 entry under {path}"))?;
                collect(dir, &format!("{path}/{name}"), files)?;
            }
        } else if meta.is_file() {
            let bytes = fs::read(&full).map_err(|e| format!("{}: {e}", full.display()))?;
            files.insert(path.to_string(), bytes);
        } else {
            return Err(format!("{path} is not a regular file or directory"));
        }
        Ok(())
    }
    let mut files = BTreeMap::new();
    for name in OURS {
        collect(dir, name, &mut files)?;
    }
    Ok(files)
}

/// Lists every discrepancy between `written` and the committed directory `committed`:
/// missing files, modified files, extra owned files, symlinks, and unowned top-level entries.
pub fn differences(
    written: &BTreeMap<String, Vec<u8>>,
    committed: &Path,
) -> Result<Vec<String>, String> {
    let exists = ensure_real_root(committed)?;
    let committed_files = owned_files(committed)?;
    let mut lines = Vec::new();
    for (path, bytes) in written {
        match committed_files.get(path) {
            None => lines.push(format!("{path} is missing")),
            Some(other) if other != bytes => {
                lines.push(format!("{path} isn't what the generator writes"))
            }
            Some(_) => {}
        }
    }
    for path in committed_files
        .keys()
        .filter(|path| !written.contains_key(*path))
    {
        lines.push(format!("{path} isn't a file that the generator writes"));
    }
    if exists {
        let mut names = Vec::new();
        for entry in fs::read_dir(committed).map_err(|e| format!("{}: {e}", committed.display()))? {
            let entry = entry.map_err(|e| format!("{}: {e}", committed.display()))?;
            let meta = fs::symlink_metadata(entry.path())
                .map_err(|e| format!("{}: {e}", entry.path().display()))?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if meta.file_type().is_symlink() {
                lines.push(format!("{name} is a symlink"));
            } else if !OURS.contains(&name.as_str()) && !NOT_OURS.contains(&name.as_str()) {
                names.push(name);
            }
        }
        names.sort();
        lines.extend(
            names
                .into_iter()
                .map(|name| format!("{name} has no writer")),
        );
    }
    Ok(lines)
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::build::{self, OneTimeKey, Pattern};
    use crate::bytes::{labeled, labeled_message};
    use crate::scheme::{KEY_SIZE, MESSAGE_SIZE, SIGNATURE_SIZE, SecretKey, TARGET_SUM};
    use std::thread;

    static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

    pub struct TempDir(pub PathBuf);

    impl TempDir {
        pub fn new(name: &str) -> Self {
            let pid = std::process::id();
            loop {
                let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                let dir =
                    std::env::temp_dir().join(format!("leanxmss-vectors-test-{pid}-{n}-{name}"));
                match fs::create_dir(&dir) {
                    Ok(()) => return Self(dir),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => panic!("{}: {e}", dir.display()),
                }
            }
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    pub fn sample() -> Vectors {
        let mut vectors = Vectors::default();
        let mut valid = Vec::new();
        for leaf in [0, 0xffff_ffff, 0xa5c3_7e19] {
            let name = format!("leaf_{leaf:08x}");
            let secret = SecretKey::over(&labeled(&format!("sample key {name}")), leaf..=leaf);
            let message = labeled_message(&format!("sample message {name}"));
            let signature = secret.sign(&message, leaf).to_bytes();
            let input = Input::new(&secret.public_key(), leaf, &message, &signature);
            let case = Case::new(
                "valid",
                "named",
                &name,
                Kind::Pruned,
                Meant::Verifies,
                input,
            );
            vectors.add(case.clone());
            valid.push(case);
        }

        for base in &valid {
            let name = base.path.rsplit('/').next().unwrap();
            let mut input = base.input.clone();
            input.signature[SIGNATURE_SIZE - 1] ^= 1;
            let case = Case::new(
                "tampered",
                "sibling",
                &format!("last_sibling_{name}"),
                Kind::Pruned,
                Meant::Fails(vec![Check::Root]),
                input,
            );
            vectors.add(case.based_on(base));

            let mut input = base.input.clone();
            input.message[0] ^= 1;
            let case = Case::new(
                "tampered",
                "message",
                &format!("message_{name}"),
                Kind::Pruned,
                Meant::Rejected,
                input,
            );
            vectors.add(case.based_on(base));

            let mut input = base.input.clone();
            input.signature.pop();
            let case = Case::new(
                "length",
                "shorter",
                &format!("shorter_{name}"),
                Kind::Pruned,
                Meant::Fails(vec![Check::Size]),
                input,
            );
            vectors.add(case.based_on(base));
        }

        for sum in [TARGET_SUM - 1, TARGET_SUM, TARGET_SUM + 1] {
            let label = format!("sample sum {sum}");
            let (param, leaf) = (build::drawn(&format!("{label} parameter")), 0x0000_0100);
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = build::drawn_path(&label);
            let key = one_time.key(&path);
            let root = one_time.root(&path);
            let mut message = [0; MESSAGE_SIZE];
            message[..32].copy_from_slice(&scheme::hash(&key));
            let first = build::drawn(&format!("{label} randomizer"));
            let randomizer =
                build::search_randomizer(&param, &root, leaf, &message, &first, Pattern::sum(sum));
            let signature = one_time
                .sign_for(&root, &message, &randomizer, &path)
                .to_bytes();
            let input = Input::new(&key, leaf, &message, &signature);
            let (suite, meant) = match sum == TARGET_SUM {
                true => ("valid", Meant::Verifies),
                false => ("codeword", Meant::Fails(vec![Check::Codeword])),
            };
            vectors.add(Case::new(
                suite,
                "sum",
                &format!("sum_{sum}"),
                Kind::Built,
                meant,
                input,
            ));
        }

        let input = Input::new(&[0; 39], 0, &[0xff; 41], &[]);
        vectors.add(Case::new(
            "length",
            "empty",
            "empty_signature",
            Kind::Built,
            Meant::Fails(vec![Check::Size]),
            input,
        ));
        vectors
    }

    #[test]
    fn concurrent_writes_do_not_collide() {
        let vectors = sample();
        let written = vectors.files();
        let vectors_ref = &vectors;
        let written_ref = &written;
        thread::scope(|s| {
            let handles: Vec<_> = (0..8)
                .map(|i| {
                    s.spawn(move || {
                        let dir = TempDir::new(&format!("conc-{i}"));
                        vectors_ref.write_files(&dir.0, written_ref).unwrap();
                        assert_eq!(
                            differences(written_ref, &dir.0).unwrap(),
                            Vec::<String>::new()
                        );
                    })
                })
                .collect();
            for h in handles {
                h.join().unwrap();
            }
        });
    }

    #[cfg(unix)]
    #[test]
    fn symlink_root_is_rejected_without_touching_target() {
        let target = TempDir::new("sym-target");
        let sentinel = target.0.join("cases.json");
        fs::write(&sentinel, "precious").unwrap();
        let parent = TempDir::new("sym-parent");
        let link = parent.0.join("vectors");
        std::os::unix::fs::symlink(&target.0, &link).unwrap();

        let vectors = sample();
        let written = vectors.files();
        assert!(vectors.write_files(&link, &written).is_err());
        assert!(differences(&written, &link).is_err());
        assert_eq!(fs::read_to_string(&sentinel).unwrap(), "precious");
    }

    #[cfg(unix)]
    #[test]
    fn rollback_preserves_old_corpus_on_replace_failure() {
        use std::os::unix::fs::PermissionsExt;

        let parent = TempDir::new("rollback-parent");
        let corpus = parent.0.join("vectors");
        let vectors = sample();
        let written = vectors.files();
        vectors.write_files(&corpus, &written).unwrap();
        let orig_cases = fs::read_to_string(corpus.join("cases.json")).unwrap();
        fs::write(corpus.join("README.md"), "readme").unwrap();

        // Make corpus directory read-only so renaming `verify` into backup fails mid-operation,
        // or make a live entry un-renameable. Verify the old corpus remains completely intact.
        fs::set_permissions(&corpus, fs::Permissions::from_mode(0o555)).unwrap();
        let res = vectors.write_files(&corpus, &written);
        fs::set_permissions(&corpus, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(res.is_err());
        assert_eq!(
            fs::read_to_string(corpus.join("cases.json")).unwrap(),
            orig_cases
        );
        assert_eq!(
            fs::read_to_string(corpus.join("README.md")).unwrap(),
            "readme"
        );
        assert_eq!(
            differences(&written, &corpus).unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn data_yaml_reads_back_and_rejects_malformed() {
        for case in sample().cases() {
            let output = case.input.verify();
            let text = case.input.data_yaml(output);
            assert_eq!(
                Input::parse_data_yaml(&text),
                Ok((case.input.clone(), output))
            );
        }
        let input = Input::new(&[0xab], 42, &[], &[1, 2]);
        let good = input.data_yaml(false);
        assert_eq!(
            good,
            "input:\n  public_key: '0xab'\n  leaf_index: 42\n  message: '0x'\n  signature: '0x0102'\noutput: false\n"
        );
        assert_eq!(Input::parse_data_yaml(&good), Ok((input, false)));

        for bad in [
            good.replace("public_key", "pubkey"),
            good.replace("leaf_index: 42", "leaf_index: 042"),
            good.replace("leaf_index: 42", "leaf_index: '42'"),
            good.replace("leaf_index: 42", "leaf_index: 0x2a"),
            good.replace("leaf_index: 42", "leaf_index: -1"),
            good.replace("leaf_index: 42", "leaf_index: +42"),
            good.replace("leaf_index: 42", "leaf_index: 4294967296"),
            good.replace("leaf_index: 42", "leaf_index: null"),
            good.replace("leaf_index: 42", "leaf_index: 42.0"),
            good.replace("output: false", "output: null"),
            good.replace("output: false", "output: no"),
            good.replace("0xab", "0xAB"),
            good.replace("'0xab'", "0xab"),
            good.replace('\n', "\r\n"),
            good.trim_end().to_string(),
            format!("{good}\n"),
        ] {
            assert!(Input::parse_data_yaml(&bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn cases_json_v1_schema_and_roundtrip() {
        let vectors = sample();
        let json = Json::parse(&vectors.cases_json()).unwrap();
        assert_eq!(json.get("version"), Some(&Json::Number(1)));
        let entries = json.get("cases").unwrap().as_array().unwrap();
        assert_eq!(entries.len(), vectors.cases().len());
        for (entry, case) in entries.iter().zip(vectors.cases()) {
            assert_eq!(
                entry.get("path").and_then(Json::as_str),
                Some(case.path.as_str())
            );
            assert_eq!(
                entry.get("suite").and_then(Json::as_str),
                Some(case.suite.as_str())
            );
            assert_eq!(
                entry.get("family").and_then(Json::as_str),
                Some(case.family.as_str())
            );
            assert_eq!(
                entry.get("leaf"),
                Some(&Json::Number(case.input.leaf.into()))
            );
            assert_eq!(
                entry.get("key").and_then(Json::as_str),
                Some(case.kind.as_str())
            );
            assert_eq!(entry.get("output"), Some(&Json::Bool(case.input.verify())));
            assert_eq!(
                entry.get("base").and_then(Json::as_str),
                case.base.as_deref()
            );
        }
        let last = entries.last().unwrap();
        assert_eq!(last.get("leaf"), Some(&Json::Number(0)));
        assert_eq!(last.get("output"), Some(&Json::Bool(false)));
        assert_eq!(
            last.get("fails"),
            Some(&Json::Array(vec![Json::string("size")]))
        );
    }

    #[test]
    fn differences_detect_missing_modified_extra_and_unowned() {
        let committed = TempDir::new("diff-committed");
        let vectors = sample();
        let written = vectors.files();
        vectors.write_files(&committed.0, &written).unwrap();
        fs::write(committed.0.join("SHA256SUMS"), "sums").unwrap();
        fs::write(committed.0.join("README.md"), "text").unwrap();
        assert_eq!(
            differences(&written, &committed.0).unwrap(),
            Vec::<String>::new()
        );

        let changed = committed.0.join("verify/valid/leaf_00000000/data.yaml");
        let text = fs::read_to_string(&changed).unwrap();
        fs::write(&changed, text.replace("output: true", "output: false")).unwrap();
        fs::remove_dir_all(committed.0.join("verify/codeword/sum_159")).unwrap();
        fs::create_dir_all(committed.0.join("verify/valid/extra")).unwrap();
        fs::write(committed.0.join("verify/valid/extra/data.yaml"), "").unwrap();
        fs::write(committed.0.join("notes.txt"), "").unwrap();
        assert_eq!(
            differences(&written, &committed.0).unwrap(),
            [
                "verify/codeword/sum_159/data.yaml is missing",
                "verify/valid/leaf_00000000/data.yaml isn't what the generator writes",
                "verify/valid/extra/data.yaml isn't a file that the generator writes",
                "notes.txt has no writer",
            ]
        );

        vectors.write_files(&committed.0, &written).unwrap();
        assert_eq!(
            differences(&written, &committed.0).unwrap(),
            ["notes.txt has no writer"]
        );
        assert_eq!(
            fs::read_to_string(committed.0.join("SHA256SUMS")).unwrap(),
            "sums"
        );
    }

    #[test]
    fn a_one_time_key_opens_one_digest() {
        assert_eq!(sample().opened_once(), Ok(()));

        let (param, leaf) = (build::drawn("openings parameter"), 3);
        let one_time = OneTimeKey::drawn("openings", &param, leaf);
        let path = build::drawn_path("openings");
        let key = one_time.key(&path);
        let root = one_time.root(&path);
        let message = labeled_message("openings message");
        let signed = |sum| {
            let first = build::drawn("openings randomizer");
            let randomizer =
                build::search_randomizer(&param, &root, leaf, &message, &first, Pattern::sum(sum));
            let digest = scheme::message_digest(&randomizer, &param, &root, leaf, &message);
            let digits = scheme::digits(&digest);
            let signature = scheme::Signature {
                randomizer,
                values: std::array::from_fn(|i| one_time.value(i, usize::from(digits[i]))),
                path,
            };
            Input::new(&key, leaf, &message, &signature.to_bytes())
        };
        let (codeword, other) = (signed(TARGET_SUM), signed(TARGET_SUM - 1));

        let mut openings = Openings::default();
        assert_eq!(openings.record("first", &codeword), Ok(()));
        assert_eq!(openings.record("again", &codeword), Ok(()));
        let mut changed = codeword.clone();
        changed.signature[scheme::VALUES_AT] ^= 1;
        assert_eq!(openings.record("changed", &changed), Ok(()));
        let mut shorter = codeword.clone();
        shorter.signature.pop();
        assert_eq!(openings.record("shorter", &shorter), Ok(()));
        let error = openings.record("second", &other).unwrap_err();
        assert!(
            error.starts_with("second and first are signatures of two digests"),
            "{error}"
        );
        assert!(error.contains("leaf 0x00000003"), "{error}");

        assert!(is_opening_exception(
            "verify/known_answer/verify_reject_digit_sum_159"
        ));
        assert!(is_opening_exception(
            "verify/known_answer/verify_reject_digit_sum_161"
        ));
        assert!(!is_opening_exception(
            "verify/known_answer/verify_reject_digit_sum_158"
        ));
        assert!(!is_opening_exception(
            "verify/codeword/sum_159_leaf_00000000"
        ));
    }

    #[test]
    #[should_panic(expected = "has to verify")]
    fn a_case_that_is_meant_to_verify_has_to() {
        let mut vectors = Vectors::default();
        let input = Input::new(&[0; KEY_SIZE], 0, &[0; MESSAGE_SIZE], &[0; SIGNATURE_SIZE]);
        vectors.add(Case::new(
            "valid",
            "zeros",
            "zeros",
            Kind::Built,
            Meant::Verifies,
            input,
        ));
    }
}
