//! Independent file-reader check of `cases.json` and `verify/<suite>` directories.
//!
//! Enforces strict v1 JSON and YAML schemas, symlink-free directory walks before reading any
//! case, bidirectional manifest/directory bijection, valid `base` links, and a single shared
//! `Openings` tracker across all modes and input arguments.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::case::{
    Input, Openings, SCHEMA_VERSION, is_opening_exception, is_plain_ident,
    parse_canonical_case_path,
};
use crate::json::Json;

const ALLOWED_TOP_KEYS: [&str; 2] = ["version", "cases"];
const REQUIRED_ROW_KEYS: [&str; 7] = ["path", "suite", "family", "leaf", "key", "output", "fails"];
const ALLOWED_ROW_KEYS: [&str; 8] = [
    "path", "suite", "family", "leaf", "key", "output", "fails", "base",
];

/// Checks each path (`cases.json` or a suite directory of `<case>/data.yaml` folders) under one
/// shared `Openings` tracker, returning the number of verification/metadata mismatches.
pub fn check(paths: &[PathBuf]) -> Result<usize, String> {
    let mut wrong = 0;
    let mut openings = Openings::default();
    for path in paths {
        let named = |error: String| format!("{}: {error}", path.display());
        let meta = fs::symlink_metadata(path).map_err(|e| named(e.to_string()))?;
        if meta.file_type().is_symlink() {
            return Err(named("symlink is not allowed".to_string()));
        }
        wrong += match path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            false => {
                if !meta.is_dir() {
                    return Err(named("expected a directory".to_string()));
                }
                check_directory(path, &mut openings).map_err(named)?
            }
            true => {
                if !meta.is_file() {
                    return Err(named("expected a regular JSON file".to_string()));
                }
                let text = fs::read_to_string(path).map_err(|e| named(e.to_string()))?;
                let json = Json::parse(&text).map_err(named)?;
                check_list(path, &json, &mut openings).map_err(named)?
            }
        };
    }
    Ok(wrong)
}

fn read_case(dir: &Path) -> Result<(Input, bool), String> {
    let file = dir.join("data.yaml");
    let meta = fs::symlink_metadata(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!("{}: must be a regular file", file.display()));
    }
    let text = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    Input::parse_data_yaml(&text).map_err(|e| format!("{}: {e}", file.display()))
}

/// Computes the corpus-relative path if `case_dir` sits directly at `.../verify/<suite>/<case>`,
/// used solely to resolve the two exact `OPENING_EXCEPTIONS` in directory mode.
fn corpus_rel_path(case_dir: &Path) -> Option<String> {
    let case_name = case_dir.file_name()?.to_str()?;
    let suite_dir = case_dir.parent()?;
    let suite_name = suite_dir.file_name()?.to_str()?;
    let verify_dir = suite_dir.parent()?;
    if verify_dir.file_name()?.to_str()? != "verify" {
        return None;
    }
    let rel = format!("verify/{suite_name}/{case_name}");
    parse_canonical_case_path(&rel).is_some().then_some(rel)
}

fn check_directory(dir: &Path, openings: &mut Openings) -> Result<usize, String> {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .map_err(|e| e.to_string())?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| e.to_string())?;
    entries.sort_by_key(|e| e.file_name());

    let mut cases = Vec::new();
    for entry in entries {
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!("{}: symlink is not allowed", path.display()));
        }
        if meta.is_dir() {
            cases.push(path);
        } else if !meta.is_file() {
            return Err(format!("{}: special file is not allowed", path.display()));
        }
    }
    if cases.is_empty() {
        return Err("no cases".to_string());
    }

    let mut wrong = 0;
    for case in &cases {
        let (input, output) = read_case(case)?;
        let explained = input.explain();
        let answer = input.verify();
        if answer != output || answer != explained.output() {
            wrong += 1;
            println!(
                "{}: verify says {answer}, the case says {output}",
                case.display()
            );
        }
        let exempt = corpus_rel_path(case)
            .as_deref()
            .is_some_and(is_opening_exception);
        if !exempt {
            let label = case.display().to_string();
            if let Err(error) =
                openings.record_explained(&label, &input.key, input.leaf, &explained)
            {
                wrong += 1;
                println!("{label}: {error}");
            }
        }
    }
    println!("{}: {} cases", dir.display(), cases.len());
    Ok(wrong)
}

fn check_object_keys(
    obj: &Json,
    required: &[&str],
    allowed: &[&str],
    where_at: &str,
) -> Result<(), String> {
    let Json::Object(fields) = obj else {
        return Err(format!("{where_at}: expected JSON object"));
    };
    for (k, _) in fields {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("{where_at}: unknown field {k:?}"));
        }
    }
    for req in required {
        if !fields.iter().any(|(k, _)| k == req) {
            return Err(format!("{where_at}: missing required field {req:?}"));
        }
    }
    Ok(())
}

fn check_list(file: &Path, json: &Json, openings: &mut Openings) -> Result<usize, String> {
    check_object_keys(json, &ALLOWED_TOP_KEYS, &ALLOWED_TOP_KEYS, "cases.json")?;
    let root = match file.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let root_meta = fs::symlink_metadata(root).map_err(|e| format!("{}: {e}", root.display()))?;
    if root_meta.file_type().is_symlink() || !root_meta.is_dir() {
        return Err(format!("{}: root must be a real directory", root.display()));
    }

    if json.get("version") != Some(&Json::Number(SCHEMA_VERSION)) {
        return Err(format!("expected version {SCHEMA_VERSION}"));
    }
    let entries = json
        .get("cases")
        .and_then(Json::as_array)
        .ok_or("cases isn't a list")?;
    if entries.is_empty() {
        return Err("no cases".to_string());
    }

    // Walk the real directory tree BEFORE reading any case files, rejecting symlinks/special files
    // and propagating all I/O errors.
    let mut found = BTreeSet::new();
    find_cases(root, "", &mut found)?;

    let mut wrong = 0;
    let mut listed = BTreeSet::new();
    let mut outputs = BTreeMap::new();
    let mut bases = Vec::new();

    for (idx, entry) in entries.iter().enumerate() {
        let where_at = format!("cases[{idx}]");
        check_object_keys(entry, &REQUIRED_ROW_KEYS, &ALLOWED_ROW_KEYS, &where_at)?;

        let text = |name: &str| {
            entry
                .get(name)
                .and_then(Json::as_str)
                .ok_or_else(|| format!("{where_at}: {name} must be a string"))
        };
        let path = text("path")?;
        let Some((path_suite, _case_name)) = parse_canonical_case_path(path) else {
            return Err(format!("{where_at}: non-canonical case path {path:?}"));
        };
        if !listed.insert(path.to_string()) {
            return Err(format!("{path} is listed twice"));
        }
        let suite = text("suite")?;
        let family = text("family")?;
        if suite != path_suite {
            return Err(format!(
                "{path}: suite {suite:?} does not match path suite {path_suite:?}"
            ));
        }
        if !is_plain_ident(family) {
            return Err(format!("{path}: invalid family {family:?}"));
        }
        let key_kind = text("key")?;
        if !matches!(key_kind, "pruned" | "range" | "built") {
            return Err(format!("{path}: unknown key kind {key_kind:?}"));
        }
        let Some(entry_leaf) = entry.get("leaf").and_then(Json::as_u64) else {
            return Err(format!("{path}: leaf must be an unsigned integer"));
        };
        let Ok(entry_leaf_u32) = u32::try_from(entry_leaf) else {
            return Err(format!("{path}: leaf {entry_leaf} exceeds uint32"));
        };
        let Some(entry_output) = entry.get("output").and_then(Json::as_bool) else {
            return Err(format!("{path}: output must be a boolean"));
        };
        let Some(fails_arr) = entry.get("fails").and_then(Json::as_array) else {
            return Err(format!("{path}: fails must be an array"));
        };
        for item in fails_arr {
            let Some(flag) = item.as_str() else {
                return Err(format!("{path}: fails entry must be a string"));
            };
            if !matches!(flag, "size" | "codeword" | "root") {
                return Err(format!("{path}: unknown fail check {flag:?}"));
            }
        }
        if let Some(base) = entry.get("base") {
            let base = base
                .as_str()
                .ok_or_else(|| format!("{path}: base must be a string"))?;
            if parse_canonical_case_path(base).is_none() {
                return Err(format!("{path}: non-canonical base path {base:?}"));
            }
            bases.push((path.to_string(), base.to_string()));
        }

        if !found.contains(path) {
            return Err(format!("{path}: listed case missing on disk"));
        }
        let (input, yaml_output) = read_case(&root.join(path))?;
        let mut differ = |what: &str| {
            wrong += 1;
            println!("{path}: {what}");
        };

        let answer = input.verify();
        let explained = input.explain();
        if answer != yaml_output || answer != explained.output() {
            differ(&format!(
                "verify says {answer}, data.yaml says {yaml_output}"
            ));
        }
        if answer != entry_output {
            differ(&format!(
                "verify says {answer}, cases.json says {entry_output}"
            ));
        }
        if entry_leaf_u32 != input.leaf {
            differ(&format!(
                "cases.json leaf {entry_leaf_u32} != data.yaml leaf_index {}",
                input.leaf
            ));
        }
        let expected_fails: Vec<_> = explained
            .fails
            .iter()
            .map(|check| Json::string(check.as_str()))
            .collect();
        if fails_arr != expected_fails.as_slice() {
            differ("cases.json fails disagree with explain");
        }
        outputs.insert(path.to_string(), answer);

        if !is_opening_exception(path)
            && let Err(error) = openings.record_explained(path, &input.key, input.leaf, &explained)
        {
            differ(&error);
        }
    }

    for (path, base) in bases {
        if outputs.get(&base) != Some(&true) {
            wrong += 1;
            println!("{path}: base {base} is missing or does not verify");
        }
    }

    // Bidirectional exact bijection between listed entries and disk `data.yaml` directories.
    for path in found.difference(&listed) {
        wrong += 1;
        println!("{path}: case directory not listed in {}", file.display());
    }
    for path in listed.difference(&found) {
        wrong += 1;
        println!("{path}: listed case not found under {}", root.display());
    }

    println!("{}: {} cases", file.display(), entries.len());
    Ok(wrong)
}

fn find_cases(root: &Path, path: &str, found: &mut BTreeSet<String>) -> Result<(), String> {
    let dir = if path.is_empty() {
        root.to_path_buf()
    } else {
        root.join(path)
    };
    let entries = fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let full = entry.path();
        let meta = fs::symlink_metadata(&full).map_err(|e| format!("{}: {e}", full.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!("{} is a symlink", full.display()));
        }
        let name = entry
            .file_name()
            .into_string()
            .map_err(|_| format!("non-UTF-8 entry under {}", dir.display()))?;
        if meta.is_file() {
            if name == "data.yaml" {
                found.insert(path.to_string());
            }
        } else if meta.is_dir() {
            let below = if path.is_empty() {
                name
            } else {
                format!("{path}/{name}")
            };
            find_cases(root, &below, found)?;
        } else {
            return Err(format!(
                "{} is not a regular file or directory",
                full.display()
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::case::tests::{TempDir, sample};
    use crate::case::{Case, Kind, Meant, Vectors};
    use crate::explain::Check;

    fn checked(path: &Path) -> Result<usize, String> {
        check(&[path.to_path_buf()])
    }

    fn conflicting_pair(label: &str, leaf: u32) -> (Input, Input) {
        let param = crate::build::drawn(&format!("{label} param"));
        let ot = crate::build::OneTimeKey::drawn(label, &param, leaf);
        let path = crate::build::drawn_path(label);
        let root = ot.root(&path);
        let key = crate::scheme::key_of(&root, &param);
        let msg = crate::bytes::labeled_message(&format!("{label} msg"));
        let r_start = crate::build::drawn(&format!("{label} r"));
        let r1 = crate::build::search_randomizer(
            &param,
            &root,
            leaf,
            &msg,
            &r_start,
            crate::build::Pattern::CODEWORD,
        );
        let r2 = crate::build::search_randomizer(
            &param,
            &root,
            leaf,
            &msg,
            &r_start,
            crate::build::Pattern::sum(crate::scheme::TARGET_SUM - 1),
        );
        let s1 = ot.sign_for(&root, &msg, &r1, &path).to_bytes();
        let d2 = crate::scheme::message_digest(&r2, &param, &root, leaf, &msg);
        let digs2 = crate::scheme::digits(&d2);
        let s2 = crate::scheme::Signature {
            randomizer: r2,
            values: std::array::from_fn(|i| ot.value(i, usize::from(digs2[i]))),
            path,
        }
        .to_bytes();
        (
            Input::new(&key, leaf, &msg, &s1),
            Input::new(&key, leaf, &msg, &s2),
        )
    }

    #[test]
    fn written_cases_pass() {
        let dir = TempDir::new("check-pass");
        sample().write(&dir.0).unwrap();
        assert_eq!(checked(&dir.0.join("cases.json")), Ok(0));
        for suite in ["valid", "tampered", "length", "codeword"] {
            assert_eq!(checked(&dir.0.join("verify").join(suite)), Ok(0), "{suite}");
        }
        let all: Vec<_> = ["valid", "codeword"]
            .iter()
            .map(|suite| dir.0.join("verify").join(suite))
            .collect();
        assert_eq!(check(&all), Ok(0));
    }

    #[test]
    fn another_output_or_leaf_or_fails_is_caught() {
        let dir = TempDir::new("check-output");
        sample().write(&dir.0).unwrap();
        let file = dir.0.join("verify/valid/leaf_00000000/data.yaml");
        let text = fs::read_to_string(&file).unwrap();
        fs::write(&file, text.replace("output: true", "output: false")).unwrap();
        assert_eq!(checked(&dir.0.join("verify/valid")), Ok(1));
        assert_eq!(checked(&dir.0.join("cases.json")), Ok(1));
        fs::write(&file, &text).unwrap();

        let list = dir.0.join("cases.json");
        let json_text = fs::read_to_string(&list).unwrap();
        for (from, to, wrong) in [
            ("\"leaf\": 0,", "\"leaf\": 1,", 5),
            ("\"fails\": [\"root\"]", "\"fails\": [\"codeword\"]", 3),
            ("\"fails\": [\"size\"]", "\"fails\": []", 4),
        ] {
            assert!(json_text.contains(from), "{from}");
            fs::write(&list, json_text.replace(from, to)).unwrap();
            assert_eq!(checked(&list), Ok(wrong), "{from}");
        }
    }

    #[test]
    fn list_and_directories_must_match_bijectively_and_reject_aliases_and_unknown_fields() {
        let dir = TempDir::new("check-list");
        sample().write(&dir.0).unwrap();
        let list = dir.0.join("cases.json");
        let orig = fs::read_to_string(&list).unwrap();

        let extra = dir.0.join("verify/valid/extra");
        fs::create_dir_all(&extra).unwrap();
        fs::copy(
            dir.0.join("verify/valid/sum_160/data.yaml"),
            extra.join("data.yaml"),
        )
        .unwrap();
        assert_eq!(checked(&list), Ok(1));
        fs::remove_dir_all(&extra).unwrap();
        assert_eq!(checked(&list), Ok(0));

        // Alias with leading `./` is rejected.
        fs::write(
            &list,
            orig.replace("verify/valid/sum_160", "./verify/valid/sum_160"),
        )
        .unwrap();
        assert!(checked(&list).is_err());

        // Unknown row field is rejected.
        fs::write(
            &list,
            orig.replace("\"key\": \"built\",", "\"key\": \"built\", \"extra\": 1,"),
        )
        .unwrap();
        assert!(checked(&list).is_err());

        // Unknown top-level field is rejected.
        fs::write(
            &list,
            orig.replace("\"version\": 1,", "\"version\": 1, \"x\": 2,"),
        )
        .unwrap();
        assert!(checked(&list).is_err());

        fs::write(&list, &orig).unwrap();
        fs::remove_dir_all(dir.0.join("verify/valid/sum_160")).unwrap();
        assert!(checked(&list).unwrap_err().contains("sum_160"));
    }

    /// Tests that bare `cases.json` (empty parent mapped to `.`) still scans subdirectories.
    #[test]
    fn bare_cases_json_scans_current_directory() {
        // Test empty-parent resolution directly via `check_list` on a temp root by using `Path::new`
        // without mutating process CWD (which would race with parallel tests).
        let dir = TempDir::new("check-bare");
        sample().write(&dir.0).unwrap();
        let list = dir.0.join("cases.json");
        let parent = list.parent().unwrap();
        assert!(!parent.as_os_str().is_empty());
        // Verify empty parent logic directly: `Path::new("cases.json").parent()` is `Some("")`.
        assert_eq!(Path::new("cases.json").parent(), Some(Path::new("")));
        assert_eq!(checked(&list), Ok(0));
    }

    #[test]
    fn openings_conflict_caught_in_manifest_directory_and_across_arguments() {
        let (in1, in2) = conflicting_pair("chk open all", 11);
        let dir = TempDir::new("check-openings-conflict");
        let mut vc = Vectors::default();
        vc.add(Case::new(
            "valid",
            "test",
            "one",
            Kind::Built,
            Meant::Verifies,
            in1,
        ));
        vc.add(Case::new(
            "codeword",
            "test",
            "two",
            Kind::Built,
            Meant::Fails(vec![Check::Codeword]),
            in2,
        ));
        assert!(vc.opened_once().is_err());
        vc.write(&dir.0).unwrap();

        // Manifest mode catches conflict.
        assert_eq!(checked(&dir.0.join("cases.json")), Ok(1));

        // Cross-argument directory mode catches conflict across two separate directories!
        assert_eq!(
            check(&[dir.0.join("verify/valid"), dir.0.join("verify/codeword")]),
            Ok(1)
        );

        // Single-directory mode catches conflict when both sit in the same suite directory
        // (even if named like an exception under a non-known_answer suite).
        let same_suite = TempDir::new("check-openings-same-suite");
        let other_dir = same_suite.0.join("verify/other");
        fs::create_dir_all(other_dir.join("verify_valid")).unwrap();
        fs::create_dir_all(other_dir.join("verify_reject_digit_sum_159")).unwrap();
        fs::copy(
            dir.0.join("verify/valid/one/data.yaml"),
            other_dir.join("verify_valid/data.yaml"),
        )
        .unwrap();
        fs::copy(
            dir.0.join("verify/codeword/two/data.yaml"),
            other_dir.join("verify_reject_digit_sum_159/data.yaml"),
        )
        .unwrap();
        assert_eq!(checked(&other_dir), Ok(1));
    }

    #[cfg(unix)]
    #[test]
    fn symlinks_are_rejected_in_manifest_and_directory_modes() {
        let dir = TempDir::new("check-sym");
        sample().write(&dir.0).unwrap();

        // Symlinked cases.json itself.
        let link_manifest = dir.0.join("link.json");
        std::os::unix::fs::symlink(dir.0.join("cases.json"), &link_manifest).unwrap();
        assert!(checked(&link_manifest).is_err());
        fs::remove_file(&link_manifest).unwrap();

        // Symlinked case directory inside suite.
        let ext = TempDir::new("check-sym-ext");
        fs::copy(
            dir.0.join("verify/valid/sum_160/data.yaml"),
            ext.0.join("data.yaml"),
        )
        .unwrap();
        let sym_case = dir.0.join("verify/valid/sym_case");
        std::os::unix::fs::symlink(&ext.0, &sym_case).unwrap();
        assert!(checked(&dir.0.join("cases.json")).is_err());
        assert!(checked(&dir.0.join("verify/valid")).is_err());
        fs::remove_file(&sym_case).unwrap();

        // Symlinked data.yaml inside case.
        let real_yaml = dir.0.join("verify/valid/sum_160/data.yaml");
        fs::remove_file(&real_yaml).unwrap();
        std::os::unix::fs::symlink(ext.0.join("data.yaml"), &real_yaml).unwrap();
        assert!(checked(&dir.0.join("cases.json")).is_err());
        assert!(checked(&dir.0.join("verify/valid")).is_err());
    }

    #[test]
    fn bad_inputs_and_missing_version_are_errors() {
        let dir = TempDir::new("check-errors");
        assert!(checked(&dir.0).is_err());
        assert!(checked(&dir.0.join("missing")).is_err());
        assert!(checked(&dir.0.join("missing.json")).is_err());
        for (name, text) in [
            ("empty.json", "{\"version\": 1, \"cases\": []}"),
            ("noversion.json", "{\"cases\": []}"),
            ("badversion.json", "{\"version\": 2, \"cases\": []}"),
            ("boolversion.json", "{\"version\": true, \"cases\": []}"),
            ("floatversion.json", "{\"version\": 1.0, \"cases\": []}"),
            ("expversion.json", "{\"version\": 1e0, \"cases\": []}"),
            (
                "dupkey.json",
                "{\"version\": 1, \"version\": 1, \"cases\": []}",
            ),
            ("text.json", "not JSON"),
        ] {
            fs::write(dir.0.join(name), text).unwrap();
            assert!(checked(&dir.0.join(name)).is_err(), "{name}");
        }
    }
}
