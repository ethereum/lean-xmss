//! The 10 verification suites, their `format.md` files, and 3 verification traces.

use std::path::Path;

use crate::case::{Case, Input, Meant, Vectors};
use crate::explain::{self, Trace};
use crate::scheme::{
    self, Digest, Key, LeafIndex, Message, PublicParam, SIGNATURE_SIZE, Signature,
};
use crate::trace;

mod codeword;
mod degenerate;
mod known_answer;
mod leaf_index;
mod length;
mod root;
mod shared_key;
mod tampered;
mod transplant;
mod valid;

#[cfg(test)]
pub mod tests;

/// A well-sized signature with its public key, explicit leaf index, and message.
#[derive(Clone, Debug)]
pub struct Signed {
    pub key: Key,
    pub leaf: LeafIndex,
    pub message: Message,
    pub signature: Signature,
}

impl Signed {
    pub fn of(input: &Input) -> Self {
        let signature: &[u8; SIGNATURE_SIZE] = input.signature[..].try_into().unwrap();
        Self {
            key: input.key[..].try_into().unwrap(),
            leaf: input.leaf,
            message: input.message[..].try_into().unwrap(),
            signature: Signature::from_bytes(signature),
        }
    }

    pub fn input(&self) -> Input {
        Input::new(
            &self.key,
            self.leaf,
            &self.message,
            &self.signature.to_bytes(),
        )
    }

    pub fn root(&self) -> Digest {
        scheme::root_of(&self.key)
    }

    pub fn param(&self) -> PublicParam {
        scheme::param_of(&self.key)
    }

    pub fn trace(&self) -> Trace {
        explain::walk(&self.key, self.leaf, &self.message, &self.signature)
    }
}

/// A verifying base case modified by rejection suites.
#[derive(Clone, Debug)]
pub struct Base {
    pub case: Case,
    pub signed: Signed,
}

impl Base {
    pub fn of(case: Case) -> Self {
        let signed = Signed::of(&case.input);
        Self { case, signed }
    }

    pub fn name(&self) -> &str {
        self.case.path.rsplit('/').next().unwrap()
    }

    pub fn with_signature(&self, change: impl FnOnce(&mut Signature)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.signature);
        signed.input()
    }

    pub fn with_leaf(&self, change: impl FnOnce(&mut LeafIndex)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.leaf);
        signed.input()
    }

    pub fn with_key(&self, change: impl FnOnce(&mut Key)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.key);
        signed.input()
    }

    pub fn with_message(&self, change: impl FnOnce(&mut Message)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.message);
        signed.input()
    }

    pub fn changed(
        &self,
        suite: &str,
        family: &str,
        name: &str,
        meant: Meant,
        input: Input,
    ) -> Case {
        Case::new(suite, family, name, self.case.kind, meant, input).based_on(&self.case)
    }
}

/// The two boundary bits flipped per part: low bit of first byte, high bit of last byte.
pub const ENDS: [(&str, bool); 2] = [("first_byte", false), ("last_byte", true)];

pub fn flip_end(bytes: &mut [u8], last: bool) {
    match last {
        false => bytes[0] ^= 0x01,
        true => *bytes.last_mut().unwrap() ^= 0x80,
    }
}

/// Builds all 10 suites, their `format.md` files, and the 3 verification traces.
/// Curated golden input is read from `fixtures/known_answer/`.
pub fn all(fixtures: &Path) -> Vectors {
    let mut all = Vectors::default();
    let known = known_answer::add(&mut all, fixtures);
    let valid = valid::add(&mut all);
    leaf_index::add(&mut all, &valid);
    codeword::add(&mut all);
    tampered::add(&mut all, &valid);
    transplant::add(&mut all, &valid);
    root::add(&mut all, &valid);
    length::add(&mut all, &valid);
    degenerate::add(&mut all);
    shared_key::add(&mut all, &known);
    all.group_families();

    for (suite, text) in FORMATS {
        all.add_file(
            &format!("verify/{suite}/format.md"),
            text.as_bytes().to_vec(),
        );
    }
    for case in [
        &valid.get("leaf_00000000").case,
        &valid.get("leaf_ffffffff").case,
        &known.case,
    ] {
        let (path, text) = trace::file(case);
        all.add_file(&path, text.into_bytes());
    }
    all
}

pub const FORMATS: [(&str, &str); 10] = [
    (known_answer::SUITE, include_str!("known_answer.md")),
    (valid::SUITE, include_str!("valid.md")),
    (leaf_index::SUITE, include_str!("leaf_index.md")),
    (codeword::SUITE, include_str!("codeword.md")),
    (tampered::SUITE, include_str!("tampered.md")),
    (transplant::SUITE, include_str!("transplant.md")),
    (root::SUITE, include_str!("root.md")),
    (length::SUITE, include_str!("length.md")),
    (degenerate::SUITE, include_str!("degenerate.md")),
    (shared_key::SUITE, include_str!("shared_key.md")),
];
