//! A small JSON reader and writer, so that the generator needs zero external crates.
//!
//! It has what the files here use: objects, arrays, strings, `true`, `false`, `null`, and whole
//! numbers that aren't negative. The writer keeps the fields of an object in the order they were
//! given, and its text is the same on every run.

use crate::bytes;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(u64),
    String(String),
    Array(Vec<Json>),
    /// The fields in the order of the file. A name is there once.
    Object(Vec<(String, Json)>),
}

impl Json {
    /// An object with these fields.
    pub fn object<const K: usize>(fields: [(&str, Json); K]) -> Self {
        Self::Object(
            fields
                .into_iter()
                .map(|(name, value)| (name.to_string(), value))
                .collect(),
        )
    }

    pub fn string(text: &str) -> Self {
        Self::String(text.to_string())
    }

    /// The bytes as a `0x` hex string.
    pub fn hex(bytes: &[u8]) -> Self {
        Self::String(bytes::hex(bytes))
    }

    /// The field `name` of an object.
    pub fn get(&self, name: &str) -> Option<&Json> {
        let Self::Object(fields) = self else {
            return None;
        };
        fields
            .iter()
            .find(|(field, _)| field == name)
            .map(|(_, value)| value)
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(text) => Some(text),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(value) => Some(*value),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Number(value) => Some(*value),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    /// The bytes of a `0x` hex string.
    #[cfg(test)]
    pub fn as_bytes(&self) -> Option<Vec<u8>> {
        bytes::unhex(self.as_str()?).ok()
    }

    /// The text of a file: two spaces per level, a field per line, and a newline at the end. An
    /// array of values that aren't arrays or objects is on one line.
    pub fn to_text(&self) -> String {
        let mut text = String::new();
        self.write(&mut text, 0);
        text.push('\n');
        text
    }

    fn write(&self, text: &mut String, depth: usize) {
        let indent = |text: &mut String, depth: usize| {
            text.push('\n');
            text.push_str(&"  ".repeat(depth));
        };
        match self {
            Self::Null => text.push_str("null"),
            Self::Bool(value) => text.push_str(&value.to_string()),
            Self::Number(value) => text.push_str(&value.to_string()),
            Self::String(value) => write_string(text, value),
            Self::Array(items) if items.is_empty() => text.push_str("[]"),
            Self::Array(items) if items.iter().all(Self::is_plain) => {
                text.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        text.push_str(", ");
                    }
                    item.write(text, depth);
                }
                text.push(']');
            }
            Self::Array(items) => {
                text.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        text.push(',');
                    }
                    indent(text, depth + 1);
                    item.write(text, depth + 1);
                }
                indent(text, depth);
                text.push(']');
            }
            Self::Object(fields) if fields.is_empty() => text.push_str("{}"),
            Self::Object(fields) => {
                text.push('{');
                for (i, (name, value)) in fields.iter().enumerate() {
                    if i != 0 {
                        text.push(',');
                    }
                    indent(text, depth + 1);
                    write_string(text, name);
                    text.push_str(": ");
                    value.write(text, depth + 1);
                }
                indent(text, depth);
                text.push('}');
            }
        }
    }

    fn is_plain(&self) -> bool {
        !matches!(self, Self::Array(_) | Self::Object(_))
    }

    /// The value that `text` is, which has nothing after it but white space.
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut reader = Reader {
            text: text.as_bytes(),
            at: 0,
        };
        let value = reader.value(0)?;
        reader.space();
        match reader.at == reader.text.len() {
            true => Ok(value),
            false => Err(reader.error("something after the value")),
        }
    }
}

fn write_string(text: &mut String, value: &str) {
    text.push('"');
    for c in value.chars() {
        match c {
            '"' => text.push_str("\\\""),
            '\\' => text.push_str("\\\\"),
            '\n' => text.push_str("\\n"),
            '\r' => text.push_str("\\r"),
            '\t' => text.push_str("\\t"),
            c if (c as u32) < 0x20 => text.push_str(&format!("\\u{:04x}", c as u32)),
            c => text.push(c),
        }
    }
    text.push('"');
}

/// How deep arrays and objects can be inside each other.
const MAX_DEPTH: usize = 32;

struct Reader<'a> {
    text: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn error(&self, what: &str) -> String {
        format!("{what} at byte {} of the JSON", self.at)
    }

    fn space(&mut self) {
        while matches!(self.text.get(self.at), Some(b' ' | b'\n' | b'\r' | b'\t')) {
            self.at += 1;
        }
    }

    fn take(&mut self, word: &str) -> bool {
        let found = self.text[self.at..].starts_with(word.as_bytes());
        if found {
            self.at += word.len();
        }
        found
    }

    fn value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > MAX_DEPTH {
            return Err(self.error("too many levels"));
        }
        self.space();
        match self.text.get(self.at) {
            Some(b'{') => self.object(depth),
            Some(b'[') => self.array(depth),
            Some(b'"') => Ok(Json::String(self.string()?)),
            Some(b'0'..=b'9') => self.number(),
            _ if self.take("true") => Ok(Json::Bool(true)),
            _ if self.take("false") => Ok(Json::Bool(false)),
            _ if self.take("null") => Ok(Json::Null),
            _ => Err(self.error("no value")),
        }
    }

    fn object(&mut self, depth: usize) -> Result<Json, String> {
        self.at += 1;
        let mut fields: Vec<(String, Json)> = Vec::new();
        self.space();
        if self.take("}") {
            return Ok(Json::Object(fields));
        }
        loop {
            self.space();
            if self.text.get(self.at) != Some(&b'"') {
                return Err(self.error("no name of a field"));
            }
            let name = self.string()?;
            if fields.iter().any(|(field, _)| *field == name) {
                return Err(self.error(&format!("the field {name} is there twice")));
            }
            self.space();
            if !self.take(":") {
                return Err(self.error("no colon after the name of a field"));
            }
            fields.push((name, self.value(depth + 1)?));
            self.space();
            if self.take("}") {
                return Ok(Json::Object(fields));
            }
            if !self.take(",") {
                return Err(self.error("no comma between two fields"));
            }
        }
    }

    fn array(&mut self, depth: usize) -> Result<Json, String> {
        self.at += 1;
        let mut items = Vec::new();
        self.space();
        if self.take("]") {
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.value(depth + 1)?);
            self.space();
            if self.take("]") {
                return Ok(Json::Array(items));
            }
            if !self.take(",") {
                return Err(self.error("no comma between two items"));
            }
        }
    }

    fn string(&mut self) -> Result<String, String> {
        self.at += 1;
        let mut bytes = Vec::new();
        loop {
            let Some(&byte) = self.text.get(self.at) else {
                return Err(self.error("a string that doesn't end"));
            };
            self.at += 1;
            match byte {
                b'"' => break,
                b'\\' => {
                    let Some(&escape) = self.text.get(self.at) else {
                        return Err(self.error("a string that doesn't end"));
                    };
                    self.at += 1;
                    let c = match escape {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => self.unicode()?,
                        _ => return Err(self.error("an escape that JSON doesn't have")),
                    };
                    bytes.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
                }
                0..0x20 => return Err(self.error("a control character in a string")),
                byte => bytes.push(byte),
            }
        }
        String::from_utf8(bytes).map_err(|_| self.error("a string that isn't UTF-8"))
    }

    fn unicode(&mut self) -> Result<char, String> {
        let digits = self
            .text
            .get(self.at..self.at + 4)
            .and_then(|digits| std::str::from_utf8(digits).ok())
            .filter(|digits| digits.bytes().all(|digit| digit.is_ascii_hexdigit()))
            .ok_or_else(|| self.error("a \\u escape without four hex digits"))?;
        let code = u32::from_str_radix(digits, 16).unwrap();
        self.at += 4;
        char::from_u32(code).ok_or_else(|| self.error("a \\u escape of half a character"))
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.at;
        while matches!(self.text.get(self.at), Some(b'0'..=b'9')) {
            self.at += 1;
        }
        let digits = std::str::from_utf8(&self.text[start..self.at]).unwrap();
        if digits.len() > 1 && digits.starts_with('0') {
            return Err(self.error("a number with a zero before it"));
        }
        if matches!(self.text.get(self.at), Some(b'.' | b'e' | b'E')) {
            return Err(self.error("a number that isn't whole"));
        }
        digits
            .parse()
            .map(Json::Number)
            .map_err(|_| self.error("a number of more than 64 bits"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Json {
        Json::object([
            ("version", Json::Number(1)),
            ("count", Json::Number(u64::MAX)),
            ("leaf", Json::Null),
            ("output", Json::Bool(true)),
            (
                "fails",
                Json::Array(vec![Json::string("codeword"), Json::string("root")]),
            ),
            ("none", Json::Array(vec![])),
            ("empty", Json::object([])),
            (
                "cases",
                Json::Array(vec![
                    Json::object([("path", Json::string("verify/valid/bit_0"))]),
                    Json::object([("text", Json::string("a \"quote\", a \\ and\na line\u{1}"))]),
                ]),
            ),
        ])
    }

    #[test]
    fn text_of_a_value() {
        let text = sample().to_text();
        let expected = r#"{
  "version": 1,
  "count": 18446744073709551615,
  "leaf": null,
  "output": true,
  "fails": ["codeword", "root"],
  "none": [],
  "empty": {},
  "cases": [
    {
      "path": "verify/valid/bit_0"
    },
    {
      "text": "a \"quote\", a \\ and\na line\u0001"
    }
  ]
}
"#;
        assert_eq!(text, expected);
    }

    #[test]
    fn a_value_reads_back() {
        let value = sample();
        assert_eq!(Json::parse(&value.to_text()).unwrap(), value);
        assert_eq!(value.get("version").unwrap().as_u64(), Some(1));
        assert_eq!(value.get("count"), Some(&Json::Number(u64::MAX)));
        assert_eq!(value.get("output").unwrap().as_bool(), Some(true));
        assert_eq!(value.get("cases").unwrap().as_array().unwrap().len(), 2);
        assert_eq!(value.get("missing"), None);
        assert_eq!(Json::Null.get("version"), None);
    }

    #[test]
    fn other_layouts_read() {
        let compact = Json::parse(r#"{"a":[1,2,{"b":null}],"c":"é\/\t"}"#).unwrap();
        let spaced = Json::parse(
            "\r\n {\t\"a\" : [ 1 , 2 , { \"b\" : null } ] ,\n \"c\" : \"\u{e9}/\\t\" } \n",
        )
        .unwrap();
        assert_eq!(compact, spaced);
        assert_eq!(compact.get("c").unwrap().as_str(), Some("\u{e9}/\t"));
    }

    #[test]
    fn what_is_not_json_is_an_error() {
        for text in [
            "",
            "{",
            "[1,]",
            "{\"a\":1,}",
            "{\"a\":1 \"b\":2}",
            "{\"a\":1,\"a\":2}",
            "{a:1}",
            "[1 2]",
            "\"no end",
            "\"bad \\x escape\"",
            "\"half \\ud800 character\"",
            "\"a\nline\"",
            "01",
            "-1",
            "1.5",
            "1e3",
            "18446744073709551616",
            "tru",
            "nulll",
            "{} {}",
        ] {
            assert!(Json::parse(text).is_err(), "{text}");
        }
        let deep = "[".repeat(MAX_DEPTH + 2) + &"]".repeat(MAX_DEPTH + 2);
        assert!(Json::parse(&deep).is_err());
    }
}
