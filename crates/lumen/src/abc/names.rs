//! Namespace and multiname text, as printed in p-code and AS3.

use std::borrow::Cow;
use std::sync::OnceLock;

use std::collections::HashMap;

use super::{ns_kind, Abc, Multiname};
use crate::digest::short;

pub const NS_KINDS: [(u8, &str, &str); 7] = [
    (0x08, "Namespace", ""),
    (0x05, "PrivateNamespace", "private"),
    (0x16, "PackageNamespace", "public"),
    (0x17, "PackageInternalNs", "internal"),
    (0x18, "ProtectedNamespace", "protected"),
    (0x19, "ExplicitNamespace", "explicit"),
    (0x1a, "StaticProtectedNs", "protected"),
];

pub fn ns_kind_name(kind: u8) -> &'static str {
    NS_KINDS.iter().find(|k| k.0 == kind).map_or("?", |k| k.1)
}

/// Maximum inline `TypeName` depth before switching to the graph representation.
const TYPE_DEPTH_LIMIT: u8 = 16;

/// Maximum `TypeName` nodes expanded per top-level render. A cyclic or fan-out-heavy
/// `TypeName` graph would otherwise expand as `params.len()^depth`; this bounds it without
/// depending on the shape of the damaged input.
const TYPE_NODE_BUDGET: usize = 4096;

/// How a string-pool reference renders. The three cases stay distinct so damaged input,
/// the implicit "none" entry, and a legitimately empty string never collapse together.
#[derive(Clone, Copy, PartialEq, Eq)]
enum StrRef<'a> {
    /// Index 0: the pool's implicit `none`.
    Null,
    /// A valid index, possibly pointing at an empty string.
    Text(&'a str),
    /// A non-zero index past the end of the pool.
    Oob(usize),
}

fn str_ref(abc: &Abc, idx: usize) -> StrRef<'_> {
    if idx == 0 {
        StrRef::Null
    } else {
        match abc.constants.strings.get(idx) {
            Some(s) => StrRef::Text(s),
            None => StrRef::Oob(idx),
        }
    }
}

/// Ordinal key for private-namespace canonicalization; keeps `null`, empty text and
/// out-of-bounds name references in separate buckets.
#[derive(Clone, PartialEq, Eq, Hash)]
enum NsNameKey {
    Null,
    Text(String),
    Oob(usize),
}

/// Escapes a p-code string, including the `\{n}` run-length form for long runs.
pub fn escape_pcode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut needs_escape = false;
    let mut prev = 0u8;
    let mut run = 0usize;
    for &b in bytes {
        if b < 32 || matches!(b, b'\\' | b'"' | b'\'') {
            needs_escape = true;
            break;
        }
        if b >= 128 {
            if bytes.len() > 20 {
                needs_escape = true;
                break;
            }
        } else if b == prev {
            run += 1;
            if run > 20 {
                needs_escape = true;
                break;
            }
        } else {
            prev = b;
            run = 1;
        }
    }
    if !needs_escape {
        return s.to_owned();
    }
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\'' => out.push_str("\\'"),
            c if (c as u32) < 32 => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => {
                let run = chars[i..].iter().take_while(|&&x| x == c).count();
                if run > 20 {
                    out.push_str(&format!("\\{{{run}}}"));
                    i += run - 1;
                }
                out.push(c);
            }
        }
        i += 1;
    }
    out
}

/// Escapes an ActionScript string literal.
pub fn escape_as(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\'' => out.push_str("\\'"),
            c if (c as u32) < 32 => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn quoted(abc: &Abc, i: usize) -> String {
    let mut out = String::new();
    match str_ref(abc, i) {
        StrRef::Null => out.push_str("null"),
        StrRef::Text(s) => {
            out.push('"');
            out.push_str(&escape_pcode(s));
            out.push('"');
        }
        // Unquoted so a damaged reference can never collide with a real name of that text.
        StrRef::Oob(i) => out.push_str(&format!("Unknown({i})")),
    }
    out
}

fn is_version_char(c: char) -> bool {
    ('\u{e000}'..='\u{f8ff}').contains(&c)
}

impl Abc {
    pub fn str(&self, i: usize) -> &str {
        self.constants.string(i).unwrap_or("")
    }

    pub fn ns_pcode(&self, index: usize) -> String {
        if index == 0 {
            return "null".into();
        }
        let Some(ns) = self.constants.namespaces.get(index) else { return format!("Unknown({index})") };
        let mut name = if ns.name == 0 { None } else { Some(self.str(ns.name).to_string()) };
        // Only private namespaces get duplicate-ordinal disambiguation (AVM2 §4.3 p20);
        // non-private duplicates with equal (kind, resolved string) collapse to the same text.
        let sub = if ns.kind == ns_kind::PRIVATE {
            self.constants.namespaces[1..index]
                .iter()
                .filter(|n| n.kind == ns.kind && (n.name == 0) == (ns.name == 0) && self.str(n.name) == self.str(ns.name))
                .count()
        } else {
            0
        };
        let mut version = String::new();
        if let Some(n) = &mut name {
            if let Some(last) = n.chars().last() {
                if is_version_char(last) {
                    n.pop();
                    version = format!("\\u{:04x}", last as u32);
                }
            }
        }
        let name = match name {
            Some(n) => format!("\"{}{version}\"", escape_pcode(&n)),
            None => "null".into(),
        };
        let sub = if sub > 0 { format!(",\"{sub}\"") } else { String::new() };
        format!("{}({name}{sub})", ns_kind_name(ns.kind))
    }

    pub fn ns_set_pcode(&self, index: usize) -> String {
        if index == 0 {
            return "null".into();
        }
        let Some(set) = self.constants.ns_sets.get(index) else { return format!("Unknown({index})") };
        format!("[{}]", set.iter().map(|&n| self.ns_pcode(n)).collect::<Vec<_>>().join(","))
    }

    pub fn multiname_pcode(&self, index: usize) -> String {
        self.multiname_pcode_depth(index, 0)
    }

    fn multiname_pcode_depth(&self, index: usize, depth: u8) -> String {
        if index == 0 {
            return "null".into();
        }
        let Some(m) = self.constants.multinames.get(index) else { return format!("Unknown({index})") };
        let kind = kind_name(m);
        match m {
            Multiname::QName { ns, name, .. } => format!("{kind}({},{})", self.ns_pcode(*ns), quoted(self, *name)),
            Multiname::RtqName { name, .. } => format!("{kind}({})", quoted(self, *name)),
            Multiname::RtqNameL { .. } => format!("{kind}()"),
            Multiname::Multiname { name, ns_set, .. } => format!("{kind}({},{})", quoted(self, *name), self.ns_set_pcode(*ns_set)),
            Multiname::MultinameL { ns_set, .. } => format!("{kind}({})", self.ns_set_pcode(*ns_set)),
            Multiname::TypeName { name, params } => {
                if depth > 16 {
                    return "CyclicTypeName".into();
                }
                let ps: Vec<String> = params.iter().map(|&p| self.multiname_pcode_depth(p, depth + 1)).collect();
                format!("{kind}({}<{}>)", self.multiname_pcode_depth(*name, depth + 1), ps.join(","))
            }
        }
    }

    /// The local name of a multiname, without namespace.
    pub fn local_name(&self, index: usize) -> String {
        match self.constants.multinames.get(index) {
            Some(Multiname::QName { name, .. } | Multiname::RtqName { name, .. } | Multiname::Multiname { name, .. }) => self.str(*name).to_string(),
            Some(Multiname::TypeName { name, params }) => {
                let ps: Vec<String> = params.iter().map(|&p| if p == 0 { "*".into() } else { self.local_name(p) }).collect();
                format!("{}.<{}>", self.local_name(*name), ps.join(","))
            }
            _ => String::new(),
        }
    }

    /// Package (namespace name) of a QName, or of the first package namespace of a multiname.
    pub fn package_of(&self, index: usize) -> String {
        let ns = match self.constants.multinames.get(index) {
            Some(Multiname::QName { ns, .. }) => *ns,
            Some(Multiname::Multiname { ns_set, .. }) => self.constants.ns_sets.get(*ns_set).and_then(|s| s.first().copied()).unwrap_or(0),
            _ => 0,
        };
        self.constants.namespaces.get(ns).map(|n| self.str(n.name).to_string()).unwrap_or_default()
    }

    pub fn ns_kind_of(&self, index: usize) -> u8 {
        match self.constants.multinames.get(index) {
            Some(Multiname::QName { ns, .. }) => self.constants.namespaces.get(*ns).map_or(0, |n| n.kind),
            _ => 0,
        }
    }

    /// `package.Name`, or just `Name` in the top-level package.
    pub fn full_name(&self, index: usize) -> String {
        let pkg = self.package_of(index);
        let name = self.local_name(index);
        if pkg.is_empty() { name } else { format!("{pkg}.{name}") }
    }

    /// Precomputes namespace strings and lazily caches shared namespace sets.
    ///
    /// When `normalize_file_private` is `true`, private namespaces matching `<stem>$<digits>`
    /// (e.g. `Foo.as$123`) are canonicalized to `<stem>$priv#<k>` sequentially per stem.
    pub fn build_name_cache(&self, normalize_file_private: bool) -> NameCache {
        let n = self.constants.namespaces.len().max(1);
        let mut ns_strings = Vec::with_capacity(n);
        ns_strings.push("null".to_owned());

        let mut stem_counts: HashMap<String, usize> = HashMap::new();
        let mut private_ordinals: HashMap<NsNameKey, usize> = HashMap::new();

        for ns in self.constants.namespaces.iter().skip(1) {
            let source = str_ref(self, ns.name);
            let mut raw = match source {
                StrRef::Text(text) => Some(text.to_owned()),
                _ => None,
            };
            let mut version = String::new();
            if let Some(text) = &mut raw {
                if let Some(last) = text.chars().last() {
                    if is_version_char(last) {
                        text.pop();
                        version = format!("\\u{:04x}", last as u32);
                    }
                }
                if normalize_file_private && ns.kind == ns_kind::PRIVATE {
                    if let Some((stem, digits)) = text.rsplit_once('$') {
                        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                            let entry = stem_counts.entry(stem.to_owned()).or_insert(0);
                            let k = *entry;
                            *entry += 1;
                            *text = format!("{stem}$priv#{k}");
                        }
                    }
                }
            }
            let sub = if ns.kind == ns_kind::PRIVATE {
                let key = match source {
                    StrRef::Null => NsNameKey::Null,
                    StrRef::Oob(index) => NsNameKey::Oob(index),
                    StrRef::Text(_) => NsNameKey::Text(raw.as_deref().unwrap_or_default().to_owned()),
                };
                let entry = private_ordinals.entry(key).or_insert(0);
                let ord = *entry;
                *entry += 1;
                ord
            } else {
                0
            };
            let name_part = match raw {
                Some(ref text) => format!("\"{}{version}\"", escape_pcode(text)),
                None => quoted(self, ns.name),
            };
            let sub_part = if sub > 0 { format!(",\"{sub}\"") } else { String::new() };
            let kind = ns_kind_name(ns.kind);
            let kind = if kind == "?" { Cow::Owned(format!("UnknownNamespaceKind(0x{:02x})", ns.kind)) } else { Cow::Borrowed(kind) };
            ns_strings.push(format!("{kind}({name_part}{sub_part})"));
        }
        let mut references = vec![0u8; self.constants.ns_sets.len()];
        for name in &self.constants.multinames {
            if let Multiname::Multiname { ns_set, .. } | Multiname::MultinameL { ns_set, .. } = name {
                if let Some(count) = references.get_mut(*ns_set) {
                    *count = count.saturating_add(1);
                }
            }
        }
        let shared_sets = references.into_iter().enumerate().filter(|&(idx, count)| idx != 0 && count > 1)
            .map(|(idx, _)| (idx, [OnceLock::new(), OnceLock::new()])).collect();
        NameCache { ns_strings, shared_sets }
    }
}

/// Canonical namespace and multiname text shared by the diff renderers.
#[derive(Debug, Clone)]
pub struct NameCache {
    ns_strings: Vec<String>,
    shared_sets: HashMap<usize, [OnceLock<String>; 2]>,
}

impl NameCache {
    /// Canonical namespace text at `idx` in O(1) (`"null"` for `0`, `"Unknown"` if out of bounds).
    #[inline]
    pub fn ns(&self, idx: usize) -> &str {
        self.ns_strings.get(idx).map_or("Unknown", String::as_str)
    }

    /// Deterministic 128-bit hash of the canonical namespace at `idx`.
    #[inline]
    pub fn ns_hash(&self, idx: usize) -> u128 {
        short(self.ns_cow(idx).as_bytes())
    }

    fn ns_cow(&self, idx: usize) -> Cow<'_, str> {
        match self.ns_strings.get(idx) {
            Some(s) => Cow::Borrowed(s.as_str()),
            None => Cow::Owned(format!("Unknown({idx})")),
        }
    }

    /// Canonical namespace set text; sorts and deduplicates member namespace texts when `sort_set` is `true`.
    pub fn ns_set(&self, abc: &Abc, idx: usize, sort_set: bool) -> String {
        self.ns_set_ref(abc, idx, sort_set).into_owned()
    }

    fn ns_set_ref(&self, abc: &Abc, idx: usize, sort_set: bool) -> Cow<'_, str> {
        if let Some(entry) = self.shared_sets.get(&idx) {
            Cow::Borrowed(entry[usize::from(sort_set)].get_or_init(|| self.render_ns_set(abc, idx, sort_set)))
        } else {
            Cow::Owned(self.render_ns_set(abc, idx, sort_set))
        }
    }

    fn render_ns_set(&self, abc: &Abc, idx: usize, sort_set: bool) -> String {
        if idx == 0 {
            return "null".into();
        }
        let Some(set) = abc.constants.ns_sets.get(idx) else {
            return format!("Unknown({idx})");
        };
        let mut members: Vec<Cow<'_, str>> = set.iter().map(|&n| self.ns_cow(n)).collect();
        if sort_set {
            members.sort_unstable();
            members.dedup();
        }
        let mut out = String::with_capacity(2 + members.iter().map(|m| m.len() + 1).sum::<usize>());
        out.push('[');
        for (i, m) in members.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(m);
        }
        out.push(']');
        out
    }

    /// Deterministic 128-bit hash of the canonical namespace set at `idx`.
    pub fn ns_set_hash(&self, abc: &Abc, idx: usize, sort_set: bool) -> u128 {
        short(self.ns_set_ref(abc, idx, sort_set).as_bytes())
    }

    /// Canonical multiname text; propagates `sort_set` to any contained `ns_set`.
    pub fn multiname(&self, abc: &Abc, idx: usize, sort_set: bool) -> String {
        let mut budget = TYPE_NODE_BUDGET;
        self.multiname_depth(abc, idx, sort_set, 0, &mut budget)
            .unwrap_or_else(|| self.multiname_graph(abc, idx, sort_set))
    }

    fn multiname_depth(&self, abc: &Abc, idx: usize, sort_set: bool, depth: u8, budget: &mut usize) -> Option<String> {
        *budget = budget.checked_sub(1)?;
        if let Some(Multiname::TypeName { name, params }) = abc.constants.multinames.get(idx).filter(|_| idx != 0) {
            if depth >= TYPE_DEPTH_LIMIT || params.len() > *budget {
                return None;
            }
            let base = self.multiname_depth(abc, *name, sort_set, depth + 1, budget)?;
            let params = params.iter().map(|&p| self.multiname_depth(abc, p, sort_set, depth + 1, budget)).collect::<Option<Vec<_>>>()?;
            return Some(format!("TypeName({base}<{}>)", params.join(",")));
        }
        Some(self.multiname_leaf(abc, idx, sort_set))
    }

    fn multiname_leaf(&self, abc: &Abc, idx: usize, sort_set: bool) -> String {
        if idx == 0 {
            return "null".into();
        }
        let Some(m) = abc.constants.multinames.get(idx) else { return format!("Unknown({idx})"); };
        let kind = kind_name(m);
        match m {
            Multiname::QName { ns, name, .. } => format!("{kind}({},{})", self.ns_cow(*ns), quoted(abc, *name)),
            Multiname::RtqName { name, .. } => format!("{kind}({})", quoted(abc, *name)),
            Multiname::RtqNameL { .. } => format!("{kind}()"),
            Multiname::Multiname { name, ns_set, .. } => format!("{kind}({},{})", quoted(abc, *name), self.ns_set_ref(abc, *ns_set, sort_set)),
            Multiname::MultinameL { ns_set, .. } => format!("{kind}({})", self.ns_set_ref(abc, *ns_set, sort_set)),
            Multiname::TypeName { .. } => unreachable!("type names are expanded as graphs"),
        }
    }

    fn multiname_graph(&self, abc: &Abc, idx: usize, sort_set: bool) -> String {
        use std::fmt::Write;
        let mut nodes = vec![idx];
        let mut ids = HashMap::from([(idx, 0usize)]);
        let mut cursor = 0;
        let mut out = String::from("TypeNameGraph[");
        while let Some(&node) = nodes.get(cursor) {
            if cursor != 0 { out.push(','); }
            if let Some(Multiname::TypeName { name, params }) = abc.constants.multinames.get(node).filter(|_| node != 0) {
                let mut id = |key| *ids.entry(key).or_insert_with(|| { let id = nodes.len(); nodes.push(key); id });
                write!(out, "TypeName(@{}<", id(*name)).unwrap();
                for (i, &param) in params.iter().enumerate() {
                    if i != 0 { out.push(','); }
                    write!(out, "@{}", id(param)).unwrap();
                }
                out.push_str(">)");
            } else {
                out.push_str(&self.multiname_leaf(abc, node, sort_set));
            }
            cursor += 1;
        }
        out.push(']');
        out
    }

    /// Deterministic 128-bit structural hash of the canonical multiname at `idx`.
    pub fn multiname_hash(&self, abc: &Abc, idx: usize, sort_set: bool) -> u128 {
        short(self.multiname(abc, idx, sort_set).as_bytes())
    }
}

fn kind_name(m: &Multiname) -> &'static str {
    match m {
        Multiname::QName { attr: false, .. } => "QName",
        Multiname::QName { attr: true, .. } => "QNameA",
        Multiname::RtqName { attr: false, .. } => "RTQName",
        Multiname::RtqName { attr: true, .. } => "RTQNameA",
        Multiname::RtqNameL { attr: false } => "RTQNameL",
        Multiname::RtqNameL { attr: true } => "RTQNameLA",
        Multiname::Multiname { attr: false, .. } => "Multiname",
        Multiname::Multiname { attr: true, .. } => "MultinameA",
        Multiname::MultinameL { attr: false, .. } => "MultinameL",
        Multiname::MultinameL { attr: true, .. } => "MultinameLA",
        Multiname::TypeName { .. } => "TypeName",
    }
}

/// ECMAScript `Number.prototype.toString()` for doubles.
pub fn ecma_number(v: f64) -> String {
    if v.is_nan() {
        return "NaN".into();
    }
    if v.is_infinite() {
        return if v > 0.0 { "Infinity".into() } else { "-Infinity".into() };
    }
    if v == 0.0 {
        return "0".into();
    }
    let neg = v < 0.0;
    let sci = format!("{:e}", v.abs());
    let (mant, exp) = sci.split_once('e').unwrap();
    let digits: String = mant.chars().filter(|c| c.is_ascii_digit()).collect();
    let k = digits.len() as i32;
    let n = exp.parse::<i32>().unwrap() + 1;
    let body = if k <= n && n <= 21 {
        format!("{digits}{}", "0".repeat((n - k) as usize))
    } else if 0 < n && n <= 21 {
        format!("{}.{}", &digits[..n as usize], &digits[n as usize..])
    } else if -6 < n && n <= 0 {
        format!("0.{}{digits}", "0".repeat((-n) as usize))
    } else {
        let e = n - 1;
        let sign = if e >= 0 { "+" } else { "-" };
        if k == 1 { format!("{digits}e{sign}{}", e.abs()) } else { format!("{}.{}e{sign}{}", &digits[..1], &digits[1..], e.abs()) }
    };
    if neg { format!("-{body}") } else { body }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_like_javascript() {
        assert_eq!(ecma_number(1.0), "1");
        assert_eq!(ecma_number(0.5), "0.5");
        assert_eq!(ecma_number(-123.456), "-123.456");
        assert_eq!(ecma_number(1e21), "1e+21");
        assert_eq!(ecma_number(1e20), "100000000000000000000");
        assert_eq!(ecma_number(0.000001), "0.000001");
        assert_eq!(ecma_number(1e-7), "1e-7");
        assert_eq!(ecma_number(1.5e-7), "1.5e-7");
        assert_eq!(ecma_number(f64::NAN), "NaN");
    }

    #[test]
    fn pcode_escapes() {
        assert_eq!(escape_pcode(""), "");
        assert_eq!(escape_pcode("flash.display"), "flash.display");
        assert_eq!(escape_pcode("a\"b\n"), "a\\\"b\\n");
        assert_eq!(escape_pcode(&"x".repeat(20)), "x".repeat(20));
        assert_eq!(escape_pcode(&"x".repeat(21)), "\\{21}x");
        assert_eq!(escape_pcode(&"x".repeat(25)), "\\{25}x");
        assert_eq!(escape_pcode("héllo"), "héllo");
        assert_eq!(escape_pcode(&"é".repeat(21)), "\\{21}é");
    }

    #[test]
    fn ns_pcode_and_name_cache_canonicalize_namespaces() {
        use crate::abc::{Constants, Namespace};

        let mut abc = Abc::empty();
        abc.constants = Constants {
            strings: vec![
                String::new(),
                "Foo.as$101".into(),
                "Foo.as$102".into(),
                "dup".into(),
                "dup".into(),
                "flash.display".into(),
                "flash.display".into(),
            ],
            namespaces: vec![
                Namespace { kind: 0, name: 0 },
                Namespace { kind: ns_kind::PRIVATE, name: 1 },
                Namespace { kind: ns_kind::PRIVATE, name: 2 },
                Namespace { kind: ns_kind::PRIVATE, name: 3 },
                Namespace { kind: ns_kind::PRIVATE, name: 4 },
                Namespace { kind: ns_kind::PACKAGE, name: 5 },
                Namespace { kind: ns_kind::PACKAGE, name: 6 },
                Namespace { kind: ns_kind::PRIVATE, name: 0 },
                Namespace { kind: ns_kind::PRIVATE, name: 0 },
            ],
            ns_sets: vec![Vec::new(), vec![5, 3, 6], vec![3, 5]],
            multinames: vec![
                Multiname::QName { attr: false, ns: 0, name: 0 },
                Multiname::QName { attr: false, ns: 5, name: 3 },
                Multiname::QName { attr: false, ns: 6, name: 4 },
                Multiname::Multiname { attr: false, name: 3, ns_set: 1 },
                Multiname::Multiname { attr: false, name: 4, ns_set: 2 },
            ],
            ..Constants::default()
        };

        // Resolved string comparison + private-only disambiguation.
        assert_eq!(abc.ns_pcode(3), "PrivateNamespace(\"dup\")");
        assert_eq!(abc.ns_pcode(4), "PrivateNamespace(\"dup\",\"1\")");
        assert_eq!(abc.ns_pcode(5), "PackageNamespace(\"flash.display\")");
        assert_eq!(abc.ns_pcode(6), "PackageNamespace(\"flash.display\")");
        assert_eq!(abc.ns_pcode(7), "PrivateNamespace(null)");
        assert_eq!(abc.ns_pcode(8), "PrivateNamespace(null,\"1\")");

        let raw_cache = abc.build_name_cache(false);
        for i in 0..abc.constants.namespaces.len() {
            assert_eq!(raw_cache.ns(i), abc.ns_pcode(i));
        }

        let norm_cache = abc.build_name_cache(true);
        assert_eq!(norm_cache.ns(1), "PrivateNamespace(\"Foo.as$priv#0\")");
        assert_eq!(norm_cache.ns(2), "PrivateNamespace(\"Foo.as$priv#1\")");
        assert_eq!(norm_cache.ns(3), "PrivateNamespace(\"dup\")");
        assert_eq!(norm_cache.ns(4), "PrivateNamespace(\"dup\",\"1\")");

        // Equivalent QNames across distinct pool indices produce identical text & hash.
        assert_eq!(norm_cache.multiname(&abc, 1, false), norm_cache.multiname(&abc, 2, false));
        assert_eq!(norm_cache.multiname_hash(&abc, 1, false), norm_cache.multiname_hash(&abc, 2, false));

        // Sorted & deduplicated ns_sets match regardless of raw pool order or duplicates.
        assert_eq!(
            norm_cache.ns_set(&abc, 1, true),
            "[PackageNamespace(\"flash.display\"),PrivateNamespace(\"dup\")]"
        );
        assert_eq!(norm_cache.ns_set(&abc, 1, true), norm_cache.ns_set(&abc, 2, true));
        assert_eq!(norm_cache.ns_set_hash(&abc, 1, true), norm_cache.ns_set_hash(&abc, 2, true));
        assert_eq!(norm_cache.multiname(&abc, 3, true), norm_cache.multiname(&abc, 4, true));
        assert_eq!(norm_cache.multiname_hash(&abc, 3, true), norm_cache.multiname_hash(&abc, 4, true));
        assert_ne!(norm_cache.ns_set(&abc, 1, false), norm_cache.ns_set(&abc, 2, false));
    }
}
