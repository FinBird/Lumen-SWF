use std::borrow::Cow;
use std::fmt::{self, Write};

use crate::abc::names::{ecma_number, escape_as};

/// Versioned, domain-separated encoding for bytes compared inside the diff engine.
pub(in crate::diff) struct CanonEncoder<'a>(&'a mut Vec<u8>);

impl<'a> CanonEncoder<'a> {
    pub(in crate::diff) fn new(bytes: &'a mut Vec<u8>, domain: u8) -> Self {
        bytes.extend_from_slice(&[1, domain]);
        Self(bytes)
    }

    pub(in crate::diff) fn byte(&mut self, value: u8) {
        self.0.push(value);
    }

    pub(in crate::diff) fn u32(&mut self, value: u32) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }

    pub(in crate::diff) fn u64(&mut self, value: u64) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }

    pub(in crate::diff) fn i64(&mut self, value: i64) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }

    pub(in crate::diff) fn bytes(&mut self, value: &[u8]) {
        self.u64(value.len() as u64);
        self.0.extend_from_slice(value);
    }

    pub(in crate::diff) fn text(&mut self, value: &str) {
        self.bytes(value.as_bytes());
    }

    pub(super) fn sequence(&mut self, write: impl FnOnce(&mut Self) -> u64) {
        let start = self.0.len();
        self.u64(0);
        let count = write(self);
        self.0[start..start + 8].copy_from_slice(&count.to_le_bytes());
    }
}

#[derive(Clone, Copy)]
pub(super) enum Target {
    Label(u64),
    Offset(u64),
    Invalid(u64),
    Negative(u64),
}

impl Target {
    fn encode(self, out: &mut CanonEncoder<'_>) {
        let (tag, value) = match self {
            Self::Label(id) => (0, id),
            Self::Offset(offset) => (1, offset),
            Self::Invalid(offset) => (2, offset),
            Self::Negative(offset) => (3, offset),
        };
        out.byte(tag);
        out.u64(value);
    }
}

impl fmt::Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Label(id) => write!(f, "L{id}"),
            Self::Offset(offset) => write!(f, "ofs{offset:04x}"),
            Self::Invalid(offset) => write!(f, "invalid-ofs{offset:04x}"),
            Self::Negative(offset) => write!(f, "invalid-neg-{offset:04x}"),
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::diff) enum StringRef<'a> {
    Null,
    Value(&'a str),
    Missing(u64),
}

impl StringRef<'_> {
    pub(in crate::diff) fn encode(self, out: &mut CanonEncoder<'_>) {
        match self {
            Self::Null => out.byte(0),
            Self::Value(value) => {
                out.byte(1);
                out.text(value);
            }
            Self::Missing(index) => {
                out.byte(2);
                out.u64(index);
            }
        }
    }
}

impl fmt::Display for StringRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Null => f.write_str("null"),
            Self::Value(value) => write!(f, "\"{}\"", escape_as(value)),
            Self::Missing(index) => write!(f, "UnknownString({index})"),
        }
    }
}

pub(super) enum Register {
    Raw(i64),
    This,
    Parameter(u64),
    Arguments,
    Rest,
    Local(u32),
}

impl Register {
    fn encode(&self, out: &mut CanonEncoder<'_>) {
        match self {
            Self::Raw(raw) => {
                out.byte(0);
                out.i64(*raw);
            }
            Self::This => out.byte(1),
            Self::Parameter(index) => {
                out.byte(2);
                out.u64(*index);
            }
            Self::Arguments => out.byte(3),
            Self::Rest => out.byte(4),
            Self::Local(index) => {
                out.byte(5);
                out.u32(*index);
            }
        }
    }
}

impl fmt::Display for Register {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Raw(raw) => write!(f, "r{raw}"),
            Self::This => f.write_str("this"),
            Self::Parameter(index) => write!(f, "p{index}"),
            Self::Arguments => f.write_str("arguments"),
            Self::Rest => f.write_str("rest"),
            Self::Local(index) => write!(f, "r{index}"),
        }
    }
}

pub(super) enum Argument<'a> {
    Text(Cow<'a, str>),
    Number(i64),
    Int(i32),
    Uint(u32),
    Register(Register),
    String(StringRef<'a>),
    Double(u64),
    Float(u32),
    Decimal(&'a [u8; 16]),
    Target(Target),
    Cases(Vec<Target>),
}

impl Argument<'_> {
    fn encode(&self, out: &mut CanonEncoder<'_>) {
        match self {
            Self::Text(value) => {
                out.byte(0);
                out.text(value);
            }
            Self::Number(value) => {
                out.byte(1);
                out.i64(*value);
            }
            Self::Int(value) => {
                out.byte(8);
                out.u32(*value as u32);
            }
            Self::Uint(value) => {
                out.byte(9);
                out.u32(*value);
            }
            Self::Register(value) => {
                out.byte(10);
                value.encode(out);
            }
            Self::String(value) => {
                out.byte(2);
                value.encode(out);
            }
            Self::Double(bits) => {
                out.byte(3);
                out.u64(*bits);
            }
            Self::Float(bits) => {
                out.byte(4);
                out.u32(*bits);
            }
            Self::Decimal(bytes) => {
                out.byte(5);
                out.bytes(*bytes);
            }
            Self::Target(target) => {
                out.byte(6);
                target.encode(out);
            }
            Self::Cases(targets) => {
                out.byte(7);
                out.u64(targets.len() as u64);
                for target in targets {
                    target.encode(out);
                }
            }
        }
    }

    fn render(&self, out: &mut String, strict: bool) {
        match self {
            Self::Text(value) => out.push_str(value),
            Self::Number(value) => write!(out, "{value}").unwrap(),
            Self::Int(value) => write!(out, "{value}").unwrap(),
            Self::Uint(value) => write!(out, "{value}").unwrap(),
            Self::Register(value) => write!(out, "{value}").unwrap(),
            Self::String(value) => write!(out, "{value}").unwrap(),
            Self::Double(bits) => {
                out.push_str(&number_text(f64::from_bits(*bits), *bits, 16, "", strict))
            }
            Self::Float(bits) => out.push_str(&number_text(
                f64::from(f32::from_bits(*bits)),
                u64::from(*bits),
                8,
                "f",
                strict,
            )),
            Self::Decimal(bytes) => write!(out, "decimal({bytes:02x?})").unwrap(),
            Self::Target(target) => write!(out, "{target}").unwrap(),
            Self::Cases(targets) => {
                out.push('[');
                for (i, target) in targets.iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    write!(out, "{target}").unwrap();
                }
                out.push(']');
            }
        }
    }
}

pub(super) fn number_text(n: f64, bits: u64, width: usize, suffix: &str, strict: bool) -> String {
    if n.is_nan() && strict {
        format!("NaN(0x{bits:0width$x}){suffix}")
    } else if n == 0.0 && n.is_sign_negative() {
        format!("-0.0{suffix}")
    } else {
        format!("{}{suffix}", ecma_number(n))
    }
}

pub(super) enum CanonEvent<'s, 'a> {
    Limits(u64, u64),
    Scope(u64, u64),
    DecodeFailure,
    Label(u64),
    RawByte(Option<u64>, u8),
    Instruction {
        offset: Option<u64>,
        opcode: u8,
        name: &'static str,
        arguments: &'s [Argument<'a>],
    },
    Catch {
        kind: Argument<'a>,
        name: Cow<'a, str>,
        from: Target,
        to: Target,
        handler: Target,
    },
}

impl CanonEvent<'_, '_> {
    pub(super) fn encode(&self, out: &mut CanonEncoder<'_>) {
        match self {
            Self::Limits(stack, registers) | Self::Scope(stack, registers) => {
                out.byte(if matches!(self, Self::Limits(..)) {
                    0
                } else {
                    1
                });
                out.u64(*stack);
                out.u64(*registers);
            }
            Self::DecodeFailure => out.byte(2),
            Self::Label(id) => {
                out.byte(3);
                out.u64(*id);
            }
            Self::RawByte(offset, byte) => {
                out.byte(4);
                encode_offset(*offset, out);
                out.byte(*byte);
            }
            Self::Instruction {
                offset,
                opcode,
                name,
                arguments,
            } => {
                out.byte(5);
                encode_offset(*offset, out);
                out.byte(*opcode);
                // These opcodes have distinct meanings in the float and decimal dialects.
                if matches!(opcode, 0x22 | 0x79 | 0x7a) {
                    out.text(name);
                }
                out.u64(arguments.len() as u64);
                for arg in *arguments {
                    arg.encode(out);
                }
            }
            Self::Catch {
                kind,
                name,
                from,
                to,
                handler,
            } => {
                out.byte(6);
                kind.encode(out);
                out.text(name);
                from.encode(out);
                to.encode(out);
                handler.encode(out);
            }
        }
    }

    pub(super) fn render(&self, strict: bool) -> String {
        match self {
            Self::Limits(stack, locals) => format!("body max_stack={stack} locals={locals}"),
            Self::Scope(init, max) => format!("scope init={init} max={max}"),
            Self::DecodeFailure => "; undecoded bytecode follows".into(),
            Self::Label(id) => format!("L{id}:"),
            Self::RawByte(offset, byte) => match offset {
                Some(offset) => format!("ofs{offset:04x} Unknown(0x{byte:02x})"),
                None => format!("Unknown(0x{byte:02x})"),
            },
            Self::Instruction {
                offset,
                name,
                arguments,
                ..
            } => {
                let mut out =
                    offset.map_or_else(|| (*name).into(), |o| format!("ofs{o:04x} {name}"));
                for arg in *arguments {
                    out.push(' ');
                    arg.render(&mut out, strict);
                }
                out
            }
            Self::Catch {
                kind,
                name,
                from,
                to,
                handler,
            } => {
                let mut out = String::from("catch ");
                kind.render(&mut out, strict);
                write!(out, " {name} from {from} to {to} in {handler}").unwrap();
                out
            }
        }
    }
}

fn encode_offset(offset: Option<u64>, out: &mut CanonEncoder<'_>) {
    out.byte(u8::from(offset.is_some()));
    if let Some(offset) = offset {
        out.u64(offset);
    }
}
