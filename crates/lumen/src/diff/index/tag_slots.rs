//! Bounds-checked character-ID slot extraction for composite tags.
//!
//! These helpers re-read a tag body only to record the byte offset and character ID of each
//! child reference, so a renumbered ID can be told apart from a changed payload. Every
//! shape, morph, text, and button layout is parsed defensively: an unexpected body yields
//! `None` rather than an error, because the slot list is an optimization for the diff, not
//! part of the asset's identity.

use crate::io::Reader;
use crate::tags::{code, Tag};
use crate::types::{ColorTransform, Matrix, Rect};

pub(super) fn composite_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    match tag.code {
        code::DEFINE_SHAPE
        | code::DEFINE_SHAPE2
        | code::DEFINE_SHAPE3
        | code::DEFINE_SHAPE4 => shape_slots(tag),
        code::DEFINE_MORPH_SHAPE | code::DEFINE_MORPH_SHAPE2 => morph_slots(tag),
        code::DEFINE_TEXT | code::DEFINE_TEXT2 | code::DEFINE_EDIT_TEXT => text_slots(tag),
        _ => None,
    }
}

fn read_fill_slot(
    r: &mut Reader,
    shape_num: u8,
    slots: &mut Vec<(usize, u16)>,
) -> crate::Result<()> {
    let kind = r.u8()?;
    let color_bytes = if shape_num >= 3 { 4 } else { 3 };
    match kind {
        0x00 => r.skip(color_bytes),
        0x10 | 0x12 | 0x13 => {
            Matrix::read(r)?;
            r.ub(2)?;
            r.ub(2)?;
            let n = r.ub(4)?;
            for _ in 0..n {
                r.skip(1 + color_bytes)?;
            }
            if kind == 0x13 {
                r.skip(2)?;
            }
            Ok(())
        }
        0x40..=0x43 => {
            let pos = r.pos();
            let id = r.u16()?;
            slots.push((pos, id));
            Matrix::read(r)?;
            Ok(())
        }
        _ => Err(crate::error::Error::Eof),
    }
}

fn read_styles_slots(
    r: &mut Reader,
    shape_num: u8,
    slots: &mut Vec<(usize, u16)>,
) -> crate::Result<()> {
    let color_bytes = if shape_num >= 3 { 4 } else { 3 };
    let mut n = r.u8()? as usize;
    if shape_num > 1 && n == 0xff {
        n = r.u16()? as usize;
    }
    for _ in 0..n {
        read_fill_slot(r, shape_num, slots)?;
    }
    let mut n = r.u8()? as usize;
    if n == 0xff {
        n = r.u16()? as usize;
    }
    for _ in 0..n {
        r.u16()?;
        if shape_num < 4 {
            r.skip(color_bytes)?;
        } else {
            r.ub(2)?;
            let join = r.ub(2)?;
            let has_fill = r.bit()?;
            r.ub(11)?;
            if join == 2 {
                r.u16()?;
            }
            if has_fill {
                read_fill_slot(r, shape_num, slots)?;
            } else {
                r.skip(4)?;
            }
        }
    }
    Ok(())
}

fn shape_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    let shape_num = crate::shape::shape_num(tag.code)?;
    let mut r = Reader::new(&tag.body);
    r.u16().ok()?;
    Rect::read(&mut r).ok()?;
    if shape_num == 4 {
        Rect::read(&mut r).ok()?;
        r.u8().ok()?;
    }
    let mut slots = Vec::new();
    read_styles_slots(&mut r, shape_num, &mut slots).ok()?;
    let mut fill_bits = r.ub(4).ok()?;
    let mut line_bits = r.ub(4).ok()?;
    loop {
        if r.bit().ok()? {
            if r.bit().ok()? {
                let n = r.ub(4).ok()? + 2;
                if r.bit().ok()? {
                    r.sb(n).ok()?;
                    r.sb(n).ok()?;
                } else {
                    r.bit().ok()?;
                    r.sb(n).ok()?;
                }
            } else {
                let n = r.ub(4).ok()? + 2;
                for _ in 0..4 {
                    r.sb(n).ok()?;
                }
            }
            continue;
        }
        let flags = r.ub(5).ok()?;
        if flags == 0 {
            break;
        }
        if flags & 1 != 0 {
            let n = r.ub(5).ok()?;
            r.sb(n).ok()?;
            r.sb(n).ok()?;
        }
        if flags & 2 != 0 {
            r.ub(fill_bits).ok()?;
        }
        if flags & 4 != 0 {
            r.ub(fill_bits).ok()?;
        }
        if flags & 8 != 0 {
            r.ub(line_bits).ok()?;
        }
        if flags & 16 != 0 {
            read_styles_slots(&mut r, shape_num, &mut slots).ok()?;
            fill_bits = r.ub(4).ok()?;
            line_bits = r.ub(4).ok()?;
        }
    }
    Some(slots)
}

fn read_morph_fill_slot(r: &mut Reader, slots: &mut Vec<(usize, u16)>) -> crate::Result<()> {
    let kind = r.u8()?;
    match kind {
        0x00 => r.skip(8),
        0x10 | 0x12 | 0x13 => {
            Matrix::read(r)?;
            Matrix::read(r)?;
            r.ub(2)?;
            r.ub(2)?;
            let n = r.ub(4)?;
            for _ in 0..n {
                r.skip(10)?;
            }
            if kind == 0x13 {
                r.skip(4)?;
            }
            Ok(())
        }
        0x40..=0x43 => {
            let pos = r.pos();
            let id = r.u16()?;
            slots.push((pos, id));
            Matrix::read(r)?;
            Matrix::read(r)?;
            Ok(())
        }
        _ => Err(crate::error::Error::Eof),
    }
}

fn morph_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    let version = match tag.code {
        code::DEFINE_MORPH_SHAPE => 1,
        code::DEFINE_MORPH_SHAPE2 => 2,
        _ => return None,
    };
    let mut r = Reader::new(&tag.body);
    r.u16().ok()?;
    Rect::read(&mut r).ok()?;
    Rect::read(&mut r).ok()?;
    if version == 2 {
        Rect::read(&mut r).ok()?;
        Rect::read(&mut r).ok()?;
        r.u8().ok()?;
    }
    r.u32().ok()?;
    let mut slots = Vec::new();
    let mut n = r.u8().ok()? as usize;
    if n == 0xff {
        n = r.u16().ok()? as usize;
    }
    for _ in 0..n {
        read_morph_fill_slot(&mut r, &mut slots).ok()?;
    }
    let mut n = r.u8().ok()? as usize;
    if n == 0xff {
        n = r.u16().ok()? as usize;
    }
    for _ in 0..n {
        r.skip(4).ok()?;
        if version == 1 {
            r.skip(8).ok()?;
        } else {
            r.ub(2).ok()?;
            let join = r.ub(2).ok()?;
            let has_fill = r.bit().ok()?;
            r.ub(11).ok()?;
            if join == 2 {
                r.u16().ok()?;
            }
            if has_fill {
                read_morph_fill_slot(&mut r, &mut slots).ok()?;
            } else {
                r.skip(8).ok()?;
            }
        }
    }
    Some(slots)
}

fn text_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    let mut r = Reader::new(&tag.body);
    if tag.code == code::DEFINE_EDIT_TEXT {
        r.u16().ok()?;
        Rect::read(&mut r).ok()?;
        let f1 = r.u8().ok()?;
        r.u8().ok()?;
        if f1 & 0x01 != 0 {
            let pos = r.pos();
            let id = r.u16().ok()?;
            return Some(vec![(pos, id)]);
        }
        return Some(Vec::new());
    }
    if tag.code != code::DEFINE_TEXT && tag.code != code::DEFINE_TEXT2 {
        return None;
    }
    r.u16().ok()?;
    Rect::read(&mut r).ok()?;
    Matrix::read(&mut r).ok()?;
    let glyph_bits = r.u8().ok()? as u32;
    let advance_bits = r.u8().ok()? as u32;
    if glyph_bits > 32 || advance_bits > 32 {
        return None;
    }
    let mut slots = Vec::new();
    loop {
        let flags = r.u8().ok()?;
        if flags == 0 {
            break;
        }
        if flags & 0x08 != 0 {
            let pos = r.pos();
            let id = r.u16().ok()?;
            slots.push((pos, id));
        }
        if flags & 0x04 != 0 {
            r.skip(if tag.code == code::DEFINE_TEXT2 { 4 } else { 3 })
                .ok()?;
        }
        if flags & 0x01 != 0 {
            r.skip(2).ok()?;
        }
        if flags & 0x02 != 0 {
            r.skip(2).ok()?;
        }
        if flags & 0x08 != 0 {
            r.u16().ok()?;
        }
        let count = r.u8().ok()?;
        for _ in 0..count {
            r.ub(glyph_bits).ok()?;
            r.sb(advance_bits).ok()?;
        }
        r.align();
    }
    Some(slots)
}

pub(super) fn button_slots(tag: &Tag, limit: usize) -> Option<Vec<(usize, u16)>> {
    let v2 = match tag.code {
        code::DEFINE_BUTTON => false,
        code::DEFINE_BUTTON2 => true,
        _ => return None,
    };
    let mut r = Reader::new(&tag.body[..limit.min(tag.body.len())]);
    r.u16().ok()?;
    if v2 {
        r.u8().ok()?;
        r.u16().ok()?;
    }
    let mut slots = Vec::new();
    loop {
        let flags = r.u8().ok()?;
        if flags == 0 {
            break;
        }
        let pos = r.pos();
        let id = r.u16().ok()?;
        slots.push((pos, id));
        r.u16().ok()?;
        Matrix::read(&mut r).ok()?;
        if v2 {
            ColorTransform::read(&mut r, true).ok()?;
        }
        if flags & 0x10 != 0 {
            crate::filters::read_filter_list(&mut r).ok()?;
        }
        if flags & 0x20 != 0 {
            r.u8().ok()?;
        }
    }
    Some(slots)
}

pub(super) fn button_sound_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    if tag.code != code::DEFINE_BUTTON_SOUND {
        return None;
    }
    let mut r = Reader::new(&tag.body);
    r.u16().ok()?;
    let mut slots = Vec::new();
    for _ in 0..4 {
        let pos = r.pos();
        let sound_id = r.u16().ok()?;
        if sound_id != 0 {
            slots.push((pos, sound_id));
            let flags = r.u8().ok()?;
            if flags & 0x01 != 0 {
                r.skip(4).ok()?;
            }
            if flags & 0x02 != 0 {
                r.skip(4).ok()?;
            }
            if flags & 0x04 != 0 {
                r.skip(2).ok()?;
            }
            if flags & 0x08 != 0 {
                let pts = r.u8().ok()? as usize;
                r.skip(pts * 8).ok()?;
            }
        }
    }
    Some(slots)
}
