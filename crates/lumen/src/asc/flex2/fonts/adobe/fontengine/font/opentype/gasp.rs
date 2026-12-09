//! Port of afe.jar `com.adobe.fontengine.font.opentype.Gasp`.

use std::collections::BTreeMap;

use crate::asc::flex2::fonts::adobe::fontengine::font::font_byte_array::FontByteArray;
use crate::asc::flex2::fonts::adobe::fontengine::font::opentype::ot_byte_array::{OTByteArray, OTByteArrayBuilder};
use crate::asc::flex2::fonts::adobe::fontengine::font_engine_exception::FontResult;

#[derive(Clone, Debug, Default)]
pub struct Gasp {
    pub data: OTByteArray,
}

impl Gasp {
    pub fn new(a: FontByteArray) -> Gasp {
        Gasp { data: OTByteArray::from_font_byte_array(a) }
    }

    pub fn get_behavior(&self, d: f64) -> FontResult<i32> {
        let range_count = self.data.getuint16(2)?;
        for range in 0..range_count {
            let offset = 4 + 4 * range;
            let max_ppem = self.data.getuint16(offset)?;
            if d <= f64::from(max_ppem) {
                return self.data.getuint16(offset + 2);
            }
        }
        Ok(0)
    }

    pub fn subset_and_stream(&self, map: &mut BTreeMap<i32, OTByteArrayBuilder>) {
        map.insert(1734439792, OTByteArray::get_ot_byte_array_builder_instance_from(&self.data));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn behavior_lookup_stops_after_the_declared_ranges() {
        let bytes = [0, 0, 0, 1, 0, 8, 0, 2, 0, 16, 0, 3];
        let gasp = Gasp::new(FontByteArray::from_bytes(&bytes, bytes.len() as i32).unwrap());
        assert_eq!(gasp.get_behavior(8.0).unwrap(), 2);
        assert_eq!(gasp.get_behavior(9.0).unwrap(), 0);
    }
}
