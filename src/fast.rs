//! Maps and sets with a quick hash. The keys are addresses and register numbers, so the standard one, made to
//! withstand hostile keys, costs more than the look-up itself.
use std::hash::{BuildHasherDefault, Hasher};
#[derive(Default, Clone, Copy)]
pub struct Quick(u64);
impl Quick { #[inline] fn add(&mut self, v: u64) { self.0 = (self.0.rotate_left(23) ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15) } }
impl Hasher for Quick {
    #[inline] fn write(&mut self, b: &[u8]) { for c in b.chunks(8) { let mut x = [0; 8]; x[..c.len()].copy_from_slice(c); self.add(u64::from_le_bytes(x) ^ (c.len() as u64) << 59) } }
    #[inline] fn write_u8(&mut self, v: u8) { self.add(v as u64) }
    #[inline] fn write_u16(&mut self, v: u16) { self.add(v as u64) }
    #[inline] fn write_u32(&mut self, v: u32) { self.add(v as u64) }
    #[inline] fn write_u64(&mut self, v: u64) { self.add(v) }
    #[inline] fn write_usize(&mut self, v: usize) { self.add(v as u64) }
    #[inline] fn write_i64(&mut self, v: i64) { self.add(v as u64) }
    #[inline] fn finish(&self) -> u64 { let x = self.0; x ^ x >> 32 }
}
pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Quick>>;
pub type HashSet<T> = std::collections::HashSet<T, BuildHasherDefault<Quick>>;
