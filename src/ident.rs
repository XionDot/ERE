/// Bits of information per byte: 8 is noise, which code never is.
pub fn entropy(b: &[u8]) -> f64 {
    let mut n = [0u32; 256];
    let step = (b.len() / (1 << 20)).max(1);
    let mut t = 0u32;
    for x in b.iter().step_by(step) { n[*x as usize] += 1; t += 1 }
    n.iter().filter(|x| **x > 0).map(|x| { let p = *x as f64 / t as f64; -p * p.log2() }).sum()
}
