//! Well-known algorithms, told by the numbers only they use: the first bytes of their tables, and their constants.
const fn b(x: [u8; 8]) -> u64 { u64::from_le_bytes(x) }
/// What the table that starts with these eight bytes belongs to.
pub fn table(v: u64) -> Option<&'static str> {
    const T: &[(u64, &str)] = &[
        (b([0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5]), "AES encryption"), (b([0xc6, 0x63, 0x63, 0xa5, 0xf8, 0x7c, 0x7c, 0x84]), "AES encryption"), (b([0xa5, 0x63, 0x63, 0xc6, 0x84, 0x7c, 0x7c, 0xf8]), "AES encryption"), (b([0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38]), "AES decryption"), (b([0x50, 0xa7, 0xf4, 0x51, 0x53, 0x65, 0x41, 0x7e]), "AES decryption"), (b([0x51, 0xf4, 0xa7, 0x50, 0x7e, 0x41, 0x65, 0x53]), "AES decryption"),
        (b([0x98, 0x2f, 0x8a, 0x42, 0x91, 0x44, 0x37, 0x71]), "SHA-256"), (b([0x42, 0x8a, 0x2f, 0x98, 0x71, 0x37, 0x44, 0x91]), "SHA-256"), (b([0x22, 0xae, 0x28, 0xd7, 0x98, 0x2f, 0x8a, 0x42]), "SHA-512"), (b([0x42, 0x8a, 0x2f, 0x98, 0xd7, 0x28, 0xae, 0x22]), "SHA-512"), (b([0x78, 0xa4, 0x6a, 0xd7, 0x56, 0xb7, 0xc7, 0xe8]), "MD5"), (b([1, 0, 0, 0, 0, 0, 0, 0]), "?keccak"),
        (b([0, 0, 0, 0, 0x96, 0x30, 7, 0x77]), "CRC-32"), (b([0, 0, 0, 0, 3, 0x83, 0x6b, 0xf2]), "CRC-32C"), (b([0, 0, 0, 0, 0xb7, 0x1d, 0xc1, 4]), "CRC-32 (bzip2 form)"), (b([0, 0, 0, 0, 4, 0xc1, 0x1d, 0xb7]), "CRC-32 (bzip2 form)"), (b([0, 0, 0x21, 0x10, 0x42, 0x20, 0x63, 0x30]), "CRC-16"), (b([0, 0, 0xc1, 0xc0, 0x81, 0xc1, 0x40, 1]), "CRC-16"), (b([0, 0, 0x89, 0x11, 0x12, 0x23, 0x9b, 0x32]), "CRC-16"), (b([0, 0xc0, 0xc1, 1, 0xc3, 3, 2, 0xc2]), "CRC-16"),
        (b([0x88, 0x6a, 0x3f, 0x24, 0xd3, 8, 0xa3, 0x85]), "Blowfish"), (b([0xd6, 0x90, 0xe9, 0xfe, 0xcc, 0xe1, 0x3d, 0xb7]), "SM4 encryption"), (b([0x3a, 0x32, 0x2a, 0x22, 0x1a, 0x12, 0x0a, 2]), "DES"), (b([14, 4, 13, 1, 2, 15, 11, 8]), "DES"),
        (b([3, 0, 4, 0, 5, 0, 6, 0]), "unpacking deflate (zip and PNG)"), (b([16, 17, 18, 0, 8, 7, 9, 6]), "deflate (zip and PNG)"), (b([16, 0, 17, 0, 18, 0, 0, 0]), "deflate (zip and PNG)"),
        (b([0, 1, 8, 16, 9, 2, 3, 10]), "JPEG or MPEG block order"), (b([16, 11, 12, 14, 12, 10, 16, 14]), "JPEG quality table"), (b(*b"ABCDEFGH"), "?base64"), (b(*b"expand 3"), "ChaCha20 or Salsa20"), (b([0x41, 0x41, 0x36, 0xd0, 0x8c, 0x5e, 0xd2, 0xbf]), "secp256k1 (Bitcoin signatures)"), (b([0x2f, 0xfc, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff]), "secp256k1 (Bitcoin signatures)"),
    ];
    T.iter().find(|t| t.0 == v).map(|t| t.1)
}
/// Some tables need a longer look.
pub fn table_at(d: &[u8]) -> Option<&'static str> { match table(u64::from_le_bytes(d.get(..8)?.try_into().ok()?))? { "?keccak" => (d.get(8..16)? == [0x82, 0x80, 0, 0, 0, 0, 0, 0]).then_some("SHA-3"), "?base64" => (d.get(8..64)? == &b"IJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"[..56]).then_some("Base64"), s => Some(s) } }
/// What a number this unusual is used for. Weak signs, shared by several algorithms, say so.
pub fn number(v: u64) -> Option<&'static str> {
    if v < 0x1_0000 { return None } let v = if v >> 32 == 0xffff_ffff { v & 0xffff_ffff } else { v };
    Some(match v {
        0xedb8_8320 => "CRC-32", 0x82f6_3b78 => "CRC-32C", 0x04c1_1db7 => "CRC-32 (bzip2 form)", 0xca62_c1d6 => "SHA-1", 0x5a82_7999 | 0x6ed9_eba1 | 0x8f1b_bcdc | 0xc3d2_e1f0 => "SHA-1 or RIPEMD-160", 0x6745_2301 | 0xefcd_ab89 | 0x98ba_dcfe | 0x1032_5476 => "MD5 or SHA-1 start values", 0x6a09_e667 | 0xbb67_ae85 | 0x3c6e_f372 | 0xa54f_f53a | 0x428a_2f98 | 0x7137_4491 => "SHA-256", 0x6a09_e667_f3bc_c908 | 0xbb67_ae85_84ca_a73b => "SHA-512", 0xd76a_a478 | 0xe8c7_b756 => "MD5",
        0xc6ef_3720 | 0x61c8_8647 => "golden-ratio key steps (as in TEA)", 0x6170_7865 | 0x3320_646e | 0x7962_2d32 | 0x6b20_6574 => "ChaCha20 or Salsa20", 0x736f_6d65_7073_6575 | 0x646f_7261_6e64_6f6d | 0x6c79_6765_6e65_7261 | 0x7465_6462_7974_6573 => "SipHash",
        0x9e37_79b1 | 0x85eb_ca77 | 0x9e37_79b1_85eb_ca87 | 0xc2b2_ae3d_27d4_eb4f => "xxHash", 0xcc9e_2d51 | 0x1b87_3593 | 0x85eb_ca6b | 0x87c3_7b91_1142_53d5 => "MurmurHash", 0x811c_9dc5 | 0x0100_0193 | 0xcbf2_9ce4_8422_2325 | 0x100_0000_01b3 => "FNV hash", 0x9908_b0df | 0x6c07_8965 => "Mersenne Twister random numbers", 0x41c6_4e6d => "simple random numbers", 0x5851_f42d_4c95_7f2d => "PCG random numbers", 0xbf58_476d_1ce4_e5b9 | 0x94d0_49bb_1331_11eb => "SplitMix random numbers", 0x5f37_59df | 0x5f37_5a86 => "fast inverse square root",
        0xfd2f_b528 => "zstd format", 0x184d_2204 => "LZ4 format", 0x464c_457f => "ELF format", 0x0403_4b50 | 0x0605_4b50 | 0x0201_4b50 => "ZIP format", 0x4550 | 0xfeed_facf => "program headers", 0xd00d_feed | 0xedfe_0dd0 => "device trees", 0x4746_5542 | 0x4655_4747 => "GGUF format",
        _ => return None,
    })
}
