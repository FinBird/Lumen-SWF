pub(crate) fn content(bytes: &[u8]) -> [u8; 32] {
    *blake3::hash(bytes).as_bytes()
}

/// Candidate buckets always verify the original bytes before accepting a match.
pub(crate) fn candidate(bytes: &[u8]) -> [u8; 32] {
    #[cfg(feature = "diff-xxh3")]
    {
        let mut key = [0; 32];
        key[..16].copy_from_slice(&xxhash_rust::xxh3::xxh3_128(bytes).to_le_bytes());
        key
    }
    #[cfg(not(feature = "diff-xxh3"))]
    content(bytes)
}

/// A compact feature for scoring. This digest does not establish identity.
pub(crate) fn short(bytes: &[u8]) -> u128 {
    let bytes = candidate(bytes);
    u128::from_le_bytes(bytes[..16].try_into().expect("128-bit prefix"))
}
