//! SHA-256 and hexadecimal. The digest itself comes from the `sha2` crate.

use sha2::{Digest, Sha256};
use std::io::{self, Read};
use std::{fs, path::Path};

/// SHA-256 digest of `bytes`.
pub fn sha256(bytes: impl AsRef<[u8]>) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

/// SHA-256 digest of a regular file, or of the one a link leads to. It is read in pieces, so it can
/// be of any size. A device might never end and is refused.
pub fn file(path: &Path) -> io::Result<[u8; 32]> {
    if !fs::metadata(path)?.is_file() {
        return Err(io::Error::other("not a regular file"));
    }
    let mut file = fs::File::open(path)?;
    let (mut hash, mut piece) = (Sha256::new(), Vec::new());
    while file.by_ref().take(1 << 16).read_to_end(&mut piece)? > 0 {
        hash.update(&piece);
        piece.clear();
    }
    Ok(hash.finalize().into())
}

/// Lowercase hexadecimal.
pub fn hex(bytes: impl AsRef<[u8]>) -> String {
    bytes.as_ref().iter().map(|b| format!("{b:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(b: &[u8]) -> String {
        hex(sha256(b))
    }

    #[test]
    fn nist_empty() {
        assert_eq!(h(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    }

    #[test]
    fn nist_abc() {
        assert_eq!(h(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }

    #[test]
    fn nist_448_bits() {
        assert_eq!(
            h(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn nist_million_a() {
        assert_eq!(h(&vec![b'a'; 1_000_000]), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }

    #[test]
    fn files_in_pieces() {
        let path = std::env::temp_dir().join(format!("pudding-sha256-{}", std::process::id()));
        for size in [0, 1, 1 << 16, (1 << 16) + 1, 200_000] {
            let bytes = vec![b'a'; size];
            fs::write(&path, &bytes).unwrap();
            assert_eq!(file(&path).unwrap(), sha256(&bytes), "{size}");
        }
        fs::remove_file(&path).unwrap();
        assert!(file(&path).is_err() && file(&std::env::temp_dir()).is_err());
    }

    #[test]
    fn hex_pads() {
        assert_eq!(hex([0u8, 0x0f, 0xff]), "000fff");
    }
}
