//! Files that a project supplies. A symbolic link among them may lead out of the project, and a
//! device or an enormous file may use up all memory, so none of these is taken for a file of its own.
//!
//! This is about what a project contains. It is no protection from a process that changes the
//! directories at the same time.

use std::fs::{self, File, Metadata};
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};

fn refuse(path: &Path, what: &str) -> io::Error {
    io::Error::other(format!("{} {what}", path.file_name().unwrap_or_default().to_string_lossy()))
}

/// What is at `path`. Fails if that is a symbolic link.
pub fn not_a_link(path: &Path) -> io::Result<Metadata> {
    let found = fs::symlink_metadata(path)?;
    if found.is_symlink() {
        return Err(refuse(path, "is a symbolic link"));
    }
    Ok(found)
}

fn regular(path: &Path) -> io::Result<Metadata> {
    let found = not_a_link(path)?;
    if !found.is_file() {
        return Err(refuse(path, "is not a regular file"));
    }
    Ok(found)
}

/// A symbolic link on the way to `path`, or `path` itself if it is one. A link directly below `/`
/// belongs to the system, like `/tmp` on macOS, and does not count.
pub fn link_on(path: &Path) -> Option<PathBuf> {
    // With a slash at the end, a link would pass for the directory it leads to.
    let path: PathBuf = path.components().collect();
    let link = |p: &&Path| p.parent() != Some(Path::new("/")) && p.is_symlink();
    path.ancestors().find(link).map(Path::to_path_buf)
}

/// The text of a regular file of at most `limit` bytes.
pub fn read(path: &Path, limit: u64) -> io::Result<String> {
    let large = || refuse(path, &format!("is larger than {limit} bytes"));
    if regular(path)?.len() > limit {
        return Err(large());
    }
    let mut text = String::new();
    // The file may have grown since.
    if File::open(path)?.take(limit + 1).read_to_string(&mut text)? as u64 > limit {
        return Err(large());
    }
    Ok(text)
}

/// Write a regular file in one step, so an interruption leaves the old one intact. Permissions are kept.
pub fn replace(path: &Path, text: &str) -> io::Result<()> {
    let permissions = match regular(path) {
        Ok(found) => Some(found.permissions()),
        Err(e) if e.kind() == ErrorKind::NotFound => None,
        Err(e) => return Err(e),
    };
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let temporary = path.with_file_name(format!(".{name}.{}.tmp", std::process::id()));
    // Fails if there is anything of this name, so no link is followed here either.
    let mut file = File::create_new(&temporary)?;
    let result = file
        .write_all(text.as_bytes())
        .and_then(|()| permissions.map_or(Ok(()), |p| file.set_permissions(p)))
        .and_then(|()| fs::rename(&temporary, path));
    result.inspect_err(|_| drop(fs::remove_file(&temporary)))
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::{symlink, PermissionsExt};

    fn directory(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("pudding-files-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::canonicalize(dir).unwrap()
    }

    #[test]
    fn reads_have_a_limit() {
        let dir = directory("read");
        let (file, link) = (dir.join("file"), dir.join("link"));
        fs::write(&file, "four").unwrap();
        symlink("file", &link).unwrap();
        assert_eq!(read(&file, 4).unwrap(), "four");
        let why = |path: &Path, limit| read(path, limit).unwrap_err().to_string();
        assert_eq!(why(&file, 3), "file is larger than 3 bytes");
        assert_eq!(why(&link, 4), "link is a symbolic link");
        assert_eq!(why(Path::new("/dev/zero"), 4), "zero is not a regular file");
        assert_eq!(read(&dir.join("none"), 4).unwrap_err().kind(), ErrorKind::NotFound);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn replacing_follows_no_link() {
        let dir = directory("replace");
        let (file, link, other) = (dir.join("file"), dir.join("link"), dir.join("other"));
        fs::write(&other, "other").unwrap();
        replace(&file, "new").unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o640)).unwrap();
        replace(&file, "newer").unwrap();
        assert_eq!(fs::read_to_string(&file).unwrap(), "newer");
        assert_eq!(fs::metadata(&file).unwrap().permissions().mode() & 0o777, 0o640);

        symlink("other", &link).unwrap();
        assert!(replace(&link, "x").is_err() && replace(&dir, "x").is_err());
        // A link that waits under the name of the temporary file.
        symlink("other", dir.join(format!(".file.{}.tmp", std::process::id()))).unwrap();
        assert_eq!(replace(&file, "x").unwrap_err().kind(), ErrorKind::AlreadyExists);
        assert_eq!(fs::read_to_string(&other).unwrap(), "other");
        assert_eq!(fs::read_to_string(&file).unwrap(), "newer");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn links_on_the_way_are_found() {
        let dir = directory("way");
        let link = dir.join("link");
        fs::create_dir(dir.join("real")).unwrap();
        symlink("real", &link).unwrap();
        for path in ["link", "link/", "link/.", "link/file", "link/../real"] {
            assert_eq!(link_on(&dir.join(path)), Some(link.clone()), "{path}");
        }
        assert_eq!(link_on(&dir.join("real/file")), None);
        fs::remove_dir_all(dir).unwrap();
    }
}
