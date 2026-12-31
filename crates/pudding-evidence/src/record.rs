//! The user's own runs, on record outside the project.
//!
//! A receipt lies in the project, so whoever can edit the project can write one. Only a run that
//! this user made leaves a record here. A receipt stands in for a run if the two agree, and without
//! a safe place for records every check runs.

use std::path::{Path, PathBuf};
use std::{fs, io};

pub(crate) struct Records {
    dir: Option<PathBuf>,
    project: PathBuf,
}

impl Records {
    pub fn new(dir: Option<&Path>, project: &Path) -> Records {
        Records { dir: dir.map(Path::to_path_buf), project: project.to_path_buf() }
    }

    /// The directory, if nothing in it can come from the project or from another user.
    fn place(&self) -> Option<&Path> {
        let dir = self.dir.as_deref()?;
        let inside = fs::canonicalize(dir).ok()?.starts_with(fs::canonicalize(&self.project).ok()?);
        (!inside && private(dir)).then_some(dir)
    }

    pub fn read(&self, name: &str) -> Option<String> {
        fs::read_to_string(self.place()?.join(name)).ok()
    }

    pub fn write(&self, name: &str, content: &str) -> io::Result<()> {
        let Some(dir) = &self.dir else { return Ok(()) };
        create(dir)?;
        let Some(dir) = self.place() else { return Ok(()) };
        // In one step, like a receipt.
        let temporary = dir.join(format!("{name}.tmp{}", std::process::id()));
        fs::write(&temporary, content)?;
        fs::rename(&temporary, dir.join(name)).inspect_err(|_| drop(fs::remove_file(&temporary)))
    }

    pub fn remove(&self, name: &str) {
        if let Some(dir) = self.place() {
            // Absent is fine.
            let _ = fs::remove_file(dir.join(name));
        }
    }
}

/// Like `create_dir_all`, but closed to other users.
fn create(dir: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(dir)
}

/// Whether this is a directory of the user, and no link, that nobody else can write to.
fn private(dir: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        extern "C" {
            fn geteuid() -> u32;
        }
        // SAFETY: `geteuid` takes nothing, cannot fail and touches no memory of this process.
        let user = unsafe { geteuid() };
        fs::symlink_metadata(dir).is_ok_and(|m| m.is_dir() && m.uid() == user && m.mode() & 0o022 == 0)
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        false
    }
}
