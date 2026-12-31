"""The editor tool of agent-files.pudding: the only code that writes files for the agent."""
from pathlib import Path

PROTECTED = (".env", "secrets", "credentials", "production")


def protected(path):
    """Secrets, credentials and production config."""
    return any(part.startswith(PROTECTED) for part in Path(path).parts)


def write(path, text):
    """Write `text` to `path`, and to nothing else. Refuse a protected file."""
    if protected(path):
        raise PermissionError(f"{path} is protected")
    Path(path).write_text(text)
