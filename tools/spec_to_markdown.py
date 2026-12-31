#!/usr/bin/env python3
"""Write spec/pudding-specification.md and spec/figures/ from spec/pudding-specification.html.

    python3 tools/spec_to_markdown.py

GitHub shows an HTML file as source, so the Markdown copy is what a visitor reads there. The HTML
stays the original. Needs pandoc.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "spec" / "pudding-specification.html"
TARGET = ROOT / "spec" / "pudding-specification.md"
FIGURES = ROOT / "spec" / "figures"


def styles(page):
    """The rules that the drawings need, with the colors of the light theme."""
    css = re.search(r"<style>(.*?)</style>", page, re.S).group(1)
    root = re.search(r":root\s*\{[^}]*\}", css).group(0)
    rules = re.findall(r"\.svg[\w-]+(?:\s*,\s*\.svg[\w-]+)*\s*\{[^}]*\}", css)
    return root.replace(":root", "svg") + "".join(rules)


def main():
    page = SOURCE.read_text(encoding="utf-8")
    style = styles(page)
    FIGURES.mkdir(exist_ok=True)
    for old in FIGURES.glob("*.svg"):
        old.unlink()

    def figure(m):
        svg = m.group(1)
        title = re.search(r"<title[^>]*>(.*?)</title>", svg, re.S).group(1).strip()
        name = re.search(r'aria-labelledby="([\w-]+)-title', svg).group(1)
        box = re.search(r'viewBox="0 0 (\d+) (\d+)"', svg)
        head, rest = svg.split(">", 1)
        ground = f'<rect width="{box.group(1)}" height="{box.group(2)}" fill="#fffefa"/>'
        (FIGURES / f"{name}.svg").write_text(f"{head}><style>{style}</style>{ground}{rest}\n", encoding="utf-8")
        return f"<p>FIGURE{name}|{title}FIGURE</p>"

    body = re.search(r'<main id="main">(.*?)</main>', page, re.S).group(1)
    contents = re.findall(r'<section id="([\w-]+)" data-title="([^"]*)"', body)
    body = re.sub(r'<span class="number">.*?</span>', "", body, flags=re.S)
    body = re.sub(r'<pre data-example="[^"]*"><code class="language-pudding">', '<pre class="python"><code>', body)
    body = re.sub(r'<div class="art">\s*(<svg.*?</svg>)\s*</div>', figure, body, flags=re.S)
    # A download link carries the whole example in its address; the name is enough here.
    body = re.sub(r'<a download="[^"]*" href="data:[^"]*">(.*?)</a>', r"<code>\1</code>", body, flags=re.S)
    # Links inside the document go to the ids of its sections, which Markdown headings do not keep.
    body = re.sub(r'<(section|h[1-6]|div|table|p|li|dt)\b([^>]*?)\bid="([\w-]+)"([^>]*)>', r"<\1\2\4><p>ANCHOR\3ANCHOR</p>", body)
    out = subprocess.run(
        ["pandoc", "-f", "html", "-t", "gfm-raw_html", "--wrap=none"], input=body, capture_output=True, text=True, check=True
    ).stdout
    out = re.sub(r"ANCHOR([\w-]+)ANCHOR", r'<a id="\1"></a>', out)
    out = re.sub(r"FIGURE([\w-]+)\\?\|(.*?)FIGURE", r"![\2](figures/\1.svg)", out)
    # GitHub has no colors for Pudding. Python's are close enough, as in the README, and the examples are marked so.
    out = re.sub(r"^``` ?python$", "```python", out, flags=re.M)
    listing = "".join(f"{n}. [{title}](#{anchor})\n" for n, (anchor, title) in enumerate(contents, 1))
    note = (
        "> This is the specification as Markdown, made from "
        "[`pudding-specification.html`](pudding-specification.html) by `tools/spec_to_markdown.py` so that it can be "
        "read on GitHub. The HTML has the navigation, the themes and the examples as downloads.\n\n"
    )
    head, rest = out.split("\n<a id=", 1)
    out = f"{head.rstrip()}\n\n## Contents\n\n{listing}\n<a id={rest}"
    anchor = '<a id="top"></a>\n\n'
    TARGET.write_text(anchor + note + out.strip() + "\n", encoding="utf-8")
    print(f"{TARGET.relative_to(ROOT)}: {len(out.splitlines())} lines, {len(list(FIGURES.glob('*.svg')))} figures")


if __name__ == "__main__":
    sys.exit(main())
