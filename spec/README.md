# Specification

[`pudding-specification.md`](pudding-specification.md) is the specification of the Pudding language, with its grammar and examples, in a form that GitHub displays. [`pudding-specification.html`](pudding-specification.html) is the original: download it and open it in a browser for the navigation, the themes and the examples as downloads. It needs nothing from the network.

It specifies language version 0.1, the version that this repository implements.

**It is a draft, and the tool does not implement all of it yet.** Where the two differ, [`docs/semantics.md`](../docs/semantics.md) says what the tool does and [`docs/limitations.md`](../docs/limitations.md) what it cannot do. Two differences meet the eye at once:

- The document has the verdicts `Inconclusive` and `Unsupported`. The tool reports `Unsupported` for both, with a code that says why.
- An action that is only known to finish within a bounded search does not keep the tool from accepting a design. The report then says `bounded` below `ACCEPTED`. The document asks for `Inconclusive` and no acceptance.

The 35 examples of the document are in [`examples/spec-v01/`](../examples/spec-v01) as separate files.

## The published copy

The HTML is the document of 31 December 2026 with these changes for publication: the earlier working name of the language is replaced by "Pudding" and "version 0.1", the command is called `pudding` where it was `pd`, the instruction that kept search engines away is removed, and so is a note that linked to two documents that are not published. Nothing else differs. SHA-256:

```
d7a7a67c8911259e41ee14c0b18034ed302a1c9e50d5c877d9878bd7dbee7b89  pudding-specification.html
```

The Markdown is made from the HTML by `python3 tools/spec_to_markdown.py`, which needs pandoc; the drawings go to `figures/`. Change the HTML and run it again, never the Markdown alone.

## Licence

The specification is licensed under the Apache License, Version 2.0, like the rest of this repository; see [`../LICENSE`](../LICENSE).
