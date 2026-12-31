# Security

## Report a problem in private

Use ["Report a vulnerability"](https://github.com/KellerAI/pudding/security/advisories/new) on the tab "Security and quality" of this repository. The report is not public. Besides you, the admins and security managers of the repository and its organization can read it, and the people whom they add. Do not describe the problem in an issue, because issues are public.

Your contacts are Sid ([`@trehansiddharth`](https://github.com/trehansiddharth)) and Jonathan ([`@jonathan-kellerai`](https://github.com/jonathan-kellerai)). If you cannot use that page, open [this prepared issue](https://github.com/KellerAI/pudding/issues/new?template=bug.yml&title=Security+contact&what=@trehansiddharth+@jonathan-kellerai+Please+open+a+private+advisory+and+add+me+to+it.&steps=I+will+send+the+details+in+private.) and add nothing about the problem. One of them then adds you to a private advisory, and you send the details there.

Both ways need a GitHub account.

Send the design and the command that show the problem, the output of `pudding --version`, and what somebody could do with it.

## What to report here

`pudding` should be safe to run on a design that somebody else wrote. Report it here if checking a design, an observation file or a saved report

- runs a command that the design names, although you did not give `--trust-evidence`
- runs any other code from these files
- writes to a file that you did not name, outside of `.pudding-receipts/` and the record of your own runs in `~/.local/state/pudding/`

With `--trust-evidence`, `pudding` runs the commands that the design names, with your rights. That is what they are for. **Read a design before you trust it.**

A wrong verdict is a bug: [open an issue](CONTRIBUTING.md#report-a-wrong-verdict). Report it here instead if a real system relies on that verdict and an issue would put it at risk.

## Versions

There is no release yet. Fixes go to the default branch.
