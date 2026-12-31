# For agents

Run `tools/check` before you hand over a change. It takes minutes and needs Z3 4.13.3, which `PUDDING_Z3` can name.

Hand over with these five points:

1. **Commit:** the hash, and the commit it is based on.
2. **Change:** what changed and why.
3. **Result:** the command you ran and what it said. Report a failure as a failure.
4. **Skipped:** what you did not run or do.
5. **Next:** what should happen now.

If the commit, its base or a result changes later, hand over again.

- Work in a worktree and a target directory (`CARGO_TARGET_DIR`) of your own.
- Do not use `--trust-evidence` unless a person asked for it. It runs the commands that a design names.
- When a test fails, first decide which side is wrong. Do not change an expectation to make it pass.
- Never add `Signed-off-by`; only a person signs ([`CONTRIBUTING.md`](CONTRIBUTING.md#rules-for-pull-requests)). Use `Co-Authored-By`.
- `docs/` is what counts, not a wiki or an issue. Start with the [list of documents](README.md#documents).
