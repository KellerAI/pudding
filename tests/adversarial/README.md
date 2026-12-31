# Adversarial models

Small models written to make `pudding check` give a wrong verdict. The directories name what they probe. The format is that of `tests/README.md`.

The expectations are verdicts of the tool that agree with the reference interpreter `pudding-ref`, or that differ from it for a reason that the `note` of the case states.

The cases about hidden facts are in `tests/archive/observation/` since D72.

## Pending cases

There are none. A model that the tool gets wrong goes into `failing/`. The golden harness has no key for skipping a case, so its expectation file is named `NAME.toml.pending`, which the harness does not pick up. It states the correct result, with the reason in `note`. When the bug is fixed, rename the file to `NAME.toml` and move both files to the directory that fits.
