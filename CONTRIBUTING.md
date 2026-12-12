# Contributing

Issues and pull requests are welcome: a mistake in a write-up, a statement you think is misread, a proof that
could be simpler, a new example, documentation that left you stuck, or work on the toolkits.

## What can change, and what cannot

- **`proofs/`, `OMAStatements/` and `OMAReductions/` stay as they are.** These files are byte-identical to the
  files on Left to Solve (the statements and the reduction were written by other contributors; the proofs are
  the files its checker accepted), and the README's Provenance table lists their SHA-256. A correction to them
  belongs upstream, in [Left to Solve's repository](https://github.com/lefttosolve2/open-math-agents).
- **Everything else can change**: the toolkits in `TM2Core/` and `Gadgets/`, the development sources in
  `Solutions/`, the examples, the scripts, the CI workflow and the documentation.
- **Toolchain.** Lean `v4.33.1` and Mathlib `v4.33.1` are the versions Left to Solve checks against. A port to
  newer versions is welcome as a separate pull request; it must keep every check below passing.

## Build and check

```bash
lake exe cache get                 # prebuilt Mathlib for the pinned commit
lake build                         # every library, the six proofs, the examples
python3 scripts/check_axioms.py    # 23 targets, standard axioms only
```

A pull request is ready when:

- `lake build` succeeds, and the only ``declaration uses `sorry` `` warnings are the three statements' `main`;
- `python3 scripts/check_axioms.py` reports all 23 targets `ok` (add a target for a new headline theorem);
- the [CI workflow](.github/workflows/build.yml), which runs the same steps on Linux, is green.

The [usage guide](docs/usage.md) explains the build in more detail, including how to build one module at a time
when memory is short.

## Style

- Follow the style of the surrounding file, and Mathlib's conventions where in doubt.
- Every file has a module docstring (`/-! … -/`) after its imports, and every new definition or theorem that
  others are meant to use a docstring (`/-- … -/`) saying in words what it states.
- No `sorry`, no new `axiom`, no `native_decide` (they fail the axiom check).
- New files start with the repository's MIT header (see any file in `Gadgets/`). Files adapted from Google
  DeepMind's formal-papers keep their Apache-2.0 header and list their changes; if you adapt more code from
  there, say so in the file and in [NOTICE](NOTICE).
- Documentation is plain Markdown in `docs/`; keep the problem pages ([docs/mo-314508.md](docs/mo-314508.md)
  and the others) in step with the Lean files they point to, including the `#L` line links.

## Licence of contributions

By contributing you agree that your contribution is licensed like the files it changes: code, Lean and
documentation under the MIT License ([LICENSE](LICENSE)), and changes to the files adapted from formal-papers under
the Apache License 2.0.

---
Text licensed under the [MIT License](LICENSE), © 2026 Metavert LLC.
