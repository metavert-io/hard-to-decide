# Usage guide

How to build this repository, check its proofs, and use its Lean libraries in your own work. For what each module
contains, see the [library reference](reference.md); for worked examples, [examples.md](examples.md).

## Contents

- [What you need](#what-you-need)
- [Getting the code and Mathlib](#getting-the-code-and-mathlib)
- [Building](#building)
- [Checking the axioms](#checking-the-axioms)
- [Checking a proof with Left to Solve's checker](#checking-a-proof-with-left-to-solves-checker)
- [Trying things in a scratch file](#trying-things-in-a-scratch-file)
- [Using the libraries in your own project](#using-the-libraries-in-your-own-project)
- [Proving a language NP-complete with the toolkits](#proving-a-language-np-complete-with-the-toolkits)
- [Time, memory and troubleshooting](#time-memory-and-troubleshooting)

## What you need

- [elan](https://github.com/leanprover/elan), the Lean version manager. It reads [lean-toolchain](../lean-toolchain)
  and installs Lean `v4.33.1` by itself the first time you run `lake`.
- git, and Python 3 for [scripts/check_axioms.py](../scripts/check_axioms.py) (standard library only).
- About 10 GB of free disk for Mathlib and its prebuilt files, on an SSD (see [a slow disk](#time-memory-and-troubleshooting)),
  and about 8 GB of memory for each Lean process (most of it Mathlib's memory-mapped build files).

## Getting the code and Mathlib

```bash
git clone https://github.com/metavert-io/hard-to-decide
cd hard-to-decide
lake exe cache get
```

`lake exe cache get` clones the pinned dependencies listed in [lake-manifest.json](../lake-manifest.json) (Mathlib
`v4.33.1`, commit `0df444a360`, and the packages it needs) into `.lake/packages`, then downloads Mathlib's
prebuilt files for that commit, so Mathlib is not compiled locally. You do not need `lake update`: lake-manifest.json
already pins every dependency to the versions the proofs are checked against.

## Building

| Command | Builds | Time with the Mathlib cache (Apple silicon) |
|---|---|---|
| `lake build` | everything: statements, reduction, toolkits, development sources, the six submitted files, examples | 3 to 7 minutes on many cores |
| `lake build Examples` | the examples and the modules they import (most of TM2Core and Gadgets); prints `4`, `true`, `false` | a few minutes |
| `lake build TM2Core Gadgets` | the two reusable libraries | a few minutes |
| `lake build Solutions` | the development sources of the three proofs | a few minutes |
| `lake build +mo_43679` | one submitted file (`+` names a module: `mo_314508`, `mo_43679`, `mo_156324_R1_H1` … `_H4`) | about 10 s to a minute and a half each |
| `lake build Gadgets.MonotoneNAE` | one module and its imports | seconds to minutes |

A successful build ends with `Build completed successfully`. Expect these messages along the way:

- ``declaration uses `sorry` `` once for each statement file (`OMAStatements/…`), on its theorem `main`: that is
  how a question is posed on Left to Solve. No other file may use `sorry`; the [CI workflow](../.github/workflows/build.yml)
  fails if one does.
- Style warnings from Lean's and Mathlib's linters (unused `simp` arguments, `haveI` where `have` would do, and
  the like). They do not affect the proofs.
- From the examples: `info: examples/Examples.lean:…: 4`, then `true`, then `false`.

## Checking the axioms

After `lake build`:

```bash
python3 scripts/check_axioms.py            # all 23 targets
python3 scripts/check_axioms.py mo_43679   # only targets whose module name contains "mo_43679"
```

For each target the script compiles a small Lean file that imports the module, checks that the theorem has
exactly the expected type (for the submitted files and the `main'` theorems: the statement's `main` or the
reduction's step, the same guard Left to Solve's checker uses), and runs `#print axioms` on it. A line such as

```
ok   mo_43679                                         OMA.solution                               [propext, Classical.choice, Quot.sound]
```

means the theorem depends only on Lean's three standard axioms. `sorry` (`sorryAx`), a new `axiom`, or
`native_decide` (`Lean.ofReduceBool`) would appear in the list and fail the check. The last line counts the
targets that passed; the exit status is 0 only if all did.

To look at one theorem by hand, put `#print axioms` in a scratch file (next section):

```lean
import Gadgets.BangJensenYeo.Equivalence

#print axioms Gadgets.dec_iff
```

## Checking a proof with Left to Solve's checker

The files in [proofs/](../proofs/) are the bytes that Left to Solve's official checker accepted. To run that
checker yourself, follow [VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) in
Left to Solve's repository: it compiles a proof file against the statement (or the reduction) with the pinned
Lean and Mathlib, appends the statement guard, and lists the axioms. Upstream file names use `-` and `.`
(`proofs/mo-156324.R1.H1.lean`) where this repository uses `_`.

## Trying things in a scratch file

Lean files outside the libraries can use everything once it is built. From the repository folder, save a file
such as `Scratch.lean` and compile it with `lake env lean`, which runs Lean with this project's search path:

```bash
lake build TM2Core Gadgets          # once: build what the scratch file imports
lake env lean Scratch.lean
```

`#eval`, `#check` and `#print axioms` print their results; errors are reported with line numbers. Delete the
file afterwards (it is not part of any library). [examples.md](examples.md) has scratch files to start from.

## Using the libraries in your own project

Your project must use the same Lean and Mathlib as this repository. A minimal project is a folder with three
files. The first is a copy of [lean-toolchain](../lean-toolchain) (`leanprover/lean4:v4.33.1`). The second is
`lakefile.toml`, which requires Mathlib `v4.33.1` and this repository (`rev` can also be a tag or a commit):

```toml
name = "my_project"
defaultTargets = ["MyProject"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.33.1"

[[require]]
name = "hard_to_decide"
git = "https://github.com/metavert-io/hard-to-decide"
rev = "main"

[[lean_lib]]
name = "MyProject"
```

The third is `MyProject.lean`, which imports modules by name:

```lean
import TM2Core.Glue                       -- polynomial time, Cook-Levin, finite alphabets, the statements' NP
import TM2Core.DirectedHamiltonian        -- 3-SAT to directed Hamiltonian cycle
import Gadgets.MonotoneNAE                -- 3-SAT to monotone not-all-equal 3-SAT
import Gadgets.BangJensenYeo.Equivalence  -- Bang-Jensen and Yeo's digraph as a port table, and `dec_iff`

#check @TM2Fin.finitize
#print axioms Gadgets.dec_iff
```

Then, in that folder:

```bash
lake update                        # fetch both dependencies and pin them in lake-manifest.json
lake exe cache get                 # prebuilt Mathlib (lake update usually runs this for you)
lake build                         # this repository's modules that MyProject imports, then MyProject
```

`lake build` prints the statement of `TM2Fin.finitize` and the axioms of `Gadgets.dec_iff`. You can also copy
the files you use instead: each states its imports, and its header its licence (Apache-2.0 for the eight files
adapted from PaperLib, MIT for the rest; keep [NOTICE](../NOTICE) with them).

## Proving a language NP-complete with the toolkits

The statements mo-314508 and mo-156324 define NP-completeness for bit-string languages `L : List Bool → Prop`
with the conventions that `TM2Glue` restates (mo-43679 has its own, close to them). The proofs here all follow
one recipe:

1. **Membership in NP.** Write the verifier as an ordinary Lean function `vfy : List Bool → Bool` that reads
   `encodePair (x, w) = 1^|x| 0 x w`, using only operations that have polynomial-time machines: unary arithmetic
   and comparisons, bit lookups, bounded `∀`/`∃` loops and counts (`TM2Core.Combinators`, and the one-line
   versions in `Gadgets.Helpers`). Prove `ComputableInPolyTime id encodeBool vfy` by composing those machines,
   prove that `vfy` accepts exactly the YES instances for some witness of polynomial length, and apply
   `TM2Glue.polyTime_of_cpt` to get the statements' `PolyTime` with finite stack alphabets.
2. **Hardness.** Give a polynomial-time many-one reduction from PaperLib's 3-SAT (`threeSATLanguage` under
   `encodeThreeSAT`), possibly composed with `PolyTimeManyOneReducible.trans` after the reductions already here
   (3-SAT to directed Hamiltonian cycle, to monotone not-all-equal 3-SAT, to Bang-Jensen and Yeo's port table),
   and apply `TM2Glue.npHard_of_threeSAT`, which brings in Cook-Levin.
3. **Check.** `#print axioms` on the final theorem.

The three development folders are complete examples of this recipe:
[Solutions/MO314508](../Solutions/MO314508/) is the shortest (nine modules), [Solutions/G43](../Solutions/G43/)
uses a statement with its own conventions (`poly`, `frame`), and [Solutions/P156](../Solutions/P156/) proves the
steps of a reduction written by someone else.

## Time, memory and troubleshooting

- **Time.** On an Apple-silicon Mac with an internal SSD, a first `lake exe cache get` took about a minute and a
  half: it clones Mathlib and the packages it needs, then unpacks Mathlib's prebuilt files, which were already in
  that machine's download cache (`~/.cache/mathlib`; elsewhere their download comes on top). After it, `lake build`
  took three to seven minutes there on many cores (the longer time with other builds running), and
  `scripts/check_axioms.py` two to three minutes more.
- **A slow disk.** Lean memory-maps Mathlib's build files and reads them piece by piece, so keep the repository on
  an SSD. On an external hard disk that other jobs kept busy, a first `lake exe cache get` took 13 to 30 minutes,
  each Lean process had loaded only about 440 MB of Mathlib's files after 13 minutes, and `lake build Examples`,
  two and a half minutes on the SSD, had not finished after 50 minutes.
- **Memory.** A Lean process that imports Mathlib reaches 5.7 GB of resident memory on macOS, mostly
  memory-mapped build files; the submitted files peak at 5.8 to 7.6 GB. `lake build` runs several at once. If
  memory is short, build one target at a time, as the CI workflow does:
  `lake build TM2Core`, then `lake build Gadgets`, `lake build Solutions`, `lake build Examples`, and each proof
  with `lake build +mo_314508` and so on.
- **Mathlib is being compiled from source** (thousands of `Mathlib.…` lines, taking hours): the prebuilt files
  were not found. Run `lake exe cache get` again (downloads can fail now and then) and check that `lean-toolchain`
  and `lake-manifest.json` are unchanged.
- **A scratch file does not find a module**: run `lake env lean` from the repository folder, after building the
  libraries it imports (`lake build TM2Core Gadgets`).

---
Text licensed under the [MIT License](../LICENSE), © 2026 Metavert LLC.
