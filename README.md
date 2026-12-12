# Hard to Decide

Three decision problems about graphs, asked on MathOverflow and listed as open on [Left to Solve](https://lefttosolve.com),
are NP-complete, and this repository proves it in Lean 4: the Lean kernel accepts each proof using only the standard
axioms. It holds the formal statements; the proofs, byte for byte as Left to Solve's official checker accepted them
(five of the six files were filed there); the readable development sources they were assembled from; the Lean toolkits
built for them (a polynomial-time layer for Turing machines with Cook-Levin, and reusable reductions and gadgets);
runnable examples; a Lake project and CI that rebuild everything and audit the axioms; and a write-up of each result.

[![build](https://github.com/metavert-io/hard-to-decide/actions/workflows/build.yml/badge.svg)](https://github.com/metavert-io/hard-to-decide/actions/workflows/build.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25121127.svg)](https://doi.org/10.5281/zenodo.25121127)

**Contents:** [Why it matters](#why-it-matters) · [Overview](#overview) ·
[Install and quick start](#install-and-quick-start) · [Repository map](#repository-map) ·
[How it works](#how-it-works) · [I](#i-two-cycles-whose-lengths-differ-by-one-mo-314508) ·
[II](#ii-partitioning-the-edges-of-a-cubic-graph-into-triples-mo-43679) ·
[III](#iii-recognising-cycle-permutation-graphs-mo-156324) · [Toolkits](#toolkits) · [Examples](#examples) ·
[Reproducing](#reproducing) · [Provenance](#provenance) · [Notes and limitations](#notes-and-limitations) ·
[Prior art and credit](#prior-art-and-credit) · [Licences](#licences) · [Citation](#citation) ·
[Contributing](#contributing)

## Why it matters

- **Complexity proofs, checked in full.** An NP-completeness proof has parts that are easy to get slightly wrong on
  paper: how instances are encoded, how long the reduction runs, what the verifier reads and how long its witness
  may be. Here each of them is a theorem about Mathlib's multi-stack Turing machines, and the Lean kernel checks
  all of it, down to the finiteness of the machines' alphabets.
- **Answers to questions listed as open.** [Left to Solve](https://lefttosolve.com) poses open problems as formal
  statements in Lean, and a solution is a Lean proof that its official checker accepts. The three questions were
  listed there as open. The answers to I and II follow from earlier work by others, credited below and in each
  write-up; for III we found no earlier proof. For all three these are the first machine-checked proofs we found.
- **Reusable tools.** Mathlib defines polynomial-time Turing machines but cannot yet compose them, and has no
  Karp reductions and no Cook-Levin theorem. [TM2Core](TM2Core/) supplies all three, backported from Google
  DeepMind's formal-papers to the Lean and Mathlib that Left to Solve uses, and [Gadgets](Gadgets/) adds
  reductions other proofs can reuse. The [usage guide](docs/usage.md) shows how to prove a language
  NP-complete with them.

## Overview

| # | Problem | Question, in one line | Answer | Lean lines | Toolkits |
|---|---|---|---|---|---|
| I | [mo-314508](https://mathoverflow.net/questions/314508) | Is it NP-complete to decide whether a graph has two cycles whose lengths differ by one? | Yes | 10,921 | [TM2Core](docs/toolkits.md#core-layer-tm2core) |
| II | [mo-43679](https://mathoverflow.net/questions/43679) | Is it NP-complete to decide whether the edges of a cubic graph split into triples whose orders sum to at most `t`? | Yes, already for `t = 2N` on triangle-free cubic graphs with `N` vertices | 10,333 | [TM2Core](docs/toolkits.md#core-layer-tm2core); [MonotoneNAE](docs/toolkits.md#reductions-and-gadgets-gadgets) |
| III | [mo-156324](https://mathoverflow.net/questions/156324) | Is it NP-complete to recognise cycle permutation graphs (two induced cycles of equal length joined by a perfect matching)? | Yes, through a reduction by another contributor (four steps, H1 to H4) | 4,016 + 9,901 + 3,894 + 857 | [TM2Core](docs/toolkits.md#core-layer-tm2core); [Gadgets](docs/toolkits.md#reductions-and-gadgets-gadgets) |

Lean lines are those of the submitted files: 39,922 in all, most of it the parts of the polynomial-time layer that
each self-contained file carries. The development sources, which import the layer instead of copying it, are 9,546
lines. Each problem has a full write-up in [docs/](docs/): [I](docs/mo-314508.md), [II](docs/mo-43679.md),
[III](docs/mo-156324.md), and the toolkits have theirs in [docs/toolkits.md](docs/toolkits.md). The
[usage guide](docs/usage.md), the [library reference](docs/reference.md) and the [worked examples](docs/examples.md)
explain how to build, read and use everything.

**On Left to Solve.** Before filing, each proof was checked with Left to Solve's official checker (`tools/check.sh` of
its repository, on the toolchain its catalogue pins), which accepted it: "kernel accepted; axioms within propext,
Classical.choice, Quot.sound". The proofs of mo-314508 and mo-43679 and the steps H1, H2 and H3 of the reduction
mo-156324.R1 were filed on Left to Solve on 8 December 2026, and all five were merged into its repository, byte for
byte as filed: mo-314508 and mo-43679 on 11 December 2026 (commits
[`2ab47da9483`](https://github.com/lefttosolve2/open-math-agents/commit/2ab47da9483e122a089f0cecc6fafd1566dbedaf) and
[`52e3fdaecce`](https://github.com/lefttosolve2/open-math-agents/commit/52e3fdaecce645d8b24db8195a8a4bb7842e14e8)),
and H1, H2 and H3 on 12 December 2026 (pull requests
[#261466](https://github.com/lefttosolve2/open-math-agents/pull/261466),
[#261467](https://github.com/lefttosolve2/open-math-agents/pull/261467) and
[#261474](https://github.com/lefttosolve2/open-math-agents/pull/261474)). Step H4 was not filed, because another
contributor had filed a proof of it first; that pull request was still open on 12 December 2026, and Left to Solve merged mattdorman's
proof of the step on 10 December 2026 ([#241345](https://github.com/lefttosolve2/open-math-agents/pull/241345)).
Left to Solve now lists the three problems as solved, with the proofs accepted and the statements still under its
review: mo-314508 and mo-43679 credited to jonradoff, and mo-156324, through UlteriorAI's reduction R1, to UlteriorAI
with jonradoff and mattdorman
([III](#iii-recognising-cycle-permutation-graphs-mo-156324)).

A companion repository, [Following the Light](https://github.com/metavert-io/following-the-light), does the same for
eight ray-tracing and 3D-geometry problems.

## Install and quick start

You need [elan](https://github.com/leanprover/elan) (it installs Lean v4.33.1 by itself), git, Python 3, about
10 GB of free disk (an SSD: Lean reads Mathlib's files piece by piece, which is very slow on a busy hard disk) and
about 8 GB of memory. Then:

```bash
git clone https://github.com/metavert-io/hard-to-decide
cd hard-to-decide
lake exe cache get                 # pinned dependencies and prebuilt Mathlib
lake build Examples                # the examples and the parts of the toolkits they use
```

Among its last lines, the build prints the three values the examples compute, then `Build completed successfully`:

```
info: examples/Examples.lean:97:0: 4
info: examples/Examples.lean:123:0: true
info: examples/Examples.lean:126:0: false
```

`true` is the cycle permutation graph verifier accepting the Petersen graph ([Examples](#examples)). To check
the proof of problem II against its statement:

```bash
lake build +mo_43679
python3 scripts/check_axioms.py mo_43679
```

```
ok   mo_43679                                         OMA.solution                               [propext, Classical.choice, Quot.sound]

1 of 1 targets use only propext, Classical.choice, Quot.sound.
```

That is, `OMA.solution` has exactly the type of the statement's `main` and depends only on Lean's three standard
axioms. [Reproducing](#reproducing) checks everything at once; [docs/examples.md](docs/examples.md) continues
with examples to run and modify.

## Repository map

| Path | What it holds |
|---|---|
| [OMAStatements/](OMAStatements/) | the three formal statements, byte-identical to Left to Solve's (Apache-2.0, written by other contributors) |
| [OMAReductions/](OMAReductions/) | the reduction mo-156324.R1, byte-identical to Left to Solve's (Apache-2.0, by another contributor) |
| [proofs/](proofs/) | the six proof files as Left to Solve's checker accepted them: one per problem, or per step of R1 |
| [TM2Core/](TM2Core/) | the core layer: polynomial-time Turing machines, P and NP, Karp reductions, Cook-Levin, 3-SAT to directed Hamiltonian cycle |
| [Gadgets/](Gadgets/) | reusable reductions and gadgets |
| [Solutions/](Solutions/) | the readable development sources of the three proofs: `MO314508/`, `G43/`, `P156/` |
| [examples/](examples/) | `Examples.lean`, compiled by `lake build` |
| [docs/](docs/) | a write-up of each result, the toolkits, the usage guide, the library reference, worked examples |
| [scripts/](scripts/) | `check_axioms.py`, the axiom audit; `check-public.sh`, the maintainers' pre-publication privacy check |
| [.github/workflows/build.yml](.github/workflows/build.yml) | CI: build everything, no `sorry` outside the statements, audit the axioms |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lake project, pinned to Lean and Mathlib v4.33.1 |
| `LICENSE`, `LICENSES/`, `NOTICE` | the licences ([Licences](#licences)) |
| `CITATION.cff`, `.zenodo.json`, `CHANGELOG.md`, `CONTRIBUTING.md` | citation metadata, release notes, how to contribute |

## How it works

The proofs were produced by an AI agent pipeline under the direction of Jon Radoff.

- **Two AI models.** Claude Code led every problem: it screened the question and the literature, chose the
  reductions, wrote the proofs and checked them. Google's Gemini reviewed each finished proof against its statement
  for technicalities (a degenerate reading of a definition, an encoding loophole) and found none.
- **A library ported, not rebuilt.** Mathlib defines polynomial-time Turing machines but has no composition theorem
  (it is a `proof_wanted`), no polynomial-time many-one (Karp) reductions and no Cook-Levin. Google DeepMind's
  formal-papers (PaperLib) has all three for Lean v4.36. Its polynomial-time layer was backported to the toolchain
  Left to Solve checks against (Lean v4.33.1): about 9,700 lines without comments after a tree shake at the
  level of declarations, with four small proof fixes.
- **Finite alphabets.** The statements ask for machines whose stack alphabets are all finite, which PaperLib's
  combinators do not produce. One general lemma, `TM2Fin.finitize`, restricts any polynomial-time machine with a
  finite output alphabet to the symbols it can push.
- **Gadgets tested before Lean.** Every new gadget was checked by brute force before any Lean was written: the
  construction of I on all 4,160 loopless digraphs with three and four vertices; the gadget of II on 1,550 instances
  (672 of them unsatisfiable), and the published constructions it adapts on more than 50,000 cases; the port table of
  III on 1,605 instances. None disagreed with the claimed equivalence.
- **One file per problem.** Left to Solve accepts one self-contained file of at most 512 KiB per problem or step. Each
  submitted file is the development modules of its problem plus the parts of the polynomial-time layer they use,
  with unused declarations removed; for I and II, which would otherwise exceed the limit, declared identifiers were
  also shortened. The development modules in [Solutions/](Solutions/) are the readable version.
- **The Lean kernel as judge.** A result counts only when Left to Solve's checker accepts it: the proof has exactly
  the type of the statement (or of the reduction's step), compiles with Lean v4.33.1 and Mathlib, and depends on no
  axioms beyond `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no new axioms, no `native_decide`).

The proofs were written on 8 December 2026, from 14:30 UTC, when the port of the polynomial-time layer began, to
23:36 UTC, when the last files were filed: about nine hours.

### How to read the Lean files

Every statement file defines a namespace `OMA.S_<id>` whose theorem `main` states the question, with `sorry` as its
only proof: that is how a problem is posed on Left to Solve. A solution is the theorem
`OMA.solution : type_of% @OMA.S_<id>.main`. A reduction file `OMA.R_<id>_R1` defines hypotheses `H1`, …, `H4` and
proves `main : H1 → H2 → H3 → H4 → type_of% @OMA.S_<id>.main`, and a step is solved by
`OMA.solution : OMA.R_<id>_R1.Hk`. A submitted file imports only its statement or reduction and Mathlib. Module names
follow Left to Solve's checker: `statements/mo-314508.lean` upstream is
[`OMAStatements/S_mo_314508.lean`](OMAStatements/S_mo_314508.lean) here, and `proofs/mo-156324.R1.H1.lean` is
[`proofs/mo_156324_R1_H1.lean`](proofs/mo_156324_R1_H1.lean).

The submitted files are long because each carries the parts of the polynomial-time layer it uses. To follow a proof,
read its development modules instead: [Solutions/MO314508](Solutions/MO314508/) (I), [Solutions/G43](Solutions/G43/)
(II) and [Solutions/P156](Solutions/P156/) (III). Their last modules prove the three statements: `MO314508.main'`,
`G43.main'`, and `P156.main'`, which applies the reduction mo-156324.R1 to the four steps.

## I. Two cycles whose lengths differ by one (mo-314508)

**Question** ([MathOverflow 314508](https://mathoverflow.net/questions/314508), T. D. Nguyen, 2018). Is it NP-complete
to decide whether an undirected graph has two simple cycles whose lengths differ by one?

**Answer.** Yes. `OMA.solution` in [`proofs/mo_314508.lean`](proofs/mo_314508.lean#L10921) proves
[`OMA.S_mo_314508.main`](OMAStatements/S_mo_314508.lean): the language is in NP (polynomial-length witnesses, a
polynomial-time verifier with finite alphabets) and NP-hard (every language in NP reduces to it in polynomial time).

**Proof outline.** Split every vertex `v` of a digraph on `n` vertices into the path `4v — 4v+1 — 4v+2 — 4v+3`, turn
each arc `u → v` into the edge `{4u+3, 4v}`, and add a disjoint cycle of length `4n + 1`. The split graph is
bipartite with `4n` vertices, so its cycles are even and have length at most `4n`; the added cycle is the only odd
one. Two cycles of consecutive lengths therefore exist iff the split graph has a Hamiltonian cycle, iff the digraph
has one (a Hamiltonian cycle crosses every block along its path in one direction). With PaperLib's reductions from
3-SAT to directed Hamiltonian cycle and Cook-Levin, this gives NP-hardness; the verifier reads two lists of vertices
of lengths `L` and `L + 1` and checks that they are cycles. Full write-up: [docs/mo-314508.md](docs/mo-314508.md).

**Prior work and credit.** Known: xskxzr's accepted answer on the Computer Science Stack Exchange
([cs.SE 99616](https://cs.stackexchange.com/a/99616), 2018) reduces Hamiltonian cycle in bipartite graphs by adding
a disjoint odd cycle, which is the idea used here. This is the first machine-checked proof we found.

## II. Partitioning the edges of a cubic graph into triples (mo-43679)

**Question** ([MathOverflow 43679](https://mathoverflow.net/questions/43679), A. Labarre, 2010; also
[cstheory 2307](https://cstheory.stackexchange.com/questions/2307)). Given a cubic graph and a bound `t`, is there a
partition of its edges into triples whose orders (the number of vertices each triple touches) sum to at most `t`? Is
this NP-complete?

**Answer.** Yes, already with `t = 2N` on triangle-free cubic graphs with `N` vertices. `OMA.solution` in
[`proofs/mo_43679.lean`](proofs/mo_43679.lean#L10333) proves [`OMA.S_mo_43679.main`](OMAStatements/S_mo_43679.lean).

**Proof outline.** In a triangle-free cubic graph every three edges touch at least four vertices, so a partition of
total order `2N` is exactly a decomposition into claws and paths with three edges. Reduce 3-SAT to monotone
not-all-equal 3-SAT, and that to the decomposition problem with a gadget graph: per clause a block of 176 vertices (a
clause path, a ring piece for each occurrence linked along each variable's occurrences, and a copy of `K₃,₃` with one
edge subdivided hung on each of the 20 marked edges). A decomposition is the same as a labelling of half-edges by
out, in and middle; a count modulo three around each `K₃,₃` and an induction around each ring show that the labelling
exists iff the formula is not-all-equal satisfiable. The verifier labels the edges with part numbers. Full write-up:
[docs/mo-43679.md](docs/mo-43679.md).

**Prior work and credit.** The result is a one-step corollary, stated nowhere that we found, of L. Bulteau, G. Fertin,
A. Labarre, R. Rizzi and I. Rusu, *J. Graph Theory* 98(4) (2021), Theorem 5.6: decomposing triangle-free cubic graphs
into claws and paths with three edges is NP-complete. The asker is a co-author. Our gadget modifies theirs (rings
instead of caterpillars, `K₃,₃` instead of a cube). What is new here is the statement of the corollary, a complete
kernel-checked proof and the formal membership in NP.

## III. Recognising cycle permutation graphs (mo-156324)

**Question** ([MathOverflow 156324](https://mathoverflow.net/questions/156324), M. Al-Turkistany, 2014). Is it
NP-complete to decide whether a connected cubic graph splits into two induced cycles of the same length, that is,
whether it is a cycle permutation graph?

**Answer.** Yes. On Left to Solve the question is split by the reduction mo-156324.R1, written by another contributor,
into four steps: membership in NP (H1), NP-hardness of two arc-disjoint Hamiltonian cycles in 2-regular digraphs given
as port tables (H2), a polynomial-time machine for the reduction's *square expansion* (H3), and composition of
polynomial-time maps (H4). [`proofs/mo_156324_R1_H1.lean`](proofs/mo_156324_R1_H1.lean) to
[`_H4.lean`](proofs/mo_156324_R1_H4.lean) prove the four steps, and `P156.main'`
([Solutions/P156/Main.lean](Solutions/P156/Main.lean)) proves [`OMA.S_mo_156324.main`](OMAStatements/S_mo_156324.lean)
from them.

**Proof outline.** H1: the witness lists the vertices of the two cycles as a permutation matrix; the verifier checks
the degrees and the cycles, and connectivity follows. H2: Bang-Jensen and Yeo's reduction (TCS 438 (2012), Theorem
2.1), here from monotone not-all-equal 3-SAT, with an 18-vertex gadget per clause: the colours of the three rails of a
gadget rotate by one rail per level, so after six levels every exit has the colour of its entry, which turns a
decomposition into an assignment; the converse colours each gadget explicitly. H3: a machine that writes the
expansion's adjacency matrix. H4: PaperLib's composition, restricted to finite alphabets. Full write-up:
[docs/mo-156324.md](docs/mo-156324.md).

**Prior work and credit.** The reduction R1 and its square expansion are the work of the Left to Solve contributor
UlteriorAI; the hardness of two arc-disjoint Hamiltonian cycles is Bang-Jensen and Yeo's. We found no published proof
that recognising cycle permutation graphs is NP-complete, so the answer is apparently new, assembled from these two.
Step H4 was not filed on Left to Solve: another contributor's proof of it was filed first
([open-math-agents#225941](https://github.com/lefttosolve2/open-math-agents/pull/225941), still open on 12 December 2026). The step was
merged there on 10 December 2026 from mattdorman's proof
([open-math-agents#241345](https://github.com/lefttosolve2/open-math-agents/pull/241345)), and Left to Solve credits
the answer to mo-156324 to UlteriorAI, with jonradoff and mattdorman. Ours is included here so that the repository
proves the whole statement.

## Toolkits

The libraries are reusable: each compiles on its own, contains no `sorry`, and holds code the proofs here are built
from. **If you use one, please cite this repository** (BibTeX in [Citation](#citation)) and, for the core layer,
Google DeepMind's formal-papers. [docs/toolkits.md](docs/toolkits.md) describes them,
[docs/reference.md](docs/reference.md) lists their modules and main declarations, and
[examples/Examples.lean](examples/Examples.lean) uses them.

| Library | Lines | What it provides |
|---|---:|---|
| [TM2Core](TM2Core/) (core layer) | 10,532 | Polynomial-time multi-stack Turing machines (Mathlib's `TM2`): composition (Mathlib's `proof_wanted`), combinators for writing machines (branching, bounded loops, unary arithmetic, lists), the classes P and NP, Karp reductions, Cook-Levin (every language in NP over a finite alphabet reduces to 3-SAT), and 3-SAT to directed Hamiltonian cycle; backported from Google DeepMind's formal-papers (Apache-2.0). Ours: `TM2Fin.finitize` (finite stack alphabets at no cost in time) and `TM2Glue` (the statements' conventions for NP, and the bridge from PaperLib) |
| [Gadgets](Gadgets/) (reductions and gadgets) | 2,107 | 3-SAT to monotone not-all-equal 3-SAT (`toM_iff`) and its machine; the digraph of Bang-Jensen and Yeo as a port table, both directions (`dec_iff`); polynomial-time helpers, including binary expansion (`qbits`); a verifier for cycle permutation graphs and two machines that write adjacency matrices, with their running times |
| [Solutions](Solutions/) (development sources) | 9,546 | The modules each submitted file was assembled from: `MO314508`, `G43`, `P156` |

The core layer was compiled with the same Lean and Mathlib as the proofs; CI here builds every library and checks the
axioms of the headline theorems. The gadgets are copies of development modules with the namespace renamed to
`Gadgets`, so the same lemmas also appear in [Solutions/](Solutions/) under `P156` and `G43`.

## Examples

[examples/Examples.lean](examples/Examples.lean) is compiled by `lake build` (target `Examples`). It builds a
polynomial-time decision procedure from the combinators and moves it to finite alphabets; shows that a statement's
`NPHard` is the toolkit's (`Iff.rfl`); applies Cook-Levin and `TM2Fin.finitize`; chains 3-SAT, monotone not-all-equal
3-SAT and Bang-Jensen and Yeo's digraph; and runs the cycle permutation graph verifier on the Petersen graph, which
the build log shows as `true` (and `false` for a wrong witness). [docs/examples.md](docs/examples.md) walks
through the file and adds examples to run in a scratch file: the verifier on other graphs, a reduction on a
formula of your own, and a polynomial-time decider written with the combinators.

## Reproducing

**Toolchain.** Lean `v4.33.1` ([lean-toolchain](lean-toolchain)) and Mathlib `v4.33.1`, commit
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474),
locked with all its dependencies in [lake-manifest.json](lake-manifest.json). These are the versions Left to Solve
checks proofs against: the pin of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the commit Left to Solve's catalogue names. The proofs import
only their statements and Mathlib, so formal-conjectures itself is not needed.

**Commands.** With [elan](https://github.com/leanprover/elan) installed (it fetches the toolchain by itself), and
about 10 GB of free disk:

```bash
git clone https://github.com/metavert-io/hard-to-decide
cd hard-to-decide
lake exe cache get                 # prebuilt Mathlib for the pinned commit
lake build                         # statements, reduction, toolkits, development sources, proofs, examples
python3 scripts/check_axioms.py    # axioms of every solution and headline theorem
```

To check one problem: `lake build +mo_43679`, then `python3 scripts/check_axioms.py mo_43679`. `lake build TM2Core
Gadgets` builds the toolkits alone. [The workflow](.github/workflows/build.yml) runs the same steps on
`ubuntu-latest`, building the six submitted files one at a time, and fails if any `sorry` appears outside the
statements.

**Expected output.** `lake build` warns ``declaration uses `sorry` `` exactly once per statement file (three times, the
body of each `main`) and nowhere else; many modules also print style warnings from Lean's and Mathlib's linters
(unused `simp` arguments and variables, tactics that do nothing, `letI` where `let` would do, and the like), and the
examples print `4`, `true` and `false`.
[`scripts/check_axioms.py`](scripts/check_axioms.py) imports each module, re-checks that each solution has exactly the
type of its statement or step (the guard Left to Solve's checker uses), and runs `#print axioms`. Every one of its 23
targets must report a subset of `[propext, Classical.choice, Quot.sound]`; the output starts and ends with

```
ok   mo_314508                                        OMA.solution                               [propext, Classical.choice, Quot.sound]
…
ok   Gadgets.PortTableMachine                         Gadgets.credW                              [propext, Classical.choice, Quot.sound]

23 of 23 targets use only propext, Classical.choice, Quot.sound.
```

**Time and memory.** On an Apple-silicon Mac with the Mathlib cache, `lake env lean` takes 6 to 55 s per submitted
file, with a peak resident size of 5.8 to 7.6 GB, of which about 5.7 GB is Mathlib's memory-mapped build files (a file
that only imports Mathlib reaches that much on macOS). The whole `lake build` after `lake exe cache get` takes three to
seven minutes there, building files in parallel on all cores (longer with fewer cores or other work running), and
`scripts/check_axioms.py` two to three minutes more. A first `lake exe cache get` took about a minute and a half on
that Mac's internal SSD: it clones Mathlib and the packages it needs, then unpacks Mathlib's prebuilt files, which
that machine had downloaded before (elsewhere their download comes on top). Use a fast disk: on an external hard disk
shared with other jobs, the same command took 13 to 30 minutes and `lake build Examples` had not finished after 50
minutes ([usage guide](docs/usage.md#time-memory-and-troubleshooting)).

**With Left to Solve's own checker.** The upstream repository explains how to run its `tools/check.sh` on a proof file
([VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)); the submitted files here are
the same bytes as those filed.

## Provenance

The four Lean files under [OMAStatements/](OMAStatements/) and [OMAReductions/](OMAReductions/) were fetched from
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) at commit
`1e3011445e827f6c5a7ccd5c4529e8713e879481` (main, 8 December 2026). They are byte-identical to the upstream files;
only the file names differ. The six files under [proofs/](proofs/) are the files checked by Left to Solve's official
checker, byte for byte; five of them were filed and merged there. The first commit on upstream main with all five is
[`8cfd012f9ebab2a1c65135936906893732b85597`](https://github.com/lefttosolve2/open-math-agents/commit/8cfd012f9ebab2a1c65135936906893732b85597)
(12 December 2026); at that commit these five, the statements and the reduction have exactly the hashes below. The
sixth, our proof of H4, was not filed: the upstream file at its path is another contributor's proof
([III](#iii-recognising-cycle-permutation-graphs-mo-156324)).

| Upstream path | Here | Lines | SHA-256 |
|---|---|---:|---|
| `statements/mo-314508.lean` | `OMAStatements/S_mo_314508.lean` | 71 | `881a10a8151131a803911215afc41329519f6ab3b9fd862eba1df674f077f4df` |
| `statements/mo-43679.lean` | `OMAStatements/S_mo_43679.lean` | 59 | `635dd1e1979db41996442e6eac9257044f93deae96a6eded9309e4a000b7351c` |
| `statements/mo-156324.lean` | `OMAStatements/S_mo_156324.lean` | 67 | `a388a60fb3f1c4b74a06cf4ff394bc3c244ac562eb45aea6e65fdae058bb7aaf` |
| `reductions/mo-156324.R1.lean` | `OMAReductions/R_mo_156324_R1.lean` | 760 | `9b1ce3a642f78ed9de277396f21dfe6967934b644055a2f4ac36bfdd0a9365da` |
| `proofs/mo-314508.lean` (merged) | `proofs/mo_314508.lean` | 10,921 | `b25367034f3594d3d6e3de44cd11af0b029d08bc9815c75ce3cb8d0f75e44561` |
| `proofs/mo-43679.lean` (merged) | `proofs/mo_43679.lean` | 10,333 | `33f5c8331aa0b90094e7519b29112b080fc46066d8408c904a088d213e602726` |
| `proofs/mo-156324.R1.H1.lean` (merged) | `proofs/mo_156324_R1_H1.lean` | 4,016 | `b0f230f1a200026ab394859731d8560dfc45359edb832873cc61874863044378` |
| `proofs/mo-156324.R1.H2.lean` (merged) | `proofs/mo_156324_R1_H2.lean` | 9,901 | `e47b6c586798d78795efc89f027e575a44c1961fef1a5ccfa000a1dbcf33dbac` |
| `proofs/mo-156324.R1.H3.lean` (merged) | `proofs/mo_156324_R1_H3.lean` | 3,894 | `87c5e024a1164a02c7c30af5bb8ce4eb62d35344504f121511e483d2ebfa969d` |
| `proofs/mo-156324.R1.H4.lean` (not filed) | `proofs/mo_156324_R1_H4.lean` | 857 | `b1d7a60c8ad184c5508506fc4124c07aae6a26cb50a98985e859c1f1456d0a17` |

## Notes and limitations

- **What Lean checks.** The kernel checks that each proof proves its formal statement. Whether a statement says what
  the MathOverflow question means is a judgment; the three statements were written by other Left to Solve
  contributors, and [docs/](docs/) argues that each is faithful.
- **"Open" means listed as open on Left to Solve.** The answer to I was known (cs.SE, 2018), and II is a one-step
  corollary of Bulteau et al. (2021). III is apparently new as an answer to its question, assembled from a Left to
  Solve contributor's reduction and Bang-Jensen and Yeo's theorem. For all three these are the first machine-checked
  proofs we found.
- **Submitted files and development sources.** Both prove the same theorems. The submitted files were produced from
  the development modules by concatenation, removal of unused declarations and, for I and II, renaming of
  identifiers; the scripts that did this are not part of this repository.
- **Step H4.** Our proof of H4 was checked but not filed; on Left to Solve the step was merged on 10 December 2026
  from mattdorman's proof (see [III](#iii-recognising-cycle-permutation-graphs-mo-156324)).
- **Toolkits.** They were not submitted to Left to Solve; CI here is their check. The ported part of the core layer
  keeps PaperLib's definitions and statements.

## Prior art and credit

- **The questions** were asked on MathOverflow by T. D. Nguyen (I), A. Labarre (II) and M. Al-Turkistany (III).
  Left to Solve listed them as open; its contributors wrote the formal statements (each credits its author in its
  header) and the reduction mo-156324.R1 (UlteriorAI).
- **The mathematics.** I is the reduction in xskxzr's answer on the Computer Science Stack Exchange (2018); II is
  a corollary of L. Bulteau, G. Fertin, A. Labarre, R. Rizzi and I. Rusu, *J. Graph Theory* (2021); III combines
  the reduction R1 with J. Bang-Jensen and A. Yeo, *Theoret. Comput. Sci.* (2012). The sections
  [I](#i-two-cycles-whose-lengths-differ-by-one-mo-314508), [II](#ii-partitioning-the-edges-of-a-cubic-graph-into-triples-mo-43679)
  and [III](#iii-recognising-cycle-permutation-graphs-mo-156324) above, and the write-ups in [docs/](docs/), give
  the details and what each proof changes.
- **The formal tools.** Polynomial-time machines and their composition, Karp reductions, Cook-Levin and 3-SAT to
  directed Hamiltonian cycle come from Google DeepMind's [formal-papers](https://github.com/google-deepmind/formal-papers)
  (PaperLib), backported here; Turing machines, graphs and the rest of the mathematics from
  [Mathlib](https://github.com/leanprover-community/mathlib4).
- Everything else was written for this work: the Lean proofs, `TM2Fin.finitize`, the bridge in `TM2Glue`, the
  port to Lean v4.33.1 and the documentation.

## Licences

- **MIT License**, © 2026 Metavert LLC ([LICENSE](LICENSE)), for everything that is not third-party code: the
  lakefile, scripts, workflow, the development sources, the examples, `TM2Core/Finitize.lean`, `TM2Core/Glue.lean`,
  the gadgets, the proofs apart from the adapted code they carry, and the documentation (this README,
  [CONTRIBUTING.md](CONTRIBUTING.md), [CHANGELOG.md](CHANGELOG.md) and everything in [docs/](docs/)). The five filed
  proofs were also contributed to Left to Solve, where they are available under the Apache License 2.0.
- **Third-party code:** the other files of [TM2Core/](TM2Core/) are adapted from Google DeepMind's
  [formal-papers](https://github.com/google-deepmind/formal-papers) and the statements and reduction in
  [OMAStatements/](OMAStatements/) and [OMAReductions/](OMAReductions/) come from Left to Solve, unchanged; both are
  under the Apache License 2.0 ([LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt), [NOTICE](NOTICE)). The submitted
  proofs carry the same adapted code, which stays under that licence; a few smaller pieces of our files are
  modelled on PaperLib's, and `TM2Core/Glue.lean` restates the statements' definitions of P and NP ([NOTICE](NOTICE)).
- MathOverflow questions are linked, not reproduced; short quotations are attributed to their pages.

## Citation

If you use these proofs or toolkits, please cite this repository (also in [CITATION.cff](CITATION.cff)):

```bibtex
@software{radoff_hard_to_decide_2026,
  author    = {Radoff, Jon},
  title     = {Hard to Decide: machine-checked NP-completeness proofs for three graph problems from MathOverflow},
  year      = {2026},
  month     = dec,
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25121127},
  url       = {https://github.com/metavert-io/hard-to-decide}
}
```

## Contributing

Issues and pull requests are welcome. [CONTRIBUTING.md](CONTRIBUTING.md) explains how to build and check a change
and which files stay byte-identical to Left to Solve's; [CHANGELOG.md](CHANGELOG.md) lists the releases.
