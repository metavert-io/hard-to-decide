# Changelog

All notable changes to this repository are listed here. Versions follow the releases on GitHub and Zenodo.

## 1.0.0 (2026-12-12)

First public release.

- **Three NP-completeness proofs**, accepted by the Lean kernel with only `propext`, `Classical.choice` and
  `Quot.sound`:
  - I, mo-314508: deciding whether a graph has two cycles whose lengths differ by one is NP-complete;
  - II, mo-43679: partitioning the edges of a cubic graph into triples of total order at most `t` is
    NP-complete, already for `t = 2N` on triangle-free cubic graphs;
  - III, mo-156324: recognising cycle permutation graphs is NP-complete, through the reduction mo-156324.R1 and
    proofs of its four steps H1 to H4.
- **The proof files** in `proofs/`, byte-identical to the files Left to Solve's official checker accepted (five of
  the six were filed there), with the statements and the reduction in `OMAStatements/` and `OMAReductions/`.
- **Development sources** in `Solutions/` (`MO314508`, `G43`, `P156`), the readable modules the proof files were
  assembled from.
- **TM2Core**, a polynomial-time layer for Mathlib's multi-stack Turing machines on Lean v4.33.1 and Mathlib
  v4.33.1: composition, combinators, P and NP, Karp reductions, Cook-Levin, and 3-SAT to directed Hamiltonian
  cycle, backported from Google DeepMind's formal-papers; `TM2Fin.finitize` (finite stack alphabets) and
  `TM2Glue` (the statements' conventions).
- **Gadgets**: 3-SAT to monotone not-all-equal 3-SAT, Bang-Jensen and Yeo's digraph as a port table, a verifier
  for cycle permutation graphs, and machines that write adjacency and permutation matrices.
- **Examples** (`examples/Examples.lean`), **CI** that rebuilds everything and audits the axioms
  (`scripts/check_axioms.py`, 23 targets), and **documentation**: a write-up of each result, the toolkits, a
  usage guide, a library reference and worked examples in `docs/`.

---
Text licensed under the [MIT License](LICENSE), © 2026 Metavert LLC.
