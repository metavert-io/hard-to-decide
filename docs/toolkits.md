# Toolkits

Lean 4 libraries for polynomial-time computation and NP-completeness proofs on Mathlib's multi-stack Turing machines
(`Turing.FinTM2`), on Lean v4.33.1 and Mathlib v4.33.1. They come in two layers:

- **[TM2Core](#core-layer-tm2core)**, the core layer: polynomial-time machines, their composition, combinators for
  writing machines, the classes P and NP, Karp reductions, Cook-Levin, and 3-SAT to directed Hamiltonian cycle. This
  is a backport of the polynomial-time layer of Google DeepMind's formal-papers (PaperLib) to the toolchain above,
  plus two pieces of ours: finite stack alphabets (`TM2Fin.finitize`) and a bridge to the statement conventions of
  Left to Solve (`TM2Glue`).
- **[Gadgets](#reductions-and-gadgets-gadgets)**, reductions and gadgets built on it: monotone not-all-equal 3-SAT,
  the digraph of Bang-Jensen and Yeo as a port table, polynomial-time helpers, a verifier, and two machines that write
  adjacency matrices.

Every library compiles with this repository's CI, contains no `sorry`, and `#print axioms` of its headline theorems
shows only `propext`, `Classical.choice` and `Quot.sound` ([scripts/check_axioms.py](../scripts/check_axioms.py)).
[examples/Examples.lean](../examples/Examples.lean) uses each of them.

**If you use these libraries, please cite this repository** (Jon Radoff, *Hard to Decide*, 2026, doi:[10.5281/zenodo.25121127](https://doi.org/10.5281/zenodo.25121127); BibTeX in the
[README](../README.md#citation), data in [CITATION.cff](../CITATION.cff)), and, for TM2Core, Google DeepMind's
formal-papers.

## Using them

Depend on this repository with Lake, next to Mathlib `v4.33.1`, at a branch, tag or commit:

```toml
[[require]]
name = "hard_to_decide"
git = "https://github.com/metavert-io/hard-to-decide"
rev = "main"
```

and import modules by name:

```lean
import TM2Core.Glue                       -- polynomial time, Cook-Levin, finite alphabets, the statements' NP
import TM2Core.DirectedHamiltonian        -- 3-SAT to directed Hamiltonian cycle
import Gadgets.MonotoneNAE                -- 3-SAT to monotone not-all-equal 3-SAT
import Gadgets.BangJensenYeo.Equivalence  -- the port-table digraph and `dec_iff`
```

Your project then has to use the same Lean and Mathlib versions; the
[usage guide](usage.md#using-the-libraries-in-your-own-project) gives a complete minimal project and the commands
that build it. Or copy files: each file states its imports, and its header its licence. The
[library reference](reference.md) lists every module's main declarations, and [examples.md](examples.md) has
scratch files to start from.

## Core layer: TM2Core

### The model

Mathlib's `Turing.TM2ComputableInPolyTime ea eb f` is a `FinTM2` (finitely many stacks, labels and states) with input
and output encodings `ea`, `eb`, a polynomial `time`, and a proof that on input `ea a` the machine halts with
`eb (f a)` on its output stack within `time |ea a|` steps. `FinTM2` asks only the input stack's alphabet to be finite.
PaperLib's `Computability.ComputableInPolyTime ea eb f` is `Nonempty (TM2ComputableInPolyTime ea eb f)`. Unary
numbers are encoded by `unaryUnit` (`n` as `n` symbols), Booleans by `encodeBool`, pairs by `encodeProdList`.

### Modules

| Module | Lines | From PaperLib | Main declarations |
|---|---:|---|---|
| [TM2Core.PolyTime](../TM2Core/PolyTime.lean) | 1,452 | `PolynomialTime/{Defs, Basic, Composition}` | `ComputableInTime`, `ComputableInPolyTime`, `encodeProdList`; `Turing.TM2ComputableInPolyTime.comp` (sequential composition, a `proof_wanted` in Mathlib) and `ComputableInPolyTime.comp`; `prodMk`; `computableInPolyTime_id`, `_const`, `_fst`, `_snd`; output-length bounds |
| [TM2Core.Combinators](../TM2Core/Combinators.lean) | 2,189 | `KarpReduction/Basic`, `PolynomialTime/{ArrayMachine, Combinators}` | `InP`, `InNP`, `IsNPHard`, `IsNPComplete`, `PolyTimeManyOneReducible` (`.refl`, `.trans`); `ComputableInPolyTime.of_eq`, `.reencode`, `.ite`, `.and`, `.or`, `.not`, `.beq_bool`, `.forall_lt`, `.exists_lt`, `.count_lt`, `.iterate_unary`, `.build_bool_list`, `.build_flatMap_bool`; unary `add`, `sub`, `mul`, `div`, `mod`, `le`, `lt`, `eq`, `isqrt`; list `length`, `getD`, `append`, `cons`, `replicate`, `drop`, `reverse` |
| [TM2Core.Digraph](../TM2Core/Digraph.lean) | 470 | `Digraph/*` (parts), `DirectedHamiltonian` | `Digraph.FinDigraph`, `Digraph.encodeFinDigraph` (and its `getD`, injectivity), `Digraph.IsHamiltonian`, `directedHamiltonianMinThreeLanguage` |
| [TM2Core.ThreeSAT](../TM2Core/ThreeSAT.lean) | 1,033 | `NotAllEqualSAT/{Defs, PolyTime}` (parts), `ThreeSAT` | `ThreeSATInstance`, `encodeThreeSAT`, `threeSATLanguage`, `ComputableInPolyTime.of_encode_eq`, reading clauses and literals in polynomial time |
| [TM2Core.CookLevin.Tableau](../TM2Core/CookLevin/Tableau.lean) | 1,492 | `CookLevin/{MicroMachine, Tableau}` | the micro-machine compilation of a `FinTM2` and the tableau variables |
| [TM2Core.CookLevin.Correctness](../TM2Core/CookLevin/Correctness.lean) | 822 | `CookLevin/{Tableau, Equisatisfiability}` | the tableau is satisfiable iff the verifier accepts some witness |
| [TM2Core.CookLevin.Reduction](../TM2Core/CookLevin/Reduction.lean) | 1,150 | `CookLevin/{PolyTime, Reduction}` | **`polyTimeManyOneReducible_of_inNP_threeSAT`**: every `InNP ea L` (finite input alphabet) reduces to 3-SAT |
| [TM2Core.DirectedHamiltonian](../TM2Core/DirectedHamiltonian.lean) | 1,555 | `DirectedHamiltonian/Construction`, `DirectedHamiltonianReduction` | **`polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree`** |
| [TM2Core.Finitize](../TM2Core/Finitize.lean) | 257 | ours | **`TM2Fin.finitize`**: a polynomial-time machine with a finite output alphabet becomes one with every stack alphabet finite, with the same running time |
| [TM2Core.Glue](../TM2Core/Glue.lean) | 112 | ours | `TM2Glue.PolyTime`, `encodePair`, `InNP`, `NPHard`; `polyTime_of_cpt`, `cpt_of_polyTime`, `cpt_encodePair`, `inNP_paper_of_inNP`, **`npHard_of_threeSAT`** |

### Finite stack alphabets

Machines built with the combinators push intermediate symbols from alphabets that need not be finite, while the
complexity statements of Left to Solve ask for `∃ M : TM2ComputableInPolyTime ea eb f, ∀ s, Finite (M.tm.Γ s)`.
`TM2Fin.finitize` closes the gap: every statement of a `FinTM2` program pushes finitely many symbols (`pushSig`), so
restricting each stack to the symbols the program can push there, plus the input and output alphabets, gives a
machine (`restrictTM`) that runs in lock step with the original (`iterate_tr`, `projCfg_injective`) and has finite
alphabets.

```lean
theorem TM2Fin.finitize {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k)
```

### The statements' conventions

`TM2Glue` states the conventions of the Left to Solve statements answered here with finite alphabets (`PolyTime`:
polynomial time with finite stack alphabets; `encodePair (x, w) = 1^|x| 0 x w`; `InNP`; `NPHard`). Because they are
the same terms as the statements' own definitions, `OMA.S_mo_314508.NPHard L ↔ TM2Glue.NPHard L` holds by `Iff.rfl`,
and the bridge theorems apply to the statements directly:

```lean
theorem TM2Glue.npHard_of_threeSAT {L : List Bool → Prop}
    (h : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage {x | L x}) :
    TM2Glue.NPHard L
```

To prove a language NP-hard in this sense, give a polynomial-time many-one reduction from PaperLib's 3-SAT (or compose
one with `PolyTimeManyOneReducible.trans`, for example after
`polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree`); to prove membership, write the verifier with the
combinators and apply `polyTime_of_cpt`.

### The port

The modules are PaperLib's (formal-papers, commit `e40841e338ca701766205118b02a9f4339ceef94`, Lean v4.36.0,
Apache-2.0), flattened and tree-shaken at the level of declarations to what Cook-Levin, 3-SAT to directed Hamiltonian
cycle and the combinator API need. Each file's header names its source modules and the changes. The module-level
closure of the same chain in PaperLib is 57 modules and about 43,000 lines (it pulls in unrelated topology and
combinatorics); the declaration-level shake keeps about 9,700 lines without comments (with headers and docstrings,
the eight files have 10,163 lines). On the way to Lean v4.33.1 and Mathlib v4.33.1 the module
system was removed (`module`, `public`, `@[expose]`, `import all`), private declarations became public (141 clashing
names renamed with a `_PL<n>` suffix, 65 of which remain after the shake), attributes other than `simp` were dropped,
comments were removed (PaperLib's docstrings of the main declarations and of structure fields were kept, and each
file has a module docstring written here), and four proofs needed changes:

1. `simp [...]` calls in the iteration machine of `ArrayMachine` needed `List.replicate_succ`;
2. `ite_eq_left` and `ite_eq_right` became `if_pos` and `if_neg`;
3. `dite_eq_left` and `dite_eq_right` became `dif_pos` and `dif_neg`;
4. two `dsimp only [Bool.cond_true]`, `dsimp only [Bool.cond_false]` in `MicroMachine` made no progress on this
   version and are wrapped in `try`.

Not ported, because nothing here needs them: `LinearTimeTM2`, PaperLib's `HamiltonianCycle` (its 3-split reduction
imports a module whose `@[megatheorem]` declarations rest on axioms), the partition problems, and
`NotAllEqualSAT/Hardness`. PaperLib's own README asks users to treat its contents as experimental research artefacts
and to check definitions and statements; here every theorem used is kernel-checked and depends on the three standard
axioms only.

## Reductions and gadgets: Gadgets

Pieces of the three NP-completeness proofs that do not depend on the statements, under the namespace `Gadgets`. They
are copies of modules of the development sources in [Solutions/P156](../Solutions/P156/) and
[Solutions/G43](../Solutions/G43/) with the namespace renamed (and docstrings added), so the proofs there carry the
same lemmas under `P156` and `G43`.

| Module | Lines | Main declarations |
|---|---:|---|
| [Gadgets.Helpers](../Gadgets/Helpers.lean) | 205 | one-line combinators `qfst`, `qsnd`, `qconst`, `qadd`, `qmul`, `qsub`, `qdiv`, `qmod`, `qle`, `qlt`, `qeq`, `qgetD`, `qlen`, `qapp`, `qrep`; `qshr` (halving `g x` times); **`qbits`** (binary expansion); `leq`, `leq_iff`, `qleq` (list equality); `E1` (a value with a unary counter) |
| [Gadgets.MonotoneNAE](../Gadgets/MonotoneNAE.lean) | 349 | `Inst`, `Inst.Feasible` (monotone not-all-equal 3-SAT, repeated variables allowed); `var`, `succ`, `pred`, `pred_succ`, `succ_pred` (the cyclic order of each variable's occurrences); `S3`, `S3.Sat`, **`toM`**, **`toM_iff : (toM F).Feasible ↔ F.Sat`** |
| [Gadgets.MonotoneNAEMachine](../Gadgets/MonotoneNAEMachine.lean) | 340 | `toS3` (PaperLib's 3-SAT instances), `varN`, `nO`, `sucR` (the monotone instance as explicit functions), `cvarN`, `cnO`, **`csucR`** (computed in polynomial time) |
| [Gadgets.BangJensenYeo.PortTable](../Gadgets/BangJensenYeo/PortTable.lean) | 223 | the digraph of Bang-Jensen and Yeo (TCS 438 (2012), Theorem 2.1) as a port table: `Vx`, `wout`, `win`, `wireV` |
| [Gadgets.BangJensenYeo.Rotation](../Gadgets/BangJensenYeo/Rotation.lean) | 129 | `DecV` (two connected colour classes, one in- and one out-arc of each colour per vertex), `rot`, `exit_col`, `chain_col` |
| [Gadgets.BangJensenYeo.Converse](../Gadgets/BangJensenYeo/Converse.lean) | 95 | `not_all_eq`, `dec_feasible` |
| [Gadgets.BangJensenYeo.GadgetPaths](../Gadgets/BangJensenYeo/GadgetPaths.lean) | 62 | `gF1`, `gF2` (colour paths inside one gadget, by `decide`), `walk_reach` |
| [Gadgets.BangJensenYeo.Forward](../Gadgets/BangJensenYeo/Forward.lean) | 158 | `fpaint`, `chain_reach` |
| [Gadgets.BangJensenYeo.Equivalence](../Gadgets/BangJensenYeo/Equivalence.lean) | 99 | `feasible_dec`, **`dec_iff : DecV (wireV Φ) ↔ Φ.Feasible`** |
| [Gadgets.CyclePermutationVerifier](../Gadgets/CyclePermutationVerifier.lean) | 185 | `vfy` (the verifier for cycle permutation graphs on `1^\|x\| 0 x w`), **`cvfy`** (it runs in polynomial time) |
| [Gadgets.SquareExpansion](../Gadgets/SquareExpansion.lean) | 102 | `xvalid`, `xbit`, `xexp` (from a port table's permutation matrix to the adjacency matrix of its square expansion), **`cxexp`** |
| [Gadgets.PortTableMachine](../Gadgets/PortTableMachine.lean) | 160 | `bitW`, `redW` (the permutation matrix of Bang-Jensen and Yeo's port table for `toM F`, written from a 3-SAT instance `F`), **`credW`** |

The verifier and the two machines come with running-time proofs here; what they compute is proved against the
statement and the reduction of mo-156324 in the development sources: `vfy_sound` and `vfy_complete`
([V1S](../Solutions/P156/V1S.lean), [V1C](../Solutions/P156/V1C.lean)), `xexp_enc`
([E3S](../Solutions/P156/E3S.lean)) and `redW_eq` ([MWC](../Solutions/P156/MWC.lean)).

The one-line combinators of `Gadgets.Helpers` (and their copies in `Solutions/G43/TB.lean`,
`Solutions/P156/TB.lean` and `Solutions/MO314508/M4.lean`) restate, under other names, helper lemmas that PaperLib's
complexity files define privately (`pfst`, `psnd`, `padd`, …; Apache-2.0).

## Development sources: Solutions

[Solutions/](../Solutions/) holds the modules the submitted single files were assembled from, one folder per problem,
as they were written; only module paths changed, docstrings were added to the main declarations, and each now
imports the core layer and the statement or reduction of this repository. `MO314508` is [mo-314508](mo-314508.md),
`G43` is [mo-43679](mo-43679.md) and `P156` is [mo-156324](mo-156324.md). Their last modules prove the statements:
`MO314508.main'`, `G43.main'` and `P156.main'`.

## Licence

`TM2Core/PolyTime.lean`, `Combinators.lean`, `Digraph.lean`, `ThreeSAT.lean`, `CookLevin/*.lean` and
`DirectedHamiltonian.lean` are adapted from formal-papers under the Apache License 2.0
([LICENSES/Apache-2.0.txt](../LICENSES/Apache-2.0.txt), [NOTICE](../NOTICE)). The other `.lean` files of the toolkits,
and this page, are under the MIT License, © 2026 Metavert LLC ([LICENSE](../LICENSE)).
