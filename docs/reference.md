# Library reference

Every Lean library of this repository, module by module: what each module provides, its main declarations with
one line each, and how the modules fit together. The docstrings in the source say the same at the place of
definition; [toolkits.md](toolkits.md) explains the design of the two reusable libraries, and
[usage.md](usage.md) how to build and use them.

## Contents

- [The libraries and how they fit together](#the-libraries-and-how-they-fit-together)
- [OMAStatements and OMAReductions: the questions](#omastatements-and-omareductions-the-questions)
- [TM2Core: polynomial time, P and NP, Cook-Levin](#tm2core-polynomial-time-p-and-np-cook-levin)
- [Gadgets: reductions and gadgets](#gadgets-reductions-and-gadgets)
- [Solutions: the development sources](#solutions-the-development-sources)
- [Proofs: the submitted files](#proofs-the-submitted-files)
- [Examples](#examples)
- [scripts/check_axioms.py](#scriptscheck_axiomspy)

## The libraries and how they fit together

| Library (Lake target) | Folder | Modules | Namespaces | Imports | Licence |
|---|---|---:|---|---|---|
| `OMAStatements` | [OMAStatements/](../OMAStatements/) | 3 | `OMA.S_mo_314508`, `OMA.S_mo_43679`, `OMA.S_mo_156324` | Mathlib | Apache-2.0 (Left to Solve) |
| `OMAReductions` | [OMAReductions/](../OMAReductions/) | 1 | `OMA.R_mo_156324_R1` | `OMAStatements` | Apache-2.0 (Left to Solve) |
| `TM2Core` | [TM2Core/](../TM2Core/) | 10 | mainly `Computability` and `Turing`; also `Digraph`, `PaperLib.Computability`, `TM2Fin`, `TM2Glue` | Mathlib | Apache-2.0 (8 files adapted from PaperLib), MIT (`Finitize`, `Glue`) |
| `Gadgets` | [Gadgets/](../Gadgets/) | 12 | `Gadgets` | `TM2Core`, Mathlib | MIT |
| `Solutions` | [Solutions/](../Solutions/) | 60 | `MO314508`, `G43`, `P156` | all of the above | MIT |
| `Proofs` | [proofs/](../proofs/) | 6 | `OMA` (`OMA.solution`) plus the file's own | one statement or the reduction, Mathlib | MIT; the adapted code they carry stays Apache-2.0 |
| `Examples` | [examples/](../examples/) | 1 | `HardToDecideExamples` | `TM2Core`, `Gadgets`, `OMAStatements` | MIT |

All seven are default targets of [lakefile.toml](../lakefile.toml), so `lake build` builds them all. Module names
are paths: `TM2Core/CookLevin/Reduction.lean` is `TM2Core.CookLevin.Reduction`. The development sources are
the exception: their source folder is `Solutions/`, so `Solutions/G43/Hard.lean` is the module `G43.Hard`, and
the submitted files' folder is `proofs/`, so `proofs/mo_43679.lean` is the module `mo_43679`.

The dependencies run in one direction:

```
Mathlib
 ├─ OMAStatements ── OMAReductions
 ├─ TM2Core:  PolyTime → Combinators → Digraph → ThreeSAT → CookLevin.Tableau → CookLevin.Correctness
 │            → CookLevin.Reduction → DirectedHamiltonian;   PolyTime → Finitize;
 │            CookLevin.Reduction + Finitize → Glue
 ├─ Gadgets:  MonotoneNAE (Mathlib only) → BangJensenYeo.{PortTable → Rotation → Converse → GadgetPaths
 │            → Forward → Equivalence};   TM2Core.Combinators → Helpers → CyclePermutationVerifier, SquareExpansion;
 │            MonotoneNAE + Helpers + TM2Core.ThreeSAT → MonotoneNAEMachine → PortTableMachine
 ├─ Solutions: MO314508.* (TM2Core + statement mo-314508), G43.* (TM2Core + statement mo-43679),
 │            P156.* (TM2Core + statement and reduction mo-156324)
 ├─ Proofs:   each file imports only its statement (or the reduction) and Mathlib
 └─ Examples: TM2Core.Glue, Gadgets, statement mo-314508
```

`Solutions` does not import `Gadgets`: the gadgets are copies of development modules with the namespace
renamed (see [Gadgets](#gadgets-reductions-and-gadgets)). The three development folders are independent of each
other.

## OMAStatements and OMAReductions: the questions

These four files are byte-identical to Left to Solve's (see the README's Provenance section) and were written by
other Left to Solve contributors. Each statement poses its question as a theorem `main` whose only proof is
`sorry`; the reduction proves a statement's `main` from four hypotheses.

### OMAStatements.S_mo_314508 (namespace `OMA.S_mo_314508`)

| Declaration | What it is |
|---|---|
| `HasNearlyEqualCyclePair G` | the graph `G` on `Fin n` has two simple cycles whose lengths differ by one |
| `encodeGraph G` | the row-major adjacency matrix of `G`, diagonal included, as a bit string |
| `NearlyEqualCyclePair` | the language: bit strings that encode a graph with such a pair of cycles |
| `PolyTime ea eb f` | `f` is computed by a `Turing.TM2ComputableInPolyTime ea eb f` whose stack alphabets are all finite |
| `encodePair (x, w)` | `1^\|x\| 0 x w`: the input with a unary length prefix, then the witness |
| `InNP L` | a polynomial bound on witness length and a `PolyTime` verifier on `encodePair (x, w)` |
| `NPHard L` | every `InNP` language reduces to `L` by a `PolyTime` map on bit strings |
| `main` | `InNP NearlyEqualCyclePair ∧ NPHard NearlyEqualCyclePair` (`sorry`) |

### OMAStatements.S_mo_43679 (namespace `OMA.S_mo_43679`)

| Declaration | What it is |
|---|---|
| `Bits`, `Edge n` | bit strings; an edge as a pair of vertices of `Fin n`, smaller endpoint first |
| `cubic edges` | every edge is stored smaller endpoint first and every vertex lies on exactly three edges |
| `admitsPartition edges t` | the edges split into disjoint triples whose numbers of incident vertices sum to at most `t` |
| `frame x`, `encode n edges t` | `1^\|x\| 0 x`; an instance: `frame n.bits`, then `n × n` bits, row by row, saying which pairs `(i, j)` are in `edges`, then `t.bits` |
| `yesInstances` | encodings of cubic graphs with such a partition |
| `poly a b f`, `inNP L` | `Nonempty (Turing.TM2ComputableInPolyTime a b f)` (no finiteness asked); a `poly` verifier on `frame x ++ w` with witnesses of length at most `c (\|x\| + 1)^k` |
| `main` | `inNP yesInstances` and every `inNP` language reduces to `yesInstances` by a `poly` map (`sorry`) |

### OMAStatements.S_mo_156324 (namespace `OMA.S_mo_156324`)

| Declaration | What it is |
|---|---|
| `HasCyclePartition G` | a bijection `Fin 2 × Fin m ≃ Fin n` (`m ≥ 3`) under which both halves induce `cycleGraph m` |
| `Recognition` | the language of cycle permutation graphs: encodings of connected graphs, every vertex of degree three, with such a partition |
| `encodeGraph`, `PolyTime`, `encodePair`, `InNP`, `NPHard` | as in mo-314508 |
| `main` | `InNP Recognition ∧ NPHard Recognition` (`sorry`) |

### OMAReductions.R_mo_156324_R1 (namespace `OMA.R_mo_156324_R1`)

The reduction mo-156324.R1. Its own definitions are `private` (the development sources reach them with
`open private … from OMAReductions.R_mo_156324_R1`): port tables `Wire n` (a permutation of `Fin n × Bool`),
`Loopless`, the square expansion `expansion` and its numbered form `expandedGraph`, `Decomposes` (two
arc-disjoint Hamiltonian cycles), the encoding `encodeWire` (a permutation matrix) and the language
`WireHamilton`. Public:

| Declaration | What it states |
|---|---|
| `H1` | `InNP Recognition` |
| `H2` | `NPHard WireHamilton` |
| `H3` | a `PolyTime` map sends the encoding of each loopless port table on at least three vertices to the adjacency matrix of its expansion, and every other string to `[]` |
| `H4` | `PolyTime` maps on bit strings compose |
| `main` | `H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_156324.main` (proved in the file) |

## TM2Core: polynomial time, P and NP, Cook-Levin

The core layer. Machines are Mathlib's `Turing.FinTM2` (finitely many stacks, labels and states), and
`Turing.TM2ComputableInPolyTime ea eb f` is Mathlib's structure for a machine that computes `f` with input
encoding `ea` and output encoding `eb` within a polynomial number of steps. Unary numbers are lists of
`Unit` (`Computability.unaryUnit`), Booleans are `encodeBool`, and pairs are `encodeProdList ea eb`. Eight of
the ten files are adapted from Google DeepMind's formal-papers (PaperLib); their main declarations keep
PaperLib's docstrings. [toolkits.md](toolkits.md#core-layer-tm2core) describes the port.

### TM2Core.PolyTime

Polynomial-time machines, basic machines, composition and pairing.

| Declaration | What it states or does |
|---|---|
| `Computability.ComputableInTime ea eb T f` | `f` is computed within `T n` steps on inputs of length `n` |
| `Computability.ComputableInPolyTime ea eb f` | `Nonempty (Turing.TM2ComputableInPolyTime ea eb f)` |
| `Computability.computableInPolyTime_iff_exists_poly` | polynomial time is time `p.eval` for some polynomial `p` |
| `Computability.encodeProdList ea eb` | the encoding of a pair: `ea a` tagged `inl`, then `eb b` tagged `inr` |
| `Computability.computableInPolyTime_id`, `_const`, `_fst`, `_snd` | identity, constants and projections (finite alphabets) |
| `Turing.TM2ComputableInPolyTime.comp` | the composite machine: run one machine, then the other on its output (Mathlib's `proof_wanted`) |
| `Computability.ComputableInPolyTime.comp` | if `f` and `g` are computable in polynomial time, so is `g ∘ f` |
| `Turing.TM2ComputableInPolyTime.prodMk`, `Computability.ComputableInPolyTime.prodMk` | from machines for `f₁` and `f₂`, one for `a ↦ (f₁ a, f₂ a)` |
| `Computability.ComputableInPolyTime.exists_output_length_poly` | outputs have polynomially bounded length |

### TM2Core.Combinators

The classes P and NP, Karp reductions, and the combinators that the proofs here write machines with (namespace
`Computability` unless marked).

| Declaration | What it states or does |
|---|---|
| `InP ea L`, `InNP ea L` | `L` has a polynomial-time Boolean decider; `L` has polynomially bounded binary witnesses checked by a polynomial-time verifier on `encodeProdList ea id` |
| `IsNPHard ea L`, `IsNPComplete ea L` | every `InNP ea` language reduces to `L`; `InNP` and `IsNPHard` |
| `PolyTimeManyOneReducible ea eb L₁ L₂` | a polynomial-time `f` with `x ∈ L₁ ↔ f x ∈ L₂`; `.refl`, `.trans` |
| `InP.inNP`, `InNP.of_manyOneReducible`, `IsNPHard.of_manyOneReducible`, `IsNPComplete.of_manyOneReducible` | P ⊆ NP; closure of NP downward and of hardness upward along reductions |
| `ComputableInPolyTime.of_eq`, `.reencode` | replace the function by an equal one; move to other encodings through a machine on the raw lists |
| `ComputableInPolyTime.not`, `.and`, `.or`, `.beq_bool`, `.ite` | Boolean operations and `if … then … else` |
| `unaryUnit`, `computableInPolyTime_add_unary`, `_sub_unary`, `_mul_unary`, `_div_unary`, `_mod_unary`, `_isqrt_unary`, `_le_unary`, `_lt_unary`, `_eq_unary` | arithmetic and comparisons on unary numbers |
| `computableInPolyTime_length`, `_list_getD`, `_list_append`, `_list_cons`, `_list_replicate`, `_list_reverse`, `_list_tail`, `_list_headD`, `_list_set`; `PaperLib.Computability.computableInPolyTime_list_drop` | operations on bit strings |
| `iterUnary`, `ComputableInPolyTime.iterate_unary` | a bounded loop: apply a polynomial-time step `bound x` times, if the intermediate results stay polynomially long |
| `ComputableInPolyTime.forall_lt`, `.exists_lt`, `.count_lt` | bounded `∀ i < bound x`, `∃ i < bound x` and counting, for a polynomial-time predicate of `(x, i)` |
| `ComputableInPolyTime.build_bool_list`, `.build_flatMap_bool` | the list `[f (x, 0), …, f (x, bound x - 1)]`, or the concatenation of such lists |
| `PaperLib.Computability.polyTime_add`, `_sub`, `_mul`, `_div`, `_lt`, `_le`, `_eq`, `_list_getD`, `_list_append`, `_list_cons`, `_list_replicate`, `_list_drop` | the same operations applied to polynomial-time functions of the input |

### TM2Core.Digraph

| Declaration | What it is |
|---|---|
| `Digraph.FinDigraph`, `Digraph.encodeFinDigraph` | a digraph on `Fin n` for some `n`; its row-major adjacency matrix |
| `Digraph.IsDirectedCycle D C`, `Digraph.IsHamiltonian D` | `C` is a directed cycle of `D` (as a list); some directed cycle visits every vertex |
| `Computability.directedHamiltonianLanguage`, `directedHamiltonianMinThreeLanguage` | Hamiltonian digraphs with at least two, or at least three, vertices |

### TM2Core.ThreeSAT

| Declaration | What it is |
|---|---|
| `Computability.ThreeSATInstance`, `ThreeSATInstance.IsSatisfiable`, `threeSATLanguage` | 3-CNF formulas (clauses of three literals `(variable, polarity)`) and satisfiability |
| `Computability.encodeThreeSAT`, `encodeUnaryNat` | the bit-string encoding: numbers in unary (`1^k 0`), six numbers per clause |
| `computableInPolyTime_numVars_threeSAT`, `_numClauses_threeSAT`, `clauseLit1Var` … `clauseLit3Pol` with their `computableInPolyTime_…` | reading an encoded formula in polynomial time |
| `compileBoolRel`, `GSpec`, `instGadgetList`, `instGadgetList_isSatisfiable_iff` | Boolean relations compiled into equisatisfiable 3-CNF gadgets (used by Cook-Levin) |
| `ComputableInPolyTime.of_encode_eq` | change the output encoding of a polynomial-time map |

### TM2Core.CookLevin.Tableau, .Correctness, .Reduction

Cook-Levin in three files.

| Declaration | What it states or does |
|---|---|
| `MicroOp`, `MicroCfg`, `microStep`, `MicroCompiled`, `compileFinTM2` (Tableau) | a `FinTM2` compiled into a micro-machine with one alphabet and one stack operation per step |
| `TableauParams`, `TableauParams.tableauGadgets`, `TableauParams.tableauInstance` (Tableau) | the Boolean variables of a run of `T` steps on stacks of depth `S`, its constraints, and the resulting 3-SAT instance |
| `TableauParams.tableauInstance_isSatisfiable_iff` (Correctness) | the instance is satisfiable iff some witness of length at most `Q` makes the machine accept |
| `verifierTableauParams`, `computableInPolyTime_verifierTableauInstance` (Reduction) | the tableau of a verifier on input `x`, computed from `x` in polynomial time |
| **`Computability.polyTimeManyOneReducible_of_inNP_threeSAT`** (Reduction) | **Cook-Levin**: every `InNP ea L` with a finite input alphabet reduces to `threeSATLanguage` |

### TM2Core.DirectedHamiltonian

| Declaration | What it states or does |
|---|---|
| `Computability.threeSATToDirectedHamiltonian` | the classical construction: a two-way ladder per variable and a vertex per clause |
| `threeSATToDirectedHamiltonian_mem_minThree_iff` | the image is Hamiltonian with at least three vertices iff the formula is satisfiable |
| `computableInPolyTime_threeSATToDirectedHamiltonian` | the map is computable in polynomial time |
| **`Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree`** | 3-SAT reduces to `directedHamiltonianMinThreeLanguage` |

### TM2Core.Finitize (ours)

| Declaration | What it states or does |
|---|---|
| `TM2Fin.pushSig`, `pushSig_finite` | the symbols a statement can push; finitely many when the states are finite |
| `TM2Fin.restrictTM`, `restrictTM_finite` | the machine restricted to reachable symbols; all its stack alphabets are finite |
| `TM2Fin.iterate_tr`, `projCfg_injective` | the restricted machine runs in lock step with the original |
| **`TM2Fin.finitize`** | a polynomial-time machine with a finite output alphabet can be replaced by one with every stack alphabet finite, with the same time bound |

### TM2Core.Glue (ours)

The conventions of the statements mo-314508 and mo-156324, as the same terms (so that, for example,
`OMA.S_mo_314508.NPHard L ↔ TM2Glue.NPHard L` holds by `Iff.rfl`), and the bridge from PaperLib's classes.

| Declaration | What it states or does |
|---|---|
| `TM2Glue.PolyTime`, `encodePair`, `InNP`, `NPHard` | the statements' definitions |
| `TM2Glue.polyTime_of_cpt`, `cpt_of_polyTime` | PaperLib's polynomial time gives `PolyTime` (by `TM2Fin.finitize`), and conversely |
| `TM2Glue.cpt_encodePair`, `inNP_paper_of_inNP` | `encodePair` in polynomial time; the statements' `InNP` gives PaperLib's |
| **`TM2Glue.npHard_of_threeSAT`** | a polynomial-time reduction from PaperLib's 3-SAT to `L` makes `L` NP-hard in the statements' sense |

## Gadgets: reductions and gadgets

Reusable pieces of the three proofs that do not mention a statement, in the namespace `Gadgets`. They are
copies of development modules with the namespace renamed (source in brackets), so the proofs in `Solutions/`
carry the same lemmas under `G43` and `P156`.

### Gadgets.Helpers (from G43.TB; `E1` from P156.V1M)

One-line combinators on top of `TM2Core.Combinators`, with all encodings implicit.

| Declaration | What it states or does |
|---|---|
| `qfst`, `qsnd`, `qconst` | projections and constants |
| `qadd`, `qsub`, `qmul`, `qdiv`, `qmod`, `qle`, `qlt`, `qeq` | arithmetic and comparisons of two polynomial-time unary functions |
| `qlen`, `qgetD`, `qapp`, `qrep` | length, indexed bit, concatenation, replication |
| `qshr`, **`qbits`** | `f x / 2 ^ g x`; the binary expansion `(f x).bits` |
| `leq`, `leq_iff`, `qleq` | equality of bit strings as a Boolean, and its machine |
| `E1 ea` | the encoding `encodeProdList ea unaryUnit` of a value with a counter, as the bounded loops take it |

### Gadgets.MonotoneNAE (from P156.Ring and P156.S3)

| Declaration | What it states or does |
|---|---|
| `Inst`, `Inst.Feasible` | monotone not-all-equal 3-SAT (clauses are triples of variables, repeats allowed); some assignment makes no clause all-equal |
| `var`, `succ`, `pred`, `pred_succ`, `succ_pred` | the variable of an occurrence; the next and previous occurrence of the same variable, cyclically |
| `S3`, `S3.Sat` | 3-CNF formulas (the fields of PaperLib's `ThreeSATInstance`) and satisfiability |
| `toM`, **`toM_iff`** | the reduction from 3-SAT: `(toM F).Feasible ↔ F.Sat` |

### Gadgets.MonotoneNAEMachine (from P156.RD)

| Declaration | What it states or does |
|---|---|
| `toS3` | PaperLib's `ThreeSATInstance` as an `S3` |
| `varN`, `nO`, `sucR`, `sucR_iff` | the occurrences of `toM (toS3 F)` and their ring order as explicit arithmetic on `ℕ`, and agreement with `succ` |
| `cvarN`, `cnO`, **`csucR`** | these are computable in polynomial time from `encodeThreeSAT F` |

### Gadgets.BangJensenYeo.* (from P156.BJ, BJB, BJC, BJG, BJF, BJE)

The digraph of Bang-Jensen and Yeo (TCS 438 (2012), Theorem 2.1) for a monotone instance `Φ`, as a port table:
a permutation of out-ports to in-ports (`Vx Φ × Bool`).

| Module | Main declarations | What they state or do |
|---|---|---|
| `PortTable` | `kk`, `Vx`, `entry`, `exit`, `wout`, `win`, `wireV` | the vertices (`u v`, `w v`, and the 18-vertex gadget `(j, l, r)` of each clause) and the port table |
| `Rotation` | `cArc`, `cGraph`, `DecV`, `rot`, `exit_col`, `chain_col` | decompositions into two connected colour classes on any vertex type; the colours of a gadget's rails rotate one rail per level |
| `Converse` | `not_all_eq`, `dec_feasible` | a decomposition gives a not-all-equal assignment |
| `GadgetPaths` | `nxb`, `walk`, `gF1`, `gF2`, `walk_reach` | the colour paths inside one gadget (finite facts, checked by `decide`) |
| `Forward` | `tk`, `fpaint`, `chain_reach` | the colouring built from an assignment, and reachability along each chain |
| `Equivalence` | `feasible_dec`, **`dec_iff`** | `DecV (wireV Φ) ↔ Φ.Feasible` |

### Gadgets.CyclePermutationVerifier (from P156.V1, P156.V1M)

| Declaration | What it states or does |
|---|---|
| `vm`, `vn`, `vX`, `vW`, `vA`, `vP` | reading `encodePair (x, w)`: `\|x\|`, the order `⌊√\|x\|⌋`, the bits of `x` and `w`, adjacency and permutation bits |
| `symOK`, `diagOK`, `degOK`, `rowOK`, `colOK`, `cycOK` | the checks: symmetric, loopless, every degree three, a permutation matrix, both halves cycles |
| `vfy`, **`cvfy`** | the verifier, and its running time |

The verifier's correctness against the statement is in the development sources: `P156.vfy_sound`,
`P156.vfy_complete`.

### Gadgets.SquareExpansion (from P156.E3)

| Declaration | What it states or does |
|---|---|
| `xvalid` | the input is a valid port table: a loopless `N × N` permutation matrix with `N` even and at least 6 |
| `xbit`, `xexp`, **`cxexp`** | an entry of the expansion's adjacency matrix; the machine's output (or `[]`); its running time |

Correctness against the reduction: `P156.xexp_enc`, `P156.xvalid_sound`.

### Gadgets.PortTableMachine (from P156.MW)

| Declaration | What it states or does |
|---|---|
| `bitW F P Q` | whether Bang-Jensen and Yeo's port table for `toM (toS3 F)` sends port `P` to port `Q` |
| `redW`, **`credW`** | the `2N × 2N` permutation matrix written from a 3-SAT instance, and its running time |

Correctness: `P156.redW_eq`.

## Solutions: the development sources

One folder per problem. Each module states its part in its module docstring; the problem pages map the steps
of each proof to declarations ([I](mo-314508.md#lean-map), [II](mo-43679.md#lean-map),
[III](mo-156324.md#lean-map)). The last module of each folder proves the statement.

### MO314508 (problem I, mo-314508)

| Module | What it provides | Main declarations |
|---|---|---|
| `M1` | cycles as copies of `cycleGraph`; the gadget (4-split plus an odd cycle) and its cycles | `has_iff`, `gGraph`, `cyc_stays`, `cyc_even`, `cyc_le`, `cyc_C` |
| `M2` | soundness of the 4-split: a `4n`-cycle crosses the blocks in one direction | `cycle_step`, `oriented`, `sound_split` |
| `M3` | completeness, the gadget equivalence, the reduction map | `complete_B`, `complete_C`, `gadget_iff`, `reduceMap`, `reduceMap_correct` |
| `M4` | the reduction map in polynomial time | `gEntry`, `cpt_reduceMap` |
| `M5` | the verifier | `headOK`, `graphOK`, `lenOK`, `rowsOK`, `injOK`, `adjOK`, `vfy` |
| `M6` | the verifier in polynomial time | `cvfy` |
| `M7`, `M8` | soundness and completeness of the verifier | `vfy_sound`, `vfy_complete` |
| `M9` | assembly | `inNP_main`, `npHard_main`, **`main'`** |

### G43 (problem II, mo-43679)

| Module | What it provides | Main declarations |
|---|---|---|
| `PG` | cubic graphs by ports; good labellings ↔ partitions of total order `2N` | `PG`, `PG.Good`, `cubic_edges`, `part_of_good`, `iv_ge4`, `good_of_part` |
| `Tmpl`, `Ring`, `Glob` | the 176-vertex clause template and its checks by `decide`; occurrence rings; the global gadget graph | `Inst`, `tn`, `ck_inj_ok`, `ck_tf_ok`, `succ`, `pred`, `graph`, `gEdges` |
| `Lab`, `Main` | the labelling from a not-all-equal assignment; the reduction is correct | `lab`, `gl`, `forward`, `reduction_correct` |
| `Back` | a good labelling gives an assignment | `buoy`, `bridge`, `clause_contra`, `st_succ`, `st_tau`, `backward` |
| `Enc`, `Sat` | the encoding is injective; 3-SAT to monotone not-all-equal 3-SAT | `mem_yes`, `S3`, `toM`, `toM_iff`, `sat_mem_yes` |
| `TB` | polynomial-time helpers (the source of `Gadgets.Helpers`) | `qbits`, `qleq` |
| `RedD`, `RedC1`, `RedC2`, `RedM` | the reduction's output as explicit functions, their correctness, their running time | `varN`, `sucR`, `entry`, `redB`, `sucR_iff`, `entry_eq`, `red_eq`, `cred` |
| `Hard` | NP-hardness through Cook-Levin | `inNP_paper`, `red_ok`, `hard` |
| `Vfy`, `VfyM` | the verifier and its running time | `chk`, `vfy`, `cvfy` |
| `VfyK`, `VfyS`, `VfyC`, `VfyD` | counting lemmas; soundness; completeness; membership in NP | `vfy_sound`, `vfy_complete`, `inNP_yes` |
| `Final` | assembly | **`main'`** |

### P156 (problem III, the four steps of mo-156324.R1)

| Module | What it provides | Main declarations |
|---|---|---|
| `V1`, `V1M`, `V1K`, `V1S`, `V1C` | step H1: the verifier, its running time, helper lemmas, soundness, completeness | `vfy`, `cvfy`, `connected_of_partition`, `vfy_sound`, `vfy_complete` |
| `Ring`, `S3`, `RD` | monotone not-all-equal 3-SAT, the reduction from 3-SAT, its explicit form (copies from G43) | `Inst`, `toM`, `toM_iff`, `varN`, `sucR`, `csucR` |
| `BJ`, `BJB`, `BJC`, `BJG`, `BJF`, `BJE` | step H2: Bang-Jensen and Yeo's digraph as a port table, both directions | `wireV`, `DecV`, `rot`, `not_all_eq`, `gF1`, `gF2`, `feasible_dec`, `dec_iff` |
| `BJT`, `BJW` | numbering the vertices; the encoded table is a YES instance iff the formula is feasible | `vnum`, `wireF`, `encodeWire_inj`, `loopless_F`, `wireHamilton_iff` |
| `MW`, `MWC` | the machine that writes the port table from a 3-SAT instance, and its correctness | `bitW`, `redW`, `credW`, `redW_eq` |
| `TB`, `Glue`, `GlueH` | helpers; the statement's `PolyTime` and NP-hardness from 3-SAT (as in `TM2Core.Glue`) | `polyTime_of_cpt`, `npHard_of_threeSAT` |
| `E3`, `E3K`, `E3S` | step H3: the expansion machine and its correctness | `xexp`, `cxexp`, `xexp_enc`, `xvalid_sound` |
| `H1`, `H2`, `H3`, `H4` | the four steps, in the reduction's terms | `h1`, `red_ok`, `h2`, `h3`, `h4` |
| `Main` | the statement from R1 and the four steps | **`main'`** |

## Proofs: the submitted files

Each file in [proofs/](../proofs/) is one self-contained module that imports only its statement (or the
reduction) and Mathlib, and ends with `theorem OMA.solution`:

| Module | `OMA.solution` proves |
|---|---|
| `mo_314508` | `type_of% @OMA.S_mo_314508.main` |
| `mo_43679` | `type_of% @OMA.S_mo_43679.main` |
| `mo_156324_R1_H1` … `mo_156324_R1_H4` | `OMA.R_mo_156324_R1.H1` … `H4` |

Everything else in these files is the development modules and the parts of TM2Core they use, with unused
declarations removed; in `mo_314508` and `mo_43679` declared identifiers were also shortened. Use the development
sources and the libraries instead of importing these files.

## Examples

[examples/Examples.lean](../examples/Examples.lean), namespace `HardToDecideExamples`: `evenLength_cpt` and
`evenLength_polyTime` (a language in P built with the combinators), `tiny`, `petersenAdj`, `petersen`,
`position`, `witness`, and `#eval` lines that print `4`, `true` and `false`. [examples.md](examples.md) walks
through it.

## scripts/check_axioms.py

```
python3 scripts/check_axioms.py [TEXT ...]
```

For each of 23 targets (the six submitted files, the reduction's `main`, the three `main'` theorems and thirteen
headline theorems of TM2Core and Gadgets), it writes a temporary Lean file that imports the module, checks the
theorem against its expected type where there is one (the statement guard of Left to Solve's checker), and runs
`#print axioms` through `lake env lean`. With arguments, only targets whose module name contains one of them run.
It prints one line per target and a summary, and exits with status 1 if a target does not compile or depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound` (status 2 if no target matches the arguments).
It needs the modules built first (`lake build`) and Python 3 with the standard library only.

---
Text licensed under the [MIT License](../LICENSE), © 2026 Metavert LLC.
