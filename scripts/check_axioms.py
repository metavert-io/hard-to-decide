#!/usr/bin/env python3
"""Print the axioms of every solution theorem and fail on anything nonstandard.

Run from the repository root after `lake build`:

    python3 scripts/check_axioms.py             # all targets below
    python3 scripts/check_axioms.py mo_43679    # only targets whose module contains this text

For each target the script writes a small Lean file that imports the module, re-states the
theorem's expected type with every name taken from the root namespace (the same statement guard
Left to Solve's checker appends, so a file that proved something else would not compile), and
asks `#print axioms`. It runs that file with `lake env lean` and accepts only the axioms
propext, Classical.choice and Quot.sound. `sorryAx`, a new `axiom` or `Lean.ofReduceBool`
(native_decide) would show up in the list and fail the check.
"""
import os
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (module, theorem, guard): the guard is a type the theorem must have, or None.
TARGETS = [
    # The submitted proofs, against their statements (mo-314508, mo-43679) or the steps of the reduction.
    ("mo_314508", "OMA.solution", "type_of% @_root_.OMA.S_mo_314508.main"),
    ("mo_43679", "OMA.solution", "type_of% @_root_.OMA.S_mo_43679.main"),
    ("OMAReductions.R_mo_156324_R1", "OMA.R_mo_156324_R1.main",
     "_root_.OMA.R_mo_156324_R1.H1 → _root_.OMA.R_mo_156324_R1.H2 → _root_.OMA.R_mo_156324_R1.H3 → "
     "_root_.OMA.R_mo_156324_R1.H4 → type_of% @_root_.OMA.S_mo_156324.main"),
    ("mo_156324_R1_H1", "OMA.solution", "_root_.OMA.R_mo_156324_R1.H1"),
    ("mo_156324_R1_H2", "OMA.solution", "_root_.OMA.R_mo_156324_R1.H2"),
    ("mo_156324_R1_H3", "OMA.solution", "_root_.OMA.R_mo_156324_R1.H3"),
    ("mo_156324_R1_H4", "OMA.solution", "_root_.OMA.R_mo_156324_R1.H4"),
    # The development sources: each assembles the full answer to its statement.
    ("MO314508.M9", "MO314508.main'", "type_of% @_root_.OMA.S_mo_314508.main"),
    ("G43.Final", "G43.main'", "type_of% @_root_.OMA.S_mo_43679.main"),
    ("P156.Main", "P156.main'", "type_of% @_root_.OMA.S_mo_156324.main"),
    # Core layer: composition, Cook-Levin, 3-SAT to directed Hamiltonian cycle, finite alphabets, the bridge.
    ("TM2Core.PolyTime", "Turing.TM2ComputableInPolyTime.comp", None),
    ("TM2Core.PolyTime", "Computability.ComputableInPolyTime.comp", None),
    ("TM2Core.CookLevin.Reduction", "Computability.polyTimeManyOneReducible_of_inNP_threeSAT", None),
    ("TM2Core.DirectedHamiltonian",
     "Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree", None),
    ("TM2Core.Finitize", "TM2Fin.finitize", None),
    ("TM2Core.Glue", "TM2Glue.npHard_of_threeSAT", None),
    # Reductions and gadgets.
    ("Gadgets.Helpers", "Gadgets.qbits", None),
    ("Gadgets.MonotoneNAE", "Gadgets.toM_iff", None),
    ("Gadgets.MonotoneNAEMachine", "Gadgets.csucR", None),
    ("Gadgets.BangJensenYeo.Equivalence", "Gadgets.dec_iff", None),
    ("Gadgets.CyclePermutationVerifier", "Gadgets.cvfy", None),
    ("Gadgets.SquareExpansion", "Gadgets.cxexp", None),
    ("Gadgets.PortTableMachine", "Gadgets.credW", None),
]


def check(module, theorem, guard):
    marker = "AXIOM_REPORT_" + module.replace(".", "_")
    lines = [f"import {module}", ""]
    if guard:
        lines.append(f"example : {guard} := _root_.{theorem}")
    lines += [f'#print "{marker}"', f"#print axioms {theorem}", ""]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write("\n".join(lines))
        path = f.name
    try:
        run = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, cwd=ROOT)
    finally:
        os.unlink(path)
    log = run.stdout + run.stderr
    if run.returncode != 0 or re.search(r":\d+:\d+: error", log):
        return False, "does not compile:\n" + log[-3000:]
    cut = log.rfind(marker)
    if cut < 0:
        return False, "no axiom report:\n" + log[-3000:]
    log = log[cut + len(marker):]
    name = re.escape("'" + theorem + "'")
    if re.search(name + r" does not depend on any axioms", log):
        return True, "no axioms"
    m = re.search(name + r" depends on axioms: \[(.*?)\]", log, re.S)
    if not m:
        return False, "no axiom report:\n" + log[-3000:]
    axioms = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
    bad = sorted(set(axioms) - ALLOWED)
    text = "[" + ", ".join(axioms) + "]"
    return (not bad), (text if not bad else text + "  NOT ALLOWED: " + ", ".join(bad))


def main():
    only = sys.argv[1:]
    targets = [t for t in TARGETS if not only or any(o in t[0] for o in only)]
    if not targets:
        print("no target matches", only)
        return 2
    failed = 0
    for module, theorem, guard in targets:
        ok, detail = check(module, theorem, guard)
        print(f"{'ok  ' if ok else 'FAIL'} {module:48} {theorem:42} {detail}", flush=True)
        failed += not ok
    print(f"\n{len(targets) - failed} of {len(targets)} targets use only propext, Classical.choice, Quot.sound.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
