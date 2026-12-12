/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Glob

/-! # Forward direction: a not-all-equal assignment gives a good labelling of the gadget graph -/

namespace G43
open OMA.S_mo_43679

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
/-- Label at a clause vertex of a leaf edge from an occurrence in state `b`. -/
def bd (b : Bool) : Lab := if b then .I else .O
/-- Label at `B r`, `B' r` in state `b`. -/
def src (b : Bool) : Lab := if b then .O else .I
def sr (s0 s1 s2 : Bool) (r : ℕ) : Bool := if r = 0 then s0 else if r = 1 then s1 else s2

def e12 (s0 s1 s2 : Bool) : Lab := if s0 == s1 then bd s0 else .M
def e34 (s0 s1 s2 : Bool) : Lab := if s0 == maj s0 s1 s2 then bd (maj s0 s1 s2) else .M
def e45 (s0 s1 s2 : Bool) : Lab := if s1 == maj s0 s1 s2 then src (maj s0 s1 s2) else .M
def e67 (s0 s1 s2 : Bool) : Lab := if s0 == s1 then src s0 else .M

def clab (s0 s1 s2 : Bool) : ℕ → ℕ → Lab
  | 0, 0 => e12 s0 s1 s2 | 0, 1 => bd s0 | 0, _ => bd s1
  | 1, 0 => (e12 s0 s1 s2).flip | 1, 1 => src (maj s0 s1 s2) | 1, _ => bd s2
  | 2, 0 => bd (maj s0 s1 s2) | 2, 1 => e34 s0 s1 s2 | 2, _ => bd s0
  | 3, 0 => (e34 s0 s1 s2).flip | 3, 1 => e45 s0 s1 s2 | 3, _ => bd s2
  | 4, 0 => (e45 s0 s1 s2).flip | 4, 1 => bd (maj s0 s1 s2) | 4, _ => bd s1
  | 5, 0 => src (maj s0 s1 s2) | 5, 1 => e67 s0 s1 s2 | 5, _ => bd s2
  | _, 0 => (e67 s0 s1 s2).flip | _, 1 => bd s0 | _, _ => bd s1

/-- Direction of marked edge `μ` (`true`: from its first to its second endpoint). -/
def dir (s0 s1 s2 : Bool) (μ : ℕ) : Bool :=
  if μ = 0 then maj s0 s1 s2 else if μ = 1 then !maj s0 s1 s2 else
  if (μ - 2) % 6 = 1 ∨ (μ - 2) % 6 = 2 then !sr s0 s1 s2 ((μ - 2) / 6) else sr s0 s1 s2 ((μ - 2) / 6)

/-- The template labelling for a clause whose three occurrences are in states `s0 s1 s2`. -/
def lab (s0 s1 s2 : Bool) (i k : ℕ) : Lab :=
  if i < 7 then clab s0 s1 s2 i k
  else if i < 16 then
    (if (i - 7) % 3 = 0 then bd (sr s0 s1 s2 ((i - 7) / 3)) else src (sr s0 s1 s2 ((i - 7) / 3)))
  else match (i - 16) % 8, k with
    | 0, 0 => .M
    | 0, 1 => if dir s0 s1 s2 ((i - 16) / 8) then .I else .O
    | 0, _ => if dir s0 s1 s2 ((i - 16) / 8) then .O else .I
    | 1, 0 => .M | 1, 1 => .O | 1, _ => .I
    | 2, _ => .I | 3, _ => .I | 4, _ => .I
    | _, _ => .O

def pats : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def ck_lcons : Bool := pats.all fun s => allH fun i k => decide (176 ≤ tn i k) ||
  decide (lab s.1 s.2.1 s.2.2 (tn i k) (lrp i k) = (lab s.1 s.2.1 s.2.2 i k).flip)
def ck_lok : Bool := pats.all fun s => (s.1 == s.2.1 && s.2.1 == s.2.2) ||
  (List.range 176).all fun i => decide (okv (lab s.1 s.2.1 s.2.2 i 0) (lab s.1 s.2.1 s.2.2 i 1) (lab s.1 s.2.1 s.2.2 i 2))
def ck_ldng : Bool := pats.all fun s => (List.range 3).all fun r =>
  decide (lab s.1 s.2.1 s.2.2 (8 + 3 * r) 2 = src (sr s.1 s.2.1 s.2.2 r)) &&
  decide (lab s.1 s.2.1 s.2.2 (40 + 48 * r) 2 = bd (sr s.1 s.2.1 s.2.2 r))

theorem ck_lcons_ok : ck_lcons = true := by decide +kernel
theorem ck_lok_ok : ck_lok = true := by decide +kernel
theorem ck_ldng_ok : ck_ldng = true := by decide +kernel

end G43
