/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Blocks

/-!
# Exclusive routes for the segmented merge

Each working key sends up to four cuts into each child. It owns new
keys strictly before the next pivot. A key already present uses its
own cuts, and a key before the first pivot starts at zero.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented

open Links

variable {D R h s i : ℕ}

/-- A candidate processor in one level. -/
structure Sender (D : ℕ) where
  /-- Physical slot of the pivot. -/
  slot : Fin D
  /-- Candidate from the right child. -/
  side : Bool
  /-- Offset into the transmitted keys after the pivot. -/
  offset : Fin 4

namespace Sender

variable (A : Layout D R) (j : Sender D)

/-- Key found by following `offset + 1` links in the chosen sample. -/
@[expose] def candidate (h s : ℕ) : ℕ :=
  let n := A.node (h + 1) j.slot
  let B := A.sent h s (n.child j.side)
  seek (next B) j.offset (cut B (A.key j.slot))

/-- Only working keys act as pivots. -/
@[expose] def Enabled (h s : ℕ) : Prop :=
  A.key j.slot ∈ A.work (h + 1) s (A.node (h + 1) j.slot)

/-- Eligibility, a nonzero candidate, and the strict endpoint check. -/
@[expose] def Selected (h s : ℕ) : Prop :=
  j.Enabled A h s ∧ j.candidate A h s ≠ 0 ∧
    owns (next (A.work (h + 1) s (A.node (h + 1) j.slot))) (A.key j.slot) (j.candidate A h s)

variable {A j}

private theorem sends (sel : j.Selected A h s) :
    let x := j.candidate A h s
    let n := A.node (h + 1) j.slot
    let B := A.sent h s (n.child j.side)
    x ∈ B ∧ A.key j.slot = cut (A.work (h + 1) s n) x ∧ A.key j.slot < x ∧
      gap B (A.key j.slot) x = j.offset.val + 1 := by
  obtain ⟨hx, lt, g⟩ := seek_iff.1 ⟨(seek_cut _ _ _).symm, sel.2.1⟩
  exact ⟨hx, (owns_iff sel.1 lt.le).1 sel.2.2, lt, g⟩

theorem destination (sel : j.Selected A h s) (hh : h < R) :
    let x := j.candidate A h s
    x % D < D ∧ A.key (x % D) = x ∧
      A.node h (x % D) = (A.node (h + 1) j.slot).child j.side :=
  A.key_of_mem ((A.node_fits j.slot.isLt hh).child _) (A.sent_all _ _ _ (sends sel).1)

theorem fresh (sel : j.Selected A h s) (hh : h < R) :
    let i := j.candidate A h s % D
    A.key i ∈ A.sent h s (A.node h i) ∧
      A.key i ∉ A.work (h + 1) s (A.node (h + 1) i) := by
  obtain ⟨_, he, hn⟩ := destination sel hh
  obtain ⟨hx, hp, lt, _⟩ := sends sel
  dsimp only
  rw [he, hn, (A.parent_of_node hn).1]
  exact ⟨hx, fun hmem => lt.ne (hp.trans (cut_self hmem))⟩

private theorem identify (sel : j.Selected A h s) (hh : h < R)
    (eq : j.candidate A h s % D = i) :
    let p := cut (A.work (h + 1) s (A.node (h + 1) i)) (A.key i)
    j.side = A.side h i ∧ j.slot.val = p % D ∧
      j.offset.val + 1 = gap (A.sent h s (A.node h i)) p (A.key i) := by
  obtain ⟨_, he, hn⟩ := destination sel hh
  rw [eq] at he hn
  obtain ⟨hp, hb⟩ := A.parent_of_node hn
  obtain ⟨_, hpiv, _, hk⟩ := sends sel
  dsimp only
  rw [hp, he, ← hpiv, hn, A.decode _ j.slot.isLt]
  exact ⟨hb.symm, rfl, hk.symm⟩

/-- A physical destination determines the side, pivot and offset. -/
theorem exclusive {k : Sender D} (hj : j.Selected A h s) (hk : k.Selected A h s)
    (hh : h < R) (eq : j.candidate A h s % D = k.candidate A h s % D) : j = k := by
  obtain ⟨jb, ji, jo⟩ := identify hj hh eq
  obtain ⟨kb, ki, ko⟩ := identify hk hh rfl
  cases j
  cases k
  exact mk.injEq .. |>.mpr ⟨Fin.ext (ji.trans ki.symm), jb.trans kb.symm,
    Fin.ext (Nat.succ.inj (jo.trans ko.symm))⟩

/-- Every fresh key above a nonzero pivot receives a message. -/
theorem covers (hi : i < D) (hh : h < R)
    (sent : A.key i ∈ A.sent h s (A.node h i))
    (new : A.key i ∉ A.work (h + 1) s (A.node (h + 1) i))
    (pos : cut (A.work (h + 1) s (A.node (h + 1) i)) (A.key i) ≠ 0) :
    ∃ j : Sender D, j.Selected A h s ∧ j.candidate A h s % D = i := by
  let n := A.node (h + 1) i
  let b := A.side h i
  let B := A.sent h s (n.child b)
  let p := cut (A.work (h + 1) s n) (A.key i)
  have hp : p ∈ A.work (h + 1) s n := cut_mem pos
  have lt : p < A.key i := (cut_le ..).lt_of_ne fun e => new (e ▸ hp)
  have hx : A.key i ∈ B := by
    unfold B n b
    rwa [A.node_eq]
  have bound : gap B p (A.key i) ≤ 4 := A.sent_gap (A.node_fits hi hh) _ _ _
  have lo : gap B p (A.key i) ≠ 0 := by
    rw [ne_eq, gap_zero, cut_self hx]
    exact lt.not_ge
  let k : Fin 4 := ⟨gap B p (A.key i) - 1, by omega⟩
  obtain ⟨hk, nz⟩ := (seek_iff (k := k.val)).2 ⟨hx, lt, by dsimp [k]; omega⟩
  obtain ⟨hl, he, hn⟩ := A.key_of_mem (A.node_fits hi hh) (A.work_sub _ _ _ hp)
  let j : Sender D := ⟨⟨p % D, hl⟩, b, k⟩
  have key : A.key j.slot = p := he
  have node : A.node (h + 1) j.slot = n := hn
  have eq : j.candidate A h s = A.key i := by
    rw [candidate, key, node, seek_cut]
    exact hk
  refine ⟨j, ?_, by rw [eq, A.decode _ hi]⟩
  rw [Selected, Enabled, key, node, eq]
  exact ⟨hp, nz, (owns_iff hp lt.le).2 rfl⟩

/-- Starting cut in the opposite sample. -/
@[expose] def seed (A : Layout D R) (h s i : ℕ) : ℕ :=
  let n := A.node (h + 1) i
  cut (A.sent h s (n.child (!(A.side h i)))) (cut (A.work (h + 1) s n) (A.key i))

theorem payload_eq (sel : j.Selected A h s) (hh : h < R) :
    seed A h s (j.candidate A h s % D) =
      cut (A.sent h s ((A.node (h + 1) j.slot).child (!j.side))) (A.key j.slot) := by
  obtain ⟨_, he, hn⟩ := destination sel hh
  obtain ⟨hp, hb⟩ := A.parent_of_node hn
  unfold seed
  dsimp only
  rw [hp, hb, he, ← (sends sel).2.1]

end Sender

end Cslib.Algorithms.Cole.Segmented
