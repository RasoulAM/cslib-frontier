/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Exchange

/-!
# Cuts in the opposite sample

A transmitted key that was a pivot reads its own cut. All other transmitted
keys start at the received cut and follow at most four links.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {D R h s w i : ℕ} {A : Layout D R} {S : Image}

/-- The opposite sample for a slot at height `h`. -/
@[expose] def other (A : Layout D R) (h s i : ℕ) : Finset ℕ :=
  child A h s i (!(A.side h i))

/-- Cross cut for each new working key. -/
@[expose] def crosses (A : Layout D R) (s : ℕ) : Matrix
  | 0, _ => 0
  | h + 1, i =>
    if A.key i ∈ A.sent h s (A.node h i) then cut (other A h s i) (A.key i) else 0

/-- Recover the opposite cut starting at the payload word. -/
def crossTerm (D : ℕ) : ℕ → ℕ → TableTerm (Column R)
  | 0, _ => .lit 0
  | h + 1, i => .ite (val (.sent .rank) h i)
      (bySide h i fun b => .ite (val (.work .rank) (h + 1) i) (val (.cut (!b)) (h + 1) i)
        (walkChild D h i (!b) 4 (val .cross (h + 1) i))) (.lit 0)

theorem crossTerm_eval (W : Width D w) (H : Route.Ready S A s)
    (seed : S .cross = Route.received A s) (hh : h ≤ R) (hi : i < D) :
    Produces D R w S (crossTerm D h i) (crosses A s h i) := by
  cases h with
  | zero => exact produces_zero rfl
  | succ h =>
    refine ⟨?_, ?_⟩
    · have test := H.sent.val W (Nat.le_of_lt hh) hi .rank
      rw [crossTerm, crosses]
      split
      · rename_i hx
        apply test.yes (count_ne_zero.2 hx)
        apply bySide_eval W H.fixed (Nat.le_of_lt hh) hi
        have old := H.work.val W hh hi .rank
        by_cases mem : A.key i ∈ A.work (h + 1) s (A.node (h + 1) i)
        · apply old.yes (count_ne_zero.2 mem)
          exact (val_eval W S (.cut (!(A.side h i))) hh hi).congr
            (by rw [H.stored, cuts, ite_eq_left mem]; rfl)
        apply old.no (not_not.1 (mt count_ne_zero.1 mem))
        have hp := val_eval W S .cross hh hi
        rw [seed, Route.received, ite_eq_left ⟨hx, mem⟩] at hp
        exact (walkChild_eval W H.fixed H.sent hh hi (b := !(A.side h i)) hp
          (fun he => cut_mem he) 4).congr
          (walk_eq_cut (cut_le ..) (A.sent_gap (A.node_fits hi hh) _ _ _))
      · rename_i hx
        exact test.no (not_not.1 (mt count_ne_zero.1 hx)) (.lit (WordRAM.fits_zero w))
    · simp only [crossTerm, bySide, walkChild, childNext, childHead, Probe.start, Probe.advance,
        Probe.read, TableTerm.steps, TableTerm.registers, val, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      decide

theorem readCross (W : Width D w) (C : S .cross (h + 1) = crosses A s (h + 1))
    (hh : h < R) (hi : i < D) (hx : A.key i ∈ A.sent h s (A.node h i)) :
    Computes D R w S (val .cross (h + 1) i) (cut (other A h s i) (A.key i)) :=
  (val_eval W S _ hh hi).congr (by rw [C, crosses, ite_eq_left hx])

end Cslib.PRAM.Segmented
