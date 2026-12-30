/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Cross
import CslibFrontier.Computability.PRAM.TableDoubling

/-!
# Merging adjacent samples

In the opposite child the first larger key supplies both the successor
candidate and the contribution to the new rank. The predecessor candidate
is the cross cut itself. No rank array indexed by logical position is needed.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {ι : Type*} {len : ι → ℕ} {ρ : ι → ℕ → ℕ} {D R h s i w x y : ℕ}
  {A : Layout D R} {S : Image} {p q : TableTerm ι}

/-- Earlier of two successors. Zero means that the list has ended. -/
private def earlier (p q : TableTerm ι) : TableTerm ι :=
  .ite p (.ite q (.min p q) p) q

private theorem earlier_eval (hp : p.Computes len w ρ x) (hq : q.Computes len w ρ y) :
    (earlier p q).Computes len w ρ (first x y) := by
  rw [first]
  split
  · rename_i he
    exact hp.no he hq
  rename_i hx
  refine hp.yes hx ?_
  split
  · rename_i he
    exact hq.no he hp
  · rename_i hy
    exact hq.yes hy ⟨TableTerm.safe_min hp.1 hq.1, by rw [TableTerm.den_min, hp.2, hq.2]⟩

/-- The second slot in the opposite sample bracketing the new key, or zero. -/
private def ahead (A : Layout D R) (h s i : ℕ) : ℕ :=
  next (other A h s i) (cut (other A h s i) (A.key i))

/-- Read the opposite successor from the cross cut. -/
private def aheadTerm (D h i : ℕ) : TableTerm (Column R) :=
  bySide h i fun b => childNext D h i (!b) (val .cross (h + 1) i)

/-- The two parts of the new rank. -/
private def jointRank (D h i : ℕ) : TableTerm (Column R) :=
  let z := aheadTerm D h i
  .bin .add (val (.sent .rank) h i)
    (.ite z (Probe.read D (col (.sent .rank) h) z) (.lit 0))

/-- The two sets entering the merge, in the order local to this row. -/
private theorem joint (A : Layout D R) (h s i : ℕ) :
    A.work (h + 1) (s + 1) (A.node (h + 1) i) =
      A.sent h s (A.node h i) ∪ other A h s i := by
  rw [A.work_step _ _ _ (A.side h i), A.node_eq]
  rfl

private theorem separate (A : Layout D R) (hh : h < R) (hi : i < D) (s : ℕ) :
    Disjoint (A.sent h s (A.node h i)) (other A h s i) := by
  have hd := A.disjoint (A.node_fits hi hh) s (A.side h i)
  rw [A.node_eq] at hd
  exact hd

variable (W : Width D w) (G : Fixed S A) (F : Stores S .sent A fun h => A.sent h s)
  (C : S .cross (h + 1) = crosses A s (h + 1)) (hh : h < R) (hi : i < D)
  (hx : A.key i ∈ A.sent h s (A.node h i))

section
include W G F C hh hi hx

private theorem ahead_eval : Computes D R w S (aheadTerm D h i) (ahead A h s i) :=
  bySide_eval W G hh.le hi (f := fun b => childNext D h i (!b) (val .cross (h + 1) i))
    (childNext_eval W G F hh hi (readCross W C hh hi hx) (fun he => cut_mem he))

private theorem jointRank_eval :
    Computes D R w S (jointRank D h i)
      (count (A.work (h + 1) (s + 1) (A.node (h + 1) i)) (A.key i)) := by
  have z := ahead_eval W G F C hh hi hx
  let B := other A h s i
  let y := ahead A h s i
  have contrib : Computes D R w S
      (.ite (aheadTerm D h i) (Probe.read D (col (.sent .rank) h) (aheadTerm D h i)) (.lit 0))
      (if y = 0 then 0 else remaining B y) := by
    split
    · rename_i he
      exact z.no he (.lit (WordRAM.fits_zero w))
    · rename_i he
      exact z.yes he (Probe.read_eval W (Nat.zero_lt_of_lt hi)
        (F.rank ((A.node_fits hi hh).child (!(A.side h i))) (A.sent_all ..)) z
        (next_mem he).1)
  have eq : count (A.work (h + 1) (s + 1) (A.node (h + 1) i)) (A.key i) =
      count (A.sent h s (A.node h i)) (A.key i) +
        (if y = 0 then 0 else remaining B y) := by
    rw [count, ite_eq_left ((A.active_iff hi hh).2 hx), joint, count, ite_eq_left hx]
    exact remaining_merge (separate A hh hi s) hx
  have fit := W.count_fit (A.node_fits hi hh) (A.work_sub _ (s + 1) _) (A.key i)
  rw [eq] at fit ⊢
  exact (F.val W hh.le hi .rank).bin (op := .add) contrib fit

end

/-- Leaves keep their singleton list throughout. -/
@[expose] def leafTerm (p : Part) (i : ℕ) : TableTerm (Column R) :=
  match p with
  | .head => val .key 0 i
  | .rank => .lit 1
  | .back | .link => .lit 0

private theorem singleton (hx : 0 < x) :
    next {x} 0 = x ∧ count {x} x = 1 ∧ prev {x} x = 0 ∧ next {x} x = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn := (next_bound (Finset.mem_singleton_self x) hx).1.ne'
    exact Finset.mem_singleton.1 (next_mem hn).1
  · simp [count, remaining, Finset.orderedRank, Finset.filter_singleton]
  · by_contra he
    have hx' : prev {x} x = x := Finset.mem_singleton.1 (cut_mem he)
    have le : prev {x} x ≤ x - 1 := cut_le _ _
    omega
  · exact next_eq_zero_iff.2 fun _ hy => (Finset.mem_singleton.1 hy).le

include W G hi in
theorem leafTerm_eval (p : Part) (s : ℕ) :
    Computes D R w S (leafTerm p i) (working A s p 0 i) := by
  have pos := Nat.pos_of_ne_zero (A.not_zero (A.key_mem hi 0))
  obtain ⟨e, r, b, l⟩ := singleton pos
  rw [working, bank, A.work_zero hi]
  cases p <;> simp only [part, Finset.mem_singleton, ↓reduceIte, e, r, b, l]
  · exact (val_eval W S .key (Nat.zero_le R) hi).congr (by rw [G.key])
  · exact .lit W.one
  · exact .lit (WordRAM.fits_zero w)
  · exact .lit (WordRAM.fits_zero w)

/-- Merge two child samples, with zero rank and links on unused rows. -/
def joinTerm (D : ℕ) (p : Part) : ℕ → ℕ → TableTerm (Column R)
  | 0, i => leafTerm p i
  | h + 1, i =>
    let test := val (.sent .rank) h i
    let zero := TableTerm.lit 0
    match p with
    | .head => earlier (childHead D h i false) (childHead D h i true)
    | .rank => .ite test (jointRank D h i) zero
    | .back => .ite test (.max (val (.sent .back) h i) (val .cross (h + 1) i)) zero
    | .link => .ite test (earlier (val (.sent .link) h i) (aheadTerm D h i)) zero

include W G F C hh hi in
private theorem join_succ (p : Part) :
    Computes D R w S (joinTerm D p (h + 1) i) (working A (s + 1) p (h + 1) i) := by
  have test := F.val W hh.le hi .rank
  have head : Computes D R w S (joinTerm D .head (h + 1) i)
      (working A (s + 1) .head (h + 1) i) := by
    rw [working, bank, part, A.work_step _ _ _ false, next_union]
    exact earlier_eval (childHead_eval W G F hh hi false) (childHead_eval W G F hh hi true)
  by_cases hx : A.key i ∈ A.sent h s (A.node h i)
  · have live := (A.active_iff hi hh).2 hx
    have nz := count_ne_zero.2 hx
    cases p with
    | head => exact head
    | rank => exact test.yes nz (jointRank_eval W G F C hh hi hx)
    | back =>
      rw [working, bank, part, ite_eq_left live, joint,
        prev_merge (Finset.disjoint_left.1 (separate A hh hi s) hx)]
      exact test.yes nz (TableTerm.Computes.max ((F.val W hh.le hi .back).congr (ite_eq_left hx))
        (readCross W C hh hi hx))
    | link =>
      rw [working, bank, part, ite_eq_left live, joint, next_merge, cut_self hx]
      exact test.yes nz (earlier_eval ((F.val W hh.le hi .link).congr (ite_eq_left hx))
        (ahead_eval W G F C hh hi hx))
  · have dead := mt (A.active_iff hi hh).1 hx
    have hz := not_not.1 (mt count_ne_zero.1 hx)
    cases p with
    | head => exact head
    | rank | back | link =>
      simp only [working, bank, part, count, dead, ↓reduceIte]
      exact test.no hz (.lit (WordRAM.fits_zero w))

private theorem join_cost (D R h i : ℕ) (p : Part) :
    (joinTerm D p h i : TableTerm (Column R)).steps ≤ mergeSteps ∧
      (joinTerm D p h i : TableTerm (Column R)).registers ≤ mergeRegs := by
  cases h <;> cases p <;>
    simp only [joinTerm, leafTerm, TableTerm.steps, TableTerm.registers, earlier,
      TableTerm.min, TableTerm.max, childHead, jointRank, aheadTerm, bySide, childNext,
      Probe.start, Probe.read, val, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_eq_true] <;> decide

include W G F in
/-- The join reads only the cross cuts at its own height. -/
theorem joinTerm_eval (C : S .cross h = crosses A s h) (hh : h ≤ R) (hi : i < D) (p : Part) :
    Produces D R w S (joinTerm D p h i) (working A (s + 1) p h i) := by
  refine ⟨?_, join_cost D R h i p⟩
  cases h with
  | zero => exact leafTerm_eval W G hi p (s + 1)
  | succ h => exact join_succ W G F C hh hi p

end Cslib.PRAM.Segmented
