/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matroid.Valuation
public import CslibFrontier.Init
public import Mathlib.Data.List.MinMax
import Mathlib.Data.Finset.Max

/-!
# Steepest ascent on valuated matroids

Starting at a supplied basis, scan feasible exchanges and take a highest-scoring
strict improvement. This is the basis version of the steepest descent algorithm
of [Murota2003], §10.1.1, p. 281, applied to negative scores.

We prove a distance bound even with ties. For each improving step and each optimal
comparison basis, we can choose another optimum strictly closer to the new basis.
Thus the initial basis cardinality suffices as fuel. Fuel counts accepted exchanges,
excluding a possible final scan. We make no running time claim.
-/

public section

namespace Cslib.Algorithms.Lean.Matroid

open Finset

variable {E Γ : Type*} [DecidableEq E] [LinearOrder Γ]

private def moves (xs : List E) (base : Finset E → Bool) (A : Finset E) :
    List (Finset E) :=
  ((xs.filter fun i => i ∈ A).flatMap fun i =>
    (xs.filter fun j => j ∉ A).map fun j => insert j (A.erase i)).filter base

/-- Perform at most the given number of steepest improving swaps. The list covers
the ground set and breaks ties by scan order. The Boolean basis test runs before
scoring. With a valid starting basis, its cardinality suffices as fuel. -/
def steepestAscent (xs : List E) (base : Finset E → Bool) (v : Finset E → Γ) :
    ℕ → Finset E → Finset E
  | 0, A => A
  | n + 1, A =>
    let X := ((A :: moves xs base A).argmax v).getD A
    if v A < v X then steepestAscent xs base v n X else A

variable {M : Matroid E} {v : Finset E → Γ} {xs : List E} {base : Finset E → Bool}
  {A B X : Finset E} {i j : E}

private theorem mem_moves (cover : ∀ e ∈ M.E, e ∈ xs)
    (test : ∀ S, base S = true ↔ M.IsBase S) (hA : M.IsBase A) :
    X ∈ moves xs base A ↔ M.IsBase X ∧ ∃ i ∈ A, ∃ j ∉ A, insert j (A.erase i) = X := by
  simp only [moves, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq, test]
  constructor
  · rintro ⟨⟨i, ⟨_, hi⟩, j, ⟨_, hj⟩, he⟩, hx⟩
    exact ⟨hx, i, hi, j, hj, he⟩
  · rintro ⟨hx, i, hi, j, hj, rfl⟩
    exact ⟨⟨i, ⟨cover i (hA.subset_ground hi), hi⟩, j,
      ⟨cover j (hx.subset_ground (mem_insert_self _ _)), hj⟩, rfl⟩, hx⟩

variable [AddCommGroup Γ] [IsOrderedAddMonoid Γ]

-- First choose an optimum omitting the outgoing element, without adding
-- any element outside A. Reversing the improving swap would lose value.
private theorem omit_outgoing (hv : IsBasisValuation M v)
    (hB : M.IsBase B) (opt : ∀ S : Finset E, M.IsBase S → v S ≤ v B)
    (hi : i ∈ A) (hj : j ∉ A) (hx : M.IsBase X) (he : insert j (A.erase i) = X)
    (gain : v A < v X)
    (best : ∀ a ∈ A, ∀ b ∉ A, M.IsBase (insert b (A.erase a) : Finset E) →
      v (insert b (A.erase a)) ≤ v X) :
    ∃ C : Finset E, M.IsBase C ∧ v C = v B ∧ i ∉ C ∧ C \ A ⊆ B \ A := by
  by_cases hiB : i ∈ B
  · have hiX : i ∉ X := by simp [← he, ne_of_mem_of_not_mem hi hj]
    obtain ⟨k, hk, hkB, hc, hz, h⟩ := hv.exchange hB hx hiB hiX
    have hle := opt _ hc
    have hge : v X ≤ v (insert i (X.erase k)) :=
      le_of_not_gt fun lt => h.not_gt (add_lt_add_of_le_of_lt hle lt)
    have hjk : j ≠ k := by
      rintro rfl
      rw [← he, erase_insert (mt mem_of_mem_erase hj), insert_erase hi] at hge
      exact gain.not_ge (he ▸ hge)
    rw [← he] at hk
    have hkA := mem_of_mem_erase ((mem_insert.mp hk).resolve_left hjk.symm)
    have heq : insert i (X.erase k) = insert j (A.erase k) := by
      rw [← he, erase_insert_of_ne hjk, insert_comm, erase_right_comm,
        insert_erase (mem_erase.mpr ⟨ne_of_mem_of_not_mem hiB hkB, hi⟩)]
    rw [heq] at hz h
    have hval := hle.eq_of_not_lt fun lt =>
      h.not_gt (add_lt_add_of_lt_of_le lt (best k hkA j hj hz))
    refine ⟨_, hc, hval, by simp [ne_of_mem_of_not_mem hiB hkB], ?_⟩
    intro a ha
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp ha).resolve_left
      (ne_of_mem_of_not_mem hkA hn).symm), hn⟩
  · exact ⟨B, hB, rfl, hiB, Subset.rfl⟩

-- Then include the incoming element in the comparison basis. Either it already
-- belongs to C or the exchange removes an element outside A.
private theorem closer_optimum (hv : IsBasisValuation M v)
    (hB : M.IsBase B) (opt : ∀ S : Finset E, M.IsBase S → v S ≤ v B)
    (hi : i ∈ A) (hj : j ∉ A) (hx : M.IsBase X) (he : insert j (A.erase i) = X)
    (gain : v A < v X)
    (best : ∀ a ∈ A, ∀ b ∉ A, M.IsBase (insert b (A.erase a) : Finset E) →
      v (insert b (A.erase a)) ≤ v X) :
    ∃ D : Finset E, M.IsBase D ∧ v D = v B ∧ (D \ X).card < (B \ A).card := by
  obtain ⟨C, hc, eq, hiC, sub⟩ := omit_outgoing hv hB opt hi hj hx he gain best
  have hjX : j ∈ X := he ▸ mem_insert_self _ _
  have outside : C \ X ⊆ B \ A := by
    intro a ha
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    refine sub (mem_sdiff.mpr ⟨ha, fun haA => hn ?_⟩)
    rw [← he]
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hiC, haA⟩)
  by_cases hjC : j ∈ C
  · refine ⟨C, hc, eq, card_lt_card ⟨outside, fun back => ?_⟩⟩
    exact (mem_sdiff.mp (back (sub (mem_sdiff.mpr ⟨hjC, hj⟩)))).2 hjX
  obtain ⟨k, hk, hkX, hz, hd, h⟩ := hv.exchange hx hc hjX hjC
  have hkA := (mem_sdiff.mp (outside (mem_sdiff.mpr ⟨hk, hkX⟩))).2
  have herase : X.erase j = A.erase i := by
    rw [← he, erase_insert (mt mem_of_mem_erase hj)]
  rw [herase] at hz h
  rw [eq] at h
  have hval := (opt _ hd).eq_of_not_lt fun lt =>
    h.not_gt (add_lt_add_of_le_of_lt (best i hi k hkA hz) lt)
  refine ⟨_, hd, hval, card_lt_card ⟨?_, fun back => ?_⟩⟩
  · intro a ha
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    exact outside (mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp ha).resolve_left
      (ne_of_mem_of_not_mem hjX hn).symm), hn⟩)
  · have hmem := (mem_sdiff.mp (back (outside (mem_sdiff.mpr ⟨hk, hkX⟩)))).1
    exact notMem_erase _ _ ((mem_insert.mp hmem).resolve_left (ne_of_mem_of_not_mem hk hjC))

/-- For any optimal comparison basis B, the number of elements of B missing
from the start suffices as fuel, even if other optima exist. For a unique optimum
this is the basis case of [Murota2003], Proposition 10.1, p. 282. -/
theorem IsBasisValuation.steepestAscent_of_distance (hv : IsBasisValuation M v)
    (cover : ∀ e ∈ M.E, e ∈ xs) (test : ∀ S, base S = true ↔ M.IsBase S)
    (hA : M.IsBase A) (hB : M.IsBase B) (opt : ∀ S : Finset E, M.IsBase S → v S ≤ v B)
    {n : ℕ} (fuel : (B \ A).card ≤ n) :
    M.IsBase (steepestAscent xs base v n A) ∧ v (steepestAscent xs base v n A) = v B := by
  induction n generalizing A B with
  | zero =>
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel))
    have he := coe_inj.mp (hB.eq_of_subset_isBase hA (coe_subset.mpr sub))
    exact ⟨hA, congrArg v he.symm⟩
  | succ n ih =>
    rw [steepestAscent]
    cases hm : (A :: moves xs base A).argmax v with
    | none => simp [List.argmax_eq_none] at hm
    | some X =>
      have best : ∀ a ∈ A, ∀ b ∉ A, M.IsBase (insert b (A.erase a) : Finset E) →
          v (insert b (A.erase a)) ≤ v X := by
        intro a ha b hb hx
        exact List.le_of_mem_argmax (List.mem_cons_of_mem _
          ((mem_moves cover test hA).mpr ⟨hx, a, ha, b, hb, rfl⟩)) hm
      dsimp only [Option.getD]
      split
      next gain =>
        have hm' := (List.mem_cons.mp (List.argmax_mem hm)).resolve_left
          (fun he => gain.ne (congrArg v he.symm))
        obtain ⟨hx, i, hi, j, hj, he⟩ := (mem_moves cover test hA).mp hm'
        obtain ⟨D, hd, eq, lt⟩ := closer_optimum hv hB opt hi hj hx he gain best
        obtain ⟨hb, hvd⟩ := ih hx hd (fun S hs => (opt S hs).trans_eq eq.symm)
          (Nat.le_of_lt_succ (lt.trans_le fuel))
        exact ⟨hb, hvd.trans eq⟩
      next stop =>
        have hmax := (hv.optimal_iff_no_improving_exchange hA).mpr
          (fun a ha b hb hx => (best a ha b hb hx).trans (le_of_not_gt stop))
        exact ⟨hA, le_antisymm (opt _ hA) (hmax _ hB)⟩

/-- From any supplied basis, at most its cardinality many improving swaps suffice
to produce a globally maximizing basis. The powerset is used only in the existence proof. -/
theorem IsBasisValuation.steepestAscent_optimal (hv : IsBasisValuation M v)
    (cover : ∀ e ∈ M.E, e ∈ xs) (test : ∀ S, base S = true ↔ M.IsBase S)
    (hA : M.IsBase A) :
    M.IsBase (steepestAscent xs base v A.card A) ∧
      ∀ S : Finset E, M.IsBase S → v S ≤ v (steepestAscent xs base v A.card A) := by
  have mem : ∀ S : Finset E, M.IsBase S →
      S ∈ xs.toFinset.powerset.filter (fun T => base T = true) := by
    intro S hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun e he =>
      List.mem_toFinset.mpr (cover e (hs.subset_ground he))), (test S).mpr hs⟩
  obtain ⟨B, hb, hmax⟩ := exists_max_image _ v ⟨A, mem A hA⟩
  have hB := (test B).mp (mem_filter.mp hb).2
  have opt : ∀ S : Finset E, M.IsBase S → v S ≤ v B := fun S hs => hmax S (mem S hs)
  have hcard : B.card = A.card := by simpa using hB.ncard_eq_ncard_of_isBase hA
  obtain ⟨hx, eq⟩ := hv.steepestAscent_of_distance cover test hA hB opt
    ((card_le_card sdiff_subset).trans_eq hcard)
  exact ⟨hx, fun S hs => (opt S hs).trans_eq eq.symm⟩

end Cslib.Algorithms.Lean.Matroid
