/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Matroid.Valuation
public import Mathlib.Order.Filter.Extr

/-!
# Tropical Plücker relations for basis valuations

In [MaclaganSturmfels2014], §4.4, (4.4.2) and Definition 4.4.1, pp. 183–184,
each quadratic tests whether the minimum of the sums of two basis costs is tied.
Negating the costs converts these min-plus coordinates to the maximizing scores
of [Murota2003], §2.4.2, (VM). We work with representatives before quotienting
by constant shifts.

We quantify over all index sets. A surviving term forces the sizes to be one
below and one above the rank. If the smaller set is contained in the larger,
the two indices simply interchange the same pair of bases. Empty supports impose
no condition. Terms containing a nonbasis are omitted, as if their cost were +∞.
-/

public section

namespace Cslib.Algorithms.Lean.Matroid

open Finset

variable {E Γ : Type*} [DecidableEq E] [AddCommGroup Γ] [LinearOrder Γ]
  {M : Matroid E} {v : Finset E → Γ}

/-- Each minimizing index of a tropical Plücker quadratic has a distinct
co-minimizer. The support requires both coordinates to be bases of the same matroid. -/
def SatisfiesTropicalPlucker (M : Matroid E) (w : Finset E → Γ) : Prop :=
  ∀ S T : Finset E,
    let support := {i | i ∈ T ∧ i ∉ S ∧ M.IsBase (insert i S : Finset E) ∧
      M.IsBase (T.erase i)}
    let cost := fun i => w (insert i S) + w (T.erase i)
    ∀ i ∈ support, IsMinOn cost support i → ∃ j ∈ support, j ≠ i ∧ cost j = cost i

omit [DecidableEq E] [AddCommGroup Γ] in
private theorem other_le {support : Set E} {cost : E → Γ}
    (tie : ∀ i ∈ support, IsMinOn cost support i → ∃ j ∈ support, j ≠ i ∧ cost j = cost i)
    {i : E} (hi : i ∈ support) : ∃ j ∈ support, j ≠ i ∧ cost j ≤ cost i := by
  by_cases hmin : IsMinOn cost support i
  · obtain ⟨j, hj, hn, he⟩ := tie i hi hmin
    exact ⟨j, hj, hn, he.le⟩
  rw [isMinOn_iff] at hmin
  push Not at hmin
  obtain ⟨j, hj, hlt⟩ := hmin
  exact ⟨j, hj, fun he => hlt.ne (congrArg cost he), hlt.le⟩

section

variable [IsOrderedAddMonoid Γ]

/-- Given a minimizing term, exchange its distinguished element across its two
bases. The new term can be no more expensive, so the minimum is attained twice. -/
theorem IsBasisValuation.tropicalPlucker (hv : IsBasisValuation M v) :
    SatisfiesTropicalPlucker M (-v) := by
  intro S T support cost i hi hmin
  obtain ⟨hiT, hiS, ha, hb⟩ := hi
  obtain ⟨j, hj, hjA, hx, hy, h⟩ :=
    hv.exchange ha hb (mem_insert_self i S) (notMem_erase i T)
  obtain ⟨hne, hjT⟩ := mem_erase.mp hj
  have hjS : j ∉ S := fun hjS => hjA (mem_insert_of_mem hjS)
  have he : insert i ((T.erase i).erase j) = T.erase j := by
    rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨hne.symm, hiT⟩)]
  rw [erase_insert hiS] at hx h
  rw [he] at hy h
  have hjs : j ∈ support := ⟨hjT, hjS, hx, hy⟩
  refine ⟨j, hjs, hne, le_antisymm ?_ (isMinOn_iff.mp hmin j hjs)⟩
  simpa only [cost, Pi.neg_apply, neg_add] using neg_le_neg h

/-- Conversely, use the quadratic indexed by removing the specified element
from the first basis and adding it to the second. A cheaper term or a distinct
tied term supplies the exchange partner. -/
theorem isBasisValuation_iff_tropicalPlucker [M.Finite] :
    IsBasisValuation M v ↔ SatisfiesTropicalPlucker M (-v) := by
  refine ⟨IsBasisValuation.tropicalPlucker, fun hp => ⟨inferInstance, ?_⟩⟩
  intro A B ha hb i hi hiB
  obtain ⟨j, ⟨hjT, hjS, hx, hy⟩, hn, h⟩ :=
    other_le (hp (A.erase i) (insert i B)) (i := i)
      ⟨mem_insert_self _ _, notMem_erase _ _,
        by simpa only [insert_erase hi] using ha, by simpa only [erase_insert hiB] using hb⟩
  refine ⟨j, (mem_insert.mp hjT).resolve_left hn, fun hj => hjS (mem_erase.mpr ⟨hn, hj⟩),
    hx, ?_, ?_⟩
  · simpa only [erase_insert_of_ne hn.symm] using hy
  simpa only [Pi.neg_apply, insert_erase hi, erase_insert hiB, erase_insert_of_ne hn.symm,
    ← neg_add, neg_le_neg_iff] using h

end

/-- On a uniform rank-two matroid the valuation axiom is exactly the four-point
inequality for distinct labels. Quantifying over all orderings says no pairing
is the unique maximum. This is the quartet condition of [MaclaganSturmfels2014],
Lemma 4.3.6, p. 173, without asserting metricity or tree realization. -/
theorem isBasisValuation_iff_fourPoint [M.Finite]
    (pairs : ∀ A : Finset E, M.IsBase A ↔ A.card = 2) :
    IsBasisValuation M v ↔ ∀ a b c d : E, [a, b, c, d].Nodup →
      v {a, b} + v {c, d} ≤ max (v {a, c} + v {b, d}) (v {a, d} + v {b, c}) := by
  constructor
  · intro hv a b c d hd
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ :
        (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by simpa using hd
    obtain ⟨j, hj, _, _, _, h⟩ := hv.exchange ((pairs _).mpr (card_pair hab))
      ((pairs _).mpr (card_pair hcd)) (mem_insert_self _ _) (by simp [hac, had])
    rw [erase_insert (by simpa using hab : a ∉ ({b} : Finset E))] at h
    rcases mem_insert.mp hj with hj | hj
    · subst j
      rw [erase_insert (by simpa using hcd : c ∉ ({d} : Finset E)), pair_comm c b] at h
      exact h.trans (by rw [add_comm]; exact le_max_right _ _)
    · have hjd := mem_singleton.mp hj
      subst j
      rw [erase_insert_of_ne hcd, erase_singleton, insert_empty_eq, pair_comm d b] at h
      exact h.trans (by rw [add_comm]; exact le_max_left _ _)
  intro four
  refine ⟨inferInstance, ?_⟩
  intro A B ha hb a haA haB
  obtain ⟨b, he⟩ := card_eq_one.mp (show (A.erase a).card = 1 by
    rw [card_erase_of_mem haA, (pairs _).mp ha])
  have hab : a ≠ b := fun h => notMem_erase a A (by rw [he, h]; exact mem_singleton_self _)
  have hA : A = {a, b} := by rw [← insert_erase haA, he]
  subst A
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp ((pairs _).mp hb)
  obtain ⟨hac, had⟩ : a ≠ c ∧ a ≠ d := by simpa using haB
  rw [he]
  by_cases hbc : b = c
  · subst c
    exact ⟨d, by simp, by simp [had.symm, hcd.symm], by simpa [pair_comm d b] using hb,
      by simpa [erase_insert_of_ne hcd] using ha, by simp [erase_insert_of_ne hcd, pair_comm d b,
        add_comm]⟩
  by_cases hbd : b = d
  · subst d
    exact ⟨c, by simp, by simp [hac.symm, hcd], hb,
      by simpa [hcd] using ha, by simp [hcd, add_comm]⟩
  rcases le_max_iff.mp (four a b c d (by simp [hab, hac, had, hbc, hbd, hcd])) with h | h
  · refine ⟨d, by simp, by simp [had.symm, Ne.symm hbd],
      (pairs _).mpr (card_pair (Ne.symm hbd)), ?_, ?_⟩
    · simpa [erase_insert_of_ne hcd] using (pairs _).mpr (card_pair hac)
    · simpa [erase_insert_of_ne hcd, pair_comm d b, add_comm] using h
  · refine ⟨c, by simp, by simp [hac.symm, Ne.symm hbc],
      (pairs _).mpr (card_pair (Ne.symm hbc)), ?_, ?_⟩
    · simpa [hcd] using (pairs _).mpr (card_pair had)
    · simpa [hcd, pair_comm c b, add_comm] using h

end Cslib.Algorithms.Lean.Matroid
