/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Computability.Communication.RealProtocol
import CslibFrontier.Computability.Communication.Lifting.SpacedRealDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Real comparison depth of Tseitin search after fixing edges

The signs of all cuts up to half the vertices give a linear functional. A supported
partition cancels in pairs except at a balanced cut. Moving an unpinned bit outside a
monomial cancels the boundary terms. Only a smaller cut on which the pinned values
already have the wrong parity can make this argument fail.

## Main results

* `Cslib.Logic.PL.ResLP.Tseitin.depth_of_pins` uses the sixteen-entry Index lifting theorem
  to give a comparison lower bound for each locally consistent pinning.
-/

open Finset Cslib.Multigraph Cslib.Communication.Lifting Cslib.Logic.PL.StabbingPlanes

noncomputable section

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : E → Sym2 V) (χ : V → Bool) (T : Finset E) (p : E → Bool)

private def sign (S : Finset V) (z : E → Bool) : ℚ :=
  if parityOn (edgeCut G S) (T.piecewise p z) = parityOn S χ then 1 else -1

private theorem flip_sum (S : Finset V) {e : E}
    (crossing : e ∈ edgeCut G S) (free : e ∉ T) (f : (E → Bool) → ℚ)
    (ignore : ∀ z, f (Function.update z e (!z e)) = f z) :
    ∑ z, sign G χ T p S z * f z = 0 := by
  refine sum_involution (fun z _ => Function.update z e (!z e)) ?_ ?_
    (fun _ _ => mem_univ _) ?_
  · intro z _
    have heq : T.piecewise p (Function.update z e (!z e)) =
        Function.update (T.piecewise p z) e (!(T.piecewise p z e)) := by
      funext i
      by_cases h : i = e
      · subst i
        simp [Finset.piecewise, free]
      · simp [Finset.piecewise, Function.update_of_ne h]
    rw [ignore]
    unfold sign
    rw [heq, parityOn_update_not crossing]
    cases parityOn (edgeCut G S) (T.piecewise p z) <;> cases parityOn S χ <;> simp
  · intro z _ _ h
    simpa using congrFun h e
  · intro z _
    simp

private theorem cancel_monomials (S : Finset V) (c : Finset E → ℚ) (d : ℕ)
    (deg : ∀ A : Finset E, d < A.card → c A = 0)
    (large : T.card + d < (edgeCut G S).card) :
    ∑ z, sign G χ T p S z * evalMultilinear c z = 0 := by
  simp only [evalMultilinear, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro A _
  by_cases h : d < A.card
  · simp [deg A h]
  have miss : ¬edgeCut G S ⊆ T ∪ A := by
    intro sub
    have := (card_le_card sub).trans (card_union_le T A)
    omega
  obtain ⟨e, he, out⟩ := not_subset.mp miss
  rw [mem_union, not_or] at out
  apply flip_sum G χ T p S he out.1
  intro z
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (show i ≠ e from fun h => out.2 (h ▸ hi))]

private theorem positive (ok : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    edgeCut G S ⊆ T → parityOn (edgeCut G S) p = parityOn S χ) :
    0 < ∑ S : Finset V, if 2 * S.card ≤ Fintype.card V then
      ∑ z, sign G χ T p S z else 0 := by
  have good (S : Finset V) (h : 2 * S.card ≤ Fintype.card V) (hs : edgeCut G S ⊆ T)
      (z : E → Bool) : sign G χ T p S z = 1 := by
    apply ite_eq_left
    refine Eq.trans (parityOn_congr ?_) (ok S h hs)
    intro e he
    simp [Finset.piecewise, hs he]
  apply sum_pos'
  · intro S _
    split
    next h =>
      by_cases sub : edgeCut G S ⊆ T
      · exact sum_nonneg fun z _ => (good S h sub z).symm ▸ (by decide : (0 : ℚ) ≤ 1)
      obtain ⟨e, he, hf⟩ := not_subset.mp sub
      have hh := flip_sum G χ T p S he hf (fun _ => 1) (fun _ => rfl)
      exact le_of_eq (by simpa using hh.symm)
    · exact le_rfl
  · refine ⟨∅, mem_univ _, ?_⟩
    rw [ite_eq_left (by simp)]
    have sub : edgeCut G ∅ ⊆ T := by simp
    exact sum_pos (fun z _ => by rw [good ∅ (by simp) sub]; decide) univ_nonempty

private theorem pair_at (v : V) (f : Finset V → ℚ)
    (step : ∀ S : Finset V, v ∉ S → f (insert v S) = -f S) : ∑ S, f S = 0 := by
  rw [← powerset_univ, ← insert_erase (mem_univ v), sum_powerset_insert (notMem_erase v univ),
    ← sum_add_distrib]
  apply sum_eq_zero
  intro S hs
  rw [step S (fun hv => notMem_erase _ _ (mem_powerset.mp hs hv)), add_neg_cancel]

private theorem supported (v : V) (c : Finset E → ℚ) (d : ℕ)
    (deg : ∀ A : Finset E, d < A.card → c A = 0)
    (support : ∀ z, parityOn (incidence G v) (T.piecewise p z) = χ v →
      evalMultilinear c z = 0)
    (big : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → Fintype.card V < 2 * (S.card + 1) →
      T.card + d < (edgeCut G S).card) :
    (∑ S : Finset V, if 2 * S.card ≤ Fintype.card V then
      ∑ z, sign G χ T p S z * evalMultilinear c z else 0) = 0 := by
  apply pair_at v
  intro S hv
  rw [card_insert_of_notMem hv]
  by_cases a : 2 * S.card ≤ Fintype.card V
  · rw [ite_eq_left a]
    split
    next h =>
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      by_cases good : parityOn (incidence G v) (T.piecewise p z) = χ v
      · simp [support z good]
      unfold sign
      rw [parityOn_edgeCut_eq_parityOn_incidence, parityOn_insert hv, parityOn_insert hv,
        parityOn_edgeCut_eq_parityOn_incidence]
      generalize parityOn (incidence G v) (T.piecewise p z) = b at *
      generalize χ v = t at *
      generalize parityOn S χ = l
      generalize parityOn S (fun u => parityOn (incidence G u) (T.piecewise p z)) = r
      cases b <;> cases t <;> cases l <;> cases r <;> simp_all
    next h =>
      rw [cancel_monomials G χ T p S c d deg (big S a (by omega)), neg_zero]
  · have b : ¬2 * (S.card + 1) ≤ Fintype.card V := by omega
    simp [a, b]

/-- Every real protocol finding an erroneous vertex after fixing a collection of edges
has linear depth if the remaining balanced cuts are large. A fully pinned small cut
must already have the required parity. -/
public theorem depth_of_pins
    (ok : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      edgeCut G S ⊆ T → parityOn (edgeCut G S) p = parityOn S χ)
    (P : RealProtocol (E → Fin 16) (E → Fin 16 → Bool) V)
    (run : ∀ x y, parityOn (incidence G (P.run x y))
      (T.piecewise p fun e => y e (x e)) ≠ χ (P.run x y)) :
    ∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧ Fintype.card V < 2 * (S.card + 1) ∧
      (edgeCut G S).card ≤ T.card + 608136 * P.depth := by
  by_contra! h
  obtain ⟨e, deg, supp, total⟩ :=
    Spaced.exists_partition_of_index16_protocol ℚ
      (fun z v => parityOn (incidence G v) (T.piecewise p z) ≠ χ v) P run
  have zero := fun v => supported G χ T p v (e v) (608136 * P.depth) (deg v)
    (fun z hz => supp z v (not_not.mpr hz)) h
  have he := sum_eq_zero (s := univ) (fun v _ => zero v)
  rw [sum_comm] at he
  apply (positive G χ T p ok).ne'
  refine Eq.trans (sum_congr rfl ?_) he
  intro S _
  split
  next _ =>
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← mul_sum, total, mul_one]
  next _ => simp

end Cslib.Logic.PL.ResLP.Tseitin
