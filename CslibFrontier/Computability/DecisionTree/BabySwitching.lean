/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.CanonicalTree
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Logics.Propositional.DNF.ModelCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Baby switching under independent random restrictions

After removing inconsistent terms, a nonconstant restricted DNF has a first
unfalsified term with a free variable.
Fixing any such variable to satisfy its literal preserves that first term. To undo
the change we need only specify one of its at most `w` variables. The original
weight equals `2p/(1-p)` times the new weight when `p < 1`.

## Main results

* `Cslib.Logic.PL.DNF.rpProb_nonconstant_le` bounds the probability of a nonconstant
  restriction by three times the free probability times the width.
* `Cslib.Logic.PL.CNF.rpProb_nonconstant_le` gives the same bound for CNFs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.4, p. 100 and
  Exercise 4.19, p. 110.
-/

public section

namespace Cslib.Logic.PL

open Cslib.BitString Finset Function

variable {n w : ℕ} {p : ℝ}

namespace DNF

variable {F : DNF (Fin n)}

/-- Any encoding which fixes one free variable of the first unfalsified term
and preserves that term has at most `w` preimages per output. -/
theorem card_filter_firstTerm_update_le (hw : ∀ t ∈ F, t.length ≤ w)
    {S : Finset (PartialAssignment (Fin n))}
    {e : PartialAssignment (Fin n) → PartialAssignment (Fin n)}
    (he : ∀ ρ ∈ S, ∃ t i b, F.firstTerm (e ρ) = some t ∧ i ∈ t.freeVars ρ ∧
      e ρ = update ρ i (some b)) (θ : PartialAssignment (Fin n)) :
    #{ρ ∈ S | e ρ = θ} ≤ w := by
  let t := (F.firstTerm θ).getD []
  have ht : t.length ≤ w := by
    unfold t
    cases h : F.firstTerm θ with
    | none => simp
    | some u => exact hw u (List.mem_of_find?_eq_some h)
  refine le_trans (b := #((t.map Prod.fst).toFinset.image fun i => update θ i none)) ?_
    (card_image_le.trans ((List.toFinset_card_le _).trans (by simpa using ht)))
  apply card_le_card
  intro ρ hρ
  obtain ⟨hs, rfl⟩ := mem_filter.mp hρ
  obtain ⟨u, i, b, hu, hi, heq⟩ := he ρ hs
  obtain ⟨c, hc, hfree⟩ := Term.mem_freeVars.mp hi
  refine mem_image.mpr ⟨i, List.mem_toFinset.mpr ?_, ?_⟩
  · have htu : t = u := by simp [t, hu]
    rw [htu]
    exact List.mem_map.mpr ⟨(i, c), hc, rfl⟩
  · rw [heq, update_idem, ← hfree, update_eq_self]

private theorem exists_update_of_nonconstant (hF : ∀ t ∈ F, ∃ x, t.eval x = true)
    {ρ : PartialAssignment (Fin n)} (h : ∃ x y, F.eval (ρ.fill x) ≠ F.eval (ρ.fill y)) :
    ∃ θ, ∃ t i b, F.firstTerm θ = some t ∧ i ∈ t.freeVars ρ ∧ θ = update ρ i (some b) := by
  have hq : F.queried ρ ≠ [] := by
    obtain ⟨x, y, hxy⟩ := h
    intro he
    exact hxy (by rw [eval_fill_of_queried_eq_nil he, eval_fill_of_queried_eq_nil he])
  cases ht : F.firstTerm ρ with
  | none => simp [queried, ht] at hq
  | some t =>
    have hne : t.freeVars ρ ≠ [] := by simpa [queried, ht] using hq
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    have hs := hF t (List.mem_of_find?_eq_some ht)
    obtain ⟨b, hb, -⟩ := existsUnique_firstTerm_update ht hs hi
    exact ⟨_, t, i, b, hb, hi, rfl⟩

private theorem rpProb_nonconstant_le_ratio (hw : ∀ t ∈ F, t.length ≤ w)
    (hF : ∀ t ∈ F, ∃ x, t.eval x = true) (hp : 0 ≤ p) (hp' : p < 1) :
    rpProb p {ρ | ∃ x y, F.eval (ρ.fill x) ≠ F.eval (ρ.fill y)} ≤ 2 * p / (1 - p) * w := by
  let S : Finset (PartialAssignment (Fin n)) := {ρ | ∃ x y, F.eval (ρ.fill x) ≠ F.eval (ρ.fill y)}
  have hex (ρ) (h : ρ ∈ S) := exists_update_of_nonconstant hF (mem_filter.mp h).2
  let e := fun ρ => if h : ρ ∈ S then (hex ρ h).choose else ρ
  have he (ρ) (h : ρ ∈ S) : ∃ t i b, F.firstTerm (e ρ) = some t ∧ i ∈ t.freeVars ρ ∧
      e ρ = update ρ i (some b) := by
    simp only [e, dite_eq_left h]
    exact (hex ρ h).choose_spec
  change ∑ ρ ∈ S, rpWeight p ρ ≤ _
  rw [← sum_fiberwise_of_maps_to (g := e) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ θ : PartialAssignment (Fin n), 2 * p / (1 - p) * w * rpWeight p θ := by
      refine sum_le_sum fun θ _ => ?_
      have hcard := card_filter_firstTerm_update_le hw he θ
      calc
        _ = ∑ _ρ ∈ S.filter (fun ρ => e ρ = θ), 2 * p / (1 - p) * rpWeight p θ := by
          refine sum_congr rfl fun ρ hρ => ?_
          obtain ⟨hs, rfl⟩ := mem_filter.mp hρ
          obtain ⟨t, i, b, -, hi, heq⟩ := he ρ hs
          obtain ⟨_, -, hfree⟩ := Term.mem_freeVars.mp hi
          rw [heq]
          exact rpWeight_eq_mul_update_some hp'.ne hfree b
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_right_comm (2 * p / (1 - p)), mul_comm _ (w : ℝ)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
            (mul_nonneg (div_nonneg (by linarith) (by linarith)) (rpWeight_nonneg hp hp'.le θ))
    _ = _ := by rw [← mul_sum, sum_rpWeight, mul_one]

/-- **Baby switching lemma**, DNF form, with the improved constant of Exercise 4.19.
This includes width zero and both endpoints of the probability interval. -/
theorem rpProb_nonconstant_le (hw : ∀ t ∈ F, t.length ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rpProb p {ρ | ∃ x y, F.eval (ρ.fill x) ≠ F.eval (ρ.fill y)} ≤ 3 * p * w := by
  by_cases h : p ≤ 1 / 3
  · have hs : ∀ t ∈ F.clean, ∃ x, t.eval x = true := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      simpa only [Term.eval_dedup] using
        Term.consistent_iff_exists_eval.mp (List.mem_filter.mp hu).2
    have hb := rpProb_nonconstant_le_ratio (length_le_of_mem_clean hw) hs hp (by linarith)
    simp only [eval_clean] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact (div_le_iff₀ (by linarith : 0 < 1 - p)).mpr (by nlinarith)
  by_cases hw0 : w = 0
  · subst w
    have hc (ρ : PartialAssignment (Fin n)) : F.queried ρ = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (length_queried_le hw ρ))
    simp [eval_fill_of_queried_eq_nil (hc _), rpProb]
  refine (rpProb_mono hp hp' (subset_univ _)).trans ?_
  rw [rpProb, sum_rpWeight]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw0
  nlinarith

end DNF

/-- **Baby switching lemma**, CNF form, by complementing the output. -/
theorem CNF.rpProb_nonconstant_le {G : CNF (Fin n)} (hw : ∀ c ∈ G, c.length ≤ w)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rpProb p {ρ | ∃ x y, CNF.eval (ρ.fill x) G ≠ CNF.eval (ρ.fill y) G} ≤ 3 * p * w := by
  have hneg : ∀ t ∈ G.negate, t.length ≤ w := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    simpa using hw c hc
  simpa using DNF.rpProb_nonconstant_le hneg hp hp'

end Cslib.Logic.PL
