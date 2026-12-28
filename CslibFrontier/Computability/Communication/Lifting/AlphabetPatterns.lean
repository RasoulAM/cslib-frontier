/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Aligning patterns over a finite alphabet

At a single cell, several different prescriptions can only increase the
number of tables matching at least one pattern. The hybrid argument in
`bernoulli_hit_le_pattern_fraction` replaces one cell at a time by a common
Bernoulli success bit. This is the counting comparison used in the full
range argument of [DeRezendeVinyals2025, Claim 15].
-/

namespace Cslib.Communication.Lifting
open Finset Combinatorics.BernoulliSubset
noncomputable section

variable {U V I : Type} [Fintype V] [DecidableEq V] [DecidableEq U] {c : ℕ}

private theorem resample (v : V) (f : (V → Fin c) → ℝ) :
    ∑ y : V → Fin c, ∑ b : Fin c, f (Function.update y v b) =
      (c : ℝ) * ∑ y, f y := by
  let swap (p : (V → Fin c) × Fin c) := (Function.update p.1 v p.2, p.1 v)
  have inv : Function.Involutive swap := by
    intro p
    simp [swap]
  have h := Equiv.sum_comp (Function.Involutive.toPerm swap inv) (fun p => f p.1)
  simpa [Fintype.sum_prod_type, Function.Involutive.toPerm, swap, mul_sum] using h

variable (e : U ↪ V) (X : Finset I) (S : I → Finset U) (target : I → U → Fin c)

private def hits (T R : Finset U) (y : V → Fin c) :=
  ∃ x ∈ X, ∀ i ∈ S x, if i ∈ T then i ∈ R else y (e i) = target x i

open scoped Classical in
private def count (T R : Finset U) : ℝ :=
  ∑ y : V → Fin c, if hits e X S target T R y then (1 : ℝ) else 0

omit [Fintype V] in
private theorem update_hit {T R : Finset U} {i : U} (hi : i ∉ T)
    (y : V → Fin c) (x : I) (hx : x ∈ X) (b : Fin c) (ok : i ∈ S x → b = target x i)
    (hit : ∀ j ∈ S x, if j ∈ insert i T then j ∈ R else y (e j) = target x j) :
    hits e X S target T R (Function.update y (e i) b) := by
  refine ⟨x, hx, fun j hj => ?_⟩
  by_cases same : j = i
  · subst j
    simp [hi, ok hj]
  · simpa [same, Function.update_of_ne (e.injective.ne same)] using hit j hj

open scoped Classical in
omit [Fintype V] in
private theorem mix_cell {T R : Finset U} {i : U} (hi : i ∉ T) (hr : R ⊆ T)
    (y : V → Fin c) :
    ((c : ℝ) - 1) * (if hits e X S target (insert i T) R y then 1 else 0) +
      (if hits e X S target (insert i T) (insert i R) y then 1 else 0) ≤
    ∑ b : Fin c, if hits e X S target T R (Function.update y (e i) b) then (1 : ℝ) else 0 := by
  have off : i ∉ R := fun h => hi (hr h)
  by_cases no : hits e X S target (insert i T) R y
  · rw [ite_eq_left no]
    obtain ⟨x, hx, good⟩ := no
    have miss : i ∉ S x := fun h => off (by simpa using good i h)
    have all (b : Fin c) := update_hit e X S target hi y x hx b (fun h => (miss h).elim) good
    simp only [all, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    split <;> linarith
  rw [ite_eq_right no, mul_zero, zero_add]
  split
  · rename_i yes
    obtain ⟨x, hx, good⟩ := yes
    have hit := update_hit e X S target hi y x hx (target x i) (fun _ => rfl) good
    have eq : hits e X S target T R (Function.update y (e i) (target x i)) := by
      obtain ⟨u, hu, ok⟩ := hit
      refine ⟨u, hu, fun j hj => ?_⟩
      by_cases h : j = i
      · subst j
        simpa [hi] using ok i hj
      simpa [h] using ok j hj
    exact le_trans (by rw [ite_eq_left eq])
      (single_le_sum (f := fun b => if hits e X S target T R (Function.update y (e i) b)
        then (1 : ℝ) else 0) (fun _ _ => by split <;> simp) (mem_univ (target x i)))
  · exact sum_nonneg (fun _ _ => by split <;> simp)

private theorem mix_count (hc : 0 < c) {T R : Finset U} {i : U} (hi : i ∉ T) (hr : R ⊆ T) :
    (1 - 1 / (c : ℝ)) * count e X S target (insert i T) R +
      1 / (c : ℝ) * count e X S target (insert i T) (insert i R) ≤ count e X S target T R := by
  classical
  have h := sum_le_sum (s := univ) (fun y _ => mix_cell e X S target hi hr y)
  rw [sum_add_distrib, ← mul_sum, resample (e i)
    (fun z => if hits e X S target T R z then (1 : ℝ) else 0)] at h
  change ((c : ℝ) - 1) * count e X S target (insert i T) R +
    count e X S target (insert i T) (insert i R) ≤ c * count e X S target T R at h
  have pos : (0 : ℝ) < c := by exact_mod_cast hc
  field_simp
  linarith

variable [Fintype U]

open scoped Classical in
/-- For targets prescribed independently on each pattern, the number
of matching tables is at least the size of the table space times the
Bernoulli probability of containing a whole support. -/
public theorem bernoulli_hit_le_pattern_fraction (hc : 0 < c) :
    (Fintype.card (V → Fin c) : ℝ) *
      bernProb univ (1 / (c : ℝ)) (fun R => ∃ T ∈ X.image S, T ⊆ R) ≤
    #((univ : Finset (V → Fin c)).filter
      fun y => ∃ x ∈ X, ∀ i ∈ S x, y (e i) = target x i) := by
  let p := 1 / (c : ℝ)
  have h0 : 0 ≤ p := by
    unfold p
    positivity
  have h1 : p ≤ 1 := (div_le_iff₀ (by positivity : 0 < (c : ℝ))).mpr (by
    rw [one_mul]
    exact_mod_cast hc)
  have step (T : Finset U) :
      bernExpect T p (count e X S target T) ≤ count e X S target ∅ ∅ := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [bernExpect_insert hi, ← bernExpect_mul_const, ← bernExpect_mul_const,
        ← bernExpect_add]
      exact (bernExpect_le_bernExpect h0 h1 (fun _ hr => mix_count e X S target hc hi hr)).trans ih
  have full (R : Finset U) : count e X S target univ R = (Fintype.card (V → Fin c) : ℝ) *
      (if ∃ T ∈ X.image S, T ⊆ R then 1 else 0) := by
    have eq (y : V → Fin c) : hits e X S target univ R y ↔ ∃ T ∈ X.image S, T ⊆ R := by
      simp [hits, Finset.subset_iff]
    simp only [count, eq, sum_const, card_univ, nsmul_eq_mul]
  have h := step univ
  rw [funext full, bernExpect_mul_const, bernExpect_ite_eq_bernProb] at h
  convert h using 1
  simp [count, hits, sum_boole]

end
end Cslib.Communication.Lifting
