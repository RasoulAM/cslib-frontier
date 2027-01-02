/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Entropy.Fano

/-!
# Entropy rate of the six-cycle source

Exercise 6.12 of [GuruswamiRudraSudan2025]. Given the start vertex its label is known.
Count the subsequent outputs. At the middle vertex of a run of three identical labels
the next label is forced. Elsewhere it reveals one fair bit. The middle state is updated
from the old state and the new label.
-/

public section

namespace Cslib.Probability.PMF.SixCycle

open Filter
open scoped unitInterval Topology

private noncomputable def fair : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Law of the next `n` labels, indexed by the current label and whether the vertex
is in the middle of its monochromatic run. -/
private noncomputable def outputs : (n : ℕ) → Bool → Bool → PMF (Fin n → Bool)
  | 0, _, _ => PMF.pure (fun _ => false)
  | n + 1, b, true => (outputs n b false).map (Fin.cons b)
  | n + 1, b, false =>
    (coin fair).bind fun a => (outputs n a (a == b)).map (Fin.cons a)

/-- The two neighbors of a vertex, ordered by label when they differ. -/
def neighbor (u : Fin 6) (a : Bool) : Fin 6 :=
  if a then ![5, 2, 3, 4, 5, 4] u else ![1, 0, 1, 2, 3, 0] u

/-- The ordered choices are precisely a step clockwise and a step counterclockwise. -/
theorem neighbor_spec (u : Fin 6) :
    (neighbor u false = u - 1 ∧ neighbor u true = u + 1) ∨
    (neighbor u false = u + 1 ∧ neighbor u true = u - 1) := by
  revert u
  decide

/-- The source started at vertex `u`, omitting its deterministic initial bit. -/
noncomputable def walk (n : ℕ) (u : Fin 6) :=
  outputs n (decide (3 ≤ u.val)) (decide (u = 1 ∨ u = 4))

/-- The reduced law agrees with the original six-state random walk at each step. -/
theorem walk_succ (n : ℕ) (u : Fin 6) :
    walk (n + 1) u = (coin ⟨1 / 2, by constructor <;> norm_num⟩).bind fun a =>
      (walk n (neighbor u a)).map (Fin.cons (decide (3 ≤ (neighbor u a).val))) := by
  have he (b : Bool) : outputs (n + 1) b true =
      (coin fair).bind (fun _ => (outputs n b false).map (Fin.cons b)) := by
    rw [outputs, PMF.bind_const]
  fin_cases u <;> first
    | exact (he false).trans (congrArg (coin fair).bind (funext fun a => by cases a <;> rfl))
    | exact (he true).trans (congrArg (coin fair).bind (funext fun a => by cases a <;> rfl))
    | apply congrArg (coin fair).bind
      funext a
      cases a <;> rfl

private theorem entropy_boundary (n : ℕ) (b : Bool) :
    entropy (outputs (n + 1) b false) =
      1 + (entropy (outputs n true (true == b)) + entropy (outputs n false (false == b))) / 2 := by
  let K := fun a => outputs n a (a == b)
  have h := entropy_map_of_injective ((coin fair).bind fun a => (K a).map (a, ·))
    (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).injective
  rw [entropy_bind_pair, PMF.map_bind, Fintype.sum_bool] at h
  simp only [PMF.map_comp, Function.comp_def, Fin.consEquiv_apply, K, coin_apply_toReal,
    entropy_coin, fair, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne',
    ↓reduceIte, Bool.false_eq_true] at h
  simp only [outputs, fair, one_div]
  rw [h]
  ring

private theorem entropy_bounds (n : ℕ) (b m : Bool) :
    (if m then -2 else 0 : ℝ) ≤ 3 * entropy (outputs n b m) - 2 * n ∧
    3 * entropy (outputs n b m) - 2 * n ≤ (if m then 0 else 2 : ℝ) := by
  induction n generalizing b m with
  | zero => cases m <;> norm_num [outputs]
  | succ n ih =>
    cases m
    · rw [entropy_boundary]
      have h₁ := ih true (true == b)
      have h₂ := ih false (false == b)
      cases b <;> norm_num at h₁ h₂ ⊢ <;> constructor <;> linarith
    · rw [outputs, entropy_map_of_injective _ (Fin.cons_right_injective _)]
      have h := ih b false
      norm_num at h ⊢
      constructor <;> linarith

/-- Exercise 6.12. The entropy per output converges to two thirds of a bit from every start. -/
theorem tendsto_entropy_walk (u : Fin 6) :
    Tendsto (fun n : ℕ => entropy (walk n u) / n) atTop (𝓝 (2 / 3)) := by
  have h := tendsto_const_nhds (f := atTop (α := ℕ)) (x := (2 / 3 : ℝ))
  have hz := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.sub hz)
    (by simpa using h.add hz) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn <;>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  all_goals
    have hb := entropy_bounds n (decide (3 ≤ u.val)) (decide (u = 1 ∨ u = 4))
    unfold walk
    field_simp
    split_ifs at hb <;> linarith

end Cslib.Probability.PMF.SixCycle
