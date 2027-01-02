/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Hybrid
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Zero
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation

/-!
# Simultaneous coupled-flow family across all bottom degrees
-/

public section

/-! One coupled-flow base family simultaneously supports all bottom degrees.
Each degree still uses its own (2w + 1)-bit encoding of that same base. -/

namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib.Logic.PL.CoupledFlow

variable {w N d s : ℕ} {I J : Type} [Fintype I] {H : I → Finset J}

open Classical in
/-- Allow a rounding loss of at most two in the effective parameter. -/
private theorem effective (d w : ℕ) :
    ∃ r : ℕ, 0 < r ∧ d ≤ r * (2 * scale w) ∧ (r = 1 ∨ scale w * r ≤ d) := by
  have sp : 0 < scale w := by unfold scale; omega
  by_cases fit : scale w ≤ d
  · have rp := Nat.div_pos fit sp
    refine ⟨d / scale w, rp, ?_, .inr (Nat.mul_div_le _ _)⟩
    refine (Nat.lt_mul_div_succ d sp).le.trans ?_
    rw [show d / scale w * (2 * scale w) = scale w * (2 * (d / scale w)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨1,by omega,by omega,.inl rfl⟩
open Classical in
private theorem unit_rate (np : 0 < N) : Real.exp (rate (max 1 w) N 1) ≤ 2 := by
  let k := max 1 w
  have low : 1 ≤ bits k * N := Nat.mul_pos (Nat.succ_pos _) np
  have le : 2 ≤ 2 * bits k * N := by rw [Nat.mul_assoc]; omega
  have h : rate k N 1 ≤ 1 / 2 := by
    refine (rate_le_prune (by unfold k; omega) np np).trans ?_
    rw [Nat.cast_one,one_pow]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast le)
  apply (Real.exp_le_exp.mpr h).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
open Classical in
private theorem all_degrees (h : Survives H d) (width : ∀ j, #(incidentAt H j) ≤ 3)
    (np : 0 < Fintype.card I) (dn : d ≤ Fintype.card I)
    {r : ℕ} (hr : 0 < r) (room : r = 1 ∨ scale w * r ≤ d) (tree : Hybrid w H ∅ ∅ s) :
    Real.exp (rate (max 1 w) (Fintype.card I) r) ≤ 2 * s := by
  rcases room with rfl | fit
  · have sp : 1 ≤ s := by
      cases tree with
      | stop done => simp at done
      | query => omega
      | send => omega
    exact (unit_rate np).trans (by exact_mod_cast (show 2 ≤ 2 * s by omega))
  have ds := (scale_min w r).trans fit
  rcases Nat.eq_zero_or_pos w with rfl | pos
  · obtain ⟨t,cost,out⟩ := tree.zero_exchange
    have big := h.exchange_size (fun j => (width j).trans (by omega))
      (show 4 * r ≤ d by omega) out
    refine le_trans (Real.exp_le_exp.mpr ?_) (big.trans (by exact_mod_cast cost))
    refine (rate_le_prune (by decide : 0 < max 1 0) np (by omega)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.mul_le_mul_right (Fintype.card I)
      (by decide : 2 ≤ 2 * bits (max 1 0))
  rw [max_eq_right pos]
  exact hybrid_exp h width pos fit (by omega) tree

open Classical in
/-- Choose the cubic exact-cover instance before choosing w.
The zero-degree case keeps the log² loss of the arbitrary-field engine. -/
theorem simultaneous (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      N₀ ≤ Fintype.card I ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧
      ∀ w : ℕ, (∃ s, Hybrid w H ∅ ∅ s) ∧
        ∀ s, Hybrid w H ∅ ∅ s →
          Real.exp ((Fintype.card I : ℝ) /
            (2 * (bits (max 1 w):ℝ) * (2 * (scale w:ℝ) * 10 ^ 9 *
              ((Nat.log 2 (Fintype.card I) : ℝ) + 2))^(max 1 w + 1))) ≤ 2 * s := by
  let d := max N₀ 1
  have dp : 0 < d := by unfold d; omega
  obtain ⟨I,J,fi,H,card,cub,nc,cg,surv,_⟩ := coupled_flow_barrier d dp
  have dn : d ≤ Fintype.card I := by omega
  have np := dp.trans_le dn
  refine ⟨I,J,fi,H,(le_max_left _ _).trans dn,cub,nc,cg,fun w =>
    ⟨hybrid_iff.mpr nc,fun s tree => ?_⟩⟩
  have row (j : J) : #(incidentAt H j) ≤ 3 := by
    rcases (incidentAt H j).eq_empty_or_nonempty with he | he
    · simp [he]
    exact (cub.2.2 _ he).le
  obtain ⟨r,hr,cap,room⟩ := effective d w
  refine le_trans (Real.exp_le_exp.mpr ?_) (all_degrees surv.survives row np dn hr room tree)
  have sp : 0 < scale w := by unfold scale; omega
  refine rate_lower np (by positivity) ?_
  have h := (size_bound dp card).trans (Nat.mul_le_mul_right _ cap)
  rw [Nat.mul_assoc r,← Nat.mul_assoc (2 * scale w)] at h
  exact_mod_cast h

end
end Cslib.Logic.PL.CoupledFlow.Majority
