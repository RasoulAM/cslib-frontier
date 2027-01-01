/-
Copyright (c) 2026-2027 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.ValPlus
public import CslibFrontier.Computability.PCP.ParallelRepetition.AnalyticalNorm.Basic
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Foundations.Analysis.UnitIntervalRatios
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur-Steurer Relaxed-Value Bounds, Tensor Multiplicativity, and General Parallel Repetition

Completes the analytical parallel repetition theorem for arbitrary finite partial-projection games
following [Dinur and Steurer][DinurSteurer2014]: correlated sampling for `0/1` partial assignments,
the relaxed-value upper bound `valPlusSq G ≤ 2 √(val G) / (1 + val G)` (giving
`valPlus G ^ 4 / 4 ≤ val G` and `valPlusSq G ≤ 1 - ε² / 8` when `val G ≤ 1 - ε`), exact tensor
multiplicativity `valPlus (G₁ ⊗ G₂) = valPlus G₁ * valPlus G₂`, general parallel repetition bounds
on `PartialProjGame.tensorPow`, partial-projection restriction (`restrict`), and bridges into
`BiRegularProjGame` (without `Sigma2Le`) and `LabelCoverRepetition.pow` (without `NoParallelEdges`).

## Main definitions

* `Cslib.PCP.ParallelRepetition.DinurSteurer.PartialProjGame`: `.tensor`, `.tensorPow`, `.restrict`,
  `.ofBiRegularProjGame`, `.ofEncodedGraph`.

## Main results

* Correlated sampling and relaxed-value bounds: `PartialProjGame.collisionValSq_ge_of_zeroOne`,
  `.valPlusSq_le_two_sqrt_collisionValSq`, `.valPlusSq_le_two_sqrt_val_div`,
  `.valPlus_pow_four_div_four_le_val`, `.valPlusSq_le_one_sub_sq_div_eight`.
* Tensor multiplicativity: `PartialProjGame.valPlusSq_tensor_eq`, `.valPlus_tensor_eq`,
  `.valPlusSq_tensorPow_eq`, `.valPlus_tensorPow_eq`.
* Parallel repetition: `PartialProjGame.val_tensorPow_le_dinurSteurer`,
  `.val_tensorPow_le_one_sub_sq`, `.val_tensorPow_le_four_mul_rpow`, plus bridges on
  `BiRegularProjGame` and `LabelCoverRepetition`.

## References

* [I. Dinur, D. Steurer, *Analytical Approach to Parallel Repetition*][DinurSteurer2014]
* Adapted from `CslibFrontier/Computability/PCP/ParallelRepetition/AnalyticalNorm/Basic.lean` in
  `https://github.com/cslib-community/cslib-frontier` (`b69bc687172540f25853e89d562cc22db51b0af2`,
  Phillipp Schoppmann and Samuel Schlesinger, Apache-2.0), adding correlated sampling, relaxed-value
  upper bounds, `valPlus` multiplicativity, general parallel repetition, and restriction/Label Cover
  bridges.
-/

public section

namespace Cslib.PCP.ParallelRepetition.DinurSteurer

open Finset Cslib.PCP.ParallelRepetition
open scoped BigOperators NNReal ENNReal

/-! ### Correlated Sampling and Relaxed-Value Upper Bounds -/

section CorrelatedSamplingAndValPlusBound

open Cslib.Probability.CorrelatedSampling Cslib.Probability.PMF

private lemma invert_cheeger_bound {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : cheegerPsi r / (2 - cheegerPsi r) ≤ δ) :
    r ≤ 2 * Real.sqrt δ / (1 + δ) := by
  have h1 := (div_le_iff₀ (by linarith [cheegerPsi_le_one r])).mp h
  rw [cheegerPsi_eq] at h1
  have hs := pow_le_pow_left₀ (by linarith)
    (show 1 - δ ≤ (1 + δ) * Real.sqrt (1 - r ^ 2) by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by nlinarith)] at hs
  have hsq : ((1 + δ) * r) ^ 2 ≤ (2 * Real.sqrt δ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hδ0]
    nlinarith
  exact (le_div_iff₀ (by linarith)).mpr
    (by linarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq])

namespace PartialProjGame

noncomputable section

variable {U V E A B : Type*}

private lemma symWeight_toOuterMeasure_collides_le [Fintype E] [Fintype A] [Fintype B] {α : Type*}
    (G : PartialProjGame U V E A B) (μ : PMF α) (assign : α → U → A) :
    ∑ p : E × E, G.symWeight p.fst p.snd * (μ.toOuterMeasure {l | G.Collides p.fst
      (assign l (G.src p.fst)) p.snd (assign l (G.src p.snd))}).toReal ≤ G.collisionValSq := by
  classical
  have hsub : ∀ l, IsSubAssign (fun u a => if a = assign l u then (1 : ℝ) else 0) := fun _ =>
    ⟨fun _ _ => by dsimp only; split_ifs <;> norm_num, fun _ => by simp⟩
  refine Eq.trans_le ?_ (tsum_toReal_mul_le_of_support μ
    (summable_toReal_mul_of_abs_le μ _ (C := 1) fun l _ =>
      (abs_of_nonneg (G.collisionNormSq_nonneg _)).trans_le <|
        (G.collisionNormSq_le_val (hsub l)).trans G.val_le_one)
    fun l _ => G.collisionNormSq_le_collisionValSq (hsub l))
  simp_rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun _ =>
    ne_top_of_le_ne_top (PMF.apply_ne_top μ _) (Set.indicator_apply_le fun _ => le_rfl),
    show ∀ (s : Set α) a, (s.indicator μ a).toReal = (μ a).toReal * if a ∈ s then 1 else 0 from
      fun s a => by by_cases h : a ∈ s <;> simp [h], ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ =>
    (summable_toReal_mul_of_abs_le μ _ (C := 1) fun _ _ => by split_ifs <;> norm_num).mul_left _]
  refine tsum_congr fun l => ?_
  rw [G.collisionNormSq_det_eq_sym (assign l) (fun _ => 1), mul_sum]
  exact sum_congr rfl fun _ _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring

/-- Correlated sampling for `0/1` partial assignments: a finite nonnegative-weighted family of
`0/1` partial assignments with active vertex masses `≤ 1` and weighted collision norm squared
`≥ 1 - γ` yields `G.collisionValSq ≥ (1 - γ) / (1 + γ)`. -/
theorem collisionValSq_ge_of_zeroOne [Fintype E] [Fintype A] [DecidableEq A] [Fintype B]
    {Ω : Type*} [Fintype Ω] (G : PartialProjGame U V E A B) {w : Ω → ℝ} {x : Ω → U → A}
    {act : Ω → U → Bool} {γ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hvtx : ∀ e : E, ∑ i, w i * (if act i (G.src e) then 1 else 0) ≤ 1)
    (hval : 1 - γ ≤
      ∑ i, w i * G.collisionNormSq (fun u a => if act i u ∧ a = x i u then 1 else 0)) :
    (1 - γ) / (1 + γ) ≤ G.collisionValSq := by
  classical
  rcases isEmpty_or_nonempty (E × A) with hEA | ⟨⟨e₀, a₀⟩⟩
  · have hle : 1 - γ ≤ 0 := by simpa [(show ∀ f, G.collisionNormSq f = 0 from
      (isEmpty_prod.mp hEA).elim (fun _ _ => by simp [collisionNormSq_eq])
        (fun _ _ => by simp [collisionNormSq_eq, op_eq]))] using hval
    exact (div_nonpos_of_nonpos_of_nonneg hle (by linarith)).trans G.collisionValSq_nonneg
  have : Nonempty E := ⟨e₀⟩
  let wN : Ω → ℝ≥0 := fun i => (w i).toNNReal
  have hwN : ∀ i, (wN i : ℝ) = w i := fun i => Real.coe_toNNReal _ (hw i)
  let R (u : U) := univ.filter (act · u = true)
  have hmem : ∀ {u j}, act j u = true → j ∈ R u := fun h => mem_filter.mpr ⟨mem_univ _, h⟩
  have hmarg : ∀ e : E, ∑ j ∈ R (G.src e), (wN j : ℝ) ≤ 1 := fun e => by
    simpa [R, sum_filter, hwN, mul_ite] using hvtx e
  let Gset (p : E × E) := univ.filter fun j => act j (G.src p.fst) = true ∧
    act j (G.src p.snd) = true ∧ G.Collides p.fst (x j (G.src p.fst)) p.snd (x j (G.src p.snd))
  let pG (p : E × E) : ℝ := ∑ j ∈ Gset p, (wN j : ℝ)
  have hpG : ∀ p, pG p ≤ 1 := fun p => (sum_le_sum_of_subset_of_nonneg
    (fun _ hj => hmem (mem_filter.mp hj).right.left) fun _ _ _ => (wN _).coe_nonneg).trans
      (hmarg p.fst)
  have havg_pG : 1 - γ ≤ ∑ p : E × E, G.symWeight p.fst p.snd * pG p := hval.trans_eq <| by
    simp_rw [G.collisionNormSq_zeroOne_eq_sym, mul_sum]
    exact sum_comm.trans <| sum_congr rfl fun p _ => by
      simp only [pG, Gset, sum_filter, hwN, mul_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp_all [mul_comm]
  have havg_le : ∑ p : E × E, G.symWeight p.fst p.snd * pG p ≤ 1 :=
    (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hpG p) (G.symWeight_nonneg _ _)).trans_eq
      (by simp [G.sum_symWeight])
  let assign (l : List Ω) (u : U) : A := ((firstIn (R u) l).map (x · u)).getD a₀
  refine (((by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith : (1 - γ) / (1 + γ) ≤
      (∑ p : E × E, G.symWeight p.fst p.snd * pG p) /
        (2 - ∑ p : E × E, G.symWeight p.fst p.snd * pG p)).trans
    (Cslib.ForMathlib.Real.div_two_sub_sum_le univ (fun p _ => G.symWeight_nonneg p.fst p.snd)
      G.sum_symWeight fun p _ => (hpG p).trans_lt one_lt_two)).trans <|
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (toOuterMeasure_weightedOrder_firstIn_ge wN (S₁ := R (G.src p.fst)) (S₂ := R (G.src p.snd))
        (hmarg p.fst) (hmarg p.snd)
        (fun _ hj => mem_inter.mpr ⟨hmem (mem_filter.mp hj).right.left,
          hmem (mem_filter.mp hj).right.right.left⟩)
        fun l c hl hc => by
          obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hc).right
          simpa [assign, firstIn_of_firstIn_union hl (hmem h1),
            firstIn_of_firstIn_union (union_comm (R (G.src p.fst)) _ ▸ hl) (hmem h2)] using h3)
      (G.symWeight_nonneg p.fst p.snd)).trans (G.symWeight_toOuterMeasure_collides_le _ assign)

/-- Relaxed-value upper bound in terms of squared collision value:
`val+(G)² ≤ 2 √(‖G‖²) / (1 + ‖G‖²)`. -/
theorem valPlusSq_le_two_sqrt_collisionValSq [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) :
    G.valPlusSq ≤ 2 * Real.sqrt G.collisionValSq / (1 + G.collisionValSq) := by
  let _ : DecidableEq A := Classical.decEq A
  rw [valPlusSq_eq]
  refine csSup_le G.valPlusSet_nonempty ?_
  rintro _ ⟨Ω, f, hf, rfl⟩
  obtain ⟨N, w, x, act, hw, hvtx, hcheeg⟩ := G.exists_zeroOne_ge_cheegerPsi hf
  have hr0 : 0 ≤ G.vecCollisionSq Ω f := by
    rw [vecCollisionSq_eq]
    exact sum_nonneg fun ω _ => mul_nonneg (Ω.weight_nonneg ω) (G.collisionNormSq_nonneg _)
  let r : ℝ := G.vecCollisionSq Ω f
  have hcor := G.collisionValSq_ge_of_zeroOne (γ := 1 - cheegerPsi r) (fun i => (hw i).le) hvtx
    (by simpa [sub_sub_cancel] using hcheeg)
  refine invert_cheeger_bound hr0 (G.vecCollisionSq_le_one hf) G.collisionValSq_nonneg
    (G.collisionValSq_le_val.trans G.val_le_one) ?_
  rwa [show (1 - (1 - cheegerPsi r)) / (1 + (1 - cheegerPsi r)) =
    cheegerPsi r / (2 - cheegerPsi r) by congr 1 <;> ring] at hcor

/-- Relaxed-value upper bound in terms of game value:
`val+(G)² ≤ 2 √val(G) / (1 + val(G))`. -/
theorem valPlusSq_le_two_sqrt_val_div [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) :
    G.valPlusSq ≤ 2 * Real.sqrt G.val / (1 + G.val) :=
  G.valPlusSq_le_two_sqrt_collisionValSq.trans
    (Cslib.ForMathlib.Real.two_sqrt_div_one_add_mono G.collisionValSq_nonneg
      G.collisionValSq_le_val G.val_le_one)

private lemma valPlusSq_le_two_sqrt_val [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) : G.valPlusSq ≤ 2 * Real.sqrt G.val :=
  G.valPlusSq_le_two_sqrt_val_div.trans
    (div_le_self (by positivity) (by linarith [G.val_nonneg]))

/-- Fourth-power upper bound on `valPlus`: `val+(G)⁴ / 4 ≤ val(G)`. -/
theorem valPlus_pow_four_div_four_le_val [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) : G.valPlus ^ 4 / 4 ≤ G.val := by
  have h := pow_le_pow_left₀ G.valPlusSq_nonneg G.valPlusSq_le_two_sqrt_val 2
  rw [mul_pow, Real.sq_sqrt G.val_nonneg, ← G.valPlus_sq] at h
  have h4 : G.valPlus ^ 4 = (G.valPlus ^ 2) ^ 2 := by ring
  linarith

/-- High-value bound on `valPlusSq`: if `val(G) ≤ 1 - ε` (`0 ≤ ε`), then
`val+(G)² ≤ 1 - ε² / 8`. -/
theorem valPlusSq_le_one_sub_sq_div_eight [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) {ε : ℝ} (hε0 : 0 ≤ ε) (hval : G.val ≤ 1 - ε) :
    G.valPlusSq ≤ 1 - ε ^ 2 / 8 := by
  have hε1 : ε ≤ 1 := by linarith [G.val_nonneg]
  refine G.valPlusSq_le_two_sqrt_val_div.trans <|
    (Cslib.ForMathlib.Real.two_sqrt_div_one_add_mono G.val_nonneg hval (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by nlinarith) (by linarith)) ?_
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hdiff : ((1 - ε ^ 2 / 8) * (1 + (1 - ε))) ^ 2 - 2 ^ 2 * (1 - ε) =
      ε ^ 3 * (1 - 3 / 16 * ε - 1 / 16 * ε ^ 2) + ε ^ 6 / 64 := by ring
  nlinarith [mul_nonneg (pow_nonneg hε0 3) (show 0 ≤ 1 - 3 / 16 * ε - 1 / 16 * ε ^ 2 by nlinarith),
    pow_nonneg hε0 6]

end

end PartialProjGame

end CorrelatedSamplingAndValPlusBound

namespace PartialProjGame

noncomputable section

/-! ### Tensor Product and Iterated Power -/

section TensorDefs

variable {U V E A B U₂ V₂ E₂ A₂ B₂ : Type*}

/-- Tensor product of two partial-projection games. -/
@[expose] def tensor (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) :
    PartialProjGame (U × U₂) (V × V₂) (E × E₂) (A × A₂) (B × B₂) where
  src e := (G.src e.fst, G₂.src e.snd)
  dst e := (G.dst e.fst, G₂.dst e.snd)
  π e a :=
    match G.π e.fst a.fst, G₂.π e.snd a.snd with
    | some b₁, some b₂ => some (b₁, b₂)
    | _, _ => none

/-- Left endpoint of a tensor-product edge. -/
@[simp, scoped grind =]
theorem tensor_src (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂)
    (e : E × E₂) : (G.tensor G₂).src e = (G.src e.fst, G₂.src e.snd) := rfl

/-- Right endpoint of a tensor-product edge. -/
@[simp, scoped grind =]
theorem tensor_dst (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂)
    (e : E × E₂) : (G.tensor G₂).dst e = (G.dst e.fst, G₂.dst e.snd) := rfl

/-- Acceptance characterization for a tensor-product edge. -/
@[simp, scoped grind =]
theorem tensor_π_eq_some_iff (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂)
    (e : E × E₂) (a : A × A₂) (b : B × B₂) :
    (G.tensor G₂).π e a = some b ↔
      G.π e.fst a.fst = some b.fst ∧ G₂.π e.snd a.snd = some b.snd := by
  cases h1 : G.π e.fst a.fst <;> cases h2 : G₂.π e.snd a.snd <;>
    simp [tensor, h1, h2, Prod.ext_iff]

/-- `(r + 1)`-fold tensor power of a partial-projection game. -/
@[expose] def tensorPow (G : PartialProjGame U V E A B) :
    (r : ℕ) → PartialProjGame (PowT U r) (PowT V r) (PowT E r) (PowT A r) (PowT B r)
  | 0 => G
  | r + 1 => G.tensor (G.tensorPow r)

/-- Zero-th tensor power (1-fold) is `G` itself. -/
@[simp, scoped grind =]
theorem tensorPow_zero (G : PartialProjGame U V E A B) : G.tensorPow 0 = G := rfl

/-- Successor tensor power is `G.tensor (G.tensorPow r)`. -/
@[simp, scoped grind =]
theorem tensorPow_succ (G : PartialProjGame U V E A B) (r : ℕ) :
    G.tensorPow (r + 1) = G.tensor (G.tensorPow r) := rfl

/-- Right degree in a tensor product multiplies. -/
@[simp, scoped grind =]
theorem degR_tensor [Fintype E] [Fintype E₂] (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) (v : V × V₂) :
    (G.tensor G₂).degR v = G.degR v.fst * G₂.degR v.snd := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq V₂ := Classical.decEq V₂
  rw [degR_eq, degR_eq, degR_eq, ← card_product]
  congr 1
  ext ⟨e₁, e₂⟩
  simp [tensor, Prod.ext_iff]

end TensorDefs

/-! ### Exact Tensor Multiplicativity -/

section Multiplicativity

variable {U V E A B U₂ V₂ E₂ A₂ B₂ : Type*}

/-- Operator factorization `(G₁ ⊗ G₂) g = (G₁ ⊗ Id) ((Id ⊗ G₂) g)`. -/
theorem op_tensor_eq_iterated [Fintype E] [Fintype A] [Fintype E₂] [Fintype A₂]
    (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂)
    (g : U × U₂ → A × A₂ → ℝ) (v₁ : V) (v₂ : V₂) (b₁ : B) (b₂ : B₂) :
    (G.tensor G₂).op g (v₁, v₂) (b₁, b₂) =
      G.op (fun u₁ a₁ => G₂.op (fun u₂ a₂ => g (u₁, u₂) (a₁, a₂)) v₂ b₂) v₁ b₁ := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq V₂ := Classical.decEq V₂
  let _ : DecidableEq B := Classical.decEq B
  let _ : DecidableEq B₂ := Classical.decEq B₂
  have hfilt : (univ.filter fun e : E × E₂ => (G.tensor G₂).dst e = (v₁, v₂)) =
      (univ.filter (G.dst · = v₁)) ×ˢ (univ.filter (G₂.dst · = v₂)) := by
    ext ⟨_, _⟩
    simp [tensor, Prod.ext_iff]
  simp only [op_eq, degR_tensor, hfilt, sum_product, tensor_src, Fintype.sum_prod_type,
    tensor_π_eq_some_iff, Nat.cast_mul, mul_comm (G.degR v₁ : ℝ), ← div_div]
  congr 1
  simp_rw [show ∀ e₁ a₁, (if G.π e₁ a₁ = some b₁ then
      (∑ e₂ ∈ univ.filter (G₂.dst · = v₂), ∑ a₂ : A₂,
        if G₂.π e₂ a₂ = some b₂ then g (G.src e₁, G₂.src e₂) (a₁, a₂) else 0) / G₂.degR v₂
      else 0) =
      (∑ e₂ ∈ univ.filter (G₂.dst · = v₂), ∑ a₂ : A₂,
        if G.π e₁ a₁ = some b₁ ∧ G₂.π e₂ a₂ = some b₂ then
          g (G.src e₁, G₂.src e₂) (a₁, a₂) else 0) / G₂.degR v₂ from fun e₁ a₁ => by
    by_cases h : G.π e₁ a₁ = some b₁ <;> simp [h], ← sum_div]
  exact congrArg (· / _) (sum_congr rfl fun _ _ => sum_comm)

/-- Operator product identity `(G₁ ⊗ G₂)(f₁ ⊗ f₂) = (G₁ f₁) ⊗ (G₂ f₂)`. -/
theorem op_tensor_mul [Fintype E] [Fintype A] [Fintype E₂] [Fintype A₂]
    (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂)
    (f₁ : U → A → ℝ) (f₂ : U₂ → A₂ → ℝ) (v₁ : V) (v₂ : V₂) (b₁ : B) (b₂ : B₂) :
    (G.tensor G₂).op (fun u a => f₁ u.fst a.fst * f₂ u.snd a.snd) (v₁, v₂) (b₁, b₂) =
      G.op f₁ v₁ b₁ * G₂.op f₂ v₂ b₂ := by
  rw [op_tensor_eq_iterated]
  simp_rw [G₂.op_smul, mul_comm _ (G₂.op f₂ v₂ b₂), G.op_smul]

private lemma image_tensor_dst [Fintype E] [Fintype E₂] [DecidableEq V] [DecidableEq V₂]
    (G : PartialProjGame U V E A B) (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) :
    univ.image (G.tensor G₂).dst = (univ.image G.dst) ×ˢ (univ.image G₂.dst) := by
  ext ⟨v₁, v₂⟩
  simp [tensor_dst, Prod.ext_iff]

variable [Fintype E] [Fintype A] [Fintype B] [Fintype E₂] [Fintype A₂] [Fintype B₂]

private lemma collisionNormSq_tensor_eq_weighted [DecidableEq V₂] (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) (g : U × U₂ → A × A₂ → ℝ) :
    (G.tensor G₂).collisionNormSq g =
      ∑ x : {v₂ // v₂ ∈ univ.image G₂.dst} × B₂, ((G₂.degR x.fst.val : ℝ) / Fintype.card E₂) *
        G.collisionNormSq
          (fun u₁ a₁ => G₂.op (fun u₂ a₂ => g (u₁, u₂) (a₁, a₂)) x.fst.val x.snd) := by
  let _ : DecidableEq V := Classical.decEq V
  simp only [collisionNormSq_eq, image_tensor_dst, sum_product, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, degR_tensor, op_tensor_eq_iterated, div_mul_div_comm,
    ← sum_div, mul_comm (Fintype.card E₂ : ℝ)]
  refine congrArg (· / _) ?_
  simp_rw [mul_sum]
  rw [sum_comm, ← Finset.sum_coe_sort (univ.image G₂.dst)]
  exact sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans <| sum_comm.trans <|
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma valPlusSq_tensor_le (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).valPlusSq ≤ G.valPlusSq * G₂.valPlusSq := by
  let _ : DecidableEq V₂ := Classical.decEq V₂
  rw [valPlusSq_eq]
  refine csSup_le (G.tensor G₂).valPlusSet_nonempty fun _ ⟨Ω, g, hg, hr⟩ => hr ▸ ?_
  let ι := Fin Ω.size × {v₂ // v₂ ∈ univ.image G₂.dst} × B₂
  let w : ι → ℝ := fun t => Ω.weight t.fst * ((G₂.degR t.snd.fst.val : ℝ) / Fintype.card E₂)
  let h : ι → U → A → ℝ :=
    fun t u₁ a₁ => G₂.op (fun u₂ a₂ => g t.fst (u₁, u₂) (a₁, a₂)) t.snd.fst.val t.snd.snd
  have hvtx : ∀ u₁ : U, ∑ t : ι, w t * (∑ a₁ : A, h t u₁ a₁) ^ 2 ≤ G₂.valPlusSq := fun u₁ => by
    let g₁ : Fin Ω.size → U₂ → A₂ → ℝ := fun ω u₂ a₂ => ∑ a₁ : A, g ω (u₁, u₂) (a₁, a₂)
    refine Eq.trans_le ?_ (G₂.vecCollisionSq_le_valPlusSq (Ω := Ω) (f := g₁)
      ⟨fun ω u₂ a₂ => sum_nonneg fun a₁ _ => hg.left ω (u₁, u₂) (a₁, a₂), fun u₂ => by
        simpa only [vecVertexNormSq_eq, g₁, Fintype.sum_prod_type,
          sum_comm (s := (univ : Finset A))] using hg.right (u₁, u₂)⟩)
    simp only [vecCollisionSq_eq, collisionNormSq_eq, ι, Fintype.sum_prod_type, w, h]
    refine sum_congr rfl fun ω _ => ?_
    simp_rw [show ∀ (v₂ : V₂) b₂, Ω.weight ω * ((G₂.degR v₂ : ℝ) / Fintype.card E₂) *
        (∑ a₁ : A, G₂.op (fun u₂ a₂ => g ω (u₁, u₂) (a₁, a₂)) v₂ b₂) ^ 2 =
        (Ω.weight ω * ((G₂.degR v₂ : ℝ) * G₂.op (g₁ ω) v₂ b₂ ^ 2)) / Fintype.card E₂ from
      fun _ _ => by rw [← G₂.op_sum univ (fun a₁ u₂ a₂ => g ω (u₁, u₂) (a₁, a₂))]; dsimp [g₁]; ring,
      ← sum_div, ← mul_sum, ← mul_div_assoc]
    rw [← Finset.sum_coe_sort (univ.image G₂.dst)]
  have hrew : (G.tensor G₂).vecCollisionSq Ω g = ∑ t : ι, w t * G.collisionNormSq (h t) := by
    simp only [vecCollisionSq_eq, G.collisionNormSq_tensor_eq_weighted G₂, ι, Fintype.sum_prod_type,
      w, h, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact hrew ▸ G.weighted_sum_collisionNormSq_le
    (fun t => mul_nonneg (Ω.weight_nonneg t.fst) (by positivity))
    (fun t u₁ a₁ => G₂.op_nonneg (fun u₂ a₂ => hg.left t.fst (u₁, u₂) (a₁, a₂))
      t.snd.fst.val t.snd.snd) hvtx

/-- Multiplicativity of `collisionNormSq` on product assignments `f₁ ⊗ f₂`. -/
theorem collisionNormSq_tensor_mul (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) (f₁ : U → A → ℝ) (f₂ : U₂ → A₂ → ℝ) :
    (G.tensor G₂).collisionNormSq (fun u a => f₁ u.fst a.fst * f₂ u.snd a.snd) =
      G.collisionNormSq f₁ * G₂.collisionNormSq f₂ := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq V₂ := Classical.decEq V₂
  rw [collisionNormSq_eq, collisionNormSq_eq, collisionNormSq_eq, image_tensor_dst, sum_product,
    Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  refine congrArg (· / _) ?_
  simp only [degR_tensor, Fintype.sum_prod_type, op_tensor_mul, mul_pow, Nat.cast_mul]
  rw [sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [← mul_sum, ← sum_mul]
  ring

private lemma valPlusSet_mul_mem (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ G.valPlusSet)
    (hr₂ : r₂ ∈ G₂.valPlusSet) : r₁ * r₂ ∈ (G.tensor G₂).valPlusSet := by
  obtain ⟨Ω₁, f₁, hf₁, rfl⟩ := hr₁
  obtain ⟨Ω₂, f₂, hf₂, rfl⟩ := hr₂
  let f : Fin (Ω₁.prod Ω₂).size → U × U₂ → A × A₂ → ℝ := fun ω u a =>
    f₁ ((Ω₁.prodEquiv Ω₂).symm ω).fst u.fst a.fst * f₂ ((Ω₁.prodEquiv Ω₂).symm ω).snd u.snd a.snd
  have hprod (X : Fin Ω₁.size → ℝ) (Y : Fin Ω₂.size → ℝ) :
      ∑ ω₁, Ω₁.weight ω₁ * ∑ ω₂, Ω₂.weight ω₂ * (X ω₁ * Y ω₂) =
        (∑ ω₁, Ω₁.weight ω₁ * X ω₁) * (∑ ω₂, Ω₂.weight ω₂ * Y ω₂) := by
    simp_rw [← mul_left_comm (X _), ← mul_sum, ← mul_assoc, ← sum_mul]
  refine ⟨Ω₁.prod Ω₂, f, ⟨fun _ _ _ => mul_nonneg (hf₁.left _ _ _) (hf₂.left _ _ _),
    fun ⟨u₁, u₂⟩ => ?_⟩, ?_⟩
  · simp only [vecVertexNormSq_eq, Ω₁.sum_prod_weight_mul Ω₂, f, Equiv.symm_apply_apply,
      Fintype.sum_prod_type, ← mul_sum, ← sum_mul, mul_pow]
    rw [hprod, ← vecVertexNormSq_eq, ← vecVertexNormSq_eq]
    exact (mul_le_mul (hf₁.right u₁) (hf₂.right u₂) ((vecVertexNormSq_eq Ω₂ f₂ u₂).symm ▸
      sum_nonneg fun _ _ => mul_nonneg (Ω₂.weight_nonneg _) (sq_nonneg _)) zero_le_one).trans_eq
      (mul_one 1)
  · simp only [vecCollisionSq_eq, Ω₁.sum_prod_weight_mul Ω₂, f, Equiv.symm_apply_apply,
      G.collisionNormSq_tensor_mul G₂]
    exact (hprod _ _).symm

private lemma valPlusSq_tensor_ge (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) :
    G.valPlusSq * G₂.valPlusSq ≤ (G.tensor G₂).valPlusSq := by
  have h1 : ∀ r₂ ∈ G₂.valPlusSet, G.valPlusSq * r₂ ≤ (G.tensor G₂).valPlusSq := fun r₂ hr₂ => by
    obtain ⟨Ω₂, f₂, hf₂, rfl⟩ := hr₂
    rcases (G₂.vecCollisionSq_eq Ω₂ f₂ ▸ sum_nonneg fun ω _ =>
      mul_nonneg (Ω₂.weight_nonneg ω) (G₂.collisionNormSq_nonneg (f₂ ω))).eq_or_lt with h0 | hpos
    · simpa [← h0] using (G.tensor G₂).valPlusSq_nonneg
    · rw [← le_div_iff₀ hpos, valPlusSq_eq]
      exact csSup_le G.valPlusSet_nonempty fun r₁ hr₁ => (le_div_iff₀ hpos).mpr <|
        (G.tensor G₂).valPlusSq_eq ▸ le_csSup (G.tensor G₂).bddAbove_valPlusSet
          (G.valPlusSet_mul_mem G₂ hr₁ ⟨Ω₂, f₂, hf₂, rfl⟩)
  rcases G.valPlusSq_nonneg.eq_or_lt with h0 | hpos
  · simpa [← h0] using (G.tensor G₂).valPlusSq_nonneg
  · rw [mul_comm, ← le_div_iff₀ hpos, valPlusSq_eq]
    exact csSup_le G₂.valPlusSet_nonempty fun r₂ hr₂ =>
      (le_div_iff₀ hpos).mpr (mul_comm G.valPlusSq r₂ ▸ h1 r₂ hr₂)

/-- **Exact tensor multiplicativity (squared)**:
`val+(G₁ ⊗ G₂)² = val+(G₁)² · val+(G₂)²`. -/
@[simp, scoped grind =]
theorem valPlusSq_tensor_eq (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).valPlusSq = G.valPlusSq * G₂.valPlusSq :=
  le_antisymm (G.valPlusSq_tensor_le G₂) (G.valPlusSq_tensor_ge G₂)

/-- **Exact tensor multiplicativity**:
`val+(G₁ ⊗ G₂) = val+(G₁) · val+(G₂)`. -/
@[simp, scoped grind =]
theorem valPlus_tensor_eq (G : PartialProjGame U V E A B)
    (G₂ : PartialProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).valPlus = G.valPlus * G₂.valPlus := by
  rw [valPlus_eq, valPlus_eq, valPlus_eq, valPlusSq_tensor_eq, Real.sqrt_mul G.valPlusSq_nonneg]

/-- Exact multiplicativity of `valPlusSq` on `(r + 1)`-fold tensor powers. -/
@[simp, scoped grind =]
theorem valPlusSq_tensorPow_eq (G : PartialProjGame U V E A B) (r : ℕ) :
    (G.tensorPow r).valPlusSq = G.valPlusSq ^ (r + 1) := by
  induction r with
  | zero => simp [tensorPow]
  | succ k ih => rw [tensorPow_succ, valPlusSq_tensor_eq, ih, ← pow_succ']

/-- Exact multiplicativity of `valPlus` on `(r + 1)`-fold tensor powers. -/
@[simp, scoped grind =]
theorem valPlus_tensorPow_eq (G : PartialProjGame U V E A B) (r : ℕ) :
    (G.tensorPow r).valPlus = G.valPlus ^ (r + 1) := by
  induction r with
  | zero => simp [tensorPow]
  | succ k ih => rw [tensorPow_succ, valPlus_tensor_eq, ih, ← pow_succ']

end Multiplicativity

/-! ### General Parallel Repetition Bounds -/

section ParallelRepetition

variable {U V E A B : Type*} [Fintype E] [Finite A] [Finite B]

private lemma val_tensorPow_le_rpow_half_of_valPlusSq_le (G : PartialProjGame U V E A B)
    {b : ℝ} (hb : 0 ≤ b) (r : ℕ) (h : let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B;
      G.valPlusSq ≤ b) :
    (G.tensorPow r).val ≤ b ^ (((r + 1 : ℕ) : ℝ) / 2) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hsq : (G.tensorPow r).val ^ 2 ≤ b ^ (r + 1) := by
    calc (G.tensorPow r).val ^ 2
        ≤ (G.tensorPow r).valPlusSq := by
          rw [← (G.tensorPow r).valPlus_sq]
          exact pow_le_pow_left₀ (G.tensorPow r).val_nonneg (G.tensorPow r).val_le_valPlus 2
      _ = G.valPlusSq ^ (r + 1) := G.valPlusSq_tensorPow_eq r
      _ ≤ b ^ (r + 1) := pow_le_pow_left₀ G.valPlusSq_nonneg h (r + 1)
  refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast b (r + 1), ← Real.rpow_mul hb]
  ring_nf

/-- **Dinur-Steurer analytical parallel repetition**: for any finite partial-projection game `G`
with `val(G) ≤ ρ ≤ 1`, `val(G^{⊗(r + 1)}) ≤ (2 √ρ / (1 + ρ))^{(r + 1) / 2}`. -/
theorem val_tensorPow_le_dinurSteurer (G : PartialProjGame U V E A B) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (hval : G.val ≤ ρ) (r : ℕ) :
    (G.tensorPow r).val ≤ (2 * Real.sqrt ρ / (1 + ρ)) ^ (((r + 1 : ℕ) : ℝ) / 2) := by
  have hρ0 : 0 ≤ ρ := G.val_nonneg.trans hval
  exact G.val_tensorPow_le_rpow_half_of_valPlusSq_le (by positivity) r <| by
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite B
    exact G.valPlusSq_le_two_sqrt_val_div.trans
      (Cslib.ForMathlib.Real.two_sqrt_div_one_add_mono G.val_nonneg hval hρ1)

/-- High-value parallel repetition decay: for any finite partial-projection game `G` with
`val(G) ≤ 1 - ε` (`0 ≤ ε`), `val(G^{⊗(r + 1)}) ≤ (1 - ε² / 16)^{r + 1}`. -/
theorem val_tensorPow_le_one_sub_sq (G : PartialProjGame U V E A B) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hval : G.val ≤ 1 - ε) (r : ℕ) :
    (G.tensorPow r).val ≤ (1 - ε ^ 2 / 16) ^ (r + 1) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hε1 : ε ≤ 1 := by linarith [G.val_nonneg]
  have hvp : G.valPlus ≤ 1 - ε ^ 2 / 16 := by
    rw [valPlus_eq]
    exact Real.sqrt_le_iff.mpr ⟨by nlinarith, by
      have h8 := G.valPlusSq_le_one_sub_sq_div_eight hε0 hval
      nlinarith [sq_nonneg (ε ^ 2 / 16)]⟩
  exact ((G.tensorPow r).val_le_valPlus.trans_eq (G.valPlus_tensorPow_eq r)).trans
    (pow_le_pow_left₀ G.valPlus_nonneg hvp (r + 1))

/-- Small-value parallel repetition decay: for any finite partial-projection game `G` with
`val(G) ≤ ρ`, `val(G^{⊗(r + 1)}) ≤ (4 ρ)^{(r + 1) / 4}`. -/
theorem val_tensorPow_le_four_mul_rpow (G : PartialProjGame U V E A B) {ρ : ℝ}
    (hval : G.val ≤ ρ) (r : ℕ) :
    (G.tensorPow r).val ≤ (4 * ρ) ^ (((r + 1 : ℕ) : ℝ) / 4) := by
  have hρ0 : 0 ≤ ρ := G.val_nonneg.trans hval
  refine (G.val_tensorPow_le_rpow_half_of_valPlusSq_le (b := 2 * Real.sqrt ρ) (by positivity) r (by
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite B
    exact G.valPlusSq_le_two_sqrt_val.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hval) zero_le_two))).trans_eq ?_
  rw [show 2 * Real.sqrt ρ = (4 * ρ) ^ ((1 : ℝ) / 2) by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]],
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

end ParallelRepetition

/-! ### Partial-Projection Restriction and Lift Bridges -/

section Bridges

variable {U V E A B : Type*}

/-- Partial-projection restriction of `G` retaining only `(e, a)` where `keep e a = true`. -/
@[expose] def restrict (G : PartialProjGame U V E A B) (keep : E → A → Bool) :
    PartialProjGame U V E A B where
  src := G.src
  dst := G.dst
  π e a := if keep e a then G.π e a else none

/-- Every partial-projection restriction is a sub-projection of the original game. -/
theorem isSubProj_restrict (G : PartialProjGame U V E A B) (keep : E → A → Bool) :
    IsSubProj (G.restrict keep) G :=
  ⟨rfl, rfl, fun _ _ _ h => by simp only [restrict] at h; split_ifs at h; exact h⟩

/-- Restriction cannot increase `val`. -/
theorem val_restrict_le [Fintype E] (G : PartialProjGame U V E A B) (keep : E → A → Bool) :
    (G.restrict keep).val ≤ G.val := val_mono_of_isSubProj (G.isSubProj_restrict keep)

/-- Restriction cannot increase `valPlus`. -/
theorem valPlus_restrict_le [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    (keep : E → A → Bool) : (G.restrict keep).valPlus ≤ G.valPlus :=
  valPlus_mono_of_isSubProj (G.isSubProj_restrict keep)

/-- Small-value parallel repetition bound directly on a restriction `G.restrict keep`. -/
theorem val_restrict_tensorPow_le_four_mul_rpow [Fintype E] [Finite A] [Finite B]
    (G : PartialProjGame U V E A B) (keep : E → A → Bool) {ρ : ℝ}
    (hval : G.val ≤ ρ) (r : ℕ) :
    ((G.restrict keep).tensorPow r).val ≤ (4 * ρ) ^ (((r + 1 : ℕ) : ℝ) / 4) :=
  (G.restrict keep).val_tensorPow_le_four_mul_rpow ((G.val_restrict_le keep).trans hval) r

/-- Canonical lift of a `BiRegularProjGame` into `PartialProjGame`. -/
@[expose] def ofBiRegularProjGame [Fintype E] [DecidableEq U] [DecidableEq V]
    (G : BiRegularProjGame U V E A B) : PartialProjGame U V E A B where
  src := G.src
  dst := G.dst
  π e a := some (G.π e a)

/-- Lifting commutes with `tensor`. -/
@[simp, scoped grind =]
theorem ofBiRegularProjGame_tensor {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype E] [DecidableEq U]
    [DecidableEq V] [Fintype E₂] [DecidableEq U₂] [DecidableEq V₂]
    (G : BiRegularProjGame U V E A B) (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    ofBiRegularProjGame (G.tensor G₂) =
      (ofBiRegularProjGame G).tensor (ofBiRegularProjGame G₂) := rfl

/-- Lifting commutes with `tensorPow`. -/
@[simp, scoped grind =]
theorem ofBiRegularProjGame_tensorPow [Fintype E] [DecidableEq U] [DecidableEq V]
    (G : BiRegularProjGame U V E A B) (r : ℕ) :
    ofBiRegularProjGame (G.tensorPow r) = (ofBiRegularProjGame G).tensorPow r := by
  induction r with
  | zero => rfl
  | succ k ih => rw [BiRegularProjGame.tensorPow, tensorPow_succ, ofBiRegularProjGame_tensor, ih]

/-- `ofBiRegularProjGame` preserves game value `1 - unsatVal`. -/
theorem val_ofBiRegularProjGame_eq [Fintype E] [DecidableEq U] [DecidableEq V] [Nonempty U]
    (G : BiRegularProjGame U V E A B) :
    (ofBiRegularProjGame G).val = 1 - G.toConstraintGraph.unsatVal := by
  let _ : DecidableEq B := Classical.decEq B
  rcases isEmpty_or_nonempty A with _ | _
  · obtain ⟨u₀⟩ := ‹Nonempty U›
    have : IsEmpty (U → A) := ⟨fun f => IsEmpty.false (f u₀)⟩
    have : IsEmpty ((U ⊕ V) → A × B) := ⟨fun σ => IsEmpty.false (σ (Sum.inl u₀)).1⟩
    rw [G.toConstraintGraph.unsatVal_eq_one_of_isEmpty, sub_self, val_eq]
    simp
  refine le_antisymm ?_ ?_
  · rw [val_eq]
    refine Real.sSup_le ?_ (sub_nonneg.mpr G.toConstraintGraph.unsatVal_le_one)
    rintro _ ⟨f, g, rfl⟩
    simpa [satFrac_eq, ofBiRegularProjGame] using G.satFrac_le_one_sub_unsatVal f g
  · obtain ⟨f, g, hfg⟩ := G.exists_satFrac_eq_one_sub_unsatVal
    rw [← hfg]
    simpa [satFrac_eq, ofBiRegularProjGame] using (ofBiRegularProjGame G).satFrac_le_val f g

/-- Canonical lift of an encoded Label Cover instance `Graph (β → γ)` with endpoint bound `N`
into `PartialProjGame`. -/
@[expose] def ofEncodedGraph {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) (N : ℕ)
    (hN : ∀ d ∈ g.edges, d.src < N ∧ d.dst < N) :
    PartialProjGame (Fin N) (Fin N) (Fin g.edges.length) β γ where
  src i := ⟨(g.edges.get i).src, (hN _ (List.get_mem _ _)).left⟩
  dst i := ⟨(g.edges.get i).dst, (hN _ (List.get_mem _ _)).right⟩
  π i a := some ((g.edges.get i).constraint a)

end Bridges

end

end PartialProjGame

end Cslib.PCP.ParallelRepetition.DinurSteurer

/-! ### Direct Bridges on `BiRegularProjGame` (No Spectral Expansion Required) -/

namespace Cslib.PCP.ParallelRepetition.BiRegularProjGame

open Cslib.PCP.ParallelRepetition.DinurSteurer

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V] [Finite A] [Finite B]

omit [Finite A] [Finite B] in
private lemma one_sub_unsatVal_tensorPow_le_of_val (G : BiRegularProjGame U V E A B) (r : ℕ)
    {B₀ : ℝ} (hemp : G.toConstraintGraph.unsatVal = 0 → 1 ≤ B₀)
    (h : Nonempty U → ((PartialProjGame.ofBiRegularProjGame G).tensorPow r).val ≤ B₀) :
    1 - (G.tensorPow r).toConstraintGraph.unsatVal ≤ B₀ := by
  rcases isEmpty_or_nonempty U with _ | hU
  · have : IsEmpty E := ⟨fun e => IsEmpty.false (G.src e)⟩
    have : IsEmpty V := ⟨fun v => by
      obtain ⟨e, _⟩ := Finset.card_pos.mp (G.reg.2 v ▸ G.hpos.2)
      exact IsEmpty.false (G.src e)⟩
    have : Nonempty ((U ⊕ V) → A × B) := ⟨fun x => x.elim isEmptyElim isEmptyElim⟩
    linarith [hemp G.toConstraintGraph.unsatVal_of_isEmpty,
      (G.tensorPow r).toConstraintGraph.unsatVal_nonneg]
  · rw [← PartialProjGame.val_ofBiRegularProjGame_eq (G.tensorPow r),
      PartialProjGame.ofBiRegularProjGame_tensorPow]
    exact h hU

/-- **Dinur-Steurer parallel repetition on arbitrary `BiRegularProjGame`**
(no `Sigma2Le` required). -/
theorem one_sub_unsatVal_tensorPow_le_dinurSteurer (G : BiRegularProjGame U V E A B) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (hval : 1 - G.toConstraintGraph.unsatVal ≤ ρ) (r : ℕ) :
    1 - (G.tensorPow r).toConstraintGraph.unsatVal ≤
      (2 * Real.sqrt ρ / (1 + ρ)) ^ (((r + 1 : ℕ) : ℝ) / 2) :=
  G.one_sub_unsatVal_tensorPow_le_of_val r
    (fun h0 => by
      rw [le_antisymm hρ1 (by linarith), show 2 * Real.sqrt 1 / (1 + 1) = 1 by norm_num,
        Real.one_rpow])
    fun _ => (PartialProjGame.ofBiRegularProjGame G).val_tensorPow_le_dinurSteurer hρ1
      ((PartialProjGame.val_ofBiRegularProjGame_eq G).trans_le hval) r

/-- High-value parallel repetition decay on arbitrary `BiRegularProjGame`
(no `Sigma2Le` required). -/
theorem one_sub_unsatVal_tensorPow_le_one_sub_sq (G : BiRegularProjGame U V E A B) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hval : 1 - G.toConstraintGraph.unsatVal ≤ 1 - ε) (r : ℕ) :
    1 - (G.tensorPow r).toConstraintGraph.unsatVal ≤ (1 - ε ^ 2 / 16) ^ (r + 1) :=
  G.one_sub_unsatVal_tensorPow_le_of_val r
    (fun h0 => by simp [le_antisymm (by linarith) hε0])
    fun _ => (PartialProjGame.ofBiRegularProjGame G).val_tensorPow_le_one_sub_sq hε0
      ((PartialProjGame.val_ofBiRegularProjGame_eq G).trans_le hval) r

/-- Small-value parallel repetition decay on arbitrary `BiRegularProjGame`
(no `Sigma2Le` required). -/
theorem one_sub_unsatVal_tensorPow_le_four_mul_rpow (G : BiRegularProjGame U V E A B) {ρ : ℝ}
    (hval : 1 - G.toConstraintGraph.unsatVal ≤ ρ) (r : ℕ) :
    1 - (G.tensorPow r).toConstraintGraph.unsatVal ≤ (4 * ρ) ^ (((r + 1 : ℕ) : ℝ) / 4) :=
  G.one_sub_unsatVal_tensorPow_le_of_val r
    (fun h0 => Real.one_le_rpow (by linarith) (by positivity))
    fun _ => (PartialProjGame.ofBiRegularProjGame G).val_tensorPow_le_four_mul_rpow
      ((PartialProjGame.val_ofBiRegularProjGame_eq G).trans_le hval) r

end Cslib.PCP.ParallelRepetition.BiRegularProjGame

/-! ### Direct Bridges on `Cslib.PCP.Encoded.LabelCoverRepetition.pow` (No `NoParallelEdges`) -/

namespace Cslib.PCP.Encoded.LabelCoverRepetition

open Finset Cslib.Complexity Cslib.PCP.ParallelRepetition
open Cslib.PCP.ParallelRepetition.DinurSteurer

private lemma powTEquivFin_tensorPow_endpoints {U V E A B : Type*} (G : PartialProjGame U V E A B)
    (r : ℕ) (e : PowT E r) (i : Fin (r + 1)) :
    powTEquivFin U r ((G.tensorPow r).src e) i = G.src (powTEquivFin E r e i) ∧
      powTEquivFin V r ((G.tensorPow r).dst e) i = G.dst (powTEquivFin E r e i) := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases e with ⟨_, er⟩
    refine Fin.cases ⟨rfl, rfl⟩ (fun j => ?_) i
    simpa [powTEquivFin, PartialProjGame.tensorPow_succ] using ih er j

private lemma tensorPow_π_eq_some_iff {U V E A B : Type*} (G : PartialProjGame U V E A B)
    (r : ℕ) (e : PowT E r) (a : PowT A r) (b : PowT B r) :
    (G.tensorPow r).π e a = some b ↔
      ∀ i : Fin (r + 1), G.π (powTEquivFin E r e i) (powTEquivFin A r a i) =
        some (powTEquivFin B r b i) := by
  induction r with
  | zero => exact ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    rcases a with ⟨a₀, ar⟩
    rcases b with ⟨b₀, br⟩
    rw [PartialProjGame.tensorPow_succ, PartialProjGame.tensor_π_eq_some_iff, ih]
    exact ⟨fun ⟨h0, hr⟩ i => Fin.cases h0 (fun j => by simpa [powTEquivFin] using hr j) i,
      fun h => ⟨by simpa [powTEquivFin] using h 0, fun j => by simpa [powTEquivFin] using h j.succ⟩⟩

/-- The lifted `PartialProjGame` of an encoded graph `g` has value at most `1 - unsatVal(g)`. -/
theorem val_ofEncodedGraph_le {β γ : Type} [DecidableEq γ] (g : Graph (β → γ)) (N : ℕ)
    (hN : ∀ d ∈ g.edges, d.src < N ∧ d.dst < N) :
    (PartialProjGame.ofEncodedGraph g N hN).val ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  rw [PartialProjGame.val_eq]
  refine Real.sSup_le ?_ (sub_nonneg.mpr (g.toGraph projectionEval).unsatVal_le_one)
  rintro _ ⟨f, h, rfl⟩
  rcases eq_or_ne g.edges [] with hg | hg
  · simp [PartialProjGame.satFrac_eq, hg, (g.toGraph projectionEval).unsatVal_le_one]
  have hpos : 0 < g.edges.length := List.length_pos_iff.mpr hg
  have hN0 : 0 < N := (Nat.zero_le _).trans_lt (hN _ (List.get_mem _ ⟨0, hpos⟩)).left
  rw [PartialProjGame.satFrac_eq, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.mpr hpos), mul_comm]
  refine le_trans (Nat.cast_le.mpr (card_le_card fun i hi => ?_))
    (card_filter_satisfies_le_mul_one_sub_unsatVal g
      (fun v => if hv : v < N then f ⟨v, hv⟩ else f ⟨0, hN0⟩)
      (fun v => if hv : v < N then h ⟨v, hv⟩ else h ⟨0, hN0⟩))
  simp only [mem_filter, mem_univ, true_and, PartialProjGame.ofEncodedGraph,
    Option.some.injEq] at hi ⊢
  obtain ⟨hs, hd⟩ := hN _ (List.get_mem g.edges i)
  simpa only [dite_eq_left hs, dite_eq_left hd] using hi

private lemma unsatVal_pow_succ_of_isEmpty {β γ : Type} [DecidableEq γ] [IsEmpty (β × γ)]
    (g : Graph (β → γ)) (r : ℕ) : ((pow (r + 1) g).toGraph projectionEval).unsatVal = 1 := by
  have : IsEmpty (ℕ → (Fin (r + 1) → β) × (Fin (r + 1) → γ)) :=
    ⟨fun f => IsEmpty.false ((f 0).fst 0, (f 0).snd 0)⟩
  exact ((pow (r + 1) g).toGraph projectionEval).unsatVal_eq_one_of_isEmpty

/-- The satisfaction value `1 - unsatVal(pow (r + 1) g)` of an encoded Label Cover repetition is
bounded above by `((ofEncodedGraph g N hN).tensorPow r).val`. -/
theorem one_sub_unsatVal_pow_succ_le_val_tensorPow {β γ : Type} [DecidableEq γ]
    (g : Graph (β → γ)) (hg : g.edges ≠ []) (N : ℕ)
    (hN : ∀ d ∈ g.edges, d.src < N ∧ d.dst < N) (r : ℕ) :
    1 - ((pow (r + 1) g).toGraph projectionEval).unsatVal ≤
      ((PartialProjGame.ofEncodedGraph g N hN).tensorPow r).val := by
  let G := PartialProjGame.ofEncodedGraph g N hN
  rcases isEmpty_or_nonempty (β × γ) with _ | ⟨⟨b₀, c₀⟩⟩
  · rw [unsatVal_pow_succ_of_isEmpty g r, sub_self]
    exact (G.tensorPow r).val_nonneg
  let _ : Nonempty β := ⟨b₀⟩
  let _ : Nonempty γ := ⟨c₀⟩
  obtain ⟨τ, hτ⟩ := ((pow (r + 1) g).toGraph projectionEval).exists_unsatFrac_eq_unsatVal
  let eE := powTEquivFin (Fin g.edges.length) r
  let f : PowT (Fin N) r → PowT β r := fun u =>
    (powTEquivFin β r).symm (τ (tupleCode (r + 1) fun i => (powTEquivFin (Fin N) r u i).val)).fst
  let h : PowT (Fin N) r → PowT γ r := fun v =>
    (powTEquivFin γ r).symm (τ (tupleCode (r + 1) fun i => (powTEquivFin (Fin N) r v i).val)).snd
  refine (le_of_eq ?_).trans ((G.tensorPow r).satFrac_le_val f h)
  have hlen : 0 < g.edges.length := List.length_pos_iff.mpr hg
  have hcard : Fintype.card (PowT (Fin g.edges.length) r) = g.edges.length ^ (r + 1) := by
    rw [Fintype.card_congr eE, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hs_eq : ∀ e, (fun j => (powTEquivFin (Fin N) r ((G.tensorPow r).src e) j).val) =
      fun j => (g.edges.get (eE e j)).src := fun e =>
    funext fun j => by rw [(powTEquivFin_tensorPow_endpoints G r e j).left]; rfl
  have hd_eq : ∀ e, (fun j => (powTEquivFin (Fin N) r ((G.tensorPow r).dst e) j).val) =
      fun j => (g.edges.get (eE e j)).dst := fun e =>
    funext fun j => by rw [(powTEquivFin_tensorPow_endpoints G r e j).right]; rfl
  have hfilt_card :
      (#(univ.filter fun e : PowT (Fin g.edges.length) r =>
          (G.tensorPow r).π e (f ((G.tensorPow r).src e)) =
            some (h ((G.tensorPow r).dst e))) : ℕ) =
      (pow (r + 1) g).edges.countP
        (fun d => projectionEval d.constraint (τ d.src) (τ d.dst)) := by
    rw [edges_pow, List.countP_map, countP_tuples]
    refine Finset.card_equiv eE fun e => ?_
    simp only [mem_filter, mem_univ, true_and, tensorPow_π_eq_some_iff, Function.comp_apply, f, h,
      Equiv.apply_symm_apply, hs_eq e, hd_eq e]
    simp [G, PartialProjGame.ofEncodedGraph, repEdge, projectionEval, eE, funext_iff]
  rw [← hτ, Graph.unsatFrac_toGraph, PartialProjGame.satFrac_eq, hcard, hfilt_card,
    length_edges_pow, Nat.cast_pow, sub_eq_iff_eq_add, ← add_div,
    eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hlen.ne')), one_mul]
  norm_cast
  rw [← length_edges_pow (r + 1) g,
    List.length_eq_countP_add_countP fun d => projectionEval d.constraint (τ d.src) (τ d.dst)]
  exact congrArg (_ + ·) (List.countP_congr fun _ _ => by simp)

private lemma one_sub_unsatVal_pow_le_of_val {β γ : Type} [DecidableEq γ] (g : Graph (β → γ))
    (k : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hk0 : k = 0 → 1 ≤ B) (hemp : (g.toGraph projectionEval).unsatVal = 0 → 1 ≤ B)
    (hmain : ∀ (r N : ℕ) (hN : ∀ d ∈ g.edges, d.src < N ∧ d.dst < N),
      k = r + 1 → ((PartialProjGame.ofEncodedGraph g N hN).tensorPow r).val ≤ B) :
    1 - ((pow k g).toGraph projectionEval).unsatVal ≤ B := by
  cases k with
  | zero => linarith [hk0 rfl, ((pow 0 g).toGraph projectionEval).unsatVal_nonneg]
  | succ r =>
    rcases isEmpty_or_nonempty (β × γ) with _ | ⟨⟨b₀, c₀⟩⟩
    · rw [unsatVal_pow_succ_of_isEmpty g r, sub_self]
      exact hB0
    let _ : Nonempty β := ⟨b₀⟩
    let _ : Nonempty γ := ⟨c₀⟩
    rcases eq_or_ne g.edges [] with hg | hg
    · have : IsEmpty (Fin g.edges.length) := ⟨fun i => by simpa [hg] using i.isLt⟩
      linarith [hemp (g.toGraph projectionEval).unsatVal_of_isEmpty,
        ((pow (r + 1) g).toGraph projectionEval).unsatVal_nonneg]
    · obtain ⟨N, hN⟩ := g.exists_endpoint_bound
      exact (one_sub_unsatVal_pow_succ_le_val_tensorPow g hg N hN r).trans (hmain r N hN rfl)

/-- **Dinur-Steurer parallel repetition on `LabelCoverRepetition.pow`**
(without `NoParallelEdges`). -/
theorem one_sub_unsatVal_pow_le_dinurSteurer {β γ : Type} [Finite β] [Finite γ] [DecidableEq γ]
    {g : Graph (β → γ)} {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hval : 1 - (g.toGraph projectionEval).unsatVal ≤ ρ) (k : ℕ) :
    1 - ((pow k g).toGraph projectionEval).unsatVal ≤
      (2 * Real.sqrt ρ / (1 + ρ)) ^ ((k : ℝ) / 2) := by
  have hρ0 : 0 ≤ ρ := (sub_nonneg.mpr (g.toGraph projectionEval).unsatVal_le_one).trans hval
  exact one_sub_unsatVal_pow_le_of_val g k _ (by positivity) (fun hk => by simp [hk])
    (fun h0 => by
      rw [le_antisymm hρ1 (by linarith), show 2 * Real.sqrt 1 / (1 + 1) = 1 by norm_num,
        Real.one_rpow])
    fun r N hN hk => hk ▸ (PartialProjGame.ofEncodedGraph g N hN).val_tensorPow_le_dinurSteurer
      hρ1 ((val_ofEncodedGraph_le g N hN).trans hval) r

/-- High-value parallel repetition decay on `LabelCoverRepetition.pow`
(without `NoParallelEdges`). -/
theorem one_sub_unsatVal_pow_le_one_sub_sq {β γ : Type} [Finite β] [Finite γ] [DecidableEq γ]
    {g : Graph (β → γ)} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hval : 1 - (g.toGraph projectionEval).unsatVal ≤ 1 - ε) (k : ℕ) :
    1 - ((pow k g).toGraph projectionEval).unsatVal ≤ (1 - ε ^ 2 / 16) ^ k :=
  one_sub_unsatVal_pow_le_of_val g k _
    (pow_nonneg (by
      have hε1 : ε ≤ 1 := by linarith [(g.toGraph projectionEval).unsatVal_le_one]
      nlinarith) _)
    (fun hk => by simp [hk])
    (fun h0 => by simp [le_antisymm (by linarith) hε0])
    fun r N hN hk => hk ▸ (PartialProjGame.ofEncodedGraph g N hN).val_tensorPow_le_one_sub_sq
      hε0 ((val_ofEncodedGraph_le g N hN).trans hval) r

/-- Small-value parallel repetition decay on `LabelCoverRepetition.pow`
(without `NoParallelEdges`). -/
theorem one_sub_unsatVal_pow_le_four_mul_rpow {β γ : Type} [Finite β] [Finite γ] [DecidableEq γ]
    {g : Graph (β → γ)} {ρ : ℝ}
    (hval : 1 - (g.toGraph projectionEval).unsatVal ≤ ρ) (k : ℕ) :
    1 - ((pow k g).toGraph projectionEval).unsatVal ≤ (4 * ρ) ^ ((k : ℝ) / 4) := by
  have hρ0 : 0 ≤ ρ := (sub_nonneg.mpr (g.toGraph projectionEval).unsatVal_le_one).trans hval
  exact one_sub_unsatVal_pow_le_of_val g k _ (by positivity) (fun hk => by simp [hk])
    (fun h0 => Real.one_le_rpow (by linarith) (by positivity))
    fun r N hN hk => hk ▸ (PartialProjGame.ofEncodedGraph g N hN).val_tensorPow_le_four_mul_rpow
      ((val_ofEncodedGraph_le g N hN).trans hval) r

end Cslib.PCP.Encoded.LabelCoverRepetition
