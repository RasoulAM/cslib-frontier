/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.PCP.ParallelRepetition.AnalyticalNorm
public import CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.GeneralRepetition
public import CslibFrontier.Computability.PCP.Encoded.ParallelEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and barriers for analytical `(2 → (2, ∞))` parallel repetition

Exercises the public API of `CslibFrontier/Computability/PCP/ParallelRepetition/AnalyticalNorm.lean`
using ordinary `import` (never `import all`):

1. **6-cycle XOR projection game (`witnessG`)**: `(2, 2)`-bi-regular simple game with exact
   `unsatVal = 1 / 6` (ruling out vacuous `unsatVal = 1`), `Sigma2Le (1 / 2)`, `opNorm < 1`,
   tensor multiplicativity, unconditional Dinur–Steurer parallel repetition on
   `ConstraintGraph.unsatVal`, and the canonical `TwoProverGame` + `IsProjectionGame` bridge.
2. **Parallel-edges multigraph witness (`parallelEdgeG`)**: `(2, 2)`-bi-regular 1×1 multigraph
   whose two parallel edges carry conflicting projections (`id` and `not`), exercising
   `BiRegularProjGame` beyond `NoParallelEdges`, proving exact `unsatVal = 1 / 2`, `Sigma2Le 0`,
   exact closed-form spectral norm `opNormSq = 1 / 2` via `opNormSq_eq_sup_eigenvalue`,
   unconditional parallel repetition, and the negative boundary witnesses
   `¬ IsProjectionGame parallelEdgeG.toTwoProverGame` and `parallelEdgeG.toTwoProverGame.value = 1`
   (showing why consistent projections on parallel edges are indispensable for the `TwoProverGame`
   bridge).
3. **Disconnected spectral-gap barrier (`disconnectedG`)**: `(2, 2)`-bi-regular disjoint union of
   `witnessG` and a satisfiable 6-cycle proving `0 < unsatVal`, `opNorm = 1`, and
   `∀ lam, |lam| < 1 → ¬ Sigma2Le lam` — certifying that `unsatVal > 0` alone never contracts
   `opNorm` and that spectral expansion is indispensable for the `(2 → (2, ∞))` norm.
4. **General partial-projection and non-expanding `valPlus` witnesses**:
   - `parallelEncodedG`: conflicting parallel-edge `Encoded.Graph (Bool → Bool)` failing
     `NoParallelEdges`, proving strict `< 1` exponential decay on `LabelCoverRepetition.pow`.
   - `partialRestrictG`: `PartialProjGame` with `0 < (G.restrict keep).val < G.val < 1`, proving
     strict `< 1` decay on both `val_tensorPow_le_one_sub_sq` and
     `val_restrict_tensorPow_le_four_mul_rpow`.
   - `disconnectedG_dinurSteurer_decay`: strict `< 1` exponential decay on `disconnectedG` via
     `BiRegularProjGame.one_sub_unsatVal_tensorPow_le_one_sub_sq` and
     `BiRegularProjGame.one_sub_unsatVal_tensorPow_le_dinurSteurer`, directly bypassing the
     `opNorm = 1` / `¬ Sigma2Le` spectral barrier.
-/

public section

namespace CslibFrontierTests.AnalyticalNorm

open Finset Cslib.PCP.ParallelRepetition
open scoped BigOperators Matrix

/-! ### 1. Positive Witness: 6-Cycle XOR Projection Game (`witnessG`) -/

/-- `(2, 2)`-bi-regular 6-cycle XOR projection game witness with `unsatVal = 1 / 6`. -/
def witnessG : BiRegularProjGame (Fin 3) (Fin 3) (Fin 6) Bool Bool where
  src
    | 0 | 1 => 0
    | 2 | 3 => 1
    | _ => 2
  dst
    | 0 | 5 => 1
    | 1 | 3 => 2
    | _ => 0
  π e a := if e = 0 then !a else a
  dL := 2
  dR := 2
  hpos := ⟨by decide, by decide⟩
  reg := ⟨by decide, by decide⟩

private theorem witnessG_not_satisfiable : ¬ witnessG.toConstraintGraph.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have h : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨hσ 0, hσ 1, hσ 2, hσ 3, hσ 4, hσ 5⟩
  simp only [Cslib.PCP.ConstraintGraph.Satisfies, BiRegularProjGame.toConstraintGraph,
    Function.comp_apply, witnessG, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  cases (σ (Sum.inl 0)).1 <;> simp_all

/-- Exact unsatisfiability value `unsatVal = 1 / 6` for `witnessG`. -/
theorem witnessG_unsatVal_eq_one_sixth :
    witnessG.toConstraintGraph.unsatVal = 1 / 6 := by
  refine le_antisymm ?_ ?_
  · let σ₀ : Fin 3 ⊕ Fin 3 → Bool × Bool := fun _ => (false, false)
    have hle := witnessG.toConstraintGraph.unsatVal_le σ₀
    have hcard : #(witnessG.toConstraintGraph.unsatEdges σ₀) = 1 := by
      have hset : witnessG.toConstraintGraph.unsatEdges σ₀ = {0} := by
        ext e
        fin_cases e <;>
          simp [Cslib.PCP.ConstraintGraph.mem_unsatEdges, Cslib.PCP.ConstraintGraph.Satisfies,
            BiRegularProjGame.toConstraintGraph, witnessG, σ₀]
      rw [hset, card_singleton]
    have hfrac : witnessG.toConstraintGraph.unsatFrac σ₀ = 1 / 6 := by
      rw [Cslib.PCP.ConstraintGraph.unsatFrac, hcard, Fintype.card_fin]
      norm_num
    exact hle.trans_eq hfrac
  · simpa [Fintype.card_fin] using
      witnessG.toConstraintGraph.inv_card_le_unsatVal witnessG_not_satisfiable

/-- Spectral gap bound `Sigma2Le (1 / 2)` for `witnessG`. -/
theorem witnessG_sigma2Le : witnessG.Sigma2Le (1 / 2) := by
  intro h hh
  simp only [Fin.sum_univ_three] at hh
  have havg : ∀ u : Fin 3, witnessG.avgB h u = -h u / 2 := fun u => by
    rw [BiRegularProjGame.avgB, Finset.sum_filter]
    match u with
    | 0 | 1 | 2 =>
      simp only [witnessG, Fin.sum_univ_six, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Nat.cast_ofNat]
      linarith
  simp only [Fin.sum_univ_three, havg, Fintype.card_fin]
  linarith

/-- Two-sided operator-norm bounds `5 / 6 ≤ ‖witnessG‖ ≤ 1 - 1 / 12288`. -/
theorem witnessG_opNorm_bounds :
    (5 / 6 : ℝ) ≤ witnessG.opNorm ∧ witnessG.opNorm ≤ 1 - 1 / 12288 := by
  refine ⟨?_, ?_⟩
  · have h := witnessG.one_sub_unsatVal_le_opNorm
    rw [witnessG_unsatVal_eq_one_sixth] at h
    linarith
  · have h := witnessG.opNorm_le_of_unsatVal_sigma2 (δ := 1 / 6) (lam := 1 / 2)
      (by norm_num) witnessG_unsatVal_eq_one_sixth.ge witnessG_sigma2Le
    linarith

/-- Strict operator-norm contraction `‖witnessG‖ < 1`. -/
theorem witnessG_opNorm_lt_one : witnessG.opNorm < 1 :=
  lt_of_le_of_lt witnessG_opNorm_bounds.2 (by norm_num)

/-- Analytical parallel repetition bound on `witnessG.tensorPow r`. -/
theorem witnessG_parallel_rep (r : ℕ) :
    1 - (witnessG.tensorPow r).toConstraintGraph.unsatVal ≤ (1 - 1 / 12288 : ℝ) ^ (r + 1) := by
  have h := witnessG.one_sub_unsatVal_tensorPow_le (δ := 1 / 6) (lam := 1 / 2)
    (by norm_num) witnessG_unsatVal_eq_one_sixth.ge witnessG_sigma2Le r
  convert h using 2
  norm_num

/-- Concrete two-sided bounds on `(witnessG.tensor witnessG).opNorm`. -/
theorem witnessG_tensor_opNorm_bounds :
    (25 / 36 : ℝ) ≤ (witnessG.tensor witnessG).opNorm ∧
      (witnessG.tensor witnessG).opNorm ≤ (1 - 1 / 12288 : ℝ) ^ 2 := by
  rw [witnessG.opNorm_tensor_eq witnessG]
  have ⟨hlo, hhi⟩ := witnessG_opNorm_bounds
  exact ⟨by nlinarith, by nlinarith⟩

/-- `witnessG.toTwoProverGame` is a canonical `IsProjectionGame`. -/
theorem witnessG_isProjectionGame : IsProjectionGame witnessG.toTwoProverGame := by
  rw [witnessG.isProjectionGame_toTwoProverGame_iff]
  intro e₁ e₂ hs hd
  fin_cases e₁ <;> fin_cases e₂ <;> simp [witnessG] at hs hd ⊢

/-- Exact two-prover game value `5 / 6` for `witnessG`. -/
theorem witnessG_twoProver_value : witnessG.toTwoProverGame.value = 5 / 6 := by
  rw [witnessG.value_toTwoProverGame_eq witnessG_isProjectionGame, witnessG_unsatVal_eq_one_sixth]
  norm_num

/-- Analytical parallel repetition bound on `witnessG.toTwoProverGame.pow n`. -/
theorem witnessG_twoProver_pow_le (n : ℕ) :
    (witnessG.toTwoProverGame.pow n).value ≤ (1 - 1 / 12288 : ℝ) ^ n := by
  have hval : witnessG.toTwoProverGame.value ≤ 1 - 1 / 6 := by
    rw [witnessG_twoProver_value]
    norm_num
  have h := witnessG.value_pow_toTwoProverGame_le witnessG_isProjectionGame (δ := 1 / 6)
    (lam := 1 / 2) (by norm_num) hval witnessG_sigma2Le n
  convert h using 2
  norm_num

/-! ### 2. Parallel-Edges Multigraph Boundary & Exact Spectral Identity (`parallelEdgeG`) -/

/-- `(2, 2)`-bi-regular 1×1 multigraph with conflicting parallel-edge projections. -/
def parallelEdgeG : BiRegularProjGame Unit Unit Bool Bool Bool where
  src _ := ()
  dst _ := ()
  π e a := if e then !a else a
  dL := 2
  dR := 2
  hpos := ⟨by decide, by decide⟩
  reg := ⟨by decide, by decide⟩

/-- Exact unsatisfiability value `1 / 2` for `parallelEdgeG`. -/
theorem parallelEdgeG_unsatVal_eq_half :
    parallelEdgeG.toConstraintGraph.unsatVal = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let σ₀ : Unit ⊕ Unit → Bool × Bool := fun _ => (false, false)
    have hle := parallelEdgeG.toConstraintGraph.unsatVal_le σ₀
    have hset : parallelEdgeG.toConstraintGraph.unsatEdges σ₀ = {true} := by
      ext e
      cases e <;>
        simp [Cslib.PCP.ConstraintGraph.mem_unsatEdges, Cslib.PCP.ConstraintGraph.Satisfies,
          BiRegularProjGame.toConstraintGraph, parallelEdgeG, σ₀]
    have hfrac : parallelEdgeG.toConstraintGraph.unsatFrac σ₀ = 1 / 2 := by
      rw [Cslib.PCP.ConstraintGraph.unsatFrac, hset, card_singleton, Fintype.card_bool]
      norm_num
    exact hle.trans_eq hfrac
  · rw [Cslib.PCP.ConstraintGraph.le_unsatVal_iff]
    intro σ
    have hne : ¬ (parallelEdgeG.toConstraintGraph.Satisfies σ false ∧
        parallelEdgeG.toConstraintGraph.Satisfies σ true) := by
      simp only [Cslib.PCP.ConstraintGraph.Satisfies, BiRegularProjGame.toConstraintGraph,
        Function.comp_apply, parallelEdgeG, Bool.false_eq_true, ↓reduceIte]
      cases (σ (Sum.inl ())).1 <;> cases (σ (Sum.inr ())).2 <;> decide
    have hpos : 1 ≤ #(parallelEdgeG.toConstraintGraph.unsatEdges σ) := by
      by_contra hlt
      have hempty : parallelEdgeG.toConstraintGraph.unsatEdges σ = ∅ :=
        card_eq_zero.mp (by omega)
      have hall := (Cslib.PCP.ConstraintGraph.unsatEdges_eq_empty_iff _).mp hempty
      exact hne ⟨hall false, hall true⟩
    rw [Cslib.PCP.ConstraintGraph.unsatFrac, Fintype.card_bool]
    have hreal : (1 : ℝ) ≤ #(parallelEdgeG.toConstraintGraph.unsatEdges σ) := by exact_mod_cast hpos
    linarith

/-- Spectral bound `Sigma2Le 0` for `parallelEdgeG`. -/
theorem parallelEdgeG_sigma2Le_zero : parallelEdgeG.Sigma2Le 0 := by
  intro h hh
  simp only [Fintype.sum_unique] at hh
  have havg : parallelEdgeG.avgB h () = 0 := by
    simp [BiRegularProjGame.avgB, parallelEdgeG, hh]
  simp [havg]

/-- Exact squared operator norm `opNormSq = 1 / 2` via `opNormSq_eq_sup_eigenvalue`. -/
theorem parallelEdgeG_opNormSq_eq_half : parallelEdgeG.opNormSq = 1 / 2 := by
  rw [parallelEdgeG.opNormSq_eq_sup_eigenvalue]
  have heig : ∀ σ : Unit → Bool,
      univ.sup' univ_nonempty
        (Matrix.isHermitian_mul_conjTranspose_self (parallelEdgeG.assignMatrix σ)).eigenvalues =
        1 / 2 := fun σ => by
    have hH := Matrix.isHermitian_mul_conjTranspose_self (parallelEdgeG.assignMatrix σ)
    have htr := hH.trace_eq_sum_eigenvalues
    have hentry : ∀ b : Bool, parallelEdgeG.assignMatrix σ () ((), b) = 1 / 2 := fun b => by
      simp only [BiRegularProjGame.assignMatrix, parallelEdgeG]
      have hc : #(univ.filter fun e : Bool => True ∧ True ∧ (if e then !(σ ()) else σ ()) = b) =
          1 := by
        cases σ () <;> cases b <;> decide
      rw [hc]
      norm_num
    have hmat : (parallelEdgeG.assignMatrix σ * (parallelEdgeG.assignMatrix σ)ᴴ) () () = 1 / 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, hentry]
      norm_num
    have hval : hH.eigenvalues () = 1 / 2 := by
      have htr' : (parallelEdgeG.assignMatrix σ * (parallelEdgeG.assignMatrix σ)ᴴ) () () =
          hH.eigenvalues () := by
        simpa [Matrix.trace, Matrix.diag, Fintype.sum_unique] using htr
      linarith
    rw [show univ.sup' univ_nonempty hH.eigenvalues = hH.eigenvalues () from by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup'_singleton]]
    exact hval
  simp only [heig, Fintype.card_unique, Nat.cast_one, div_one, one_mul, Finset.sup'_const]

/-- Exact operator norm `opNorm = 1 / √2` for `parallelEdgeG`. -/
theorem parallelEdgeG_opNorm_eq : parallelEdgeG.opNorm = 1 / Real.sqrt 2 := by
  rw [BiRegularProjGame.opNorm, parallelEdgeG_opNormSq_eq_half, Real.sqrt_div (by norm_num),
    Real.sqrt_one]

/-- Exact `(r + 1)`-fold tensor-power operator norm for `parallelEdgeG`. -/
theorem parallelEdgeG_tensorPow_opNorm (r : ℕ) :
    (parallelEdgeG.tensorPow r).opNorm = (1 / Real.sqrt 2) ^ (r + 1) := by
  rw [parallelEdgeG.opNorm_tensorPow_eq, parallelEdgeG_opNorm_eq]

/-- Analytical parallel repetition bound on `parallelEdgeG.tensorPow r`. -/
theorem parallelEdgeG_parallel_rep (r : ℕ) :
    1 - (parallelEdgeG.tensorPow r).toConstraintGraph.unsatVal ≤ (1 - 1 / 1024 : ℝ) ^ (r + 1) := by
  have h := parallelEdgeG.one_sub_unsatVal_tensorPow_le (δ := 1 / 2) (lam := 0)
    (by norm_num) parallelEdgeG_unsatVal_eq_half.ge parallelEdgeG_sigma2Le_zero r
  convert h using 2
  norm_num

/-- Conflicting parallel-edge projections violate `IsProjectionGame`. -/
theorem parallelEdgeG_not_isProjectionGame :
    ¬ IsProjectionGame parallelEdgeG.toTwoProverGame := by
  rw [parallelEdgeG.isProjectionGame_toTwoProverGame_iff]
  intro hcons
  have h := congrFun (hcons false true rfl rfl) false
  simp [parallelEdgeG] at h

/-- Without consistent parallel-edge projections, `toTwoProverGame.value = 1 ≠ 1 - unsatVal`. -/
theorem parallelEdgeG_twoProver_value_eq_one :
    parallelEdgeG.toTwoProverGame.value = 1 := by
  refine le_antisymm parallelEdgeG.toTwoProverGame.value_le_one ?_
  have hwin : parallelEdgeG.toTwoProverGame.winProb (fun _ => false) (fun _ => false) = 1 := by
    rw [Cslib.PCP.TwoProverGame.winProb, BiRegularProjGame.toTwoProverGame,
      PMF.toOuterMeasure_map_apply]
    have hset : (fun e : Bool => (parallelEdgeG.src e, parallelEdgeG.dst e)) ⁻¹'
        {q | ∃ e : Bool, parallelEdgeG.src e = q.1 ∧ parallelEdgeG.dst e = q.2 ∧
          parallelEdgeG.π e false = false} = Set.univ := by
      ext e
      exact ⟨fun _ => trivial, fun _ => ⟨false, rfl, rfl, rfl⟩⟩
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp
  exact hwin.symm.le.trans (parallelEdgeG.toTwoProverGame.winProb_le_value _ _)

/-! ### 3. Disconnected Spectral-Gap Necessity Barrier (`disconnectedG`) -/

/-- Disjoint union of `witnessG` and a satisfiable 6-cycle (spectral-gap barrier witness). -/
def disconnectedG :
    BiRegularProjGame (Bool × Fin 3) (Bool × Fin 3) (Bool × Fin 6) Bool Bool where
  src e := (e.1, witnessG.src e.2)
  dst e := (e.1, witnessG.dst e.2)
  π e a := if e.1 then a else witnessG.π e.2 a
  dL := 2
  dR := 2
  hpos := ⟨by decide, by decide⟩
  reg := ⟨by decide, by decide⟩

private theorem disconnectedG_not_satisfiable : ¬ disconnectedG.toConstraintGraph.Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine witnessG_not_satisfiable ⟨fun x => match x with
    | Sum.inl u => σ (Sum.inl (false, u))
    | Sum.inr v => σ (Sum.inr (false, v)), fun e => ?_⟩
  simpa [Cslib.PCP.ConstraintGraph.Satisfies, BiRegularProjGame.toConstraintGraph,
    disconnectedG] using hσ (false, e)

private theorem disconnectedG_unsatVal_pos : 0 < disconnectedG.toConstraintGraph.unsatVal :=
  (Cslib.PCP.ConstraintGraph.unsatVal_pos_iff _).mpr disconnectedG_not_satisfiable

private theorem disconnectedG_opNorm_eq_one : disconnectedG.opNorm = 1 := by
  refine le_antisymm disconnectedG.opNorm_le_one ?_
  let g : (Bool × Fin 3) × Bool → ℝ :=
    fun x => if x.1.1 = true ∧ x.2 = false then Real.sqrt 2 else 0
  have hg : ∀ x, 0 ≤ g x := fun x => by dsimp [g]; split_ifs <;> positivity
  have hn : BiRegularProjGame.norm22Sq g = 1 := by
    simp only [BiRegularProjGame.norm22Sq, g, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_three, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    norm_num [Real.sq_sqrt]
  have hop_true : ∀ u : Fin 3, disconnectedG.opT g (true, u) false = Real.sqrt 2 := fun u => by
    have hfilt : univ.filter (fun e : Bool × Fin 6 => disconnectedG.src e = (true, u)) =
        ({true} : Finset Bool) ×ˢ univ.filter (witnessG.src · = u) := by
      ext ⟨c, e⟩
      simp [disconnectedG, Prod.ext_iff, and_comm]
    rw [BiRegularProjGame.opT, hfilt, sum_product, sum_singleton]
    have hcongr : ∑ e ∈ univ.filter (witnessG.src · = u),
        g (disconnectedG.dst (true, e), disconnectedG.π (true, e) false) =
        ∑ _e ∈ univ.filter (witnessG.src · = u), Real.sqrt 2 :=
      sum_congr rfl fun e _ => by simp [disconnectedG, g]
    rw [hcongr, sum_const, witnessG.reg.1 u]
    simp [disconnectedG, witnessG]
  have hinf : 1 ≤ BiRegularProjGame.norm2InfSq (disconnectedG.opT g) := by
    rw [BiRegularProjGame.norm2InfSq, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hge_true : ∑ u : Fin 3, (univ.sup' univ_nonempty (disconnectedG.opT g (true, u))) ^ 2 ≥
        6 := by
      have hterm : ∀ u : Fin 3,
          (2 : ℝ) ≤ (univ.sup' univ_nonempty (disconnectedG.opT g (true, u))) ^ 2 := fun u => by
        have hle : Real.sqrt 2 ≤ univ.sup' univ_nonempty (disconnectedG.opT g (true, u)) := by
          rw [← hop_true u]
          exact le_sup' (disconnectedG.opT g (true, u)) (mem_univ false)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
        rwa [Real.sq_sqrt (by norm_num)] at hsq
      calc (6 : ℝ) = ∑ _u : Fin 3, (2 : ℝ) := by norm_num [Fin.sum_univ_three]
        _ ≤ ∑ u : Fin 3, (univ.sup' univ_nonempty (disconnectedG.opT g (true, u))) ^ 2 :=
          sum_le_sum fun u _ => hterm u
    have hge_false : 0 ≤ ∑ u : Fin 3,
        (univ.sup' univ_nonempty (disconnectedG.opT g (false, u))) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hcard : ((2 * 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hcard]
    linarith
  have hsq : 1 ≤ disconnectedG.opNormSq :=
    hinf.trans (le_csSup disconnectedG.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩)
  exact Real.one_le_sqrt.mpr hsq

private theorem disconnectedG_not_sigma2Le {lam : ℝ} (hlam : |lam| < 1) :
    ¬ disconnectedG.Sigma2Le lam := by
  intro hspec
  let h : Bool × Fin 3 → ℝ := fun x => if x.1 then 1 else -1
  have hsum : ∑ v : Bool × Fin 3, h v = 0 := by
    simp only [h, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
    norm_num
  have havg : ∀ u : Bool × Fin 3, disconnectedG.avgB h u = h u := fun ⟨c, u⟩ => by
    have hfilt : univ.filter (fun e : Bool × Fin 6 => disconnectedG.src e = (c, u)) =
        ({c} : Finset Bool) ×ˢ univ.filter (witnessG.src · = u) := by
      ext ⟨c', e⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, disconnectedG,
        Prod.mk.injEq]
    rw [BiRegularProjGame.avgB, hfilt, sum_product, sum_singleton]
    have hcongr : ∑ e ∈ univ.filter (witnessG.src · = u), h (disconnectedG.dst (c, e)) =
        ∑ _e ∈ univ.filter (witnessG.src · = u), h (c, u) :=
      sum_congr rfl fun e _ => by simp [disconnectedG, h]
    rw [hcongr, sum_const, witnessG.reg.1 u]
    simp [disconnectedG, witnessG]
  have hbound := hspec h hsum
  simp only [havg, h, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hbound
  norm_num at hbound
  linarith

/-- Spectral-gap necessity barrier: `0 < unsatVal`, `opNorm = 1`, and `∀ |lam| < 1, ¬ Sigma2Le`. -/
theorem disconnectedG_barrier :
    0 < disconnectedG.toConstraintGraph.unsatVal ∧ disconnectedG.opNorm = 1 ∧
      ∀ lam : ℝ, |lam| < 1 → ¬ disconnectedG.Sigma2Le lam :=
  ⟨disconnectedG_unsatVal_pos, disconnectedG_opNorm_eq_one,
    fun _ h => disconnectedG_not_sigma2Le h⟩

/-! ### 4. General Partial-Projection and Non-Expanding Parallel Repetition Witnesses -/

/-- Conflicting two-edge parallel multigraph `Encoded.Graph (Bool → Bool)`. -/
def parallelEncodedG : Cslib.PCP.Encoded.Graph (Bool → Bool) :=
  ⟨2, [⟨0, 1, id⟩, ⟨0, 1, (!·)⟩]⟩

/-- `parallelEncodedG` has parallel edges, failing `NoParallelEdges`. -/
theorem parallelEncodedG_not_noParallelEdges : ¬ parallelEncodedG.NoParallelEdges := by
  decide

/-- Every assignment leaves at least half the edges of `parallelEncodedG` unsatisfied. -/
theorem parallelEncodedG_one_sub_unsatVal_le_half :
    1 - (parallelEncodedG.toGraph Cslib.Complexity.projectionEval).unsatVal ≤ 1 / 2 := by
  suffices h : (1 / 2 : ℝ) ≤ (parallelEncodedG.toGraph Cslib.Complexity.projectionEval).unsatVal by
    linarith
  rw [Cslib.PCP.ConstraintGraph.le_unsatVal_iff]
  intro σ
  have hne : ¬ ((parallelEncodedG.toGraph Cslib.Complexity.projectionEval).Satisfies σ
      ⟨0, by decide⟩ ∧
      (parallelEncodedG.toGraph Cslib.Complexity.projectionEval).Satisfies σ ⟨1, by decide⟩) := by
    simp only [Cslib.PCP.ConstraintGraph.Satisfies, Cslib.PCP.Encoded.Graph.toGraph,
      Cslib.Complexity.projectionEval, parallelEncodedG, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, id_eq]
    cases (σ 0).1 <;> cases (σ 1).2 <;> decide
  have hpos : 1 ≤ #((parallelEncodedG.toGraph Cslib.Complexity.projectionEval).unsatEdges σ) := by
    by_contra hlt
    have hempty : (parallelEncodedG.toGraph Cslib.Complexity.projectionEval).unsatEdges σ = ∅ :=
      card_eq_zero.mp (by omega)
    have hall := (Cslib.PCP.ConstraintGraph.unsatEdges_eq_empty_iff _).mp hempty
    exact hne ⟨hall ⟨0, by decide⟩, hall ⟨1, by decide⟩⟩
  rw [Cslib.PCP.ConstraintGraph.unsatFrac]
  have hcard : Fintype.card (Fin parallelEncodedG.edges.length) = 2 := by decide
  rw [hcard]
  have hreal : (1 : ℝ) ≤
      #((parallelEncodedG.toGraph Cslib.Complexity.projectionEval).unsatEdges σ) := by
    exact_mod_cast hpos
  linarith

/-- Strict `< 1` exponential decay on `LabelCoverRepetition.pow k parallelEncodedG` (failing
`NoParallelEdges`) for every `k ≥ 1`. -/
theorem parallelEncodedG_pow_strict_decay {k : ℕ} (hk : 1 ≤ k) :
    1 - ((Cslib.PCP.Encoded.LabelCoverRepetition.pow k parallelEncodedG).toGraph
        Cslib.Complexity.projectionEval).unsatVal ≤ (63 / 64 : ℝ) ^ k ∧
      (63 / 64 : ℝ) ^ k < 1 := by
  refine ⟨?_, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have h := Cslib.PCP.Encoded.LabelCoverRepetition.one_sub_unsatVal_pow_le_one_sub_sq
    (g := parallelEncodedG) (ε := 1 / 2) (by norm_num)
    (by linarith [parallelEncodedG_one_sub_unsatVal_le_half]) k
  convert h using 2
  norm_num

/-- Strict `< 1` Dinur-Steurer ratio decay on `LabelCoverRepetition.pow k parallelEncodedG`
for every `k ≥ 1`. -/
theorem parallelEncodedG_pow_dinurSteurer_strict_decay {k : ℕ} (hk : 1 ≤ k) :
    1 - ((Cslib.PCP.Encoded.LabelCoverRepetition.pow k parallelEncodedG).toGraph
        Cslib.Complexity.projectionEval).unsatVal ≤
        (2 * Real.sqrt (1 / 2) / (1 + 1 / 2)) ^ ((k : ℝ) / 2) ∧
      (2 * Real.sqrt (1 / 2) / (1 + 1 / 2)) ^ ((k : ℝ) / 2) < 1 := by
  refine ⟨Cslib.PCP.Encoded.LabelCoverRepetition.one_sub_unsatVal_pow_le_dinurSteurer
    (g := parallelEncodedG) (ρ := 1 / 2) (by norm_num)
    parallelEncodedG_one_sub_unsatVal_le_half k, ?_⟩
  have hbase : 2 * Real.sqrt (1 / 2) / (1 + 1 / 2) < 1 := by
    rw [div_lt_one (by norm_num)]
    have hsq : (2 * Real.sqrt (1 / 2)) ^ 2 < (1 + 1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  exact Real.rpow_lt_one (by positivity) hbase (by positivity)

/-- Nine-edge partial-projection game whose restriction strictly decreases game value from
`2 / 9` to `1 / 9`. -/
def partialRestrictG : DinurSteurer.PartialProjGame Unit Unit (Fin 9) Bool (Fin 9) where
  src _ := ()
  dst _ := ()
  π e _ := if e = 1 then some 0 else some e

/-- Restriction predicate dropping edge `1` from `partialRestrictG`. -/
def partialRestrictKeep : Fin 9 → Bool → Bool := fun e _ => decide (e ≠ 1)

/-- Exact game value `2 / 9` for `partialRestrictG`. -/
theorem partialRestrictG_val_eq : partialRestrictG.val = 2 / 9 := by
  refine le_antisymm ?_ ?_
  · rw [DinurSteurer.PartialProjGame.val_eq]
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨f, g, rfl⟩
    rw [DinurSteurer.PartialProjGame.satFrac_eq, Fintype.card_fin]
    have hsub : (univ.filter fun e : Fin 9 =>
        partialRestrictG.π e (f ()) = some (g ())) ⊆ {g (), 1} := fun e he => by
      have he' := (mem_filter.mp he).2
      simp only [partialRestrictG] at he'
      simp only [mem_insert, mem_singleton]
      by_cases h1 : e = 1
      · exact Or.inr h1
      · simp only [h1, ↓reduceIte, Option.some.injEq] at he'
        exact Or.inl he'
    have hcard : #(univ.filter fun e : Fin 9 => partialRestrictG.π e (f ()) = some (g ())) ≤ 2 :=
      (card_le_card hsub).trans card_le_two
    have hreal : (#(univ.filter fun e : Fin 9 =>
        partialRestrictG.π e (f ()) = some (g ())) : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith
  · have hsat : partialRestrictG.satFrac (fun _ => false) (fun _ => 0) = 2 / 9 := by
      rw [DinurSteurer.PartialProjGame.satFrac_eq, Fintype.card_fin]
      have hcard : #(univ.filter fun e : Fin 9 =>
          partialRestrictG.π e false = some (0 : Fin 9)) = 2 := by decide
      rw [hcard]
      norm_num
    exact hsat ▸ partialRestrictG.satFrac_le_val _ _

/-- Exact restricted game value `1 / 9` for `partialRestrictG.restrict partialRestrictKeep`. -/
theorem partialRestrictG_restrict_val_eq :
    (partialRestrictG.restrict partialRestrictKeep).val = 1 / 9 := by
  refine le_antisymm ?_ ?_
  · rw [DinurSteurer.PartialProjGame.val_eq]
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨f, g, rfl⟩
    rw [DinurSteurer.PartialProjGame.satFrac_eq, Fintype.card_fin]
    have hsub : (univ.filter fun e : Fin 9 =>
        (partialRestrictG.restrict partialRestrictKeep).π e (f ()) = some (g ())) ⊆ {g ()} :=
      fun e he => by
        have he' := (mem_filter.mp he).2
        simp only [DinurSteurer.PartialProjGame.restrict, partialRestrictG,
          partialRestrictKeep] at he'
        rw [mem_singleton]
        by_cases h1 : e = 1
        · simp [h1] at he'
        · simpa [h1] using he'
    have hcard : #(univ.filter fun e : Fin 9 =>
        (partialRestrictG.restrict partialRestrictKeep).π e (f ()) = some (g ())) ≤ 1 :=
      (card_le_card hsub).trans_eq (card_singleton _)
    have hreal : (#(univ.filter fun e : Fin 9 =>
        (partialRestrictG.restrict partialRestrictKeep).π e (f ()) = some (g ())) : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    linarith
  · have hsat : (partialRestrictG.restrict partialRestrictKeep).satFrac
        (fun _ => false) (fun _ => 0) = 1 / 9 := by
      rw [DinurSteurer.PartialProjGame.satFrac_eq, Fintype.card_fin]
      have hcard : #(univ.filter fun e : Fin 9 =>
          (partialRestrictG.restrict partialRestrictKeep).π e false = some (0 : Fin 9)) = 1 := by
        decide
      rw [hcard]
      norm_num
    exact hsat ▸ (partialRestrictG.restrict partialRestrictKeep).satFrac_le_val _ _

/-- Concrete witness for strict restriction drop `(G.restrict keep).val < G.val` and strict `< 1`
parallel repetition decay via `val_restrict_tensorPow_le_four_mul_rpow`. -/
theorem partialRestrictG_strict_drop_and_decay (r : ℕ) :
    0 < (partialRestrictG.restrict partialRestrictKeep).val ∧
      (partialRestrictG.restrict partialRestrictKeep).val < partialRestrictG.val ∧
      ((partialRestrictG.restrict partialRestrictKeep).tensorPow r).val ≤
        (8 / 9 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 4) ∧
      (8 / 9 : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 4) < 1 := by
  refine ⟨by rw [partialRestrictG_restrict_val_eq]; norm_num,
    by rw [partialRestrictG_restrict_val_eq, partialRestrictG_val_eq]; norm_num, ?_,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have h := partialRestrictG.val_restrict_tensorPow_le_four_mul_rpow partialRestrictKeep
    (ρ := 2 / 9) partialRestrictG_val_eq.le r
  convert h using 2
  norm_num

/-- Non-expanding `disconnectedG` still satisfies `unsatVal ≥ 1 / 12` and achieves strict `< 1`
Dinur-Steurer exponential decay despite `opNorm = 1` and `∀ |lam| < 1, ¬ Sigma2Le lam`. -/
theorem disconnectedG_dinurSteurer_decay (r : ℕ) :
    disconnectedG.opNorm = 1 ∧
      (∀ lam : ℝ, |lam| < 1 → ¬ disconnectedG.Sigma2Le lam) ∧
      1 - (disconnectedG.tensorPow r).toConstraintGraph.unsatVal ≤ (2303 / 2304 : ℝ) ^ (r + 1) ∧
      (2303 / 2304 : ℝ) ^ (r + 1) < 1 := by
  have hunsat : (1 / 12 : ℝ) ≤ disconnectedG.toConstraintGraph.unsatVal := by
    have h := disconnectedG.toConstraintGraph.inv_card_le_unsatVal disconnectedG_not_satisfiable
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h
  refine ⟨disconnectedG_opNorm_eq_one, fun _ h => disconnectedG_not_sigma2Le h, ?_,
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero r)⟩
  have h := disconnectedG.one_sub_unsatVal_tensorPow_le_one_sub_sq (ε := 1 / 12) (by norm_num)
    (by linarith) r
  convert h using 2
  norm_num

end CslibFrontierTests.AnalyticalNorm
