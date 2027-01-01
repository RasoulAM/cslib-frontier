/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.Lasserre
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.ConditionalVariance
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.Pinsker
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutual-information conditioning and BRS variance bounds for Lasserre SDP solutions

Formalizes the Lasserre-level global-correlation conditioning framework of
[RaghavendraTan2012, Sections 4--5 and Appendix B, pp. 9--11, 30] and the categorical conditional-
variance inequalities of [BarakRaghavendraSteurer2011, Section 5, p. 11] atop
`CslibFrontier.Algorithms.Optimization.SDP.Cardinality.Lasserre`, reusing the general finite-`PMF`
Pinsker bounds in `CslibFrontier.Probability.MutualInformation.Pinsker` and the conditional-variance
API in `CslibFrontier.Probability.PMF.ConditionalVariance`: pairwise Pinsker covariance bounds
(`abs_pairCov_le_sqrt_two_mul_pairMutualInfo`,
`inv_two_mul_log_two_mul_sum_pairCov_sq_le_pairMutualInfo`), Lemma 5.2
(`abs_inner_boolOrthVec_le`), Lemma 4.5 (`exists_step_iterConditionExpect_globalCorrelation_le`),
the existential seed-set conditioning core of Theorem 4.6
(`exists_conditionSet_alphaIndependent_max` / `_min` and explicit ceil corollaries, from a
caller-supplied `(l + m)`-round solution relative to `sol.obj`, leaving SDP solving and algorithmic
runtime open), and BRS11 Lemmas 5.1--5.2 (`two_mul_dist_pairDist_prodMarginals`,
`varCatVar_sub_expectedCondCatVar_ge`).

## References

* [P. Raghavendra, N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*][RaghavendraTan2012], Sections 4--5 and Appendix B (Fact B.5).
* [B. Barak, P. Raghavendra, D. Steurer, *Rounding Semidefinite Programming Hierarchies via Global
  Correlation*][BarakRaghavendraSteurer2011], Section 5 (pp. 11).

Built atop `CslibFrontier` foundations by Samuel Schlesinger (`Probability.Conditioning`,
`Probability.Conditioning.Observation`, `Probability.MutualInformation`,
`Probability.MutualInformation.{DataProcessing, Pinsker}`,
`Probability.PMF.{ConditionalVariance, Expect}`, `Tactic.ENNRealToReal`), Christian Reitwiessner
(`Probability.MutualInformation.DataProcessing`, `Probability.PMF.Expect`), Brandon Weeks
(`Probability.MutualInformation`, `Probability.MutualInformation.DataProcessing`), Renfei Zhou
(`Probability.PMF.Expect`), Anthropic, PBC and Uladzislau Artsemyeu
(`Probability.PMF.ExpectCalculus`), and upstream `Cslib.Probability.StatisticalDistance`.
-/

public section

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped RealInnerProductSpace BigOperators ENNReal
namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### Iterated single-variable conditioning -/
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section IteratedConditioning
theorem conditionSucc_varDist (sol : LasserreSolution V D (r + 1) E) (h1 : 1 ≤ r) (i j : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    (sol.conditionSucc i b hpos).varDist h1 j =
      conditionalSnd (sol.pairDist (Nat.succ_le_succ h1) i j) b := by
  have hfst := sol.pairDist_map_fst (Nat.succ_le_succ h1) i j
  have hb : b ∈ ((sol.pairDist (Nat.succ_le_succ h1) i j).map Prod.fst).support := by
    rw [hfst, PMF.mem_support_iff]
    intro h0
    rw [varProb_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  ext a
  ennreal_to_real
  rw [conditionalSnd_apply _ b hb, hfst, ENNReal.toReal_div, ← pairProb_def,
    ← varProb_def (h1 := h1), ← varProb_def (h1 := Nat.succ_le_succ (Nat.zero_le r)),
    varProb_eq_assignProb, conditionSucc_def, sol.conditionSet_assignProb,
    ← sol.varProb_eq_assignProb (Nat.succ_le_succ (Nat.zero_le r)) i b,
    ← sol.inner_varVec_eq_pairProb (Nat.succ_le_succ h1) i j b a, varVec_def, varVec_def,
    sol.inner_vec_eq]
theorem conditionSet_empty_localDist (sol : LasserreSolution V D r E)
    (hpos : 0 < sol.assignProb ∅ (by simp) isEmptyElim) (T : Finset V) (hT : T.card ≤ r) :
    (sol.conditionSet ∅ (by simp) isEmptyElim hpos).localDist T hT = sol.localDist T hT := by
  ext β
  ennreal_to_real
  rw [← assignProb_def, sol.conditionSet_assignProb, sol.assignProb_empty, div_one,
    jointAssignProb_of_agree _ ((assignAgree_iff _ _).mpr fun _ hE => absurd hE (notMem_empty _))]
  exact congrArg ENNReal.toReal (sol.localDist_eq_of_eq (empty_union T) _ hT _ β fun _ _ => by
    simp [glueAssign])
theorem exists_insert_conditionSet_of_conditionSucc (sol : LasserreSolution V D (r + 1) E)
    (i : V) (b : D) (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b)
    (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hposS : 0 < (sol.conditionSucc i b hpos).assignProb S
      ((Nat.le_add_right S.card r').trans hSr) α) :
    ∃ (hSr' : (insert i S).card + r' ≤ r + 1) (α' : ↥(insert i S) → D)
      (hpos' : 0 < sol.assignProb (insert i S) ((Nat.le_add_right _ r').trans hSr') α'),
      ∀ (T : Finset V) (hT : T.card ≤ r'),
        ((sol.conditionSucc i b hpos).conditionSet S hSr α hposS).localDist T hT =
          (sol.conditionSet (insert i S) hSr' α' hpos').localDist T hT := by
  have hSr' : (insert i S).card + r' ≤ r + 1 :=
    (Nat.add_le_add_right (card_insert_le i S) r').trans (by omega)
  have hp_eq := sol.conditionSet_assignProb {i} (by simp; omega) (fun _ => b)
    (by simpa [varProb_eq_assignProb] using hpos) S ((Nat.le_add_right S.card r').trans hSr) α
  rw [← sol.conditionSucc_def i b hpos,
    ← sol.varProb_eq_assignProb (Nat.succ_le_succ (Nat.zero_le r)) i b] at hp_eq
  rw [hp_eq, div_pos_iff_of_pos_right hpos] at hposS
  have hag : AssignAgree (fun _ : ↥({i} : Finset V) => b) α := by
    by_contra hna
    exact lt_irrefl 0 (jointAssignProb_of_not_agree _ hna ▸ hposS)
  rw [jointAssignProb_of_agree _ hag, ← assignProb_def] at hposS
  let α' : ↥(insert i S) → D := glueAssign (fun _ : ↥({i} : Finset V) => b) α
  have hpos' : 0 < sol.assignProb (insert i S) ((Nat.le_add_right _ r').trans hSr') α' := hposS
  refine ⟨hSr', α', hpos', fun T hT => ?_⟩
  ext β
  ennreal_to_real
  rw [← assignProb_def, ← assignProb_def, conditionSet_assignProb, conditionSet_assignProb,
    conditionSucc_def, sol.conditionSet_jointAssignProb, sol.conditionSet_assignProb,
    ← sol.varProb_eq_assignProb (Nat.succ_le_succ (Nat.zero_le r)) i b]
  simp only [hag, ↓reduceIte, jointAssignProb_of_agree _ hag, div_div_div_cancel_right₀ hpos.ne',
    ← assignProb_def]
  rfl
end IteratedConditioning

/-! ### Pairwise mutual information, global correlation, and `α`-independence -/
section GlobalCorrelation
variable [Fintype D] (sol : LasserreSolution V D r E)
/-- Pairwise mutual information `I(X_i; X_j)` in bits (`2 ≤ r`)
[RaghavendraTan2012, Definition 4.1, p. 9]. -/
noncomputable def pairMutualInfo (h2 : 2 ≤ r) (i j : V) : ℝ := mutualInfo (sol.pairDist h2 i j)
theorem pairMutualInfo_def (h2 : 2 ≤ r) (i j : V) :
    sol.pairMutualInfo h2 i j = mutualInfo (sol.pairDist h2 i j) := by rfl
theorem pairMutualInfo_nonneg (h2 : 2 ≤ r) (i j : V) : 0 ≤ sol.pairMutualInfo h2 i j :=
  mutualInfo_nonneg _
scoped grind_pattern pairMutualInfo_nonneg => sol.pairMutualInfo h2 i j
theorem pairMutualInfo_le_log_card (h2 : 2 ≤ r) (i j : V) :
    sol.pairMutualInfo h2 i j ≤ Real.logb 2 (Fintype.card D) :=
  (mutualInfo_le_entropy_map_snd _).trans (entropy_le_log_card _)
theorem pairMutualInfo_symm (h2 : 2 ≤ r) (i j : V) :
    sol.pairMutualInfo h2 i j = sol.pairMutualInfo h2 j i := by
  rw [pairMutualInfo_def, pairMutualInfo_def, ← sol.pairDist_swap h2 i j, mutualInfo_map_swap]
/-- Weighted global correlation `E_{i, j ~ W}[I(X_i; X_j)]` in bits (`2 ≤ r`)
[RaghavendraTan2012, Definition 4.1, p. 9]. -/
noncomputable def globalCorrelation [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, W i * W j * sol.pairMutualInfo h2 i j
theorem globalCorrelation_def [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) :
    sol.globalCorrelation h2 W = ∑ i : V, ∑ j : V, W i * W j * sol.pairMutualInfo h2 i j := by rfl
theorem globalCorrelation_nonneg [Fintype V] (h2 : 2 ≤ r) {W : V → ℝ} (hW : ∀ i, 0 ≤ W i) :
    0 ≤ sol.globalCorrelation h2 W :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hW i) (hW j)) (sol.pairMutualInfo_nonneg h2 i j)
@[simp, scoped grind =] theorem restrict_pairMutualInfo {r' : ℕ} (hrr' : r' ≤ r) (h2 : 2 ≤ r')
    (i j : V) :
    (sol.restrict hrr').pairMutualInfo h2 i j = sol.pairMutualInfo (h2.trans hrr') i j := by
  rw [pairMutualInfo_def, pairMutualInfo_def, restrict_pairDist]
@[simp, scoped grind =] theorem restrict_globalCorrelation [Fintype V] {r' : ℕ} (hrr' : r' ≤ r)
    (h2 : 2 ≤ r') (W : V → ℝ) :
    (sol.restrict hrr').globalCorrelation h2 W = sol.globalCorrelation (h2.trans hrr') W := by
  simp only [globalCorrelation_def, restrict_pairMutualInfo]
/-- `α`-independence of a Lasserre solution under vertex distribution `W`
[RaghavendraTan2012, Definition 4.1, p. 9]. -/
def IsAlphaIndependent [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) (α : ℝ) : Prop :=
  sol.globalCorrelation h2 W ≤ α
theorem isAlphaIndependent_iff [Fintype V] (h2 : 2 ≤ r) (W : V → ℝ) (α : ℝ) :
    sol.IsAlphaIndependent h2 W α ↔ sol.globalCorrelation h2 W ≤ α := Iff.rfl
theorem IsAlphaIndependent.mono [Fintype V] {sol : LasserreSolution V D r E} {h2 : 2 ≤ r}
    {W : V → ℝ} {α α' : ℝ} (h : sol.IsAlphaIndependent h2 W α) (hle : α ≤ α') :
    sol.IsAlphaIndependent h2 W α' := h.trans hle
end GlobalCorrelation

/-! ### Pinsker bounds relating mutual information, covariance, and orthogonal vectors -/
theorem abs_pairCov_le_sqrt_two_mul_pairMutualInfo [Fintype D] (sol : LasserreSolution V D r E)
    (h2 : 2 ≤ r) (i : V) (a : D) (j : V) (b : D) :
    |sol.pairCov h2 i a j b| ≤ Real.sqrt (2 * sol.pairMutualInfo h2 i j) := by
  simpa only [pairCov_def, pairProb_def, varProb_def, pairMutualInfo_def,
    sol.pairDist_map_fst h2 i j, sol.pairDist_map_snd h2 i j] using
    abs_sub_mul_le_sqrt_two_mul_mutualInfo (sol.pairDist h2 i j) a b
theorem inv_two_mul_log_two_mul_sum_pairCov_sq_le_pairMutualInfo [Fintype D]
    (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) :
    (1 / (2 * Real.log 2)) * ∑ a : D, ∑ b : D, sol.pairCov h2 i a j b ^ 2 ≤
      sol.pairMutualInfo h2 i j := by
  simpa only [pairCov_def, pairProb_def, varProb_def, pairMutualInfo_def,
    sol.pairDist_map_fst h2 i j, sol.pairDist_map_snd h2 i j] using
    inv_two_mul_log_two_mul_sum_sq_le_mutualInfo (sol.pairDist h2 i j)
/-- **Raghavendra–Tan Lemma 5.2** [RaghavendraTan2012, p. 11]:
`|⟪w_i, w_j⟫| ≤ 4 √(2 I(X_i; X_j))`. -/
theorem abs_inner_boolOrthVec_le (sol : LasserreSolution V Bool r E) (h2 : 2 ≤ r) (i j : V) :
    |⟪sol.boolOrthVec (by omega) i, sol.boolOrthVec (by omega) j⟫| ≤
      4 * Real.sqrt (2 * sol.pairMutualInfo h2 i j) := by
  rw [sol.inner_boolOrthVec_eq h2 i j, ← sol.pairCov_def h2 i true j true, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  exact mul_le_mul_of_nonneg_left (sol.abs_pairCov_le_sqrt_two_mul_pairMutualInfo h2 i true j true)
    (by norm_num)

/-! ### Mutual-information chain-rule telescoping (Raghavendra–Tan Lemma 4.5) -/
section EntropyTelescoping
variable [Fintype V] [Fintype D]
/-- Weighted average single-variable entropy `E_{i ~ W}[H(X_i)]` in bits (`1 ≤ r`). -/
noncomputable def avgEntropy (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (W : V → ℝ) : ℝ :=
  ∑ i : V, W i * entropy (sol.varDist h1 i)
theorem avgEntropy_def (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (W : V → ℝ) :
    sol.avgEntropy h1 W = ∑ i : V, W i * entropy (sol.varDist h1 i) := by rfl
theorem avgEntropy_nonneg (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) {W : V → ℝ}
    (hW : ∀ i, 0 ≤ W i) : 0 ≤ sol.avgEntropy h1 W :=
  sum_nonneg fun i _ => mul_nonneg (hW i) (entropy_nonneg _)
theorem avgEntropy_le_log_card (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) :
    sol.avgEntropy h1 W ≤ Real.logb 2 (Fintype.card D) :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (entropy_le_log_card _) (hW0 i)).trans_eq
    (by rw [← sum_mul, hW1, one_mul])
/-- One-step expected value of `f` after sampling `i ~ W` and conditioning on `X_i ~ μ_i`. -/
noncomputable def stepConditionExpect (W : V → ℝ) (sol : LasserreSolution V D (r + 1) E)
    (f : LasserreSolution V D r E → ℝ) : ℝ :=
  ∑ i : V, W i * ∑ b : D,
    if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * f (sol.conditionSucc i b h)
    else 0
theorem stepConditionExpect_def (W : V → ℝ) (sol : LasserreSolution V D (r + 1) E)
    (f : LasserreSolution V D r E → ℝ) :
    stepConditionExpect W sol f = ∑ i : V, W i * ∑ b : D,
      if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
        sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * f (sol.conditionSucc i b h)
      else 0 := by rfl
theorem stepConditionExpect_linear (W : V → ℝ) (sol : LasserreSolution V D (r + 1) E)
    (a b : ℝ) (f g : LasserreSolution V D r E → ℝ) :
    stepConditionExpect W sol (fun s => a * f s + b * g s) =
      a * stepConditionExpect W sol f + b * stepConditionExpect W sol g := by
  simp only [stepConditionExpect, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
theorem stepConditionExpect_const {W : V → ℝ} (hW1 : ∑ i, W i = 1)
    (sol : LasserreSolution V D (r + 1) E) (c : ℝ) :
    stepConditionExpect W sol (fun _ => c) = c := by
  have h1 (i : V) : (∑ b : D, if _ : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * c else 0) = c := by
    rw [show _ = ∑ b : D, sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * c from
      sum_congr rfl fun b _ => by
        split_ifs with h
        · rfl
        · rw [le_antisymm (not_lt.mp h) (sol.varProb_nonneg ..), zero_mul],
      ← sum_mul, sol.sum_varProb_eq_one, one_mul]
  simp only [stepConditionExpect, h1, ← sum_mul, hW1, one_mul]
theorem stepConditionExpect_nonneg {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (sol : LasserreSolution V D (r + 1) E) {f : LasserreSolution V D r E → ℝ}
    (hf : ∀ s, 0 ≤ f s) : 0 ≤ stepConditionExpect W sol f :=
  sum_nonneg fun i _ => mul_nonneg (hW0 i) <| sum_nonneg fun _ _ => by
    split_ifs with h
    · exact mul_nonneg h.le (hf _)
    · exact le_rfl
theorem stepConditionExpect_obj {k : ℕ} {W : V → ℝ} (hW1 : ∑ i, W i = 1)
    (sol : LasserreSolution V D (r + 1) E) (I : WeightedGCSP V D k) (hk : k ≤ r) :
    stepConditionExpect W sol (fun s => s.obj I hk) = sol.obj I (hk.trans (Nat.le_succ r)) := by
  simp only [stepConditionExpect, sol.sum_varProb_mul_conditionSucc_obj I hk, ← sum_mul, hW1,
    one_mul]
/-- One-step entropy drop equals global correlation:
`E_j[H(X_j)] - E_{i ~ W, b ~ μ_i}[E_j[H(X_j | X_i = b)]] = E_{i, j ~ W}[I(X_i; X_j)]`. -/
theorem avgEntropy_sub_stepConditionExpect {W : V → ℝ} (hW1 : ∑ i, W i = 1)
    (sol : LasserreSolution V D (r + 1) E) (h1 : 1 ≤ r) :
    sol.avgEntropy (Nat.succ_le_succ (Nat.zero_le r)) W -
        stepConditionExpect W sol (fun s => s.avgEntropy h1 W) =
      sol.globalCorrelation (Nat.succ_le_succ h1) W := by
  have hce (i j : V) : (∑ b : D, if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b *
        entropy ((sol.conditionSucc i b h).varDist h1 j) else 0) =
      conditionalEntropy (sol.pairDist (Nat.succ_le_succ h1) i j) := by
    rw [conditionalEntropy_eq_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sol.pairDist_map_fst (Nat.succ_le_succ h1) i j, ← varProb_def]
    split_ifs with h
    · rw [sol.conditionSucc_varDist h1 i j b h]
    · rw [le_antisymm (not_lt.mp h) (sol.varProb_nonneg ..), zero_mul]
  rw [show stepConditionExpect W sol (fun s => s.avgEntropy h1 W) =
      ∑ i, ∑ j, W i * W j * conditionalEntropy (sol.pairDist (Nat.succ_le_succ h1) i j) by
      simp only [stepConditionExpect, avgEntropy]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [mul_assoc, ← mul_sum]
      congr 1
      trans ∑ b : D, ∑ j : V, W j *
          (if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
            sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b *
              entropy ((sol.conditionSucc i b h).varDist h1 j) else 0)
      · refine sum_congr rfl fun _ _ => ?_
        split_ifs <;> [rw [mul_sum]; simp]
        exact sum_congr rfl fun _ _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, hce i j],
    globalCorrelation, show sol.avgEntropy (Nat.succ_le_succ (Nat.zero_le r)) W =
      ∑ i, ∑ j, W i * W j * entropy (sol.varDist (Nat.succ_le_succ (Nat.zero_le r)) j) by
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hW1, one_mul, avgEntropy_def], ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by
      rw [← mul_sub, pairMutualInfo, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
        sol.pairDist_map_snd (Nat.succ_le_succ h1) i j]
/-- `t`-step iterated conditioning expectation reducing an `(l + t)`-round solution to `l` rounds.
-/
noncomputable def iterConditionExpect (W : V → ℝ) (l : ℕ) :
    ∀ (t : ℕ), LasserreSolution V D (l + t) E → (LasserreSolution V D l E → ℝ) → ℝ
  | 0, sol, f => f sol
  | t + 1, sol, f => stepConditionExpect W sol fun s => iterConditionExpect W l t s f
@[simp, scoped grind =] theorem iterConditionExpect_zero (W : V → ℝ) (l : ℕ)
    (sol : LasserreSolution V D l E) (f : LasserreSolution V D l E → ℝ) :
    iterConditionExpect W l 0 sol f = f sol := by rfl
@[simp, scoped grind =] theorem iterConditionExpect_succ (W : V → ℝ) (l t : ℕ)
    (sol : LasserreSolution V D (l + (t + 1)) E) (f : LasserreSolution V D l E → ℝ) :
    iterConditionExpect W l (t + 1) sol f =
      stepConditionExpect W sol fun s => iterConditionExpect W l t s f := by rfl
theorem iterConditionExpect_linear (W : V → ℝ) (l : ℕ) (a b : ℝ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) (f g : LasserreSolution V D l E → ℝ),
      iterConditionExpect W l t sol (fun s => a * f s + b * g s) =
        a * iterConditionExpect W l t sol f + b * iterConditionExpect W l t sol g
  | 0, _, _, _ => rfl
  | t + 1, _, _, _ => by
    simp only [iterConditionExpect_succ, iterConditionExpect_linear W l a b t,
      stepConditionExpect_linear]
theorem iterConditionExpect_const {W : V → ℝ} (hW1 : ∑ i, W i = 1) (l : ℕ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) (c : ℝ),
      iterConditionExpect W l t sol (fun _ => c) = c
  | 0, _, _ => rfl
  | t + 1, _, _ => by
    simp only [iterConditionExpect_succ, iterConditionExpect_const hW1 l t,
      stepConditionExpect_const hW1]
theorem iterConditionExpect_nonneg {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i) (l : ℕ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) {f : LasserreSolution V D l E → ℝ},
      (∀ s, 0 ≤ f s) → 0 ≤ iterConditionExpect W l t sol f
  | 0, sol, _, hf => hf sol
  | t + 1, sol, _, hf =>
    stepConditionExpect_nonneg hW0 sol fun s => iterConditionExpect_nonneg hW0 l t s hf
theorem iterConditionExpect_obj {k : ℕ} {W : V → ℝ} (hW1 : ∑ i, W i = 1) (l : ℕ)
    (I : WeightedGCSP V D k) (hk : k ≤ l) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E),
      iterConditionExpect W l t sol (fun s => s.obj I hk) =
        sol.obj I (hk.trans (Nat.le_add_right l t))
  | 0, _ => rfl
  | t + 1, sol => by
    simp only [iterConditionExpect_succ, iterConditionExpect_obj hW1 l I hk t]
    exact stepConditionExpect_obj hW1 sol I (hk.trans (Nat.le_add_right l t))
/-- Telescoping sum of expected conditioned global correlation across `t : Fin k`. -/
theorem sum_iterConditionExpect_globalCorrelation {W : V → ℝ} (hW1 : ∑ i, W i = 1) (l : ℕ)
    (hl2 : 2 ≤ l) :
    ∀ (k : ℕ) (sol : LasserreSolution V D (l + k) E),
      (∑ t : Fin k, iterConditionExpect W l t.val
          (sol.restrict (Nat.add_le_add_left t.isLt.le l))
          (fun s => s.globalCorrelation hl2 W)) =
        sol.avgEntropy (by omega) W -
          iterConditionExpect W l k sol (fun s => s.avgEntropy (by omega) W)
  | 0, _ => by simp
  | k + 1, sol => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have h0 : iterConditionExpect W l 0 (sol.restrict (Nat.add_le_add_left (Nat.zero_le _) l))
        (fun s => s.globalCorrelation hl2 W) =
        sol.globalCorrelation (hl2.trans (Nat.le_add_right l (k + 1))) W := by
      simp [restrict_globalCorrelation]
    have hstep : ∑ t : Fin k, iterConditionExpect W l (t.val + 1)
          (sol.restrict (Nat.add_le_add_left (Nat.succ_le_succ t.isLt.le) l))
          (fun s => s.globalCorrelation hl2 W) =
        stepConditionExpect W sol (fun s => 1 * s.avgEntropy (show 1 ≤ l + k by omega) W +
          (-1) * iterConditionExpect W l k s (fun s' => s'.avgEntropy (by omega) W)) := by
      simp_rw [show ∀ s : LasserreSolution V D (l + k) E,
          1 * s.avgEntropy (show 1 ≤ l + k by omega) W +
            (-1) * iterConditionExpect W l k s (fun s' => s'.avgEntropy (by omega) W) =
          ∑ t : Fin k, iterConditionExpect W l t.val
            (s.restrict (Nat.add_le_add_left t.isLt.le l))
            (fun s' => s'.globalCorrelation hl2 W) from fun s => by
          rw [sum_iterConditionExpect_globalCorrelation hW1 l hl2 k s]
          ring]
      simp only [iterConditionExpect_succ, stepConditionExpect]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      by_cases hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le (l + k))) i b
      · rw [dite_eq_left hpos, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        have hpos' : 0 < (sol.restrict (Nat.add_le_add_left (Nat.succ_le_succ t.isLt.le) l)).varProb
            (Nat.succ_le_succ (Nat.zero_le (l + t.val))) i b := by rwa [restrict_varProb]
        rw [dite_eq_left hpos', restrict_conditionSucc, restrict_varProb]
      · rw [dite_eq_right hpos]
        exact sum_eq_zero fun _ _ => by rw [dite_eq_right (by rwa [restrict_varProb])]
    rw [h0, hstep, stepConditionExpect_linear, ← iterConditionExpect_succ]
    linarith [sol.avgEntropy_sub_stepConditionExpect hW1 (show 1 ≤ l + k by omega)]
/-- **Raghavendra–Tan Lemma 4.5** [RaghavendraTan2012, p. 10]: among `t ∈ {0, …, k - 1}` (`0 < k`,
`2 ≤ l`), some step `t` has expected conditioned global correlation at most `log₂ |D| / k`. -/
theorem exists_step_iterConditionExpect_globalCorrelation_le {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) {l k : ℕ} (hl2 : 2 ≤ l) (hk : 0 < k)
    (sol : LasserreSolution V D (l + k) E) :
    ∃ (t : Fin k), iterConditionExpect W l t.val
        (sol.restrict (Nat.add_le_add_left t.isLt.le l))
        (fun s => s.globalCorrelation hl2 W) ≤ Real.logb 2 (Fintype.card D) / k := by
  have hsum : ∑ t : Fin k, iterConditionExpect W l t.val
      (sol.restrict (Nat.add_le_add_left t.isLt.le l))
      (fun s => s.globalCorrelation hl2 W) ≤ Real.logb 2 (Fintype.card D) := by
    rw [sum_iterConditionExpect_globalCorrelation hW1 l hl2 k sol]
    linarith [iterConditionExpect_nonneg hW0 l k sol fun s => s.avgEntropy_nonneg (by omega) hW0,
      sol.avgEntropy_le_log_card (by omega) hW0 hW1]
  by_contra h
  push Not at h
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin k)) fun t _ => h t
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')] at hlt
  linarith

/-! ### Existential seed-set conditioning core of Raghavendra–Tan Theorem 4.6 -/
private theorem exists_conditionSucc_le_stepConditionExpect {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∑ i, W i = 1) (sol : LasserreSolution V D (r + 1) E)
    (f : LasserreSolution V D r E → ℝ) :
    ∃ (i : V) (b : D) (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b),
      f (sol.conditionSucc i b hpos) ≤ stepConditionExpect W sol f := by
  let pW : PMF V := PMF.ofFintype (fun i => ENNReal.ofReal (W i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hW0 i), hW1, ENNReal.ofReal_one])
  let g (i : V) : ℝ := ∑ b : D,
    if hp : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * f (sol.conditionSucc i b hp)
    else 0
  obtain ⟨i, _, hi⟩ := exists_mem_support_le_expect pW g
  have hEW : PMF.expect pW g = stepConditionExpect W sol f := by
    simp only [PMF.expect, pW, PMF.ofFintype_apply, stepConditionExpect, g]
    exact sum_congr rfl fun v _ => by rw [ENNReal.toReal_ofReal (hW0 v)]
  let hfun (b : D) : ℝ :=
    if hp : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
      f (sol.conditionSucc i b hp)
    else 0
  obtain ⟨b, hb, hfb⟩ :=
    exists_mem_support_le_expect (sol.varDist (Nat.succ_le_succ (Nat.zero_le r)) i) hfun
  have hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b := by
    rw [varProb_def]
    exact toReal_apply_pos _ hb
  have hEb : PMF.expect (sol.varDist (Nat.succ_le_succ (Nat.zero_le r)) i) hfun = g i := by
    refine sum_congr rfl fun c _ => ?_
    simp only [hfun, ← varProb_def]
    split_ifs with hp
    · rfl
    · rw [mul_zero]
  exact ⟨i, b, hpos, by
    simpa only [hfun, hpos, ↓reduceDIte] using hfb.trans (hEb.trans_le (hi.trans_eq hEW))⟩
/-- Probabilistic method over `iterConditionExpect`: any `localDist`-invariant functional `f` is
attained at or below its `t`-step expectation by conditioning on some seed set `S` with `|S| ≤ t`.
-/
theorem exists_conditionSet_le_iterConditionExpect {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∑ i, W i = 1) (l : ℕ) :
    ∀ (t : ℕ) (sol : LasserreSolution V D (l + t) E) (f : LasserreSolution V D l E → ℝ),
      (∀ s₁ s₂ : LasserreSolution V D l E,
        (∀ S hS, s₁.localDist S hS = s₂.localDist S hS) → f s₁ = f s₂) →
      ∃ (S : Finset V) (hS : S.card ≤ t) (α : ↥S → D)
        (hpos : 0 < sol.assignProb S (by omega) α),
        f (sol.conditionSet S (by omega) α hpos) ≤ iterConditionExpect W l t sol f
  | 0, sol, _, hf =>
    have h0 : (∅ : Finset V).card ≤ l + 0 := by rw [card_empty]; exact Nat.zero_le _
    have hpos : 0 < sol.assignProb ∅ h0 isEmptyElim := by rw [sol.assignProb_empty h0]; norm_num
    ⟨∅, by simp, isEmptyElim, hpos, le_of_eq (hf _ sol (sol.conditionSet_empty_localDist hpos))⟩
  | t + 1, sol, f, hf => by
    obtain ⟨i, b, hposb, hstep⟩ :=
      exists_conditionSucc_le_stepConditionExpect hW0 hW1 sol fun s => iterConditionExpect W l t s f
    obtain ⟨S, hS, α, hposS, hle⟩ :=
      exists_conditionSet_le_iterConditionExpect hW0 hW1 l t (sol.conditionSucc i b hposb) f hf
    obtain ⟨_, α', hpos', hdist⟩ :=
      sol.exists_insert_conditionSet_of_conditionSucc i b hposb S (r' := l)
        ((Nat.add_le_add_right hS l).trans (Nat.add_comm t l ▸ le_rfl)) α hposS
    exact ⟨insert i S, (card_insert_le i S).trans (Nat.succ_le_succ hS), α', hpos',
      (hf _ _ hdist) ▸ hle.trans hstep⟩
/-- General nonnegative martingale seed-set conditioning engine underlying the existential core of
[RaghavendraTan2012, Theorem 4.6, pp. 10--11]: given a caller-supplied `(l + m)`-round solution
`sol`, any `localDist`-invariant nonnegative `score` with initial value at most `1` and preserved
in expectation by `iterConditionExpect` admits a seed `(S, xS)` with `|S| < m` yielding an
`α`-independent `l`-round solution with `score s' ≤ score (sol.restrict _) + α`. SDP solving and
algorithmic runtime are left open. -/
theorem exists_conditionSet_alphaIndependent_of_score {l m : ℕ} {W : V → ℝ}
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) (hl2 : 2 ≤ l) (hm : 0 < m)
    {α : ℝ} (hα : 0 < α) (hm_bound : Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / (1 + α))
    (sol : LasserreSolution V D (l + m) E) (score : LasserreSolution V D l E → ℝ)
    (hinv : ∀ s₁ s₂ : LasserreSolution V D l E,
      (∀ S hS, s₁.localDist S hS = s₂.localDist S hS) → score s₁ = score s₂)
    (h0 : ∀ s, 0 ≤ score s) (h1 : score (sol.restrict (Nat.le_add_right l m)) ≤ 1)
    (hmart : ∀ (t : Fin m),
      iterConditionExpect W l t.val (sol.restrict (Nat.add_le_add_left t.isLt.le l)) score =
        score (sol.restrict (Nat.le_add_right l m))) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D)
      (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (by omega) xS hpos).IsAlphaIndependent hl2 W α ∧
      score (sol.conditionSet S (by omega) xS hpos) ≤
        score (sol.restrict (Nat.le_add_right l m)) + α := by
  obtain ⟨t, hcorr⟩ :=
    exists_step_iterConditionExpect_globalCorrelation_le hW0 hW1 hl2 hm sol
  set μ := score (sol.restrict (Nat.le_add_right l m))
  have hdpos : 0 < μ + α := by linarith [h0 (sol.restrict (Nat.le_add_right l m))]
  let f (s : LasserreSolution V D l E) : ℝ :=
    (μ + α)⁻¹ * score s + α⁻¹ * s.globalCorrelation hl2 W
  have hEf : iterConditionExpect W l t.val (sol.restrict (Nat.add_le_add_left t.isLt.le l)) f ≤
      1 := by
    rw [iterConditionExpect_linear, hmart t]
    have h1' := (mul_le_mul_of_nonneg_left (hcorr.trans hm_bound) (inv_nonneg.mpr hα.le)).trans_eq
      (by field_simp : α⁻¹ * (α ^ 2 / (1 + α)) = α / (1 + α))
    have h2' := div_le_div_of_nonneg_left hα.le hdpos
      (show μ + α ≤ 1 + α by linarith [h1])
    linarith [show (μ + α)⁻¹ * μ + α / (μ + α) = 1 by
      rw [inv_mul_eq_div, ← add_div, div_self hdpos.ne']]
  obtain ⟨S, hS, xS, hpos, hle⟩ := exists_conditionSet_le_iterConditionExpect hW0 hW1 l t.val
    (sol.restrict (Nat.add_le_add_left t.isLt.le l)) f fun s₁ s₂ hd => by
      simp only [f, hinv s₁ s₂ hd, globalCorrelation_def, pairMutualInfo_def, pairDist_def, hd]
  have hpos' : 0 < sol.assignProb S (by omega) xS := by rwa [restrict_assignProb] at hpos
  rw [sol.restrict_conditionSet (r₁ := l) (Nat.add_le_add_left t.isLt.le l) S (by omega) xS hpos']
    at hle
  let s' := sol.conditionSet S (r' := l) (by omega) xS hpos'
  have hfs' : (μ + α)⁻¹ * score s' + α⁻¹ * s'.globalCorrelation hl2 W ≤ 1 := hle.trans hEf
  have ht1 : 0 ≤ (μ + α)⁻¹ * score s' := mul_nonneg (by positivity) (h0 s')
  have ht2 : 0 ≤ α⁻¹ * s'.globalCorrelation hl2 W :=
    mul_nonneg (by positivity) (s'.globalCorrelation_nonneg hl2 hW0)
  exact ⟨S, Nat.lt_of_le_of_lt hS t.isLt, xS, hpos',
    (s'.isAlphaIndependent_iff hl2 W α).mpr <| by
      linarith [(inv_mul_le_iff₀ hα).mp (show α⁻¹ * s'.globalCorrelation hl2 W ≤ 1 by linarith)],
    by linarith [(inv_mul_le_iff₀ hdpos).mp (show (μ + α)⁻¹ * score s' ≤ 1 by linarith)]⟩
section Theorem46
variable {k l m : ℕ} {W : V → ℝ} (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) (hl2 : 2 ≤ l)
  (hk : k ≤ l) (hm : 0 < m) (I : WeightedGCSP V D k) (hw : I.NonnegWeights)
  (hb : I.PayoffBounded 0 1) (htw : I.totalWeight ≤ 1) {α : ℝ} (hα : 0 < α)
  (hm_bound : Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / (1 + α))
include hW0 hW1 hw hb htw hα hm_bound
/-- Existential seed-set conditioning core of **Raghavendra–Tan Theorem 4.6** (maximization)
[RaghavendraTan2012, pp. 10--11]: from a caller-supplied `(l + m)`-round solution `sol`, there
exists a conditioning seed `(S, xS)` with `|S| < m` yielding an `α`-independent `l`-round solution
of objective at least `sol.obj I - α` (SDP solving and algorithmic runtime left open). -/
theorem exists_conditionSet_alphaIndependent_max (sol : LasserreSolution V D (l + m) E) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (by omega) xS hpos).IsAlphaIndependent hl2 W α ∧
      sol.obj I (by omega) - α ≤ (sol.conditionSet S (by omega) xS hpos).obj I hk := by
  obtain ⟨S, hS, xS, hpos, hind, hsc⟩ := exists_conditionSet_alphaIndependent_of_score hW0 hW1 hl2
    hm hα hm_bound sol (fun s => 1 * (1 : ℝ) + (-1) * s.obj I hk)
    (fun _ _ hd => by simp only [obj_def, constraintDist_def, hd])
    (fun s => by linarith [s.obj_le_totalWeight_mul hk hw hb])
    (by linarith [(sol.restrict (Nat.le_add_right l m)).totalWeight_mul_le_obj hk hw hb])
    (fun t => by
      rw [iterConditionExpect_linear, iterConditionExpect_const hW1,
        iterConditionExpect_obj hW1 l I hk t.val, restrict_obj, restrict_obj])
  exact ⟨S, hS, xS, hpos, hind, by rw [restrict_obj] at hsc; linarith⟩
/-- Existential seed-set conditioning core of **Raghavendra–Tan Theorem 4.6** (minimization)
[RaghavendraTan2012, pp. 10--11]: from a caller-supplied `(l + m)`-round solution `sol`, there
exists a conditioning seed `(S, xS)` with `|S| < m` yielding an `α`-independent `l`-round solution
of objective at most `sol.obj I + α` (SDP solving and algorithmic runtime left open). -/
theorem exists_conditionSet_alphaIndependent_min (sol : LasserreSolution V D (l + m) E) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (by omega) xS hpos).IsAlphaIndependent hl2 W α ∧
      (sol.conditionSet S (by omega) xS hpos).obj I hk ≤ sol.obj I (by omega) + α := by
  obtain ⟨S, hS, xS, hpos, hind, hsc⟩ := exists_conditionSet_alphaIndependent_of_score hW0 hW1 hl2
    hm hα hm_bound sol (fun s => s.obj I hk)
    (fun _ _ hd => by simp only [obj_def, constraintDist_def, hd])
    (fun s => by simpa using s.totalWeight_mul_le_obj hk hw hb)
    (((sol.restrict (Nat.le_add_right l m)).obj_le_totalWeight_mul hk hw hb).trans (by linarith))
    (fun t => by rw [iterConditionExpect_obj hW1 l I hk t.val, restrict_obj, restrict_obj])
  exact ⟨S, hS, xS, hpos, hind, by rwa [restrict_obj] at hsc⟩
end Theorem46
private theorem logb_div_le_of_ceil_two {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m) :
    Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / (1 + α) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hceil : 2 * Real.logb 2 (Fintype.card D) / α ^ 2 ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hm)
  have hdiv : Real.logb 2 (Fintype.card D) / m ≤ α ^ 2 / 2 := by
    rw [div_le_iff₀ hm_pos]
    linarith [(div_le_iff₀ (sq_pos_of_pos hα0)).mp hceil]
  exact hdiv.trans (div_le_div_of_nonneg_left (sq_nonneg α) (by linarith) (by linarith))
section Theorem46Ceil
variable {k l m : ℕ} (spec : CardinalitySpec V D) (hl2 : 2 ≤ l) (hk : k ≤ l)
  (I : WeightedGCSP V D k) (hw : I.NonnegWeights) (hb : I.PayoffBounded 0 1)
  (htw : I.totalWeight ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
include hw hb htw hα0 hα1
/-- Existential seed-set conditioning core of Theorem 4.6 (maximization) at
`m ≥ ⌈2 log₂ |D| / α²⌉ + 1` (sharper than the `4 log₂ |D| / α²` constant stated in
[RaghavendraTan2012, Theorem 4.6, p. 10]), preserving `SatisfiesCardinality` from a caller-supplied
`(l + m)`-round solution relative to `sol.obj` (SDP solving and algorithmic runtime left open). -/
theorem exists_conditionSet_alphaIndependent_max_of_ceil
    (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality spec) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (r' := l) (by omega) xS hpos).SatisfiesCardinality spec ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).IsAlphaIndependent hl2 spec.vertexWeight α ∧
      sol.obj I (by omega) - α ≤ (sol.conditionSet S (r' := l) (by omega) xS hpos).obj I hk := by
  obtain ⟨S, hS, xS, hpos, hind, hobj⟩ := exists_conditionSet_alphaIndependent_max
    spec.vertexWeight_nonneg spec.sum_vertexWeight hl2 hk (by omega) I hw hb htw hα0
    (logb_div_le_of_ceil_two hα0 hα1 hm) sol
  exact ⟨S, hS, xS, hpos, conditionSet_satisfiesCardinality hcard S (r' := l) _ xS hpos, hind, hobj⟩
/-- Existential seed-set conditioning core of Theorem 4.6 (minimization) at
`m ≥ ⌈2 log₂ |D| / α²⌉ + 1` (sharper than the `4 log₂ |D| / α²` constant stated in
[RaghavendraTan2012, Theorem 4.6, p. 10]), preserving `SatisfiesCardinality` from a caller-supplied
`(l + m)`-round solution relative to `sol.obj` (SDP solving and algorithmic runtime left open). -/
theorem exists_conditionSet_alphaIndependent_min_of_ceil
    (hm : Nat.ceil (2 * Real.logb 2 (Fintype.card D) / α ^ 2) + 1 ≤ m)
    (sol : LasserreSolution V D (l + m) E) (hcard : sol.SatisfiesCardinality spec) :
    ∃ (S : Finset V) (hS : S.card < m) (xS : ↥S → D) (hpos : 0 < sol.assignProb S (by omega) xS),
      (sol.conditionSet S (r' := l) (by omega) xS hpos).SatisfiesCardinality spec ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).IsAlphaIndependent hl2 spec.vertexWeight α ∧
      (sol.conditionSet S (r' := l) (by omega) xS hpos).obj I hk ≤ sol.obj I (by omega) + α := by
  obtain ⟨S, hS, xS, hpos, hind, hobj⟩ := exists_conditionSet_alphaIndependent_min
    spec.vertexWeight_nonneg spec.sum_vertexWeight hl2 hk (by omega) I hw hb htw hα0
    (logb_div_le_of_ceil_two hα0 hα1 hm) sol
  exact ⟨S, hS, xS, hpos, conditionSet_satisfiesCardinality hcard S (r' := l) _ xS hpos, hind, hobj⟩
end Theorem46Ceil
end EntropyTelescoping
end LasserreSolution

/-! ### Categorical variance and covariance bounds (BRS11 Lemmas 5.1--5.2) -/
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] [Fintype D] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **BRS11 Lemma 5.1** [BarakRaghavendraSteurer2011, p. 11]: twice the statistical distance between
`pairDist i j` and the product of its marginals equals `∑_{a, b} |Cov(X_{ia}, X_{jb})|`. -/
theorem two_mul_dist_pairDist_prodMarginals (sol : LasserreSolution V D r E) (h2 : 2 ≤ r)
    (i j : V) :
    2 * dist (sol.pairDist h2 i j)
        ((sol.varDist (by omega) i).bind fun a => (sol.varDist (by omega) j).map (a, ·)) =
      ∑ a : D, ∑ b : D, |sol.pairCov h2 i a j b| := by
  rw [dist_eq, Fintype.sum_prod_type, mul_div_cancel₀ _ two_ne_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, pairCov_def, pairProb_def, varProb_def,
      varProb_def]
/-- Categorical variance `∑_a Pr[X_i = a] (1 - Pr[X_i = a])` of variable `X_i`
[BarakRaghavendraSteurer2011, Section 5, p. 11]. -/
noncomputable def varCatVar (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (i : V) : ℝ :=
  ∑ a : D, sol.varProb h1 i a * (1 - sol.varProb h1 i a)
theorem varCatVar_def (sol : LasserreSolution V D r E) (h1 : 1 ≤ r) (i : V) :
    sol.varCatVar h1 i = ∑ a : D, sol.varProb h1 i a * (1 - sol.varProb h1 i a) := by rfl
/-- Expected conditional categorical variance `E_{X_j}[Var(X_i | X_j)]`
[BarakRaghavendraSteurer2011, Lemma 5.2, p. 11]. -/
noncomputable def expectedCondCatVar (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) : ℝ :=
  ∑ b : D, sol.varProb (by omega) j b *
    ∑ a : D, (conditionalSnd (sol.pairDist h2 j i) b a).toReal *
      (1 - (conditionalSnd (sol.pairDist h2 j i) b a).toReal)
theorem expectedCondCatVar_def (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) :
    sol.expectedCondCatVar h2 i j = ∑ b : D, sol.varProb (by omega) j b *
      ∑ a : D, (conditionalSnd (sol.pairDist h2 j i) b a).toReal *
        (1 - (conditionalSnd (sol.pairDist h2 j i) b a).toReal) := by rfl
/-- Pairwise indicator covariance under `pairDist j i` agrees with `pairCov i a j b`. -/
theorem cov_pairDist_ind [DecidableEq D] (sol : LasserreSolution V D r E) (h2 : 2 ≤ r)
    (i : V) (a : D) (j : V) (b : D) :
    PMF.cov (sol.pairDist h2 j i) (fun q => if q.2 = a then 1 else 0)
        (fun q => if q.1 = b then 1 else 0) = sol.pairCov h2 i a j b := by
  rw [cov_eq_expect_mul_sub, pairCov_def, sol.pairProb_symm h2 i j a b]
  have hmarg (proj : D × D → D) (c : D) :
      PMF.expect (sol.pairDist h2 j i) (fun q => if proj q = c then (1 : ℝ) else 0) =
        ((sol.pairDist h2 j i).map proj c).toReal := by
    rw [PMF.expect, ← sum_map_mul (sol.pairDist h2 j i) proj
        (fun x => if x = c then (1 : ℝ) else 0),
      sum_eq_single c (fun _ _ hx => by simp [hx]) (by simp)]
    simp
  rw [hmarg Prod.snd a, hmarg Prod.fst b, sol.pairDist_map_snd, sol.pairDist_map_fst,
    ← varProb_def, ← varProb_def, show PMF.expect (sol.pairDist h2 j i)
      (fun q => (if q.2 = a then (1 : ℝ) else 0) * if q.1 = b then 1 else 0) =
      sol.pairProb h2 j i b a by
    rw [PMF.expect, sum_eq_single (b, a) (fun q _ hq => by
        by_cases h1 : q.1 = b
        · by_cases h2 : q.2 = a
          · exact absurd (Prod.ext h1 h2) hq
          · simp [h1, h2]
        · simp [h1]) (by simp)]
    simp [pairProb_def]]
/-- **BRS11 Lemma 5.2** [BarakRaghavendraSteurer2011, p. 11]:
`Var(X_i) - E_{X_j}[Var(X_i | X_j)] ≥ (1 / |D|) ∑_{a, b} Cov(X_{ia}, X_{jb})² / Var(X_{jb})`. -/
theorem varCatVar_sub_expectedCondCatVar_ge
    (sol : LasserreSolution V D r E) (h2 : 2 ≤ r) (i j : V) :
    (1 / (Fintype.card D : ℝ)) * ∑ a : D, ∑ b : D,
        sol.pairCov h2 i a j b ^ 2 /
          (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b)) ≤
      sol.varCatVar (by omega) i - sol.expectedCondCatVar h2 i j := by
  classical
  let p := sol.pairDist h2 j i
  have : Nonempty D := ⟨(sol.varDist (by omega) i).support_nonempty.choose⟩
  have hcard : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (a : D) :
      (1 / (Fintype.card D : ℝ)) * ∑ b : D, sol.pairCov h2 i a j b ^ 2 /
          (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b)) ≤
        sol.varProb (by omega) i a * (1 - sol.varProb (by omega) i a) -
          ∑ b : D, sol.varProb (by omega) j b *
            ((conditionalSnd p b a).toReal * (1 - (conditionalSnd p b a).toReal)) := by
    let Xa : D × D → ℝ := fun q => if q.2 = a then 1 else 0
    have hVxa : PMF.variance p Xa =
        sol.varProb (by omega) i a * (1 - sol.varProb (by omega) i a) := by
      rw [show Xa = (fun x => if x = a then (1 : ℝ) else 0) ∘ Prod.snd from rfl,
        ← variance_map, sol.pairDist_map_snd h2 j i, variance_ind, ← varProb_def]
    have hEcv : expectedCondVar p Prod.fst Xa = ∑ b : D, sol.varProb (by omega) j b *
        ((conditionalSnd p b a).toReal * (1 - (conditionalSnd p b a).toReal)) := by
      rw [expectedCondVar_def, PMF.expect, sol.pairDist_map_fst h2 j i]
      refine sum_congr rfl fun b _ => congrArg₂ (· * ·) (varProb_def ..).symm ?_
      have hc : (conditionalSnd (p.map fun q => (q.1, q)) b).map Prod.snd = conditionalSnd p b := by
        simpa only [show (p.map fun q : D × D => (q.1, q.2)) = p from PMF.map_id p] using
          map_conditionalSnd_eq p Prod.fst Prod.snd b
      rw [show Xa = (fun x => if x = a then (1 : ℝ) else 0) ∘ Prod.snd from rfl,
        ← variance_map, hc, variance_ind]
    have hpt (b : D) : sol.pairCov h2 i a j b ^ 2 /
        (sol.varProb (by omega) j b * (1 - sol.varProb (by omega) j b)) ≤
        PMF.variance p Xa - expectedCondVar p Prod.fst Xa := by
      have hle := expectedCondVar_le_comp p Prod.fst (fun y => decide (y = b)) Xa
      rw [expectedCondVar_bool, show (fun q : D × D => if ((fun y => decide (y = b)) ∘ Prod.fst) q
          then (1 : ℝ) else 0) = (fun x => if x = b then (1 : ℝ) else 0) ∘ Prod.fst from
          funext fun _ => by simp,
        ← variance_map, sol.pairDist_map_fst h2 j i, variance_ind, ← varProb_def,
        show ((fun x => if x = b then (1 : ℝ) else 0) ∘ Prod.fst) =
          fun q => if q.1 = b then 1 else 0 from rfl, sol.cov_pairDist_ind h2 i a j b] at hle
      linarith
    rw [← hVxa, ← hEcv, one_div_mul_eq_div, div_le_iff₀ hcard]
    exact (sum_le_sum fun b _ => hpt b).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring)
  rw [mul_sum]
  refine (sum_le_sum fun a _ => hterm a).trans_eq ?_
  rw [sum_sub_distrib, varCatVar_def, expectedCondCatVar_def]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm
end LasserreSolution

/-! ### Inline boundary and non-vacuity witness -/
private example :
    let spec := CardinalitySpec.bisection (V := Fin 2)
    let sol := LasserreSolution.ofIntegral (E := ℝ) 3 (u := (1 : ℝ)) (by simp)
      (fun i : Fin 2 => decide (i = 0))
    sol.IsAlphaIndependent (by omega) spec.vertexWeight 0 ∧
      |⟪sol.boolOrthVec (by omega) 0, sol.boolOrthVec (by omega) 1⟫| ≤
        4 * Real.sqrt (2 * sol.pairMutualInfo (by omega) 0 1) := by
  refine ⟨?_, LasserreSolution.abs_inner_boolOrthVec_le _ (by omega) 0 1⟩
  rw [LasserreSolution.isAlphaIndependent_iff, LasserreSolution.globalCorrelation_def]
  have hmi (i j : Fin 2) : (LasserreSolution.ofIntegral (E := ℝ) 3 (u := (1 : ℝ)) (by simp)
      (fun k : Fin 2 => decide (k = 0))).pairMutualInfo (by omega) i j = 0 := by
    simp [LasserreSolution.pairMutualInfo_def, mutualInfo_eq_zero_iff,
      LasserreSolution.pairDist_def, LasserreSolution.ofIntegral_localDist, PMF.map]
  simp [hmi]
end Cslib.Algorithms.Optimization.SDP.Cardinality
