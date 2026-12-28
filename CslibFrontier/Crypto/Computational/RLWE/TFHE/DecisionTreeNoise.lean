/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.DecisionTree
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Bounds for TFHE Oblivious Decision Trees and Forests

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.DecisionTree` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise`, defining probabilistic
decoding-error games, guarded tail-union bounds, independent sub-Gaussian specializations, and
exact `= 1` true-target feature-shift failure theorems for oblivious TFHE decision trees
(`tfheDecisionTreeLWE`) and weighted decision forests (`tfheDecisionForest`) (background:
[ChillottiGamaGeorgievaIzabachene2016], [ChillottiGamaGeorgievaIzabachene2017],
[GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Failure games (`tfheDecisionTreeFailureGame`, `tfheDecisionForestFailureGame`)**: sample
   binary LWE secret `s_in ← sInLaw`, integer RLWE secret `S ← sRLWELaw`, evaluation keys
   `(cbk, ksk) ← wopPBSEvalKeyLaw`, uniform feature masks
   `aFeat ← PMF.uniformOfFintype (Fin numFeat → Fin n → ZMod q)`, and feature errors
   `eFeat ← PMF.piFin featErrLaws`; encrypt `x f` at half-torus scale `⌊q / (2 * M)⌋`; evaluate
   `tfheDecisionTreeLWE` (or `tfheDecisionForest`); and return `true` iff
   `ZMod.modulusSwitch P_out` fails to recover `(t.eval (thresholdPred x) : ZMod P_out)` (or
   `(F.eval x : ZMod P_out)`).
2. **Guarded tail-union bounds and sub-Gaussian specializations**
   (`succProbability_tfheDecisionTreeFailureGame_le`,
   `succProbability_tfheDecisionTreeFailureGame_le_of_subgaussian`,
   `succProbability_tfheDecisionForestFailureGame_le`,
   `succProbability_tfheDecisionForestFailureGame_le_of_subgaussian`): reuse
   `toOuterMeasure_circuitBootKeyLaw_bind_le`, `toOuterMeasure_lweKskLaw_bind_le`,
   `Probability.PMF.toOuterMeasure_piFin_exists_le`, `RLWE.toOuterMeasure_polyOfCoeffLaw_le`,
   `bkErrLawOfCoeff_tail_subgaussian_le`, `pfksErrLaw_tail_subgaussian_le`, and
   `kskErrLaw_tail_subgaussian_le`. Nontrivial hypotheses and output budgets are guarded on
   `P_out ≠ 1 →` (collapsing the RHS to `0` at `P_out = 1`); key, secret, feature-error, modulus,
   and evaluation-bundle hypotheses are guarded on `t.depth ≠ 0 →` (tree) or
   `(∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →` (forest); `s_in` weight tails are guarded on
   `W < n →`; and bootstrapping-key tails `hbk` are guarded on `n ≠ 0 →` (collapsing `δ_bk` to
   `0` at `n = 0`).
3. **Exact `= 1` true-target feature-shift failure**
   (`succProbability_tfheDecisionTreeFailureGame_shift_eq_one`,
   `succProbability_tfheDecisionForestFailureGame_shift_eq_one`): shifting one feature error law
   `featErrLaws f₀` by `(δx * (q / (2 * M) : ℕ) : ℤ)` turns the encrypted feature vector `x` into
   `x' := Function.update x f₀ (x f₀ + δx)` with zero wrap-around error growth, forcing exact
   failure probability `1` against the original target whenever `x'` changes the prediction modulo
   `P_out`.

## Scope

* All upper bounds lift the deterministic worst-case guarantees `tfheDecisionTree_decode_correct`
  and `tfheDecisionForest_decode_correct`: randomness across `s_in`, `S`, `cbk`, `ksk`, feature
  masks, and feature errors is mutually independent. No variance-based bound for threshold
  comparison, circuit bootstrapping, CMux composition, or forest aggregation is proved here.
* Feature-error bounds quantify over every `f : Fin numFeat` and charge `∑ f, δ_in f` because the
  underlying deterministic bundle `ValidDecisionTreeEval` requires `e_in_le : ∀ f, |e_in f| ≤ B_in`
  in `CslibFrontier.Crypto.Computational.RLWE.TFHE.DecisionTree`.
* Feature errors use `Probability.PMF.piFin` because `ℤ` is infinite (whereas
  `Probability.PMF.pi` requires `[Finite]`); independent key-error laws in the sub-Gaussian
  specializations use `Probability.PMF.pi` via `bkErrLawOfCoeff`, `pfksErrLawOfCoeff`,
  `kskErrLaw_tail_subgaussian_le`, and `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
* **Total-division convention.** The sub-Gaussian theorems impose no positivity hypothesis on the
  variance proxies `(σ_* : ℝ≥0)`: at `σ = 0`, Lean's division yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving the trivial per-coordinate bound
  `2 * 1 = 2`.
* **Instance placement.** Both failure games and the four `P_out ≠ 1`-guarded upper-bound theorems
  carry `[NeZero q]` (required by `PMF.uniformOfFintype` and `wopPBSEvalKeyLaw`, since `hbudget`
  is inactive at `P_out = 1`). Both `*_shift_eq_one` theorems omit `[NeZero q]` and derive it from
  their unconditional `hbudget : ... < q`; their mismatch hypothesis `hne` automatically rules out
  `P_out = 1` and forces `t.depth ≠ 0` (resp. a nonzero-weight non-leaf tree in `F`).
* Both games execute `tfheDecisionTreeLWE` / `tfheDecisionForest` directly with no
  `PMF.pure false` short-circuits. Computational hardness assumptions, circular security, and
  runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeFailureGame`: probabilistic decoding-error game for
  `tfheDecisionTreeLWE`.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestFailureGame`: probabilistic decoding-error game for
  `tfheDecisionForest`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheDecisionTreeFailureGame_le`: guarded tail union
  bound on `tfheDecisionTreeFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheDecisionTreeFailureGame_le_of_subgaussian`:
  independent sub-Gaussian specialization of `succProbability_tfheDecisionTreeFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheDecisionTreeFailureGame_shift_eq_one`: exact `= 1`
  true-target failure of `tfheDecisionTreeFailureGame` under a single-feature error shift.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheDecisionForestFailureGame_le`: guarded tail union
  bound on `tfheDecisionForestFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheDecisionForestFailureGame_le_of_subgaussian`:
  independent sub-Gaussian specialization of `succProbability_tfheDecisionForestFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheDecisionForestFailureGame_shift_eq_one`: exact `= 1`
  true-target failure of `tfheDecisionForestFailureGame` under a single-feature error shift.

## References

Background references only.

* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology –
  ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016][ChillottiGamaGeorgievaIzabachene2016].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Packed
  Homomorphic Operations and Efficient Circuit Bootstrapping for TFHE*, Advances in Cryptology –
  ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017][ChillottiGamaGeorgievaIzabachene2017].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology – CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013][GentrySahaiWaters2013].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13–30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Shared Sampling and Evaluation-Bundle Helpers -/

private theorem validDecisionTreeEval_of_tails {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in : ℕ)
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (aFeat : Fin numFeat → Fin n → ZMod q) (x e_in : Fin numFeat → ℤ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hW : W < n → BitString.weight s_in ≤ W)
    (hS : ∀ r : Fin d, |S.coeffs r| ≤ (B_S : ℤ))
    (he_in : ∀ f : Fin numFeat, |e_in f| ≤ (B_in : ℤ))
    (hcbk : ∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
      (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf))
    (hksk : ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      ∀ j r, |e_ksk j r| ≤ B_ks) :
    ∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
      (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
      (e_ksk : Fin d → Fin ℓ_ks → ℤ),
      ValidDecisionTreeEval M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in s_in S cbk ksk
        e_br0 e_br1 em0 em1 eb0 eb1 e_ksk
        (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
          (((x f * (q / (2 * M) : ℕ) + e_in f : ℤ) : ZMod q)))
        x e_in := by
  have hw_le : BitString.weight s_in ≤ W := by
    by_cases h : W < n
    · exact hW h
    · exact (BitString.weight_le_length s_in).trans (by omega)
  obtain ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk', he0, he1, hem0, heb0, hem1, heb1⟩ := hcbk
  obtain ⟨e_ksk, hksk', he_ksk⟩ := hksk
  exact ⟨e_br0, e_br1, em0, em1, eb0, eb1, e_ksk,
    hq_odd, hq_br, hq_ks, hq_pf, hq_out, hS, hcbk', he0, he1, hem0, heb0, hem1, heb1,
    hksk', he_ksk,
    fun f => by simpa only [Vector.getElem_ofFn] using phase_lweEncrypt _ _ _,
    he_in,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left (M * q) (Nat.add_le_add_left hw_le 1)) _) hcmp,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left q (Nat.add_le_add_left hw_le 1)) _) hcb⟩

private theorem toOuterMeasure_dtGame_bind_le {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero q]
    (active : Prop) [Decidable active]
    (b_br b_pf b_ks W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (goodFeat : Fin numFeat → ℤ → Prop)
    (δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks : ℝ≥0) (δ_in : Fin numFeat → ℝ≥0)
    (ev : Set Bool)
    (out : (Fin n → Bool) → Negacyclic ℤ d → CircuitBootKey n d q ℓ_br ℓ_pf →
      LWEKeySwitchKey d n q ℓ_ks → (Fin numFeat → Fin n → ZMod q) → (Fin numFeat → ℤ) → Bool)
    (hsIn : active → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : active → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hbk : active → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : active → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : active → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : active → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hfe : active → ∀ f : Fin numFeat,
      (featErrLaws f).toOuterMeasure {z | ¬ goodFeat f z} ≤ δ_in f)
    (hgood : ∀ s_in S cbk ksk aFeat eFeat,
      (active → W < n → BitString.weight s_in ≤ W) →
      (active → ∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      (active → ∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (active → ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      (active → ∀ f, goodFeat f (eFeat f)) →
      out s_in S cbk ksk aFeat eFeat ∉ ev) :
    (sInLaw.bind fun s_in => sRLWELaw.bind fun S =>
      (wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw).bind fun ek =>
      (PMF.uniformOfFintype (Fin numFeat → Fin n → ZMod q)).bind fun aFeat =>
      (PMF.piFin featErrLaws).bind fun eFeat =>
        PMF.pure (out s_in S ek.1 ek.2 aFeat eFeat)).toOuterMeasure ev ≤
      if active then
        (if W < n then δ_sIn else 0) + δ_S + (if n = 0 then 0 else δ_bk) +
          δ_pm + δ_pb + δ_ks + ∑ f, δ_in f
      else 0 := by
  by_cases ha : active
  · simp only [ha, ↓reduceIte]
    have hbk' : bkErrLaw.toOuterMeasure
        {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤
        ((if n = 0 then 0 else δ_bk) : ℝ≥0) := by
      by_cases hn : n = 0
      · subst hn
        simpa only [↓reduceIte] using
          ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ _ i => i.elim0)
      · simpa only [hn, ↓reduceIte] using hbk ha hn
    have hfeat' : (PMF.piFin featErrLaws).toOuterMeasure {e | ¬ ∀ f, goodFeat f (e f)} ≤
        ((∑ f, δ_in f : ℝ≥0) : ℝ≥0∞) := by
      rw [show {e : Fin numFeat → ℤ | ¬ ∀ f, goodFeat f (e f)} =
          {e | ∃ f, e f ∈ {z : ℤ | ¬ goodFeat f z}} by
        ext
        simp]
      exact (PMF.toOuterMeasure_piFin_exists_le _ _).trans
        ((Finset.sum_le_sum fun f _ => hfe ha f).trans_eq (by
          push_cast
          rfl))
    rw [show (if W < n then δ_sIn else 0) + δ_S + (if n = 0 then 0 else δ_bk) +
        δ_pm + δ_pb + δ_ks + ∑ f, δ_in f =
        (if W < n then δ_sIn else 0) + (δ_S + ((if n = 0 then 0 else δ_bk) +
          δ_pm + δ_pb + ((∑ f, δ_in f) + δ_ks))) by abel]
    refine (ThresholdFHE.toOuterMeasure_guard_bind_le sInLaw _ (¬ W < n)
      (fun s => BitString.weight s ≤ W) δ_sIn
      (δ_S + ((if n = 0 then 0 else δ_bk) + δ_pm + δ_pb + ((∑ f, δ_in f) + δ_ks))) ev
      (fun h => hsIn ha (not_not.mp h))
      fun s_in hW => ThresholdFHE.toOuterMeasure_bind_tail_le sRLWELaw _
        (fun S => ∀ r, |S.coeffs r| ≤ (B_S : ℤ)) ev (hS ha) fun S hS' => ?_).trans_eq
      (by by_cases h : W < n <;> simp [h])
    simp only [wopPBSEvalKeyLaw, pmf_norm]
    refine toOuterMeasure_circuitBootKeyLaw_bind_le b_br b_pf B_br B_pf (castPoly S) s_in
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw (if n = 0 then 0 else δ_bk) δ_pm δ_pb
      ((∑ f, δ_in f) + δ_ks) ev _ hbk' (hpm ha) (hpb ha) fun cbk hcbk => ?_
    rw [PMF.bind_comm (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw)]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun aFeat => ?_
    rw [PMF.bind_comm (lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw)]
    refine ThresholdFHE.toOuterMeasure_bind_tail_le (PMF.piFin featErrLaws) _
      (fun e => ∀ f, goodFeat f (e f)) ev hfeat' fun eFeat heFeat =>
      toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (binarySecret q s_in) (castPoly S).coeffs
        kskErrLaw δ_ks ev _ (hks ha) fun ksk hksk => by
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_right
          (hgood s_in S cbk ksk aFeat eFeat (fun _ hw => hW (not_not.mpr hw)) (fun _ => hS')
            (fun _ => hcbk) (fun _ => hksk) (fun _ => heFeat))]
  · simp only [ha, ↓reduceIte, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun s_in => PMF.toOuterMeasure_bind_le _ _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun ek => PMF.toOuterMeasure_bind_le _ _ _ fun aFeat =>
      PMF.toOuterMeasure_bind_le _ _ _ fun eFeat => by
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_right
          (hgood s_in S ek.1 ek.2 aFeat eFeat (fun h => (ha h).elim) (fun h => (ha h).elim)
            (fun h => (ha h).elim) (fun h => (ha h).elim) (fun h => (ha h).elim))]

private theorem featErr_shift_cts_eq {numFeat n q M : ℕ}
    (s_in : Fin n → Bool) (aFeat : Fin numFeat → Fin n → ZMod q)
    (x : Fin numFeat → ℤ) (f₀ : Fin numFeat) (δx : ℤ) (eFeat : Fin numFeat → ℤ) :
    let sh : ℤ := δx * (q / (2 * M) : ℕ)
    (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
      (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q))) =
    (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
      (((Function.update x f₀ (x f₀ + δx) f * (q / (2 * M) : ℕ) +
        (eFeat f - if f = f₀ then sh else 0) : ℤ) : ZMod q))) := by
  intro sh
  refine Vector.ext fun f hf => ?_
  simp only [Vector.getElem_ofFn]
  by_cases h : (⟨f, hf⟩ : Fin numFeat) = f₀
  · subst h
    simp only [Function.update_self, ↓reduceIte, sh]
    congr 2
    push_cast
    ring
  · simp only [Function.update_of_ne h, h, ↓reduceIte, sub_zero]

private theorem dt_succProbability_le {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero q]
    (active : Prop) [Decidable active]
    (M P_out b_br b_pf b_ks W B_S B_br B_pf B_ks B_in : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (evalFn : CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks →
      Vector (LWECiphertext n q) numFeat → LWECiphertext d q)
    (x : Fin numFeat → ℤ) (target : ℤ)
    (δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks : ℝ≥0) (δ_in : Fin numFeat → ℝ≥0)
    (hsIn : P_out ≠ 1 → active → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : P_out ≠ 1 → active → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hbk : P_out ≠ 1 → active → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : P_out ≠ 1 → active → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : P_out ≠ 1 → active → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : P_out ≠ 1 → active →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : P_out ≠ 1 → active → ∀ f : Fin numFeat,
      (featErrLaws f).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in f)
    (hdec : P_out ≠ 1 → ∀ s_in S cbk ksk
      (aFeat : Fin numFeat → Fin n → ZMod q) (eFeat : Fin numFeat → ℤ),
      (active → W < n → BitString.weight s_in ≤ W) →
      (active → ∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
      (active → ∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (active → ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      (active → ∀ f : Fin numFeat, |eFeat f| ≤ (B_in : ℤ)) →
      ZMod.modulusSwitch P_out
        ((evalFn cbk ksk (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
          (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q)))).phase (castPoly S).coeffs) =
        (target : ZMod P_out)) :
    (sInLaw.bind fun s_in => sRLWELaw.bind fun S =>
      (wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw).bind fun ek =>
      (PMF.uniformOfFintype (Fin numFeat → Fin n → ZMod q)).bind fun aFeat =>
      (PMF.piFin featErrLaws).bind fun eFeat =>
        PMF.pure (decide (ZMod.modulusSwitch P_out
          ((evalFn ek.1 ek.2 (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
            (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q)))).phase (castPoly S).coeffs) ≠
          (target : ZMod P_out)))).toOuterMeasure {true} ≤
      if P_out ≠ 1 then
        if active then
          (if W < n then δ_sIn else 0) + δ_S + (if n = 0 then 0 else δ_bk) +
            δ_pm + δ_pb + δ_ks + ∑ f, δ_in f
        else 0
      else 0 := by
  by_cases hp : P_out = 1
  · subst hp
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        rw [PMF.toOuterMeasure_pure_apply]
        simp [Subsingleton.elim (ZMod.modulusSwitch 1 _) (target : ZMod 1)]
  · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]
    exact toOuterMeasure_dtGame_bind_le active b_br b_pf b_ks W B_S B_br B_pf B_ks
      sInLaw sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws
      (fun _ z => |z| ≤ (B_in : ℤ)) δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks δ_in {true}
      (fun s_in S cbk ksk aFeat eFeat =>
        decide (ZMod.modulusSwitch P_out
          ((evalFn cbk ksk (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
            (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q)))).phase (castPoly S).coeffs) ≠
          (target : ZMod P_out)))
      (hsIn hp) (hS hp) (hbk hp) (hpm hp) (hpb hp) (hks hp) (hin hp)
      fun s_in S cbk ksk aFeat eFeat hW hS' hcbk hksk heFeat => by
        simpa only [Set.mem_singleton_iff, decide_eq_true_eq, not_not] using
          hdec hp s_in S cbk ksk aFeat eFeat hW hS' hcbk hksk heFeat

private theorem dt_shift_eq_one {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d] [NeZero q]
    (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (evalFn : CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks →
      Vector (LWECiphertext n q) numFeat → LWECiphertext d q)
    (x : Fin numFeat → ℤ) (f₀ : Fin numFeat) (δx target target' : ℤ)
    (hne : (target' : ZMod P_out) ≠ (target : ZMod P_out))
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hsIn_supp : W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (hin_supp : ∀ f : Fin numFeat, ∀ e ∈ (featErrLaws f).support, |e| ≤ (B_in : ℤ))
    (hdec : ∀ s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts e',
      ValidDecisionTreeEval M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in
        s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts
        (Function.update x f₀ (x f₀ + δx)) e' →
      ZMod.modulusSwitch P_out ((evalFn cbk ksk cts).phase (castPoly S).coeffs) =
        (target' : ZMod P_out)) :
    let sh : ℤ := δx * (q / (2 * M) : ℕ)
    (sInLaw.bind fun s_in => sRLWELaw.bind fun S =>
      (wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw).bind fun ek =>
      (PMF.uniformOfFintype (Fin numFeat → Fin n → ZMod q)).bind fun aFeat =>
      (PMF.piFin fun f =>
        if f = f₀ then (featErrLaws f₀).map (· + sh) else featErrLaws f).bind fun eFeat =>
        PMF.pure (decide (ZMod.modulusSwitch P_out
          ((evalFn ek.1 ek.2 (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
            (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q)))).phase (castPoly S).coeffs) ≠
          (target : ZMod P_out)))).toOuterMeasure {false} ≤ 0 := by
  intro sh
  let supp {α : Type} {μ} {P} := @ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp α μ P
  refine (toOuterMeasure_dtGame_bind_le True b_br b_pf b_ks W B_S B_br B_pf B_ks
    sInLaw sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
    (fun f => if f = f₀ then (featErrLaws f₀).map (· + sh) else featErrLaws f)
    (fun f z => |z - if f = f₀ then sh else 0| ≤ (B_in : ℤ))
    0 0 0 0 0 0 (fun _ => 0) {false}
    (fun s_in S cbk ksk aFeat eFeat =>
      decide (ZMod.modulusSwitch P_out
        ((evalFn cbk ksk (Vector.ofFn fun f => lweEncrypt (binarySecret q s_in) (aFeat f)
          (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q)))).phase (castPoly S).coeffs) ≠
        (target : ZMod P_out)))
    (fun _ hw => supp (hsIn_supp hw)) (fun _ => supp hS_supp) (fun _ _ => supp hbk_supp)
    (fun _ => supp hpm_supp) (fun _ => supp hpb_supp) (fun _ => supp hks_supp)
    (fun _ f => by
      by_cases hf : f = f₀
      · subst hf
        simpa only [↓reduceIte, ENNReal.coe_zero] using
          ThresholdFHE.toOuterMeasure_shift_le_zero (featErrLaws f) sh (hin_supp f)
      · simpa only [hf, ↓reduceIte, sub_zero, ENNReal.coe_zero] using
          ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hin_supp f))
    fun s_in S cbk ksk aFeat eFeat hW hS' hcbk hksk heFeat => ?_).trans_eq (by simp)
  obtain ⟨e_br0, e_br1, em0, em1, eb0, eb1, e_ksk, hv⟩ :=
    validDecisionTreeEval_of_tails M b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in
      hq_odd hq_br hq_ks hq_pf hq_out hcmp hcb s_in S aFeat
      (Function.update x f₀ (x f₀ + δx)) (fun f => eFeat f - if f = f₀ then sh else 0)
      cbk ksk (hW trivial) (hS' trivial) (heFeat trivial) (hcbk trivial) (hksk trivial)
  have h := hdec s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk _ _ hv
  rw [← featErr_shift_cts_eq (M := M) s_in aFeat x f₀ δx eFeat] at h
  simpa only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, h] using hne

/-! ### 2. Oblivious Decision-Tree Failure Game and Bounds -/

/-- Probabilistic decoding-error game for `tfheDecisionTreeLWE`: samples secrets `(s_in, S)`,
evaluation keys `(cbk, ksk) ← wopPBSEvalKeyLaw`, uniform feature masks `aFeat`, and feature errors
`eFeat ← PMF.piFin featErrLaws`; encrypts `x` at half-torus scale `⌊q / (2 * M)⌋`; runs
`tfheDecisionTreeLWE`; and returns `true` iff `ZMod.modulusSwitch P_out` fails to recover
`(t.eval (thresholdPred x) : ZMod P_out)`. -/
@[expose] noncomputable def tfheDecisionTreeFailureGame {numFeat n d ℓ_br ℓ_ks ℓ_pf : ℕ}
    [NeZero d] (q : ℕ) [NeZero q] (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (t : ThresholdTree numFeat) (x : Fin numFeat → ℤ) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let ek ← wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  let aFeat ← PMF.uniformOfFintype (Fin numFeat → Fin n → ZMod q)
  let eFeat ← PMF.piFin featErrLaws
  let cts : Vector (LWECiphertext n q) numFeat := Vector.ofFn fun f =>
    lweEncrypt (binarySecret q s_in) (aFeat f)
      (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q))
  let ctOut := tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out ek.1 ek.2 t cts
  pure (decide (ZMod.modulusSwitch P_out (ctOut.phase (castPoly S).coeffs) ≠
    ((t.eval (thresholdPred x) : ℤ) : ZMod P_out)))

/-- Guarded tail union bound on `tfheDecisionTreeFailureGame`: collapses to `0` at `P_out = 1` or
`t.depth = 0`, guards `hsIn` on `W < n →` and `hbk` on `n ≠ 0 →`, and charges feature errors via
`∑ f : Fin numFeat, δ_in f`. -/
theorem succProbability_tfheDecisionTreeFailureGame_le {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ}
    [NeZero d] [NeZero q] (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in B_M : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (t : ThresholdTree numFeat) (x : Fin numFeat → ℤ)
    (hvalid : P_out ≠ 1 → ValidDecisionTree M t x)
    (hB_M : P_out ≠ 1 → |t.eval (thresholdPred x)| ≤ B_M)
    (hbudget : P_out ≠ 1 → 2 * (P_out * tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
      B_pf b_out ℓ_out t + (q % P_out) * B_M) < q)
    (hq_odd : P_out ≠ 1 → t.depth ≠ 0 → Odd q)
    (hq_br : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : P_out ≠ 1 → t.depth ≠ 0 →
      d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : P_out ≠ 1 → t.depth ≠ 0 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks : ℝ≥0) (δ_in : Fin numFeat → ℝ≥0)
    (hsIn : P_out ≠ 1 → t.depth ≠ 0 → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : P_out ≠ 1 → t.depth ≠ 0 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hbk : P_out ≠ 1 → t.depth ≠ 0 → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : P_out ≠ 1 → t.depth ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : P_out ≠ 1 → t.depth ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : P_out ≠ 1 → t.depth ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : P_out ≠ 1 → t.depth ≠ 0 → ∀ f : Fin numFeat,
      (featErrLaws f).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in f) :
    (tfheDecisionTreeFailureGame q M P_out b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws t x).succProbability ≤
      if P_out ≠ 1 then
        if t.depth ≠ 0 then
          (if W < n then δ_sIn else 0) + δ_S + (if n = 0 then 0 else δ_bk) +
            δ_pm + δ_pb + δ_ks + ∑ f, δ_in f
        else 0
      else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [tfheDecisionTreeFailureGame, pmf_norm]
  exact dt_succProbability_le (t.depth ≠ 0) M P_out b_br b_pf b_ks W B_S B_br B_pf B_ks B_in
    sInLaw sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws
    (fun cbk ksk cts => tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts)
    x (t.eval (thresholdPred x)) δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks δ_in hsIn hS hbk hpm hpb hks hin
    fun hp s_in S cbk ksk aFeat eFeat hW hS' hcbk hksk heFeat => by
      by_cases hd : t.depth ≠ 0
      · obtain ⟨e_br0, e_br1, em0, em1, eb0, eb1, e_ksk, hv⟩ :=
          validDecisionTreeEval_of_tails M b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in
            (hq_odd hp hd) (hq_br hp hd) (hq_ks hp hd) (hq_pf hp hd) (hq_out hp hd)
            (hcmp hp hd) (hcb hp hd) s_in S aFeat x eFeat cbk ksk
            (hW hd) (hS' hd) (heFeat hd) (hcbk hd) (hksk hd)
        exact tfheDecisionTree_decode_correct M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks
          B_pf B_in B_M s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk t _ x eFeat
          (hvalid hp) (hB_M hp) (hbudget hp) (fun _ => hv)
      · exact tfheDecisionTree_decode_correct M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks
          B_pf B_in B_M s_in S cbk ksk (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ _ => 0) t _ x eFeat
          (hvalid hp) (hB_M hp) (hbudget hp) (fun h => (hd h).elim)

/-- Independent sub-Gaussian specialization of `succProbability_tfheDecisionTreeFailureGame_le`
with no positivity hypothesis on `σ_* : ℝ≥0` (total-division convention). -/
theorem succProbability_tfheDecisionTreeFailureGame_le_of_subgaussian
    {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d] [NeZero q]
    {Ω_S Ω_bk Ω_pm Ω_pb Ω_ks Ω_in : Type*}
    [Finite Ω_S] [MeasurableSpace Ω_S] [MeasurableSingletonClass Ω_S]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in B_M : ℕ)
    (sInLaw : PMF (Fin n → Bool))
    (val_S : Ω_S → ℤ) (μ_S : Fin d → PMF Ω_S) (σ_S : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin numFeat → PMF Ω_in) (σ_in : ℝ≥0)
    (t : ThresholdTree numFeat) (x : Fin numFeat → ℤ)
    (hvalid : P_out ≠ 1 → ValidDecisionTree M t x)
    (hB_M : P_out ≠ 1 → |t.eval (thresholdPred x)| ≤ B_M)
    (hbudget : P_out ≠ 1 → 2 * (P_out * tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
      B_pf b_out ℓ_out t + (q % P_out) * B_M) < q)
    (hq_odd : P_out ≠ 1 → t.depth ≠ 0 → Odd q)
    (hq_br : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : P_out ≠ 1 → t.depth ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : P_out ≠ 1 → t.depth ≠ 0 →
      d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : P_out ≠ 1 → t.depth ≠ 0 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (δ_sIn : ℝ≥0)
    (hsIn : P_out ≠ 1 → t.depth ≠ 0 → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hsub_S : P_out ≠ 1 → t.depth ≠ 0 → ∀ r : Fin d,
      HasSubgaussianMGF (fun y => (val_S y : ℝ)) (σ_S ^ 2) (μ_S r).toMeasure)
    (hsub_bk : P_out ≠ 1 → t.depth ≠ 0 → ∀ i r,
      HasSubgaussianMGF (fun y => (val_bk y : ℝ)) (σ_bk ^ 2) (μ_bk i r).toMeasure)
    (hsub_pm : P_out ≠ 1 → t.depth ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun y => (val_pm y : ℝ)) (σ_pm ^ 2) (μ_pm r).toMeasure)
    (hsub_pb : P_out ≠ 1 → t.depth ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun y => (val_pb y : ℝ)) (σ_pb ^ 2) (μ_pb r).toMeasure)
    (hsub_ks : P_out ≠ 1 → t.depth ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun y => (val_ks y : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hsub_in : P_out ≠ 1 → t.depth ≠ 0 → ∀ f : Fin numFeat,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in f).toMeasure) :
    (tfheDecisionTreeFailureGame q M P_out b_br b_ks b_pf b_out ℓ_out sInLaw
      ((PMF.pi μ_S).map fun ω => Negacyclic.ofCoeffs fun r => val_S (ω r))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      (fun f => (μ_in f).map val_in) t x).succProbability ≤
      if P_out ≠ 1 then
        if t.depth ≠ 0 then
          (if W < n then δ_sIn else 0) +
          Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_S + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_S : ℝ) ^ 2)))) +
          Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
            (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) +
          (numFeat : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_in : ℝ) ^ 2)))
        else 0
      else 0 :=
  (succProbability_tfheDecisionTreeFailureGame_le M P_out b_br b_ks b_pf b_out ℓ_out W
    B_S B_br B_ks B_pf B_in B_M sInLaw _ _ _ _ _ _ t x hvalid hB_M hbudget hq_odd hq_br hq_ks
    hq_pf hq_out hcmp hcb δ_sIn _ _ _ _ _ (fun _ => Real.toNNReal (2 * Real.exp
      (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) hsIn
    (fun hp hd => toOuterMeasure_polyOfCoeffLaw_le μ_S val_S σ_S B_S (hsub_S hp hd))
    (fun hp hd _ => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br (hsub_bk hp hd))
    (fun hp hd => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf (hsub_pm hp hd))
    (fun hp hd => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf (hsub_pb hp hd))
    (fun hp hd => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_ks (hsub_ks hp hd))
    (fun hp hd f => Probability.PMF.toOuterMeasure_map_abs_gt_le_of_subgaussian
      (μ_in f) val_in σ_in B_in (hsub_in hp hd f))).trans_eq
    (by
      by_cases hn : n = 0 <;>
        simp [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Exact `= 1` true-target failure of `tfheDecisionTreeFailureGame` under a single-feature
integer error shift `δx * ⌊q / (2 * M)⌋`: transforms the effective input from `x` to
`x' := Function.update x f₀ (x f₀ + δx)` with zero wrap-around error growth. Unconditional `hbudget`
derives `[NeZero q]`, and `hne` rules out `P_out = 1` and forces `t.depth ≠ 0`. -/
theorem succProbability_tfheDecisionTreeFailureGame_shift_eq_one
    {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in B_M : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (t : ThresholdTree numFeat) (x : Fin numFeat → ℤ) (f₀ : Fin numFeat) (δx : ℤ)
    (hne : ((t.eval (thresholdPred (Function.update x f₀ (x f₀ + δx))) : ℤ) : ZMod P_out) ≠
      ((t.eval (thresholdPred x) : ℤ) : ZMod P_out))
    (hvalid' : ValidDecisionTree M t (Function.update x f₀ (x f₀ + δx)))
    (hB_M' : |t.eval (thresholdPred (Function.update x f₀ (x f₀ + δx)))| ≤ B_M)
    (hbudget : 2 * (P_out * tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
      B_pf b_out ℓ_out t + (q % P_out) * B_M) < q)
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hsIn_supp : W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (hin_supp : ∀ f : Fin numFeat, ∀ e ∈ (featErrLaws f).support, |e| ≤ (B_in : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    let sh : ℤ := δx * (q / (2 * M) : ℕ)
    (tfheDecisionTreeFailureGame q M P_out b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
      (fun f => if f = f₀ then (featErrLaws f₀).map (· + sh) else featErrLaws f)
      t x).succProbability = 1 := by
  intro _ sh
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [tfheDecisionTreeFailureGame, pmf_norm]
  exact dt_shift_eq_one M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in
    sInLaw sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws
    (fun cbk ksk cts => tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts)
    x f₀ δx (t.eval (thresholdPred x)) (t.eval (thresholdPred (Function.update x f₀ (x f₀ + δx))))
    hne hq_odd hq_br hq_ks hq_pf hq_out hcmp hcb hsIn_supp hS_supp hbk_supp hpm_supp hpb_supp
    hks_supp hin_supp
    fun s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts e' hv =>
      tfheDecisionTree_decode_correct M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks
        B_pf B_in B_M s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk t cts
        (Function.update x f₀ (x f₀ + δx)) e' hvalid' hB_M' hbudget (fun _ => hv)

/-! ### 3. Oblivious Weighted Decision-Forest Failure Game and Bounds -/

/-- Probabilistic decoding-error game for `tfheDecisionForest`: samples secrets `(s_in, S)`,
evaluation keys `(cbk, ksk) ← wopPBSEvalKeyLaw`, uniform feature masks `aFeat`, and feature errors
`eFeat ← PMF.piFin featErrLaws`; encrypts `x` at half-torus scale `⌊q / (2 * M)⌋`; runs
`tfheDecisionForest`; and returns `true` iff `ZMod.modulusSwitch P_out` fails to recover
`(F.eval x : ZMod P_out)`. -/
@[expose] noncomputable def tfheDecisionForestFailureGame
    {numFeat numTrees n d ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let ek ← wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  let aFeat ← PMF.uniformOfFintype (Fin numFeat → Fin n → ZMod q)
  let eFeat ← PMF.piFin featErrLaws
  let cts : Vector (LWECiphertext n q) numFeat := Vector.ofFn fun f =>
    lweEncrypt (binarySecret q s_in) (aFeat f)
      (((x f * (q / (2 * M) : ℕ) + eFeat f : ℤ) : ZMod q))
  let ctOut := tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out ek.1 ek.2 F cts
  pure (decide (ZMod.modulusSwitch P_out (ctOut.phase (castPoly S).coeffs) ≠
    ((F.eval x : ℤ) : ZMod P_out)))

/-- Guarded tail union bound on `tfheDecisionForestFailureGame`: collapses to `0` at `P_out = 1`
or when no nonzero-weight tree has positive depth, guards `hsIn` on `W < n →` and `hbk` on
`n ≠ 0 →`, and charges feature errors via `∑ f : Fin numFeat, δ_in f`. -/
theorem succProbability_tfheDecisionForestFailureGame_le
    {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d] [NeZero q]
    (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in B_M : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ)
    (hvalid : P_out ≠ 1 → ValidDecisionForest M F x)
    (hB_M : P_out ≠ 1 → |F.eval x| ≤ B_M)
    (hbudget : P_out ≠ 1 → 2 * (P_out * tfheDecisionForestNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
      B_pf b_out ℓ_out F + (q % P_out) * B_M) < q)
    (hq_odd : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → Odd q)
    (hq_br : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks : ℝ≥0) (δ_in : Fin numFeat → ℝ≥0)
    (hsIn : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hbk : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → n ≠ 0 →
      bkErrLaw.toOuterMeasure {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      pfksMaskErrLaw.toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      pfksBodyErrLaw.toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
          ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ f : Fin numFeat,
      (featErrLaws f).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in f) :
    (tfheDecisionForestFailureGame q M P_out b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws F x).succProbability ≤
      if P_out ≠ 1 then
        if ∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0 then
          (if W < n then δ_sIn else 0) + δ_S + (if n = 0 then 0 else δ_bk) +
            δ_pm + δ_pb + δ_ks + ∑ f, δ_in f
        else 0
      else 0 := by
  classical
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [tfheDecisionForestFailureGame, pmf_norm]
  exact dt_succProbability_le (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) M P_out
    b_br b_pf b_ks W B_S B_br B_pf B_ks B_in
    sInLaw sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws
    (fun cbk ksk cts => tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts)
    x (F.eval x) δ_sIn δ_S δ_bk δ_pm δ_pb δ_ks δ_in hsIn hS hbk hpm hpb hks hin
    fun hp s_in S cbk ksk aFeat eFeat hW hS' hcbk hksk heFeat => by
      by_cases ha : ∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0
      · obtain ⟨e_br0, e_br1, em0, em1, eb0, eb1, e_ksk, hv⟩ :=
          validDecisionTreeEval_of_tails M b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in
            (hq_odd hp ha) (hq_br hp ha) (hq_ks hp ha) (hq_pf hp ha) (hq_out hp ha)
            (hcmp hp ha) (hcb hp ha) s_in S aFeat x eFeat cbk ksk
            (hW ha) (hS' ha) (heFeat ha) (hcbk ha) (hksk ha)
        exact tfheDecisionForest_decode_correct M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks
          B_pf B_in B_M s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk F _ x eFeat
          (hvalid hp) (hB_M hp) (hbudget hp) (fun _ => hv)
      · exact tfheDecisionForest_decode_correct M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks
          B_pf B_in B_M s_in S cbk ksk (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ _ => 0) F _ x eFeat
          (hvalid hp) (hB_M hp) (hbudget hp) (fun h => (ha h).elim)

/-- Independent sub-Gaussian specialization of `succProbability_tfheDecisionForestFailureGame_le`
with no positivity hypothesis on `σ_* : ℝ≥0` (total-division convention). -/
theorem succProbability_tfheDecisionForestFailureGame_le_of_subgaussian
    {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d] [NeZero q]
    {Ω_S Ω_bk Ω_pm Ω_pb Ω_ks Ω_in : Type*}
    [Finite Ω_S] [MeasurableSpace Ω_S] [MeasurableSingletonClass Ω_S]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in B_M : ℕ)
    (sInLaw : PMF (Fin n → Bool))
    (val_S : Ω_S → ℤ) (μ_S : Fin d → PMF Ω_S) (σ_S : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin numFeat → PMF Ω_in) (σ_in : ℝ≥0)
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ)
    (hvalid : P_out ≠ 1 → ValidDecisionForest M F x)
    (hB_M : P_out ≠ 1 → |F.eval x| ≤ B_M)
    (hbudget : P_out ≠ 1 → 2 * (P_out * tfheDecisionForestNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
      B_pf b_out ℓ_out F + (q % P_out) * B_M) < q)
    (hq_odd : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → Odd q)
    (hq_br : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (δ_sIn : ℝ≥0)
    (hsIn : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hsub_S : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ r : Fin d,
      HasSubgaussianMGF (fun y => (val_S y : ℝ)) (σ_S ^ 2) (μ_S r).toMeasure)
    (hsub_bk : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ i r,
      HasSubgaussianMGF (fun y => (val_bk y : ℝ)) (σ_bk ^ 2) (μ_bk i r).toMeasure)
    (hsub_pm : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ r,
      HasSubgaussianMGF (fun y => (val_pm y : ℝ)) (σ_pm ^ 2) (μ_pm r).toMeasure)
    (hsub_pb : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ r,
      HasSubgaussianMGF (fun y => (val_pb y : ℝ)) (σ_pb ^ 2) (μ_pb r).toMeasure)
    (hsub_ks : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ jr,
      HasSubgaussianMGF (fun y => (val_ks y : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hsub_in : P_out ≠ 1 → (∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) → ∀ f : Fin numFeat,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in f).toMeasure) :
    (tfheDecisionForestFailureGame q M P_out b_br b_ks b_pf b_out ℓ_out sInLaw
      ((PMF.pi μ_S).map fun ω => Negacyclic.ofCoeffs fun r => val_S (ω r))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      (fun f => (μ_in f).map val_in) F x).succProbability ≤
      if P_out ≠ 1 then
        if ∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0 then
          (if W < n then δ_sIn else 0) +
          Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_S + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_S : ℝ) ^ 2)))) +
          Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
            (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) +
          (numFeat : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_in : ℝ) ^ 2)))
        else 0
      else 0 :=
  (succProbability_tfheDecisionForestFailureGame_le M P_out b_br b_ks b_pf b_out ℓ_out W
    B_S B_br B_ks B_pf B_in B_M sInLaw _ _ _ _ _ _ F x hvalid hB_M hbudget hq_odd hq_br hq_ks
    hq_pf hq_out hcmp hcb δ_sIn _ _ _ _ _ (fun _ => Real.toNNReal (2 * Real.exp
      (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) hsIn
    (fun hp ha => toOuterMeasure_polyOfCoeffLaw_le μ_S val_S σ_S B_S (hsub_S hp ha))
    (fun hp ha _ => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br (hsub_bk hp ha))
    (fun hp ha => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf (hsub_pm hp ha))
    (fun hp ha => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf (hsub_pb hp ha))
    (fun hp ha => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_ks (hsub_ks hp ha))
    (fun hp ha f => Probability.PMF.toOuterMeasure_map_abs_gt_le_of_subgaussian
      (μ_in f) val_in σ_in B_in (hsub_in hp ha f))).trans_eq
    (by
      by_cases hn : n = 0 <;>
        simp [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Exact `= 1` true-target failure of `tfheDecisionForestFailureGame` under a single-feature
integer error shift `δx * ⌊q / (2 * M)⌋`: transforms the effective input from `x` to
`x' := Function.update x f₀ (x f₀ + δx)` with zero wrap-around error growth. Unconditional `hbudget`
derives `[NeZero q]`, and `hne` rules out `P_out = 1` and forces an active non-leaf tree. -/
theorem succProbability_tfheDecisionForestFailureGame_shift_eq_one
    {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in B_M : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (featErrLaws : Fin numFeat → PMF ℤ)
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ) (f₀ : Fin numFeat) (δx : ℤ)
    (hne : ((F.eval (Function.update x f₀ (x f₀ + δx)) : ℤ) : ZMod P_out) ≠
      ((F.eval x : ℤ) : ZMod P_out))
    (hvalid' : ValidDecisionForest M F (Function.update x f₀ (x f₀ + δx)))
    (hB_M' : |F.eval (Function.update x f₀ (x f₀ + δx))| ≤ B_M)
    (hbudget : 2 * (P_out * tfheDecisionForestNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
      B_pf b_out ℓ_out F + (q % P_out) * B_M) < q)
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hcmp : d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + W) < d * q)
    (hcb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (hsIn_supp : W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (hin_supp : ∀ f : Fin numFeat, ∀ e ∈ (featErrLaws f).support, |e| ≤ (B_in : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    let sh : ℤ := δx * (q / (2 * M) : ℕ)
    (tfheDecisionForestFailureGame q M P_out b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
      (fun f => if f = f₀ then (featErrLaws f₀).map (· + sh) else featErrLaws f)
      F x).succProbability = 1 := by
  intro _ sh
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [tfheDecisionForestFailureGame, pmf_norm]
  exact dt_shift_eq_one M P_out b_br b_ks b_pf b_out ℓ_out W B_S B_br B_ks B_pf B_in
    sInLaw sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw featErrLaws
    (fun cbk ksk cts => tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts)
    x f₀ δx (F.eval x) (F.eval (Function.update x f₀ (x f₀ + δx)))
    hne hq_odd hq_br hq_ks hq_pf hq_out hcmp hcb hsIn_supp hS_supp hbk_supp hpm_supp hpb_supp
    hks_supp hin_supp
    fun s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts e' hv =>
      tfheDecisionForest_decode_correct M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks
        B_pf B_in B_M s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk F cts
        (Function.update x f₀ (x f₀ + δx)) e' hvalid' hB_M' hbudget (fun _ => hv)

/-! ### 4. Closed Non-Vacuous and Boundary Witnesses -/

private def dtBit (b : Bool) : ℤ := if b then 1 else -1

private theorem dtBit_abs_le (b : Bool) {B : ℕ} (hB : 1 ≤ B) : |dtBit b| ≤ (B : ℤ) := by
  have h1 : |dtBit b| ≤ 1 := by cases b <;> decide
  omega

private noncomputable def dtSIn : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def dtPoly : PMF (Negacyclic ℤ 16) :=
  (PMF.pi fun _ : Fin 16 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => dtBit (ω r)

private noncomputable def dtCoin : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map dtBit

private noncomputable def dtBK :=
  bkErrLawOfCoeff (n := 2) (d := 16) (ℓ := 12) dtBit (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def dtPFKS :=
  pfksErrLawOfCoeff (n := 16) (d := 16) (ℓ := 12) dtBit (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def dtKSK : PMF (Fin 16 → Fin 12 → ℤ) :=
  (PMF.pi fun _ : Fin 16 × Fin 12 => PMF.uniformOfFintype Bool).map fun ω r c => dtBit (ω (r, c))

private def dtTree1 : ThresholdTree 2 :=
  .node ⟨0, 2⟩ (.leaf 1) (.node ⟨1, 1⟩ (.leaf 2) (.leaf 3))

private def dtTree2 : ThresholdTree 2 :=
  .node ⟨1, 1⟩ (.leaf (-2)) (.leaf 4)

private def dtForest1 : DecisionForest 2 2 :=
  ⟨![dtTree1, dtTree2], ![2, -1], 1⟩

private theorem dtSubgSum_lt_one :
    Real.toNNReal ((16 : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal ((2 * 2 * 12 * 16 : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((16 + 1) * 12 * 16 : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal (((16 + 1) * 12 * 16 : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal ((16 * 12 : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    (2 : ℝ≥0) * Real.toNNReal (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) < 1 := by
  have hexp : Real.exp (-(32 : ℝ)) ≤ (1 / 2 : ℝ) ^ 32 := Real.exp_le_half_pow 32 (by norm_num)
  have hcr (c : ℝ) (hc : 0 ≤ c) :
      ((Real.toNNReal (c * (2 * Real.exp (-(32 : ℝ))))) : ℝ) =
        c * (2 * Real.exp (-(32 : ℝ))) := Real.coe_toNNReal _ (by positivity)
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one,
    show -((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -(32 : ℝ) by norm_num]
  rw [hcr 16 (by norm_num), hcr (2 * 2 * 12 * 16) (by norm_num),
    hcr ((16 + 1) * 12 * 16) (by norm_num), hcr (16 * 12) (by norm_num),
    show ((Real.toNNReal (2 * Real.exp (-(32 : ℝ)))) : ℝ) = 2 * Real.exp (-(32 : ℝ)) from
      Real.coe_toNNReal _ (by positivity)]
  norm_num
  linarith [hexp]

private theorem dt_supps :
    (∀ s ∈ dtSIn.support, BitString.weight s ≤ 1) ∧
    (∀ e ∈ dtPoly.support, ∀ r : Fin 16, |e.coeffs r| ≤ (1 : ℤ)) ∧
    (∀ err ∈ dtBK.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℤ)) ∧
    (∀ err ∈ dtPFKS.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℤ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (1 : ℤ)) ∧
    (∀ err ∈ dtKSK.support, ∀ j r, |err j r| ≤ (1 : ℤ)) ∧
    (∀ e ∈ dtCoin.support, |e| ≤ (1 : ℤ)) := by
  refine ⟨fun s hs => ?_, fun e he r => ?_, fun _ herr _ _ _ => ?_,
    fun _ herr => ?_, fun _ herr _ _ => ?_, fun e he => ?_⟩
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    cases b <;> decide
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact dtBit_abs_le (ω r) le_rfl
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact ⟨dtBit_abs_le _ le_rfl, dtBit_abs_le _ le_rfl⟩
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact ⟨fun _ _ _ => dtBit_abs_le _ le_rfl, fun _ _ => dtBit_abs_le _ le_rfl⟩
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact dtBit_abs_le _ le_rfl
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact dtBit_abs_le b le_rfl

private theorem dt_q_ok {B W : ℕ} (hB : B = 1 ∨ B = 7) (hW : W ≤ 2) :
    let q := 17592186044417
    Odd q ∧ q ≤ 2 ^ (12 * 4) ∧
    16 * (4 * 4 * B + q % (4 * 4)) + 4 * q * (1 + W) < 16 * q ∧
    16 * (4 * pbsNoiseBound 2 16 4 12 B 4 12 B + q % 4) + q * (1 + W) < 16 * q ∧
    2 * (8 * tfheDecisionTreeNoise 2 16 4 12 B B 4 12 B 4 12 dtTree1 + (q % 8) * 3) < q ∧
    2 * (16 * tfheDecisionForestNoise 2 16 4 12 B B 4 12 B 4 12 dtForest1 +
      (q % 16) * 6) < q := by
  rcases hB with rfl | rfl <;>
  · refine ⟨⟨8796093022208, by decide⟩, by norm_num, by omega, ?_,
      by norm_num [tfheDecisionTreeNoise, circuitBootNoiseBound, dtTree1,
        Cslib.DecisionTree.depth],
      by norm_num [tfheDecisionForestNoise, tfheDecisionTreeNoise, circuitBootNoiseBound,
        dtForest1, dtTree1, dtTree2, Cslib.DecisionTree.depth, Fin.sum_univ_two]⟩
    norm_num [pbsNoiseBound]
    omega

-- Witness W1a (Tree & Forest `< 1`, `σ = 1 > 0` fair `±1` coins): `q = 2 ^ 44 + 1` (odd),
-- `d = 16`, `n = 2`, `W = 1 < 2`, `M = 4`, `b = 4`, `ℓ = 12`, `B = 7`, `x = ![1, 2]` with nonzero
-- targets `dtTree1 = 1 (mod 8)` and `dtForest1 = -1 (mod 16)`.
private example :
    let q := 17592186044417
    (tfheDecisionTreeFailureGame q 4 8 4 4 4 4 12 dtSIn dtPoly dtBK dtPFKS dtPFKS dtKSK
      (fun _ => dtCoin) dtTree1 ![1, 2]).succProbability < 1 ∧
    (tfheDecisionForestFailureGame q 4 16 4 4 4 4 12 dtSIn dtPoly dtBK dtPFKS dtPFKS dtKSK
      (fun _ => dtCoin) dtForest1 ![1, 2]).succProbability < 1 := by
  obtain ⟨hodd, hqle, hcmp, hcb, hbT, hbF⟩ := dt_q_ok (Or.inr rfl) (by decide : 1 ≤ 2)
  have hsIn0 : dtSIn.toOuterMeasure {s | ¬ BitString.weight s ≤ 1} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp dt_supps.1
  have ht := succProbability_tfheDecisionTreeFailureGame_le_of_subgaussian
    (numFeat := 2) (n := 2) (d := 16) (q := 17592186044417) (ℓ_br := 12) (ℓ_ks := 12) (ℓ_pf := 12)
    4 8 4 4 4 4 12 1 7 7 7 7 7 3 dtSIn dtBit (fun _ => PMF.uniformOfFintype Bool) 1
    dtBit (fun _ _ => PMF.uniformOfFintype Bool) 1 dtBit (fun _ => PMF.uniformOfFintype Bool) 1
    dtBit (fun _ => PMF.uniformOfFintype Bool) 1 dtBit (fun _ => PMF.uniformOfFintype Bool) 1
    dtBit (fun _ => PMF.uniformOfFintype Bool) 1 dtTree1 ![1, 2]
    (fun _ => by simp [ValidDecisionTree, dtTree1, Cslib.DecisionTree.queries, thresholdPred])
    (fun _ => by simp [dtTree1, Cslib.DecisionTree.eval, thresholdPred])
    (fun _ => hbT) (fun _ _ => hodd) (fun _ _ => hqle) (fun _ _ => hqle) (fun _ _ => hqle)
    (fun _ _ => hqle) (fun _ _ => hcmp) (fun _ _ => hcb) 0 (fun _ _ _ => hsIn0)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
  have hf := succProbability_tfheDecisionForestFailureGame_le_of_subgaussian
    (numFeat := 2) (numTrees := 2) (n := 2) (d := 16) (q := 17592186044417) (ℓ_br := 12)
    (ℓ_ks := 12) (ℓ_pf := 12) 4 16 4 4 4 4 12 1 7 7 7 7 7 6 dtSIn
    dtBit (fun _ => PMF.uniformOfFintype Bool) 1 dtBit (fun _ _ => PMF.uniformOfFintype Bool) 1
    dtBit (fun _ => PMF.uniformOfFintype Bool) 1 dtBit (fun _ => PMF.uniformOfFintype Bool) 1
    dtBit (fun _ => PMF.uniformOfFintype Bool) 1 dtBit (fun _ => PMF.uniformOfFintype Bool) 1
    dtForest1 ![1, 2]
    (fun _ k _ => by fin_cases k <;> simp [dtForest1, ValidDecisionTree, dtTree1, dtTree2,
      Cslib.DecisionTree.queries, thresholdPred])
    (fun _ => by simp [dtForest1, DecisionForest.eval, dtTree1, dtTree2, Cslib.DecisionTree.eval,
      thresholdPred, Fin.sum_univ_two])
    (fun _ => hbF) (fun _ _ => hodd) (fun _ _ => hqle) (fun _ _ => hqle) (fun _ _ => hqle)
    (fun _ _ => hqle) (fun _ _ => hcmp) (fun _ _ => hcb) 0 (fun _ _ _ => hsIn0)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
  have hact : ∃ k : Fin 2, dtForest1.weights k ≠ 0 ∧ (dtForest1.trees k).depth ≠ 0 :=
    ⟨0, by decide, by decide⟩
  simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
    show dtTree1.depth ≠ 0 by decide, hact, show (1 : ℕ) < 2 by decide, zero_add] at ht hf
  exact ⟨ht.trans_lt dtSubgSum_lt_one, hf.trans_lt dtSubgSum_lt_one⟩

-- Witness W1b (Tree & Forest `= 1` true-target feature shift): shifting feature `0` of `![1, 2]`
-- by `δx = 1` (error shift `(1 : ℤ) * ⌊q / 8⌋`) flips `dtTree1` from `1` to `3 (mod 8)` and
-- `dtForest1` from `-1` to `3 (mod 16)`.
private example :
    let q := 17592186044417
    let sh : ℤ := (1 : ℤ) * (q / 8 : ℕ)
    let laws : Fin 2 → PMF ℤ := fun f => if f = 0 then dtCoin.map (· + sh) else dtCoin
    (tfheDecisionTreeFailureGame q 4 8 4 4 4 4 12 dtSIn dtPoly dtBK dtPFKS dtPFKS dtKSK
      laws dtTree1 ![1, 2]).succProbability = 1 ∧
    (tfheDecisionForestFailureGame q 4 16 4 4 4 4 12 dtSIn dtPoly dtBK dtPFKS dtPFKS dtKSK
      laws dtForest1 ![1, 2]).succProbability = 1 := by
  obtain ⟨hodd, hqle, hcmp, hcb, hbT, hbF⟩ := dt_q_ok (Or.inl rfl) (by decide : 1 ≤ 2)
  obtain ⟨hsIn, hpoly, hbk, hpf, hks, hcoin⟩ := dt_supps
  exact ⟨succProbability_tfheDecisionTreeFailureGame_shift_eq_one
      4 8 4 4 4 4 12 1 1 1 1 1 1 3 dtSIn dtPoly dtBK dtPFKS dtPFKS dtKSK (fun _ => dtCoin)
      dtTree1 ![1, 2] 0 1 (by decide)
      (by simp [ValidDecisionTree, dtTree1, Cslib.DecisionTree.queries, thresholdPred])
      (by simp [dtTree1, Cslib.DecisionTree.eval, thresholdPred])
      hbT hodd hqle hqle hqle hqle hcmp hcb (fun _ => hsIn) hpoly hbk hpf hpf hks (fun _ => hcoin),
    succProbability_tfheDecisionForestFailureGame_shift_eq_one
      4 16 4 4 4 4 12 1 1 1 1 1 1 6 dtSIn dtPoly dtBK dtPFKS dtPFKS dtKSK (fun _ => dtCoin)
      dtForest1 ![1, 2] 0 1 (by decide)
      (fun k _ => by fin_cases k <;> simp [dtForest1, ValidDecisionTree, dtTree1, dtTree2,
        Cslib.DecisionTree.queries, thresholdPred])
      (by simp [dtForest1, DecisionForest.eval, dtTree1, dtTree2, Cslib.DecisionTree.eval,
        thresholdPred, Fin.sum_univ_two])
      hbF hodd hqle hqle hqle hqle hcmp hcb (fun _ => hsIn) hpoly hbk hpf hpf hks (fun _ => hcoin)⟩

-- Witness W2a (Boundaries `P_out = 1`, leaf-only tree `depth = 0`, empty forest, and zero-weight
-- forest): all inactive tails `δ_* = 1` collapse to exact `= 0`.
private example :
    let s1 : PMF (Fin 1 → Bool) := PMF.uniformOfFintype _
    let p1 : PMF (Negacyclic ℤ 1) := PMF.pure 0
    let bk1 : PMF ((Fin 1 → Fin 0 → Negacyclic ℤ 1) × (Fin 1 → Fin 0 → Negacyclic ℤ 1)) :=
      PMF.pure (fun _ => Fin.elim0, fun _ => Fin.elim0)
    let pf1 : PMF ((Fin 1 → Fin 0 → Negacyclic ℤ 1) × (Fin 0 → Negacyclic ℤ 1)) :=
      PMF.pure (fun _ => Fin.elim0, Fin.elim0)
    let ks1 : PMF (Fin 1 → Fin 0 → ℤ) := PMF.pure fun _ => Fin.elim0
    let F0 : DecisionForest 0 0 := ⟨Fin.elim0, Fin.elim0, 5⟩
    let Fz : DecisionForest 2 1 := ⟨![dtTree1], ![0], 5⟩
    (tfheDecisionTreeFailureGame 2 4 1 0 0 0 0 0 s1 p1 bk1 pf1 pf1 ks1
      (fun _ => dtCoin) (.leaf 7) Fin.elim0).succProbability = 0 ∧
    (tfheDecisionTreeFailureGame 64 4 8 0 0 0 0 0 s1 p1 bk1 pf1 pf1 ks1
      (fun _ => dtCoin) (.leaf 5) Fin.elim0).succProbability = 0 ∧
    (tfheDecisionForestFailureGame 64 4 8 0 0 0 0 0 s1 p1 bk1 pf1 pf1 ks1
      (fun _ => dtCoin) F0 Fin.elim0).succProbability = 0 ∧
    (tfheDecisionForestFailureGame 64 4 8 0 0 0 0 0 s1 p1 bk1 pf1 pf1 ks1
      (fun _ => dtCoin) Fz ![0, 0]).succProbability = 0 := by
  intro s1 p1 bk1 pf1 ks1 F0 Fz
  refine ⟨le_antisymm ?_ bot_le, le_antisymm ?_ bot_le,
    le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa only [ne_eq, not_true_eq_false, ↓reduceIte] using
      succProbability_tfheDecisionTreeFailureGame_le 4 1 0 0 0 0 0 0 0 0 0 0 0 0 s1 p1 bk1 pf1 pf1
        ks1 (fun _ => dtCoin) (.leaf 7) Fin.elim0 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
        (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
        (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) 1 1 1 1 1 1 (fun _ => 1)
        (fun h _ _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ _ => (h rfl).elim)
        (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
        (fun h _ => (h rfl).elim)
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      Cslib.DecisionTree.depth, not_true_eq_false] using
      succProbability_tfheDecisionTreeFailureGame_le 4 8 0 0 0 0 0 0 0 0 0 0 0 5 s1 p1 bk1 pf1 pf1
        ks1 (fun _ => dtCoin) (.leaf 5) Fin.elim0 (fun _ _ h => nomatch h) (fun _ => by decide)
        (fun _ => by decide) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) 1 1 1 1 1 1 (fun _ => 1)
        (fun _ h _ => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h _ => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim)
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      IsEmpty.exists_iff] using
      succProbability_tfheDecisionForestFailureGame_le 4 8 0 0 0 0 0 0 0 0 0 0 0 5 s1 p1 bk1 pf1 pf1
        ks1 (fun _ => dtCoin) F0 Fin.elim0 (fun _ k => k.elim0) (fun _ => by decide)
        (fun _ => by decide) (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0)
        (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0)
        (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0) 1 1 1 1 1 1 (fun _ => 1)
        (fun _ ⟨k, _⟩ _ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ _ => k.elim0)
        (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0) (fun _ ⟨k, _⟩ => k.elim0)
        (fun _ ⟨k, _⟩ => k.elim0)
  · have hno : ¬ ∃ k : Fin 1, Fz.weights k ≠ 0 ∧ (Fz.trees k).depth ≠ 0 := by
      rintro ⟨k, hw, _⟩
      fin_cases k
      exact hw rfl
    simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, hno] using
      succProbability_tfheDecisionForestFailureGame_le 4 8 0 0 0 0 0 0 0 0 0 0 0 5 s1 p1 bk1 pf1 pf1
        ks1 (fun _ => dtCoin) Fz ![0, 0]
        (fun _ k hw => by
          fin_cases k
          exact (hw rfl).elim)
        (fun _ => by simp [Fz, DecisionForest.eval])
        (fun _ => by simp [Fz, tfheDecisionForestNoise])
        (fun _ h => (hno h).elim) (fun _ h => (hno h).elim) (fun _ h => (hno h).elim)
        (fun _ h => (hno h).elim) (fun _ h => (hno h).elim) (fun _ h => (hno h).elim)
        (fun _ h => (hno h).elim) 1 1 1 1 1 1 (fun _ => 1)
        (fun _ h _ => (hno h).elim) (fun _ h => (hno h).elim) (fun _ h _ => (hno h).elim)
        (fun _ h => (hno h).elim) (fun _ h => (hno h).elim) (fun _ h => (hno h).elim)
        (fun _ h => (hno h).elim)

-- Witness W2b (Boundary `W = n = 2` with uniform `sInLaw`): drops `δ_sIn = 1` cleanly to `= 0`
-- for both tree and forest.
private example :
    let q := 17592186044417
    (tfheDecisionTreeFailureGame q 4 8 4 4 4 4 12 (PMF.uniformOfFintype (Fin 2 → Bool)) dtPoly
      dtBK dtPFKS dtPFKS dtKSK (fun _ => dtCoin) dtTree1 ![1, 2]).succProbability = 0 ∧
    (tfheDecisionForestFailureGame q 4 16 4 4 4 4 12 (PMF.uniformOfFintype (Fin 2 → Bool)) dtPoly
      dtBK dtPFKS dtPFKS dtKSK (fun _ => dtCoin) dtForest1 ![1, 2]).succProbability = 0 := by
  obtain ⟨hodd, hqle, hcmp, hcb, hbT, hbF⟩ := dt_q_ok (Or.inl rfl) le_rfl
  obtain ⟨-, hpoly, hbk, hpf, hks, hcoin⟩ := dt_supps
  have hz {α : Type} {μ : PMF α} {P : α → Prop} (h : ∀ x ∈ μ.support, P x) :
      μ.toOuterMeasure {x | ¬ P x} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp h
  refine ⟨le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, ite_self,
      show dtTree1.depth ≠ 0 by decide, lt_self_iff_false, add_zero, Finset.sum_const_zero] using
      succProbability_tfheDecisionTreeFailureGame_le 4 8 4 4 4 4 12 2 1 1 1 1 1 3
        (PMF.uniformOfFintype _) dtPoly dtBK dtPFKS dtPFKS dtKSK (fun _ => dtCoin) dtTree1 ![1, 2]
        (fun _ => by simp [ValidDecisionTree, dtTree1, Cslib.DecisionTree.queries, thresholdPred])
        (fun _ => by simp [dtTree1, Cslib.DecisionTree.eval, thresholdPred])
        (fun _ => hbT) (fun _ _ => hodd) (fun _ _ => hqle) (fun _ _ => hqle) (fun _ _ => hqle)
        (fun _ _ => hqle) (fun _ _ => hcmp) (fun _ _ => hcb)
        1 0 0 0 0 0 (fun _ => 0) (fun _ _ h => (lt_irrefl 2 h).elim) (fun _ _ => hz hpoly)
        (fun _ _ _ => hz hbk) (fun _ _ => hz hpf) (fun _ _ => hz hpf) (fun _ _ => hz hks)
        (fun _ _ _ => hz hcoin)
  · have hact : ∃ k : Fin 2, dtForest1.weights k ≠ 0 ∧ (dtForest1.trees k).depth ≠ 0 :=
      ⟨0, by decide, by decide⟩
    simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, ite_self, hact,
      lt_self_iff_false, add_zero, Finset.sum_const_zero] using
      succProbability_tfheDecisionForestFailureGame_le 4 16 4 4 4 4 12 2 1 1 1 1 1 6
        (PMF.uniformOfFintype _) dtPoly dtBK dtPFKS dtPFKS dtKSK (fun _ => dtCoin) dtForest1
        ![1, 2]
        (fun _ k _ => by fin_cases k <;> simp [dtForest1, ValidDecisionTree, dtTree1, dtTree2,
          Cslib.DecisionTree.queries, thresholdPred])
        (fun _ => by simp [dtForest1, DecisionForest.eval, dtTree1, dtTree2,
          Cslib.DecisionTree.eval, thresholdPred, Fin.sum_univ_two])
        (fun _ => hbF) (fun _ _ => hodd) (fun _ _ => hqle) (fun _ _ => hqle) (fun _ _ => hqle)
        (fun _ _ => hqle) (fun _ _ => hcmp) (fun _ _ => hcb)
        1 0 0 0 0 0 (fun _ => 0) (fun _ _ h => (lt_irrefl 2 h).elim) (fun _ _ => hz hpoly)
        (fun _ _ _ => hz hbk) (fun _ _ => hz hpf) (fun _ _ => hz hpf) (fun _ _ => hz hks)
        (fun _ _ _ => hz hcoin)

-- Witness W2c (Boundary `n = 0` with `W = 0`): drops live `δ_bk = 1` (and `δ_sIn = 1`) cleanly
-- to `= 0` for both tree and forest.
private example :
    let q := 17592186044417
    let s0 : PMF (Fin 0 → Bool) := PMF.pure Fin.elim0
    let bk0 : PMF ((Fin 0 → Fin 12 → Negacyclic ℤ 16) × (Fin 0 → Fin 12 → Negacyclic ℤ 16)) :=
      PMF.pure (Fin.elim0, Fin.elim0)
    (tfheDecisionTreeFailureGame q 4 8 4 4 4 4 12 s0 dtPoly bk0 dtPFKS dtPFKS dtKSK
      (fun _ => dtCoin) dtTree1 ![1, 2]).succProbability = 0 ∧
    (tfheDecisionForestFailureGame q 4 16 4 4 4 4 12 s0 dtPoly bk0 dtPFKS dtPFKS dtKSK
      (fun _ => dtCoin) dtForest1 ![1, 2]).succProbability = 0 := by
  obtain ⟨hodd, hqle, hcmp, -, -, -⟩ := dt_q_ok (Or.inl rfl) (Nat.zero_le 2)
  obtain ⟨-, hpoly, -, hpf, hks, hcoin⟩ := dt_supps
  have hz {α : Type} {μ : PMF α} {P : α → Prop} (h : ∀ x ∈ μ.support, P x) :
      μ.toOuterMeasure {x | ¬ P x} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp h
  have hcb0 : 16 * (4 * pbsNoiseBound 0 16 4 12 1 4 12 1 + 17592186044417 % 4) +
      17592186044417 * (1 + 0) < 16 * 17592186044417 := by norm_num [pbsNoiseBound]
  refine ⟨le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, ite_self,
      show dtTree1.depth ≠ 0 by decide, lt_self_iff_false, add_zero, Finset.sum_const_zero] using
      succProbability_tfheDecisionTreeFailureGame_le 4 8 4 4 4 4 12 0 1 1 1 1 1 3
        (PMF.pure Fin.elim0) dtPoly (PMF.pure (Fin.elim0, Fin.elim0)) dtPFKS dtPFKS dtKSK
        (fun _ => dtCoin) dtTree1 ![1, 2]
        (fun _ => by simp [ValidDecisionTree, dtTree1, Cslib.DecisionTree.queries, thresholdPred])
        (fun _ => by simp [dtTree1, Cslib.DecisionTree.eval, thresholdPred])
        (fun _ => by norm_num [tfheDecisionTreeNoise, circuitBootNoiseBound, dtTree1,
          Cslib.DecisionTree.depth])
        (fun _ _ => hodd) (fun _ _ => hqle) (fun _ _ => hqle) (fun _ _ => hqle)
        (fun _ _ => hqle) (fun _ _ => hcmp) (fun _ _ => hcb0)
        1 0 1 0 0 0 (fun _ => 0) (fun _ _ h => (lt_irrefl 0 h).elim) (fun _ _ => hz hpoly)
        (fun _ _ h => (h rfl).elim) (fun _ _ => hz hpf) (fun _ _ => hz hpf) (fun _ _ => hz hks)
        (fun _ _ _ => hz hcoin)
  · have hact : ∃ k : Fin 2, dtForest1.weights k ≠ 0 ∧ (dtForest1.trees k).depth ≠ 0 :=
      ⟨0, by decide, by decide⟩
    simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, ite_self, hact,
      lt_self_iff_false, add_zero, Finset.sum_const_zero] using
      succProbability_tfheDecisionForestFailureGame_le 4 16 4 4 4 4 12 0 1 1 1 1 1 6
        (PMF.pure Fin.elim0) dtPoly (PMF.pure (Fin.elim0, Fin.elim0)) dtPFKS dtPFKS dtKSK
        (fun _ => dtCoin) dtForest1 ![1, 2]
        (fun _ k _ => by fin_cases k <;> simp [dtForest1, ValidDecisionTree, dtTree1, dtTree2,
          Cslib.DecisionTree.queries, thresholdPred])
        (fun _ => by simp [dtForest1, DecisionForest.eval, dtTree1, dtTree2,
          Cslib.DecisionTree.eval, thresholdPred, Fin.sum_univ_two])
        (fun _ => by norm_num [tfheDecisionForestNoise, tfheDecisionTreeNoise,
          circuitBootNoiseBound, dtForest1, dtTree1, dtTree2, Cslib.DecisionTree.depth,
          Fin.sum_univ_two])
        (fun _ _ => hodd) (fun _ _ => hqle) (fun _ _ => hqle) (fun _ _ => hqle)
        (fun _ _ => hqle) (fun _ _ => hcmp) (fun _ _ => hcb0)
        1 0 1 0 0 0 (fun _ => 0) (fun _ _ h => (lt_irrefl 0 h).elim) (fun _ _ => hz hpoly)
        (fun _ _ h => (h rfl).elim) (fun _ _ => hz hpf) (fun _ _ => hz hpf) (fun _ _ => hz hks)
        (fun _ _ _ => hz hcoin)

end Cslib.Crypto.RLWE.TFHE
