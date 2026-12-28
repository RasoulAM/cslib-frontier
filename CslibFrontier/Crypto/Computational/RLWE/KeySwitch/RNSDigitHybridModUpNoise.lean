/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybridModUp
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Bounds for Fast Pure-RNS `ModUp` Hybrid Key-Switching

Probabilistic decoding-error games, tail union bounds, independent sub-Gaussian coefficient tail
specializations, and exact `= 1` noise-overflow sharpness for the three fast centered pure-RNS
`ModUp` `dnum`-partitioned hybrid key-switching primitives in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybridModUp.lean` (background:
[BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [GentryHaleviSmart2012b], [HaleviPolyakovShoup2019], [Hoeffding1963],
[Vershynin2018]):

1. **BGV `t`-scaled fast-`ModUp` key-switching (`rnsBlockFastModUpKsBgvDecodeErrorGame`):** tail
   union bound, sub-Gaussian specialization, and exact `= 1` modular wrap-around sharpness under
   `Nat.Coprime t B.Q` and `e ↦ e + (B.Q / t) • 1` when `¬ t ∣ B.Q`.
2. **BFV multiplication with unscaled (`t = 1`) fast-`ModUp` relinearization
   (`rnsBlockFastModUpRelinBfvDecodeErrorGame`):** four-tail union bound, sub-Gaussian
   specialization, and exact `= 1` MSB-shift sharpness under
   `v₁ ↦ v₁ + BFV.delta B.Q t • BFV.plainLift 1` whenever `m₂ ≠ 0`.
3. **BGV `t`-scaled fast-`ModUp` Galois substitution/rotation
   (`rnsBlockFastModUpAutBgvDecodeErrorGame`):** tail union bound, sub-Gaussian specialization, and
   exact `= 1` modular wrap-around sharpness under `Nat.Coprime t B.Q` and `Nat.Coprime g d`.

Exact `ModUp` decoding-error games are not duplicated here because
`rnsBlockHybridModUpExactKeySwitch_eq` identifies them limbwise with the games in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybridNoise.lean`.

## Scope

* All three games are `noncomputable` ideal `PMF` distributions (no PPT efficiency witness) and are
  `@[expose]`d without `PMF.pure false` short-circuits: every game runs directly on all
  `(k, k_aux, dnum, d, t)` (including `k = dnum = 0`, `k_aux = 0`, `d = 0`, `t = 0`, `t = 1`,
  `B.Q = 1`, and `B_aux.Q = 1`).
* **Pure-RNS qualification and overflow bound.** The underlying fast-`ModUp` evaluators extend
  centered block digits with `fastBconvCentered` and no redundant `m_sk` modulus, and lower
  limb-by-limb outputs back to `B` via `rnsModDownFromAux` (which CRT-reconstructs solely over the
  auxiliary basis `B_aux`, never over `B.Q * B_aux.Q`). Noise bounds use
  `rnsBlockFastModUpKSNoiseBound`, which incorporates the `fastBconvCentered` overflow bound
  `((π.blockList j).length / 2) * π.blockMod B j` per digit block.
* **Boundary guards and minimal typeclasses.** Every definition and theorem derives `NeZero B.Q`,
  `NeZero B_aux.Q`, and `NeZero (B.Q * B_aux.Q)` internally from `B.Q_ne_zero` and
  `B_aux.Q_ne_zero`. On all six upper-bound theorems (`_le` and `_le_of_subgaussian`), the
  degenerate `Subsingleton` plaintext regime `d = 0 ∨ t = 1` yields failure probability `0`
  unconditionally, so `hcop_BP`, `hcop_tP`, `hcop_tQ` (`Nat.Coprime t B.Q` on the four BGV
  upper-bound theorems; unscaled `t = 1` BFV relinearization discharges coprimality internally via
  `Nat.coprime_one_left B.Q`), `hcop_g`, `hbudget`, and tail/sub-Gaussian premises are
  guarded by `d ≠ 0 → t ≠ 1 →`; the two BGV secret tails are further guarded by `B_aux.Q ≠ 1 →`
  (since `B_aux.Q / 2 = 0` removes `sNorm` from `rnsBlockFastModUpKSNoiseBound` at `B_aux.Q = 1`).
  Both BGV `_shift_eq_one` theorems require `Nat.Coprime t B.Q` alongside `¬ t ∣ B.Q`.
  Because `π.assign : Fin k → Fin dnum` maps into `Fin 0` when `dnum = 0`, `dnum = 0` forces
  `k = 0` and hence `B.Q = 1`. The six ordinary upper-bound theorems require `[NeZero t]` (at
  `B.Q = 1` and `t = 0`, their BGV and BFV budgets reduce to `0 < 1`); only the shifted BGV budgets
  contain `B.Q % t`, allowing both BGV `_shift_eq_one` theorems to derive `NeZero t` internally
  from `hbudget` (via `1 % 0 = 1`), and BFV `_shift_eq_one` needs no `[NeZero d]` because `m₂ ≠ 0`
  excludes `d = 0`. In `rnsBlockFastModUpKsBgvDecodeErrorGame`, `sInLaw` is completely
  unconstrained.
* **Substitution endomorphism vs. rotation.** `rnsBlockFastModUpAutBgvDecodeErrorGame` requires
  only `Odd g`, whereas its three decoding-error theorems require `d ≠ 0 → t ≠ 1 → Nat.Coprime g d`
  (or `Nat.Coprime g d` in `_shift_eq_one`) so `τ_g` preserves `ℓ_∞` noise bounds.
* **Variance proxies at `σ_* = 0`:** none of the three `_le_of_subgaussian` theorems requires
  positivity of `σ : ℝ≥0`; at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* Iterated limb-by-limb `ModDown` across `B_aux`, circular/RLWE security reductions, and runtime
  certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsBlockFastModUpKsBgvDecodeErrorGame`: BGV decoding-error game for
  `rnsBlockHybridModUpFastKeySwitch` reassembled over `B`.
* `Cslib.Crypto.RLWE.rnsBlockFastModUpRelinBfvDecodeErrorGame`: BFV multiplication decoding-error
  game for unscaled (`t = 1`) `rnsBlockHybridModUpFastRelin` on `BFV.tensorMul`.
* `Cslib.Crypto.RLWE.rnsBlockFastModUpAutBgvDecodeErrorGame`: BGV decoding-error game for
  `rnsBlockHybridModUpFastAutomorphKeySwitch` reassembled over `B`.

## Main results

* `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_shift_eq_one`: tail
  union bound, sub-Gaussian specialization, and exact `= 1` wrap-around sharpness for BGV
  fast-`ModUp` key-switching.
* `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_shift_eq_one`:
  four-tail union bound, sub-Gaussian specialization, and exact `= 1` MSB-shift sharpness for BFV
  fast-`ModUp` relinearization.
* `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_shift_eq_one`: tail
  union bound, sub-Gaussian specialization, and exact `= 1` wrap-around sharpness for BGV
  fast-`ModUp` Galois rotation.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, LNCS, Springer, 2017, pp. 423–442.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, LNCS, Springer, 2019,
  pp. 83–105.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Private Helpers -/

private theorem phase_reassemble_of_limbs {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (out : ∀ i : Fin k, Ciphertext d (B.q i)) (s : Negacyclic ℤ d)
    (target : Negacyclic (ZMod B.Q) d) (q_err : Negacyclic ℤ d)
    (hph : ∀ i : Fin k, (out i).phase (castPoly s) =
      rnsPolyEquiv B d target i - (t : ZMod (B.q i)) • castPoly q_err) :
    (⟨(rnsPolyEquiv B d).symm fun i => (out i).mask,
      (rnsPolyEquiv B d).symm fun i => (out i).body⟩ : Ciphertext d B.Q).phase (castPoly s) =
      target - (t : ZMod B.Q) • castPoly q_err := by
  apply (rnsPolyEquiv B d).injective
  funext i
  rw [rnsPolyEquiv_phase, rnsPolyEquiv_castPoly]
  have h1 : rnsPolyEquiv B d ((rnsPolyEquiv B d).symm fun j => (out j).mask) i = (out i).mask :=
    congrFun ((rnsPolyEquiv B d).apply_symm_apply _) i
  have h2 : rnsPolyEquiv B d ((rnsPolyEquiv B d).symm fun j => (out j).body) i = (out i).body :=
    congrFun ((rnsPolyEquiv B d).apply_symm_apply _) i
  simp only [Ciphertext.phase, h1, h2]
  rw [← Ciphertext.phase, hph i, map_sub, Pi.sub_apply, ← BGV.castPoly_smul_nat,
    ← BGV.castPoly_smul_nat, rnsPolyEquiv_castPoly]

private theorem rnsBlockFastModUpKSNoiseBound_sum_le {k dnum d P B_ksk B_s : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (s : Negacyclic ℤ d)
    (hs : P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) :
    rnsBlockFastModUpKSNoiseBound π B d P B_ksk (∑ l : Fin d, (s.coeffs l).natAbs) ≤
      rnsBlockFastModUpKSNoiseBound π B d P B_ksk (d * B_s) := by
  by_cases hP1 : P = 1
  · subst hP1
    simp [rnsBlockFastModUpKSNoiseBound]
  · have hsum : ∑ l : Fin d, (s.coeffs l).natAbs ≤ d * B_s :=
      (Finset.sum_le_sum fun l _ => Int.ofNat_le.mp
        (Int.natCast_natAbs (s.coeffs l) ▸ hs hP1 l)).trans_eq (by simp)
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left hsum 1)) _)

private theorem neZero_of_fastModUp_bgv_shift_budget {k dnum d t P B_e B_ksk B_s : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d P B_ksk (d * B_s)) +
      B.Q % t) < B.Q) : NeZero t :=
  ⟨fun ht => by
    subst ht
    have hQ := Nat.pos_of_ne_zero B.Q_ne_zero
    simp only [Nat.mod_zero] at hbudget
    omega⟩

private theorem bgv_decrypt_fastModUp_of_phase {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (t P B_s B_in B_ksk : ℕ) (s : Negacyclic ℤ d) (ct_out : Ciphertext d B.Q)
    (v_in : Negacyclic ℤ d) (m' : Negacyclic (ZMod t) d) (q_err : Negacyclic ℤ d)
    (hs : P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hph : ct_out.phase (castPoly s) = castPoly v_in - (t : ZMod B.Q) • castPoly q_err)
    (hmod : castPoly (q := t) v_in = m')
    (hv : ∀ i, |v_in.coeffs i| ≤ (B_in : ℤ))
    (hq : ∀ i, |q_err.coeffs i| ≤
      (rnsBlockFastModUpKSNoiseBound π B d P B_ksk (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ))
    (hbudget : 2 * (B_in + t * rnsBlockFastModUpKSNoiseBound π B d P B_ksk (d * B_s)) < B.Q) :
    BGV.decrypt t (castPoly s) ct_out = m' := by
  simpa only [← hmod] using BGV.decrypt_scaled (castPoly s) ct_out v_in (-q_err)
    (by rw [hph, map_add, smul_neg, map_neg, BGV.castPoly_smul_nat, sub_eq_add_neg])
    hv
    (fun i => by
      rw [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
      exact (hq i).trans (Int.ofNat_le.mpr (rnsBlockFastModUpKSNoiseBound_sum_le π B s hs)))
    (by rwa [mul_comm _ t])

private theorem toOuterMeasure_fastModUpBgvInner_le {k k_aux dnum d : ℕ}
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (B_s B_e B_ksk : ℕ)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d))
    (δ_s δ_e δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : B_aux.Q ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (pred : Negacyclic ℤ d → Negacyclic (ZMod B.Q) d → Negacyclic ℤ d →
      (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d) → (Fin dnum → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a_in e a_ksk e_ksk,
      (B_aux.Q ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |e.coeffs i| ≤ (B_e : ℤ)) →
      (∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) →
      pred s a_in e a_ksk e_ksk ∉ ev) :
    letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
    letI : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
    (sLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
        eLaw.bind fun e =>
          (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d)).bind
            fun a_ksk => kskErrLaw.map fun e_ksk => pred s a_in e a_ksk e_ksk).toOuterMeasure ev ≤
      (((if B_aux.Q = 1 then 0 else δ_s) + δ_e + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
  rw [add_assoc]
  exact ThresholdFHE.toOuterMeasure_guard_bind_le sLaw _ (B_aux.Q = 1) _ δ_s _ ev hs fun s hs' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
    ThresholdFHE.toOuterMeasure_bind_tail_le eLaw _ _ ev he fun e he' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk => by
      rw [← PMF.bind_pure_comp]
      simpa only [add_zero] using ThresholdFHE.toOuterMeasure_bind_tail_le kskErrLaw _ _ ev
        (err := 0) hksk fun e_ksk hksk' =>
          le_of_eq (by
            simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply,
              ite_eq_right (hgood s a_in e a_ksk e_ksk hs' he' hksk'), ENNReal.coe_zero])

private theorem toOuterMeasure_fastModUpBfv_le {k k_aux dnum d : ℕ}
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (B_s B₁ B₂ B_ksk : ℕ)
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d))
    (δ_s δ₁ δ₂ δ_rlk : ℝ≥0) (ev : Set Bool)
    (hs : sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : vLaw₁.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : vLaw₂.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk)
    (pred : Negacyclic ℤ d → Negacyclic (ZMod B.Q) d → Negacyclic (ZMod B.Q) d →
      Negacyclic ℤ d → Negacyclic ℤ d → (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d) →
      (Fin dnum → Negacyclic ℤ d) → Bool)
    (hgood : ∀ s a₁ a₂ v₁ v₂ a_rlk e_rlk,
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |v₁.coeffs i| ≤ (B₁ : ℤ)) →
      (∀ i, |v₂.coeffs i| ≤ (B₂ : ℤ)) →
      (∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      pred s a₁ a₂ v₁ v₂ a_rlk e_rlk ∉ ev) :
    letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
    letI : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
    (sLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₁ =>
        (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₂ =>
          vLaw₁.bind fun v₁ =>
            vLaw₂.bind fun v₂ =>
              (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d)).bind
                fun a_rlk => rlkErrLaw.map fun e_rlk =>
                  pred s a₁ a₂ v₁ v₂ a_rlk e_rlk).toOuterMeasure ev ≤
      ((δ_s + δ₁ + δ₂ + δ_rlk : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
  rw [add_assoc, add_assoc]
  exact ThresholdFHE.toOuterMeasure_bind_tail_le sLaw _ _ ev hs fun s hs' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₁ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₂ =>
    ThresholdFHE.toOuterMeasure_bind_tail_le vLaw₁ _ _ ev hv₁ fun v₁ hv₁' =>
    ThresholdFHE.toOuterMeasure_bind_tail_le vLaw₂ _ _ ev hv₂ fun v₂ hv₂' =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_rlk => by
      rw [← PMF.bind_pure_comp]
      simpa only [add_zero] using ThresholdFHE.toOuterMeasure_bind_tail_le rlkErrLaw _ _ ev
        (err := 0) hrlk fun e_rlk hrlk' =>
          le_of_eq (by
            simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply,
              ite_eq_right (hgood s a₁ a₂ v₁ v₂ a_rlk e_rlk hs' hv₁' hv₂' hrlk'),
              ENNReal.coe_zero])

/-! ### 2. BGV `t`-Scaled Fast Pure-RNS `ModUp` Key-Switching -/

/-- BGV decoding-error game for `dnum`-partitioned `t`-scaled fast centered pure-RNS `ModUp`
key-switching (`rnsBlockHybridModUpFastKeySwitch`, lowered via `rnsModDownFromAux` and reassembled
over `B` via `(rnsPolyEquiv B d).symm`). -/
@[expose] noncomputable def rnsBlockFastModUpKsBgvDecodeErrorGame {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
  sInLaw.bind fun s₁ =>
    sOutLaw.bind fun s₂ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
        eLaw.bind fun e =>
          (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d)).bind
            fun a_ksk =>
              kskErrLaw.map fun e_ksk =>
                let ct := BGV.encrypt t (castPoly s₁) a_in e m
                let ksk := rnsBlockHybridKSKEncrypt π B t B_aux.Q s₁ s₂ a_ksk e_ksk
                let out := rnsBlockHybridModUpFastKeySwitch π B B_aux t
                  (fun j i =>
                    let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
                    ⟨rnsPolyEquiv B d (p (ksk.entries j).mask) i,
                      rnsPolyEquiv B d (p (ksk.entries j).body) i⟩)
                  (fun j r =>
                    let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
                    ⟨rnsPolyEquiv B_aux d (p (ksk.entries j).mask) r,
                      rnsPolyEquiv B_aux d (p (ksk.entries j).body) r⟩)
                  (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩)
                let ct_out : Ciphertext d B.Q :=
                  ⟨(rnsPolyEquiv B d).symm fun i => (out i).mask,
                    (rnsPolyEquiv B d).symm fun i => (out i).body⟩
                decide (BGV.decrypt t (castPoly s₂) ct_out ≠ m)

/-- Tail union bound for `rnsBlockFastModUpKsBgvDecodeErrorGame`: guards coprimality, budget, and
tail premises on `d ≠ 0 → t ≠ 1 →` (`B_aux.Q ≠ 1 →` for `hs`), leaving `sInLaw` unconstrained. -/
theorem succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ) [NeZero t]
    (B_s B_e B_ksk : ℕ)
    (hcop_BP : d ≠ 0 → t ≠ 1 → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → t ≠ 1 → Nat.Coprime t B_aux.Q)
    (hcop_tQ : d ≠ 0 → t ≠ 1 → Nat.Coprime t B.Q)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s))) < B.Q)
    (δ_s δ_e δ_ksk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → B_aux.Q ≠ 1 →
      sOutLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : d ≠ 0 → t ≠ 1 → eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : d ≠ 0 → t ≠ 1 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (rnsBlockFastModUpKsBgvDecodeErrorGame π B B_aux t sInLaw sOutLaw eLaw kskErrLaw
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if B_aux.Q = 1 then 0 else δ_s) + δ_e + δ_ksk := by
  by_cases htriv : d = 0 ∨ t = 1
  · rw [ite_eq_left htriv]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [rnsBlockFastModUpKsBgvDecodeErrorGame, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le sInLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le sOutLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le eLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        rw [← PMF.bind_pure_comp]
        exact PMF.toOuterMeasure_bind_le kskErrLaw _ _ fun _ => le_of_eq (by
          simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
            decide_eq_false (fun hne => not_deg_of_ne hne htriv), Bool.false_eq_true, ↓reduceIte])
  · push Not at htriv
    rw [ite_eq_right (by omega)]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s₁ =>
      toOuterMeasure_fastModUpBgvInner_le B B_aux B_s B_e B_ksk sOutLaw eLaw kskErrLaw
        δ_s δ_e δ_ksk {true} (hs htriv.1 htriv.2) (he htriv.1 htriv.2) (hksk htriv.1 htriv.2) _
        fun s₂ a_in e a_ksk e_ksk hs' he' hksk' => ?_
    obtain ⟨q_err, hph, hq⟩ := phase_rnsBlockHybridModUpFastKeySwitch_noise_le π B B_aux t
      (hcop_BP htriv.1 htriv.2) (hcop_tP htriv.1 htriv.2) (hcop_tQ htriv.1 htriv.2)
      (rnsBlockHybridKSKEncrypt π B t B_aux.Q s₁ s₂ a_ksk e_ksk)
      (BGV.encrypt t (castPoly s₁) a_in e m) s₁ s₂ e_ksk
      (isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B t B_aux.Q (hcop_tQ htriv.1 htriv.2)
        s₁ s₂ a_ksk e_ksk) hksk'
    have hph' := phase_reassemble_of_limbs B t _ s₂ _ q_err hph
    rw [BGV.phase_encrypt] at hph'
    have hdec := bgv_decrypt_fastModUp_of_phase π B t B_aux.Q B_s (t / 2 + t * B_e) B_ksk s₂ _ _
      m q_err hs' hph' (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
      (BGV.abs_encrypt_phase_le m he') hq (by
        have hb := hbudget htriv.1 htriv.2
        rwa [add_assoc, ← mul_add])
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact hdec

/-- Independent sub-Gaussian tail specialization for `rnsBlockFastModUpKsBgvDecodeErrorGame` with
distinct finite coordinate carriers and unguarded variance proxies
`σ_s ^ 2, σ_e ^ 2, σ_ksk ^ 2`. -/
theorem succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le_of_subgaussian {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ) [NeZero t]
    {Ω_s Ω_e Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (B_s B_e B_ksk : ℕ)
    (hcop_BP : d ≠ 0 → t ≠ 1 → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → t ≠ 1 → Nat.Coprime t B_aux.Q)
    (hcop_tQ : d ≠ 0 → t ≠ 1 → Nat.Coprime t B.Q) (sInLaw : PMF (Negacyclic ℤ d))
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin dnum × Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 → B_aux.Q ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_e : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (hsub_ksk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s))) <
        B.Q) :
    (rnsBlockFastModUpKsBgvDecodeErrorGame π B B_aux t sInLaw
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j => Negacyclic.ofCoeffs fun i => val_ksk (ω (j, i)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if B_aux.Q = 1 then 0 else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((dnum * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le π B B_aux t B_s B_e B_ksk hcop_BP
    hcop_tP hcop_tQ sInLaw _ _ _ m hbudget _ _ _
    (fun hd ht hP => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd ht hP))
    (fun hd ht => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd ht))
    (fun hd ht => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht))

/-- Exact `= 1` modular wrap-around sharpness for `rnsBlockFastModUpKsBgvDecodeErrorGame`: shifting
`eLaw` by `((B.Q / t : ℕ) : ℤ) • 1` under `Nat.Coprime t B.Q` and `¬ t ∣ B.Q` forces decryption to
disagree with `m` on every supported draw (`NeZero t` is derived internally from `hbudget`). -/
theorem succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_shift_eq_one
    {k k_aux dnum d : ℕ} [NeZero d] (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (B_aux : RNSBasis k_aux) (t B_s B_e B_ksk : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q) (hdvd : ¬ t ∣ B.Q)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk
      (d * B_s)) + B.Q % t) < B.Q)
    (hs_supp : B_aux.Q ≠ 1 → ∀ s ∈ sOutLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hksk_supp : ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsBlockFastModUpKsBgvDecodeErrorGame π B B_aux t sInLaw sOutLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).succProbability = 1 := by
  have : NeZero t := neZero_of_fastModUp_bgv_shift_budget π B hbudget
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (rnsBlockFastModUpKsBgvDecodeErrorGame π B B_aux t sInLaw sOutLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).toOuterMeasure {false} ≤
      (((if B_aux.Q = 1 then 0 else (0 : ℝ≥0)) + 0 + 0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [rnsBlockFastModUpKsBgvDecodeErrorGame, PMF.bind_map]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s₁ =>
      toOuterMeasure_fastModUpBgvInner_le B B_aux B_s B_e B_ksk sOutLaw eLaw kskErrLaw 0 0 0
        {false} (fun hP => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp hP))
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp he_supp)
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hksk_supp) _
        fun s₂ a_in e a_ksk e_ksk hs' he' hksk' => ?_
    obtain ⟨hph_in, hm', hv_in⟩ := BGV.phase_encrypt_add_shift (castPoly (q := B.Q) s₁) a_in e 1
      he' Negacyclic.abs_one_coeffs_le m
    rw [map_one] at hm'
    obtain ⟨q_err, hph, hq⟩ := phase_rnsBlockHybridModUpFastKeySwitch_noise_le π B B_aux t
      hcop_BP hcop_tP hcop_tQ (rnsBlockHybridKSKEncrypt π B t B_aux.Q s₁ s₂ a_ksk e_ksk)
      (BGV.encrypt t (castPoly s₁) a_in (e + ((B.Q / t : ℕ) : ℤ) • 1) m) s₁ s₂ e_ksk
      (isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B t B_aux.Q hcop_tQ s₁ s₂ a_ksk e_ksk) hksk'
    have hph' := phase_reassemble_of_limbs B t _ s₂ _ q_err hph
    rw [hph_in] at hph'
    have hdec := bgv_decrypt_fastModUp_of_phase π B t B_aux.Q B_s (t / 2 + t * B_e + B.Q % t)
      B_ksk s₂ _ _ _ q_err hs' hph' hm' hv_in hq (by linarith)
    have hne := BGV.sub_natSmul_ne_self_of_not_dvd m 1 ⟨0, NeZero.pos d⟩
      (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) hdvd
    rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 3. BFV Multiplication with Unscaled (`t = 1`) Fast Pure-RNS `ModUp` Relinearization -/

/-- BFV decoding-error game for homomorphic multiplication followed by unscaled (`t = 1`)
`dnum`-partitioned fast centered pure-RNS `ModUp` relinearization
(`rnsBlockHybridModUpFastRelin`, lowered via `rnsModDownFromAux` and reassembled over `B`). -/
@[expose] noncomputable def rnsBlockFastModUpRelinBfvDecodeErrorGame {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₂ =>
        vLaw₁.bind fun v₁ =>
          vLaw₂.bind fun v₂ =>
            (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d)).bind
              fun a_rlk =>
                rlkErrLaw.map fun e_rlk =>
                  let ct₁ := BFV.encrypt t (castPoly s) a₁ v₁ m₁
                  let ct₂ := BFV.encrypt t (castPoly s) a₂ v₂ m₂
                  let qct := BFV.tensorMul t ct₁ ct₂
                  let rlk := rnsBlockHybridKSKEncrypt π B 1 B_aux.Q (s ^ 2) s a_rlk e_rlk
                  let out := rnsBlockHybridModUpFastRelin π B B_aux 1
                    (fun j i =>
                      let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
                      ⟨rnsPolyEquiv B d (p (rlk.entries j).mask) i,
                        rnsPolyEquiv B d (p (rlk.entries j).body) i⟩)
                    (fun j r =>
                      let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
                      ⟨rnsPolyEquiv B_aux d (p (rlk.entries j).mask) r,
                        rnsPolyEquiv B_aux d (p (rlk.entries j).body) r⟩)
                    (fun i => ⟨rnsPolyEquiv B d qct.c0 i, rnsPolyEquiv B d qct.c1 i,
                      rnsPolyEquiv B d qct.c2 i⟩)
                  let ct_out : Ciphertext d B.Q :=
                    ⟨(rnsPolyEquiv B d).symm fun i => (out i).mask,
                      (rnsPolyEquiv B d).symm fun i => (out i).body⟩
                  decide (BFV.decrypt t (castPoly s) ct_out ≠ m₁ * m₂)

private theorem bfv_decrypt_fastModUpRelin_of_phase {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ) [NeZero t]
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (B_s B₁ B₂ B_ksk : ℕ)
    (s : Negacyclic ℤ d) (hs : ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (ct₁ ct₂ : Ciphertext d B.Q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m₂ + v₂))
    (hv₁ : ∀ i, |v₁.coeffs i| ≤ (B₁ : ℤ)) (hv₂ : ∀ i, |v₂.coeffs i| ≤ (B₂ : ℤ))
    (a_rlk : Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d) (e_rlk : Fin dnum → Negacyclic ℤ d)
    (hrlk : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ))
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
      (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ)) :
    let qct := BFV.tensorMul t ct₁ ct₂
    let rlk := rnsBlockHybridKSKEncrypt π B 1 B_aux.Q (s ^ 2) s a_rlk e_rlk
    let out := rnsBlockHybridModUpFastRelin π B B_aux 1
      (fun j i =>
        let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
        ⟨rnsPolyEquiv B d (p (rlk.entries j).mask) i,
          rnsPolyEquiv B d (p (rlk.entries j).body) i⟩)
      (fun j r =>
        let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
        ⟨rnsPolyEquiv B_aux d (p (rlk.entries j).mask) r,
          rnsPolyEquiv B_aux d (p (rlk.entries j).body) r⟩)
      (fun i => ⟨rnsPolyEquiv B d qct.c0 i, rnsPolyEquiv B d qct.c1 i,
        rnsPolyEquiv B d qct.c2 i⟩)
    BFV.decrypt t (castPoly s)
      ⟨(rnsPolyEquiv B d).symm fun i => (out i).mask,
        (rnsPolyEquiv B d).symm fun i => (out i).body⟩ = m₁ * m₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Negacyclic.ext (funext fun i => Fin.elim0 i)
  have hsum_lt : (2 : ℚ) * ((B₁ : ℚ) + (B₂ : ℚ)) < (B.Q : ℚ) := by
    have hadd := BFV.add_le_tensorNoiseBound (q := B.Q) hd (NeZero.pos t) B_s B₁ B₂
    have ht1 : (1 : ℚ) ≤ (t : ℚ) := Nat.one_le_cast.mpr (NeZero.pos t)
    have hks_nn : (0 : ℚ) ≤ (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s) : ℚ) :=
      by positivity
    have hrm_nn : (0 : ℚ) ≤ ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ) := by positivity
    nlinarith
  obtain ⟨v_t, _, _, hq_ph, hv_t⟩ := BFV.tensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂
    hph₁ hph₂ hv₁ hv₂ (by exact_mod_cast show (2 : ℚ) * (B₁ : ℚ) < (B.Q : ℚ) by linarith)
    (by exact_mod_cast show (2 : ℚ) * (B₂ : ℚ) < (B.Q : ℚ) by linarith)
  obtain ⟨q_err, hrel_ph, hq_err⟩ := phase_rnsBlockHybridModUpFastRelin_noise_le π B B_aux 1
    hcop_BP (Nat.coprime_one_left B_aux.Q) (Nat.coprime_one_left B.Q)
    (rnsBlockHybridKSKEncrypt π B 1 B_aux.Q (s ^ 2) s a_rlk e_rlk)
    (BFV.tensorMul t ct₁ ct₂) s e_rlk
    (isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B 1 B_aux.Q (Nat.coprime_one_left B.Q)
      (s ^ 2) s a_rlk e_rlk) hrlk
  have hph' := phase_reassemble_of_limbs B 1 _ s _ q_err hrel_ph
  refine BFV.decrypt_correct_of_rat_bound (castPoly s) _ (m₁ * m₂) (v_t - q_err) ?_ (fun i => ?_)
    hbudget
  · rw [hph', hq_ph, Nat.cast_one, one_smul, ← map_sub]
    exact congrArg castPoly (by abel)
  · have hks : |(q_err.coeffs i : ℚ)| ≤
        (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s) : ℚ) := by
      exact_mod_cast (hq_err i).trans
        (Int.ofNat_le.mpr (rnsBlockFastModUpKSNoiseBound_sum_le π B s fun _ => hs))
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (hv_t i) hks)

/-- Four-tail union bound for `rnsBlockFastModUpRelinBfvDecodeErrorGame`: requires no coprimality
between `t` and `B_aux.Q`, and guards `hcop_BP`, `hbudget`, and all tail premises on
`d ≠ 0 → t ≠ 1 →`. -/
theorem succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ) [NeZero t]
    (B_s B₁ B₂ B_ksk : ℕ) (hcop_BP : d ≠ 0 → t ≠ 1 → Nat.Coprime B.Q B_aux.Q)
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
        (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s) : ℚ)) +
        ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ))
    (δ_s δ₁ δ₂ δ_rlk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : d ≠ 0 → t ≠ 1 → vLaw₁.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : d ≠ 0 → t ≠ 1 → vLaw₂.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : d ≠ 0 → t ≠ 1 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk) :
    (rnsBlockFastModUpRelinBfvDecodeErrorGame π B B_aux t sLaw vLaw₁ vLaw₂ rlkErrLaw m₁
      m₂).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else δ_s + δ₁ + δ₂ + δ_rlk := by
  by_cases htriv : d = 0 ∨ t = 1
  · rw [ite_eq_left htriv]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [rnsBlockFastModUpRelinBfvDecodeErrorGame, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le sLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le vLaw₁ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le vLaw₂ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        rw [← PMF.bind_pure_comp]
        exact PMF.toOuterMeasure_bind_le rlkErrLaw _ _ fun _ => le_of_eq (by
          simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
            decide_eq_false (fun hne => not_deg_of_ne hne htriv), Bool.false_eq_true, ↓reduceIte])
  · push Not at htriv
    rw [ite_eq_right (by omega)]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    refine toOuterMeasure_fastModUpBfv_le B B_aux B_s B₁ B₂ B_ksk sLaw vLaw₁ vLaw₂ rlkErrLaw
      δ_s δ₁ δ₂ δ_rlk {true} (hs htriv.1 htriv.2) (hv₁ htriv.1 htriv.2) (hv₂ htriv.1 htriv.2)
      (hrlk htriv.1 htriv.2) _ fun s a₁ a₂ v₁ v₂ a_rlk e_rlk hs' hv₁' hv₂' hrlk' => ?_
    have hdec := bfv_decrypt_fastModUpRelin_of_phase π B B_aux t (hcop_BP htriv.1 htriv.2)
      B_s B₁ B₂ B_ksk s hs' (BFV.encrypt t (castPoly s) a₁ v₁ m₁)
      (BFV.encrypt t (castPoly s) a₂ v₂ m₂) m₁ m₂ v₁ v₂
      (BFV.phase_encrypt t (castPoly s) a₁ v₁ m₁) (BFV.phase_encrypt t (castPoly s) a₂ v₂ m₂)
      hv₁' hv₂' a_rlk e_rlk hrlk' (hbudget htriv.1 htriv.2)
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact hdec

/-- Independent sub-Gaussian tail specialization for `rnsBlockFastModUpRelinBfvDecodeErrorGame`
with distinct finite coordinate carriers and unguarded variance proxies
`σ_s ^ 2, σ₁ ^ 2, σ₂ ^ 2, σ_rlk ^ 2`. -/
theorem succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le_of_subgaussian
    {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (B_aux : RNSBasis k_aux) (t : ℕ) [NeZero t]
    {Ω_s Ω₁ Ω₂ Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_s B₁ B₂ B_ksk : ℕ) (hcop_BP : d ≠ 0 → t ≠ 1 → Nat.Coprime B.Q B_aux.Q)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin dnum × Fin d → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub₁ : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ i).toMeasure)
    (hsub₂ : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ i).toMeasure)
    (hsub_rlk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk ji).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
        (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s) : ℚ)) +
        ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ)) :
    (rnsBlockFastModUpRelinBfvDecodeErrorGame π B B_aux t
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun i => val₁ (ω i))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun i => val₂ (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω j => Negacyclic.ofCoeffs fun i => val_rlk (ω (j, i)))
      m₁ m₂).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
        Real.toNNReal (((dnum * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) :=
  succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le π B B_aux t B_s B₁ B₂ B_ksk hcop_BP
    _ _ _ _ m₁ m₂ hbudget _ _ _ _
    (fun hd ht => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd ht))
    (fun hd ht => toOuterMeasure_polyOfCoeffLaw_le μ₁ val₁ σ₁ B₁ (hsub₁ hd ht))
    (fun hd ht => toOuterMeasure_polyOfCoeffLaw_le μ₂ val₂ σ₂ B₂ (hsub₂ hd ht))
    (fun hd ht => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_rlk val_rlk σ_rlk B_ksk (hsub_rlk hd ht))

/-- Exact `= 1` MSB-shift overflow sharpness for `rnsBlockFastModUpRelinBfvDecodeErrorGame`:
shifting `vLaw₁` by `(BFV.delta B.Q t : ℤ) • BFV.plainLift 1` when `m₂ ≠ 0` forces decryption to
disagree with `m₁ * m₂` on every supported draw. -/
theorem succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_shift_eq_one
    {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (B_aux : RNSBasis k_aux) (t : ℕ) [NeZero t] (hcop_BP : Nat.Coprime B.Q B_aux.Q)
    (B_s B₁ B₂ B_ksk : ℕ) (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) (hm₂ : m₂ ≠ 0)
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s (B₁ + B.Q % t) B₂ +
      (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ))
    (hs_supp : ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hv₁_supp : ∀ v ∈ vLaw₁.support, ∀ i, |v.coeffs i| ≤ (B₁ : ℤ))
    (hv₂_supp : ∀ v ∈ vLaw₂.support, ∀ i, |v.coeffs i| ≤ (B₂ : ℤ))
    (hrlk_supp : ∀ e ∈ rlkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsBlockFastModUpRelinBfvDecodeErrorGame π B B_aux t sLaw
      (vLaw₁.map fun v => v + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1)
      vLaw₂ rlkErrLaw m₁ m₂).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hne : (m₁ + 1) * m₂ ≠ m₁ * m₂ := fun h => by
    rw [add_mul, one_mul] at h
    exact hm₂ (add_eq_left.mp h)
  have hzero : (rnsBlockFastModUpRelinBfvDecodeErrorGame π B B_aux t sLaw
      (vLaw₁.map fun v => v + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1)
      vLaw₂ rlkErrLaw m₁ m₂).toOuterMeasure {false} ≤ ((0 + 0 + 0 + 0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [rnsBlockFastModUpRelinBfvDecodeErrorGame, PMF.bind_map]
    refine toOuterMeasure_fastModUpBfv_le B B_aux B_s B₁ B₂ B_ksk sLaw vLaw₁ vLaw₂ rlkErrLaw
      0 0 0 0 {false} (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hv₁_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hv₂_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hrlk_supp) _
      fun s a₁ a₂ v₁ v₂ a_rlk e_rlk hs' hv₁' hv₂' hrlk' => ?_
    obtain ⟨hph₁, hv₁_sh⟩ := BFV.phase_encrypt_add_shift (castPoly (q := B.Q) s) a₁ v₁ hv₁' m₁ 1
    have hdec := bfv_decrypt_fastModUpRelin_of_phase π B B_aux t hcop_BP B_s (B₁ + B.Q % t) B₂
      B_ksk s hs'
      (BFV.encrypt t (castPoly s) a₁ (v₁ + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1) m₁)
      (BFV.encrypt t (castPoly s) a₂ v₂ m₂) (m₁ + 1) m₂ _ v₂ hph₁
      (BFV.phase_encrypt t (castPoly s) a₂ v₂ m₂) hv₁_sh hv₂' a_rlk e_rlk hrlk' hbudget
    rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 4. BGV `t`-Scaled Fast Pure-RNS `ModUp` Galois Substitution/Rotation -/

/-- BGV decoding-error game for `dnum`-partitioned fast centered pure-RNS `ModUp` Galois
substitution key-switching (`rnsBlockHybridModUpFastAutomorphKeySwitch`, lowered via
`rnsModDownFromAux` and reassembled over `B`). -/
@[expose] noncomputable def rnsBlockFastModUpAutBgvDecodeErrorGame {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t g : ℕ) (hg : Odd g)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * B_aux.Q) := ⟨mul_ne_zero B.Q_ne_zero B_aux.Q_ne_zero⟩
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
      eLaw.bind fun e =>
        (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * B_aux.Q)) d)).bind
          fun a_autk =>
            autkErrLaw.map fun e_autk =>
              let ct := BGV.encrypt t (castPoly s) a_in e m
              let autk := rnsBlockHybridKSKEncrypt π B t B_aux.Q (galoisAutomorph g hg s) s
                a_autk e_autk
              let out := rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux t g hg
                (fun j i =>
                  let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
                  ⟨rnsPolyEquiv B d (p (autk.entries j).mask) i,
                    rnsPolyEquiv B d (p (autk.entries j).body) i⟩)
                (fun j r =>
                  let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
                  ⟨rnsPolyEquiv B_aux d (p (autk.entries j).mask) r,
                    rnsPolyEquiv B_aux d (p (autk.entries j).body) r⟩)
                (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩)
              let ct_out : Ciphertext d B.Q :=
                ⟨(rnsPolyEquiv B d).symm fun i => (out i).mask,
                  (rnsPolyEquiv B d).symm fun i => (out i).body⟩
              decide (BGV.decrypt t (castPoly s) ct_out ≠ galoisAutomorph g hg m)

/-- Tail union bound for `rnsBlockFastModUpAutBgvDecodeErrorGame`: guards coprimality, `hcop_g`,
budget, and tail premises on `d ≠ 0 → t ≠ 1 →` (`B_aux.Q ≠ 1 →` for `hs`). -/
theorem succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t g : ℕ) [NeZero t]
    (B_s B_e B_ksk : ℕ)
    (hcop_BP : d ≠ 0 → t ≠ 1 → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → t ≠ 1 → Nat.Coprime t B_aux.Q)
    (hcop_tQ : d ≠ 0 → t ≠ 1 → Nat.Coprime t B.Q) (hg : Odd g)
    (hcop_g : d ≠ 0 → t ≠ 1 → Nat.Coprime g d) (sLaw eLaw : PMF (Negacyclic ℤ d))
    (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s))) < B.Q)
    (δ_s δ_e δ_autk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → B_aux.Q ≠ 1 →
      sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : d ≠ 0 → t ≠ 1 → eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hautk : d ≠ 0 → t ≠ 1 →
      autkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_autk) :
    (rnsBlockFastModUpAutBgvDecodeErrorGame π B B_aux t g hg sLaw eLaw autkErrLaw
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if B_aux.Q = 1 then 0 else δ_s) + δ_e + δ_autk := by
  by_cases htriv : d = 0 ∨ t = 1
  · rw [ite_eq_left htriv]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [rnsBlockFastModUpAutBgvDecodeErrorGame, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le sLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le eLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        rw [← PMF.bind_pure_comp]
        exact PMF.toOuterMeasure_bind_le autkErrLaw _ _ fun _ => le_of_eq (by
          simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
            decide_eq_false (fun hne => not_deg_of_ne hne htriv), Bool.false_eq_true, ↓reduceIte])
  · push Not at htriv
    rw [ite_eq_right (by omega)]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    refine toOuterMeasure_fastModUpBgvInner_le B B_aux B_s B_e B_ksk sLaw eLaw autkErrLaw
      δ_s δ_e δ_autk {true} (hs htriv.1 htriv.2) (he htriv.1 htriv.2) (hautk htriv.1 htriv.2) _
      fun s a_in e a_autk e_autk hs' he' hautk' => ?_
    obtain ⟨q_err, hph, hq⟩ := phase_rnsBlockHybridModUpFastAutomorphKeySwitch_noise_le π B B_aux
      t g (hcop_BP htriv.1 htriv.2) (hcop_tP htriv.1 htriv.2) (hcop_tQ htriv.1 htriv.2) hg
      (rnsBlockHybridKSKEncrypt π B t B_aux.Q (galoisAutomorph g hg s) s a_autk e_autk)
      (BGV.encrypt t (castPoly s) a_in e m) s e_autk
      (isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B t B_aux.Q (hcop_tQ htriv.1 htriv.2)
        _ s a_autk e_autk) hautk'
    have hph' := phase_reassemble_of_limbs B t _ s
      (galoisAutomorph g hg ((BGV.encrypt t (castPoly s) a_in e m).phase (castPoly s))) q_err
      fun i => (hph i).trans (by
        rw [rnsPolyEquiv_apply, ← mapPoly_galoisAutomorph, ← rnsPolyEquiv_apply])
    rw [BGV.phase_encrypt, castPoly, ← mapPoly_galoisAutomorph, ← castPoly] at hph'
    have hmod : castPoly (q := t) (galoisAutomorph g hg (centerLiftPoly m + (t : ℤ) • e)) =
        galoisAutomorph g hg m :=
      calc castPoly (q := t) (galoisAutomorph g hg (centerLiftPoly m + (t : ℤ) • e))
          = galoisAutomorph g hg (castPoly (q := t) (centerLiftPoly m + (t : ℤ) • e)) :=
              mapPoly_galoisAutomorph _ _ _ _
        _ = galoisAutomorph g hg m := by
              rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
    have hdec := bgv_decrypt_fastModUp_of_phase π B t B_aux.Q B_s (t / 2 + t * B_e) B_ksk s _ _ _
      q_err hs' hph' hmod
      (abs_galoisAutomorph_le hg (hcop_g htriv.1 htriv.2) (BGV.abs_encrypt_phase_le m he')) hq
      (by
        have hb := hbudget htriv.1 htriv.2
        rwa [add_assoc, ← mul_add])
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact hdec

/-- Independent sub-Gaussian tail specialization for `rnsBlockFastModUpAutBgvDecodeErrorGame` with
distinct finite coordinate carriers and unguarded variance proxies
`σ_s ^ 2, σ_e ^ 2, σ_autk ^ 2`. -/
theorem succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le_of_subgaussian
    {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (B_aux : RNSBasis k_aux) (t g : ℕ) [NeZero t]
    {Ω_s Ω_e Ω_autk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_autk] [MeasurableSpace Ω_autk] [MeasurableSingletonClass Ω_autk]
    (B_s B_e B_ksk : ℕ)
    (hcop_BP : d ≠ 0 → t ≠ 1 → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → t ≠ 1 → Nat.Coprime t B_aux.Q)
    (hcop_tQ : d ≠ 0 → t ≠ 1 → Nat.Coprime t B.Q) (hg : Odd g)
    (hcop_g : d ≠ 0 → t ≠ 1 → Nat.Coprime g d)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (val_autk : Ω_autk → ℤ) (μ_autk : Fin dnum × Fin d → PMF Ω_autk) (σ_autk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 → B_aux.Q ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_e : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (hsub_autk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_autk x : ℝ)) (σ_autk ^ 2) (μ_autk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk (d * B_s))) <
        B.Q) :
    (rnsBlockFastModUpAutBgvDecodeErrorGame π B B_aux t g hg
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      ((Probability.PMF.pi μ_autk).map fun ω j =>
        Negacyclic.ofCoeffs fun i => val_autk (ω (j, i)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if B_aux.Q = 1 then 0 else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((dnum * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_autk : ℝ) ^ 2)))) :=
  succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le π B B_aux t g B_s B_e B_ksk hcop_BP
    hcop_tP hcop_tQ hg hcop_g _ _ _ m hbudget _ _ _
    (fun hd ht hP => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd ht hP))
    (fun hd ht => toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hd ht))
    (fun hd ht => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_autk val_autk σ_autk B_ksk (hsub_autk hd ht))

/-- Exact `= 1` modular wrap-around sharpness for `rnsBlockFastModUpAutBgvDecodeErrorGame`:
shifting `eLaw` by `((B.Q / t : ℕ) : ℤ) • 1` under `Nat.Coprime t B.Q` and `¬ t ∣ B.Q` forces
decryption to disagree with `galoisAutomorph g hg m` on every supported draw (`NeZero t` is
derived internally from `hbudget`). -/
theorem succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_shift_eq_one
    {k k_aux dnum d : ℕ} [NeZero d] (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (B_aux : RNSBasis k_aux) (t g B_s B_e B_ksk : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q) (hg : Odd g)
    (hcop_g : Nat.Coprime g d) (hdvd : ¬ t ∣ B.Q) (sLaw eLaw : PMF (Negacyclic ℤ d))
    (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk
      (d * B_s)) + B.Q % t) < B.Q)
    (hs_supp : B_aux.Q ≠ 1 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hautk_supp : ∀ e ∈ autkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsBlockFastModUpAutBgvDecodeErrorGame π B B_aux t g hg sLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) autkErrLaw
      m).succProbability = 1 := by
  have : NeZero t := neZero_of_fastModUp_bgv_shift_budget π B hbudget
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (rnsBlockFastModUpAutBgvDecodeErrorGame π B B_aux t g hg sLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) autkErrLaw
      m).toOuterMeasure {false} ≤
      (((if B_aux.Q = 1 then 0 else (0 : ℝ≥0)) + 0 + 0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [rnsBlockFastModUpAutBgvDecodeErrorGame, PMF.bind_map]
    refine toOuterMeasure_fastModUpBgvInner_le B B_aux B_s B_e B_ksk sLaw eLaw autkErrLaw 0 0 0
      {false} (fun hP => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp hP))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp he_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hautk_supp) _
      fun s a_in e a_autk e_autk hs' he' hautk' => ?_
    obtain ⟨hph_in, hm', hv_in⟩ := BGV.phase_encrypt_add_shift (castPoly (q := B.Q) s) a_in e 1
      he' Negacyclic.abs_one_coeffs_le m
    rw [map_one] at hm'
    obtain ⟨q_err, hph, hq⟩ := phase_rnsBlockHybridModUpFastAutomorphKeySwitch_noise_le π B B_aux
      t g hcop_BP hcop_tP hcop_tQ hg
      (rnsBlockHybridKSKEncrypt π B t B_aux.Q (galoisAutomorph g hg s) s a_autk e_autk)
      (BGV.encrypt t (castPoly s) a_in (e + ((B.Q / t : ℕ) : ℤ) • 1) m) s e_autk
      (isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B t B_aux.Q hcop_tQ _ s a_autk e_autk) hautk'
    have hph' := phase_reassemble_of_limbs B t _ s
      (galoisAutomorph g hg
        ((BGV.encrypt t (castPoly s) a_in (e + ((B.Q / t : ℕ) : ℤ) • 1) m).phase (castPoly s)))
      q_err fun i => (hph i).trans (by
        rw [rnsPolyEquiv_apply, ← mapPoly_galoisAutomorph, ← rnsPolyEquiv_apply])
    rw [hph_in, castPoly, ← mapPoly_galoisAutomorph, ← castPoly] at hph'
    have hmod : castPoly (q := t) (galoisAutomorph g hg
        (centerLiftPoly m + (t : ℤ) • e - ((B.Q % t : ℕ) : ℤ) • 1)) =
        galoisAutomorph g hg m - (B.Q : ZMod t) • 1 :=
      calc castPoly (q := t) (galoisAutomorph g hg
              (centerLiftPoly m + (t : ℤ) • e - ((B.Q % t : ℕ) : ℤ) • 1))
          = galoisAutomorph g hg (castPoly (q := t)
              (centerLiftPoly m + (t : ℤ) • e - ((B.Q % t : ℕ) : ℤ) • 1)) :=
              mapPoly_galoisAutomorph _ _ _ _
        _ = galoisAutomorph g hg (m - (B.Q : ZMod t) • 1) := congrArg (galoisAutomorph g hg) hm'
        _ = galoisAutomorph g hg m - (B.Q : ZMod t) • 1 := by
              rw [map_sub, galoisAutomorph_smul, map_one]
    have hdec := bgv_decrypt_fastModUp_of_phase π B t B_aux.Q B_s (t / 2 + t * B_e + B.Q % t)
      B_ksk s _ _ _ q_err hs' hph' hmod (abs_galoisAutomorph_le hg hcop_g hv_in) hq (by linarith)
    have hne := BGV.sub_natSmul_ne_self_of_not_dvd (galoisAutomorph g hg m) 1 ⟨0, NeZero.pos d⟩
      (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) hdvd
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    rwa [hdec]
  exact hzero.trans (by simp)

/-! ### 5. Multi-Prime Block (`k = 3, dnum = 2, k_aux = 2`) and Boundary Witnesses -/

private def witFmB : RNSBasis 3 where
  q := ![13, 17, 23]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witFmAux : RNSBasis 2 where
  q := ![11, 19]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witFmPart : RNSBlockPartition 3 2 where
  assign := ![0, 0, 1]
  hsurj j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

private def witFmCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witFmPolyLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => witFmCoin (ω i)

private noncomputable def witFmKskLaw : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω j => Negacyclic.ofCoeffs fun i => witFmCoin (ω (j, i))

private theorem witFm_Q : witFmB.Q = 5083 := by decide

private theorem witFm_P : witFmAux.Q = 209 := by decide

private theorem witFm_fast_bd :
    rnsBlockFastModUpKSNoiseBound witFmPart witFmB 2 witFmAux.Q 3 6 = 13 := by
  have hsum : (∑ j : Fin 2, (witFmPart.blockMod witFmB j / 2 +
      (witFmPart.blockList j).length / 2 * witFmPart.blockMod witFmB j)) = 342 := by decide
  simp only [rnsBlockFastModUpKSNoiseBound, hsum, witFm_P]

private theorem witFm_exact_bd :
    rnsHybridKSNoiseBound (witFmPart.toBlockBasis witFmB) 2 witFmAux.Q 3 6 = 6 := by
  have hsum : (∑ j : Fin 2, witFmPart.blockMod witFmB j / 2) = 121 := by decide
  simp only [rnsHybridKSNoiseBound, RNSBlockPartition.toBlockBasis, hsum, witFm_P]

private theorem witFm_supp_poly {p : Negacyclic ℤ 2} (hp : p ∈ witFmPolyLaw.support) (i : Fin 2) :
    |p.coeffs i| ≤ (3 : ℤ) := by
  rw [witFmPolyLaw, PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witFmCoin]

private theorem witFm_supp_ksk {e : Fin 2 → Negacyclic ℤ 2} (he : e ∈ witFmKskLaw.support)
    (j i : Fin 2) : |(e j).coeffs i| ≤ (3 : ℤ) := by
  rw [witFmKskLaw, PMF.support_map] at he
  obtain ⟨ω, -, rfl⟩ := he
  cases h : ω (j, i) <;> simp [h, witFmCoin]

private theorem witFm_bgv_bd :
    2 * (3 / 2 + 3 * (3 + rnsBlockFastModUpKSNoiseBound witFmPart witFmB 2 witFmAux.Q 3 6)) <
      witFmB.Q := by
  rw [witFm_Q, witFm_fast_bd]
  decide

private theorem witFm_bgv_sh_bd :
    2 * (3 / 2 + 3 * (3 + rnsBlockFastModUpKSNoiseBound witFmPart witFmB 2 witFmAux.Q 3 6) +
      witFmB.Q % 3) < witFmB.Q := by
  rw [witFm_Q, witFm_fast_bd]
  decide

private theorem witFm_ndvd : ¬ 3 ∣ witFmB.Q := by
  rw [witFm_Q]
  decide

private theorem witFm_cop3 : Nat.Coprime 3 witFmB.Q := by
  rw [witFm_Q]
  decide

private theorem witFm_sum_exp_lt_one (a b c d : ℕ) (hsum : a + b + c + d ≤ 10) :
    Real.toNNReal ((a : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal ((b : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal ((c : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have h8 : Real.exp (-(8 : ℝ)) ≤ (1 / 256 : ℝ) :=
    (Real.exp_le_half_pow 8 (by norm_num)).trans (by norm_num)
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have htot : (a : ℝ) + b + c + d ≤ 10 := by exact_mod_cast hsum
  have hfac : (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) ≤ 2 / 256 := by
    rw [show -((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -(8 : ℝ) by norm_num]
    linarith
  nlinarith [Real.exp_pos (-(8 : ℝ))]

-- W1a: BGV fast-`ModUp` key-switching (`k = 3, dnum = 2, k_aux = 2, ℓ_0 = 2`); exhibits the
-- strictly larger worst-case overflow bound (`6 < 13`, not an actual overflow event), `< 1`
-- sub-Gaussian tail, and `= 1` wrap-around shift sharpness.
private example :
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    rnsHybridKSNoiseBound (witFmPart.toBlockBasis witFmB) 2 witFmAux.Q 3 6 = 6 ∧
      rnsBlockFastModUpKSNoiseBound witFmPart witFmB 2 witFmAux.Q 3 6 = 13 ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame witFmPart witFmB witFmAux 3
        witFmPolyLaw witFmPolyLaw witFmPolyLaw witFmKskLaw m).succProbability < 1 ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame witFmPart witFmB witFmAux 3 witFmPolyLaw witFmPolyLaw
        (witFmPolyLaw.map fun e => e + ((witFmB.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
        witFmKskLaw m).succProbability = 1 := by
  intro m
  have hle := succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le_of_subgaussian
    witFmPart witFmB witFmAux 3 3 3 3 (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => witFm_cop3)
    witFmPolyLaw witFmCoin _ 1 witFmCoin _ 1 witFmCoin _ 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m
    (fun _ _ => witFm_bgv_bd)
  exact ⟨witFm_exact_bd, witFm_fast_bd,
    hle.trans_lt (by
      simpa [witFmPolyLaw, witFmKskLaw, witFm_P] using
        witFm_sum_exp_lt_one 2 2 (2 * 2) 0 (by decide)),
    succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_shift_eq_one witFmPart witFmB witFmAux
      3 3 3 3 (by decide) (by decide) witFm_cop3 witFm_ndvd witFmPolyLaw witFmPolyLaw
      witFmPolyLaw witFmKskLaw m witFm_bgv_sh_bd
      (fun _ _ hp => witFm_supp_poly hp) (fun _ hp => witFm_supp_poly hp)
      (fun _ he => witFm_supp_ksk he)⟩

-- W1b: BFV fast-`ModUp` relinearization (`k = 3, dnum = 2, k_aux = 2, ℓ_0 = 2`, `< 1`
-- sub-Gaussian tail, and `= 1` MSB-shift sharpness).
private example :
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    (rnsBlockFastModUpRelinBfvDecodeErrorGame witFmPart witFmB witFmAux 3
        witFmPolyLaw witFmPolyLaw witFmPolyLaw witFmKskLaw m₁ m₂).succProbability < 1 ∧
      (rnsBlockFastModUpRelinBfvDecodeErrorGame witFmPart witFmB witFmAux 3 witFmPolyLaw
        (witFmPolyLaw.map fun v => v + (BFV.delta witFmB.Q 3 : ℤ) • BFV.plainLift (t := 3) 1)
        witFmPolyLaw witFmKskLaw m₁ m₂).succProbability = 1 := by
  intro m₁ m₂
  have hle := succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le_of_subgaussian
    witFmPart witFmB witFmAux 3 3 3 3 3 (fun _ _ => by decide)
    witFmCoin _ 1 witFmCoin _ 1 witFmCoin _ 1 witFmCoin _ 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁ m₂
    (fun _ _ => by
      rw [witFm_Q, witFm_fast_bd]
      norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound])
  exact ⟨hle.trans_lt (by
      simpa [witFmPolyLaw, witFmKskLaw] using witFm_sum_exp_lt_one 2 2 2 (2 * 2) (by decide)),
    succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_shift_eq_one witFmPart witFmB witFmAux
      3 (by decide) 3 3 3 3 witFmPolyLaw witFmPolyLaw witFmPolyLaw witFmKskLaw m₁ m₂ (by decide)
      (by
        rw [witFm_Q, witFm_fast_bd]
        norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound])
      (fun _ hp => witFm_supp_poly hp) (fun _ hp => witFm_supp_poly hp)
      (fun _ hp => witFm_supp_poly hp) (fun _ he => witFm_supp_ksk he)⟩

-- W1c: BGV fast-`ModUp` Galois rotation (`g = 3`, `τ_3(m) ≠ m`, `k = 3, dnum = 2, k_aux = 2`,
-- `< 1` sub-Gaussian tail, and `= 1` wrap-around shift sharpness).
private example :
    let hg : Odd 3 := by decide
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    galoisAutomorph 3 hg m ≠ m ∧
      (rnsBlockFastModUpAutBgvDecodeErrorGame witFmPart witFmB witFmAux 3 3 hg
        witFmPolyLaw witFmPolyLaw witFmKskLaw m).succProbability < 1 ∧
      (rnsBlockFastModUpAutBgvDecodeErrorGame witFmPart witFmB witFmAux 3 3 hg witFmPolyLaw
        (witFmPolyLaw.map fun e => e + ((witFmB.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
        witFmKskLaw m).succProbability = 1 := by
  intro hg m
  have hrot : galoisAutomorph 3 hg m ≠ m := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod 3) 2 => p.coeffs 1) h
    have hv : (galoisAutomorph 3 hg m).coeffs 1 = 1 := by decide
    have hm1 : m.coeffs 1 = 2 := by decide
    rw [hv, hm1] at h1
    exact absurd h1 (by decide)
  have hle := succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le_of_subgaussian
    witFmPart witFmB witFmAux 3 3 3 3 3 (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => witFm_cop3) hg
    (fun _ _ => by decide) witFmCoin _ 1 witFmCoin _ 1 witFmCoin _ 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m
    (fun _ _ => witFm_bgv_bd)
  exact ⟨hrot,
    hle.trans_lt (by
      simpa [witFmPolyLaw, witFmKskLaw, witFm_P] using
        witFm_sum_exp_lt_one 2 2 (2 * 2) 0 (by decide)),
    succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_shift_eq_one witFmPart witFmB witFmAux
      3 3 3 3 3 (by decide) (by decide) witFm_cop3 hg (by decide) witFm_ndvd
      witFmPolyLaw witFmPolyLaw witFmKskLaw m witFm_bgv_sh_bd
      (fun _ _ hp => witFm_supp_poly hp) (fun _ hp => witFm_supp_poly hp)
      (fun _ he => witFm_supp_ksk he)⟩

-- W2: Boundary witness covering `d = 0, k = dnum = 0, k_aux = 0`, `t = 1` across all three games,
-- `B_aux.Q = 1` (`k_aux = 0`, dropping `hs` with unbounded `sInLaw`/`sOutLaw`), and `σ = 0`.
private example (sInLaw sOutLaw : PMF (Negacyclic ℤ 2)) :
    let B₀ : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let e₀ : PMF (Negacyclic ℤ 0) := PMF.pure 0
    let k₀ : PMF (Fin 0 → Negacyclic ℤ 0) := PMF.pure Fin.elim0
    let m₀ : Negacyclic (ZMod 3) 0 := 0
    let m₁ : Negacyclic (ZMod 1) 2 := 0
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    B₀.Q = 1 ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame (RNSBlockPartition.fine 0) B₀ B₀ 3
        e₀ e₀ e₀ k₀ m₀).succProbability = 0 ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame witFmPart witFmB B₀ 1
        sInLaw sOutLaw witFmPolyLaw witFmKskLaw m₁).succProbability = 0 ∧
      (rnsBlockFastModUpRelinBfvDecodeErrorGame witFmPart witFmB B₀ 1
        sInLaw sOutLaw witFmPolyLaw witFmKskLaw m₁ m₁).succProbability = 0 ∧
      (rnsBlockFastModUpAutBgvDecodeErrorGame witFmPart witFmB B₀ 1 3 (by decide)
        sInLaw witFmPolyLaw witFmKskLaw m₁).succProbability = 0 ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame witFmPart witFmB B₀ 3
        sInLaw sOutLaw (PMF.pure 0) (PMF.pure fun _ => 0) m).succProbability = 0 ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame witFmPart witFmB witFmAux 3 witFmPolyLaw
        ((Probability.PMF.pi fun _ : Fin 2 => PMF.pure ()).map fun _ => 0)
        ((Probability.PMF.pi fun _ : Fin 2 => PMF.pure ()).map fun _ => 0)
        ((Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.pure ()).map fun _ _ => 0)
        m).succProbability ≤
        Real.toNNReal ((2 : ℝ) *
          (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) +
        Real.toNNReal ((2 : ℝ) *
          (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) +
        Real.toNNReal (((2 * 2 : ℕ) : ℝ) *
          (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) := by
  intro B₀ e₀ k₀ m₀ m₁ m
  have hQ0 : B₀.Q = 1 := by simp [RNSBasis.Q]
  have hP1_bd : 2 * (3 / 2 + 3 * (1 + rnsBlockFastModUpKSNoiseBound
      witFmPart witFmB 2 B₀.Q 1 (2 * 0))) < witFmB.Q := by
    have hsum : (∑ j : Fin 2, (witFmPart.blockMod witFmB j / 2 +
        (witFmPart.blockList j).length / 2 * witFmPart.blockMod witFmB j)) = 342 := by decide
    rw [witFm_Q]
    simp only [rnsBlockFastModUpKSNoiseBound, hsum, hQ0]
    decide
  have hsg0 := succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le_of_subgaussian
    witFmPart witFmB witFmAux 3 3 3 3 (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => witFm_cop3) witFmPolyLaw
    (fun _ : Unit => (0 : ℤ)) (fun _ => PMF.pure ()) 0
    (fun _ : Unit => (0 : ℤ)) (fun _ => PMF.pure ()) 0
    (fun _ : Unit => (0 : ℤ)) (fun _ => PMF.pure ()) 0
    (fun _ _ _ _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using HasSubgaussianMGF.fun_zero)
    (fun _ _ _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using HasSubgaussianMGF.fun_zero)
    (fun _ _ _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using HasSubgaussianMGF.fun_zero) m
    (fun _ _ => witFm_bgv_bd)
  have h0 := succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le
    (RNSBlockPartition.fine 0) B₀ B₀ 3 0 0 0 (fun hd => absurd rfl hd) (fun hd => absurd rfl hd)
    (fun hd => absurd rfl hd)
    e₀ e₀ e₀ k₀ m₀ (fun hd => absurd rfl hd) 0 0 0 (fun hd => absurd rfl hd)
    (fun hd => absurd rfl hd) (fun hd => absurd rfl hd)
  have hks1 := succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le
    witFmPart witFmB B₀ 1 0 0 0 (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)
    (fun _ ht => absurd rfl ht)
    sInLaw sOutLaw witFmPolyLaw witFmKskLaw m₁ (fun _ ht => absurd rfl ht) 0 0 0
    (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)
  have hrl1 := succProbability_rnsBlockFastModUpRelinBfvDecodeErrorGame_le
    witFmPart witFmB B₀ 1 0 0 0 0 (fun _ ht => absurd rfl ht)
    sInLaw sOutLaw witFmPolyLaw witFmKskLaw m₁ m₁ (fun _ ht => absurd rfl ht) 0 0 0 0
    (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)
    (fun _ ht => absurd rfl ht)
  have haut1 := succProbability_rnsBlockFastModUpAutBgvDecodeErrorGame_le
    witFmPart witFmB B₀ 1 3 0 0 0 (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)
    (fun _ ht => absurd rfl ht)
    (by decide) (fun _ ht => absurd rfl ht) sInLaw witFmPolyLaw witFmKskLaw m₁
    (fun _ ht => absurd rfl ht) 0 0 0 (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)
    (fun _ ht => absurd rfl ht)
  have hP1 := succProbability_rnsBlockFastModUpKsBgvDecodeErrorGame_le
    witFmPart witFmB B₀ 3 0 1 1 (fun _ _ => by simp [hQ0]) (fun _ _ => by simp [hQ0])
    (fun _ _ => witFm_cop3)
    sInLaw sOutLaw (PMF.pure 0) (PMF.pure fun _ => 0) m (fun _ _ => hP1_bd) 0 0 0
    (fun _ _ hP => absurd hQ0 hP) (fun _ _ => by simp [PMF.toOuterMeasure_pure_apply])
    (fun _ _ => by simp [PMF.toOuterMeasure_pure_apply])
  have h0eq : (Negacyclic.ofCoeffs fun _ : Fin 2 => (0 : ℤ)) = 0 := Negacyclic.ext rfl
  exact ⟨hQ0, le_antisymm (by simpa using h0) zero_le, le_antisymm (by simpa using hks1) zero_le,
    le_antisymm (by simpa using hrl1) zero_le, le_antisymm (by simpa using haut1) zero_le,
    le_antisymm (by simpa using hP1) zero_le, by simpa [witFm_P, h0eq] using hsg0⟩

private def witFmBadB : RNSBasis 3 where
  q := ![5, 17, 23]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witFmShareB : RNSBasis 2 where
  q := ![5, 13]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem bgv_decrypt_reassemble_zero {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (s : Negacyclic ℤ d) :
    BGV.decrypt t (castPoly (q := B.Q) s)
      ⟨(rnsPolyEquiv B d).symm fun _ => 0, (rnsPolyEquiv B d).symm fun _ => 0⟩ = 0 := by
  have h0 : (rnsPolyEquiv B d).symm (fun _ => 0) = 0 := map_zero (rnsPolyEquiv B d).symm
  ext i
  simp [BGV.decrypt, Ciphertext.phase, h0, centerLiftPoly]

private theorem succProbability_fastModUpBgv_not_coprime {k k_aux dnum d : ℕ} [NeZero d]
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t g : ℕ)
    (hnc : ¬ Nat.Coprime t B.Q) (hg : Odd g) (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) :
    ((1 < t →
      (rnsBlockFastModUpKsBgvDecodeErrorGame π B B_aux t sInLaw sOutLaw eLaw kskErrLaw
        1).succProbability = 1 ∧
      (rnsBlockFastModUpAutBgvDecodeErrorGame π B B_aux t g hg sOutLaw eLaw kskErrLaw
        1).succProbability = 1) ∧
    (rnsBlockFastModUpKsBgvDecodeErrorGame π B B_aux t sInLaw sOutLaw eLaw kskErrLaw
      0).succProbability = 0 ∧
    (rnsBlockFastModUpAutBgvDecodeErrorGame π B B_aux t g hg sOutLaw eLaw kskErrLaw
      0).succProbability = 0) := by
  have hneq1 (ht : 1 < t) : (0 : Negacyclic (ZMod t) d) ≠ 1 := fun h => by
    have : Fact (1 < t) := ⟨ht⟩
    have h0 := congrArg (fun p => p.coeffs 0) h
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, Negacyclic.coeffs_one, Fin.val_zero,
      ↓reduceIte] at h0
    exact zero_ne_one h0
  refine ⟨fun ht => ⟨Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_,
      Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_⟩,
    le_antisymm (Game.succProbability_le_of_toOuterMeasure_true_le ?_) zero_le,
    le_antisymm (Game.succProbability_le_of_toOuterMeasure_true_le ?_) zero_le⟩
  · simp only [rnsBlockFastModUpKsBgvDecodeErrorGame, rnsBlockHybridModUpFastKeySwitch,
      rnsBlockHybridModUpKeySwitchWith, ite_eq_right hnc]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun s₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [bgv_decrypt_reassemble_zero, hneq1 ht]
  · simp only [rnsBlockFastModUpAutBgvDecodeErrorGame, rnsBlockHybridModUpFastAutomorphKeySwitch,
      rnsBlockHybridModUpFastKeySwitch, rnsBlockHybridModUpKeySwitchWith, ite_eq_right hnc, map_one]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [bgv_decrypt_reassemble_zero, hneq1 ht]
  · simp only [rnsBlockFastModUpKsBgvDecodeErrorGame, rnsBlockHybridModUpFastKeySwitch,
      rnsBlockHybridModUpKeySwitchWith, ite_eq_right hnc, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun s₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [bgv_decrypt_reassemble_zero]
  · simp only [rnsBlockFastModUpAutBgvDecodeErrorGame, rnsBlockHybridModUpFastAutomorphKeySwitch,
      rnsBlockHybridModUpFastKeySwitch, rnsBlockHybridModUpKeySwitchWith, ite_eq_right hnc,
      map_zero, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [bgv_decrypt_reassemble_zero]

-- W3: Non-droppability of `hcop_tQ : Nat.Coprime t B.Q` on all six BGV fast-`ModUp` theorems:
-- (a) at `B = ![5, 17, 23]` (`Q = 1955`), `B_aux = ![11, 19]` (`P = 209`), `π = witFmPart`,
--     `t = 5 ∣ B.Q`, `d = 2`, `m = 1`, coprimality to `B_aux.Q` and the fast-`ModUp` noise budget
--     `104 < 1955` hold with `±1` Rademacher laws, yet `succProbability = 1` for both `KsBgv` and
--     `AutBgv`;
-- (b) at `B = ![5, 13]` (`Q = 65`), `B_aux = ![11, 19]` (`P = 209`), `π = fine 2`, `t = 15`,
--     `d = 2`, `m = 0`, `Nat.Coprime 65 209`, `Nat.Coprime 15 209`, `¬ 15 ∣ 65`, and the shifted
--     budget `24 < 65` all hold, yet `gcd(15, 65) = 5 ≠ 1` gives `succProbability = 0 ≠ 1` for
--     both `_shift_eq_one` theorems.
private example :
    let B5 := witFmBadB
    let B65 := witFmShareB
    let π := RNSBlockPartition.fine 2
    let hg : Odd 3 := by decide
    Nat.Coprime B5.Q witFmAux.Q ∧ Nat.Coprime 5 witFmAux.Q ∧ 5 ∣ B5.Q ∧ ¬ Nat.Coprime 5 B5.Q ∧
      ¬ (∀ i : Fin 3, Nat.Coprime 5 (B5.q i)) ∧
      2 * (5 / 2 + 5 * (3 + rnsBlockFastModUpKSNoiseBound witFmPart B5 2 witFmAux.Q 3 (2 * 3))) <
        B5.Q ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame witFmPart B5 witFmAux 5
        witFmPolyLaw witFmPolyLaw witFmPolyLaw witFmKskLaw 1).succProbability = 1 ∧
      (rnsBlockFastModUpAutBgvDecodeErrorGame witFmPart B5 witFmAux 5 3 hg
        witFmPolyLaw witFmPolyLaw witFmKskLaw 1).succProbability = 1 ∧
      Nat.Coprime B65.Q witFmAux.Q ∧ Nat.Coprime 15 witFmAux.Q ∧ ¬ 15 ∣ B65.Q ∧
      ¬ Nat.Coprime 15 B65.Q ∧
      2 * (15 / 2 + 15 * (0 + rnsBlockFastModUpKSNoiseBound π B65 2 witFmAux.Q 0 (2 * 0)) +
        B65.Q % 15) < B65.Q ∧
      (rnsBlockFastModUpKsBgvDecodeErrorGame π B65 witFmAux 15 (PMF.pure 0) (PMF.pure 0)
        ((PMF.pure 0).map fun e => e + ((B65.Q / 15 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
        (PMF.pure fun _ => 0) 0).succProbability = 0 ∧
      (rnsBlockFastModUpAutBgvDecodeErrorGame π B65 witFmAux 15 3 hg (PMF.pure 0)
        ((PMF.pure 0).map fun e => e + ((B65.Q / 15 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
        (PMF.pure fun _ => 0) 0).succProbability = 0 := by
  intro B5 B65 π hg
  have hQ5 : B5.Q = 1955 := by decide
  have hQ65 : B65.Q = 65 := by decide
  have hnc5 : ¬ Nat.Coprime 5 B5.Q := hQ5.symm ▸ (by decide : ¬ Nat.Coprime 5 1955)
  have hnc65 : ¬ Nat.Coprime 15 B65.Q := hQ65.symm ▸ (by decide : ¬ Nat.Coprime 15 65)
  have hbd5 : 2 * (5 / 2 + 5 * (3 + rnsBlockFastModUpKSNoiseBound witFmPart B5 2 witFmAux.Q 3
      (2 * 3))) < B5.Q := by
    have hsum : (∑ j : Fin 2, (witFmPart.blockMod B5 j / 2 +
        (witFmPart.blockList j).length / 2 * witFmPart.blockMod B5 j)) = 138 := by decide
    rw [hQ5]
    simp only [rnsBlockFastModUpKSNoiseBound, hsum, witFm_P]
    decide
  have hbd65 : 2 * (15 / 2 + 15 * (0 + rnsBlockFastModUpKSNoiseBound π B65 2 witFmAux.Q 0 (2 * 0)) +
      B65.Q % 15) < B65.Q := by
    rw [rnsBlockFastModUpKSNoiseBound_fine, hQ65, witFm_P]
    simp only [rnsHybridKSNoiseBound]
    decide
  have h1 := (succProbability_fastModUpBgv_not_coprime witFmPart B5 witFmAux 5 3 hnc5 hg
    witFmPolyLaw witFmPolyLaw witFmPolyLaw witFmKskLaw).1 (by decide)
  have h0 := (succProbability_fastModUpBgv_not_coprime π B65 witFmAux 15 3 hnc65 hg
    (PMF.pure 0) (PMF.pure 0)
    ((PMF.pure 0).map fun e => e + ((B65.Q / 15 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2))
    (PMF.pure fun _ => 0)).2
  exact ⟨by rw [hQ5, witFm_P]; decide, by rw [witFm_P]; decide, hQ5.symm ▸ (by decide : 5 ∣ 1955),
    hnc5, fun h => hnc5 (Nat.coprime_prod_right_iff.mpr fun i _ => h i), hbd5, h1.1, h1.2,
    by rw [hQ65, witFm_P]; decide, by rw [witFm_P]; decide, hQ65.symm ▸ (by decide : ¬ 15 ∣ 65),
    hnc65, hbd65, h0.1, h0.2⟩

end Cslib.Crypto.RLWE
