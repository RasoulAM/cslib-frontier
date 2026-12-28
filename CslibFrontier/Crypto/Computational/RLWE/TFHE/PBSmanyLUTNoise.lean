/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.PBSmanyLUT
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian

/-!
# Probabilistic Decoding-Error Games for TFHE `PBSmanyLUT`

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.PBSmanyLUT`, defining probabilistic
decoding-error games, `κ`-independent shared-key union bounds, independent sub-Gaussian key-tail
specializations, and exact `= 1` half-modulus shift failure theorems for both multi-output
`pbsManyLUT` and its weighted integer linear combination `lweLinComb w (pbsManyLUT ...).get`
(background: [ChillottiGamaGeorgievaIzabachene2016], [ChillottiLigierOrfilaTap2021],
[GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Multi-output `PBSmanyLUT` game (`pbsManyLUTDecodeErrorGame`)**: samples binary LWE secret
   `s_in ← sInLaw`, RLWE secret `S ← sRLWELaw`, uniform mask `a_in`, input error `e_in ← inErrLaw`,
   and evaluation key `(bk, ksk) ← tfheEvalKeyLaw`; runs `pbsManyLUT` and tests whether any output
   `r : Fin κ` fails `ZMod.modulusSwitch p` against `outMsgs r`.
   - `succProbability_pbsManyLUTDecodeErrorGame_le`: single `κ`-independent four-tail union bound
     `δ_s + δ_in + δ_bk + δ_ksk` (zero when `κ = 0 ∨ p = 1`; `hq_g` guarded on `n ≠ 0 →`).
   - `succProbability_pbsManyLUTDecodeErrorGame_le_of_subgaussian`: independent sub-Gaussian
     key-tail specialization (`κ`-independent tail, unguarded `σ_bk, σ_ks : ℝ≥0`).
   - `succProbability_pbsManyLUTDecodeErrorGame_shift_eq_one`: exact `= 1` failure when shifting
     any `B_in`-supported input error law by `⌊q / 2⌋` and a single slot `r₀ : Fin κ` satisfies
     `outMsgs r₀ ≠ -outMsgs r₀`, `p ∣ q`, negacyclicity, flatness, and the noise budget (with no
     hypotheses on slots `r ≠ r₀`).
2. **Weighted linear-combination game (`pbsManyLUTLinCombDecodeErrorGame`)**: evaluates
   `lweLinComb w (pbsManyLUT ...).get` and tests `ZMod.modulusSwitch p` against `outMsg`.
   - `succProbability_pbsManyLUTLinCombDecodeErrorGame_le`: `κ`-independent four-tail union bound
     zero when `p = 1 ∨ ∀ r, w r = 0`, requiring negacyclicity and flatness only on nonzero-weight
     slots `w r ≠ 0`.
   - `succProbability_pbsManyLUTLinCombDecodeErrorGame_le_of_subgaussian`: independent sub-Gaussian
     key-tail specialization.
   - `succProbability_pbsManyLUTLinCombDecodeErrorGame_shift_eq_one`: exact `= 1` failure under
     `⌊q / 2⌋` input shift when `p ∣ q` and `outMsg ≠ -outMsg`.

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `pbsManyLUT` through
  `toOuterMeasure_tfheEvalKey_secret_bind_le` (from
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/Noise.lean`) and `exists_abs_scaled_div_sub_le`
  at reduced domain modulus `2 * (d / κ)`. Key-error tails are controlled entrywise in `ℓ_∞`, so
  the shared evaluation key `(bk, ksk)` is paid once regardless of `κ`.
* **Sharpness and single-slot / active-slot factoring:** `pbsManyLUT_phase` and
  `pbsManyLUT_linComb_correct` (from `CslibFrontier/Crypto/Computational/RLWE/TFHE/PBSmanyLUT.lean`)
  state negacyclicity per slot (and flatness only on `w r ≠ 0`), so
  `succProbability_pbsManyLUTDecodeErrorGame_shift_eq_one` constrains only `r₀` and all
  `pbsManyLUTLinCombDecodeErrorGame` theorems constrain only slots with `w r ≠ 0`. No `Odd q`
  requirement is imposed anywhere; even and power-of-two moduli such as `q = 2 ^ 16` are supported
  directly.
* **Boundary behavior:** games never short-circuit to `PMF.pure false` (including at `n = 0`).
  Both game definitions require `[NeZero q]` and `[NeZero p]` (preventing `p = 0` from collapsing
  `ZMod.modulusSwitch 0` to `0` and `hbudget` to `0 < q`); all four upper-bound theorems add
  `[NeZero d]`, and the two `_shift_eq_one` theorems add `[NeZero d]` and derive `NeZero p` from
  `hpq : p ∣ q`. Upper bounds collapse to `0` when `κ = 0 ∨ p = 1` (and when `w = 0` for the
  linear-combination game);
  `hq_g`, `hq_ks`, `hksk`, `hksk_supp`, and `hsub_ks` are all guarded on `n ≠ 0 →` because at
  `n = 0` `blindRotate` performs zero steps, `lweKeySwitch` reads zero digits of `ksk`, and the
  `δ_ksk` / `d * ℓ_ks` tail term drops to `0`. In `hbudget`, `q = 1` is already impossible when
  `κ ≠ 0 ∧ p ≠ 1`.
* **Variance-proxy convention:** sub-Gaussian theorems impose no positivity premise on
  `σ_bk, σ_ks : ℝ≥0`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, giving the trivial
  per-coordinate bound `2 * exp 0 = 2`.
* **Differences from `CslibFrontier/Crypto/Computational/RLWE/TFHE/MultiValueNoise.lean`:**
  `mvPBS` requires `Odd q` and scales noise by `polyL1Norm (mvFactorPoly (gs r))`, whereas
  `pbsManyLUT` supports arbitrary `q` (including powers of two) with zero extra noise from `κ`
  beyond `TFHE.pbsNoiseBound`, at the cost of reduced domain `2 * (d / κ)`.
* All `Game` definitions are `noncomputable`. Computational hardness assumptions, circular
  security, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.pbsManyLUTDecodeErrorGame`: joint decoding-error game for all `κ`
  outputs of `pbsManyLUT`.
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUTLinCombDecodeErrorGame`: decoding-error game for
  `lweLinComb w (pbsManyLUT ...).get`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsManyLUTDecodeErrorGame_le`: `κ`-independent
  four-tail union bound on `pbsManyLUTDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsManyLUTDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsManyLUTDecodeErrorGame_shift_eq_one`: single-slot
  exact `= 1` failure under `⌊q / 2⌋` input error shift.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsManyLUTLinCombDecodeErrorGame_le`: `κ`-independent
  four-tail union bound on `pbsManyLUTLinCombDecodeErrorGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsManyLUTLinCombDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsManyLUTLinCombDecodeErrorGame_shift_eq_one`: exact
  `= 1` failure under `⌊q / 2⌋` input error shift.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap, *Improved Programmable Bootstrapping with
  Larger Precision and Efficient Arithmetic Circuits for TFHE*][ChillottiLigierOrfilaTap2021],
  ASIACRYPT 2021, Part III, LNCS 13092, pp. 670–699, Springer, 2021.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability
open scoped NNReal ENNReal _root_.Matrix

/-! ### 1. Half-Modulus Shift Helper -/

private theorem toOuterMeasure_tfheEvalKey_bind_guard_le {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    {α_mask α_in : Type} [Fintype α_mask] [Nonempty α_mask]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF α_in)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badS : Set (Fin n → Bool)) (badIn : Set α_in) (δ_s δ_in δ_bk δ_ksk : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → Bool) → Negacyclic (ZMod q) d → α_mask → α_in →
      TFHEEvalKey d n q ℓ ℓ_ks → PMF Bool)
    (hs : sInLaw.toOuterMeasure badS ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : n ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in ek, s_in ∉ badS → e_in ∉ badIn →
      (∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
        IsBootstrappingKey b_g S s_in ek.bk e₀ e₁ ∧
        (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
        (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)) →
      (n ≠ 0 → ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ek.ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (cont s_in S a_in e_in ek).toOuterMeasure ev ≤ 0) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype α_mask
      let e_in ← inErrLaw
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      cont s_in S a_in e_in ek).toOuterMeasure ev).toNNReal ≤
      δ_s + δ_in + δ_bk + if n ≠ 0 then δ_ksk else 0 := by
  by_cases hn : n = 0
  · rw [ite_eq_right (not_not.mpr hn), add_zero]
    refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
    rw [ENNReal.coe_add, ENNReal.coe_add]
    simp only [tfheEvalKeyLaw, bkLaw, lweKskLaw, bind_assoc, pure_bind]
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badS ev ((δ_in : ℝ≥0∞) + δ_bk)
      fun s_in _ hs_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev (δ_bk : ℝ≥0∞) fun e_in _ he_in =>
        (toOuterMeasure_rgswVec_bind_le b_g B_rgsw S _ bkErrLaw δ_bk 0 ev _ hbk fun bk hbk_ek =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk =>
          PMF.toOuterMeasure_bind_le _ _ _ fun e_ksk =>
          hgood s_in S a_in e_in ⟨bk, _⟩ hs_in he_in hbk_ek fun h => absurd hn h).trans_eq
          (by simp)).trans
        (add_le_add hin le_rfl)).trans
      ((add_le_add hs le_rfl).trans_eq (add_assoc _ _ _).symm)
  · rw [ite_eq_left hn]
    exact toOuterMeasure_tfheEvalKey_secret_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      inErrLaw bkErrLaw kskErrLaw badS badIn δ_s δ_in δ_bk δ_ksk ev cont hs hin hbk (hksk hn)
      fun s_in S a_in e_in ek hs_in he_in hbk_ek hksk_ek =>
        hgood s_in S a_in e_in ek hs_in he_in hbk_ek fun _ => hksk_ek

private theorem succProbability_pbsManyLUTShift_eq_one {d q ℓ ℓ_ks n κ : ℕ} [NeZero q]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (m : ZMod (2 * (d / κ)))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (pred : (Fin n → Bool) → (Fin n → ZMod q) → ℤ → TFHEEvalKey d n q ℓ ℓ_ks → Bool)
    (hpred : ∀ (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d)
      (a_in : Fin n → ZMod q) (e₀_in : ℤ) (ek : TFHEEvalKey d n q ℓ ℓ_ks)
      (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
      (ct_in : LWECiphertext n q),
      IsBootstrappingKey b_g S s_in ek.bk e₀ e₁ →
      (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) →
      (∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw) →
      (n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ek.ksk e_ksk) →
      (n ≠ 0 → ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ)) →
      ct_in.phase (binarySecret q s_in) =
        ((((m.val * (q / (2 * (d / κ))) : ℕ) : ℤ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q) →
      (∃ k_wrap : ℤ,
        |(2 * ((d / κ : ℕ) : ℚ) / (q : ℚ)) *
            ((((m.val * (q / (2 * (d / κ))) : ℕ) : ℤ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ℚ) -
          (((m + ((d / κ : ℕ) : ZMod (2 * (d / κ)))).val : ℚ) +
            (k_wrap : ℚ) * (2 * ((d / κ : ℕ) : ℚ)))| ≤
          (2 * ((d / κ : ℕ) : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) +
            ((d / κ : ℕ) : ℚ) * ((q % 2 : ℕ) : ℚ)) / q) →
      (∀ (f : ZMod (2 * (d / κ)) → ZMod q), IsNegacyclicLUT (d / κ) q f →
        (∀ δ : ℤ,
          |(δ : ℚ)| ≤
            (2 * ((d / κ : ℕ) : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) +
              ((d / κ : ℕ) : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + (W : ℚ)) / 2 →
          f (m + (δ : ZMod (2 * (d / κ)))) = f m) →
        ∀ δ : ℤ,
          |(δ : ℚ)| ≤
            (2 * ((d / κ : ℕ) : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) +
              ((d / κ : ℕ) : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + (BitString.weight s_in : ℚ)) / 2 →
          f (m + ((d / κ : ℕ) : ZMod (2 * (d / κ))) + (δ : ZMod (2 * (d / κ)))) =
            f (m + ((d / κ : ℕ) : ZMod (2 * (d / κ))))) →
      ct_in = lweEncrypt (binarySecret q s_in) a_in
        (((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + (e₀_in + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q) →
      pred s_in a_in (e₀_in + ((q / 2 : ℕ) : ℤ)) ek = true) :
    Game.succProbability (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
      let e_in ← errLaw.map (· + ((q / 2 : ℕ) : ℤ))
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      pure (pred s_in a_in e_in ek) : Game) = 1 := by
  let g : Game := do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
    let e_in ← errLaw.map (· + ((q / 2 : ℕ) : ℤ))
    let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
    pure (pred s_in a_in e_in ek)
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 :=
    (toOuterMeasure_tfheEvalKey_bind_guard_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw kskErrLaw {s | ¬ BitString.weight s ≤ W}
      {e | ¬ |e - ((q / 2 : ℕ) : ℤ)| ≤ (B_in : ℤ)} (0 : ℝ≥0) 0 0 0 {false}
      (fun s_in _ a_in e_in ek => pure (pred s_in a_in e_in ek))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp)
      (ThresholdFHE.toOuterMeasure_shift_le_zero errLaw ((q / 2 : ℕ) : ℤ) he_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbk_supp)
      (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hn))
      fun s_in S a_in e_in ek hs he ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ hksk_opt => by
        let e₀_in := e_in - ((q / 2 : ℕ) : ℤ)
        have he_eq : e₀_in + ((q / 2 : ℕ) : ℤ) = e_in := sub_add_cancel _ _
        have he₀_bd : |e₀_in| ≤ (B_in : ℤ) := not_not.mp he
        let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
          if hn : n ≠ 0 then (hksk_opt hn).choose else fun _ _ => 0
        have hksk_ek : n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ek.ksk e_ksk :=
          fun hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.1
        have he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ) :=
          fun hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.2
        have ht := hpred s_in S a_in e₀_in ek e₀ e₁ e_ksk _ hbk_ek he₀ he₁ hksk_ek he_ksk
          (by rw [phase_lweEncrypt, Nat.cast_mul])
          (exists_halfModulus_scaled_le (d := d / κ) (q := q) m he₀_bd)
          (fun f hf hfl δ hδ => by
            rw [add_right_comm, hf, hf, hfl δ (hδ.trans (add_le_add le_rfl
              (div_le_div_of_nonneg_right
                (add_le_add le_rfl (Nat.cast_le.mpr (not_not.mp hs))) (by norm_num))))])
          rfl
        rw [he_eq] at ht
        rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
        simp only [Set.mem_singleton_iff, ht, Bool.true_eq_false, ↓reduceIte, le_refl]).trans
      (by simp)
  have htop : g.toOuterMeasure {false} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply_singleton]
    exact g.apply_ne_top _
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (ENNReal.coe_toNNReal htop).symm.trans_le (ENNReal.coe_le_coe.mpr hnn)

/-! ### 2. Multi-Output `PBSmanyLUT` Decoding-Error Game -/

/-- Joint decoding-error game for all `κ` outputs of `pbsManyLUT`: samples binary LWE secret
`s_in ← sInLaw`, RLWE secret `S ← sRLWELaw`, uniform mask `a_in`, input error `e_in ← inErrLaw`,
and evaluation key `(bk, ksk) ← tfheEvalKeyLaw`; encrypts
`m.val * (q / (2 * (d / κ))) + e_in`, runs `pbsManyLUT`, and reports `true` iff any output
`r : Fin κ` fails to decode `outMsgs r` under `ZMod.modulusSwitch p`. -/
@[expose] noncomputable def pbsManyLUTDecodeErrorGame {d q ℓ ℓ_ks n κ p : ℕ}
    [NeZero q] [NeZero p] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (m : ZMod (2 * (d / κ))) (outMsgs : Fin κ → ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in
    (((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in : ℤ) : ZMod q)
  let cts := pbsManyLUT b_g b_ks κ ek.bk ek.ksk fs ct_in
  pure (decide (∃ r : Fin κ,
    (⟨(ZMod.modulusSwitch p ((cts.get r).phase (binarySecret q s_in))).val,
      ZMod.val_lt _⟩ : Fin p) ≠ ⟨(outMsgs r).val, ZMod.val_lt _⟩))

/-- Single `κ`-independent four-tail union bound on `pbsManyLUTDecodeErrorGame`: collapses to `0`
when `κ = 0 ∨ p = 1`, guards `hq_g`, `hq_ks`, and `hksk` on `n ≠ 0 →` (dropping `δ_ksk` at
`n = 0`), and pays the shared secret and evaluation-key tails once across all `κ` outputs. -/
theorem succProbability_pbsManyLUTDecodeErrorGame_le {d q ℓ ℓ_ks n κ p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (m : ZMod (2 * (d / κ))) (outMsgs : Fin κ → ZMod p)
    (δ_s δ_in δ_bk δ_ksk : ℝ≥0)
    (hκ : p ≠ 1 → κ ≠ 0 → κ ∣ d)
    (hq_g : p ≠ 1 → κ ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : p ≠ 1 → κ ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hfs : p ≠ 1 → κ ≠ 0 → ∀ r : Fin κ, IsNegacyclicLUT (d / κ) q (fs r))
    (hflat : p ≠ 1 → κ ≠ 0 → ∀ (r : Fin κ) (δ : ℤ),
      |(δ : ℚ)| ≤
        2 * ((d / κ : ℕ) : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) / q +
          (1 + (W : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m)
    (hfm : p ≠ 1 → κ ≠ 0 → ∀ r : Fin κ,
      fs r m = ((((outMsgs r).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 → κ ≠ 0 →
      2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 → κ ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : p ≠ 1 → κ ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : p ≠ 1 → κ ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hksk : p ≠ 1 → κ ≠ 0 → n ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsManyLUTDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw fs m
      outMsgs).succProbability ≤
      if p ≠ 1 ∧ κ ≠ 0 then δ_s + δ_in + δ_bk + if n ≠ 0 then δ_ksk else 0 else 0 := by
  by_cases hact : p ≠ 1 ∧ κ ≠ 0
  · rw [ite_eq_left hact]
    obtain ⟨hp1, hκ0⟩ := hact
    change ((pbsManyLUTDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw fs m
      outMsgs) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    unfold pbsManyLUTDecodeErrorGame
    refine toOuterMeasure_tfheEvalKey_bind_guard_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      inErrLaw bkErrLaw kskErrLaw {s | ¬ BitString.weight s ≤ W} {e | ¬ |e| ≤ (B_in : ℤ)}
      δ_s δ_in δ_bk δ_ksk {true}
      (fun s_in _ a_in e_in ek => pure (decide (∃ r : Fin κ,
        (⟨(ZMod.modulusSwitch p
          (((pbsManyLUT b_g b_ks κ ek.bk ek.ksk fs
            (lweEncrypt (binarySecret q s_in) a_in
              (((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in : ℤ) : ZMod q))).get r).phase
            (binarySecret q s_in))).val, ZMod.val_lt _⟩ : Fin p) ≠
          ⟨(outMsgs r).val, ZMod.val_lt _⟩)))
      (hs hp1 hκ0) (hin hp1 hκ0) (hbk hp1 hκ0) (hksk hp1 hκ0)
      fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ hksk_opt => ?_
    let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
      if hn : n ≠ 0 then (hksk_opt hn).choose else fun _ _ => 0
    have hdec := pbsManyLUT_decode_correct (fun _ => hκ hp1 hκ0) b_g b_ks B_rgsw B_lweks
      (fun _ => hq_g hp1 hκ0) (fun _ => hq_ks hp1 hκ0) S s_in ek.bk e₀ e₁ (fun _ => hbk_ek)
      (fun _ => he₀) (fun _ => he₁) ek.ksk e_ksk
      (fun _ hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.1)
      (fun _ hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.2) fs
      (fun _ => hfs hp1 hκ0)
      (lweEncrypt (binarySecret q s_in) a_in
        (((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in : ℤ) : ZMod q))
      m ((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in)
      (2 * ((d / κ : ℕ) : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) / q)
      outMsgs (fun _ => phase_lweEncrypt _ _ _)
      (fun _ => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        exists_abs_scaled_div_sub_le (d := d / κ) (q := q) m (by exact_mod_cast not_not.mp he_in))
      (fun _ r δ hδ => hflat hp1 hκ0 r δ (hδ.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add le_rfl (Nat.cast_le.mpr (not_not.mp hs_in))) (by norm_num)))))
      (fun _ => hfm hp1 hκ0) (fun _ => hbudget hp1 hκ0)
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, ne_eq, hdec, not_true_eq_false,
      exists_false, ↓reduceIte, le_refl]
  · rw [ite_eq_right hact]
    have hfalse (s_in) (cts : Vector (LWECiphertext n q) κ) :
        decide (∃ r : Fin κ,
          (⟨(ZMod.modulusSwitch p ((cts.get r).phase (binarySecret q s_in))).val,
            ZMod.val_lt _⟩ : Fin p) ≠ ⟨(outMsgs r).val, ZMod.val_lt _⟩) = false :=
      decide_eq_false fun ⟨r, hr⟩ => hr <| by
        by_cases hp1 : p = 1
        · subst hp1
          exact Subsingleton.elim _ _
        · exact absurd ⟨hp1, fun hκ0 => by
            subst hκ0
            exact r.elim0⟩ hact
    have hgame : pbsManyLUTDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw
        fs m outMsgs = PMF.pure false := by
      unfold pbsManyLUTDecodeErrorGame
      simp only [hfalse]
      ext b
      simp [PMF.pure_apply]
    simp [hgame, Game.succProbability, PMF.pure_apply]

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_pbsManyLUTDecodeErrorGame_le`: achieves a `κ`-independent exponential tail over
the shared bootstrapping and key-switching keys with unguarded variance proxies
`σ_bk, σ_ks : ℝ≥0`. -/
theorem succProbability_pbsManyLUTDecodeErrorGame_le_of_subgaussian
    {d q ℓ ℓ_ks n κ p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    {Ω_bk Ω_ks : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (m : ZMod (2 * (d / κ))) (outMsgs : Fin κ → ZMod p)
    (δ_s δ_in : ℝ≥0)
    (hsub_bk : p ≠ 1 → κ ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_ks : p ≠ 1 → κ ≠ 0 → n ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hκ : p ≠ 1 → κ ≠ 0 → κ ∣ d)
    (hq_g : p ≠ 1 → κ ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : p ≠ 1 → κ ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hfs : p ≠ 1 → κ ≠ 0 → ∀ r : Fin κ, IsNegacyclicLUT (d / κ) q (fs r))
    (hflat : p ≠ 1 → κ ≠ 0 → ∀ (r : Fin κ) (δ : ℤ),
      |(δ : ℚ)| ≤
        2 * ((d / κ : ℕ) : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) / q +
          (1 + (W : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m)
    (hfm : p ≠ 1 → κ ≠ 0 → ∀ r : Fin κ,
      fs r m = ((((outMsgs r).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 → κ ≠ 0 →
      2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 → κ ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : p ≠ 1 → κ ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (pbsManyLUTDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      fs m outMsgs).succProbability ≤
      if p ≠ 1 ∧ κ ≠ 0 then
        δ_s + δ_in +
          Real.toNNReal ((2 * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          if n ≠ 0 then
            Real.toNNReal ((d * ℓ_ks : ℝ) *
              (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
          else 0
      else 0 :=
  succProbability_pbsManyLUTDecodeErrorGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaw _ _ fs m outMsgs δ_s δ_in _ _ hκ hq_g hq_ks hfs hflat hfm hbudget hs hin
    (fun hp hκ0 => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk hp hκ0))
    (fun hp hκ0 hn => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks hp hκ0 hn))

/-- Single-slot exact `= 1` failure of `pbsManyLUTDecodeErrorGame` under a half-modulus input
error shift `⌊q / 2⌋`: works for arbitrary `q` (including powers of two) whenever `p ∣ q` and a
single output `r₀ : Fin κ` satisfies `outMsgs r₀ ≠ -outMsgs r₀`, negacyclicity, flatness, and the
simplified strict noise budget (with no hypotheses on slots `r ≠ r₀`). -/
theorem succProbability_pbsManyLUTDecodeErrorGame_shift_eq_one {d q ℓ ℓ_ks n κ p : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hκ : κ ∣ d) (hpq : p ∣ q)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (m : ZMod (2 * (d / κ))) (outMsgs : Fin κ → ZMod p) (r₀ : Fin κ)
    (hfs₀ : IsNegacyclicLUT (d / κ) q (fs r₀))
    (hfm₀ : fs r₀ m = ((((outMsgs r₀).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne₀ : outMsgs r₀ ≠ -outMsgs r₀)
    (hflat₀ : ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * ((d / κ : ℕ) : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) +
          ((d / κ : ℕ) : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + (W : ℚ)) / 2 →
      fs r₀ (m + (δ : ZMod (2 * (d / κ)))) = fs r₀ m)
    (hbudget : 2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks < q) :
    let _ : NeZero p := ⟨fun hp => NeZero.ne q (zero_dvd_iff.mp (hp ▸ hpq))⟩
    (pbsManyLUTDecodeErrorGame b_g b_ks sInLaw sRLWELaw (errLaw.map (· + ((q / 2 : ℕ) : ℤ)))
      bkErrLaw kskErrLaw fs m outMsgs).succProbability = 1 := by
  let _ : NeZero p := ⟨fun hp => NeZero.ne q (zero_dvd_iff.mp (hp ▸ hpq))⟩
  have hκ_pos : 0 < κ := Nat.pos_of_dvd_of_pos hκ (NeZero.pos d)
  have hd'_pos : 0 < d / κ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hκ) hκ_pos
  let : NeZero (2 * (d / κ)) := ⟨by omega⟩
  refine succProbability_pbsManyLUTShift_eq_one b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    errLaw bkErrLaw kskErrLaw m hs_supp he_supp hbk_supp hksk_supp _
    fun s_in S a_in e₀_in ek e₀ e₁ e_ksk ct_in hbk_ek he₀ he₁ hksk_ek he_ksk hph_in hsc_in hfl_in
        hct_eq => ?_
  obtain ⟨μ_ms, e_out, _, hms_bd, hph⟩ := pbsManyLUT_phase hκ b_g b_ks B_rgsw B_lweks hq_g hq_ks
    S s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk fs ct_in _ hph_in
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms (m + ((d / κ : ℕ) : ZMod (2 * (d / κ))))
    _ _ ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsc_in)
  obtain ⟨hph₀, hbd₀⟩ := hph r₀ hfs₀
  rw [hwrap, hfl_in (fs r₀) hfs₀ hflat₀ δ hδ, hfs₀ m, hfm₀] at hph₀
  have hneg : ZMod.modulusSwitch p
      (((pbsManyLUT b_g b_ks κ ek.bk ek.ksk fs ct_in).get r₀).phase (binarySecret q s_in)) =
      -outMsgs r₀ := by
    rw [hph₀]
    exact modulusSwitch_neg_scaled_add_eq (outMsgs r₀) hbd₀
      (by simpa [Nat.mod_eq_zero_of_dvd hpq] using hbudget)
  subst hct_eq
  exact decide_eq_true
    ⟨r₀, fun h => hne₀ ((ZMod.val_injective p (congrArg Fin.val h).symm).trans hneg)⟩

/-! ### 3. Weighted Linear-Combination `PBSmanyLUT` Decoding-Error Game -/

/-- Decoding-error game for integer linear combinations `lweLinComb w (pbsManyLUT ...).get`:
samples secrets `(s_in, S)`, uniform mask `a_in`, input error `e_in`, and evaluation key
`(bk, ksk)` via `tfheEvalKeyLaw`, evaluates `lweLinComb w (pbsManyLUT ...).get`, and reports
`true` iff `ZMod.modulusSwitch p` fails to decode `outMsg`. -/
@[expose] noncomputable def pbsManyLUTLinCombDecodeErrorGame {d q ℓ ℓ_ks n κ p : ℕ}
    [NeZero q] [NeZero p] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (w : Fin κ → ℤ)
    (m : ZMod (2 * (d / κ))) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in
    (((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := lweLinComb w (pbsManyLUT b_g b_ks κ ek.bk ek.ksk fs ct_in).get
  pure (decide
    ((⟨(ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in))).val, ZMod.val_lt _⟩ : Fin p) ≠
      ⟨outMsg.val, ZMod.val_lt _⟩))

/-- Single `κ`-independent four-tail union bound on `pbsManyLUTLinCombDecodeErrorGame`: requires
`[NeZero p]`, collapses to `0` when `p = 1 ∨ ∀ r, w r = 0` (covering `κ = 0`, `w = 0`, and
`p = 1`), guards `hq_g`, `hq_ks`, and `hksk` on `n ≠ 0 →` (dropping `δ_ksk` at `n = 0`), and
constrains `fs r` only on active nonzero-weight slots `w r ≠ 0`. -/
theorem succProbability_pbsManyLUTLinCombDecodeErrorGame_le {d q ℓ ℓ_ks n κ p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (w z : Fin κ → ℤ)
    (m : ZMod (2 * (d / κ))) (outMsg : ZMod p)
    (δ_s δ_in δ_bk δ_ksk : ℝ≥0)
    (hκ : p ≠ 1 → (∃ r, w r ≠ 0) → κ ∣ d)
    (hq_g : p ≠ 1 → (∃ r, w r ≠ 0) → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : p ≠ 1 → (∃ r, w r ≠ 0) → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hfs : p ≠ 1 → ∀ r : Fin κ, w r ≠ 0 → IsNegacyclicLUT (d / κ) q (fs r))
    (hflat : p ≠ 1 → ∀ r : Fin κ, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        2 * ((d / κ : ℕ) : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) / q +
          (1 + (W : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m)
    (hgm : p ≠ 1 →
      (∀ r : Fin κ, w r ≠ 0 → fs r m = ((z r * (q / p : ℕ) : ℤ) : ZMod q)) ∧
      |∑ r : Fin κ, w r * z r| ≤ ((p - 1 : ℕ) : ℤ) ∧
      ((∑ r : Fin κ, w r * z r : ℤ) : ZMod p) = outMsg)
    (hbudget : p ≠ 1 → (∃ r, w r ≠ 0) →
      2 * p * ((∑ r : Fin κ, (w r).natAbs) *
          pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 → (∃ r, w r ≠ 0) → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : p ≠ 1 → (∃ r, w r ≠ 0) → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : p ≠ 1 → (∃ r, w r ≠ 0) → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hksk : p ≠ 1 → (∃ r, w r ≠ 0) → n ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsManyLUTLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw fs w m
      outMsg).succProbability ≤
      if p ≠ 1 ∧ ∃ r, w r ≠ 0 then δ_s + δ_in + δ_bk + if n ≠ 0 then δ_ksk else 0 else 0 := by
  by_cases hact : p ≠ 1 ∧ ∃ r, w r ≠ 0
  · rw [ite_eq_left hact]
    obtain ⟨hp1, hw⟩ := hact
    change ((pbsManyLUTLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw
      fs w m outMsg) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    unfold pbsManyLUTLinCombDecodeErrorGame
    refine toOuterMeasure_tfheEvalKey_bind_guard_le (α_mask := Fin n → ZMod q) b_g b_ks B_rgsw
      B_lweks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw {s | ¬ BitString.weight s ≤ W}
      {e | ¬ |e| ≤ (B_in : ℤ)} δ_s δ_in δ_bk δ_ksk {true} _
      (hs hp1 hw) (hin hp1 hw) (hbk hp1 hw) (hksk hp1 hw)
      fun s_in S a_in e_in ek hs_in he_in ⟨e₀, e₁, hbk_ek, he₀, he₁⟩ hksk_opt => ?_
    let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
      if hn : n ≠ 0 then (hksk_opt hn).choose else fun _ _ => 0
    obtain ⟨e_tot, hph, hbd⟩ := pbsManyLUT_linComb_correct (hκ hp1 hw) b_g b_ks B_rgsw
      B_lweks (hq_g hp1 hw) (hq_ks hp1 hw) S s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk
      (fun hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.1)
      (fun hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.2)
      fs w (hfs hp1)
      (lweEncrypt (binarySecret q s_in) a_in
        (((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in : ℤ) : ZMod q))
      m ((m.val : ℤ) * (q / (2 * (d / κ)) : ℕ) + e_in)
      (2 * ((d / κ : ℕ) : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) / q)
      (phase_lweEncrypt _ _ _)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        exists_abs_scaled_div_sub_le (d := d / κ) (q := q) m (by exact_mod_cast not_not.mp he_in))
      (fun r hr δ hδ => hflat hp1 r hr δ (hδ.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add le_rfl (Nat.cast_le.mpr (not_not.mp hs_in))) (by norm_num)))))
    have hsum : (∑ r : Fin κ, (w r : ZMod q) * fs r m) =
        (((q / p : ℕ) : ℤ) * (∑ r : Fin κ, w r * z r) : ℤ) := by
      rw [mul_comm, Int.cast_mul, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => if hr : w r = 0 then by simp [hr] else by
        rw [(hgm hp1).1 r hr, Int.cast_mul, Int.cast_natCast, ← mul_assoc, ← Int.cast_mul]
    have hdec := (congrArg (ZMod.modulusSwitch p) (hph.trans (by rw [hsum, ← Int.cast_add]))).trans
      ((ZMod.modulusSwitch_scale_add_eq (hgm hp1).2.1 hbd
        (by linarith [hbudget hp1 hw, mul_comm (q % p) (p - 1)])).trans (hgm hp1).2.2)
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, hdec, ne_eq, not_true_eq_false,
      ↓reduceIte, le_refl]
  · rw [ite_eq_right hact]
    have hfalse (s_in) (cts : Fin κ → LWECiphertext n q) :
        decide ((⟨(ZMod.modulusSwitch p
          ((lweLinComb w cts).phase (binarySecret q s_in))).val, ZMod.val_lt _⟩ : Fin p) ≠
          ⟨outMsg.val, ZMod.val_lt _⟩) = false := decide_eq_false fun hne => hne <| by
      by_cases hp1 : p = 1
      · subst hp1
        exact Subsingleton.elim _ _
      · have hw0 : ∀ r, w r = 0 := fun r => by_contra fun hr => hact ⟨hp1, ⟨r, hr⟩⟩
        rw [show outMsg = 0 by simpa [hw0] using (hgm hp1).2.2.symm, phase_lweLinComb]
        simp [hw0, ZMod.modulusSwitch]
    suffices h : pbsManyLUTLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw
        kskErrLaw fs w m outMsg = PMF.pure false by simp [h, Game.succProbability, PMF.pure_apply]
    unfold pbsManyLUTLinCombDecodeErrorGame
    simp only [hfalse]
    ext b
    simp [PMF.pure_apply]

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_pbsManyLUTLinCombDecodeErrorGame_le` with `κ`-independent tail and unguarded
variance proxies `σ_bk, σ_ks : ℝ≥0`. -/
theorem succProbability_pbsManyLUTLinCombDecodeErrorGame_le_of_subgaussian
    {d q ℓ ℓ_ks n κ p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    {Ω_bk Ω_ks : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (w z : Fin κ → ℤ)
    (m : ZMod (2 * (d / κ))) (outMsg : ZMod p)
    (δ_s δ_in : ℝ≥0)
    (hsub_bk : p ≠ 1 → (∃ r, w r ≠ 0) → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_ks : p ≠ 1 → (∃ r, w r ≠ 0) → n ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hκ : p ≠ 1 → (∃ r, w r ≠ 0) → κ ∣ d)
    (hq_g : p ≠ 1 → (∃ r, w r ≠ 0) → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : p ≠ 1 → (∃ r, w r ≠ 0) → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hfs : p ≠ 1 → ∀ r : Fin κ, w r ≠ 0 → IsNegacyclicLUT (d / κ) q (fs r))
    (hflat : p ≠ 1 → ∀ r : Fin κ, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        2 * ((d / κ : ℕ) : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) / q +
          (1 + (W : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m)
    (hgm : p ≠ 1 →
      (∀ r : Fin κ, w r ≠ 0 → fs r m = ((z r * (q / p : ℕ) : ℤ) : ZMod q)) ∧
      |∑ r : Fin κ, w r * z r| ≤ ((p - 1 : ℕ) : ℤ) ∧
      ((∑ r : Fin κ, w r * z r : ℤ) : ZMod p) = outMsg)
    (hbudget : p ≠ 1 → (∃ r, w r ≠ 0) →
      2 * p * ((∑ r : Fin κ, (w r).natAbs) *
          pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) +
        2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 → (∃ r, w r ≠ 0) → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : p ≠ 1 → (∃ r, w r ≠ 0) → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (pbsManyLUTLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      fs w m outMsg).succProbability ≤
      if p ≠ 1 ∧ ∃ r, w r ≠ 0 then
        δ_s + δ_in +
          Real.toNNReal ((2 * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          if n ≠ 0 then
            Real.toNNReal ((d * ℓ_ks : ℝ) *
              (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
          else 0
      else 0 :=
  succProbability_pbsManyLUTLinCombDecodeErrorGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw
    sRLWELaw inErrLaw _ _ fs w z m outMsg δ_s δ_in _ _ hκ hq_g hq_ks hfs hflat hgm hbudget hs hin
    (fun hp hw => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk hp hw))
    (fun hp hw hn => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks hp hw hn))

/-- Exact `= 1` failure of `pbsManyLUTLinCombDecodeErrorGame` under a half-modulus input error
shift `⌊q / 2⌋`: works for arbitrary `q` (including powers of two) whenever `p ∣ q`,
`outMsg ≠ -outMsg`, and active nonzero-weight slots `w r ≠ 0` satisfy negacyclicity and
flatness. -/
theorem succProbability_pbsManyLUTLinCombDecodeErrorGame_shift_eq_one {d q ℓ ℓ_ks n κ p : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hκ : κ ∣ d) (hpq : p ∣ q)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (w z : Fin κ → ℤ)
    (hfs : ∀ r : Fin κ, w r ≠ 0 → IsNegacyclicLUT (d / κ) q (fs r))
    (m : ZMod (2 * (d / κ))) (outMsg : ZMod p)
    (hfm : ∀ r : Fin κ, w r ≠ 0 → fs r m = ((z r * (q / p : ℕ) : ℤ) : ZMod q))
    (hgm : ((∑ r : Fin κ, w r * z r : ℤ) : ZMod p) = outMsg)
    (hne : outMsg ≠ -outMsg)
    (hflat : ∀ r : Fin κ, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * ((d / κ : ℕ) : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * (d / κ)) : ℕ) : ℚ) +
          ((d / κ : ℕ) : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + (W : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m)
    (hbudget :
      2 * p * ((∑ r : Fin κ, (w r).natAbs) *
        pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) < q) :
    let _ : NeZero p := ⟨fun hp => NeZero.ne q (zero_dvd_iff.mp (hp ▸ hpq))⟩
    (pbsManyLUTLinCombDecodeErrorGame b_g b_ks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw kskErrLaw fs w m outMsg).succProbability =
      1 := by
  let _ : NeZero p := ⟨fun hp => NeZero.ne q (zero_dvd_iff.mp (hp ▸ hpq))⟩
  have hκ_pos : 0 < κ := Nat.pos_of_dvd_of_pos hκ (NeZero.pos d)
  have hd'_pos : 0 < d / κ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hκ) hκ_pos
  let : NeZero (2 * (d / κ)) := ⟨by omega⟩
  refine succProbability_pbsManyLUTShift_eq_one b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    errLaw bkErrLaw kskErrLaw m hs_supp he_supp hbk_supp hksk_supp _
    fun s_in S a_in e₀_in ek e₀ e₁ e_ksk ct_in hbk_ek he₀ he₁ hksk_ek he_ksk hph_in hsc_in hfl_in
        hct_eq => ?_
  obtain ⟨e_tot, hph, hbd⟩ := pbsManyLUT_linComb_correct hκ b_g b_ks B_rgsw B_lweks hq_g
    hq_ks S s_in ek.bk e₀ e₁ hbk_ek he₀ he₁ ek.ksk e_ksk hksk_ek he_ksk fs w hfs ct_in
    (m + ((d / κ : ℕ) : ZMod (2 * (d / κ)))) _ _ hph_in
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsc_in)
    (fun r hr => hfl_in (fs r) (hfs r hr) (hflat r hr))
  have hsum : (∑ r : Fin κ, (w r : ZMod q) * fs r (m + ((d / κ : ℕ) : ZMod (2 * (d / κ))))) =
      (-((∑ r : Fin κ, w r * z r : ℤ) : ZMod q)) * ((q / p : ℕ) : ZMod q) := by
    rw [neg_mul, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : w r = 0
    · simp [hr]
    · rw [hfs r hr m, hfm r hr, Int.cast_mul, Int.cast_natCast, mul_neg, ← mul_assoc,
        ← Int.cast_mul]
  have hneg : ZMod.modulusSwitch p
      ((lweLinComb w (pbsManyLUT b_g b_ks κ ek.bk ek.ksk fs ct_in).get).phase
        (binarySecret q s_in)) = -outMsg := by
    rw [hph, hsum, neg_mul, ← Int.cast_natCast (R := ZMod q) (q / p), ← Int.cast_mul,
      Cslib.ForMathlib.ZMod.intCast_mul_div_eq_of_dvd hpq (b := (outMsg.val : ℤ))
        (by simpa using hgm)]
    exact modulusSwitch_neg_scaled_add_eq outMsg hbd
      (by simpa [Nat.mod_eq_zero_of_dvd hpq] using hbudget)
  subst hct_eq
  exact decide_eq_true fun h => hne ((ZMod.val_injective p (congrArg Fin.val h).symm).trans hneg)

/-! ### 4. Closed Witnesses -/

private def witMLSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witMLSign_le (b : Bool) : |witMLSign b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def witMLBitLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witMLSign

private noncomputable def witMLSparseLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witMLPolyLaw : PMF (Negacyclic (ZMod (2 ^ 16)) 8) :=
  (PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map fun ω =>
    castPoly (Negacyclic.ofCoeffs fun r => witMLSign (ω r))

private noncomputable def witMLBKLaw :=
  bkErrLawOfCoeff (n := 2) (d := 8) (ℓ := 8) witMLSign (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witMLKSKLaw : PMF (Fin 8 → Fin 8 → ℤ) :=
  (PMF.pi fun _ : Fin 8 × Fin 8 => PMF.uniformOfFintype Bool).map fun ω j r => witMLSign (ω (j, r))

private def witMLLUTs : Fin 2 → ZMod (2 * (8 / 2)) → ZMod (2 ^ 16) :=
  ![fun x =>
      ((if x.val < 4 then (1 : ℤ) else -1) : ZMod (2 ^ 16)) * ((2 ^ 16 / 4 : ℕ) : ZMod (2 ^ 16)),
    fun x => ((if x.val = 0 then (0 : ℤ) else if x.val < 4 then 2
      else if x.val = 4 then 0 else -2) : ZMod (2 ^ 16)) * ((2 ^ 16 / 4 : ℕ) : ZMod (2 ^ 16))]

private def witMLWeights : Fin 2 → ℤ := ![1, -1]

private def witMLZ : Fin 2 → ℤ := ![-1, -2]

private theorem witMLSparse_wt {s : Fin 2 → Bool} (h : s ∈ witMLSparseLaw.support) :
    BitString.weight s ≤ 1 := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases b <;> decide

private theorem witMLBit_bd {e : ℤ} (h : e ∈ witMLBitLaw.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witMLSign_le b

private theorem witMLBK_bd {err} (h : err ∈ witMLBKLaw.support) (i : Fin 2) (j : Fin 8)
    (r : Fin 8) : |(err.1 i j).coeffs r| ≤ (1 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨abs_witMLSign_le _, abs_witMLSign_le _⟩

private theorem witMLKSK_bd {err} (h : err ∈ witMLKSKLaw.support) (j : Fin 8) (r : Fin 8) :
    |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witMLSign_le _

private theorem witMLLUTs_neg (r : Fin 2) : IsNegacyclicLUT (8 / 2) (2 ^ 16) (witMLLUTs r) := by
  dsimp only [IsNegacyclicLUT]
  revert r
  decide

private theorem witMLLUTs_flat (r : Fin 2) {tol : ℚ} (htol : tol < 2) {δ : ℤ}
    (hδ : |(δ : ℚ)| ≤ tol) :
    witMLLUTs r (6 + (δ : ZMod (2 * (8 / 2)))) = witMLLUTs r 6 := by
  have h1 : (-2 : ℚ) < δ ∧ (δ : ℚ) < 2 := ⟨by linarith [(abs_le.mp hδ).1],
    by linarith [(abs_le.mp hδ).2]⟩
  have h2 : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    have : (-2 : ℤ) < δ ∧ δ < 2 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  rcases h2 with rfl | rfl | rfl <;> fin_cases r <;> decide

private theorem witML_tail_lt_one :
    Real.toNNReal ((2 * (2 : ℕ) * (8 : ℕ) * (8 : ℕ) : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((8 : ℕ) * (8 : ℕ) : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have hexp : Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 11 :=
    Real.exp_le_half_pow 11 (by norm_num)
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hbound :
      ((2 * (2 : ℕ) * (8 : ℕ) * (8 : ℕ) : ℝ) + ((8 : ℕ) * (8 : ℕ) : ℝ)) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) ≤
        ((2 * (2 : ℕ) * (8 : ℕ) * (8 : ℕ) : ℝ) + ((8 : ℕ) * (8 : ℕ) : ℝ)) *
          (2 * (1 / 2 : ℝ) ^ 11) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by norm_num)
  have hnum :
      ((2 * (2 : ℕ) * (8 : ℕ) * (8 : ℕ) : ℝ) + ((8 : ℕ) * (8 : ℕ) : ℝ)) *
          (2 * (1 / 2 : ℝ) ^ 11) < 1 := by norm_num
  have hcomb :
      (2 * (2 : ℕ) * (8 : ℕ) * (8 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
        ((8 : ℕ) * (8 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) =
        ((2 * (2 : ℕ) * (8 : ℕ) * (8 : ℕ) : ℝ) + ((8 : ℕ) * (8 : ℕ) : ℝ)) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) := by ring
  exact lt_of_le_of_lt (hcomb.trans_le hbound) hnum

private theorem witML_supp_tails :
    witMLSparseLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ 1} ≤ (0 : ℝ≥0) ∧
      witMLBitLaw.toOuterMeasure {e | ¬ |e| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
  ⟨ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witMLSparse_wt),
   ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witMLBit_bd)⟩

-- Witness W1a: power-of-two modulus `q = 2 ^ 16` (`¬ Odd q`), `d = 8, κ = 2, n = 2, p = 4`,
-- proving BOTH `< 1` sub-Gaussian bound and exact `= 1` shift failure for
-- `pbsManyLUTDecodeErrorGame` (failing slot `r₀ = 0`, `3 ≠ -3` in `ZMod 4`).
private example :
    ¬ Odd (2 ^ 16) ∧
    (pbsManyLUTDecodeErrorGame 2 2 witMLSparseLaw witMLPolyLaw witMLBitLaw
      witMLBKLaw witMLKSKLaw witMLLUTs 6 (![3, 2] : Fin 2 → ZMod 4)).succProbability < 1 ∧
    (pbsManyLUTDecodeErrorGame 2 2 witMLSparseLaw witMLPolyLaw
      (witMLBitLaw.map (· + ((2 ^ 16 / 2 : ℕ) : ℤ)))
      witMLBKLaw witMLKSKLaw witMLLUTs 6 (![3, 2] : Fin 2 → ZMod 4)).succProbability = 1 := by
  obtain ⟨hs, hin⟩ := witML_supp_tails
  refine ⟨fun ⟨t, ht⟩ => by omega, ?_, ?_⟩
  · have hle := succProbability_pbsManyLUTDecodeErrorGame_le_of_subgaussian
      (d := 8) (q := 2 ^ 16) (ℓ := 8) (ℓ_ks := 8) (n := 2) (κ := 2) (p := 4)
      2 2 1 1 4 4 witMLSparseLaw witMLPolyLaw witMLBitLaw
      witMLSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      witMLSign (fun _ => PMF.uniformOfFintype Bool) 1
      witMLLUTs 6 (![3, 2] : Fin 2 → ZMod 4) 0 0
      (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
      (fun _ _ r => witMLLUTs_neg r)
      (fun _ _ r _ hδ => witMLLUTs_flat r
        (by norm_num [show (6 : ZMod (2 * (8 / 2))).val = 6 by decide]) hδ)
      (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => hs) (fun _ _ => hin)
    rw [ite_eq_left ⟨by decide, by decide⟩, ite_eq_left (by decide : (2 : ℕ) ≠ 0),
      zero_add, zero_add] at hle
    exact hle.trans_lt witML_tail_lt_one
  · exact succProbability_pbsManyLUTDecodeErrorGame_shift_eq_one
      (d := 8) (q := 2 ^ 16) (ℓ := 8) (ℓ_ks := 8) (n := 2) (κ := 2) (p := 4)
      2 2 1 1 1 1 witMLSparseLaw witMLPolyLaw witMLBitLaw witMLBKLaw witMLKSKLaw
      (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)
      (fun _ => witMLSparse_wt) (fun _ => witMLBit_bd) (fun _ => witMLBK_bd)
      (fun _ _ => witMLKSK_bd)
      witMLLUTs 6 (![3, 2] : Fin 2 → ZMod 4) 0 (witMLLUTs_neg 0) (by decide) (by decide)
      (fun _ hδ => witMLLUTs_flat 0
        (by norm_num [show (6 : ZMod (2 * (8 / 2))).val = 6 by decide]) hδ)
      (by decide)

-- Witness W1b: power-of-two modulus `q = 2 ^ 16`, `d = 8, κ = 2, n = 2, p = 4`, weights
-- `w = ![1, -1]` (`w · z = 1 ≠ -1` in `ZMod 4`), proving BOTH `< 1` sub-Gaussian bound and
-- exact `= 1` shift failure for `pbsManyLUTLinCombDecodeErrorGame`.
private example :
    (pbsManyLUTLinCombDecodeErrorGame 2 2 witMLSparseLaw witMLPolyLaw witMLBitLaw
      witMLBKLaw witMLKSKLaw witMLLUTs witMLWeights 6 (1 : ZMod 4)).succProbability < 1 ∧
    (pbsManyLUTLinCombDecodeErrorGame 2 2 witMLSparseLaw witMLPolyLaw
      (witMLBitLaw.map (· + ((2 ^ 16 / 2 : ℕ) : ℤ)))
      witMLBKLaw witMLKSKLaw witMLLUTs witMLWeights 6 (1 : ZMod 4)).succProbability = 1 := by
  obtain ⟨hs, hin⟩ := witML_supp_tails
  refine ⟨?_, ?_⟩
  · have hle := succProbability_pbsManyLUTLinCombDecodeErrorGame_le_of_subgaussian
      (d := 8) (q := 2 ^ 16) (ℓ := 8) (ℓ_ks := 8) (n := 2) (κ := 2) (p := 4)
      2 2 1 1 4 4 witMLSparseLaw witMLPolyLaw witMLBitLaw
      witMLSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      witMLSign (fun _ => PMF.uniformOfFintype Bool) 1
      witMLLUTs witMLWeights witMLZ 6 (1 : ZMod 4) 0 0
      (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
      (fun _ r _ => witMLLUTs_neg r)
      (fun _ r _ _ hδ => witMLLUTs_flat r
        (by norm_num [show (6 : ZMod (2 * (8 / 2))).val = 6 by decide]) hδ)
      (fun _ => ⟨fun r _ => by fin_cases r <;> decide, by decide, by decide⟩)
      (fun _ _ => by decide) (fun _ _ => hs) (fun _ _ => hin)
    rw [ite_eq_left ⟨by decide, ⟨0, by decide⟩⟩, ite_eq_left (by decide : (2 : ℕ) ≠ 0),
      zero_add, zero_add] at hle
    exact hle.trans_lt witML_tail_lt_one
  · exact succProbability_pbsManyLUTLinCombDecodeErrorGame_shift_eq_one
      (d := 8) (q := 2 ^ 16) (ℓ := 8) (ℓ_ks := 8) (n := 2) (κ := 2) (p := 4)
      2 2 1 1 1 1 witMLSparseLaw witMLPolyLaw witMLBitLaw witMLBKLaw witMLKSKLaw
      (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)
      (fun _ => witMLSparse_wt) (fun _ => witMLBit_bd) (fun _ => witMLBK_bd)
      (fun _ _ => witMLKSK_bd)
      witMLLUTs witMLWeights witMLZ (fun r _ => witMLLUTs_neg r) 6 (1 : ZMod 4)
      (fun r _ => by fin_cases r <;> decide) (by decide) (by decide)
      (fun r _ _ hδ => witMLLUTs_flat r
        (by norm_num [show (6 : ZMod (2 * (8 / 2))).val = 6 by decide]) hδ)
      (by decide)

-- Witness W2a: boundary cases — `κ = 0`, `p = 1` (with `κ = 3 ∤ d = 4`), and `w = 0`.
private example (sIn₁ : PMF (Fin 2 → Bool)) (sRLWE₁ : PMF (Negacyclic (ZMod 1) 4))
    (eIn₁ : PMF ℤ)
    (bk₁ : PMF ((Fin 2 → Fin 0 → Negacyclic ℤ 4) × (Fin 2 → Fin 0 → Negacyclic ℤ 4)))
    (ksk₁ : PMF (Fin 4 → Fin 0 → ℤ)) :
    (pbsManyLUTDecodeErrorGame 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
      (fun r : Fin 0 => r.elim0) 0 (fun r => (r.elim0 : ZMod 4))).succProbability = 0 ∧
    (pbsManyLUTLinCombDecodeErrorGame 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
      (fun r : Fin 0 => r.elim0) Fin.elim0 0 (0 : ZMod 4)).succProbability = 0 ∧
    (pbsManyLUTDecodeErrorGame 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
      (fun (_ : Fin 3) _ => 0) 0 (fun _ => (0 : ZMod 1))).succProbability = 0 ∧
    (pbsManyLUTLinCombDecodeErrorGame 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
      (fun (_ : Fin 2) _ => 7) 0 0 (0 : ZMod 4)).succProbability = 0 := by
  have hκ0 := succProbability_pbsManyLUTDecodeErrorGame_le (d := 4) (q := 1) (ℓ := 0) (ℓ_ks := 0)
    (n := 2) (κ := 0) (p := 4) 0 0 0 0 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
    (fun r => r.elim0) 0 (fun r => r.elim0) 0 0 0 0
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  have hκ0l := succProbability_pbsManyLUTLinCombDecodeErrorGame_le (d := 4) (q := 1) (ℓ := 0)
    (ℓ_ks := 0) (n := 2) (κ := 0) (p := 4) 0 0 0 0 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
    (fun r => r.elim0) Fin.elim0 Fin.elim0 0 (0 : ZMod 4) 0 0 0 0
    (fun _ ⟨r, _⟩ => r.elim0) (fun _ ⟨r, _⟩ => r.elim0) (fun _ ⟨r, _⟩ => r.elim0)
    (fun _ r => r.elim0) (fun _ r => r.elim0)
    (fun _ => ⟨fun r => r.elim0, by simp, by simp⟩)
    (fun _ ⟨r, _⟩ => r.elim0) (fun _ ⟨r, _⟩ => r.elim0) (fun _ ⟨r, _⟩ => r.elim0)
    (fun _ ⟨r, _⟩ => r.elim0) (fun _ ⟨r, _⟩ => r.elim0)
  have hp1 := succProbability_pbsManyLUTDecodeErrorGame_le (d := 4) (q := 1) (ℓ := 0) (ℓ_ks := 0)
    (n := 2) (κ := 3) (p := 1) 0 0 0 0 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
    (fun _ _ => 0) 0 (fun _ => (0 : ZMod 1)) 0 0 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hw0 := succProbability_pbsManyLUTLinCombDecodeErrorGame_le (d := 4) (q := 1) (ℓ := 0)
    (ℓ_ks := 0) (n := 2) (κ := 2) (p := 4) 0 0 0 0 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ ksk₁
    (fun _ _ => 7) 0 0 0 (0 : ZMod 4) 0 0 0 0
    (fun _ ⟨_, h⟩ => absurd rfl h) (fun _ ⟨_, h⟩ => absurd rfl h) (fun _ ⟨_, h⟩ => absurd rfl h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ => ⟨fun _ h => absurd rfl h, by simp, by simp⟩)
    (fun _ ⟨_, h⟩ => absurd rfl h) (fun _ ⟨_, h⟩ => absurd rfl h) (fun _ ⟨_, h⟩ => absurd rfl h)
    (fun _ ⟨_, h⟩ => absurd rfl h) (fun _ ⟨_, h⟩ => absurd rfl h)
  exact ⟨le_antisymm (by simpa using hκ0) zero_le, le_antisymm (by simpa using hκ0l) zero_le,
    le_antisymm (by simpa using hp1) zero_le, le_antisymm (by simpa using hw0) zero_le⟩

-- Witness W2b: `n = 0` boundary with `b_g = ℓ = b_ks = ℓ_ks = 0` (`hq_g`, `hq_ks`, `hksk` unused),
-- plus an active `p = 4 ≠ 1, κ = 2 ≠ 0, n = 2` instantiation of the unguarded `σ_bk = σ_ks = 0`
-- sub-Gaussian proxy (`HasSubgaussianMGF.fun_zero`, `-1 / 0 = 0`, bound `640`).
private example (sRLWE₀ : PMF (Negacyclic (ZMod (2 ^ 16)) 4))
    (bk₀ : PMF ((Fin 0 → Fin 0 → Negacyclic ℤ 4) × (Fin 0 → Fin 0 → Negacyclic ℤ 4)))
    (ksk₀ : PMF (Fin 4 → Fin 0 → ℤ)) :
    (pbsManyLUTDecodeErrorGame 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀
      (fun (_ : Fin 2) x => ((if x.val < 2 then (1 : ℤ) else -1) : ZMod (2 ^ 16)) *
        ((2 ^ 16 / 4 : ℕ) : ZMod (2 ^ 16))) 3 (fun _ => (3 : ZMod 4))).succProbability = 0 ∧
    (pbsManyLUTDecodeErrorGame 2 2 witMLSparseLaw witMLPolyLaw witMLBitLaw
      (bkErrLawOfCoeff (n := 2) (d := 8) (ℓ := 8) (fun _ : Unit => (0 : ℤ))
        (fun _ _ => PMF.pure ()))
      ((PMF.pi fun _ : Fin 8 × Fin 8 => PMF.pure ()).map
        fun _ (_ : Fin 8) (_ : Fin 8) => (0 : ℤ))
      witMLLUTs 6 (![3, 2] : Fin 2 → ZMod 4)).succProbability ≤ (640 : ℝ≥0) := by
  obtain ⟨hs, hin⟩ := witML_supp_tails
  have hn0 := succProbability_pbsManyLUTDecodeErrorGame_le (d := 4) (q := 2 ^ 16) (ℓ := 0)
    (ℓ_ks := 0) (n := 0) (κ := 2) (p := 4) 0 0 0 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0)
    bk₀ ksk₀
    (fun _ x => ((if x.val < 2 then (1 : ℤ) else -1) : ZMod (2 ^ 16)) *
      ((2 ^ 16 / 4 : ℕ) : ZMod (2 ^ 16))) 3 (fun _ => (3 : ZMod 4)) 0 0 0 0
    (fun _ _ => by decide) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ => by
      dsimp only [IsNegacyclicLUT]
      decide)
    (fun _ _ _ δ hδ => by
      have ⟨hlo, hhi⟩ := abs_le.mp hδ
      norm_num at hlo hhi
      have h1 : (-1 : ℤ) < δ := by exact_mod_cast (by linarith : (-1 : ℚ) < δ)
      have h2 : δ < 1 := by exact_mod_cast (by linarith : (δ : ℚ) < 1)
      have h0 : δ = 0 := by omega
      rw [h0]
      simp)
    (fun _ _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [show BitString.weight (Fin.elim0 : Fin 0 → Bool) = 0 by decide])
    (fun _ _ => by simp)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ _ i => i.elim0)
    (fun _ _ h => absurd rfl h)
  have hσ0 := succProbability_pbsManyLUTDecodeErrorGame_le_of_subgaussian
    (d := 8) (q := 2 ^ 16) (ℓ := 8) (ℓ_ks := 8) (n := 2) (κ := 2) (p := 4)
    2 2 1 1 0 0 witMLSparseLaw witMLPolyLaw witMLBitLaw
    (fun _ : Unit => (0 : ℤ)) (fun _ _ => PMF.pure ()) 0
    (fun _ : Unit => (0 : ℤ)) (fun _ => PMF.pure ()) 0
    witMLLUTs 6 (![3, 2] : Fin 2 → ZMod 4) 0 0
    (fun _ _ _ _ => by
      simpa only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] using
        (HasSubgaussianMGF.fun_zero (μ := (PMF.pure ()).toMeasure)))
    (fun _ _ _ _ => by
      simpa only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] using
        (HasSubgaussianMGF.fun_zero (μ := (PMF.pure ()).toMeasure)))
    (fun _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ r => witMLLUTs_neg r)
    (fun _ _ r _ hδ => witMLLUTs_flat r
      (by norm_num [show (6 : ZMod (2 * (8 / 2))).val = 6 by decide]) hδ)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => hs) (fun _ _ => hin)
  rw [ite_eq_left ⟨by decide, by decide⟩, ite_eq_left (by decide : (2 : ℕ) ≠ 0),
    zero_add, zero_add] at hσ0
  exact ⟨le_antisymm (by simpa using hn0) zero_le, hσ0.trans_eq (by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_zero, NNReal.coe_ofNat]
    norm_num)⟩

end Cslib.Crypto.RLWE.TFHE
