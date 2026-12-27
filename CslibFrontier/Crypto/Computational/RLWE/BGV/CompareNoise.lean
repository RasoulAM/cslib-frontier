/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Bounds for BGV Comparison

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` with secret-bound-free
probabilistic decoding-error games over scalar plaintexts `ZMod t` (embedded via
`algebraMap (ZMod t) (Negacyclic (ZMod t) d)`), benchmarking decryption directly against the true
semantic comparison predicates (`==`, centered `signZMod`, and half-range `<`), together with
prime-modulus tail-union bounds, independent sub-Gaussian coefficient tail specializations, and
exact `= 1` input-error-shift sharpness theorems for homomorphic equality (`bgvEq`), sign
(`bgvSign`), and half-range strict less-than (`bgvLt`) (background:
[BrakerskiGentryVaikuntanathan2014], [SmartVercauteren2014], [Hoeffding1963], [Vershynin2018]):

1. **Equality** (`bgvEqDecodeErrorGame`): samples an arbitrary secret `s ← secretLaw` in
   `Negacyclic (ZMod q) d`, a `t`-scaled relinearization key only when `3 ≤ t`, and two fresh
   encryptions of scalar plaintexts `x_a, x_b : ZMod t`, checking whether `BGV.decrypt t s` of
   `bgvEq` disagrees with `if x_a = x_b then 1 else 0`.
2. **Sign** (`signZMod`, `bgvSignDecodeErrorGame`): samples an arbitrary secret `s ← secretLaw`, a
   `t`-scaled relinearization key only when `5 ≤ t`, and a fresh encryption of scalar `x : ZMod t`,
   checking whether `BGV.decrypt t s` of `bgvSign` disagrees with
   `algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x)`.
3. **Strict half-range less-than** (`bgvLtDecodeErrorGame`): samples an arbitrary secret
   `s ← secretLaw`, a `t`-scaled relinearization key only when `3 ≤ t`, and two fresh encryptions
   of scalar plaintexts `x_a, x_b : ZMod t`, checking whether `BGV.decrypt t s` of `bgvLt`
   disagrees with `if x_a.val < x_b.val then 1 else 0`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` (deterministic
  `bgvEq`, `bgvSign`, `bgvLt` and secret-bound-free worst-case `ℓ_∞` noise bounds) and mirrors
  `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGSNoise.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/CompareNoise.lean`.
* Because `eqPoly t`, `signPoly t`, and `ltPoly t` rely on Fermat's Little Theorem over `ZMod t`,
  all correctness/tail theorems require `[Fact t.Prime]` (plus `Odd t` on `bgvSign*`, and
  half-range bounds `x_a.val, x_b.val ≤ (t - 1) / 2` on `bgvLt*`; at `t = 2`,
  `((2 : ZMod 2)⁻¹).valMinAbs = 0` makes `bgvLt 2` decrypt identically to `0`, matching `0 < 0`
  being `false` on the half-range `{0}`) and operate on scalar plaintexts `ZMod t` embedded across
  arbitrary ring degree `d` (covering `t = 2` and `t = 3` even when `X ^ d + 1` does not split
  completely over `ZMod t`). Witness W4 demonstrates that dropping primality (`t = 9`) or the
  half-range bound (`x_b = 4` at `t = 5`) yields `succProbability = 1` even under zero encryption
  noise.
* Because `bgv{Eq,Sign,Lt}Noise` carry no secret-key norm bound, `secretLaw` is an arbitrary `PMF`
  on `Negacyclic (ZMod q) d` and no secret tail is charged.
* Relinearization hypotheses (`hq_decomp`, `hksk`/`hsub_ksk`, `hksk_supp`) are guarded sharply:
  `3 ≤ t →` for `bgvEq` and `bgvLt` (with `d ≠ 0 →` on `_le*`), and `5 ≤ t →` for `bgvSign` (with
  `d ≠ 0 →` on `_le*`). On `bgvLt*`, `hdec` and input-noise hypotheses (`ha`/`hsub_a`/`ha_supp`,
  `hb`/`hsub_b`/`hb_supp`) are likewise guarded by `3 ≤ t →` since `bgvLt 2` decrypts to `0`
  unconditionally.
* Shift-sharpness theorems reuse `BGV.phase_encrypt_add_shift` with scalar shift
  `((q / t : ℕ) : ℤ) • (c • 1)` (`|c| ≤ 1`), tracking the exact wrap-around noise `+ q % t`.
* Sub-Gaussian theorems carry no positivity assumption on variance-proxy parameters `σ : ℝ≥0`.
* Computational security reductions, modulus switching, RNS variants, variance/central-limit noise
  analysis, and full-range comparison beyond `(t - 1) / 2` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.signZMod`: semantic centered sign on `ZMod t` (`0` at `0`, `1` on
  `[1, (t - 1) / 2]`, `-1` on `((t - 1) / 2, t)`).
* `Cslib.Crypto.RLWE.BGV.bgvEqDecodeErrorGame`: semantic decoding-error game for `bgvEq`.
* `Cslib.Crypto.RLWE.BGV.bgvSignDecodeErrorGame`: semantic decoding-error game for `bgvSign`.
* `Cslib.Crypto.RLWE.BGV.bgvLtDecodeErrorGame`: semantic decoding-error game for `bgvLt`.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvEqDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvEqDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvEqDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bgvEq`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvSignDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvSignDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvSignDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bgvSign`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvLtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvLtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvLtDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bgvLt`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1--36, 2014 (ITCS 2012).
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57--81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open scoped NNReal ENNReal

/-! ### 1. Semantic Sign and Private Conditional-RLK / Scalar-Shift Helpers -/

/-- Semantic centered sign on `ZMod t`: `0` at `0`, `1` on positive half-range
`1 ≤ x.val ≤ (t - 1) / 2`, and `-1` on negative half-range `(t - 1) / 2 < x.val`. -/
@[expose] def signZMod {t : ℕ} (x : ZMod t) : ZMod t :=
  if x = 0 then 0 else if x.val ≤ (t - 1) / 2 then 1 else -1

private theorem aeval_algebraMap_eq {d t : ℕ} (x : ZMod t) (p : Polynomial (ZMod t)) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x) p =
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (p.eval x) :=
  Polynomial.aeval_algebraMap_apply (Negacyclic (ZMod t) d) x p

private theorem abs_zsmul_one_coeffs_le {d : ℕ} {c : ℤ} (hc : |c| ≤ 1) (i : Fin d) :
    |(c • (1 : Negacyclic ℤ d)).coeffs i| ≤ 1 := by
  rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  simpa only [one_mul] using
    mul_le_mul hc (by simpa only [Int.cast_one] using Negacyclic.abs_one_coeffs_le i)
      (abs_nonneg _) zero_le_one

private theorem algebraMap_sub_shift_eq {d t q : ℕ} (x : ZMod t) (c : ℤ) :
    algebraMap (ZMod t) (Negacyclic (ZMod t) d) x -
      (q : ZMod t) • castPoly (q := t) (c • (1 : Negacyclic ℤ d)) =
    algebraMap (ZMod t) (Negacyclic (ZMod t) d) (x - (c : ZMod t) * (q : ZMod t)) := by
  have hcast : castPoly (q := t) (c • (1 : Negacyclic ℤ d)) =
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (c : ZMod t) := by
    rw [show castPoly (q := t) (c • (1 : Negacyclic ℤ d)) =
        (c : ZMod t) • castPoly (q := t) (1 : Negacyclic ℤ d) by
      simpa only [Int.coe_castRingHom] using mapPoly_smul (Int.castRingHom (ZMod t)) c 1,
      map_one, Algebra.algebraMap_eq_smul_one]
  rw [hcast, Algebra.smul_def, ← map_mul, mul_comm (q : ZMod t), ← map_sub]

private theorem algebraMap_ne_of_ne {d t : ℕ} (hd : d ≠ 0) {x y : ZMod t} (h : x ≠ y) :
    algebraMap (ZMod t) (Negacyclic (ZMod t) d) x ≠
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) y := fun heq => by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hc := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs i₀) heq
  simp only [Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
    Negacyclic.coeffs_one, i₀, ↓reduceIte, smul_eq_mul, mul_one] at hc
  exact h hc

private theorem ite_one_zero_ne_of_decide_ne {d t : ℕ} [Fact t.Prime] (hd : d ≠ 0)
    {P Q : Prop} [Decidable P] [Decidable Q] (hne : decide P ≠ decide Q) :
    (if P then (1 : Negacyclic (ZMod t) d) else 0) ≠ if Q then 1 else 0 := by
  have hscalar : (if P then (1 : ZMod t) else 0) ≠ if Q then 1 else 0 := by
    by_cases hP : P <;> by_cases hQ : Q
    · exact absurd (by simp [hP, hQ]) hne
    · simp [hP, hQ]
    · simp [hP, hQ]
    · exact absurd (by simp [hP, hQ]) hne
  simpa only [apply_ite (algebraMap (ZMod t) (Negacyclic (ZMod t) d)), map_one, map_zero] using
    algebraMap_ne_of_ne hd hscalar

private theorem toOuterMeasure_scaledRlkCond_bind_le {β : Type*} {d t q ℓ b B_ksk : ℕ} [NeZero q]
    (needRlk : Prop) [Decidable needRlk]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (rlkErrLaw : PMF (Negacyclic ℤ d))
    (ev : Set β) (δ_ksk err : ℝ≥0)
    (hksk : needRlk → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (cont : Negacyclic (ZMod q) d → KeySwitchKey d q ℓ → PMF β)
    (hcont : ∀ s rlk (e_rlk : Fin ℓ → Negacyclic ℤ d),
      (needRlk → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j) →
      (needRlk → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont s rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s =>
      (if needRlk then
        kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
      else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk => cont s rlk).toOuterMeasure ev ≤
      (((if needRlk then (ℓ : ℝ≥0) * δ_ksk else 0) + err : ℝ≥0) : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le secretLaw _ _ fun s => ?_
  by_cases hr : needRlk
  · simp only [hr, ↓reduceIte]
    exact toOuterMeasure_scaledKskLaw_bind_le t rlkErrLaw s (s ^ 2) (hksk hr) ev (cont s)
      fun rlk ⟨e_rlk, hk, hbd⟩ => hcont s rlk e_rlk (fun _ => hk) (fun _ => hbd)
  · simpa only [hr, ↓reduceIte, zero_add, PMF.pure_bind] using
      hcont s ⟨fun _ => ⟨0, 0⟩⟩ (fun _ => 0) (fun h => absurd h hr) (fun h => absurd h hr)

private theorem toOuterMeasure_bgvTwoInput_le {d t q ℓ b B_ksk B_a B_b : ℕ} [NeZero q]
    (needRlk : Prop) [Decidable needRlk]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (shiftA shiftB : Negacyclic ℤ d)
    (ev : Set Bool) (δ_ksk δ_a δ_b : ℝ≥0)
    (hksk : needRlk → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (ha : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (pred : Negacyclic (ZMod q) d → KeySwitchKey d q ℓ →
      Negacyclic (ZMod q) d → Negacyclic ℤ d →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → Bool)
    (hgood : ∀ s rlk (e_rlk : Fin ℓ → Negacyclic ℤ d) a_a e_a a_b e_b,
      (needRlk → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j) →
      (needRlk → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ i, |e_a.coeffs i| ≤ (B_a : ℤ)) →
      (∀ i, |e_b.coeffs i| ≤ (B_b : ℤ)) →
      pred s rlk a_a (e_a + shiftA) a_b (e_b + shiftB) ∉ ev) :
    (secretLaw.bind fun s =>
      (if needRlk then
        kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
      else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          (errALaw.map (· + shiftA)).bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              (errBLaw.map (· + shiftB)).map fun e_b =>
                pred s rlk a_a e_a a_b e_b).toOuterMeasure ev ≤
      (((δ_a + δ_b) + if needRlk then (ℓ : ℝ≥0) * δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  rw [add_comm]
  refine toOuterMeasure_scaledRlkCond_bind_le needRlk secretLaw rlkErrLaw ev δ_ksk (δ_a + δ_b)
    hksk _ fun s rlk e_rlk hk hbd => ?_
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine toOuterMeasure_encBind_le errALaw ev ha _ fun a_a e_a he_a => ?_
  exact toOuterMeasure_encMap_le errBLaw ev hb _ fun a_b e_b he_b =>
    hgood s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b

private theorem toOuterMeasure_twoInput_eq_zero {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (rlkLaw : Negacyclic (ZMod q) d → PMF (KeySwitchKey d q ℓ))
    (errALaw errBLaw : PMF (Negacyclic ℤ d))
    (pred : Negacyclic (ZMod q) d → KeySwitchKey d q ℓ →
      Negacyclic (ZMod q) d → Negacyclic ℤ d →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → Bool)
    (target : Bool)
    (hne : ∀ s rlk a_a e_a a_b e_b, pred s rlk a_a e_a a_b e_b ≠ target) :
    (secretLaw.bind fun s =>
      (rlkLaw s).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          errALaw.bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              errBLaw.map fun e_b =>
                pred s rlk a_a e_a a_b e_b).toOuterMeasure {target} = 0 :=
  le_antisymm (by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun e_b => pred s rlk a_a e_a a_b e_b) ⁻¹' {target} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e_b he => hne s rlk a_a e_a a_b e_b he
    rw [hpre, MeasureTheory.measure_empty]) zero_le

/-! ### 2. Homomorphic Equality (`bgvEq`) -/

/-- Semantic probabilistic decoding-error game for `bgvEq` on scalar plaintexts `x_a, x_b : ZMod t`:
samples an arbitrary secret `s ← secretLaw`, a `t`-scaled relinearization key only when `3 ≤ t`
(passing the zero key otherwise), and two fresh encryptions of
`algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a` and `x_b`, checking whether
`decrypt t s (bgvEq t b ℓ rlk ct_a ct_b)` disagrees with `if x_a = x_b then 1 else 0`. -/
@[expose] noncomputable def bgvEqDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x_a x_b : ZMod t) : Game :=
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  let out : Negacyclic (ZMod t) d := if x_a = x_b then 1 else 0
  secretLaw.bind fun s =>
    (if 3 ≤ t then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
        errALaw.bind fun e_a =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
            errBLaw.map fun e_b =>
              decide (decrypt t s
                (bgvEq t b ℓ rlk (encrypt t s a_a e_a m_a)
                  (encrypt t s a_b e_b m_b)) ≠ out)

private theorem aeval_eqPoly_algebraMap {d t : ℕ} [Fact t.Prime] (x_a x_b : ZMod t) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a -
        algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b) (eqPoly t) =
      if x_a = x_b then 1 else 0 := by
  rw [← map_sub, aeval_algebraMap_eq, eval_eqPoly_sub,
    apply_ite (algebraMap (ZMod t) (Negacyclic (ZMod t) d)), map_one, map_zero]

/-- Secret-bound-free tail-union bound for `bgvEqDecodeErrorGame` over prime `ZMod t`: returns `0`
at `d = 0`, and drops `ℓ * δ_ksk` when `t < 3` (i.e. `t = 2`). -/
theorem succProbability_bgvEqDecodeErrorGame_le {d t q : ℕ} [Fact t.Prime] [NeZero q]
    (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x_a x_b : ZMod t)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 →
      2 * bgvEqNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q)
    (δ_a δ_b δ_ksk : ℝ≥0)
    (ha : d ≠ 0 →
      errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : d ≠ 0 →
      errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hksk : d ≠ 0 → 3 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvEqDecodeErrorGame q b ℓ secretLaw errALaw errBLaw rlkErrLaw x_a x_b).succProbability ≤
      if d = 0 then 0
      else δ_a + δ_b + if 3 ≤ t then (ℓ : ℝ≥0) * δ_ksk else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    rw [ENNReal.coe_zero]
    unfold bgvEqDecodeErrorGame
    refine (toOuterMeasure_twoInput_eq_zero secretLaw _ errALaw errBLaw _ true
      fun s rlk a_a e_a a_b e_b => ?_).le
    rw [ne_eq, decide_eq_true_eq, not_not]
    exact Negacyclic.ext (funext fun i => i.elim0)
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  simp only [hd0, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvEqDecodeErrorGame, show (fun x : Negacyclic ℤ d => x) = id from rfl,
    PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw 0 0 {true}
      δ_ksk δ_a δ_b (hksk hd0) (ha hd0) (hb hd0)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvEq t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        if x_a = x_b then 1 else 0))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        have hok := bgvEq_decrypt_correct b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) s rlk
          e_rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b) m_a m_b
          (fun _ _ => ⟨_, phase_encrypt t s a_a e_a m_a,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_a he_a i⟩)
          (fun _ _ => ⟨_, phase_encrypt t s a_b e_b m_b,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_b he_b i⟩)
          (fun _ => hq_decomp hd0) (fun _ => hk) (fun _ => hbd) (fun _ _ => hdec hd0)
        rw [aeval_eqPoly_algebraMap] at hok
        simp [hok]

/-- Independent sub-Gaussian tail specialization of `succProbability_bgvEqDecodeErrorGame_le`
for an arbitrary `secretLaw`, with distinct finite coordinate carriers and unguarded variance
proxies `σ_a, σ_b, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvEqDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [Fact t.Prime] [NeZero q] {Ω_a Ω_b Ω_ksk : Type*}
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_a B_b : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_a : Ω_a → ℤ) (μ_a : Fin d → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_a : d ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : d ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_ksk : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (x_a x_b : ZMod t)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 →
      2 * bgvEqNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q) :
    (bgvEqDecodeErrorGame q b ℓ secretLaw
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      x_a x_b).succProbability ≤
      if d = 0 then 0
      else
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        if 3 ≤ t then
          (ℓ : ℝ≥0) * Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
        else 0 :=
  succProbability_bgvEqDecodeErrorGame_le b ℓ B_ksk B_a B_b secretLaw _ _ _ x_a x_b
    hq_decomp hdec _ _ _
    (fun hd => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hd))
    (fun hd => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hd))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht3))

/-- Exact `= 1` input-error-shift sharpness for `bgvEqDecodeErrorGame`: shifting `errALaw` by
`((q / t : ℕ) : ℤ) • (c • 1)` (with `|c| ≤ 1`) whenever
`decide (x_a - c * (q : ZMod t) = x_b) ≠ decide (x_a = x_b)` (which automatically requires
`Nat.Coprime t q`) forces semantic equality decoding failure on every supported draw via
`BGV.phase_encrypt_add_shift`, tracking wrap-around noise `+ q % t`. -/
theorem succProbability_bgvEqDecodeErrorGame_shift_eq_one {d t q : ℕ} [Fact t.Prime] [NeZero q]
    (hd : d ≠ 0) (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x_a x_b : ZMod t) (c : ℤ) (hc : |c| ≤ 1)
    (hne : decide (x_a - (c : ZMod t) * (q : ZMod t) = x_b) ≠ decide (x_a = x_b))
    (hq_decomp : 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvEqNoise d t b ℓ B_ksk (t / 2 + t * B_a + q % t) (t / 2 + t * B_b) < q)
    (ha_supp : ∀ e ∈ errALaw.support, ∀ i, |e.coeffs i| ≤ (B_a : ℤ))
    (hb_supp : ∀ e ∈ errBLaw.support, ∀ i, |e.coeffs i| ≤ (B_b : ℤ))
    (hksk_supp : 3 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d))
    (bgvEqDecodeErrorGame q b ℓ secretLaw (errALaw.map (· + e_shift)) errBLaw rlkErrLaw
      x_a x_b).succProbability = 1 := by
  intro e_shift
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  have hout_ne := ite_one_zero_ne_of_decide_ne (t := t) hd hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvEqDecodeErrorGame, show (fun x : Negacyclic ℤ d => x) = id from rfl,
    PMF.map_id, add_zero, mul_zero, ite_self, ENNReal.coe_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw e_shift 0 {false}
      0 0 0
      (fun ht3 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht3))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp ha_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hb_supp)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvEq t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        if x_a = x_b then 1 else 0))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        obtain ⟨hph_a, hm_a, hv_a⟩ :=
          phase_encrypt_add_shift s a_a e_a (c • 1) he_a (abs_zsmul_one_coeffs_le hc) m_a
        rw [algebraMap_sub_shift_eq] at hm_a
        have hok := bgvEq_decrypt_correct b ℓ B_ksk (t / 2 + t * B_a + q % t) (t / 2 + t * B_b)
          s rlk e_rlk (encrypt t s a_a (e_a + e_shift) m_a) (encrypt t s a_b e_b m_b)
          (algebraMap (ZMod t) _ (x_a - (c : ZMod t) * (q : ZMod t))) m_b
          (fun _ _ => ⟨_, hph_a, hm_a, hv_a⟩)
          (fun _ _ => ⟨_, phase_encrypt t s a_b e_b m_b,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_b he_b i⟩)
          (fun _ => hq_decomp) (fun _ => hk) (fun _ => hbd) (fun _ _ => hdec)
        rw [aeval_eqPoly_algebraMap] at hok
        simp [hok, hout_ne]

/-! ### 3. Homomorphic Sign (`bgvSign`) -/

/-- Semantic probabilistic decoding-error game for `bgvSign` on scalar plaintext `x : ZMod t`:
samples an arbitrary secret `s ← secretLaw`, a `t`-scaled relinearization key only when `5 ≤ t`
(passing the zero key otherwise), and a fresh encryption of
`algebraMap (ZMod t) (Negacyclic (ZMod t) d) x`, checking whether
`decrypt t s (bgvSign t b ℓ rlk ct)` disagrees with
`algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x)`. -/
@[expose] noncomputable def bgvSignDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x : ZMod t) : Game :=
  let m := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x
  let out := algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x)
  secretLaw.bind fun s =>
    (if 5 ≤ t then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        inErrLaw.map fun e_in =>
          decide (decrypt t s (bgvSign t b ℓ rlk (encrypt t s a e_in m)) ≠ out)

private theorem aeval_signPoly_algebraMap {d t : ℕ} [Fact t.Prime] (ht : Odd t) (x : ZMod t) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x) (signPoly t) =
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x) := by
  have ht2 : t ≠ 2 := fun h => by
    subst h
    exact absurd ht (by decide)
  rw [aeval_algebraMap_eq, eval_signPoly_eq_ite ht2, signZMod]

private theorem toOuterMeasure_bgvSign_le {d t q : ℕ} [Fact t.Prime] [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_in : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x x' : ZMod t) (shift : Negacyclic ℤ d) (B_eff : ℕ)
    (hshift : ∀ (s a : Negacyclic (ZMod q) d) (e_in : Negacyclic ℤ d),
      (∀ i, |e_in.coeffs i| ≤ (B_in : ℤ)) →
      ∃ v : Negacyclic ℤ d,
        (encrypt t s a (e_in + shift)
          (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x)).phase s = castPoly v ∧
        castPoly (q := t) v = algebraMap (ZMod t) (Negacyclic (ZMod t) d) x' ∧
        ∀ i : Fin d, |v.coeffs i| ≤ (B_eff : ℤ))
    (hq_decomp : 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvSignNoise d t b ℓ B_ksk B_eff < q)
    (ev : Set Bool) (δ_in δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : 5 ≤ t → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hev : decide (algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x') ≠
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (signZMod x)) ∉ ev) :
    (bgvSignDecodeErrorGame q b ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw
      x).toOuterMeasure ev ≤
      ((δ_in + if 5 ≤ t then (ℓ : ℝ≥0) * δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  unfold bgvSignDecodeErrorGame
  rw [add_comm]
  refine toOuterMeasure_scaledRlkCond_bind_le (5 ≤ t) secretLaw rlkErrLaw ev δ_ksk δ_in hksk _
    fun s rlk e_rlk hk hbd => ?_
  simp only [PMF.map_comp, Function.comp_def]
  exact toOuterMeasure_encMap_le inErrLaw ev hin _ fun a e_in he_in => by
    have hok := bgvSign_decrypt_correct ht b ℓ B_ksk B_eff s rlk e_rlk
      (encrypt t s a (e_in + shift) (algebraMap (ZMod t) _ x)) (algebraMap (ZMod t) _ x')
      (fun _ _ => hshift s a e_in he_in)
      (fun _ => hq_decomp) (fun _ => hk) (fun _ => hbd) (fun _ _ => hdec)
    rw [aeval_signPoly_algebraMap ht] at hok
    simpa only [hok] using hev

/-- Secret-bound-free tail-union bound for `bgvSignDecodeErrorGame`: for odd prime `t`, returns `0`
at `d = 0` and drops `ℓ * δ_ksk` when `t < 5` (i.e. `t = 3`). -/
theorem succProbability_bgvSignDecodeErrorGame_le {d t q : ℕ} [Fact t.Prime] [NeZero q]
    (ht : Odd t) (b ℓ B_ksk B_in : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x : ZMod t)
    (hq_decomp : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 * bgvSignNoise d t b ℓ B_ksk (t / 2 + t * B_in) < q)
    (δ_in δ_ksk : ℝ≥0)
    (hin : d ≠ 0 →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : d ≠ 0 → 5 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvSignDecodeErrorGame q b ℓ secretLaw inErrLaw rlkErrLaw x).succProbability ≤
      if d = 0 then 0
      else δ_in + if 5 ≤ t then (ℓ : ℝ≥0) * δ_ksk else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte, ENNReal.coe_zero, bgvSignDecodeErrorGame]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun e_in => decide (decrypt t s (bgvSign t b ℓ rlk
        (encrypt t s a e_in (algebraMap (ZMod t) (Negacyclic (ZMod t) 0) x))) ≠
        algebraMap (ZMod t) (Negacyclic (ZMod t) 0) (signZMod x))) ⁻¹' {true} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e_in he => by
        have hok : decrypt t s (bgvSign t b ℓ rlk
            (encrypt t s a e_in (algebraMap (ZMod t) (Negacyclic (ZMod t) 0) x))) =
            algebraMap (ZMod t) (Negacyclic (ZMod t) 0) (signZMod x) :=
          Negacyclic.ext (funext fun i => i.elim0)
        simp [hok] at he
    rw [hpre, MeasureTheory.measure_empty]
  simp only [hd0, ↓reduceIte]
  simpa only [show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvSign_le ht b ℓ B_ksk B_in secretLaw inErrLaw rlkErrLaw x x 0
      (t / 2 + t * B_in) (fun s a e_in he_in =>
        ⟨_, by simpa only [add_zero] using phase_encrypt t s a e_in _,
          by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
          fun i => abs_encrypt_phase_le _ he_in i⟩)
      (hq_decomp hd0) (hdec hd0) {true} δ_in δ_ksk (hin hd0) (hksk hd0) (by simp)

/-- Independent sub-Gaussian tail specialization of `succProbability_bgvSignDecodeErrorGame_le`
for an arbitrary `secretLaw`, with distinct finite coordinate carriers and unguarded variance
proxies `σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvSignDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [Fact t.Prime] [NeZero q] (ht : Odd t) {Ω_in Ω_ksk : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_in : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_in : Ω_in → ℤ) (μ_in : Fin d → PMF Ω_in) (σ_in : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_in : d ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_ksk : d ≠ 0 → 5 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (x : ZMod t)
    (hq_decomp : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 * bgvSignNoise d t b ℓ B_ksk (t / 2 + t * B_in) < q) :
    (bgvSignDecodeErrorGame q b ℓ secretLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      x).succProbability ≤
      if d = 0 then 0
      else
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
        + if 5 ≤ t then
            (ℓ : ℝ≥0) * Real.toNNReal
              ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
          else 0 :=
  succProbability_bgvSignDecodeErrorGame_le ht b ℓ B_ksk B_in secretLaw _ _ x hq_decomp hdec _ _
    (fun hd => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hd))
    (fun hd ht5 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht5))

/-- Exact `= 1` input-error-shift sharpness for `bgvSignDecodeErrorGame`: shifting `inErrLaw` by
`((q / t : ℕ) : ℤ) • (c • 1)` (with `|c| ≤ 1`) whenever
`signZMod (x - c * (q : ZMod t)) ≠ signZMod x` forces semantic sign decoding failure on every
supported draw via `BGV.phase_encrypt_add_shift`, tracking wrap-around noise `+ q % t`. -/
theorem succProbability_bgvSignDecodeErrorGame_shift_eq_one {d t q : ℕ} [Fact t.Prime] [NeZero q]
    (ht : Odd t) (hd : d ≠ 0) (b ℓ B_ksk B_in : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x : ZMod t) (c : ℤ) (hc : |c| ≤ 1)
    (hne : signZMod (x - (c : ZMod t) * (q : ZMod t)) ≠ signZMod x)
    (hq_decomp : 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvSignNoise d t b ℓ B_ksk (t / 2 + t * B_in + q % t) < q)
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
    (hksk_supp : 5 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d))
    (bgvSignDecodeErrorGame q b ℓ secretLaw (inErrLaw.map (· + e_shift)) rlkErrLaw
      x).succProbability = 1 := by
  intro e_shift
  have hout_ne := algebraMap_ne_of_ne hd hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [mul_zero, ite_self, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_bgvSign_le ht b ℓ B_ksk B_in secretLaw inErrLaw rlkErrLaw x
      (x - (c : ZMod t) * (q : ZMod t)) e_shift (t / 2 + t * B_in + q % t)
      (fun s a e_in he_in => by
        obtain ⟨hph, hm, hv⟩ :=
          phase_encrypt_add_shift s a e_in (c • 1) he_in (abs_zsmul_one_coeffs_le hc)
            (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x)
        rw [algebraMap_sub_shift_eq] at hm
        exact ⟨_, hph, hm, hv⟩)
      hq_decomp hdec {false} 0 0
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp)
      (fun ht5 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht5))
      (by simp [hout_ne])

/-! ### 4. Homomorphic Less-Than (`bgvLt`) -/

/-- Semantic probabilistic decoding-error game for `bgvLt` on scalar plaintexts `x_a, x_b : ZMod t`:
samples an arbitrary secret `s ← secretLaw`, a `t`-scaled relinearization key only when `3 ≤ t`
(passing the zero key otherwise), and two fresh encryptions of
`algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a` and `x_b`, checking whether
`decrypt t s (bgvLt t b ℓ rlk ct_a ct_b)` disagrees with `if x_a.val < x_b.val then 1 else 0`. -/
@[expose] noncomputable def bgvLtDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x_a x_b : ZMod t) : Game :=
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  let out : Negacyclic (ZMod t) d := if x_a.val < x_b.val then 1 else 0
  secretLaw.bind fun s =>
    (if 3 ≤ t then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
        errALaw.bind fun e_a =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
            errBLaw.map fun e_b =>
              decide (decrypt t s
                (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a)
                  (encrypt t s a_b e_b m_b)) ≠ out)

private theorem decrypt_bgvLt_two {d q ℓ : ℕ} (b : ℕ) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q ℓ) (ct_a ct_b : Ciphertext d q) :
    decrypt 2 s (bgvLt 2 b ℓ rlk ct_a ct_b) = 0 := by
  have hz : ((2 : ZMod 2)⁻¹).valMinAbs = 0 := by
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, ZMod.inv_zero, ZMod.valMinAbs_zero]
  have hph : (bgvLt 2 b ℓ rlk ct_a ct_b).phase s = 0 := by
    rw [bgvLt, hz, bgvScalarMul, materializeCiphertext_eq, Ciphertext.phase_smul, Int.cast_zero,
      zero_smul]
  have hc : centerLiftPoly (0 : Negacyclic (ZMod q) d) = 0 := by
    ext i
    simp [centerLiftPoly]
  rw [decrypt, hph, hc, map_zero]

private theorem aeval_ltPoly_algebraMap {d t : ℕ} [Fact t.Prime] {x_a x_b : ZMod t}
    (ha : x_a.val ≤ (t - 1) / 2) (hb : x_b.val ≤ (t - 1) / 2) :
    Polynomial.aeval (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b -
        algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a) (ltPoly t) =
      if x_a.val < x_b.val then 1 else 0 := by
  rw [← map_sub, aeval_algebraMap_eq, eval_ltPoly_sub_eq_ite ha hb,
    apply_ite (algebraMap (ZMod t) (Negacyclic (ZMod t) d)), map_one, map_zero]

/-- Secret-bound-free tail-union bound for `bgvLtDecodeErrorGame` over prime `ZMod t`: for
half-range scalars `x_a.val, x_b.val ≤ (t - 1) / 2`, returns `0` when `d = 0 ∨ t = 2` and
otherwise bounds failure by `δ_a + δ_b + ℓ * δ_ksk`. -/
theorem succProbability_bgvLtDecodeErrorGame_le {d t q : ℕ} [Fact t.Prime] [NeZero q]
    (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x_a x_b : ZMod t)
    (ha_range : d ≠ 0 → x_a.val ≤ (t - 1) / 2)
    (hb_range : d ≠ 0 → x_b.val ≤ (t - 1) / 2)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t →
      2 * bgvLtNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q)
    (δ_a δ_b δ_ksk : ℝ≥0)
    (ha : d ≠ 0 → 3 ≤ t →
      errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : d ≠ 0 → 3 ≤ t →
      errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hksk : d ≠ 0 → 3 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvLtDecodeErrorGame q b ℓ secretLaw errALaw errBLaw rlkErrLaw x_a x_b).succProbability ≤
      if d = 0 ∨ t = 2 then 0
      else δ_a + δ_b + (ℓ : ℝ≥0) * δ_ksk := by
  by_cases hdeg : d = 0 ∨ t = 2
  · simp only [hdeg, ↓reduceIte]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    rw [ENNReal.coe_zero]
    unfold bgvLtDecodeErrorGame
    refine (toOuterMeasure_twoInput_eq_zero secretLaw _ errALaw errBLaw _ true
      fun s rlk a_a e_a a_b e_b => ?_).le
    rw [ne_eq, decide_eq_true_eq, not_not]
    by_cases hd0 : d = 0
    · subst hd0
      exact Negacyclic.ext (funext fun i => i.elim0)
    · rcases hdeg with h | rfl
      · exact absurd h hd0
      have hb0 : x_b.val = 0 := by
        have := hb_range hd0
        omega
      rw [decrypt_bgvLt_two, hb0, ite_eq_right (Nat.not_lt_zero _)]
  have hd0 : d ≠ 0 := fun h => hdeg (Or.inl h)
  have ht2 : t ≠ 2 := fun h => hdeg (Or.inr h)
  have hp : t.Prime := Fact.out
  have ht : Odd t := hp.odd_of_ne_two ht2
  have ht3 : 3 ≤ t := by
    have := hp.two_le
    omega
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvLtDecodeErrorGame, ht3, ↓reduceIte,
    show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw 0 0 {true}
      δ_ksk δ_a δ_b (hksk hd0) (ha hd0 ht3) (hb hd0 ht3)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        if x_a.val < x_b.val then 1 else 0))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        have hok := bgvLt_decrypt_correct ht b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) s rlk
          e_rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b) m_a m_b
          (fun _ _ => ⟨_, phase_encrypt t s a_a e_a m_a,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_a he_a i⟩)
          (fun _ _ => ⟨_, phase_encrypt t s a_b e_b m_b,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_b he_b i⟩)
          (fun _ => hq_decomp hd0) (fun _ => hk) (fun _ => hbd) (fun _ => hdec hd0)
        rw [aeval_ltPoly_algebraMap (ha_range hd0) (hb_range hd0)] at hok
        simp [hok]

/-- Independent sub-Gaussian tail specialization of `succProbability_bgvLtDecodeErrorGame_le`
for an arbitrary `secretLaw`, with distinct finite coordinate carriers and unguarded variance
proxies `σ_a, σ_b, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvLtDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [Fact t.Prime] [NeZero q] {Ω_a Ω_b Ω_ksk : Type*}
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_a B_b : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_a : Ω_a → ℤ) (μ_a : Fin d → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_a : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_ksk : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (x_a x_b : ZMod t)
    (ha_range : d ≠ 0 → x_a.val ≤ (t - 1) / 2)
    (hb_range : d ≠ 0 → x_b.val ≤ (t - 1) / 2)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t →
      2 * bgvLtNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q) :
    (bgvLtDecodeErrorGame q b ℓ secretLaw
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      x_a x_b).succProbability ≤
      if d = 0 ∨ t = 2 then 0
      else
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        (ℓ : ℝ≥0) * Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_bgvLtDecodeErrorGame_le b ℓ B_ksk B_a B_b secretLaw _ _ _ x_a x_b
    ha_range hb_range hq_decomp hdec _ _ _
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hd ht3))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hd ht3))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht3))

/-- Exact `= 1` input-error-shift sharpness for `bgvLtDecodeErrorGame`: shifting `errBLaw` by
`((q / t : ℕ) : ℤ) • (c • 1)` (with `|c| ≤ 1`) whenever `x_a` and `x_b' = x_b - c * (q : ZMod t)`
lie in the half-range `[0, (t - 1) / 2]` and `decide (x_a.val < x_b'.val) ≠
decide (x_a.val < x_b.val)` forces semantic `<` decoding failure on every supported draw (via
`BGV.phase_encrypt_add_shift` tracking wrap-around noise `+ q % t` for `3 ≤ t`, and via
`((2 : ZMod 2)⁻¹).valMinAbs = 0` at `t = 2`). -/
theorem succProbability_bgvLtDecodeErrorGame_shift_eq_one {d t q : ℕ} [Fact t.Prime] [NeZero q]
    (hd : d ≠ 0) (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (x_a x_b : ZMod t) (c : ℤ) (hc : |c| ≤ 1)
    (ha_range : x_a.val ≤ (t - 1) / 2)
    (hb'_range : (x_b - (c : ZMod t) * (q : ZMod t)).val ≤ (t - 1) / 2)
    (hne : decide (x_a.val < (x_b - (c : ZMod t) * (q : ZMod t)).val) ≠
      decide (x_a.val < x_b.val))
    (hq_decomp : 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 3 ≤ t → 2 * bgvLtNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b + q % t) < q)
    (ha_supp : 3 ≤ t → ∀ e ∈ errALaw.support, ∀ i, |e.coeffs i| ≤ (B_a : ℤ))
    (hb_supp : 3 ≤ t → ∀ e ∈ errBLaw.support, ∀ i, |e.coeffs i| ≤ (B_b : ℤ))
    (hksk_supp : 3 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d))
    (bgvLtDecodeErrorGame q b ℓ secretLaw errALaw (errBLaw.map (· + e_shift)) rlkErrLaw
      x_a x_b).succProbability = 1 := by
  intro e_shift
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  have hout_ne := ite_one_zero_ne_of_decide_ne (t := t) hd hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  by_cases ht2 : t = 2
  · subst ht2
    have hb'0 : (x_b - (c : ZMod 2) * (q : ZMod 2)).val = 0 := by omega
    rw [hb'0, ite_eq_right (Nat.not_lt_zero _)] at hout_ne
    unfold bgvLtDecodeErrorGame
    exact (toOuterMeasure_twoInput_eq_zero secretLaw _ errALaw (errBLaw.map (· + e_shift)) _ false
      fun s rlk a_a e_a a_b e_b => by simp [decrypt_bgvLt_two, hout_ne]).le
  have hp : t.Prime := Fact.out
  have ht : Odd t := hp.odd_of_ne_two ht2
  have ht3 : 3 ≤ t := by
    have := hp.two_le
    omega
  simpa only [bgvLtDecodeErrorGame, ht3, ↓reduceIte,
    show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, mul_zero,
    ENNReal.coe_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw 0 e_shift {false}
      0 0 0
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht3))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (ha_supp ht3))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hb_supp ht3))
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        if x_a.val < x_b.val then 1 else 0))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        obtain ⟨hph_b, hm_b, hv_b⟩ :=
          phase_encrypt_add_shift s a_b e_b (c • 1) he_b (abs_zsmul_one_coeffs_le hc) m_b
        rw [algebraMap_sub_shift_eq] at hm_b
        have hok := bgvLt_decrypt_correct ht b ℓ B_ksk (t / 2 + t * B_a)
          (t / 2 + t * B_b + q % t) s rlk e_rlk (encrypt t s a_a e_a m_a)
          (encrypt t s a_b (e_b + e_shift) m_b) m_a
          (algebraMap (ZMod t) _ (x_b - (c : ZMod t) * (q : ZMod t)))
          (fun _ _ => ⟨_, phase_encrypt t s a_a e_a m_a,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_a he_a i⟩)
          (fun _ _ => ⟨_, hph_b, hm_b, hv_b⟩)
          (fun _ => hq_decomp) (fun _ => hk) (fun _ => hbd) (fun _ => hdec)
        rw [aeval_ltPoly_algebraMap ha_range hb'_range] at hok
        simp [hok, hout_ne]

/-! ### 5. Non-Degenerate and Boundary Witnesses -/

private def bgvCmpCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def bgvCmpCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => bgvCmpCoin (ω i)

private theorem bgvCmpCoinLaw_supp {p : Negacyclic ℤ 2} (hp : p ∈ bgvCmpCoinLaw.support)
    (i : Fin 2) : |p.coeffs i| ≤ (5 : ℤ) := by
  rw [bgvCmpCoinLaw, PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, bgvCmpCoin]

private theorem bgvCmp_sg_le :
    Real.toNNReal
      (((2 : ℕ) : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) ≤
      1 / 100 := by
  have hexp : Real.exp (-(18 : ℝ)) ≤ 1 / 400 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  refine NNReal.coe_le_coe.mp ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp ⊢
  linarith

private theorem bgvCmp_pow4_le {B : ℕ} (hB : B ≤ 58) :
    bgvPowNoise 2 5 1 30 5 B 4 ≤ 140000000 := by
  have h2 : 2 * B * B + 1500 ≤ 8228 := by nlinarith
  have hsq : (2 * B * B + 1500) * (2 * B * B + 1500) ≤ 8228 * 8228 := Nat.mul_le_mul h2 h2
  rw [bgvPowNoise]
  norm_num [bgvPowNoise]
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 hsq).trans (by norm_num)

private theorem bgvCmp_sign_le {B : ℕ} (hB : B ≤ 58) :
    bgvSignNoise 2 5 1 30 5 B ≤ 1000000 := by
  have h2 : 2 * B * B + 1500 ≤ 8228 := by nlinarith
  have h3 : bgvPowNoise 2 5 1 30 5 B 3 ≤ 960000 := by
    rw [bgvPowNoise]
    norm_num [bgvPowNoise]
    nlinarith
  simp only [bgvSignNoise, bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, show signPolyCoeff 5 0 = 2 by decide, show signPolyCoeff 5 1 = 4 by decide,
    (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0), ↓reduceIte,
    show (2 : ZMod 5).valMinAbs = 2 by decide, show (4 : ZMod 5).valMinAbs = -1 by decide,
    bgvPowNoise.eq_2]
  change 0 + 2 * B + 1 * bgvPowNoise 2 5 1 30 5 B 3 ≤ 1000000
  omega

private theorem bgvCmp_eq_hdec {B_a B_b : ℕ} (hsum : B_a + B_b ≤ 58) :
    2 * bgvEqNoise 2 5 1 30 5 B_a B_b < 2 ^ 30 := by
  have h := bgvCmp_pow4_le hsum
  simp only [bgvEqNoise, Nat.reduceSub] at h ⊢
  omega

private theorem bgvCmp_lt_hdec {B_a B_b : ℕ} (hsum : B_b + B_a ≤ 58) :
    2 * bgvLtNoise 2 5 1 30 5 B_a B_b < 2 ^ 30 := by
  have hsg := bgvCmp_sign_le hsum
  have hp4 := bgvCmp_pow4_le hsum
  have hinv : ((2 : ZMod 5)⁻¹).valMinAbs.natAbs = 2 := by
    rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
    decide
  simp only [bgvLtNoise, hinv, Nat.reduceSub]
  omega

-- W1a: Non-degenerate `bgvEq` at `d = 2, t = 5, q = 2 ^ 30` (`q % 5 = 4`), `b = 1, ℓ = 30`,
-- fair `±1` coin error laws, arbitrary `secretLaw`: `< 1` sub-Gaussian bound and exact `= 1`
-- shift failure (`c = 1`).
private example (secretLaw : PMF (Negacyclic (ZMod (2 ^ 30)) 2)) :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 30 / 5 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (bgvEqDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw
      bgvCmpCoinLaw 1 1).succProbability < 1 ∧
      (bgvEqDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw (bgvCmpCoinLaw.map (· + e_shift))
        bgvCmpCoinLaw bgvCmpCoinLaw 1 1).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro e_shift
  have hlt := succProbability_bgvEqDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 30) 1 30 5 5 5 secretLaw
    bgvCmpCoin _ 1 bgvCmpCoin _ 1 bgvCmpCoin _ 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 1 1
    (fun _ _ => by decide) (fun _ => bgvCmp_eq_hdec (by decide))
  have hsg := bgvCmp_sg_le
  refine ⟨hlt.trans_lt (by
      simp only [show ¬ (2 = 0) by decide, show 3 ≤ 5 by decide, ↓reduceIte]
      calc _ ≤ (1 / 100 : ℝ≥0) + 1 / 100 + (30 : ℝ≥0) * (1 / 100) :=
            add_le_add (add_le_add hsg hsg) (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bgvEqDecodeErrorGame_shift_eq_one (by decide) 1 30 5 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw bgvCmpCoinLaw 1 1 1 (by decide) (by decide)
      (fun _ => by decide) (bgvCmp_eq_hdec (by decide))
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ h => bgvCmpCoinLaw_supp h)
      (fun _ _ h => bgvCmpCoinLaw_supp h)⟩

-- W1b: Non-degenerate `bgvSign` and `bgvLt` at `d = 2, t = 5, q = 2 ^ 30` (`q % 5 = 4`),
-- `b = 1, ℓ = 30`, fair `±1` coin error laws, arbitrary `secretLaw`: `< 1` sub-Gaussian bounds
-- and exact `= 1` shift failures (`c = 1`).
private example (secretLaw : PMF (Negacyclic (ZMod (2 ^ 30)) 2)) :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 30 / 5 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (bgvSignDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw
      0).succProbability < 1 ∧
      (bgvSignDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw (bgvCmpCoinLaw.map (· + e_shift))
        bgvCmpCoinLaw 0).succProbability = 1 ∧
      (bgvLtDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw
        bgvCmpCoinLaw 1 1).succProbability < 1 ∧
      (bgvLtDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw
        (bgvCmpCoinLaw.map (· + e_shift)) bgvCmpCoinLaw 1 1).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  intro e_shift
  have hsgn_lt := succProbability_bgvSignDecodeErrorGame_le_of_subgaussian
    (d := 2) (q := 2 ^ 30) hodd 1 30 5 5 secretLaw
    bgvCmpCoin _ 1 bgvCmpCoin _ 1
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0
    (fun _ _ => by decide) (fun _ => by
      have h := bgvCmp_sign_le (B := 5 / 2 + 5 * 5) (by decide)
      omega)
  have hlt_lt := succProbability_bgvLtDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 30) 1 30 5 5 5 secretLaw
    bgvCmpCoin _ 1 bgvCmpCoin _ 1 bgvCmpCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 1 1
    (fun _ => by decide) (fun _ => by decide)
    (fun _ _ => by decide) (fun _ _ => bgvCmp_lt_hdec (by decide))
  have hsgn_hdec : 2 * bgvSignNoise 2 5 1 30 5 (5 / 2 + 5 * 5 + 2 ^ 30 % 5) < 2 ^ 30 := by
    have h := bgvCmp_sign_le (B := 5 / 2 + 5 * 5 + 2 ^ 30 % 5) (by decide)
    omega
  have hsg := bgvCmp_sg_le
  refine ⟨hsgn_lt.trans_lt (by
      simp only [show ¬ (2 = 0) by decide, show 5 ≤ 5 by decide, ↓reduceIte]
      calc _ ≤ (1 / 100 : ℝ≥0) + (30 : ℝ≥0) * (1 / 100) :=
            add_le_add hsg (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bgvSignDecodeErrorGame_shift_eq_one hodd (by decide) 1 30 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw 0 1 (by decide) (by decide) (fun _ => by decide) hsgn_hdec
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ _ h => bgvCmpCoinLaw_supp h),
    hlt_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 2) by decide, ↓reduceIte]
      calc _ ≤ (1 / 100 : ℝ≥0) + 1 / 100 + (30 : ℝ≥0) * (1 / 100) :=
            add_le_add (add_le_add hsg hsg) (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bgvLtDecodeErrorGame_shift_eq_one (by decide) 1 30 5 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw bgvCmpCoinLaw 1 1 1 (by decide) (by decide) (by decide)
      (by decide) (fun _ => by decide) (fun _ => bgvCmp_lt_hdec (by decide))
      (fun _ _ h => bgvCmpCoinLaw_supp h) (fun _ _ h => bgvCmpCoinLaw_supp h)
      (fun _ _ h => bgvCmpCoinLaw_supp h)⟩

-- W2: No-RLK prime boundaries (`bgvEq` and `bgvLt` at `t = 2, d = 2`, `bgvSign` at unsplit
-- `t = 3, d = 2`, `b = ℓ = 0, q = 101`) universally quantified over arbitrary `secretLaw` and
-- `rlkErrLaw` (and arbitrary unbounded `errALaw`, `errBLaw` for `bgvLt` at `t = 2`).
private example (secretLaw : PMF (Negacyclic (ZMod 101) 2))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ 2)) :
    let e_shift2 : Negacyclic ℤ 2 := ((101 / 2 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    let e_shift3 : Negacyclic ℤ 2 := ((101 / 3 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (bgvEqDecodeErrorGame (t := 2) 101 0 0 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw rlkErrLaw
      0 0).succProbability < 1 ∧
      (bgvEqDecodeErrorGame (t := 2) 101 0 0 secretLaw (bgvCmpCoinLaw.map (· + e_shift2))
        bgvCmpCoinLaw rlkErrLaw 0 0).succProbability = 1 ∧
      (bgvLtDecodeErrorGame (t := 2) 101 0 0 secretLaw errALaw errBLaw rlkErrLaw
        0 0).succProbability = 0 ∧
      (bgvLtDecodeErrorGame (t := 2) 101 0 0 secretLaw errALaw (errBLaw.map (· + e_shift2))
        rlkErrLaw 0 1).succProbability = 1 ∧
      (bgvSignDecodeErrorGame (t := 3) 101 0 0 secretLaw bgvCmpCoinLaw rlkErrLaw
        0).succProbability < 1 ∧
      (bgvSignDecodeErrorGame (t := 3) 101 0 0 secretLaw (bgvCmpCoinLaw.map (· + e_shift3))
        rlkErrLaw 0).succProbability = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, by decide⟩
  have hsg_enn : bgvCmpCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (5 : ℤ)} ≤
      ((1 / 100 : ℝ≥0) : ℝ≥0∞) :=
    (toOuterMeasure_polyOfCoeffLaw_le _ bgvCmpCoin 1 5
      fun _ => PMF.hasSubgaussianMGF_fairBoolCoin).trans (ENNReal.coe_le_coe.mpr bgvCmp_sg_le)
  have heq_hdec {B : ℕ} (hB : B ≤ 12) : 2 * bgvEqNoise 2 2 0 0 0 B 11 < 101 := by
    simp only [bgvEqNoise, Nat.reduceSub, bgvPowNoise.eq_2]
    omega
  have hsgn_hdec {B : ℕ} (hB : B ≤ 18) : 2 * bgvSignNoise 2 3 0 0 0 B < 101 := by
    have hc : signPolyCoeff 3 0 = 1 := by decide
    simp only [bgvSignNoise, bgvOddSumNoise, hc, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMul, Nat.reduceAdd, (by decide : (1 : ZMod 3) ≠ 0), ↓reduceIte,
      bgvPowNoise.eq_2, show (1 : ZMod 3).valMinAbs = 1 by decide]
    change 2 * (0 + 1 * B) < 101
    omega
  have heq_lt := succProbability_bgvEqDecodeErrorGame_le (d := 2) (t := 2) (q := 101)
    0 0 0 5 5 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw rlkErrLaw 0 0
    (fun _ h => by omega) (fun _ => heq_hdec (by omega)) (1 / 100) (1 / 100) 0
    (fun _ => hsg_enn) (fun _ => hsg_enn) (fun _ h => by omega)
  have hlt2 := succProbability_bgvLtDecodeErrorGame_le (d := 2) (t := 2) (q := 101)
    0 0 0 0 0 secretLaw errALaw errBLaw rlkErrLaw 0 0
    (fun _ => by decide) (fun _ => by decide) (fun _ h => by omega) (fun _ h => by omega) 0 0 0
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
  have hsgn_lt := succProbability_bgvSignDecodeErrorGame_le (d := 2) (q := 101) hodd3
    0 0 0 5 secretLaw bgvCmpCoinLaw rlkErrLaw 0
    (fun _ h => by omega) (fun _ => hsgn_hdec (by omega)) (1 / 100) 0
    (fun _ => hsg_enn) (fun _ h => by omega)
  exact ⟨heq_lt.trans_lt (by norm_num),
    succProbability_bgvEqDecodeErrorGame_shift_eq_one (by decide) 0 0 0 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw rlkErrLaw 0 0 1 (by decide) (by decide)
      (fun h => by omega) (heq_hdec (by omega))
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ h => bgvCmpCoinLaw_supp h) (fun h => by omega),
    le_antisymm (by simpa using hlt2) zero_le,
    succProbability_bgvLtDecodeErrorGame_shift_eq_one (by decide) 0 0 0 0 0 secretLaw
      errALaw errBLaw rlkErrLaw 0 1 1 (by decide) (by decide) (by decide) (by decide)
      (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
      (fun h => by omega),
    hsgn_lt.trans_lt (by norm_num),
    succProbability_bgvSignDecodeErrorGame_shift_eq_one hodd3 (by decide) 0 0 0 5 secretLaw
      bgvCmpCoinLaw rlkErrLaw 0 1 (by decide) (by decide) (fun h => by omega) (hsgn_hdec (by omega))
      (fun _ h => bgvCmpCoinLaw_supp h) (fun h => by omega)⟩

-- W3: Degenerate `d = 0` boundary universally quantified over arbitrary laws and scalar inputs:
-- exact `= 0` failure for all three comparison games.
private example (s0 : PMF (Negacyclic (ZMod 7) 0)) (e0 k0 : PMF (Negacyclic ℤ 0))
    (xa xb : ZMod 5) :
    (bgvEqDecodeErrorGame 7 0 0 s0 e0 e0 k0 xa xb).succProbability = 0 ∧
      (bgvSignDecodeErrorGame 7 0 0 s0 e0 k0 xa).succProbability = 0 ∧
      (bgvLtDecodeErrorGame 7 0 0 s0 e0 e0 k0 xa xb).succProbability = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd5 : Odd 5 := ⟨2, by decide⟩
  have he0 := succProbability_bgvEqDecodeErrorGame_le (d := 0) (t := 5) (q := 7)
    0 0 0 0 0 s0 e0 e0 k0 xa xb (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hs0 := succProbability_bgvSignDecodeErrorGame_le (d := 0) (q := 7) hodd5
    0 0 0 0 s0 e0 k0 xa (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hl0 := succProbability_bgvLtDecodeErrorGame_le (d := 0) (t := 5) (q := 7)
    0 0 0 0 0 s0 e0 e0 k0 xa xb (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  exact ⟨le_antisymm (by simpa using he0) zero_le, le_antisymm (by simpa using hs0) zero_le,
    le_antisymm (by simpa using hl0) zero_le⟩

-- W4a: Negative boundary witness certifying necessity of `[Fact t.Prime]`: at composite odd
-- prime-square `t = 9, d = 1` on distinct `x_a = 0 ≠ x_b = 3` under zero noise, `bgvEq` decrypts
-- to `1 ≠ 0` so `bgvEqDecodeErrorGame` fails with exact `succProbability = 1`.
private example :
    (bgvEqDecodeErrorGame (d := 1) (t := 9) (2 ^ 30) 1 30 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) 0 3).succProbability = 1 := by
  have hpure : ∀ (e : Negacyclic ℤ 1), e ∈ (PMF.pure (0 : Negacyclic ℤ 1)).support →
      ∀ i, |e.coeffs i| ≤ (0 : ℤ) := fun e he _ => by
    rw [(PMF.mem_support_pure_iff _ _).mp he]
    simp
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvEqDecodeErrorGame, show (fun x : Negacyclic ℤ 1 => x) = id from rfl,
    PMF.map_id, add_zero, mul_zero, ite_self, ENNReal.coe_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := 2 ^ 30) (ℓ := 30) (b := 1) (B_ksk := 0)
      (B_a := 0) (B_b := 0) (3 ≤ 9) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) 0 0
      {false} 0 0 0
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpure)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpure)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpure) _
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        let m0 := algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 0
        let m3 := algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 3
        have hdec9 : 2 * bgvEqNoise 1 9 1 30 0 4 4 < 2 ^ 30 := by
          simp only [bgvEqNoise, Nat.reduceSub, Nat.reduceAdd]
          rw [bgvPowNoise]
          simp only [↓reduceIte, show 8 % 2 = 0 by decide]
          rw [bgvPowNoise]
          norm_num [bgvPowNoise]
        have hok := bgvEq_decrypt_correct 1 30 0 4 4 s rlk e_rlk
          (encrypt 9 s a_a e_a m0) (encrypt 9 s a_b e_b m3) m0 m3
          (fun _ _ => ⟨_, phase_encrypt 9 s a_a e_a m0,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m0 he_a i⟩)
          (fun _ _ => ⟨_, phase_encrypt 9 s a_b e_b m3,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m3 he_b i⟩)
          (fun _ _ => by decide) (fun _ => hk) (fun _ => hbd)
          (fun _ _ => hdec9)
        have haev : Polynomial.aeval (m0 - m3) (eqPoly 9) = 1 := by
          rw [← map_sub, aeval_algebraMap_eq,
            show (eqPoly 9).eval ((0 : ZMod 9) - 3) = 1 by
              simp only [eqPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
                Polynomial.eval_X]
              decide,
            map_one]
        rw [haev] at hok
        dsimp only [m0, m3] at hok
        rw [map_zero] at hok
        simp only [add_zero, map_zero]
        rw [hok]
        simp [show ¬ ((0 : ZMod 9) = 3) by decide,
          show (1 : Negacyclic (ZMod 9) 1) ≠ 0 by decide]

-- W4b: Negative boundary witness certifying necessity of half-range bounds on `bgvLt`: at prime
-- `t = 5, d = 1` on out-of-half-range `x_a = 0, x_b = 4` (`4 > (5 - 1) / 2`) under zero noise,
-- `bgvLt` decrypts to `0 ≠ 1` so `bgvLtDecodeErrorGame` fails with exact `succProbability = 1`.
private example :
    (bgvLtDecodeErrorGame (d := 1) (t := 5) (2 ^ 20) 1 20 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) 0 4).succProbability = 1 := by
  have hpure : ∀ (e : Negacyclic ℤ 1), e ∈ (PMF.pure (0 : Negacyclic ℤ 1)).support →
      ∀ i, |e.coeffs i| ≤ (0 : ℤ) := fun e he _ => by
    rw [(PMF.mem_support_pure_iff _ _).mp he]
    simp
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvLtDecodeErrorGame, show (fun x : Negacyclic ℤ 1 => x) = id from rfl,
    PMF.map_id, add_zero, mul_zero, ite_self, ENNReal.coe_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := 2 ^ 20) (ℓ := 20) (b := 1) (B_ksk := 0)
      (B_a := 0) (B_b := 0) (3 ≤ 5) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) 0 0
      {false} 0 0 0
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpure)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpure)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpure) _
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        let m0 := algebraMap (ZMod 5) (Negacyclic (ZMod 5) 1) 0
        let m4 := algebraMap (ZMod 5) (Negacyclic (ZMod 5) 1) 4
        have hdec5 : 2 * bgvLtNoise 1 5 1 20 0 2 2 < 2 ^ 20 := by
          have hinv : ((2 : ZMod 5)⁻¹).valMinAbs.natAbs = 2 := by
            rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
            decide
          simp only [bgvLtNoise, hinv, bgvSignNoise, bgvOddSumNoise, Nat.reduceSub,
            Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul,
            show signPolyCoeff 5 0 = 2 by decide, show signPolyCoeff 5 1 = 4 by decide,
            (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0), ↓reduceIte,
            show (2 : ZMod 5).valMinAbs = 2 by decide,
            show (4 : ZMod 5).valMinAbs = -1 by decide]
          norm_num [bgvPowNoise]
        have hok := bgvLt_decrypt_correct ⟨2, by decide⟩ 1 20 0 2 2 s rlk e_rlk
          (encrypt 5 s a_a e_a m0) (encrypt 5 s a_b e_b m4) m0 m4
          (fun _ _ => ⟨_, phase_encrypt 5 s a_a e_a m0,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m0 he_a i⟩)
          (fun _ _ => ⟨_, phase_encrypt 5 s a_b e_b m4,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m4 he_b i⟩)
          (fun _ _ => by norm_num) (fun _ => hk) (fun _ => hbd)
          (fun _ _ => hdec5)
        have haev : Polynomial.aeval (m4 - m0) (ltPoly 5) = 0 := by
          have : Fact (Nat.Prime 5) := ⟨by decide⟩
          rw [← map_sub, aeval_algebraMap_eq,
            show (ltPoly 5).eval ((4 : ZMod 5) - 0) = 0 by
              simp only [ltPoly, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
                eval_signPoly_neg (t := 5) (x := 4) (by decide) (by decide)]
              decide,
            map_zero]
        rw [haev] at hok
        dsimp only [m0, m4] at hok
        rw [map_zero] at hok
        simp only [add_zero, map_zero]
        rw [hok]
        simp only [Set.mem_singleton_iff, Bool.not_eq_false, decide_eq_true_eq]
        decide

end Cslib.Crypto.RLWE.BGV
