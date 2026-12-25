/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Hybrid
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Bounds for Special-Modulus Hybrid Key-Switching

Probabilistic decoding-error games, tail union bounds, independent sub-Gaussian coefficient tail
specializations, and exact `= 1` noise-overflow sharpness for both canonical special-modulus
(`Q * P`) hybrid key-switching specializations in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [HaleviPolyakovShoup2019], [Hoeffding1963], [Vershynin2018]):

1. **BGV `t`-scaled radix-`2 ^ b` hybrid key-switching (`hybridKsBgvDecodeErrorGame`,
   `succProbability_hybridKsBgvDecodeErrorGame_le`,
   `succProbability_hybridKsBgvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_hybridKsBgvDecodeErrorGame_shift_eq_one`)**: samples secrets `s₁, s₂`,
   uniform masks over `ZMod Q` and `Fin ℓ → ZMod (Q * P)`, fresh noise `v`, and `Fin ℓ` key errors
   `e_ksk`, builds the `t`-scaled special-modulus key via `RLWE.kskEncrypt`, runs
   `hybridKeySwitch t b ℓ P ksk ct`, and checks `BGV.decrypt t (castPoly s₂)`. Proves the
   three-tail union bound, sub-Gaussian specialization, and exact `= 1` modular wrap-around
   sharpness under `v ↦ v + (Q / t) • 1` when `¬ t ∣ Q` via `BGV.phase_encrypt_add_shift` and
   `BGV.sub_natSmul_ne_self_of_not_dvd`.
2. **BFV unscaled (`t = 1`) single-digit hybrid key-switching
   (`hybridKsSingleBfvDecodeErrorGame`, `succProbability_hybridKsSingleBfvDecodeErrorGame_le`,
   `succProbability_hybridKsSingleBfvDecodeErrorGame_le_of_subgaussian`,
   `succProbability_hybridKsSingleBfvDecodeErrorGame_shift_eq_one`)**: samples secrets `s₁, s₂`,
   uniform masks over `ZMod Q` and `ZMod (Q * P)`, fresh noise `v`, and a single error polynomial
   `e_ksk` (`ℓ = 1`, no gadget decomposition, no `Nat.Coprime t P` requirement), runs
   `hybridKeySwitchSingle 1 P ksk ct`, and checks `BFV.decrypt t (castPoly s₂)`. Proves the
   three-tail union bound, sub-Gaussian specialization, and exact `= 1` MSB-shift sharpness under
   `v ↦ v + BFV.delta Q t • BFV.plainLift 1` via `BFV.abs_plainLift_add_one_le`,
   `BFV.decrypt_correct_int`, and `BFV.ne_self_add_one`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean` (deterministic
  special-modulus hybrid key-switching),
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/SignedNoise.lean` (radix-`2 ^ b` signed
  key-switching noise games without a special modulus `P`), and
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean` (entrywise `kskLaw` tail bounds).
* **Boundary guards and minimal typeclasses.** All six public theorems derive `NeZero Q` and
  `NeZero (Q * P)` internally from `hbudget` and `[NeZero P]`. Both `_shift_eq_one` theorems also
  derive `NeZero t` internally (`Q % 0 = Q` contradicts `hbudget` in Game 1; `ht : 1 < t` forces
  `NeZero t` in Game 2) and automatically force `Q ≠ 1` (and hence `ℓ ≠ 0`, `b ≠ 0` under
  `Q ≤ 2 ^ (ℓ * b)` in Game 1). Across both games, `sInLaw` is completely unconstrained. On all
  four upper-bound theorems (`_le` and `_le_of_subgaussian`), the degenerate `Subsingleton`
  plaintext case `d = 0 ∨ t = 1` (which also subsumes `Q = 1`, `ℓ = 0`, and `b = 0` under
  `hbudget`) yields failure probability `0` unconditionally: `hv`, `hksk` (and Game 1's `hcop`,
  `hQ`) are guarded by `d ≠ 0 → t ≠ 1 →`, `hs` is guarded by `d ≠ 0 → t ≠ 1 → P ≠ 1 →` (since
  `P / 2 = 0` at `P = 1` eliminates `‖s₂‖₁` from the `ModDown` rounding error), and the bound is
  `if d = 0 ∨ t = 1 then 0 else (if P = 1 then 0 else δ_s) + δ_v + δ_ksk`. On both `_shift_eq_one`
  theorems, `hs_supp` is guarded by `P ≠ 1 →`, while `d ≠ 0` and `t ≠ 1` already follow from
  `[NeZero d]` and `hdvd`/`ht`.
* **Zero-proxy convention.** Neither `_le_of_subgaussian` theorem requires positivity of
  `σ_s, σ_v, σ_ksk : ℝ≥0`: at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* RNS-CRT hybrid key-switching, pure-RNS `ModUp` base extension, circular/RLWE security
  reductions, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.hybridKsBgvDecodeErrorGame`: BGV decoding-error game for `t`-scaled
  radix-`2 ^ b` special-modulus hybrid key-switching (`hybridKeySwitch`).
* `Cslib.Crypto.RLWE.hybridKsSingleBfvDecodeErrorGame`: BFV decoding-error game for unscaled
  (`t = 1`) single-digit special-modulus hybrid key-switching (`hybridKeySwitchSingle`).

## Main results

* `Cslib.Crypto.RLWE.succProbability_hybridKsBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_hybridKsBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_hybridKsBgvDecodeErrorGame_shift_eq_one`: three-tail union
  bound, independent sub-Gaussian specialization, and exact `= 1` wrap-around sharpness for BGV
  radix-`2 ^ b` hybrid key-switching.
* `Cslib.Crypto.RLWE.succProbability_hybridKsSingleBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_hybridKsSingleBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_hybridKsSingleBfvDecodeErrorGame_shift_eq_one`: three-tail
  union bound, independent sub-Gaussian specialization, and exact `= 1` MSB-shift sharpness for
  BFV single-digit hybrid key-switching.

## References

Background references only.

* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014 (conference version in ITCS 2012, pp. 309--325; Cryptology ePrint Archive,
  Paper 2011/277)][BrakerskiGentryVaikuntanathan2014].
* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*, Advances in Cryptology -- EUROCRYPT 2012, Lecture Notes in Computer Science,
  vol. 7237, pp. 465--482, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2011/566)][GentryHaleviSmart2012].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Shai Halevi, Yuriy Polyakov, and Victor Shoup, *An Improved RNS Variant of the BFV Homomorphic
  Encryption Scheme*, Topics in Cryptology -- CT-RSA 2019, Lecture Notes in Computer Science,
  pp. 83--105, Springer, 2019][HaleviPolyakovShoup2019].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Private Noise-Division and Tail-Peel Helpers -/

private theorem abs_qerr_div_le {d P A B_s : ℕ} (hP : 0 < P) (s q_err : Negacyclic ℤ d)
    (hs : P ≠ 1 → ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hq : ∀ i, (P : ℤ) * |q_err.coeffs i| ≤
      (A : ℤ) + ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s.coeffs l|)) (i : Fin d) :
    |q_err.coeffs i| ≤ ((A + (P / 2) * (1 + d * B_s)) / P : ℕ) := by
  have hsum_term : ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s.coeffs l|) ≤
      ((P / 2 : ℕ) : ℤ) * (1 + (d : ℤ) * B_s) := by
    rcases eq_or_ne P 1 with rfl | hP1
    · simp
    · have hsum : ∑ l : Fin d, |s.coeffs l| ≤ (d : ℤ) * B_s :=
        (Finset.sum_le_sum fun l _ => hs hP1 l).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      exact mul_le_mul_of_nonneg_left (by linarith) (Int.natCast_nonneg _)
  have hnat : P * (q_err.coeffs i).natAbs ≤ A + (P / 2) * (1 + d * B_s) := by
    have hi : (P : ℤ) * |q_err.coeffs i| ≤ (A : ℤ) + ((P / 2 : ℕ) : ℤ) * (1 + (d : ℤ) * B_s) :=
      (hq i).trans (add_le_add le_rfl hsum_term)
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le hP).mpr (by rwa [mul_comm]))

private theorem toOuterMeasure_hybridGame_le {d Q P B_s B_v : ℕ} [NeZero Q]
    {α_mask α_err : Type*} [Fintype α_mask] [Nonempty α_mask]
    (sInLaw sOutLaw vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF α_err)
    (goodErr : α_err → Prop) (δ_s δ_v δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : P ≠ 1 → sOutLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_v)
    (hksk : kskErrLaw.toOuterMeasure {e | ¬ goodErr e} ≤ δ_ksk)
    (pred : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic (ZMod Q) d → Negacyclic ℤ d →
      α_mask → α_err → Bool)
    (hgood : ∀ s₁ s₂ a_in v a_ksk e_ksk,
      (P ≠ 1 → ∀ i, |s₂.coeffs i| ≤ (B_s : ℤ)) →
      (∀ i, |v.coeffs i| ≤ (B_v : ℤ)) →
      goodErr e_ksk →
      pred s₁ s₂ a_in v a_ksk e_ksk ∉ ev) :
    (sInLaw.bind fun s₁ =>
      sOutLaw.bind fun s₂ =>
        (PMF.uniformOfFintype (Negacyclic (ZMod Q) d)).bind fun a_in =>
          vLaw.bind fun v =>
            (PMF.uniformOfFintype α_mask).bind fun a_ksk =>
              kskErrLaw.map fun e_ksk => pred s₁ s₂ a_in v a_ksk e_ksk).toOuterMeasure ev ≤
      (((if P = 1 then 0 else δ_s) + δ_v + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  have hinner (s₁ s₂) (hs' : P ≠ 1 → ∀ i, |s₂.coeffs i| ≤ (B_s : ℤ)) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod Q) d)).bind fun a_in =>
        vLaw.bind fun v =>
          (PMF.uniformOfFintype α_mask).bind fun a_ksk =>
            kskErrLaw.map fun e_ksk => pred s₁ s₂ a_in v a_ksk e_ksk).toOuterMeasure ev ≤
        ((δ_v + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      ThresholdFHE.toOuterMeasure_bind_tail_le vLaw _ _ ev hv fun v hv' =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk => ?_
    rw [← PMF.bind_pure_comp]
    simpa only [add_zero] using ThresholdFHE.toOuterMeasure_bind_tail_le kskErrLaw _ goodErr ev
      (err := 0) hksk fun e_ksk he' => by
        simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply,
          ite_eq_right (hgood s₁ s₂ a_in v a_ksk e_ksk hs' hv' he'), zero_le]
  refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s₁ => ?_
  rw [add_assoc]
  by_cases hP1 : P = 1
  · simp only [hP1, ↓reduceIte, zero_add]
    exact PMF.toOuterMeasure_bind_le sOutLaw _ _ fun s₂ =>
      hinner s₁ s₂ fun h => absurd hP1 h
  · simp only [hP1, ↓reduceIte]
    exact ThresholdFHE.toOuterMeasure_bind_tail_le sOutLaw _ _ ev (hs hP1) fun s₂ hs' =>
      hinner s₁ s₂ fun _ => hs'

private theorem toOuterMeasure_hybridGame_zero_of_subsingleton {d Q : ℕ} [NeZero Q]
    {α_mask α_err : Type*} [Fintype α_mask] [Nonempty α_mask]
    (sInLaw sOutLaw vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF α_err)
    (pred : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic (ZMod Q) d → Negacyclic ℤ d →
      α_mask → α_err → Bool)
    (hfalse : ∀ s₁ s₂ a_in v a_ksk e_ksk, pred s₁ s₂ a_in v a_ksk e_ksk = false) :
    (sInLaw.bind fun s₁ =>
      sOutLaw.bind fun s₂ =>
        (PMF.uniformOfFintype (Negacyclic (ZMod Q) d)).bind fun a_in =>
          vLaw.bind fun v =>
            (PMF.uniformOfFintype α_mask).bind fun a_ksk =>
              kskErrLaw.map fun e_ksk => pred s₁ s₂ a_in v a_ksk e_ksk).toOuterMeasure {true} ≤
      ((0 : ℝ≥0) : ℝ≥0∞) :=
  PMF.toOuterMeasure_bind_le sInLaw _ _ fun s₁ =>
    PMF.toOuterMeasure_bind_le sOutLaw _ _ fun s₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
        PMF.toOuterMeasure_bind_le vLaw _ _ fun v =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk => by
            rw [← PMF.bind_pure_comp]
            exact PMF.toOuterMeasure_bind_le kskErrLaw _ _ fun e_ksk => by
              simp [Function.comp_apply, hfalse]

/-! ### 2. BGV `t`-Scaled Radix-`2 ^ b` Hybrid Key-Switching (`hybridKeySwitch`) -/

/-- BGV decoding-error game for `t`-scaled radix-`2 ^ b` special-modulus hybrid key-switching
(`hybridKeySwitch`): samples integer secrets `s₁ ← sInLaw` and `s₂ ← sOutLaw`, uniform masks
`a_in` over `ZMod Q` and `a_ksk` over `Fin ℓ → ZMod (Q * P)`, fresh noise `v ← vLaw`, and key
errors `e_ksk ← kskErrLaw`; builds the `t`-scaled key via `RLWE.kskEncrypt`, encrypts `m` under
`castPoly s₁`, switches to `castPoly s₂` via `hybridKeySwitch`, and outputs whether
`BGV.decrypt t (castPoly s₂)` disagrees with `m`. -/
@[expose] noncomputable def hybridKsBgvDecodeErrorGame {d : ℕ} (Q t b ℓ P : ℕ) [NeZero Q]
    [NeZero P] (sInLaw sOutLaw vLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero (Q * P) := ⟨mul_ne_zero (NeZero.ne Q) (NeZero.ne P)⟩
  sInLaw.bind fun s₁ =>
    sOutLaw.bind fun s₂ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod Q) d)).bind fun a_in =>
        vLaw.bind fun v =>
          (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod (Q * P)) d)).bind fun a_ksk =>
            kskErrLaw.map fun e_ksk =>
              let ct := BGV.encrypt t (castPoly s₁) a_in v m
              let ksk := kskEncrypt b (castPoly s₂) ((P : ZMod (Q * P)) • castPoly s₁) a_ksk
                fun j => (t : ℤ) • e_ksk j
              decide (BGV.decrypt t (castPoly s₂) (hybridKeySwitch t b ℓ P ksk ct) ≠ m)

private theorem bgv_decrypt_hybridKS_of_phase {d Q t b ℓ P B_s B_in B_ksk : ℕ} [NeZero Q]
    [NeZero P] (hcop : Nat.Coprime t P) (hQ : Q ≤ 2 ^ (ℓ * b))
    (s₁ s₂ : Negacyclic ℤ d) (a_ksk : Fin ℓ → Negacyclic (ZMod (Q * P)) d)
    (e_ksk : Fin ℓ → Negacyclic ℤ d) (ct : Ciphertext d Q) (v_in : Negacyclic ℤ d)
    (m' : Negacyclic (ZMod t) d)
    (hs : P ≠ 1 → ∀ i, |s₂.coeffs i| ≤ (B_s : ℤ))
    (he : ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ))
    (hph_in : ct.phase (castPoly s₁) = castPoly v_in) (hmod : castPoly (q := t) v_in = m')
    (hv_in : ∀ i, |v_in.coeffs i| ≤ (B_in : ℤ))
    (hbudget : 2 * (B_in + t * ((ℓ * d * (2 ^ b - 1) * B_ksk +
      (P / 2) * (1 + d * B_s)) / P)) < Q) :
    let ksk := kskEncrypt b (castPoly s₂) ((P : ZMod (Q * P)) • castPoly s₁) a_ksk
      fun j => (t : ℤ) • e_ksk j
    BGV.decrypt t (castPoly s₂) (hybridKeySwitch t b ℓ P ksk ct) = m' := by
  intro ksk
  obtain ⟨q_err, hph, hq⟩ := phase_hybridKeySwitch t b ℓ P (NeZero.pos P) hcop hQ ksk ct s₁ s₂
    e_ksk (isKSK_kskEncrypt b _ _ a_ksk _) he
  refine BGV.decrypt_of_phase (castPoly s₂) _ (v_in - (t : ℤ) • q_err) m'
    (by rw [hph, hph_in, map_sub, BGV.castPoly_smul_nat])
    (by rw [map_sub, hmod, castPoly_smul_self, sub_zero]) fun i => ?_
  have hq' := BGV.abs_natSmul_coeffs_le (t := t) (abs_qerr_div_le (NeZero.pos P) s₂ q_err hs hq) i
  have hab := abs_sub (v_in.coeffs i) (((t : ℤ) • q_err).coeffs i)
  have hvi := hv_in i
  simp only [Negacyclic.coeffs_sub, Pi.sub_apply] at hab ⊢
  omega

/-- Three-tail union bound for `hybridKsBgvDecodeErrorGame`: derives `NeZero Q` from `hbudget`,
returns `0` unconditionally on `Subsingleton` plaintexts (`d = 0 ∨ t = 1`, which subsumes `Q = 1`,
`ℓ = 0`, and `b = 0` under `hbudget`), guards `hs` on `d ≠ 0 → t ≠ 1 → P ≠ 1 →`, and leaves
`sInLaw` unconstrained. -/
theorem succProbability_hybridKsBgvDecodeErrorGame_le {d Q t b ℓ P B_s B_v B_ksk : ℕ}
    [NeZero t] [NeZero P]
    (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime t P) (hQ : d ≠ 0 → t ≠ 1 → Q ≤ 2 ^ (ℓ * b))
    (sInLaw sOutLaw vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_v + (ℓ * d * (2 ^ b - 1) * B_ksk +
      (P / 2) * (1 + d * B_s)) / P)) < Q)
    (δ_s δ_v δ_ksk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      sOutLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv : d ≠ 0 → t ≠ 1 → vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_v)
    (hksk : d ≠ 0 → t ≠ 1 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    have : NeZero Q := ⟨by omega⟩
    (hybridKsBgvDecodeErrorGame Q t b ℓ P sInLaw sOutLaw vLaw kskErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if P = 1 then 0 else δ_s) + δ_v + δ_ksk := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (Q * P) := ⟨mul_ne_zero (NeZero.ne Q) (NeZero.ne P)⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte]
    exact toOuterMeasure_hybridGame_zero_of_subsingleton (Q := Q) sInLaw sOutLaw vLaw kskErrLaw _
      fun _ _ _ _ _ _ => decide_eq_false (not_not.mpr (by
        rcases hdeg with rfl | rfl
        · ext i
          exact Fin.elim0 i
        · ext i
          exact Subsingleton.elim _ _))
  · push Not at hdeg
    obtain ⟨hd, ht1⟩ := hdeg
    simp only [hd, ht1, or_self, ↓reduceIte]
    refine toOuterMeasure_hybridGame_le (Q := Q) (P := P) (B_s := B_s) (B_v := B_v) sInLaw sOutLaw
      vLaw kskErrLaw (fun e => ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) δ_s δ_v δ_ksk {true}
      (hs hd ht1) (hv hd ht1) (hksk hd ht1) _ fun s₁ s₂ a_in v a_ksk e_ksk hs' hv' hksk' => ?_
    have hdec : BGV.decrypt t (castPoly s₂) (hybridKeySwitch t b ℓ P
        (kskEncrypt b (castPoly s₂) ((P : ZMod (Q * P)) • castPoly s₁) a_ksk
          fun j => (t : ℤ) • e_ksk j) (BGV.encrypt t (castPoly s₁) a_in v m)) = m :=
      bgv_decrypt_hybridKS_of_phase (hcop hd ht1) (hQ hd ht1) s₁ s₂ a_ksk e_ksk _ _ m hs' hksk'
        (BGV.phase_encrypt t (castPoly s₁) a_in v m)
        (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
        (BGV.abs_encrypt_phase_le m hv') (by rwa [add_assoc, ← mul_add])
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Independent sub-Gaussian tail specialization for `hybridKsBgvDecodeErrorGame` with distinct
finite coordinate carriers, uniform `d ≠ 0 → t ≠ 1 →` guards, and unguarded variance proxies
`σ_s, σ_v, σ_ksk : ℝ≥0`. -/
theorem succProbability_hybridKsBgvDecodeErrorGame_le_of_subgaussian
    {d Q t b ℓ P B_s B_v B_ksk : ℕ} [NeZero t] [NeZero P] {Ω_s Ω_v Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime t P) (hQ : d ≠ 0 → t ≠ 1 → Q ≤ 2 ^ (ℓ * b))
    (sInLaw : PMF (Negacyclic ℤ d))
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_v : Ω_v → ℤ) (μ_v : Fin d → PMF Ω_v) (σ_v : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin ℓ × Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_v : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v i).toMeasure)
    (hsub_ksk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_v + (ℓ * d * (2 ^ b - 1) * B_ksk +
      (P / 2) * (1 + d * B_s)) / P)) < Q) :
    have : NeZero Q := ⟨by omega⟩
    (hybridKsBgvDecodeErrorGame Q t b ℓ P sInLaw
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun i => val_v (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j => Negacyclic.ofCoeffs fun i => val_ksk (ω (j, i)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else
        (if P = 1 then 0 else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
        Real.toNNReal (((ℓ * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) := by
  have : NeZero Q := ⟨by omega⟩
  exact succProbability_hybridKsBgvDecodeErrorGame_le hcop hQ sInLaw _ _ _ m hbudget _ _ _
    (fun hd ht1 hP1 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd ht1 hP1))
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v (hsub_v hd ht1))
    (fun hd ht1 => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht1))

/-- Exact `= 1` modular wrap-around sharpness for `hybridKsBgvDecodeErrorGame`: shifting `vLaw` by
`((Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ Q` forces decryption to `m - (Q : ZMod t) • 1 ≠ m` on every
supported draw (`NeZero Q` and `NeZero t` are both derived internally from `hbudget`). -/
theorem succProbability_hybridKsBgvDecodeErrorGame_shift_eq_one {d Q t b ℓ P B_s B_v B_ksk : ℕ}
    [NeZero d] [NeZero P] (hcop : Nat.Coprime t P) (hQ : Q ≤ 2 ^ (ℓ * b)) (hdvd : ¬ t ∣ Q)
    (sInLaw sOutLaw vLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_v + (ℓ * d * (2 ^ b - 1) * B_ksk +
      (P / 2) * (1 + d * B_s)) / P) + Q % t) < Q)
    (hs_supp : P ≠ 1 → ∀ s ∈ sOutLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_v : ℤ))
    (hksk_supp : ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    have : NeZero Q := ⟨by omega⟩
    (hybridKsBgvDecodeErrorGame Q t b ℓ P sInLaw sOutLaw
      (vLaw.map fun v => v + ((Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).succProbability = 1 := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (Q * P) := ⟨mul_ne_zero (NeZero.ne Q) (NeZero.ne P)⟩
  have : NeZero t := ⟨fun ht => by
    subst ht
    simp only [Nat.mod_zero] at hbudget
    omega⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (hybridKsBgvDecodeErrorGame Q t b ℓ P sInLaw sOutLaw
      (vLaw.map fun v => v + ((Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).toOuterMeasure {false} ≤
      (((if P = 1 then 0 else (0 : ℝ≥0)) + 0 + 0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [hybridKsBgvDecodeErrorGame, PMF.bind_map]
    refine toOuterMeasure_hybridGame_le (Q := Q) (P := P) (B_s := B_s) (B_v := B_v) sInLaw sOutLaw
      vLaw kskErrLaw (fun e => ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) 0 0 0 {false}
      (fun hP1 => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hs_supp hP1 _ h)).le)
      ((Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hv_supp _ h)).le)
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hksk_supp _ h)).le
      _ fun s₁ s₂ a_in v a_ksk e_ksk hs' hv' hksk' => ?_
    obtain ⟨hph_in, hm', hv_in⟩ := BGV.phase_encrypt_add_shift (castPoly (q := Q) s₁) a_in v 1
      hv' (fun i => by
        rw [Negacyclic.coeffs_one]
        split_ifs <;> simp) m
    rw [map_one] at hm'
    have hdec := bgv_decrypt_hybridKS_of_phase hcop hQ s₁ s₂ a_ksk e_ksk _ _ _ hs' hksk'
      hph_in hm' hv_in (by linarith)
    have hne := BGV.sub_natSmul_ne_self_of_not_dvd m 1 ⟨0, NeZero.pos d⟩
      (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) hdvd
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 3. BFV Unscaled (`t = 1`) Single-Digit Hybrid Key-Switching (`hybridKeySwitchSingle`) -/

/-- BFV decoding-error game for unscaled (`t = 1`) single-digit special-modulus hybrid
key-switching (`hybridKeySwitchSingle`): samples integer secrets `s₁ ← sInLaw` and `s₂ ← sOutLaw`,
uniform masks `a_in` over `ZMod Q` and `a_ksk` over `ZMod (Q * P)`, fresh noise `v ← vLaw`, and a
single error polynomial `e_ksk ← kskErrLaw`; encrypts `m` under `castPoly s₁`, builds the
single-ciphertext special-modulus key over `ZMod (Q * P)`, runs `hybridKeySwitchSingle 1 P ksk ct`
(requiring no coprimality between `t` and `P`), and outputs whether `BFV.decrypt t (castPoly s₂)`
disagrees with `m`. -/
@[expose] noncomputable def hybridKsSingleBfvDecodeErrorGame {d t : ℕ} (Q P : ℕ) [NeZero Q]
    [NeZero P] (sInLaw sOutLaw vLaw kskErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero (Q * P) := ⟨mul_ne_zero (NeZero.ne Q) (NeZero.ne P)⟩
  sInLaw.bind fun s₁ =>
    sOutLaw.bind fun s₂ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod Q) d)).bind fun a_in =>
        vLaw.bind fun v =>
          (PMF.uniformOfFintype (Negacyclic (ZMod (Q * P)) d)).bind fun a_ksk =>
            kskErrLaw.map fun e_ksk =>
              let ct := BFV.encrypt t (castPoly s₁) a_in v m
              let ksk : Ciphertext d (Q * P) :=
                ⟨a_ksk, a_ksk * castPoly s₂ + (P : ZMod (Q * P)) • castPoly s₁ + castPoly e_ksk⟩
              decide (BFV.decrypt t (castPoly s₂) (hybridKeySwitchSingle 1 P ksk ct) ≠ m)

private theorem bfv_decrypt_hybridSingle_of_phase {d t Q P B_s B_v B_ksk M_int : ℕ} [NeZero Q]
    [NeZero P] (s₁ s₂ : Negacyclic ℤ d) (a_ksk : Negacyclic (ZMod (Q * P)) d)
    (e_ksk : Negacyclic ℤ d) (ct : Ciphertext d Q) (m_int v_in : Negacyclic ℤ d)
    (m' : Negacyclic (ZMod t) d)
    (hs : P ≠ 1 → ∀ i, |s₂.coeffs i| ≤ (B_s : ℤ))
    (hv : ∀ i, |v_in.coeffs i| ≤ (B_v : ℤ))
    (he : ∀ i, |e_ksk.coeffs i| ≤ (B_ksk : ℤ))
    (hph_in : ct.phase (castPoly s₁) = castPoly ((BFV.delta Q t : ℤ) • m_int + v_in))
    (hcast : castPoly (q := t) m_int = m')
    (hM_bd : ∀ i, |m_int.coeffs i| ≤ (M_int : ℤ))
    (hbudget : 2 * (t * (B_v + (d * (Q / 2) * B_ksk + (P / 2) * (1 + d * B_s)) / P) +
      (Q % t) * M_int) < Q) :
    let ksk : Ciphertext d (Q * P) :=
      ⟨a_ksk, a_ksk * castPoly s₂ + (P : ZMod (Q * P)) • castPoly s₁ + castPoly e_ksk⟩
    BFV.decrypt t (castPoly s₂) (hybridKeySwitchSingle 1 P ksk ct) = m' := by
  intro ksk
  obtain ⟨q_err, hph, hq⟩ := phase_hybridKeySwitchSingle 1 P (NeZero.pos P) (Nat.coprime_one_left P)
    ksk ct s₁ s₂ e_ksk (by
      simp only [ksk, Ciphertext.phase, Nat.cast_one, one_smul]
      ring) he
  refine (BFV.decrypt_correct_int (castPoly s₂) _ m_int (v_in - q_err) ?_ fun i => ?_).trans hcast
  · rw [hph, hph_in, Nat.cast_one, one_smul, ← map_sub]
    exact congrArg castPoly (by abel)
  · have hq' := abs_qerr_div_le (NeZero.pos P) s₂ q_err hs hq i
    have hab := abs_sub (v_in.coeffs i) (q_err.coeffs i)
    have ht_mul : (t : ℤ) * |v_in.coeffs i - q_err.coeffs i| ≤
        (t : ℤ) * ((B_v : ℤ) + ((d * (Q / 2) * B_ksk + (P / 2) * (1 + d * B_s)) / P : ℕ)) :=
      mul_le_mul_of_nonneg_left (by linarith [hv i]) (Int.natCast_nonneg t)
    have hrem_mul : ((Q % t : ℕ) : ℤ) * |m_int.coeffs i| ≤ ((Q % t : ℕ) : ℤ) * (M_int : ℤ) :=
      mul_le_mul_of_nonneg_left (hM_bd i) (Int.natCast_nonneg _)
    have hq_bd := Int.ofNat_lt.mpr hbudget
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hq_bd
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply]
    linarith

/-- Three-tail union bound for `hybridKsSingleBfvDecodeErrorGame`: derives `NeZero Q` from
`hbudget`, requires no coprimality between `t` and `P`, returns `0` unconditionally on
`Subsingleton` plaintexts (`d = 0 ∨ t = 1`, subsuming `Q = 1`), guards `hs` on
`d ≠ 0 → t ≠ 1 → P ≠ 1 →`, and leaves `sInLaw` unconstrained. -/
theorem succProbability_hybridKsSingleBfvDecodeErrorGame_le {d t Q P B_s B_v B_ksk : ℕ}
    [NeZero t] [NeZero P] (sInLaw sOutLaw vLaw kskErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_v + (d * (Q / 2) * B_ksk + (P / 2) * (1 + d * B_s)) / P) +
      (Q % t) * (t - 1)) < Q)
    (δ_s δ_v δ_ksk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      sOutLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv : d ≠ 0 → t ≠ 1 → vLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_v)
    (hksk : d ≠ 0 → t ≠ 1 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    have : NeZero Q := ⟨by omega⟩
    (hybridKsSingleBfvDecodeErrorGame Q P sInLaw sOutLaw vLaw kskErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if P = 1 then 0 else δ_s) + δ_v + δ_ksk := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (Q * P) := ⟨mul_ne_zero (NeZero.ne Q) (NeZero.ne P)⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte]
    exact toOuterMeasure_hybridGame_zero_of_subsingleton (Q := Q) sInLaw sOutLaw vLaw kskErrLaw _
      fun _ _ _ _ _ _ => decide_eq_false (not_not.mpr (by
        rcases hdeg with rfl | rfl
        · ext i
          exact Fin.elim0 i
        · ext i
          exact Subsingleton.elim _ _))
  · push Not at hdeg
    obtain ⟨hd, ht1⟩ := hdeg
    simp only [hd, ht1, or_self, ↓reduceIte]
    refine toOuterMeasure_hybridGame_le (Q := Q) (P := P) (B_s := B_s) (B_v := B_v) sInLaw sOutLaw
      vLaw kskErrLaw (fun e => ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) δ_s δ_v δ_ksk {true}
      (hs hd ht1) (hv hd ht1) (hksk hd ht1) _ fun s₁ s₂ a_in v a_ksk e_ksk hs' hv' hksk' => ?_
    have hdec : BFV.decrypt t (castPoly s₂) (hybridKeySwitchSingle 1 P
        ⟨a_ksk, a_ksk * castPoly s₂ + (P : ZMod (Q * P)) • castPoly s₁ + castPoly e_ksk⟩
        (BFV.encrypt t (castPoly s₁) a_in v m)) = m :=
      bfv_decrypt_hybridSingle_of_phase s₁ s₂ a_ksk e_ksk _ (BFV.plainLift m) v m hs' hv' hksk'
        (BFV.phase_encrypt t (castPoly s₁) a_in v m) (BFV.castPoly_plainLift m)
        (BFV.abs_plainLift_le m) hbudget
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Independent sub-Gaussian tail specialization for `hybridKsSingleBfvDecodeErrorGame` with
distinct finite coordinate carriers, uniform `d ≠ 0 → t ≠ 1 →` guards, and unguarded variance
proxies `σ_s, σ_v, σ_ksk : ℝ≥0`. -/
theorem succProbability_hybridKsSingleBfvDecodeErrorGame_le_of_subgaussian
    {d t Q P B_s B_v B_ksk : ℕ} [NeZero t] [NeZero P] {Ω_s Ω_v Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_v] [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (sInLaw : PMF (Negacyclic ℤ d))
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_v : Ω_v → ℤ) (μ_v : Fin d → PMF Ω_v) (σ_v : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_v : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v i).toMeasure)
    (hsub_ksk : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_v + (d * (Q / 2) * B_ksk + (P / 2) * (1 + d * B_s)) / P) +
      (Q % t) * (t - 1)) < Q) :
    have : NeZero Q := ⟨by omega⟩
    (hybridKsSingleBfvDecodeErrorGame Q P sInLaw
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun i => val_v (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else
        (if P = 1 then 0 else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) := by
  have : NeZero Q := ⟨by omega⟩
  exact succProbability_hybridKsSingleBfvDecodeErrorGame_le sInLaw _ _ _ m hbudget _ _ _
    (fun hd ht1 hP1 => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hd ht1 hP1))
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v (hsub_v hd ht1))
    (fun hd ht1 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht1))

/-- Exact `= 1` MSB-shift overflow sharpness for `hybridKsSingleBfvDecodeErrorGame`: shifting `vLaw`
by `(BFV.delta Q t : ℤ) • BFV.plainLift 1` when `1 < t` forces decryption to `m + 1 ≠ m` on every
supported draw (using `BFV.abs_plainLift_add_one_le`, deriving `NeZero Q` from `hbudget` and
`NeZero t` from `ht`). -/
theorem succProbability_hybridKsSingleBfvDecodeErrorGame_shift_eq_one {d t Q P B_s B_v B_ksk : ℕ}
    [NeZero d] [NeZero P] (ht : 1 < t)
    (sInLaw sOutLaw vLaw kskErrLaw : PMF (Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t * (B_v + (d * (Q / 2) * B_ksk + (P / 2) * (1 + d * B_s)) / P) +
      (Q % t) * t) < Q)
    (hs_supp : P ≠ 1 → ∀ s ∈ sOutLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ i, |v.coeffs i| ≤ (B_v : ℤ))
    (hksk_supp : ∀ e ∈ kskErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    have : NeZero Q := ⟨by omega⟩
    (hybridKsSingleBfvDecodeErrorGame Q P sInLaw sOutLaw
      (vLaw.map fun v => v + (BFV.delta Q t : ℤ) • BFV.plainLift (t := t) 1) kskErrLaw
      m).succProbability = 1 := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (Q * P) := ⟨mul_ne_zero (NeZero.ne Q) (NeZero.ne P)⟩
  have : NeZero t := ⟨by omega⟩
  have hne : m + 1 ≠ m := BFV.ne_self_add_one ht m
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hzero : (hybridKsSingleBfvDecodeErrorGame Q P sInLaw sOutLaw
      (vLaw.map fun v => v + (BFV.delta Q t : ℤ) • BFV.plainLift (t := t) 1) kskErrLaw
      m).toOuterMeasure {false} ≤
      (((if P = 1 then 0 else (0 : ℝ≥0)) + 0 + 0 : ℝ≥0) : ℝ≥0∞) := by
    simp only [hybridKsSingleBfvDecodeErrorGame, PMF.bind_map]
    refine toOuterMeasure_hybridGame_le (Q := Q) (P := P) (B_s := B_s) (B_v := B_v) sInLaw sOutLaw
      vLaw kskErrLaw (fun e => ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) 0 0 0 {false}
      (fun hP1 => (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hs_supp hP1 _ h)).le)
      ((Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hv_supp _ h)).le)
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hksk_supp _ h)).le
      _ fun s₁ s₂ a_in v a_ksk e_ksk hs' hv' hksk' => ?_
    have hph : (BFV.encrypt t (castPoly (q := Q) s₁) a_in
        (v + (BFV.delta Q t : ℤ) • BFV.plainLift (t := t) 1) m).phase (castPoly s₁) =
        castPoly ((BFV.delta Q t : ℤ) • (BFV.plainLift m + BFV.plainLift (t := t) 1) + v) := by
      rw [BFV.phase_encrypt, smul_add]
      exact congrArg castPoly (by abel)
    have hdec := bfv_decrypt_hybridSingle_of_phase s₁ s₂ a_ksk e_ksk _
      (BFV.plainLift m + BFV.plainLift (t := t) 1) v (m + 1) hs' hv' hksk' hph
      (by simp only [map_add, BFV.castPoly_plainLift]) (BFV.abs_plainLift_add_one_le m) hbudget
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact hzero.trans (by simp)

/-! ### 4. Non-Degenerate Concrete Witnesses -/

private def witCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem wit_exp_neg8_le : Real.exp (-(8 : ℝ)) ≤ 1 / 27 := by
  have h3 : (27 : ℝ) ≤ Real.exp 6 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3)
      (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2) 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    exact hpow
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num : (0 : ℝ) < 27)
    (h3.trans (Real.exp_le_exp.mpr (by norm_num : (6 : ℝ) ≤ 8)))

private theorem wit_supp_poly {p : Negacyclic ℤ 2}
    (hp : p ∈ ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)).support) (i : Fin 2) :
    |p.coeffs i| ≤ (3 : ℤ) := by
  rw [PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witCoin]

private theorem wit_supp_ksk {e : Fin 3 → Negacyclic ℤ 2}
    (he : e ∈ ((Probability.PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))).support)
    (j : Fin 3) (i : Fin 2) : |(e j).coeffs i| ≤ (3 : ℤ) := by
  rw [PMF.support_map] at he
  obtain ⟨ω, -, rfl⟩ := he
  cases h : ω (j, i) <;> simp [h, witCoin]

-- Witness 1 (BGV radix-`2 ^ b` hybrid KS): `d = 2, t = 3, b = 4, ℓ = 3, Q = 1001` (`¬ 3 ∣ Q`),
-- `P = 11` strictly suppresses hybrid KS noise below `P = 1` (`27 < 270`, separating
-- `182 < 1001 < 1640` for `_le` and `186 < 1001 < 1644` for `_shift_eq_one`), random `±1`
-- fair-coin secrets and errors (`σ = 1, B = 3`), uniform masks, `< 1` sub-Gaussian bound
-- (`20/27 < 1`), and exact `= 1` wrap-around sharpness.
private example :
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    1001 < 2 * (3 / 2 + 3 * (3 + 3 * 2 * (2 ^ 4 - 1) * 3)) ∧
      (hybridKsBgvDecodeErrorGame 1001 3 4 3 11 coinLaw coinLaw coinLaw kskLaw
        m).succProbability < 1 ∧
      (hybridKsBgvDecodeErrorGame 1001 3 4 3 11 coinLaw coinLaw
        (coinLaw.map fun v => v + ((1001 / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)) kskLaw
        m).succProbability = 1 := by
  intro coinLaw kskLaw m
  have hle := succProbability_hybridKsBgvDecodeErrorGame_le_of_subgaussian (d := 2) (Q := 1001)
    (t := 3) (b := 4) (ℓ := 3) (P := 11) (B_s := 3) (B_v := 3) (B_ksk := 3)
    (fun _ _ => by decide) (fun _ _ => by decide) coinLaw witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by decide)
  refine ⟨by decide, hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_hybridKsBgvDecodeErrorGame_shift_eq_one (d := 2) (Q := 1001) (t := 3) (b := 4)
      (ℓ := 3) (P := 11) (B_s := 3) (B_v := 3) (B_ksk := 3) (by decide) (by decide) (by decide)
      coinLaw coinLaw coinLaw kskLaw m (by decide) (fun _ _ hp => wit_supp_poly hp)
      (fun _ hp => wit_supp_poly hp) (fun _ he => wit_supp_ksk he)⟩
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (3 : ℕ) = 1) by decide, show (11 : ℕ) ≠ 1 by decide,
    ↓reduceIte, NNReal.coe_add, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have h8 := wit_exp_neg8_le
  norm_num at h8 ⊢
  linarith

-- Witness 2 (BFV unscaled single-digit hybrid KS with `3 ∣ P = 99`): `d = 2, t = 3, Q = 257`,
-- `P = 99` (`¬ Nat.Coprime 3 99`) suppresses noise ~70x (`768 / 11 ≈ 69.8x`, separating
-- `92 < 257 < 4634` for `_le` and `96 < 257 < 4638` for `_shift_eq_one`), random `±1` fair-coin
-- secrets and errors (`σ = 1, B = 3`), uniform masks, `< 1` sub-Gaussian bound (`12/27 < 1`), and
-- exact `= 1` MSB-shift sharpness.
private example :
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    ¬ Nat.Coprime 3 99 ∧
      257 < 2 * (3 * (3 + 2 * (257 / 2) * 3) + (257 % 3) * (3 - 1)) ∧
      (hybridKsSingleBfvDecodeErrorGame 257 99 coinLaw coinLaw coinLaw coinLaw
        m).succProbability < 1 ∧
      (hybridKsSingleBfvDecodeErrorGame 257 99 coinLaw coinLaw
        (coinLaw.map fun v => v + (BFV.delta 257 3 : ℤ) • BFV.plainLift (t := 3) 1) coinLaw
        m).succProbability = 1 := by
  intro coinLaw m
  have hle := succProbability_hybridKsSingleBfvDecodeErrorGame_le_of_subgaussian (d := 2) (t := 3)
    (Q := 257) (P := 99) (B_s := 3) (B_v := 3) (B_ksk := 3) coinLaw
    witCoin _ 1 witCoin _ 1 witCoin _ 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m (by decide)
  refine ⟨by decide, by decide, hle.trans_lt (NNReal.coe_lt_coe.mp ?_),
    succProbability_hybridKsSingleBfvDecodeErrorGame_shift_eq_one (d := 2) (t := 3) (Q := 257)
      (P := 99) (B_s := 3) (B_v := 3) (B_ksk := 3) (by decide) coinLaw coinLaw coinLaw coinLaw m
      (by decide) (fun _ _ hp => wit_supp_poly hp) (fun _ hp => wit_supp_poly hp)
      (fun _ hp => wit_supp_poly hp)⟩
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (3 : ℕ) = 1) by decide, show (99 : ℕ) ≠ 1 by decide,
    ↓reduceIte, NNReal.coe_add, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h8 := wit_exp_neg8_le
  norm_num at h8 ⊢
  linarith

-- Witness 3 (`P = 1` boundary directly exercising the `P ≠ 1 →` guard on BOTH games): with
-- unbounded `sOutLaw = PMF.pure ![100, -100]` and `B_s = 0`, Game 1 (`Q = 2003, P = 1`) and
-- Game 2 (`Q = 257, P = 1, B_ksk = 0`) both yield `< 1` (paying zero secret tail `δ_s = 0`) and
-- exact `= 1` overflow sharpness.
private example :
    let coinLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witCoin (ω i)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witCoin (ω (j, i))
    let bigS := PMF.pure (Negacyclic.ofCoeffs ![100, -100] : Negacyclic ℤ 2)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    (hybridKsBgvDecodeErrorGame 2003 3 4 3 1 coinLaw bigS coinLaw kskLaw
      m).succProbability < 1 ∧
      (hybridKsBgvDecodeErrorGame 2003 3 4 3 1 coinLaw bigS
        (coinLaw.map fun v => v + ((2003 / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)) kskLaw
        m).succProbability = 1 ∧
      (hybridKsSingleBfvDecodeErrorGame 257 1 coinLaw bigS coinLaw (PMF.pure 0)
        m).succProbability < 1 ∧
      (hybridKsSingleBfvDecodeErrorGame 257 1 coinLaw bigS
        (coinLaw.map fun v => v + (BFV.delta 257 3 : ℤ) • BFV.plainLift (t := 3) 1) (PMF.pure 0)
        m).succProbability = 1 := by
  intro coinLaw kskLaw bigS m
  have hvTail := toOuterMeasure_polyOfCoeffLaw_le (fun _ : Fin 2 => PMF.uniformOfFintype Bool)
    witCoin 1 3 fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle1 := succProbability_hybridKsBgvDecodeErrorGame_le (d := 2) (Q := 2003) (t := 3) (b := 4)
    (ℓ := 3) (P := 1) (B_s := 0) (B_v := 3) (B_ksk := 3)
    (fun _ _ => by decide) (fun _ _ => by decide) coinLaw bigS coinLaw kskLaw m (by decide) 0 _ _
    (fun _ _ h => absurd rfl h) (fun _ _ => hvTail) (fun _ _ => by
      simpa only [Fintype.card_fin] using
        toOuterMeasure_polyFamilyOfCoeffLaw_le
          (fun _ : Fin 3 × Fin 2 => PMF.uniformOfFintype Bool) witCoin 1 3
          fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
  have hle2 := succProbability_hybridKsSingleBfvDecodeErrorGame_le (d := 2) (t := 3) (Q := 257)
    (P := 1) (B_s := 0) (B_v := 3) (B_ksk := 0) coinLaw bigS coinLaw (PMF.pure 0) m (by decide) 0 _
    0 (fun _ _ h => absurd rfl h) (fun _ _ => hvTail) (fun _ _ => by simp)
  have hlt1 : (hybridKsBgvDecodeErrorGame 2003 3 4 3 1 coinLaw bigS coinLaw kskLaw
      m).succProbability < 1 := by
    refine hle1.trans_lt (NNReal.coe_lt_coe.mp ?_)
    simp only [show ¬ ((2 : ℕ) = 0 ∨ (3 : ℕ) = 1) by decide, ↓reduceIte, zero_add,
      NNReal.coe_add, NNReal.coe_one]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have h8 := wit_exp_neg8_le
    norm_num at h8 ⊢
    linarith
  have hlt2 : (hybridKsSingleBfvDecodeErrorGame 257 1 coinLaw bigS coinLaw (PMF.pure 0)
      m).succProbability < 1 := by
    refine hle2.trans_lt (NNReal.coe_lt_coe.mp ?_)
    simp only [show ¬ ((2 : ℕ) = 0 ∨ (3 : ℕ) = 1) by decide, ↓reduceIte, zero_add, add_zero,
      NNReal.coe_one]
    rw [Real.coe_toNNReal _ (by positivity)]
    have h8 := wit_exp_neg8_le
    norm_num at h8 ⊢
    linarith
  exact ⟨hlt1,
    succProbability_hybridKsBgvDecodeErrorGame_shift_eq_one (d := 2) (Q := 2003) (t := 3) (b := 4)
      (ℓ := 3) (P := 1) (B_s := 0) (B_v := 3) (B_ksk := 3) (by decide) (by decide) (by decide)
      coinLaw bigS coinLaw kskLaw m (by decide) (fun h => absurd rfl h)
      (fun _ hp => wit_supp_poly hp) (fun _ he => wit_supp_ksk he),
    hlt2,
    succProbability_hybridKsSingleBfvDecodeErrorGame_shift_eq_one (d := 2) (t := 3) (Q := 257)
      (P := 1) (B_s := 0) (B_v := 3) (B_ksk := 0) (by decide) coinLaw bigS coinLaw (PMF.pure 0) m
      (by decide) (fun h => absurd rfl h) (fun _ hp => wit_supp_poly hp) (fun e he i => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at he
        subst he
        simp)⟩

end Cslib.Crypto.RLWE
