/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGVSchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNoise
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansionNoise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Failure Analysis for Exact Packed BGV ↔ TFHE Scheme Switching

Extends `CslibFrontier/Crypto/Computational/RLWE/BGVSchemeSwitch.lean` with probabilistic failure
games, generic tail union bounds, independent sub-Gaussian `ℓ_∞` tail specializations, and exact
`= 1` failure witnesses for forward `bgvSlotsToLWE`, inverse `lweToBGVSlots`, and end-to-end
slotwise LUT evaluation `bgvEvalLUT` (background: [BrakerskiGentryVaikuntanathan2014],
[ChenDaiKimSong2021], [ChillottiGamaGeorgievaIzabachene2016], [Hoeffding1963],
[SmartVercauteren2014], [Vershynin2018]):

1. **Failure games** (`bgvSlotsToLWEFailureGame`, `lweToBGVSlotsFailureGame`,
   `bgvEvalLUTFailureGame`): reuse `t`-scaled `SlotBatching.fullLinearKeyLaw`, unscaled
   `CoeffExpansion.expandKSKLaw`, and `TFHE.tfheEvalKeyLaw` conditional on sampled secrets
   `(s, s_in)` (sampling only the `(n₁ - 1) + (n₂ - 1) + 1` active BSGS/swap keys, so `n₁ ≤ 1` and
   `n₂ ≤ 1` incur no dead shift-`0` tail terms).
2. **General tail union bounds** (`succProbability_bgvSlotsToLWEFailureGame_le`,
   `succProbability_lweToBGVSlotsFailureGame_le`, `succProbability_bgvEvalLUTFailureGame_le`):
   peel all key-generation, weight, and input-error laws via
   `SlotBatching.toOuterMeasure_fullLinearKeyLaw_bind_le`,
   `CoeffExpansion.toOuterMeasure_expandKSKLaw_bind_le`, `TFHE.toOuterMeasure_rgswVec_bind_le`, and
   `TFHE.toOuterMeasure_lweKskLaw_bind_le`, propagating through `bgvSlotsToLWE_phase_and_noise_le`,
   `bgv_batchEquiv_decrypt_lweToBGVSlots`, and `bgv_batchEquiv_decrypt_bgvEvalLUT`.
3. **Sub-Gaussian `ℓ_∞` specializations**
   (`succProbability_bgvSlotsToLWEFailureGame_le_of_subgaussian`,
   `succProbability_lweToBGVSlotsFailureGame_le_of_subgaussian`,
   `succProbability_bgvEvalLUTFailureGame_le_of_subgaussian`): bound every polynomial and scalar
   error family using `CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`,
   `TFHE.bkErrLawOfCoeff_tail_subgaussian_le`, and `TFHE.kskErrLaw_tail_subgaussian_le` with no
   positivity side condition on `σ_* : ℝ≥0`.
4. **Exact `= 1` noise-shift failure**
   (`succProbability_lweToBGVSlotsFailureGame_shift_eq_one`): shifting the scalar LWE input errors
   by `(q / t : ℕ) * (((-(q % t)⁻¹ * w' r).val) - ((-(q % t)⁻¹ * w r).val))` for any `w' ≠ w`
   forces exact failure probability `1` at the true target `fun row col => w (slotIndex m row col)`.
   Closed true-target `= 1` noise-failure witnesses are also included for `bgvSlotsToLWEFailureGame`
   and `bgvEvalLUTFailureGame`.

## Scope

* **Conditioning and bound structure:** conditional on `(s, s_in)` (with no norm bound on `s`), all
  uniform masks, input errors, and evaluation-key error families are sampled independently. Every
  bound is a union bound over entrywise `ℓ_∞` tails pushed through the deterministic worst-case
  envelopes of `BGVSchemeSwitch`; variance-based propagation across switching stages is out of
  scope.
* **Parameter constraints and guards:** the three game definitions carry `[NeZero q]` solely for
  `PMF.uniformOfFintype`, with no short-circuit branches.
  `succProbability_lweToBGVSlotsFailureGame_le`,
  `succProbability_lweToBGVSlotsFailureGame_le_of_subgaussian`,
  `succProbability_lweToBGVSlotsFailureGame_shift_eq_one`,
  `succProbability_bgvEvalLUTFailureGame_le`, and
  `succProbability_bgvEvalLUTFailureGame_le_of_subgaussian` derive `NeZero q` directly from `hdec`.
  `bgvSlotsToLWEFailureGame` keeps `B_out` as an explicit threshold parameter so analysis-only noise
  parameters stay out of the game definition. In `bgvEvalLUTFailureGame`, at `n = 0` blind rotation
  performs `0` RGSW steps and ignores `bk`, `b_g`, and `ℓ_g`, so `hq_g` and `hbk` are guarded by
  `n ≠ 0 →` and the RHS charges `if n ≠ 0 then δ_bk else 0` (while `ksk` and `hq_ks` stay active
  since `2 ^ m ≥ 2`). The binary-secret Hamming-weight bound `W` enters `hflat` via
  `(1 + (W : ℝ)) / 2`, so `hs_in` is guarded by `W < n →` and the RHS charges
  `if W < n then δ_s else 0`.
* **Total-division convention:** sub-Gaussian theorems require no positivity hypothesis on
  `σ_* : ℝ≥0`; at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* **Model scope:** inherits `BGVSchemeSwitch`'s `2 × (2 ^ m / 2)` CRT layout (`1 ≤ m`, prime `t`,
  primitive `2 * 2 ^ m`-th root `ζ`, odd `q` coprime to `t` for `lweToBGVSlots` / `bgvEvalLUT`),
  precomputed BSGS diagonals, and unmodified `TreePack.packLWEsScaled`. No computational hardness
  assumptions, concrete deployment parameters, or asymptotic runtime claims are proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvSlotsToLWEFailureGame`: probabilistic noise-budget failure
  game for `bgvSlotsToLWE`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.lweToBGVSlotsFailureGame`: probabilistic decoding-failure game
  for `lweToBGVSlots` against target slots `expected`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.bgvEvalLUTFailureGame`: end-to-end probabilistic
  decoding-failure game for `bgvEvalLUT` against target slots `g`.

## Main results

* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_bgvSlotsToLWEFailureGame_le`: general tail
  union bound on `bgvSlotsToLWEFailureGame`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_bgvSlotsToLWEFailureGame_le_of_subgaussian`:
  sub-Gaussian specialization for `bgvSlotsToLWEFailureGame`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_lweToBGVSlotsFailureGame_le`: general tail
  union bound on `lweToBGVSlotsFailureGame`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_lweToBGVSlotsFailureGame_le_of_subgaussian`:
  sub-Gaussian specialization for `lweToBGVSlotsFailureGame`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_lweToBGVSlotsFailureGame_shift_eq_one`: exact
  `= 1` failure probability under a `(q / t)`-scaled input error shift.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_bgvEvalLUTFailureGame_le`: general tail union
  bound on `bgvEvalLUTFailureGame`.
* `Cslib.Crypto.RLWE.BGVSchemeSwitch.succProbability_bgvEvalLUTFailureGame_le_of_subgaussian`:
  sub-Gaussian specialization for `bgvEvalLUTFailureGame`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS 12726, pp. 460–479, Springer, 2021.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, Springer, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BGVSchemeSwitch

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.RLWE.SlotBatching Cslib.Crypto.RLWE.SchemeSwitch
open Cslib.Crypto.RLWE.TFHE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Probabilistic Failure Games -/

open Classical in
/-- Probabilistic noise-budget failure game for `bgvSlotsToLWE`: samples RLWE secret `s`, uniform
mask `a`, input error `v`, and active `t`-scaled BSGS/swap keys from
`SlotBatching.fullLinearKeyLaw`, encrypts `(batchEquiv hm ζ hprim).symm u` via `BGV.encrypt`, runs
`bgvSlotsToLWE`, and returns `true` iff some extracted LWE ciphertext has no integer error `e_r`
within `B_out` around `(q / t : ℕ) * (u ((slotIndexEquiv hm).symm r)).val` modulo `q`. -/
@[expose] noncomputable def bgvSlotsToLWEFailureGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_out : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let keys ← fullLinearKeyLaw t b ℓ n₁ n₂ s babyErrLaw giantErrLaw swapErrLaw
  let ct := BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)
  let cts := bgvSlotsToLWE t b keys.babyKeys keys.giantKeys keys.swapKey diagSame diagCross ct
  pure (decide (∃ r : Fin (2 ^ m), ¬ ∃ e_r : ℤ,
    cts[r.val].phase s.coeffs =
      (((q / t : ℕ) : ℤ) *
        ((u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2).val : ℤ) +
        e_r : ZMod q) ∧
    |e_r| ≤ (B_out : ℤ)))

open Classical in
/-- Probabilistic decoding-failure game for `lweToBGVSlots`: samples RLWE secret `s`, `m` Galois
expansion keys via `CoeffExpansion.expandKSKLaw`, active `t`-scaled BSGS/swap keys via
`SlotBatching.fullLinearKeyLaw`, `2 ^ m` independent uniform LWE masks, and `2 ^ m` independent
integer LWE input errors from `inErrLaw`, encrypting
`((q / t : ℕ) : ℤ) * (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ) + eIn r` modulo `q`, runs
`lweToBGVSlots`, decrypts via `BGV.decrypt t s` and `batchEquiv`, and returns `true` iff the decoded
slots differ from `expected`. -/
@[expose] noncomputable def lweToBGVSlotsFailureGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b_pk ℓ_pk b ℓ n₁ n₂ : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : Fin (2 ^ m) → PMF ℤ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (w : Fin (2 ^ m) → ZMod t) (expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let expKeys ← expandKSKLaw le_rfl ℓ_pk b_pk (expErrLaw.map (castPoly (q := q))) s
  let keys ← fullLinearKeyLaw t b ℓ n₁ n₂ s babyErrLaw giantErrLaw swapErrLaw
  let a ← Probability.PMF.iid (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)) (2 ^ m)
  let eIn ← Probability.PMF.piFin inErrLaw
  let cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m) := Vector.ofFn fun r =>
    ⟨a r, a r ⬝ᵥ s.coeffs +
      (((q / t : ℕ) : ℤ) * (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ) + eIn r : ZMod q)⟩
  let out := lweToBGVSlots t b_pk b expKeys keys.babyKeys keys.giantKeys keys.swapKey diagSame
    diagCross cts
  pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s out) ≠ expected))

open Classical in
/-- End-to-end probabilistic decoding-failure game for `bgvEvalLUT`: samples `(s, s_in)`, fresh
uniform mask `a`, input error `v`, active `t`-scaled BSGS/swap keys via
`SlotBatching.fullLinearKeyLaw`, expansion keys via `CoeffExpansion.expandKSKLaw`, and
bootstrapping/LWE key-switching keys via `TFHE.tfheEvalKeyLaw`, encrypts
`(batchEquiv hm ζ hprim).symm u` via `BGV.encrypt`, runs `bgvEvalLUT`, and returns `true` iff the
decrypted slot vector differs from `g`. -/
@[expose] noncomputable def bgvEvalLUTFailureGame
    {m t q n : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (sInLaw : PMF (Fin n → Bool))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sRLWELaw
  let s_in ← sInLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inErrLaw
  let keys ← fullLinearKeyLaw t b ℓ n₁ n₂ s babyErrLaw giantErrLaw swapErrLaw
  let expKeys ← expandKSKLaw le_rfl ℓ_pk b_pk (expErrLaw.map (castPoly (q := q))) s
  let ek ← tfheEvalKeyLaw b_g b_ks s s_in bkErrLaw kskErrLaw
  let ct := BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)
  let out := bgvEvalLUT t b b_g b_ks b_pk keys.babyKeys keys.giantKeys keys.swapKey diagSameS2C
    diagCrossS2C ek.bk ek.ksk f expKeys diagSameC2S diagCrossC2S ct
  pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s out) ≠ g))

/-! ### 2. Forward `bgvSlotsToLWE` Failure Bounds -/

/-- General tail union bound for `bgvSlotsToLWEFailureGame`: bounds the probability that any
extracted LWE ciphertext exceeds noise budget `B_out` (with
`bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d (t / 2 + t * B_in) ≤ B_out`) by
`δ_in + (∑ j, ℓ * δ_baby j) + (∑ i, ℓ * δ_giant i) + ℓ * δ_swap`. -/
theorem succProbability_bgvSlotsToLWEFailureGame_le {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_in B_out : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hB_out : bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d (t / 2 + t * B_in) ≤ B_out)
    (δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0) (δ_swap : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap) :
    (bgvSlotsToLWEFailureGame hm ζ hprim b ℓ n₁ n₂ B_out sRLWELaw inErrLaw babyErrLaw giantErrLaw
        swapErrLaw diagSame diagCross u).succProbability ≤
      δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [bgvSlotsToLWEFailureGame, pmf_norm, add_assoc]
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} {true}
      (((∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        ((∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap) : ℝ≥0) : ℝ≥0∞)
      fun v _ hv => ?_).trans (add_le_add hin le_rfl)
  refine (SlotBatching.toOuterMeasure_fullLinearKeyLaw_bind_le t s babyErrLaw giantErrLaw
      swapErrLaw δ_baby δ_giant δ_swap 0 hbaby hgiant hswap {true} _ fun keys
        ⟨e_baby, hb_k, hb_b⟩ ⟨e_giant, hg_k, hg_b⟩ ⟨e_swap, hs_k, hs_b⟩ => by
      have hmid := bgvSlotsToLWE_phase_and_noise_le hm ζ hprim (fun _ => hn) (fun _ => hq) s
        keys.babyKeys e_baby (fun _ => hb_k) (fun _ => hb_b) keys.giantKeys e_giant (fun _ => hg_k)
        (fun _ => hg_b) keys.swapKey e_swap (fun _ => hs_k) (fun _ => hs_b) diagSame diagCross
        (fun _ => hSame_mod) (fun _ => hCross_mod) (fun _ => hSame_bd) (fun _ => hCross_bd)
        (BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)) u _
        (fun _ => BGV.phase_encrypt t s a v _)
        (fun _ => by rw [map_add, castPoly_centerLiftPoly, BGV.castPoly_smul_nat,
          CharP.cast_eq_zero, zero_smul, add_zero])
        (fun _ i => BGV.abs_encrypt_phase_le (B_e := B_in) _ (not_not.mp hv) i)
      have hall : ∀ r : Fin (2 ^ m), ∃ e_r : ℤ,
          (bgvSlotsToLWE t b keys.babyKeys keys.giantKeys keys.swapKey diagSame diagCross
            (BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm u)))[r.val].phase s.coeffs =
            (((q / t : ℕ) : ℤ) *
              ((u ((slotIndexEquiv hm).symm r).1 ((slotIndexEquiv hm).symm r).2).val : ℤ) +
              e_r : ZMod q) ∧
          |e_r| ≤ (B_out : ℤ) := fun r => by
        obtain ⟨e_r, hph_r, hbd_r⟩ := hmid r
        exact ⟨e_r, hph_r, hbd_r.trans (Nat.cast_le.mpr hB_out)⟩
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
        simp only [Set.mem_singleton_iff, decide_eq_true_eq]
        rintro ⟨r, hr⟩
        exact hr (hall r))]
      exact le_rfl).trans_eq ?_
  rw [add_zero, add_assoc]

/-- Sub-Gaussian specialization for `bgvSlotsToLWEFailureGame` using
`CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le` on input and `t`-scaled BSGS/swap key-switching error
coefficients. -/
theorem succProbability_bgvSlotsToLWEFailureGame_le_of_subgaussian
    {m t q : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_in Ω_baby Ω_giant Ω_swap : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [Finite Ω_swap] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b ℓ n₁ n₂ B_ksk B_d B_in B_out : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2) (hq : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (hsub_swap :
      ∀ r, HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap r).toMeasure)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hB_out : bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d (t / 2 + t * B_in) ≤ B_out) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      ((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))
    (bgvSlotsToLWEFailureGame hm ζ hprim b ℓ n₁ n₂ B_out sRLWELaw
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j =>
          (Probability.PMF.pi (μ_baby j)).map fun ω => Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun r => val_swap (ω r))
        diagSame diagCross u).succProbability ≤
      tail B_in σ_in + ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) +
        (ℓ : ℝ≥0) * tail B_ksk σ_swap := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_bgvSlotsToLWEFailureGame_le hm ζ hprim b ℓ n₁ n₂ B_ksk B_d B_in B_out hn hq
      sRLWELaw _ _ _ _ diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd u hB_out _
      (fun _ => _) (fun _ => _) _
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_in μ_in σ_in B_in hsub_in)
      (fun j =>
        CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_baby (μ_baby j) σ_baby B_ksk (hsub_baby j))
      (fun i =>
        CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_giant (μ_giant i) σ_giant B_ksk
          (hsub_giant i))
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_swap μ_swap σ_swap B_ksk hsub_swap)

/-! ### 3. Inverse `lweToBGVSlots` Failure Bounds and Exact Noise-Shift Failure -/

private theorem toOuterMeasure_lweToBGVSlotsGame_le
    {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk)) (hq_lin : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : Fin (2 ^ m) → PMF ℤ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (w : Fin (2 ^ m) → ZMod t) (expected : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (ev : Set Bool)
    (δ_exp : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (δ_swap : ℝ≥0) (δ_in : Fin (2 ^ m) → ℝ≥0)
    (hexp : expErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_exp : ℤ)} ≤ δ_exp)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap)
    (hin : ∀ r, (inErrLaw r).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in r)
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in < q)
    (hev : decide ((fun row col => w (slotIndex m row col)) ≠ expected) ∉ ev) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (lweToBGVSlotsFailureGame hm ζ hprim b_pk ℓ_pk b ℓ n₁ n₂ sRLWELaw expErrLaw babyErrLaw
        giantErrLaw swapErrLaw inErrLaw diagSame diagCross w expected).toOuterMeasure ev ≤
      (((m * ℓ_pk : ℝ≥0) * δ_exp + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap +
        ∑ r : Fin (2 ^ m), δ_in r : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have hbad_in : (Probability.PMF.piFin inErrLaw).toOuterMeasure
      {eIn | ¬ ∀ r, |eIn r| ≤ (B_in : ℤ)} ≤ ((∑ r : Fin (2 ^ m), δ_in r : ℝ≥0) : ℝ≥0∞) := by
    have hsub : {eIn : Fin (2 ^ m) → ℤ | ¬ ∀ r, |eIn r| ≤ (B_in : ℤ)} ⊆
        {eIn | ∃ r, eIn r ∈ {e | ¬ |e| ≤ (B_in : ℤ)}} := fun _ h => not_forall.mp h
    refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
      ((Probability.PMF.toOuterMeasure_piFin_exists_le inErrLaw _).trans ?_)
    push_cast
    exact Finset.sum_le_sum fun r _ => hin r
  dsimp only
  simp only [lweToBGVSlotsFailureGame, pmf_norm, add_assoc]
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s =>
    (toOuterMeasure_expandKSKLaw_bind_le le_rfl s expErrLaw (δ_exp := δ_exp)
      (errRest := (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap +
        ∑ r : Fin (2 ^ m), δ_in r) (fun _ => hexp) ev _ fun expKeys hexpK =>
    SlotBatching.toOuterMeasure_fullLinearKeyLaw_bind_le t s babyErrLaw giantErrLaw swapErrLaw
      δ_baby δ_giant δ_swap (∑ r : Fin (2 ^ m), δ_in r) hbaby hgiant hswap ev _
      fun keys ⟨e_baby, hb_k, hb_b⟩ ⟨e_giant, hg_k, hg_b⟩ ⟨e_swap, hs_k, hs_b⟩ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_).trans_eq (by simp only [add_assoc])
  refine (PMF.toOuterMeasure_bind_le_add _ _ {eIn | ¬ ∀ r, |eIn r| ≤ (B_in : ℤ)} ev 0
      fun eIn _ heIn => ?_).trans (by simpa only [add_zero] using hbad_in)
  have hEq : batchEquiv hm ζ hprim (BGV.decrypt t s (lweToBGVSlots t b_pk b expKeys keys.babyKeys
      keys.giantKeys keys.swapKey diagSame diagCross (Vector.ofFn fun r =>
        ⟨a r, a r ⬝ᵥ s.coeffs +
          (((q / t : ℕ) : ℤ) * (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ) + eIn r : ZMod q)⟩))) =
      fun row col => w (slotIndex m row col) :=
    funext fun row => funext fun col =>
      bgv_batchEquiv_decrypt_lweToBGVSlots hm hq_odd hq_cop ζ hprim hn hq_pk hq_lin s expKeys
        hexpK keys.babyKeys e_baby hb_k hb_b keys.giantKeys e_giant hg_k hg_b keys.swapKey e_swap
        hs_k hs_b diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd _ w eIn
        (fun r => by simp [LWECiphertext.phase]) (not_not.mp heIn) hdec row col
  rw [PMF.toOuterMeasure_pure_apply, hEq, ite_eq_right hev]

/-- General tail union bound for `lweToBGVSlotsFailureGame` (`NeZero q` derived from `hdec`). -/
theorem succProbability_lweToBGVSlotsFailureGame_le
    {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk)) (hq_lin : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : Fin (2 ^ m) → PMF ℤ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (w : Fin (2 ^ m) → ZMod t)
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in < q)
    (δ_exp : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (δ_swap : ℝ≥0) (δ_in : Fin (2 ^ m) → ℝ≥0)
    (hexp : expErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_exp : ℤ)} ≤ δ_exp)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap)
    (hin : ∀ r, (inErrLaw r).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in r) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (lweToBGVSlotsFailureGame hm ζ hprim b_pk ℓ_pk b ℓ n₁ n₂ sRLWELaw expErrLaw babyErrLaw
        giantErrLaw swapErrLaw inErrLaw diagSame diagCross w
        (fun row col => w (slotIndex m row col))).succProbability ≤
      (m * ℓ_pk : ℝ≥0) * δ_exp + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap +
        ∑ r : Fin (2 ^ m), δ_in r :=
  Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_lweToBGVSlotsGame_le hm hq_odd hq_cop ζ hprim b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk
      B_d B_in hn hq_pk hq_lin sRLWELaw expErrLaw babyErrLaw giantErrLaw swapErrLaw inErrLaw
      diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd w _ {true} δ_exp δ_baby δ_giant
      δ_swap δ_in hexp hbaby hgiant hswap hin hdec (by simp))

/-- Sub-Gaussian specialization for `lweToBGVSlotsFailureGame` (`NeZero q` derived from `hdec`). -/
theorem succProbability_lweToBGVSlotsFailureGame_le_of_subgaussian
    {m t q : ℕ} [Fact t.Prime]
    {Ω_exp Ω_baby Ω_giant Ω_swap Ω_in : Type*}
    [Finite Ω_exp] [MeasurableSpace Ω_exp] [MeasurableSingletonClass Ω_exp]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [Finite Ω_swap] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk)) (hq_lin : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_exp : Fin (2 ^ m) → PMF Ω_exp) (val_exp : Ω_exp → ℤ) (σ_exp : ℝ≥0)
    (hsub_exp : ∀ r, HasSubgaussianMGF (fun x => (val_exp x : ℝ)) (σ_exp ^ 2) (μ_exp r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (hsub_swap :
      ∀ r, HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap r).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (w : Fin (2 ^ m) → ZMod t)
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let scalarTail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))
    let tail (B : ℕ) (σ : ℝ≥0) := ((2 ^ m : ℕ) : ℝ≥0) * scalarTail B σ
    (lweToBGVSlotsFailureGame hm ζ hprim b_pk ℓ_pk b ℓ n₁ n₂ sRLWELaw
        ((Probability.PMF.pi μ_exp).map fun ω => Negacyclic.ofCoeffs fun r => val_exp (ω r))
        (fun j =>
          (Probability.PMF.pi (μ_baby j)).map fun ω => Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun r => val_swap (ω r))
        (fun r => (μ_in r).map val_in) diagSame diagCross w
        (fun row col => w (slotIndex m row col))).succProbability ≤
      (m * ℓ_pk : ℝ≥0) * tail B_exp σ_exp +
        ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_giant) +
        (ℓ : ℝ≥0) * tail B_ksk σ_swap + ((2 ^ m : ℕ) : ℝ≥0) * scalarTail B_in σ_in := by
  have hin (r : Fin (2 ^ m)) : ((μ_in r).map val_in).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤
      Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) := by
    rw [PMF.toOuterMeasure_map_apply,
      ← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : val_in ⁻¹' {e | ¬ |e| ≤ (B_in : ℤ)} ⊆
        {x | ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} := fun x hx => by
      change ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|
      have hlt : (B_in : ℤ) < |val_in x| := lt_of_not_ge hx
      exact_mod_cast show (B_in : ℤ) + 1 ≤ |val_in x| by omega
    refine (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)).trans ?_
    simpa only [NNReal.coe_pow] using Probability.PMF.toOuterMeasure_abs_ge_toReal_le (μ_in r)
      (fun x => (val_in x : ℝ)) (σ_in ^ 2) (Nat.cast_nonneg (B_in + 1)) (hsub_in r)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    succProbability_lweToBGVSlotsFailureGame_le hm hq_odd hq_cop ζ hprim b_pk ℓ_pk B_exp b ℓ n₁ n₂
      B_ksk B_d B_in hn hq_pk hq_lin sRLWELaw _ _ _ _ _ diagSame diagCross hSame_mod hCross_mod
      hSame_bd hCross_bd w hdec _ (fun _ => _) (fun _ => _) _ (fun _ => _)
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_exp μ_exp σ_exp B_exp hsub_exp)
      (fun j =>
        CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_baby (μ_baby j) σ_baby B_ksk (hsub_baby j))
      (fun i =>
        CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_giant (μ_giant i) σ_giant B_ksk
          (hsub_giant i))
      (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_swap μ_swap σ_swap B_ksk hsub_swap) hin

/-- Exact `= 1` failure probability for `lweToBGVSlotsFailureGame` at the true target
`fun row col => w (slotIndex m row col)` under a `(q / t)`-scaled pre-twisted input error shift
redirecting the plaintext to `w' ≠ w` while all base errors stay supported within
`(B_exp, B_ksk, B_in)`. -/
theorem succProbability_lweToBGVSlotsFailureGame_shift_eq_one
    {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in : ℕ) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk)) (hq_lin : q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : Fin (2 ^ m) → PMF ℤ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSame_mod : ∀ i j, castPoly (q := t) (diagSame i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCross_mod : ∀ i j, castPoly (q := t) (diagCross i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSame_bd : ∀ i j idx, |(diagSame i j).coeffs idx| ≤ B_d)
    (hCross_bd : ∀ i j idx, |(diagCross i j).coeffs idx| ≤ B_d)
    (w w' : Fin (2 ^ m) → ZMod t) (hne : w' ≠ w)
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d B_in < q)
    (hexp : expErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_exp : ℤ)} ≤ 0)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hgiant : ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hin : ∀ r, (inErrLaw r).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ 0) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let shift (r : Fin (2 ^ m)) : ℤ :=
      ((q / t : ℕ) : ℤ) *
        ((((-(q % t : ℕ) : ZMod t)⁻¹ * w' r).val : ℤ) -
          (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ))
    (lweToBGVSlotsFailureGame hm ζ hprim b_pk ℓ_pk b ℓ n₁ n₂ sRLWELaw expErrLaw babyErrLaw
        giantErrLaw swapErrLaw (fun r => (inErrLaw r).map (shift r + ·)) diagSame diagCross w
        (fun row col => w (slotIndex m row col))).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  dsimp only
  let shift (r : Fin (2 ^ m)) : ℤ :=
    ((q / t : ℕ) : ℤ) *
      ((((-(q % t : ℕ) : ZMod t)⁻¹ * w' r).val : ℤ) -
        (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ))
  have hpi := Probability.PMF.piFin_map inErrLaw (fun r e => shift r + e)
  have hcts (s : Negacyclic (ZMod q) (2 ^ m)) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
      (eIn : Fin (2 ^ m) → ℤ) :
      (Vector.ofFn fun r : Fin (2 ^ m) => (⟨a r, a r ⬝ᵥ s.coeffs +
          ((((q / t : ℕ) : ℤ) * (((-(q % t : ℕ) : ZMod t)⁻¹ * w r).val : ℤ) : ZMod q) +
            ((shift r + eIn r : ℤ) : ZMod q))⟩ :
        LWECiphertext (2 ^ m) q)) =
      Vector.ofFn fun r : Fin (2 ^ m) => (⟨a r, a r ⬝ᵥ s.coeffs +
          (((q / t : ℕ) : ℤ) * (((-(q % t : ℕ) : ZMod t)⁻¹ * w' r).val : ℤ) + eIn r : ZMod q)⟩ :
        LWECiphertext (2 ^ m) q) :=
    congrArg Vector.ofFn (funext fun r => congrArg (LWECiphertext.mk (a r)) (by
      simp only [shift]
      push_cast
      ring))
  have hgame : lweToBGVSlotsFailureGame hm ζ hprim b_pk ℓ_pk b ℓ n₁ n₂ sRLWELaw expErrLaw
        babyErrLaw giantErrLaw swapErrLaw (fun r => (inErrLaw r).map (shift r + ·))
        diagSame diagCross w (fun row col => w (slotIndex m row col)) =
      lweToBGVSlotsFailureGame hm ζ hprim b_pk ℓ_pk b ℓ n₁ n₂ sRLWELaw expErrLaw babyErrLaw
        giantErrLaw swapErrLaw inErrLaw diagSame diagCross w'
        (fun row col => w (slotIndex m row col)) := by
    simp only [lweToBGVSlotsFailureGame, hpi, pmf_norm, PMF.bind_map, hcts]
  have hslot_ne : (fun row col => w' (slotIndex m row col)) ≠
      fun row col => w (slotIndex m row col) := fun h => hne <| funext fun r => by
    have hrc := congrFun (congrFun h ((slotIndexEquiv hm).symm r).1) ((slotIndexEquiv hm).symm r).2
    simpa only [← slotIndexEquiv_apply hm, Equiv.apply_symm_apply] using hrc
  rw [hgame]
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_lweToBGVSlotsGame_le hm hq_odd hq_cop ζ hprim b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk
      B_d B_in hn hq_pk hq_lin sRLWELaw expErrLaw babyErrLaw giantErrLaw swapErrLaw inErrLaw
      diagSame diagCross hSame_mod hCross_mod hSame_bd hCross_bd w' _ {false} 0 (fun _ => 0)
      (fun _ => 0) 0 (fun _ => 0) hexp hbaby hgiant hswap hin hdec
      (by simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hslot_ne,
        not_false_eq_true])

/-! ### 4. End-to-End `bgvEvalLUT` Failure Bounds -/

private theorem toOuterMeasure_bgvEvalLUT_bk_ksk_le
    {m t q n W b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk B_ksk B_d B_v B_rgsw B_lweks B_exp : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_lin : q ≤ 2 ^ (ℓ * b)) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool) (hwt : BitString.weight s_in ≤ W)
    (ct : Ciphertext (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly w)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hb_k : ∀ j : Fin n₁, j.val ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) s) (babyKeys j)
        (fun k => (t : ℤ) • e_baby j k))
    (hb_b : ∀ j k i, |(e_baby j k).coeffs i| ≤ B_ksk)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hg_k : ∀ i : Fin n₂, i.val * n₁ ≠ 0 →
      IsKSK b s (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) s) (giantKeys i)
        (fun k => (t : ℤ) • e_giant i k))
    (hg_b : ∀ i k l, |(e_giant i k).coeffs l| ≤ B_ksk)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (e_swap : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hs_k : IsKSK b s (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s) swapKey
      (fun j => (t : ℤ) • e_swap j))
    (hs_b : ∀ j i, |(e_swap j).coeffs i| ≤ B_ksk)
    (expKeys : ExpandKey m m q ℓ_pk) (hexpK : IsExpandKey le_rfl b_pk s expKeys B_exp)
    (diagSameS2C diagCrossS2C diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameS2C_mod : ∀ i j, castPoly (q := t) (diagSameS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r))
    (hCrossS2C_mod : ∀ i j, castPoly (q := t) (diagCrossS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r.rev))
    (hSameS2C_bd : ∀ i j idx, |(diagSameS2C i j).coeffs idx| ≤ B_d)
    (hCrossS2C_bd : ∀ i j idx, |(diagCrossS2C i j).coeffs idx| ≤ B_d)
    (hSameC2S_mod : ∀ i j, castPoly (q := t) (diagSameC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCrossC2S_mod : ∀ i j, castPoly (q := t) (diagCrossC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSameC2S_bd : ∀ i j idx, |(diagSameC2S i j).coeffs idx| ≤ B_d)
    (hCrossC2S_bd : ∀ i j idx, |(diagCrossC2S i j).coeffs idx| ≤ B_d)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin 2 → Fin (2 ^ m / 2) → ZMod (2 * 2 ^ m))
    (uEff gActual g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (tol : ℝ)
    (hmu : castPoly (q := t) w = (batchEquiv hm ζ hprim).symm uEff)
    (hw : ∀ i, |w.coeffs i| ≤ (B_v : ℤ))
    (hfg : ∀ row col, f (mSlot row col) =
      (((-(q % t : ℕ) : ZMod t)⁻¹ * gActual row col).val * (q / t : ℕ) : ℕ))
    (htol : ∀ row col, ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (uEff row col).val : ℝ) -
        (((mSlot row col).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ row col (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          ((bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_v +
            2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℝ) +
        (1 + (W : ℝ)) / 2 →
      f (mSlot row col + (δ : ZMod (2 * 2 ^ m))) = f (mSlot row col))
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
      (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw) < q)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ)) (δ_bk δ_ksk : ℝ≥0)
    (hbk : n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (ev : Set Bool) (hev : decide (gActual ≠ g) ∉ ev) :
    ((rgswVecLaw b_g s (fun i => if s_in i then 1 else 0) bkErrLaw).bind fun bk =>
      (lweKskLaw b_ks (binarySecret q s_in) s.coeffs kskErrLaw).bind fun ksk =>
        PMF.pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s
          (bgvEvalLUT t b b_g b_ks b_pk babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
            bk ksk f expKeys diagSameC2S diagCrossC2S ct)) ≠ g))).toOuterMeasure ev ≤
      (((if n ≠ 0 then δ_bk else 0) + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  have hwt_r : (BitString.weight s_in : ℝ) ≤ (W : ℝ) := by exact_mod_cast hwt
  have hksk_step {b_g' ℓ_g' : ℕ} (hq_g' : q ≤ 2 ^ (ℓ_g' * b_g'))
      (bk' : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g')
      (e₀' e₁' : Fin n → Fin ℓ_g' → Negacyclic ℤ (2 ^ m))
      (hbk' : IsBootstrappingKey b_g' s s_in bk' e₀' e₁')
      (he₀' : ∀ k j i, |(e₀' k j).coeffs i| ≤ (B_rgsw : ℤ))
      (he₁' : ∀ k j i, |(e₁' k j).coeffs i| ≤ (B_rgsw : ℤ))
      (hdec' : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
        (brNoiseBound n (2 ^ m) b_g' ℓ_g' B_rgsw) < q)
      (out : LWEKeySwitchKey (2 ^ m) n q ℓ_ks → Ciphertext (2 ^ m) q)
      (hout : ∀ ksk, out ksk = bgvEvalLUT t b b_g' b_ks b_pk babyKeys giantKeys swapKey diagSameS2C
        diagCrossS2C bk' ksk f expKeys diagSameC2S diagCrossC2S ct) :
      ((lweKskLaw b_ks (binarySecret q s_in) s.coeffs kskErrLaw).bind fun ksk =>
        PMF.pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s (out ksk)) ≠ g))).toOuterMeasure
          ev ≤ (δ_ksk : ℝ≥0∞) :=
    toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in) s.coeffs kskErrLaw
      δ_ksk ev _ hksk fun ksk ⟨e_ksk, hksk_k, he_ksk⟩ => by
      have hEq : batchEquiv hm ζ hprim (BGV.decrypt t s (out ksk)) = gActual := by
        rw [hout ksk]
        exact funext fun row => funext fun col =>
          bgv_batchEquiv_decrypt_bgvEvalLUT hm hq_odd hq_cop ζ hprim hn hq_lin hq_g' hq_ks hq_pk s
            s_in babyKeys e_baby hb_k hb_b giantKeys e_giant hg_k hg_b swapKey e_swap hs_k hs_b
            diagSameS2C diagCrossS2C hSameS2C_mod hCrossS2C_mod hSameS2C_bd hCrossS2C_bd
            bk' e₀' e₁' hbk' he₀' he₁' ksk e_ksk hksk_k he_ksk f hf mSlot gActual tol hfg expKeys
            hexpK diagSameC2S diagCrossC2S hSameC2S_mod hCrossC2S_mod hSameC2S_bd hCrossC2S_bd
            ct uEff w hph hmu hw htol (fun r c δ hδ => hflat r c δ (by linarith)) hdec' row col
      rw [PMF.toOuterMeasure_pure_apply, hEq, ite_eq_right hev]
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_right (not_not.mpr rfl), zero_add]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun bk =>
      hksk_step (by simpa only [mul_one] using Nat.lt_two_pow_self.le : q ≤ 2 ^ (q * 1))
        Fin.elim0 Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
        (by simpa only [brNoiseBound, zero_mul] using hdec) _
        (fun _ => by simp only [bgvEvalLUT, lweEvalLUT, blindRotate_eq, Fin.foldl_zero])
  · rw [ite_eq_left hn0]
    exact toOuterMeasure_rgswVec_bind_le b_g B_rgsw s (fun i => if s_in i then 1 else 0)
      bkErrLaw δ_bk δ_ksk ev _ (hbk hn0) fun bk ⟨e₀, e₁, hbk_k, he₀, he₁⟩ =>
        hksk_step (hq_g hn0) bk e₀ e₁ hbk_k he₀ he₁ hdec _ (fun _ => rfl)

private theorem toOuterMeasure_bgvEvalLUTFailureGame_le
    {m t q n W b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk B_ksk B_d B_in B_v B_rgsw B_lweks B_exp : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_lin : q ≤ 2 ^ (ℓ * b)) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (sInLaw : PMF (Fin n → Bool))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (shift : Negacyclic ℤ (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameS2C_mod : ∀ i j, castPoly (q := t) (diagSameS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r))
    (hCrossS2C_mod : ∀ i j, castPoly (q := t) (diagCrossS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r.rev))
    (hSameS2C_bd : ∀ i j idx, |(diagSameS2C i j).coeffs idx| ≤ B_d)
    (hCrossS2C_bd : ∀ i j idx, |(diagCrossS2C i j).coeffs idx| ≤ B_d)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin 2 → Fin (2 ^ m / 2) → ZMod (2 * 2 ^ m))
    (u uEff gActual g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (tol : ℝ)
    (hshift : ∀ (s : Negacyclic (ZMod q) (2 ^ m)) a v, (∀ i, |v.coeffs i| ≤ (B_in : ℤ)) →
      ∃ w : Negacyclic ℤ (2 ^ m),
        (BGV.encrypt t s a (v + shift) ((batchEquiv hm ζ hprim).symm u)).phase s = castPoly w ∧
        castPoly (q := t) w = (batchEquiv hm ζ hprim).symm uEff ∧
        ∀ i, |w.coeffs i| ≤ (B_v : ℤ))
    (hfg : ∀ row col, f (mSlot row col) =
      (((-(q % t : ℕ) : ZMod t)⁻¹ * gActual row col).val * (q / t : ℕ) : ℕ))
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameC2S_mod : ∀ i j, castPoly (q := t) (diagSameC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCrossC2S_mod : ∀ i j, castPoly (q := t) (diagCrossC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSameC2S_bd : ∀ i j idx, |(diagSameC2S i j).coeffs idx| ≤ B_d)
    (hCrossC2S_bd : ∀ i j idx, |(diagCrossC2S i j).coeffs idx| ≤ B_d)
    (htol : ∀ row col, ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (uEff row col).val : ℝ) -
        (((mSlot row col).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ row col (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          ((bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d B_v +
            2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℝ) +
        (1 + (W : ℝ)) / 2 →
      f (mSlot row col + (δ : ZMod (2 * 2 ^ m))) = f (mSlot row col))
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
      (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw) < q)
    (ev : Set Bool) (hev : decide (gActual ≠ g) ∉ ev)
    (δ_s δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (δ_swap δ_exp δ_bk δ_ksk : ℝ≥0)
    (hs_in : W < n → sInLaw.toOuterMeasure {s_in | ¬ BitString.weight s_in ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap)
    (hexp : expErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_exp : ℤ)} ≤ δ_exp)
    (hbk : n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bgvEvalLUTFailureGame hm ζ hprim b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk sRLWELaw sInLaw
        (inErrLaw.map (· + shift)) babyErrLaw giantErrLaw swapErrLaw expErrLaw bkErrLaw kskErrLaw
        diagSameS2C diagCrossS2C f diagSameC2S diagCrossC2S u g).toOuterMeasure ev ≤
      (((if W < n then δ_s else 0) + δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap +
        (m * ℓ_pk : ℝ≥0) * δ_exp + (if n ≠ 0 then δ_bk else 0) + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  dsimp only
  simp only [bgvEvalLUTFailureGame, tfheEvalKeyLaw, bkLaw, pmf_norm, add_assoc]
  set rest : ℝ≥0 := δ_in + ((∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
    ((∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) +
      ((ℓ : ℝ≥0) * δ_swap + ((m * ℓ_pk : ℝ≥0) * δ_exp + ((if n ≠ 0 then δ_bk else 0) + δ_ksk)))))
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s => ?_
  have hwt_peel (s_in : Fin n → Bool) (hwt : BitString.weight s_in ≤ W) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun v =>
        (fullLinearKeyLaw t b ℓ n₁ n₂ s babyErrLaw giantErrLaw swapErrLaw).bind fun keys =>
        (expandKSKLaw le_rfl ℓ_pk b_pk (expErrLaw.map (castPoly (q := q))) s).bind fun expKeys =>
        (rgswVecLaw b_g s (fun i => if s_in i then 1 else 0) bkErrLaw).bind fun bk =>
        (lweKskLaw b_ks (binarySecret q s_in) s.coeffs kskErrLaw).bind fun ksk =>
        PMF.pure (decide (batchEquiv hm ζ hprim (BGV.decrypt t s
          (bgvEvalLUT t b b_g b_ks b_pk keys.babyKeys keys.giantKeys keys.swapKey diagSameS2C
            diagCrossS2C bk ksk f expKeys diagSameC2S diagCrossC2S
            (BGV.encrypt t s a (v + shift) ((batchEquiv hm ζ hprim).symm u)))) ≠ g))).toOuterMeasure
          ev ≤ (rest : ℝ≥0∞) :=
    PMF.toOuterMeasure_bind_le _ _ _ fun a => by
    rw [show rest = δ_in + _ from rfl, ENNReal.coe_add]
    refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ev _
      fun v _ hv => (hshift s a v (not_not.mp hv)).elim fun w ⟨hph, hmu, hw⟩ =>
      (SlotBatching.toOuterMeasure_fullLinearKeyLaw_bind_le t s babyErrLaw giantErrLaw
        swapErrLaw δ_baby δ_giant δ_swap
        ((m * ℓ_pk : ℝ≥0) * δ_exp + (if n ≠ 0 then δ_bk else 0) + δ_ksk) hbaby hgiant hswap ev _
        fun keys ⟨e_baby, hb_k, hb_b⟩ ⟨e_giant, hg_k, hg_b⟩ ⟨e_swap, hs_k, hs_b⟩ =>
        (toOuterMeasure_expandKSKLaw_bind_le le_rfl s expErrLaw (δ_exp := δ_exp)
          (errRest := (if n ≠ 0 then δ_bk else 0) + δ_ksk) (fun _ => hexp) ev _
          fun expKeys hexpK =>
          toOuterMeasure_bgvEvalLUT_bk_ksk_le hm hq_odd hq_cop ζ hprim hn hq_lin hq_g hq_ks hq_pk
            s s_in hwt _ w hph keys.babyKeys e_baby hb_k hb_b keys.giantKeys e_giant hg_k hg_b
            keys.swapKey e_swap hs_k hs_b expKeys hexpK diagSameS2C diagCrossS2C diagSameC2S
            diagCrossC2S hSameS2C_mod hCrossS2C_mod hSameS2C_bd hCrossS2C_bd hSameC2S_mod
            hCrossC2S_mod hSameC2S_bd hCrossC2S_bd f hf mSlot uEff gActual g tol hmu hw hfg htol
            hflat hdec bkErrLaw kskErrLaw δ_bk δ_ksk hbk hksk ev hev).trans_eq
          (by simp only [add_assoc])).trans_eq (by simp only [add_assoc])).trans
      (add_le_add hin le_rfl)
  by_cases hWn : W < n
  · rw [ite_eq_left hWn, ENNReal.coe_add]
    exact (PMF.toOuterMeasure_bind_le_add sInLaw _ {s_in | ¬ BitString.weight s_in ≤ W} ev _
      fun s_in _ hs_in' => hwt_peel s_in (not_not.mp hs_in')).trans (add_le_add (hs_in hWn) le_rfl)
  · rw [ite_eq_right hWn, zero_add]
    exact PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
      hwt_peel s_in ((BitString.weight_le_length s_in).trans (not_lt.mp hWn))

/-- General tail union bound for end-to-end `bgvEvalLUTFailureGame` (`NeZero q` derived from
`hdec`): combines binary-secret Hamming weight (guarded by `W < n →`, contributing `0` when
`n ≤ W`), input, active `t`-scaled BSGS/swap key, `TreePack` expansion key, RGSW bootstrapping key
(guarded by `n ≠ 0 →`, contributing `0` at `n = 0`), and LWE key-switching key tails through
`bgv_batchEquiv_decrypt_bgvEvalLUT`. -/
theorem succProbability_bgvEvalLUTFailureGame_le
    {m t q n W b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk B_ksk B_d B_in B_rgsw B_lweks B_exp : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_lin : q ≤ 2 ^ (ℓ * b)) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (sInLaw : PMF (Fin n → Bool))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (expErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameS2C_mod : ∀ i j, castPoly (q := t) (diagSameS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r))
    (hCrossS2C_mod : ∀ i j, castPoly (q := t) (diagCrossS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r.rev))
    (hSameS2C_bd : ∀ i j idx, |(diagSameS2C i j).coeffs idx| ≤ B_d)
    (hCrossS2C_bd : ∀ i j idx, |(diagCrossS2C i j).coeffs idx| ≤ B_d)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin 2 → Fin (2 ^ m / 2) → ZMod (2 * 2 ^ m))
    (u g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (tol : ℝ)
    (hfg : ∀ row col, f (mSlot row col) =
      (((-(q % t : ℕ) : ZMod t)⁻¹ * g row col).val * (q / t : ℕ) : ℕ))
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameC2S_mod : ∀ i j, castPoly (q := t) (diagSameC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCrossC2S_mod : ∀ i j, castPoly (q := t) (diagCrossC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSameC2S_bd : ∀ i j idx, |(diagSameC2S i j).coeffs idx| ≤ B_d)
    (hCrossC2S_bd : ∀ i j idx, |(diagCrossC2S i j).coeffs idx| ≤ B_d)
    (htol : ∀ row col, ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (u row col).val : ℝ) -
        (((mSlot row col).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ row col (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          ((bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d (t / 2 + t * B_in) +
            2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℝ) +
        (1 + (W : ℝ)) / 2 →
      f (mSlot row col + (δ : ZMod (2 * 2 ^ m))) = f (mSlot row col))
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
      (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw) < q)
    (δ_s δ_in : ℝ≥0) (δ_baby : Fin (n₁ - 1) → ℝ≥0) (δ_giant : Fin (n₂ - 1) → ℝ≥0)
    (δ_swap δ_exp δ_bk δ_ksk : ℝ≥0)
    (hs_in : W < n → sInLaw.toOuterMeasure {s_in | ¬ BitString.weight s_in ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbaby : ∀ j, (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_baby j)
    (hgiant :
      ∀ i, (giantErrLaw i).toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ksk : ℤ)} ≤ δ_giant i)
    (hswap : swapErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_swap)
    (hexp : expErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_exp : ℤ)} ≤ δ_exp)
    (hbk : n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (bgvEvalLUTFailureGame hm ζ hprim b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk sRLWELaw sInLaw
        inErrLaw babyErrLaw giantErrLaw swapErrLaw expErrLaw bkErrLaw kskErrLaw diagSameS2C
        diagCrossS2C f diagSameC2S diagCrossC2S u g).succProbability ≤
      (if W < n then δ_s else 0) + δ_in + (∑ j : Fin (n₁ - 1), (ℓ : ℝ≥0) * δ_baby j) +
        (∑ i : Fin (n₂ - 1), (ℓ : ℝ≥0) * δ_giant i) + (ℓ : ℝ≥0) * δ_swap +
        (m * ℓ_pk : ℝ≥0) * δ_exp + (if n ≠ 0 then δ_bk else 0) + δ_ksk := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have hgen := toOuterMeasure_bgvEvalLUTFailureGame_le hm hq_odd hq_cop ζ hprim hn hq_lin hq_g
    hq_ks hq_pk sRLWELaw sInLaw inErrLaw 0 babyErrLaw giantErrLaw swapErrLaw expErrLaw bkErrLaw
    kskErrLaw diagSameS2C diagCrossS2C hSameS2C_mod hCrossS2C_mod hSameS2C_bd hCrossS2C_bd f hf
    mSlot u u g g tol
    (fun s a v hv => ⟨centerLiftPoly _ + (t : ℤ) • v, by rw [add_zero, BGV.phase_encrypt],
      by rw [map_add, castPoly_centerLiftPoly, BGV.castPoly_smul_nat, CharP.cast_eq_zero,
        zero_smul, add_zero],
      fun i => BGV.abs_encrypt_phase_le _ hv i⟩)
    hfg diagSameC2S diagCrossC2S hSameC2S_mod hCrossC2S_mod hSameC2S_bd hCrossC2S_bd htol hflat
    hdec {true} (by simp) δ_s δ_in δ_baby δ_giant δ_swap δ_exp δ_bk δ_ksk hs_in hin hbaby hgiant
    hswap hexp hbk hksk
  rw [show (inErrLaw.map (· + 0)) = inErrLaw from
    (congrArg inErrLaw.map (funext add_zero)).trans (PMF.map_id inErrLaw)] at hgen
  exact Game.succProbability_le_of_toOuterMeasure_true_le hgen

/-- Sub-Gaussian specialization for end-to-end `bgvEvalLUTFailureGame` (`NeZero q` derived from
`hdec`; `hq_g` guarded by `n ≠ 0 →`, with the `bk` tail vanishing at `n = 0`, and `hs_in` guarded
by `W < n →`, with `δ_s` vanishing when `n ≤ W`): reuses
`CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`, `TFHE.bkErrLawOfCoeff_tail_subgaussian_le`, and
`TFHE.kskErrLaw_tail_subgaussian_le`. -/
theorem succProbability_bgvEvalLUTFailureGame_le_of_subgaussian
    {m t q n W b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk B_ksk B_d B_in B_rgsw B_lweks B_exp : ℕ}
    [Fact t.Prime]
    {Ω_in Ω_baby Ω_giant Ω_swap Ω_exp Ω_bk Ω_ksk : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_baby] [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [Finite Ω_giant] [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [Finite Ω_swap] [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [Finite Ω_exp] [MeasurableSpace Ω_exp] [MeasurableSingletonClass Ω_exp]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (hm : 1 ≤ m) (hq_odd : Odd q) (hq_cop : Nat.Coprime q t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_lin : q ≤ 2 ^ (ℓ * b)) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (sInLaw : PMF (Fin n → Bool))
    (δ_s : ℝ≥0) (hs_in : W < n → sInLaw.toOuterMeasure {s_in | ¬ BitString.weight s_in ≤ W} ≤ δ_s)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_baby : Fin (n₁ - 1) → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (hsub_baby :
      ∀ j r, HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j r).toMeasure)
    (μ_giant : Fin (n₂ - 1) → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (hsub_giant :
      ∀ i r, HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i r).toMeasure)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (hsub_swap :
      ∀ r, HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap r).toMeasure)
    (μ_exp : Fin (2 ^ m) → PMF Ω_exp) (val_exp : Ω_exp → ℤ) (σ_exp : ℝ≥0)
    (hsub_exp : ∀ r, HasSubgaussianMGF (fun x => (val_exp x : ℝ)) (σ_exp ^ 2) (μ_exp r).toMeasure)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ_g → PMF Ω_bk) (σ_bk : ℝ≥0)
    (hsub_bk :
      ∀ k idx, HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_ksk : ∀ jr, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameS2C_mod : ∀ i j, castPoly (q := t) (diagSameS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r))
    (hCrossS2C_mod : ∀ i j, castPoly (q := t) (diagCrossS2C i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.slotToCoeffMat hm ζ hprim r r.rev))
    (hSameS2C_bd : ∀ i j idx, |(diagSameS2C i j).coeffs idx| ≤ B_d)
    (hCrossS2C_bd : ∀ i j idx, |(diagCrossS2C i j).coeffs idx| ≤ B_d)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin 2 → Fin (2 ^ m / 2) → ZMod (2 * 2 ^ m))
    (u g : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (tol : ℝ)
    (hfg : ∀ row col, f (mSlot row col) =
      (((-(q % t : ℕ) : ZMod t)⁻¹ * g row col).val * (q / t : ℕ) : ℕ))
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hSameC2S_mod : ∀ i j, castPoly (q := t) (diagSameC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r))
    (hCrossC2S_mod : ∀ i j, castPoly (q := t) (diagCrossC2S i j) =
      diagPoly hm ζ hprim n₁ i.val j.val (fun r => SlotBatching.coeffToSlotMat hm ζ hprim r r.rev))
    (hSameC2S_bd : ∀ i j idx, |(diagSameC2S i j).coeffs idx| ≤ B_d)
    (hCrossC2S_bd : ∀ i j idx, |(diagCrossC2S i j).coeffs idx| ≤ B_d)
    (htol : ∀ row col, ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * ((q / t : ℕ) * (u row col).val : ℝ) -
        (((mSlot row col).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ row col (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          ((bgvSlotsToLWENoiseBound m t q b ℓ n₁ n₂ B_ksk B_d (t / 2 + t * B_in) +
            2 ^ m * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℝ) +
        (1 + (W : ℝ)) / 2 →
      f (mSlot row col + (δ : ZMod (2 * 2 ^ m))) = f (mSlot row col))
    (hdec : 2 * lweToBGVSlotsNoiseBound m t q b_pk ℓ_pk B_exp b ℓ n₁ n₂ B_ksk B_d
      (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let polyTail (B : ℕ) (σ : ℝ≥0) :=
      ((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))
    (bgvEvalLUTFailureGame hm ζ hprim b ℓ n₁ n₂ b_g ℓ_g b_ks ℓ_ks b_pk ℓ_pk sRLWELaw sInLaw
        ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
        (fun j =>
          (Probability.PMF.pi (μ_baby j)).map fun ω => Negacyclic.ofCoeffs fun r => val_baby (ω r))
        (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
          Negacyclic.ofCoeffs fun r => val_giant (ω r))
        ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun r => val_swap (ω r))
        ((Probability.PMF.pi μ_exp).map fun ω => Negacyclic.ofCoeffs fun r => val_exp (ω r))
        (bkErrLawOfCoeff val_bk μ_bk)
        ((Probability.PMF.pi μ_ksk).map fun ω j r => val_ksk (ω (j, r)))
        diagSameS2C diagCrossS2C f diagSameC2S diagCrossC2S u g).succProbability ≤
      (if W < n then δ_s else 0) + polyTail B_in σ_in +
        ((n₁ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * polyTail B_ksk σ_baby) +
        ((n₂ - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * polyTail B_ksk σ_giant) +
        (ℓ : ℝ≥0) * polyTail B_ksk σ_swap + (m * ℓ_pk : ℝ≥0) * polyTail B_exp σ_exp +
        Real.toNNReal ((2 * n * ℓ_g * ((2 ^ m : ℕ) : ℝ)) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) := by
  have hgen := succProbability_bgvEvalLUTFailureGame_le hm hq_odd hq_cop ζ hprim hn hq_lin hq_g
    hq_ks hq_pk sRLWELaw sInLaw _ _ _ _ _ _ _ diagSameS2C diagCrossS2C hSameS2C_mod hCrossS2C_mod
    hSameS2C_bd hCrossS2C_bd f hf mSlot u g tol hfg diagSameC2S diagCrossC2S hSameC2S_mod
    hCrossC2S_mod hSameC2S_bd hCrossC2S_bd htol hflat hdec δ_s _ (fun _ => _) (fun _ => _) _ _ _ _
    hs_in
    (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_in μ_in σ_in B_in hsub_in)
    (fun j =>
      CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_baby (μ_baby j) σ_baby B_ksk (hsub_baby j))
    (fun i =>
      CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_giant (μ_giant i) σ_giant B_ksk (hsub_giant i))
    (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_swap μ_swap σ_swap B_ksk hsub_swap)
    (CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le val_exp μ_exp σ_exp B_exp hsub_exp)
    (fun _ => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ksk μ_ksk σ_ksk B_lweks hsub_ksk)
  by_cases hn0 : n = 0 <;>
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn0,
      ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, CharP.cast_eq_zero, mul_zero,
      zero_mul, Real.toNNReal_zero] using hgen

/-! ### 5. Closed Non-Vacuous and Boundary Witnesses -/

private def bgvLutQ : ℕ := 17 * 2 ^ 52 + 3
private def bgvLutSlots : Fin 2 → Fin 4 → ZMod 17 := ![![1, 5, 2, 6], ![6, 2, 5, 1]]
private def bgvLutTargets : Fin 2 → Fin 4 → ZMod 17 := ![![0, 1, 0, 1], ![1, 0, 1, 0]]
private def bgvLutIdx : Fin 2 → Fin 4 → ZMod 16 := ![![1, 5, 2, 6], ![6, 2, 5, 1]]
private def bgvLutSign (x : ZMod 16) : ℤ :=
  if x.val < 4 then 0 else if x.val < 8 then 1 else if x.val < 12 then 0 else -1
private def bgvLutFn (x : ZMod 16) : ZMod bgvLutQ :=
  ((11 * (bgvLutQ / 17) : ℕ) : ZMod bgvLutQ) * (bgvLutSign x : ZMod bgvLutQ)

private theorem bgvLutFn_negacyclic : IsNegacyclicLUT 8 bgvLutQ bgvLutFn := fun x => by
  have hs : bgvLutSign (x + 8) = -bgvLutSign x := by
    revert x
    decide
  change bgvLutFn (x + 8) = -bgvLutFn x
  rw [bgvLutFn, bgvLutFn, hs, Int.cast_neg, mul_neg]

private theorem bgvLut_q_props :
    Odd bgvLutQ ∧ bgvLutQ % 17 = 3 ∧ Nat.Coprime bgvLutQ 17 := by
  have hmod3 : bgvLutQ % 17 = 3 := by norm_num [bgvLutQ]
  refine ⟨⟨17 * 2 ^ 51 + 1, by norm_num [bgvLutQ]⟩, hmod3, ?_⟩
  rw [Nat.coprime_comm, (by decide : Nat.Prime 17).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
    hmod3]
  decide

private theorem bgvLut_htol (r : Fin 2) (c : Fin 4) : ∃ k : ℤ,
    |(2 * (2 ^ 3 : ℕ) : ℝ) / bgvLutQ * ((bgvLutQ / 17 : ℕ) * (bgvLutSlots r c).val : ℝ) -
      (((bgvLutIdx r c).val : ℝ) + (k : ℝ) * (2 * (2 ^ 3 : ℕ) : ℝ))| ≤ 2 / 5 := by
  have h1 : (bgvLutSlots r c).val = (bgvLutIdx r c).val ∧ (bgvLutIdx r c).val ≤ 6 := by
    revert r c
    decide
  have hsc : |(2 * (2 ^ 3 : ℕ) : ℝ) / bgvLutQ * ((bgvLutQ / 17 : ℕ) : ℝ) - 1| ≤ 1 / 15 := by
    rw [show (2 * (2 ^ 3 : ℕ) : ℝ) / bgvLutQ * ((bgvLutQ / 17 : ℕ) : ℝ) - 1 =
      -(2 ^ 52 + 3 : ℝ) / (17 * 2 ^ 52 + 3 : ℝ) by norm_num [bgvLutQ],
      abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_num
  refine ⟨0, ?_⟩
  have hre : (2 * (2 ^ 3 : ℕ) : ℝ) / bgvLutQ * ((bgvLutQ / 17 : ℕ) : ℝ) * (bgvLutSlots r c).val -
      (((bgvLutIdx r c).val : ℝ) + ((0 : ℤ) : ℝ) * (2 * (2 ^ 3 : ℕ) : ℝ)) =
    ((2 * (2 ^ 3 : ℕ) : ℝ) / bgvLutQ * ((bgvLutQ / 17 : ℕ) : ℝ) - 1) * (bgvLutIdx r c).val := by
    rw [h1.1]
    push_cast
    ring
  rw [← mul_assoc, hre, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact (mul_le_mul hsc (show ((bgvLutIdx r c).val : ℝ) ≤ 6 by exact_mod_cast h1.2)
    (Nat.cast_nonneg _) (by norm_num)).trans (by norm_num)

private theorem bgvLut_hflat (r : Fin 2) (c : Fin 4) (δ : ℤ) (hbd : |(δ : ℝ)| ≤ 3 / 2) :
    bgvLutFn (bgvLutIdx r c + (δ : ZMod 16)) = bgvLutFn (bgvLutIdx r c) := by
  have hδ : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    have hlt : (-2 : ℤ) < δ ∧ δ < 2 :=
      ⟨by exact_mod_cast (by linarith [(abs_le.mp hbd).1] : (-2 : ℝ) < δ),
       by exact_mod_cast (by linarith [(abs_le.mp hbd).2] : (δ : ℝ) < 2)⟩
    omega
  exact congrArg (fun z : ℤ => ((11 * (bgvLutQ / 17) : ℕ) : ZMod bgvLutQ) * (z : ZMod bgvLutQ))
    (by
      rcases hδ with rfl | rfl | rfl
      · revert r c
        decide
      · simp
      · revert r c
        decide)

private theorem bgvLut_scaledTail_le (c : ℝ) (hc : 0 ≤ c) :
    (Real.toNNReal (c * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤
      c / 131072 := by
  have hexp : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
    Real.exp_le_half_pow 18 (by norm_num)
  refine (Real.coe_toNNReal _ (by positivity)).trans_le ?_
  have h2 : 2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 131072 := by
    norm_num at hexp ⊢
    linarith
  nlinarith

private theorem bgvLut_unitTail_le :
    (Real.toNNReal (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) : ℝ) ≤
      1 / 131072 := by
  simpa only [one_mul, one_div] using bgvLut_scaledTail_le 1 (by norm_num)

private theorem bgvCoinPoly2_tail_zero :
    ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
      Negacyclic.ofCoeffs fun r => if ω r then (1 : ℤ) else -1).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [PMF.mem_support_map_iff] at he
  obtain ⟨ω, _, rfl⟩ := he
  exact hbad fun i => by
    dsimp only [Negacyclic.coeffs_ofCoeffs]
    cases ω i <;> decide

private theorem bgvCoinKsk24_tail_zero :
    ((Probability.PMF.pi fun _ : Fin 2 × Fin 4 => PMF.uniformOfFintype Bool).map
      fun ω j r => if ω (j, r) then (1 : ℤ) else -1).toOuterMeasure
      {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [PMF.mem_support_map_iff] at he
  obtain ⟨ω, _, rfl⟩ := he
  exact hbad fun j r => by
    dsimp only
    split_ifs <;> norm_num

-- W1a: Closed non-degenerate sub-Gaussian `< 1` witness for `bgvEvalLUTFailureGame` at `m = 3`
-- (`d = 8, h = 4, n₁ = n₂ = 2`), `t = 17`, `ζ = 3`, odd `q = 17 * 2 ^ 52 + 3` (`q % 17 = 3`,
-- coprime to `17`, non-unit pre-twist `(-(q % 17))⁻¹ = 11`), `b = 10, ℓ = 6`, `n = 1`, `W = 1`,
-- fair `±1` coin errors (`σ = 1, B = 5`), and a non-polynomial negacyclic threshold LUT.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    letI : NeZero bgvLutQ := ⟨by decide⟩
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let polyLaw := (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)
    let bkLaw := bkErrLawOfCoeff coin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 8 6) =>
      PMF.uniformOfFintype Bool)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 8 × Fin 6 => PMF.uniformOfFintype Bool).map
      fun ω j r => coin (ω (j, r))
    let s2cS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r))
    let s2cC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    let c2sS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r))
    let c2sC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    bgvLutQ % 17 = 3 ∧
      (bgvEvalLUTFailureGame (m := 3) (t := 17) (q := bgvLutQ) (n := 1) (by decide) 3 hprim
        10 6 2 2 10 6 10 6 10 6 (PMF.uniformOfFintype _) (PMF.pure ![true])
        polyLaw (fun _ => polyLaw) (fun _ => polyLaw) polyLaw polyLaw bkLaw kskLaw
        s2cS s2cC bgvLutFn c2sS c2sC bgvLutSlots bgvLutTargets).succProbability < 1 := by
  intro hprim coin polyLaw bkLaw kskLaw s2cS s2cC c2sS c2sC
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : NeZero bgvLutQ := ⟨by norm_num [bgvLutQ]⟩
  obtain ⟨hodd, hmod3, hcop⟩ := bgvLut_q_props
  have hsub := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_bgvEvalLUTFailureGame_le_of_subgaussian
    (m := 3) (t := 17) (q := bgvLutQ) (n := 1) (W := 1) (b := 10) (ℓ := 6) (n₁ := 2) (n₂ := 2)
    (b_g := 10) (ℓ_g := 6) (b_ks := 10) (ℓ_ks := 6) (b_pk := 10) (ℓ_pk := 6)
    (B_ksk := 5) (B_d := 8) (B_in := 5) (B_rgsw := 5) (B_lweks := 5) (B_exp := 5)
    (by decide) hodd hcop 3 hprim (by decide) (by decide) (fun _ => by decide) (by decide)
    (by decide) (PMF.uniformOfFintype _) (PMF.pure ![true]) 0 (fun h => by omega)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    (fun _ _ => PMF.uniformOfFintype Bool) coin 1 (fun _ _ => hsub)
    (fun _ _ => PMF.uniformOfFintype Bool) coin 1 (fun _ _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    coin (fun _ _ => PMF.uniformOfFintype Bool) 1 (fun _ _ => hsub)
    coin (fun _ => PMF.uniformOfFintype Bool) 1 (fun _ => hsub)
    s2cS s2cC (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    bgvLutFn bgvLutFn_negacyclic bgvLutIdx bgvLutSlots bgvLutTargets (2 / 5 : ℝ)
    (fun r c => by
      have hi17 : (-(3 : ℕ) : ZMod 17)⁻¹ = 11 :=
        (show (-(3 : ℕ) : ZMod 17) = 14 by decide) ▸ ZMod.inv_eq_of_mul_eq_one 17 14 11 (by decide)
      have hsign : bgvLutSign (bgvLutIdx r c) = (bgvLutTargets r c).val := by
        revert r c
        decide
      have hmul : (11 * bgvLutTargets r c).val = 11 * (bgvLutTargets r c).val := by
        revert r c
        decide
      rw [hmod3, hi17, bgvLutFn, hsign, hmul]
      push_cast
      ring)
    c2sS c2sC (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    bgvLut_htol (fun r c δ hδ => bgvLut_hflat r c δ (hδ.trans (by
      norm_num [bgvSlotsToLWENoiseBound, bsgsKsFactor, bgvLutQ])))
    (by norm_num [lweToBGVSlotsNoiseBound, TreePack.packLWEsScaledNoiseBound, brNoiseBound,
      bsgsKsFactor, bgvLutQ])
  refine ⟨hmod3, lt_of_le_of_lt hle ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  have h1 := bgvLut_unitTail_le
  have h2 := bgvLut_scaledTail_le 96 (by norm_num)
  have h3 := bgvLut_scaledTail_le 48 (by norm_num)
  norm_num at h1 h2 h3 ⊢
  linarith [max_le h1 (by norm_num : (0 : ℝ) ≤ 1 / 131072),
    max_le h2 (by norm_num : (0 : ℝ) ≤ 3 / 4096),
    max_le h3 (by norm_num : (0 : ℝ) ≤ 3 / 8192)]

-- W1b: Closed non-degenerate sub-Gaussian `< 1` witness for `bgvSlotsToLWEFailureGame` at `m = 3`,
-- `t = 17, ζ = 3, q = bgvLutQ (q % 17 = 3), n₁ = n₂ = 2, σ = 1, B = 5`, with `2 * B_out < q`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    letI : NeZero bgvLutQ := ⟨by decide⟩
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let polyLaw := (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)
    let s2cS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r))
    let s2cC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    let B_out := bgvSlotsToLWENoiseBound 3 17 bgvLutQ 10 6 2 2 5 8 (17 / 2 + 17 * 5)
    2 * B_out < bgvLutQ ∧
      (bgvSlotsToLWEFailureGame (m := 3) (t := 17) (q := bgvLutQ) (by decide) 3 hprim 10 6 2 2 B_out
        (PMF.uniformOfFintype _) polyLaw (fun _ => polyLaw) (fun _ => polyLaw) polyLaw
        s2cS s2cC bgvLutSlots).succProbability < 1 := by
  intro hprim coin polyLaw s2cS s2cC B_out
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : NeZero bgvLutQ := ⟨by norm_num [bgvLutQ]⟩
  have hsub : HasSubgaussianMGF (fun x : Bool => ((if x then (1 : ℤ) else -1 : ℤ) : ℝ))
      ((1 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure :=
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_bgvSlotsToLWEFailureGame_le_of_subgaussian
    (m := 3) (t := 17) (q := bgvLutQ) (b := 10) (ℓ := 6) (n₁ := 2) (n₂ := 2)
    (B_ksk := 5) (B_d := 8) (B_in := 5) (B_out := B_out) (by decide) 3 hprim
    (by decide) (by norm_num [bgvLutQ]) (PMF.uniformOfFintype _)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    (fun _ _ => PMF.uniformOfFintype Bool) coin 1 (fun _ _ => hsub)
    (fun _ _ => PMF.uniformOfFintype Bool) coin 1 (fun _ _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    s2cS s2cC (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    bgvLutSlots le_rfl
  refine ⟨by norm_num [B_out, bgvSlotsToLWENoiseBound, bsgsKsFactor, bgvLutQ],
    lt_of_le_of_lt hle ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  have h1 := bgvLut_unitTail_le
  norm_num at h1 ⊢
  linarith [max_le h1 (by norm_num : (0 : ℝ) ≤ 1 / 131072)]

-- W1c: Closed non-degenerate sub-Gaussian `< 1` witness for `lweToBGVSlotsFailureGame` at
-- `m = 3, t = 17, ζ = 3, q = bgvLutQ (q % 17 = 3), n₁ = n₂ = 2, σ = 1, B = 5` on `8` distinct
-- plaintexts `fun r => (r.val : ZMod 17)`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    letI : NeZero bgvLutQ := ⟨by decide⟩
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let polyLaw := (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)
    let scLaw := (PMF.uniformOfFintype Bool).map coin
    let c2sS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r))
    let c2sC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    let w : Fin 8 → ZMod 17 := fun r => (r.val : ZMod 17)
    (lweToBGVSlotsFailureGame (m := 3) (t := 17) (q := bgvLutQ) (by decide) 3 hprim
      10 6 10 6 2 2 (PMF.uniformOfFintype _) polyLaw (fun _ => polyLaw) (fun _ => polyLaw) polyLaw
      (fun _ => scLaw) c2sS c2sC w
      (fun row col => w (slotIndex 3 row col))).succProbability < 1 := by
  intro hprim coin polyLaw scLaw c2sS c2sC w
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : NeZero bgvLutQ := ⟨by norm_num [bgvLutQ]⟩
  obtain ⟨hodd, -, hcop⟩ := bgvLut_q_props
  have hsub := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_lweToBGVSlotsFailureGame_le_of_subgaussian
    (m := 3) (t := 17) (q := bgvLutQ) (b_pk := 10) (ℓ_pk := 6) (B_exp := 5)
    (b := 10) (ℓ := 6) (n₁ := 2) (n₂ := 2) (B_ksk := 5) (B_d := 8) (B_in := 5)
    (by decide) hodd hcop 3 hprim (by decide) (by norm_num [bgvLutQ]) (by norm_num [bgvLutQ])
    (PMF.uniformOfFintype _)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    (fun _ _ => PMF.uniformOfFintype Bool) coin 1 (fun _ _ => hsub)
    (fun _ _ => PMF.uniformOfFintype Bool) coin 1 (fun _ _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    (fun _ => PMF.uniformOfFintype Bool) coin 1 (fun _ => hsub)
    c2sS c2sC (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    w (by norm_num [lweToBGVSlotsNoiseBound, TreePack.packLWEsScaledNoiseBound, bsgsKsFactor,
      bgvLutQ])
  refine lt_of_le_of_lt hle ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  have h1 := bgvLut_unitTail_le
  norm_num at h1 ⊢
  linarith [max_le h1 (by norm_num : (0 : ℝ) ≤ 1 / 131072)]

-- Negative `= 1` witness for `bgvSlotsToLWEFailureGame`: at `m = 1, n₁ = n₂ = 1, t = 5`,
-- odd `q = 2 ^ 25 + 1` (`q % 5 = 3 ≠ 0`), `B_out = 0`, `diagSame = 1, diagCross = 0`, and unit
-- input error `![1, 0]`, the extracted LWE phase is `(q / 5) * 5 = -3 ≠ 0 (mod q)` for every
-- `(s, a, keys)`, so `succProbability = 1`.
open Classical in
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q := 2 ^ 25 + 1
    letI : NeZero q := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let eOne : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    (bgvSlotsToLWEFailureGame (m := 1) (t := 5) (q := q) (by decide) 2 hprim 10 4 1 1 0
      (PMF.uniformOfFintype _) (PMF.pure eOne)
      (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (PMF.pure 0)
      (fun _ _ => 1) (fun _ _ => 0) ![![0], ![0]]).succProbability = 1 := by
  intro q hprim eOne
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero q := ⟨by decide⟩
  have hzeroU : (![![0], ![0]] : Fin 2 → Fin 1 → ZMod 5) = 0 := by
    funext r c
    fin_cases r <;> fin_cases c <;> rfl
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [bgvSlotsToLWEFailureGame, fullLinearKeyLaw, pmf_norm, hzeroU, map_zero,
    Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, Int.cast_zero, mul_zero, zero_add]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    PMF.toOuterMeasure_bind_le _ _ _ fun babyAct =>
    PMF.toOuterMeasure_bind_le _ _ _ fun giantAct =>
    PMF.toOuterMeasure_bind_le _ _ _ fun swapKey => ?_
  have hbad : ∃ r : Fin (2 ^ 1), ¬ ∃ e_r : ℤ,
      (bgvSlotsToLWE 5 10
        (fun j : Fin 1 =>
          if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩)
        (fun i : Fin 1 =>
          if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩)
        swapKey (fun _ _ => 1) (fun _ _ => 0) (BGV.encrypt 5 s a eOne 0)
      )[r.val].phase s.coeffs = (e_r : ZMod q) ∧ |e_r| ≤ 0 := by
    refine ⟨0, ?_⟩
    rintro ⟨e_r, hph, hle⟩
    have he0 : e_r = 0 := abs_nonpos_iff.mp hle
    subst he0
    have h1 : (((q / 5 : ℕ) : ZMod q) * (5 : ZMod q)) = 0 := by
      simpa [eOne, bgvSlotsToLWE, BGV.bgvScalarMul, fullLinear, bsgsDiag, rotStep,
        phase_sampleExtractAt, materializeLWECt_eq, materializeCiphertext_eq, Ciphertext.mulConst,
        Ciphertext.phase, BGV.encrypt, BGV.encryptMod, centerLiftPoly, one_mul, zero_mul, add_zero,
        sub_zero, add_sub_cancel_left, ← Int.natCast_ediv] using hph
    exact absurd h1 (by decide)
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (fun h =>
    absurd hbad (decide_eq_false_iff_not.mp (Set.mem_singleton_iff.mp h)))]

-- Negative `= 1` noise-shift failure witness for `lweToBGVSlotsFailureGame` at `m = 1`
-- (`d = 2, h = 1, n₁ = 1, n₂ = 1`), `t = 5`, `ζ = 2`, odd `q = 2 ^ 25 + 1` (`q % 5 = 3 ≠ 0`),
-- fair `±1` coin errors (`B = 1`), shifting `w = ![1, 4]` to `w' = ![2, 4]`.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q := 2 ^ 25 + 1
    letI : NeZero q := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let polyLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)
    let scLaw := (PMF.uniformOfFintype Bool).map coin
    let c2sS (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r))
    let c2sC (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r.rev))
    let w : Fin 2 → ZMod 5 := ![1, 4]
    let w' : Fin 2 → ZMod 5 := ![2, 4]
    let shift (r : Fin 2) : ℤ :=
      ((q / 5 : ℕ) : ℤ) *
        ((((-(q % 5 : ℕ) : ZMod 5)⁻¹ * w' r).val : ℤ) -
          (((-(q % 5 : ℕ) : ZMod 5)⁻¹ * w r).val : ℤ))
    q % 5 ≠ 0 ∧
      (lweToBGVSlotsFailureGame (m := 1) (t := 5) (q := q) (by decide) 2 hprim 10 4 10 4 1 1
        (PMF.uniformOfFintype _) polyLaw (fun _ => polyLaw) (fun _ => polyLaw) polyLaw
        (fun r => scLaw.map (shift r + ·)) c2sS c2sC w
        (fun row col => w (slotIndex 1 row col))).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd (2 ^ 25 + 1) := ⟨2 ^ 24, by decide⟩
  have hcop : Nat.Coprime (2 ^ 25 + 1) 5 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    decide
  have hsc : ((PMF.uniformOfFintype Bool).map fun x => if x then (1 : ℤ) else -1).toOuterMeasure
      {e | ¬ |e| ≤ (1 : ℤ)} ≤ 0 := by
    rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
    rw [PMF.mem_support_map_iff] at he
    obtain ⟨b, _, rfl⟩ := he
    exact hbad (by cases b <;> decide)
  exact ⟨by decide, succProbability_lweToBGVSlotsFailureGame_shift_eq_one
    (m := 1) (t := 5) (q := 2 ^ 25 + 1) (by decide) hodd hcop 2
    (negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide))
    10 4 1 10 4 1 1 1 2 1 (by decide) (by decide) (by decide) (PMF.uniformOfFintype _)
    _ (fun _ => _) (fun _ => _) _ (fun _ => _) _ _
    (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    ![1, 4] ![2, 4] (by decide) (by decide) bgvCoinPoly2_tail_zero (fun _ => bgvCoinPoly2_tail_zero)
    (fun _ => bgvCoinPoly2_tail_zero) bgvCoinPoly2_tail_zero (fun _ => hsc)⟩

private theorem bgvLut_coin8_tails_zero :
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    ((Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ 0 ∧
    ((Probability.PMF.pi fun _ : Fin 8 × Fin 6 => PMF.uniformOfFintype Bool).map
      fun ω j r => coin (ω (j, r))).toOuterMeasure
      {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)} ≤ 0 :=
  ⟨(Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ he hbad =>
      let ⟨ω, _, hω⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      hbad fun i => hω ▸ by
        dsimp only [Negacyclic.coeffs_ofCoeffs]
        cases ω i <;> norm_num).le,
   (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ he hbad =>
      let ⟨ω, _, hω⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      hbad fun j r => hω ▸ by
        dsimp only
        cases ω (j, r) <;> norm_num).le⟩

-- Negative `= 1` true-target noise-shift failure witness for `bgvEvalLUTFailureGame`: at `m = 3`
-- (`d = 8, h = 4, n₁ = n₂ = 2`), `t = 17`, `ζ = 3`, odd `q = bgvLutQ = 17 * 2 ^ 52 + 3`
-- (`q % 17 = 3 ≠ 0`), `n = 1, W = 1`, and fair `±1` coin errors (`B = 1`), shifting `inErrLaw` by
-- `((q / 17 : ℕ) : ℤ) • 1` moves `u = 5` (true LUT output `g = 1`) to `uEff = 2` (`gActual = 0`),
-- forcing exact failure probability `1` against the true target `g = fun _ _ => 1`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    letI : NeZero bgvLutQ := ⟨by decide⟩
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let polyLaw := (Probability.PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)
    let bkLaw := bkErrLawOfCoeff coin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 8 6) =>
      PMF.uniformOfFintype Bool)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 8 × Fin 6 => PMF.uniformOfFintype Bool).map
      fun ω j r => coin (ω (j, r))
    let s2cS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r))
    let s2cC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    let c2sS (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r))
    let c2sC (i j : Fin 2) := centerLiftPoly (diagPoly (by decide : 1 ≤ 3) 3 hprim 2 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 3) 3 hprim r r.rev))
    let shift : Negacyclic ℤ 8 := ((bgvLutQ / 17 : ℕ) : ℤ) • (1 : Negacyclic ℤ 8)
    let u : Fin 2 → Fin 4 → ZMod 17 := fun _ _ => 5
    let g : Fin 2 → Fin 4 → ZMod 17 := fun _ _ => 1
    bgvLutQ % 17 ≠ 0 ∧
      (∀ r c, bgvLutFn 5 =
        (((-(bgvLutQ % 17 : ℕ) : ZMod 17)⁻¹ * g r c).val * (bgvLutQ / 17) : ℕ)) ∧
      (bgvEvalLUTFailureGame (m := 3) (t := 17) (q := bgvLutQ) (n := 1) (by decide) 3 hprim
        10 6 2 2 10 6 10 6 10 6 (PMF.uniformOfFintype _) (PMF.pure ![true])
        (polyLaw.map (· + shift)) (fun _ => polyLaw) (fun _ => polyLaw) polyLaw polyLaw bkLaw
        kskLaw s2cS s2cC bgvLutFn c2sS c2sC u g).succProbability = 1 := by
  intro hprim coin polyLaw bkLaw kskLaw s2cS s2cC c2sS c2sC shift u g
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : NeZero bgvLutQ := ⟨by norm_num [bgvLutQ]⟩
  obtain ⟨hodd, hmod3, hcop⟩ := bgvLut_q_props
  obtain ⟨hpoly, hksk⟩ := bgvLut_coin8_tails_zero
  have hbk : bkLaw.toOuterMeasure {err | ¬ ∀ k j i,
      |(err.1 k j).coeffs i| ≤ ((1 : ℕ) : ℤ) ∧ |(err.2 k j).coeffs i| ≤ ((1 : ℕ) : ℤ)} ≤ 0 := by
    simpa only [mul_zero, Real.toNNReal_zero, ENNReal.coe_zero] using
      bkErrLawOfCoeff_tail_le (d := 8) (ℓ := 6) (n := 1) coin (fun _ _ => PMF.uniformOfFintype _)
        1 0 fun _ _ => by simp [coin]
  have hfg_true : ∀ r c, bgvLutFn 5 =
      (((-(bgvLutQ % 17 : ℕ) : ZMod 17)⁻¹ * g r c).val * (bgvLutQ / 17) : ℕ) := fun _ _ => by
    have hi : (-(3 : ℕ) : ZMod 17)⁻¹ = 11 :=
      (show (-(3 : ℕ) : ZMod 17) = 14 by decide) ▸ ZMod.inv_eq_of_mul_eq_one 17 14 11 (by decide)
    rw [hmod3, hi, bgvLutFn, show bgvLutSign 5 = 1 by decide, show (11 * g 0 0).val = 11 by decide]
    push_cast
    ring
  refine ⟨by omega, hfg_true, Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_⟩
  have hle := toOuterMeasure_bgvEvalLUTFailureGame_le (m := 3) (t := 17) (q := bgvLutQ) (n := 1)
    (W := 1) (b := 10) (ℓ := 6) (n₁ := 2) (n₂ := 2) (b_g := 10) (ℓ_g := 6) (b_ks := 10) (ℓ_ks := 6)
    (b_pk := 10) (ℓ_pk := 6) (B_ksk := 1) (B_d := 8) (B_in := 1) (B_v := 17 / 2 + 17 * 1 + 3)
    (B_rgsw := 1) (B_lweks := 1) (B_exp := 1) (by decide) hodd hcop 3 hprim (by decide) (by decide)
    (fun _ => by decide) (by decide) (by decide) (PMF.uniformOfFintype _) (PMF.pure ![true])
    polyLaw shift (fun _ => polyLaw) (fun _ => polyLaw) polyLaw polyLaw bkLaw kskLaw s2cS s2cC
    (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    bgvLutFn bgvLutFn_negacyclic (fun _ _ => (2 : ZMod 16)) u (fun _ _ => 2) (fun _ _ => 0) g
    (2 / 5 : ℝ)
    (fun s a v hv => by
      obtain ⟨hph, hmu, hw⟩ := BGV.phase_encrypt_add_shift (t := 17) s a v 1 hv
        (fun k => by rw [Negacyclic.coeffs_one]
                     split_ifs <;> simp) _
      refine ⟨_, hph, ?_, by simpa only [hmod3] using hw⟩
      rw [hmu, map_one, ← map_one (batchEquiv (by decide : 1 ≤ 3) 3 hprim).symm,
        Nat.cast_smul_eq_nsmul (ZMod 17) bgvLutQ, ← map_nsmul, ← map_sub]
      refine congrArg _ (funext fun r => funext fun c => ?_)
      simp only [u, Pi.sub_apply, nsmul_eq_mul, mul_one, Pi.natCast_apply]
      rw [← ZMod.natCast_mod, hmod3]
      norm_num)
    (fun _ _ => by rw [bgvLutFn, show bgvLutSign 2 = 0 by decide]
                   simp) c2sS c2sC
    (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    (fun _ _ => bgvLut_htol 0 2)
    (fun _ _ δ hδ => bgvLut_hflat 0 2 δ
      (hδ.trans (by norm_num [bgvSlotsToLWENoiseBound, bsgsKsFactor, bgvLutQ])))
    (by norm_num [lweToBGVSlotsNoiseBound, TreePack.packLWEsScaledNoiseBound, brNoiseBound,
      bsgsKsFactor, bgvLutQ])
    {false} (by decide) 1 0 (fun _ => 0) (fun _ => 0) 0 0 0 0 (fun h => by omega)
    hpoly (fun _ => hpoly) (fun _ => hpoly) hpoly hpoly (fun _ => hbk) hksk
  simpa only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero, ne_eq,
    not_false_eq_true, one_ne_zero, lt_self_iff_false, ↓reduceIte] using hle

-- W2a: Boundary witness for the `n ≠ 0` and `W < n` guards in
-- `succProbability_bgvEvalLUTFailureGame_le`: at `n = 0, W = 0, b_g = 0, ℓ_g = 0, δ_bk = 1,
-- δ_s = 1` (constant-zero LUT, `m = 1, t = 5, q = 2 ^ 25 + 1`), `hq_g`, `hbk`, and `hs_in` are
-- discharged vacuously and both `δ_bk = 1` and `δ_s = 1` drop out.
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q := 2 ^ 25 + 1
    letI : NeZero q := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let polyLaw := (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => coin (ω r)
    let bkLaw := PMF.pure ((Fin.elim0, Fin.elim0) :
      (Fin 0 → Fin 0 → Negacyclic ℤ 2) × (Fin 0 → Fin 0 → Negacyclic ℤ 2))
    let kskLaw := (Probability.PMF.pi fun _ : Fin 2 × Fin 4 => PMF.uniformOfFintype Bool).map
      fun ω j r => coin (ω (j, r))
    let s2cS (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r))
    let s2cC (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r.rev))
    let c2sS (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r))
    let c2sC (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.coeffToSlotMat (by decide : 1 ≤ 1) 2 hprim r r.rev))
    (bgvEvalLUTFailureGame (m := 1) (t := 5) (q := q) (n := 0) (by decide) 2 hprim
      10 4 1 1 0 0 10 4 10 4 (PMF.uniformOfFintype _) (PMF.pure Fin.elim0)
      polyLaw (fun _ => polyLaw) (fun _ => polyLaw) polyLaw polyLaw bkLaw kskLaw
      s2cS s2cC (fun _ => 0) c2sS c2sC ![![0], ![0]] ![![0], ![0]]).succProbability ≤ 0 := by
  intro q hprim coin polyLaw bkLaw kskLaw s2cS s2cC c2sS c2sC
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd q := ⟨2 ^ 24, by decide⟩
  have hcop : Nat.Coprime q 5 := by
    rw [Nat.coprime_comm, (by decide : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    decide
  simpa only [mul_zero, Finset.sum_const_zero, add_zero, ne_eq, not_true_eq_false,
      lt_self_iff_false, ↓reduceIte] using
    succProbability_bgvEvalLUTFailureGame_le (m := 1) (t := 5) (q := q) (n := 0) (W := 0)
      (b := 10) (ℓ := 4) (n₁ := 1) (n₂ := 1) (b_g := 0) (ℓ_g := 0) (b_ks := 10) (ℓ_ks := 4)
      (b_pk := 10) (ℓ_pk := 4) (B_ksk := 1) (B_d := 2) (B_in := 1) (B_rgsw := 0) (B_lweks := 1)
      (B_exp := 1) (by decide) hodd hcop 2 hprim
      (by decide) (by decide) (fun h => (h rfl).elim) (by decide) (by decide)
      (PMF.uniformOfFintype _) (PMF.pure Fin.elim0) polyLaw (fun _ => polyLaw) (fun _ => polyLaw)
      polyLaw polyLaw bkLaw kskLaw s2cS s2cC
      (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
      (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
      (fun _ => 0) (fun _ => neg_zero.symm) ![![0], ![0]] ![![0], ![0]] ![![0], ![0]]
      0 (fun r c => by fin_cases r <;> fin_cases c <;> simp) c2sS c2sC
      (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
      (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
      (fun r c => ⟨0, by fin_cases r <;> fin_cases c <;> simp⟩) (fun _ _ _ _ => rfl) (by decide)
      1 0 (fun _ => 0) (fun _ => 0) 0 0 1 0 (fun h => by omega) bgvCoinPoly2_tail_zero
      (fun _ => bgvCoinPoly2_tail_zero) (fun _ => bgvCoinPoly2_tail_zero) bgvCoinPoly2_tail_zero
      bgvCoinPoly2_tail_zero (fun h => (h rfl).elim) bgvCoinKsk24_tail_zero

-- W2b: Boundary witness at `m = 1, n₁ = 1, n₂ = 1` (zero baby/giant keys), `t = 5, ζ = 2`,
-- `q = 2 ^ 25 + 1` (`q % 5 = 3 ≠ 0`), and `σ = 0` (hypothesis-dischargeability only: at `σ = 0`,
-- Lean's division-by-zero yields the trivial `exp 0 = 1` bound).
private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let q := 2 ^ 25 + 1
    letI : NeZero q := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let zeroPoly := (Probability.PMF.pi fun _ : Fin 2 => PMF.pure ()).map
      fun _ => Negacyclic.ofCoeffs fun _ => (0 : ℤ)
    let s2cS (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r))
    let s2cC (i j : Fin 1) := centerLiftPoly (diagPoly (by decide : 1 ≤ 1) 2 hprim 1 i.val j.val
      (fun r => SlotBatching.slotToCoeffMat (by decide : 1 ≤ 1) 2 hprim r r.rev))
    let B := bgvSlotsToLWENoiseBound 1 5 q 10 4 1 1 0 2 (5 / 2 + 5 * 0)
    (bgvSlotsToLWEFailureGame (m := 1) (t := 5) (q := q) (by decide) 2 hprim 10 4 1 1 B
      (PMF.uniformOfFintype _) zeroPoly (fun _ => zeroPoly) (fun _ => zeroPoly) zeroPoly
      s2cS s2cC ![![1], ![4]]).succProbability ≤
      ((2 ^ 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 / (2 * 0 ^ 2))) +
      ((1 - 1 : ℕ) : ℝ≥0) * ((4 : ℝ≥0) * (((2 ^ 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 / (2 * 0 ^ 2))))) +
      ((1 - 1 : ℕ) : ℝ≥0) * ((4 : ℝ≥0) * (((2 ^ 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 / (2 * 0 ^ 2))))) +
      (4 : ℝ≥0) * (((2 ^ 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 / (2 * 0 ^ 2)))) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : HasSubgaussianMGF (fun _ : Unit => ((0 : ℤ) : ℝ)) ((0 : ℝ≥0) ^ 2)
      (PMF.pure ()).toMeasure := by
    simp
  exact succProbability_bgvSlotsToLWEFailureGame_le_of_subgaussian
    (m := 1) (t := 5) (q := 2 ^ 25 + 1) (by decide) 2
    (negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide))
    10 4 1 1 0 2 0 _ (by decide) (by decide) (PMF.uniformOfFintype _)
    (fun _ => PMF.pure ()) (fun _ => 0) 0 (fun _ => hz)
    (fun _ _ => PMF.pure ()) (fun _ => 0) 0 (fun _ _ => hz)
    (fun _ _ => PMF.pure ()) (fun _ => 0) 0 (fun _ _ => hz)
    (fun _ => PMF.pure ()) (fun _ => 0) 0 (fun _ => hz)
    _ _ (fun _ _ => castPoly_centerLiftPoly _) (fun _ _ => castPoly_centerLiftPoly _)
    (fun _ _ _ => abs_centerLiftPoly_le _ _) (fun _ _ _ => abs_centerLiftPoly_le _ _)
    ![![1], ![4]] le_rfl

end Cslib.Crypto.RLWE.BGVSchemeSwitch
