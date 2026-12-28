/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveAutKeyNoise
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Shamir Threshold Packed BSGS Linear Transforms

Shamir `(k + 1)`-of-`n` companion to
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinearNoise`, reusing the shared
shift-`0`-skipping `CollectiveBsgsKeys` / `collectiveBsgsKeysLaw` and outer-measure peeler from
`ThresholdFHE.CollectiveAutKeyNoise`, `bsgs_bgv_shift_ne` from `SlotBatching.Linear`, and
`bsgs_ckks_{msg_shift_bd,mulVec_shift}` from `CKKS.BSGSLinear` to formalize decoding-error games,
tail union bounds, independent sub-Gaussian specializations, and exact `= 1` true-target additive
input-noise-shift failure theorems for 1-round Shamir threshold RLWE baby-step / giant-step diagonal
linear transforms across BFV, BGV, and CKKS.
Background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [Hoeffding1963], [Shamir1979],
[Shoup2000Threshold], [Vershynin2018].

## Scope

* Passive (honest-but-curious) model over `Negacyclic (ZMod q) (2 ^ m)` (`[Fact q.Prime]`, `n < q`,
  `k < n`) with independent `PMF` laws and no PPT witnesses. Distributed key-generation transcripts,
  active corruptions, adaptive committee selection, swapped-row `fullLinear`, and runtime
  certificates are outside scope.
* **Key separation**: matching `BSGSLinear`, all three Shamir games form `collectiveAutKey` from
  `n`-of-`n` additive shares `s` and decrypt via a separate `shamirShare hkn hnq r (∑ i, s i)`.
  Smudging tails are charged only on `i ∈ S` (`k + 1 ≤ S.card`).
* **BGV coprimality (`Nat.Coprime t q`)**: `shamirBsgsDiagBgvDecodeErrorGame` fails closed
  (`PMF.pure true`, `succProbability = 1`) whenever `¬ Nat.Coprime t q`. Tail bounds derive
  `Nat.Coprime t q` from `hm`, `hn`, `hdec`, and `Nat.coprime_primes` whenever `B_d ≠ 0` (taking
  `hcop_tq : B_d = 0 → Nat.Coprime t q`, since `B_d = 0, B_e = 0, B_sm = 0` allows `t = q` in
  `hdec`). `_of_not_coprime` proves exact rejection, and `_shift_eq_one` guards active hypotheses on
  `Nat.Coprime t q →`.
* **Guards and empty factors**: no game short-circuits to `PMF.pure false`. Rotation tails are
  guarded by `1 < n₁ →` / `1 < n₂ →` (`[Fact q.Prime]` and `hq` force `ℓ ≠ 0`, and `hkn` forces
  `n ≠ 0`), with an extra `0 < n₂` / `0 < n₁` guard in CKKS (where `m = 0` allows `n₁ = 0 ∨ n₂ = 0`,
  `bsgsDiag = 0`, and input/smudging tails are likewise guarded on `0 < n₁ ∧ 0 < n₂`, as are `hΔ`
  and `hS` in CKKS `_le` and `_le_of_subgaussian`).
* **Total-division convention**: no positivity guard is placed on `σ_* : ℝ≥0`:
  `2 * Real.exp (-(B + 1)² / 0) = 2 * 1 = 2`, a valid trivial bound. Secret shares `sLaw` carry no
  norm bound.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagBfvDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagBgvDecodeErrorGame`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBsgsDiagCkksDecodeErrorGame`

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBsgsDiagBfvDecodeErrorGame_le`,
  `succProbability_shamirBsgsDiagBfvDecodeErrorGame_le_of_subgaussian`,
  `succProbability_shamirBsgsDiagBfvDecodeErrorGame_shift_eq_one`
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBsgsDiagBgvDecodeErrorGame_of_not_coprime`,
  `succProbability_shamirBsgsDiagBgvDecodeErrorGame_le`,
  `succProbability_shamirBsgsDiagBgvDecodeErrorGame_le_of_subgaussian`,
  `succProbability_shamirBsgsDiagBgvDecodeErrorGame_shift_eq_one`
* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_shamirBsgsDiagCkksDecodeErrorGame_le`,
  `succProbability_shamirBsgsDiagCkksDecodeErrorGame_le_of_subgaussian`,
  `succProbability_shamirBsgsDiagCkksDecodeErrorGame_shift_eq_one`

## References

Background references only.

* [G. Asharov et al., *Multiparty Computation with Low Communication, Computation and Interaction
  via Threshold FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, 2012.
* [D. Boneh et al., *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  JASA 58(301), pp. 13–30, 1963.
* [A. Shamir, *How to Share a Secret*][Shamir1979], CACM 22(11), pp. 612–613, 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220, 2000.
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Cambridge Univ. Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Shamir Helpers and Decoding-Error Games -/

private theorem bsgs_shamir_ite_eq {n n₁ n₂ ℓ : ℕ} (hn0 : n ≠ 0)
    (hℓ : 1 < n₁ ∨ 1 < n₂ → ℓ ≠ 0) (δ₁ δ₂ : ℝ≥0) :
    (if n₁ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ₁) +
      (if n₂ ≤ 1 ∨ n = 0 ∨ ℓ = 0 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ₂) =
    (if n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ₁) +
      (if n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ₂) := by
  by_cases h1 : n₁ ≤ 1 <;> by_cases h2 : n₂ ≤ 1
  · simp [h1, h2]
  · simp [h1, h2, hn0, hℓ (Or.inr (by omega))]
  · simp [h1, h2, hn0, hℓ (Or.inl (by omega))]
  · simp [h1, h2, hn0, hℓ (Or.inl (by omega))]

private theorem bsgs_shamir_bgv_coprime {m t q n n₁ n₂ b ℓ B_e B_d B_v B_sm : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hn : n₂ * n₁ = 2 ^ m / 2)
    (S : Finset (Fin n)) (hcop_tq : B_d = 0 → Nat.Coprime t q)
    (hdec : 2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
      S.card * Nat.factorial n ^ 2 * t * B_sm) < q) : Nat.Coprime t q := by
  by_cases hBd : B_d = 0
  · exact hcop_tq hBd
  · have ht2 : 2 ≤ t := (Fact.out : t.Prime).two_le
    have hprod : 1 ≤ n₂ * n₁ := hn ▸ halfDim_pos hm
    have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    have hfac : 1 ≤ Nat.factorial n ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos n)
    have hBd1 : 1 ≤ B_d := Nat.pos_of_ne_zero hBd
    have h1 : 4 * (t / 2) ≤ 2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2))) :=
      le_trans (by omega : 4 * (t / 2) ≤ 2 * (1 * (1 * 2 * 1 * (t / 2))))
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hfac (Nat.mul_le_mul_right (t / 2)
          (Nat.mul_le_mul (Nat.mul_le_mul hprod h2m) hBd1))))
    have h2 : 2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2))) ≤
        2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v) +
          bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
          S.card * Nat.factorial n ^ 2 * t * B_sm) :=
      Nat.mul_le_mul_left 2 (le_trans (Nat.mul_le_mul_left _
        (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))
        (Nat.le_add_right _ _))
    have hlt : t < q := by omega
    exact (Nat.coprime_primes Fact.out Fact.out).mpr hlt.ne

private theorem bsgs_ell_ne_zero_of_prime {q ℓ b : ℕ} [Fact q.Prime] (hq : q ≤ 2 ^ (ℓ * b)) :
    ℓ ≠ 0 := fun h0 => by
  have h2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  simp only [h0, zero_mul, pow_zero] at hq
  omega

/-- Shamir `(k + 1)`-of-`n` threshold BFV `SlotBatching.bsgsDiag` decoding-error game: builds
collective keys from additive shares `s` and decrypts via `shamirBfvDecrypt` over a separate
`shamirShare hkn hnq r (∑ i, s i)` and committee `S`. -/
@[expose] noncomputable def shamirBsgsDiagBfvDecodeErrorGame {m t q k n ℓ n₁ n₂ : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (b : ℕ) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s ← sLaw
  let r ← PMF.uniformOfFintype (Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
  let keys ← collectiveBsgsKeysLaw 1 b s babyErrLaw giantErrLaw
  let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v_in ← vLaw
  let e_sm ← smudgLaw
  let ctOut := bsgsDiag b ℓ n₁ n₂ keys.babyKeys keys.giantKeys diagPt
    (BFV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
  pure (decide (batchEquiv hm ζ hprim (shamirBfvDecrypt t hcop S ctOut fun i =>
      shamirPartial n 1 ctOut (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) ≠
      fun row => (M row).mulVec (u row)))

/-- Tail union bound for `shamirBsgsDiagBfvDecodeErrorGame`. -/
theorem succProbability_shamirBsgsDiagBfvDecodeErrorGame_le
    {m t q k n ℓ n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
        (q % t) * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : 1 < n₁ → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : 1 < n₂ → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure {e | ¬ ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirBsgsDiagBfvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw babyErrLaw giantErrLaw
      vLaw smudgLaw M diagPt u).succProbability ≤
      (if n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) + (δ_v + δ_sm) := by
  have hn0 : n ≠ 0 := by omega
  have hℓ : 1 < n₁ ∨ 1 < n₂ → ℓ ≠ 0 := fun h => bsgs_ell_ne_zero_of_prime (hq h)
  unfold shamirBsgsDiagBfvDecodeErrorGame
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun r _ =>
      Game.succProbability_le_of_toOuterMeasure_true_le <|
        (toOuterMeasure_collectiveBsgsKeys_enc_le 1 b s babyErrLaw giantErrLaw vLaw smudgLaw _ _
          {true} _ (fun _ j => hbaby (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j)
          (fun _ j => hgiant (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j) hv hsm
          fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
            have hok : batchEquiv hm ζ hprim (shamirBfvDecrypt t hcop S _ fun i =>
                shamirPartial n 1 _ (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
                fun row => (M row).mulVec (u row) :=
              funext fun row => funext fun col =>
                batchEquiv_shamir_bsgsDiag_bfvDecrypt hm ζ hprim hn hkn hnq hcop r S hS b ℓ B_e
                  B_d B_v B_sm hq s aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt hdiag_mod
                  hdiag_bd _ u v_in e_sm (BFV.phase_encrypt t _ a_in v_in _) hv' hsm' hdec row col
            exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok
        ).trans_eq (congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
          (congrArg (· + (δ_v + δ_sm)) (bsgs_shamir_ite_eq hn0 hℓ δ_baby δ_giant)))

/-- Sub-Gaussian tail specialization of `succProbability_shamirBsgsDiagBfvDecodeErrorGame_le`. -/
theorem succProbability_shamirBsgsDiagBfvDecodeErrorGame_le_of_subgaussian
    {m t q k n ℓ n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    {Ω_b Ω_g Ω_v Ω_sm : Type*} [Finite Ω_b] [Finite Ω_g] [Finite Ω_v] [Finite Ω_sm]
    [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_b : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_b : 1 < n₁ → ∀ j p,
      HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b j p).toMeasure)
    (hsub_g : 1 < n₂ → ∀ j p,
      HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g j p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ i ∈ S, ∀ idx,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, idx)).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
        (q % t) * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q) :
    (shamirBsgsDiagBfvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw
      (fun j => (Probability.PMF.pi (μ_b j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_b (ω ((i, l), idx)))
      (fun j => (Probability.PMF.pi (μ_g j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_g (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      M diagPt u).succProbability ≤ (if n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
      (if n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((S.card * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_shamirBsgsDiagBfvDecodeErrorGame_le hm hkn hnq hcop ζ hprim hn hq S hS sLaw
    _ _ _ _ M diagPt hdiag_mod hdiag_bd u hdec
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_b j) val_b σ_b B_e (hsub_b h j))
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_g j) val_g σ_g B_e (hsub_g h j))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Exact `= 1` true-target failure for `shamirBsgsDiagBfvDecodeErrorGame` under a plaintext-step
shift `δu` with nonzero image `fun row => (M row).mulVec (δu row)`. -/
theorem succProbability_shamirBsgsDiagBfvDecodeErrorGame_shift_eq_one
    {m t q k n ℓ n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u δu : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (hδu : (fun row => (M row).mulVec (δu row)) ≠ 0)
    (hbaby_supp : 1 < n₁ → ∀ j, ∀ e ∈ (babyErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hgiant_supp : 1 < n₂ → ∀ j, ∀ e ∈ (giantErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (B_v + q % t) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
        (q % t) * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q) :
    let shift : Negacyclic ℤ (2 ^ m) :=
      (BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm δu)
    (shamirBsgsDiagBfvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw babyErrLaw giantErrLaw
      (vLaw.map fun v => v + shift) smudgLaw M diagPt u).succProbability = 1 := by
  intro shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold shamirBsgsDiagBfvDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    PMF.toOuterMeasure_bind_le _ _ {false} (error := 0) fun r =>
      (toOuterMeasure_collectiveBsgsKeys_enc_le (δ_baby := 0) (δ_giant := 0) (δ_v := 0) (δ_sm := 0)
        1 b s babyErrLaw giantErrLaw _ smudgLaw
        (fun v => ∀ idx, |(v - shift).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
        (fun _ j => toOuterMeasure_bad_le_zero_of_supp
          (hbaby_supp (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j))
        (fun _ j => toOuterMeasure_bad_le_zero_of_supp
          (hgiant_supp (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j))
        (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw shift hv_supp)
        (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
        fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
          obtain ⟨hph, hv_eff⟩ := batchEquiv_bfv_shift_phase_eq hm hprim (∑ i, s i) a_in v_in u
            δu hv'
          have hok : batchEquiv hm ζ hprim (shamirBfvDecrypt t hcop S _ fun i =>
              shamirPartial n 1 _ (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
              fun row => (M row).mulVec ((u + δu) row) :=
            funext fun row => funext fun col =>
              batchEquiv_shamir_bsgsDiag_bfvDecrypt hm ζ hprim hn hkn hnq hcop r S hS b ℓ B_e
                B_d (B_v + q % t) B_sm hq s aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt
                hdiag_mod hdiag_bd _ (u + δu) _ e_sm hph hv_eff hsm' hdec row col
          simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
          exact fun h => hδu (funext fun row => by
            have hr := congrFun (hok.symm.trans h) row
            simp only [Pi.add_apply, Matrix.mulVec_add, add_eq_left] at hr
            exact hr)
      ).trans (by simp)).trans (by simp)

/-- Shamir `(k + 1)`-of-`n` threshold BGV `SlotBatching.bsgsDiag` decoding-error game: fails
closed with `PMF.pure true` whenever `¬ Nat.Coprime t q`. -/
@[expose] noncomputable def shamirBsgsDiagBgvDecodeErrorGame {m t q k n ℓ n₁ n₂ : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (b : ℕ) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game :=
  if Nat.Coprime t q then do
    let s ← sLaw
    let r ← PMF.uniformOfFintype (Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    let keys ← collectiveBsgsKeysLaw t b s babyErrLaw giantErrLaw
    let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let v_in ← vLaw
    let e_sm ← smudgLaw
    let ctOut := bsgsDiag b ℓ n₁ n₂ keys.babyKeys keys.giantKeys diagPt
      (BGV.encrypt t (∑ i, s i) a_in v_in ((batchEquiv hm ζ hprim).symm u))
    pure (decide (batchEquiv hm ζ hprim (shamirBgvDecrypt t hcop S ctOut fun i =>
        shamirPartial n (t : ℤ) ctOut (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) ≠
        fun row => (M row).mulVec (u row)))
  else PMF.pure true

/-- When `¬ Nat.Coprime t q`, `shamirBsgsDiagBgvDecodeErrorGame` fails closed with probability
`1`. -/
theorem succProbability_shamirBsgsDiagBgvDecodeErrorGame_of_not_coprime
    {m t q k n ℓ n₁ n₂ : ℕ} [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (b : ℕ) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hncop : ¬ Nat.Coprime t q)
    (S : Finset (Fin n)) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    (shamirBsgsDiagBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw babyErrLaw giantErrLaw
      vLaw smudgLaw M diagPt u).succProbability = 1 := by
  rw [shamirBsgsDiagBgvDecodeErrorGame, ite_eq_right hncop, Game.succProbability_pure_true]

/-- Tail union bound for `shamirBsgsDiagBgvDecodeErrorGame` (derives `Nat.Coprime t q` from `hm`,
`hn`, `hdec`, and primality whenever `B_d ≠ 0`). -/
theorem succProbability_shamirBsgsDiagBgvDecodeErrorGame_le
    {m t q k n ℓ n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hcop_tq : B_d = 0 → Nat.Coprime t q) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : 1 < n₁ → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : 1 < n₂ → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : vLaw.toOuterMeasure {v | ¬ ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : smudgLaw.toOuterMeasure {e | ¬ ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirBsgsDiagBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw babyErrLaw giantErrLaw
      vLaw smudgLaw M diagPt u).succProbability ≤
      (if n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) + (δ_v + δ_sm) := by
  have hn0 : n ≠ 0 := by omega
  have hℓ : 1 < n₁ ∨ 1 < n₂ → ℓ ≠ 0 := fun h => bsgs_ell_ne_zero_of_prime (hq h)
  rw [shamirBsgsDiagBgvDecodeErrorGame, ite_eq_left (bsgs_shamir_bgv_coprime hm hn S hcop_tq hdec)]
  refine Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
    Game.succProbability_bind_le_of_support _ _ fun r _ =>
      Game.succProbability_le_of_toOuterMeasure_true_le <|
        (toOuterMeasure_collectiveBsgsKeys_enc_le t b s babyErrLaw giantErrLaw vLaw smudgLaw _ _
          {true} _ (fun _ j => hbaby (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j)
          (fun _ j => hgiant (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j) hv hsm
          fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
            let mIn := (batchEquiv hm ζ hprim).symm u
            have hok : batchEquiv hm ζ hprim (shamirBgvDecrypt t hcop S _ fun i =>
                shamirPartial n (t : ℤ) _ (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
                fun row => (M row).mulVec (u row) :=
              funext fun row => funext fun col =>
                batchEquiv_shamir_bsgsDiag_bgvDecrypt hm ζ hprim hn hkn hnq hcop r S hS b ℓ B_e
                  B_d _ B_sm hq s aB bSh eB hBsh heB aG gSh eG hGsh heG M diagPt hdiag_mod
                  hdiag_bd _ (centerLiftPoly mIn + (t : ℤ) • v_in) u e_sm
                  (BGV.phase_encrypt t _ a_in v_in mIn)
                  (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
                  (BGV.abs_encrypt_phase_le mIn hv') hsm' hdec row col
            exact fun h => (decide_eq_true_eq.mp (Set.mem_singleton_iff.mp h)) hok
        ).trans_eq (congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
          (congrArg (· + (δ_v + δ_sm)) (bsgs_shamir_ite_eq hn0 hℓ δ_baby δ_giant)))

/-- Sub-Gaussian tail specialization of `succProbability_shamirBsgsDiagBgvDecodeErrorGame_le`. -/
theorem succProbability_shamirBsgsDiagBgvDecodeErrorGame_le_of_subgaussian
    {m t q k n ℓ n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    {Ω_b Ω_g Ω_v Ω_sm : Type*} [Finite Ω_b] [Finite Ω_g] [Finite Ω_v] [Finite Ω_sm]
    [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hcop_tq : B_d = 0 → Nat.Coprime t q) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_b : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_b : 1 < n₁ → ∀ j p,
      HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b j p).toMeasure)
    (hsub_g : 1 < n₂ → ∀ j p,
      HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g j p).toMeasure)
    (hsub_v : ∀ p, HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : ∀ i ∈ S, ∀ idx,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, idx)).toMeasure)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v) +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    (shamirBsgsDiagBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw
      (fun j => (Probability.PMF.pi (μ_b j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_b (ω ((i, l), idx)))
      (fun j => (Probability.PMF.pi (μ_g j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_g (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      M diagPt u).succProbability ≤ (if n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
      (if n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))) +
      (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
       Real.toNNReal (((S.card * 2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_shamirBsgsDiagBgvDecodeErrorGame_le hm hkn hnq hcop ζ hprim hn hcop_tq hq S hS
    sLaw _ _ _ _ M diagPt hdiag_mod hdiag_bd u hdec
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_b j) val_b σ_b B_e (hsub_b h j))
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_g j) val_g σ_g B_e (hsub_g h j))
    (toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v hsub_v)
    (toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm hsub_sm)

/-- Unconditional exact `= 1` true-target failure for `shamirBsgsDiagBgvDecodeErrorGame` under the
`⌊q / t⌋ • 1` input-noise shift (active hypotheses guarded on `Nat.Coprime t q →`). -/
theorem succProbability_shamirBsgsDiagBgvDecodeErrorGame_shift_eq_one
    {m t q k n ℓ n₁ n₂ b B_e B_d B_v B_sm : ℕ} [Fact q.Prime] [Fact t.Prime]
    (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : Nat.Coprime t q → n₂ * n₁ = 2 ^ m / 2)
    (hq : Nat.Coprime t q → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : Nat.Coprime t q → k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (vLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : Nat.Coprime t q → ∀ i j,
      castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : Nat.Coprime t q → ∀ i j idx, |(diagPt i j).coeffs idx| ≤ (B_d : ℤ))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hM : Nat.Coprime t q → ∃ row col, (M row).mulVec (fun _ => (1 : ZMod t)) col ≠ 0)
    (hbaby_supp : Nat.Coprime t q → 1 < n₁ → ∀ j, ∀ e ∈ (babyErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hgiant_supp : Nat.Coprime t q → 1 < n₂ → ∀ j, ∀ e ∈ (giantErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : Nat.Coprime t q → ∀ v ∈ vLaw.support, ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : Nat.Coprime t q → ∀ e ∈ smudgLaw.support, ∀ i ∈ S, ∀ idx,
      |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : Nat.Coprime t q → 2 * (Nat.factorial n ^ 2 *
        (n₂ * n₁ * 2 ^ m * B_d * (t / 2 + t * B_v + q % t) +
          bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    (shamirBsgsDiagBgvDecodeErrorGame hm hkn hnq hcop b ζ hprim S sLaw babyErrLaw giantErrLaw
      (vLaw.map fun v => v + ((q / t : ℕ) : ℤ) • 1) smudgLaw M diagPt u).succProbability = 1 := by
  by_cases hcop_tq : Nat.Coprime t q
  · refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    rw [shamirBsgsDiagBgvDecodeErrorGame, ite_eq_left hcop_tq]
    refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
      PMF.toOuterMeasure_bind_le _ _ {false} (error := 0) fun r =>
        (toOuterMeasure_collectiveBsgsKeys_enc_le (δ_baby := 0) (δ_giant := 0) (δ_v := 0)
          (δ_sm := 0) t b s babyErrLaw giantErrLaw _ smudgLaw
          (fun v => ∀ idx, |(v - ((q / t : ℕ) : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
          (fun _ j => toOuterMeasure_bad_le_zero_of_supp
            (hbaby_supp hcop_tq (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j))
          (fun _ j => toOuterMeasure_bad_le_zero_of_supp
            (hgiant_supp hcop_tq (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j))
          (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) vLaw _ (hv_supp hcop_tq))
          (toOuterMeasure_bad_le_zero_of_supp (hsm_supp hcop_tq))
          fun aB bSh eB aG gSh eG a_in v_in e_sm hBsh heB hGsh heG hv' hsm' => by
            let mIn := (batchEquiv hm ζ hprim).symm u
            let vEff : Negacyclic ℤ (2 ^ m) :=
              centerLiftPoly mIn + (t : ℤ) • (v_in - ((q / t : ℕ) : ℤ) • 1) - ((q % t : ℕ) : ℤ) • 1
            obtain ⟨hph, hmod, hv_eff⟩ := BGV.phase_encrypt_add_shift (q := q) (∑ i, s i) a_in
              (v_in - ((q / t : ℕ) : ℤ) • 1) 1 hv' Negacyclic.abs_one_coeffs_le mIn
            have hmu := batchEquiv_bgv_shift_mu hm hprim u vEff hmod
            have hok : batchEquiv hm ζ hprim (shamirBgvDecrypt t hcop S _ fun i =>
                shamirPartial n (t : ℤ) _ (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) =
                fun row => (M row).mulVec (((u - fun _ _ => (q : ZMod t)) :
                  Fin 2 → Fin (2 ^ m / 2) → ZMod t) row) :=
              funext fun row => funext fun col =>
                batchEquiv_shamir_bsgsDiag_bgvDecrypt hm ζ hprim (hn hcop_tq) hkn hnq hcop r S
                  (hS hcop_tq) b ℓ B_e B_d _ B_sm (hq hcop_tq) s aB bSh eB hBsh heB aG gSh eG hGsh
                  heG M diagPt (hdiag_mod hcop_tq) (hdiag_bd hcop_tq) _ vEff
                  (u - fun _ _ => (q : ZMod t)) e_sm (by simpa only [sub_add_cancel] using hph)
                  hmu hv_eff hsm' (hdec hcop_tq) row col
            simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
            exact fun h => bsgs_bgv_shift_ne hcop_tq M u (hM hcop_tq) (hok.symm.trans h)
        ).trans (by simp)).trans (by simp)
  · exact succProbability_shamirBsgsDiagBgvDecodeErrorGame_of_not_coprime hm hkn hnq hcop b ζ
      hprim hcop_tq _ _ _ _ _ _ _ _ _

/-- Shamir `(k + 1)`-of-`n` threshold CKKS `SlotBatching.bsgsDiag` approximate decoding-error
game. -/
@[expose] noncomputable def shamirBsgsDiagCkksDecodeErrorGame {m q k n ℓ n₁ n₂ : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (b : ℕ) (Δ ε : ℝ) (S : Finset (Fin n))
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (msg : Negacyclic ℤ (2 ^ m)) : Game :=
  let _ := Classical.propDecidable
  do
    let s ← sLaw
    let r ← PMF.uniformOfFintype (Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    let keys ← collectiveBsgsKeysLaw 1 b s babyErrLaw giantErrLaw
    let a_in ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let err_in ← errLaw
    let e_sm ← smudgLaw
    let ctOut := bsgsDiag b ℓ n₁ n₂ keys.babyKeys keys.giantKeys preDiag
      (CKKS.encrypt (∑ i, s i) a_in msg err_in)
    pure (decide (∃ idx : Fin (2 ^ m / 2),
      ε < ‖ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
          (fun i => shamirPartial n 1 ctOut (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) idx -
        M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) idx‖))

/-- Tail union bound for `shamirBsgsDiagCkksDecodeErrorGame` (allows `m = 0` or
`n₁ = 0 ∨ n₂ = 0`). -/
theorem succProbability_shamirBsgsDiagCkksDecodeErrorGame_le
    {m q k n ℓ n₁ n₂ b B_e B_v B_sm : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (hn : n₂ * n₁ = 2 ^ m / 2) {Δ ε_diag B_msg ε : ℝ} (hΔ : 0 < n₁ → 0 < n₂ → 0 < Δ)
    (hq : 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : 0 < n₁ → 0 < n₂ → k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (idx : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) idx - M_target (idx - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (idx + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg idx‖ ≤ B_msg)
    (hbudget : ∀ idx : Fin (2 ^ m / 2),
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
        ((2 ^ m : ℝ) * (B_v : ℝ)) idx + ((2 ^ m : ℕ) : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : ∀ j : Fin (2 ^ m / 2), ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        ((∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
            ((2 ^ m : ℝ) * (B_v : ℝ)) j) +
        ((S.card * Nat.factorial n ^ 2 : ℕ) : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    {δ_baby δ_giant δ_v δ_sm : ℝ≥0}
    (hbaby : 0 < n₂ ∧ 1 < n₁ → ∀ j,
      (babyErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_baby)
    (hgiant : 0 < n₁ ∧ 1 < n₂ → ∀ j,
      (giantErrLaw j).toOuterMeasure {e | ¬ ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ)} ≤ δ_giant)
    (hv : 0 < n₁ ∧ 0 < n₂ → errLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ)} ≤ δ_v)
    (hsm : 0 < n₁ ∧ 0 < n₂ →
      smudgLaw.toOuterMeasure {e | ¬ ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (shamirBsgsDiagCkksDecodeErrorGame hkn hnq b Δ ε S sLaw babyErrLaw giantErrLaw errLaw
      smudgLaw preDiag M_target msg).succProbability ≤
      (if n₂ = 0 ∨ n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby) +
        (if n₁ = 0 ∨ n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant) +
        if n₁ = 0 ∨ n₂ = 0 then 0 else δ_v + δ_sm := by
  by_cases hm0 : m = 0
  · subst hm0
    unfold shamirBsgsDiagCkksDecodeErrorGame
    refine le_trans (Game.succProbability_bind_le_of_support sLaw _ fun _ _ =>
      Game.succProbability_bind_le_of_support _ _ fun _ _ =>
        Game.succProbability_bind_le_of_support _ _ fun _ _ =>
          Game.succProbability_bind_le_of_support _ _ fun _ _ =>
            Game.succProbability_bind_le_of_support _ _ fun _ _ =>
              Game.succProbability_bind_le_of_support _ _ fun _ _ => by
                have hno : ∀ (P : Fin (2 ^ 0 / 2) → Prop), ¬ ∃ j, P j := fun _ ⟨j, _⟩ => j.elim0
                dsimp only
                exact (congrArg Game.succProbability (congrArg (fun b : Bool => (pure b : Game))
                    (@decide_eq_false _ (Classical.propDecidable _) (hno _)))).trans_le
                  (le_of_eq Game.succProbability_pure_false)) zero_le
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have ⟨hn₁, hn₂⟩ : 0 < n₁ ∧ 0 < n₂ := ⟨Nat.pos_of_mul_pos_left (hn ▸ halfDim_pos hm),
        Nat.pos_of_mul_pos_right (hn ▸ halfDim_pos hm)⟩
    have hn0 : n ≠ 0 := by omega
    have hℓ : 1 < n₁ ∨ 1 < n₂ → ℓ ≠ 0 := fun h => bsgs_ell_ne_zero_of_prime (hq hn₁ hn₂ h)
    unfold shamirBsgsDiagCkksDecodeErrorGame
    refine (Game.succProbability_bind_le_of_support sLaw _ fun s _ =>
      Game.succProbability_bind_le_of_support _ _ fun r _ =>
        Game.succProbability_le_of_toOuterMeasure_true_le <|
          toOuterMeasure_collectiveBsgsKeys_enc_le 1 b s babyErrLaw giantErrLaw errLaw smudgLaw _ _
            {true} _ (fun _ j => hbaby ⟨hn₂, Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)⟩
              j) (fun _ j => hgiant ⟨hn₁, Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)⟩ j)
            (hv ⟨hn₁, hn₂⟩) (hsm ⟨hn₁, hn₂⟩)
            fun aB bSh eB aG gSh eG a_in err_in e_sm hBsh heB hGsh heG he' hsm' => by
              let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (aB j) (bSh j))
                (fun j => collectiveAutKey (aG j) (gSh j)) preDiag
                (CKKS.encrypt (∑ i, s i) a_in msg err_in)
              have hnot : ¬ ∃ idx : Fin (2 ^ m / 2), ε < ‖ckksShamirDecrypt
                  (pow_ne_zero m two_ne_zero) Δ S ctOut (fun i =>
                    shamirPartial n 1 ctOut (shamirShare hkn hnq r (∑ i, s i) i) (e_sm i)) idx -
                  M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j /
                    (Δ : ℂ)) idx‖ := by
                rintro ⟨idx, hidx⟩
                have hBerr (j : Fin (2 ^ m / 2)) :
                    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err_in j‖ ≤
                      (2 ^ m : ℝ) * (B_v : ℝ) := by
                  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
                    CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) err_in
                      (fun i => by exact_mod_cast he' i) j
                have hle := shamir_bsgsDiag_ckksDecrypt_error_le hn hkn hnq (hΔ hn₁ hn₂) S
                  (hS hn₁ hn₂) r b ℓ B_e B_sm
                  (hq hn₁ hn₂) s aB bSh eB hBsh heB aG gSh eG hGsh heG preDiag M_target happrox
                  (CKKS.encrypt (∑ i, s i) a_in msg err_in) msg err_in e_sm
                  (CKKS.phase_encrypt _ _ _ _) hmsg hBerr hsm' hnowrap idx
                linarith [hle.trans (hbudget idx)]
              exact fun h => hnot
                (@of_decide_eq_true _ (Classical.propDecidable _) (Set.mem_singleton_iff.mp h))
          ).trans_eq (by
      simpa only [hn₁.ne', hn₂.ne', false_or, ite_false] using
        congrArg (· + (δ_v + δ_sm)) (bsgs_shamir_ite_eq hn0 hℓ δ_baby δ_giant))

/-- Sub-Gaussian tail specialization of `succProbability_shamirBsgsDiagCkksDecodeErrorGame_le`. -/
theorem succProbability_shamirBsgsDiagCkksDecodeErrorGame_le_of_subgaussian
    {m q k n ℓ n₁ n₂ b B_e B_v B_sm : ℕ} [Fact q.Prime] {Ω_b Ω_g Ω_v Ω_sm : Type*}
    [Finite Ω_b] [Finite Ω_g] [Finite Ω_v] [Finite Ω_sm]
    [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [MeasurableSpace Ω_g] [MeasurableSingletonClass Ω_g]
    [MeasurableSpace Ω_v] [MeasurableSingletonClass Ω_v]
    [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (hkn : k < n) (hnq : n < q) (hn : n₂ * n₁ = 2 ^ m / 2) {Δ ε_diag B_msg ε : ℝ}
    (hΔ : 0 < n₁ → 0 < n₂ → 0 < Δ)
    (hq : 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (S : Finset (Fin n)) (hS : 0 < n₁ → 0 < n₂ → k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (μ_b : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_g : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_g) (val_g : Ω_g → ℤ) (σ_g : ℝ≥0)
    (μ_v : Fin (2 ^ m) → PMF Ω_v) (val_v : Ω_v → ℤ) (σ_v : ℝ≥0)
    (μ_sm : Fin n × Fin (2 ^ m) → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_b : 0 < n₂ ∧ 1 < n₁ → ∀ j p,
      HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b j p).toMeasure)
    (hsub_g : 0 < n₁ ∧ 1 < n₂ → ∀ j p,
      HasSubgaussianMGF (fun x => (val_g x : ℝ)) (σ_g ^ 2) (μ_g j p).toMeasure)
    (hsub_v : 0 < n₁ ∧ 0 < n₂ → ∀ p,
      HasSubgaussianMGF (fun x => (val_v x : ℝ)) (σ_v ^ 2) (μ_v p).toMeasure)
    (hsub_sm : 0 < n₁ ∧ 0 < n₂ → ∀ i ∈ S, ∀ idx,
      HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm (i, idx)).toMeasure)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (idx : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) idx - M_target (idx - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (idx + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg idx‖ ≤ B_msg)
    (hbudget : ∀ idx : Fin (2 ^ m / 2),
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
        ((2 ^ m : ℝ) * (B_v : ℝ)) idx + ((2 ^ m : ℕ) : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ ≤ ε)
    (hnowrap : ∀ j : Fin (2 ^ m / 2), ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        ((∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg
            ((2 ^ m : ℝ) * (B_v : ℝ)) j) +
        ((S.card * Nat.factorial n ^ 2 : ℕ) : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2) :
    (shamirBsgsDiagCkksDecodeErrorGame hkn hnq b Δ ε S sLaw
      (fun j => (Probability.PMF.pi (μ_b j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_b (ω ((i, l), idx)))
      (fun j => (Probability.PMF.pi (μ_g j)).map fun ω i l =>
        Negacyclic.ofCoeffs fun idx => val_g (ω ((i, l), idx)))
      ((Probability.PMF.pi μ_v).map fun ω => Negacyclic.ofCoeffs fun idx => val_v (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun idx => val_sm (ω (i, idx)))
      preDiag M_target msg).succProbability ≤
      (if n₂ = 0 ∨ n₁ ≤ 1 then 0 else ((n₁ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
      (if n₁ = 0 ∨ n₂ ≤ 1 then 0 else ((n₂ - 1 : ℕ) : ℝ≥0) * Real.toNNReal
        (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_g : ℝ) ^ 2))))) +
      if n₁ = 0 ∨ n₂ = 0 then 0 else
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_v + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_v : ℝ) ^ 2)))) +
        Real.toNNReal (((S.card * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2)))) :=
  succProbability_shamirBsgsDiagCkksDecodeErrorGame_le hkn hnq hn hΔ hq S hS sLaw _ _ _ _
    preDiag M_target msg happrox hmsg hbudget hnowrap
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_b j) val_b σ_b B_e (hsub_b h j))
    (fun h j => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_g j) val_g σ_g B_e (hsub_g h j))
    (fun h => toOuterMeasure_polyOfCoeffLaw_le μ_v val_v σ_v B_v (hsub_v h))
    (fun h => toOuterMeasure_polyFamilyOfCoeffLaw_subset_le S μ_sm val_sm σ_sm B_sm (hsub_sm h))

/-- Exact `= 1` true-target failure for `shamirBsgsDiagCkksDecodeErrorGame` under the additive
input error shift `(shift : ℤ) • 1`. -/
theorem succProbability_shamirBsgsDiagCkksDecodeErrorGame_shift_eq_one
    {m q k n ℓ n₁ n₂ b B_e B_v B_sm shift : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (hn : n₂ * n₁ = 2 ^ m / 2) {Δ ε_diag B_msg ε : ℝ} (hΔ : 0 < Δ)
    (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b)) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (sLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (smudgLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (idx : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) idx - M_target (idx - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (idx + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (hmsg : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg idx‖ ≤ B_msg)
    (hbaby_supp : 1 < n₁ → ∀ j, ∀ e ∈ (babyErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hgiant_supp : 1 < n₂ → ∀ j, ∀ e ∈ (giantErrLaw j).support,
      ∀ i l idx, |(e i l).coeffs idx| ≤ (B_e : ℤ))
    (hv_supp : ∀ e ∈ errLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_v : ℤ))
    (hsm_supp : ∀ e ∈ smudgLaw.support, ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : ∀ j : Fin (2 ^ m / 2), ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        ((∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * (B_msg + (shift : ℝ)) +
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag (B_msg + (shift : ℝ))
            ((2 ^ m : ℝ) * (B_v : ℝ)) j) +
        ((S.card * Nat.factorial n ^ 2 : ℕ) : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hmis : ∃ r₀ : Fin (2 ^ m / 2),
      ε + (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag (B_msg + (shift : ℝ))
        ((2 ^ m : ℝ) * (B_v : ℝ)) r₀ + ((2 ^ m : ℕ) : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ <
        (shift : ℝ) / Δ * ‖M_target.mulVec (fun _ => (1 : ℂ)) r₀‖) :
    (shamirBsgsDiagCkksDecodeErrorGame hkn hnq b Δ ε S sLaw babyErrLaw giantErrLaw
      (errLaw.map fun e => e + (shift : ℤ) • 1) smudgLaw preDiag M_target msg).succProbability =
      1 := by
  classical
  obtain ⟨r₀, hmis₀⟩ := hmis
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold shamirBsgsDiagCkksDecodeErrorGame
  refine (PMF.toOuterMeasure_bind_le sLaw _ {false} (error := 0) fun s =>
    PMF.toOuterMeasure_bind_le _ _ {false} (error := 0) fun r =>
      (toOuterMeasure_collectiveBsgsKeys_enc_le (δ_baby := 0) (δ_giant := 0) (δ_v := 0) (δ_sm := 0)
        1 b s babyErrLaw giantErrLaw _ smudgLaw
        (fun e => ∀ idx, |(e - (shift : ℤ) • 1).coeffs idx| ≤ (B_v : ℤ)) _ {false} _
        (fun _ j => toOuterMeasure_bad_le_zero_of_supp
          (hbaby_supp (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j))
        (fun _ j => toOuterMeasure_bad_le_zero_of_supp
          (hgiant_supp (Nat.lt_sub_iff_add_lt.mp (Nat.zero_lt_of_lt j.isLt)) j))
        (toOuterMeasure_shift_le_zero (α := Negacyclic ℤ (2 ^ m)) errLaw _ hv_supp)
        (toOuterMeasure_bad_le_zero_of_supp hsm_supp)
        fun aB bSh eB aG gSh eG a_in e_in e_sm hBsh heB hGsh heG he' hsm' => by
          let e0 := e_in - (shift : ℤ) • 1
          have hph : (CKKS.encrypt (∑ i, s i) a_in msg e_in).phase (∑ i, s i) =
              castPoly ((msg + (shift : ℤ) • 1) + e0) := by
            rw [CKKS.phase_encrypt]
            exact congrArg castPoly (by
            dsimp only [e0]
            abel)
          have hBerr (j : Fin (2 ^ m / 2)) :
              ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) e0 j‖ ≤ (2 ^ m : ℝ) * (B_v : ℝ) := by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using
              CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) e0
                (fun idx => by exact_mod_cast he' idx) j
          have hbd := shamir_bsgsDiag_ckksDecrypt_error_le hn hkn hnq hΔ S hS r b ℓ B_e B_sm hq s
            aB bSh eB hBsh heB aG gSh eG hGsh heG preDiag M_target happrox _
            (msg + (shift : ℤ) • 1) e0 e_sm hph (CKKS.bsgs_ckks_msg_shift_bd msg hmsg) hBerr hsm'
            hnowrap r₀
          have hgt := CKKS.norm_sub_triangle_of_lt hbd (by
            rwa [CKKS.bsgs_ckks_mulVec_shift hΔ M_target msg r₀])
          simp only [Set.mem_singleton_iff]
          intro hf
          exact (decide_eq_false_iff_not.mp hf) ⟨r₀, hgt⟩).trans (by simp)).trans (by simp)

/-! ### 2. Concrete Non-Vacuity and Non-Coprime Rejection Witnesses -/

private theorem shamirWitPrime : Nat.Prime 7340033 :=
  let cert : List Cslib.Pratt.Step :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨7, 3, [2, 3]⟩, ⟨7340033, 3, 7 :: List.replicate 20 2⟩]
  Cslib.Pratt.prime_of_certifies (cert := cert) (by decide +kernel)

private theorem shamirDiagErrLe (ℓ B_e B_v : ℕ) (B_msg : ℝ) (r : Fin 2) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if b = a + 1 then 1 else 0
    CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 ℓ (2 * B_e) M 0 B_msg
      ((2 ^ 2 : ℝ) * (B_v : ℝ)) r ≤ 4 * (B_v : ℝ) + 4 * (ℓ : ℝ) * 4 * ((2 * B_e : ℕ) : ℝ) := by
  intro M
  have hrow : (∑ c : Fin 2, ‖M r c‖) = 1 := by fin_cases r <;> simp [M, Fin.sum_univ_two]
  have hsum : (∑ j : Fin 2, if j.val = 0 then (0 : ℝ)
      else ‖M r (r + finProdFinEquiv ((0 : Fin 1), j))‖) = 1 := by
    fin_cases r <;> simp [M, Fin.sum_univ_two, finProdFinEquiv]
  simp only [CKKS.bsgsDiagApproxErrBound, zero_mul, mul_zero, add_zero, zero_add, one_mul,
    Fin.sum_univ_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, finCongr_refl, Equiv.refl_apply]
  have h1 : (∑ c : Fin 2, ‖M r c‖) * (2 ^ 2 * (B_v : ℝ)) = 4 * (B_v : ℝ) := by
    rw [show (∑ c : Fin 2, ‖M r c‖) = 1 from hrow]
    ring
  have h2 : (∑ x : Fin 2, if x.val = 0 then (0 : ℝ)
      else ‖M r (r + finProdFinEquiv ((0 : Fin 1), x))‖) = 1 := hsum
  calc
    (∑ c : Fin 2, ‖M r c‖) * (2 ^ 2 * (B_v : ℝ)) +
        ((∑ x : Fin 2, if x.val = 0 then (0 : ℝ)
          else ‖M r (r + finProdFinEquiv ((0 : Fin 1), x))‖) + ((1 - 1 : ℕ) : ℝ)) *
          (2 ^ 2 * (ℓ : ℝ) * 2 ^ 2 * ((2 ^ 1 - 1 : ℕ) : ℝ) * (2 * (B_e : ℝ))) =
        4 * (B_v : ℝ) + 4 * (ℓ : ℝ) * 4 * (2 * (B_e : ℝ)) := by
      rw [h1, h2]
      norm_num
    _ ≤ 4 * (B_v : ℝ) + 4 * (ℓ : ℝ) * 4 * (2 * (B_e : ℝ)) := le_rfl

private theorem shamirWitHprim :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) ?_
  rw [show (2 : ZMod 17) ^ 2 ^ 2 = ((2 ^ 4 : ℕ) : ZMod 17) by norm_num]
  rw [show (-1 : ZMod 17) = ((16 : ℕ) : ZMod 17) from
    neg_eq_iff_add_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self 17)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by decide)

private theorem shamirWitDiagMod (hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2))
    (i : Fin 1) (j : Fin 2) :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    castPoly (q := 17) (if j.val = 1 then (1 : Negacyclic ℤ 4) else 0) =
      diagPoly (m := 2) (by decide) 2 hprim 2 i.val j.val
        (fun _ (r c : Fin 2) => if c = r + 1 then 1 else 0) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine (batchEquiv (m := 2) (by decide) 2 hprim).injective ?_
  ext row col
  fin_cases i
  fin_cases j <;> fin_cases col <;>
    simp [diagPoly, Fin.ext_iff, Fin.val_add, rotCol_val]

private theorem shamirWitNowrap {B_e B_v : ℕ} {B_msg : ℝ}
    (h : 4 * (B_msg + (4 * (B_v : ℝ) + 4 * 24 * 4 * (2 * (B_e : ℝ)))) + 8 * (B_v : ℝ) <
      ((7340033 : ℕ) : ℝ) / 2) (j : Fin (2 ^ 2 / 2)) :
    let MC : Matrix (Fin 2) (Fin 2) ℂ := fun r c => if c = r + 1 then 1 else 0
    ((Nat.factorial 2 ^ 2 : ℕ) : ℝ) *
        ((∑ c : Fin 2, ‖MC j c‖) * B_msg +
          CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 24 (2 * B_e) MC 0
            B_msg ((2 ^ 2 : ℝ) * (B_v : ℝ)) j) +
        ((({0, 1} : Finset (Fin 2)).card * Nat.factorial 2 ^ 2 : ℕ) : ℝ) * (B_v : ℝ) <
      ((7340033 : ℕ) : ℝ) / 2 := by
  intro MC
  have he := shamirDiagErrLe 24 B_e B_v B_msg j
  have hrow : (∑ c : Fin 2, ‖MC j c‖) = 1 := by fin_cases j <;> simp [MC, Fin.sum_univ_two]
  have hprod : (∑ c : Fin 2, ‖MC j c‖) * B_msg = B_msg := by
    rw [show (∑ c : Fin 2, ‖MC j c‖) = 1 from hrow]
    ring
  have hfac : ((Nat.factorial 2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
  have hsc : ((({0, 1} : Finset (Fin 2)).card * Nat.factorial 2 ^ 2 : ℕ) : ℝ) = 8 := by
    norm_num [show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
  rw [hfac, hsc, hprod]
  have he' : CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 24 (2 * B_e) MC 0
      B_msg ((2 ^ 2 : ℝ) * (B_v : ℝ)) j ≤ 4 * (B_v : ℝ) + 4 * 24 * 4 * (2 * (B_e : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using he
  have hmul : 4 * (B_msg + CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 24
        (2 * B_e) MC 0 B_msg ((2 ^ 2 : ℝ) * (B_v : ℝ)) j) ≤
      4 * (B_msg + (4 * (B_v : ℝ) + 4 * 24 * 4 * (2 * (B_e : ℝ)))) :=
    mul_le_mul_of_nonneg_left (add_le_add_right he' B_msg) (by norm_num)
  exact lt_of_le_of_lt (add_le_add_left hmul _) h

private theorem shamirWitExpLtOne {x : ℝ≥0}
    (hx : x ≤ Real.toNNReal (192 * (2 * Real.exp (-18))) +
      (Real.toNNReal (4 * (2 * Real.exp (-18))) + Real.toNNReal (8 * (2 * Real.exp (-18))))) :
    x < 1 := by
  have he : Real.exp (-18) ≤ 1 / 262144 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  have h2e : 0 ≤ 2 * Real.exp (-18) := by positivity
  have hr (k : ℝ) (hk : 0 ≤ k) : (Real.toNNReal (k * (2 * Real.exp (-18))) : ℝ) =
      k * (2 * Real.exp (-18)) := Real.coe_toNNReal _ (mul_nonneg hk h2e)
  refine lt_of_le_of_lt hx ?_
  rw [← NNReal.coe_lt_coe]
  push_cast
  rw [hr 192 (by norm_num), hr 4 (by norm_num), hr 8 (by norm_num)]
  linarith

private theorem shamirWitDiagBd (i : Fin 1) (j : Fin 2) (idx : Fin 4) :
    |(if j.val = 1 then (1 : Negacyclic ℤ 4) else 0).coeffs idx| ≤ (1 : ℤ) := by
  fin_cases i
  fin_cases j
  · simp
  · simp only [↓reduceIte, Negacyclic.coeffs_one]
    split_ifs <;> norm_num

private theorem shamirWitShift :
    let MC : Matrix (Fin 2) (Fin 2) ℂ := fun r c => if c = r + 1 then 1 else 0
    let S : Finset (Fin 2) := {0, 1}
    ∃ r₀ : Fin (2 ^ 2 / 2), 1 + (CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 24
        (2 * 1) MC 0 (2 ^ 16 + ((2 ^ 17 : ℕ) : ℝ)) ((2 ^ 2 : ℝ) * (1 : ℕ)) r₀ +
        ((2 ^ 2 : ℕ) : ℝ) * ((S.card : ℝ) * (1 : ℕ))) / (2 ^ 15 : ℝ) <
      ((2 ^ 17 : ℕ) : ℝ) / (2 ^ 15 : ℝ) * ‖MC.mulVec (fun _ => (1 : ℂ)) r₀‖ := by
  intro MC S
  let h0 : Fin (2 ^ 2 / 2) := ⟨0, by decide⟩
  have hcard : S.card = 2 := by decide
  have he := shamirDiagErrLe 24 1 1 (2 ^ 16 + ((2 ^ 17 : ℕ) : ℝ)) h0
  have hm1 : ‖MC.mulVec (fun _ => (1 : ℂ)) h0‖ = 1 := by simp [MC, h0, Matrix.mulVec, dotProduct]
  have he' : CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 24 (2 * 1) MC 0
      (2 ^ 16 + ((2 ^ 17 : ℕ) : ℝ)) ((2 ^ 2 : ℝ) * (1 : ℕ)) h0 ≤ 772 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using he.trans_eq (by norm_num)
  have hlhs : 1 + (CKKS.bsgsDiagApproxErrBound (m := 2) (n₁ := 2) (n₂ := 1) rfl 1 24 (2 * 1) MC 0
      (2 ^ 16 + ((2 ^ 17 : ℕ) : ℝ)) ((2 ^ 2 : ℝ) * (1 : ℕ)) h0 +
      ((2 ^ 2 : ℕ) : ℝ) * ((S.card : ℝ) * (1 : ℕ))) / (2 ^ 15 : ℝ) < 4 := by
    rw [hcard]
    norm_num at he' ⊢
    linarith
  have hrhs : ((2 ^ 17 : ℕ) : ℝ) / (2 ^ 15 : ℝ) * ‖MC.mulVec (fun _ => (1 : ℂ)) h0‖ = 4 :=
    (congrArg (fun z : ℝ => ((2 ^ 17 : ℕ) : ℝ) / (2 ^ 15 : ℝ) * z) hm1).trans (by norm_num)
  exact ⟨h0, hlhs.trans_eq hrhs.symm⟩

-- W1c: Shamir `2`-of-`2` (`m = 2, d = 4, n₁ = 2, n₂ = 1, k = 1, n = 2, S = {0, 1}`, Pratt-certified
-- prime `q = 7340033 = 7 * 2 ^ 20 + 1`, `t = 17, ζ = 2, b = 1, ℓ = 24, σ = 1, B = 5`) `< 1`
-- witnesses across BFV, BGV, and CKKS (active baby rotation, zero giant rotations, nonzero target).
private example : ∃ (hq : Fact (Nat.Prime 7340033)) (ht : Fact (Nat.Prime 17))
    (hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2)),
    let _ := hq
    let _ := ht
    let hkn : 1 < 2 := by decide
    let hnq : 2 < 7340033 := by norm_num
    let hcop : Nat.Coprime (Nat.factorial 2) 17 := by decide
    let S : Finset (Fin 2) := {0, 1}
    let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 7340033) 4)
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let c := PMF.uniformOfFintype Bool
    let babyL := (Probability.PMF.pi fun _ : (Fin 2 × Fin 24) × Fin 4 => c).map
      fun ω i l => Negacyclic.ofCoeffs fun idx => coin (ω ((i, l), idx))
    let vL := (Probability.PMF.pi fun _ : Fin 4 => c).map
      fun ω => Negacyclic.ofCoeffs fun idx => coin (ω idx)
    let smL := (Probability.PMF.pi fun _ : Fin 2 × Fin 4 => c).map
      fun ω i => Negacyclic.ofCoeffs fun idx => coin (ω (i, idx))
    let diag : Fin 1 → Fin 2 → Negacyclic ℤ 4 := fun _ j => if j.val = 1 then 1 else 0
    let M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) := fun _ r c => if c = r + 1 then 1 else 0
    let MC : Matrix (Fin 2) (Fin 2) ℂ := fun r c => if c = r + 1 then 1 else 0
    let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
    let msg : Negacyclic ℤ 4 := (2 ^ 16 : ℕ) • 1
    (shamirBsgsDiagBfvDecodeErrorGame (m := 2) (t := 17) (q := 7340033) (k := 1) (n := 2)
      (ℓ := 24) (n₁ := 2) (n₂ := 1) (by decide) hkn hnq hcop 1 2 hprim S sL
      (fun _ => babyL) (fun i => i.elim0) vL smL M diag u).succProbability < 1 ∧
    (shamirBsgsDiagBgvDecodeErrorGame (m := 2) (t := 17) (q := 7340033) (k := 1) (n := 2)
      (ℓ := 24) (n₁ := 2) (n₂ := 1) (by decide) hkn hnq hcop 1 2 hprim S sL
      (fun _ => babyL) (fun i => i.elim0) vL smL M diag u).succProbability < 1 ∧
    (shamirBsgsDiagCkksDecodeErrorGame (m := 2) (q := 7340033) (k := 1) (n := 2) (ℓ := 24)
      (n₁ := 2) (n₂ := 1) hkn hnq 1 (2 ^ 15) 1 S sL (fun _ => babyL) (fun i => i.elim0)
      vL smL diag MC msg).succProbability < 1 := by
  have : Fact (Nat.Prime 7340033) := ⟨shamirWitPrime⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨inferInstance, inferInstance, shamirWitHprim, ?_⟩
  intro _ _ hkn hnq hcop S sL coin c babyL vL smL diag M MC u msg
  have hs : HasSubgaussianMGF (fun x => (coin x : ℝ)) ((1 : ℝ≥0) ^ 2) c.toMeasure :=
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hdiagBd (i : Fin 1) (j : Fin 2) (idx : Fin 4) : |(diag i j).coeffs idx| ≤ (1 : ℤ) :=
    shamirWitDiagBd i j idx
  have hcard : S.card = 2 := by decide
  have hB0 := succProbability_shamirBsgsDiagBfvDecodeErrorGame_le_of_subgaussian (m := 2) (t := 17)
    (q := 7340033) (k := 1) (n := 2) (ℓ := 24) (n₁ := 2) (n₂ := 1) (b := 1) (B_e := 5) (B_d := 1)
    (B_v := 5) (B_sm := 5) (by decide) hkn hnq hcop 2 shamirWitHprim rfl (fun _ => by norm_num) S
    (by decide) sL (fun _ _ => c) coin 1 (fun i => i.elim0) coin 1 (fun _ => c) coin 1
    (fun _ => c) coin 1 (fun _ _ _ => hs) (fun h => by omega) (fun _ => hs) (fun _ _ _ => hs)
    M diag (shamirWitDiagMod shamirWitHprim) hdiagBd u (by norm_num [hcard, bsgsKsFactor])
  have hG0 := succProbability_shamirBsgsDiagBgvDecodeErrorGame_le_of_subgaussian (m := 2) (t := 17)
    (q := 7340033) (k := 1) (n := 2) (ℓ := 24) (n₁ := 2) (n₂ := 1) (b := 1) (B_e := 5) (B_d := 1)
    (B_v := 5) (B_sm := 5) (by decide) hkn hnq hcop 2 shamirWitHprim rfl (by simp)
    (fun _ => by norm_num) S (by decide) sL (fun _ _ => c) coin 1 (fun i => i.elim0) coin 1
    (fun _ => c) coin 1 (fun _ => c) coin 1 (fun _ _ _ => hs) (fun h => by omega) (fun _ => hs)
    (fun _ _ _ => hs) M diag (shamirWitDiagMod shamirWitHprim) hdiagBd u
    (by norm_num [hcard, bsgsKsFactor])
  have hC0 := succProbability_shamirBsgsDiagCkksDecodeErrorGame_le_of_subgaussian (m := 2)
    (q := 7340033) (k := 1) (n := 2) (ℓ := 24) (n₁ := 2) (n₂ := 1) (b := 1) (B_e := 5) (B_v := 5)
    (B_sm := 5) hkn hnq rfl (Δ := 2 ^ 15) (ε_diag := 0) (B_msg := 2 ^ 16) (ε := 1)
    (fun _ _ => by norm_num) (fun _ _ _ => by norm_num) S (fun _ _ => by decide) sL
    (fun _ _ => c) coin 1 (fun i => i.elim0) coin 1 (fun _ => c) coin 1 (fun _ => c) coin 1
    (fun _ _ _ => hs) (fun ⟨_, h⟩ => by omega) (fun _ _ => hs) (fun _ _ _ _ => hs) diag MC msg
    (fun i j idx => by
      fin_cases i
      fin_cases j <;> fin_cases idx <;> simp [diag, MC])
    (fun idx => by
      have hm : msg = ((2 ^ 16 : ℕ) : Negacyclic ℤ 4) := by simp [msg, nsmul_eq_mul]
      rw [hm, map_natCast, Pi.natCast_apply, Complex.norm_natCast]
      norm_num)
    (fun idx => by
      have he := shamirDiagErrLe 24 5 5 (2 ^ 16) idx
      refine (div_le_iff₀ (by norm_num)).mpr ?_
      rw [hcard]
      norm_num at he ⊢
      linarith)
    (shamirWitNowrap (B_e := 5) (B_v := 5) (B_msg := 2 ^ 16) (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · refine shamirWitExpLtOne ((le_of_eq ?_).trans (hB0.trans_eq (by norm_num [hcard])))
    congr 2
    exact funext fun i => i.elim0
  · refine shamirWitExpLtOne ((le_of_eq ?_).trans (hG0.trans_eq (by norm_num [hcard])))
    congr 2
    exact funext fun i => i.elim0
  · refine shamirWitExpLtOne ((le_of_eq ?_).trans (hC0.trans_eq (by norm_num [hcard])))
    congr 2
    exact funext fun i => i.elim0

-- W1d: Shamir `2`-of-`2` (`m = 2, d = 4, n₁ = 2, n₂ = 1, q = 7340033`) true-target
-- input-noise-shift `= 1` witnesses across BFV, BGV, and CKKS.
private example : ∃ (hq : Fact (Nat.Prime 7340033)) (ht : Fact (Nat.Prime 17))
    (hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2)),
    let _ := hq
    let _ := ht
    let hkn : 1 < 2 := by decide
    let hnq : 2 < 7340033 := by norm_num
    let hcop : Nat.Coprime (Nat.factorial 2) 17 := by decide
    let S : Finset (Fin 2) := {0, 1}
    let sL := PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod 7340033) 4)
    let coin : Bool → ℤ := fun x => if x then 1 else -1
    let c := PMF.uniformOfFintype Bool
    let babyL := (Probability.PMF.pi fun _ : (Fin 2 × Fin 24) × Fin 4 => c).map
      fun ω i l => Negacyclic.ofCoeffs fun idx => coin (ω ((i, l), idx))
    let vL := (Probability.PMF.pi fun _ : Fin 4 => c).map
      fun ω => Negacyclic.ofCoeffs fun idx => coin (ω idx)
    let smL := (Probability.PMF.pi fun _ : Fin 2 × Fin 4 => c).map
      fun ω i => Negacyclic.ofCoeffs fun idx => coin (ω (i, idx))
    let diag : Fin 1 → Fin 2 → Negacyclic ℤ 4 := fun _ j => if j.val = 1 then 1 else 0
    let M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 17) := fun _ r c => if c = r + 1 then 1 else 0
    let MC : Matrix (Fin 2) (Fin 2) ℂ := fun r c => if c = r + 1 then 1 else 0
    let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
    let msg : Negacyclic ℤ 4 := (2 ^ 16 : ℕ) • 1
    let shiftB : Negacyclic ℤ 4 := (BFV.delta 7340033 17 : ℤ) • BFV.plainLift
        ((batchEquiv (m := 2) (by decide) 2 hprim).symm u)
    (shamirBsgsDiagBfvDecodeErrorGame (m := 2) (t := 17) (q := 7340033) (k := 1) (n := 2)
      (ℓ := 24) (n₁ := 2) (n₂ := 1) (by decide) hkn hnq hcop 1 2 hprim S sL (fun _ => babyL)
      (fun i => i.elim0) (vL.map fun v => v + shiftB) smL M diag u).succProbability = 1 ∧
    (shamirBsgsDiagBgvDecodeErrorGame (m := 2) (t := 17) (q := 7340033) (k := 1) (n := 2)
      (ℓ := 24) (n₁ := 2) (n₂ := 1) (by decide) hkn hnq hcop 1 2 hprim S sL (fun _ => babyL)
      (fun i => i.elim0) (vL.map fun v => v + ((7340033 / 17 : ℕ) : ℤ) • 1) smL M diag u
      ).succProbability = 1 ∧
    (shamirBsgsDiagCkksDecodeErrorGame (m := 2) (q := 7340033) (k := 1) (n := 2) (ℓ := 24)
      (n₁ := 2) (n₂ := 1) hkn hnq 1 (2 ^ 15) 1 S sL (fun _ => babyL) (fun i => i.elim0)
      (vL.map fun e => e + ((2 ^ 17 : ℕ) : ℤ) • 1) smL diag MC msg).succProbability = 1 := by
  have : Fact (Nat.Prime 7340033) := ⟨shamirWitPrime⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨inferInstance, inferInstance, shamirWitHprim, ?_⟩
  intro _ _ hkn hnq hcop S sL coin c babyL vL smL diag M MC u msg shiftB
  have hcard : S.card = 2 := by decide
  have hcoin (x : Bool) : |coin x| ≤ (1 : ℤ) := by cases x <;> decide
  have hbabyS : ∀ e ∈ babyL.support, ∀ i l idx, |(e i l).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
    fun _ he i l idx => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using hcoin (ω ((i, l), idx))
  have hvS : ∀ v ∈ vL.support, ∀ idx, |v.coeffs idx| ≤ ((1 : ℕ) : ℤ) := fun _ hv idx => by
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
    simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using hcoin (ω idx)
  have hsmS : ∀ e ∈ smL.support, ∀ i ∈ S, ∀ idx, |(e i).coeffs idx| ≤ ((1 : ℕ) : ℤ) :=
    fun _ he i _ idx => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using hcoin (ω (i, idx))
  have hdiagBd (i : Fin 1) (j : Fin 2) (idx : Fin 4) : |(diag i j).coeffs idx| ≤ (1 : ℤ) :=
    shamirWitDiagBd i j idx
  let h0 : Fin (2 ^ 2 / 2) := ⟨0, by decide⟩
  refine ⟨succProbability_shamirBsgsDiagBfvDecodeErrorGame_shift_eq_one (B_e := 1) (B_d := 1)
      (B_v := 1) (B_sm := 1) (by decide) hkn hnq hcop 2 shamirWitHprim rfl (fun _ => by norm_num)
      S (by decide) sL _ _ _ _ M diag (shamirWitDiagMod shamirWitHprim) hdiagBd u u
      (fun h => (show (M 0).mulVec (fun _ => (1 : ZMod 17)) h0 ≠ 0 by
        simp [M, h0, Matrix.mulVec, dotProduct]) (congrFun (congrFun h 0) h0))
      (fun _ _ => hbabyS) (fun h => by omega) hvS hsmS (by norm_num [hcard, bsgsKsFactor]),
    succProbability_shamirBsgsDiagBgvDecodeErrorGame_shift_eq_one (B_e := 1) (B_d := 1) (B_v := 1)
      (B_sm := 1) (by decide) hkn hnq hcop 2 shamirWitHprim (fun _ => rfl) (fun _ _ => by norm_num)
      S (fun _ => by decide) sL _ _ _ _ M diag (fun _ => shamirWitDiagMod shamirWitHprim)
      (fun _ => hdiagBd) u (fun _ => ⟨0, h0, by simp [M, h0, Matrix.mulVec, dotProduct]⟩)
      (fun _ _ _ => hbabyS) (fun _ h => by omega) (fun _ => hvS) (fun _ => hsmS)
      (fun _ => by norm_num [hcard, bsgsKsFactor]),
    succProbability_shamirBsgsDiagCkksDecodeErrorGame_shift_eq_one (m := 2) (q := 7340033) (k := 1)
      (n := 2) (ℓ := 24) (n₁ := 2) (n₂ := 1) (b := 1) (B_e := 1) (B_v := 1) (B_sm := 1)
      (shift := 2 ^ 17) hkn hnq rfl (Δ := 2 ^ 15) (ε_diag := 0) (B_msg := 2 ^ 16) (ε := 1)
      (by norm_num) (fun _ => by norm_num) S (by decide) sL _ _ _ _ diag MC msg
      (fun i j idx => by
        fin_cases i
        fin_cases j <;> fin_cases idx <;> simp [diag, MC])
      (fun idx => by
        have hm : msg = ((2 ^ 16 : ℕ) : Negacyclic ℤ 4) := by simp [msg, nsmul_eq_mul]
        rw [hm, map_natCast, Pi.natCast_apply, Complex.norm_natCast]
        norm_num)
      (fun _ _ => hbabyS) (fun h => by omega) hvS hsmS
      (shamirWitNowrap (B_e := 1) (B_v := 1) (B_msg := 2 ^ 16 + ((2 ^ 17 : ℕ) : ℝ)) (by norm_num))
      shamirWitShift⟩

-- W2: Shamir non-coprime BGV rejection (`t = q = 17`) witness (`succProbability = 1`).
private example : ∃ (hq : Fact (Nat.Prime 17)) (ht : Fact (Nat.Prime 17))
    (hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2)),
    let _ := hq
    let _ := ht
    (shamirBsgsDiagBgvDecodeErrorGame (m := 2) (t := 17) (q := 17) (k := 1) (n := 2) (ℓ := 1)
      (n₁ := 2) (n₂ := 1) (by decide) (by decide) (by decide) (by decide) 1 2 hprim {0, 1}
      (PMF.pure 0) (fun _ => PMF.pure 0) (fun i => i.elim0) (PMF.pure 0) (PMF.pure 0)
      (fun _ => 0) (fun _ _ => 0) 0).succProbability = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) := by
    refine negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) ?_
    rw [show (2 : ZMod 17) ^ 2 ^ 2 = ((2 ^ 4 : ℕ) : ZMod 17) by norm_num]
    rw [show (-1 : ZMod 17) = ((16 : ℕ) : ZMod 17) from
      neg_eq_iff_add_eq_zero.mpr (by exact_mod_cast ZMod.natCast_self 17)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by decide)
  exact ⟨inferInstance, inferInstance, hprim,
    succProbability_shamirBsgsDiagBgvDecodeErrorGame_of_not_coprime (by decide) (by decide)
      (by decide) (by decide) 1 2 hprim (by decide) _ _ _ _ _ _ _ _ _⟩

end Cslib.Crypto.RLWE.ThresholdFHE
