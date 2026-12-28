/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.PackedBootstrap
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.BFV.BootstrapNoise
import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Packed SIMD BFV Bootstrapping

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean` with a packed
key-sampling law, a generic lifting-polynomial probabilistic decoding-error game
(`bfvPackedBootstrapWithDecodeErrorGame`), guarded eight-tail union bounds, independent
sub-Gaussian coefficient tail specializations, and exact `= 1` message-shift failure theorems for
Halevi–Shoup packed SIMD BFV bootstrapping, together with both Beigel–Tarui and Chen–Han
specializations (background: [ChenHan2018], [FanVercauteren2012], [GentryHaleviSmart2012],
[HaleviShoup2014], [HaleviShoup2018], [Hoeffding1963], [Vershynin2018]):

1. **Packed key sampling and decoding-error games** (`BfvPackedBootstrapKeys`,
   `bfvPackedBootstrapKeyLaw`, `bfvPackedBootstrapWithDecodeErrorGame`,
   `bfvPackedBootstrapDecodeErrorGame`, `bfvPackedBootstrapChenHanDecodeErrorGame`): samples one
   unscaled base-`2 ^ P.b` relinearization key `rlk`, `n₁ - 1` active baby-step rotation keys
   `babyKeys` (filling slot `0` with zero), `n₂ - 1` active giant-step rotation keys `giantKeys`
   (filling slot `0` with zero), one conjugation key `swapKey`, and a single packed bootstrapping
   ciphertext `bk` encrypting `castPoly (q := p ^ (e + r)) s_in` under `castPoly s_out`; runs
   `bfvPackedBootstrapWith`, `bfvPackedBootstrap`, or `bfvPackedBootstrapChenHan` on a sampled
   input ciphertext encrypting `msg` modulo `p ^ e` under `castPoly s_in`, and returns `true` iff
   `BFV.decrypt (p ^ e) (castPoly s_out)` disagrees with `msg`.
2. **Guarded eight-tail union bounds and sub-Gaussian specializations**
   (`succProbability_bfvPackedBootstrapWithDecodeErrorGame_le`,
   `succProbability_bfvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian`, and Beigel–Tarui and
   Chen–Han specializations): guards all nontrivial premises on `p ≠ 1 → e ≠ 0 →` (when `p = 1` or
   `e = 0`, `ZMod (p ^ e) = ZMod 1` is a subsingleton so failure probability is `0`), peels only
   active rotation keys (`j.val ≠ 0` for `babyKeys` and `i.val ≠ 0` for `giantKeys`, paying
   `(n₁ - 1) * P.ksLen * δ_baby` and `(n₂ - 1) * P.ksLen * δ_giant`), and charges a single `δ_bk`
   for the packed bootstrapping ciphertext `bk` (instead of `2 ^ m * δ_bk` in full-polynomial
   bootstrapping), plus `δ_s_in`, `δ_s_out`, `δ_in`, `P.ksLen * δ_rlk`, and `P.ksLen * δ_swap`.
3. **Exact `= 1` message-shift failure**
   (`succProbability_bfvPackedBootstrapWithDecodeErrorGame_shift_eq_one`, and Beigel–Tarui and
   Chen–Han specializations): shifting any bounded input error law by
   `(delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)` for any `msg' ≠ msg` causes
   `bfvPackedBootstrapWith` to recover `msg' ≠ msg` on every supported draw (via
   `BFV.phase_encrypt_add_shift`, for all `q_in`, including `p ^ e ∣ q_in`), forcing failure
   probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean` (deterministic
  packed SIMD BFV bootstrapping), `CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapNoise.lean`
  (full-polynomial Beigel–Tarui game with `2 ^ m` bootstrapping ciphertexts), and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapChenHanNoise.lean` (full-polynomial
  Chen–Han specialization).
* Inherits the power-of-two cyclotomic setting `Negacyclic R (2 ^ m)` (`1 ≤ m`) with odd `p` and
  `ζ₀ : ZMod p` satisfying `ζ₀ ^ (2 ^ m) = -1` (excluding `p = 2`, degree-`> 1` slots, and
  non-power-of-two cyclotomics), `n₂ * n₁ = 2 ^ m / 2`, and target modulus `Q` satisfying
  `p ^ (e + r) ∣ Q`. The generic `*With` theorems require only `Odd p` (when `p = 1` or `e = 0`,
  `ZMod (p ^ e) = ZMod 1` collapses failure probability to `0`); the Beigel–Tarui and Chen–Han
  specializations guard `p.Prime` on `p ≠ 1 → e ≠ 0 →`.
* Both self-bootstrapping (`secretOutLaw = PMF.pure`, giving `δ_s_out = 0` whenever
  `B_s ≤ P.secretBd`) and key-switching bootstrapping (arbitrary `secretOutLaw` with conditional
  tail `δ_s_out` on `P.secretBd`) are covered. Conditional on `(s_in, s_out)`, masks and integer
  errors of all keys, `bk`, and `ct_in` are sampled independently. The uniform-`B_s` margin
  (`2 ^ m * B_s`) relaxes `BFV.PackedBootstrap`'s `ℓ₁` secret-norm margin via `hmargin_of_linf`.
* Inactive rotation keys (`j.val = 0` in `babyKeys` and `i.val = 0` in `giantKeys`) are not
  required to satisfy `IsKSK`, `ℓ_∞` tail bounds, or sub-Gaussian hypotheses, and contribute `0` to
  the union bound; when `n₁ = 1` or `n₂ = 1`, zero corresponding rotation-key tails are charged.
* Total-division convention: sub-Gaussian theorems require no positivity side condition on
  `σ_s, σ_in, σ_rlk, σ_baby, σ_giant, σ_swap, σ_bk : ℝ≥0`. At `σ = 0`, division by zero yields
  `2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 2`, giving a valid trivial upper bound matching
  `HasSubgaussianMGF`.
* Computational circular-security reductions, variance/central-limit noise propagation, hoisting,
  and RNS/NTT execution are out of scope. No asymptotic runtime claim is proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.BfvPackedBootstrapKeys`: named key bundle holding `rlk`, `babyKeys`,
  `giantKeys`, `swapKey`, and the single packed bootstrapping ciphertext `bk`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapKeyLaw`: joint sampling law over
  `BfvPackedBootstrapKeys` sampling `rlk`, the active baby/giant rotation keys, `swapKey`, and
  `bk` (filling unused slot-`0` rotation keys with zero).
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithDecodeErrorGame`: generic probabilistic
  decoding-error game running `bfvPackedBootstrapWith liftPoly` and `BFV.decrypt`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapDecodeErrorGame`: `@[expose]` Beigel–Tarui
  specialization over `bfvPackedBootstrapWithDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapChenHanDecodeErrorGame`: `@[expose]` Chen–Han
  specialization over `bfvPackedBootstrapWithDecodeErrorGame`.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapWithDecodeErrorGame_le`: generic guarded
  eight-tail union bound charging only active rotation keys and a single `δ_bk`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian`:
  generic sub-Gaussian coefficient tail specialization allowing `σ_* = 0`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapWithDecodeErrorGame_shift_eq_one`:
  generic exact `= 1` message-shift failure under
  `(delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)` for any `msg' ≠ msg`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapDecodeErrorGame_shift_eq_one`:
  Beigel–Tarui specializations.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le_of_subgaussian`
  and `Cslib.Crypto.RLWE.BFV.succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_shift_eq_one`:
  Chen–Han specializations.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337,
  Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, LNCS 8616, pp. 554–571, Springer, 2014.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], Advances in Cryptology – CRYPTO 2018, Part I, LNCS 10991, pp. 93–120,
  Springer, 2018.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial Probability
open ProbabilityTheory
open scoped NNReal

/-! ### 1. Packed Key-Sampling Law and Decoding-Error Games -/

/-- Named key bundle for packed SIMD BFV bootstrapping: one unscaled relinearization key `rlk`,
`n₁` baby-step rotation keys `babyKeys`, `n₂` giant-step rotation keys `giantKeys`, one conjugation
key `swapKey`, and one packed bootstrapping ciphertext `bk`. -/
structure BfvPackedBootstrapKeys (m Q n₁ n₂ ksLen : ℕ) where
  /-- Relinearization key switching `s_out ^ 2` back to `s_out`. -/
  rlk : KeySwitchKey (2 ^ m) Q ksLen
  /-- Baby-step Galois rotation keys for shifts `5 ^ j` (slot `0` unused). -/
  babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen
  /-- Giant-step Galois rotation keys for shifts `5 ^ (i * n₁)` (slot `0` unused). -/
  giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen
  /-- Conjugation Galois key for shift `2 * 2 ^ m - 1`. -/
  swapKey : KeySwitchKey (2 ^ m) Q ksLen
  /-- Packed bootstrapping ciphertext encrypting `castPoly s_in` mod `p ^ (e + r)` under `s_out`. -/
  bk : Ciphertext (2 ^ m) Q

/-- Joint sampling law of packed SIMD BFV bootstrapping keys (`BfvPackedBootstrapKeys`) under
secrets `(s_in, s_out)` at target modulus `Q`, gadget parameters `P`, and extended plaintext
modulus `p ^ (e + r)`: samples unscaled `rlk`, the active baby-step (`j + 1` for `j : Fin (n₁ - 1)`)
and giant-step (`i + 1` for `i : Fin (n₂ - 1)`) rotation keys, and `swapKey` via `RLWE.kskLaw` and
`Probability.PMF.pi` (filling unused slot-`0` keys deterministically with `⟨fun _ => ⟨0, 0⟩⟩` and
ignoring `babyErrLaws 0` / `giantErrLaws 0`), and a single packed bootstrapping ciphertext `bk`
encrypting `castPoly (q := p ^ (e + r)) s_in` under `castPoly s_out` via `BFV.ciphertextLaw`. -/
@[expose] noncomputable def bfvPackedBootstrapKeyLaw {m : ℕ} (Q : ℕ) [NeZero Q]
    (p e r n₁ n₂ : ℕ) (P : LeveledParams Q) (s_in s_out : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (BfvPackedBootstrapKeys m Q n₁ n₂ P.ksLen) := do
  let sOut : Negacyclic (ZMod Q) (2 ^ m) := castPoly s_out
  let rlk ← kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := Q))) sOut (sOut ^ 2)
  let babyAct ← Probability.PMF.pi fun j : Fin (n₁ - 1) =>
    kskLaw P.ksLen P.b ((babyErrLaws ⟨j.val + 1, by omega⟩).map (castPoly (q := Q)))
      sOut (galoisAutomorph (5 ^ (j.val + 1)) (Odd.pow odd_five) sOut)
  let giantAct ← Probability.PMF.pi fun i : Fin (n₂ - 1) =>
    kskLaw P.ksLen P.b ((giantErrLaws ⟨i.val + 1, by omega⟩).map (castPoly (q := Q)))
      sOut (galoisAutomorph (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) sOut)
  let swapKey ← kskLaw P.ksLen P.b (swapErrLaw.map (castPoly (q := Q))) sOut
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) sOut)
  let bk ← ciphertextLaw (PMF.pure sOut) (bkErrLaw.map (castPoly (q := Q)))
    (castPoly (q := p ^ (e + r)) s_in)
  return ⟨rlk,
    fun j : Fin n₁ => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩,
    fun i : Fin n₂ => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩,
    swapKey, bk⟩

/-- Generic probabilistic decoding-error game for Halevi–Shoup packed SIMD BFV bootstrapping
parameterized by `liftPoly : ℕ → Polynomial ℤ`: samples `s_in ← secretInLaw`,
`s_out ← secretOutLaw s_in`, keys from `bfvPackedBootstrapKeyLaw`, and an input ciphertext
encrypting `msg` modulo `p ^ e` under `castPoly s_in` via `BFV.ciphertextLaw`; runs
`bfvPackedBootstrapWith liftPoly` and returns `true` iff `BFV.decrypt (p ^ e) (castPoly s_out)`
disagrees with `msg`. -/
@[expose] noncomputable def bfvPackedBootstrapWithDecodeErrorGame
    (liftPoly : ℕ → Polynomial ℤ) {m p : ℕ} (q_in Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) : Game := do
  let s_in ← secretInLaw
  let s_out ← secretOutLaw s_in
  let keys ←
    bfvPackedBootstrapKeyLaw Q p e r n₁ n₂ P s_in s_out rlkErrLaw babyErrLaws
      giantErrLaws swapErrLaw bkErrLaw
  let ct_in ← ciphertextLaw (PMF.pure (castPoly s_in)) (inErrLaw.map (castPoly (q := q_in))) msg
  let ct_out := bfvPackedBootstrapWith liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ P
    keys.rlk keys.babyKeys keys.giantKeys keys.swapKey keys.bk ct_in
  return decide (decrypt (p ^ e) (castPoly s_out) ct_out ≠ msg)

/-- Probabilistic decoding-error game for Beigel–Tarui packed SIMD BFV bootstrapping
(`bfvPackedBootstrap`), specializing `bfvPackedBootstrapWithDecodeErrorGame` to
`digitLiftPoly p`. -/
@[expose] noncomputable def bfvPackedBootstrapDecodeErrorGame
    {m p : ℕ} (q_in Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) : Game :=
  bfvPackedBootstrapWithDecodeErrorGame (digitLiftPoly p) q_in Q hm hp ζ₀ hζ₀
    e r n₁ n₂ P secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg

/-- Probabilistic decoding-error game for Chen–Han packed SIMD BFV bootstrapping
(`bfvPackedBootstrapChenHan`), specializing `bfvPackedBootstrapWithDecodeErrorGame` to
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bfvPackedBootstrapChenHanDecodeErrorGame
    {m p : ℕ} (q_in Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) : Game :=
  bfvPackedBootstrapWithDecodeErrorGame (chenHanLiftPoly p) q_in Q hm hp ζ₀ hζ₀
    e r n₁ n₂ P secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg

/-! ### 2. Private Game-Bind and Subsingleton Helpers -/

private theorem toOuterMeasure_bfvPackedBootstrapGame_bind_le
    {m q_in Q p e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_baby)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_giant)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_swap)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk)
    (pred : Negacyclic ℤ (2 ^ m) → Negacyclic ℤ (2 ^ m) → KeySwitchKey (2 ^ m) Q P.ksLen →
      (Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen) → (Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen) →
      KeySwitchKey (2 ^ m) Q P.ksLen → Ciphertext (2 ^ m) Q → Negacyclic (ZMod q_in) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Bool)
    (hgood : ∀ s_in s_out rlk babyKeys giantKeys swapKey bk a e_in,
      (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (∀ k, |s_out.coeffs k| ≤ (P.secretBd : ℤ)) →
      (∃ e_rlk : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk ∧
          ∀ l k, |(e_rlk l).coeffs k| ≤ (P.kskBd : ℤ)) →
      (∀ j : Fin n₁, j.val ≠ 0 → ∃ e_b : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s_out)
          (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out)) (babyKeys j) e_b ∧
          ∀ l k, |(e_b l).coeffs k| ≤ (P.kskBd : ℤ)) →
      (∀ i : Fin n₂, i.val ≠ 0 → ∃ e_g : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s_out)
          (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
          (giantKeys i) e_g ∧ ∀ l k, |(e_g l).coeffs k| ≤ (P.kskBd : ℤ)) →
      (∃ e_sw : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly s_out)
          (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
          swapKey e_sw ∧ ∀ l k, |(e_sw l).coeffs k| ≤ (P.kskBd : ℤ)) →
      (∃ e_bk : Negacyclic ℤ (2 ^ m),
        PhaseRel (p ^ (e + r)) (castPoly s_out) bk
          (plainLift (castPoly (q := p ^ (e + r)) s_in)) e_bk ∧
          ∀ k, |e_bk.coeffs k| ≤ (B_bk : ℤ)) →
      (∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)) →
      pred s_in s_out rlk babyKeys giantKeys swapKey bk a e_in ∉ ev) :
    (secretInLaw.bind fun s_in =>
      (secretOutLaw s_in).bind fun s_out =>
        (bfvPackedBootstrapKeyLaw Q p e r n₁ n₂ P s_in s_out rlkErrLaw babyErrLaws
          giantErrLaws swapErrLaw bkErrLaw).bind fun keys =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q_in) (2 ^ m))).bind fun a =>
            inErrLaw.bind fun e_in =>
              PMF.pure (pred s_in s_out keys.rlk keys.babyKeys keys.giantKeys keys.swapKey
                keys.bk a e_in)).toOuterMeasure ev ≤
      ((δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk +
        (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_baby +
        (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_giant +
        (P.ksLen : ℝ≥0) * δ_swap + δ_bk : ℝ≥0) : ENNReal) := by
  have hsum (n : ℕ) (δ : ℝ≥0) :
      (∑ _ : Fin (n - 1), (P.ksLen : ℝ≥0) * δ) = (((n - 1) * P.ksLen : ℕ) : ℝ≥0) * δ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [show δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk +
      (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_baby +
      (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_giant + (P.ksLen : ℝ≥0) * δ_swap + δ_bk =
    δ_s_in + (δ_s_out + ((P.ksLen : ℝ≥0) * δ_rlk + ((((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_baby +
      ((((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_giant +
        ((P.ksLen : ℝ≥0) * δ_swap + (δ_bk + δ_in)))))) by ring]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le secretInLaw _ _ ev hs_in fun s_in hsi => ?_
  refine ThresholdFHE.toOuterMeasure_bind_tail_le (secretOutLaw s_in) _ _ ev (hs_out s_in hsi)
    fun s_out hso => ?_
  simp only [bfvPackedBootstrapKeyLaw, ciphertextLaw_eq_encrypt, pmf_norm]
  refine toOuterMeasure_kskLaw_bind_le rlkErrLaw (castPoly s_out) (castPoly s_out ^ 2) hrlk ev _
    fun rlk hrlk_ok => ?_
  refine (toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBd
    (fun j : Fin (n₁ - 1) => babyErrLaws ⟨j.val + 1, by omega⟩) (fun _ => castPoly s_out)
    (fun j => galoisAutomorph (5 ^ (j.val + 1)) (Odd.pow odd_five) (castPoly s_out))
    (fun _ => δ_baby) (fun j => hbaby ⟨j.val + 1, by omega⟩ (Nat.succ_ne_zero _)) ev _
    fun babyAct hbaby_ok => ?_).trans_eq
    (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by rw [hsum]))
  refine (toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBd
    (fun i : Fin (n₂ - 1) => giantErrLaws ⟨i.val + 1, by omega⟩) (fun _ => castPoly s_out)
    (fun i => galoisAutomorph (5 ^ ((i.val + 1) * n₁)) (Odd.pow odd_five) (castPoly s_out))
    (fun _ => δ_giant) (fun i => hgiant ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero _)) ev _
    fun giantAct hgiant_ok => ?_).trans_eq
    (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by rw [hsum]))
  refine toOuterMeasure_kskLaw_bind_le swapErrLaw (castPoly s_out)
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
    hswap ev _ fun swapKey hswap_ok => ?_
  refine toOuterMeasure_encBind_le bkErrLaw ev hbk _ fun a_bk e_bk he_bk => ?_
  simpa only [← PMF.bind_pure_comp, Function.comp_def] using
    toOuterMeasure_encMap_le inErrLaw ev hin
      (fun a e_in => pred s_in s_out rlk
        (fun j => if h : j.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else babyAct ⟨j.val - 1, by omega⟩)
        (fun i => if h : i.val = 0 then ⟨fun _ => ⟨0, 0⟩⟩ else giantAct ⟨i.val - 1, by omega⟩)
        swapKey (encrypt (p ^ (e + r)) (castPoly s_out) a_bk e_bk
          (castPoly (q := p ^ (e + r)) s_in)) a e_in)
      fun a e_in he_in => hgood s_in s_out rlk _ _ swapKey _ a e_in hsi hso hrlk_ok
        (fun j hj => by simpa only [hj, ↓reduceDIte,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] using hbaby_ok ⟨j.val - 1, by omega⟩)
        (fun i hi => by simpa only [hi, ↓reduceDIte,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using hgiant_ok ⟨i.val - 1, by omega⟩)
        hswap_ok ⟨e_bk, phase_encrypt (p ^ (e + r)) (castPoly s_out) a_bk e_bk _, he_bk⟩ he_in

private theorem succProbability_bfvPackedBootstrapWith_eq_zero_of_subsingleton
    (liftPoly : ℕ → Polynomial ℤ) {m p : ℕ} (q_in Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q) [Subsingleton (ZMod (p ^ e))]
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) :
    (bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤ 0 := by
  have hpure : bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg = PMF.pure false := by
    unfold bfvPackedBootstrapWithDecodeErrorGame
    simp [show ∀ x : Negacyclic (ZMod (p ^ e)) (2 ^ m), x = msg from
      fun x => Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)]
  simp [Game.succProbability, hpure]

/-! ### 3. Guarded Eight-Tail Union Bounds, Sub-Gaussian Bounds, and Message-Shift Failure -/

/-- Generic guarded eight-tail union bound for `bfvPackedBootstrapWithDecodeErrorGame`: all
nontrivial premises are guarded on `p ≠ 1 → e ≠ 0 →` (`p = 1` or `e = 0` collapses in `ZMod 1` to
failure probability `0`), only active rotation keys (`j.val ≠ 0` and `i.val ≠ 0`) are charged, and
the single packed bootstrapping ciphertext `bk` contributes `δ_bk`. -/
theorem succProbability_bfvPackedBootstrapWithDecodeErrorGame_le
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hlift : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → ∀ x : ℤ,
      (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hdvd : p ≠ 1 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * p ^ e * bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ B_bk P < Q)
    (δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs_in : p ≠ 1 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : p ≠ 1 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : p ≠ 1 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : p ≠ 1 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_baby)
    (hgiant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_giant)
    (hswap : p ≠ 1 → e ≠ 0 →
      swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_swap)
    (hbk : p ≠ 1 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk +
          (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_baby +
          (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_giant +
          (P.ksLen : ℝ≥0) * δ_swap + δ_bk
      else 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    have : Subsingleton (ZMod (1 ^ e)) := by
      rw [one_pow]
      infer_instance
    simpa only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, ENNReal.coe_zero] using
      succProbability_bfvPackedBootstrapWith_eq_zero_of_subsingleton liftPoly q_in Q hm hp ζ₀ hζ₀
        e r n₁ n₂ P secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
        swapErrLaw bkErrLaw msg
  by_cases he : e = 0
  · subst he
    have : Subsingleton (ZMod (p ^ 0)) := by
      rw [pow_zero]
      infer_instance
    simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, ENNReal.coe_zero] using
      succProbability_bfvPackedBootstrapWith_eq_zero_of_subsingleton liftPoly q_in Q hm hp ζ₀ hζ₀
        0 r n₁ n₂ P secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
        swapErrLaw bkErrLaw msg
  rw [ite_eq_left ⟨hp1, he⟩]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [bfvPackedBootstrapWithDecodeErrorGame, ciphertextLaw_eq_encrypt, pmf_norm]
  refine toOuterMeasure_bfvPackedBootstrapGame_bind_le (p := p) (e := e) (r := r) P
    secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw {true}
    δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk
    (hs_in hp1 he) (hs_out hp1 he) (hin hp1 he) (hrlk hp1 he) (hbaby hp1 he) (hgiant hp1 he)
    (hswap hp1 he) (hbk hp1 he)
    (fun s_in s_out rlk babyKeys giantKeys swapKey bk a e_in =>
      decide (decrypt (p ^ e) (castPoly s_out)
        (bfvPackedBootstrapWith liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ P rlk babyKeys giantKeys swapKey
          bk (encrypt (p ^ e) (castPoly s_in) a e_in msg)) ≠ msg))
    fun s_in s_out rlk babyKeys giantKeys swapKey bk a e_in hsi hso ⟨e_rlk, hrlk_ok, he_rlk⟩
        hbaby_ok hgiant_ok ⟨e_sw, hsw_ok, he_sw⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => ?_
  obtain ⟨e_baby, hbaby_ph, he_baby⟩ := choose_active_ksk_err hbaby_ok
  obtain ⟨e_giant, hgiant_ph, he_giant⟩ :=
    choose_active_ksk_err (P := fun i : Fin n₂ => i.val ≠ 0) hgiant_ok
  have hdec := bfvPackedBootstrapWith_decrypt_eq hm hp ζ₀ hζ₀ (NeZero.pos q_in) (hn hp1 he)
    (hlift hp1 he) (hdeg hp1 he) (hdvd hp1 he) P s_in s_out (fun _ => hso) rlk e_rlk
    (fun _ => hrlk_ok) (fun _ => he_rlk) babyKeys e_baby hbaby_ph he_baby giantKeys e_giant
    (fun i hi => hgiant_ph i (fun h0 => hi (by simp [h0]))) he_giant swapKey e_sw hsw_ok he_sw
    bk e_bk hbk_ok he_bk (encrypt (p ^ e) (castPoly s_in) a e_in msg) msg e_in
    (phase_encrypt (p ^ e) (castPoly s_in) a e_in msg) he_in
    (hmargin_of_linf hsi (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmargin hp1 he))
    (hQ hp1 he)
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Guarded eight-tail union bound for Beigel–Tarui packed SIMD BFV bootstrapping
(`bfvPackedBootstrapDecodeErrorGame`). -/
theorem succProbability_bfvPackedBootstrapDecodeErrorGame_le
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : p ≠ 1 → e ≠ 0 → p.Prime) (hpo : Odd p) (ζ₀ : ZMod p)
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (P : LeveledParams Q)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ≠ 1 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 → 2 * p ^ e * bfvPackedBootstrapNoise m Q p e r n₁ n₂ B_bk P < Q)
    (δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs_in : p ≠ 1 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : p ≠ 1 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : p ≠ 1 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : p ≠ 1 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_baby)
    (hgiant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_giant)
    (hswap : p ≠ 1 → e ≠ 0 →
      swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_swap)
    (hbk : p ≠ 1 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bfvPackedBootstrapDecodeErrorGame q_in Q hm hpo ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk +
          (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_baby +
          (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_giant +
          (P.ksLen : ℝ≥0) * δ_swap + δ_bk
      else 0 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_le hm hpo ζ₀ hζ₀ P hn
    (fun hp1 he ℓ _ x => eval_digitLiftPoly_modEq (hp hp1 he) ℓ x)
    (fun _ _ ℓ _ => (natDegree_digitLiftPoly_le p ℓ).trans (le_max_right _ _))
    hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    msg hmargin hQ δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk
    hs_in hs_out hin hrlk hbaby hgiant hswap hbk

/-- Guarded eight-tail union bound for Chen–Han packed SIMD BFV bootstrapping
(`bfvPackedBootstrapChenHanDecodeErrorGame`). -/
theorem succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : p ≠ 1 → e ≠ 0 → p.Prime) (hpo : Odd p) (ζ₀ : ZMod p)
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (P : LeveledParams Q)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ≠ 1 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * p ^ e * bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ B_bk P < Q)
    (δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs_in : p ≠ 1 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : p ≠ 1 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : p ≠ 1 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : p ≠ 1 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_baby)
    (hgiant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_giant)
    (hswap : p ≠ 1 → e ≠ 0 →
      swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ δ_swap)
    (hbk : p ≠ 1 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bfvPackedBootstrapChenHanDecodeErrorGame q_in Q hm hpo ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk +
          (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_baby +
          (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * δ_giant +
          (P.ksLen : ℝ≥0) * δ_swap + δ_bk
      else 0 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_le hm hpo ζ₀ hζ₀ P hn
    (fun hp1 he _ _ x => eval_chenHanLiftPoly_modEq (hp hp1 he) x)
    (fun _ _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    msg hmargin hQ δ_s_in δ_s_out δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk
    hs_in hs_out hin hrlk hbaby hgiant hswap hbk

/-- Generic independent sub-Gaussian tail specialization for
`bfvPackedBootstrapWithDecodeErrorGame`: allows `σ_* = 0` with no positivity condition (under Lean's
total-division convention, `2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 2`) and guards inactive
rotation keys (`j.val = 0`, `i.val = 0`) as well as the `ZMod 1` collapse (`p = 1` or `e = 0`). -/
theorem succProbability_bfvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q]
    {Ω_s Ω_in Ω_rlk Ω_baby Ω_giant Ω_swap Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_baby]
    [Finite Ω_giant] [Finite Ω_swap] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hlift : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → ∀ x : ℤ,
      (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hdvd : p ≠ 1 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m))) (δ_s_out : ℝ≥0)
    (hs_out : p ≠ 1 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_baby : Fin n₁ → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (μ_giant : Fin n₂ → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (μ_bk : Fin (2 ^ m) → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_baby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j k).toMeasure)
    (hsub_giant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i k).toMeasure)
    (hsub_swap : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap k).toMeasure)
    (hsub_bk : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * p ^ e * bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ B_bk P < Q) :
    (bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
        Negacyclic.ofCoeffs fun k => val_baby (ω k))
      (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
        Negacyclic.ofCoeffs fun k => val_giant (ω k))
      ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun k => val_swap (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        δ_s_out +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_baby : ℝ) ^ 2)))) +
        (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_giant : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_le hm hp ζ₀ hζ₀ P hn hlift hdeg hdvd
    _ secretOutLaw _ _ _ _ _ _ msg hmargin hQ _ δ_s_out _ _ _ _ _ _
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hp1 he))
    hs_out
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hp1 he))
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk P.kskBd (hsub_rlk hp1 he))
    (fun hp1 he j hj =>
      toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby P.kskBd (hsub_baby hp1 he j hj))
    (fun hp1 he i hi =>
      toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant P.kskBd
        (hsub_giant hp1 he i hi))
    (fun hp1 he =>
      toOuterMeasure_polyOfCoeffLaw_le μ_swap val_swap σ_swap P.kskBd (hsub_swap hp1 he))
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_bk val_bk σ_bk B_bk (hsub_bk hp1 he))

/-- Independent sub-Gaussian tail specialization for `bfvPackedBootstrapDecodeErrorGame`. -/
theorem succProbability_bfvPackedBootstrapDecodeErrorGame_le_of_subgaussian
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q]
    {Ω_s Ω_in Ω_rlk Ω_baby Ω_giant Ω_swap Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_baby]
    [Finite Ω_giant] [Finite Ω_swap] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hm : 1 ≤ m) (hp : p ≠ 1 → e ≠ 0 → p.Prime) (hpo : Odd p) (ζ₀ : ZMod p)
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (P : LeveledParams Q)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ≠ 1 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m))) (δ_s_out : ℝ≥0)
    (hs_out : p ≠ 1 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_baby : Fin n₁ → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (μ_giant : Fin n₂ → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (μ_bk : Fin (2 ^ m) → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_baby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j k).toMeasure)
    (hsub_giant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i k).toMeasure)
    (hsub_swap : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap k).toMeasure)
    (hsub_bk : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 → 2 * p ^ e * bfvPackedBootstrapNoise m Q p e r n₁ n₂ B_bk P < Q) :
    (bfvPackedBootstrapDecodeErrorGame q_in Q hm hpo ζ₀ hζ₀ e r n₁ n₂ P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
        Negacyclic.ofCoeffs fun k => val_baby (ω k))
      (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
        Negacyclic.ofCoeffs fun k => val_giant (ω k))
      ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun k => val_swap (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        δ_s_out +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_baby : ℝ) ^ 2)))) +
        (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_giant : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian hm hpo ζ₀ hζ₀ P hn
    (fun hp1 he ℓ _ x => eval_digitLiftPoly_modEq (hp hp1 he) ℓ x)
    (fun _ _ ℓ _ => (natDegree_digitLiftPoly_le p ℓ).trans (le_max_right _ _))
    hdvd μ_s val_s σ_s secretOutLaw δ_s_out hs_out μ_in val_in σ_in μ_rlk val_rlk σ_rlk
    μ_baby val_baby σ_baby μ_giant val_giant σ_giant μ_swap val_swap σ_swap μ_bk val_bk σ_bk
    hsub_s hsub_in hsub_rlk hsub_baby hsub_giant hsub_swap hsub_bk msg hmargin hQ

/-- Independent sub-Gaussian tail specialization for
`bfvPackedBootstrapChenHanDecodeErrorGame`. -/
theorem succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q]
    {Ω_s Ω_in Ω_rlk Ω_baby Ω_giant Ω_swap Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_baby]
    [Finite Ω_giant] [Finite Ω_swap] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hm : 1 ≤ m) (hp : p ≠ 1 → e ≠ 0 → p.Prime) (hpo : Odd p) (ζ₀ : ZMod p)
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (P : LeveledParams Q)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ≠ 1 → e ≠ 0 → p ^ (e + r) ∣ Q)
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m))) (δ_s_out : ℝ≥0)
    (hs_out : p ≠ 1 → e ≠ 0 → ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin (2 ^ m) → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_baby : Fin n₁ → Fin (2 ^ m) → PMF Ω_baby) (val_baby : Ω_baby → ℤ) (σ_baby : ℝ≥0)
    (μ_giant : Fin n₂ → Fin (2 ^ m) → PMF Ω_giant) (val_giant : Ω_giant → ℤ) (σ_giant : ℝ≥0)
    (μ_swap : Fin (2 ^ m) → PMF Ω_swap) (val_swap : Ω_swap → ℤ) (σ_swap : ℝ≥0)
    (μ_bk : Fin (2 ^ m) → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_baby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby j k).toMeasure)
    (hsub_giant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant i k).toMeasure)
    (hsub_swap : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap k).toMeasure)
    (hsub_bk : p ≠ 1 → e ≠ 0 → ∀ k,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * p ^ e * bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ B_bk P < Q) :
    (bfvPackedBootstrapChenHanDecodeErrorGame q_in Q hm hpo ζ₀ hζ₀ e r n₁ n₂ P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      (fun j => (Probability.PMF.pi (μ_baby j)).map fun ω =>
        Negacyclic.ofCoeffs fun k => val_baby (ω k))
      (fun i => (Probability.PMF.pi (μ_giant i)).map fun ω =>
        Negacyclic.ofCoeffs fun k => val_giant (ω k))
      ((Probability.PMF.pi μ_swap).map fun ω => Negacyclic.ofCoeffs fun k => val_swap (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        δ_s_out +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (((n₁ - 1) * P.ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_baby : ℝ) ^ 2)))) +
        (((n₂ - 1) * P.ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_giant : ℝ) ^ 2)))) +
        (P.ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian hm hpo ζ₀ hζ₀ P hn
    (fun hp1 he _ _ x => eval_chenHanLiftPoly_modEq (hp hp1 he) x)
    (fun _ _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd μ_s val_s σ_s secretOutLaw δ_s_out hs_out μ_in val_in σ_in μ_rlk val_rlk σ_rlk
    μ_baby val_baby σ_baby μ_giant val_giant σ_giant μ_swap val_swap σ_swap μ_bk val_bk σ_bk
    hsub_s hsub_in hsub_rlk hsub_baby hsub_giant hsub_swap hsub_bk msg hmargin hQ

/-- Generic exact `= 1` message-shift failure for `bfvPackedBootstrapWithDecodeErrorGame`: for any
`msg' ≠ msg` (with no divisibility constraint between `p ^ e` and `q_in`), shifting any bounded
input error law by `(delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)` causes
`bfvPackedBootstrapWith` to recover `msg' ≠ msg` on every supported draw, forcing failure
probability `1`. -/
theorem succProbability_bfvPackedBootstrapWithDecodeErrorGame_shift_eq_one
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q) (hn : n₂ * n₁ = 2 ^ m / 2)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg msg' : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (hne : msg' ≠ msg)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * ((B_in + q_in % p ^ e : ℕ) : ℚ) +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ B_bk P < Q)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hQ).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)
    (bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw (inErrLaw.map (· + shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).succProbability = 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.pos.ne'⟩
  suffices h : ∀ [NeZero Q],
      (bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
        secretInLaw secretOutLaw
        (inErrLaw.map (· + (delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)))
        rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw msg).succProbability = 1 from
    @h ⟨(Nat.zero_lt_of_lt hQ).ne'⟩
  intro _
  let shift : Negacyclic ℤ (2 ^ m) := (delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)
  have hle : (bfvPackedBootstrapWithDecodeErrorGame liftPoly q_in Q hm hp ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw (inErrLaw.map (· + shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).toOuterMeasure {false} ≤ 0 := by
    simp only [bfvPackedBootstrapWithDecodeErrorGame, ciphertextLaw_eq_encrypt]
    simp only [pmf_norm]
    refine (toOuterMeasure_bfvPackedBootstrapGame_bind_le (p := p) (e := e) (r := r) P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      {false} 0 0 0 0 0 0 0 0 hs_in hs_out hin hrlk hbaby hgiant hswap hbk
      (fun s_in s_out rlk babyKeys giantKeys swapKey bk a e_in =>
        decide (decrypt (p ^ e) (castPoly s_out)
          (bfvPackedBootstrapWith liftPoly hm hp ζ₀ hζ₀ e r n₁ n₂ P rlk babyKeys giantKeys swapKey
            bk (encrypt (p ^ e) (castPoly s_in) a (e_in + shift) msg)) ≠ msg))
      fun s_in s_out rlk babyKeys giantKeys swapKey bk a e_in hsi hso ⟨e_rlk, hrlk_ok, he_rlk⟩
          hbaby_ok hgiant_ok ⟨e_sw, hsw_ok, he_sw⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => ?_).trans
      (by simp)
    obtain ⟨e_baby, hbaby_ph, he_baby⟩ := choose_active_ksk_err hbaby_ok
    obtain ⟨e_giant, hgiant_ph, he_giant⟩ :=
      choose_active_ksk_err (P := fun i : Fin n₂ => i.val ≠ 0) hgiant_ok
    obtain ⟨hph, hbd⟩ := phase_encrypt_add_shift (castPoly s_in) a e_in he_in msg (msg' - msg)
    rw [add_sub_cancel] at hph
    have hdec := bfvPackedBootstrapWith_decrypt_eq hm hp ζ₀ hζ₀ (NeZero.pos q_in) hn hlift hdeg
      hdvd P s_in s_out (fun _ => hso) rlk e_rlk (fun _ => hrlk_ok) (fun _ => he_rlk)
      babyKeys e_baby hbaby_ph he_baby giantKeys e_giant
      (fun i hi => hgiant_ph i (fun h0 => hi (by simp [h0]))) he_giant swapKey e_sw hsw_ok he_sw
      bk e_bk hbk_ok he_bk _ msg' _ hph hbd
      (hmargin_of_linf hsi (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmargin)) hQ
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
    dsimp only [shift]
    rw [hdec]
    exact hne
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hle

/-- Exact `= 1` message-shift failure for `bfvPackedBootstrapDecodeErrorGame`. -/
theorem succProbability_bfvPackedBootstrapDecodeErrorGame_shift_eq_one
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in]
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q) (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg msg' : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (hne : msg' ≠ msg)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * ((B_in + q_in % p ^ e : ℕ) : ℚ) +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvPackedBootstrapNoise m Q p e r n₁ n₂ B_bk P < Q)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hQ).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)
    (bfvPackedBootstrapDecodeErrorGame q_in Q hm hpo ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw (inErrLaw.map (· + shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).succProbability = 1 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_shift_eq_one hm hpo ζ₀ hζ₀ P hn
    (fun ℓ _ x => eval_digitLiftPoly_modEq hp ℓ x)
    (fun ℓ _ => (natDegree_digitLiftPoly_le p ℓ).trans (le_max_right _ _))
    hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    msg msg' hne hmargin hQ hs_in hs_out hin hrlk hbaby hgiant hswap hbk

/-- Exact `= 1` message-shift failure for `bfvPackedBootstrapChenHanDecodeErrorGame`. -/
theorem succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_shift_eq_one
    {m p q_in Q e r n₁ n₂ B_s B_in B_bk : ℕ} [NeZero q_in]
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (P : LeveledParams Q) (hn : n₂ * n₁ = 2 ^ m / 2) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg msg' : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (hne : msg' ≠ msg)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * ((B_in + q_in % p ^ e : ℕ) : ℚ) +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (2 ^ m : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ B_bk P < Q)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (P.kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let _ : NeZero Q := ⟨(Nat.zero_lt_of_lt hQ).ne'⟩
    let shift : Negacyclic ℤ (2 ^ m) := (delta q_in (p ^ e) : ℤ) • plainLift (msg' - msg)
    (bfvPackedBootstrapChenHanDecodeErrorGame q_in Q hm hpo ζ₀ hζ₀ e r n₁ n₂ P
      secretInLaw secretOutLaw (inErrLaw.map (· + shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).succProbability = 1 :=
  succProbability_bfvPackedBootstrapWithDecodeErrorGame_shift_eq_one hm hpo ζ₀ hζ₀ P hn
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    msg msg' hne hmargin hQ hs_in hs_out hin hrlk hbaby hgiant hswap hbk

/-! ### 4. Concrete Non-Degenerate `< 1`, `= 1`, and Boundary Witnesses -/

private noncomputable def witCoinPolyLaw (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun k => if ω k then 1 else -1

private theorem witCoinPolyLaw_tail_zero {d B : ℕ} (hB : 1 ≤ B) :
    (witCoinPolyLaw d).toOuterMeasure {p | ¬ ∀ k : Fin d, |p.coeffs k| ≤ (B : ℤ)} ≤ 0 := by
  refine ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hp => ?_
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  intro k
  simp only
  split_ifs <;> simp only [abs_one, abs_neg] <;> exact_mod_cast hB

private theorem witBfv_horner_le_pow {Q T s₀ s B_in : ℕ} (hQ_hle : Q ≤ 2 ^ (146 * 16))
    (hT_pos : 0 < T) (hT_dvd : T ∣ Q) (hTQ : (T : ℚ) * 2 ^ 2320 ≤ Q)
    (hstep : 2 * (4 * (T * 11 + (T - 1))) + 2 ≤ 2 ^ s) (hB_in : B_in ≤ 2 ^ s₀)
    (hq_step : 4 * B_in ≤ 2 ^ 2320) (hconst : 146 * 4 * (2 ^ 16 - 1) * 5 + 211 ≤ 2 ^ s₀) :
    ∀ n : ℕ, hornerNoise 4 T Q ⟨16, 146, 5, 5, hQ_hle⟩ B_in n ≤ 2 ^ (s₀ + s * n)
  | 0 => Nat.zero_le _
  | k + 1 => by
    set c := hornerNoise 4 T Q ⟨16, 146, 5, 5, hQ_hle⟩ B_in k
    have hQ_pos : (0 : ℚ) < Q := lt_of_lt_of_le (by positivity) hTQ
    have hC : (c : ℚ) ≤ 2 ^ (s₀ + s * k) := by
      exact_mod_cast witBfv_horner_le_pow hQ_hle hT_pos hT_dvd hTQ hstep hB_in hq_step hconst k
    have hs0_le : (2 ^ s₀ : ℚ) ≤ 2 ^ (s₀ + s * k) := by
      exact_mod_cast Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right s₀ _)
    have hBi : (B_in : ℚ) ≤ 2 ^ (s₀ + s * k) :=
      ((Nat.cast_le.mpr hB_in).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])).trans hs0_le
    have hqt : (T : ℚ) / Q * (4 * B_in * c) ≤ c := by
      have h1 : (T : ℚ) * (4 * B_in) ≤ Q :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_step) (by positivity)).trans hTQ
      calc (T : ℚ) / Q * (4 * B_in * c) = ((T : ℚ) * (4 * B_in)) / Q * c := by ring
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right ((div_le_one hQ_pos).mpr h1) (Nat.cast_nonneg _)
        _ = c := one_mul _
    rw [hornerNoise]
    simp only [noiseInterpretation, mulNoise, Nat.mod_eq_zero_of_dvd hT_dvd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, add_zero]
    have hten : tensorNoiseBound 4 T Q 5 B_in c ≤
        ((4 * (T * 11 + (T - 1)) : ℕ) : ℚ) * (B_in + c) + c + 211 := by
      simp only [tensorNoiseBound, scaledProdNoiseBound, Nat.mod_eq_zero_of_dvd hT_dvd,
        Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hK : ((4 * 5 + 3) / 2 : ℕ) = 11 := by decide
      have hR : (1 / 2 : ℚ) * ((1 + 4 * 5 + 4 ^ 2 * 5 ^ 2 : ℕ) : ℚ) ≤ 211 := by norm_num
      have hlin : (4 : ℚ) * ((T : ℚ) * 11 + ((T - 1 : ℕ) : ℚ)) * ((B_in : ℚ) + c) =
          ((4 * (T * 11 + (T - 1)) : ℕ) : ℚ) * ((B_in : ℚ) + c) := by
        push_cast
        ring
      linarith [hK, hlin, hqt, hR]
    set kskC : ℕ := 146 * 4 * (2 ^ 16 - 1) * 5
    have hpos : 0 ≤ tensorNoiseBound 4 T Q 5 B_in c := by
      simp only [tensorNoiseBound, scaledProdNoiseBound]
      positivity
    refine (Nat.floor_add_natCast hpos kskC).symm.le.trans (Nat.floor_le_of_le ?_)
    have hc_le : (kskC : ℚ) + 211 ≤ 2 ^ (s₀ + s * k) :=
      (by exact_mod_cast hconst : (kskC : ℚ) + 211 ≤ 2 ^ s₀).trans hs0_le
    have hbc := mul_le_mul_of_nonneg_left (add_le_add hBi hC)
      (by positivity : (0 : ℚ) ≤ ((4 * (T * 11 + (T - 1)) : ℕ) : ℚ))
    have hcoef : ((2 * (4 * (T * 11 + (T - 1))) + 2 : ℕ) : ℚ) =
        2 * ((4 * (T * 11 + (T - 1)) : ℕ) : ℚ) + 2 := by
      push_cast
      ring
    have hpow_le : ((2 * (4 * (T * 11 + (T - 1))) + 2 : ℕ) : ℚ) * 2 ^ (s₀ + s * k) ≤
        ((2 ^ (s₀ + s * (k + 1)) : ℕ) : ℚ) :=
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hstep : ((2 * (4 * (T * 11 + (T - 1))) + 2 : ℕ) : ℚ) ≤ (2 ^ s : ℚ))
        (by positivity)).trans_eq (by
        rw [← pow_add, show s + (s₀ + s * k) = s₀ + s * (k + 1) by ring, Nat.cast_pow,
          Nat.cast_ofNat])
    rw [hcoef] at hpow_le
    linarith [hten, hc_le, hbc, hpow_le]

private theorem witBfv_horner_ge_pow {Q : ℕ} (hQ_hle : Q ≤ 2 ^ (146 * 16)) (B_in : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      2 ^ (17 * n) ≤ hornerNoise 4 (17 ^ 3) Q ⟨16, 146, 5, 5, hQ_hle⟩ B_in n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by
    let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
    have hsucc : hornerNoise 4 (17 ^ 3) Q P B_in 1 =
        ⌊tensorNoiseBound 4 (17 ^ 3) Q 5 B_in (hornerNoise 4 (17 ^ 3) Q P B_in 0)⌋₊ +
          146 * 4 * (2 ^ 16 - 1) * 5 + Q % 17 ^ 3 := by
      simp only [hornerNoise, noiseInterpretation, mulNoise, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
    exact (by decide : 2 ^ (17 * 1) ≤ 146 * 4 * (2 ^ 16 - 1) * 5).trans (by
      rw [hsucc]
      omega)
  | k + 2, _ => by
    let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
    have hsucc : hornerNoise 4 (17 ^ 3) Q P B_in (k + 2) =
        ⌊tensorNoiseBound 4 (17 ^ 3) Q 5 B_in (hornerNoise 4 (17 ^ 3) Q P B_in (k + 1))⌋₊ +
          146 * 4 * (2 ^ 16 - 1) * 5 + Q % 17 ^ 3 := by
      simp only [hornerNoise, noiseInterpretation, mulNoise, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
    have ih := witBfv_horner_ge_pow hQ_hle B_in (k + 1) (Nat.succ_pos _)
    set c := hornerNoise 4 (17 ^ 3) Q P B_in (k + 1)
    have hfac : ((2 ^ 17 : ℕ) : ℚ) ≤
        (4 : ℚ) * ((17 ^ 3 : ℕ) * 11 + ((17 ^ 3 - 1 : ℕ) : ℚ)) := by norm_num
    have hmul_le : 2 ^ 17 * c ≤ ⌊tensorNoiseBound 4 (17 ^ 3) Q 5 B_in c⌋₊ :=
      Nat.le_floor (by
        simp only [tensorNoiseBound, scaledProdNoiseBound, Nat.cast_mul]
        rw [show ((4 * 5 + 3) / 2 : ℕ) = 11 by decide]
        have h1 : ((2 ^ 17 : ℕ) : ℚ) * c ≤
            (4 : ℚ) * ((17 ^ 3 : ℕ) * 11 + ((17 ^ 3 - 1 : ℕ) : ℚ)) * c :=
          mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg c)
        have h2 : (0 : ℚ) ≤
            (4 : ℚ) * ((17 ^ 3 : ℕ) * 11 + ((17 ^ 3 - 1 : ℕ) : ℚ)) * B_in +
            ((17 ^ 3 : ℕ) : ℚ) / Q * (4 * B_in * c) +
            2 * ((Q % 17 ^ 3 : ℕ) : ℚ) * 4 * ((17 ^ 3 - 1 : ℕ) : ℚ) * (1 + 11) +
            (1 / 2 : ℚ) * ((1 + 4 * 5 + 4 ^ 2 * 5 ^ 2 : ℕ) : ℚ) := by positivity
        linarith)
    calc 2 ^ (17 * (k + 2)) = 2 ^ 17 * 2 ^ (17 * (k + 1)) := by
          rw [← pow_add, show 17 + 17 * (k + 1) = 17 * (k + 2) by ring]
      _ ≤ 2 ^ 17 * c := Nat.mul_le_mul_left _ ih
      _ ≤ hornerNoise 4 (17 ^ 3) Q P B_in (k + 2) := by
          rw [hsucc]
          omega

private theorem witBfv_q_step {B k : ℕ} (hB : B ≤ 2 ^ k) (hk : 2 + k ≤ 2320) :
    4 * B ≤ 2 ^ 2320 :=
  ((Nat.mul_le_mul_left 4 hB).trans_eq (by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add])).trans
    (pow_le_pow_right₀ (by decide) hk)

private theorem witBfv_horner1_le {Q n m : ℕ} (hQ : Q = 17 ^ 3 * 2 ^ 2320)
    (hQ_hle : Q ≤ 2 ^ (146 * 16)) (hm : 44 + 19 * n = m) :
    let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
    let B_c2s := bfvPrimePowerLinearNoise 2 (17 ^ 3) 2 1 16 146 5 (bfvHomCoeffPhaseNoise 4 17 1 2 5)
    hornerNoise 4 (17 ^ 3) Q P B_c2s n ≤ 2 ^ m := by
  intro P B_c2s
  have hBc : B_c2s ≤ 2 ^ 44 := by
    norm_num [B_c2s, bfvPrimePowerLinearNoise, bfvHomCoeffPhaseNoise, SlotBatching.bsgsKsFactor]
  have hTQ : ((17 ^ 3 : ℕ) : ℚ) * 2 ^ 2320 ≤ Q := by
    rw [hQ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  exact (witBfv_horner_le_pow (s₀ := 44) (s := 19) hQ_hle (by decide) ⟨2 ^ 2320, hQ⟩ hTQ
    (by decide) hBc (witBfv_q_step hBc (by decide)) (by decide) n).trans_eq (congrArg (2 ^ ·) hm)

private theorem witBfv_horner2_le {Q B₁ s₀ n m : ℕ} (hQ : Q = 17 ^ 3 * 2 ^ 2320)
    (hQ_hle : Q ≤ 2 ^ (146 * 16)) (hB₁ : B₁ ≤ 2 ^ s₀) (hs₀ : 44 ≤ s₀) (hq : 2 + s₀ ≤ 2320)
    (hm : s₀ + 15 * n = m) :
    hornerNoise 4 (17 ^ 2) Q ⟨16, 146, 5, 5, hQ_hle⟩ B₁ n ≤ 2 ^ m := by
  have hdvd : 17 ^ 2 ∣ Q := ⟨17 * 2 ^ 2320, by
    rw [hQ, ← mul_assoc, ← pow_succ]⟩
  have hTQ : ((17 ^ 2 : ℕ) : ℚ) * 2 ^ 2320 ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.mul_le_mul_right (2 ^ 2320) (by decide : 17 ^ 2 ≤ 17 ^ 3)
  exact (witBfv_horner_le_pow (s₀ := s₀) (s := 15) hQ_hle (by decide) hdvd hTQ
    (by decide) hB₁ (witBfv_q_step hB₁ hq)
    ((by decide : 146 * 4 * (2 ^ 16 - 1) * 5 + 211 ≤ 2 ^ 44).trans
      (Nat.pow_le_pow_right Nat.two_pos hs₀)) n).trans_eq (congrArg (2 ^ ·) hm)

private theorem witBfv_extract_le {Q n₁ n₂ s₁ s₂ : ℕ} (hQ : Q = 17 ^ 3 * 2 ^ 2320)
    (hQ_hle : Q ≤ 2 ^ (146 * 16)) (hm₁ : 44 + 19 * n₁ = s₁) (hs₁ : 44 ≤ s₁)
    (hq₁ : 2 + s₁ ≤ 2320) (hm₂ : s₁ + 15 * n₂ = s₂) :
    let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
    let B_c2s := bfvPrimePowerLinearNoise 2 (17 ^ 3) 2 1 16 146 5 (bfvHomCoeffPhaseNoise 4 17 1 2 5)
    let B₁ := hornerNoise 4 (17 ^ 3) Q P B_c2s n₁
    B₁ ≤ 2 ^ s₁ ∧ hornerNoise 4 (17 ^ 2) Q P B₁ n₂ ≤ 2 ^ s₂ := by
  intro P B_c2s B₁
  have hB₁ : B₁ ≤ 2 ^ s₁ := witBfv_horner1_le hQ hQ_hle hm₁
  exact ⟨hB₁, witBfv_horner2_le hQ hQ_hle hB₁ hs₁ hq₁ hm₂⟩

private theorem witBfv_hQ_ok {Q : ℕ} (hQ : Q = 17 ^ 3 * 2 ^ 2320)
    (hQ_hle : Q ≤ 2 ^ (146 * 16)) :
    2 * 17 ^ 1 * bfvPackedBootstrapNoise 2 Q 17 1 2 2 1 5 ⟨16, 146, 5, 5, hQ_hle⟩ < Q := by
  let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
  set B_c2s := bfvPrimePowerLinearNoise 2 (17 ^ 3) 2 1 16 146 5 (bfvHomCoeffPhaseNoise 4 17 1 2 5)
  have hB2 : hornerNoise 4 (17 ^ 2) Q P (hornerNoise 4 (17 ^ 3) Q P B_c2s 80) 48 ≤ 2 ^ 2284 :=
    (witBfv_extract_le hQ hQ_hle (n₁ := 80) (n₂ := 48) (s₁ := 1564) (s₂ := 2284)
      (by decide) (by decide) (by decide) (by decide)).2
  set B2 := hornerNoise 4 (17 ^ 2) Q P (hornerNoise 4 (17 ^ 3) Q P B_c2s 80) 48
  have hlin : 2 * 17 ^ 1 * bfvPrimePowerLinearNoise 2 (17 ^ 1) 2 1 16 146 5 B2 < Q := by
    have hconst : (2 * SlotBatching.bsgsKsFactor (2 ^ 2) 2 1 (17 ^ 1 / 2) +
        1 * 2 * 2 ^ 2 * (17 ^ 1 / 2)) * (146 * 2 ^ 2 * (2 ^ 16 - 1) * 5) ≤ 2 ^ 2284 :=
      (by decide : _ ≤ 2 ^ 40).trans (pow_le_pow_right₀ (by decide) (by decide : 40 ≤ 2284))
    have hB_out : bfvPrimePowerLinearNoise 2 (17 ^ 1) 2 1 16 146 5 B2 ≤ 129 * 2 ^ 2284 := by
      dsimp only [bfvPrimePowerLinearNoise]
      have h1 : 2 * (1 * 2 * 2 ^ 2 * (17 ^ 1 / 2) * B2) = 128 * B2 := by
        rw [show (17 : ℕ) ^ 1 / 2 = 8 by decide, show (2 : ℕ) ^ 2 = 4 from rfl]
        ring
      rw [h1]
      exact (Nat.add_le_add (Nat.mul_le_mul_left 128 hB2) hconst).trans_eq (by
        rw [show (129 : ℕ) = 128 + 1 from rfl, Nat.add_mul, one_mul])
    have hmul : 2 * 17 ^ 1 * (129 * 2 ^ 2284) < 17 ^ 3 * 2 ^ 2320 := by
      rw [show 2320 = 36 + 2284 by decide, pow_add, ← mul_assoc (17 ^ 3),
        ← mul_assoc (2 * 17 ^ 1)]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 2 * 17 ^ 1 * 129 < 17 ^ 3 * 2 ^ 36)
        (pow_pos Nat.two_pos 2284)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hB_out) (hmul.trans_eq hQ.symm)
  dsimp only [bfvPackedBootstrapNoise, bfvPackedBootstrapNoiseWith, bfvDigitExtractNoiseWith]
  rw [show (1 : ℕ) + 0 + 1 = 2 from rfl, show (1 : ℕ) + 1 + 1 = 3 from rfl,
    show max 1 ((2 * 3 - 1) * (17 - 1)) = 80 by decide,
    show max 1 ((2 * 2 - 1) * (17 - 1)) = 48 by decide]
  exact hlin

private theorem witBfv_noise_lt {Q : ℕ} (hQ : Q = 17 ^ 3 * 2 ^ 2320)
    (hQ_hle : Q ≤ 2 ^ (146 * 16)) :
    let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
    bfvPackedBootstrapChenHanNoise 2 Q 17 1 2 2 1 5 P <
      bfvPackedBootstrapNoise 2 Q 17 1 2 2 1 5 P := by
  intro P
  set B_c2s := bfvPrimePowerLinearNoise 2 (17 ^ 3) 2 1 16 146 5 (bfvHomCoeffPhaseNoise 4 17 1 2 5)
  have hB2c : hornerNoise 4 (17 ^ 2) Q P (hornerNoise 4 (17 ^ 3) Q P B_c2s 33) 17 ≤ 2 ^ 926 :=
    (witBfv_extract_le hQ hQ_hle (n₁ := 33) (n₂ := 17) (s₁ := 671) (s₂ := 926)
      (by decide) (by decide) (by decide) (by decide)).2
  set B1b := hornerNoise 4 (17 ^ 3) Q P B_c2s 80
  have hB1b_le_B2b : B1b ≤ hornerNoise 4 (17 ^ 2) Q P B1b 48 := by
    refine le_trans ?_ (hornerNoise_mono P B1b (by decide : 1 ≤ 48))
    have h1 : B1b + 0 ≤ ⌊tensorNoiseBound 4 (17 ^ 2) Q 5 B1b 0⌋₊ :=
      Nat.le_floor ((add_le_tensorNoiseBound (by decide) (by decide) 5 B1b 0).trans_eq'
        (Nat.cast_add _ _).symm)
    simp only [hornerNoise, noiseInterpretation, mulNoise, P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
    omega
  have hB2_lt : hornerNoise 4 (17 ^ 2) Q P (hornerNoise 4 (17 ^ 3) Q P B_c2s 33) 17 <
      hornerNoise 4 (17 ^ 2) Q P B1b 48 :=
    lt_of_le_of_lt hB2c (lt_of_lt_of_le
      (pow_lt_pow_right₀ (by decide : 1 < 2) (by decide : 926 < 17 * 80))
      ((witBfv_horner_ge_pow hQ_hle B_c2s 80 (by decide)).trans hB1b_le_B2b))
  dsimp only [bfvPackedBootstrapChenHanNoise, bfvPackedBootstrapNoise,
    bfvPackedBootstrapNoiseWith, bfvDigitExtractNoiseWith, bfvPrimePowerLinearNoise]
  rw [show (1 : ℕ) + 0 + 1 = 2 from rfl, show (1 : ℕ) + 1 + 1 = 3 from rfl,
    show (3 - 1) * (17 - 1) + 1 = 33 by decide, show (2 - 1) * (17 - 1) + 1 = 17 by decide,
    show max 1 ((2 * 3 - 1) * (17 - 1)) = 80 by decide,
    show max 1 ((2 * 2 - 1) * (17 - 1)) = 48 by decide]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hB2_lt
    (by decide)) (by decide)) _

private theorem witBfv_hQ_hle : 17 ^ 3 * 2 ^ 2320 ≤ 2 ^ (146 * 16) := by
  rw [show 146 * 16 = 16 + 2320 by decide, pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem witBfv_neZero_Q : NeZero (17 ^ 3 * 2 ^ 2320) := ⟨by positivity⟩

-- W1a (`< 1` sub-Gaussian key-switching bootstrapping at `m = 2, p = 17, ζ₀ = 2, e = 1, r = 2,`
-- `n₁ = 2, n₂ = 1, b = 16, ksLen = 146, q_in = 100001, Q = 17 ^ 3 * 2 ^ 2320`): exercises an active
-- baby-step rotation key (`n₁ = 2`), fair `±1` coin secrets/errors (`σ = 1`, `δ_s_out = 0` on
-- `P.secretBd = 5`), distinct `s_in` / `s_out` laws, and non-constant `msg = ![2, 3, 5, 7]`,
-- achieving failure probability strictly `< 1` for both Beigel–Tarui and Chen–Han.
private example :
    let hp : Odd 17 := by decide
    let hζ : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide
    let msg : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
    let PropAt (Q : ℕ) [NeZero Q] (hQ_hle : Q ≤ 2 ^ (146 * 16)) : Prop :=
      let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
      msg.coeffs 0 ≠ msg.coeffs 1 ∧
        (bfvPackedBootstrapDecodeErrorGame 100001 Q (by decide) hp 2 hζ 1 2 2 1 P
          (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
          (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4)
          (witCoinPolyLaw 4) (witCoinPolyLaw 4) msg).succProbability < 1 ∧
        (bfvPackedBootstrapChenHanDecodeErrorGame 100001 Q (by decide) hp 2 hζ 1 2 2 1 P
          (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
          (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4)
          (witCoinPolyLaw 4) (witCoinPolyLaw 4) msg).succProbability < 1
    @PropAt (17 ^ 3 * 2 ^ 2320) witBfv_neZero_Q witBfv_hQ_hle := by
  intro hp hζ msg PropAt
  suffices h : ∀ (Q : ℕ) [NeZero Q] (hQ_hle : Q ≤ 2 ^ (146 * 16)),
      Q = 17 ^ 3 * 2 ^ 2320 → PropAt Q hQ_hle from @h _ witBfv_neZero_Q witBfv_hQ_hle rfl
  intro Q _ hQ_hle hQ
  let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
  have hQ_ok := witBfv_hQ_ok hQ hQ_hle
  have hrun (lp : ℕ → Polynomial ℤ) (db : ℕ → ℕ)
      (hl : ∀ ℓ, 1 < ℓ → ∀ x : ℤ, (lp ℓ).eval x ≡ x % 17 [ZMOD (17 : ℤ) ^ ℓ])
      (hd : ∀ ℓ, 1 < ℓ → (lp ℓ).natDegree ≤ db ℓ)
      (hq : 2 * 17 ^ 1 * bfvPackedBootstrapNoiseWith db 2 Q 17 1 2 2 1 5 P < Q) :
      (bfvPackedBootstrapWithDecodeErrorGame lp 100001 Q (by decide) hp 2 hζ 1 2 2 1 P
        (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
        (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4)
        (witCoinPolyLaw 4) (witCoinPolyLaw 4) msg).succProbability < 1 := by
    let c : Fin 4 → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    let v : Bool → ℤ := fun x => if x then 1 else -1
    have hsg : ∀ _ : Fin 4, HasSubgaussianMGF (fun x => (v x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
      Probability.PMF.hasSubgaussianMGF_fairBoolCoin
    have hle := succProbability_bfvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian
      (q_in := 100001) (Q := Q) (m := 2) (p := 17) (e := 1) (r := 2) (n₁ := 2) (n₂ := 1)
      (B_s := 5) (B_in := 5) (B_bk := 5) (by decide) hp 2 hζ P (fun _ _ => by decide)
      (fun _ _ => hl) (fun _ _ => hd)
      (fun _ _ => ⟨2 ^ 2320, by rw [hQ, show (1 : ℕ) + 2 = 3 from rfl]⟩)
      c v 1 (fun _ => witCoinPolyLaw 4)
      0 (fun _ _ _ _ => witCoinPolyLaw_tail_zero (B := 5) (by decide)) c v 1 c v 1 (fun _ => c) v 1
      (fun _ => c) v 1 c v 1 c v 1 (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
      (fun _ _ _ _ => hsg) (fun _ _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
      msg (fun _ _ => by norm_num) (fun _ _ => hq)
    refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
    have h18 := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
      (by norm_num)
    simp only [P, ne_eq, (by decide : 17 ≠ 1), one_ne_zero, not_false_eq_true, and_self,
      ↓reduceIte, Nat.sub_self, zero_mul, Nat.cast_zero, add_zero, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_natCast]
    norm_num at h18 ⊢
    rw [max_eq_left (by positivity)]
    linarith
  exact ⟨by decide,
    hrun (digitLiftPoly 17) _ (fun ℓ _ x => eval_digitLiftPoly_modEq (by decide) ℓ x)
      (fun ℓ _ => (natDegree_digitLiftPoly_le 17 ℓ).trans (le_max_right _ _)) hQ_ok,
    hrun (chenHanLiftPoly 17) _ (fun _ _ x => eval_chenHanLiftPoly_modEq (by decide) x)
      (fun ℓ _ => natDegree_chenHanLiftPoly_le 17 ℓ)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (bfvPackedBootstrapChenHanNoise_le_beigelTarui P))
        hQ_ok)⟩

-- Strict Chen–Han noise dominance at the `W1a` parameters (`m = 2, p = 17, e = 1, r = 2, n₁ = 2,`
-- `n₂ = 1, Q = 17 ^ 3 * 2 ^ 2320`).
private example :
    bfvPackedBootstrapChenHanNoise 2 (17 ^ 3 * 2 ^ 2320) 17 1 2 2 1 5
        ⟨16, 146, 5, 5, witBfv_hQ_hle⟩ <
      bfvPackedBootstrapNoise 2 (17 ^ 3 * 2 ^ 2320) 17 1 2 2 1 5
        ⟨16, 146, 5, 5, witBfv_hQ_hle⟩ :=
  witBfv_noise_lt rfl witBfv_hQ_hle

-- W1b (`= 1` true-target BFV message-shift failure with active baby-step key `n₁ = 2` and
-- independent `s_out ← witCoinPolyLaw 4`): exact probability `1` for both Beigel–Tarui and
-- Chen–Han shifting `msg = ![2, 3, 5, 7]` to `msg' = ![3, 4, 6, 8]`.
private example :
    let hp : Odd 17 := by decide
    let hζ : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide
    let msg : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
    let msg' : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![3, 4, 6, 8]
    let shift : Negacyclic ℤ 4 := (delta 100001 (17 ^ 1) : ℤ) • plainLift (msg' - msg)
    let PropAt (Q : ℕ) [NeZero Q] (hQ_hle : Q ≤ 2 ^ (146 * 16)) : Prop :=
      let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
      msg' ≠ msg ∧
        (bfvPackedBootstrapDecodeErrorGame 100001 Q (by decide) hp 2 hζ 1 2 2 1 P
          (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) ((witCoinPolyLaw 4).map (· + shift))
          (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4)
          (witCoinPolyLaw 4) (witCoinPolyLaw 4) msg).succProbability = 1 ∧
        (bfvPackedBootstrapChenHanDecodeErrorGame 100001 Q (by decide) hp 2 hζ 1 2 2 1 P
          (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) ((witCoinPolyLaw 4).map (· + shift))
          (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4)
          (witCoinPolyLaw 4) (witCoinPolyLaw 4) msg).succProbability = 1
    @PropAt (17 ^ 3 * 2 ^ 2320) witBfv_neZero_Q witBfv_hQ_hle := by
  intro hp hζ msg msg' shift PropAt
  suffices h : ∀ (Q : ℕ) [NeZero Q] (hQ_hle : Q ≤ 2 ^ (146 * 16)),
      Q = 17 ^ 3 * 2 ^ 2320 → PropAt Q hQ_hle from @h _ witBfv_neZero_Q witBfv_hQ_hle rfl
  intro Q _ hQ_hle hQ
  let P : LeveledParams Q := ⟨16, 146, 5, 5, hQ_hle⟩
  have hQ_ok := witBfv_hQ_ok hQ hQ_hle
  have htail := witCoinPolyLaw_tail_zero (d := 4) (B := 5) (by decide)
  exact ⟨by decide,
    succProbability_bfvPackedBootstrapDecodeErrorGame_shift_eq_one (q_in := 100001) (Q := Q)
      (m := 2) (p := 17) (e := 1) (r := 2) (n₁ := 2) (n₂ := 1) (B_s := 5) (B_in := 5) (B_bk := 5)
      (by decide) (by decide) hp 2 hζ P (by decide)
      ⟨2 ^ 2320, by rw [hQ, show (1 : ℕ) + 2 = 3 from rfl]⟩
      (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
      (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
      msg msg' (by decide) (by norm_num) hQ_ok htail (fun _ _ => htail) htail htail
      (fun _ _ => htail) (fun _ _ => htail) htail htail,
    succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_shift_eq_one (q_in := 100001) (Q := Q)
      (m := 2) (p := 17) (e := 1) (r := 2) (n₁ := 2) (n₂ := 1) (B_s := 5) (B_in := 5) (B_bk := 5)
      (by decide) (by decide) hp 2 hζ P (by decide)
      ⟨2 ^ 2320, by rw [hQ, show (1 : ℕ) + 2 = 3 from rfl]⟩
      (witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
      (fun _ => witCoinPolyLaw 4) (fun _ => witCoinPolyLaw 4) (witCoinPolyLaw 4) (witCoinPolyLaw 4)
      msg msg' (by decide) (by norm_num)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (bfvPackedBootstrapChenHanNoise_le_beigelTarui P))
        hQ_ok)
      htail (fun _ _ => htail) htail htail (fun _ _ => htail) (fun _ _ => htail) htail htail⟩

-- W2a (Boundary witness): `e = 0` (`p = 5`) collapses in `ZMod 1` to exact `0` with live nonzero
-- `δ_* = 1` for both Beigel–Tarui and Chen–Han.
private example :
    let hp5 : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let P1 : LeveledParams 1 := ⟨1, 1, 0, 0, by decide⟩
    let msg0 : Negacyclic (ZMod (5 ^ 0)) 2 := 0
    (bfvPackedBootstrapDecodeErrorGame 10001 1 (by decide) hp5 2 hζ5 0 2 1 1 P1
      (witCoinPolyLaw 2) PMF.pure (witCoinPolyLaw 2) (witCoinPolyLaw 2)
      (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
      (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg0).succProbability = 0 ∧
    (bfvPackedBootstrapChenHanDecodeErrorGame 10001 1 (by decide) hp5 2 hζ5 0 2 1 1 P1
      (witCoinPolyLaw 2) PMF.pure (witCoinPolyLaw 2) (witCoinPolyLaw 2)
      (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
      (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg0).succProbability = 0 := by
  intro hp5 hζ5 P1 msg0
  have hbt := succProbability_bfvPackedBootstrapDecodeErrorGame_le
    (q_in := 10001) (Q := 1) (m := 1) (p := 5) (e := 0) (r := 2) (n₁ := 1) (n₂ := 1)
    (B_s := 0) (B_in := 0) (B_bk := 0) (by decide) (fun _ h => (h rfl).elim) hp5 2 hζ5 P1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (witCoinPolyLaw 2) PMF.pure
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg0 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    1 1 1 1 1 1 1 1 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  have hch := succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le
    (q_in := 10001) (Q := 1) (m := 1) (p := 5) (e := 0) (r := 2) (n₁ := 1) (n₂ := 1)
    (B_s := 0) (B_in := 0) (B_bk := 0) (by decide) (fun _ h => (h rfl).elim) hp5 2 hζ5 P1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (witCoinPolyLaw 2) PMF.pure
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg0 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    1 1 1 1 1 1 1 1 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  exact ⟨le_antisymm (by simpa using hbt) bot_le, le_antisymm (by simpa using hch) bot_le⟩

-- W2b (Boundary witness): `p = 1, e = 1, ζ₀ = 0` (`¬ Nat.Prime 1`) collapses in `ZMod 1` to exact
-- `0` with live nonzero `δ_* = 1` for both Beigel–Tarui and Chen–Han.
private example :
    let hp1 : Odd 1 := by decide
    let hζ1 : (0 : ZMod 1) ^ (2 ^ 1) = -1 := Subsingleton.elim _ _
    let P1 : LeveledParams 1 := ⟨1, 1, 0, 0, by decide⟩
    let msg1 : Negacyclic (ZMod (1 ^ 1)) 2 := 0
    ¬ Nat.Prime 1 ∧
      (bfvPackedBootstrapDecodeErrorGame 10001 1 (by decide) hp1 0 hζ1 1 2 1 1 P1
        (witCoinPolyLaw 2) PMF.pure (witCoinPolyLaw 2) (witCoinPolyLaw 2)
        (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
        (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg1).succProbability = 0 ∧
      (bfvPackedBootstrapChenHanDecodeErrorGame 10001 1 (by decide) hp1 0 hζ1 1 2 1 1 P1
        (witCoinPolyLaw 2) PMF.pure (witCoinPolyLaw 2) (witCoinPolyLaw 2)
        (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
        (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg1).succProbability = 0 := by
  intro hp1 hζ1 P1 msg1
  have hbt := succProbability_bfvPackedBootstrapDecodeErrorGame_le
    (q_in := 10001) (Q := 1) (m := 1) (p := 1) (e := 1) (r := 2) (n₁ := 1) (n₂ := 1)
    (B_s := 0) (B_in := 0) (B_bk := 0) (by decide) (fun h _ => (h rfl).elim) hp1 0 hζ1 P1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (witCoinPolyLaw 2) PMF.pure
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg1 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    1 1 1 1 1 1 1 1 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
  have hch := succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le
    (q_in := 10001) (Q := 1) (m := 1) (p := 1) (e := 1) (r := 2) (n₁ := 1) (n₂ := 1)
    (B_s := 0) (B_in := 0) (B_bk := 0) (by decide) (fun h _ => (h rfl).elim) hp1 0 hζ1 P1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (witCoinPolyLaw 2) PMF.pure
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg1 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    1 1 1 1 1 1 1 1 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
  exact ⟨by decide,
    le_antisymm (by simpa using hbt) bot_le, le_antisymm (by simpa using hch) bot_le⟩

-- W2c (Boundary witness): odd composite `p = 25, e = 0, ζ₀ = 7` (`Odd 25`, `¬ Nat.Prime 25`,
-- `7 ^ 2 = -1 mod 25`; even `p = 4` is excluded by `Odd p`) collapses in `ZMod 1` to exact `0`
-- with live nonzero `δ_* = 1` for both Beigel–Tarui and Chen–Han.
private example :
    let hp25 : Odd 25 := by decide
    let hζ25 : (7 : ZMod 25) ^ (2 ^ 1) = -1 := by decide
    let P1 : LeveledParams 1 := ⟨1, 1, 0, 0, by decide⟩
    let msg25 : Negacyclic (ZMod (25 ^ 0)) 2 := 0
    ¬ Nat.Prime 25 ∧
      (bfvPackedBootstrapDecodeErrorGame 10001 1 (by decide) hp25 7 hζ25 0 2 1 1 P1
        (witCoinPolyLaw 2) PMF.pure (witCoinPolyLaw 2) (witCoinPolyLaw 2)
        (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
        (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg25).succProbability = 0 ∧
      (bfvPackedBootstrapChenHanDecodeErrorGame 10001 1 (by decide) hp25 7 hζ25 0 2 1 1 P1
        (witCoinPolyLaw 2) PMF.pure (witCoinPolyLaw 2) (witCoinPolyLaw 2)
        (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
        (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg25).succProbability = 0 := by
  intro hp25 hζ25 P1 msg25
  have hbt := succProbability_bfvPackedBootstrapDecodeErrorGame_le
    (q_in := 10001) (Q := 1) (m := 1) (p := 25) (e := 0) (r := 2) (n₁ := 1) (n₂ := 1)
    (B_s := 0) (B_in := 0) (B_bk := 0) (by decide) (fun _ h => (h rfl).elim) hp25 7 hζ25 P1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (witCoinPolyLaw 2) PMF.pure
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg25 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    1 1 1 1 1 1 1 1 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  have hch := succProbability_bfvPackedBootstrapChenHanDecodeErrorGame_le
    (q_in := 10001) (Q := 1) (m := 1) (p := 25) (e := 0) (r := 2) (n₁ := 1) (n₂ := 1)
    (B_s := 0) (B_in := 0) (B_bk := 0) (by decide) (fun _ h => (h rfl).elim) hp25 7 hζ25 P1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (witCoinPolyLaw 2) PMF.pure
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2) (fun _ => witCoinPolyLaw 2)
    (witCoinPolyLaw 2) (witCoinPolyLaw 2) msg25 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    1 1 1 1 1 1 1 1 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  exact ⟨by decide,
    le_antisymm (by simpa using hbt) bot_le, le_antisymm (by simpa using hch) bot_le⟩

end Cslib.Crypto.RLWE.BFV
