/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.PackedBootstrap
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapNoise
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Packed SIMD BGV Bootstrapping

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean` with a packed
key-sampling law, a generic lifting-polynomial probabilistic decoding-error game
(`bgvPackedBootstrapWithDecodeErrorGame`), guarded seven-tail union bounds, independent
sub-Gaussian coefficient tail specializations, and exact `= 1` modular wrap-around failure theorems
for Halevi–Shoup packed SIMD BGV bootstrapping, together with both Beigel–Tarui and Chen–Han
specializations (background: [BrakerskiGentryVaikuntanathan2014], [ChenHan2018],
[GentryHaleviSmart2012], [HaleviShoup2014], [HaleviShoup2018], [Hoeffding1963], [Vershynin2018]):

1. **Packed key sampling and decoding-error games** (`bgvPackedBootstrapKeyLaw`,
   `bgvPackedBootstrapWithDecodeErrorGame`, `bgvPackedBootstrapDecodeErrorGame`,
   `bgvPackedBootstrapChenHanDecodeErrorGame`): samples one `p ^ (e + r)`-scaled relinearization
   key `rlk`, `n₁` baby-step rotation keys `babyKeys`, `n₂` giant-step rotation keys `giantKeys`,
   one conjugation key `swapKey`, and a single packed bootstrapping ciphertext `bk_s` encrypting
   `castPoly s_in` modulo `p ^ (e + r)` under `castPoly s_out`; runs `bgvPackedBootstrapWith`,
   `bgvPackedBootstrap`, or `bgvPackedBootstrapChenHan` on a sampled input ciphertext encrypting
   `msg` modulo `p ^ e` under `castPoly s_in`, and returns `true` iff
   `BGV.decrypt (p ^ e) (castPoly s_out)` disagrees with `msg`.
2. **Guarded seven-tail union bounds and sub-Gaussian specializations**
   (`succProbability_bgvPackedBootstrapWithDecodeErrorGame_le`,
   `succProbability_bgvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian`, and Beigel–Tarui and
   Chen–Han specializations): guards all nontrivial premises on `p ≠ 1 → e ≠ 0 →` (when `p = 1` or
   `e = 0`, `ZMod (p ^ e) = ZMod 1` is a subsingleton so failure probability is `0`),
   derives `0 < q₀` from `hmargin` on the active branch via `pos_q₀_of_hmargin`, peels only active
   rotation keys (`j.val ≠ 0` for `babyKeys` and `i.val ≠ 0` for `giantKeys`, paying
   `(n₁ - 1) * ksLen * δ_baby` and `(n₂ - 1) * ksLen * δ_giant`), and charges a single `δ_bk` for
   the packed bootstrapping ciphertext `bk_s` (instead of `2 ^ m * δ_bk` in full-polynomial
   bootstrapping).
3. **Exact `= 1` modular wrap-around failure**
   (`succProbability_bgvPackedBootstrapWithDecodeErrorGame_shift_eq_one`, and Beigel–Tarui and
   Chen–Han specializations): shifting any bounded input error law by
   `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))` when `¬ p ^ e ∣ q_in` causes
   `bgvPackedBootstrapWith` to recover `msg - ((q_in % p ^ e : ℕ) : ZMod (p ^ e)) • 1 ≠ msg` on
   every supported draw, forcing failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean` (deterministic
  packed SIMD BGV bootstrapping), `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNoise.lean`
  (full-polynomial Beigel–Tarui game with `2 ^ m` bootstrapping ciphertexts), and
  `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapChenHanNoise.lean` (full-polynomial
  Chen–Han specialization).
* Inherits the power-of-two cyclotomic setting `Negacyclic R (2 ^ m)` (`1 ≤ m`) with odd `p` and
  `ζ₀ : ZMod p` satisfying `ζ₀ ^ (2 ^ m) = -1` (excluding `p = 2`, degree-`> 1` slots, and
  non-power-of-two cyclotomics), `q₀ ≡ q_in [MOD p ^ e]`, `n₂ * n₁ = 2 ^ m / 2`, and target modulus
  `Q` (`Nat.Coprime p Q`). The generic `*With` theorems assume only `Odd p` (when `p = 1` or
  `e = 0`, `ZMod (p ^ e) = ZMod 1` collapses failure probability to `0`; when `p ≠ 1` and `e ≠ 0`,
  `Odd p` gives `2 ≤ p`, `hmargin` yields `0 < q₀` via `pos_q₀_of_hmargin`, and `hmargin` with
  `0 < q₀` yields `r ≠ 0`); the Beigel–Tarui and Chen–Han specializations guard `p.Prime` on
  `p ≠ 1 → e ≠ 0 →`.
* Both self-bootstrapping (`secretOutLaw = PMF.pure`) and key-switching bootstrapping (arbitrary
  `secretOutLaw`) are covered; no tail bound on `secretOutLaw` is required. Conditional on
  `(s_in, s_out)`, masks and integer errors of all keys, `bk_s`, and `ct_in` are independent.
* Inactive rotation keys (`j.val = 0` in `babyKeys` and `i.val = 0` in `giantKeys`) are not
  required to satisfy `IsKSK`, `ℓ_∞` tail bounds, or sub-Gaussian hypotheses, and contribute `0` to
  the union bound; when `n₁ = 1` and `n₂ = 1`, zero rotation-key tails are charged beyond `swapKey`.
* Total-division convention: sub-Gaussian theorems require no positivity side condition on
  `σ_s, σ_in, σ_rlk, σ_baby, σ_giant, σ_swap, σ_bk : ℝ≥0`. At `σ = 0`, division by zero yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound matching
  `HasSubgaussianMGF`.
* Computational circular-security reductions, variance/central-limit noise propagation, hoisting,
  and RNS/NTT execution are out of scope. No asymptotic runtime claim is proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapKeyLaw`: joint sampling law of the `p ^ (e + r)`-scaled
  key tuple `(rlk, babyKeys, giantKeys, swapKey)` and single packed bootstrapping ciphertext `bk_s`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapWithDecodeErrorGame`: generic probabilistic
  decoding-error game running `bgvPackedBootstrapWith liftPoly` and `BGV.decrypt`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapDecodeErrorGame`: `@[expose]` Beigel–Tarui
  specialization over `bgvPackedBootstrapWithDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapChenHanDecodeErrorGame`: `@[expose]` Chen–Han
  specialization over `bgvPackedBootstrapWithDecodeErrorGame`.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapWithDecodeErrorGame_le`: generic guarded
  seven-tail union bound charging only active rotation keys and a single `δ_bk`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian`:
  generic sub-Gaussian coefficient tail specialization allowing `σ_* = 0`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapWithDecodeErrorGame_shift_eq_one`:
  generic exact `= 1` modular wrap-around failure under input error shift
  `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapDecodeErrorGame_shift_eq_one`:
  Beigel–Tarui specializations.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_le_of_subgaussian`
  and `Cslib.Crypto.RLWE.BGV.succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_shift_eq_one`:
  Chen–Han specializations.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT, vol. 6, no. 3, pp. 1–36, 2014.
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337,
  Springer, 2018.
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

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial Probability
open ProbabilityTheory
open scoped NNReal

/-! ### 1. Packed Key-Sampling Law and Decoding-Error Games -/

/-- Joint sampling law of packed SIMD BGV bootstrapping keys
`(rlk, babyKeys, giantKeys, swapKey, bk_s)` under secrets `(s_in, s_out)` at target modulus `Q` and
extended plaintext modulus `p ^ (e + r)`: samples `rlk`, `babyKeys : Fin n₁ → _`,
`giantKeys : Fin n₂ → _`, and `swapKey` via `RLWE.kskLaw` with `p ^ (e + r)`-scaled integer errors,
and a single packed bootstrapping ciphertext `bk_s` encrypting `castPoly (q := p ^ (e + r)) s_in`
under `castPoly s_out` via `BGV.encryptLaw`. -/
@[expose] noncomputable def bgvPackedBootstrapKeyLaw {m : ℕ} (Q : ℕ) [NeZero Q]
    (p e r n₁ n₂ b ksLen : ℕ) (s_in s_out : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (KeySwitchKey (2 ^ m) Q ksLen × (Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen) ×
      (Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen) × KeySwitchKey (2 ^ m) Q ksLen ×
      Ciphertext (2 ^ m) Q) := do
  let sOut : Negacyclic (ZMod Q) (2 ^ m) := castPoly s_out
  let scale : ZMod Q := (p ^ (e + r) : ZMod Q)
  let rlk ← kskLaw ksLen b ((rlkErrLaw.map (castPoly (q := Q))).map (scale • ·)) sOut (sOut ^ 2)
  let babyKeys ← Probability.PMF.piFin fun j : Fin n₁ =>
    kskLaw ksLen b (((babyErrLaws j).map (castPoly (q := Q))).map (scale • ·)) sOut
      (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) sOut)
  let giantKeys ← Probability.PMF.piFin fun i : Fin n₂ =>
    kskLaw ksLen b (((giantErrLaws i).map (castPoly (q := Q))).map (scale • ·)) sOut
      (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) sOut)
  let swapKey ← kskLaw ksLen b ((swapErrLaw.map (castPoly (q := Q))).map (scale • ·)) sOut
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) sOut)
  let bk_s ← encryptLaw (t := p ^ (e + r)) (bkErrLaw.map (castPoly (q := Q))) sOut
    (castPoly (q := p ^ (e + r)) s_in)
  return (rlk, babyKeys, giantKeys, swapKey, bk_s)

/-- Generic probabilistic decoding-error game for Halevi–Shoup packed SIMD BGV bootstrapping
parameterized by `liftPoly : ℕ → Polynomial ℤ`: samples `s_in ← secretInLaw`,
`s_out ← secretOutLaw s_in`, keys from `bgvPackedBootstrapKeyLaw`, and an input ciphertext
encrypting `msg` modulo `p ^ e` under `castPoly s_in` via `BGV.encryptLaw`; runs
`bgvPackedBootstrapWith liftPoly` and returns `true` iff `BGV.decrypt (p ^ e) (castPoly s_out)`
disagrees with `msg`. -/
@[expose] noncomputable def bgvPackedBootstrapWithDecodeErrorGame
    (liftPoly : ℕ → Polynomial ℤ) {m p : ℕ} (q_in q₀ Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ksLen : ℕ)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) : Game := do
  let s_in ← secretInLaw
  let s_out ← secretOutLaw s_in
  let (rlk, babyKeys, giantKeys, swapKey, bk_s) ←
    bgvPackedBootstrapKeyLaw Q p e r n₁ n₂ b ksLen s_in s_out rlkErrLaw babyErrLaws
      giantErrLaws swapErrLaw bkErrLaw
  let ct_in ← encryptLaw (t := p ^ e) (inErrLaw.map (castPoly (q := q_in))) (castPoly s_in) msg
  let ct_out := bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
    rlk babyKeys giantKeys swapKey bk_s ct_in
  return decide (decrypt (p ^ e) (castPoly s_out) ct_out ≠ msg)

/-- Probabilistic decoding-error game for Beigel–Tarui packed SIMD BGV bootstrapping
(`bgvPackedBootstrap`), specializing `bgvPackedBootstrapWithDecodeErrorGame` to
`BFV.digitLiftPoly p`. -/
@[expose] noncomputable def bgvPackedBootstrapDecodeErrorGame
    {m p : ℕ} (q_in q₀ Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ksLen : ℕ)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) : Game :=
  bgvPackedBootstrapWithDecodeErrorGame (BFV.digitLiftPoly p) q_in q₀ Q hm hp ζ₀ hζ₀
    e r n₁ n₂ b ksLen secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg

/-- Probabilistic decoding-error game for Chen–Han packed SIMD BGV bootstrapping
(`bgvPackedBootstrapChenHan`), specializing `bgvPackedBootstrapWithDecodeErrorGame` to
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bgvPackedBootstrapChenHanDecodeErrorGame
    {m p : ℕ} (q_in q₀ Q : ℕ) [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ b ksLen : ℕ)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) : Game :=
  bgvPackedBootstrapWithDecodeErrorGame (chenHanLiftPoly p) q_in q₀ Q hm hp ζ₀ hζ₀
    e r n₁ n₂ b ksLen secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg

/-! ### 2. Private Active-Key Tail, Margin, and Game-Bind Helpers -/

private theorem toOuterMeasure_piFin_scaledKskLaw_bind_le
    {β : Type*} {d Q b ksLen kskBd : ℕ} [NeZero Q] (c : ℕ)
    (s : Negacyclic (ZMod Q) d) :
    ∀ {n : ℕ} (s_in : Fin n → Negacyclic (ZMod Q) d)
      (errLaws : Fin n → PMF (Negacyclic ℤ d)) (δ : ℝ≥0)
      (_ : ∀ j : Fin n,
        (errLaws j).toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (kskBd : ℤ)} ≤ δ)
      (ev : Set β) (cont : (Fin n → KeySwitchKey d Q ksLen) → PMF β) {errRest : ℝ≥0}
      (_ : ∀ ks, (∀ j : Fin n, ∃ e : Fin ksLen → Negacyclic ℤ d,
        IsKSK b s (s_in j) (ks j) (fun l => (c : ℤ) • e l) ∧
          ∀ l idx, |(e l).coeffs idx| ≤ (kskBd : ℤ)) →
        (cont ks).toOuterMeasure ev ≤ errRest),
      ((Probability.PMF.piFin fun j =>
        kskLaw ksLen b ((errLaws j).map fun e => castPoly (q := Q) ((c : ℤ) • e))
          s (s_in j)).bind cont).toOuterMeasure ev ≤
        (((n * ksLen : ℕ) : ℝ≥0) * δ + errRest : ℝ≥0)
  | 0, _, _, _, _, _, cont, _, hgood => by
      simpa [Probability.PMF.piFin] using hgood Fin.elim0 fun j => j.elim0
  | n + 1, s_in, errLaws, δ, herr, ev, cont, errRest, hgood => by
      simp only [Probability.PMF.piFin, pmf_norm, Function.comp_def]
      refine (toOuterMeasure_scaledKskLaw_bind_le c (errLaws 0) s (s_in 0) (herr 0) ev _
        (errRest := ((n * ksLen : ℕ) : ℝ≥0) * δ + errRest) fun k0 hk0 =>
          toOuterMeasure_piFin_scaledKskLaw_bind_le c s (fun j => s_in j.succ)
            (fun j => errLaws j.succ) δ (fun j => herr j.succ) ev _ fun ks hks =>
              hgood (Fin.cons k0 ks) (Fin.cases hk0 hks)).trans_eq ?_
      rw [Nat.succ_mul]
      push_cast
      ring

private theorem toOuterMeasure_piFin_activeScaledKskLaw_bind_le
    {β : Type*} {d Q b ksLen kskBd n : ℕ} [NeZero Q] (c : ℕ)
    (s : Negacyclic (ZMod Q) d) (s_in : Fin n → Negacyclic (ZMod Q) d)
    (errLaws : Fin n → PMF (Negacyclic ℤ d)) (δ : ℝ≥0)
    (herr : ∀ j : Fin n, j.val ≠ 0 →
      (errLaws j).toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (kskBd : ℤ)} ≤ δ)
    (ev : Set β) (cont : (Fin n → KeySwitchKey d Q ksLen) → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ ks, (∀ j : Fin n, j.val ≠ 0 → ∃ e : Fin ksLen → Negacyclic ℤ d,
      IsKSK b s (s_in j) (ks j) (fun l => (c : ℤ) • e l) ∧
        ∀ l idx, |(e l).coeffs idx| ≤ (kskBd : ℤ)) →
      (cont ks).toOuterMeasure ev ≤ errRest) :
    ((Probability.PMF.piFin fun j =>
      kskLaw ksLen b ((errLaws j).map fun e => castPoly (q := Q) ((c : ℤ) • e))
        s (s_in j)).bind cont).toOuterMeasure ev ≤
      ((((n - 1) * ksLen : ℕ) : ℝ≥0) * δ + errRest : ℝ≥0) := by
  cases n with
  | zero =>
    simpa [Probability.PMF.piFin] using hgood Fin.elim0 fun j => j.elim0
  | succ n' =>
    simp only [Probability.PMF.piFin, pmf_norm, Function.comp_def,
      Nat.add_sub_cancel]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k0 =>
      toOuterMeasure_piFin_scaledKskLaw_bind_le c s (fun j => s_in j.succ)
        (fun j => errLaws j.succ) δ (fun j => herr j.succ (Nat.succ_ne_zero j.val)) ev _
        fun ks hks => hgood (Fin.cons k0 ks) fun j hj =>
          Fin.cases (fun h0 => (h0 rfl).elim) (fun j' _ => hks j') j hj

private theorem cast_ksk_err
    {Q m p e r b ksLen kskBd : ℕ}
    {ks : KeySwitchKey (2 ^ m) Q ksLen} {s₁ s₂ : Negacyclic (ZMod Q) (2 ^ m)}
    (h : ∃ e_k : Fin ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK b s₁ s₂ ks (fun l => ((p ^ (e + r) : ℕ) : ℤ) • e_k l) ∧
      ∀ l k, |(e_k l).coeffs k| ≤ (kskBd : ℤ)) :
    ∃ e_k : Fin ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK b s₁ s₂ ks (fun l => (p ^ (e + r) : ℤ) • e_k l) ∧
      ∀ l k, |(e_k l).coeffs k| ≤ (kskBd : ℤ) :=
  let ⟨e_k, h1, h2⟩ := h
  ⟨e_k, by simpa only [Nat.cast_pow] using h1, h2⟩

private theorem choose_active_ksk_err
    {Q m p e r n b ksLen kskBd : ℕ} {P : Fin n → Prop}
    {s_out : Negacyclic (ZMod Q) (2 ^ m)}
    {t : Fin n → Negacyclic (ZMod Q) (2 ^ m)} {keys : Fin n → KeySwitchKey (2 ^ m) Q ksLen}
    (h : ∀ i, P i → ∃ e_k : Fin ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK b s_out (t i) (keys i) (fun l => (p ^ (e + r) : ℤ) • e_k l) ∧
      ∀ l k, |(e_k l).coeffs k| ≤ (kskBd : ℤ)) :
    ∃ e_all : Fin n → Fin ksLen → Negacyclic ℤ (2 ^ m),
      (∀ i, P i → IsKSK b s_out (t i) (keys i) (fun l => (p ^ (e + r) : ℤ) • e_all i l)) ∧
      (∀ i l k, |(e_all i l).coeffs k| ≤ (kskBd : ℤ)) := by
  classical
  choose e_all hph he using fun i : Fin n =>
    show ∃ e_k : Fin ksLen → Negacyclic ℤ (2 ^ m),
      (P i → IsKSK b s_out (t i) (keys i) (fun l => (p ^ (e + r) : ℤ) • e_k l)) ∧
      ∀ l k, |(e_k l).coeffs k| ≤ (kskBd : ℤ) from
      if hi : P i then
        let ⟨e_k, h1, h2⟩ := h i hi
        ⟨e_k, fun _ => h1, h2⟩
      else ⟨fun _ => 0, fun hp => absurd hp hi, fun _ _ => by simp⟩
  exact ⟨e_all, hph, he⟩

private theorem toOuterMeasure_bgvPackedBootstrapGame_bind_le
    {m q_in Q p e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_baby)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_giant)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_swap)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk)
    (pred : Negacyclic ℤ (2 ^ m) → Negacyclic ℤ (2 ^ m) → KeySwitchKey (2 ^ m) Q ksLen →
      (Fin n₁ → KeySwitchKey (2 ^ m) Q ksLen) → (Fin n₂ → KeySwitchKey (2 ^ m) Q ksLen) →
      KeySwitchKey (2 ^ m) Q ksLen → Ciphertext (2 ^ m) Q → Negacyclic (ZMod q_in) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Bool)
    (hgood : ∀ s_in s_out rlk babyKeys giantKeys swapKey bk_s a e_in,
      (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (∃ e_rlk : Fin ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
          (fun l => (p ^ (e + r) : ℤ) • e_rlk l) ∧ ∀ l k, |(e_rlk l).coeffs k| ≤ (kskBd : ℤ)) →
      (∀ j : Fin n₁, j.val ≠ 0 → ∃ e_b : Fin ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s_out) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
          (babyKeys j) (fun l => (p ^ (e + r) : ℤ) • e_b l) ∧
          ∀ l k, |(e_b l).coeffs k| ≤ (kskBd : ℤ)) →
      (∀ i : Fin n₂, i.val ≠ 0 → ∃ e_g : Fin ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s_out)
          (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
          (giantKeys i) (fun l => (p ^ (e + r) : ℤ) • e_g l) ∧
          ∀ l k, |(e_g l).coeffs k| ≤ (kskBd : ℤ)) →
      (∃ e_sw : Fin ksLen → Negacyclic ℤ (2 ^ m),
        IsKSK b (castPoly s_out)
          (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
          swapKey (fun l => (p ^ (e + r) : ℤ) • e_sw l) ∧
          ∀ l k, |(e_sw l).coeffs k| ≤ (kskBd : ℤ)) →
      (∃ e_bk : Negacyclic ℤ (2 ^ m),
        bk_s.phase (castPoly s_out) =
          castPoly (centerLiftPoly (castPoly (q := p ^ (e + r)) s_in) +
            (p ^ (e + r) : ℤ) • e_bk) ∧ ∀ k, |e_bk.coeffs k| ≤ (B_bk : ℤ)) →
      (∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)) →
      pred s_in s_out rlk babyKeys giantKeys swapKey bk_s a e_in ∉ ev) :
    (secretInLaw.bind fun s_in =>
      (secretOutLaw s_in).bind fun s_out =>
        (bgvPackedBootstrapKeyLaw Q p e r n₁ n₂ b ksLen s_in s_out rlkErrLaw babyErrLaws
          giantErrLaws swapErrLaw bkErrLaw).bind fun keys =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q_in) (2 ^ m))).bind fun a =>
            inErrLaw.bind fun e_in =>
              PMF.pure (pred s_in s_out keys.1 keys.2.1 keys.2.2.1 keys.2.2.2.1 keys.2.2.2.2
                a e_in)).toOuterMeasure ev ≤
      ((δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
        (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk : ℝ≥0) :
          ENNReal) := by
  have hcast_smul : ∀ (err : PMF (Negacyclic ℤ (2 ^ m))),
      err.map (fun x => ((p ^ (e + r) : ZMod Q) • castPoly (q := Q) x)) =
      err.map (fun x => castPoly (q := Q) (((p ^ (e + r) : ℕ) : ℤ) • x)) := fun err =>
    congrArg err.map (funext fun _ => by rw [← Nat.cast_pow, ← castPoly_smul_nat])
  have hadd_eq : ∀ (a b c : ℝ≥0), ((a + b : ℝ≥0) : ENNReal) = (c : ENNReal) →
      (a : ENNReal) + (b : ENNReal) = (c : ENNReal) := fun _ _ _ h => by
    rw [← ENNReal.coe_add, h]
  have hr : ((δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
      (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk : ℝ≥0) : ENNReal) =
      ↑(δ_s + ((ksLen : ℝ≥0) * δ_rlk + (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
        (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk + δ_in)) :=
    congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by ring)
  rw [hr, ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add secretInLaw _ _ ev _ fun s_in _ hs_ok => ?_).trans
    (add_le_add hs le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s_out => ?_
  simp only [bgvPackedBootstrapKeyLaw, encryptLaw_map_castPoly, pmf_norm, hcast_smul]
  refine (toOuterMeasure_scaledKskLaw_bind_le (p ^ (e + r)) rlkErrLaw (castPoly s_out)
    (castPoly s_out ^ 2) hrlk ev _
    (errRest := (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
      (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk + δ_in)
    fun rlk hrlk_ok => ?_).trans_eq (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by ring))
  refine (toOuterMeasure_piFin_activeScaledKskLaw_bind_le (p ^ (e + r)) (castPoly s_out)
    (fun j : Fin n₁ => galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s_out))
    babyErrLaws δ_baby hbaby ev _
    (errRest := (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk + δ_in)
    fun babyKeys hbaby_ok => ?_).trans_eq (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by ring))
  refine (toOuterMeasure_piFin_activeScaledKskLaw_bind_le (p ^ (e + r)) (castPoly s_out)
    (fun i : Fin n₂ => galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (castPoly s_out))
    giantErrLaws δ_giant hgiant ev _
    (errRest := (ksLen : ℝ≥0) * δ_swap + δ_bk + δ_in)
    fun giantKeys hgiant_ok => ?_).trans_eq (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by ring))
  refine (toOuterMeasure_scaledKskLaw_bind_le (p ^ (e + r)) swapErrLaw (castPoly s_out)
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s_out))
    hswap ev _ (errRest := δ_bk + δ_in) fun swapKey hswap_ok => ?_).trans_eq
    (congrArg (fun x : ℝ≥0 => (x : ENNReal)) (by ring))
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a_bk => ?_
  refine ((PMF.toOuterMeasure_bind_le_add bkErrLaw _ _ ev (δ_in : ENNReal)
    fun e_bk _ he_bk => ?_).trans
      (add_le_add hbk le_rfl)).trans_eq (hadd_eq _ _ _ (by ring))
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    ((PMF.toOuterMeasure_bind_le_add inErrLaw _ _ ev 0 fun e_in _ he_in => ?_).trans
      (add_le_add hin le_rfl)).trans_eq (by simp)
  have hnot := hgood s_in s_out rlk babyKeys giantKeys swapKey
    (encrypt (p ^ (e + r)) (castPoly s_out) a_bk e_bk (castPoly (q := p ^ (e + r)) s_in))
    a e_in (not_not.mp hs_ok)
    (cast_ksk_err hrlk_ok)
    (fun j hj => cast_ksk_err (hbaby_ok j hj))
    (fun i hi => cast_ksk_err (hgiant_ok i hi))
    (cast_ksk_err hswap_ok)
    ⟨e_bk, phase_encrypt (p ^ (e + r)) (castPoly s_out) a_bk e_bk _, not_not.mp he_bk⟩
    (not_not.mp he_in)
  simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

/-! ### 3. Guarded Seven-Tail Union Bounds, Sub-Gaussian Bounds, and Wrap-Around Failure -/

/-- Generic guarded seven-tail union bound for `bgvPackedBootstrapWithDecodeErrorGame`: all
nontrivial premises are guarded on `p ≠ 1 → e ≠ 0 →` (`p = 1` or `e = 0` collapses in `ZMod 1` to
failure probability `0`), `0 < q₀` is derived from `hmargin` via `pos_q₀_of_hmargin`, only active
rotation keys (`j.val ≠ 0` and `i.val ≠ 0`) are charged, and the single packed bootstrapping
ciphertext `bk_s` contributes `δ_bk`. -/
theorem succProbability_bgvPackedBootstrapWithDecodeErrorGame_le
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hlift : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → ∀ x : ℤ,
      (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hmod : p ≠ 1 → e ≠ 0 → q₀ ≡ q_in [MOD p ^ e]) (hcop : p ≠ 1 → e ≠ 0 → Nat.Coprime p Q)
    (hQ_len : p ≠ 1 → e ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * bgvPackedBootstrapNoiseWith degBd m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q)
    (δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs : p ≠ 1 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : p ≠ 1 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : p ≠ 1 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_baby)
    (hgiant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_giant)
    (hswap : p ≠ 1 → e ≠ 0 →
      swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_swap)
    (hbk : p ≠ 1 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bgvPackedBootstrapWithDecodeErrorGame liftPoly q_in q₀ Q hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
          (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk
      else 0 := by
  have hsub_zero : p ^ e = 1 →
      (bgvPackedBootstrapWithDecodeErrorGame liftPoly q_in q₀ Q hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
        secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
        msg).succProbability ≤ 0 := fun h1 => by
    have : Subsingleton (ZMod (p ^ e)) := by
      rw [h1]
      infer_instance
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    rw [PMF.toOuterMeasure_apply_singleton, (PMF.apply_eq_zero_iff _ true).mpr fun ht => ?_]
    · simp
    · have ht' : true ∈ _ := (PMF.mem_support_iff _ _).mpr ht
      supp_cases ht' [bgvPackedBootstrapWithDecodeErrorGame, pmf_norm] with
        ⟨_, -, _, -, _, -, _, -, hfalse⟩
      exact decide_eq_true_eq.mp hfalse.symm
        (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
  by_cases hp1 : p = 1
  · simp only [hp1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    exact hsub_zero (by rw [hp1, one_pow])
  by_cases he : e = 0
  · simp only [he, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    exact hsub_zero (by rw [he, pow_zero])
  rw [ite_eq_left ⟨hp1, he⟩]
  have hp2 : 2 ≤ p := by
    obtain ⟨k, hk⟩ := hp
    omega
  have hq₀ : 0 < q₀ := pos_q₀_of_hmargin hp2 (Nat.pos_of_ne_zero he) (hmargin hp1 he)
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.pos.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [bgvPackedBootstrapWithDecodeErrorGame, encryptLaw_map_castPoly, pmf_norm]
  refine toOuterMeasure_bgvPackedBootstrapGame_bind_le (Q := Q) (p := p) (e := e) (r := r)
    (b := b) (ksLen := ksLen) secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws
    giantErrLaws swapErrLaw bkErrLaw {true} δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk
    (hs hp1 he) (hin hp1 he) (hrlk hp1 he) (hbaby hp1 he) (hgiant hp1 he) (hswap hp1 he)
    (hbk hp1 he)
    (fun s_in s_out rlk babyKeys giantKeys swapKey bk_s a e_in =>
      decide (decrypt (p ^ e) (castPoly s_out)
        (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
          rlk babyKeys giantKeys swapKey bk_s (encrypt (p ^ e) (castPoly s_in) a e_in msg)) ≠
        msg))
    fun s_in s_out rlk babyKeys giantKeys swapKey bk_s a e_in hs_in ⟨e_rlk, hrlk_ok, he_rlk⟩
        hbaby_ok hgiant_ok ⟨e_sw, hsw_ok, he_sw⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => ?_
  obtain ⟨e_baby, hbaby_ph, he_baby⟩ := choose_active_ksk_err hbaby_ok
  obtain ⟨e_giant, hgiant_ph, he_giant⟩ :=
    choose_active_ksk_err (P := fun i : Fin n₂ => i.val ≠ 0) hgiant_ok
  have hdec := bgvPackedBootstrapWith_decrypt_eq hm hp ζ₀ hζ₀ (NeZero.pos q_in) hq₀ (hn hp1 he)
    (hlift hp1 he) (hdeg hp1 he) (hmod hp1 he) (fun _ => hcop hp1 he) (hQ_len hp1 he)
    s_in s_out hs_in rlk e_rlk (fun _ => hrlk_ok) (fun _ => he_rlk)
    babyKeys e_baby hbaby_ph he_baby
    giantKeys e_giant (fun i hi => hgiant_ph i (fun h0 => hi (by simp [h0]))) he_giant
    swapKey e_sw hsw_ok he_sw bk_s e_bk hbk_ok he_bk
    (encrypt (p ^ e) (castPoly s_in) a e_in msg)
    (centerLiftPoly msg + ((p ^ e : ℕ) : ℤ) • e_in) msg
    (phase_encrypt (p ^ e) (castPoly s_in) a e_in msg)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (abs_encrypt_phase_le msg he_in) (hmargin_of_linf hs_in (hmargin hp1 he)) (hQ hp1 he)
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Guarded seven-tail union bound for Beigel–Tarui packed SIMD BGV bootstrapping
(`bgvPackedBootstrapDecodeErrorGame`). -/
theorem succProbability_bgvPackedBootstrapDecodeErrorGame_le
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : p ≠ 1 → e ≠ 0 → p.Prime) (hpo : Odd p) (ζ₀ : ZMod p)
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hmod : p ≠ 1 → e ≠ 0 → q₀ ≡ q_in [MOD p ^ e]) (hcop : p ≠ 1 → e ≠ 0 → Nat.Coprime p Q)
    (hQ_len : p ≠ 1 → e ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 → 2 * bgvPackedBootstrapNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q)
    (δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs : p ≠ 1 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : p ≠ 1 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : p ≠ 1 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_baby)
    (hgiant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_giant)
    (hswap : p ≠ 1 → e ≠ 0 →
      swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_swap)
    (hbk : p ≠ 1 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bgvPackedBootstrapDecodeErrorGame q_in q₀ Q hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
          (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk
      else 0 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_le hm hpo ζ₀ hζ₀ hn
    (fun hp1 he ℓ _ x => BFV.eval_digitLiftPoly_modEq (hp hp1 he) ℓ x)
    (fun _ _ ℓ _ => BFV.natDegree_digitLiftPoly_le p ℓ)
    hmod hcop hQ_len secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg hmargin hQ δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk
    hs hin hrlk hbaby hgiant hswap hbk

/-- Guarded seven-tail union bound for Chen–Han packed SIMD BGV bootstrapping
(`bgvPackedBootstrapChenHanDecodeErrorGame`). -/
theorem succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_le
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : p ≠ 1 → e ≠ 0 → p.Prime) (hpo : Odd p) (ζ₀ : ZMod p)
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hmod : p ≠ 1 → e ≠ 0 → q₀ ≡ q_in [MOD p ^ e]) (hcop : p ≠ 1 → e ≠ 0 → Nat.Coprime p Q)
    (hQ_len : p ≠ 1 → e ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin : p ≠ 1 → e ≠ 0 →
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * bgvPackedBootstrapChenHanNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q)
    (δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk : ℝ≥0)
    (hs : p ≠ 1 → e ≠ 0 →
      secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : p ≠ 1 → e ≠ 0 →
      inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : p ≠ 1 → e ≠ 0 →
      rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_rlk)
    (hbaby : p ≠ 1 → e ≠ 0 → ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_baby)
    (hgiant : p ≠ 1 → e ≠ 0 → ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_giant)
    (hswap : p ≠ 1 → e ≠ 0 →
      swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ δ_swap)
    (hbk : p ≠ 1 → e ≠ 0 →
      bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bgvPackedBootstrapChenHanDecodeErrorGame q_in q₀ Q hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
      secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw
      msg).succProbability ≤
      if p ≠ 1 ∧ e ≠ 0 then
        δ_s + δ_in + (ksLen : ℝ≥0) * δ_rlk + (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * δ_baby +
          (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * δ_giant + (ksLen : ℝ≥0) * δ_swap + δ_bk
      else 0 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_le hm hpo ζ₀ hζ₀ hn
    (fun hp1 he _ _ x => eval_chenHanLiftPoly_modEq (hp hp1 he) x)
    (fun _ _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg hmargin hQ δ_s δ_in δ_rlk δ_baby δ_giant δ_swap δ_bk
    hs hin hrlk hbaby hgiant hswap hbk

/-- Generic independent sub-Gaussian tail specialization for
`bgvPackedBootstrapWithDecodeErrorGame`: allows `σ_* = 0` with no positivity condition (under Lean's
total-division convention) and guards inactive rotation keys (`j.val = 0`, `i.val = 0`) as well as
the `ZMod 1` collapse (`p = 1` or `e = 0`). -/
theorem succProbability_bgvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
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
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hlift : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → ∀ x : ℤ,
      (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : p ≠ 1 → e ≠ 0 → ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hmod : p ≠ 1 → e ≠ 0 → q₀ ≡ q_in [MOD p ^ e]) (hcop : p ≠ 1 → e ≠ 0 → Nat.Coprime p Q)
    (hQ_len : p ≠ 1 → e ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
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
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * bgvPackedBootstrapNoiseWith degBd m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q) :
    (bgvPackedBootstrapWithDecodeErrorGame liftPoly q_in q₀ Q hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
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
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_baby : ℝ) ^ 2)))) +
        (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_giant : ℝ) ^ 2)))) +
        (ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_le hm hp ζ₀ hζ₀ hn hlift hdeg
    hmod hcop hQ_len _ secretOutLaw _ _ _ _ _ _ msg hmargin hQ _ _ _ _ _ _ _
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hp1 he))
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hp1 he))
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk kskBd (hsub_rlk hp1 he))
    (fun hp1 he j hj => toOuterMeasure_polyOfCoeffLaw_le (μ_baby j) val_baby σ_baby kskBd
      (hsub_baby hp1 he j hj))
    (fun hp1 he i hi => toOuterMeasure_polyOfCoeffLaw_le (μ_giant i) val_giant σ_giant kskBd
      (hsub_giant hp1 he i hi))
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_swap val_swap σ_swap kskBd (hsub_swap hp1 he))
    (fun hp1 he => toOuterMeasure_polyOfCoeffLaw_le μ_bk val_bk σ_bk B_bk (hsub_bk hp1 he))

/-- Independent sub-Gaussian tail specialization for `bgvPackedBootstrapDecodeErrorGame`. -/
theorem succProbability_bgvPackedBootstrapDecodeErrorGame_le_of_subgaussian
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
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
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hmod : p ≠ 1 → e ≠ 0 → q₀ ≡ q_in [MOD p ^ e]) (hcop : p ≠ 1 → e ≠ 0 → Nat.Coprime p Q)
    (hQ_len : p ≠ 1 → e ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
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
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 → 2 * bgvPackedBootstrapNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q) :
    (bgvPackedBootstrapDecodeErrorGame q_in q₀ Q hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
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
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_baby : ℝ) ^ 2)))) +
        (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_giant : ℝ) ^ 2)))) +
        (ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian hm hpo ζ₀ hζ₀ hn
    (fun hp1 he ℓ _ x => BFV.eval_digitLiftPoly_modEq (hp hp1 he) ℓ x)
    (fun _ _ ℓ _ => BFV.natDegree_digitLiftPoly_le p ℓ)
    hmod hcop hQ_len μ_s val_s σ_s secretOutLaw μ_in val_in σ_in μ_rlk val_rlk σ_rlk
    μ_baby val_baby σ_baby μ_giant val_giant σ_giant μ_swap val_swap σ_swap μ_bk val_bk σ_bk
    hsub_s hsub_in hsub_rlk hsub_baby hsub_giant hsub_swap hsub_bk msg hmargin hQ

/-- Independent sub-Gaussian tail specialization for `bgvPackedBootstrapChenHanDecodeErrorGame`. -/
theorem succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_le_of_subgaussian
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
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
    (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : p ≠ 1 → e ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hmod : p ≠ 1 → e ≠ 0 → q₀ ≡ q_in [MOD p ^ e]) (hcop : p ≠ 1 → e ≠ 0 → Nat.Coprime p Q)
    (hQ_len : p ≠ 1 → e ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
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
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in : ℕ) : ℤ) +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : p ≠ 1 → e ≠ 0 →
      2 * bgvPackedBootstrapChenHanNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q) :
    (bgvPackedBootstrapChenHanDecodeErrorGame q_in q₀ Q hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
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
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
        (((n₁ - 1) * ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_baby : ℝ) ^ 2)))) +
        (((n₂ - 1) * ksLen : ℕ) : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_giant : ℝ) ^ 2)))) +
        (ksLen : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_swap : ℝ) ^ 2)))) +
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
      else 0 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian hm hpo ζ₀ hζ₀ hn
    (fun hp1 he _ _ x => eval_chenHanLiftPoly_modEq (hp hp1 he) x)
    (fun _ _ ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len μ_s val_s σ_s secretOutLaw μ_in val_in σ_in μ_rlk val_rlk σ_rlk
    μ_baby val_baby σ_baby μ_giant val_giant σ_giant μ_swap val_swap σ_swap μ_bk val_bk σ_bk
    hsub_s hsub_in hsub_rlk hsub_baby hsub_giant hsub_swap hsub_bk msg hmargin hQ

/-- Generic exact `= 1` modular wrap-around failure for `bgvPackedBootstrapWithDecodeErrorGame`:
shifting any bounded input error law by `((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))`
when `¬ p ^ e ∣ q_in` causes `bgvPackedBootstrapWith` to recover
`msg - ((q_in % p ^ e : ℕ) : ZMod (p ^ e)) • 1 ≠ msg` on every supported draw (`1 ≤ m` gives
`0 < 2 ^ m`, and `¬ p ^ e ∣ q_in` forces `e ≠ 0` and `2 ≤ p`). -/
theorem succProbability_bgvPackedBootstrapWithDecodeErrorGame_shift_eq_one
    {liftPoly : ℕ → Polynomial ℤ} {degBd : ℕ → ℕ}
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (hlift : ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ])
    (hdeg : ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b)) (hdvd : ¬ p ^ e ∣ q_in)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin :
      2 * (p ^ r : ℤ) *
        ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in + q_in % p ^ e : ℕ) : ℤ) +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvPackedBootstrapNoiseWith degBd m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := ((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))
    (bgvPackedBootstrapWithDecodeErrorGame liftPoly q_in q₀ Q hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
      secretInLaw secretOutLaw (inErrLaw.map (· + e_shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).succProbability = 1 := by
  intro e_shift
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => hdvd (by simp [h0])
  have hp2 : 2 ≤ p := by
    have := hp.pos
    by_contra hlt
    exact hdvd (by simp [show p = 1 by omega])
  have hq₀ : 0 < q₀ := pos_q₀_of_hmargin hp2 he_pos hmargin
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.pos.ne'⟩
  have hle : (bgvPackedBootstrapWithDecodeErrorGame liftPoly q_in q₀ Q hm hp ζ₀ hζ₀ e r n₁ n₂
      b ksLen secretInLaw secretOutLaw (inErrLaw.map (· + e_shift)) rlkErrLaw babyErrLaws
      giantErrLaws swapErrLaw bkErrLaw msg).toOuterMeasure {false} ≤ 0 := by
    simp only [bgvPackedBootstrapWithDecodeErrorGame, encryptLaw_map_castPoly]
    simp only [pmf_norm]
    refine (toOuterMeasure_bgvPackedBootstrapGame_bind_le (Q := Q) (p := p) (e := e) (r := r)
      (b := b) (ksLen := ksLen) secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws
      giantErrLaws swapErrLaw bkErrLaw {false} 0 0 0 0 0 0 0
      hs hin hrlk hbaby hgiant hswap hbk
      (fun s_in s_out rlk babyKeys giantKeys swapKey bk_s a e_in =>
        decide (decrypt (p ^ e) (castPoly s_out)
          (bgvPackedBootstrapWith liftPoly (q₀ := q₀) hm hp ζ₀ hζ₀ e r n₁ n₂ b ksLen
            rlk babyKeys giantKeys swapKey bk_s
            (encrypt (p ^ e) (castPoly s_in) a (e_in + e_shift) msg)) ≠ msg))
      fun s_in s_out rlk babyKeys giantKeys swapKey bk_s a e_in hs_in ⟨e_rlk, hrlk_ok, he_rlk⟩
          hbaby_ok hgiant_ok ⟨e_sw, hsw_ok, he_sw⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => ?_).trans
      (by simp)
    obtain ⟨e_baby, hbaby_ph, he_baby⟩ := choose_active_ksk_err hbaby_ok
    obtain ⟨e_giant, hgiant_ph, he_giant⟩ :=
      choose_active_ksk_err (P := fun i : Fin n₂ => i.val ≠ 0) hgiant_ok
    obtain ⟨hph, hm', hw⟩ := phase_encrypt_add_shift (castPoly (q := q_in) s_in) a e_in 1 he_in
      (fun k' => by
        rw [Negacyclic.coeffs_one]
        split_ifs <;> simp) msg
    rw [map_one] at hm'
    have hdec := bgvPackedBootstrapWith_decrypt_eq hm hp ζ₀ hζ₀ (NeZero.pos q_in) hq₀ hn
      hlift hdeg hmod (fun _ => hcop) hQ_len s_in s_out hs_in
      rlk e_rlk (fun _ => hrlk_ok) (fun _ => he_rlk)
      babyKeys e_baby hbaby_ph he_baby
      giantKeys e_giant (fun i hi => hgiant_ph i (fun h0 => hi (by simp [h0]))) he_giant
      swapKey e_sw hsw_ok he_sw bk_s e_bk hbk_ok he_bk
      (encrypt (p ^ e) (castPoly s_in) a (e_in + e_shift) msg) _
      (msg - (q_in : ZMod (p ^ e)) • 1) hph hm' hw (hmargin_of_linf hs_in hmargin) hQ
    have hne : msg - (q_in : ZMod (p ^ e)) • 1 ≠ msg :=
      sub_natSmul_ne_self_of_not_dvd msg 1 ⟨0, Nat.two_pow_pos m⟩
        (by simp only [Negacyclic.coeffs_one, ↓reduceIte]) hdvd
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec]
    exact hne
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hle

/-- Exact `= 1` modular wrap-around failure for `bgvPackedBootstrapDecodeErrorGame`. -/
theorem succProbability_bgvPackedBootstrapDecodeErrorGame_shift_eq_one
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b)) (hdvd : ¬ p ^ e ∣ q_in)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin :
      2 * (p ^ r : ℤ) *
        ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in + q_in % p ^ e : ℕ) : ℤ) +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvPackedBootstrapNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := ((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))
    (bgvPackedBootstrapDecodeErrorGame q_in q₀ Q hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
      secretInLaw secretOutLaw (inErrLaw.map (· + e_shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).succProbability = 1 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_shift_eq_one hm hpo ζ₀ hζ₀ hn
    (fun ℓ _ x => BFV.eval_digitLiftPoly_modEq hp ℓ x)
    (fun ℓ _ => BFV.natDegree_digitLiftPoly_le p ℓ)
    hmod hcop hQ_len hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg hmargin hQ hs hin hrlk hbaby hgiant hswap hbk

/-- Exact `= 1` modular wrap-around failure for `bgvPackedBootstrapChenHanDecodeErrorGame`. -/
theorem succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_shift_eq_one
    {m p q_in q₀ Q e r n₁ n₂ b ksLen B_s B_in kskBd B_bk : ℕ} [NeZero q_in] [NeZero Q]
    (hm : 1 ≤ m) (hp : p.Prime) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q)
    (hQ_len : Q ≤ 2 ^ (ksLen * b)) (hdvd : ¬ p ^ e ∣ q_in)
    (secretInLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (secretOutLaw : Negacyclic ℤ (2 ^ m) → PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m))
    (hmargin :
      2 * (p ^ r : ℤ) *
        ((2 * (q₀ : ℤ) * ((p ^ e / 2 + p ^ e * B_in + q_in % p ^ e : ℕ) : ℤ) +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (2 ^ m : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + (2 ^ m : ℤ) * B_s) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvPackedBootstrapChenHanNoise m p e r n₁ n₂ b ksLen kskBd B_bk q₀ < Q)
    (hs : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbaby : ∀ j : Fin n₁, j.val ≠ 0 →
      (babyErrLaws j).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hgiant : ∀ i : Fin n₂, i.val ≠ 0 →
      (giantErrLaws i).toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hswap : swapErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ (kskBd : ℤ)} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := ((q_in / p ^ e : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))
    (bgvPackedBootstrapChenHanDecodeErrorGame q_in q₀ Q hm hpo ζ₀ hζ₀ e r n₁ n₂ b ksLen
      secretInLaw secretOutLaw (inErrLaw.map (· + e_shift)) rlkErrLaw babyErrLaws giantErrLaws
      swapErrLaw bkErrLaw msg).succProbability = 1 :=
  succProbability_bgvPackedBootstrapWithDecodeErrorGame_shift_eq_one hm hpo ζ₀ hζ₀ hn
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len hdvd secretInLaw secretOutLaw inErrLaw rlkErrLaw babyErrLaws giantErrLaws
    swapErrLaw bkErrLaw msg hmargin hQ hs hin hrlk hbaby hgiant hswap hbk

/-! ### 4. Concrete Non-Degenerate `< 1`, `= 1`, and Boundary Witnesses -/

private noncomputable def witPackedCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun k => if ω k then 1 else -1

private theorem witPackedCoinLaw_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    witPackedCoinLaw.toOuterMeasure {p | ¬ ∀ k : Fin 2, |p.coeffs k| ≤ (B : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hp => ?_).le
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  refine not_not.mpr fun k => ?_
  simp only
  split_ifs <;> simp only [abs_one, abs_neg] <;> exact_mod_cast hB

private theorem pow_add_le_pow {a b c d : ℕ} (ha : a ≤ 2 ^ b) (hc : c ≤ 2 ^ b)
    (hd : b + 1 ≤ d) : a + c ≤ 2 ^ d :=
  (Nat.add_le_add ha hc).trans (by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hd)

private theorem div_five_le_pow {a b k : ℕ} (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ (k + 1)) :
    (a + b) / 5 ≤ 2 ^ k := by
  refine Nat.div_le_of_le_mul ((Nat.add_le_add ha hb).trans ?_)
  calc 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by
        rw [pow_succ]
        ring
    _ ≤ 5 * 2 ^ k := Nat.mul_le_mul_right _ (by decide)

private theorem two_mul_add_one_le_pow {B k : ℕ} (hB : B ≤ 2 ^ k) : 2 * B + 1 ≤ 2 ^ (k + 2) :=
  pow_add_le_pow ((Nat.mul_le_mul_left 2 hB).trans_eq (pow_succ' 2 k).symm)
    Nat.one_le_two_pow le_rfl

private theorem mul_const_add_le_pow {B k c C e : ℕ} (hB : B ≤ 2 ^ k)
    (hc : c ≤ 2 ^ e - 1) (hC : C ≤ 2 ^ k) : c * B + C ≤ 2 ^ (k + e) := by
  calc c * B + C ≤ (2 ^ e - 1) * 2 ^ k + 2 ^ k := Nat.add_le_add (Nat.mul_le_mul hc hB) hC
    _ = 2 ^ e * 2 ^ k := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]
    _ = 2 ^ (k + e) := by rw [← pow_add, add_comm]

private theorem horner_div_five_le_pow {B q₀ k c e d k' : ℕ}
    (hB : B ≤ 2 ^ k) (h54 : 54 ≤ k) (hq₀ : q₀ ≤ 125)
    (hc_eq : 2 * B * (q₀ / 2) = c * B) (hc_le : c ≤ 2 ^ e - 1)
    (hexp : k + e + (d - 1) * (k + 2) = k' + 1) (hk_le : k ≤ k') :
    (B + bgvHornerNoise 2 q₀ 125 32 530 5 B d) / 5 ≤ 2 ^ k' := by
  have hconst : 125 * 530 * 2 * (2 ^ 32 - 1) * 5 + q₀ / 2 ≤ 2 ^ 54 :=
    (Nat.add_le_add_left (Nat.div_le_div_right hq₀) _).trans (by norm_num)
  have ha : 2 * B * (q₀ / 2) + (125 * 530 * 2 * (2 ^ 32 - 1) * 5 + q₀ / 2) ≤ 2 ^ (k + e) := by
    rw [hc_eq]
    exact mul_const_add_le_pow (e := e) hB hc_le
      (hconst.trans (pow_le_pow_right₀ (by norm_num) h54))
  have hd := bgvHornerNoise_le_pow ha (two_mul_add_one_le_pow hB) d
  exact div_five_le_pow (hB.trans (pow_le_pow_right₀ (by norm_num) hk_le))
    (hd.trans_eq (congrArg (2 ^ ·) hexp))

private theorem witPacked_hQ_ok :
    2 * bgvPackedBootstrapNoise 1 5 1 2 1 1 32 530 5 5 10001 < 2 ^ 16959 - 1 := by
  let B_c2s := bgvPrimePowerLinearNoise 1 125 125 1 1 32 530 5 (bgvHomLinearPhaseNoise 2 125 125 5)
  have hBc2s : B_c2s ≤ 2 ^ 59 := by
    norm_num [B_c2s, bgvPrimePowerLinearNoise, bgvHomLinearPhaseNoise, SlotBatching.bsgsKsFactor]
  have hB1 : (B_c2s + bgvHornerNoise 2 125 125 32 530 5 B_c2s 21) / 5 ≤ 2 ^ 1285 :=
    horner_div_five_le_pow hBc2s (by decide) (by decide) (by ring) (c := 124) (e := 7) (by decide)
      (by decide) (by decide)
  let B1 := (B_c2s + bgvHornerNoise 2 125 125 32 530 5 B_c2s 21) / 5
  have hB2 : (B1 + bgvHornerNoise 2 25 125 32 530 5 B1 13) / 5 ≤ 2 ^ 16733 :=
    horner_div_five_le_pow hB1 (by decide) (by decide) (by ring) (c := 24) (e := 5) (by decide)
      (by decide) (by decide)
  let B2 := (B1 + bgvHornerNoise 2 25 125 32 530 5 B1 13) / 5
  have hBs2c : bgvPrimePowerLinearNoise 1 5 125 1 1 32 530 5 B2 ≤ 2 ^ (16733 + 4) := by
    dsimp only [bgvPrimePowerLinearNoise]
    rw [show 2 * (1 * 1 * 2 ^ 1 * (5 / 2) * B2) = 8 * B2 by ring]
    exact mul_const_add_le_pow (e := 4) hB2 (by decide)
      ((by norm_num [SlotBatching.bsgsKsFactor] :
        125 * (2 * SlotBatching.bsgsKsFactor (2 ^ 1) 1 1 (5 / 2) + 1 * 1 * 2 ^ 1 * (5 / 2)) *
          (530 * 2 ^ 1 * (2 ^ 32 - 1) * 5) ≤ 2 ^ 54).trans
        (pow_le_pow_right₀ (by norm_num) (by decide : 54 ≤ 16733)))
  dsimp only [bgvPackedBootstrapNoise, bgvPackedBootstrapNoiseWith, bgvDigitExtractNoiseWith]
  rw [show (2 : ℕ) ^ 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl, show 5 ^ 3 = 125 from rfl,
    show 5 ^ 1 = 5 from rfl, show 5 ^ 2 = 25 from rfl,
    show (2 * 3 - 1) * (5 - 1) + 1 = 21 from rfl, show (2 * 2 - 1) * (5 - 1) + 1 = 13 from rfl,
    show ((10001 : ℕ) : ZMod 5).valMinAbs.natAbs = 1 by decide, one_mul,
    show bgvHomLinearPhaseNoise 2 5 125 5 = 2750 by norm_num [bgvHomLinearPhaseNoise]]
  have hfin : 2 * (2750 + bgvPrimePowerLinearNoise 1 5 125 1 1 32 530 5 B2) ≤ 2 ^ 16739 :=
    (Nat.mul_le_mul_left 2 (pow_add_le_pow (b := 16733 + 4) (d := 16738)
      ((by decide : 2750 ≤ 2 ^ 12).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
      hBs2c (by decide))).trans_eq (by rw [← pow_succ'])
  have hlt_sub : ∀ {a b : ℕ}, a ≠ 0 → a + 1 ≤ b → 2 ^ a < 2 ^ b - 1 := fun ha hab =>
    Nat.lt_sub_of_add_lt ((Nat.add_lt_add_left (Nat.one_lt_two_pow ha) _).trans_le (by
      rw [← two_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hab))
  exact lt_of_le_of_lt hfin (hlt_sub (by decide) (by decide))

private theorem witPacked_noise_lt :
    bgvPackedBootstrapChenHanNoise 1 5 1 2 1 1 32 530 5 5 10001 <
      bgvPackedBootstrapNoise 1 5 1 2 1 1 32 530 5 5 10001 := by
  let B_c2s := bgvPrimePowerLinearNoise 1 125 125 1 1 32 530 5 (bgvHomLinearPhaseNoise 2 125 125 5)
  let B1c := (B_c2s + bgvHornerNoise 2 125 125 32 530 5 B_c2s 10) / 5
  let B1b := (B_c2s + bgvHornerNoise 2 125 125 32 530 5 B_c2s 21) / 5
  have hBc_pos : 5 ≤ B_c2s := by
    norm_num [B_c2s, bgvPrimePowerLinearNoise, bgvHomLinearPhaseNoise, SlotBatching.bsgsKsFactor]
  have hgap : ∀ B n₁ n₂ T, 5 ≤ B → 2 ≤ T → n₁ < n₂ →
      bgvHornerNoise 2 T 125 32 530 5 B n₁ + 5 ≤ bgvHornerNoise 2 T 125 32 530 5 B n₂ := by
    intro B n₁ n₂ T hB hT hlt
    have hm := bgvHornerNoise_mono (d := 2) (T := T) (T_max := 125) (b := 32) (ksLen := 530)
      (kskBd := 5) (B := B) (Nat.succ_le_of_lt hlt)
    have hge : 1 ≤ bgvHornerNoise 2 T 125 32 530 5 B n₁ := by
      cases n₁ <;> simp only [bgvHornerNoise] <;> omega
    rw [bgvHornerNoise] at hm
    have h10 :=
      Nat.mul_le_mul_right (bgvHornerNoise 2 T 125 32 530 5 B n₁) (show 10 ≤ 2 * B by omega)
    omega
  have hB1_lt : B1c < B1b := by
    have := hgap B_c2s 10 21 125 hBc_pos (by decide) (by decide)
    dsimp only [B1c, B1b]
    omega
  have hB1b_pos : 5 ≤ B1b := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    have h2 := bgvHornerNoise_mono (d := 2) (T := 125) (T_max := 125) (b := 32) (ksLen := 530)
      (kskBd := 5) (B := B_c2s) (by decide : 0 ≤ 21)
    simp only [bgvHornerNoise] at h2
    exact (by decide : 5 * 5 ≤ 5 + 125 / 2).trans (Nat.add_le_add hBc_pos h2))
  have hB2_lt : (B1c + bgvHornerNoise 2 25 125 32 530 5 B1c 6) / 5 <
      (B1b + bgvHornerNoise 2 25 125 32 530 5 B1b 13) / 5 := by
    have h1 := bgvHornerNoise_lt_of_lt (d := 2) (T := 25) (T_max := 125) (b := 32) (ksLen := 530)
      (kskBd := 5) (by decide) (by decide) hB1_lt (by decide : 0 < 6)
    have h2 := hgap B1b 6 13 25 hB1b_pos (by decide) (by decide)
    omega
  dsimp only [bgvPackedBootstrapChenHanNoise, bgvPackedBootstrapNoise,
    bgvPackedBootstrapNoiseWith, bgvDigitExtractNoiseWith, bgvPrimePowerLinearNoise]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow]
  rw [show (ZMod.valMinAbs (10001 : ZMod 5)).natAbs = 1 by decide, one_mul, one_mul]
  exact Nat.add_lt_add_left (Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hB2_lt (by decide)) (by decide)) _) _

private theorem two_pow_four_mul_add_three_mod_five (k : ℕ) : (2 ^ (4 * k + 3) : ℕ) % 5 = 3 := by
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, show 2 ^ 4 % 5 = 1 from rfl,
    one_pow, Nat.one_mod, one_mul]
  decide

private theorem witPacked_coprime_Q : Nat.Coprime 5 (2 ^ 16959 - 1) := by
  have h2 : 2 ^ 16959 % 5 = 3 := by
    have hk : 16959 = 4 * 4239 + 3 := by decide
    exact hk ▸ two_pow_four_mul_add_three_mod_five 4239
  have hmod : (2 ^ 16959 - 1) % 5 = 2 := by
    have := Nat.one_le_two_pow (n := 16959)
    omega
  exact Nat.coprime_iff_gcd_eq_one.mpr (by
    rw [Nat.gcd_rec, hmod]
    decide)

private theorem witPacked_hQ_len : 2 ^ 16959 - 1 ≤ 2 ^ (530 * 32) := by
  have hle : 16959 ≤ 530 * 32 := by decide
  exact (Nat.sub_le (2 ^ 16959) 1).trans (pow_le_pow_right₀ (by norm_num) hle)

private theorem witPacked_neZero_Q : NeZero (2 ^ 16959 - 1) :=
  ⟨Nat.ne_zero_of_lt witPacked_hQ_ok⟩

-- W1a (`< 1` sub-Gaussian self-bootstrapping at `m = 1, p = 5, ζ₀ = 2, e = 1, r = 2,`
-- `n₁ = n₂ = 1, b = 32, ksLen = 530, q_in = q₀ = 10001, Q = 2 ^ 16959 - 1`): fair `±1` coin
-- secrets/errors (`σ = 1`) achieve failure probability strictly `< 1` for BOTH Beigel–Tarui and
-- Chen–Han on non-constant `msg = ![2, 3]`, with strict noise dominance of Chen–Han.
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let msg : Negacyclic (ZMod (5 ^ 1)) 2 := Negacyclic.ofCoeffs ![2, 3]
    let P (Q : ℕ) [NeZero Q] : Prop :=
      msg.coeffs 0 ≠ msg.coeffs 1 ∧
        bgvPackedBootstrapChenHanNoise 1 5 1 2 1 1 32 530 5 5 10001 <
          bgvPackedBootstrapNoise 1 5 1 2 1 1 32 530 5 5 10001 ∧
        (bgvPackedBootstrapDecodeErrorGame 10001 10001 Q (by decide) hp 2 hζ5 1 2 1 1
          32 530 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
          (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
          witPackedCoinLaw witPackedCoinLaw msg).succProbability < 1 ∧
        (bgvPackedBootstrapChenHanDecodeErrorGame 10001 10001 Q (by decide) hp 2 hζ5 1 2
          1 1 32 530 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
          (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
          witPackedCoinLaw witPackedCoinLaw msg).succProbability < 1
    @P (2 ^ 16959 - 1) witPacked_neZero_Q := by
  intro hp hζ5 msg P
  suffices h : ∀ (Q : ℕ) [NeZero Q],
      2 * bgvPackedBootstrapNoise 1 5 1 2 1 1 32 530 5 5 10001 < Q →
      Nat.Coprime 5 Q → Q ≤ 2 ^ (530 * 32) → P Q from
    @h (2 ^ 16959 - 1) witPacked_neZero_Q witPacked_hQ_ok witPacked_coprime_Q witPacked_hQ_len
  intro Q _ hQ_ok hcop hQ_len
  have hrun (liftPoly : ℕ → Polynomial ℤ) (degBd : ℕ → ℕ)
      (hlift : ∀ ℓ, 1 < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % 5 [ZMOD (5 : ℤ) ^ ℓ])
      (hdeg : ∀ ℓ, 1 < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ)
      (hQ' : 2 * bgvPackedBootstrapNoiseWith degBd 1 5 1 2 1 1 32 530 5 5 10001 < Q) :
      (bgvPackedBootstrapWithDecodeErrorGame liftPoly 10001 10001 Q (by decide) hp 2 hζ5
        1 2 1 1 32 530 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
        (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
        witPackedCoinLaw witPackedCoinLaw msg).succProbability < 1 := by
    let c : Fin 2 → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    let v : Bool → ℤ := fun x => if x then 1 else -1
    have hsg : ∀ _ : Fin 2, HasSubgaussianMGF (fun x => (v x : ℝ)) ((1 : ℝ≥0) ^ 2)
        (PMF.uniformOfFintype Bool).toMeasure := fun _ =>
      Probability.PMF.hasSubgaussianMGF_fairBoolCoin
    have hle := succProbability_bgvPackedBootstrapWithDecodeErrorGame_le_of_subgaussian
      (q_in := 10001) (q₀ := 10001) (Q := Q) (m := 1) (p := 5) (e := 1) (r := 2) (n₁ := 1)
      (n₂ := 1) (b := 32) (ksLen := 530) (B_s := 5) (B_in := 5) (kskBd := 5) (B_bk := 5)
      (by decide) hp 2 hζ5 (fun _ _ => by decide) (fun _ _ => hlift)
      (fun _ _ => hdeg) (fun _ _ => by decide) (fun _ _ => hcop) (fun _ _ => hQ_len)
      c v 1 PMF.pure c v 1 c v 1 (fun _ => c) v 1 (fun _ => c) v 1 c v 1 c v 1
      (fun _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
      (fun _ _ _ _ => hsg) (fun _ _ _ _ => hsg) (fun _ _ => hsg) (fun _ _ => hsg)
      msg (fun _ _ => by decide) (fun _ _ => hQ')
    refine hle.trans_lt (NNReal.coe_lt_coe.mp ?_)
    have h18 := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
      (by norm_num)
    have hnn : 0 ≤ (((2 ^ 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) := by positivity
    simp only [ne_eq, (by decide : 5 ≠ 1), one_ne_zero, not_false_eq_true, and_self, ↓reduceIte,
      Nat.sub_self, zero_mul, Nat.cast_zero, add_zero, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal _ hnn]
    norm_num at h18 ⊢
    linarith
  exact ⟨by decide, witPacked_noise_lt,
    hrun (BFV.digitLiftPoly 5) (fun ℓ => (2 * ℓ - 1) * (5 - 1))
      (fun ℓ _ x => BFV.eval_digitLiftPoly_modEq (by decide) ℓ x)
      (fun ℓ _ => BFV.natDegree_digitLiftPoly_le 5 ℓ) hQ_ok,
    hrun (chenHanLiftPoly 5) (fun ℓ => (ℓ - 1) * (5 - 1) + 1)
      (fun _ _ x => eval_chenHanLiftPoly_modEq (by decide) x)
      (fun ℓ _ => natDegree_chenHanLiftPoly_le 5 ℓ)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 bgvPackedBootstrapChenHanNoise_le_beigelTarui) hQ_ok)⟩

-- W1b (`= 1` wrap-around failure with independent key-switching `s_out ← witPackedCoinLaw`):
-- exact failure probability `1` under input error shift `((10001 / 5 : ℕ) : ℤ) • 1` for BOTH
-- Beigel–Tarui and Chen–Han at the same parameters (`¬ 5 ∣ 10001`).
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let msg : Negacyclic (ZMod (5 ^ 1)) 2 := Negacyclic.ofCoeffs ![2, 3]
    let e_shift : Negacyclic ℤ 2 := ((10001 / 5 ^ 1 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    let P (Q : ℕ) [NeZero Q] : Prop :=
      msg ≠ 0 ∧
        (bgvPackedBootstrapDecodeErrorGame 10001 10001 Q (by decide) hp 2 hζ5 1 2 1 1
          32 530 witPackedCoinLaw (fun _ => witPackedCoinLaw) (witPackedCoinLaw.map (· + e_shift))
          witPackedCoinLaw (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
          witPackedCoinLaw witPackedCoinLaw msg).succProbability = 1 ∧
        (bgvPackedBootstrapChenHanDecodeErrorGame 10001 10001 Q (by decide) hp 2 hζ5 1 2
          1 1 32 530 witPackedCoinLaw (fun _ => witPackedCoinLaw)
          (witPackedCoinLaw.map (· + e_shift)) witPackedCoinLaw (fun _ => witPackedCoinLaw)
          (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw msg).succProbability = 1
    @P (2 ^ 16959 - 1) witPacked_neZero_Q := by
  intro hp hζ5 msg e_shift P
  suffices h : ∀ (Q : ℕ) [NeZero Q],
      2 * bgvPackedBootstrapNoise 1 5 1 2 1 1 32 530 5 5 10001 < Q →
      Nat.Coprime 5 Q → Q ≤ 2 ^ (530 * 32) → P Q from
    @h (2 ^ 16959 - 1) witPacked_neZero_Q witPacked_hQ_ok witPacked_coprime_Q witPacked_hQ_len
  intro Q _ hQ_ok hcop hQ_len
  have htail := witPackedCoinLaw_tail_zero (B := 5) (by decide)
  exact ⟨by decide,
    succProbability_bgvPackedBootstrapDecodeErrorGame_shift_eq_one
      (q_in := 10001) (q₀ := 10001) (Q := Q) (m := 1) (p := 5) (e := 1) (r := 2) (n₁ := 1)
      (n₂ := 1) (b := 32) (ksLen := 530) (B_s := 5) (B_in := 5) (kskBd := 5) (B_bk := 5)
      (by decide) (by decide) hp 2 hζ5 (by decide) (by decide) hcop hQ_len (by decide)
      witPackedCoinLaw (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw
      (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw
      msg (by decide) hQ_ok htail htail htail (fun _ _ => htail) (fun _ _ => htail) htail htail,
    succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_shift_eq_one
      (q_in := 10001) (q₀ := 10001) (Q := Q) (m := 1) (p := 5) (e := 1) (r := 2) (n₁ := 1)
      (n₂ := 1) (b := 32) (ksLen := 530) (B_s := 5) (B_in := 5) (kskBd := 5) (B_bk := 5)
      (by decide) (by decide) hp 2 hζ5 (by decide) (by decide) hcop hQ_len (by decide)
      witPackedCoinLaw (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw
      (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw
      msg (by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 bgvPackedBootstrapChenHanNoise_le_beigelTarui) hQ_ok)
      htail htail htail (fun _ _ => htail) (fun _ _ => htail) htail htail⟩

-- W2a (Boundary witness): `e = 0` (`p = 5`) collapses in `ZMod 1` to exact `0` with live nonzero
-- `δ_* = 1` and `n₁ = n₂ = 1` for both Beigel–Tarui and Chen–Han.
private example :
    let hp5 : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let msg0 : Negacyclic (ZMod (5 ^ 0)) 2 := 0
    (bgvPackedBootstrapDecodeErrorGame 10001 10001 1 (by decide) hp5 2 hζ5
      0 2 1 1 32 1 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
      (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
      witPackedCoinLaw witPackedCoinLaw msg0).succProbability = 0 ∧
    (bgvPackedBootstrapChenHanDecodeErrorGame 10001 10001 1 (by decide) hp5
      2 hζ5 0 2 1 1 32 1 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
      (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
      witPackedCoinLaw witPackedCoinLaw msg0).succProbability = 0 := by
  intro hp5 hζ5 msg0
  have hbt := succProbability_bgvPackedBootstrapDecodeErrorGame_le
    (q_in := 10001) (q₀ := 10001) (Q := 1) (m := 1) (p := 5) (e := 0) (r := 2) (n₁ := 1)
    (n₂ := 1) (b := 32) (ksLen := 1) (B_s := 0) (B_in := 0) (kskBd := 0) (B_bk := 0)
    (by decide) (fun _ h => (h rfl).elim) hp5 2 hζ5 (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw (fun _ => witPackedCoinLaw)
    (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw msg0
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) 1 1 1 1 1 1 1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim)
  have hch := succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_le
    (q_in := 10001) (q₀ := 10001) (Q := 1) (m := 1) (p := 5) (e := 0) (r := 2) (n₁ := 1)
    (n₂ := 1) (b := 32) (ksLen := 1) (B_s := 0) (B_in := 0) (kskBd := 0) (B_bk := 0)
    (by decide) (fun _ h => (h rfl).elim) hp5 2 hζ5 (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw (fun _ => witPackedCoinLaw)
    (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw msg0
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) 1 1 1 1 1 1 1
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim)
  exact ⟨le_antisymm (by simpa using hbt) bot_le, le_antisymm (by simpa using hch) bot_le⟩

-- W2b (Boundary witness): `p = 1, e = 1, ζ₀ = 0` (`¬ Nat.Prime 1`) collapses in `ZMod 1` to exact
-- `0` with live nonzero `δ_* = 1` and `n₁ = n₂ = 1` for both Beigel–Tarui and Chen–Han.
private example :
    let hp1 : Odd 1 := by decide
    let hζ1 : (0 : ZMod 1) ^ (2 ^ 1) = -1 := Subsingleton.elim _ _
    let msg1 : Negacyclic (ZMod (1 ^ 1)) 2 := 0
    ¬ Nat.Prime 1 ∧
      (bgvPackedBootstrapDecodeErrorGame 10001 10001 1 (by decide) hp1 0 hζ1
        1 2 1 1 32 1 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
        (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
        witPackedCoinLaw witPackedCoinLaw msg1).succProbability = 0 ∧
      (bgvPackedBootstrapChenHanDecodeErrorGame 10001 10001 1 (by decide) hp1
        0 hζ1 1 2 1 1 32 1 witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw
        (fun _ => witPackedCoinLaw) (fun _ => witPackedCoinLaw)
        witPackedCoinLaw witPackedCoinLaw msg1).succProbability = 0 := by
  intro hp1 hζ1 msg1
  have hbt := succProbability_bgvPackedBootstrapDecodeErrorGame_le
    (q_in := 10001) (q₀ := 10001) (Q := 1) (m := 1) (p := 1) (e := 1) (r := 2) (n₁ := 1)
    (n₂ := 1) (b := 32) (ksLen := 1) (B_s := 0) (B_in := 0) (kskBd := 0) (B_bk := 0)
    (by decide) (fun h _ => (h rfl).elim) hp1 0 hζ1 (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw (fun _ => witPackedCoinLaw)
    (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw msg1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) 1 1 1 1 1 1 1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim)
  have hch := succProbability_bgvPackedBootstrapChenHanDecodeErrorGame_le
    (q_in := 10001) (q₀ := 10001) (Q := 1) (m := 1) (p := 1) (e := 1) (r := 2) (n₁ := 1)
    (n₂ := 1) (b := 32) (ksLen := 1) (B_s := 0) (B_in := 0) (kskBd := 0) (B_bk := 0)
    (by decide) (fun h _ => (h rfl).elim) hp1 0 hζ1 (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    witPackedCoinLaw PMF.pure witPackedCoinLaw witPackedCoinLaw (fun _ => witPackedCoinLaw)
    (fun _ => witPackedCoinLaw) witPackedCoinLaw witPackedCoinLaw msg1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) 1 1 1 1 1 1 1
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
    (fun h _ => (h rfl).elim)
  exact ⟨by decide,
    le_antisymm (by simpa using hbt) bot_le, le_antisymm (by simpa using hch) bot_le⟩

end Cslib.Crypto.RLWE.BGV
