/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.HomomorphicDFA
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Failure Analysis for TFHE Homomorphic DFA Evaluation

Extends `CslibFrontier/Crypto/Computational/RLWE/TFHE/HomomorphicDFA.lean` with probabilistic
failure games, generic tail union bounds, independent sub-Gaussian `ℓ_∞` tail specializations, and
exact `= 1` failure theorems for both reverse-order bootstrapping-free RGSW `CMuxTree` DFA
evaluation (`rgswDFAEval`) and forward bootstrapped unbounded-length LWE DFA evaluation
(`lweDFAEval`) (background: [ChillottiGamaGeorgievaIzabachene2017],
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]):

1. **Reverse-order RGSW `CMuxTree` DFA (`rgswDFAStreamLaw`, `rgswDFAFailureGame`,
   `succProbability_rgswDFAFailureGame_le`, `succProbability_rgswDFAFailureGame_le_of_subgaussian`,
   `succProbability_rgswDFAFailureGame_eq_one_of_ne`):** samples `L` independent vectors of `k`
   RGSW bit encryptions via `Probability.PMF.piFin` and `TFHE.rgswVecLaw`, peels each layer via
   `TFHE.toOuterMeasure_rgswVec_bind_le`, and specializes to independent sub-Gaussian coefficient
   error laws via `TFHE.bkErrLawOfCoeff_tail_subgaussian_le`.
2. **Forward bootstrapped unbounded-length LWE DFA (`lweDFAFailureGame`,
   `succProbability_lweDFAFailureGame_le`, `succProbability_lweDFAFailureGame_le_of_subgaussian`,
   `succProbability_lweDFAFailureGame_shift_eq_one`):** reuses `TFHE.tfheEvalKeyLaw` and
   `TFHE.toOuterMeasure_tfheEvalKey_secret_bind_le` to charge the bootstrapping and key-switching
   key tails once across arbitrary stream length `L`, bounds independent input LWE error draws via
   `Probability.PMF.toOuterMeasure_piFin_exists_le`, and proves exact `= 1` failure against the
   true target `dfaRun step q₀ w` when a single input symbol error is shifted to another symbol
   that alters the final DFA state.

## Scope

* **Conditioning and model scope:** all secret, mask, evaluation-key error, and stream error draws
  are mutually independent, and every upper bound pushes entrywise `ℓ_∞` tail bounds through the
  deterministic envelopes of `HomomorphicDFA`. No computational hardness assumptions, concrete
  deployment parameter sets, or asymptotic runtime claims are proved.
* **Parameter constraints and guards:** both failure games carry `[NeZero d] [NeZero q]` with zero
  short-circuit branches (`succProbability_lweDFAFailureGame_le` and `_le_of_subgaussian`
  additionally carry `[NeZero A]`, while `succProbability_lweDFAFailureGame_shift_eq_one` derives
  it from `a' : Fin A` and omits the dead `if L = 0` branch in `hdec`).
  `succProbability_rgswDFAFailureGame_le` and `succProbability_rgswDFAFailureGame_eq_one_of_ne`
  guard `hq_decomp` on `L ≠ 0 → k ≠ 0 →` and `hstream` on `k ≠ 0 →` (before `∀ t : Fin L`),
  collapsing the RHS to `0` at `L = 0 ∨ k = 0` (keeping `hdec` unguarded since `2 * (q % 2) < q`
  is needed even at `L = 0`). `succProbability_rgswDFAFailureGame_le_of_subgaussian` omits the
  redundant `k ≠ 0 →` on `hsub` (since `lvl : Fin k` is empty at `k = 0`).
  `succProbability_lweDFAFailureGame_le` guards `hq_g`,
  `hq_ks`, `hmargin`, and `hksk` on `L ≠ 0 →`, `hbk` on `L ≠ 0 → n ≠ 0 →` (charging
  `if n ≠ 0 then δ_bk else 0`), and `hs_in` on `L ≠ 0 → W < n →` (since
  `BitString.weight s_in ≤ n`; `hin` is quantified directly over `∀ t : Fin L`), collapsing the RHS
  to `0` at `L = 0` while keeping `hdec` unguarded (`2 * (P_tot - 1) * (q % P_tot) < q`).
* **Exact `= 1` failure mechanisms:** `succProbability_lweDFAFailureGame_shift_eq_one` injects a
  secret-independent additive error shift into one input LWE ciphertext, reaching exact failure
  probability `1` against the true target `dfaRun step q₀ w`. For `rgswDFAFailureGame`, row `0` of
  `rgswEncrypt` multiplies the encrypted bit by `-S`, so no `S`-independent shift turns
  `rgswEncrypt S μ` into `rgswEncrypt S μ'`, whereas an `S`-independent body error `e₁` on the
  trivial initial layer (`mask = 0`, `body = out st`) triggers exact `= 1` noise-overflow failure
  against the true target (witnessed in `W1c`);
  `rgswDFAFailureGame` additionally accepts `expected : Bool`, and
  `succProbability_rgswDFAFailureGame_eq_one_of_ne` proves exact `= 1` target-mismatch failure
  whenever `accept (dfaRun step q₀ w) ≠ expected` under zero-tail errors and `hdec`.
* **Total-division convention:** sub-Gaussian specializations impose no positivity hypothesis on
  `σ_* : ℝ≥0`; at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* **Witnesses:** `W1a` gives closed `0`-binder `σ = 1` fair-coin `< 1` witnesses for both games
  on the 3-state binary divisibility-by-3 DFA (`q = 2 ^ 28`, `d = 32`, `n = 2`, `b = 1`, `ℓ = 28`,
  `B = 5`, `s_in = ![true, false]`, `W = 1 < 2`); `W1b` gives closed `= 1` witnesses for both games
  (target mismatch on `101₂` for `rgswDFAFailureGame`, single-symbol error shift `110₂ → 111₂` for
  `lweDFAFailureGame`); `W1c` gives a closed `= 1` true-target RGSW noise-overflow witness on
  `w = ![0]` (`L = 1`, `k = 1`, `q = 2 ^ 28`, `b = 1`, `ℓ = 28`) using `e₀ = 0` and an
  `S`-independent body error `e₁` of constant term `2 ^ 27` at digit `27`; `W2` checks `L = 0`,
  `k = 0`, and `W = 2 = n` (uniform `s_in`, `δ_s = 1`) boundaries collapsing to `≤ 0`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.rgswDFAStreamLaw`: product law over `L` RGSW-encrypted `k`-bit symbols
  built from `Probability.PMF.piFin` and `TFHE.rgswVecLaw`.
* `Cslib.Crypto.RLWE.TFHE.rgswDFAFailureGame`: probabilistic decoding-failure game for
  `rgswDFAEval` against target bit `expected`.
* `Cslib.Crypto.RLWE.TFHE.lweDFAFailureGame`: probabilistic decoding-failure game for `lweDFAEval`
  with shared `TFHE.tfheEvalKeyLaw` across arbitrary stream length `L`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_rgswDFAFailureGame_le`: guarded tail union bound for
  `rgswDFAFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_rgswDFAFailureGame_le_of_subgaussian`: sub-Gaussian
  specialization for `rgswDFAFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_rgswDFAFailureGame_eq_one_of_ne`: exact `= 1` failure
  for `rgswDFAFailureGame` under target mismatch and zero-tail errors.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lweDFAFailureGame_le`: guarded stream-length-independent
  key-tail union bound for `lweDFAFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lweDFAFailureGame_le_of_subgaussian`: sub-Gaussian
  specialization for `lweDFAFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lweDFAFailureGame_shift_eq_one`: exact `= 1` failure for
  `lweDFAFailureGame` under a single-symbol additive LWE error shift.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017],
  ASIACRYPT 2017, LNCS 10624, pp. 377–408.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Reverse-Order RGSW `CMuxTree` DFA Failure Bounds -/

/-- Independent stream law encrypting an `L`-symbol word `w` of `k`-bit symbols bit-by-bit as
`RGSWCiphertext d q ℓ` vectors under RLWE secret `S`. -/
@[expose] noncomputable def rgswDFAStreamLaw {d q ℓ k L : ℕ} [NeZero q] (b : ℕ)
    (S : Negacyclic (ZMod q) d) (w : Fin L → Fin (2 ^ k))
    (streamErrLaws : Fin L →
      PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d))) :
    PMF (Fin L → Fin k → RGSWCiphertext d q ℓ) :=
  Probability.PMF.piFin fun t =>
    rgswVecLaw b S (fun lvl => if (w t).val.testBit lvl.val then 1 else 0) (streamErrLaws t)

/-- Probabilistic decoding-failure game for reverse-order RGSW `CMuxTree` DFA evaluation
(`rgswDFAEval`): samples `S ← sRLWELaw` and `stream ← rgswDFAStreamLaw b S w streamErrLaws`,
decodes coefficient `0` of the final phase via `ZMod.modulusSwitch 2`, and outputs `true` iff it
disagrees with `expected`. -/
@[expose] noncomputable def rgswDFAFailureGame {numStates d q ℓ k L : ℕ} [NeZero d] [NeZero q]
    (b : ℕ) (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (accept : Fin numStates → Bool) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (streamErrLaws : Fin L →
      PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (w : Fin L → Fin (2 ^ k)) (expected : Bool) : Game := do
  let S ← sRLWELaw
  let stream ← rgswDFAStreamLaw b S w streamErrLaws
  let out : Fin numStates → ZMod q :=
    fun st => (((if accept st then 1 else 0) * (q / 2) : ℕ) : ZMod q)
  pure (decide (ZMod.modulusSwitch 2 (((rgswDFAEval b step q₀ out stream).phase S).coeffs 0) ≠
    if expected then 1 else 0))

private theorem toOuterMeasure_rgswDFAStreamLaw_bind_le {d q ℓ k L : ℕ} [NeZero q]
    (b B_rgsw : ℕ) (S : Negacyclic (ZMod q) d) (w : Fin L → Fin (2 ^ k))
    (streamErrLaws : Fin L →
      PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (δ : Fin L → ℝ≥0) (ev : Set Bool)
    (cont : (Fin L → Fin k → RGSWCiphertext d q ℓ) → PMF Bool)
    (hstream : ∀ t, (streamErrLaws t).toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ δ t)
    (hgood : ∀ stream,
      (∃ e₀ e₁ : Fin L → Fin k → Fin ℓ → Negacyclic ℤ d,
        (∀ t lvl, IsRGSW b S (if (w t).val.testBit lvl.val then 1 else 0)
          (stream t lvl) (e₀ t lvl) (e₁ t lvl)) ∧
        (∀ t lvl j i, |(e₀ t lvl j).coeffs i| ≤ B_rgsw) ∧
        (∀ t lvl j i, |(e₁ t lvl j).coeffs i| ≤ B_rgsw)) →
      (cont stream).toOuterMeasure ev ≤ 0) :
    ((rgswDFAStreamLaw b S w streamErrLaws).bind cont).toOuterMeasure ev ≤
      ((∑ t : Fin L, δ t : ℝ≥0) : ℝ≥0∞) := by
  induction L with
  | zero =>
    simp only [rgswDFAStreamLaw, Probability.PMF.piFin, PMF.pure_bind, Finset.univ_eq_empty,
      Finset.sum_empty, ENNReal.coe_zero]
    exact hgood Fin.elim0 ⟨Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0,
      fun t => t.elim0⟩
  | succ L ih =>
    simp only [rgswDFAStreamLaw, Probability.PMF.piFin, pmf_norm, Fin.sum_univ_succ]
    refine toOuterMeasure_rgswVec_bind_le b B_rgsw S
      (fun lvl => if (w 0).val.testBit lvl.val then 1 else 0) (streamErrLaws 0) (δ 0)
      (∑ t : Fin L, δ t.succ) ev _ (hstream 0) fun head ⟨e0h, e1h, hRh, h0h, h1h⟩ => ?_
    exact ih (fun t => w t.succ) (fun t => streamErrLaws t.succ) (fun t => δ t.succ)
      (fun tail => cont (Fin.cons head tail)) (fun t => hstream t.succ)
      fun tail ⟨e0t, e1t, hRt, h0t, h1t⟩ =>
        hgood (Fin.cons head tail) ⟨Fin.cons e0h e0t, Fin.cons e1h e1t,
          fun t => Fin.cases hRh hRt t,
          fun t => Fin.cases h0h h0t t,
          fun t => Fin.cases h1h h1t t⟩

private theorem toOuterMeasure_rgswDFAFailureGame_le {numStates d q ℓ k L : ℕ}
    [NeZero d] [NeZero q] (b B_rgsw : ℕ) (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (accept : Fin numStates → Bool) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (streamErrLaws : Fin L →
      PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (w : Fin L → Fin (2 ^ k)) (expected : Bool) (δ : Fin L → ℝ≥0)
    (hstream : k ≠ 0 → ∀ t, (streamErrLaws t).toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ δ t)
    (hdec : 4 * rgswDFANoiseBound L k d b ℓ B_rgsw + 2 * (q % 2) < q)
    (ev : Set Bool) (hev : decide (accept (dfaRun step q₀ w) ≠ expected) ∉ ev) :
    (rgswDFAFailureGame b step q₀ accept sRLWELaw streamErrLaws w expected).toOuterMeasure ev ≤
      ((if L ≠ 0 ∧ k ≠ 0 then ∑ t : Fin L, δ t else 0 : ℝ≥0) : ℝ≥0∞) := by
  let g : Fin numStates → ZMod 2 := fun st => if accept st then 1 else 0
  have hdec' : 2 * 2 * rgswDFANoiseBound L k d b ℓ B_rgsw + 2 * (2 - 1) * (q % 2) < q := by omega
  have hval : (fun st : Fin numStates => (((g st).val * (q / 2) : ℕ) : ZMod q)) =
      fun st => (((if accept st then 1 else 0) * (q / 2) : ℕ) : ZMod q) :=
    funext fun st => by
      dsimp only [g]
      cases accept st <;> simp [show (1 : ZMod 2).val = 1 from rfl]
  have hmod_eq (S : Negacyclic (ZMod q) d) (stream : Fin L → Fin k → RGSWCiphertext d q ℓ)
      (hgood : L ≠ 0 → k ≠ 0 → ∃ e₀ e₁ : Fin L → Fin k → Fin ℓ → Negacyclic ℤ d,
        (∀ t lvl, IsRGSW b S (if (w t).val.testBit lvl.val then 1 else 0)
          (stream t lvl) (e₀ t lvl) (e₁ t lvl)) ∧
        (∀ t lvl j i, |(e₀ t lvl j).coeffs i| ≤ B_rgsw) ∧
        (∀ t lvl j i, |(e₁ t lvl j).coeffs i| ≤ B_rgsw)) :
      decide (ZMod.modulusSwitch 2 (((rgswDFAEval b step q₀
          (fun st => (((if accept st then 1 else 0) * (q / 2) : ℕ) : ZMod q))
          stream).phase S).coeffs 0) ≠ if expected then 1 else 0) =
        decide (accept (dfaRun step q₀ w) ≠ expected) := by
    have hok := if hLk : L ≠ 0 ∧ k ≠ 0 then
        let ⟨e₀, e₁, hR, h0, h1⟩ := hgood hLk.1 hLk.2
        rgswDFAEval_decode_correct b B_rgsw hq_decomp S step q₀ g w stream e₀ e₁
          (fun _ _ => hR) (fun _ _ => h0) (fun _ _ => h1) hdec'
      else
        rgswDFAEval_decode_correct b B_rgsw hq_decomp S step q₀ g w stream
          (fun _ _ _ => 0) (fun _ _ _ => 0) (fun hL hk => (hLk ⟨hL, hk⟩).elim)
          (fun hL hk => (hLk ⟨hL, hk⟩).elim) (fun hL hk => (hLk ⟨hL, hk⟩).elim) hdec'
    rw [← hval, hok]
    dsimp only [g]
    by_cases h1 : accept (dfaRun step q₀ w) <;> by_cases h2 : expected <;> simp [h1, h2]
  simp only [rgswDFAFailureGame, pmf_norm]
  refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S => ?_
  by_cases hLk : L ≠ 0 ∧ k ≠ 0
  · rw [ite_eq_left hLk]
    exact toOuterMeasure_rgswDFAStreamLaw_bind_le b B_rgsw S w streamErrLaws δ ev _
      (hstream hLk.2) fun stream hgood => by
        rw [PMF.toOuterMeasure_pure_apply, hmod_eq S stream (fun _ _ => hgood), ite_eq_right hev]
  · rw [ite_eq_right hLk, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun stream => by
      rw [PMF.toOuterMeasure_pure_apply, hmod_eq S stream (fun hL hk => (hLk ⟨hL, hk⟩).elim),
        ite_eq_right hev]

/-- **Guarded tail union bound for `rgswDFAFailureGame`**: bounds the failure probability against
the true target `accept (dfaRun step q₀ w)` by `if L ≠ 0 ∧ k ≠ 0 then ∑ t, δ t else 0`. -/
theorem succProbability_rgswDFAFailureGame_le {numStates d q ℓ k L : ℕ}
    [NeZero d] [NeZero q] (b B_rgsw : ℕ) (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (accept : Fin numStates → Bool) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (streamErrLaws : Fin L →
      PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (w : Fin L → Fin (2 ^ k)) (δ : Fin L → ℝ≥0)
    (hstream : k ≠ 0 → ∀ t, (streamErrLaws t).toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ δ t)
    (hdec : 4 * rgswDFANoiseBound L k d b ℓ B_rgsw + 2 * (q % 2) < q) :
    (rgswDFAFailureGame b step q₀ accept sRLWELaw streamErrLaws w
        (accept (dfaRun step q₀ w))).succProbability ≤
      if L ≠ 0 ∧ k ≠ 0 then ∑ t : Fin L, δ t else 0 :=
  Game.succProbability_le_of_toOuterMeasure_true_le <|
    toOuterMeasure_rgswDFAFailureGame_le b B_rgsw hq_decomp step q₀ accept sRLWELaw streamErrLaws
      w _ δ hstream hdec {true} (by simp)

/-- Sub-Gaussian specialization for `rgswDFAFailureGame` using `bkErrLawOfCoeff_tail_subgaussian_le`
on each symbol's RGSW error coefficients (imposing no positivity hypothesis on `σ : ℝ≥0`). -/
theorem succProbability_rgswDFAFailureGame_le_of_subgaussian {numStates d q ℓ k L : ℕ}
    [NeZero d] [NeZero q] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b B_rgsw : ℕ) (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (accept : Fin numStates → Bool) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (val : Ω → ℤ) (μ : Fin L → Fin k → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ t lvl idx,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ t lvl idx).toMeasure)
    (w : Fin L → Fin (2 ^ k))
    (hdec : 4 * rgswDFANoiseBound L k d b ℓ B_rgsw + 2 * (q % 2) < q) :
    (rgswDFAFailureGame b step q₀ accept sRLWELaw (fun t => bkErrLawOfCoeff val (μ t)) w
        (accept (dfaRun step q₀ w))).succProbability ≤
      (L : ℝ≥0) * Real.toNNReal ((2 * k * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  have h := succProbability_rgswDFAFailureGame_le b B_rgsw hq_decomp step q₀ accept sRLWELaw
    (fun t => bkErrLawOfCoeff val (μ t)) w
    (fun _ => Real.toNNReal ((2 * k * ℓ * d : ℝ) *
      (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))))
    (fun _ t => bkErrLawOfCoeff_tail_subgaussian_le val (μ t) σ B_rgsw (hsub t)) hdec
  by_cases hLk : L ≠ 0 ∧ k ≠ 0
  · rw [ite_eq_left hLk] at h
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  · rw [ite_eq_right hLk] at h
    exact h.trans (by positivity)

/-- Exact `= 1` failure theorem for `rgswDFAFailureGame`: when `accept (dfaRun step q₀ w) ≠
expected`, `hdec` holds, and active stream errors stay within `B_rgsw` with zero tail probability,
the failure probability is exactly `1`. -/
theorem succProbability_rgswDFAFailureGame_eq_one_of_ne {numStates d q ℓ k L : ℕ}
    [NeZero d] [NeZero q] (b B_rgsw : ℕ) (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (accept : Fin numStates → Bool) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (streamErrLaws : Fin L →
      PMF ((Fin k → Fin ℓ → Negacyclic ℤ d) × (Fin k → Fin ℓ → Negacyclic ℤ d)))
    (w : Fin L → Fin (2 ^ k)) (expected : Bool)
    (hne : accept (dfaRun step q₀ w) ≠ expected)
    (hstream : k ≠ 0 → ∀ t, (streamErrLaws t).toOuterMeasure
      {err | ¬ ∀ lvl j i,
        |(err.1 lvl j).coeffs i| ≤ B_rgsw ∧ |(err.2 lvl j).coeffs i| ≤ B_rgsw} ≤ 0)
    (hdec : 4 * rgswDFANoiseBound L k d b ℓ B_rgsw + 2 * (q % 2) < q) :
    (rgswDFAFailureGame b step q₀ accept sRLWELaw streamErrLaws w expected).succProbability = 1 :=
  Game.succProbability_eq_one_of_toOuterMeasure_false_zero <| by
    simpa only [Finset.sum_const_zero, ite_self, ENNReal.coe_zero] using
      toOuterMeasure_rgswDFAFailureGame_le b B_rgsw hq_decomp step q₀ accept sRLWELaw
        streamErrLaws w expected (fun _ => 0) hstream hdec {false}
        (by simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hne,
          not_false_eq_true])

/-! ### 2. Forward Bootstrapped Unbounded-Length LWE DFA Failure Bounds -/

/-- Probabilistic decoding-failure game for forward bootstrapped LWE DFA evaluation (`lweDFAEval`):
samples `(s_in, S)`, uniform LWE input masks `a_in`, independent input errors `e_in` via
`Probability.PMF.piFin`, and a single shared TFHE evaluation key `ek ← tfheEvalKeyLaw`, then checks
whether `ZMod.modulusSwitch (2 * (numStates * A))` recovers `dfaRun step q₀ w`. -/
@[expose] noncomputable def lweDFAFailureGame {numStates A d q ℓ_br ℓ_ks n L : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (inErrLaws : Fin L → PMF ℤ) (w : Fin L → Fin A) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin L → Fin n → ZMod q)
  let e_in ← Probability.PMF.piFin inErrLaws
  let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
  let stream : Fin L → LWECiphertext n q := fun t =>
    lweEncrypt (binarySecret q s_in) (a_in t)
      ((((w t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_in t : ℤ) : ZMod q)
  let ct_out := lweDFAEval b_g b_ks step q₀ ek.bk ek.ksk stream
  pure (decide (ZMod.modulusSwitch (2 * (numStates * A)) (ct_out.phase (binarySecret q s_in)) ≠
    ((dfaRun step q₀ w).val : ZMod (2 * (numStates * A)))))

private theorem toOuterMeasure_lweDFAFailureGame_le {numStates A d q ℓ_br ℓ_ks n L : ℕ}
    [NeZero d] [NeZero q] [NeZero A] (b_g b_ks B_rgsw B_lweks B_sym W : ℕ)
    (hq_g : L ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : L ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (inErrLaws : Fin L → PMF ℤ) (w : Fin L → Fin A) (expected : Fin numStates)
    (δ_s δ_bk δ_ksk : ℝ≥0) (δ_in : Fin L → ℝ≥0)
    (hs_in : L ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hbk : L ≠ 0 → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : L ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hin : ∀ t, (inErrLaws t).toOuterMeasure {e | ¬ |e| ≤ (B_sym : ℤ)} ≤ δ_in t)
    (hmargin : L ≠ 0 → (2 * d : ℚ) / q *
        ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
          numStates * A : ℕ) : ℚ) +
      (1 + (W : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ)))
    (hdec :
      let P_tot := 2 * (numStates * A)
      let B := if L = 0 then 0 else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
      2 * P_tot * B + 2 * (P_tot - 1) * (q % P_tot) < q)
    (ev : Set Bool) (hev : decide (dfaRun step q₀ w ≠ expected) ∉ ev) :
    (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype (Fin L → Fin n → ZMod q)
      let e_in ← Probability.PMF.piFin inErrLaws
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      let stream : Fin L → LWECiphertext n q := fun t =>
        lweEncrypt (binarySecret q s_in) (a_in t)
          ((((w t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_in t : ℤ) : ZMod q)
      let ct_out := lweDFAEval b_g b_ks step q₀ ek.bk ek.ksk stream
      pure (decide (ZMod.modulusSwitch (2 * (numStates * A)) (ct_out.phase (binarySecret q s_in)) ≠
        ((expected.val : ZMod (2 * (numStates * A))))))).toOuterMeasure ev ≤
      ((if L = 0 then 0 else
        (if W < n then δ_s else 0) + (if n ≠ 0 then δ_bk else 0) + δ_ksk +
          ∑ t : Fin L, δ_in t : ℝ≥0) : ℝ≥0∞) := by
  have hcast_eq (st : Fin numStates) :
      ((st.val : ZMod (2 * (numStates * A))) = (expected.val : ZMod (2 * (numStates * A)))) ↔
        st = expected := ⟨fun h => Fin.ext (by
    have hlt (s : Fin numStates) := lt_of_lt_of_le s.isLt
      (by nlinarith [NeZero.pos A] : numStates ≤ 2 * (numStates * A))
    simpa [Nat.mod_eq_of_lt (hlt st), Nat.mod_eq_of_lt (hlt expected)] using congrArg ZMod.val h),
    fun h => h ▸ rfl⟩
  let streamOf (s_in : Fin n → Bool) (a_in : Fin L → Fin n → ZMod q) (e_in : Fin L → ℤ) :
      Fin L → LWECiphertext n q := fun t => lweEncrypt (binarySecret q s_in) (a_in t)
    ((((w t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_in t : ℤ) : ZMod q)
  by_cases hL : L = 0
  · subst hL
    simp only [↓reduceIte, ENNReal.coe_zero, pmf_norm]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in => PMF.toOuterMeasure_bind_le _ _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in => PMF.toOuterMeasure_bind_le _ _ _ fun e_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun ek => ?_
    have hok := lweDFAEval_decode_correct (L := 0) b_g b_ks B_rgsw B_lweks B_sym (by omega)
      (by omega) S s_in step q₀ ek.bk 0 0 (by omega) (by omega) (by omega) ek.ksk 0 (by omega)
      (by omega) w (streamOf s_in a_in e_in) e_in (by omega) (by omega) (by omega) hdec
    simp only [streamOf, PMF.toOuterMeasure_pure_apply, hok, ne_eq, hcast_eq, ite_eq_right hev,
      le_refl]
  · simp only [hL, ↓reduceIte]
    have hs' : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤
        ((if W < n then δ_s else 0 : ℝ≥0) : ℝ≥0∞) :=
      if hW : W < n then (ite_eq_left hW).symm ▸ hs_in hL hW
      else (ite_eq_right hW).symm ▸ (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support
        sInLaw (s := {s | ¬ BitString.weight s ≤ W}) fun s _ hb =>
          hb ((BitString.weight_le_length s).trans (by omega))).le
    have hbk' : bkErrLaw.toOuterMeasure {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤
        ((if n ≠ 0 then δ_bk else 0 : ℝ≥0) : ℝ≥0∞) :=
      if hn : n ≠ 0 then (ite_eq_left hn).symm ▸ hbk hL hn
      else (ite_eq_right hn).symm ▸ (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support
        bkErrLaw (s := {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧
          |(err.2 k j).coeffs i| ≤ B_rgsw}) fun _ _ hb => hb fun k => (hn k.pos.ne').elim).le
    have hin' : (Probability.PMF.piFin inErrLaws).toOuterMeasure
        {e | ¬ ∀ t, |e t| ≤ (B_sym : ℤ)} ≤ ((∑ t : Fin L, δ_in t : ℝ≥0) : ℝ≥0∞) :=
      ((Set.ext fun _ => not_forall : {e : Fin L → ℤ | ¬ ∀ t, |e t| ≤ (B_sym : ℤ)} =
          {e : Fin L → ℤ | ∃ t, e t ∈ {x : ℤ | ¬ |x| ≤ (B_sym : ℤ)}}) ▸
        Probability.PMF.toOuterMeasure_piFin_exists_le inErrLaws _).trans
        ((Finset.sum_le_sum fun t _ => hin t).trans_eq
          (map_sum (⟨⟨fun x : ℝ≥0 => (x : ℝ≥0∞), rfl⟩, fun _ _ => rfl⟩ : ℝ≥0 →+ ℝ≥0∞) _ _).symm)
    have hres := toOuterMeasure_tfheEvalKey_secret_bind_le (α_mask := Fin L → Fin n → ZMod q)
      b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw (Probability.PMF.piFin inErrLaws) bkErrLaw kskErrLaw
      {s | ¬ BitString.weight s ≤ W} {e | ¬ ∀ t, |e t| ≤ (B_sym : ℤ)}
      (if W < n then δ_s else 0) (∑ t : Fin L, δ_in t) (if n ≠ 0 then δ_bk else 0) δ_ksk ev
      (fun s_in _ a_in e_in ek => PMF.pure (decide (ZMod.modulusSwitch (2 * (numStates * A))
        ((lweDFAEval b_g b_ks step q₀ ek.bk ek.ksk (streamOf s_in a_in e_in)).phase
          (binarySecret q s_in)) ≠ (expected.val : ZMod (2 * (numStates * A))))))
      hs' hin' hbk' (hksk hL)
      fun s_in S a_in e_in ek hs_ok he_ok ⟨e₀, e₁, hbkK, h0, h1⟩ ⟨e_ksk, hkskK, hek⟩ => by
        have hWle : (BitString.weight s_in : ℚ) ≤ W := by exact_mod_cast not_not.mp hs_ok
        have hok := lweDFAEval_decode_correct b_g b_ks B_rgsw B_lweks B_sym hq_g hq_ks S s_in
          step q₀ ek.bk e₀ e₁ (fun _ => hbkK) (fun _ => h0) (fun _ => h1) ek.ksk e_ksk
          (fun _ => hkskK) (fun _ => hek) w (streamOf s_in a_in e_in) e_in
          (fun _ _ => phase_lweEncrypt _ _ _) (fun _ t => not_not.mp he_ok t)
          (fun _ => by linarith [hmargin hL]) hdec
        simp only [PMF.toOuterMeasure_pure_apply, hok, ne_eq, hcast_eq, ite_eq_right hev, le_refl]
    rw [← ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.coe_le_coe.mpr (hres.trans_eq (by ac_rfl))

/-- **Guarded stream-length-independent tail union bound for `lweDFAFailureGame`**: charges the
bootstrapping and key-switching key tails once across arbitrary stream length `L`, guarding
`hq_g`, `hq_ks`, `hmargin`, and `hksk` on `L ≠ 0 →`, `hbk` on `L ≠ 0 → n ≠ 0 →`, and `hs_in` on
`L ≠ 0 → W < n →`. -/
theorem succProbability_lweDFAFailureGame_le {numStates A d q ℓ_br ℓ_ks n L : ℕ}
    [NeZero d] [NeZero q] [NeZero A] (b_g b_ks B_rgsw B_lweks B_sym W : ℕ)
    (hq_g : L ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : L ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (inErrLaws : Fin L → PMF ℤ) (w : Fin L → Fin A)
    (δ_s δ_bk δ_ksk : ℝ≥0) (δ_in : Fin L → ℝ≥0)
    (hs_in : L ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hbk : L ≠ 0 → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : L ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hin : ∀ t, (inErrLaws t).toOuterMeasure {e | ¬ |e| ≤ (B_sym : ℤ)} ≤ δ_in t)
    (hmargin : L ≠ 0 → (2 * d : ℚ) / q *
        ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
          numStates * A : ℕ) : ℚ) +
      (1 + (W : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ)))
    (hdec :
      let P_tot := 2 * (numStates * A)
      let B := if L = 0 then 0 else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
      2 * P_tot * B + 2 * (P_tot - 1) * (q % P_tot) < q) :
    (lweDFAFailureGame b_g b_ks step q₀ sInLaw sRLWELaw bkErrLaw kskErrLaw inErrLaws
        w).succProbability ≤
      if L = 0 then 0 else
        (if W < n then δ_s else 0) + (if n ≠ 0 then δ_bk else 0) + δ_ksk +
          ∑ t : Fin L, δ_in t :=
  Game.succProbability_le_of_toOuterMeasure_true_le <|
    toOuterMeasure_lweDFAFailureGame_le b_g b_ks B_rgsw B_lweks B_sym W hq_g hq_ks step q₀
      sInLaw sRLWELaw bkErrLaw kskErrLaw inErrLaws w (dfaRun step q₀ w) δ_s δ_bk δ_ksk δ_in
      hs_in hbk hksk hin hmargin hdec {true} (by simp)

/-- Sub-Gaussian specialization for `lweDFAFailureGame` reusing
`bkErrLawOfCoeff_tail_subgaussian_le` and `kskErrLaw_tail_subgaussian_le` (imposing no positivity
hypothesis on `σ_bk`, `σ_ksk`, or `σ_in : ℝ≥0`). -/
theorem succProbability_lweDFAFailureGame_le_of_subgaussian {numStates A d q ℓ_br ℓ_ks n L : ℕ}
    [NeZero d] [NeZero q] [NeZero A] {Ω_bk Ω_ksk Ω_in : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (b_g b_ks B_rgsw B_lweks B_sym W : ℕ)
    (hq_g : L ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : L ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (hsub_bk : L ≠ 0 → ∀ k idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d × Fin ℓ_ks → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_ksk : L ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (val_in : Ω_in → ℤ) (μ_in : Fin L → PMF Ω_in) (σ_in : ℝ≥0)
    (hsub_in : ∀ t,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in t).toMeasure)
    (w : Fin L → Fin A) (δ_s : ℝ≥0)
    (hs_in : L ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hmargin : L ≠ 0 → (2 * d : ℚ) / q *
        ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
          numStates * A : ℕ) : ℚ) +
      (1 + (W : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ)))
    (hdec :
      let P_tot := 2 * (numStates * A)
      let B := if L = 0 then 0 else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
      2 * P_tot * B + 2 * (P_tot - 1) * (q % P_tot) < q) :
    (lweDFAFailureGame b_g b_ks step q₀ sInLaw sRLWELaw (bkErrLawOfCoeff val_bk μ_bk)
        ((Probability.PMF.pi μ_ksk).map fun ω j r => val_ksk (ω (j, r)))
        (fun t => (μ_in t).map val_in) w).succProbability ≤
      if L = 0 then 0 else
        (if W < n then δ_s else 0) +
          Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) +
          (L : ℝ≥0) *
            Real.toNNReal (2 * Real.exp (-((B_sym + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) := by
  have hin (t : Fin L) :
      ((μ_in t).map val_in).toOuterMeasure {e | ¬ |e| ≤ (B_sym : ℤ)} ≤
        Real.toNNReal (2 * Real.exp (-((B_sym + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) := by
    have hsub : val_in ⁻¹' {e : ℤ | ¬ |e| ≤ (B_sym : ℤ)} ⊆
        {x | ((B_sym + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} := fun x hx => by
      have : (B_sym : ℤ) < |val_in x| := lt_of_not_ge hx
      exact_mod_cast (by omega : (B_sym + 1 : ℤ) ≤ |val_in x|)
    calc ((μ_in t).map val_in).toOuterMeasure {e | ¬ |e| ≤ (B_sym : ℤ)}
        = (μ_in t).toOuterMeasure (val_in ⁻¹' {e | ¬ |e| ≤ (B_sym : ℤ)}) :=
          PMF.toOuterMeasure_map_apply val_in (μ_in t) _
      _ ≤ (μ_in t).toOuterMeasure {x | ((B_sym + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} :=
          (μ_in t).toOuterMeasure.mono hsub
      _ = ENNReal.ofReal
            ((μ_in t).toOuterMeasure {x | ((B_sym + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|}).toReal :=
          (ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)).symm
      _ ≤ Real.toNNReal (2 * Real.exp (-((B_sym + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) :=
          ENNReal.ofReal_le_ofReal (by
            simpa only [NNReal.coe_pow] using
              Probability.PMF.toOuterMeasure_abs_ge_toReal_le (μ_in t) (fun x => (val_in x : ℝ))
                (σ_in ^ 2) (Nat.cast_nonneg (B_sym + 1)) (hsub_in t))
  have h := succProbability_lweDFAFailureGame_le b_g b_ks B_rgsw B_lweks B_sym W hq_g hq_ks step q₀
    sInLaw sRLWELaw (bkErrLawOfCoeff val_bk μ_bk)
    ((Probability.PMF.pi μ_ksk).map fun ω j r => val_ksk (ω (j, r)))
    (fun t => (μ_in t).map val_in) w δ_s
    (Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
      (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))))
    (Real.toNNReal ((d * ℓ_ks : ℝ) *
      (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))))
    (fun _ => Real.toNNReal (2 * Real.exp (-((B_sym + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
    hs_in
    (fun hL _ => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk hL))
    (fun hL => kskErrLaw_tail_subgaussian_le val_ksk μ_ksk σ_ksk B_lweks (hsub_ksk hL))
    hin hmargin hdec
  by_cases hL : L = 0
  · rw [ite_eq_left hL] at h ⊢
    exact h
  · rw [ite_eq_right hL] at h ⊢
    by_cases hn : n ≠ 0
    · rw [ite_eq_left hn] at h
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    · have hn0 : n = 0 := not_not.mp hn
      rw [ite_eq_right hn] at h
      subst hn0
      simpa only [Nat.cast_zero, mul_zero, zero_mul, Real.toNNReal_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Exact `= 1` noise-shift failure theorem for `lweDFAFailureGame`: shifting the input error law
at a single index `i₀ : Fin L` by `((a' : ℤ) - (w i₀).val) * ⌊q / (2 * (numStates * A))⌋` forces
exact failure probability `1` against the true target `dfaRun step q₀ w` whenever
`dfaRun step q₀ (Function.update w i₀ a') ≠ dfaRun step q₀ w` and all error tails are `0`. -/
theorem succProbability_lweDFAFailureGame_shift_eq_one {numStates A d q ℓ_br ℓ_ks n L : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks B_rgsw B_lweks B_sym W : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (inErrLaws : Fin L → PMF ℤ) (w : Fin L → Fin A) (i₀ : Fin L) (a' : Fin A)
    (hne : dfaRun step q₀ (Function.update w i₀ a') ≠ dfaRun step q₀ w)
    (hs_in : W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ 0)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ 0)
    (hin : ∀ t, (inErrLaws t).toOuterMeasure {e | ¬ |e| ≤ (B_sym : ℤ)} ≤ 0)
    (hmargin : (2 * d : ℚ) / q *
        ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
          numStates * A : ℕ) : ℚ) +
      (1 + (W : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ)))
    (hdec :
      let P_tot := 2 * (numStates * A)
      2 * P_tot * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks +
        2 * (P_tot - 1) * (q % P_tot) < q) :
    let shift (t : Fin L) : ℤ :=
      if t = i₀ then ((a'.val : ℤ) - ((w i₀).val : ℤ)) * (q / (2 * (numStates * A)) : ℕ) else 0
    (lweDFAFailureGame b_g b_ks step q₀ sInLaw sRLWELaw bkErrLaw kskErrLaw
        (fun t => (inErrLaws t).map (shift t + ·)) w).succProbability = 1 := by
  intro shift
  have : NeZero A := ⟨a'.pos.ne'⟩
  have hshift_eq (e : Fin L → ℤ) (t : Fin L) :
      ((((w t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + (shift t + e t) : ℤ) : ZMod q) =
        ((((Function.update w i₀ a' t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) +
          e t : ℤ) : ZMod q) := by
    by_cases ht : t = i₀
    · subst ht
      simp only [shift, ↓reduceIte, Function.update_self]
      congr 1
      ring
    · simp only [shift, ht, ↓reduceIte, Function.update_of_ne ht, zero_add]
  have hgame : lweDFAFailureGame b_g b_ks step q₀ sInLaw sRLWELaw bkErrLaw kskErrLaw
      (fun t => (inErrLaws t).map (shift t + ·)) w =
    (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype (Fin L → Fin n → ZMod q)
      let e_in ← Probability.PMF.piFin inErrLaws
      let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
      let stream : Fin L → LWECiphertext n q := fun t =>
        lweEncrypt (binarySecret q s_in) (a_in t)
          ((((Function.update w i₀ a' t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) +
            e_in t : ℤ) : ZMod q)
      let ct_out := lweDFAEval b_g b_ks step q₀ ek.bk ek.ksk stream
      pure (decide (ZMod.modulusSwitch (2 * (numStates * A)) (ct_out.phase (binarySecret q s_in)) ≠
        ((dfaRun step q₀ w).val : ZMod (2 * (numStates * A)))))) := by
    simp only [lweDFAFailureGame, Probability.PMF.piFin_map, pmf_norm, hshift_eq]
  rw [hgame]
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [ite_self, add_zero, Finset.sum_const_zero, ENNReal.coe_zero] using
    toOuterMeasure_lweDFAFailureGame_le b_g b_ks B_rgsw B_lweks B_sym W (fun _ => hq_g)
      (fun _ => hq_ks) step q₀ sInLaw sRLWELaw bkErrLaw kskErrLaw inErrLaws
      (Function.update w i₀ a') (dfaRun step q₀ w) 0 0 0 (fun _ => 0)
      (fun _ => hs_in) (fun _ _ => hbk) (fun _ => hksk) hin (fun _ => hmargin)
      (by simpa only [i₀.pos.ne', ↓reduceIte] using hdec)
      {false} (by simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hne,
        not_false_eq_true])

/-! ### 3. Closed Non-Vacuous and Boundary Witnesses -/

private def dfaQ : ℕ := 2 ^ 28
private def dfaMod3Step : Fin 3 → Fin 2 → Fin 3 :=
  fun st a => ⟨(2 * st.val + a.val) % 3, by omega⟩
private def dfaMod3Accept : Fin 3 → Bool := fun st => decide (st.val = 0)
private def dfaCoin : Bool → ℤ := fun x => if x then 1 else -1

private theorem dfa_scaledTail_le (c : ℝ) (hc : 0 ≤ c) :
    (Real.toNNReal (c * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) : ℝ) ≤
      c / 131072 := by
  have hexp : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
    Real.exp_le_half_pow 18 (by norm_num)
  refine (Real.coe_toNNReal _ (by positivity)).trans_le ?_
  have h2 : 2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 131072 := by
    norm_num at hexp ⊢
    linarith
  nlinarith

private theorem dfaCoin_tail_zero :
    ((PMF.uniformOfFintype Bool).map dfaCoin).toOuterMeasure {e | ¬ |e| ≤ (1 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [PMF.mem_support_map_iff] at he
  obtain ⟨x, _, rfl⟩ := he
  exact hbad (by cases x <;> decide)

private theorem dfaBkCoin_tail_zero {d ℓ n : ℕ} :
    (bkErrLawOfCoeff dfaCoin (fun (_ : Fin n) (_ : RGSWCoeffIdx d ℓ) =>
      PMF.uniformOfFintype Bool)).toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ ((1 : ℕ) : ℤ) ∧ |(err.2 k j).coeffs i| ≤ ((1 : ℕ) : ℤ)} ≤ 0 := by
  simpa only [mul_zero, Real.toNNReal_zero, ENNReal.coe_zero] using
    bkErrLawOfCoeff_tail_le (d := d) (ℓ := ℓ) (n := n) dfaCoin
      (fun _ _ => PMF.uniformOfFintype Bool) 1 0 fun _ _ => by simp [dfaCoin]

private theorem dfaKskCoin_tail_zero :
    ((Probability.PMF.pi fun _ : Fin 32 × Fin 28 => PMF.uniformOfFintype Bool).map
      fun ω j r => dfaCoin (ω (j, r))).toOuterMeasure
      {err | ¬ ∀ j r, |err j r| ≤ ((1 : ℕ) : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  rw [PMF.mem_support_map_iff] at he
  obtain ⟨ω, _, rfl⟩ := he
  exact hbad fun j r => by
    dsimp only [dfaCoin]
    cases ω (j, r) <;> decide

-- W1a: Closed `σ = 1` fair-coin `< 1` witnesses for both `rgswDFAFailureGame` and
-- `lweDFAFailureGame` on the 3-state binary divisibility-by-3 DFA (`q = 2 ^ 28`, `d = 32`,
-- `n = 2`, `b = 1`, `ℓ = 28`, `B = 5`, `w = 110₂`, `s_in = ![true, false]`, `W = 1 < 2`).
private example :
    letI : NeZero dfaQ := ⟨by decide⟩
    let w6 : Fin 3 → Fin 2 := ![1, 1, 0]
    let rgswErr := bkErrLawOfCoeff dfaCoin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 32 28) =>
      PMF.uniformOfFintype Bool)
    let bkErr := bkErrLawOfCoeff dfaCoin (fun (_ : Fin 2) (_ : RGSWCoeffIdx 32 28) =>
      PMF.uniformOfFintype Bool)
    let kskErr := (Probability.PMF.pi fun _ : Fin 32 × Fin 28 => PMF.uniformOfFintype Bool).map
      fun ω j r => dfaCoin (ω (j, r))
    let inErr := (PMF.uniformOfFintype Bool).map dfaCoin
    (rgswDFAFailureGame (numStates := 3) (d := 32) (q := dfaQ) (ℓ := 28) (k := 1) (L := 3)
        1 dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
        (fun _ => rgswErr) w6 true).succProbability < 1 ∧
      (lweDFAFailureGame (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28) (ℓ_ks := 28)
        (n := 2) (L := 3) 1 1 dfaMod3Step ⟨0, by decide⟩ (PMF.pure ![true, false])
        (PMF.uniformOfFintype _) bkErr kskErr (fun _ => inErr) w6).succProbability < 1 := by
  intro w6 rgswErr bkErr kskErr inErr
  have : NeZero dfaQ := ⟨by decide⟩
  have hsub : HasSubgaussianMGF (fun x : Bool => (dfaCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have h1 : (rgswDFAFailureGame (numStates := 3) (d := 32) (q := dfaQ) (ℓ := 28) (k := 1) (L := 3)
      1 dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
      (fun _ => rgswErr) w6 true).succProbability < 1 := by
    have hacc : dfaMod3Accept (dfaRun dfaMod3Step ⟨0, by decide⟩ w6) = true := by decide
    have hle := succProbability_rgswDFAFailureGame_le_of_subgaussian
      (numStates := 3) (d := 32) (q := dfaQ) (ℓ := 28) (k := 1) (L := 3) 1 5
      (fun _ _ => by decide) dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
      dfaCoin (fun _ _ _ => PMF.uniformOfFintype Bool) 1 (fun _ _ _ => hsub) w6 (by decide)
    rw [hacc] at hle
    refine lt_of_le_of_lt hle ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    have ht := dfa_scaledTail_le 1792 (by norm_num)
    norm_num at ht ⊢
    linarith [max_le ht (by norm_num : (0 : ℝ) ≤ 7 / 512)]
  have h2 : (lweDFAFailureGame (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28)
      (ℓ_ks := 28) (n := 2) (L := 3) 1 1 dfaMod3Step ⟨0, by decide⟩ (PMF.pure ![true, false])
      (PMF.uniformOfFintype _) bkErr kskErr (fun _ => inErr) w6).succProbability < 1 := by
    have hs : (PMF.pure (![true, false] : Fin 2 → Bool)).toOuterMeasure
        {s | ¬ BitString.weight s ≤ 1} ≤ 0 := by
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
      simp only [Set.mem_ofPred_eq, not_not]
      decide
    have hle := succProbability_lweDFAFailureGame_le_of_subgaussian
      (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28) (ℓ_ks := 28) (n := 2) (L := 3)
      1 1 5 5 5 1 (fun _ => by decide) (fun _ => by decide) dfaMod3Step ⟨0, by decide⟩
      (PMF.pure ![true, false]) (PMF.uniformOfFintype _) dfaCoin
      (fun _ _ => PMF.uniformOfFintype Bool) 1 (fun _ _ _ => hsub) dfaCoin
      (fun _ => PMF.uniformOfFintype Bool) 1 (fun _ _ => hsub) dfaCoin
      (fun _ => PMF.uniformOfFintype Bool) 1 (fun _ => hsub) w6 0 (fun _ _ => hs)
      (fun _ => by norm_num [pbsNoiseBound, dfaQ]) (by decide)
    refine lt_of_le_of_lt hle ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    have hbkT := dfa_scaledTail_le 3584 (by norm_num)
    have hksT := dfa_scaledTail_le 896 (by norm_num)
    have hinT := dfa_scaledTail_le 1 (by norm_num)
    norm_num at hbkT hksT hinT ⊢
    linarith [max_le hbkT (by norm_num : (0 : ℝ) ≤ 7 / 256),
      max_le hksT (by norm_num : (0 : ℝ) ≤ 7 / 1024),
      max_le hinT (by norm_num : (0 : ℝ) ≤ 1 / 131072)]
  exact ⟨h1, h2⟩

-- W1b: Closed exact `= 1` witnesses for both games with `±1` coin errors (`B = 1`): target
-- mismatch (`w5 = 101₂` rejects vs `expected = true`) for `rgswDFAFailureGame`, and a
-- single-symbol error shift (`i₀ = 2, a' = 1`, `110₂ → 111₂`) for `lweDFAFailureGame`.
private example :
    letI : NeZero dfaQ := ⟨by decide⟩
    let w5 : Fin 3 → Fin 2 := ![1, 0, 1]
    let w6 : Fin 3 → Fin 2 := ![1, 1, 0]
    let shift (t : Fin 3) : ℤ :=
      if t = 2 then (((1 : Fin 2).val : ℤ) - ((w6 2).val : ℤ)) * (dfaQ / 12 : ℕ) else 0
    let rgswErr := bkErrLawOfCoeff dfaCoin (fun (_ : Fin 1) (_ : RGSWCoeffIdx 32 28) =>
      PMF.uniformOfFintype Bool)
    let bkErr := bkErrLawOfCoeff dfaCoin (fun (_ : Fin 2) (_ : RGSWCoeffIdx 32 28) =>
      PMF.uniformOfFintype Bool)
    let kskErr := (Probability.PMF.pi fun _ : Fin 32 × Fin 28 => PMF.uniformOfFintype Bool).map
      fun ω j r => dfaCoin (ω (j, r))
    let inErr := (PMF.uniformOfFintype Bool).map dfaCoin
    (rgswDFAFailureGame (numStates := 3) (d := 32) (q := dfaQ) (ℓ := 28) (k := 1) (L := 3)
        1 dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
        (fun _ => rgswErr) w5 true).succProbability = 1 ∧
      (lweDFAFailureGame (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28) (ℓ_ks := 28)
        (n := 2) (L := 3) 1 1 dfaMod3Step ⟨0, by decide⟩ (PMF.pure ![true, false])
        (PMF.uniformOfFintype _) bkErr kskErr
        (fun t => inErr.map (shift t + ·)) w6).succProbability = 1 := by
  intro w5 w6 shift rgswErr bkErr kskErr inErr
  have : NeZero dfaQ := ⟨by decide⟩
  have h1 := succProbability_rgswDFAFailureGame_eq_one_of_ne
    (numStates := 3) (d := 32) (q := dfaQ) (ℓ := 28) (k := 1) (L := 3) 1 1
    (fun _ _ => by decide) dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
    (fun _ => rgswErr) w5 true (by decide) (fun _ _ => dfaBkCoin_tail_zero) (by decide)
  have hs : (PMF.pure (![true, false] : Fin 2 → Bool)).toOuterMeasure
      {s | ¬ BitString.weight s ≤ 1} ≤ 0 := by
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
    simp only [Set.mem_ofPred_eq, not_not]
    decide
  have h2 := succProbability_lweDFAFailureGame_shift_eq_one
    (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28) (ℓ_ks := 28) (n := 2) (L := 3)
    1 1 1 1 1 1 (by decide) (by decide) dfaMod3Step ⟨0, by decide⟩ (PMF.pure ![true, false])
    (PMF.uniformOfFintype _) bkErr kskErr (fun _ => inErr) w6 2 1 (by decide)
    (fun _ => hs) dfaBkCoin_tail_zero dfaKskCoin_tail_zero (fun _ => dfaCoin_tail_zero)
    (by norm_num [pbsNoiseBound, dfaQ]) (by decide)
  exact ⟨h1, h2⟩

-- W1c: Closed `= 1` true-target RGSW noise-overflow witness (`L = 1`, `k = 1`, `w = ![0]`,
-- `q = 2 ^ 28`, `b = 1`, `ℓ = 28`): `ct₁ - ct₀` on the trivial `initLayer` has `mask = 0` and
-- `body = algebraMap (2 ^ 27)`, so `e₀ = 0` and `e₁` with constant term `2 ^ 27` at digit `27`
-- shifts coeff `0` by `2 ^ 27` for every secret `S` and mask, flipping `modulusSwitch 2` to `0`.
private example :
    letI : NeZero dfaQ := ⟨by decide⟩
    let e₀ : Fin 1 → Fin 28 → Negacyclic ℤ 32 := 0
    let e₁ : Fin 1 → Fin 28 → Negacyclic ℤ 32 := fun _ j =>
      if j.val = 27 then Negacyclic.ofCoeffs fun i => if i.val = 0 then (2 ^ 27 : ℤ) else 0
      else 0
    let w0 : Fin 1 → Fin 2 := ![0]
    (rgswDFAFailureGame (numStates := 3) (d := 32) (q := dfaQ) (ℓ := 28) (k := 1) (L := 1)
        1 dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
        (fun _ => PMF.pure (e₀, e₁)) w0
        (dfaMod3Accept (dfaRun dfaMod3Step ⟨0, by decide⟩ w0))).succProbability = 1 := by
  intro e₀ e₁ w0
  have : NeZero dfaQ := ⟨by decide⟩
  let out : Fin 3 → ZMod dfaQ :=
    fun st => (((if dfaMod3Accept st then 1 else 0) * (dfaQ / 2) : ℕ) : ZMod dfaQ)
  let ct₀ : Ciphertext 32 dfaQ := ⟨0, algebraMap (ZMod dfaQ) _ (out ⟨0, by decide⟩)⟩
  let ct₁ : Ciphertext 32 dfaQ := ⟨0, algebraMap (ZMod dfaQ) _ (out ⟨1, by decide⟩)⟩
  have hbody : (ct₁ - ct₀).body =
      algebraMap (ZMod dfaQ) (Negacyclic (ZMod dfaQ) 32) ((2 ^ 27 : ℕ) : ZMod dfaQ) := by
    simp only [ct₀, ct₁, out, Ciphertext.body_sub, ← map_sub]
    exact congrArg (algebraMap (ZMod dfaQ) (Negacyclic (ZMod dfaQ) 32)) (by decide)
  have hdecomp : polyDecomp 1 28 (ct₁ - ct₀).body ⟨27, by decide⟩ = 1 := by
    ext i
    rw [coeffs_polyDecomp, hbody, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_one]
    by_cases hi : i.val = 0
    · simp only [Fin.val_eq_zero_iff.mp hi, dfaQ]
      decide
    · simp only [hi, ↓reduceIte, ZMod.val_zero, Nat.zero_div, Nat.zero_mod, Nat.cast_zero]
  have hnoise : (rgswExtNoise 1 28 (ct₁ - ct₀) (e₀ 0) (e₁ 0)).coeffs 0 = (2 ^ 27 : ℤ) := by
    simp only [rgswExtNoise, e₀, Pi.zero_apply, dotProduct, mul_zero, Finset.sum_const_zero,
      zero_add, Negacyclic.coeffs_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem ⟨27, by decide⟩ (Finset.mem_univ _)]
    · simp only [e₁, ↓reduceIte, hdecomp, one_mul, Negacyclic.coeffs_ofCoeffs, Fin.val_zero]
    · intro j _ hj
      simp only [e₁, show j.val ≠ 27 from fun h => hj (Fin.ext h), ↓reduceIte,
        mul_zero, Negacyclic.coeffs_zero, Pi.zero_apply]
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  rw [show dfaMod3Accept (dfaRun dfaMod3Step ⟨0, by decide⟩ w0) = true by decide]
  simp only [rgswDFAFailureGame, rgswDFAStreamLaw, rgswVecLaw, Probability.PMF.piFin, pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun S =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₀ => PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => ?_
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, ↓reduceIte]
  have hstep : rgswDFAEval 1 dfaMod3Step ⟨0, by decide⟩ out
      (Fin.cons (fun lvl => rgswEncrypt 1 S (if (w0 0).val.testBit lvl.val then 1 else 0)
        (a₀ lvl) (a₁ lvl) (e₀ lvl) (e₁ lvl)) Fin.elim0) =
      rgswCMux 1 28 (rgswEncrypt 1 S 0 (a₀ 0) (a₁ 0) (e₀ 0) (e₁ 0)) ct₀ ct₁ := by
    have hg : ∀ {α : Type} (f : Fin 3 → α) (st : Fin 3), (Vector.ofFn f).get st = f st :=
      fun _ st => Vector.getElem_ofFn st.isLt
    simp only [rgswDFAEval, Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last, Nat.sub_self, hg,
      materializeCiphertext_eq, cmuxTree, show (⟨0, by decide⟩ : Fin 1) = 0 from rfl, Fin.cons_zero]
    rw [show (if (w0 0).val.testBit (0 : Fin 1).val = true then (1 : Negacyclic (ZMod dfaQ) 32)
      else 0) = 0 by decide,
      show dfaMod3Step ⟨0, by decide⟩ ⟨2 * 0, by decide⟩ = ⟨0, by decide⟩ by decide,
      show dfaMod3Step ⟨0, by decide⟩ ⟨2 * 0 + 1, by decide⟩ = ⟨1, by decide⟩ by decide]
  have h0 : ((rgswCMux 1 28 (rgswEncrypt 1 S 0 (a₀ 0) (a₁ 0) (e₀ 0) (e₁ 0)) ct₀ ct₁).phase
      S).coeffs 0 = 0 := by
    rw [phase_rgswCMux 1 28 (by decide) S 0 _ (e₀ 0) (e₁ 0) (isRGSW_rgswEncrypt 1 S 0 _ _ _ _)
      ct₀ ct₁]
    simp only [sub_zero, one_mul, zero_mul, add_zero, Negacyclic.coeffs_add, Pi.add_apply,
      castPoly, coeffs_mapPoly, hnoise, ct₀, Ciphertext.phase, Negacyclic.coeffs_algebraMap,
      Fin.val_zero, ↓reduceIte, Int.coe_castRingHom, out]
    exact by decide
  rw [show (fun st : Fin 3 => (((if dfaMod3Accept st then 1 else 0) * (dfaQ / 2) : ℕ) : ZMod dfaQ))
    = out from rfl, hstep, h0, show ZMod.modulusSwitch 2 (0 : ZMod dfaQ) = 0 from by
      simpa using ZMod.modulusSwitch_intCast (q := dfaQ) (p := 2) (by decide) 0]
  decide

-- W2: Closed boundary witnesses exercising `L = 0` (`q = 2` for `rgswDFAFailureGame`, `q = 12`
-- for `lweDFAFailureGame`), `k = 0` (`q = 2`), and `W = 2 = n` (uniform `s_in`, `δ_s = 1` dropped).
private example :
    letI : NeZero dfaQ := ⟨by decide⟩
    let step₀ : Fin 3 → Fin (2 ^ 0) → Fin 3 := fun st _ => st
    let e₀ := PMF.pure ((Fin.elim0, Fin.elim0) :
      (Fin 0 → Fin 0 → Negacyclic ℤ 32) × (Fin 0 → Fin 0 → Negacyclic ℤ 32))
    let bkErr := bkErrLawOfCoeff dfaCoin (fun (_ : Fin 2) (_ : RGSWCoeffIdx 32 28) =>
      PMF.uniformOfFintype Bool)
    let kskErr := (Probability.PMF.pi fun _ : Fin 32 × Fin 28 => PMF.uniformOfFintype Bool).map
      fun ω j r => dfaCoin (ω (j, r))
    let inErr := (PMF.uniformOfFintype Bool).map dfaCoin
    (rgswDFAFailureGame (numStates := 3) (d := 32) (q := 2) (ℓ := 0) (k := 1) (L := 0)
        0 dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
        Fin.elim0 Fin.elim0 true).succProbability ≤ 0 ∧
      (rgswDFAFailureGame (numStates := 3) (d := 32) (q := 2) (ℓ := 0) (k := 0) (L := 2)
        0 step₀ ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
        (fun _ => e₀) (fun _ => ⟨0, by decide⟩) true).succProbability ≤ 0 ∧
      (lweDFAFailureGame (numStates := 3) (A := 2) (d := 32) (q := 12) (ℓ_br := 0) (ℓ_ks := 0)
        (n := 2) (L := 0) 0 0 dfaMod3Step ⟨0, by decide⟩ (PMF.uniformOfFintype _)
        (PMF.uniformOfFintype _)
        (PMF.pure ((fun _ => Fin.elim0, fun _ => Fin.elim0) :
          (Fin 2 → Fin 0 → Negacyclic ℤ 32) × (Fin 2 → Fin 0 → Negacyclic ℤ 32)))
        (PMF.pure fun _ => Fin.elim0) Fin.elim0 Fin.elim0).succProbability ≤ 0 ∧
      (lweDFAFailureGame (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28) (ℓ_ks := 28)
        (n := 2) (L := 3) 1 1 dfaMod3Step ⟨0, by decide⟩ (PMF.uniformOfFintype _)
        (PMF.uniformOfFintype _) bkErr kskErr (fun _ => inErr) ![1, 1, 0]).succProbability ≤ 0 := by
  intro step₀ e₀ bkErr kskErr inErr
  have : NeZero dfaQ := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := succProbability_rgswDFAFailureGame_le
      (numStates := 3) (d := 32) (q := 2) (ℓ := 0) (k := 1) (L := 0) 0 0
      (fun h _ => (h rfl).elim) dfaMod3Step ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
      Fin.elim0 Fin.elim0 (fun _ => 1) (fun _ t => t.elim0) (by decide)
    rw [show dfaMod3Accept (dfaRun dfaMod3Step ⟨0, by decide⟩ Fin.elim0) = true by decide] at h
    simpa using h
  · have h := succProbability_rgswDFAFailureGame_le
      (numStates := 3) (d := 32) (q := 2) (ℓ := 0) (k := 0) (L := 2) 0 0
      (fun _ h => (h rfl).elim) step₀ ⟨0, by decide⟩ dfaMod3Accept (PMF.uniformOfFintype _)
      (fun _ => e₀) (fun _ => ⟨0, by decide⟩) (fun _ => 1) (fun h => (h rfl).elim) (by decide)
    rw [show dfaMod3Accept (dfaRun step₀ ⟨0, by decide⟩ (fun _ : Fin 2 => ⟨0, by decide⟩)) =
      true by decide] at h
    simpa using h
  · simpa using succProbability_lweDFAFailureGame_le
      (numStates := 3) (A := 2) (d := 32) (q := 12) (ℓ_br := 0) (ℓ_ks := 0) (n := 2) (L := 0)
      0 0 0 0 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) dfaMod3Step ⟨0, by decide⟩
      (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) _ _ Fin.elim0 Fin.elim0 1 1 1 (fun _ => 1)
      (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h => (h rfl).elim)
      (fun t => t.elim0) (fun h => (h rfl).elim) (by decide)
  · simpa using succProbability_lweDFAFailureGame_le
      (numStates := 3) (A := 2) (d := 32) (q := dfaQ) (ℓ_br := 28) (ℓ_ks := 28) (n := 2) (L := 3)
      1 1 1 1 1 2 (fun _ => by decide) (fun _ => by decide) dfaMod3Step ⟨0, by decide⟩
      (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) bkErr kskErr (fun _ => inErr) ![1, 1, 0]
      1 0 0 (fun _ => 0) (fun _ h => absurd h (by decide)) (fun _ _ => dfaBkCoin_tail_zero)
      (fun _ => dfaKskCoin_tail_zero) (fun _ => dfaCoin_tail_zero)
      (fun _ => by norm_num [pbsNoiseBound, dfaQ]) (by decide)

end Cslib.Crypto.RLWE.TFHE
