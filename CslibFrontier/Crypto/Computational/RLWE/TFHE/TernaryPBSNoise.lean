/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.TernaryPBS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games for TFHE Ternary-Secret Parallel GINX PBS

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.TernaryPBS`, defining the probabilistic
decoding-error game, five-tail union bound, independent sub-Gaussian key-tail specialization, and
exact `= 1` half-modulus shift failure theorem for parallel GINX ternary-secret programmable
bootstrapping `ternaryPBS` over arbitrary moduli `q > 0` (including even and power-of-two moduli;
no `Odd q` requirement) (background: [GamaIzabacheneNguyenXie2016],
[ChillottiGamaGeorgievaIzabachene2016], [MicciancioPolyakov2021], [GentrySahaiWaters2013],
[Hoeffding1963], [Vershynin2018]):

1. **Ternary PBS decoding-error game (`ternaryPBSDecodeErrorGame`)**: samples an integer LWE
   secret `s ← sInLaw`, RLWE secret `S ← sRLWELaw`, uniform mask `a_in`, input error
   `e_in ← inErrLaw`, positive and negative RGSW bootstrapping-key vectors `bkPos` and `bkNeg`
   via `rgswVecLaw` (encrypting `decide (s i = 1)` and `decide (s i = -1)`), and key-switching
   key `ksk` via `lweKskLaw`; encrypts `m.val * (q / (2 * d)) + e_in`, runs `ternaryPBS`, and
   checks whether `ZMod.modulusSwitch p` fails to recover `outMsg`.
2. **Union bound (`succProbability_ternaryPBSDecodeErrorGame_le`)**: bounds failure by
   `δ_s + δ_in + δ_bkPos + δ_bkNeg + if n ≠ 0 then δ_ksk else 0` when `p ≠ 1` and exactly `0`
   when `p = 1`, guarding `hq_g`, `hq_ks`, and `hksk` on `n ≠ 0 →` and keeping the game free of
   `PMF.pure false` short-circuits.
3. **Sub-Gaussian specialization (`succProbability_ternaryPBSDecodeErrorGame_le_of_subgaussian`)**:
   specializes `bkPos`, `bkNeg`, and `ksk` error laws to independent finite-support sub-Gaussian
   coefficient distributions (`bkErrLawOfCoeff` and coordinate-product `ksk`) with unguarded
   variance proxies `σ_p, σ_n, σ_ks : ℝ≥0`.
4. **Exact `= 1` shift failure (`succProbability_ternaryPBSDecodeErrorGame_shift_eq_one`)**:
   under the support, LUT, flatness, and strict noise-budget premises, shifting any
   `B_in`-supported input error law by `⌊q / 2⌋` forces decoding failure with probability `1`
   whenever `p ∣ q` and `outMsg ≠ -outMsg` (works for even and power-of-two `q`).

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `ternaryPBS_decode_correct`
  through `toOuterMeasure_rgswVec_bind_le` (applied separately to `bkPos` and `bkNeg`),
  `toOuterMeasure_lweKskLaw_bind_le`, and `exists_abs_scaled_div_sub_le` from
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/Noise.lean`, reusing
  `bkErrLawOfCoeff_tail_subgaussian_le` and `kskErrLaw_tail_subgaussian_le` from
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/SubGaussian.lean`.
* **Boundary behavior:** `ternaryPBSDecodeErrorGame` requires `[NeZero d] [NeZero q]` (inherited
  from `ternaryPBS`) and never short-circuits to `PMF.pure false` (including at `n = 0`). The two
  upper-bound theorems add `[NeZero p]` and guard all modulus/key/LUT/input/tail/sub-Gaussian
  premises on `p ≠ 1 →`; all three theorems further guard `hq_g`, `hq_ks`, `hksk`, `hsub_ks`, and
  `hksk_supp` on `n ≠ 0 →` (dropping `δ_ksk` / `d * ℓ_ks` at `n = 0`, matching
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/TernaryPBS.lean`). The shift failure theorem omits
  `[NeZero p]` and derives `p ≠ 0` from `hpq : p ∣ q`. In `hbudget`, `q = 1` is already excluded
  when `p ≠ 1`.
* **Variance-proxy convention:** `succProbability_ternaryPBSDecodeErrorGame_le_of_subgaussian`
  imposes no positivity premise on `σ_p, σ_n, σ_ks : ℝ≥0`; at `σ = 0`, Lean's division yields
  `-t ^ 2 / 0 = 0`, reducing each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* **Contrast with `CslibFrontier/Crypto/Computational/RLWE/TFHE/Noise.lean`:** `pbsDecodeErrorGame`
  uses a single RGSW bootstrapping-key vector for binary secrets with Hamming weight bounded by `n`,
  whereas `ternaryPBSDecodeErrorGame` samples paired positive/negative RGSW vectors (`2 * n` RGSW
  ciphertexts) for ternary secrets with explicit `IsTernarySecret s ∧ ternaryWeight s ≤ W` tail.
* All `Game` definitions are `noncomputable`. Computational hardness assumptions, circular
  security, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.ternaryPBSDecodeErrorGame`: probabilistic decoding-error game for
  `ternaryPBS` with paired positive/negative RGSW bootstrapping keys.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_ternaryPBSDecodeErrorGame_le`: five-tail union bound
  on `ternaryPBSDecodeErrorGame` (`0` at `p = 1`; `hq_g`, `hq_ks`, `hksk` guarded on `n ≠ 0 →`,
  dropping `δ_ksk` at `n = 0`).
* `Cslib.Crypto.RLWE.TFHE.succProbability_ternaryPBSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization with unguarded `σ_p, σ_n, σ_ks : ℝ≥0`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_ternaryPBSDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure under a `⌊q / 2⌋` input error shift when `p ∣ q` and `outMsg ≠ -outMsg`.

## References

Background references only.

* [N. Gama, M. Izabachène, P. Q. Nguyen, and X. Xie, *Structural Lattice Reduction: Generalized
  Worst-Case to Average-Case Reductions and Homomorphic
  Cryptosystems*][GamaIzabacheneNguyenXie2016], EUROCRYPT 2016, Part II, LNCS 9666, pp. 528–558,
  Springer, 2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], WAHC 2021, pp. 17–28, ACM, 2021.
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
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Five-Tail Helper for Paired Ternary Bootstrapping Keys -/

private theorem toOuterMeasure_ternaryGame_bind_le {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (bkPosErrLaw bkNegErrLaw :
      PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (badS : Set (Fin n → ℤ)) (badIn : Set ℤ)
    (δ_s δ_in δ_bkPos δ_bkNeg δ_ksk : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → ℤ) → Negacyclic (ZMod q) d → (Fin n → ZMod q) → ℤ →
      TernaryBootKey d q ℓ n → LWEKeySwitchKey d n q ℓ_ks → PMF Bool)
    (hs : sInLaw.toOuterMeasure badS ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbkP : bkPosErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bkPos)
    (hbkN : bkNegErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bkNeg)
    (hksk : n ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s S a_in e_in bk ksk, s ∉ badS → e_in ∉ badIn →
      (∃ eP0 eP1 eN0 eN1 : Fin n → Fin ℓ → Negacyclic ℤ d,
        IsTernaryBootKey b_g S s bk eP0 eP1 eN0 eN1 ∧
        (∀ i j r, |(eP0 i j).coeffs r| ≤ B_rgsw) ∧
        (∀ i j r, |(eP1 i j).coeffs r| ≤ B_rgsw) ∧
        (∀ i j r, |(eN0 i j).coeffs r| ≤ B_rgsw) ∧
        (∀ i j r, |(eN1 i j).coeffs r| ≤ B_rgsw)) →
      (n ≠ 0 → ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (ternarySecret q s) S.coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (cont s S a_in e_in bk ksk).toOuterMeasure ev ≤ 0) :
    ((do
      let s ← sInLaw
      let S ← sRLWELaw
      let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
      let e_in ← inErrLaw
      let bkPos ← rgswVecLaw b_g S (fun i => if decide (s i = 1) then 1 else 0) bkPosErrLaw
      let bkNeg ← rgswVecLaw b_g S (fun i => if decide (s i = -1) then 1 else 0) bkNegErrLaw
      let ksk ← lweKskLaw b_ks (ternarySecret q s) S.coeffs kskErrLaw
      cont s S a_in e_in ⟨bkPos, bkNeg⟩ ksk).toOuterMeasure ev).toNNReal ≤
      δ_s + δ_in + δ_bkPos + δ_bkNeg + if n ≠ 0 then δ_ksk else 0 := by
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  by_cases hn : n = 0
  · rw [ite_eq_right (not_not.mpr hn), add_zero]
    simp only [ENNReal.coe_add, lweKskLaw, bind_assoc, pure_bind]
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badS ev
        ((δ_in : ℝ≥0∞) + δ_bkPos + δ_bkNeg) fun s _ hs_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev
        ((δ_bkPos : ℝ≥0∞) + δ_bkNeg) fun e_in _ he_in =>
        (toOuterMeasure_rgswVec_bind_le b_g B_rgsw S (fun i => if decide (s i = 1) then 1 else 0)
          bkPosErrLaw δ_bkPos δ_bkNeg ev _ hbkP
          fun bkPos ⟨eP0, eP1, hP, hP0, hP1⟩ =>
            (toOuterMeasure_rgswVec_bind_le b_g B_rgsw S
              (fun i => if decide (s i = -1) then 1 else 0)
              bkNegErrLaw δ_bkNeg 0 ev _ hbkN
              fun bkNeg ⟨eN0, eN1, hN, hN0, hN1⟩ =>
                PMF.toOuterMeasure_bind_le _ _ _ fun a_ksk =>
                PMF.toOuterMeasure_bind_le _ _ _ fun e_ksk =>
                  hgood s S a_in e_in ⟨bkPos, bkNeg⟩ _ hs_in he_in
                    ⟨eP0, eP1, eN0, eN1, ⟨hP, hN⟩, hP0, hP1, hN0, hN1⟩
                    fun h => absurd hn h).trans_eq (by simp)).trans_eq
          (by simp)).trans
        ((add_le_add hin le_rfl).trans_eq (by simp [add_assoc]))).trans
      ((add_le_add hs le_rfl).trans_eq (by simp [add_assoc]))
  · rw [ite_eq_left hn]
    simp only [ENNReal.coe_add]
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ badS ev
        ((δ_in : ℝ≥0∞) + δ_bkPos + δ_bkNeg + δ_ksk) fun s _ hs_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev
        ((δ_bkPos : ℝ≥0∞) + δ_bkNeg + δ_ksk) fun e_in _ he_in =>
        (toOuterMeasure_rgswVec_bind_le b_g B_rgsw S (fun i => if decide (s i = 1) then 1 else 0)
          bkPosErrLaw δ_bkPos (δ_bkNeg + δ_ksk) ev _ hbkP
          fun bkPos ⟨eP0, eP1, hP, hP0, hP1⟩ =>
            toOuterMeasure_rgswVec_bind_le b_g B_rgsw S
              (fun i => if decide (s i = -1) then 1 else 0)
              bkNegErrLaw δ_bkNeg δ_ksk ev _ hbkN
              fun bkNeg ⟨eN0, eN1, hN, hN0, hN1⟩ =>
                toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (ternarySecret q s) S.coeffs kskErrLaw
                  δ_ksk ev _ (hksk hn) fun ksk hksk_ek =>
                    hgood s S a_in e_in ⟨bkPos, bkNeg⟩ ksk hs_in he_in
                      ⟨eP0, eP1, eN0, eN1, ⟨hP, hN⟩, hP0, hP1, hN0, hN1⟩ fun _ => hksk_ek).trans_eq
          (by simp [add_assoc])).trans
        ((add_le_add hin le_rfl).trans_eq (by simp [add_assoc]))).trans
      ((add_le_add hs le_rfl).trans_eq (by simp [add_assoc]))

/-! ### 2. Ternary-Secret Parallel GINX Decoding-Error Game and Bounds -/

/-- Probabilistic decoding-error game for parallel GINX ternary-secret TFHE bootstrapping
(`ternaryPBS`): samples integer secret `s ← sInLaw`, RLWE secret `S ← sRLWELaw`, uniform mask
`a_in`, input error `e_in ← inErrLaw`, paired positive/negative RGSW bootstrapping-key vectors
`bkPos` and `bkNeg` via `rgswVecLaw`, and key-switching key `ksk` via `lweKskLaw`; runs
`ternaryPBS` and checks whether `ZMod.modulusSwitch p` fails to recover `outMsg`. -/
@[expose] noncomputable def ternaryPBSDecodeErrorGame {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkPosErrLaw bkNegErrLaw :
      PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let bkPos ← rgswVecLaw b_g S (fun i => if decide (s i = 1) then 1 else 0) bkPosErrLaw
  let bkNeg ← rgswVecLaw b_g S (fun i => if decide (s i = -1) then 1 else 0) bkNegErrLaw
  let ksk ← lweKskLaw b_ks (ternarySecret q s) S.coeffs kskErrLaw
  let ct_in := lweEncrypt (ternarySecret q s) a_in
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := ternaryPBS b_g b_ks ⟨bkPos, bkNeg⟩ ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (ternarySecret q s)) ≠ outMsg))

/-- Five-tail union bound on `ternaryPBSDecodeErrorGame`: collapses to `0` at `p = 1`, guards all
premises on `p ≠ 1 →`, and guards `hq_g`, `hq_ks`, and `hksk` on `n ≠ 0 →` (dropping `δ_ksk` at
`n = 0`). -/
theorem succProbability_ternaryPBSDecodeErrorGame_le {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (bkPosErrLaw bkNegErrLaw :
      PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (δ_s δ_in δ_bkPos δ_bkNeg δ_ksk : ℝ≥0)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hf : p ≠ 1 → IsNegacyclicLUT d q f)
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 →
      2 * p * ternaryPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 →
      sInLaw.toOuterMeasure {s | ¬ (IsTernarySecret s ∧ ternaryWeight s ≤ W)} ≤ δ_s)
    (hin : p ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbkP : p ≠ 1 → bkPosErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bkPos)
    (hbkN : p ≠ 1 → bkNegErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bkNeg)
    (hksk : p ≠ 1 → n ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (ternaryPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkPosErrLaw bkNegErrLaw
      kskErrLaw f m outMsg).succProbability ≤
      if p ≠ 1 then δ_s + δ_in + δ_bkPos + δ_bkNeg + if n ≠ 0 then δ_ksk else 0 else 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    have hgame : ternaryPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkPosErrLaw
        bkNegErrLaw kskErrLaw f m outMsg = PMF.pure false := by
      unfold ternaryPBSDecodeErrorGame
      have hf1 : ∀ x y : ZMod 1, decide (x ≠ y) = false :=
        fun x y => decide_eq_false fun h => h (Subsingleton.elim x y)
      simp only [hf1]
      ext b
      simp [PMF.pure_apply]
    simp [hgame, Game.succProbability, PMF.pure_apply]
  · rw [ite_eq_left hp1]
    change ((ternaryPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkPosErrLaw bkNegErrLaw
      kskErrLaw f m outMsg) true).toNNReal ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton]
    unfold ternaryPBSDecodeErrorGame
    refine toOuterMeasure_ternaryGame_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
      bkPosErrLaw bkNegErrLaw kskErrLaw {s | ¬ (IsTernarySecret s ∧ ternaryWeight s ≤ W)}
      {e | ¬ |e| ≤ (B_in : ℤ)} δ_s δ_in δ_bkPos δ_bkNeg δ_ksk {true}
      (fun s _ a_in e_in bk ksk =>
        let ct_in := lweEncrypt (ternarySecret q s) a_in
          (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
        pure (decide (ZMod.modulusSwitch p
          ((ternaryPBS b_g b_ks bk ksk f ct_in).phase (ternarySecret q s)) ≠ outMsg)))
      (hs hp1) (hin hp1) (hbkP hp1) (hbkN hp1) (hksk hp1)
      fun s S a_in e_in bk ksk hs_in he_in ⟨eP0, eP1, eN0, eN1, hbk_ek, hP0, hP1, hN0, hN1⟩
        hksk_opt => ?_
    obtain ⟨hst, hwt⟩ := not_not.mp hs_in
    let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
      if hn : n ≠ 0 then (hksk_opt hn).choose else fun _ _ => 0
    let ct_in := lweEncrypt (ternarySecret q s) a_in
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
    let μ_q : ℤ := (m.val : ℤ) * (q / (2 * d) : ℕ) + e_in
    let tol : ℚ := 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q
    have hdec := ternaryPBS_decode_correct b_g b_ks B_rgsw B_lweks (fun _ => hq_g hp1)
      (fun _ => hq_ks hp1) S s (fun _ => hst) bk eP0 eP1 eN0 eN1 (fun _ => hbk_ek)
      (fun _ => ⟨hP0, hP1, hN0, hN1⟩) ksk e_ksk
      (fun _ hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.1)
      (fun _ hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.2) f
      (fun _ => hf hp1) ct_in m μ_q tol outMsg
      (fun _ => phase_lweEncrypt _ _ _)
      (fun _ => by
        simpa only [μ_q, tol, Nat.cast_mul, Nat.cast_ofNat] using
          exists_abs_scaled_div_sub_le (d := d) (q := q) m (by exact_mod_cast not_not.mp he_in))
      (fun _ δ hδ => hflat hp1 δ (hδ.trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hwt)) (by norm_num)))))
      (fun _ => hfm hp1) (fun _ => hbudget hp1)
    dsimp only [ct_in] at hdec
    dsimp only
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, hdec, ne_eq, not_true_eq_false,
      ↓reduceIte, le_refl]

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_ternaryPBSDecodeErrorGame_le` for paired positive/negative RGSW bootstrapping
keys (`2 * n` RGSW ciphertexts total) and key-switching key errors, with unguarded variance
proxies `σ_p, σ_n, σ_ks : ℝ≥0`. -/
theorem succProbability_ternaryPBSDecodeErrorGame_le_of_subgaussian
    {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    {Ω_p Ω_n Ω_ks : Type*}
    [Fintype Ω_p] [MeasurableSpace Ω_p] [MeasurableSingletonClass Ω_p]
    [Fintype Ω_n] [MeasurableSpace Ω_n] [MeasurableSingletonClass Ω_n]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (val_p : Ω_p → ℤ) (μ_p : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_p) (σ_p : ℝ≥0)
    (val_n : Ω_n → ℤ) (μ_n : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_n) (σ_n : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (δ_s δ_in : ℝ≥0)
    (hsub_p : p ≠ 1 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_p x : ℝ)) (σ_p ^ 2) (μ_p i idx).toMeasure)
    (hsub_n : p ≠ 1 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_n x : ℝ)) (σ_n ^ 2) (μ_n i idx).toMeasure)
    (hsub_ks : p ≠ 1 → n ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hq_ks : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hf : p ≠ 1 → IsNegacyclicLUT d q f)
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 →
      2 * p * ternaryPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 →
      sInLaw.toOuterMeasure {s | ¬ (IsTernarySecret s ∧ ternaryWeight s ≤ W)} ≤ δ_s)
    (hin : p ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (ternaryPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_p μ_p) (bkErrLawOfCoeff val_n μ_n)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) f m outMsg).succProbability ≤
      if p ≠ 1 then
        δ_s + δ_in +
          Real.toNNReal ((2 * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_p : ℝ) ^ 2)))) +
          Real.toNNReal ((2 * n * ℓ * d : ℝ) *
            (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_n : ℝ) ^ 2)))) +
          if n ≠ 0 then
            Real.toNNReal ((d * ℓ_ks : ℝ) *
              (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
          else 0
      else 0 :=
  succProbability_ternaryPBSDecodeErrorGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaw _ _ _ f m outMsg δ_s δ_in _ _ _ hq_g hq_ks hf hflat hfm hbudget hs hin
    (fun hp => bkErrLawOfCoeff_tail_subgaussian_le val_p μ_p σ_p B_rgsw (hsub_p hp))
    (fun hp => bkErrLawOfCoeff_tail_subgaussian_le val_n μ_n σ_n B_rgsw (hsub_n hp))
    (fun hp hn => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks hp hn))

/-- Exact `= 1` failure of `ternaryPBSDecodeErrorGame` under a half-modulus input error shift
`⌊q / 2⌋`: works for arbitrary `q` (including even and power-of-two moduli) whenever `p ∣ q` and
`outMsg ≠ -outMsg` (`hq_g`, `hq_ks`, and `hksk_supp` guarded on `n ≠ 0 →`). -/
theorem succProbability_ternaryPBSDecodeErrorGame_shift_eq_one {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkPosErrLaw bkNegErrLaw :
      PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hpq : p ∣ q) (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : ∀ s ∈ sInLaw.support, IsTernarySecret s ∧ ternaryWeight s ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbkP_supp : ∀ err ∈ bkPosErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hbkN_supp : ∀ err ∈ bkNegErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hksk_supp : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
          (d : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget : 2 * p * ternaryPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks < q) :
    (ternaryPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw (errLaw.map (· + ((q / 2 : ℕ) : ℤ)))
      bkPosErrLaw bkNegErrLaw kskErrLaw f m outMsg).succProbability = 1 := by
  have : NeZero p := ⟨fun hp => NeZero.ne q (zero_dvd_iff.mp (hp ▸ hpq))⟩
  let g := ternaryPBSDecodeErrorGame b_g b_ks sInLaw sRLWELaw
    (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkPosErrLaw bkNegErrLaw kskErrLaw f m outMsg
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 := by
    refine (toOuterMeasure_ternaryGame_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkPosErrLaw bkNegErrLaw kskErrLaw
      {s | ¬ (IsTernarySecret s ∧ ternaryWeight s ≤ W)}
      {e | ¬ |e - ((q / 2 : ℕ) : ℤ)| ≤ (B_in : ℤ)} (0 : ℝ≥0) 0 0 0 0 {false}
      (fun s _ a_in e_in bk ksk =>
        let ct_in := lweEncrypt (ternarySecret q s) a_in
          (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
        pure (decide (ZMod.modulusSwitch p
          ((ternaryPBS b_g b_ks bk ksk f ct_in).phase (ternarySecret q s)) ≠ outMsg)))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs_supp)
      (ThresholdFHE.toOuterMeasure_shift_le_zero errLaw ((q / 2 : ℕ) : ℤ) he_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbkP_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbkN_supp)
      (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hn))
      fun s S a_in e_in bk ksk hs he ⟨eP0, eP1, eN0, eN1, hbk_ek, hP0, hP1, hN0, hN1⟩
        hksk_opt => ?_).trans (by simp)
    obtain ⟨hst, hwt⟩ := not_not.mp hs
    let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
      if hn : n ≠ 0 then (hksk_opt hn).choose else fun _ _ => 0
    let e₀ : ℤ := e_in - ((q / 2 : ℕ) : ℤ)
    let ct_in := lweEncrypt (ternarySecret q s) a_in
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
    let μ_q : ℤ := (m.val : ℤ) * (q / (2 * d) : ℕ) + (e₀ + ((q / 2 : ℕ) : ℤ))
    let tol : ℚ := (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
      (d : ℚ) * ((q % 2 : ℕ) : ℚ)) / q
    obtain ⟨e_out, hph, hbd⟩ := ternaryPBS_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s hst
      bk eP0 eP1 eN0 eN1 hbk_ek ⟨hP0, hP1, hN0, hN1⟩ ksk e_ksk
      (fun hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.1)
      (fun hn => by simpa only [e_ksk, dite_eq_left hn] using (hksk_opt hn).choose_spec.2)
      f hf ct_in
      (m + (d : ZMod (2 * d))) μ_q tol
      (by dsimp only [ct_in, μ_q]
          rw [show e_in = e₀ + ((q / 2 : ℕ) : ℤ) from (sub_add_cancel _ _).symm, phase_lweEncrypt])
      (by simpa only [μ_q, tol, Nat.cast_mul, Nat.cast_ofNat] using
        exists_halfModulus_scaled_le (d := d) (q := q) m (not_not.mp he))
      (fun δ hδ => by
        rw [add_right_comm, hf, hf, hflat δ (hδ.trans (add_le_add le_rfl
          (div_le_div_of_nonneg_right
            (add_le_add le_rfl (Nat.cast_le.mpr hwt)) (by norm_num))))])
    have hneg : ZMod.modulusSwitch p
        ((ternaryPBS b_g b_ks bk ksk f ct_in).phase (ternarySecret q s)) = -outMsg := by
      rw [hph, hf m, hfm]
      exact modulusSwitch_neg_scaled_add_eq outMsg hbd
        (by simpa [Nat.mod_eq_zero_of_dvd hpq] using hbudget)
    dsimp only [ct_in] at hneg
    dsimp only
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (by
        rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hneg]
        exact hne.symm)]
  have htop : g.toOuterMeasure {false} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply_singleton]
    exact g.apply_ne_top _
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (ENNReal.coe_toNNReal htop).symm.trans_le (ENNReal.coe_le_coe.mpr hnn)

/-! ### 3. Closed Witnesses -/

private def witTpSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witTpSign_le (b : Bool) : |witTpSign b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def witTpBitLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witTpSign

private noncomputable def witTpTernaryLaw : PMF (Fin 3 → ℤ) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![1, -1, 0] else ![-1, 1, 0]

private noncomputable def witTpPolyLaw : PMF (Negacyclic (ZMod (2 ^ 17)) 8) :=
  (PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map fun ω =>
    castPoly (Negacyclic.ofCoeffs fun r => witTpSign (ω r))

private noncomputable def witTpBKLaw :=
  bkErrLawOfCoeff (n := 3) (d := 8) (ℓ := 9) witTpSign (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witTpKSKLaw : PMF (Fin 8 → Fin 9 → ℤ) :=
  (PMF.pi fun _ : Fin 8 × Fin 9 => PMF.uniformOfFintype Bool).map fun ω j r => witTpSign (ω (j, r))

private def witTpLUT : ZMod (2 * 8) → ZMod (2 ^ 17) :=
  fun x =>
    ((if x.val < 8 then (1 : ℤ) else -1) : ZMod (2 ^ 17)) * ((2 ^ 17 / 4 : ℕ) : ZMod (2 ^ 17))

private theorem witTpTernary_supp {s : Fin 3 → ℤ} (h : s ∈ witTpTernaryLaw.support) :
    IsTernarySecret s ∧ ternaryWeight s ≤ 2 := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases b
  · exact ⟨fun i => by fin_cases i <;> decide, by decide⟩
  · exact ⟨fun i => by fin_cases i <;> decide, by decide⟩

private theorem witTpBit_bd {e : ℤ} (h : e ∈ witTpBitLaw.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witTpSign_le b

private theorem witTpBK_bd {err} (h : err ∈ witTpBKLaw.support) (i : Fin 3) (j : Fin 9)
    (r : Fin 8) : |(err.1 i j).coeffs r| ≤ (1 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨abs_witTpSign_le _, abs_witTpSign_le _⟩

private theorem witTpKSK_bd {err} (h : err ∈ witTpKSKLaw.support) (j : Fin 8) (r : Fin 9) :
    |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact abs_witTpSign_le _

private theorem witTpLUT_flat {tol : ℚ} (htol : tol < 3) {δ : ℤ} (hδ : |(δ : ℚ)| ≤ tol) :
    witTpLUT (12 + (δ : ZMod (2 * 8))) = witTpLUT 12 := by
  have h1 : (-3 : ℚ) < δ ∧ (δ : ℚ) < 3 :=
    ⟨by linarith [(abs_le.mp hδ).1], by linarith [(abs_le.mp hδ).2]⟩
  have h2 : δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 ∨ δ = 2 := by
    have : (-3 : ℤ) < δ ∧ δ < 3 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem witTp_tail_lt_one :
    Real.toNNReal ((2 * (3 : ℕ) * (9 : ℕ) * (8 : ℕ) : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal ((2 * (3 : ℕ) * (9 : ℕ) * (8 : ℕ) : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((8 : ℕ) * (9 : ℕ) : ℝ) *
        (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have hexp : Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 11 :=
    Real.exp_le_half_pow 11 (by norm_num)
  have hcoe (c : ℝ) (hc : 0 ≤ c) :
      ((Real.toNNReal (c * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2)))) : ℝ≥0) : ℝ) =
      c * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2))) :=
    Real.coe_toNNReal _ (mul_nonneg hc (mul_nonneg (by norm_num) (Real.exp_nonneg _)))
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    hcoe _ (by norm_num), hcoe _ (by norm_num)]
  have htot : (936 : ℝ) * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2))) ≤
      936 * (2 * (1 / 2 : ℝ) ^ 11) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one] using hexp) (by norm_num)) (by norm_num)
  have hcomb :
      (2 * (3 : ℕ) * (9 : ℕ) * (8 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2))) +
        (2 * (3 : ℕ) * (9 : ℕ) * (8 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2))) +
        ((8 : ℕ) * (9 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2))) =
        (936 : ℝ) * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * 1 ^ 2))) := by
    ring
  have hnum : (936 : ℝ) * (2 * (1 / 2 : ℝ) ^ 11) < 1 := by norm_num
  exact (hcomb.trans_le htot).trans_lt hnum

-- Witness W1: mixed ternary secrets `![1, -1, 0]` / `![-1, 1, 0]` (`ternaryWeight = 2`),
-- power-of-two modulus `q = 2 ^ 17` (`¬ Odd q`), `d = 8, n = 3, p = 4, b_g = b_ks = 2`, `ℓ = 9`,
-- proving BOTH `< 1` sub-Gaussian bound and exact `= 1` half-modulus shift failure.
private example :
    ¬ Odd (2 ^ 17) ∧
    (ternaryPBSDecodeErrorGame 2 2 witTpTernaryLaw witTpPolyLaw witTpBitLaw
      witTpBKLaw witTpBKLaw witTpKSKLaw witTpLUT 12 (3 : ZMod 4)).succProbability < 1 ∧
    (ternaryPBSDecodeErrorGame 2 2 witTpTernaryLaw witTpPolyLaw
      (witTpBitLaw.map (· + ((2 ^ 17 / 2 : ℕ) : ℤ)))
      witTpBKLaw witTpBKLaw witTpKSKLaw witTpLUT 12 (3 : ZMod 4)).succProbability = 1 := by
  have hs0 : witTpTernaryLaw.toOuterMeasure
      {s | ¬ (IsTernarySecret s ∧ ternaryWeight s ≤ 2)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witTpTernary_supp)
  have hin0 : witTpBitLaw.toOuterMeasure {e | ¬ |e| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (fun _ => witTpBit_bd)
  have hneg : IsNegacyclicLUT 8 (2 ^ 17) witTpLUT := by
    dsimp only [IsNegacyclicLUT]
    decide
  refine ⟨fun ⟨t, ht⟩ => by omega, ?_, ?_⟩
  · have hle := succProbability_ternaryPBSDecodeErrorGame_le_of_subgaussian
      (d := 8) (q := 2 ^ 17) (ℓ := 9) (ℓ_ks := 9) (n := 3) (p := 4)
      2 2 2 1 4 4 witTpTernaryLaw witTpPolyLaw witTpBitLaw
      witTpSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      witTpSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      witTpSign (fun _ => PMF.uniformOfFintype Bool) 1
      witTpLUT 12 (3 : ZMod 4) 0 0
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => by decide) (fun _ _ => by decide) (fun _ => hneg)
      (fun _ _ hδ => witTpLUT_flat
        (by norm_num [show (12 : ZMod (2 * 8)).val = 12 by decide]) hδ)
      (fun _ => by decide) (fun _ => by decide) (fun _ => hs0) (fun _ => hin0)
    rw [ite_eq_left (by decide), ite_eq_left (by decide : (3 : ℕ) ≠ 0), zero_add, zero_add] at hle
    exact hle.trans_lt witTp_tail_lt_one
  · exact succProbability_ternaryPBSDecodeErrorGame_shift_eq_one
      (d := 8) (q := 2 ^ 17) (ℓ := 9) (ℓ_ks := 9) (n := 3) (p := 4)
      2 2 2 1 1 1 witTpTernaryLaw witTpPolyLaw witTpBitLaw witTpBKLaw witTpBKLaw witTpKSKLaw
      (by decide) (fun _ => by decide) (fun _ => by decide)
      (fun _ => witTpTernary_supp) (fun _ => witTpBit_bd) (fun _ => witTpBK_bd)
      (fun _ => witTpBK_bd) (fun _ _ => witTpKSK_bd) witTpLUT hneg 12 (3 : ZMod 4) (by decide)
      (by decide) (fun _ hδ => witTpLUT_flat
        (by norm_num [show (12 : ZMod (2 * 8)).val = 12 by decide]) hδ)
      (by decide)

-- Witness W2: boundary cases — `p = 1` at `q = 1` with unbounded laws, `n = 0` with
-- `b_g = ℓ = b_ks = ℓ_ks = 0` (`hq_g`, `hq_ks`, `hksk` unused), and an active `p = 4, n = 3`
-- instantiation of the unguarded `σ_p = σ_n = σ_ks = 0` sub-Gaussian premises via
-- `HasSubgaussianMGF.fun_zero` (the resulting `2 * exp 0 = 2` upper bound `1872` exceeds `1`).
private example (sIn₁ : PMF (Fin 3 → ℤ)) (sRLWE₁ : PMF (Negacyclic (ZMod 1) 8)) (eIn₁ : PMF ℤ)
    (bk₁ : PMF ((Fin 3 → Fin 0 → Negacyclic ℤ 8) × (Fin 3 → Fin 0 → Negacyclic ℤ 8)))
    (ksk₁ : PMF (Fin 8 → Fin 0 → ℤ)) (sRLWE₀ : PMF (Negacyclic (ZMod (2 ^ 17)) 8))
    (bk₀ : PMF ((Fin 0 → Fin 0 → Negacyclic ℤ 8) × (Fin 0 → Fin 0 → Negacyclic ℤ 8)))
    (ksk₀ : PMF (Fin 8 → Fin 0 → ℤ)) :
    (ternaryPBSDecodeErrorGame 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ bk₁ ksk₁ (fun _ => 0) 0
      (0 : ZMod 1)).succProbability = 0 ∧
    (ternaryPBSDecodeErrorGame 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ bk₀
      ksk₀ witTpLUT 12 (3 : ZMod 4)).succProbability = 0 ∧
    (ternaryPBSDecodeErrorGame 2 2 witTpTernaryLaw witTpPolyLaw witTpBitLaw
      (bkErrLawOfCoeff (ℓ := 9) (fun _ : Unit => (0 : ℤ)) (fun _ _ => PMF.pure ()))
      (bkErrLawOfCoeff (ℓ := 9) (fun _ : Unit => (0 : ℤ)) (fun _ _ => PMF.pure ()))
      ((PMF.pi fun _ : Fin 8 × Fin 9 => PMF.pure ()).map
        fun _ (_ : Fin 8) (_ : Fin 9) => (0 : ℤ))
      witTpLUT 12 (3 : ZMod 4)).succProbability ≤
      Real.toNNReal ((2 * (3 : ℕ) * (9 : ℕ) * (8 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * (3 : ℕ) * (9 : ℕ) * (8 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) +
        Real.toNNReal (((8 : ℕ) * (9 : ℕ) : ℝ) *
          (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) := by
  have hp1 := succProbability_ternaryPBSDecodeErrorGame_le (d := 8) (q := 1) (ℓ := 0) (ℓ_ks := 0)
    (n := 3) (p := 1) 0 0 0 0 0 0 sIn₁ sRLWE₁ eIn₁ bk₁ bk₁ ksk₁ (fun _ => 0) 0 (0 : ZMod 1)
    0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hn0 := succProbability_ternaryPBSDecodeErrorGame_le (d := 8) (q := 2 ^ 17) (ℓ := 0)
    (ℓ_ks := 0) (n := 0) (p := 4) 0 0 0 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0)
    bk₀ bk₀ ksk₀ witTpLUT 12 (3 : ZMod 4) 0 0 0 0 0
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ => by
      dsimp only [IsNegacyclicLUT]
      decide)
    (fun _ δ hδ => witTpLUT_flat (by norm_num [show (12 : ZMod (2 * 8)).val = 12 by decide]) hδ)
    (fun _ => by decide) (fun _ => by decide)
    (fun _ => by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [show IsTernarySecret (Fin.elim0 : Fin 0 → ℤ) from fun i => i.elim0,
        show ternaryWeight (Fin.elim0 : Fin 0 → ℤ) = 0 by decide])
    (fun _ => by simp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ _ i => i.elim0)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ _ i => i.elim0)
    (fun _ h => absurd rfl h)
  have hσ0 := succProbability_ternaryPBSDecodeErrorGame_le_of_subgaussian
    (d := 8) (q := 2 ^ 17) (ℓ := 9) (ℓ_ks := 9) (n := 3) (p := 4)
    2 2 2 1 4 4 witTpTernaryLaw witTpPolyLaw witTpBitLaw
    (fun _ : Unit => (0 : ℤ)) (fun _ _ => PMF.pure ()) 0
    (fun _ : Unit => (0 : ℤ)) (fun _ _ => PMF.pure ()) 0
    (fun _ : Unit => (0 : ℤ)) (fun _ => PMF.pure ()) 0
    witTpLUT 12 (3 : ZMod 4) 0 0
    (fun _ _ _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using HasSubgaussianMGF.fun_zero)
    (fun _ _ _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using HasSubgaussianMGF.fun_zero)
    (fun _ _ _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using HasSubgaussianMGF.fun_zero)
    (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ => by
      dsimp only [IsNegacyclicLUT]
      decide)
    (fun _ _ hδ => witTpLUT_flat (by norm_num [show (12 : ZMod (2 * 8)).val = 12 by decide]) hδ)
    (fun _ => by decide) (fun _ => by decide)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => witTpTernary_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => witTpBit_bd)
  exact ⟨le_antisymm (by simpa using hp1) zero_le, le_antisymm (by simpa using hn0) zero_le,
    by simpa using hσ0⟩

end Cslib.Crypto.RLWE.TFHE
