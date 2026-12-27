/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.MatMul
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for Multi-Key Packed CKKS Matrix Multiplication

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/MatMul.lean` with a probabilistic
1-round smudged approximate decoding-error game, tail union bound, independent sub-Gaussian
exponential tail corollary, and exact `= 1` polynomial input-noise-shift sharpness theorem for
depth-3 `n`-party multi-key packed CKKS square matrix multiplication (`mkMatMul`) (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [CheonKimKimSong2017], [Hoeffding1963],
[JiangKimLauterSong2018], [Vershynin2018]):

1. **Active nonzero rotation-key law (`mkMatMulRotKeysLaw`)**: samples `n`-party rotation-key
   tables via `MultiKey.mkAutKeysLaw` in
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`
   under `Probability.PMF.pi` strictly on nonzero active offsets
   `δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)` with `δ.val ≠ 0`, padding all off-support and
   zero-offset entries with a caller-supplied `dummy` table (empty at `r = 0` and `r = 1`).
2. **Decoding-error game (`mkMatMulCKKSDecodeErrorGame`)**: short-circuits to `PMF.pure false`
   only when `m = 0` (empty slot index `Fin 0`); otherwise samples integer secrets `s`, auxiliary
   randomness `r_aux`, uniform CRS vectors `(a, a')`, `η = 1` relinearization keys via
   `MultiKey.mkRelinKeysLaw`, active nonzero rotation-key tables at levels `ℓ + 3` and `ℓ + 2`,
   two fresh uniform-mask encryptions of `A` and `B` at level `ℓ + 3`, and `n` independent
   `PMF.iid` smudging polynomials from `ThresholdFHE.polyUniformPMF (2 ^ m) B_sm`, returning `true`
   iff some entry `(i, j)` of `mkCKKSDecrypt` deviates from `(A * B) i j` by strictly more than
   `ε_out`.
3. **Tail union bound, sub-Gaussian specialization, and shift sharpness
   (`succProbability_mkMatMulCKKSDecodeErrorGame_{le,le_of_subgaussian,shift_eq_one}`)**:
   reuses `mkMatMul_phase_and_error_le`, `mkCKKSDecrypt_matMul_error_le`,
   `toOuterMeasure_mkAutKeyTable_bad_le`, `toOuterMeasure_mkSingleEnc_bind_le`,
   `CKKS.toOuterMeasure_embed_poly_le`, `CKKS.toOuterMeasure_shift_embed_bind_le`, and
   `CKKS.norm_sub_triangle_of_lt`.

## Scope

* Reuses `MultiKey.mkAutKeysLaw`, `MultiKey.mkRelinKeysLaw`, `MultiKey.isMKRelinKey_of_kskEncrypt`,
  `MultiKey.toOuterMeasure_mkAutKeyTable_bad_le`, `MultiKey.mem_support_iid_polyUniform` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`,
  `RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le` / `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`,
  `CKKS.embedInt_encode_shift_sub_le`, `CKKS.toOuterMeasure_embed_poly_le`,
  `CKKS.toOuterMeasure_shift_embed_bind_le`, `CKKS.norm_sub_triangle_of_lt`
  from `CslibFrontier/Crypto/Computational/RLWE/CKKS/RelinWindowNoise.lean`,
  `ThresholdFHE.{toOuterMeasure_bind_tail_le,toOuterMeasure_bad_le_zero_of_supp}` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Noise.lean`, and `Real.exp_le_half_pow`
  from `CslibFrontier/Foundations/Analysis/SpecialFunctions/ExpBounds.lean`.
* `mkMatMulCKKSDecodeErrorGame` short-circuits to `PMF.pure false` solely on `m = 0` (`Fin 0`
  empty slot set) — never on `n = 0` or `r = 1`, where `mkMatMul` executes faithfully and input
  errors can still shift the decoded matrix. Because `mkRotStep` skips key switching at offset `0`,
  `mkMatMulRotKeysLaw` samples zero rotation keys at `r = 1` (`m = 1`).
* Secret, diagonal-bound, and input-error sub-Gaussian premises are guarded sharply on
  `m ≠ 0 →` (and `n ≠ 0 →` for secrets and `hdiags_bd`). Auxiliary-randomness and
  relinearization-key premises are guarded on `m ≠ 0 → n ≠ 0 → P.q (ℓ + 1) ≠ 1 →` on `_le` (and
  omitted on `_le_of_subgaussian` and `_shift_eq_one`, where `0 ≤ E_A, E_B` and `hnowrap` force
  `P.q (ℓ + 1) ≠ 1`), while rotation-key premises are guarded sharply on
  `m ≠ 0 → n ≠ 0 → P.q (ℓ + 3) ≠ 1 →` / `P.q (ℓ + 2) ≠ 1 →`: when a level modulus equals `1`,
  `ZMod 1` is a `Subsingleton` so those key and randomness laws are inert even when `P.ksLen _ ≠ 0`
  (conversely, `P.q k ≠ 1` implies `P.ksLen k ≠ 0` via `P.q_le_gadget`).
  `hM_A`, `hM_B`, `hM_AB`, and the outer-measure input bounds `hA`, `hB` need no `m ≠ 0 →` guard
  (vacuous when `m = 0`), while `hdiags`, `hnowrap`, `hbudget`, and `hA`/`hB` remain live at
  `n = 0` whenever `m ≠ 0`.
* `succProbability_mkMatMulCKKSDecodeErrorGame_shift_eq_one` shifts `aErrLaw` by any integer
  polynomial `shift : Negacyclic ℤ (2 ^ m)` (deriving `0 < r` and `1 ≤ m` from `i₀ : Fin r` and
  allowing `n = 0`), forcing failure probability `1` whenever `(A' * B) i₀ j₀` separates from
  `(A * B) i₀ j₀` beyond `ε_out + (E_C + 2 ^ m * n * B_sm) / P.Δ ℓ`.
* Sub-Gaussian corollaries require no positivity guards on any `σ_* : ℝ≥0`: at `σ = 0`, Lean's
  real division yields `-(B + 1) ^ 2 / 0 = 0`, giving the valid trivial tail `2 * exp 0 = 2`.
* All `PMF`-valued laws and `Game`s are `noncomputable`. Computational RLWE/CRS security, adaptive
  `IND-CPA^D`, RNS decompositions, rectangular/zero-padded packing, and runtime certificates are out
  of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkMatMulRotKeysLaw`: active-nonzero-offset `n`-party rotation-key
  sampling law on `castDiags hr (sigmaDiags r ∪ tauDiags r)` filtered to `δ.val ≠ 0`.
* `Cslib.Crypto.RLWE.MultiKey.mkMatMulCKKSDecodeErrorGame`: 1-round smudged approximate
  decoding-error `Game` for depth-3 multi-key packed CKKS matrix multiplication (`mkMatMul`).

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkMatMulCKKSDecodeErrorGame_le`: guarded tail union
  bound for `mkMatMulCKKSDecodeErrorGame` (collapsing to `0` at `m = 0`).
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkMatMulCKKSDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian specialization across secrets, auxiliary randomness, relinearization
  keys, active nonzero rotation keys, and both input errors.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkMatMulCKKSDecodeErrorGame_shift_eq_one`: exact
  `= 1` failure sharpness under an integer polynomial shift on `aErrLaw`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], CCS 2018, pp. 1209–1222, ACM, 2018.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Active Nonzero Rotation-Key Law and Decoding-Error Game -/

/-- Sampling law for `n`-party level-`k` power-of-5 rotation keys restricted to active nonzero
matrix-multiplication offsets `δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r)` with `δ.val ≠ 0`:
draws one key table per active nonzero offset via `Probability.PMF.pi` and `mkAutKeysLaw` (`η = 1`),
filling zero-offset and off-support entries with `dummy`. -/
@[expose] noncomputable def mkMatMulRotKeysLaw {n m r : ℕ} (P : LeveledParams m) (k : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Fin n → Negacyclic (ZMod (P.q k)) (2 ^ m))
    (rotErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m)))
    (dummy : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    PMF (Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :=
  let _ : NeZero (P.q k) := ⟨(P.q_pos k).ne'⟩
  (Probability.PMF.pi fun δ :
      {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} =>
    mkAutKeysLaw 1 P.b (5 ^ δ.val.val) (Odd.pow odd_five) s (rotErrLaw δ)).map
    fun ks δ =>
      if h : δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0 then ks ⟨δ, h⟩ else dummy δ

/-- Probabilistic 1-round smudged approximate decoding-error `Game` for depth-3 multi-key packed
CKKS matrix multiplication (`mkMatMul`): short-circuits to `PMF.pure false` solely when `m = 0`
(empty slot index `Fin 0`); otherwise samples secrets `s`, auxiliary randomness `r_aux`, uniform
CRS vectors `(a, a')`, `η = 1` relinearization keys via `mkRelinKeysLaw`, active nonzero rotation
keys via `mkMatMulRotKeysLaw` at levels `ℓ + 3` and `ℓ + 2`, two fresh uniform-mask encryptions of
`A` and `B` at level `ℓ + 3`, and `n` independent `PMF.iid` smudging polynomials, returning `true`
iff some entry `(i, j)` of `mkCKKSDecrypt` deviates from `(A * B) i j` by strictly more than
`ε_out`. -/
@[expose] noncomputable def mkMatMulCKKSDecodeErrorGame {n m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (B_sm : ℕ)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m)))
    (rotMidErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then _root_.PMF.pure false
  else
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let _ : NeZero (P.q (ℓ + 3)) := ⟨(P.q_pos (ℓ + 3)).ne'⟩
    let _ : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
    secretLaw.bind fun s =>
      randLaw.bind fun r_aux =>
        (Probability.PMF.uniformOfFintype
            (Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))).bind fun a =>
          (Probability.PMF.uniformOfFintype
              (Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))).bind fun a' =>
            (mkRelinKeysLaw 1 P.b a a' s r_aux ebLaw edLaw efLaw).bind fun rks =>
              (mkMatMulRotKeysLaw P (ℓ + 3) hr (fun p => castPoly (s p))
                  rotTopErrLaw dummyTop).bind fun rotTop =>
                (mkMatMulRotKeysLaw P (ℓ + 2) hr (fun p => castPoly (s p))
                    rotMidErrLaw dummyMid).bind fun rotMid =>
                  (Probability.PMF.uniformOfFintype
                      (Fin n → Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))).bind fun a_A =>
                    aErrLaw.bind fun e_A =>
                      (Probability.PMF.uniformOfFintype
                          (Fin n → Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))).bind fun a_B =>
                        bErrLaw.bind fun e_B =>
                          (Probability.PMF.iid
                              (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                            let m_A := encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm)
                            let m_B := encode hm (P.Δ (ℓ + 3)) (matToVec B ∘ (finCongr hr).symm)
                            let ct_A : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
                              ⟨a_A, (∑ p, a_A p * castPoly (s p)) + castPoly (m_A + e_A)⟩
                            let ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
                              ⟨a_B, (∑ p, a_B p * castPoly (s p)) + castPoly (m_B + e_B)⟩
                            let ct_C := mkMatMul P ℓ hr ⟨rotTop, rotMid, a', rks⟩ diags ct_A ct_B
                            let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) ct_C
                              (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e_sm p))
                            _root_.PMF.pure (@decide (∃ i j : Fin r,
                              ε_out < ‖dec (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖)
                              (Classical.propDecidable _))

/-! ### 2. Shared Private Key-Sampling and Input-Pair Tail Peelers -/

private theorem isKSK_of_q_eq_one {d q ℓ b : ℕ} (hq : q = 1)
    (s s_in : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ) (e : Fin ℓ → Negacyclic ℤ d) :
    IsKSK b s s_in ksk e := fun _ => by
  subst hq
  ext
  exact Subsingleton.elim _ _

private theorem toOuterMeasure_mkMatMulRotKeys_bind_le {n m r : ℕ} (P : LeveledParams m) (k : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Fin n → Negacyclic ℤ (2 ^ m))
    (rotErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m)))
    (dummy : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (ev : Set Bool)
    (cont : (Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) → PMF Bool)
    (δ_rot : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} → ℝ≥0)
    (errRest : ℝ≥0)
    (hrot : n ≠ 0 → P.q k ≠ 1 → ∀ δ,
      (rotErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (P.kskBound : ℤ)} ≤
        δ_rot δ)
    (hgood : ∀ rot, (∀ δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r), δ.val ≠ 0 → ∀ p : Fin n,
      ∃ e : Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q k) (s p))
          (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q k) (s p)))
          (rot δ p) e ∧ ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ)) →
      (cont rot).toOuterMeasure ev ≤ errRest) :
    ((mkMatMulRotKeysLaw P k hr (fun p => castPoly (s p)) rotErrLaw dummy).bind
        cont).toOuterMeasure ev ≤
      (((if n = 0 ∨ P.q k = 1 then 0 else ∑ δ, δ_rot δ) + errRest : ℝ≥0) : ℝ≥0∞) := by
  by_cases hq : P.q k = 1
  · simp only [hq, or_true, ↓reduceIte, zero_add]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ ev fun _ =>
      hgood _ fun _ _ _ _ => ⟨fun _ => 0, isKSK_of_q_eq_one hq _ _ _ _, fun _ _ => by simp⟩
  let _ : NeZero (P.q k) := ⟨(P.q_pos k).ne'⟩
  let goodRk (δ : {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0})
      (rk : Fin n → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) : Prop :=
    ∃ e : Fin n → Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m),
      (∀ p, IsKSK P.b (castPoly (q := P.q k) (s p))
        (galoisAutomorph (5 ^ δ.val.val) (Odd.pow odd_five) (castPoly (q := P.q k) (s p)))
        (rk p) (fun j => ((1 : ℕ) : ℤ) • e p j)) ∧
      ∀ p j l, |(e p j).coeffs l| ≤ (P.kskBound : ℤ)
  rw [mkMatMulRotKeysLaw, _root_.PMF.bind_map]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le _ _ (fun ks => ∀ δ, goodRk δ (ks δ)) ev ?_
    fun ks hks => hgood _ fun δ hδ hδ0 p => by
      obtain ⟨e, hek, heb⟩ := hks ⟨δ, hδ, hδ0⟩
      exact ⟨e p, by
        dsimp only
        rw [dite_eq_left ⟨hδ, hδ0⟩]
        simpa only [Nat.cast_one, one_smul] using hek p, heb p⟩
  have hsub : {ks : _ → _ | ¬ ∀ δ, goodRk δ (ks δ)} ⊆ {ks | ∃ δ, ¬ goodRk δ (ks δ)} :=
    fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ fun δ => {rk | ¬ goodRk δ rk}).trans ?_)
  refine (Finset.sum_le_sum fun δ _ =>
    toOuterMeasure_mkAutKeyTable_bad_le (B_rot := P.kskBound) 1 P.b _ _
      (fun p => castPoly (s p)) (rotErrLaw δ) (fun hn _ => hrot hn hq δ)).trans_eq ?_
  have hℓ : P.ksLen k ≠ 0 := fun h0 =>
    hq (Nat.le_antisymm (by simpa [h0] using P.q_le_gadget k) (P.q_pos k))
  by_cases hn : n = 0 <;> simp [hn, hq, hℓ]

private theorem toOuterMeasure_guard_n_le {n : ℕ} {α : Type*} (law : PMF (Fin n → α))
    (good : (Fin n → α) → Prop) (δ : ℝ≥0) (hvac : n = 0 → ∀ x, good x)
    (h : n ≠ 0 → law.toOuterMeasure {x | ¬ good x} ≤ δ) :
    law.toOuterMeasure {x | ¬ good x} ≤ if n = 0 then 0 else δ := by
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, ENNReal.coe_zero]
    exact ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (p := law) fun x _ => hvac hn x
  · simpa [hn] using h hn

private theorem toOuterMeasure_mkMatMulRotPair_bind_le {n m r ℓ B_r B_b B_d B_f : ℕ}
    (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (rotTopErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m)))
    (rotMidErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (ev : Set Bool) (errRest : ℝ≥0)
    (δ_top δ_mid : {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} → ℝ≥0)
    (htop : n ≠ 0 → P.q (ℓ + 3) ≠ 1 → ∀ δ,
      (rotTopErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound} ≤ δ_top δ)
    (hmid : n ≠ 0 → P.q (ℓ + 2) ≠ 1 → ∀ δ,
      (rotMidErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound} ≤ δ_mid δ)
    (cont : (Fin n → Negacyclic ℤ (2 ^ m)) → MKMatMulKeys n P ℓ → PMF Bool)
    (hgood : ∀ s keys, ValidMKMatMulKeys P ℓ hr s keys B_r B_b B_d B_f →
      (cont s keys).toOuterMeasure ev ≤ errRest)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (hs_ok : ∀ p i, |(s p).coeffs i| ≤ P.secretBound)
    (a' : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (rks : Fin n → MKRelinKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (hrk_ok : 0 < r →
      ∃ (a : Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
        (r_aux : Fin n → Negacyclic ℤ (2 ^ m))
        (eb ed ef : Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)),
        (∀ p, IsMKRelinKey 1 P.b a a' (castPoly (s p)) (castPoly (r_aux p))
          (rks p) (eb p) (ed p) (ef p)) ∧
        (∀ p i, |(r_aux p).coeffs i| ≤ B_r) ∧ (∀ p j i, |(eb p j).coeffs i| ≤ B_b) ∧
        (∀ p j i, |(ed p j).coeffs i| ≤ B_d) ∧ (∀ p j i, |(ef p j).coeffs i| ≤ B_f)) :
    ((mkMatMulRotKeysLaw P (ℓ + 3) hr (fun p => castPoly (s p)) rotTopErrLaw dummyTop).bind
      fun rotTop =>
        (mkMatMulRotKeysLaw P (ℓ + 2) hr (fun p => castPoly (s p)) rotMidErrLaw dummyMid).bind
          fun rotMid => cont s ⟨rotTop, rotMid, a', rks⟩).toOuterMeasure ev ≤
      (((if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
        ((if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + errRest) : ℝ≥0) : ℝ≥0∞) :=
  toOuterMeasure_mkMatMulRotKeys_bind_le P (ℓ + 3) hr s rotTopErrLaw dummyTop ev _ δ_top _ htop
    fun rotTop hrt => toOuterMeasure_mkMatMulRotKeys_bind_le P (ℓ + 2) hr s rotMidErrLaw
      dummyMid ev _ δ_mid errRest hmid fun rotMid hrm =>
      hgood s ⟨rotTop, rotMid, a', rks⟩ ⟨fun _ => hs_ok, hrt, hrm, hrk_ok⟩

private theorem toOuterMeasure_mkMatMulRelin_bind_le {n m r ℓ B_r B_b B_d B_f : ℕ}
    (P : LeveledParams m) [NeZero (P.q (ℓ + 1))] (hr : r * r = 2 ^ m / 2)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m)))
    (rotMidErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (ev : Set Bool) (δ_s δ_r δ_b δ_d δ_f errRest : ℝ≥0)
    (δ_top : {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} → ℝ≥0)
    (δ_mid : {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} → ℝ≥0)
    (hs : n ≠ 0 → secretLaw.toOuterMeasure {s | ¬ ∀ p i, |(s p).coeffs i| ≤ P.secretBound} ≤ δ_s)
    (hr_bd : n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      randLaw.toOuterMeasure {r | ¬ ∀ p i, |(r p).coeffs i| ≤ B_r} ≤ δ_r)
    (heb : n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      ebLaw.toOuterMeasure {e | ¬ ∀ p j i, |(e p j).coeffs i| ≤ B_b} ≤ δ_b)
    (hed : n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      edLaw.toOuterMeasure {e | ¬ ∀ p j i, |(e p j).coeffs i| ≤ B_d} ≤ δ_d)
    (hef : n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      efLaw.toOuterMeasure {e | ¬ ∀ p j i, |(e p j).coeffs i| ≤ B_f} ≤ δ_f)
    (htop : n ≠ 0 → P.q (ℓ + 3) ≠ 1 → ∀ δ,
      (rotTopErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound} ≤ δ_top δ)
    (hmid : n ≠ 0 → P.q (ℓ + 2) ≠ 1 → ∀ δ,
      (rotMidErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound} ≤ δ_mid δ)
    (cont : (Fin n → Negacyclic ℤ (2 ^ m)) → MKMatMulKeys n P ℓ → PMF Bool)
    (hgood : ∀ s keys, ValidMKMatMulKeys P ℓ hr s keys B_r B_b B_d B_f →
      (cont s keys).toOuterMeasure ev ≤ errRest) :
    (secretLaw.bind fun s => randLaw.bind fun r_aux =>
      (Probability.PMF.uniformOfFintype
          (Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))).bind fun a =>
        (Probability.PMF.uniformOfFintype
            (Fin (P.ksLen (ℓ + 1)) → Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))).bind fun a' =>
          (mkRelinKeysLaw 1 P.b a a' s r_aux ebLaw edLaw efLaw).bind fun rks =>
            (mkMatMulRotKeysLaw P (ℓ + 3) hr (fun p => castPoly (s p))
                rotTopErrLaw dummyTop).bind fun rotTop =>
              (mkMatMulRotKeysLaw P (ℓ + 2) hr (fun p => castPoly (s p))
                  rotMidErrLaw dummyMid).bind fun rotMid =>
                cont s ⟨rotTop, rotMid, a', rks⟩).toOuterMeasure ev ≤
      (((if n = 0 then 0 else δ_s) +
        (if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else δ_r + δ_b + δ_d + δ_f) +
        (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
        (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + errRest : ℝ≥0) : ℝ≥0∞) := by
  let _ : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  have hrot := toOuterMeasure_mkMatMulRotPair_bind_le P hr rotTopErrLaw rotMidErrLaw dummyTop
    dummyMid ev errRest δ_top δ_mid htop hmid cont hgood
  rw [show (if n = 0 then (0 : ℝ≥0) else δ_s) +
      (if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else δ_r + δ_b + δ_d + δ_f) +
      (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
      (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + errRest =
      (if n = 0 then 0 else δ_s) +
      ((if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else δ_r + δ_b + δ_d + δ_f) +
      ((if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
      ((if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + errRest))) by simp only [add_assoc]]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le secretLaw _ _ ev
    (toOuterMeasure_guard_n_le secretLaw _ δ_s (fun hn _ p => (hn ▸ p).elim0) hs) fun s hs_ok => ?_
  by_cases hq1 : P.q (ℓ + 1) = 1
  · simp only [hq1, or_true, ↓reduceIte, zero_add]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ ev fun _ =>
      Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a =>
        Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a' =>
          Probability.PMF.toOuterMeasure_bind_le _ _ ev fun rks =>
            hrot s hs_ok a' rks fun _ => ⟨a, 0, 0, 0, 0,
              fun _ => ⟨isKSK_of_q_eq_one hq1 _ _ _ _, isKSK_of_q_eq_one hq1 _ _ _ _,
                isKSK_of_q_eq_one hq1 _ _ _ _⟩,
              by simp, by simp, by simp, by simp⟩
  simp only [hq1, or_false]
  rw [show (if n = 0 then (0 : ℝ≥0) else δ_r + δ_b + δ_d + δ_f) +
      ((if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
      ((if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + errRest)) =
      (if n = 0 then 0 else δ_r) + ((if n = 0 then 0 else δ_b) +
      ((if n = 0 then 0 else δ_d) + ((if n = 0 then 0 else δ_f) +
      ((if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
      ((if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + errRest))))) by
    by_cases hn : n = 0 <;> simp [hn, add_assoc]]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le randLaw _ _ ev
    (toOuterMeasure_guard_n_le randLaw _ δ_r (fun hn _ p => (hn ▸ p).elim0) fun hn => hr_bd hn hq1)
    fun r_aux hr_ok => Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a =>
      Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a' => ?_
  unfold mkRelinKeysLaw
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind, Nat.cast_one, one_smul]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le ebLaw _ _ ev
    (toOuterMeasure_guard_n_le ebLaw _ δ_b (fun hn _ p => (hn ▸ p).elim0) fun hn => heb hn hq1)
    fun eb heb_ok => ThresholdFHE.toOuterMeasure_bind_tail_le edLaw _ _ ev
      (toOuterMeasure_guard_n_le edLaw _ δ_d (fun hn _ p => (hn ▸ p).elim0) fun hn => hed hn hq1)
      fun ed hed_ok => ThresholdFHE.toOuterMeasure_bind_tail_le efLaw _ _ ev
        (toOuterMeasure_guard_n_le efLaw _ δ_f (fun hn _ p => (hn ▸ p).elim0) fun hn => hef hn hq1)
        fun ef hef_ok => hrot s hs_ok a' _ fun _ => ⟨a, r_aux, eb, ed, ef, fun p => by
            simpa only [Nat.cast_one, one_smul] using
              isMKRelinKey_of_kskEncrypt 1 P.b a a' (castPoly (s p))
                (castPoly (r_aux p)) (eb p) (ed p) (ef p),
          hr_ok, heb_ok, hed_ok, hef_ok⟩

private noncomputable def mkMatMulDecodeCont {n m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (hm : 1 ≤ m) (B_sm : ℕ)
    (aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ) (ε_out : ℝ)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (keys : MKMatMulKeys n P ℓ) : PMF Bool :=
  let _ : NeZero (P.q (ℓ + 3)) := ⟨(P.q_pos (ℓ + 3)).ne'⟩
  (Probability.PMF.uniformOfFintype
      (Fin n → Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))).bind fun a_A =>
    aErrLaw.bind fun e_A =>
      (Probability.PMF.uniformOfFintype
          (Fin n → Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))).bind fun a_B =>
        bErrLaw.bind fun e_B =>
          (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
            let m_A := encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm)
            let m_B := encode hm (P.Δ (ℓ + 3)) (matToVec B ∘ (finCongr hr).symm)
            let ct_A : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
              ⟨a_A, (∑ p, a_A p * castPoly (s p)) + castPoly (m_A + e_A)⟩
            let ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
              ⟨a_B, (∑ p, a_B p * castPoly (s p)) + castPoly (m_B + e_B)⟩
            let ct_C := mkMatMul P ℓ hr keys diags ct_A ct_B
            let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) ct_C
              (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e_sm p))
            _root_.PMF.pure (@decide (∃ i j : Fin r,
              ε_out < ‖dec (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖)
              (Classical.propDecidable _))

private theorem toOuterMeasure_mkMatMulInputs_bind_le {n m q B_sm : ℕ} {β : Type*} [NeZero q]
    (errLawA errLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (goodA goodB : Negacyclic ℤ (2 ^ m) → Prop) (ev : Set β) (δ_A δ_B : ℝ≥0)
    (hA : errLawA.toOuterMeasure {e | ¬ goodA e} ≤ δ_A)
    (hB : errLawB.toOuterMeasure {e | ¬ goodB e} ≤ δ_B)
    (f : (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic ℤ (2 ^ m)) → β)
    (hgood : ∀ a_A e_A a_B e_B e_sm, goodA e_A → goodB e_B →
      (∀ p l, |(e_sm p).coeffs l| ≤ (B_sm : ℤ)) → f a_A e_A a_B e_B e_sm ∉ ev) :
    ((Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a_A =>
      errLawA.bind fun e_A =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a_B =>
          errLawB.bind fun e_B =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (f a_A e_A a_B e_B e_sm)).toOuterMeasure ev ≤ (δ_A + δ_B : ℝ≥0) := by
  refine Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a_A => ?_
  refine ThresholdFHE.toOuterMeasure_bind_tail_le errLawA _ goodA ev hA fun e_A heA => ?_
  exact toOuterMeasure_mkSingleEnc_bind_le (B_sm := B_sm) errLawB goodB ev δ_B hB _
    fun a_B e_B e_sm heB hsm => hgood a_A e_A a_B e_B e_sm heA heB hsm

/-! ### 3. Tail Union Bound, Sub-Gaussian Specialization, and Shift Sharpness -/

/-- Guarded tail union bound for `mkMatMulCKKSDecodeErrorGame`: collapses to `0` at `m = 0`; for
`m ≠ 0`, charges `δ_s` when `n ≠ 0`, `δ_r + δ_b + δ_d + δ_f` when `n ≠ 0 ∧ P.q (ℓ + 1) ≠ 1`,
active nonzero rotation-key tails at levels `ℓ + 3` and `ℓ + 2` when `n ≠ 0 ∧ P.q _ ≠ 1`, and
`δ_A + δ_B` unconditionally (including at `n = 0`). -/
theorem succProbability_mkMatMulCKKSDecodeErrorGame_le
    {n m r ℓ B_diag B_r B_b B_d B_f B_sm : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m)))
    (rotMidErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ)
    {ε_diag M_A M_B M_AB E_A E_B ε_out : ℝ}
    (hdiags : m ≠ 0 → ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : m ≠ 0 → n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A)
    (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hM_AB : ∀ i j : Fin r, ‖(A * B) i j‖ ≤ M_AB)
    (hnowrap : m ≠ 0 → P.Δ ℓ * M_AB +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
        (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        (n : ℝ) * (B_sm : ℝ) < (P.q ℓ : ℝ) / 2)
    (hbudget : m ≠ 0 →
      (mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
          (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        ((2 ^ m : ℕ) : ℝ) * (n : ℝ) * (B_sm : ℝ)) / P.Δ ℓ ≤ ε_out)
    (δ_s δ_r δ_b δ_d δ_f δ_A δ_B : ℝ≥0)
    (δ_top : {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} → ℝ≥0)
    (δ_mid : {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} → ℝ≥0)
    (hs : m ≠ 0 → n ≠ 0 →
      secretLaw.toOuterMeasure {s | ¬ ∀ p i, |(s p).coeffs i| ≤ P.secretBound} ≤ δ_s)
    (hr_bd : m ≠ 0 → n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      randLaw.toOuterMeasure {r | ¬ ∀ p i, |(r p).coeffs i| ≤ B_r} ≤ δ_r)
    (heb : m ≠ 0 → n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      ebLaw.toOuterMeasure {e | ¬ ∀ p j i, |(e p j).coeffs i| ≤ B_b} ≤ δ_b)
    (hed : m ≠ 0 → n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      edLaw.toOuterMeasure {e | ¬ ∀ p j i, |(e p j).coeffs i| ≤ B_d} ≤ δ_d)
    (hef : m ≠ 0 → n ≠ 0 → P.q (ℓ + 1) ≠ 1 →
      efLaw.toOuterMeasure {e | ¬ ∀ p j i, |(e p j).coeffs i| ≤ B_f} ≤ δ_f)
    (htop : m ≠ 0 → n ≠ 0 → P.q (ℓ + 3) ≠ 1 → ∀ δ,
      (rotTopErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound} ≤ δ_top δ)
    (hmid : m ≠ 0 → n ≠ 0 → P.q (ℓ + 2) ≠ 1 → ∀ δ,
      (rotMidErrLaw δ).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound} ≤ δ_mid δ)
    (hA : aErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_A} ≤ δ_A)
    (hB : bErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_B} ≤ δ_B) :
    (mkMatMulCKKSDecodeErrorGame P ℓ hr B_sm secretLaw randLaw aErrLaw bErrLaw ebLaw edLaw efLaw
      rotTopErrLaw rotMidErrLaw dummyTop dummyMid diags A B ε_out).succProbability ≤
      if m = 0 then 0
      else
        (if n = 0 then 0 else δ_s) +
        (if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else δ_r + δ_b + δ_d + δ_f) +
        (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
        (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) +
        δ_A + δ_B := by
  by_cases hm0 : m = 0
  · simp [mkMatMulCKKSDecodeErrorGame, hm0, Game.succProbability_pure_false]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let _ : NeZero (P.q (ℓ + 3)) := ⟨(P.q_pos (ℓ + 3)).ne'⟩
  let _ : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  simp only [mkMatMulCKKSDecodeErrorGame, hm0, ↓reduceDIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  have hsum_eq :
      (if n = 0 then (0 : ℝ≥0) else δ_s) +
        (if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else δ_r + δ_b + δ_d + δ_f) +
        (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
        (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + (δ_A + δ_B) =
      (if n = 0 then 0 else δ_s) +
        (if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else δ_r + δ_b + δ_d + δ_f) +
        (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ δ, δ_top δ) +
        (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ δ, δ_mid δ) + δ_A + δ_B := by
    simp only [add_assoc]
  refine (toOuterMeasure_mkMatMulRelin_bind_le P hr secretLaw randLaw ebLaw edLaw efLaw
    rotTopErrLaw rotMidErrLaw dummyTop dummyMid {true} δ_s δ_r δ_b δ_d δ_f (δ_A + δ_B) δ_top δ_mid
    (hs hm0) (hr_bd hm0) (heb hm0) (hed hm0) (hef hm0) (htop hm0) (hmid hm0)
    (mkMatMulDecodeCont P ℓ hr hm B_sm aErrLaw bErrLaw diags A B ε_out)
    fun s keys hkeys => by
      dsimp only [mkMatMulDecodeCont]
      exact toOuterMeasure_mkMatMulInputs_bind_le (B_sm := B_sm) aErrLaw bErrLaw
        (fun e => ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_A)
        (fun e => ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_B)
        {true} δ_A δ_B hA hB _ fun a_A e_A a_B e_B e_sm heA heB hsm => by
          simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
          intro i j
          have hEA := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 3)).ne'
            (matToVec A ∘ (finCongr hr).symm) e_A 0 heA
          have hEB := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 3)).ne'
            (matToVec B ∘ (finCongr hr).symm) e_B 0 heB
          simp only [add_zero, map_zero, Pi.zero_apply, mul_zero, Function.comp_apply] at hEA hEB
          exact (mkCKKSDecrypt_matMul_error_le P ℓ hr s keys diags hkeys (hdiags hm0)
            (hdiags_bd hm0) _ _ _ _ A B e_sm (fun _ => by simp [MKCiphertext.phase])
            (fun _ => by simp [MKCiphertext.phase]) hM_A hM_B hM_AB hEA hEB hsm
            (fun _ => hnowrap hm0) i j).trans (hbudget hm0)).trans_eq
    (by
      simp only [↓reduceIte]
      exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hsum_eq)

private theorem q_succ_ne_one_of_nowrap {n m r ℓ B_diag B_r B_b B_d B_f B_sm : ℕ}
    (P : LeveledParams m) (hr : r * r = 2 ^ m / 2) (hm0 : m ≠ 0)
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ)
    {ε_diag M_A M_B M_AB E_A E_B : ℝ}
    (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hM_AB : ∀ i j : Fin r, ‖(A * B) i j‖ ≤ M_AB) (hEA : 0 ≤ E_A) (hEB : 0 ≤ E_B)
    (hnowrap : P.Δ ℓ * M_AB +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
        (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        (n : ℝ) * (B_sm : ℝ) < (P.q ℓ : ℝ) / 2) :
    P.q (ℓ + 1) ≠ 1 := fun hq1 => by
  have hd : (2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hm0 2
  have hhalf : 0 < 2 ^ m / 2 := Nat.div_pos (Nat.le_self_pow hm0 2) two_pos
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hr
    omega
  have hMA := (norm_nonneg _).trans (hM_A ⟨0, hr_pos⟩ ⟨0, hr_pos⟩)
  have hMB := (norm_nonneg _).trans (hM_B ⟨0, hr_pos⟩ ⟨0, hr_pos⟩)
  have hε := (norm_nonneg _).trans (hdiags.sigma_approx ⟨0, hhalf⟩
    (Finset.mem_map.mpr ⟨⟨0, Nat.mul_pos hr_pos hr_pos⟩, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨0, hr_pos⟩, Finset.mem_univ _, rfl⟩), rfl⟩) ⟨0, hhalf⟩)
  have hres : 1 ≤ mkRescaleNoise n (2 ^ m) P.secretBound := by
    unfold mkRescaleNoise
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (2 ^ m : ℕ) * P.secretBound by positivity]
  have hst (k₁ q₂ S_c S_z : ℕ) (M_z E_i : ℝ) (hMz : 0 ≤ M_z) (hEi : 0 ≤ E_i) :
      1 ≤ mkSparseDiagLinearRescaleErr n (2 ^ m) (P.q k₁) q₂ P.b (P.ksLen k₁)
        P.kskBound P.secretBound B_diag S_c S_z (P.Δ k₁) 1 M_z E_i ε_diag := by
    have := P.Δ_pos k₁
    exact le_add_of_nonneg_of_le (by positivity) hres
  have hA0 := hst (ℓ + 3) (P.q (ℓ + 2)) (2 * r - 1) (2 * r - 2) M_A
    (((2 ^ m : ℕ) : ℝ) / 2 + E_A) hMA (by positivity)
  have hB0 := hst (ℓ + 3) (P.q (ℓ + 2)) r (r - 1) M_B
    (((2 ^ m : ℕ) : ℝ) / 2 + E_B) hMB (by positivity)
  have hA1 := hst (ℓ + 2) 1 (min r 2) (if r ≤ 1 then 0 else 2) M_A _ hMA (zero_le_one.trans hA0)
  have hB1 := hst (ℓ + 2) 1 1 (if r ≤ 1 then 0 else 1) M_B _ hMB (zero_le_one.trans hB0)
  unfold mkMatMulErr mkCKKSMulRescaleErr at hnowrap
  simp only [hq1, Nat.cast_one, div_one] at hnowrap
  refine not_lt_of_ge ?_ hnowrap
  calc (P.q ℓ : ℝ) / 2 ≤ 0 + 1 * ((P.q ℓ : ℝ) * 1 + 1) + 0 := by linarith
    _ ≤ _ := add_le_add (add_le_add
        (mul_nonneg (P.Δ_pos ℓ).le ((norm_nonneg _).trans (hM_AB ⟨0, hr_pos⟩ ⟨0, hr_pos⟩)))
        (mul_le_mul (by exact_mod_cast hr_pos) (add_le_add
          (mul_le_mul_of_nonneg_left (by
            linarith [one_le_mul_of_one_le_of_one_le hA1 hB1,
              mul_nonneg (mul_nonneg (P.Δ_pos (ℓ + 1)).le hMA) (zero_le_one.trans hB1),
              mul_nonneg (mul_nonneg (P.Δ_pos (ℓ + 1)).le hMB) (zero_le_one.trans hA1),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ m))
                (Nat.cast_nonneg (α := ℝ) (mkRelinNoiseBound n (2 ^ m) P.b (P.ksLen (ℓ + 1))
                  P.secretBound B_r B_b B_d B_f))]) (Nat.cast_nonneg _)) hres)
          (by positivity) (Nat.cast_nonneg r))) (by positivity)

/-- Independent sub-Gaussian specialization of `succProbability_mkMatMulCKKSDecodeErrorGame_le`
across secrets, auxiliary randomness, relinearization-key error tables, active nonzero rotation-key
error tables at levels `ℓ + 3` and `ℓ + 2`, and both input errors (no positivity guard on any
`σ_* : ℝ≥0`). -/
theorem succProbability_mkMatMulCKKSDecodeErrorGame_le_of_subgaussian
    {n m r ℓ B_diag B_r B_b B_d B_f B_A B_B B_sm : ℕ} (P : LeveledParams m)
    (hr : r * r = 2 ^ m / 2)
    {Ω_s Ω_r Ω_b Ω_d Ω_f Ω_top Ω_mid Ω_A Ω_B : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_d] [MeasurableSpace Ω_d] [MeasurableSingletonClass Ω_d]
    [Finite Ω_f] [MeasurableSpace Ω_f] [MeasurableSingletonClass Ω_f]
    [Finite Ω_top] [MeasurableSpace Ω_top] [MeasurableSingletonClass Ω_top]
    [Finite Ω_mid] [MeasurableSpace Ω_mid] [MeasurableSingletonClass Ω_mid]
    [Finite Ω_A] [MeasurableSpace Ω_A] [MeasurableSingletonClass Ω_A]
    [Finite Ω_B] [MeasurableSpace Ω_B] [MeasurableSingletonClass Ω_B]
    (val_s : Ω_s → ℤ) (μ_s : Fin n × Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_r : Ω_r → ℤ) (μ_r : Fin n × Fin (2 ^ m) → PMF Ω_r) (σ_r : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : (Fin n × Fin (P.ksLen (ℓ + 1))) × Fin (2 ^ m) → PMF Ω_b) (σ_b : ℝ≥0)
    (val_d : Ω_d → ℤ) (μ_d : (Fin n × Fin (P.ksLen (ℓ + 1))) × Fin (2 ^ m) → PMF Ω_d) (σ_d : ℝ≥0)
    (val_f : Ω_f → ℤ) (μ_f : (Fin n × Fin (P.ksLen (ℓ + 1))) × Fin (2 ^ m) → PMF Ω_f) (σ_f : ℝ≥0)
    (val_top : Ω_top → ℤ)
    (μ_top : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      (Fin n × Fin (P.ksLen (ℓ + 3))) × Fin (2 ^ m) → PMF Ω_top) (σ_top : ℝ≥0)
    (val_mid : Ω_mid → ℤ)
    (μ_mid : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      (Fin n × Fin (P.ksLen (ℓ + 2))) × Fin (2 ^ m) → PMF Ω_mid) (σ_mid : ℝ≥0)
    (val_A : Ω_A → ℤ) (μ_A : Fin (2 ^ m) → PMF Ω_A) (σ_A : ℝ≥0)
    (val_B : Ω_B → ℤ) (μ_B : Fin (2 ^ m) → PMF Ω_B) (σ_B : ℝ≥0)
    (dummyTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ)
    {ε_diag M_A M_B M_AB ε_out : ℝ}
    (hdiags : m ≠ 0 → ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : m ≠ 0 → n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A)
    (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hM_AB : ∀ i j : Fin r, ‖(A * B) i j‖ ≤ M_AB)
    (hnowrap : m ≠ 0 → P.Δ ℓ * M_AB +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_A : ℝ))
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_B : ℝ)) ε_diag +
        (n : ℝ) * (B_sm : ℝ) < (P.q ℓ : ℝ) / 2)
    (hbudget : m ≠ 0 →
      (mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
          (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_A : ℝ))
          (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_B : ℝ)) ε_diag +
        ((2 ^ m : ℕ) : ℝ) * (n : ℝ) * (B_sm : ℝ)) / P.Δ ℓ ≤ ε_out)
    (hsub_s : m ≠ 0 → n ≠ 0 → ∀ il,
      HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s il).toMeasure)
    (hsub_r : m ≠ 0 → n ≠ 0 → ∀ il,
      HasSubgaussianMGF (fun y => (val_r y : ℝ)) (σ_r ^ 2) (μ_r il).toMeasure)
    (hsub_b : m ≠ 0 → n ≠ 0 → ∀ ikl,
      HasSubgaussianMGF (fun y => (val_b y : ℝ)) (σ_b ^ 2) (μ_b ikl).toMeasure)
    (hsub_d : m ≠ 0 → n ≠ 0 → ∀ ikl,
      HasSubgaussianMGF (fun y => (val_d y : ℝ)) (σ_d ^ 2) (μ_d ikl).toMeasure)
    (hsub_f : m ≠ 0 → n ≠ 0 → ∀ ikl,
      HasSubgaussianMGF (fun y => (val_f y : ℝ)) (σ_f ^ 2) (μ_f ikl).toMeasure)
    (hsub_top : m ≠ 0 → n ≠ 0 → P.q (ℓ + 3) ≠ 1 → ∀ δ ikl,
      HasSubgaussianMGF (fun y => (val_top y : ℝ)) (σ_top ^ 2) (μ_top δ ikl).toMeasure)
    (hsub_mid : m ≠ 0 → n ≠ 0 → P.q (ℓ + 2) ≠ 1 → ∀ δ ikl,
      HasSubgaussianMGF (fun y => (val_mid y : ℝ)) (σ_mid ^ 2) (μ_mid δ ikl).toMeasure)
    (hsub_A : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_A y : ℝ)) (σ_A ^ 2) (μ_A i).toMeasure)
    (hsub_B : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_B y : ℝ)) (σ_B ^ 2) (μ_B i).toMeasure) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    let n_rot := ((sigmaDiags r ∪ tauDiags r).filter fun δ => δ.val ≠ 0).card
    (mkMatMulCKKSDecodeErrorGame P ℓ hr B_sm
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun l => val_s (ω (i, l)))
      ((Probability.PMF.pi μ_r).map fun ω i => Negacyclic.ofCoeffs fun l => val_r (ω (i, l)))
      ((Probability.PMF.pi μ_A).map fun ω => Negacyclic.ofCoeffs fun l => val_A (ω l))
      ((Probability.PMF.pi μ_B).map fun ω => Negacyclic.ofCoeffs fun l => val_B (ω l))
      ((Probability.PMF.pi μ_b).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_b (ω ((i, k), l)))
      ((Probability.PMF.pi μ_d).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_d (ω ((i, k), l)))
      ((Probability.PMF.pi μ_f).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_f (ω ((i, k), l)))
      (fun δ => (Probability.PMF.pi (μ_top δ)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_top (ω ((i, k), l)))
      (fun δ => (Probability.PMF.pi (μ_mid δ)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_mid (ω ((i, k), l)))
      dummyTop dummyMid diags A B ε_out).succProbability ≤
      if m = 0 then 0
      else
        (if n = 0 then 0 else tail (n * 2 ^ m) P.secretBound σ_s) +
        (if n = 0 then 0
          else tail (n * 2 ^ m) B_r σ_r +
            tail (n * P.ksLen (ℓ + 1) * 2 ^ m) B_b σ_b +
            tail (n * P.ksLen (ℓ + 1) * 2 ^ m) B_d σ_d +
            tail (n * P.ksLen (ℓ + 1) * 2 ^ m) B_f σ_f) +
        (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0
          else (n_rot : ℝ≥0) * tail (n * P.ksLen (ℓ + 3) * 2 ^ m) P.kskBound σ_top) +
        (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0
          else (n_rot : ℝ≥0) * tail (n * P.ksLen (ℓ + 2) * 2 ^ m) P.kskBound σ_mid) +
        tail (2 ^ m) B_A σ_A + tail (2 ^ m) B_B σ_B := by
  refine (succProbability_mkMatMulCKKSDecodeErrorGame_le P hr _ _ _ _ _ _ _ _ _ dummyTop dummyMid
    diags A B hdiags hdiags_bd hM_A hM_B hM_AB hnowrap hbudget _ _ _ _ _ _ _ _ _
    (fun hm0 hn0 => by
      simpa only [Fintype.card_fin] using
        RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le μ_s val_s σ_s P.secretBound (hsub_s hm0 hn0))
    (fun hm0 hn0 _ => by
      simpa only [Fintype.card_fin] using
        RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le μ_r val_r σ_r B_r (hsub_r hm0 hn0))
    (fun hm0 hn0 _ => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hm0 hn0))
    (fun hm0 hn0 _ => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_d val_d σ_d B_d (hsub_d hm0 hn0))
    (fun hm0 hn0 _ => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_f val_f σ_f B_f (hsub_f hm0 hn0))
    (fun hm0 hn0 hq δ => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_top δ) val_top σ_top P.kskBound
          (hsub_top hm0 hn0 hq δ))
    (fun hm0 hn0 hq δ => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_mid δ) val_mid σ_mid P.kskBound
          (hsub_mid hm0 hn0 hq δ))
    (by
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · simpa only [Nat.cast_mul, Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
          using CKKS.toOuterMeasure_embed_poly_le μ_A val_A σ_A (hsub_A hm0))
    (by
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · simpa only [Nat.cast_mul, Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
          using CKKS.toOuterMeasure_embed_poly_le μ_B val_B σ_B (hsub_B hm0))).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  have hcard : ∀ (inst : Fintype {δ : Fin (2 ^ m / 2) //
      δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0}),
      (@Finset.univ _ inst).card = ((sigmaDiags r ∪ tauDiags r).filter fun δ => δ.val ≠ 0).card :=
    fun inst => by
      let S := (castDiags hr (sigmaDiags r ∪ tauDiags r)).filter fun δ => δ.val ≠ 0
      have h1 : (@Finset.univ _ inst).card = S.card := by
        rw [@Finset.card_univ _ inst, ← Fintype.card_coe S]
        exact Fintype.card_congr ⟨fun x => ⟨x.val, Finset.mem_filter.mpr x.property⟩,
          fun y => ⟨y.val, Finset.mem_filter.mp y.property⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1]
      simp [S, castDiags, Finset.filter_map]
  have hq1_ne : P.q (ℓ + 1) ≠ 1 := q_succ_ne_one_of_nowrap P hr hm0 diags A B (hdiags hm0)
    hM_A hM_B hM_AB (by positivity) (by positivity) (hnowrap hm0)
  simp only [hm0, hq1_ne, or_false, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, hcard,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  rw [show (2 : ℝ≥0) ^ m = ((2 ^ m : ℕ) : ℝ≥0) by norm_cast,
    ← Real.toNNReal_natCast (2 ^ m),
    ← Real.toNNReal_mul (Nat.cast_nonneg (2 ^ m)),
    ← Real.toNNReal_mul (Nat.cast_nonneg (2 ^ m))]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem mkMatMul_shift_smudge_le_zero
    {n m r ℓ B_diag B_r B_b B_d B_f B_sm : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (hm : 1 ≤ m)
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ) (shift : Negacyclic ℤ (2 ^ m))
    (i₀ j₀ : Fin r) {ε_diag M_A M_B M_AB E_A E_B ε_out : ℝ}
    (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (hM_A : ∀ i j : Fin r,
      ‖A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
        embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))‖ ≤ M_A)
    (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hM_AB : ∀ i j : Fin r,
      ‖(Matrix.of (fun i j : Fin r => A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
        embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))) * B)
        i j‖ ≤ M_AB)
    (hnowrap : P.Δ ℓ * M_AB +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
        (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        (n : ℝ) * (B_sm : ℝ) < (P.q ℓ : ℝ) / 2)
    (hdev : ε_out +
      (mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
          (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        ((2 ^ m : ℕ) : ℝ) * (n : ℝ) * (B_sm : ℝ)) / P.Δ ℓ <
      ‖(Matrix.of (fun i j : Fin r => A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
          embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))) * B)
        i₀ j₀ - (A * B) i₀ j₀‖)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (keys : MKMatMulKeys n P ℓ)
    (hkeys : ValidMKMatMulKeys P ℓ hr s keys B_r B_b B_d B_f)
    (a_A a_B : Fin n → Negacyclic (ZMod (P.q (ℓ + 3))) (2 ^ m))
    (e_A e_B : Negacyclic ℤ (2 ^ m))
    (hEA : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm) + e_A) j -
        (P.Δ (ℓ + 3) : ℂ) * ((matToVec A ∘ (finCongr hr).symm) j +
          (P.Δ (ℓ + 3) : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
        ((2 ^ m : ℕ) : ℝ) / 2 + E_A)
    (heB : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e_B j‖ ≤ E_B) :
    let m_A := encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm)
    let m_B := encode hm (P.Δ (ℓ + 3)) (matToVec B ∘ (finCongr hr).symm)
    let ct_A : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
      ⟨a_A, (∑ p, a_A p * castPoly (s p)) + castPoly (m_A + e_A)⟩
    let ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
      ⟨a_B, (∑ p, a_B p * castPoly (s p)) + castPoly (m_B + e_B)⟩
    let ct_C := mkMatMul P ℓ hr keys diags ct_A ct_B
    ((Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
      let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) ct_C
        (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e_sm p))
      _root_.PMF.pure (@decide (∃ i j : Fin r,
        ε_out < ‖dec (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖)
        (Classical.propDecidable _))).toOuterMeasure {false} ≤ (0 : ℝ≥0) := by
  let A' : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => A i j +
    (P.Δ (ℓ + 3) : ℂ)⁻¹ *
      embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))
  let m_A := encode hm (P.Δ (ℓ + 3)) (matToVec A ∘ (finCongr hr).symm)
  let m_B := encode hm (P.Δ (ℓ + 3)) (matToVec B ∘ (finCongr hr).symm)
  let ct_A : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
    ⟨a_A, (∑ p, a_A p * castPoly (s p)) + castPoly (m_A + e_A)⟩
  let ct_B : MKCiphertext n (2 ^ m) (P.q (ℓ + 3)) :=
    ⟨a_B, (∑ p, a_B p * castPoly (s p)) + castPoly (m_B + e_B)⟩
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le (δ := 0) (err := 0) _ _
    (fun e_sm => ∀ p l, |(e_sm p).coeffs l| ≤ (B_sm : ℤ)) {false}
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hsm =>
      mem_support_iid_polyUniform hsm)
    fun e_sm hsm => by
      have hEA' (idx : Fin (2 ^ m / 2)) :
          ‖embedInt (pow_ne_zero m two_ne_zero) (m_A + e_A) idx -
            (P.Δ (ℓ + 3) : ℂ) * matToVec A' ((finCongr hr).symm idx)‖ ≤
          ((2 ^ m : ℕ) : ℝ) / 2 + E_A := by
        obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective ((finCongr hr).symm idx)
        have hidx : finCongr hr (finProdFinEquiv (i, j)) = idx := by
          rw [hij, Equiv.apply_symm_apply]
        simpa only [m_A, Function.comp_apply, ← hij, matToVec_finProdFinEquiv, hidx, A',
          Matrix.of_apply] using hEA idx
      have hEB := embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + 3)).ne'
        (matToVec B ∘ (finCongr hr).symm) e_B 0 heB
      simp only [add_zero, map_zero, Pi.zero_apply, mul_zero, Function.comp_apply] at hEB
      have hdec := mkCKKSDecrypt_matMul_error_le P ℓ hr s keys diags hkeys hdiags hdiags_bd
        ct_A ct_B (m_A + e_A) (m_B + e_B) A' B e_sm (fun _ => by simp [ct_A, MKCiphertext.phase])
        (fun _ => by simp [ct_B, MKCiphertext.phase]) hM_A hM_B hM_AB hEA' hEB hsm
        (fun _ => hnowrap) i₀ j₀
      have hgt := CKKS.norm_sub_triangle_of_lt hdec hdev
      let ct_C := mkMatMul P ℓ hr keys diags ct_A ct_B
      let badProp := ∃ i j : Fin r,
        ε_out < ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) ct_C
          (fun p => mkPartial 1 ct_C p (castPoly (s p)) (e_sm p))
          (finCongr hr (finProdFinEquiv (i, j))) - (A * B) i j‖
      have htr : @decide badProp (Classical.propDecidable badProp) = true :=
        @decide_eq_true badProp (Classical.propDecidable badProp) ⟨i₀, j₀, hgt⟩
      dsimp only
      rw [htr]
      simp).trans_eq (by simp)

/-- Exact `= 1` polynomial noise-shift sharpness for `mkMatMulCKKSDecodeErrorGame`: shifting
`aErrLaw` by `shift : Negacyclic ℤ (2 ^ m)` replaces `A i j` with
`A' i j = A i j + (P.Δ (ℓ + 3))⁻¹ * embedInt shift (finCongr hr (finProdFinEquiv (i, j)))`,
forcing failure probability `1` whenever `(A' * B) i₀ j₀` separates from `(A * B) i₀ j₀` beyond
`ε_out + (E_C + 2 ^ m * n * B_sm) / P.Δ ℓ` (allowing `n = 0`). -/
theorem succProbability_mkMatMulCKKSDecodeErrorGame_shift_eq_one
    {n m r ℓ B_diag B_r B_b B_d B_f B_sm : ℕ} (P : LeveledParams m) (hr : r * r = 2 ^ m / 2)
    (secretLaw randLaw : PMF (Fin n → Negacyclic ℤ (2 ^ m)))
    (aErrLaw bErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (ebLaw edLaw efLaw : PMF (Fin n → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m)))
    (rotTopErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m)))
    (rotMidErrLaw : {δ : Fin (2 ^ m / 2) //
        δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0} →
      PMF (Fin n → Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m)))
    (dummyTop : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3)))
    (dummyMid : Fin (2 ^ m / 2) → Fin n → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2)))
    (diags : MatMulDiags m r) (A B : Matrix (Fin r) (Fin r) ℂ)
    (shift : Negacyclic ℤ (2 ^ m)) (i₀ j₀ : Fin r)
    {ε_diag M_A M_B M_AB E_A E_B ε_out : ℝ}
    (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (hdiags_bd : n ≠ 0 → MatMulDiagsBound hr B_diag diags)
    (hM_A : ∀ i j : Fin r,
      ‖A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
        embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))‖ ≤ M_A)
    (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hM_AB : ∀ i j : Fin r,
      ‖(Matrix.of (fun i j : Fin r => A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
        embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))) * B)
        i j‖ ≤ M_AB)
    (hnowrap : P.Δ ℓ * M_AB +
      mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
        (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        (n : ℝ) * (B_sm : ℝ) < (P.q ℓ : ℝ) / 2)
    (hdev : ε_out +
      (mkMatMulErr n P ℓ r B_diag B_r B_b B_d B_f M_A M_B
          (((2 ^ m : ℕ) : ℝ) / 2 + E_A) (((2 ^ m : ℕ) : ℝ) / 2 + E_B) ε_diag +
        ((2 ^ m : ℕ) : ℝ) * (n : ℝ) * (B_sm : ℝ)) / P.Δ ℓ <
      ‖(Matrix.of (fun i j : Fin r => A i j + (P.Δ (ℓ + 3) : ℂ)⁻¹ *
          embedInt (pow_ne_zero m two_ne_zero) shift (finCongr hr (finProdFinEquiv (i, j)))) * B)
        i₀ j₀ - (A * B) i₀ j₀‖)
    (hs : n ≠ 0 → ∀ s ∈ secretLaw.support, ∀ p i, |(s p).coeffs i| ≤ P.secretBound)
    (hr_bd : n ≠ 0 → ∀ r_aux ∈ randLaw.support, ∀ p i, |(r_aux p).coeffs i| ≤ B_r)
    (heb : n ≠ 0 → ∀ e ∈ ebLaw.support, ∀ p j i, |(e p j).coeffs i| ≤ B_b)
    (hed : n ≠ 0 → ∀ e ∈ edLaw.support, ∀ p j i, |(e p j).coeffs i| ≤ B_d)
    (hef : n ≠ 0 → ∀ e ∈ efLaw.support, ∀ p j i, |(e p j).coeffs i| ≤ B_f)
    (htop : n ≠ 0 → P.q (ℓ + 3) ≠ 1 → ∀ δ, ∀ e ∈ (rotTopErrLaw δ).support,
      ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound)
    (hmid : n ≠ 0 → P.q (ℓ + 2) ≠ 1 → ∀ δ, ∀ e ∈ (rotMidErrLaw δ).support,
      ∀ i j l, |(e i j).coeffs l| ≤ P.kskBound)
    (hA : ∀ e ∈ aErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_A)
    (hB : ∀ e ∈ bErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_B) :
    (mkMatMulCKKSDecodeErrorGame P ℓ hr B_sm secretLaw randLaw (aErrLaw.map (· + shift)) bErrLaw
      ebLaw edLaw efLaw rotTopErrLaw rotMidErrLaw dummyTop dummyMid diags A B
      ε_out).succProbability = 1 := by
  have hr_pos : 0 < r := i₀.pos
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
    subst hm0
    have := Nat.mul_pos hr_pos hr_pos
    omega
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  let _ : NeZero (P.q (ℓ + 3)) := ⟨(P.q_pos (ℓ + 3)).ne'⟩
  let _ : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [mkMatMulCKKSDecodeErrorGame, hm0, ↓reduceDIte]
  let rotIdx := {δ : Fin (2 ^ m / 2) // δ ∈ castDiags hr (sigmaDiags r ∪ tauDiags r) ∧ δ.val ≠ 0}
  have hzero_rhs :
      ((((if n = 0 then (0 : ℝ≥0) else 0) +
          (if n = 0 ∨ P.q (ℓ + 1) = 1 then 0 else 0 + 0 + 0 + 0) +
          (if n = 0 ∨ P.q (ℓ + 3) = 1 then 0 else ∑ _δ : rotIdx, (0 : ℝ≥0)) +
          (if n = 0 ∨ P.q (ℓ + 2) = 1 then 0 else ∑ _δ : rotIdx, (0 : ℝ≥0)) +
          (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) = 0 := by simp
  refine (toOuterMeasure_mkMatMulRelin_bind_le P hr secretLaw randLaw ebLaw edLaw efLaw
    rotTopErrLaw rotMidErrLaw dummyTop dummyMid {false} 0 0 0 0 0 0 (fun _ => 0) (fun _ => 0)
    (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs hn))
    (fun hn _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hr_bd hn))
    (fun hn _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (heb hn))
    (fun hn _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hed hn))
    (fun hn _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hef hn))
    (fun hn hq δ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (htop hn hq δ))
    (fun hn hq δ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hmid hn hq δ))
    (mkMatMulDecodeCont P ℓ hr hm B_sm (aErrLaw.map (· + shift)) bErrLaw diags A B ε_out)
    fun s keys hkeys => by
      dsimp only [mkMatMulDecodeCont]
      refine Probability.PMF.toOuterMeasure_bind_le _ _ {false} fun a_A =>
        CKKS.toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + 3)).ne' aErrLaw shift
          (matToVec A ∘ (finCongr hr).symm) hA _ fun e_A hEA =>
          Probability.PMF.toOuterMeasure_bind_le _ _ {false} fun a_B =>
            (ThresholdFHE.toOuterMeasure_bind_tail_le bErrLaw _ _ {false}
              (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hB) fun e_B heB =>
                mkMatMul_shift_smudge_le_zero P hr hm diags A B shift i₀ j₀ hdiags hdiags_bd hM_A
                  hM_B hM_AB hnowrap hdev s keys hkeys a_A a_B e_A e_B hEA heB).trans_eq
              (by simp)).trans_eq hzero_rhs

/-! ### 4. Non-Degenerate (`r = 2`, `m = 3`) and Boundary (`m = 0`, `r = 1`, `n = 0`) Witnesses -/

private def witMMMVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witMMMCoinPoly (m : ℕ) : PMF (Negacyclic ℤ (2 ^ m)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ m) => Probability.PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun l => witMMMVal (ω l)

private noncomputable def witMMMCoinFam (n m : ℕ) : PMF (Fin n → Negacyclic ℤ (2 ^ m)) :=
  (Probability.PMF.pi fun _ : Fin n × Fin (2 ^ m) => Probability.PMF.uniformOfFintype Bool).map
    fun ω i => Negacyclic.ofCoeffs fun l => witMMMVal (ω (i, l))

private noncomputable def witMMMCoinMat (n ℓ m : ℕ) :
    PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)) :=
  (Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin (2 ^ m) =>
      Probability.PMF.uniformOfFintype Bool).map
    fun ω i k => Negacyclic.ofCoeffs fun l => witMMMVal (ω ((i, k), l))

private noncomputable def witMMMParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (65 + 40 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 40
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (65 + 40 * (k + 1)) = (2 : ℝ) ^ (65 + 40 * k) * (2 : ℝ) ^ 40 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 7 + 4 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 5
  secretBound := 5
  freshBound := 40

private theorem witMMMParams_q_div (m k : ℕ) :
    ((witMMMParams m).q k : ℝ) / ((witMMMParams m).q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 40 := by
  have h := (witMMMParams m).scale_step k
  dsimp only [witMMMParams] at h ⊢
  field_simp at h ⊢
  linarith

private theorem witMMM_coin_poly_supp {m : ℕ} (p : Negacyclic ℤ (2 ^ m))
    (hp : p ∈ (witMMMCoinPoly m).support) (l : Fin (2 ^ m)) : |p.coeffs l| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hp
  cases h : ω l <;> simp [witMMMVal, h]

private theorem witMMM_coin_fam_supp {n m : ℕ} (s : Fin n → Negacyclic ℤ (2 ^ m))
    (hs : s ∈ (witMMMCoinFam n m).support) (i : Fin n) (l : Fin (2 ^ m)) :
    |(s i).coeffs l| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hs
  cases h : ω (i, l) <;> simp [witMMMVal, h]

private theorem witMMM_coin_mat_supp {n ℓ m : ℕ} (e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he : e ∈ (witMMMCoinMat n ℓ m).support) (i : Fin n) (k : Fin ℓ) (l : Fin (2 ^ m)) :
    |(e i k).coeffs l| ≤ (5 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
  cases h : ω ((i, k), l) <;> simp [witMMMVal, h]

private theorem witMMM_exp_tail_le :
    Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 := by
  rw [NNReal.coe_one]
  exact Real.exp_le_half_pow 18 (by norm_num)

private theorem witMMM_exp_tail_nonneg (c : ℝ) (hc : 0 ≤ c) : 0 ≤ c * (2 * Real.exp (-18)) :=
  mul_nonneg hc (mul_nonneg (by norm_num) (Real.exp_nonneg _))

private theorem witMMM_budget_r2 :
    let P := witMMMParams 3
    let E_in : ℝ := ((2 ^ 3 : ℕ) : ℝ) / 2 + ((2 ^ 3 : ℕ) : ℝ) * (5 : ℕ)
    (mkMatMulErr 2 P 0 2 (2 ^ 41) 5 5 5 5 1 1 E_in E_in (((2 ^ 3 : ℕ) : ℝ) / 2) +
        ((2 ^ 3 : ℕ) : ℝ) * 2 * 1) / P.Δ 0 ≤ 1 / 8 ∧
    (mkMatMulErr 2 P 0 2 (2 ^ 41) 5 5 5 5 2 1 E_in E_in (((2 ^ 3 : ℕ) : ℝ) / 2) +
        ((2 ^ 3 : ℕ) : ℝ) * 2 * 1) / P.Δ 0 ≤ 1 / 8 := by
  intro P E_in
  constructor <;> (
    dsimp only [E_in, mkMatMulErr, mkSparseDiagLinearRescaleErr, mkCKKSMulRescaleErr,
      mkAutomorphNoiseBound, mkRelinNoiseBound, mkRescaleNoise]
    rw [witMMMParams_q_div 3 2, witMMMParams_q_div 3 1, witMMMParams_q_div 3 0]
    simp only [P, witMMMParams]
    norm_num)

-- W1a: Non-degenerate `n = 2, r = 2, m = 3, d = 8` multi-key matrix multiplication with
-- non-commuting `A = [[1, 0], [1, -1]]`, `B = [[1, -1], [0, 1]]`, fair `±1` Rademacher coins
-- (`σ = 1, B = 5, B_sm = 1, ε_out = 1 / 8`): strictly `< 1` sub-Gaussian tail.
private example
    (dummyTop : Fin (2 ^ 3 / 2) → Fin 2 →
      KeySwitchKey (2 ^ 3) ((witMMMParams 3).q 3) ((witMMMParams 3).ksLen 3))
    (dummyMid : Fin (2 ^ 3 / 2) → Fin 2 →
      KeySwitchKey (2 ^ 3) ((witMMMParams 3).q 2) ((witMMMParams 3).ksLen 2)) :
    let P := witMMMParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -1], ![0, 1]]
    let diags := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    A * B ≠ B * A ∧
      (mkMatMulCKKSDecodeErrorGame P 0 hr 1 (witMMMCoinFam 2 3) (witMMMCoinFam 2 3)
        (witMMMCoinPoly 3) (witMMMCoinPoly 3) (witMMMCoinMat 2 (P.ksLen 1) 3)
        (witMMMCoinMat 2 (P.ksLen 1) 3) (witMMMCoinMat 2 (P.ksLen 1) 3)
        (fun _ => witMMMCoinMat 2 (P.ksLen 3) 3) (fun _ => witMMMCoinMat 2 (P.ksLen 2) 3)
        dummyTop dummyMid diags A B (1 / 8)).succProbability < 1 := by
  intro P hr A B diags
  obtain ⟨hbud1, _⟩ := witMMM_budget_r2
  have hnc : A * B ≠ B * A := fun h => by
    have h00 : (A * B) 0 0 = (B * A) 0 0 := by rw [h]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [A, B] at h00
  have hbd_diags : MatMulDiagsBound hr (2 ^ 41) diags :=
    matMulDiagsBound_encodeMatMulDiags (by decide) P 0 hr
      (fun _ => by norm_num [P, witMMMParams]) (fun _ => by norm_num [P, witMMMParams])
  have hsg : HasSubgaussianMGF (fun y => (witMMMVal y : ℝ)) ((1 : ℝ≥0) ^ 2)
      (Probability.PMF.uniformOfFintype Bool).toMeasure :=
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hrot_card : ((sigmaDiags 2 ∪ tauDiags 2).filter fun δ => δ.val ≠ 0).card = 3 := by decide
  refine ⟨hnc, lt_of_le_of_lt
    (succProbability_mkMatMulCKKSDecodeErrorGame_le_of_subgaussian
      (n := 2) (m := 3) (r := 2) (ℓ := 0) (B_diag := 2 ^ 41) (B_r := 5) (B_b := 5) (B_d := 5)
      (B_f := 5) (B_A := 5) (B_B := 5) (B_sm := 1) (M_A := 1) (M_B := 1) (M_AB := 2) P hr
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      witMMMVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
      dummyTop dummyMid diags A B
      (fun _ => validMatMulDiags_encodeMatMulDiags (by decide) P 0 hr) (fun _ _ => hbd_diags)
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A])
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [B])
      (fun i j => by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> norm_num [A, B])
      (fun _ => by
        norm_num [P, witMMMParams] at hbud1 ⊢
        linarith) (fun _ => by simpa using hbud1)
      (fun _ _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ _ => hsg)
      (fun _ _ _ => hsg) (fun _ _ _ _ _ => hsg) (fun _ _ _ _ _ => hsg)
      (fun _ _ => hsg) (fun _ _ => hsg)) ?_⟩
  have hinv := witMMM_exp_tail_le
  simp only [show (3 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show P.q 2 ≠ 1 by decide, show P.q 3 ≠ 1 by decide,
    or_self, ↓reduceIte, hrot_card]
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, P, witMMMParams]
  norm_num at hinv ⊢
  rw [max_eq_left (witMMM_exp_tail_nonneg 16 (by norm_num)),
    max_eq_left (witMMM_exp_tail_nonneg 176 (by norm_num)),
    max_eq_left (witMMM_exp_tail_nonneg 304 (by norm_num)),
    max_eq_left (witMMM_exp_tail_nonneg 240 (by norm_num)),
    max_eq_left (witMMM_exp_tail_nonneg 8 (by norm_num))]
  linarith

-- W1b: Exact `= 1` failure sharpness for the same `n = 2, r = 2, m = 3` non-commuting instance
-- under `aErrLaw` shift `+(2 ^ 39) • 1`.
private example
    (dummyTop : Fin (2 ^ 3 / 2) → Fin 2 →
      KeySwitchKey (2 ^ 3) ((witMMMParams 3).q 3) ((witMMMParams 3).ksLen 3))
    (dummyMid : Fin (2 ^ 3 / 2) → Fin 2 →
      KeySwitchKey (2 ^ 3) ((witMMMParams 3).q 2) ((witMMMParams 3).ksLen 2)) :
    let P := witMMMParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -1], ![0, 1]]
    let diags := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    (mkMatMulCKKSDecodeErrorGame P 0 hr 1 (witMMMCoinFam 2 3) (witMMMCoinFam 2 3)
      ((witMMMCoinPoly 3).map (· + (2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 3))))
      (witMMMCoinPoly 3) (witMMMCoinMat 2 (P.ksLen 1) 3)
      (witMMMCoinMat 2 (P.ksLen 1) 3) (witMMMCoinMat 2 (P.ksLen 1) 3)
      (fun _ => witMMMCoinMat 2 (P.ksLen 3) 3) (fun _ => witMMMCoinMat 2 (P.ksLen 2) 3)
      dummyTop dummyMid diags A B (1 / 8)).succProbability = 1 := by
  intro P hr A B diags
  obtain ⟨_, hbud2⟩ := witMMM_budget_r2
  have hbd_diags : MatMulDiagsBound hr (2 ^ 41) diags :=
    matMulDiagsBound_encodeMatMulDiags (by decide) P 0 hr
      (fun _ => by norm_num [P, witMMMParams]) (fun _ => by norm_num [P, witMMMParams])
  have hsh (j : Fin (2 ^ 3 / 2)) :
      embedInt (pow_ne_zero 3 two_ne_zero) ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 3))) j =
        ((2 ^ 39 : ℤ) : ℂ) := by
    rw [map_zsmul, map_one]
    simp
  refine succProbability_mkMatMulCKKSDecodeErrorGame_shift_eq_one
    (n := 2) (m := 3) (r := 2) (ℓ := 0) (B_diag := 2 ^ 41) (B_r := 5) (B_b := 5) (B_d := 5)
    (B_f := 5) (B_sm := 1) (M_A := 2) (M_B := 1) (M_AB := 3)
    (E_A := ((2 ^ 3 : ℕ) : ℝ) * (5 : ℕ)) (E_B := ((2 ^ 3 : ℕ) : ℝ) * (5 : ℕ))
    P hr _ _ _ _ _ _ _ _ _ dummyTop dummyMid diags A B
    ((2 ^ 39 : ℤ) • 1) 0 0 (validMatMulDiags_encodeMatMulDiags (by decide) P 0 hr)
    (fun _ => hbd_diags)
    (fun i j => by
      rw [hsh]
      fin_cases i <;> fin_cases j <;> norm_num [A, P, witMMMParams])
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [B])
    (fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, hsh, A, B, P, witMMMParams]
      fin_cases i <;> fin_cases j <;> norm_num)
    (by
      norm_num [P, witMMMParams] at hbud2 ⊢
      linarith)
    (by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.of_apply, hsh, A, B, P, witMMMParams] at hbud2 ⊢
      norm_num at hbud2 ⊢
      linarith)
    (fun _ => witMMM_coin_fam_supp) (fun _ => witMMM_coin_fam_supp)
    (fun _ => witMMM_coin_mat_supp) (fun _ => witMMM_coin_mat_supp)
    (fun _ => witMMM_coin_mat_supp) (fun _ _ _ => witMMM_coin_mat_supp)
    (fun _ _ _ => witMMM_coin_mat_supp)
    (fun e he j =>
      norm_embedInt_le _ e (fun l => by exact_mod_cast witMMM_coin_poly_supp e he l) j)
    (fun e he j =>
      norm_embedInt_le _ e (fun l => by exact_mod_cast witMMM_coin_poly_supp e he l) j)

-- W2a: `m = 0, r = 0` boundary witness (`= 0` even at `ε_out = -1`).
private example (P : LeveledParams 0) (ℓ : ℕ) (sL rL : PMF (Fin 2 → Negacyclic ℤ (2 ^ 0)))
    (aL bL : PMF (Negacyclic ℤ (2 ^ 0)))
    (ebL edL efL : PMF (Fin 2 → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ 0)))
    (rtL rmL) (dT dM) (diags : MatMulDiags 0 0) (A B : Matrix (Fin 0) (Fin 0) ℂ) :
    (mkMatMulCKKSDecodeErrorGame P ℓ rfl 0 sL rL aL bL ebL edL efL rtL rmL dT dM diags A B
      (-1)).succProbability = 0 := by
  simp [mkMatMulCKKSDecodeErrorGame, Game.succProbability_pure_false]

-- W2b: Rotation-free `m = 1, r = 1` boundary witness (arbitrary `dummyTop`/`dummyMid` and
-- rotation error laws, `< 1` sub-Gaussian tail).
private example
    (dT1 : Fin (2 ^ 1 / 2) → Fin 2 →
      KeySwitchKey (2 ^ 1) ((witMMMParams 1).q 3) ((witMMMParams 1).ksLen 3))
    (dM1 : Fin (2 ^ 1 / 2) → Fin 2 →
      KeySwitchKey (2 ^ 1) ((witMMMParams 1).q 2) ((witMMMParams 1).ksLen 2))
    (rt1 rm1) :
    let P := witMMMParams 1
    let A1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 1
    (mkMatMulCKKSDecodeErrorGame P 0 rfl 1 (witMMMCoinFam 2 1) (witMMMCoinFam 2 1)
      (witMMMCoinPoly 1) (witMMMCoinPoly 1) (witMMMCoinMat 2 (P.ksLen 1) 1)
      (witMMMCoinMat 2 (P.ksLen 1) 1) (witMMMCoinMat 2 (P.ksLen 1) 1) rt1 rm1 dT1 dM1
      (encodeMatMulDiags (by decide) P 0 rfl) A1 A1 (1 / 8)).succProbability < 1 := by
  let P := witMMMParams 1
  let A1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 1
  let u := Probability.PMF.uniformOfFintype Bool
  have hbud : (mkMatMulErr 2 P 0 1 0 5 5 5 5 1 1
        (((2 ^ 1 : ℕ) : ℝ) / 2 + ((2 ^ 1 : ℕ) : ℝ) * (5 : ℕ))
        (((2 ^ 1 : ℕ) : ℝ) / 2 + ((2 ^ 1 : ℕ) : ℝ) * (5 : ℕ))
        (((2 ^ 1 : ℕ) : ℝ) / 2) + ((2 ^ 1 : ℕ) : ℝ) * (2 : ℕ) * (1 : ℕ)) / P.Δ 0 ≤ 1 / 8 := by
    dsimp only [mkMatMulErr, mkSparseDiagLinearRescaleErr, mkCKKSMulRescaleErr,
      mkAutomorphNoiseBound, mkRelinNoiseBound, mkRescaleNoise]
    rw [witMMMParams_q_div 1 2, witMMMParams_q_div 1 1, witMMMParams_q_div 1 0]
    simp only [P, witMMMParams]
    norm_num
  have hbd0 : MatMulDiagsBound (r := 1) (m := 1) rfl 0 (encodeMatMulDiags (by decide) P 0 rfl) :=
    matMulDiagsBound_encodeMatMulDiags (by decide) P 0 rfl
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hrt_emp : ∀ δ : {δ : Fin (2 ^ 1 / 2) //
      δ ∈ castDiags rfl (sigmaDiags 1 ∪ tauDiags 1) ∧ δ.val ≠ 0}, False :=
    fun ⟨δ, _, h0⟩ => h0 (Nat.lt_one_iff.mp δ.isLt)
  have hrot_eq {α : Type} (f g : {δ : Fin (2 ^ 1 / 2) //
      δ ∈ castDiags rfl (sigmaDiags 1 ∪ tauDiags 1) ∧ δ.val ≠ 0} → α) : f = g :=
    funext fun δ => (hrt_emp δ).elim
  have hsg : HasSubgaussianMGF (fun y => (witMMMVal y : ℝ)) ((1 : ℝ≥0) ^ 2) u.toMeasure :=
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hle := succProbability_mkMatMulCKKSDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 1) (r := 1) (ℓ := 0) (B_diag := 0) (B_r := 5) (B_b := 5) (B_d := 5)
    (B_f := 5) (B_A := 5) (B_B := 5) (B_sm := 1) (M_A := 1) (M_B := 1) (M_AB := 1)
    (ε_out := 1 / 8) P rfl witMMMVal (fun _ => u) 1 witMMMVal (fun _ => u) 1
    witMMMVal (fun _ => u) 1 witMMMVal (fun _ => u) 1 witMMMVal (fun _ => u) 1
    witMMMVal (fun δ => (hrt_emp δ).elim) 1 witMMMVal (fun δ => (hrt_emp δ).elim) 1
    witMMMVal (fun _ => u) 1 witMMMVal (fun _ => u) 1
    dT1 dM1 (encodeMatMulDiags (by decide) P 0 rfl) A1 A1
    (fun _ => validMatMulDiags_encodeMatMulDiags (by decide) P 0 rfl) (fun _ _ => hbd0)
    (fun _ _ => by norm_num [A1]) (fun _ _ => by norm_num [A1])
    (fun _ _ => by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      norm_num [A1])
    (fun _ => by
      norm_num [P, witMMMParams] at hbud ⊢
      linarith) (fun _ => hbud)
    (fun _ _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ _ => hsg) (fun _ _ _ => hsg)
    (fun _ _ _ => hsg) (fun _ _ _ δ => (hrt_emp δ).elim) (fun _ _ _ δ => (hrt_emp δ).elim)
    (fun _ _ => hsg) (fun _ _ => hsg)
  have hinv := witMMM_exp_tail_le
  refine lt_of_le_of_lt (le_of_eq_of_le ?_ hle) ?_
  · refine congrArg Game.succProbability ?_
    dsimp only [witMMMCoinFam, witMMMCoinPoly, witMMMCoinMat, u]
    congr 1 <;> exact hrot_eq _ _
  · simp only [show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show P.q 2 ≠ 1 by decide, show P.q 3 ≠ 1 by decide,
      show ((sigmaDiags 1 ∪ tauDiags 1).filter fun δ => δ.val ≠ 0).card = 0 by decide,
      or_self, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    simp only [NNReal.coe_add, P, witMMMParams]
    norm_num at hinv ⊢
    rw [max_eq_left (witMMM_exp_tail_nonneg 4 (by norm_num)),
      max_eq_left (witMMM_exp_tail_nonneg 44 (by norm_num)),
      max_eq_left (witMMM_exp_tail_nonneg 2 (by norm_num))]
    linarith

-- W2c: Isolated non-trivial `n = 0, m = 3, r = 2` (`1 < r`) boundary witness omitting
-- `hdiags_bd`, `hs`, `hr_bd`, `heb`, `hed`, `hef`, `htop`, and `hmid`.
private example (s0 r0 : PMF (Fin 0 → Negacyclic ℤ (2 ^ 3)))
    (eb0 ed0 ef0 : PMF (Fin 0 → Fin ((witMMMParams 3).ksLen 1) → Negacyclic ℤ (2 ^ 3)))
    (rt0 rm0) (dT0 dM0) (δ_A δ_B : ℝ≥0) :
    let P := witMMMParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let e0 := _root_.PMF.pure (0 : Negacyclic ℤ (2 ^ 3))
    e0.toOuterMeasure {e |
        ¬ ∀ j : Fin (2 ^ 3 / 2), ‖embedInt (pow_ne_zero 3 two_ne_zero) e j‖ ≤ 0} ≤ δ_A →
    e0.toOuterMeasure {e |
        ¬ ∀ j : Fin (2 ^ 3 / 2), ‖embedInt (pow_ne_zero 3 two_ne_zero) e j‖ ≤ 0} ≤ δ_B →
    (mkMatMulCKKSDecodeErrorGame P 0 hr 0 s0 r0 e0 e0 eb0 ed0 ef0 rt0 rm0 dT0 dM0
      (encodeMatMulDiags (by decide) P 0 hr) 0 0 (1 / 8)).succProbability ≤ δ_A + δ_B := by
  intro P hr e0 hA0 hB0
  have hbud : (mkMatMulErr 0 P 0 2 0 0 0 0 0 0 0 (((2 ^ 3 : ℕ) : ℝ) / 2)
      (((2 ^ 3 : ℕ) : ℝ) / 2) (((2 ^ 3 : ℕ) : ℝ) / 2) + 0) / P.Δ 0 ≤ 1 / 8 := by
    dsimp only [mkMatMulErr, mkSparseDiagLinearRescaleErr, mkCKKSMulRescaleErr,
      mkAutomorphNoiseBound, mkRelinNoiseBound, mkRescaleNoise]
    rw [witMMMParams_q_div 3 2, witMMMParams_q_div 3 1, witMMMParams_q_div 3 0]
    simp only [P, witMMMParams]
    norm_num
  simpa only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, true_or, zero_add] using
    succProbability_mkMatMulCKKSDecodeErrorGame_le
      (n := 0) (m := 3) (r := 2) (ℓ := 0) (B_diag := 0) (B_r := 0) (B_b := 0) (B_d := 0)
      (B_f := 0) (B_sm := 0) (M_A := 0) (M_B := 0) (M_AB := 0) P rfl s0 r0 _ _ eb0 ed0 ef0 rt0
      rm0 dT0 dM0
      (encodeMatMulDiags (by decide) P 0 rfl) 0 0 (E_A := 0) (E_B := 0)
      (fun _ => validMatMulDiags_encodeMatMulDiags (by decide) P 0 rfl)
      (fun _ h => absurd rfl h) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp)
      (fun _ => by
        norm_num [P, witMMMParams] at hbud ⊢
        linarith) (fun _ => by simpa using hbud)
      0 0 0 0 0 δ_A δ_B (fun _ => 0) (fun _ => 0)
      (fun _ h => absurd rfl h) (fun _ h _ => absurd rfl h) (fun _ h _ => absurd rfl h)
      (fun _ h _ => absurd rfl h) (fun _ h _ => absurd rfl h) (fun _ h _ _ => absurd rfl h)
      (fun _ h _ _ => absurd rfl h) hA0 hB0

end Cslib.Crypto.RLWE.MultiKey
