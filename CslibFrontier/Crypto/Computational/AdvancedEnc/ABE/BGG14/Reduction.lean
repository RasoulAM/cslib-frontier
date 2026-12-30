/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.Hybrids
public import CslibFrontier.Crypto.Computational.LWE.SubExp

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.Traverse.CoinTape
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# BGG+14 KP-ABE Transcript Length Bounds and LWE-to-View Reduction (`H5 -> H6`)

This module establishes the polynomial transcript bit-length bounds and the deterministic
polynomial-time LWE-to-view reduction used by
`CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Security.lean` to bridge `hybrid5`
and `hybrid6` under `PrimeLWE.SubExpPrimeDecisionLWE`:

1. Explicit bit-length bound `viewMaxLen`, polynomial growth `polynomiallyBounded_viewMaxLen`,
   and support bounds `length_enc_selectiveViewReal_le` and `length_enc_hybrid5_le`.
2. Deterministic polynomial-time reductions
   `subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE` and
   `subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE` factoring `hybrid5` and `hybrid6` through
   `PrimeLWE.realEnsemble` and `PrimeLWE.uniformEnsemble` via `SubExp.subExp_of_polyHybrid` and
   `LWE.publicMatrixLaw_succ_split`.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BGG14.viewMaxLen`: explicit polynomial upper bound on encoded
  `SelectiveView` bit lengths.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.polynomiallyBounded_mA_succ`,
  `polynomiallyBounded_viewMaxLen`, `length_enc_selectiveViewReal_le`, `length_enc_hybrid5_le`:
  polynomial parameter and view-length bounds for the real static selective experiment (`H0`) and
  LWE-ready hybrid (`H5`).
* `Cslib.Crypto.AdvancedEnc.BGG14.subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE`,
  `subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE`: static-query explicit-exponent and
  existential computational reduction steps (`H5 -> H6`) from `PrimeLWE.SubExpPrimeDecisionLWE`.

## References

* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan,
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
  (EUROCRYPT 2014; bibliographic background; exact section/lemma locators are not audited here).
* Builds natively on `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Hybrids.lean`,
  `CslibFrontier/Crypto/Computational/LWE/SubExp.lean`,
  `CslibFrontier/Crypto/Computational/SubExp/CloseToHybrid.lean`, and
  `CslibFrontier/Languages/Probabilistic/Traverse/CoinTape.lean` (Samuel Schlesinger),
  `CslibFrontier/Crypto/Computational/LWE/PrimeModulus.lean` (Samuel Schlesinger, real-roots),
  `CslibFrontier/Crypto/Computational/LWE/SearchToDecision/Efficient.lean` (Phillipp Schoppmann),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean` and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth), `CslibFrontier/Foundations/Data/List/Lookup.lean` and
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger), and
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0, commit
  `f2029186ac5cd2e15adf7808db57d4a43da22c89`).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra Cslib.Probability
open Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Cslib.Crypto.DualRegev Cslib.ForMathlib.ZLattice
open Cslib.BitString ProbabilityTheory Turing.MultiTapeTM Filter
open scoped BigOperators ENNReal NNReal _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable MPTrapGenInput MPTrapGenOutput MPSamplePreInput
open scoped EvalPkInput EvalCtInput EvalSimInput
open scoped BGG14Params BGG14Mpk BGG14Msk BGG14Sk BGG14Ct SampleRightInput SelectiveView

/-! ### 1. Encoding length bounds for transcripts, keys, and `SampleRight` inputs -/

private def keyEntryBound (P : BGG14Params) : ℕ :=
  (P.sSq.num.natAbs + 1) * (P.mKey + 1) * (2 * P.tail + 10)

private def mpkMaxLen (P : BGG14Params) : ℕ :=
  2 * tableMaxLen P.n P.mA (P.modulus.size + 1) + 1 +
    (2 * (P.attrLen * (2 * tableMaxLen P.n P.mG (P.modulus.size + 1) + 1)) + 1 +
      P.n * (2 * P.modulus.size + 1))

private def skMaxLen (P : BGG14Params) (circMaxLen : ℕ) : ℕ :=
  2 * circMaxLen + 1 +
    (2 * (P.mKey * (2 * ((keyEntryBound P).size + 1) + 1)) + 1 +
      (2 * (P.attrLen * (2 * tableMaxLen P.n P.mG (P.modulus.size + 1) + 1)) + 1 +
        (2 * P.modulus.size + 1 + (2 * P.n + 1 + (2 * P.width + 1 + P.mbar)))))

/-- Explicit bit-length upper bound on `SelectiveView.enc` for parameters `P` and a queried circuit
list whose `encList boolCircuit1Enc` encoding has length `circListLen`. -/
def viewMaxLen (P : BGG14Params) (circListLen : ℕ) : ℕ :=
  2 * mpkMaxLen P + 1 +
    (2 * (circListLen * (2 * skMaxLen P circListLen + 1)) + 1 +
      ctMaxLen P.attrLen P.n P.mbar P.width P.modulus)

private theorem size_keyEntryBound_le (P : BGG14Params) :
    (keyEntryBound P).size ≤ (encRat P.sSq).length + (P.mKey + 1) + (2 * P.tail + 10) := by
  refine Nat.size_le.mpr ?_
  unfold keyEntryBound
  rw [pow_add, pow_add]
  have h1 : P.sSq.num.natAbs + 1 ≤ 2 ^ (encRat P.sSq).length :=
    Nat.succ_le_of_lt (natAbs_num_lt_two_pow_length_encRat P.sSq)
  have h12 : (P.sSq.num.natAbs + 1) * (P.mKey + 1) <
      2 ^ (encRat P.sSq).length * 2 ^ (P.mKey + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.pow_pos (by omega)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := 2 * P.tail + 10)).le)
    (Nat.mul_lt_mul_of_pos_right h12 (Nat.pow_pos (by omega)))

private structure ParamsFieldBounds (P : BGG14Params) : Prop where
  n_le : P.n ≤ (BGG14Params.enc P).length
  mbar_le : P.mbar ≤ (BGG14Params.enc P).length
  width_le : P.width ≤ (BGG14Params.enc P).length
  modulus_le : P.modulus.size ≤ (BGG14Params.enc P).length
  attrLen_le : P.attrLen ≤ (BGG14Params.enc P).length
  maxDepth_le : P.maxDepth ≤ (BGG14Params.enc P).length
  sSq_le : (encRat P.sSq).length ≤ (BGG14Params.enc P).length
  sGSq_le : (encRat P.sGSq).length ≤ (BGG14Params.enc P).length
  tail_le : P.tail ≤ (BGG14Params.enc P).length
  prec_le : P.prec ≤ (BGG14Params.enc P).length
  maxTrials_le : P.maxTrials ≤ (BGG14Params.enc P).length
  smudgeBound_le : P.smudgeBound.size ≤ (BGG14Params.enc P).length

private theorem paramsFieldBounds (P : BGG14Params) : ParamsFieldBounds P := by
  have heq : (BGG14Params.enc P).length =
      2 * P.n + 1 + (2 * P.mbar + 1 + (2 * P.width + 1 + (2 * P.modulus.size + 1 +
      (2 * P.attrLen + 1 + (2 * P.maxDepth + 1 + (2 * P.uniformPrec + 1 +
      (2 * P.trapdoorBound + 1 + (2 * (encRat P.sSq).length + 1 +
      (2 * (encRat P.sGSq).length + 1 + (2 * P.tail + 1 + (2 * P.prec + 1 +
      (2 * P.maxTrials + 1 + (2 * P.smudgeBound.size + 1 + P.smudgeWidth))))))))))))) := by
    simp only [BGG14Params.enc_apply, BGG14Params.encFields, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem polynomiallyBounded_of_le_params_enc {P : ℕ → BGG14Params}
    (hP : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    (f : BGG14Params → ℕ) (hf : ∀ Q, f Q ≤ (BGG14Params.enc Q).length) :
    PolynomiallyBounded fun κ => f (P κ) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hP
  exact polynomiallyBounded_iff_le.mpr ⟨c, d, fun κ => (hf (P κ)).trans (hcd κ)⟩

private structure ParamsPolyBounds (P : ℕ → BGG14Params) : Prop where
  n : PolynomiallyBounded fun κ => (P κ).n
  mbar : PolynomiallyBounded fun κ => (P κ).mbar
  width : PolynomiallyBounded fun κ => (P κ).width
  modulus : PolynomiallyBounded fun κ => (P κ).modulus.size
  attrLen : PolynomiallyBounded fun κ => (P κ).attrLen
  maxDepth : PolynomiallyBounded fun κ => (P κ).maxDepth
  sSq : PolynomiallyBounded fun κ => (encRat (P κ).sSq).length
  sGSq : PolynomiallyBounded fun κ => (encRat (P κ).sGSq).length
  tail : PolynomiallyBounded fun κ => (P κ).tail
  prec : PolynomiallyBounded fun κ => (P κ).prec
  maxTrials : PolynomiallyBounded fun κ => (P κ).maxTrials
  smudgeBound : PolynomiallyBounded fun κ => (P κ).smudgeBound.size

private theorem paramsPolyBounds {P : ℕ → BGG14Params}
    (hP : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length) : ParamsPolyBounds P :=
  ⟨polynomiallyBounded_of_le_params_enc hP (·.n) fun Q => (paramsFieldBounds Q).n_le,
   polynomiallyBounded_of_le_params_enc hP (·.mbar) fun Q => (paramsFieldBounds Q).mbar_le,
   polynomiallyBounded_of_le_params_enc hP (·.width) fun Q => (paramsFieldBounds Q).width_le,
   polynomiallyBounded_of_le_params_enc hP (fun Q => Q.modulus.size)
     fun Q => (paramsFieldBounds Q).modulus_le,
   polynomiallyBounded_of_le_params_enc hP (·.attrLen) fun Q => (paramsFieldBounds Q).attrLen_le,
   polynomiallyBounded_of_le_params_enc hP (·.maxDepth) fun Q => (paramsFieldBounds Q).maxDepth_le,
   polynomiallyBounded_of_le_params_enc hP (fun Q => (encRat Q.sSq).length)
     fun Q => (paramsFieldBounds Q).sSq_le,
   polynomiallyBounded_of_le_params_enc hP (fun Q => (encRat Q.sGSq).length)
     fun Q => (paramsFieldBounds Q).sGSq_le,
   polynomiallyBounded_of_le_params_enc hP (·.tail) fun Q => (paramsFieldBounds Q).tail_le,
   polynomiallyBounded_of_le_params_enc hP (·.prec) fun Q => (paramsFieldBounds Q).prec_le,
   polynomiallyBounded_of_le_params_enc hP (·.maxTrials)
     fun Q => (paramsFieldBounds Q).maxTrials_le,
   polynomiallyBounded_of_le_params_enc hP (fun Q => Q.smudgeBound.size)
     fun Q => (paramsFieldBounds Q).smudgeBound_le⟩

/-- `(P κ).mA + 1` is polynomially bounded whenever `(BGG14Params.enc (P κ)).length` is polynomially
bounded. -/
theorem polynomiallyBounded_mA_succ {P : ℕ → BGG14Params}
    (hP : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length) :
    PolynomiallyBounded fun κ => (P κ).mA + 1 := by
  obtain ⟨hn, hmbar, hw, _, _, _, _, _, _, _, _, _⟩ := paramsPolyBounds hP
  unfold BGG14Params.mA
  fun_prop

/-- `viewMaxLen` is polynomially bounded whenever the parameter and circuit-list encodings are
polynomially bounded. -/
theorem polynomiallyBounded_viewMaxLen {P : ℕ → BGG14Params} {circListLen : ℕ → ℕ}
    (hP : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    (hC : PolynomiallyBounded circListLen) :
    PolynomiallyBounded fun κ => viewMaxLen (P κ) (circListLen κ) := by
  obtain ⟨hn, hmbar, hw, hq, hℓ, _, hsSq, _, htail, _, _, _⟩ := paramsPolyBounds hP
  have hkeySz : PolynomiallyBounded fun κ => (keyEntryBound (P κ)).size := by
    have hsum : PolynomiallyBounded fun κ =>
        (encRat (P κ).sSq).length + ((P κ).mKey + 1) + (2 * (P κ).tail + 10) := by
      unfold BGG14Params.mKey
      fun_prop
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hsum
    exact polynomiallyBounded_iff_le.mpr
      ⟨c, d, fun κ => (size_keyEntryBound_le (P κ)).trans (hcd κ)⟩
  unfold viewMaxLen mpkMaxLen skMaxLen tableMaxLen ctMaxLen BGG14Params.mKey BGG14Params.mA
    BGG14Params.mG
  fun_prop

private theorem keyEntryBound_gap_aux {P : BGG14Params} {m : ℕ} (hm : m ≤ P.mA)
    (hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (R : _root_.Matrix (Fin m) (Fin P.n × Fin P.width) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ (P.mG + 1) ^ P.maxDepth) :
    2 * (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ (P.sSq : ℝ) ∧
    3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) ≤ 3 ∧
    Real.sqrt (P.sSq : ℝ) ≤ (P.sSq : ℝ) ∧
    Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.sGSq : ℝ) ≤ (P.sSq : ℝ) ∧
    Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) ≤ (P.sSq : ℝ) := by
  have hs1 : trapdoorSpectralNorm R ^ 2 ≤
      (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2 := by
    have hsq := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
    simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul] at hsq
    have hmR : (m : ℝ) ≤ (P.mA : ℝ) := Nat.cast_le.mpr hm
    refine hsq.trans ?_
    rw [show (P.mG : ℝ) = (P.n : ℝ) * (P.width : ℝ) by simp [BGG14Params.mG]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmR (by positivity)) (by positivity)
  have h2sG : (0 : ℝ) ≤ 2 * (P.sGSq : ℝ) := by linarith
  have hhalf : 2 * (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ (P.sSq : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith [hs1]) h2sG).trans hdouble
  have h1s1 : (1 : ℝ) ≤ 1 + trapdoorSpectralNorm R ^ 2 := by
    linarith [sq_nonneg (trapdoorSpectralNorm R)]
  have hprod5 : (5 : ℝ) ≤ (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) := by nlinarith
  have hsqrt_diff : (1 : ℝ) ≤
      Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hdiv3 : 3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) ≤ 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hsqrt_s : Real.sqrt (P.sSq : ℝ) ≤ (P.sSq : ℝ) :=
    (Real.sqrt_le_left (by nlinarith)).mpr (by nlinarith)
  have hsqrt_sG : (1 : ℝ) ≤ Real.sqrt (P.sGSq : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod : Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.sGSq : ℝ) ≤
      (P.sSq : ℝ) := by
    rw [← Real.sqrt_mul (by linarith [h1s1])]
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans hsqrt_s
  have hsqrt_r : Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) ≤ (P.sSq : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsqrt_sG (Real.sqrt_nonneg (1 + trapdoorSpectralNorm R ^ 2))
    linarith
  exact ⟨hhalf, hdiv3, hsqrt_s, hprod, hsqrt_r⟩

private theorem keyEntryBound_real_ge {P : BGG14Params} {m : ℕ} (hm : m ≤ P.mA)
    (hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (R : _root_.Matrix (Fin m) (Fin P.n × Fin P.width) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ (P.mG + 1) ^ P.maxDepth) :
    (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (P.sSq : ℝ) ∧
    Real.sqrt (P.sSq : ℝ) * Real.sqrt (P.mKey : ℕ) *
        ((P.tail : ℝ) +
          3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
      Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.mG : ℕ) *
        ((P.tail : ℝ) * Real.sqrt (P.sGSq : ℝ) + 3 * Real.sqrt 5) ≤ (keyEntryBound P : ℝ) := by
  obtain ⟨hhalf, hdiv3, hsqrt_s, hprod_le, hsqrt_r⟩ := keyEntryBound_gap_aux hm hsG5 hdouble R hR
  have h1s1 : (1 : ℝ) ≤ 1 + trapdoorSpectralNorm R ^ 2 := by
    linarith [sq_nonneg (trapdoorSpectralNorm R)]
  have hsSq_pos : (0 : ℝ) ≤ (P.sSq : ℝ) := by nlinarith
  have hmKey_le : Real.sqrt (P.mKey : ℕ) ≤ (P.mKey + 1 : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) P.mKey])
  have hmG_le : Real.sqrt (P.mG : ℕ) ≤ (P.mKey + 1 : ℝ) :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_left P.mG P.mA))).trans hmKey_le
  have h3s5 : 3 * Real.sqrt 5 ≤ 7 := by
    have : Real.sqrt 5 ≤ 7 / 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith
  have hsSq_rat : (P.sSq : ℝ) ≤ (P.sSq.num.natAbs + 1 : ℝ) := by
    have hnum : (P.sSq.num : ℝ) ≤ (P.sSq.num.natAbs : ℝ) := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr Int.le_natAbs
    have hden : (1 : ℝ) ≤ (P.sSq.den : ℝ) := by exact_mod_cast P.sSq.den_pos
    rw [Rat.cast_def]
    have hdiv : (P.sSq.num : ℝ) / (P.sSq.den : ℝ) ≤ (P.sSq.num.natAbs : ℝ) :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) P.sSq.num.natAbs])
    linarith
  refine ⟨by nlinarith, ?_⟩
  have hterm1 : Real.sqrt (P.sSq : ℝ) * Real.sqrt (P.mKey : ℕ) *
      ((P.tail : ℝ) +
        3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) ≤
      (P.sSq : ℝ) * (P.mKey + 1 : ℝ) * ((P.tail : ℝ) + 3) :=
    mul_le_mul (mul_le_mul hsqrt_s hmKey_le (Real.sqrt_nonneg _) hsSq_pos)
      (by linarith) (by positivity) (by positivity)
  have hterm2 : Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.mG : ℕ) *
      ((P.tail : ℝ) * Real.sqrt (P.sGSq : ℝ) + 3 * Real.sqrt 5) ≤
      (P.sSq : ℝ) * (P.mKey + 1 : ℝ) * ((P.tail : ℝ) + 7) := by
    have ha := mul_le_mul_of_nonneg_right
      (mul_le_mul hprod_le hmG_le (Real.sqrt_nonneg _) hsSq_pos) (Nat.cast_nonneg P.tail)
    have hb := mul_le_mul (mul_le_mul hsqrt_r hmG_le (Real.sqrt_nonneg _) hsSq_pos)
      h3s5 (by positivity) (by positivity)
    linarith
  have htot : (P.sSq : ℝ) * (P.mKey + 1 : ℝ) * (2 * (P.tail : ℝ) + 10) ≤ (keyEntryBound P : ℝ) := by
    unfold keyEntryBound
    push_cast
    gcongr
  linarith

private theorem length_enc_keyVec_le {P : BGG14Params} {k : List ℤ}
    (hlen : k.length = P.mKey)
    (hbd : ∀ i : Fin P.mKey, (k.getD i.val 0).natAbs ≤ keyEntryBound P) :
    (encIntList k).length ≤ P.mKey * (2 * ((keyEntryBound P).size + 1) + 1) := by
  refine length_encList_le_mul encIntBin hlen.le fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [show k[i] = k.getD i 0 from (List.getD_eq_getElem _ _ hi).symm, length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_size (hbd ⟨i, hlen ▸ hi⟩)) 1

private theorem length_enc_mkMpk_le {P : BGG14Params} [NeZero P.modulus]
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) :
    (BGG14Mpk.enc (mkMpk P A B u)).length ≤ mpkMaxLen P := by
  have hA := length_enc_encodeModMatrix_le A
  have hB : (tableListEnc (List.ofFn fun idx => encodeModMatrix (B idx))).length ≤
      P.attrLen * (2 * tableMaxLen P.n P.mG (P.modulus.size + 1) + 1) := by
    refine length_encList_le_mul IntTable.enc (by simp) fun T hT => ?_
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hT
    exact length_enc_encodeModMatrix_le (B idx)
  have hu := length_enc_encodeModVec_le u
  unfold mpkMaxLen
  enc_len [BGG14Mpk.enc_apply, BGG14Mpk.encFields, mkMpk, encNatList]

private theorem length_enc_mkCt_le {P : BGG14Params} [NeZero P.modulus]
    (xStar : Fin P.attrLen → Bool) (c0 : Fin P.mA → ZMod P.modulus)
    (cB : Fin P.attrLen → Fin P.mG → ZMod P.modulus) (cu : ZMod P.modulus) :
    (BGG14Ct.enc (mkCt P xStar c0 cB cu)).length ≤
      ctMaxLen P.attrLen P.n P.mbar P.width P.modulus := by
  have hc0 := length_enc_encodeModVec_le c0
  have hcB : (modVecListEnc (List.ofFn fun idx => encodeModVec (cB idx))).length ≤
      P.attrLen * (2 * (P.mG * (2 * P.modulus.size + 1)) + 1) := by
    refine length_encList_le_mul (encList encNat) (by simp) fun v hv => ?_
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hv
    exact length_enc_encodeModVec_le (cB idx)
  have hcu : (encNat cu.val).length ≤ P.modulus.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size (ZMod.val_lt cu).le
  have ha : (List.ofFn xStar).length = P.attrLen := List.length_ofFn
  dsimp only [BGG14Params.mA, BGG14Params.mG] at hc0 hcB
  unfold ctMaxLen
  enc_len [BGG14Ct.enc_apply, BGG14Ct.encFields, mkCt, encNatList]

private theorem length_enc_sk_le {P : BGG14Params} [NeZero P.modulus]
    {circMaxLen : ℕ} {C : Circuit Boolean.signature P.attrLen 1}
    (hC : (boolCircuit1Enc ⟨P.attrLen, C⟩).length ≤ circMaxLen)
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    {k : List ℤ} (hlen : k.length = P.mKey)
    (hbd : ∀ i : Fin P.mKey, (k.getD i.val 0).natAbs ≤ keyEntryBound P) :
    (BGG14Sk.enc ⟨⟨P.attrLen, C⟩, k, List.ofFn fun idx => encodeModMatrix (B idx),
      P.modulus, P.n, P.width, P.mbar⟩).length ≤ skMaxLen P circMaxLen := by
  have hk := length_enc_keyVec_le hlen hbd
  have hB : (tableListEnc (List.ofFn fun idx => encodeModMatrix (B idx))).length ≤
      P.attrLen * (2 * tableMaxLen P.n P.mG (P.modulus.size + 1) + 1) := by
    refine length_encList_le_mul IntTable.enc (by simp) fun T hT => ?_
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hT
    exact length_enc_encodeModMatrix_le (B idx)
  have hq : (encNat P.modulus).length = P.modulus.size := length_encNat_eq_size P.modulus
  unfold skMaxLen
  enc_len [BGG14Sk.enc_apply, BGG14Sk.encFields]

private theorem length_enc_selectiveView_le {P : BGG14Params}
    {circListLen : ℕ} {v : SelectiveView}
    (hmpk : (BGG14Mpk.enc v.mpk).length ≤ mpkMaxLen P)
    (hkeysLen : v.keys.length ≤ circListLen)
    (hkeys : ∀ sk ∈ v.keys, (BGG14Sk.enc sk).length ≤ skMaxLen P circListLen)
    (hct : (BGG14Ct.enc v.ct).length ≤ ctMaxLen P.attrLen P.n P.mbar P.width P.modulus) :
    (SelectiveView.enc v).length ≤ viewMaxLen P circListLen := by
  have hkList : (encList BGG14Sk.enc v.keys).length ≤
      circListLen * (2 * skMaxLen P circListLen + 1) :=
    length_encList_le_mul BGG14Sk.enc hkeysLen hkeys
  unfold viewMaxLen
  enc_len [SelectiveView.enc_apply, SelectiveView.encFields]

private noncomputable def keyGenRightProg (P : BGG14Params)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) (xStar : Fin P.attrLen → Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (C : Circuit Boolean.signature P.attrLen 1) : ProbComp BGG14Sk := do
  let matB := List.ofFn fun idx => encodeModMatrix (B idx)
  let M := encodeModMatrix (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width)
  let R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
  let k ← pptSampleRight
    ⟨P.modulus, P.n, P.mA, P.width, encodeModMatrix A, M, RowTable.ofMatrix (-R_C),
      encodeModVec u, P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩
  return ⟨⟨P.attrLen, C⟩, k, matB, P.modulus, P.n, P.width, P.mbar⟩

private theorem eval_keyGenRightProg (P : BGG14Params)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) (xStar : Fin P.attrLen → Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (C : Circuit Boolean.signature P.attrLen 1) :
    ProbComp.eval (keyGenRightProg P A B u xStar Rtop C) = keyGenRight P A B u xStar Rtop C := by
  simp only [keyGenRightProg, keyGenRight, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    Function.comp_def]

private theorem mapM_keyGenRight_eq_eval (P : BGG14Params)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) (xStar : Fin P.attrLen → Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) :
    circuits.mapM (keyGenRight P A B u xStar Rtop) =
      ProbComp.eval (circuits.mapM (keyGenRightProg P A B u xStar Rtop)) := by
  rw [ProbComp.eval_mapM]
  congr 1
  funext C
  exact (eval_keyGenRightProg P A B u xStar Rtop C).symm

/-- Every encoded real static selective IND-CPA view in the support of `selectiveViewReal` has
length at most `viewMaxLen P circListLen`. -/
theorem length_enc_selectiveViewReal_le {P : BGG14Params} [NeZero P.modulus]
    (hqw : P.modulus ≤ 2 ^ P.width) (htb : P.trapdoorBound ≤ (P.mG + 1) ^ P.maxDepth)
    (hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (sampleNoise : ProbComp (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool)
    {bs : List Bool}
    (hbs : bs ∈ ((ProbComp.eval (selectiveViewReal P sampleNoise xStar circuits msg)).map
      SelectiveView.enc).support) :
    bs.length ≤ viewMaxLen P
      (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length := by
  have hq : 1 ≤ P.modulus := NeZero.one_le
  set L := (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
  supp_cases hv [selectiveViewReal] with ⟨⟨mpk, msk⟩, hsetup, keys, hkeys, ct, hct, rfl⟩
  obtain ⟨hmpk_eq, hR_bd, hA_enc, hR_enc, hB_enc, hu_enc⟩ := mem_support_setup hq hsetup
  set Abar := decodeModMatrix (r := P.n) (c := P.mbar) P.modulus msk.baseA
  set R := decodeTrapdoorMatrix (mbar := P.mbar) (n := P.n) (w := P.width) msk.trapdoor
  set A := mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R 1)
  set B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus) :=
    fun idx => decodeModMatrix P.modulus
      (mpk.matB.getD idx.val (RowTable.tabulate 0 0 fun _ _ => 0))
  set u : Fin P.n → ZMod P.modulus := decodeModVec P.modulus mpk.targetU
  have hmpk_len : (BGG14Mpk.enc mpk).length ≤ mpkMaxLen P := by
    have hmpk_mk : mpk = mkMpk P A B u := by
      cases mpk
      simp only [mkMpk, BGG14Mpk.mk.injEq]
      exact ⟨hA_enc, hB_enc, hu_enc⟩
    exact hmpk_mk ▸ length_enc_mkMpk_le A B u
  have hct_len : (BGG14Ct.enc ct).length ≤ ctMaxLen P.attrLen P.n P.mbar P.width P.modulus :=
    length_encCt_le sampleNoise mpk (by simp) msg hct
  have hQle : circuits.length ≤ L := by
    simpa only [L, List.length_map] using
      Cslib.Encoding.length_le_length_encList boolCircuit1Enc
        (circuits.map fun C => ⟨P.attrLen, C⟩)
  have hfa := (ProbComp.mem_support_mapM_iff _ _ _).mp hkeys
  have hmap_len : keys.length = circuits.length := hfa.length_eq.symm
  refine length_enc_selectiveView_le hmpk_len (hmap_len ▸ hQle) (fun sk hsk => ?_) hct_len
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsk
  have hsk_mem := (List.forall₂_iff_get.mp hfa).2 i (hmap_len ▸ hi) hi
  simp only [List.get_eq_getElem] at hsk_mem
  supp_cases hsk_mem [keyGen] with ⟨k, hk, heq⟩
  rw [hmpk_eq, hA_enc, hR_enc, hu_enc,
    addFlatGadgetTable_eq_encodeModMatrix hq, hB_enc, decodeModMatrix_evalPkExec hq B _] at hk
  have hlen := (mem_support_pptSampleLeft_syndrome hq hqw Abar R _ u
    P.sSq P.sGSq P.tail P.prec P.maxTrials hk).1
  have hgap := keyEntryBound_real_ge (m := P.mbar) (Nat.le_add_right _ _) hsG5 hdouble R
    fun j p => (hR_bd j p).trans htb
  have hspos : 0 < Real.sqrt (P.sSq : ℝ) :=
    Real.sqrt_pos.mpr (by nlinarith [hgap.1, sq_nonneg (trapdoorSpectralNorm R)])
  have hbd := mem_support_pptSampleLeft_natAbs_le hq hqw Abar R _ u hspos
    (Real.sqrt_pos.mpr (by linarith))
    (Real.sq_sqrt (by linarith [Real.sqrt_pos.mp hspos] : 0 ≤ (P.sSq : ℝ))).symm
    (Real.sq_sqrt (by linarith : 0 ≤ (P.sGSq : ℝ))).symm hgap.1
    P.tail P.prec P.maxTrials (keyEntryBound P) hgap.2 hk
  have hC_len : (boolCircuit1Enc ⟨P.attrLen, circuits[i]'(hmap_len ▸ hi)⟩).length ≤ L :=
    Turing.MultiTapeTM.length_le_encList_of_mem boolCircuit1Enc
      (List.mem_map.mpr ⟨circuits[i]'(hmap_len ▸ hi), List.getElem_mem _, rfl⟩)
  dsimp only
  rw [heq, hmpk_eq, hB_enc]
  exact length_enc_sk_le hC_len B hlen hbd

private theorem length_enc_keyGenRight_le {P : BGG14Params} [NeZero P.modulus]
    (hqw : P.modulus ≤ 2 ^ P.width) (hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (xStar : Fin P.attrLen → Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (u : Fin P.n → ZMod P.modulus) {circMaxLen : ℕ}
    {C : Circuit Boolean.signature P.attrLen 1}
    (hC_len : (boolCircuit1Enc ⟨P.attrLen, C⟩).length ≤ circMaxLen)
    (hC_depth : C.depth ≤ P.maxDepth) (hC_false : C.eval Boolean.interpretation xStar 0 = false)
    {sk : BGG14Sk}
    (hsk : sk ∈ (keyGenRight P A
      (fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
        if xStar idx then flatGadget P.n P.modulus P.width else 0)
      u xStar Rtop C).support) :
    (BGG14Sk.enc sk).length ≤ skMaxLen P circMaxLen := by
  have hq : 1 ≤ P.modulus := NeZero.one_le
  set B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  set R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsk
  have hpk : evalPk P.modulus P.width B C = A * R_C.map (Int.cast : ℤ → ZMod P.modulus) := by
    simpa only [hC_false, Bool.false_eq_true, ↓reduceIte, sub_zero] using
      evalPk_eq_evalSim hq hqw A B C xStar (fun i => padTopTrapdoor (Rtop i)) (fun _ => by simp [B])
  rw [hpk, encodeModVec] at hk
  have hlen := (mem_support_pptSampleRight_syndrome hq hqw A R_C u
    P.sSq P.sGSq P.tail P.prec P.maxTrials hk).1
  have hR_bd : ∀ r p, (unflattenTrapdoor R_C r p).natAbs ≤ (P.mG + 1) ^ P.maxDepth := fun r p => by
    simpa only [unflattenTrapdoor, mul_one] using
      ((natAbs_evalSim_le B C xStar (fun i => padTopTrapdoor (Rtop i))
        (fun i => natAbs_padTopTrapdoor_le_one (Rtop i)) r (finProdFinEquiv p)).trans_eq
        (Nat.mul_one _)).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hC_depth)
  have hgap := keyEntryBound_real_ge (m := P.mA) le_rfl hsG5 hdouble (unflattenTrapdoor R_C) hR_bd
  have hspos : 0 < Real.sqrt (P.sSq : ℝ) :=
    Real.sqrt_pos.mpr
      (by nlinarith [hgap.1, sq_nonneg (trapdoorSpectralNorm (unflattenTrapdoor R_C))])
  have hbd := mem_support_pptSampleRight_natAbs_le hq hqw A R_C u hspos
    (Real.sqrt_pos.mpr (by linarith))
    (Real.sq_sqrt (by linarith [Real.sqrt_pos.mp hspos] : 0 ≤ (P.sSq : ℝ))).symm
    (Real.sq_sqrt (by linarith : 0 ≤ (P.sGSq : ℝ))).symm hgap.1
    P.tail P.prec P.maxTrials (keyEntryBound P) hgap.2 hk
  exact length_enc_sk_le hC_len B hlen hbd

/-- Every encoded hybrid `H5` view in the support of `hybrid5` has length at most
`viewMaxLen P circListLen`. -/
theorem length_enc_hybrid5_le {P : BGG14Params} [NeZero P.modulus]
    (hqw : P.modulus ≤ 2 ^ P.width) (hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC : ∀ C ∈ circuits, C.depth ≤ P.maxDepth ∧ C.eval Boolean.interpretation xStar 0 = false)
    (msg : Bool) {bs : List Bool}
    (hbs : bs ∈ ((hybrid5 P noiseLaw xStar circuits msg).map SelectiveView.enc).support) :
    bs.length ≤ viewMaxLen P
      (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length := by
  set L := (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
  supp_cases hv [hybrid5] with ⟨A, Rtop, u, keys, hkeys, s, e0, _, eu, _, eB, _, rfl⟩
  have hQle : circuits.length ≤ L := by
    simpa only [L, List.length_map] using
      Cslib.Encoding.length_le_length_encList boolCircuit1Enc
        (circuits.map fun C => ⟨P.attrLen, C⟩)
  rw [mapM_keyGenRight_eq_eval] at hkeys
  have hfa := (ProbComp.mem_support_mapM_iff _ _ _).mp hkeys
  have hlen : keys.length = circuits.length := hfa.length_eq.symm
  refine length_enc_selectiveView_le (length_enc_mkMpk_le _ _ _) (hlen ▸ hQle) (fun sk hsk => ?_)
    (length_enc_mkCt_le _ _ _ _)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsk
  have hCmem := List.getElem_mem (l := circuits) (n := i) (hlen ▸ hi)
  have hC_len : (boolCircuit1Enc ⟨P.attrLen, circuits[i]'(hlen ▸ hi)⟩).length ≤ L :=
    Turing.MultiTapeTM.length_le_encList_of_mem boolCircuit1Enc (List.mem_map.mpr ⟨_, hCmem, rfl⟩)
  have hsk_mem := (List.forall₂_iff_get.mp hfa).2 i (hlen ▸ hi) hi
  simp only [List.get_eq_getElem, eval_keyGenRightProg] at hsk_mem
  exact length_enc_keyGenRight_le hqw hsG5 hdouble A xStar Rtop u hC_len
    (hC _ hCmem).1 (hC _ hCmem).2 hsk_mem

/-! ### 2. Private reduction state, polynomial-time transform, and LWE factoring (`H5 -> H6`) -/

private def srInputMaxLen (P : BGG14Params) : ℕ :=
  2 * P.modulus.size + 1 +
    (2 * P.n + 1 + (2 * P.mA + 1 + (2 * P.width + 1 +
      (2 * tableMaxLen P.n P.mA (P.modulus.size + 1) + 1 +
        (2 * tableMaxLen P.n P.mG (P.modulus.size + 1) + 1 +
          (2 * tableMaxLen P.mA P.mG ((P.mG + 1) * P.maxDepth + 2) + 1 +
            (2 * (P.n * (2 * P.modulus.size + 1)) + 1 +
              (2 * (encRat P.sSq).length + 1 + (2 * (encRat P.sGSq).length + 1 +
                (2 * P.tail + 1 + (2 * P.prec + 1 + P.maxTrials)))))))))))

private theorem length_enc_sampleRightInput_le {P : BGG14Params} [NeZero P.modulus]
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (M : _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (R_C : _root_.Matrix (Fin P.mA) (Fin P.mG) ℤ)
    (hR : ∀ r j, (R_C r j).natAbs ≤ (P.mG + 1) ^ P.maxDepth)
    (u : Fin P.n → ZMod P.modulus) :
    (SampleRightInput.enc ⟨P.modulus, P.n, P.mA, P.width, encodeModMatrix A, encodeModMatrix M,
      RowTable.ofMatrix (-R_C), encodeModVec u, P.sSq, P.sGSq, P.tail, P.prec,
      P.maxTrials⟩).length ≤ srInputMaxLen P := by
  have hA := length_enc_encodeModMatrix_le A
  have hM := length_enc_encodeModMatrix_le M
  have hpow : ((P.mG + 1) ^ P.maxDepth).size ≤ (P.mG + 1) * P.maxDepth + 1 := by
    refine Nat.size_le.mpr ?_
    calc (P.mG + 1) ^ P.maxDepth ≤ (2 ^ (P.mG + 1)) ^ P.maxDepth :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((P.mG + 1) * P.maxDepth) := (pow_mul 2 _ _).symm
      _ < 2 ^ ((P.mG + 1) * P.maxDepth + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hT : (IntTable.enc (RowTable.ofMatrix (-R_C))).length ≤
      tableMaxLen P.mA P.mG ((P.mG + 1) * P.maxDepth + 2) :=
    (length_enc_ofMatrix_le (-R_C) (B := (P.mG + 1) ^ P.maxDepth)
      fun r j => by simpa using hR r j).trans (by
      unfold tableMaxLen
      have : ((P.mG + 1) ^ P.maxDepth).size + 1 ≤ (P.mG + 1) * P.maxDepth + 2 := by omega
      gcongr)
  have hu := length_enc_encodeModVec_le u
  have hq : (encNat P.modulus).length = P.modulus.size := length_encNat_eq_size P.modulus
  unfold srInputMaxLen
  enc_len [SampleRightInput.enc_apply, SampleRightInput.encFields, encNatList]

private def srCoinLen (c_sr d_sr : ℕ) (P : BGG14Params) : ℕ :=
  c_sr * (srInputMaxLen P + 1) ^ d_sr

private structure RedAux where
  params : BGG14Params
  xStar : List Bool
  queries : List ((Σ ℓ, Circuit Boolean.signature ℓ 1) × List Bool)
  msg : Bool
  rTopBits : List Bool
  eBFlat : List ℤ

private abbrev redQueryEnc : ((Σ ℓ, Circuit Boolean.signature ℓ 1) × List Bool) ↪ List Bool :=
  encProd boolCircuit1Enc encBits

private enc_structure redAuxEnc : RedAux where
  params : BGG14Params.enc, xStar : encBits, queries : (encList redQueryEnc),
  msg : encBool, rTopBits : encBits, eBFlat : encIntList

private def redAuxMaxLen (c_sr d_sr : ℕ) (P : BGG14Params) (circListLen : ℕ) : ℕ :=
  2 * (BGG14Params.enc P).length + 1 +
    (2 * P.attrLen + 1 +
      (2 * (circListLen * (2 * (2 * circListLen + 1 + srCoinLen c_sr d_sr P) + 1)) + 1 +
        (2 * 1 + 1 +
          (2 * (P.attrLen * P.mbar * P.mG) + 1 +
            P.attrLen * P.mG * (2 * (P.smudgeBound.size + 1) + 1)))))

private theorem polynomiallyBounded_redAuxMaxLen {c_sr d_sr : ℕ}
    {P : ℕ → BGG14Params} {circListLen : ℕ → ℕ}
    (hP : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    (hC : PolynomiallyBounded circListLen) :
    PolynomiallyBounded fun κ => redAuxMaxLen c_sr d_sr (P κ) (circListLen κ) := by
  obtain ⟨hn, hmbar, hw, hq, hℓ, hD, hsSq, hsGSq, htail, hprec, hmaxT, hsm⟩ := paramsPolyBounds hP
  unfold redAuxMaxLen srCoinLen srInputMaxLen tableMaxLen BGG14Params.mA BGG14Params.mG
  fun_prop

private def rTopColDot (P : BGG14Params) (rTopBits : List Bool) (lweRows : List (List ℕ))
    (col idx j : ℕ) : ℤ :=
  ((List.range P.mbar).map fun r =>
    ((lweRows.getD r []).getD col 0 : ℤ) *
      if rTopBits.getD ((idx * P.mbar + r) * P.mG + j) false then 1 else 0).sum

private def buildMatA (P : BGG14Params) (lweRows : List (List ℕ)) : IntTable :=
  RowTable.tabulate P.n P.mA fun i c => ((lweRows.getD c []).getD (i + 1) 0 : ℤ)

private def buildTargetU (P : BGG14Params) (lweRows : List (List ℕ)) : List ℕ :=
  (List.range P.n).map fun i => (lweRows.getD P.mA []).getD (i + 1) 0

private def buildInitSims (P : BGG14Params) (rTopBits : List Bool) : List IntTable :=
  (List.range P.attrLen).map fun idx =>
    RowTable.tabulate P.mA P.mG fun r j =>
      if r < P.mbar then
        if rTopBits.getD ((idx * P.mbar + r) * P.mG + j) false then 1 else 0
      else 0

private def buildMatB (P : BGG14Params) (xStar rTopBits : List Bool)
    (lweRows : List (List ℕ)) : List IntTable :=
  (List.range P.attrLen).map fun idx =>
    RowTable.tabulate P.n P.mG fun i j =>
      (canonModNat P.modulus
        (rTopColDot P rTopBits lweRows (i + 1) idx j -
          if xStar.getD idx false then flatGadgetEntryInt P.width i j else 0) : ℤ)

private def buildCtFromLWE (P : BGG14Params) (xStar rTopBits : List Bool) (msg : Bool)
    (eBFlat : List ℤ) (lweRows : List (List ℕ)) : BGG14Ct :=
  let c0 := (List.range P.mA).map fun c => (lweRows.getD c []).getD 0 0
  let cB := (List.range P.attrLen).map fun idx =>
    (List.range P.mG).map fun j =>
      canonModNat P.modulus (rTopColDot P rTopBits lweRows 0 idx j + eBFlat.getD (idx * P.mG + j) 0)
  let cu := canonModNat P.modulus
    (((lweRows.getD P.mA []).getD 0 0 : ℤ) + if msg then ((P.modulus / 2 : ℕ) : ℤ) else 0)
  ⟨xStar, c0, cB, cu⟩

private def buildSelectiveView (evalSR : SampleRightInput → List Bool → List ℤ)
    (p : RedAux × List Bool) : SelectiveView :=
  let aux := p.1
  let P := aux.params
  let lweRows := PrimeLWE.decodeZModRows P.modulus p.2
  let matA := buildMatA P lweRows
  let targetU := buildTargetU P lweRows
  let initSims := buildInitSims P aux.rTopBits
  let matB := buildMatB P aux.xStar aux.rTopBits lweRows
  let keys := aux.queries.map fun qc =>
    let matM := addFlatGadgetTable P.n P.modulus P.width
      (evalPkExec ⟨P.modulus, P.n, P.width, matB, qc.1⟩)
    let matR := negIntTable P.mA P.mG
      (evalSimExec ⟨P.modulus, P.n, P.width, P.mA, matB, aux.xStar, initSims, qc.1⟩)
    let k := evalSR ⟨P.modulus, P.n, P.mA, P.width, matA, matM, matR, targetU,
      P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩ qc.2
    ⟨qc.1, k, matB, P.modulus, P.n, P.width, P.mbar⟩
  let ct := buildCtFromLWE P aux.xStar aux.rTopBits aux.msg aux.eBFlat lweRows
  ⟨⟨matA, matB, targetU⟩, keys, ct⟩

private def buildSelectiveViewFromLWE (evalSR : SampleRightInput → List Bool → List ℤ)
    (p : RedAux × List Bool) : List Bool :=
  SelectiveView.enc (buildSelectiveView evalSR p)

@[local fun_prop]
private theorem computableInPolyTime_rTopColDot {α : Type} {e : α ↪ List Bool}
    {P : α → BGG14Params} {rTop : α → List Bool} {rows : α → List (List ℕ)}
    {col idx j : α → ℕ}
    (hP : ComputableInPolyTime P e BGG14Params.enc)
    (hrTop : ComputableInPolyTime rTop e encBits)
    (hrows : ComputableInPolyTime rows e (encList (encList encNat)))
    (hcol : ComputableInPolyTime col e encUnary)
    (hidx : ComputableInPolyTime idx e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime
      (fun x => rTopColDot (P x) (rTop x) (rows x) (col x) (idx x) (j x)) e encIntBin := by
  polytime [rTopColDot, BGG14Params.mG]

@[local fun_prop]
private theorem computableInPolyTime_buildMatA {α : Type} {e : α ↪ List Bool}
    {P : α → BGG14Params} {rows : α → List (List ℕ)}
    (hP : ComputableInPolyTime P e BGG14Params.enc)
    (hrows : ComputableInPolyTime rows e (encList (encList encNat))) :
    ComputableInPolyTime (fun x => buildMatA (P x) (rows x)) e IntTable.enc := by
  polytime [buildMatA, BGG14Params.mA, RowTable.tabulate]

@[local fun_prop]
private theorem computableInPolyTime_buildTargetU {α : Type} {e : α ↪ List Bool}
    {P : α → BGG14Params} {rows : α → List (List ℕ)}
    (hP : ComputableInPolyTime P e BGG14Params.enc)
    (hrows : ComputableInPolyTime rows e (encList (encList encNat))) :
    ComputableInPolyTime (fun x => buildTargetU (P x) (rows x)) e encNatList := by
  polytime [buildTargetU, BGG14Params.mA]

@[local fun_prop]
private theorem computableInPolyTime_buildInitSims {α : Type} {e : α ↪ List Bool}
    {P : α → BGG14Params} {rTop : α → List Bool}
    (hP : ComputableInPolyTime P e BGG14Params.enc)
    (hrTop : ComputableInPolyTime rTop e encBits) :
    ComputableInPolyTime (fun x => buildInitSims (P x) (rTop x)) e tableListEnc := by
  polytime [buildInitSims, BGG14Params.mA, BGG14Params.mG, RowTable.tabulate]

@[local fun_prop]
private theorem computableInPolyTime_buildMatB {α : Type} {e : α ↪ List Bool}
    {P : α → BGG14Params} {xStar rTop : α → List Bool} {rows : α → List (List ℕ)}
    (hP : ComputableInPolyTime P e BGG14Params.enc)
    (hx : ComputableInPolyTime xStar e encBits)
    (hrTop : ComputableInPolyTime rTop e encBits)
    (hrows : ComputableInPolyTime rows e (encList (encList encNat))) :
    ComputableInPolyTime (fun x => buildMatB (P x) (xStar x) (rTop x) (rows x))
      e tableListEnc := by
  polytime [buildMatB, BGG14Params.mG, RowTable.tabulate]

@[local fun_prop]
private theorem computableInPolyTime_buildCtFromLWE {α : Type} {e : α ↪ List Bool}
    {P : α → BGG14Params} {xStar rTop : α → List Bool} {msg : α → Bool}
    {eB : α → List ℤ} {rows : α → List (List ℕ)}
    (hP : ComputableInPolyTime P e BGG14Params.enc)
    (hx : ComputableInPolyTime xStar e encBits)
    (hrTop : ComputableInPolyTime rTop e encBits)
    (hmsg : ComputableInPolyTime msg e encBool)
    (heB : ComputableInPolyTime eB e encIntList)
    (hrows : ComputableInPolyTime rows e (encList (encList encNat))) :
    ComputableInPolyTime (fun x => buildCtFromLWE (P x) (xStar x) (rTop x) (msg x) (eB x) (rows x))
      e BGG14Ct.enc := by
  have hdiv : ComputableInPolyTime (fun x => (P x).modulus / 2) e encNat :=
    ComputableInPolyTime.binary_div' (by polytime) (.const 2)
  polytime [buildCtFromLWE, BGG14Params.mA, BGG14Params.mG]

private def buildSRInput
    (q : (RedAux × List Bool) × ((Σ ℓ, Circuit Boolean.signature ℓ 1) × List Bool)) :
    SampleRightInput :=
  let P := q.1.1.params
  let rows := PrimeLWE.decodeZModRows P.modulus q.1.2
  let matB := buildMatB P q.1.1.xStar q.1.1.rTopBits rows
  ⟨P.modulus, P.n, P.mA, P.width, buildMatA P rows,
    addFlatGadgetTable P.n P.modulus P.width
      (evalPkExec ⟨P.modulus, P.n, P.width, matB, q.2.1⟩),
    negIntTable P.mA P.mG
      (evalSimExec ⟨P.modulus, P.n, P.width, P.mA, matB, q.1.1.xStar,
        buildInitSims P q.1.1.rTopBits, q.2.1⟩),
    buildTargetU P rows, P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩

private def buildKeyStep (evalSR : SampleRightInput → List Bool → List ℤ)
    (q : (RedAux × List Bool) × ((Σ ℓ, Circuit Boolean.signature ℓ 1) × List Bool)) : BGG14Sk :=
  let P := q.1.1.params
  let rows := PrimeLWE.decodeZModRows P.modulus q.1.2
  let matB := buildMatB P q.1.1.xStar q.1.1.rTopBits rows
  ⟨q.2.1, evalSR (buildSRInput q) q.2.2, matB, P.modulus, P.n, P.width, P.mbar⟩

private theorem computableInPolyTime_buildKeyStep
    {evalSR : SampleRightInput → List Bool → List ℤ}
    (hevalSR : ComputableInPolyTime (fun p : SampleRightInput × List Bool => evalSR p.1 p.2)
      (encProd SampleRightInput.enc encBits) encIntList) :
    ComputableInPolyTime (buildKeyStep evalSR)
      (encProd (encProd redAuxEnc encBits) redQueryEnc) BGG14Sk.enc := by
  let encQ := encProd (encProd redAuxEnc encBits) redQueryEnc
  have hrows : ComputableInPolyTime (fun q => PrimeLWE.decodeZModRows q.1.1.params.modulus q.1.2)
      encQ (encList (encList encNat)) :=
    PrimeLWE.computableInPolyTime_decodeZModRows (by polytime) (by polytime)
  have hsrIn : ComputableInPolyTime buildSRInput encQ SampleRightInput.enc := by
    polytime [buildSRInput, BGG14Params.mA, BGG14Params.mG]
  have hk := hevalSR.comp
    (hsrIn.prod (by polytime : ComputableInPolyTime (fun q => q.2.2) encQ encBits))
  exact BGG14Sk.enc_mk_polyTime (by polytime) hk (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime)

private theorem computableInPolyTime_buildSelectiveViewFromLWE
    {evalSR : SampleRightInput → List Bool → List ℤ}
    (hevalSR : ComputableInPolyTime (fun p : SampleRightInput × List Bool => evalSR p.1 p.2)
      (encProd SampleRightInput.enc encBits) encIntList) :
    ComputableInPolyTime (buildSelectiveViewFromLWE evalSR)
      (encProd redAuxEnc encBits) encBits := by
  let encP := encProd redAuxEnc encBits
  have hrows : ComputableInPolyTime (fun p => PrimeLWE.decodeZModRows p.1.params.modulus p.2)
      encP (encList (encList encNat)) :=
    PrimeLWE.computableInPolyTime_decodeZModRows (by polytime) (by polytime)
  have hkeys : ComputableInPolyTime
      (fun p : RedAux × List Bool => (buildSelectiveView evalSR p).keys)
      encP (encList BGG14Sk.enc) :=
    ComputableInPolyTime.mapWithInput (by polytime) (computableInPolyTime_buildKeyStep hevalSR)
  have hview : ComputableInPolyTime (buildSelectiveView evalSR) encP SelectiveView.enc :=
    SelectiveView.enc_mk_polyTime
      (BGG14Mpk.enc_mk_polyTime (by polytime) (by polytime) (by polytime)) hkeys (by polytime)
  exact hview.of_enc_eq fun _ => rfl

private def flattenRTop {ℓ mbar mG : ℕ}
    (Rtop : Fin ℓ → _root_.Matrix (Fin mbar) (Fin mG) Bool) : List Bool :=
  List.ofFn fun k : Fin (ℓ * mbar * mG) =>
    let p1 := finProdFinEquiv.symm k
    let p2 := finProdFinEquiv.symm p1.1
    Rtop p2.1 p2.2 p1.2

private theorem getD_flattenRTop {ℓ mbar mG idx r j : ℕ}
    (Rtop : Fin ℓ → _root_.Matrix (Fin mbar) (Fin mG) Bool)
    (hidx : idx < ℓ) (hr : r < mbar) (hj : j < mG) :
    (flattenRTop Rtop).getD ((idx * mbar + r) * mG + j) false =
      Rtop ⟨idx, hidx⟩ ⟨r, hr⟩ ⟨j, hj⟩ := by
  have h1 : idx * mbar + r < ℓ * mbar := by nlinarith
  rw [flattenRTop, Cslib.ForMathlib.List.getD_ofFn_finProd (a := ℓ * mbar) (b := mG)
    (fun p => Rtop (finProdFinEquiv.symm p.1).1 (finProdFinEquiv.symm p.1).2 p.2) false h1 hj,
    show (⟨idx * mbar + r, h1⟩ : Fin (ℓ * mbar)) = finProdFinEquiv (⟨idx, hidx⟩, ⟨r, hr⟩) from
      Fin.ext (by
        simp [finProdFinEquiv]
        ring), finProdFinEquiv.symm_apply_apply]

private theorem negIntTable_evalSimExec_eq {ℓ mA n q w : ℕ} (hq : 1 ≤ q)
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (C : Circuit Boolean.signature ℓ 1) (x : Fin ℓ → Bool)
    (R : Fin ℓ → _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    negIntTable mA (n * w) (evalSimExec ⟨q, n, w, mA, List.ofFn fun i => encodeModMatrix (B i),
      List.ofFn x, List.ofFn fun i => RowTable.ofMatrix (R i), ⟨ℓ, C⟩⟩) =
      RowTable.ofMatrix (-(evalSim q w B C x R)) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_ofMatrix _) (by simp [negIntTable]) (by simp [negIntTable])
    fun r hr c hc => ?_
  simp only [negIntTable, RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hr hc
  rw [negIntTable, RowTable.entry_tabulate_of_lt _ hr hc, RowTable.entry_ofMatrix_of_lt _ hr hc]
  have hdec := congrFun (congrFun (decodeIntMatrix_evalSimExec hq B C x R) ⟨r, hr⟩) ⟨c, hc⟩
  simpa [decodeIntMatrix] using congrArg Neg.neg hdec

private theorem getD_decodeZModRows_encMatrix {rows cols q r col : ℕ} [Fact (Nat.Prime q)]
    (M : _root_.Matrix (Fin rows) (Fin cols) (ZMod q)) (hr : r < rows) (hcol : col < cols) :
    ((PrimeLWE.decodeZModRows q (PrimeLWE.encMatrix rows cols q M)).getD r []).getD col 0 =
      (M ⟨r, hr⟩ ⟨col, hcol⟩).val := by
  simp only [PrimeLWE.decodeZModRows_encMatrix, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    hr, hcol, ↓reduceDIte, Option.getD_some]

private theorem cast_rTopColDot {P : BGG14Params} [Fact (Nat.Prime P.modulus)]
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (M : _root_.Matrix (Fin (P.mA + 1)) (Fin (P.n + 1)) (ZMod P.modulus))
    {col idx j : ℕ} (hcol : col < P.n + 1) (hidx : idx < P.attrLen) (hj : j < P.mG) :
    (rTopColDot P (flattenRTop Rtop)
        (PrimeLWE.decodeZModRows P.modulus
          (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M)) col idx j : ZMod P.modulus) =
      ((fun c : Fin P.mA => M c.castSucc ⟨col, hcol⟩) ᵥ*
        (padTopTrapdoor (Rtop ⟨idx, hidx⟩)).map (Int.cast : ℤ → ZMod P.modulus)) ⟨j, hj⟩ := by
  rw [rTopColDot, List.sum_map_range, Int.cast_sum]
  simp only [_root_.Matrix.vecMul, dotProduct, Fin.sum_univ_add, _root_.Matrix.map_apply,
    padTopTrapdoor]
  have hzero : ∑ r : Fin P.mG, M (Fin.natAdd P.mbar r).castSucc ⟨col, hcol⟩ *
      ((if h : (Fin.natAdd P.mbar r).val < P.mbar then
        ((Rtop ⟨idx, hidx⟩ ⟨(Fin.natAdd P.mbar r).val, h⟩ ⟨j, hj⟩).toNat : ℤ) else 0 : ℤ) :
          ZMod P.modulus) = 0 := Finset.sum_eq_zero fun r _ => by simp
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrA : r.val < P.mA + 1 := by
    have := r.isLt
    simp only [BGG14Params.mA] at *
    omega
  rw [getD_decodeZModRows_encMatrix M hrA hcol, getD_flattenRTop Rtop hidx r.isLt hj,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [Fin.val_castAdd, r.isLt, ↓reduceDIte, Fin.eta]
  cases Rtop ⟨idx, hidx⟩ r ⟨j, hj⟩
  · simp
  · simp [show (Fin.castAdd (P.n * P.width) r).castSucc = ⟨r.val, hrA⟩ from rfl]

private theorem tabulate_eq_encodeModMatrix {r c q : ℕ} {f : ℕ → ℕ → ℤ}
    {M : _root_.Matrix (Fin r) (Fin c) (ZMod q)}
    (h : ∀ (i : Fin r) (j : Fin c), f i.val j.val = ((M i j).val : ℤ)) :
    RowTable.tabulate r c f = encodeModMatrix M := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_tabulate _ _ _) (by simp [encodeModMatrix]) (by simp [encodeModMatrix])
    fun i hi j hj => ?_
  simp only [RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hi hj
  rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hj, RowTable.entry_tabulate_of_lt _ hi hj]
  simpa [hi, hj] using h ⟨i, hi⟩ ⟨j, hj⟩

private theorem buildMatB_eq {P : BGG14Params} [Fact (Nat.Prime P.modulus)]
    (xStar : Fin P.attrLen → Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (M : _root_.Matrix (Fin (P.mA + 1)) (Fin (P.n + 1)) (ZMod P.modulus)) :
    let A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus) := fun i c => M c.castSucc i.succ
    let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
      if xStar idx then flatGadget P.n P.modulus P.width else 0
    buildMatB P (List.ofFn xStar) (flattenRTop Rtop)
      (PrimeLWE.decodeZModRows P.modulus
        (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M)) =
      List.ofFn fun idx => encodeModMatrix (B idx) := by
  intro A B
  have hq : 1 ≤ P.modulus := Nat.Prime.one_le (Fact.out : Nat.Prime P.modulus)
  rw [buildMatB, List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun idx => tabulate_eq_encodeModMatrix fun i j => ?_)
  refine congrArg Nat.cast <| canonModNat_eq_val_of_cast hq ?_
  rw [Int.cast_sub, cast_rTopColDot Rtop M (Nat.succ_lt_succ i.isLt) idx.isLt j.isLt,
    List.getD_eq_getElem _ _ (by simp [idx.isLt]), List.getElem_ofFn]
  dsimp only [B]
  rw [_root_.Matrix.sub_apply, _root_.Matrix.mul_apply]
  cases xStar idx <;>
    simp [cast_flatGadgetEntryInt i j, A, Fin.succ, _root_.Matrix.vecMul, dotProduct]

private theorem buildCtFromLWE_eq {P : BGG14Params} [Fact (Nat.Prime P.modulus)]
    (xStar : Fin P.attrLen → Bool) (msg : Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (eB : Fin P.attrLen → Fin P.mG → ℤ)
    (M : _root_.Matrix (Fin (P.mA + 1)) (Fin (P.n + 1)) (ZMod P.modulus)) :
    let c0 : Fin P.mA → ZMod P.modulus := fun c => M c.castSucc 0
    let cuBase : ZMod P.modulus := M (Fin.last P.mA) 0
    let cB := fun idx => c0 ᵥ* (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) +
      fun j => (eB idx j : ZMod P.modulus)
    let cu := cuBase + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0
    buildCtFromLWE P (List.ofFn xStar) (flattenRTop Rtop) msg
      (List.ofFn fun k : Fin (P.attrLen * P.mG) =>
        eB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (PrimeLWE.decodeZModRows P.modulus
        (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M)) =
      mkCt P xStar c0 cB cu := by
  intro c0 cuBase cB cu
  have hq : 1 ≤ P.modulus := Nat.Prime.one_le (Fact.out : Nat.Prime P.modulus)
  simp only [buildCtFromLWE, mkCt, encodeModVec]
  congr 1
  · rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn (funext fun c =>
      getD_decodeZModRows_encMatrix M (by omega) (Nat.succ_pos _))
  · rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun idx => ?_)
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun j => canonModNat_eq_val_of_cast hq ?_)
    rw [Int.cast_add, cast_rTopColDot Rtop M (Nat.succ_pos _) idx.isLt j.isLt,
      Cslib.ForMathlib.List.getD_ofFn_finProd (fun p => eB p.1 p.2) 0 idx.isLt j.isLt]
    rfl
  · refine canonModNat_eq_val_of_cast hq ?_
    rw [Int.cast_add, getD_decodeZModRows_encMatrix M (Nat.lt_succ_self _) (Nat.succ_pos _),
      Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [cu, cuBase]
    cases msg <;> simp [-Int.natCast_ediv, Fin.last]

private theorem buildInitSims_eq (P : BGG14Params)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool) :
    buildInitSims P (flattenRTop Rtop) =
      List.ofFn fun idx => RowTable.ofMatrix (padTopTrapdoor (Rtop idx)) := by
  rw [buildInitSims, List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun idx => RowTable.eq_of_wellFormed_of_entry_eq
    (RowTable.wellFormed_tabulate _ _ _) (RowTable.wellFormed_ofMatrix _)
    (by simp) (by simp) fun r hr j hj => ?_)
  simp only [RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hr hj
  rw [RowTable.entry_tabulate_of_lt _ hr hj, RowTable.entry_ofMatrix_of_lt _ hr hj]
  dsimp only [padTopTrapdoor]
  by_cases hrm : r < P.mbar
  · simp only [hrm, ↓reduceDIte, ↓reduceIte, getD_flattenRTop Rtop idx.isLt hrm hj]
    cases Rtop idx ⟨r, hrm⟩ ⟨j, hj⟩ <;> rfl
  · simp [hrm]

private theorem buildSelectiveView_eq {P : BGG14Params} [Fact (Nat.Prime P.modulus)]
    (evalSR : SampleRightInput → List Bool → List ℤ)
    (xStar : Fin P.attrLen → Bool) (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (msg : Bool) (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (eB : Fin P.attrLen → Fin P.mG → ℤ) (coins : List (List Bool))
    (M : _root_.Matrix (Fin (P.mA + 1)) (Fin (P.n + 1)) (ZMod P.modulus)) :
    let A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus) := fun i c => M c.castSucc i.succ
    let u : Fin P.n → ZMod P.modulus := fun i => M (Fin.last P.mA) i.succ
    let c0 : Fin P.mA → ZMod P.modulus := fun c => M c.castSucc 0
    let cuBase : ZMod P.modulus := M (Fin.last P.mA) 0
    let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
      if xStar idx then flatGadget P.n P.modulus P.width else 0
    let cB := fun idx => c0 ᵥ* (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) +
      fun j => (eB idx j : ZMod P.modulus)
    let cu := cuBase + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0
    let aux : RedAux := ⟨P, List.ofFn xStar,
      List.zipWith (fun C coin => (⟨P.attrLen, C⟩, coin)) circuits coins,
      msg, flattenRTop Rtop,
      List.ofFn fun k : Fin (P.attrLen * P.mG) =>
        eB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2⟩
    buildSelectiveView evalSR (aux, PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M) =
      ⟨mkMpk P A B u,
        List.zipWith (fun C coin =>
          let matM := encodeModMatrix
            (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width)
          let R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
          let k := evalSR ⟨P.modulus, P.n, P.mA, P.width, encodeModMatrix A, matM,
            RowTable.ofMatrix (-R_C), encodeModVec u, P.sSq, P.sGSq, P.tail, P.prec,
            P.maxTrials⟩ coin
          ⟨⟨P.attrLen, C⟩, k, List.ofFn fun i => encodeModMatrix (B i),
            P.modulus, P.n, P.width, P.mbar⟩) circuits coins,
        mkCt P xStar c0 cB cu⟩ := by
  intro A u c0 cuBase B cB cu aux
  have hq : 1 ≤ P.modulus := Nat.Prime.one_le (Fact.out : Nat.Prime P.modulus)
  have hmatA : buildMatA P (PrimeLWE.decodeZModRows P.modulus
      (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M)) = encodeModMatrix A :=
    tabulate_eq_encodeModMatrix fun i c => by
      rw [getD_decodeZModRows_encMatrix M (by omega) (by omega)]
      rfl
  have htargetU : buildTargetU P (PrimeLWE.decodeZModRows P.modulus
      (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M)) = encodeModVec u :=
    (List.map_range_eq_ofFn _ _).trans (congrArg List.ofFn (funext fun i =>
      getD_decodeZModRows_encMatrix M (Nat.lt_succ_self _) (by omega)))
  simp only [buildSelectiveView, hmatA, htargetU, buildInitSims_eq P Rtop,
    buildMatB_eq xStar Rtop M, buildCtFromLWE_eq xStar msg Rtop eB M, mkMpk, aux, List.map_zipWith]
  congr 1
  refine congrArg (fun f => List.zipWith f circuits coins) (funext fun C => funext fun coin => ?_)
  rw [addFlatGadgetTable_eq_encodeModMatrix hq, decodeModMatrix_evalPkExec hq B C,
    negIntTable_evalSimExec_eq hq B C xStar (fun i => padTopTrapdoor (Rtop i))]

private noncomputable def redAuxLaw (c_sr d_sr : ℕ) (P : BGG14Params)
    (xStar : Fin P.attrLen → Bool) (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (msg : Bool) : PMF RedAux := do
  let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
  let eB ← boxErrorLaw P
  let tape ← BitString.uniformList (circuits.length * srCoinLen c_sr d_sr P)
  return ⟨P, List.ofFn xStar,
    List.zipWith (fun C coin => (⟨P.attrLen, C⟩, coin)) circuits
      (BitString.listRows circuits.length (srCoinLen c_sr d_sr P) tape),
    msg, flattenRTop Rtop,
    List.ofFn fun k : Fin (P.attrLen * P.mG) =>
      eB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2⟩

private theorem length_enc_redAuxLaw_le {c_sr d_sr : ℕ} (P : BGG14Params)
    (xStar : Fin P.attrLen → Bool) (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (msg : Bool) {a : RedAux} (ha : a ∈ (redAuxLaw c_sr d_sr P xStar circuits msg).support) :
    (redAuxEnc a).length ≤ redAuxMaxLen c_sr d_sr P
      (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length := by
  set L := (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length
  supp_cases ha [redAuxLaw] with ⟨Rtop, eB, heB, tape, _, rfl⟩
  have hQle : circuits.length ≤ L := by
    simpa only [L, List.length_map] using
      Cslib.Encoding.length_le_length_encList boolCircuit1Enc
        (circuits.map fun C => ⟨P.attrLen, C⟩)
  have hqueries : (encList redQueryEnc
      (List.zipWith (fun C coin => (⟨P.attrLen, C⟩, coin)) circuits
        (BitString.listRows circuits.length (srCoinLen c_sr d_sr P) tape))).length ≤
      L * (2 * (2 * L + 1 + srCoinLen c_sr d_sr P) + 1) := by
    refine length_encList_le_mul redQueryEnc (by simpa using hQle) fun qc hqc => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqc
    simp only [List.length_zipWith, BitString.length_listRows, min_self] at hi
    rw [List.getElem_zipWith]
    have hC_len : (boolCircuit1Enc ⟨P.attrLen, circuits[i]⟩).length ≤ L :=
      Turing.MultiTapeTM.length_le_encList_of_mem boolCircuit1Enc
        (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    have hi2 : i < (BitString.listRows circuits.length (srCoinLen c_sr d_sr P) tape).length := by
      simp [hi]
    have hcoin_len :
        ((BitString.listRows circuits.length (srCoinLen c_sr d_sr P) tape)[i]'hi2).length =
          srCoinLen c_sr d_sr P :=
      BitString.length_of_mem_listRows (List.getElem_mem hi2)
    enc_len [redQueryEnc]
  have heB_len : (encIntList (List.ofFn fun k : Fin (P.attrLen * P.mG) =>
      eB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).length ≤
      P.attrLen * P.mG * (2 * (P.smudgeBound.size + 1) + 1) := by
    refine length_encList_le_mul encIntBin (by simp) fun z hz => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
    rw [length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le_size (mem_support_boxErrorLaw_natAbs_le heB _ _)) 1
  have hrTop_len : (flattenRTop Rtop).length = P.attrLen * P.mbar * P.mG := by simp [flattenRTop]
  have hx_len : (List.ofFn xStar).length = P.attrLen := List.length_ofFn
  have hmsg_len : (encBool msg).length = 1 := by cases msg <;> rfl
  unfold redAuxMaxLen
  enc_len [redAuxEnc_apply, redAuxEncFields]

private theorem mapM_keyGenRight_eq_coins {c_sr d_sr : ℕ}
    {evalSR : SampleRightInput → List Bool → List ℤ}
    (hlawSR : ∀ inp len, c_sr * ((SampleRightInput.enc inp).length + 1) ^ d_sr ≤ len →
      ProbComp.eval (pptSampleRight inp) = (BitString.uniformList len).map (evalSR inp))
    (P : BGG14Params) [NeZero P.modulus]
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (u : Fin P.n → ZMod P.modulus) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC_depth : ∀ C ∈ circuits, C.depth ≤ P.maxDepth) :
    let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
      if xStar idx then flatGadget P.n P.modulus P.width else 0
    circuits.mapM (keyGenRight P A B u xStar Rtop) =
      (BitString.uniformList (circuits.length * srCoinLen c_sr d_sr P)).map
        fun tape => List.zipWith (fun C coin =>
          let matM := encodeModMatrix
            (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width)
          let R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
          let k := evalSR ⟨P.modulus, P.n, P.mA, P.width, encodeModMatrix A, matM,
            RowTable.ofMatrix (-R_C), encodeModVec u, P.sSq, P.sGSq, P.tail, P.prec,
            P.maxTrials⟩ coin
          ⟨⟨P.attrLen, C⟩, k, List.ofFn fun i => encodeModMatrix (B i),
            P.modulus, P.n, P.width, P.mbar⟩)
          circuits (BitString.listRows circuits.length (srCoinLen c_sr d_sr P) tape) := by
  intro B
  rw [mapM_keyGenRight_eq_eval]
  refine ProbComp.eval_mapM_of_uniformList (keyGenRightProg P A B u xStar Rtop) _ _ circuits
    fun C hCm => ?_
  set R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
  have hR_bd : ∀ r j, (R_C r j).natAbs ≤ (P.mG + 1) ^ P.maxDepth := fun r j =>
    ((natAbs_evalSim_le B C xStar (fun i => padTopTrapdoor (Rtop i))
      (fun i r' j' => natAbs_padTopTrapdoor_le_one (Rtop i) r' j') r j).trans_eq
      (Nat.mul_one _)).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (hC_depth C hCm))
  have hlen := length_enc_sampleRightInput_le A
    (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width) R_C hR_bd u
  have hcoin : c_sr * ((SampleRightInput.enc ⟨P.modulus, P.n, P.mA, P.width, encodeModMatrix A,
      encodeModMatrix (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width),
      RowTable.ofMatrix (-R_C), encodeModVec u, P.sSq, P.sGSq, P.tail, P.prec,
      P.maxTrials⟩).length + 1) ^ d_sr ≤ srCoinLen c_sr d_sr P := by
    unfold srCoinLen
    gcongr
  rw [eval_keyGenRightProg]
  dsimp only [keyGenRight]
  rw [hlawSR _ _ hcoin, PMF.map_comp]
  rfl

private theorem hybrid5_eq_bind_lwe {c_sr d_sr : ℕ}
    {evalSR : SampleRightInput → List Bool → List ℤ}
    (hlawSR : ∀ inp len, c_sr * ((SampleRightInput.enc inp).length + 1) ^ d_sr ≤ len →
      ProbComp.eval (pptSampleRight inp) = (BitString.uniformList len).map (evalSR inp))
    (P : BGG14Params) [Fact (Nat.Prime P.modulus)] (noiseLaw : PMF (ZMod P.modulus))
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC_depth : ∀ C ∈ circuits, C.depth ≤ P.maxDepth) (msg : Bool) :
    (hybrid5 P noiseLaw xStar circuits msg).map SelectiveView.enc =
      (redAuxLaw c_sr d_sr P xStar circuits msg).bind fun a =>
        ((LWE.publicMatrixLaw P.n (P.mA + 1) noiseLaw).map
          (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus)).map
            fun bs => buildSelectiveViewFromLWE evalSR (a, bs) := by
  simp only [hybrid5, redAuxLaw, buildSelectiveViewFromLWE,
    mapM_keyGenRight_eq_coins hlawSR P _ _ _ xStar circuits hC_depth,
    LWE.publicMatrixLaw_succ_split, pmf_norm]
  pmf_swap with Rtop eB tape A u s e0 eu
  refine congrArg (fun v => PMF.pure (SelectiveView.enc v)) ?_
  rw [buildSelectiveView_eq]
  simp only [LWE.publicMatrix_splitPubRowEquiv_topRight,
    LWE.publicMatrix_splitPubRowEquiv_lastRight,
    LWE.publicMatrix_splitPubRowEquiv_topLeft, LWE.publicMatrix_splitPubRowEquiv_lastLeft]

private theorem hybrid6_eq_bind_lwe {c_sr d_sr : ℕ}
    {evalSR : SampleRightInput → List Bool → List ℤ}
    (hlawSR : ∀ inp len, c_sr * ((SampleRightInput.enc inp).length + 1) ^ d_sr ≤ len →
      ProbComp.eval (pptSampleRight inp) = (BitString.uniformList len).map (evalSR inp))
    (P : BGG14Params) [Fact (Nat.Prime P.modulus)]
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC_depth : ∀ C ∈ circuits, C.depth ≤ P.maxDepth) (msg : Bool) :
    (hybrid6 P xStar circuits msg).map SelectiveView.enc =
      (redAuxLaw c_sr d_sr P xStar circuits msg).bind fun a =>
        ((PMF.uniformOfFintype
          (_root_.Matrix (Fin (P.mA + 1)) (Fin (P.n + 1)) (ZMod P.modulus))).map
            (PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus)).map
              fun bs => buildSelectiveViewFromLWE evalSR (a, bs) := by
  simp only [hybrid6, redAuxLaw, buildSelectiveViewFromLWE,
    mapM_keyGenRight_eq_coins hlawSR P _ _ _ xStar circuits hC_depth,
    LWE.uniform_matrix_succ_split, pmf_norm]
  pmf_swap with Rtop eB tape A u c0 cuBase
  refine congrArg (fun v => PMF.pure (SelectiveView.enc v)) ?_
  rw [buildSelectiveView_eq]
  simp [LWE.splitMatrixRowEquiv_symm_apply]

private theorem length_enc_buildSelectiveViewFromLWE_le {c_sr d_sr : ℕ}
    {evalSR : SampleRightInput → List Bool → List ℤ}
    (hsuppSR : ∀ inp coins, evalSR inp coins ∈ (ProbComp.eval (pptSampleRight inp)).support)
    {P : BGG14Params} [Fact (Nat.Prime P.modulus)]
    (hqw : P.modulus ≤ 2 ^ P.width) (hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC : ∀ C ∈ circuits, C.depth ≤ P.maxDepth ∧ C.eval Boolean.interpretation xStar 0 = false)
    (msg : Bool) {a : RedAux} (ha : a ∈ (redAuxLaw c_sr d_sr P xStar circuits msg).support)
    (M : _root_.Matrix (Fin (P.mA + 1)) (Fin (P.n + 1)) (ZMod P.modulus)) :
    (buildSelectiveViewFromLWE evalSR
      (a, PrimeLWE.encMatrix (P.mA + 1) (P.n + 1) P.modulus M)).length ≤
      viewMaxLen P
        (encList boolCircuit1Enc (circuits.map fun C => ⟨P.attrLen, C⟩)).length := by
  supp_cases ha [redAuxLaw] with ⟨Rtop, eB, _, tape, _, rfl⟩
  rw [buildSelectiveViewFromLWE, buildSelectiveView_eq]
  refine length_enc_selectiveView_le (length_enc_mkMpk_le _ _ _) (by simp [List.length_map])
    (fun sk hsk => ?_) (length_enc_mkCt_le xStar _ _ _)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsk
  simp only [List.length_zipWith, BitString.length_listRows, min_self] at hi
  rw [List.getElem_zipWith]
  have hCmem := List.getElem_mem hi
  exact length_enc_keyGenRight_le hqw hsG5 hdouble _ xStar Rtop _
    (Turing.MultiTapeTM.length_le_encList_of_mem boolCircuit1Enc (List.mem_map.mpr ⟨_, hCmem, rfl⟩))
    (hC _ hCmem).1 (hC _ hCmem).2
    ((PMF.mem_support_map_iff _ _ _).mpr ⟨_, hsuppSR _ _, rfl⟩)

/-- Static-query explicit-exponent computational reduction step (`H5 -> H6`) under an
explicit-exponent `PrimeLWE` indistinguishability premise at reciprocal exponent `dLWE`: when both
the challenge attribute `xStar` and the queried circuit list `circuits` are fixed prior to `setup`,
`hybrid5` and `hybrid6` satisfy `SubExpCircuitIndistinguishableWithExp (dLWE + 1)`. -/
theorem subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE
    {P : ℕ → BGG14Params} [∀ κ, Fact (Nat.Prime (P κ).modulus)]
    {noiseLaw : (κ : ℕ) → PMF (ZMod (P κ).modulus)}
    {dLWE : ℕ} {wIn : ℕ → ℕ} (hwIn : PolynomiallyBounded wIn)
    (hLWE : SubExpCircuitIndistinguishableWithExp dLWE wIn
      (PrimeLWE.realEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus) noiseLaw)
      (PrimeLWE.uniformEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus)))
    (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
    (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1))
    (hP_poly : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    (hC_poly : PolynomiallyBounded fun κ =>
      (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
    (hC_valid : ∀ κ, ∀ C ∈ circuits κ,
      C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false)
    (hqw : ∀ κ, (P κ).modulus ≤ 2 ^ (P κ).width)
    (hsG5 : ∀ κ, (5 : ℝ) ≤ ((P κ).sGSq : ℝ))
    (hdouble : ∀ κ, 2 * ((P κ).sGSq : ℝ) *
      (1 + ((P κ).mA : ℝ) * ((P κ).mG : ℝ) *
        ((((P κ).mG + 1) ^ (P κ).maxDepth : ℕ) : ℝ) ^ 2) ≤ ((P κ).sSq : ℝ))
    (msg : Bool) :
    SubExpCircuitIndistinguishableWithExp (dLWE + 1)
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (fun κ => (hybrid5 (P κ) (noiseLaw κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc)
      (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc) := by
  obtain ⟨c_sr, d_sr, evalSR, hevalSR, hsuppSR, hlawSR⟩ :=
    isPPTOn_pptSampleRight.exists_total_seeded_evaluator
  let H (κ j : ℕ) : PMF (List Bool) :=
    if j = 0 then (hybrid5 (P κ) (noiseLaw κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc
    else (hybrid6 (P κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc
  have hsub := SubExp.subExp_of_polyHybrid (encAux := redAuxEnc) (wIn := wIn) (hops := fun _ => 1)
    (wOut := fun κ => viewMaxLen (P κ)
      (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
    (auxMaxLen := fun κ => redAuxMaxLen c_sr d_sr (P κ)
      (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
    (A := PrimeLWE.realEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
      (fun κ => (P κ).modulus) noiseLaw)
    (B := PrimeLWE.uniformEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
      (fun κ => (P κ).modulus))
    H (fun κ _ => redAuxLaw c_sr d_sr (P κ) (xStar κ) (circuits κ) msg)
    (buildSelectiveViewFromLWE evalSR) (computableInPolyTime_buildSelectiveViewFromLWE hevalSR)
    hLWE hwIn (polynomiallyBounded_viewMaxLen hP_poly hC_poly) (by fun_prop)
    (polynomiallyBounded_redAuxMaxLen hP_poly hC_poly)
    (fun κ bs hbs => length_enc_hybrid5_le (hqw κ) (hsG5 κ) (hdouble κ)
      (noiseLaw κ) (xStar κ) (circuits κ) (hC_valid κ) msg hbs)
    (fun κ _ _ a ha => length_enc_redAuxLaw_le (P κ) (xStar κ) (circuits κ) msg ha)
    (fun κ j hj => by
      obtain rfl : j = 0 := by omega
      have h5 := hybrid5_eq_bind_lwe (c_sr := c_sr) (d_sr := d_sr) hlawSR (P κ) (noiseLaw κ)
        (xStar κ) (circuits κ) (fun C hC => (hC_valid κ C hC).1) msg
      have h6 := hybrid6_eq_bind_lwe (c_sr := c_sr) (d_sr := d_sr) hlawSR (P κ)
        (xStar κ) (circuits κ) (fun C hC => (hC_valid κ C hC).1) msg
      exact ⟨by simpa only [H, ↓reduceIte, PrimeLWE.realEnsemble] using h5,
        by simpa only [H, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          PrimeLWE.uniformEnsemble] using h6⟩)
    (fun κ _ _ a ha => by
      have hlen (μ : PMF (_root_.Matrix (Fin ((P κ).mA + 1)) (Fin ((P κ).n + 1))
          (ZMod (P κ).modulus))) : ∀ bs ∈ (μ.map (PrimeLWE.encMatrix _ _ _)).support,
          (buildSelectiveViewFromLWE evalSR (a, bs)).length ≤ _ := fun bs hbs => by
        obtain ⟨M, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        exact length_enc_buildSelectiveViewFromLWE_le hsuppSR (hqw κ) (hsG5 κ) (hdouble κ)
          (xStar κ) (circuits κ) (hC_valid κ) msg ha M
      exact ⟨hlen _, hlen _⟩)
  simpa only [H, ↓reduceIte, one_ne_zero] using hsub

/-- Static-query computational reduction step (`H5 -> H6`) under `PrimeLWE.SubExpPrimeDecisionLWE`:
when both the challenge attribute `xStar` and the queried circuit list `circuits` are fixed prior to
`setup`, `hybrid5` and `hybrid6` are sub-exponentially De Morgan circuit indistinguishable. -/
theorem subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE
    {P : ℕ → BGG14Params} [∀ κ, Fact (Nat.Prime (P κ).modulus)]
    {noise : PrimeLWE.BoundedPrimeNoise fun κ => (P κ).modulus}
    {εLWE : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
    (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1))
    (hP_poly : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    (hC_poly : PolynomiallyBounded fun κ =>
      (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
    (hC_valid : ∀ κ, ∀ C ∈ circuits κ,
      C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false)
    (hqw : ∀ κ, (P κ).modulus ≤ 2 ^ (P κ).width)
    (hsG5 : ∀ κ, (5 : ℝ) ≤ ((P κ).sGSq : ℝ))
    (hdouble : ∀ κ, 2 * ((P κ).sGSq : ℝ) *
      (1 + ((P κ).mA : ℝ) * ((P κ).mG : ℝ) *
        ((((P κ).mG + 1) ^ (P κ).maxDepth : ℕ) : ℝ) ^ 2) ≤ ((P κ).sSq : ℝ))
    (msg : Bool) :
    SubExpCircuitIndistinguishable
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (fun κ => (hybrid5 (P κ) (noise.law κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc)
      (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) msg).map SelectiveView.enc) := by
  obtain ⟨_, _, _, _, dLWE, _, hLWEsec⟩ := hLWE
  obtain ⟨_, hwIn, hinner⟩ :=
    hLWEsec (fun κ => (P κ).mA + 1) (polynomiallyBounded_mA_succ hP_poly)
  exact ⟨dLWE + 1, subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE hwIn hinner
    xStar circuits hP_poly hC_poly hC_valid hqw hsG5 hdouble msg⟩

end Cslib.Crypto.AdvancedEnc.BGG14
