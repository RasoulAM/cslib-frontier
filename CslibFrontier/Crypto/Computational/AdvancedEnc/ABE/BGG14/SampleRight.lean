/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.Construction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.CenteredBinomial.Split
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# General-Modulus `SampleRight` and Prime-Modulus Leftover Hash Regularity for BGG+14 KP-ABE

This module provides the right-trapdoor preimage sampler, general-modulus leftover-hash regularity
specializations, and canonical assembly identities needed by the BGG+14 KP-ABE selective security
reduction:

* `pptSampleRight` (`isPPTOn_pptSampleRight`, `mem_support_pptSampleRight_syndrome`,
  `mem_support_pptSampleRight_natAbs_le`, `closeTo_pptSampleRight_modCosetGaussian`,
  `closeTo_pptSampleLeft_pptSampleRight`): certified uniform strict-PPT right-trapdoor preimage
  sampler for `[A | A * R + G]` backed directly by `Cslib.Crypto.LWE.Trapdoor.pptSamplePre` with
  tag `I_n` and trapdoor `-R`, statistically close to `pptSampleLeft` within
  `2 * mp12SamplePreError`.
* `primeLhlBound`, `closeTo_primeLHL_programmed`, `closeTo_primeLHL_centeredBinomial`:
  general-modulus leftover-hash regularity over any `[NeZero q]` (in particular prime `q = p`),
  built directly on `Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binary_uniform` and
  `Cslib.ProbComp.eval_sampleCenteredBinomial_succ`.
* `mkMpk`, `mkCt`, `assembleSetupOutput_exact`, `assembleCiphertext_exact`:
  canonical algebraic encoders and exact assembly identities.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BGG14.unflattenTrapdoor`, `negIntTable`, `SampleRightInput`,
  `pptSampleRight`: general-modulus `SampleRight` adapter.
* `Cslib.Crypto.AdvancedEnc.BGG14.primeLhlBound`: general-modulus leftover-hash bound
  `mCols * √(q ^ n / 2 ^ mbar) / 2`.
* `Cslib.Crypto.AdvancedEnc.BGG14.mkMpk`, `mkCt`: canonical algebraic-to-executable encoders for
  BGG+14 master public keys and ciphertexts.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.flattenTrapdoor_unflattenTrapdoor`,
  `flattenTrapdoor_neg_unflattenTrapdoor`: `@[simp, scoped grind =]` trapdoor flattening identities.
* `Cslib.Crypto.AdvancedEnc.BGG14.isPPTOn_pptSampleRight`,
  `mem_support_pptSampleRight_syndrome`, `mem_support_pptSampleRight_natAbs_le`,
  `closeTo_pptSampleRight_modCosetGaussian`, `closeTo_pptSampleLeft_pptSampleRight`:
  PPT certificate, support guarantees, and statistical closeness to `pptSampleLeft`.
* `Cslib.Crypto.AdvancedEnc.BGG14.closeTo_primeLHL_programmed`,
  `closeTo_primeLHL_centeredBinomial`: general-modulus leftover-hash regularity for programmed
  public matrices and centered-binomial trapdoors.
* `Cslib.Crypto.AdvancedEnc.BGG14.length_enc_encodeModMatrix_le`, `length_enc_ofMatrix_le`,
  `length_enc_encodeModVec_le`: bit-length bounds for canonical matrix and vector encodings.
* `Cslib.Crypto.AdvancedEnc.BGG14.assembleSetupOutput_exact`, `assembleCiphertext_exact`:
  exact algebraic decoding identities for setup and encryption assembly.

## References

* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan,
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
  (EUROCRYPT 2014; bibliographic background; exact section/lemma locators are not audited here).
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customary Sections 5.2 and 5.4; exact paper locators are not
  audited here).
* Builds natively on `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Construction.lean`,
  `CslibFrontier/Crypto/Computational/LWE/Trapdoor/PPTSampler.lean`, and
  `CslibFrontier/Foundations/Data/BitString/Block.lean` (Samuel Schlesinger),
  `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Regularity.lean` and
  `CslibFrontier/Languages/Probabilistic/CenteredBinomial/Split.lean` (Abdulrahman Diaa,
  Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean`
  (Samuel Schlesinger, Karn Seth), and `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI,
  Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.BitString
open Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Cslib.Crypto.DualRegev Cslib.ForMathlib.ZLattice
open ProbabilityTheory Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable MPSamplePreInput

/-! ### 1. Certified `SampleRight`, support guarantees, and closeness to `SampleLeft` -/

/-- Unflatten an `mA × (n * w)` integer trapdoor matrix into `Matrix (Fin mA) (Fin n × Fin w) ℤ`. -/
@[expose] def unflattenTrapdoor {mA n w : ℕ}
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    _root_.Matrix (Fin mA) (Fin n × Fin w) ℤ :=
  fun r p => R r (finProdFinEquiv p)

/-- Flattening `unflattenTrapdoor R` recovers `R` identically. -/
@[simp, scoped grind =]
theorem flattenTrapdoor_unflattenTrapdoor {mA n w : ℕ}
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    flattenTrapdoor (unflattenTrapdoor R) = R := by
  ext r k
  change R r (finProdFinEquiv (finProdFinEquiv.symm k)) = R r k
  rw [finProdFinEquiv.apply_symm_apply]

/-- Flattening `-unflattenTrapdoor R` recovers `-R` identically. -/
@[simp, scoped grind =]
theorem flattenTrapdoor_neg_unflattenTrapdoor {mA n w : ℕ}
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    flattenTrapdoor (-unflattenTrapdoor R) = -R := by
  ext r k
  change -(R r (finProdFinEquiv (finProdFinEquiv.symm k))) = -(R r k)
  rw [finProdFinEquiv.apply_symm_apply]

private theorem trapdoorSpectralNorm_neg {mA n w : ℕ}
    (R : _root_.Matrix (Fin mA) (Fin n × Fin w) ℤ) :
    trapdoorSpectralNorm (-R) = trapdoorSpectralNorm R := by
  have hclm : intMatrixCLM (-R) = -intMatrixCLM R := by
    ext x r; simp [intMatrixCLM_apply, _root_.Matrix.mulVec, dotProduct]
  have hnorm (x) : ‖intMatrixCLM (-R) x‖ = ‖intMatrixCLM R x‖ := by simp [hclm]
  exact le_antisymm
    (trapdoorSpectralNorm_le_of_bound (-R) (trapdoorSpectralNorm_nonneg R) fun x =>
      hnorm x ▸ norm_intMatrixCLM_le R x)
    (trapdoorSpectralNorm_le_of_bound R (trapdoorSpectralNorm_nonneg (-R)) fun x =>
      (hnorm x).symm ▸ norm_intMatrixCLM_le (-R) x)

private def hcatIntTable (n mA mG : ℕ) (A M : IntTable) : IntTable :=
  RowTable.tabulate n (mA + mG) fun i c =>
    if c < mA then A.entry i c else M.entry i (c - mA)

/-- Entrywise negation of an `mA × mG` `IntTable`. -/
@[expose] def negIntTable (mA mG : ℕ) (T : IntTable) : IntTable :=
  RowTable.tabulate mA mG fun r c => -T.entry r c

/-- Runtime input bundle for `pptSampleRight`: samples a short preimage `k` of `u` under
`[A | M]` where `M = G - A * negTrapR` has `I_n`-tag trapdoor `negTrapR`. -/
structure SampleRightInput where
  /-- Modulus `q` (`1 <= q <= 2 ^ width`, binary). -/
  modulus : ℕ
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Column count `mA` of `A` (unary). -/
  mA : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Public matrix `A` of size `n × mA`. -/
  matA : IntTable
  /-- Right block `M = G - A * negTrapR` of size `n × (n * w)`. -/
  matM : IntTable
  /-- Flattened right-side trapdoor `negTrapR` of size `mA × (n * w)`. -/
  negTrapR : IntTable
  /-- Target syndrome `u : Fin n → ZMod q` encoded as canonical residues. -/
  syndrome : List ℕ
  /-- Target squared Gaussian width `s² > 0`. -/
  sSq : ℚ
  /-- Gadget squared Gaussian width `s_G² > 0`. -/
  sGSq : ℚ
  /-- Unary tail-cutoff multiplier for `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic precision for `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap for `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace SampleRightInput

/-- Framing encoding of `SampleRightInput`. -/
enc_structure enc : SampleRightInput where
  modulus : encNat, n : encUnary, mA : encUnary, width : encUnary,
  matA : IntTable.enc, matM : IntTable.enc, negTrapR : IntTable.enc,
  syndrome : encNatList, sSq : encRat, sGSq : encRat,
  tail : encUnary, prec : encUnary, maxTrials : encUnary

end SampleRightInput

open scoped SampleRightInput

/-- Certified uniform strict-PPT `SampleRight` backed directly by `pptSamplePre`:
concatenates `[A | M]` and runs `pptSamplePre` with tag `I_n` and right-side trapdoor
`negTrapR`. -/
noncomputable def pptSampleRight (inp : SampleRightInput) : ProbComp (List ℤ) :=
  pptSamplePre ⟨inp.modulus, inp.width,
    hcatIntTable inp.n inp.mA (inp.n * inp.width) inp.matA inp.matM,
    inp.negTrapR, idModTable inp.n inp.modulus, inp.syndrome,
    inp.sSq, inp.sGSq, inp.tail, inp.prec, inp.maxTrials⟩

/-- Polynomial-time certificate for `negIntTable`. -/
@[fun_prop]
theorem computableInPolyTime_negIntTable {α : Type} {e : α ↪ List Bool}
    {mA mG : α → ℕ} {T : α → IntTable}
    (hmA : ComputableInPolyTime mA e encUnary) (hmG : ComputableInPolyTime mG e encUnary)
    (hT : ComputableInPolyTime T e IntTable.enc) :
    ComputableInPolyTime (fun x => negIntTable (mA x) (mG x) (T x)) e IntTable.enc := by
  polytime [negIntTable, RowTable.tabulate]

/-- Unconditional uniform strict-PPT certificate for `pptSampleRight`. -/
@[program_certificate]
theorem isPPTOn_pptSampleRight :
    IsPPTOn SampleRightInput.enc encIntList pptSampleRight := by
  have hpre : ComputableInPolyTime
      (fun inp : SampleRightInput => MPSamplePreInput.mk inp.modulus inp.width
        (hcatIntTable inp.n inp.mA (inp.n * inp.width) inp.matA inp.matM)
        inp.negTrapR (idModTable inp.n inp.modulus) inp.syndrome
        inp.sSq inp.sGSq inp.tail inp.prec inp.maxTrials)
      SampleRightInput.enc MPSamplePreInput.enc := by
    polytime [hcatIntTable, RowTable.tabulate]
  have _ := isPPTOn_pptSamplePre
  realize_ppt [pptSampleRight]

private theorem hcatIntTable_eq_encodeModMatrix {n mA mG q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (M : _root_.Matrix (Fin n) (Fin mG) (ZMod q)) :
    hcatIntTable n mA mG (encodeModMatrix A) (encodeModMatrix M) =
      encodeModMatrix (hcatModMatrix A M) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_tabulate _ _ _) (by simp [hcatIntTable, encodeModMatrix])
    (by simp [hcatIntTable, encodeModMatrix]) fun i hi c hc => ?_
  have hi' : i < n := by simpa [hcatIntTable] using hi
  have hc' : c < mA + mG := by simpa [hcatIntTable] using hc
  dsimp only [hcatIntTable, encodeModMatrix]
  rw [RowTable.entry_tabulate_of_lt _ hi' hc', RowTable.entry_tabulate_of_lt _ hi' hc']
  simp only [hi', hc', ↓reduceDIte, hcatModMatrix]
  by_cases h1 : c < mA
  · simp only [h1, ↓reduceIte, ↓reduceDIte]
    rw [RowTable.entry_tabulate_of_lt _ hi' h1]; simp [hi', h1]
  · have h2 : c - mA < mG := by omega
    simp only [h1, ↓reduceIte, ↓reduceDIte]
    rw [RowTable.entry_tabulate_of_lt _ hi' h2]; simp [hi', h2]

private theorem taggedMatrixMod_neg_unflatten_eq_hcat {n mA w q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ) :
    mpToModMatrix (taggedMatrixMod q w A (-unflattenTrapdoor R) 1) =
      hcatModMatrix A (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w) := by
  ext i c
  simp only [mpToModMatrix, taggedMatrixMod, taggedRightBlockMod, hcatModMatrix,
    _root_.Matrix.one_mul]
  by_cases hc : c.val < mA
  · have hsum : finSumFinEquiv.symm c = Sum.inl ⟨c.val, hc⟩ :=
      finSumFinEquiv.injective (Fin.ext (by simp))
    simp [hc, hsum, _root_.Matrix.fromCols_apply_inl]
  · have hcm : c.val - mA < n * w := by omega
    have hsum : finSumFinEquiv.symm c = Sum.inr ⟨c.val - mA, hcm⟩ :=
      finSumFinEquiv.injective (Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hc)]))
    simp only [hc, ↓reduceDIte, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr,
      _root_.Matrix.fromCols_apply_inr, _root_.Matrix.sub_apply, _root_.Matrix.add_apply,
      _root_.Matrix.mul_apply, flatGadget, _root_.Matrix.map_apply, _root_.Matrix.neg_apply,
      unflattenTrapdoor, Equiv.apply_symm_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
      sub_neg_eq_add, add_comm]

/-- Unconditional syndrome and length guarantee on 100% of `pptSampleRight` support. -/
theorem mem_support_pptSampleRight_syndrome {n mA w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (u : Fin n → ZMod q) (sSq sGSq : ℚ) (tail prec maxTrials : ℕ) {k : List ℤ}
    (hk : k ∈ (ProbComp.eval (pptSampleRight
      ⟨q, n, mA, w, encodeModMatrix A,
        encodeModMatrix (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w),
        RowTable.ofMatrix (-R), List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support) :
    k.length = mA + n * w ∧
      hcatModMatrix A (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w) *ᵥ
        (Int.cast ∘ fun i : Fin (mA + n * w) => k.getD i.val 0) = u := by
  simp only [pptSampleRight, hcatIntTable_eq_encodeModMatrix,
    idModTable_eq_encodeModMatrix_one hq, ← taggedMatrixMod_neg_unflatten_eq_hcat A R,
    ← flattenTrapdoor_neg_unflattenTrapdoor R] at hk
  simpa only [taggedMatrixMod_neg_unflatten_eq_hcat A R] using
    mem_support_pptSamplePre_syndrome hq hqw
      (isHTagTrapdoorMod_taggedMatrixMod q w A (-unflattenTrapdoor R) isUnit_one) (mul_one 1)
      u sSq sGSq tail prec maxTrials hk

/-- Coordinatewise `ℓ_∞` bound on 100% of `pptSampleRight` support. -/
theorem mem_support_pptSampleRight_natAbs_le {n mA w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (u : Fin n → ZMod q) {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm (unflattenTrapdoor R) ^ 2) < (sSq : ℝ))
    (tail prec maxTrials bound : ℕ)
    (hbound : s * Real.sqrt (mA + n * w : ℕ) *
        ((tail : ℝ) + 3 / Real.sqrt ((sSq : ℝ) -
          (sGSq : ℝ) * (1 + trapdoorSpectralNorm (unflattenTrapdoor R) ^ 2))) +
        Real.sqrt (1 + trapdoorSpectralNorm (unflattenTrapdoor R) ^ 2) * Real.sqrt (n * w : ℕ) *
          ((tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (bound : ℝ))
    {k : List ℤ}
    (hk : k ∈ (ProbComp.eval (pptSampleRight
      ⟨q, n, mA, w, encodeModMatrix A,
        encodeModMatrix (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w),
        RowTable.ofMatrix (-R), List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support)
    (i : Fin (mA + n * w)) :
    (k.getD i.val 0).natAbs ≤ bound := by
  simp only [pptSampleRight, hcatIntTable_eq_encodeModMatrix,
    idModTable_eq_encodeModMatrix_one hq, ← taggedMatrixMod_neg_unflatten_eq_hcat A R,
    ← flattenTrapdoor_neg_unflattenTrapdoor R] at hk
  exact mem_support_pptSamplePre_natAbs_le hq hqw
    (taggedMatrixMod q w A (-unflattenTrapdoor R) 1) (-unflattenTrapdoor R) 1 u
    hs hsG hs_eq hsG_eq (by rwa [trapdoorSpectralNorm_neg]) tail prec maxTrials bound
    (by rwa [trapdoorSpectralNorm_neg]) hk i

/-- `CloseTo` closeness of `pptSampleRight` to the ideal coset discrete Gaussian
`modCosetGaussian [A | A * R + G] s hs t`. -/
theorem closeTo_pptSampleRight_modCosetGaussian {n mA w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (R : _root_.Matrix (Fin mA) (Fin (n * w)) ℤ)
    (u : Fin n → ZMod q) {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hdouble : 2 * (sGSq : ℝ) * (1 + trapdoorSpectralNorm (unflattenTrapdoor R) ^ 2) ≤ (sSq : ℝ))
    (tail prec maxTrials : ℕ) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hδG : (1 + ε) ^ w < 2) (hsG1 : Real.sqrt 5 ≤ sG)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ sG)
    {t : Fin (mA + n * w) → ℤ}
    (ht_syn : hcatModMatrix A (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w) *ᵥ
      (Int.cast ∘ t) = u) :
    CloseTo
      ((ProbComp.eval (pptSampleRight
        ⟨q, n, mA, w, encodeModMatrix A,
          encodeModMatrix (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w),
          RowTable.ofMatrix (-R), List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0)
      (modCosetGaussian
        (hcatModMatrix A (A * R.map (Int.cast : ℤ → ZMod q) + flatGadget n q w)) s hs t)
      (Real.toNNReal (mp12SamplePreError n mA w tail prec maxTrials ε ε ε) : ℝ≥0) := by
  have hpre := closeTo_pptSamplePre_modCosetGaussian_of_double_gap hq hqw
    (isHTagTrapdoorMod_taggedMatrixMod q w A (-unflattenTrapdoor R) isUnit_one)
    (mul_one 1) hs hs_eq hsG_eq (by rwa [trapdoorSpectralNorm_neg])
    tail prec maxTrials hprec hε0 hε_half hδG hsG1 hηG (u := u) (t := t)
    (by rw [taggedMatrixMod_neg_unflatten_eq_hcat]; exact ht_syn)
  simpa only [pptSampleRight, hcatIntTable_eq_encodeModMatrix,
    idModTable_eq_encodeModMatrix_one hq, taggedMatrixMod_neg_unflatten_eq_hcat,
    flattenTrapdoor_neg_unflattenTrapdoor] using hpre

/-- Statistical indistinguishability of `pptSampleLeft` and `pptSampleRight` on the same matrix
`[A | A * R_C + G]` with left trapdoor `R_A` for `A = [Abar | G - Abar * R_A]` and right trapdoor
`-R_C` for `B_C + G = A * R_C + G`: both are close to the same coset discrete Gaussian, so they
lie within `2 * mp12SamplePreError` in `CloseTo`. -/
theorem closeTo_pptSampleLeft_pptSampleRight {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R_A : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (R_C : _root_.Matrix (Fin (mbar + n * w)) (Fin (n * w)) ℤ)
    (u : Fin n → ZMod q) {sSq sGSq : ℚ}
    (hsG5 : (5 : ℝ) ≤ (sGSq : ℝ))
    (hdoubleL : 2 * (sGSq : ℝ) * (1 + trapdoorSpectralNorm R_A ^ 2) ≤ (sSq : ℝ))
    (hdoubleR : 2 * (sGSq : ℝ) * (1 + trapdoorSpectralNorm (unflattenTrapdoor R_C) ^ 2) ≤ (sSq : ℝ))
    (tail prec maxTrials : ℕ) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδG : (1 + ε) ^ w < 2)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt (sGSq : ℝ)) :
    let A := mpToModMatrix (taggedMatrixMod q w Abar R_A 1)
    let M := A * R_C.map (Int.cast : ℤ → ZMod q) + flatGadget n q w
    CloseTo
      (ProbComp.eval (pptSampleLeft
        ⟨q, n, mbar, w, encodeModMatrix A, encodeModMatrix M,
          RowTable.ofMatrix (flattenTrapdoor R_A), List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩))
      (ProbComp.eval (pptSampleRight
        ⟨q, n, mbar + n * w, w, encodeModMatrix A, encodeModMatrix M,
          RowTable.ofMatrix (-R_C), List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩))
      (((2 : ℝ≥0) * Real.toNNReal (mp12SamplePreError n (mbar + n * w) w tail prec maxTrials
        ε ε ε) : ℝ≥0)) := by
  intro A M
  have hsG_nonneg : (0 : ℝ) ≤ (sGSq : ℝ) := by linarith
  have hsSq_pos : (0 : ℝ) < (sSq : ℝ) := by nlinarith [sq_nonneg (trapdoorSpectralNorm R_A)]
  let s : ℝ := Real.sqrt (sSq : ℝ)
  let sG : ℝ := Real.sqrt (sGSq : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr hsSq_pos
  have hs_eq : (sSq : ℝ) = s ^ 2 := (Real.sq_sqrt hsSq_pos.le).symm
  have hsG_eq : (sGSq : ℝ) = sG ^ 2 := (Real.sq_sqrt hsG_nonneg).symm
  have hsG1 : Real.sqrt 5 ≤ sG := Real.sqrt_le_sqrt hsG5
  let t : Fin (mbar + n * w + n * w) → ℤ := invertSyndromeMod q 1 (-unflattenTrapdoor R_C) u
  have ht_syn : hcatModMatrix A M *ᵥ (Int.cast ∘ t) = u := by
    rw [← taggedMatrixMod_neg_unflatten_eq_hcat A R_C]
    exact mpToModMatrix_mulVec_invertSyndromeMod hq hqw
      (isHTagTrapdoorMod_taggedMatrixMod q w A (-unflattenTrapdoor R_C) isUnit_one) (mul_one 1) u
  have hL := closeTo_pptSampleLeft_modCosetGaussian hq hqw Abar R_A M hs hs_eq hsG_eq
    hdoubleL tail prec maxTrials hprec hε0 hε_half hδG hsG1 hηG ht_syn
  have hR := (closeTo_pptSampleRight_modCosetGaussian hq hqw A R_C u hs hs_eq hsG_eq
    hdoubleR tail prec maxTrials hprec hε0 hε_half hδG hsG1 hηG ht_syn).symm
  have hvec := (hL.trans hR).map List.ofFn
  have hround {μ : PMF (List ℤ)} (hlen : ∀ l ∈ μ.support, l.length = mbar + n * w + n * w) :
      ((μ.map fun l (i : Fin (mbar + n * w + n * w)) => l.getD i.val 0).map List.ofFn) = μ := by
    rw [PMF.map_comp]
    refine (PMF.map_congr_on_support _ _ id fun l hl => ?_).trans (PMF.map_id _)
    refine List.ext_getElem (by simp [hlen l hl]) fun i _ hi2 => ?_
    simpa only [Function.comp_apply, List.getElem_ofFn, id_eq] using List.getD_eq_getElem l 0 hi2
  rw [hround fun l hl => (mem_support_pptSampleLeft_syndrome hq hqw Abar R_A M u
        sSq sGSq tail prec maxTrials hl).1,
      hround fun l hl => (mem_support_pptSampleRight_syndrome hq hqw A R_C u
        sSq sGSq tail prec maxTrials hl).1] at hvec
  exact hvec.mono (by rw [← two_mul, ENNReal.coe_mul, ENNReal.coe_ofNat])

/-! ### 2. General-modulus leftover hash lemmas -/

/-- General-modulus leftover-hash statistical distance bound
`mCols * √(q ^ n / 2 ^ mbar) / 2` for an `n × mCols` block `Abar * R` modulo `q`. -/
@[expose] noncomputable def primeLhlBound (n mbar mCols q : ℕ) : ℝ≥0 :=
  (mCols : ℝ≥0) * NNReal.sqrt ((q : ℝ≥0) ^ n / (2 : ℝ≥0) ^ mbar) / 2

private def flatBlockEquiv {ℓ a b : ℕ} {α : Type*} :
    (Fin ℓ → _root_.Matrix (Fin a) (Fin b) α) ≃ _root_.Matrix (Fin a) (Fin (ℓ * b)) α where
  toFun F i k := F (finProdFinEquiv.symm k).1 i (finProdFinEquiv.symm k).2
  invFun M idx i j := M i (finProdFinEquiv (idx, j))
  left_inv F := funext fun idx => _root_.Matrix.ext fun i j => by simp
  right_inv M := _root_.Matrix.ext fun i k => by
    change M i (finProdFinEquiv (finProdFinEquiv.symm k)) = M i k
    rw [finProdFinEquiv.apply_symm_apply]

/-- Multi-matrix programmed binary leftover-hash lemma: for any challenge attribute vector `xStar`,
`(Abar, fun i => Abar * R_top i - xStar i • G)` is within `primeLhlBound n mbar (ℓ * (n * w)) q`
of uniform `(Abar, B)` over any `[NeZero q]`. -/
theorem closeTo_primeLHL_programmed {ℓ n mbar w q : ℕ} [NeZero q]
    (xStar : Fin ℓ → Bool) :
    CloseTo
      (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin mbar) (ZMod q) ×
          (Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
        (PMF.uniformOfFintype (Fin ℓ → _root_.Matrix (Fin mbar) (Fin (n * w)) Bool)).map
          fun Rtop => (Abar, fun i =>
            Abar * (Rtop i).map (fun b => (b.toNat : ZMod q)) -
              if xStar i then flatGadget n q w else 0))
      (primeLhlBound n mbar (ℓ * (n * w)) q) := by
  let post : (_root_.Matrix (Fin n) (Fin mbar) (ZMod q) ×
        _root_.Matrix (Fin n) (Fin (ℓ * (n * w))) (ZMod q)) ≃
      (_root_.Matrix (Fin n) (Fin mbar) (ZMod q) ×
        (Fin ℓ → _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))) :=
    Equiv.prodCongr (Equiv.refl _)
      (flatBlockEquiv.symm.trans (Equiv.subRight fun i => if xStar i then flatGadget n q w else 0))
  have h := (closeTo_mul_binary_uniform n mbar q (Fin (ℓ * (n * w)))).symm.map post
  simp only [Fintype.card_fin] at h
  rw [PMF.uniformOfFintype_map_equiv] at h
  unfold primeLhlBound
  convert h using 1
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun Abar => ?_)
  relabel_uniform flatBlockEquiv with Rtop
  refine Prod.ext rfl (funext fun idx => _root_.Matrix.ext fun i j => ?_)
  change (Abar * (Rtop idx).map fun b => (b.toNat : ZMod q)) i j -
      (if xStar idx then flatGadget n q w else 0) i j =
    (Abar * (flatBlockEquiv Rtop).map fun b => (b.toNat : ZMod q)) i (finProdFinEquiv (idx, j)) -
      (if xStar idx then flatGadget n q w else 0) i j
  congr 1
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.map_apply]
  refine Finset.sum_congr rfl fun j_1 _ => ?_
  change Abar i j_1 * ((Rtop idx j_1 j).toNat : ZMod q) =
    Abar i j_1 * ((Rtop (finProdFinEquiv.symm (finProdFinEquiv (idx, j))).1 j_1
      (finProdFinEquiv.symm (finProdFinEquiv (idx, j))).2).toNat : ZMod q)
  rw [finProdFinEquiv.symm_apply_apply]

private def packTagEquiv (n mbar w q : ℕ) :
    (_root_.Matrix (Fin n) (Fin mbar) (ZMod q) ×
      _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) ≃
    _root_.Matrix (Fin n) (Fin (mbar + n * w)) (ZMod q) where
  toFun p := hcatModMatrix p.1 (flatGadget n q w - p.2)
  invFun A := (fun i j => A i (Fin.castAdd (n * w) j),
    fun i c => flatGadget n q w i c - A i (Fin.natAdd mbar c))
  left_inv := fun ⟨Abar, U⟩ => Prod.ext
    (_root_.Matrix.ext fun i j => by simp [hcatModMatrix, j.isLt])
    (_root_.Matrix.ext fun i c => by simp [hcatModMatrix])
  right_inv A := _root_.Matrix.ext fun i c => by
    dsimp only [hcatModMatrix]
    split_ifs with h
    · exact congrArg (A i) (Fin.ext rfl)
    · change flatGadget n q w i ⟨c.val - mbar, _⟩ -
          (flatGadget n q w i ⟨c.val - mbar, _⟩ - A i (Fin.natAdd mbar ⟨c.val - mbar, _⟩)) = A i c
      rw [sub_sub_cancel]
      exact congrArg (A i) (Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp h)]))

/-- General-modulus centered-binomial trapdoor leftover-hash regularity over arbitrary `[NeZero q]`
(in particular prime `q = p`): for every `1 <= η`, the `n × (mbar + n * w)` public matrix
`[Abar | G - Abar * R]` generated from uniform `Abar` and independent `sampleCenteredBinomial η`
trapdoor entries `R` is within `primeLhlBound n mbar (n * w) q` of uniform. -/
theorem closeTo_primeLHL_centeredBinomial (n mbar w q : ℕ) [NeZero q] {η : ℕ} (hη : 1 ≤ η) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
        ((PMF.piFin fun _ : Fin (mbar * (n * w)) =>
            ProbComp.eval (ProbComp.sampleCenteredBinomial η)).map
          (fun v => _root_.Matrix.of fun j p => v (finProdFinEquiv (j, finProdFinEquiv p)))).map
            fun R => mpToModMatrix (taggedMatrixMod q w Abar R 1))
      (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin (mbar + n * w)) (ZMod q)))
      (primeLhlBound n mbar (n * w) q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hη
  let eSplit : (Fin (mbar * (n * w)) → Bool × (Fin (2 * k + 1) → Bool)) ≃
      _root_.Matrix (Fin mbar) (Fin (n * w)) Bool ×
        _root_.Matrix (Fin mbar) (Fin (n * w)) (Fin (2 * k + 1) → Bool) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.prodCongr blocksEquiv blocksEquiv)
  have hpoint (S : _root_.Matrix (Fin mbar) (Fin (n * w)) (Fin (2 * k + 1) → Bool)) :
      CloseTo
        ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod q))).bind fun Abar =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin (n * w)) Bool)).map fun B =>
            packTagEquiv n mbar w q (Abar, Abar * B.map (fun b => (b.toNat : ZMod q)) +
              Abar * S.map (fun bits => (ProbComp.cbdTail k bits : ZMod q))))
        (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin (mbar + n * w)) (ZMod q)))
        (primeLhlBound n mbar (n * w) q) := by
    have h := ((closeTo_mul_binary_uniform n mbar q (Fin (n * w))).map
      (Equiv.prodCongrRight fun Abar =>
        Equiv.addRight (Abar * S.map fun bits => (ProbComp.cbdTail k bits : ZMod q)))).map
        (packTagEquiv n mbar w q)
    simp only [Fintype.card_fin] at h
    rw [PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_map_equiv] at h
    simpa only [primeLhlBound, PMF.map_bind, PMF.map_comp, Function.comp_def,
      Equiv.prodCongrRight_apply, Equiv.coe_addRight] using h
  have hbind := CloseTo.bind_right
    (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin (n * w)) (Fin (2 * k + 1) → Bool)))
    fun S _ => hpoint S
  rw [PMF.bind_const] at hbind
  convert hbind using 1
  simp_rw [ProbComp.eval_sampleCenteredBinomial_succ k]
  rw [PMF.piFin_map, PMF.piFin_const, PMF.iid_uniformOfFintype]
  have hsplit : (PMF.uniformOfFintype
      (Fin (mbar * (n * w)) → Bool × (Fin (2 * k + 1) → Bool))) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin (n * w)) (Fin (2 * k + 1) → Bool))).bind
        fun S => (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin (n * w)) Bool)).map
          fun B => eSplit.symm (B, S) := by
    relabel_uniform ← (Equiv.prodComm _ _).trans eSplit.symm with p
  simp_rw [hsplit, PMF.map_bind, PMF.map_comp]
  pmf_swap with S Abar B
  refine congrArg PMF.pure (_root_.Matrix.ext fun i c => ?_)
  simp only [mpToModMatrix, taggedMatrixMod, taggedRightBlockMod, packTagEquiv, hcatModMatrix,
    Equiv.coe_fn_mk, _root_.Matrix.one_mul, Function.comp_apply]
  by_cases hc : c.val < mbar
  · have hsum : finSumFinEquiv.symm c = Sum.inl ⟨c.val, hc⟩ :=
      finSumFinEquiv.injective (Fin.ext (by simp))
    simp [hc, hsum, _root_.Matrix.fromCols_apply_inl]
  · have hcm : c.val - mbar < n * w := by omega
    have hsum : finSumFinEquiv.symm c = Sum.inr ⟨c.val - mbar, hcm⟩ :=
      finSumFinEquiv.injective (Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hc)]))
    simp only [hc, ↓reduceDIte, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr,
      _root_.Matrix.fromCols_apply_inr, _root_.Matrix.sub_apply, _root_.Matrix.add_apply,
      flatGadget, _root_.Matrix.mul_apply, _root_.Matrix.map_apply, _root_.Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hsym := finProdFinEquiv.symm_apply_apply (j, ⟨c.val - mbar, hcm⟩)
    have hent : eSplit.symm (B, S) (finProdFinEquiv (j, ⟨c.val - mbar, hcm⟩)) =
        (B j ⟨c.val - mbar, hcm⟩, S j ⟨c.val - mbar, hcm⟩) := by
      change (B (finProdFinEquiv.symm _).1 (finProdFinEquiv.symm _).2,
        S (finProdFinEquiv.symm _).1 (finProdFinEquiv.symm _).2) = _; rw [hsym]
    rw [finProdFinEquiv.apply_symm_apply, hent, Int.cast_add, Int.cast_natCast, mul_add]

/-! ### 3. Canonical algebraic encoders and exact assembly identities -/

/-- Encodes `(A, B, u)` into a canonical `BGG14Mpk`. -/
@[expose] def mkMpk (P : BGG14Params)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) : BGG14Mpk :=
  ⟨encodeModMatrix A, List.ofFn fun idx => encodeModMatrix (B idx), encodeModVec u⟩

/-- Encodes `(xStar, c0, cB, cu)` into a canonical `BGG14Ct`. -/
@[expose] def mkCt (P : BGG14Params) (xStar : Fin P.attrLen → Bool)
    (c0 : Fin P.mA → ZMod P.modulus)
    (cB : Fin P.attrLen → Fin P.mG → ZMod P.modulus)
    (cu : ZMod P.modulus) : BGG14Ct :=
  ⟨List.ofFn xStar, encodeModVec c0, List.ofFn fun idx => encodeModVec (cB idx), cu.val⟩

private theorem trapGenPublicEntry_exact {P : BGG14Params} (hq : 1 ≤ P.modulus)
    (Abar : _root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus))
    (R_A : _root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ)
    {i c : ℕ} (hi : i < P.n) (hc : c < P.mA) :
    trapGenPublicEntry
        ⟨P.n, P.mbar, P.width, P.modulus, P.uniformPrec, P.trapdoorBound, idModTable P.n P.modulus⟩
        (encodeModMatrix Abar) (RowTable.ofMatrix (flattenTrapdoor R_A)) i c =
      ((mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1) ⟨i, hi⟩ ⟨c, hc⟩).val : ℤ) := by
  have : NeZero P.modulus := ⟨by omega⟩
  dsimp only [trapGenPublicEntry]
  by_cases hcm : c < P.mbar
  · have hsum : finSumFinEquiv.symm ⟨c, hc⟩ = Sum.inl ⟨c, hcm⟩ :=
      finSumFinEquiv.injective (Fin.ext (by simp))
    simp only [hcm, ↓reduceIte, mpToModMatrix, taggedMatrixMod, Equiv.trans_apply, hsum,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, _root_.Matrix.fromCols_apply_inl,
      encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hcm, hi, ↓reduceDIte]
  · have hcw : c - P.mbar < P.n * P.width := by simp only [BGG14Params.mA] at hc; omega
    have hw0 : P.width ≠ 0 := by intro hw; rw [hw] at hcw; simp at hcw
    have hsum : finSumFinEquiv.symm ⟨c, hc⟩ = Sum.inr ⟨c - P.mbar, hcw⟩ :=
      finSumFinEquiv.injective (Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hcm)]))
    have hdiv_lt : (c - P.mbar) / P.width < P.n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    simp only [hcm, hw0, ↓reduceIte]
    have hEq : (((idModTable P.n P.modulus).entry i ((c - P.mbar) / P.width) *
          ((2 ^ ((c - P.mbar) % P.width) : ℕ) : ℤ) -
          ((List.range P.mbar).map fun j => (encodeModMatrix Abar).entry i j *
            (RowTable.ofMatrix (flattenTrapdoor R_A)).entry j (c - P.mbar)).sum : ℤ) : ZMod _) =
        mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1) ⟨i, hi⟩ ⟨c, hc⟩ := by
      rw [idModTable_eq_encodeModMatrix_one hq, encodeModMatrix,
        RowTable.entry_tabulate_of_lt _ hi hdiv_lt, List.sum_map_range]
      simp only [hi, hdiv_lt, ↓reduceDIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, Int.cast_sum, mpToModMatrix, taggedMatrixMod, taggedRightBlockMod,
        Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr,
        _root_.Matrix.fromCols_apply_inr, _root_.Matrix.sub_apply, _root_.Matrix.one_mul,
        gadgetMatrixMod_apply, _root_.Matrix.mul_apply, _root_.Matrix.map_apply]
      congr 1
      · change ((1 : _root_.Matrix (Fin P.n) (Fin P.n) (ZMod P.modulus)) ⟨i, hi⟩
            (finProdFinEquiv.symm ⟨c - P.mbar, hcw⟩).1) * _ = _
        simp only [_root_.Matrix.one_apply, Fin.ext_iff]; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi j.isLt,
          RowTable.entry_ofMatrix_of_lt _ j.isLt hcw]
        simp [hi, j.isLt, flattenTrapdoor]
    simpa only [canonModNat, show 0 < P.modulus by omega, ↓reduceIte] using
      congrArg (Nat.cast : ℕ → ℤ) (canonModNat_eq_val_of_cast hq hEq)

/-- Exact algebraic decoding of `assembleSetupOutput` on canonical flattened draws. -/
theorem assembleSetupOutput_exact {P : BGG14Params} (hq : 1 ≤ P.modulus)
    (Abar : _root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus))
    (R_A : _root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ)
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) :
    let abarList := List.ofFn fun k : Fin (P.n * P.mbar) =>
      (Abar (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val
    let rList := List.ofFn fun k : Fin (P.mbar * P.mG) =>
      R_A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2)
    let bFlat := List.ofFn fun k : Fin (P.attrLen * (P.n * P.mG)) =>
      (B (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2).val
    let uVec := List.ofFn fun i : Fin P.n => (u i).val
    let tgOut := assembleTrapGenOutput
      ⟨P.n, P.mbar, P.width, P.modulus, P.uniformPrec, P.trapdoorBound, idModTable P.n P.modulus⟩
      abarList rList
    assembleSetupOutput P tgOut bFlat uVec =
      (mkMpk P (mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)) B u,
        ⟨mkMpk P (mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)) B u,
          encodeModMatrix Abar, RowTable.ofMatrix (flattenTrapdoor R_A)⟩) := by
  intro abarList rList bFlat uVec tgOut
  have hAbar_eq : tgOut.baseMatrix = encodeModMatrix Abar := by
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_tabulate _ _ _) (by simp [tgOut, assembleTrapGenOutput, encodeModMatrix])
      (by simp [tgOut, assembleTrapGenOutput, encodeModMatrix]) fun i hi j hj => ?_
    simp only [tgOut, assembleTrapGenOutput, RowTable.numRows_tabulate,
      RowTable.numCols_tabulate] at hi hj
    simp only [tgOut, assembleTrapGenOutput, encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hj,
      hi, hj, ↓reduceDIte]
    exact congrArg Nat.cast
      (ForMathlib.List.getD_ofFn_finProd (fun p => (Abar p.1 p.2).val) 0 hi hj)
  have hR_eq : tgOut.trapdoor = RowTable.ofMatrix (flattenTrapdoor R_A) := by
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_ofMatrix _) (by simp [tgOut, assembleTrapGenOutput])
      (by simp [tgOut, assembleTrapGenOutput]) fun j hj c hc => ?_
    simp only [tgOut, assembleTrapGenOutput, RowTable.numRows_tabulate,
      RowTable.numCols_tabulate] at hj hc
    rw [show tgOut.trapdoor.entry j c = rList.getD (j * P.mG + c) 0 from
      RowTable.entry_tabulate_of_lt _ hj hc, RowTable.entry_ofMatrix_of_lt _ hj hc]
    exact ForMathlib.List.getD_ofFn_finProd (fun p => R_A p.1 (finProdFinEquiv.symm p.2)) 0 hj hc
  have hA_eq : tgOut.publicMatrix =
      encodeModMatrix (mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)) := by
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_tabulate _ _ _) (by simp [tgOut, assembleTrapGenOutput, encodeModMatrix])
      (by simp [tgOut, assembleTrapGenOutput, encodeModMatrix]) fun i hi c hc => ?_
    simp only [tgOut, assembleTrapGenOutput, RowTable.numRows_tabulate,
      RowTable.numCols_tabulate] at hi hc
    simp only [tgOut, assembleTrapGenOutput, encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hc,
      hi, hc, ↓reduceDIte]
    change trapGenPublicEntry _ tgOut.baseMatrix tgOut.trapdoor i c = _
    rw [hAbar_eq, hR_eq]
    exact trapGenPublicEntry_exact hq Abar R_A hi hc
  have hB_eq : ((List.range P.attrLen).map fun idx =>
      RowTable.tabulate P.n P.mG fun i j => (bFlat.getD ((idx * P.n + i) * P.mG + j) 0 : ℤ)) =
      List.ofFn fun idx => encodeModMatrix (B idx) := by
    refine List.ext_getElem (by simp) fun idx h1 _ => ?_
    have hidx : idx < P.attrLen := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_tabulate _ _ _) (by simp [encodeModMatrix])
      (by simp [encodeModMatrix]) fun i hi j hj => ?_
    simp only [RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hi hj
    have hp : i * P.mG + j < P.n * P.mG := by nlinarith
    simp only [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hj, hi, hj, ↓reduceDIte]
    rw [show (idx * P.n + i) * P.mG + j = idx * (P.n * P.mG) + (i * P.mG + j) by ring,
      ForMathlib.List.getD_ofFn_finProd (a := P.attrLen) (b := P.n * P.mG)
        (fun p => (B p.1 (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2).val) 0 hidx hp,
      show (⟨i * P.mG + j, hp⟩ : Fin (P.n * P.mG)) = finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩) from
        Fin.ext (by simp [finProdFinEquiv]; ring), finProdFinEquiv.symm_apply_apply]
  simp only [assembleSetupOutput, mkMpk, encodeModVec, hA_eq, hB_eq, uVec, tgOut,
    abarList, rList, hAbar_eq, hR_eq]

private theorem assembleCiphertext_cB_exact {P : BGG14Params} (hq : 1 ≤ P.modulus)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) (xStar : Fin P.attrLen → Bool) (msg : Bool)
    (s : Fin P.n → ZMod P.modulus) (e0List : List ℕ) (euVal : ℕ)
    (eB : Fin P.attrLen → Fin P.mG → ℤ) :
    let sList := List.ofFn fun i : Fin P.n => (s i).val
    let eBFlat := List.ofFn fun k : Fin (P.attrLen * P.mG) =>
      eB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    (assembleCiphertext P (mkMpk P A B u) (List.ofFn xStar) msg sList e0List euVal eBFlat).cB =
      List.ofFn fun idx => encodeModVec
        (s ᵥ* (B idx + if xStar idx then flatGadget P.n P.modulus P.width else 0) +
          fun j => (eB idx j : ZMod P.modulus)) := by
  have : NeZero P.modulus := ⟨by omega⟩
  intro sList eBFlat
  refine List.ext_getElem (by simp [assembleCiphertext]) fun idx h1 _ => ?_
  have hidx : idx < P.attrLen := by simpa [assembleCiphertext] using h1
  simp only [assembleCiphertext, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    encodeModVec]
  refine List.ext_getElem (by simp) fun c hc _ => ?_
  have hc' : c < P.mG := by simpa using hc
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine canonModNat_eq_val_of_cast hq ?_
  rw [Int.cast_add, List.sum_map_range, Int.cast_sum,
    ForMathlib.List.getD_ofFn_finProd (fun p => eB p.1 p.2) 0 hidx hc']
  simp only [Pi.add_apply, _root_.Matrix.vecMul, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_natCast, List.getD_eq_getElem _ _ (by simp [sList, i.isLt]),
    List.getElem_ofFn, ZMod.natCast_zmod_val, Int.cast_add,
    List.getD_eq_getElem _ _ (by simp [mkMpk, hidx]), List.getD_eq_getElem _ _ (by simp [hidx])]
  simp only [mkMpk, List.getElem_ofFn, encodeModMatrix,
    RowTable.entry_tabulate_of_lt _ i.isLt hc', i.isLt, hc', ↓reduceDIte, Int.cast_natCast,
    ZMod.natCast_zmod_val, _root_.Matrix.add_apply]
  by_cases hx : xStar ⟨idx, hidx⟩ = true
  · simp [hx, cast_flatGadgetEntryInt i ⟨c, hc'⟩]
  · simp [hx]

/-- Exact algebraic decoding of `assembleCiphertext` on canonical flattened draws. -/
theorem assembleCiphertext_exact {P : BGG14Params} (hq : 1 ≤ P.modulus)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) (xStar : Fin P.attrLen → Bool) (msg : Bool)
    (s : Fin P.n → ZMod P.modulus) (e0 : Fin P.mA → ZMod P.modulus) (eu : ZMod P.modulus)
    (eB : Fin P.attrLen → Fin P.mG → ℤ) :
    let sList := List.ofFn fun i : Fin P.n => (s i).val
    let e0List := List.ofFn fun c : Fin P.mA => (e0 c).val
    let eBFlat := List.ofFn fun k : Fin (P.attrLen * P.mG) =>
      eB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    assembleCiphertext P (mkMpk P A B u) (List.ofFn xStar) msg sList e0List eu.val eBFlat =
      mkCt P xStar (s ᵥ* A + e0)
        (fun idx => s ᵥ* (B idx + if xStar idx then flatGadget P.n P.modulus P.width else 0) +
          fun j => (eB idx j : ZMod P.modulus))
        (s ⬝ᵥ u + eu + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0) := by
  have : NeZero P.modulus := ⟨by omega⟩
  intro sList e0List eBFlat
  have hs_get (i : Fin P.n) : sList.getD i.val 0 = (s i).val := by
    rw [List.getD_eq_getElem _ _ (by simp [sList, i.isLt])]; simp [sList]
  have hc0 : (assembleCiphertext P (mkMpk P A B u) (List.ofFn xStar) msg
        sList e0List eu.val eBFlat).c0 = encodeModVec (s ᵥ* A + e0) := by
    refine List.ext_getElem (by simp [assembleCiphertext, encodeModVec, BGG14Params.mA])
      fun c hc _ => ?_
    have hc' : c < P.mA := by simpa [assembleCiphertext, BGG14Params.mA] using hc
    simp only [assembleCiphertext, encodeModVec, List.getElem_map, List.getElem_range,
      List.getElem_ofFn]
    refine canonModNat_eq_val_of_cast hq ?_
    rw [Int.cast_add, List.sum_map_range, Int.cast_sum,
      List.getD_eq_getElem _ _ (by simp [e0List, hc'])]
    simp only [e0List, List.getElem_ofFn, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.add_apply,
      _root_.Matrix.vecMul, dotProduct]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_natCast, hs_get i, ZMod.natCast_zmod_val, mkMpk, encodeModMatrix,
      RowTable.entry_tabulate_of_lt _ i.isLt hc']
    simp [i.isLt, hc']
  have hcB := assembleCiphertext_cB_exact hq A B u xStar msg s e0List eu.val eB
  have hcu : (assembleCiphertext P (mkMpk P A B u) (List.ofFn xStar) msg
        sList e0List eu.val eBFlat).cu =
      (s ⬝ᵥ u + eu + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0).val := by
    simp only [assembleCiphertext]
    refine canonModNat_eq_val_of_cast hq ?_
    rw [Int.cast_add, Int.cast_add, List.sum_map_range, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    have hdot : (∑ x : Fin P.n, (((sList.getD x.val 0 : ℤ) *
        ((mkMpk P A B u).targetU.getD x.val 0 : ℤ) : ℤ) : ZMod P.modulus)) = s ⬝ᵥ u :=
      Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hs_get i,
          List.getD_eq_getElem _ _ (by simp [mkMpk, encodeModVec, i.isLt])]
        simp [mkMpk, encodeModVec]
    rw [hdot]; cases msg <;> simp [-Int.natCast_ediv]
  exact congrArg₂ (fun c0 cB => BGG14Ct.mk (List.ofFn xStar) c0 cB _) hc0 hcB |>.trans
    (congrArg (BGG14Ct.mk (List.ofFn xStar) _ _) hcu)

/-- Bit-length upper bound for encoding `encodeModMatrix M` via `IntTable.enc`. -/
theorem length_enc_encodeModMatrix_le {r c q : ℕ} [NeZero q]
    (M : _root_.Matrix (Fin r) (Fin c) (ZMod q)) :
    (IntTable.enc (encodeModMatrix M)).length ≤ tableMaxLen r c (q.size + 1) := by
  have hb : ∀ i < (encodeModMatrix M).numRows, ∀ j < (encodeModMatrix M).numCols,
      (encIntBin ((encodeModMatrix M).entry i j)).length ≤ q.size + 1 := fun i hi j hj => by
    simp only [encodeModMatrix, RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hi hj
    rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hj, length_encIntBin]
    simp only [hi, hj, ↓reduceDIte, Int.natAbs_natCast]
    exact Nat.add_le_add_right (Nat.size_le_size (ZMod.val_lt _).le) 1
  simpa only [encodeModMatrix, RowTable.numRows_tabulate, RowTable.numCols_tabulate, tableMaxLen]
    using IntTable.length_enc_le (RowTable.wellFormed_tabulate _ _ _) hb

/-- Bit-length upper bound for encoding `RowTable.ofMatrix T` via `IntTable.enc` when every entry
has absolute value at most `B`. -/
theorem length_enc_ofMatrix_le {r c B : ℕ} (T : _root_.Matrix (Fin r) (Fin c) ℤ)
    (hT : ∀ i j, (T i j).natAbs ≤ B) :
    (IntTable.enc (RowTable.ofMatrix T)).length ≤ tableMaxLen r c (B.size + 1) := by
  have hb : ∀ i < (RowTable.ofMatrix T).numRows, ∀ j < (RowTable.ofMatrix T).numCols,
      (encIntBin ((RowTable.ofMatrix T).entry i j)).length ≤ B.size + 1 := fun i hi j hj => by
    simp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] at hi hj
    rw [RowTable.entry_ofMatrix_of_lt T hi hj, length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le_size (hT ⟨i, hi⟩ ⟨j, hj⟩)) 1
  simpa only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix, tableMaxLen] using
    IntTable.length_enc_le (RowTable.wellFormed_ofMatrix T) hb

/-- Bit-length upper bound for encoding `encodeModVec v` via `encList encNat`. -/
theorem length_enc_encodeModVec_le {k q : ℕ} [NeZero q] (v : Fin k → ZMod q) :
    (encList encNat (encodeModVec v)).length ≤ k * (2 * q.size + 1) := by
  refine length_encList_le_mul encNat (by simp [encodeModVec]) fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  rw [length_encNat_eq_size]
  exact Nat.size_le_size (ZMod.val_lt (v i)).le

end Cslib.Crypto.AdvancedEnc.BGG14
