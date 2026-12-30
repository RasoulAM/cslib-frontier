/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.EvalHom
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.PPTSampler
public import CslibFrontier.Languages.Probabilistic.IntBox
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Probabilistic.IntBox
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic -- shake: keep
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# BGG+14 Key-Policy Attribute-Based Encryption Construction, Correctness, and Compactness

This module formalizes the Key-Policy Attribute-Based Encryption (KP-ABE) construction of
Boneh, Gentry, Gorbunov, Halevi, Nikolaenko, Segev, Vaikuntanathan, and Vinayagamurthy for
bounded-depth De Morgan Boolean circuits over arbitrary moduli `1 <= q <= 2 ^ w` (instantiated at
prime moduli `q = p` for the security reduction in `Security.lean`).

Key components:
* `pptSampleLeft`: certified uniform strict-PPT `SampleLeft` for `[A | M]` built directly on top of
  `Cslib.Crypto.LWE.Trapdoor.pptSamplePre` by swapping the gadget block of `A = [Abar | A_1]` past
  `M` and zero-padding the trapdoor `R_A`.
* `setup`, `keyGen`, `encrypt`, `decrypt`, and `toKPABE`: full KP-ABE algorithms embedding into
  `Cslib.Crypto.AdvancedEnc.KPABE` for depth-`<= D` circuits `Circuit Boolean.signature ℓ 1`.
* `decrypt_correct` and `toKPABE_correct`: exact zero-error decryption correctness whenever
  `4 * totalNoiseBound P noiseBound keyBound + 2 < P.modulus`.
* `ctMaxLen`, `length_encCt_le`, `polynomiallyBounded_ctMaxLen`: ciphertext compactness independent
  of circuit size `S`, polynomial in `(ℓ, n, mbar, w, q.size)`.
* `isPPTOn_pptSampleLeft`, `isPPTOn_setup`, `isPPTOn_keyGen`, `isPPTOn_encrypt`,
  `computableInPolyTime_decrypt`: unconditional uniform strict-PPT / polynomial-time certificates.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BGG14.BGG14Params`, `BGG14Mpk`, `BGG14Msk`, `BGG14Sk`, `BGG14Ct`:
  parameter, key, and ciphertext structures with `enc_structure` polytime framing encodings.
* `Cslib.Crypto.AdvancedEnc.BGG14.hcatModMatrix`, `idModTable`, `addFlatGadgetTable`,
  `SampleLeftInput`, `pptSampleLeft`: general-modulus `SampleLeft` adapter and table helpers.
* `Cslib.Crypto.AdvancedEnc.BGG14.KeyGenInput`, `EncryptInput`, `assembleSetupOutput`,
  `assembleCiphertext`, `setup`, `keyGen`, `encrypt`, `decodeBit`, `decrypt`, `toKPABE`:
  BGG+14 KP-ABE algorithms and `KPABE` record.
* `Cslib.Crypto.AdvancedEnc.BGG14.totalNoiseBound`, `ctMaxLen`: explicit decryption-noise and
  ciphertext-size bounds.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.toKPABE_setup`, `toKPABE_keyGen`, `toKPABE_encrypt`,
  `toKPABE_decrypt`: `@[simp, scoped grind =]` projection lemmas for `toKPABE`.
* `Cslib.Crypto.AdvancedEnc.BGG14.idModTable_eq_encodeModMatrix_one`,
  `addFlatGadgetTable_eq_encodeModMatrix`, `decodeBit_of_noise_bound`: table-encoding and
  threshold-decoding bridges.
* `Cslib.Crypto.AdvancedEnc.BGG14.isPPTOn_pptSampleLeft`, `mem_support_pptSampleLeft_syndrome`,
  `mem_support_pptSampleLeft_natAbs_le`, `closeTo_pptSampleLeft_modCosetGaussian`:
  PPT certificate, syndrome, shortness, and coset-Gaussian closeness for `pptSampleLeft`.
* `Cslib.Crypto.AdvancedEnc.BGG14.isPPTOn_setup`, `isPPTOn_keyGen`, `isPPTOn_encrypt`,
  `computableInPolyTime_decrypt`: efficiency certificates.
* `Cslib.Crypto.AdvancedEnc.BGG14.mem_support_setup`, `mem_support_encrypt`,
  `decrypt_correct`, `toKPABE_correct`: support specifications and exact KP-ABE correctness.
* `Cslib.Crypto.AdvancedEnc.BGG14.length_encCt_le`, `polynomiallyBounded_ctMaxLen`:
  ciphertext compactness independent of circuit size.

## References

* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan,
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
  (EUROCRYPT 2014; bibliographic background; exact section/lemma locators are not audited here).
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customary Sections 5.2 and 5.4; exact paper locators are not
  audited here).
* Builds natively on `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/EvalHom.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE.lean`, and
  `CslibFrontier/Crypto/Computational/LWE/Trapdoor/PPTSampler.lean` (Samuel Schlesinger),
  `CslibFrontier/Crypto/Computational/LWE/PrimeModulus.lean` (Samuel Schlesinger, real-roots),
  `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Basic.lean` (Karn Seth),
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger), and
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra Cslib.Probability
open Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Cslib.Crypto.DualRegev Cslib.ForMathlib.ZLattice
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable MPTrapGenInput MPTrapGenOutput MPSamplePreInput
open scoped EvalPkInput EvalCtInput

/-! ### 1. Parameters, keys, and ciphertexts -/

/-- Concrete parameter bundle for BGG+14 KP-ABE over modulus `q` (`1 <= q <= 2 ^ width`) for
`attrLen`-input De Morgan Boolean circuits of depth at most `maxDepth`. -/
structure BGG14Params where
  /-- Lattice secret dimension `n` (unary). -/
  n : ℕ
  /-- Base column count `mbar` of `Abar : n × mbar` (unary). -/
  mbar : ℕ
  /-- Gadget bit width `w` with `1 <= q <= 2 ^ w` (unary). -/
  width : ℕ
  /-- Modulus `q` (binary; prime `p` in the security reduction). -/
  modulus : ℕ
  /-- Number of Boolean attributes `ℓ` (unary). -/
  attrLen : ℕ
  /-- Supported circuit depth bound `D` (unary). -/
  maxDepth : ℕ
  /-- Extra fair-bit precision for `sampleModNat (width + uniformPrec) modulus` (unary). -/
  uniformPrec : ℕ
  /-- Centered-binomial trapdoor entry bound `η_R` (unary). -/
  trapdoorBound : ℕ
  /-- Target squared Gaussian width `s² > 0` for `SampleLeft` / `SampleRight`. -/
  sSq : ℚ
  /-- Gadget squared Gaussian width `s_G² > 0`. -/
  sGSq : ℚ
  /-- Unary tail-cutoff multiplier for `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic precision for `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap for `sampleZ`. -/
  maxTrials : ℕ
  /-- Smudging box half-width `B_smudge` for attribute ciphertexts `c_i` (binary). -/
  smudgeBound : ℕ
  /-- Fair-bit width `w_sm` for `sampleIntBox smudgeBound smudgeWidth` (unary). -/
  smudgeWidth : ℕ
  deriving DecidableEq, Repr

/-- Gadget column width `m_G = n * w`. -/
abbrev BGG14Params.mG (P : BGG14Params) : ℕ := P.n * P.width

/-- Public-matrix column count `m_A = mbar + n * w`. -/
abbrev BGG14Params.mA (P : BGG14Params) : ℕ := P.mbar + P.n * P.width

/-- Key-vector dimension `m_key = mbar + 2 * (n * w)`. -/
abbrev BGG14Params.mKey (P : BGG14Params) : ℕ := P.mbar + P.n * P.width + P.n * P.width

namespace BGG14Params

/-- Framing encoding of `BGG14Params`. -/
enc_structure enc : BGG14Params where
  n : encUnary, mbar : encUnary, width : encUnary, modulus : encNat,
  attrLen : encUnary, maxDepth : encUnary, uniformPrec : encUnary,
  trapdoorBound : encUnary, sSq : encRat, sGSq : encRat,
  tail : encUnary, prec : encUnary, maxTrials : encUnary,
  smudgeBound : encNat, smudgeWidth : encUnary

end BGG14Params

open scoped BGG14Params

/-- Master public key of BGG+14 KP-ABE: base matrix `A`, attribute matrices `B_0, ..., B_{ℓ-1}`,
and target syndrome `u`. -/
structure BGG14Mpk where
  /-- Public lattice matrix `A : n × (mbar + n * w)`. -/
  matA : IntTable
  /-- Per-attribute public matrices `B_0, ..., B_{ℓ - 1}`, each `n × (n * w)`. -/
  matB : List IntTable
  /-- Target syndrome vector `u` of length `n` in `[0, q)`. -/
  targetU : List ℕ
  deriving DecidableEq, Repr

namespace BGG14Mpk

/-- Framing encoding of `BGG14Mpk`. -/
enc_structure enc : BGG14Mpk where
  matA : IntTable.enc, matB : tableListEnc, targetU : encNatList

end BGG14Mpk

open scoped BGG14Mpk

/-- Master secret key of BGG+14 KP-ABE: master public key together with `Abar` and `R_A`. -/
structure BGG14Msk where
  /-- Master public key bundled for self-contained `KPABE.keyGen`. -/
  mpk : BGG14Mpk
  /-- Base matrix `Abar : n × mbar`. -/
  baseA : IntTable
  /-- Flattened short trapdoor `R_A : mbar × (n * w)` for `A = [Abar | G - Abar * R_A]`. -/
  trapdoor : IntTable
  deriving DecidableEq, Repr

namespace BGG14Msk

/-- Framing encoding of `BGG14Msk`. -/
enc_structure enc : BGG14Msk where
  mpk : BGG14Mpk.enc, baseA : IntTable.enc, trapdoor : IntTable.enc

end BGG14Msk

open scoped BGG14Msk

/-- Secret key for a policy circuit `C` in BGG+14 KP-ABE, bundled with the public parameters needed
for self-contained `KPABE.decrypt`. -/
structure BGG14Sk where
  /-- Policy De Morgan circuit `C` with a single output wire. -/
  circuit : Σ ℓ, Circuit Boolean.signature ℓ 1
  /-- Short preimage vector `k` of length `mbar + 2 * (n * w)` for `[A | B_C + G] * k = u`. -/
  keyVec : List ℤ
  /-- Public attribute matrices `B_0, ..., B_{ℓ - 1}`. -/
  matB : List IntTable
  /-- Modulus `q` (binary). -/
  modulus : ℕ
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Base column count `mbar` (unary). -/
  mbar : ℕ

namespace BGG14Sk

/-- Framing encoding of `BGG14Sk`. -/
enc_structure enc : BGG14Sk where
  circuit : boolCircuit1Enc, keyVec : encIntList, matB : tableListEnc,
  modulus : encNat, n : encUnary, width : encUnary, mbar : encUnary

end BGG14Sk

open scoped BGG14Sk

/-- Ciphertext of BGG+14 KP-ABE for attribute vector `x` and message bit `μ`. Its size depends only
on `(ℓ, n, mbar, w, q)` and is independent of policy circuit size `S`. -/
structure BGG14Ct where
  /-- Attribute bit string `x`. -/
  attrs : List Bool
  /-- Base LWE ciphertext vector `c_0 = s ᵥ* A + e_0` of length `mbar + n * w`. -/
  c0 : List ℕ
  /-- Per-attribute ciphertext vectors `c_i = s ᵥ* (B_i + x_i G) + e_i`, each of length `n * w`. -/
  cB : List (List ℕ)
  /-- Masked payload scalar `c_u = s ⬝ᵥ u + e_u + μ * ⌊q / 2⌋` in `[0, q)`. -/
  cu : ℕ
  deriving DecidableEq, Repr

namespace BGG14Ct

/-- Framing encoding of `BGG14Ct`. -/
enc_structure enc : BGG14Ct where
  attrs : encBits, c0 : encNatList, cB : modVecListEnc, cu : encNat

end BGG14Ct

open scoped BGG14Ct

/-! ### 2. Horizontal concatenation, column-block swap, and `pptSampleLeft` -/

/-- Horizontal concatenation `[A | M]` of `n × m₁` and `n × m₂` matrices over `ZMod q`. -/
@[expose] def hcatModMatrix {n m₁ m₂ q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin m₁) (ZMod q))
    (M : _root_.Matrix (Fin n) (Fin m₂) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin (m₁ + m₂)) (ZMod q) :=
  fun i c => if h : c.val < m₁ then A i ⟨c.val, h⟩ else M i ⟨c.val - m₁, by omega⟩

private def leftPermEquiv (mbar mG : ℕ) :
    Fin (mbar + mG + mG) ≃ Fin (mbar + mG + mG) where
  toFun i :=
    if h1 : i.val < mbar then i
    else if h2 : i.val < mbar + mG then ⟨i.val + mG, by omega⟩
    else ⟨i.val - mG, by omega⟩
  invFun i :=
    if h1 : i.val < mbar then i
    else if h2 : i.val < mbar + mG then ⟨i.val + mG, by omega⟩
    else ⟨i.val - mG, by omega⟩
  left_inv i := by
    have := i.isLt; ext; dsimp only
    by_cases h1 : i.val < mbar
    · simp [h1]
    · by_cases h2 : i.val < mbar + mG <;> simp [h1, h2] <;> split_ifs <;> simp <;> omega
  right_inv i := by
    have := i.isLt; ext; dsimp only
    by_cases h1 : i.val < mbar
    · simp [h1]
    · by_cases h2 : i.val < mbar + mG <;> simp [h1, h2] <;> split_ifs <;> simp <;> omega

private def padTrapdoor {mbar n w : ℕ} (mG : ℕ)
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    _root_.Matrix (Fin (mbar + mG)) (Fin n × Fin w) ℤ :=
  fun r p => if h : r.val < mbar then R ⟨r.val, h⟩ p else 0

private theorem trapdoorSpectralNorm_padTrapdoor {mbar n w : ℕ} (mG : ℕ)
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    trapdoorSpectralNorm (padTrapdoor mG R) = trapdoorSpectralNorm R := by
  have hnorm (x : EuclideanSpace ℝ (Fin n × Fin w)) :
      ‖intMatrixCLM (padTrapdoor mG R) x‖ = ‖intMatrixCLM R x‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    have h0 : ∑ r : Fin mG, ‖intMatrixCLM (padTrapdoor mG R) x (Fin.natAdd mbar r)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ => by
        simp [intMatrixCLM_apply, _root_.Matrix.mulVec, dotProduct, padTrapdoor]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun r _ => by
      simp [intMatrixCLM_apply, _root_.Matrix.mulVec, dotProduct, padTrapdoor, r.isLt]
  exact le_antisymm
    (trapdoorSpectralNorm_le_of_bound _ (trapdoorSpectralNorm_nonneg R) fun x =>
      hnorm x ▸ norm_intMatrixCLM_le R x)
    (trapdoorSpectralNorm_le_of_bound _ (trapdoorSpectralNorm_nonneg _) fun x =>
      (hnorm x).symm ▸ norm_intMatrixCLM_le (padTrapdoor mG R) x)

private theorem hcat_submatrix_leftPermEquiv {n mbar w q : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (M : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) :
    (hcatModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)) M).submatrix
        id (leftPermEquiv mbar (n * w)) =
      mpToModMatrix (taggedMatrixMod q w (hcatModMatrix Abar M) (padTrapdoor (n * w) R) 1) := by
  ext i c
  simp only [_root_.Matrix.submatrix_apply, id_eq, leftPermEquiv, Equiv.coe_fn_mk,
    hcatModMatrix, mpToModMatrix, taggedMatrixMod]
  by_cases h1 : c.val < mbar
  · have hlt : c.val < mbar + n * w := by omega
    have hL : finSumFinEquiv.symm (⟨c.val, hlt⟩ : Fin (mbar + n * w)) = Sum.inl ⟨c.val, h1⟩ :=
      Equiv.symm_apply_eq finSumFinEquiv |>.mpr (by ext; simp)
    have hR : finSumFinEquiv.symm c = Sum.inl ⟨c.val, hlt⟩ :=
      Equiv.symm_apply_eq finSumFinEquiv |>.mpr (by ext; simp)
    simp [h1, hlt, hL, hR, hcatModMatrix]
  · by_cases h2 : c.val < mbar + n * w
    · have hnot : ¬ c.val + n * w < mbar + n * w := by omega
      have hR : finSumFinEquiv.symm c = Sum.inl ⟨c.val, h2⟩ :=
        Equiv.symm_apply_eq finSumFinEquiv |>.mpr (by ext; simp)
      simp [h1, h2, hnot, hR, show c.val + n * w - (mbar + n * w) = c.val - mbar by omega,
        hcatModMatrix]
    · have hlt1 : c.val - n * w < mbar + n * w := by omega
      have hL : finSumFinEquiv.symm (⟨c.val - n * w, hlt1⟩ : Fin (mbar + n * w)) =
          Sum.inr ⟨c.val - n * w - mbar, by omega⟩ :=
        Equiv.symm_apply_eq finSumFinEquiv |>.mpr (by ext; simp; omega)
      have hR : finSumFinEquiv.symm c = Sum.inr ⟨c.val - (mbar + n * w), by omega⟩ :=
        Equiv.symm_apply_eq finSumFinEquiv |>.mpr (by ext; simp; omega)
      have hidx : (⟨c.val - n * w - mbar, by omega⟩ : Fin (n * w)) =
          ⟨c.val - (mbar + n * w), by omega⟩ := by ext; simp; omega
      simp only [h1, h2, ↓reduceDIte, hlt1, hL, hR, hidx, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inr, _root_.Matrix.fromCols_apply_inr, taggedRightBlockMod, _root_.Matrix.sub_apply]
      congr 1
      simp only [_root_.Matrix.mul_apply, _root_.Matrix.map_apply, Fin.sum_univ_add]
      have hzero : ∑ r : Fin (n * w), hcatModMatrix Abar M i (Fin.natAdd mbar r) *
          (padTrapdoor (n * w) R (Fin.natAdd mbar r)
            (finProdFinEquiv.symm ⟨c.val - (mbar + n * w), by omega⟩) : ZMod q) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [padTrapdoor]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun r _ => by simp [hcatModMatrix, padTrapdoor, r.isLt]

private theorem kernelLattice_perm_iff {n m q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin m) (ZMod q)) (e : Fin m ≃ Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (fun c => x (e c)) ∈ LWE.kernelLattice (A.submatrix id e) ↔
      x ∈ LWE.kernelLattice A := by
  have hmul (v : Fin m → ℤ) :
      A.submatrix id e *ᵥ (Int.cast ∘ (v ∘ e)) = A *ᵥ (Int.cast ∘ v) :=
    funext fun i => by
      simpa [_root_.Matrix.mulVec, dotProduct, Function.comp_apply] using
        e.sum_comp fun c => A i c * (v c : ZMod q)
  simp only [LWE.mem_kernelLattice, InKernelLattice]
  refine ⟨fun ⟨v, hv0, hv⟩ => ⟨v ∘ e.symm, by rw [← hmul]; simpa [Function.comp_def] using hv0,
      by ext c; simpa [LWE.intVec_apply] using congrFun (congrArg WithLp.ofLp hv) (e.symm c)⟩,
    fun ⟨v, hv0, hv⟩ => ⟨v ∘ e, by rwa [hmul],
      by ext c; simpa [LWE.intVec_apply] using congrFun (congrArg WithLp.ofLp hv) (e c)⟩⟩

private theorem modCosetGaussian_map_perm {n m q : ℕ} (A : _root_.Matrix (Fin n) (Fin m) (ZMod q))
    (e : Fin m ≃ Fin m) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) :
    (modCosetGaussian (A.submatrix id e) s hs (t ∘ e)).map (fun y => y ∘ e.symm) =
      modCosetGaussian A s hs t := by
  have hmul (v : Fin m → ℤ) :
      A.submatrix id e *ᵥ (Int.cast ∘ (v ∘ e)) = A *ᵥ (Int.cast ∘ v) :=
    funext fun i => by
      simpa [_root_.Matrix.mulVec, dotProduct, Function.comp_apply] using
        e.sum_comp fun c => A i c * (v c : ZMod q)
  have hnorm (v : Fin m → ℝ) : ‖WithLp.toLp 2 (v ∘ e)‖ = ‖WithLp.toLp 2 v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (e.sum_comp fun c => ‖v c‖ ^ 2)
  let eKer : LWE.kernelLattice (A.submatrix id e) ≃ LWE.kernelLattice A :=
    { toFun := fun v => ⟨WithLp.toLp 2 (fun c => v.val (e.symm c)),
        (kernelLattice_perm_iff A e _).mp (by convert v.property using 1; ext c; simp)⟩
      invFun := fun v => ⟨WithLp.toLp 2 (fun c => v.val (e c)),
        (kernelLattice_perm_iff A e _).mpr v.property⟩
      left_inv := fun v => Subtype.ext (by ext c; simp)
      right_inv := fun v => Subtype.ext (by ext c; simp) }
  have hmass : ZLattice.gaussianMass (LWE.kernelLattice (A.submatrix id e)) s
        (-gpvIntToEuclid (t ∘ e)) =
      ZLattice.gaussianMass (LWE.kernelLattice A) s (-gpvIntToEuclid t) := by
    unfold ZLattice.gaussianMass
    refine (tsum_congr fun v => ?_).trans
      (eKer.tsum_eq fun v => gaussianWeight s (v.val - (-gpvIntToEuclid t)))
    have h1 : v.val - (-gpvIntToEuclid (t ∘ e)) =
        WithLp.toLp 2 ((fun c => v.val (e.symm c) + (t c : ℝ)) ∘ e) := by
      ext x; simp [gpvIntToEuclid]
    have h2 : (eKer v).val - (-gpvIntToEuclid t) =
        WithLp.toLp 2 (fun c => v.val (e.symm c) + (t c : ℝ)) := by
      ext x; simp [eKer, gpvIntToEuclid]
    simp only [gaussianWeight, h1, h2, hnorm]
  let eVec : (Fin m → ℤ) ≃ (Fin m → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  ext x
  change ((modCosetGaussian (A.submatrix id e) s hs (t ∘ e)).map eVec) x = _
  rw [PMF.map_equiv_apply, modCosetGaussian_apply, modCosetGaussian_apply]
  have hgx : gaussianWeight s (gpvIntToEuclid (x ∘ e)) = gaussianWeight s (gpvIntToEuclid x) := by
    have hnx : ‖gpvIntToEuclid (x ∘ e)‖ = ‖gpvIntToEuclid x‖ := hnorm (fun c => (x c : ℝ))
    simp only [gaussianWeight, hnx]
  rw [show eVec.symm x = x ∘ e from rfl, hmul x, hmul t, hmass, hgx]

/-- Runtime input bundle for `pptSampleLeft`: samples a short preimage `k` of `u` under
`[A | M]` using trapdoor `R_A` for `A = [Abar | G - Abar * R_A]`. -/
structure SampleLeftInput where
  /-- Modulus `q` (`1 <= q <= 2 ^ width`, binary). -/
  modulus : ℕ
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Base column count `mbar` of `Abar` (unary). -/
  mbar : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Public matrix `A` of size `n × (mbar + n * w)`. -/
  matA : IntTable
  /-- Additional right block `M` of size `n × (n * w)` (in BGG+14, `B_C + G`). -/
  matM : IntTable
  /-- Flattened short trapdoor `R_A` of size `mbar × (n * w)`. -/
  trapdoor : IntTable
  /-- Target syndrome `u` of length `n` in `[0, q)`. -/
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

namespace SampleLeftInput

/-- Framing encoding of `SampleLeftInput`. -/
enc_structure enc : SampleLeftInput where
  modulus : encNat, n : encUnary, mbar : encUnary, width : encUnary,
  matA : IntTable.enc, matM : IntTable.enc, trapdoor : IntTable.enc,
  syndrome : encNatList, sSq : encRat, sGSq : encRat,
  tail : encUnary, prec : encUnary, maxTrials : encUnary

end SampleLeftInput

open scoped SampleLeftInput

/-- Identity `n × n` matrix modulo `q` represented as an `IntTable`. -/
@[expose] def idModTable (n q : ℕ) : IntTable :=
  RowTable.tabulate n n fun i j => if i = j then ((1 % q : ℕ) : ℤ) else 0

private def leftPermMatrixTable (n mbar mG : ℕ) (A M : IntTable) : IntTable :=
  RowTable.tabulate n (mbar + mG + mG) fun i c =>
    if c < mbar then A.entry i c
    else if c < mbar + mG then M.entry i (c - mbar)
    else A.entry i (c - mG)

private def padTrapdoorTable (mbar mG : ℕ) (R : IntTable) : IntTable :=
  RowTable.tabulate (mbar + mG) mG fun r c => if r < mbar then R.entry r c else 0

private def unpermuteLeftVec (mbar mG : ℕ) (k : List ℤ) : List ℤ :=
  (List.range (mbar + mG + mG)).map fun i =>
    if i < mbar then k.getD i 0
    else if i < mbar + mG then k.getD (i + mG) 0
    else k.getD (i - mG) 0

private def sampleLeftToPreInput (inp : SampleLeftInput) : MPSamplePreInput :=
  ⟨inp.modulus, inp.width,
    leftPermMatrixTable inp.n inp.mbar (inp.n * inp.width) inp.matA inp.matM,
    padTrapdoorTable inp.mbar (inp.n * inp.width) inp.trapdoor,
    idModTable inp.n inp.modulus, inp.syndrome,
    inp.sSq, inp.sGSq, inp.tail, inp.prec, inp.maxTrials⟩

/-- Certified uniform strict-PPT `SampleLeft` backed directly by `pptSamplePre`:
permutes `[A | M]` into `[[Abar | M] | A_1]`, calls `pptSamplePre` with zero-padded trapdoor
`[R_A; 0]`, and unpermutes the output vector. -/
noncomputable def pptSampleLeft (inp : SampleLeftInput) : ProbComp (List ℤ) := do
  let kPerm ← pptSamplePre (sampleLeftToPreInput inp)
  return unpermuteLeftVec inp.mbar (inp.n * inp.width) kPerm

/-- `idModTable n q` coincides with `encodeModMatrix 1` over `ZMod q` for every `1 <= q`. -/
theorem idModTable_eq_encodeModMatrix_one {n q : ℕ} (hq : 1 ≤ q) :
    idModTable n q = encodeModMatrix (1 : _root_.Matrix (Fin n) (Fin n) (ZMod q)) := by
  have : NeZero q := ⟨by omega⟩
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_tabulate _ _ _) (by simp [idModTable, encodeModMatrix])
    (by simp [idModTable, encodeModMatrix]) fun i hi j hj => ?_
  have hi' : i < n := by simpa [idModTable] using hi
  have hj' : j < n := by simpa [idModTable] using hj
  rw [idModTable, encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi' hj',
    RowTable.entry_tabulate_of_lt _ hi' hj']
  simp only [hi', hj', ↓reduceDIte, _root_.Matrix.one_apply, Fin.mk.injEq]
  split_ifs
  · have h1 : ((1 : ZMod q).val : ℕ) = 1 % q := by rw [← ZMod.val_natCast, Nat.cast_one]
    exact congrArg (Nat.cast : ℕ → ℤ) h1.symm
  · simp

private theorem leftPermMatrixTable_eq_encodeModMatrix {n mbar w q : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (M : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) :
    leftPermMatrixTable n mbar (n * w)
        (encodeModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1))) (encodeModMatrix M) =
      encodeModMatrix (mpToModMatrix
        (taggedMatrixMod q w (hcatModMatrix Abar M) (padTrapdoor (n * w) R) 1)) := by
  rw [← hcat_submatrix_leftPermEquiv Abar R M]
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_tabulate _ _ _) (by simp [leftPermMatrixTable, encodeModMatrix])
    (by simp [leftPermMatrixTable, encodeModMatrix]) fun i hi c hc => ?_
  have hi' : i < n := by simpa [leftPermMatrixTable] using hi
  have hc' : c < mbar + n * w + n * w := by simpa [leftPermMatrixTable] using hc
  dsimp only [leftPermMatrixTable]
  rw [RowTable.entry_tabulate_of_lt _ hi' hc']
  conv_rhs => rw [encodeModMatrix]
  rw [RowTable.entry_tabulate_of_lt _ hi' hc']
  simp only [hi', hc', ↓reduceDIte, _root_.Matrix.submatrix_apply, id_eq, leftPermEquiv,
    Equiv.coe_fn_mk, hcatModMatrix]
  by_cases h1 : c < mbar
  · have hlt : c < mbar + n * w := by omega
    simp only [h1, hlt, ↓reduceIte, ↓reduceDIte]
    rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi' hlt]; simp [hi', hlt]
  · by_cases h2 : c < mbar + n * w
    · have hnot : ¬ c + n * w < mbar + n * w := by omega
      have hcm : c - mbar < n * w := by omega
      simp only [h1, h2, hnot, ↓reduceIte, ↓reduceDIte,
        show c + n * w - (mbar + n * w) = c - mbar by omega]
      rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi' hcm]; simp [hi', hcm]
    · have hcm : c - n * w < mbar + n * w := by omega
      simp only [h1, h2, hcm, ↓reduceIte, ↓reduceDIte]
      rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi' hcm]; simp [hi', hcm]

private theorem padTrapdoorTable_eq_ofMatrix {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    padTrapdoorTable mbar (n * w) (RowTable.ofMatrix (flattenTrapdoor R)) =
      RowTable.ofMatrix (flattenTrapdoor (padTrapdoor (n * w) R)) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_ofMatrix _) (by simp [padTrapdoorTable]) (by simp [padTrapdoorTable])
    fun r hr c hc => ?_
  have hr' : r < mbar + n * w := by simpa [padTrapdoorTable] using hr
  have hc' : c < n * w := by simpa [padTrapdoorTable] using hc
  rw [padTrapdoorTable, RowTable.entry_tabulate_of_lt _ hr' hc',
    RowTable.entry_ofMatrix_of_lt _ hr' hc']
  simp only [flattenTrapdoor, padTrapdoor]
  by_cases h1 : r < mbar
  · simp [h1, RowTable.entry_ofMatrix_of_lt _ h1 hc', flattenTrapdoor]
  · simp [h1]

private theorem unpermuteLeftVec_getD (mbar mG : ℕ) (k : List ℤ) (i : Fin (mbar + mG + mG)) :
    (unpermuteLeftVec mbar mG k).getD i.val 0 = k.getD (leftPermEquiv mbar mG i).val 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [unpermuteLeftVec, i.isLt])]
  simp only [unpermuteLeftVec, List.getElem_map, List.getElem_range, leftPermEquiv, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Polynomial-time certificate for `idModTable`. -/
@[fun_prop]
theorem computableInPolyTime_idModTable {α : Type} {e : α ↪ List Bool} {n q : α → ℕ}
    (hn : ComputableInPolyTime n e encUnary) (hq : ComputableInPolyTime q e encNat) :
    ComputableInPolyTime (fun x => idModTable (n x) (q x)) e IntTable.enc := by
  have h1mod : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => ((1 % q p.1.1 : ℕ) : ℤ))
      (encProd (encProd e encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) (by polytime))
  polytime [idModTable, RowTable.tabulate]

/-- Unconditional uniform strict-PPT certificate for `pptSampleLeft`. -/
@[program_certificate]
theorem isPPTOn_pptSampleLeft :
    IsPPTOn SampleLeftInput.enc encIntList pptSampleLeft := by
  have hto :
      ComputableInPolyTime sampleLeftToPreInput SampleLeftInput.enc MPSamplePreInput.enc := by
    polytime [sampleLeftToPreInput, leftPermMatrixTable, padTrapdoorTable, RowTable.tabulate]
  have hunp : ComputableInPolyTime
      (fun p : SampleLeftInput × List ℤ => unpermuteLeftVec p.1.mbar (p.1.n * p.1.width) p.2)
      (encProd SampleLeftInput.enc encIntList) encIntList := by
    polytime [unpermuteLeftVec]
  have _ := isPPTOn_pptSamplePre
  realize_ppt [pptSampleLeft]

/-- Unconditional syndrome equation on 100% of `pptSampleLeft` support: every output `k` has length
`mbar + 2 * (n * w)` and satisfies `[A | M] *ᵥ k = u` modulo `q`. -/
theorem mem_support_pptSampleLeft_syndrome {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (M : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    (u : Fin n → ZMod q) (sSq sGSq : ℚ) (tail prec maxTrials : ℕ) {k : List ℤ}
    (hk : k ∈ (ProbComp.eval (pptSampleLeft
      ⟨q, n, mbar, w, encodeModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)),
        encodeModMatrix M, RowTable.ofMatrix (flattenTrapdoor R), List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support) :
    k.length = mbar + n * w + n * w ∧
      hcatModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)) M *ᵥ
        (Int.cast ∘ fun i : Fin (mbar + n * w + n * w) => k.getD i.val 0) = u := by
  supp_cases hk [pptSampleLeft] with ⟨kPerm, hkPerm, rfl⟩
  simp only [sampleLeftToPreInput, leftPermMatrixTable_eq_encodeModMatrix,
    padTrapdoorTable_eq_ofMatrix, idModTable_eq_encodeModMatrix_one hq] at hkPerm
  have hsyn := (mem_support_pptSamplePre_syndrome hq hqw
    (isHTagTrapdoorMod_taggedMatrixMod q w (hcatModMatrix Abar M)
      (padTrapdoor (n * w) R) isUnit_one) (mul_one 1) u sSq sGSq tail prec maxTrials hkPerm).2
  rw [← hcat_submatrix_leftPermEquiv Abar R M] at hsyn
  refine ⟨by simp [unpermuteLeftVec], funext fun i => ?_⟩
  rw [← hsyn]
  simp only [_root_.Matrix.mulVec, dotProduct, Function.comp_apply, unpermuteLeftVec_getD]
  refine ((leftPermEquiv mbar (n * w)).sum_comp fun c =>
    hcatModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)) M i c *
      (kPerm.getD (leftPermEquiv mbar (n * w) c).val 0 : ZMod q)).symm.trans ?_
  exact Finset.sum_congr rfl fun c _ => by
    have hinv : leftPermEquiv mbar (n * w) (leftPermEquiv mbar (n * w) c) = c :=
      (leftPermEquiv mbar (n * w)).left_inv c
    simp only [_root_.Matrix.submatrix_apply, id_eq, hinv]

private theorem mem_support_pptSampleLeft_norm_le {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (M : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (u : Fin n → ZMod q)
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ))
    (tail prec maxTrials : ℕ) {k : List ℤ}
    (hk : k ∈ (ProbComp.eval (pptSampleLeft
      ⟨q, n, mbar, w, encodeModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)),
        encodeModMatrix M, RowTable.ofMatrix (flattenTrapdoor R), List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support) :
    let rp := Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))
    ‖gpvIntToEuclid fun i : Fin (mbar + n * w + n * w) => k.getD i.val 0‖ ≤
      s * Real.sqrt (mbar + n * w + n * w : ℕ) * ((tail : ℝ) + 3 / rp) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (n * w : ℕ) *
          ((tail : ℝ) * sG + 3 * Real.sqrt 5) := by
  supp_cases hk [pptSampleLeft] with ⟨kPerm, hkPerm, rfl⟩
  simp only [sampleLeftToPreInput, leftPermMatrixTable_eq_encodeModMatrix,
    padTrapdoorTable_eq_ofMatrix, idModTable_eq_encodeModMatrix_one hq] at hkPerm
  have hspec := trapdoorSpectralNorm_padTrapdoor (n * w) R
  have hnorm := mem_support_pptSamplePre_norm_le hq hqw
    (taggedMatrixMod q w (hcatModMatrix Abar M) (padTrapdoor (n * w) R) 1)
    (padTrapdoor (n * w) R) 1 u hs hsG hs_eq hsG_eq (hspec.symm ▸ hgap)
    tail prec maxTrials hkPerm
  rw [hspec] at hnorm
  have heq : ‖gpvIntToEuclid fun i : Fin (mbar + n * w + n * w) =>
        (unpermuteLeftVec mbar (n * w) kPerm).getD i.val 0‖ =
      ‖gpvIntToEuclid fun i : Fin (mbar + n * w + n * w) => kPerm.getD i.val 0‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt <| by
      simpa only [gpvIntToEuclid, unpermuteLeftVec_getD] using
        (leftPermEquiv mbar (n * w)).sum_comp fun i => ‖(kPerm.getD i.val 0 : ℝ)‖ ^ 2
  simpa only [heq] using hnorm

/-- Coordinatewise `ℓ_∞` bound on 100% of `pptSampleLeft` support, using only
`trapdoorSpectralNorm R`. -/
theorem mem_support_pptSampleLeft_natAbs_le {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (M : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q)) (u : Fin n → ZMod q)
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ))
    (tail prec maxTrials bound : ℕ)
    (hbound : s * Real.sqrt (mbar + n * w + n * w : ℕ) *
        ((tail : ℝ) + 3 / Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (n * w : ℕ) *
          ((tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (bound : ℝ))
    {k : List ℤ}
    (hk : k ∈ (ProbComp.eval (pptSampleLeft
      ⟨q, n, mbar, w, encodeModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)),
        encodeModMatrix M, RowTable.ofMatrix (flattenTrapdoor R), List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support)
    (i : Fin (mbar + n * w + n * w)) :
    (k.getD i.val 0).natAbs ≤ bound := by
  have hnorm := mem_support_pptSampleLeft_norm_le hq hqw Abar R M u hs hsG hs_eq hsG_eq hgap
    tail prec maxTrials hk
  have hcoord : ((k.getD i.val 0).natAbs : ℝ) ≤
      ‖gpvIntToEuclid fun j : Fin (mbar + n * w + n * w) => k.getD j.val 0‖ := by
    simpa only [gpvIntToEuclid, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] using
      PiLp.norm_apply_le (gpvIntToEuclid fun j : Fin (mbar + n * w + n * w) => k.getD j.val 0) i
  exact_mod_cast (hcoord.trans hnorm).trans hbound

/-- Concrete statistical-closeness theorem for `pptSampleLeft`: its decoded output is within
`mp12SamplePreError n (mbar + n * w) w ...` of the exact coset discrete Gaussian
`modCosetGaussian [A | M] s hs t` for any preimage `t` of `u`. -/
theorem closeTo_pptSampleLeft_modCosetGaussian {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (M : _root_.Matrix (Fin n) (Fin (n * w)) (ZMod q))
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hdouble : 2 * (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ (sSq : ℝ))
    (tail prec maxTrials : ℕ) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hδG : (1 + ε) ^ w < 2) (hsG1 : Real.sqrt 5 ≤ sG)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ sG)
    {u : Fin n → ZMod q} {t : Fin (mbar + n * w + n * w) → ℤ}
    (ht_syn : hcatModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)) M *ᵥ (Int.cast ∘ t) =
      u) :
    CloseTo
      ((ProbComp.eval (pptSampleLeft
        ⟨q, n, mbar, w, encodeModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)),
          encodeModMatrix M, RowTable.ofMatrix (flattenTrapdoor R), List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0)
      (modCosetGaussian (hcatModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)) M) s hs t)
      (Real.toNNReal
        (mp12SamplePreError n (mbar + n * w) w tail prec maxTrials ε ε ε) : ℝ≥0) := by
  set F := hcatModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)) M
  set e := leftPermEquiv mbar (n * w)
  have hsyn_perm : mpToModMatrix (taggedMatrixMod q w (hcatModMatrix Abar M)
      (padTrapdoor (n * w) R) 1) *ᵥ (Int.cast ∘ (t ∘ e)) = u := by
    rw [← hcat_submatrix_leftPermEquiv Abar R M, ← ht_syn]
    exact funext fun i => by
      simpa [F, _root_.Matrix.mulVec, dotProduct, Function.comp_apply] using
        e.sum_comp fun c => F i c * (t c : ZMod q)
  have hpre := (closeTo_pptSamplePre_modCosetGaussian_of_double_gap hq hqw
    (isHTagTrapdoorMod_taggedMatrixMod q w (hcatModMatrix Abar M)
      (padTrapdoor (n * w) R) isUnit_one)
    (mul_one 1) hs hs_eq hsG_eq ((trapdoorSpectralNorm_padTrapdoor (n * w) R).symm ▸ hdouble)
    tail prec maxTrials hprec hε0 hε_half hδG hsG1 hηG hsyn_perm).map (fun y => y ∘ e.symm)
  rw [← hcat_submatrix_leftPermEquiv Abar R M, modCosetGaussian_map_perm F e s hs t] at hpre
  have hLHS :
      ((ProbComp.eval (pptSampleLeft
        ⟨q, n, mbar, w, encodeModMatrix (mpToModMatrix (taggedMatrixMod q w Abar R 1)),
          encodeModMatrix M, RowTable.ofMatrix (flattenTrapdoor R), List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0) =
      ((ProbComp.eval (pptSamplePre
        ⟨q, w, encodeModMatrix (F.submatrix id e),
          RowTable.ofMatrix (flattenTrapdoor (padTrapdoor (n * w) R)),
          encodeModMatrix (1 : _root_.Matrix (Fin n) (Fin n) (ZMod q)),
          List.ofFn fun i => (u i).val, sSq, sGSq, tail, prec, maxTrials⟩)).map
        fun l i => l.getD i.val 0).map (fun y => y ∘ e.symm) := by
    simp only [pptSampleLeft, sampleLeftToPreInput, leftPermMatrixTable_eq_encodeModMatrix,
      padTrapdoorTable_eq_ofMatrix, idModTable_eq_encodeModMatrix_one hq,
      ← hcat_submatrix_leftPermEquiv Abar R M, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.map_comp]
    rw [PMF.map]
    refine congrArg (PMF.bind _) (funext fun kPerm => congrArg PMF.pure (funext fun i => ?_))
    have hsymm : e.symm i = e i := rfl
    simpa [Function.comp_apply, e, hsymm] using unpermuteLeftVec_getD mbar (n * w) kPerm i
  rwa [hLHS]

/-! ### 3. BGG+14 KP-ABE algorithms (`setup`, `keyGen`, `encrypt`, `decrypt`) -/

/-- Add the flattened binary gadget matrix `G` to an `n × (n * w)` `IntTable` modulo `q`. -/
@[expose] def addFlatGadgetTable (n q w : ℕ) (T : IntTable) : IntTable :=
  RowTable.tabulate n (n * w) fun i c =>
    (canonModNat q (T.entry i c + flatGadgetEntryInt w i c) : ℤ)

/-- Deterministically assemble `(BGG14Mpk, BGG14Msk)` from `pptTrapGen` output and flat samples. -/
@[expose] def assembleSetupOutput (P : BGG14Params) (tgOut : MPTrapGenOutput)
    (bFlat uVec : List ℕ) : BGG14Mpk × BGG14Msk :=
  let mG := P.n * P.width
  let matB := (List.range P.attrLen).map fun idx =>
    RowTable.tabulate P.n mG fun i j => (bFlat.getD ((idx * P.n + i) * mG + j) 0 : ℤ)
  let mpk : BGG14Mpk := ⟨tgOut.publicMatrix, matB, uVec⟩
  (mpk, ⟨mpk, tgOut.baseMatrix, tgOut.trapdoor⟩)

/-- BGG+14 KP-ABE master setup: runs `pptTrapGen` with tag `I_n` and samples `ℓ` public matrices
`B_0, ..., B_{ℓ - 1}` and target vector `u` via `sampleModNat`. -/
@[expose] noncomputable def setup (P : BGG14Params) : ProbComp (BGG14Mpk × BGG14Msk) := do
  let tgOut ← pptTrapGen ⟨P.n, P.mbar, P.width, P.modulus, P.uniformPrec, P.trapdoorBound,
    idModTable P.n P.modulus⟩
  let bFlat ← OracleComp.replicate (P.attrLen * (P.n * (P.n * P.width)))
    (ProbComp.sampleModNat (P.width + P.uniformPrec) P.modulus)
  let uVec ← OracleComp.replicate P.n
    (ProbComp.sampleModNat (P.width + P.uniformPrec) P.modulus)
  return assembleSetupOutput P tgOut bFlat uVec

/-- BGG+14 KP-ABE key generation for a De Morgan circuit `C`: evaluates `B_C = Eval_pk(B, C)` and
calls `pptSampleLeft` for `[A | B_C + G] * k = u`. -/
@[expose] noncomputable def keyGen (P : BGG14Params) (msk : BGG14Msk)
    (C : Σ ℓ, Circuit Boolean.signature ℓ 1) : ProbComp BGG14Sk := do
  let B_C := evalPkExec ⟨P.modulus, P.n, P.width, msk.mpk.matB, C⟩
  let M := addFlatGadgetTable P.n P.modulus P.width B_C
  let k ← pptSampleLeft ⟨P.modulus, P.n, P.mbar, P.width, msk.mpk.matA, M, msk.trapdoor,
    msk.mpk.targetU, P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩
  return ⟨C, k, msk.mpk.matB, P.modulus, P.n, P.width, P.mbar⟩

/-- Deterministically assemble a `BGG14Ct` from sampled secret, LWE noise, and smudging noise. -/
@[expose] def assembleCiphertext (P : BGG14Params) (mpk : BGG14Mpk)
    (attrs : List Bool) (msg : Bool) (sList e0List : List ℕ) (euVal : ℕ)
    (eBFlat : List ℤ) : BGG14Ct :=
  let mG := P.n * P.width
  let mA := P.mbar + mG
  let c0 := (List.range mA).map fun c =>
    let sA := ((List.range P.n).map fun i =>
      (sList.getD i 0 : ℤ) * mpk.matA.entry i c).sum
    canonModNat P.modulus (sA + (e0List.getD c 0 : ℤ))
  let cB := (List.range P.attrLen).map fun idx =>
    let Bi := mpk.matB.getD idx (RowTable.tabulate 0 0 fun _ _ => 0)
    let xi := attrs.getD idx false
    (List.range mG).map fun c =>
      let sB := ((List.range P.n).map fun i =>
        (sList.getD i 0 : ℤ) *
          (Bi.entry i c + if xi then flatGadgetEntryInt P.width i c else 0)).sum
      canonModNat P.modulus (sB + eBFlat.getD (idx * mG + c) 0)
  let su := ((List.range P.n).map fun i =>
    (sList.getD i 0 : ℤ) * (mpk.targetU.getD i 0 : ℤ)).sum
  let cu := canonModNat P.modulus
    (su + (euVal : ℤ) + if msg then ((P.modulus / 2 : ℕ) : ℤ) else 0)
  ⟨attrs, c0, cB, cu⟩

/-- BGG+14 KP-ABE encryption of bit `msg` under attribute vector `attrs` using LWE noise sampler
`sampleNoise : ProbComp (ZMod P.modulus)` for `(c_0, c_u)` and smudging box noise for `c_i`. -/
@[expose] noncomputable def encrypt (P : BGG14Params) (sampleNoise : ProbComp (ZMod P.modulus))
    (mpk : BGG14Mpk) (attrs : List Bool) (msg : Bool) : ProbComp BGG14Ct := do
  let sList ← OracleComp.replicate P.n (ProbComp.sampleModNat (P.width + P.uniformPrec) P.modulus)
  let e0List ← OracleComp.replicate (P.mbar + P.n * P.width) (ZMod.val <$> sampleNoise)
  let euVal ← ZMod.val <$> sampleNoise
  let eBFlat ← OracleComp.replicate (P.attrLen * (P.n * P.width))
    (sampleIntBox P.smudgeBound P.smudgeWidth)
  return assembleCiphertext P mpk attrs msg sList e0List euVal eBFlat

/-- Threshold bit decoder on `ZMod q`: returns `true` iff `r % q` is closer to `q / 2` than `0`. -/
@[expose] def decodeBit (q r : ℕ) : Bool :=
  decide (q ≤ 4 * min (r % q) (q - r % q))

/-- Deterministic BGG+14 KP-ABE decryption: evaluates `c_C = Eval_ct(B, C, x, c)` and decodes
`c_u - (k_0 ⬝ᵥ c_0 + k_1 ⬝ᵥ c_C) mod q`. -/
def decrypt (sk : BGG14Sk) (ct : BGG14Ct) : Option Bool :=
  let mG := sk.n * sk.width
  let mA := sk.mbar + mG
  let cC := evalCtExec ⟨sk.modulus, sk.n, sk.width, sk.matB, ct.attrs, ct.cB, sk.circuit⟩
  let inner0 := ((List.range mA).map fun c => sk.keyVec.getD c 0 * (ct.c0.getD c 0 : ℤ)).sum
  let inner1 := ((List.range mG).map fun c =>
    sk.keyVec.getD (mA + c) 0 * (cC.getD c 0 : ℤ)).sum
  let r := canonModNat sk.modulus ((ct.cu : ℤ) - (inner0 + inner1))
  some (decodeBit sk.modulus r)

/-- Embed the BGG+14 construction into `Cslib.Crypto.AdvancedEnc.KPABE` for depth-`<= P.maxDepth`
De Morgan Boolean circuits on `P.attrLen` Boolean attributes. -/
noncomputable def toKPABE (P : BGG14Params) (sampleNoise : ProbComp (ZMod P.modulus)) :
    KPABE BGG14Mpk BGG14Msk
      { C : Circuit Boolean.signature P.attrLen 1 // C.depth ≤ P.maxDepth }
      (Fin P.attrLen → Bool) BGG14Sk Bool BGG14Ct where
  setup := setup P
  keyGen msk C := keyGen P msk ⟨P.attrLen, C.val⟩
  encrypt mpk x msg := encrypt P sampleNoise mpk (List.ofFn x) msg
  decrypt := decrypt

/-- Unfolding `setup` for `toKPABE`. -/
@[simp, scoped grind =]
theorem toKPABE_setup (P : BGG14Params) (sampleNoise : ProbComp (ZMod P.modulus)) :
    (toKPABE P sampleNoise).setup = setup P := by simp [toKPABE]

/-- Unfolding `keyGen` for `toKPABE`. -/
@[simp, scoped grind =]
theorem toKPABE_keyGen (P : BGG14Params) (sampleNoise : ProbComp (ZMod P.modulus))
    (msk : BGG14Msk)
    (C : { C : Circuit Boolean.signature P.attrLen 1 // C.depth ≤ P.maxDepth }) :
    (toKPABE P sampleNoise).keyGen msk C = keyGen P msk ⟨P.attrLen, C.val⟩ := by simp [toKPABE]

/-- Unfolding `encrypt` for `toKPABE`. -/
@[simp, scoped grind =]
theorem toKPABE_encrypt (P : BGG14Params) (sampleNoise : ProbComp (ZMod P.modulus))
    (mpk : BGG14Mpk) (x : Fin P.attrLen → Bool) (msg : Bool) :
    (toKPABE P sampleNoise).encrypt mpk x msg = encrypt P sampleNoise mpk (List.ofFn x) msg := by
  simp [toKPABE]

/-- Unfolding `decrypt` for `toKPABE`. -/
@[simp, scoped grind =]
theorem toKPABE_decrypt (P : BGG14Params) (sampleNoise : ProbComp (ZMod P.modulus)) :
    (toKPABE P sampleNoise).decrypt = decrypt := by simp [toKPABE]

/-! ### 4. Polynomial-time and uniform strict-PPT certificates -/

/-- Runtime input bundle for `keyGen`. -/
structure KeyGenInput where
  /-- BGG+14 parameter bundle. -/
  params : BGG14Params
  /-- Master secret key. -/
  msk : BGG14Msk
  /-- Policy De Morgan circuit. -/
  circuit : Σ ℓ, Circuit Boolean.signature ℓ 1

namespace KeyGenInput

/-- Framing encoding of `KeyGenInput`. -/
enc_structure enc : KeyGenInput where
  params : BGG14Params.enc, msk : BGG14Msk.enc, circuit : boolCircuit1Enc

end KeyGenInput

open scoped KeyGenInput

/-- Runtime input bundle for `encrypt`. -/
structure EncryptInput where
  /-- BGG+14 parameter bundle. -/
  params : BGG14Params
  /-- Master public key. -/
  mpk : BGG14Mpk
  /-- Attribute bit string `x`. -/
  attrs : List Bool
  /-- Plaintext bit `μ`. -/
  msg : Bool
  deriving DecidableEq, Repr

namespace EncryptInput

/-- Framing encoding of `EncryptInput`. -/
enc_structure enc : EncryptInput where
  params : BGG14Params.enc, mpk : BGG14Mpk.enc, attrs : encBits, msg : encBool

end EncryptInput

open scoped EncryptInput

section Efficiency

open ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_assembleSetupOutput {β : Type} {enc : β ↪ List Bool}
    {P : β → BGG14Params} {tgOut : β → MPTrapGenOutput} {bFlat uVec : β → List ℕ}
    (hP : ComputableInPolyTime P enc BGG14Params.enc)
    (htg : ComputableInPolyTime tgOut enc MPTrapGenOutput.enc)
    (hb : ComputableInPolyTime bFlat enc encNatList)
    (hu : ComputableInPolyTime uVec enc encNatList) :
    ComputableInPolyTime (fun x => assembleSetupOutput (P x) (tgOut x) (bFlat x) (uVec x))
      enc (encProd BGG14Mpk.enc BGG14Msk.enc) := by
  polytime [assembleSetupOutput, RowTable.tabulate]

/-- Unconditional uniform strict-PPT certificate for `setup`. -/
@[program_certificate]
theorem isPPTOn_setup :
    IsPPTOn BGG14Params.enc (encProd BGG14Mpk.enc BGG14Msk.enc) setup := by
  have _ := isPPTOn_pptTrapGen
  have _ := @isPPTOn_sampleModNat
  realize_ppt [setup]

/-- Polynomial-time certificate for `addFlatGadgetTable`. -/
@[fun_prop]
theorem computableInPolyTime_addFlatGadgetTable {n q w : α → ℕ} {T : α → IntTable}
    (hn : ComputableInPolyTime n e encUnary) (hq : ComputableInPolyTime q e encNat)
    (hw : ComputableInPolyTime w e encUnary) (hT : ComputableInPolyTime T e IntTable.enc) :
    ComputableInPolyTime (fun x => addFlatGadgetTable (n x) (q x) (w x) (T x)) e IntTable.enc := by
  polytime [addFlatGadgetTable, RowTable.tabulate]

/-- Unconditional uniform strict-PPT certificate for `keyGen`. -/
@[program_certificate]
theorem isPPTOn_keyGen :
    IsPPTOn KeyGenInput.enc BGG14Sk.enc (fun inp => keyGen inp.params inp.msk inp.circuit) := by
  have _ := isPPTOn_pptSampleLeft
  realize_ppt [keyGen]

@[local fun_prop]
private theorem computableInPolyTime_assembleCiphertext {β : Type} {enc : β ↪ List Bool}
    {P : β → BGG14Params} {mpk : β → BGG14Mpk} {attrs : β → List Bool} {msg : β → Bool}
    {s e0 : β → List ℕ} {eu : β → ℕ} {eB : β → List ℤ}
    (hP : ComputableInPolyTime P enc BGG14Params.enc)
    (hmpk : ComputableInPolyTime mpk enc BGG14Mpk.enc)
    (hattrs : ComputableInPolyTime attrs enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBool)
    (hs : ComputableInPolyTime s enc encNatList)
    (he0 : ComputableInPolyTime e0 enc encNatList)
    (heu : ComputableInPolyTime eu enc encNat)
    (heB : ComputableInPolyTime eB enc encIntList) :
    ComputableInPolyTime
      (fun x => assembleCiphertext (P x) (mpk x) (attrs x) (msg x) (s x) (e0 x) (eu x) (eB x))
      enc BGG14Ct.enc := by
  have hdiv : ComputableInPolyTime (fun x => (((P x).modulus / 2 : ℕ) : ℤ)) enc encIntBin :=
    intBin_natCast.comp (binary_div' (by polytime) (const 2))
  polytime [assembleCiphertext, RowTable.tabulate]

/-- Uniform strict-PPT certificate for `encrypt` parameterized by any strict-PPT `ZMod`-noise
sampler family `sampleNoise` over nonzero moduli. -/
theorem isPPTOn_encrypt {α : Type} {enc : α ↪ List Bool}
    {inp : α → EncryptInput} (hinp : ComputableInPolyTime inp enc EncryptInput.enc)
    [∀ a, NeZero (inp a).params.modulus]
    {sampleNoise : (a : α) → ProbComp (ZMod (inp a).params.modulus)}
    (hnoise : IsPPTOn enc encBits fun a =>
      PrimeLWE.encZMod (inp a).params.modulus <$> sampleNoise a) :
    IsPPTOn enc BGG14Ct.enc
      (fun a => encrypt (inp a).params (sampleNoise a) (inp a).mpk (inp a).attrs (inp a).msg) := by
  have hval : IsPPTOn enc encNat (fun a => ZMod.val <$> sampleNoise a) := by
    refine (hnoise.map (intBin_toNat.comp computableInPolyTime_decodeIntBin)).congr fun a => ?_
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    congr 1 with z
    dsimp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk]
    rw [decodeIntBin_encIntBin, ZMod.cast_eq_val]; rfl
  have _ := @isPPTOn_sampleModNat
  have _ := @isPPTOn_sampleIntBox
  realize_ppt [encrypt]

/-- Unconditional polynomial-time certificate for `decrypt`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun p : BGG14Sk × BGG14Ct => decrypt p.1 p.2)
      (encProd BGG14Sk.enc BGG14Ct.enc) (encSilentOption encBool) := by
  let cCFn (p : BGG14Sk × BGG14Ct) : List ℕ :=
    evalCtExec ⟨p.1.modulus, p.1.n, p.1.width, p.1.matB, p.2.attrs, p.2.cB, p.1.circuit⟩
  let rFn (p : BGG14Sk × BGG14Ct) : ℕ :=
    canonModNat p.1.modulus ((p.2.cu : ℤ) -
      ((((List.range (p.1.mbar + p.1.n * p.1.width)).map fun c =>
          p.1.keyVec.getD c 0 * (p.2.c0.getD c 0 : ℤ)).sum) +
        (((List.range (p.1.n * p.1.width)).map fun c =>
          p.1.keyVec.getD (p.1.mbar + p.1.n * p.1.width + c) 0 * ((cCFn p).getD c 0 : ℤ)).sum)))
  have hcC : ComputableInPolyTime cCFn (encProd BGG14Sk.enc BGG14Ct.enc) encNatList := by
    polytime [cCFn]
  have hr : ComputableInPolyTime rFn (encProd BGG14Sk.enc BGG14Ct.enc) encNat := by
    dsimp only [rFn]; polytime
  have hmod : ComputableInPolyTime (fun p => rFn p % p.1.modulus)
      (encProd BGG14Sk.enc BGG14Ct.enc) encNat := binary_mod' hr (by polytime)
  have hmin : ComputableInPolyTime
      (fun p => min (rFn p % p.1.modulus) (p.1.modulus - rFn p % p.1.modulus))
      (encProd BGG14Sk.enc BGG14Ct.enc) encNat :=
    ite_decide (binary_le' hmod (binary_sub' (by polytime) hmod)) hmod
      (binary_sub' (by polytime) hmod)
  have hbit : ComputableInPolyTime (fun p => decodeBit p.1.modulus (rFn p))
      (encProd BGG14Sk.enc BGG14Ct.enc) encBool :=
    binary_le' (by polytime) (binary_mul' (const 4) hmin)
  exact (bitsAppend (const [true]) (hbit.of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

end Efficiency

/-! ### 5. Exact decryption correctness (`decrypt_correct`, `toKPABE_correct`) -/

/-- Explicit worst-case integer noise bound after homomorphic ciphertext evaluation and inner
product with a `keyBound`-bounded secret key `k`. -/
@[expose] def totalNoiseBound (P : BGG14Params) (noiseBound keyBound : ℕ) : ℕ :=
  noiseBound + P.mA * (keyBound * noiseBound) +
    P.mG * (keyBound * ((P.mG + 1) ^ P.maxDepth * P.smudgeBound))

/-- Exact threshold decoding over `ZMod q`: whenever `4 * |e| + 2 < q`, decoding
`e + μ * ⌊q / 2⌋ (mod q)` recovers `μ` with zero error. -/
theorem decodeBit_of_noise_bound {q : ℕ} (msg : Bool) (e : ℤ)
    (he : 4 * e.natAbs + 2 < q) :
    decodeBit q (((e : ZMod q) + if msg then ((q / 2 : ℕ) : ZMod q) else 0).val) = msg := by
  have : NeZero q := ⟨by omega⟩
  unfold decodeBit
  cases msg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not, not_le]
    have hv : (((e : ZMod q).val : ℕ) : ℤ) = e % (q : ℤ) := ZMod.val_intCast e
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    by_cases h0 : 0 ≤ e
    · have hmod : e % (q : ℤ) = e := Int.emod_eq_of_lt h0 (by omega)
      omega
    · have hmod : e % (q : ℤ) = e + q := by
        rw [← Int.add_emod_right e (q : ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq]
    have hcast : ((e : ZMod q) + ((q / 2 : ℕ) : ZMod q)) =
        (((e + ((q / 2 : ℕ) : ℤ)) : ℤ) : ZMod q) := by
      rw [Int.cast_add, Int.cast_natCast]
    have hv : ((((e + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q).val : ℕ) : ℤ) =
        (e + ((q / 2 : ℕ) : ℤ)) % (q : ℤ) := ZMod.val_intCast (e + ((q / 2 : ℕ) : ℤ))
    have hmod : (e + ((q / 2 : ℕ) : ℤ)) % (q : ℤ) = e + ((q / 2 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), hcast]
    omega

/-- `addFlatGadgetTable n q w T` equals `encodeModMatrix (decodeModMatrix q T + flatGadget n q w)`
for every `1 <= q`. -/
theorem addFlatGadgetTable_eq_encodeModMatrix {n q w : ℕ} (hq : 1 ≤ q)
    (T : IntTable) :
    addFlatGadgetTable n q w T =
      encodeModMatrix (decodeModMatrix (r := n) (c := n * w) q T + flatGadget n q w) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_tabulate _ _ _) (by simp [addFlatGadgetTable, encodeModMatrix])
    (by simp [addFlatGadgetTable, encodeModMatrix]) fun i hi c hc => ?_
  have hi' : i < n := by simpa [addFlatGadgetTable] using hi
  have hc' : c < n * w := by simpa [addFlatGadgetTable] using hc
  rw [addFlatGadgetTable, encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi' hc',
    RowTable.entry_tabulate_of_lt _ hi' hc']
  simp only [hi', hc', ↓reduceDIte, _root_.Matrix.add_apply, decodeModMatrix]
  exact congrArg Nat.cast <| canonModNat_eq_val_of_cast hq <| by
    rw [Int.cast_add, cast_flatGadgetEntryInt ⟨i, hi'⟩ ⟨c, hc'⟩]

private theorem encodeModMatrix_decode_of_lt {r c q : ℕ} [NeZero q] {T : IntTable}
    (hwf : T.WellFormed) (hr : T.numRows = r) (hc : T.numCols = c)
    (hbd : ∀ i < r, ∀ j < c, ∃ v : ℕ, v < q ∧ T.entry i j = (v : ℤ)) :
    T = encodeModMatrix (decodeModMatrix (r := r) (c := c) q T) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq hwf (RowTable.wellFormed_tabulate _ _ _)
    (by simp [hr, encodeModMatrix]) (by simp [hc, encodeModMatrix]) fun i hi j hj => ?_
  rw [hr] at hi; rw [hc] at hj
  rw [encodeModMatrix, RowTable.entry_tabulate_of_lt _ hi hj]
  simp only [hi, hj, ↓reduceDIte, decodeModMatrix]
  rcases hbd i hi j hj with ⟨v, hv, hvEq⟩
  rw [hvEq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv]

/-- Support specification of `setup P`: every key pair `(mpk, msk)` satisfies `msk.mpk = mpk`,
entrywise trapdoor bound `|R j p| <= trapdoorBound`, and canonical `IntTable`/`List ℕ` encodings
matching `taggedMatrixMod`, `B_i`, and `u`. -/
theorem mem_support_setup {P : BGG14Params} (hq : 1 ≤ P.modulus)
    {mpk : BGG14Mpk} {msk : BGG14Msk}
    (hkeys : (mpk, msk) ∈ (ProbComp.eval (setup P)).support) :
    let Abar : _root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus) :=
      decodeModMatrix P.modulus msk.baseA
    let R : _root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ :=
      decodeTrapdoorMatrix msk.trapdoor
    let B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus) :=
      fun idx => decodeModMatrix P.modulus
        (mpk.matB.getD idx.val (RowTable.tabulate 0 0 fun _ _ => 0))
    let u : Fin P.n → ZMod P.modulus := decodeModVec P.modulus mpk.targetU
    msk.mpk = mpk ∧
      (∀ j p, (R j p).natAbs ≤ P.trapdoorBound) ∧
      mpk.matA = encodeModMatrix (mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R 1)) ∧
      msk.trapdoor = RowTable.ofMatrix (flattenTrapdoor R) ∧
      mpk.matB = List.ofFn (fun idx => encodeModMatrix (B idx)) ∧
      mpk.targetU = List.ofFn (fun i => (u i).val) := by
  have : NeZero P.modulus := ⟨by omega⟩
  supp_cases hkeys [setup] with ⟨tgOut, htg, bFlat, hbFlat, uVec, huVec, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  rw [idModTable_eq_encodeModMatrix_one hq] at htg
  have hmem_tg := mem_support_pptTrapGen hq isUnit_one P.uniformPrec P.trapdoorBound htg
  supp_cases htg [pptTrapGen] with ⟨abarList, habar, rList, hrList, rfl⟩
  have hspec := assembleTrapGenOutput_spec P.mbar P.width hq
    (1 : _root_.Matrix (Fin P.n) (Fin P.n) (ZMod P.modulus)) P.uniformPrec P.trapdoorBound
    abarList rList
  have hrep_lt {m : ℕ} {xs : List ℕ}
      (hxs : xs ∈ (ProbComp.eval (OracleComp.replicate m
        (ProbComp.sampleModNat (P.width + P.uniformPrec) P.modulus))).support)
      {k : ℕ} (hk : k < m) : xs.getD k 0 < P.modulus := by
    have hall := (ProbComp.mem_support_replicate_iff _ _ _).mp hxs
    have hk' : k < xs.length := hall.1 ▸ hk
    rw [List.getD_eq_getElem _ _ hk']
    have hx := hall.2 _ (List.getElem_mem hk')
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨v, _, hvEq⟩; rw [← hvEq]; exact Nat.mod_lt _ (by omega)
  refine ⟨rfl, hmem_tg.1, ?_, hspec.2.2.2.2.1, ?_, ?_⟩
  · rw [← hspec.2.2.2.2.2]
    refine encodeModMatrix_decode_of_lt (RowTable.wellFormed_tabulate _ _ _) rfl rfl
      fun i hi c hc => ?_
    rw [assembleTrapGenOutput, RowTable.entry_tabulate_of_lt _ hi hc, trapGenPublicEntry]
    by_cases hcm : c < P.mbar
    · exact ⟨abarList.getD (i * P.mbar + c) 0, hrep_lt habar (by nlinarith),
        by simp [hcm, RowTable.entry_tabulate_of_lt _ hi hcm]⟩
    · simp only [hcm, ↓reduceIte]
      have hmod_lt : ∀ z : ℤ, (z % (P.modulus : ℤ)).toNat < P.modulus := fun z => by
        have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < P.modulus); omega
      exact ⟨_, hmod_lt _, rfl⟩
  · refine List.ext_getElem (by simp) fun idx h1 _ => ?_
    have hidx : idx < P.attrLen := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hget : ((List.range P.attrLen).map fun idx => RowTable.tabulate P.n (P.n * P.width)
        fun i j => (bFlat.getD ((idx * P.n + i) * (P.n * P.width) + j) 0 : ℤ)).getD idx
        (RowTable.tabulate 0 0 fun _ _ => 0) =
        RowTable.tabulate P.n (P.n * P.width) fun i j =>
          (bFlat.getD ((idx * P.n + i) * (P.n * P.width) + j) 0 : ℤ) := by
      rw [List.getD_eq_getElem _ _ (by simp [hidx])]; simp
    rw [hget]
    refine encodeModMatrix_decode_of_lt (RowTable.wellFormed_tabulate _ _ _) rfl rfl
      fun i hi j hj => ⟨_, hrep_lt hbFlat ?_, RowTable.entry_tabulate_of_lt _ hi hj⟩
    calc (idx * P.n + i) * (P.n * P.width) + j
        < (idx * P.n + (i + 1)) * (P.n * P.width) := by nlinarith
      _ ≤ (idx + 1) * (P.n * (P.n * P.width)) := by nlinarith
      _ ≤ P.attrLen * (P.n * (P.n * P.width)) := Nat.mul_le_mul_right _ hidx
  · have hlen := ((ProbComp.mem_support_replicate_iff _ _ _).mp huVec).1
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    have hi : i < P.n := by simpa using h2
    have hu_lt := hrep_lt huVec hi
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi)] at hu_lt
    simp only [List.getElem_ofFn, decodeModVec]
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi), ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt]

private theorem cast_encrypt_attr_entry {P : BGG14Params} (hq : 1 ≤ P.modulus)
    (mpk : BGG14Mpk) (x : Fin P.attrLen → Bool) (sList : List ℕ) (eBFlat : List ℤ)
    {idx c : ℕ} (hidx : idx < P.attrLen) (hc : c < P.n * P.width) :
    ((canonModNat P.modulus (((List.range P.n).map fun i =>
        (sList.getD i 0 : ℤ) *
          ((mpk.matB.getD idx (RowTable.tabulate 0 0 fun _ _ => 0)).entry i c +
            if (List.ofFn x).getD idx false then flatGadgetEntryInt P.width i c else 0)).sum +
        eBFlat.getD (idx * (P.n * P.width) + c) 0) : ℕ) : ZMod P.modulus) =
      (((fun i : Fin P.n => (sList.getD i.val 0 : ZMod P.modulus)) ᵥ*
        (decodeModMatrix (r := P.n) (c := P.mG) P.modulus
          (mpk.matB.getD idx (RowTable.tabulate 0 0 fun _ _ => 0)) +
          if x ⟨idx, hidx⟩ then flatGadget P.n P.modulus P.width else 0)) ⟨c, hc⟩) +
        (eBFlat.getD (idx * P.mG + c) 0 : ZMod P.modulus) := by
  rw [cast_canonModNat hq, Int.cast_add, List.sum_map_range, Int.cast_sum]
  simp only [_root_.Matrix.vecMul, dotProduct, BGG14Params.mG]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (List.ofFn x).getD idx false = x ⟨idx, hidx⟩ by
    rw [List.getD_eq_getElem _ _ (by simp [hidx])]; simp]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, _root_.Matrix.add_apply, decodeModMatrix]
  cases x ⟨idx, hidx⟩
  · simp
  · simp [cast_flatGadgetEntryInt i ⟨c, hc⟩]

/-- Support specification of `encrypt P sampleNoise mpk (List.ofFn x) msg`: every ciphertext
decodes to LWE samples `(s ᵥ* A + e_0, s ᵥ* (B_i + x_i G) + e_i, s ⬝ᵥ u + e_u + μ ⌊q/2⌋)` with
bounded noise coordinates. -/
theorem mem_support_encrypt {P : BGG14Params} (hq : 1 ≤ P.modulus)
    {sampleNoise : ProbComp (ZMod P.modulus)} {noiseBound : ℕ}
    (hnoise : ∀ e ∈ (ProbComp.eval sampleNoise).support, (ZMod.valMinAbs e).natAbs ≤ noiseBound)
    (mpk : BGG14Mpk) (x : Fin P.attrLen → Bool) (msg : Bool)
    {ct : BGG14Ct}
    (hct : ct ∈ (ProbComp.eval (encrypt P sampleNoise mpk (List.ofFn x) msg)).support) :
    let A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus) :=
      decodeModMatrix P.modulus mpk.matA
    let B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus) :=
      fun idx => decodeModMatrix P.modulus
        (mpk.matB.getD idx.val (RowTable.tabulate 0 0 fun _ _ => 0))
    let u : Fin P.n → ZMod P.modulus := decodeModVec P.modulus mpk.targetU
    ∃ (s : Fin P.n → ZMod P.modulus) (e0 : Fin P.mA → ℤ) (eu : ℤ)
      (eB : Fin P.attrLen → Fin P.mG → ℤ),
      (∀ c, (e0 c).natAbs ≤ noiseBound) ∧ eu.natAbs ≤ noiseBound ∧
      (∀ idx j, (eB idx j).natAbs ≤ P.smudgeBound) ∧
      ct.attrs = List.ofFn x ∧
      decodeModVec P.modulus ct.c0 = s ᵥ* A + (fun c => (e0 c : ZMod P.modulus)) ∧
      ct.cB = List.ofFn (fun idx => encodeModVec
        (s ᵥ* (B idx + if x idx then flatGadget P.n P.modulus P.width else 0) +
          fun j => (eB idx j : ZMod P.modulus))) ∧
      (ct.cu : ZMod P.modulus) = s ⬝ᵥ u + (eu : ZMod P.modulus) +
        if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0 := by
  have : NeZero P.modulus := ⟨by omega⟩
  supp_cases hct [encrypt] with ⟨sList, _, e0List, he0, euVal, heu, eBFlat, heB, rfl⟩
  have he0_all := (ProbComp.mem_support_replicate_iff _ _ _).mp he0
  have heB_all := (ProbComp.mem_support_replicate_iff _ _ _).mp heB
  rcases heu with ⟨euZ, heuZ, rfl⟩
  let s : Fin P.n → ZMod P.modulus := fun i => (sList.getD i.val 0 : ZMod P.modulus)
  let e0 : Fin P.mA → ℤ := fun c => ZMod.valMinAbs (e0List.getD c.val 0 : ZMod P.modulus)
  let eu : ℤ := ZMod.valMinAbs euZ
  let eB : Fin P.attrLen → Fin P.mG → ℤ := fun idx j => eBFlat.getD (idx.val * P.mG + j.val) 0
  have he0_bd : ∀ c : Fin P.mA, (e0 c).natAbs ≤ noiseBound := fun c => by
    have hc : c.val < e0List.length := he0_all.1 ▸ c.isLt
    have hmem := he0_all.2 _ (List.getElem_mem hc)
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨z, hz, hzEq⟩
    simp only [e0, List.getD_eq_getElem _ _ hc, ← hzEq, ZMod.natCast_zmod_val]
    exact hnoise z hz
  have heB_bd : ∀ idx j, (eB idx j).natAbs ≤ P.smudgeBound := fun idx j => by
    have hpos : idx.val * P.mG + j.val < eBFlat.length := by
      rw [heB_all.1]; nlinarith [idx.isLt, j.isLt]
    have habs := abs_le.mp
      (abs_le_of_mem_support_sampleIntBox (heB_all.2 _ (List.getElem_mem hpos)))
    simp only [eB, List.getD_eq_getElem _ _ hpos]; omega
  refine ⟨s, e0, eu, eB, he0_bd, hnoise euZ heuZ, heB_bd, rfl, ?_, ?_, ?_⟩
  · ext c
    rw [decodeModVec,
      List.getD_eq_getElem _ _ (by simp [assembleCiphertext, BGG14Params.mA, c.isLt])]
    simp only [assembleCiphertext, List.getElem_map, List.getElem_range, cast_canonModNat hq,
      Int.cast_add, List.sum_map_range, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Pi.add_apply, _root_.Matrix.vecMul, dotProduct, s, e0, ZMod.coe_valMinAbs, decodeModMatrix]
  · refine List.ext_getElem (by simp [assembleCiphertext]) fun idx h1 _ => ?_
    have hidx : idx < P.attrLen := by simpa [assembleCiphertext] using h1
    simp only [assembleCiphertext, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      encodeModVec]
    refine List.ext_getElem (by simp) fun c h3 _ => ?_
    have hc : c < P.n * P.width := by simpa using h3
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hcast := cast_encrypt_attr_entry hq mpk x sList eBFlat hidx hc
    simp only [Pi.add_apply, s, eB]
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (canonModNat_lt hq _)]
  · simp only [assembleCiphertext, cast_canonModNat hq, Int.cast_add, List.sum_map_range,
      Int.cast_sum, Int.cast_mul, dotProduct, s, eu, decodeModVec, ZMod.coe_valMinAbs]
    cases msg <;> simp [-Int.natCast_ediv]

private theorem decrypt_residual_eq {n mA mG q : ℕ} (hq : 1 ≤ q)
    (A : _root_.Matrix (Fin n) (Fin mA) (ZMod q))
    (M : _root_.Matrix (Fin n) (Fin mG) (ZMod q))
    (s u : Fin n → ZMod q) (k : List ℤ) (c0 cC : List ℕ) (cu : ℕ)
    (e0 : Fin mA → ℤ) (e1 : Fin mG → ℤ) (eu : ℤ) (msg : Bool)
    (hsyn : hcatModMatrix A M *ᵥ (Int.cast ∘ fun i : Fin (mA + mG) => k.getD i.val 0) = u)
    (hc0 : decodeModVec q c0 = s ᵥ* A + fun c => (e0 c : ZMod q))
    (hc1 : decodeModVec q cC = s ᵥ* M + fun c => (e1 c : ZMod q))
    (hcu : (cu : ZMod q) = s ⬝ᵥ u + (eu : ZMod q) + if msg then ((q / 2 : ℕ) : ZMod q) else 0) :
    canonModNat q ((cu : ℤ) -
      ((((List.range mA).map fun c => k.getD c 0 * (c0.getD c 0 : ℤ)).sum) +
        (((List.range mG).map fun c => k.getD (mA + c) 0 * (cC.getD c 0 : ℤ)).sum))) =
      (((eu - ((fun c : Fin mA => k.getD c.val 0) ⬝ᵥ e0 +
          (fun c : Fin mG => k.getD (mA + c.val) 0) ⬝ᵥ e1) : ℤ) : ZMod q) +
        if msg then ((q / 2 : ℕ) : ZMod q) else 0).val := by
  have hcancel : s ⬝ᵥ u =
      (Int.cast ∘ fun c : Fin mA => k.getD c.val 0) ⬝ᵥ (s ᵥ* A) +
      (Int.cast ∘ fun c : Fin mG => k.getD (mA + c.val) 0) ⬝ᵥ (s ᵥ* M) := by
    rw [← hsyn, _root_.Matrix.dotProduct_mulVec]
    simp only [dotProduct, _root_.Matrix.vecMul, Function.comp_apply, Fin.sum_univ_add,
      hcatModMatrix]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => by simp [c.isLt, mul_comm]
    · exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]
  refine canonModNat_eq_val_of_cast hq ?_
  rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, hcu, hcancel,
    List.sum_map_range, List.sum_map_range, Int.cast_sum, Int.cast_sum]
  have hc0' : ∀ c : Fin mA, (c0.getD c.val 0 : ZMod q) = (s ᵥ* A) c + (e0 c : ZMod q) :=
    fun c => congrFun hc0 c
  have hc1' : ∀ c : Fin mG, (cC.getD c.val 0 : ZMod q) = (s ᵥ* M) c + (e1 c : ZMod q) :=
    fun c => congrFun hc1 c
  simp only [Int.cast_mul, Int.cast_natCast, hc0', hc1', mul_add, Finset.sum_add_distrib,
    Int.cast_sub, Int.cast_add, dotProduct, Function.comp_apply, Int.cast_sum]
  ring

/-- Exact zero-error decryption correctness of BGG+14 KP-ABE for any depth-`<= P.maxDepth` circuit
`C` satisfying `C(x) = true`, whenever `4 * totalNoiseBound P noiseBound keyBound + 2 < P.modulus`
and `keyBound` upper-bounds the `pptSampleLeft` key coordinates. -/
theorem decrypt_correct {P : BGG14Params} (hqw : P.modulus ≤ 2 ^ P.width)
    {sampleNoise : ProbComp (ZMod P.modulus)} {noiseBound keyBound : ℕ}
    (hnoise : ∀ e ∈ (ProbComp.eval sampleNoise).support, (ZMod.valMinAbs e).natAbs ≤ noiseBound)
    {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (P.sSq : ℝ) = s ^ 2) (hsG_eq : (P.sGSq : ℝ) = sG ^ 2)
    (hgap : ∀ R : _root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ,
      (∀ j p, (R j p).natAbs ≤ P.trapdoorBound) →
      (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (P.sSq : ℝ) ∧
      s * Real.sqrt (P.mKey : ℕ) *
          ((P.tail : ℝ) +
            3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.mG : ℕ) *
          ((P.tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (keyBound : ℝ))
    (hmod : 4 * totalNoiseBound P noiseBound keyBound + 2 < P.modulus)
    {mpk : BGG14Mpk} {msk : BGG14Msk}
    (hkeys : (mpk, msk) ∈ (ProbComp.eval (setup P)).support)
    (C : Circuit Boolean.signature P.attrLen 1) (hdepth : C.depth ≤ P.maxDepth)
    (x : Fin P.attrLen → Bool) (hsat : C.eval Boolean.interpretation x 0 = true) (msg : Bool)
    {sk : BGG14Sk} (hsk : sk ∈ (ProbComp.eval (keyGen P msk ⟨P.attrLen, C⟩)).support)
    {ct : BGG14Ct}
    (hct : ct ∈ (ProbComp.eval (encrypt P sampleNoise mpk (List.ofFn x) msg)).support) :
    decrypt sk ct = some msg := by
  have hq : 1 ≤ P.modulus := by omega
  have : NeZero P.modulus := ⟨by omega⟩
  obtain ⟨hmpk_eq, hR_bd, hA_enc, hR_enc, hB_enc, hu_enc⟩ := mem_support_setup hq hkeys
  set Abar := decodeModMatrix (r := P.n) (c := P.mbar) P.modulus msk.baseA
  set R := decodeTrapdoorMatrix (mbar := P.mbar) (n := P.n) (w := P.width) msk.trapdoor
  set A := mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R 1)
  set B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus) :=
    fun idx => decodeModMatrix P.modulus
      (mpk.matB.getD idx.val (RowTable.tabulate 0 0 fun _ _ => 0))
  set u : Fin P.n → ZMod P.modulus := decodeModVec P.modulus mpk.targetU
  supp_cases hsk [keyGen] with ⟨k, hk, rfl⟩
  rw [hmpk_eq, hA_enc, hR_enc, hu_enc,
    addFlatGadgetTable_eq_encodeModMatrix hq, hB_enc, decodeModMatrix_evalPkExec hq B C] at hk
  have hsyn := (mem_support_pptSampleLeft_syndrome hq hqw Abar R
    (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width) u
    P.sSq P.sGSq P.tail P.prec P.maxTrials hk).2
  have hk_bd : ∀ i : Fin P.mKey, (k.getD i.val 0).natAbs ≤ keyBound :=
    mem_support_pptSampleLeft_natAbs_le hq hqw Abar R _ u hs hsG hs_eq hsG_eq
      (hgap R hR_bd).1 P.tail P.prec P.maxTrials keyBound (hgap R hR_bd).2 hk
  obtain ⟨s, e0, eu, eB, he0_bd, heu_bd, heB_bd, hattrs, hc0, hcB, hcu⟩ :=
    mem_support_encrypt hq hnoise mpk x msg hct
  have hA_dec : decodeModMatrix P.modulus mpk.matA = A := by
    ext i j
    simp [hA_enc, decodeModMatrix, encodeModMatrix, RowTable.entry_tabulate_of_lt _ i.isLt j.isLt]
  rw [hA_dec] at hc0
  set errC : Fin P.mG → ℤ := evalErr P.modulus P.width B C x eB
  have hcC_dec : decodeModVec P.modulus
      (evalCtExec ⟨P.modulus, P.n, P.width, msk.mpk.matB, ct.attrs, ct.cB, ⟨P.attrLen, C⟩⟩) =
      s ᵥ* (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width) +
        fun j => (errC j : ZMod P.modulus) := by
    rw [hmpk_eq, hB_enc, hattrs, hcB, decodeModVec_evalCtExec hq B C x,
      evalCt_eq_evalErr hq hqw s B C x _ eB (fun _ => rfl), hsat, ite_eq_left rfl]
  have hr_val := decrypt_residual_eq hq A
    (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width)
    s u k ct.c0 _ ct.cu e0 errC eu msg hsyn hc0 hcC_dec hcu
  have h0 := natAbs_dotProduct_le (fun c : Fin P.mA => k.getD c.val 0) e0
    (fun c => hk_bd (Fin.castAdd P.mG c)) he0_bd
  have h1 := natAbs_dotProduct_le (fun c : Fin P.mG => k.getD (P.mA + c.val) 0) errC
    (fun c => hk_bd (Fin.natAdd P.mA c)) fun j => (natAbs_evalErr_le B C x eB heB_bd j).trans
      (Nat.mul_le_mul_right P.smudgeBound (Nat.pow_le_pow_right (Nat.succ_pos _) hdepth))
  have htot : (eu - ((fun c : Fin P.mA => k.getD c.val 0) ⬝ᵥ e0 +
      (fun c : Fin P.mG => k.getD (P.mA + c.val) 0) ⬝ᵥ errC)).natAbs ≤
      totalNoiseBound P noiseBound keyBound := by
    refine ((Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add_left (Int.natAbs_add_le _ _) _)).trans ?_
    simp only [Fintype.card_fin, totalNoiseBound, BGG14Params.mG, Nat.succ_eq_add_one,
      mul_assoc] at h0 h1 ⊢
    omega
  dsimp only [BGG14Params.mA, BGG14Params.mG] at htot
  simp only [decrypt]
  rw [hr_val, decodeBit_of_noise_bound msg _ (by omega)]

/-- `KPABE.Correct` instantiation of `decrypt_correct` for `toKPABE`. -/
theorem toKPABE_correct {P : BGG14Params} (hqw : P.modulus ≤ 2 ^ P.width)
    {sampleNoise : ProbComp (ZMod P.modulus)} {noiseBound keyBound : ℕ}
    (hnoise : ∀ e ∈ (ProbComp.eval sampleNoise).support, (ZMod.valMinAbs e).natAbs ≤ noiseBound)
    {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (P.sSq : ℝ) = s ^ 2) (hsG_eq : (P.sGSq : ℝ) = sG ^ 2)
    (hgap : ∀ R : _root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ,
      (∀ j p, (R j p).natAbs ≤ P.trapdoorBound) →
      (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (P.sSq : ℝ) ∧
      s * Real.sqrt (P.mKey : ℕ) *
          ((P.tail : ℝ) +
            3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.mG : ℕ) *
          ((P.tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (keyBound : ℝ))
    (hmod : 4 * totalNoiseBound P noiseBound keyBound + 2 < P.modulus) :
    (toKPABE P sampleNoise).Correct (fun C x => C.val.eval Boolean.interpretation x 0) :=
  fun _ hkeys C x msg hsat _ hsk _ hct =>
    decrypt_correct hqw hnoise hs hsG hs_eq hsG_eq hgap hmod hkeys C.val C.property x hsat msg
      hsk hct

/-! ### 6. Ciphertext compactness (independent of circuit size `S`) -/

/-- Explicit upper bound on `(BGG14Ct.enc ct).length`, depending only on `(ℓ, n, mbar, w, q.size)`
and completely independent of policy circuit size `S`. -/
@[expose] def ctMaxLen (ℓ n mbar w q : ℕ) : ℕ :=
  2 * ℓ + 1 +
    (2 * ((mbar + n * w) * (2 * q.size + 1)) + 1 +
      (2 * (ℓ * (2 * ((n * w) * (2 * q.size + 1)) + 1)) + 1 + q.size))

/-- Every ciphertext in the support of `encrypt` encodes in at most
`ctMaxLen P.attrLen P.n P.mbar P.width P.modulus` bits, independent of any circuit size `S`. -/
theorem length_encCt_le {P : BGG14Params}
    (sampleNoise : ProbComp (ZMod P.modulus)) (mpk : BGG14Mpk)
    {attrs : List Bool} (hattrs : attrs.length ≤ P.attrLen) (msg : Bool)
    {ct : BGG14Ct} (hct : ct ∈ (ProbComp.eval (encrypt P sampleNoise mpk attrs msg)).support) :
    (BGG14Ct.enc ct).length ≤ ctMaxLen P.attrLen P.n P.mbar P.width P.modulus := by
  supp_cases hct [encrypt] with ⟨sList, _, e0List, _, euVal, _, eBFlat, _, rfl⟩
  have hlt_enc (z : ℤ) : (encNat (canonModNat P.modulus z)).length ≤ P.modulus.size := by
    rw [← length_encNat_eq_size]
    exact length_encNat_mono (canonModNat_le P.modulus z)
  have hc0 : (encNatList (assembleCiphertext P mpk attrs msg sList e0List euVal eBFlat).c0).length ≤
      (P.mbar + P.n * P.width) * (2 * P.modulus.size + 1) := by
    refine length_encList_le_mul encNat (by simp [assembleCiphertext]) fun x hx => ?_
    simp only [assembleCiphertext, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩; exact hlt_enc _
  have hcB :
      (modVecListEnc (assembleCiphertext P mpk attrs msg sList e0List euVal eBFlat).cB).length ≤
      P.attrLen * (2 * ((P.n * P.width) * (2 * P.modulus.size + 1)) + 1) := by
    refine length_encList_le_mul (encList encNat) (by simp [assembleCiphertext]) fun v hv => ?_
    simp only [assembleCiphertext, List.mem_map] at hv
    rcases hv with ⟨_, _, rfl⟩
    refine length_encList_le_mul encNat (by simp) fun x hx => ?_
    simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact hlt_enc _
  have hcu : (encNat (assembleCiphertext P mpk attrs msg sList e0List euVal eBFlat).cu).length ≤
      P.modulus.size := hlt_enc _
  have ha : (assembleCiphertext P mpk attrs msg sList e0List euVal eBFlat).attrs.length ≤
      P.attrLen := by simpa [assembleCiphertext] using hattrs
  unfold ctMaxLen
  enc_len [BGG14Ct.enc_apply, BGG14Ct.encFields]

/-- `ctMaxLen` is polynomially bounded whenever `(ℓ, n, mbar, w)` and `q.size` are polynomially
bounded (which holds under any sub-exponential modulus-to-noise ratio, independent of circuit size
`S`). -/
theorem polynomiallyBounded_ctMaxLen {ℓ n mbar w q : ℕ → ℕ}
    (hℓ : PolynomiallyBounded ℓ) (hn : PolynomiallyBounded n)
    (hmbar : PolynomiallyBounded mbar) (hw : PolynomiallyBounded w)
    (hqsize : PolynomiallyBounded fun κ => (q κ).size) :
    PolynomiallyBounded fun κ => ctMaxLen (ℓ κ) (n κ) (mbar κ) (w κ) (q κ) := by
  unfold ctMaxLen; fun_prop

end Cslib.Crypto.AdvancedEnc.BGG14
