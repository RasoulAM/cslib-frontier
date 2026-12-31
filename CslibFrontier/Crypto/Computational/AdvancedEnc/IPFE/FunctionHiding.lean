/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualPairingVS
public import CslibFrontier.Crypto.Computational.Pairing.BoundedDLog
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Secret-Key Function-Hiding Inner-Product Functional Encryption from `SubExpSXDH`

Implements secret-key function-hiding inner-product functional encryption (FH-IPFE) in asymmetric
prime-order bilinear groups over `BiDecodablePairingGroupFamily` and `PrimePairingSetup`, using
`(2 * ℓ + 2)`-dimensional `k = 1` dual pairing vector spaces (`DualPairingVS.lean`), rank-`≤ ℓ`
matrix factorization (`DualPairingAlgebra.lean`), and bounded target-group discrete logarithms
(`CslibFrontier/Crypto/Computational/Pairing/BoundedDLog.lean`).

This module establishes exact `GT` and bounded integer decryption correctness, soundness, malformed
and out-of-range rejection, and sub-exponential multi-key, multi-ciphertext selective
(static-query) IND and SIM function-hiding security from `SubExpSXDH` with a universal reciprocal
exponent `d > 0` (independent of the vector dimension and query counts).

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.FHIPFEMsk`, `Cslib.Crypto.AdvancedEnc.IPFE.encFHIPFEMsk`:
  master secret key `(desc, dim, basisMat, dualBasisMat)` and its framed binary encoding.
* `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEKeyVec`, `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEEncVec`:
  zero-padded `(2 * ℓ + 2)`-dimensional key and ciphertext plaintext embeddings.
* `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFESetupGivenDesc`,
  `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFESetup`, `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEKeyGen`,
  `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEEnc`, `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEDecGT`,
  `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEDec`: FH-IPFE scheme algorithms (certified
  strict-PPT / polynomial-time).
* `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEViewComp`,
  `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEViewEnsemble`,
  `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFESimComp`,
  `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFESimEnsemble`: real view sampler, strict-PPT simulator,
  and their encoded word ensembles.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.isPPTOn_fhIPFESetupGivenDesc`, `isPPTOn_fhIPFESetup`,
  `isPPTOn_fhIPFEKeyGen`, `isPPTOn_fhIPFEEnc`, `computableInPolyTime_fhIPFEDecGT`,
  `computableInPolyTime_fhIPFEDec`, `isPPTOn_fhIPFEViewComp`, `isPPTOn_fhIPFESimComp`:
  uniform strict-PPT and polynomial-time certificates.
* `Cslib.Crypto.AdvancedEnc.IPFE.fhIPFEDecGT_correct`, `fhIPFEDec_correct`,
  `fhIPFEDec_correct_valMinAbs`, `fhIPFEDec_sound`, `fhIPFEDec_eq_none_of_length_ne`,
  `fhIPFEDec_eq_none_of_gt`: exact `GT` and bounded DLog correctness, soundness, and rejection.
* `Cslib.Crypto.AdvancedEnc.IPFE.SubExpSXDH.fhIPFE_subExpIndSecure`,
  `Cslib.Crypto.AdvancedEnc.IPFE.SubExpSXDH.fhIPFE_subExpSimSecure`:
  sub-exponential multi-key, multi-ciphertext selective (static-query) IND and SIM
  function-hiding security from `SubExpSXDH` with a universal reciprocal exponent `d > 0`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; dual pairing vector space and function-hiding IPFE
  background).
* [M. Abdalla, F. Bourse, A. De Caro, D. Pointcheval, *Simple Functional Encryption Schemes for
  Inner Products*][AbdallaBourseDeCaroPointcheval2015] (PKC 2015; inner-product functional
  encryption background).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Builds on in-repo `cslib-frontier` foundations
  (https://github.com/cslib-community/cslib-frontier, commit
  `9b99f55d34c2c21db2bed0531f4c37d5aced45f1`, Apache-2.0), directly importing a module authored by
  Erik Demaine
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM Filter
open scoped ENNReal NNReal Matrix

/-! ### Master secret key, vector embeddings, and FH-IPFE algorithms -/

/-- Master secret key of the `(2 * ℓ + 2)`-dimensional DPVS function-hiding IPFE scheme. -/
structure FHIPFEMsk (P : BiDecodablePairingGroupFamily) where
  /-- Public pairing-group description. -/
  desc : P.G₀.Desc
  /-- Plaintext inner-product vector dimension `ℓ` (encoded in unary). -/
  dim : ℕ
  /-- Basis matrix `B` of dimension `(2 * dim + 2) × (2 * dim + 2)`. -/
  basisMat : List (List ℕ)
  /-- Dual basis matrix `B* = (B⁻¹)ᵀ` of dimension `(2 * dim + 2) × (2 * dim + 2)`. -/
  dualBasisMat : List (List ℕ)

/-- Framed binary encoding of `FHIPFEMsk P`. -/
enc_structure encFHIPFEMsk (P : BiDecodablePairingGroupFamily) : FHIPFEMsk P where
  desc : P.G₀.encDesc,
  dim : encUnary,
  basisMat : encMatNat,
  dualBasisMat : encMatNat

/-- `(2 * ℓ + 2)`-dimensional key plaintext vector `(x, 0^ℓ, r, 0)`. -/
@[expose] def fhIPFEKeyVec (ℓ : ℕ) (x : List ℕ) (r : ℕ) : List ℕ :=
  padZero ℓ x ++ List.replicate ℓ 0 ++ [r, 0]

/-- `(2 * ℓ + 2)`-dimensional ciphertext plaintext vector `(y, 0^ℓ, 0, s)`. -/
@[expose] def fhIPFEEncVec (ℓ : ℕ) (y : List ℕ) (s : ℕ) : List ℕ :=
  padZero ℓ y ++ List.replicate ℓ 0 ++ [0, s]

/-- Setup for a fixed pairing-group description `d` (reusable when sharing `d` across instances). -/
@[expose] noncomputable def fhIPFESetupGivenDesc (P : BiDecodablePairingGroupFamily)
    (κ ℓ : ℕ) (d : P.G₀.Desc) : ProbComp (FHIPFEMsk P) := do
  let (BMat, BStarMat) ← sampleDualBasis P.G₀ κ (2 * ℓ + 2) d
  return ⟨d, ℓ, BMat, BStarMat⟩

/-- Full FH-IPFE setup sampling group parameters `d ← S.setup κ` and a dual basis in dimension
`2 * ℓ + 2`. -/
@[expose] noncomputable def fhIPFESetup (S : PrimePairingSetup) (κ ℓ : ℕ) :
    ProbComp (FHIPFEMsk S.P) := do
  let d ← S.setup κ
  fhIPFESetupGivenDesc S.P κ ℓ d

/-- Secret-key generation: draws `r ← sampleExp κ msk.desc` and encodes `[B *ᵥ (x, 0^ℓ, r, 0)]₀`. -/
@[expose] noncomputable def fhIPFEKeyGen (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (msk : FHIPFEMsk P) (x : List ℕ) : ProbComp (List (List Bool)) := do
  let r ← P.G₀.sampleExp κ msk.desc
  let g₀ := P.G₀.encode msk.desc (P.G₀.generator msk.desc)
  let bu := matVecMulMod (P.G₀.order msk.desc) msk.basisMat (fhIPFEKeyVec msk.dim x r)
  return bu.map fun c => P.G₀.smul (msk.desc, c, g₀)

/-- Secret-key encryption: draws `s ← sampleExp κ msk.desc` and encodes
`[B* *ᵥ (y, 0^ℓ, 0, s)]₁`. -/
@[expose] noncomputable def fhIPFEEnc (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (msk : FHIPFEMsk P) (y : List ℕ) : ProbComp (List (List Bool)) := do
  let s ← P.G₀.sampleExp κ msk.desc
  let g₁ := P.G₁.encode msk.desc (P.G₁.generator msk.desc)
  let bv := matVecMulMod (P.G₀.order msk.desc) msk.dualBasisMat (fhIPFEEncVec msk.dim y s)
  return bv.map fun c => P.G₁.smul (msk.desc, c, g₁)

/-- Validated `GT` decryption: computes the validated componentwise pairing in dimension
`2 * ℓ + 2`, returning `none` on malformed or wrong-length inputs. -/
@[expose] noncomputable def fhIPFEDecGT (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ) (sk ct : List (List Bool)) : Option (List Bool) :=
  dpvsPairWord P d (2 * ℓ + 2) sk ct

/-- Full FH-IPFE decryption recovering the bounded integer inner product in `[-outBound, outBound]`
via `PairingGroupFamily.boundedDLogGT`. -/
@[expose] noncomputable def fhIPFEDec (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ℓ outBound : ℕ) (sk ct : List (List Bool)) : Option ℤ :=
  (fhIPFEDecGT P d ℓ sk ct).bind (P.boundedDLogGT d outBound)

/-- Multi-key, multi-ciphertext FH-IPFE real view sampler returning `(d, sks, cts)` as a
`DPVSView S.P.G₀`. -/
@[expose] noncomputable def fhIPFEViewComp (S : PrimePairingSetup) (κ ℓ : ℕ)
    (X Y : List (List ℕ)) : ProbComp (DPVSView S.P.G₀) := do
  let msk ← fhIPFESetup S κ ℓ
  let rVals ← OracleComp.replicate X.length (S.P.G₀.sampleExp κ msk.desc)
  let sVals ← OracleComp.replicate Y.length (S.P.G₀.sampleExp κ msk.desc)
  let g₀ := S.P.G₀.encode msk.desc (S.P.G₀.generator msk.desc)
  let g₁ := S.P.G₁.encode msk.desc (S.P.G₁.generator msk.desc)
  let q := S.P.G₀.order msk.desc
  let sks := (X.zip rVals).map fun p =>
    (matVecMulMod q msk.basisMat (fhIPFEKeyVec ℓ p.1 p.2)).map fun c =>
      S.P.G₀.smul (msk.desc, c, g₀)
  let cts := (Y.zip sVals).map fun p =>
    (matVecMulMod q msk.dualBasisMat (fhIPFEEncVec ℓ p.1 p.2)).map fun c =>
      S.P.G₁.smul (msk.desc, c, g₁)
  return ⟨msk.desc, sks, cts⟩

/-- Encoded multi-key, multi-ciphertext real FH-IPFE word ensemble for dimension schedule `ℓ` and
query families `X, Y`. -/
@[expose] noncomputable def fhIPFEViewEnsemble (S : PrimePairingSetup) (ℓ : ℕ → ℕ)
    (X Y : ℕ → List (List ℕ)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (fhIPFEViewComp S κ (ℓ κ) (X κ) (Y κ))).map (encDPVSView S.P.G₀)

/-- Strict-PPT function-hiding simulator taking only `(κ, ℓ, qC, M)` and sampling a view for the
rank-`≤ ℓ` factorization of the inner-product leakage matrix `M`. -/
@[expose] noncomputable def fhIPFESimComp (S : PrimePairingSetup) (κ ℓ qC : ℕ)
    (M : List (List ℕ)) : ProbComp (DPVSView S.P.G₀) :=
  let p := factorInnerProdMatrix (S.primeOrder κ) ℓ qC M
  fhIPFEViewComp S κ ℓ p.1 p.2

/-- Encoded word ensemble produced by the strict-PPT function-hiding simulator `fhIPFESimComp`. -/
@[expose] noncomputable def fhIPFESimEnsemble (S : PrimePairingSetup) (ℓ qC : ℕ → ℕ)
    (M : ℕ → List (List ℕ)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (fhIPFESimComp S κ (ℓ κ) (qC κ) (M κ))).map (encDPVSView S.P.G₀)

/-! ### Uniform polynomial-time and strict-PPT certificates -/

private theorem computableInPolyTime_fhIPFEKeyVec {α : Type} {encIn : α ↪ List Bool}
    {ℓ r : α → ℕ} {x : α → List ℕ}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => fhIPFEKeyVec (ℓ a) (x a) (r a)) encIn (encList encNat) := by
  have _ := ComputableInPolyTime.replicate hℓ (.const (encOut := encNat) 0)
  unfold fhIPFEKeyVec
  polytime

private theorem computableInPolyTime_fhIPFEEncVec {α : Type} {encIn : α ↪ List Bool}
    {ℓ s : α → ℕ} {y : α → List ℕ}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hy : ComputableInPolyTime y encIn (encList encNat))
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun a => fhIPFEEncVec (ℓ a) (y a) (s a)) encIn (encList encNat) := by
  have _ := ComputableInPolyTime.replicate hℓ (.const (encOut := encNat) 0)
  unfold fhIPFEEncVec
  polytime

/-- `fhIPFESetupGivenDesc` is uniform strict PPT (unary `κ` and `ℓ`). -/
theorem isPPTOn_fhIPFESetupGivenDesc (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encProd (encProd encUnary encUnary) P.G₀.encDesc) (encFHIPFEMsk P)
      (fun ⟨⟨κ, ℓ⟩, d⟩ => fhIPFESetupGivenDesc P κ ℓ d) := by
  let encIn := encProd (encProd encUnary encUnary) P.G₀.encDesc
  have hℓ : ComputableInPolyTime (fun p : (ℕ × ℕ) × P.G₀.Desc => p.1.2) encIn encUnary := by
    polytime
  have hdim : ComputableInPolyTime (fun p : (ℕ × ℕ) × P.G₀.Desc => 2 * p.1.2 + 2) encIn encUnary :=
    ((hℓ.unary_add' hℓ).unary_add' (.const 2)).of_enc_eq fun p => congrArg encUnary (by omega)
  have hB := isPPTOn_sampleDualBasis P.G₀ (encIn := encIn) (n := fun p => p.1.1)
    (d := fun p => p.2) (by polytime) hdim (by polytime)
  exact (hB.map_with (f := fun p Bp => (⟨p.2, p.1.2, Bp.1, Bp.2⟩ : FHIPFEMsk P))
    (encFHIPFEMsk_mk_polyTime P (by polytime) (by polytime) (by polytime) (by polytime))).congr
    fun _ => by simp only [fhIPFESetupGivenDesc, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_map, PMF.map, Function.comp_def]

/-- `fhIPFESetup` is uniform strict PPT (unary `κ` and `ℓ`). -/
theorem isPPTOn_fhIPFESetup (S : PrimePairingSetup) :
    IsPPTOn (encProd encUnary encUnary) (encFHIPFEMsk S.P) (fun ⟨κ, ℓ⟩ => fhIPFESetup S κ ℓ) := by
  have hd : IsPPTOn (encProd encUnary encUnary) S.P.G₀.encDesc (fun p : ℕ × ℕ => S.setup p.1) :=
    S.setup_ppt.preprocess (by polytime)
  exact (hd.keep_input.bind (isPPTOn_fhIPFESetupGivenDesc S.P)).congr fun p => by
    simp [fhIPFESetup, ProbComp.eval_bind]

private theorem isPPTOn_fhIPFEVecEncode (P : BiDecodablePairingGroupFamily)
    (getMat : FHIPFEMsk P → List (List ℕ)) (mkVec : ℕ → List ℕ → ℕ → List ℕ)
    (smulGen : P.G₀.Desc × ℕ → List Bool)
    (hMat : ∀ {α : Type} {encIn : α ↪ List Bool} {f : α → FHIPFEMsk P},
      ComputableInPolyTime f encIn (encFHIPFEMsk P) →
      ComputableInPolyTime (fun a => getMat (f a)) encIn encMatNat)
    (hVec : ∀ {α : Type} {encIn : α ↪ List Bool} {ℓ r : α → ℕ} {x : α → List ℕ},
      ComputableInPolyTime ℓ encIn encUnary → ComputableInPolyTime x encIn (encList encNat) →
      ComputableInPolyTime r encIn encNat →
      ComputableInPolyTime (fun a => mkVec (ℓ a) (x a) (r a)) encIn (encList encNat))
    (hSmul : ComputableInPolyTime smulGen (encProd P.G₀.encDesc encNat) encBits) :
    IsPPTOn (encProd (encProd encUnary (encFHIPFEMsk P)) (encList encNat)) encElemVec
      (fun ⟨⟨κ, msk⟩, x⟩ => do
        let r ← P.G₀.sampleExp κ msk.desc
        return (matVecMulMod (P.G₀.order msk.desc) (getMat msk) (mkVec msk.dim x r)).map
          fun c => smulGen (msk.desc, c)) := by
  let encIn := encProd (encProd encUnary (encFHIPFEMsk P)) (encList encNat)
  have hr := P.G₀.isPPTOn_sampleExp (encIn := encIn) (n := fun p => p.1.1)
    (d := fun p => p.1.2.desc) (by polytime) (by polytime)
  have hmv := computableInPolyTime_matVecMulMod P.G₀ (encIn := encProd encIn encNat)
    (d := fun q => q.1.1.2.desc) (M := fun q => getMat q.1.1.2)
    (v := fun q => mkVec q.1.1.2.dim q.1.2 q.2) (by polytime) (hMat (by polytime))
    (hVec (by polytime) (by polytime) (by polytime))
  exact (hr.map_with (f := fun p r =>
      (matVecMulMod (P.G₀.order p.1.2.desc) (getMat p.1.2) (mkVec p.1.2.dim p.2 r)).map
        fun c => smulGen (p.1.2.desc, c))
    (ComputableInPolyTime.mapWith hSmul (by polytime) hmv)).congr fun _ => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map,
      Function.comp_def]

/-- `fhIPFEKeyGen` is uniform strict PPT (unary `κ`). -/
theorem isPPTOn_fhIPFEKeyGen (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encProd (encProd encUnary (encFHIPFEMsk P)) (encList encNat)) encElemVec
      (fun ⟨⟨κ, msk⟩, x⟩ => fhIPFEKeyGen P κ msk x) :=
  (isPPTOn_fhIPFEVecEncode P FHIPFEMsk.basisMat fhIPFEKeyVec
    (fun q => P.G₀.smul (q.1, q.2, P.G₀.encode q.1 (P.G₀.generator q.1)))
    (fun h => encFHIPFEMsk_basisMat_polyTime P h)
    (fun h1 h2 h3 => computableInPolyTime_fhIPFEKeyVec h1 h2 h3)
    (by realize_ppt)).congr fun _ => by simp [fhIPFEKeyGen]

/-- `fhIPFEEnc` is uniform strict PPT (unary `κ`). -/
theorem isPPTOn_fhIPFEEnc (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encProd (encProd encUnary (encFHIPFEMsk P)) (encList encNat)) encElemVec
      (fun ⟨⟨κ, msk⟩, y⟩ => fhIPFEEnc P κ msk y) :=
  (isPPTOn_fhIPFEVecEncode P FHIPFEMsk.dualBasisMat fhIPFEEncVec
    (fun q => P.G₁.smul (q.1, q.2, P.G₁.encode q.1 (P.G₁.generator q.1)))
    (fun h => encFHIPFEMsk_dualBasisMat_polyTime P h)
    (fun h1 h2 h3 => computableInPolyTime_fhIPFEEncVec h1 h2 h3)
    (by realize_ppt)).congr fun _ => by simp [fhIPFEEnc]

/-- `fhIPFEDecGT` is uniformly computable in polynomial time (unary `ℓ`). -/
@[fun_prop] theorem computableInPolyTime_fhIPFEDecGT (P : BiDecodablePairingGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {ℓ : α → ℕ} {sk ct : α → List (List Bool)}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hsk : ComputableInPolyTime sk encIn encElemVec)
    (hct : ComputableInPolyTime ct encIn encElemVec) :
    ComputableInPolyTime (fun a => fhIPFEDecGT P (d a) (ℓ a) (sk a) (ct a))
      encIn (encSilentOption encBits) := by
  have hN : ComputableInPolyTime (fun a => 2 * ℓ a + 2) encIn encUnary :=
    ((hℓ.unary_add' hℓ).unary_add' (.const 2)).of_enc_eq fun a => congrArg encUnary (by omega)
  exact computableInPolyTime_dpvsPairWord P hd hN hsk hct

/-- `fhIPFEDec` is uniformly computable in polynomial time (unary `ℓ` and `outBound`). -/
@[fun_prop] theorem computableInPolyTime_fhIPFEDec (P : BiDecodablePairingGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {ℓ outBound : α → ℕ} {sk ct : α → List (List Bool)}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hB : ComputableInPolyTime outBound encIn encUnary)
    (hsk : ComputableInPolyTime sk encIn encElemVec)
    (hct : ComputableInPolyTime ct encIn encElemVec) :
    ComputableInPolyTime (fun a => fhIPFEDec P (d a) (ℓ a) (outBound a) (sk a) (ct a))
      encIn (encSilentOption encIntBin) := by
  have hgt := computableInPolyTime_fhIPFEDecGT P hd hℓ hsk hct
  have hdl : ComputableInPolyTime
      (fun p : α × List Bool => P.boundedDLogGT (d p.1) (outBound p.1) p.2)
      (encProd encIn encBits) (encSilentOption encIntBin) :=
    P.toPairingGroupFamily.computableInPolyTime_boundedDLogGT
      (by polytime) (by polytime) (by polytime)
  exact (hgt.optionElimWithInput (.const none) hdl).of_enc_eq fun a => by
    unfold fhIPFEDec
    cases fhIPFEDecGT P (d a) (ℓ a) (sk a) (ct a) <;> rfl

private theorem computableInPolyTime_fhIPFEViewRow (F : PrimeOrderGroupFamily)
    (mkVec : ℕ → List ℕ → ℕ → List ℕ) (smulGen : F.Desc × ℕ → List Bool)
    (hVec : ∀ {α : Type} {encIn : α ↪ List Bool} {ℓ r : α → ℕ} {x : α → List ℕ},
      ComputableInPolyTime ℓ encIn encUnary → ComputableInPolyTime x encIn (encList encNat) →
      ComputableInPolyTime r encIn encNat →
      ComputableInPolyTime (fun a => mkVec (ℓ a) (x a) (r a)) encIn (encList encNat))
    (hSmul : ComputableInPolyTime smulGen (encProd F.encDesc encNat) encBits) :
    ComputableInPolyTime
      (fun ⟨⟨⟨d, ℓ⟩, B⟩, ⟨x, r⟩⟩ =>
        (matVecMulMod (F.order d) B (mkVec ℓ x r)).map fun c => smulGen (d, c))
      (encProd (encProd (encProd F.encDesc encUnary) encMatNat)
        (encProd (encList encNat) encNat)) encElemVec :=
  ComputableInPolyTime.mapWith hSmul (by polytime)
    (computableInPolyTime_matVecMulMod F (by polytime) (by polytime)
      (hVec (by polytime) (by polytime) (by polytime)))

private theorem computableInPolyTime_fhIPFEViewPost (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) ×
          (FHIPFEMsk P × (List ℕ × List ℕ))) =>
        let g₀ := P.G₀.encode q.2.1.desc (P.G₀.generator q.2.1.desc)
        let g₁ := P.G₁.encode q.2.1.desc (P.G₁.generator q.2.1.desc)
        let qOrd := P.G₀.order q.2.1.desc
        (⟨q.2.1.desc,
          (q.1.2.1.zip q.2.2.1).map fun p =>
            (matVecMulMod qOrd q.2.1.basisMat (fhIPFEKeyVec q.1.1.2 p.1 p.2)).map fun c =>
              P.G₀.smul (q.2.1.desc, c, g₀),
          (q.1.2.2.zip q.2.2.2).map fun p =>
            (matVecMulMod qOrd q.2.1.dualBasisMat (fhIPFEEncVec q.1.1.2 p.1 p.2)).map fun c =>
              P.G₁.smul (q.2.1.desc, c, g₁)⟩ : DPVSView P.G₀))
      (encProd (encProd (encProd encUnary encUnary) (encProd encMatNat encMatNat))
        (encProd (encFHIPFEMsk P) (encProd (encList encNat) (encList encNat))))
      (encDPVSView P.G₀) := by
  let encIn := encProd (encProd (encProd encUnary encUnary) (encProd encMatNat encMatNat))
    (encProd (encFHIPFEMsk P) (encProd (encList encNat) (encList encNat)))
  have hsks := ComputableInPolyTime.mapWith (encIn := encIn)
    (computableInPolyTime_fhIPFEViewRow P.G₀ fhIPFEKeyVec
      (fun p => P.G₀.smul (p.1, p.2, P.G₀.encode p.1 (P.G₀.generator p.1)))
      (fun h1 h2 h3 => computableInPolyTime_fhIPFEKeyVec h1 h2 h3) (by realize_ppt))
    (par := fun q => ((q.2.1.desc, q.1.1.2), q.2.1.basisMat))
    (list := fun q => q.1.2.1.zip q.2.2.1) (by polytime) (by polytime)
  have hcts := ComputableInPolyTime.mapWith (encIn := encIn)
    (computableInPolyTime_fhIPFEViewRow P.G₀ fhIPFEEncVec
      (fun p => P.G₁.smul (p.1, p.2, P.G₁.encode p.1 (P.G₁.generator p.1)))
      (fun h1 h2 h3 => computableInPolyTime_fhIPFEEncVec h1 h2 h3) (by realize_ppt))
    (par := fun q => ((q.2.1.desc, q.1.1.2), q.2.1.dualBasisMat))
    (list := fun q => q.1.2.2.zip q.2.2.2) (by polytime) (by polytime)
  exact encDPVSView_mk_polyTime P.G₀ (by polytime) hsks hcts

/-- `fhIPFEViewComp` is uniform strict PPT (unary `κ` and `ℓ`). -/
theorem isPPTOn_fhIPFEViewComp (S : PrimePairingSetup) :
    IsPPTOn (encProd (encProd encUnary encUnary) (encProd encMatNat encMatNat))
      (encDPVSView S.P.G₀) (fun ⟨⟨κ, ℓ⟩, ⟨X, Y⟩⟩ => fhIPFEViewComp S κ ℓ X Y) := by
  let encIn := encProd (encProd encUnary encUnary) (encProd encMatNat encMatNat)
  let encM := encProd encIn (encFHIPFEMsk S.P)
  let encMR := encProd encM (encList encNat)
  let encOut := encProd encIn
    (encProd (encFHIPFEMsk S.P) (encProd (encList encNat) (encList encNat)))
  have hs1 : IsPPTOn encIn encOut (fun p => do
      let msk ← fhIPFESetup S p.1.1 p.1.2
      let rVals ← OracleComp.replicate p.2.1.length (S.P.G₀.sampleExp p.1.1 msk.desc)
      let sVals ← OracleComp.replicate p.2.2.length (S.P.G₀.sampleExp p.1.1 msk.desc)
      return (p, (msk, (rVals, sVals)))) := by
    have _ : IsPPTOn encIn (encFHIPFEMsk S.P) (fun p => fhIPFESetup S p.1.1 p.1.2) :=
      (isPPTOn_fhIPFESetup S).preprocess (by polytime)
    have _ : IsPPTOn encM (encList encNat)
        (fun ⟨⟨⟨κ, _⟩, ⟨X, _⟩⟩, msk⟩ =>
          OracleComp.replicate X.length (S.P.G₀.sampleExp κ msk.desc)) :=
      (S.P.G₀.isPPTOn_sampleExp (by polytime) (by polytime)).replicate (by polytime)
    have _ : IsPPTOn encMR (encList encNat)
        (fun ⟨⟨⟨⟨κ, _⟩, ⟨_, Y⟩⟩, msk⟩, _⟩ =>
          OracleComp.replicate Y.length (S.P.G₀.sampleExp κ msk.desc)) :=
      (S.P.G₀.isPPTOn_sampleExp (by polytime) (by polytime)).replicate (by polytime)
    realize_ppt
  exact (hs1.map (computableInPolyTime_fhIPFEViewPost S.P)).congr fun _ => by
    simp [fhIPFEViewComp, ProbComp.eval_bind, ProbComp.eval_map]

/-- `fhIPFESimComp` is uniform strict PPT (unary `κ, ℓ, qC`). -/
theorem isPPTOn_fhIPFESimComp (S : PrimePairingSetup) :
    IsPPTOn (encProd (encProd (encProd encUnary encUnary) encUnary) encMatNat) (encDPVSView S.P.G₀)
      (fun ⟨⟨⟨κ, ℓ⟩, qC⟩, M⟩ => fhIPFESimComp S κ ℓ qC M) := by
  have _ : ComputableInPolyTime
      (fun ⟨⟨⟨κ, _⟩, _⟩, _⟩ => S.primeOrder κ)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encMatNat) encNat :=
    S.primeOrder_poly.comp (by polytime)
  exact ((isPPTOn_fhIPFEViewComp S).preprocess
    (prepare := fun (⟨⟨⟨κ, ℓ⟩, qC⟩, M⟩ : ((ℕ × ℕ) × ℕ) × List (List ℕ)) =>
      ((κ, ℓ), factorInnerProdMatrix (S.primeOrder κ) ℓ qC M))
    (by polytime)).congr fun _ => rfl

/-! ### Exact `GT` correctness, bounded discrete-log correctness, soundness, and rejection -/

/-- Every `msk` sampled by `fhIPFESetupGivenDesc` stores an exact invertible dual basis pair
`(B.val, dualMat B)` in dimension `2 * ℓ + 2`. -/
theorem mem_support_fhIPFESetupGivenDesc (P : BiDecodablePairingGroupFamily) {κ ℓ : ℕ}
    {d : P.G₀.Desc} {msk : FHIPFEMsk P}
    (h : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc P κ ℓ d)).support) :
    ∃ B : GL (Fin (2 * ℓ + 2)) (ZMod (P.G₀.order d)),
      msk = ⟨d, ℓ, ofZModMat B.val, ofZModMat (dualMat B)⟩ := by
  supp_cases h [fhIPFESetupGivenDesc] with ⟨⟨BMat, BStarMat⟩, hB, rfl⟩
  obtain ⟨B, rfl, rfl⟩ := mem_support_sampleDualBasis P.G₀ hB
  exact ⟨B, rfl⟩

private theorem toZModVec_fhIPFEKeyVec_apply (q ℓ : ℕ) (x : List ℕ) (r : ℕ) (i : Fin (2 * ℓ + 2)) :
    toZModVec q (2 * ℓ + 2) (fhIPFEKeyVec ℓ x r) i =
      if i.val < ℓ then (x.getD i.val 0 : ZMod q)
      else if i.val = 2 * ℓ then (r : ZMod q)
      else 0 := by
  simp only [toZModVec_apply, fhIPFEKeyVec, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_append, length_padZero, List.length_replicate]
  by_cases h1 : i.val < ℓ
  · simp [h1, show i.val < ℓ + ℓ by omega, padZero]
  · by_cases h2 : i.val < 2 * ℓ
    · simp [h1, show i.val ≠ 2 * ℓ by omega, show i.val < ℓ + ℓ by omega,
        show i.val - ℓ < ℓ by omega]
    · by_cases h3 : i.val = 2 * ℓ
      · simp [h3, show ¬ 2 * ℓ < ℓ by omega, show ¬ 2 * ℓ < ℓ + ℓ by omega,
          show 2 * ℓ - (ℓ + ℓ) = 0 by omega]
      · have h4 : i.val - (ℓ + ℓ) = 1 := by omega
        simp [h1, h3, show ¬ i.val < ℓ + ℓ by omega, h4]

private theorem toZModVec_fhIPFEEncVec_apply (q ℓ : ℕ) (y : List ℕ) (s : ℕ) (i : Fin (2 * ℓ + 2)) :
    toZModVec q (2 * ℓ + 2) (fhIPFEEncVec ℓ y s) i =
      if i.val < ℓ then (y.getD i.val 0 : ZMod q)
      else if i.val = 2 * ℓ + 1 then (s : ZMod q)
      else 0 := by
  simp only [toZModVec_apply, fhIPFEEncVec, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_append, length_padZero, List.length_replicate]
  by_cases h1 : i.val < ℓ
  · simp [h1, show i.val < ℓ + ℓ by omega, padZero]
  · by_cases h2 : i.val < 2 * ℓ
    · simp [h1, show i.val ≠ 2 * ℓ + 1 by omega, show i.val < ℓ + ℓ by omega,
        show i.val - ℓ < ℓ by omega]
    · by_cases h3 : i.val = 2 * ℓ + 1
      · simp [h3, show ¬ 2 * ℓ + 1 < ℓ by omega, show ¬ 2 * ℓ + 1 < ℓ + ℓ by omega,
          show 2 * ℓ + 1 - (ℓ + ℓ) = 1 by omega]
      · have h4 : i.val - (ℓ + ℓ) = 0 := by omega
        simp [h1, h3, show ¬ i.val < ℓ + ℓ by omega, h4]

private theorem toZModVec_fhIPFEKeyVec_eq_update (q ℓ : ℕ) (x : List ℕ) (r : ℕ) :
    toZModVec q (2 * ℓ + 2) (fhIPFEKeyVec ℓ x r) =
      Function.update (toZModVec q (2 * ℓ + 2) (slotVec q ℓ x [])) ⟨2 * ℓ, by omega⟩
        (r : ZMod q) := by
  funext i
  rw [Function.update_apply, toZModVec_fhIPFEKeyVec_apply, toZModVec_slotVec_apply]
  by_cases hr : i = ⟨2 * ℓ, by omega⟩
  · subst hr
    simp [show ¬ 2 * ℓ < ℓ by omega]
  · have hne : i.val ≠ 2 * ℓ := fun h => hr (Fin.ext h)
    by_cases h1 : i.val < ℓ
    · simp [hr, h1]
    · by_cases h2 : i.val < 2 * ℓ <;> simp [hr, hne, h1, h2]

private theorem toZModVec_fhIPFEEncVec_eq_update (q ℓ : ℕ) (y : List ℕ) (s : ℕ) :
    toZModVec q (2 * ℓ + 2) (fhIPFEEncVec ℓ y s) =
      Function.update (toZModVec q (2 * ℓ + 2) (slotVec q ℓ y [])) ⟨2 * ℓ + 1, by omega⟩
        (s : ZMod q) := by
  funext i
  rw [Function.update_apply, toZModVec_fhIPFEEncVec_apply, toZModVec_slotVec_apply]
  by_cases hs : i = ⟨2 * ℓ + 1, by omega⟩
  · subst hs
    simp [show ¬ 2 * ℓ + 1 < ℓ by omega]
  · have hne : i.val ≠ 2 * ℓ + 1 := fun h => hs (Fin.ext h)
    by_cases h1 : i.val < ℓ
    · simp [hs, h1]
    · by_cases h2 : i.val < 2 * ℓ <;> simp [hs, hne, h1, h2]

/-- Inner product of the `(2 * ℓ + 2)`-dimensional key and ciphertext embeddings equals `⟨x, y⟩`. -/
theorem dotProduct_fhIPFEKeyVec_fhIPFEEncVec (q ℓ : ℕ) (x y : List ℕ) (r s : ℕ) :
    dotProduct (toZModVec q (2 * ℓ + 2) (fhIPFEKeyVec ℓ x r))
      (toZModVec q (2 * ℓ + 2) (fhIPFEEncVec ℓ y s)) =
      dotProduct (toZModVec q ℓ x) (toZModVec q ℓ y) := by
  rw [toZModVec_fhIPFEKeyVec_eq_update, toZModVec_fhIPFEEncVec_eq_update]
  have hcongr : dotProduct
      (Function.update (toZModVec q (2 * ℓ + 2) (slotVec q ℓ x [])) ⟨2 * ℓ, by omega⟩ (r : ZMod q))
      (Function.update (toZModVec q (2 * ℓ + 2) (slotVec q ℓ y [])) ⟨2 * ℓ + 1, by omega⟩
        (s : ZMod q)) =
      dotProduct (toZModVec q (2 * ℓ + 2) (slotVec q ℓ x []))
        (toZModVec q (2 * ℓ + 2) (slotVec q ℓ y [])) :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h1 : i = ⟨2 * ℓ, by omega⟩
      · subst h1
        update_simp
        simp only [toZModVec_slotVec_last_left, mul_zero]
      · by_cases h2 : i = ⟨2 * ℓ + 1, by omega⟩
        · subst h2
          update_simp
          simp only [toZModVec_slotVec_last_right, zero_mul]
        · update_simp
  rw [hcongr, dotProduct_slotVec]
  simp [dotProduct, toZModVec_apply]

private theorem mem_support_fhIPFEKeyGen_eq (P : BiDecodablePairingGroupFamily) {κ ℓ : ℕ}
    {d : P.G₀.Desc} {B : GL (Fin (2 * ℓ + 2)) (ZMod (P.G₀.order d))} {x : List ℕ}
    {sk : List (List Bool)}
    (h : sk ∈ (ProbComp.eval
      (fhIPFEKeyGen P κ ⟨d, ℓ, ofZModMat B.val, ofZModMat (dualMat B)⟩ x)).support) :
    ∃ r : ℕ, r < P.G₀.order d ∧
      sk = List.ofFn fun i : Fin (2 * ℓ + 2) =>
        P.G₀.encode d ((B.val *ᵥ toZModVec (P.G₀.order d) (2 * ℓ + 2) (fhIPFEKeyVec ℓ x r)) i •
          P.G₀.generator d) := by
  supp_cases h [fhIPFEKeyGen] with ⟨r, hr, rfl⟩
  exact ⟨r, P.G₀.lt_order_of_mem_support_sampleExp hr,
    encode_matVecMulMod_ofZModMat (F := P.G₀) d B.val _⟩

private theorem mem_support_fhIPFEEnc_eq (P : BiDecodablePairingGroupFamily) {κ ℓ : ℕ}
    {d : P.G₀.Desc} {B : GL (Fin (2 * ℓ + 2)) (ZMod (P.G₀.order d))} {y : List ℕ}
    {ct : List (List Bool)}
    (h : ct ∈ (ProbComp.eval
      (fhIPFEEnc P κ ⟨d, ℓ, ofZModMat B.val, ofZModMat (dualMat B)⟩ y)).support) :
    ∃ s : ℕ, s < P.G₀.order d ∧
      ct = List.ofFn fun i : Fin (2 * ℓ + 2) =>
        P.G₁.encode d ((dualMat B *ᵥ toZModVec (P.G₀.order d) (2 * ℓ + 2) (fhIPFEEncVec ℓ y s)) i •
          P.G₁.generator d) := by
  supp_cases h [fhIPFEEnc] with ⟨s, hs, rfl⟩
  exact ⟨s, P.G₀.lt_order_of_mem_support_sampleExp hs,
    encode_matVecMulMod_ofZModMat (F := P.G₁.toFamily) d (dualMat B) _⟩

/-- **Exact `GT` decryption correctness**: decrypting any key for `x` and ciphertext for `y`
generated under the same `msk ← fhIPFESetupGivenDesc P κ ℓ d` always recovers
`some (P.GT.encode d (⟨x, y⟩ • gT))`. -/
theorem fhIPFEDecGT_correct (P : BiDecodablePairingGroupFamily) {κ ℓ : ℕ} {d : P.G₀.Desc}
    {msk : FHIPFEMsk P} {x y : List ℕ} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc P κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc P κ msk y)).support) :
    fhIPFEDecGT P d ℓ sk ct =
      some (P.GT.encode d
        (dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y) •
          P.GT.generator d)) := by
  obtain ⟨B, rfl⟩ := mem_support_fhIPFESetupGivenDesc P hmsk
  obtain ⟨r, -, rfl⟩ := mem_support_fhIPFEKeyGen_eq P hsk
  obtain ⟨s, -, rfl⟩ := mem_support_fhIPFEEnc_eq P hct
  rw [fhIPFEDecGT, dpvsPairWord_dualBasis, dotProduct_fhIPFEKeyVec_fhIPFEEncVec]

/-- **Exact bounded integer decryption correctness**: whenever `2 * outBound < P.G₀.order d` and
`⟨x, y⟩ = (z : ZMod (P.G₀.order d))` with `|z| ≤ outBound`, `fhIPFEDec` recovers `some z`. -/
theorem fhIPFEDec_correct (P : BiDecodablePairingGroupFamily) {κ ℓ outBound : ℕ} {d : P.G₀.Desc}
    {msk : FHIPFEMsk P} {x y : List ℕ} {sk ct : List (List Bool)} {z : ℤ}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc P κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc P κ msk y)).support)
    (hBq : 2 * outBound < P.G₀.order d) (hz : |z| ≤ (outBound : ℤ))
    (hdot : dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y) = z) :
    fhIPFEDec P d ℓ outBound sk ct = some z := by
  rw [fhIPFEDec, fhIPFEDecGT_correct P hmsk hsk hct, Option.bind_some, hdot]
  exact P.boundedDLogGT_encode_smul hBq hz

/-- Centered-representative (`ZMod.valMinAbs`) specialization of `fhIPFEDec_correct`, aligning
with bounded signed integer inner-product decoding contracts. -/
theorem fhIPFEDec_correct_valMinAbs (P : BiDecodablePairingGroupFamily) {κ ℓ outBound : ℕ}
    {d : P.G₀.Desc} {msk : FHIPFEMsk P} {x y : List ℕ} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc P κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc P κ msk y)).support)
    (hBq : 2 * outBound < P.G₀.order d)
    (hz : |ZMod.valMinAbs (dotProduct (toZModVec (P.G₀.order d) ℓ x)
        (toZModVec (P.G₀.order d) ℓ y))| ≤ (outBound : ℤ)) :
    fhIPFEDec P d ℓ outBound sk ct =
      some (ZMod.valMinAbs (dotProduct (toZModVec (P.G₀.order d) ℓ x)
        (toZModVec (P.G₀.order d) ℓ y))) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  exact fhIPFEDec_correct P hmsk hsk hct hBq hz (ZMod.coe_valMinAbs _).symm

/-- **Soundness of `fhIPFEDec`**: whenever `fhIPFEDec P d ℓ outBound sk ct = some z`,
`|z| ≤ outBound` and `sk, ct` are canonical encodings of `(2 * ℓ + 2)`-dimensional `G₀, G₁`
vectors whose componentwise pairing equals `z • gT`. -/
theorem fhIPFEDec_sound (P : BiDecodablePairingGroupFamily) {d : P.G₀.Desc} {ℓ outBound : ℕ}
    {sk ct : List (List Bool)} {z : ℤ} (h : fhIPFEDec P d ℓ outBound sk ct = some z) :
    |z| ≤ (outBound : ℤ) ∧
      ∃ (u : Fin (2 * ℓ + 2) → P.G₀.Carrier d) (v : Fin (2 * ℓ + 2) → P.G₁.Carrier d),
        sk = List.ofFn (fun i => P.G₀.encode d (u i)) ∧
        ct = List.ofFn (fun i => P.G₁.encode d (v i)) ∧
        dpvsPair P.toPairingGroupFamily d u v = (z : ZMod (P.G₀.order d)) • P.GT.generator d := by
  obtain ⟨gtWord, hgt, hdl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, v, hsk, hct, hgtEq⟩ := (dpvsPairWord_eq_some_iff P d (2 * ℓ + 2) sk ct gtWord).mp hgt
  obtain ⟨hz, hgtEq'⟩ := P.boundedDLogGT_sound hdl
  exact ⟨hz, u, v, hsk, hct, P.GT.encode_injective d (hgtEq.symm.trans hgtEq')⟩

/-- Wrong-length key or ciphertext vectors are rejected with `none` by `fhIPFEDec`. -/
theorem fhIPFEDec_eq_none_of_length_ne (P : BiDecodablePairingGroupFamily) {d : P.G₀.Desc}
    {ℓ outBound : ℕ} {sk ct : List (List Bool)}
    (hlen : sk.length ≠ 2 * ℓ + 2 ∨ ct.length ≠ 2 * ℓ + 2) :
    fhIPFEDec P d ℓ outBound sk ct = none := by
  have hgt : fhIPFEDecGT P d ℓ sk ct = none := by
    cases h : fhIPFEDecGT P d ℓ sk ct with
    | none => rfl
    | some out =>
      obtain ⟨_, _, hsk, hct, _⟩ := (dpvsPairWord_eq_some_iff P d (2 * ℓ + 2) sk ct out).mp h
      rcases hlen with hne | hne <;> simp [hsk, hct] at hne
  simp [fhIPFEDec, hgt]

/-- Out-of-range inner products (not wrapping modulo `P.G₀.order d` into `[-outBound, outBound]`)
return `none` from `fhIPFEDec`. -/
theorem fhIPFEDec_eq_none_of_gt (P : BiDecodablePairingGroupFamily) {κ ℓ outBound : ℕ}
    {d : P.G₀.Desc} {msk : FHIPFEMsk P} {x y : List ℕ} {sk ct : List (List Bool)} {z : ℤ}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc P κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc P κ msk y)).support)
    (hdot : dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y) = z)
    (hgt : outBound < z.natAbs) (hnowrap : z.natAbs + outBound < P.G₀.order d) :
    fhIPFEDec P d ℓ outBound sk ct = none := by
  rw [fhIPFEDec, fhIPFEDecGT_correct P hmsk hsk hct, Option.bind_some, hdot]
  exact P.boundedDLogGT_eq_none_of_gt hgt hnowrap

/-! ### Multi-key, multi-ciphertext IND and SIM function-hiding security from `SubExpSXDH` -/

private theorem fhIPFEViewComp_support_le (S : PrimePairingSetup) {ℓ qK qC : ℕ → ℕ} {κ : ℕ}
    {X Y : List (List ℕ)} (hX : X.length = qK κ) (hY : Y.length = qC κ) :
    ∀ bs ∈ ((ProbComp.eval (fhIPFEViewComp S κ (ℓ κ) X Y)).map (encDPVSView S.P.G₀)).support,
      bs.length ≤ dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC κ := by
  intro bs hbs
  supp_cases hbs with ⟨v, hv, rfl⟩
  supp_cases hv [fhIPFEViewComp] with ⟨msk, hmsk, rVals, hr, sVals, hs, rfl⟩
  supp_cases hmsk [fhIPFESetup] with ⟨d, hd, hmsk'⟩
  obtain ⟨B, rfl⟩ := mem_support_fhIPFESetupGivenDesc S.P hmsk'
  have hrLen : rVals.length = X.length := ((ProbComp.mem_support_replicate_iff _ _ _).mp hr).1
  have hsLen : sVals.length = Y.length := ((ProbComp.mem_support_replicate_iff _ _ _).mp hs).1
  refine length_encDPVSView_le S.P.G₀ S.P.G₁ _ (S.length_encDesc_le_descLenBound hd)
    (by simp [hrLen, hX]) (by simp [hsLen, hY]) ?_ ?_
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨p, _, rfl⟩
    rw [encode_matVecMulMod_ofZModMat (F := S.P.G₀) d B.val _]
    refine ⟨by simp, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨_, rfl⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨p, _, rfl⟩
    rw [encode_matVecMulMod_ofZModMat (F := S.P.G₁.toFamily) d (dualMat B) _]
    refine ⟨by simp, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨_, rfl⟩

private theorem dpvsIdealEnsemble_support_le (S : PrimePairingSetup) {ℓ qK qC : ℕ → ℕ} {κ : ℕ}
    {U V : List (List ℕ)} (hU : U.length ≤ qK κ) (hV : V.length ≤ qC κ) :
    ∀ bs ∈ (dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
      (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ U V).support,
      bs.length ≤ dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC κ :=
  dpvsIdealEnsemble_length_le S.P.G₀ S.P.G₁ S.setupLaw (N := fun κ => 2 * ℓ κ + 2)
    (fun _ hd => S.length_encDesc_le_descLenBound hd) hU hV

private theorem fhIPFEView_ideal_eq_given_desc (S : PrimePairingSetup) {κ ℓ : ℕ}
    {d : S.P.G₀.Desc} (hqEq : S.P.G₀.order d = S.primeOrder κ) (X Y : List (List ℕ)) :
    ((PMF.uniformOfFintype (GL (Fin (2 * ℓ + 2)) (ZMod (S.P.G₀.order d)))).bind fun B =>
      (PMF.uniformOfFintype (Fin X.length → ZMod (S.P.G₀.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin Y.length → ZMod (S.P.G₀.order d))).map fun s =>
          encDPVSView S.P.G₀ ⟨d,
            (X.zip (List.ofFn fun i => (r i).val)).map fun p =>
              (matVecMulMod (S.P.G₀.order d) (ofZModMat B.val)
                (fhIPFEKeyVec ℓ p.1 p.2)).map fun c =>
                  S.P.G₀.smul (d, c, S.P.G₀.encode d (S.P.G₀.generator d)),
            (Y.zip (List.ofFn fun j => (s j).val)).map fun p =>
              (matVecMulMod (S.P.G₀.order d) (ofZModMat (dualMat B))
                (fhIPFEEncVec ℓ p.1 p.2)).map fun c =>
                  S.P.G₁.smul (d, c, S.P.G₁.encode d (S.P.G₁.generator d))⟩) =
      dpvsIdealView S.P.G₀ S.P.G₁ d ⟨2 * ℓ, by omega⟩ ⟨2 * ℓ + 1, by omega⟩
        ((X.map fun x => slotVec (S.primeOrder κ) ℓ x []).map
          (toZModVec (S.P.G₀.order d) (2 * ℓ + 2)))
        ((Y.map fun y => slotVec (S.primeOrder κ) ℓ y []).map
          (toZModVec (S.P.G₀.order d) (2 * ℓ + 2))) := by
  have : NeZero (S.P.G₀.order d) := ⟨(S.P.G₀.prime_order d).ne_zero⟩
  unfold dpvsIdealView
  congr 1
  funext B
  relabel_uniform ← (Equiv.arrowCongr (finCongr (by simp : ((X.map fun x =>
    slotVec (S.primeOrder κ) ℓ x []).map (toZModVec (S.P.G₀.order d) (2 * ℓ + 2))).length =
    X.length)) (Equiv.refl _))
  relabel_uniform ← (Equiv.arrowCongr (finCongr (by simp : ((Y.map fun y =>
    slotVec (S.primeOrder κ) ℓ y []).map (toZModVec (S.P.G₀.order d) (2 * ℓ + 2))).length =
    Y.length)) (Equiv.refl _))
  congr 1
  congr 1
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
    rw [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      encode_matVecMulMod_ofZModMat (F := S.P.G₀) d B.val _,
      toZModVec_fhIPFEKeyVec_eq_update]
    simp [hqEq]
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hj
    rw [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      encode_matVecMulMod_ofZModMat (F := S.P.G₁.toFamily) d (dualMat B) _,
      toZModVec_fhIPFEEncVec_eq_update]
    simp [hqEq]

private theorem closeTo_fhIPFEView_ideal (S : PrimePairingSetup) (κ ℓ : ℕ) (X Y : List (List ℕ)) :
    CloseTo ((ProbComp.eval (fhIPFEViewComp S κ ℓ X Y)).map (encDPVSView S.P.G₀))
      (dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
        (⟨2 * ℓ, by omega⟩ : Fin (2 * ℓ + 2)) ⟨2 * ℓ + 1, by omega⟩
        (X.map fun x => slotVec (S.primeOrder κ) ℓ x [])
        (Y.map fun y => slotVec (S.primeOrder κ) ℓ y []))
      (((((2 * ℓ + 2) * (2 * ℓ + 2) + X.length + Y.length : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
        ((2 * ℓ + 2 : ℕ) : ℝ≥0) * (S.primeOrder κ : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let encBody (d : S.P.G₀.Desc) (Bp : List (List ℕ) × List (List ℕ)) (rVals sVals : List ℕ) :=
    encDPVSView S.P.G₀ ⟨d,
      (X.zip rVals).map fun p => (matVecMulMod (S.P.G₀.order d) Bp.1 (fhIPFEKeyVec ℓ p.1 p.2)).map
        fun c => S.P.G₀.smul (d, c, S.P.G₀.encode d (S.P.G₀.generator d)),
      (Y.zip sVals).map fun p => (matVecMulMod (S.P.G₀.order d) Bp.2 (fhIPFEEncVec ℓ p.1 p.2)).map
        fun c => S.P.G₁.smul (d, c, S.P.G₁.encode d (S.P.G₁.generator d))⟩
  have hreal : (ProbComp.eval (fhIPFEViewComp S κ ℓ X Y)).map (encDPVSView S.P.G₀) =
      (S.setupLaw κ).bind fun d =>
        (ProbComp.eval (sampleDualBasis S.P.G₀ κ (2 * ℓ + 2) d)).bind fun Bp =>
          (ProbComp.eval (OracleComp.replicate X.length (S.P.G₀.sampleExp κ d))).bind fun rVals =>
            (ProbComp.eval (OracleComp.replicate Y.length (S.P.G₀.sampleExp κ d))).map
              fun sVals => encBody d Bp rVals sVals := by
    simp [fhIPFEViewComp, fhIPFESetup, fhIPFESetupGivenDesc, PrimePairingSetup.setupLaw, encBody,
      pmf_norm]
  rw [hreal, dpvsIdealEnsemble]
  peel_binds d
  have hqEq : S.P.G₀.order d = S.primeOrder κ := S.order_eq_primeOrder d_mem
  have hB := (closeTo_sampleDualBasis_uniformGL S.P.G₀ κ (2 * ℓ + 2) d).bind_left (fun Bp =>
    (ProbComp.eval (OracleComp.replicate X.length (S.P.G₀.sampleExp κ d))).bind fun rVals =>
      (ProbComp.eval (OracleComp.replicate Y.length (S.P.G₀.sampleExp κ d))).map fun sVals =>
        encBody d Bp rVals sVals)
  simp only [PMF.bind_map, Function.comp_def] at hB
  have hRY : CloseTo
      ((PMF.uniformOfFintype (GL (Fin (2 * ℓ + 2)) (ZMod (S.P.G₀.order d)))).bind fun B =>
        (ProbComp.eval (OracleComp.replicate X.length (S.P.G₀.sampleExp κ d))).bind fun rVals =>
          (ProbComp.eval (OracleComp.replicate Y.length (S.P.G₀.sampleExp κ d))).map fun sVals =>
            encBody d (ofZModMat B.val, ofZModMat (dualMat B)) rVals sVals)
      ((PMF.uniformOfFintype (GL (Fin (2 * ℓ + 2)) (ZMod (S.P.G₀.order d)))).bind fun B =>
        (PMF.uniformOfFintype (Fin X.length → ZMod (S.P.G₀.order d))).bind fun r =>
          (PMF.uniformOfFintype (Fin Y.length → ZMod (S.P.G₀.order d))).map fun s =>
            encBody d (ofZModMat B.val, ofZModMat (dualMat B))
              (List.ofFn fun i => (r i).val) (List.ofFn fun j => (s j).val))
      ((((X.length : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) +
        (((Y.length : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞)) := by
    peel_binds B
    simpa only [pmf_norm, PMF.map, Function.comp_def] using
      (closeTo_replicate_sampleExp_ofFn S.P.G₀ κ X.length d).bind fun rVals _ =>
        (closeTo_replicate_sampleExp_ofFn S.P.G₀ κ Y.length d).map
          (encBody d (ofZModMat B.val, ofZModMat (dualMat B)) rVals)
  rw [← fhIPFEView_ideal_eq_given_desc S hqEq X Y]
  game_trans _ using [hB, hRY]
  refine le_of_eq ?_
  simp only [← ENNReal.coe_add, hqEq]
  congr 1
  rw [div_eq_mul_inv]
  push_cast
  ring

private theorem polynomiallyBounded_encNat_primeOrder (S : PrimePairingSetup) :
    PolynomiallyBounded (fun κ => (encNat (S.primeOrder κ)).length) := by
  obtain ⟨b, hb, hle⟩ := S.primeOrder_poly.polyBounded_length
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hb
  exact polynomiallyBounded_iff_le.mpr ⟨c, d, fun κ =>
    (hle κ).trans (by simpa [encUnary_apply] using hcd κ)⟩

private theorem fhIPFE_subExp_real_ideal {S : PrimePairingSetup} {w₀ : ℕ → ℕ} {d₀ : ℕ}
    (hsub₀ : SubExpCircuitIndistinguishableWithExp d₀ w₀
      (S.P.G₀.ddhRealWordEnsemble S.setupLaw) (S.P.G₀.ddhRandomWordEnsemble S.setupLaw))
    (hinv₀ : ∀ᶠ κ in atTop,
      S.P.G₀.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹)
    {ℓ qK qC : ℕ → ℕ} (X Y : ℕ → List (List ℕ))
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hX : ∀ κ, (X κ).length = qK κ) (hY : ∀ κ, (Y κ).length = qC κ) :
    SubExpCircuitIndistinguishableWithExp (d₀ + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
      (fhIPFEViewEnsemble S ℓ X Y)
      (fun κ => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
        (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩
        ((X κ).map fun x => slotVec (S.primeOrder κ) (ℓ κ) x [])
        ((Y κ).map fun y => slotVec (S.primeOrder κ) (ℓ κ) y [])) := by
  refine subExp_of_concrete_poly_reduction (overhead := fun _ => 0) (loss := fun _ => 0)
    (invScale := fun κ => 2 * (2 * ℓ κ + 2))
    (sampPoly := fun κ => (2 * ℓ κ + 2) * (2 * ℓ κ + 2) + qK κ + qC κ)
    hsub₀ (fun κ => fhIPFEViewComp_support_le S (hX κ) (hY κ))
    (fun κ => dpvsIdealEnsemble_support_le S (by simp [hX κ]) (by simp [hY κ]))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  filter_upwards [hinv₀] with κ hκInv sizeBound _ _
  have hstat := circuitIndistinguishableAt_of_forall_advantage_le (sizeBound := sizeBound)
    (fhIPFEViewComp_support_le S (hX κ) (hY κ))
    (dpvsIdealEnsemble_support_le S (by simp [hX κ]) (by simp [hY κ])) fun test =>
    Game.advantage_map_le_of_closeTo (closeTo_fhIPFEView_ideal S κ (ℓ κ) (X κ) (Y κ)) test
  refine hstat.mono le_rfl ?_
  rw [S.expected_inv_order_eq κ] at hκInv
  rw [hX κ, hY κ]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have h1 : ((2 * ℓ κ + 2 : ℕ) : ℝ≥0) * (S.primeOrder κ : ℝ≥0)⁻¹ ≤
      ((2 * (2 * ℓ κ + 2) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0), mul_assoc]
    exact mul_le_mul_of_nonneg_left hκInv zero_le
  rw [add_comm]
  exact add_le_add h1 le_rfl

private theorem dpvsShiftPrefix_bound_of_lt {q N rIdx sIdx qU qV : ℕ} {δ : List ℕ}
    {U V : List (List ℕ)} (hr : rIdx ≤ N) (hs : sIdx ≤ N)
    (hδlen : δ.length = N) (hUlen : U.length = qU) (hVlen : V.length = qV)
    (hUrow : ∀ u ∈ U, u.length = N ∧ ∀ x ∈ u, x < q)
    (hVrow : ∀ v ∈ V, v.length = N ∧ ∀ x ∈ v, x < q) (hδlt : ∀ x ∈ δ, x < q) :
    (dpvsShiftPrefix N rIdx sIdx δ U V).length ≤
      6 * N + 2 * (N * (2 * (encNat q).length + 1)) +
        2 * ((qU + qV) * (2 * (N * (2 * (encNat q).length + 1)) + 1)) + 6 :=
  have hbit (x : ℕ) (hx : x < q) : (encNat x).length ≤ (encNat q).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hx.le
  length_dpvsShiftPrefix_le hr hs hδlen.le hUlen.le hVlen.le (fun u hu => (hUrow u hu).1.le)
    (fun v hv => (hVrow v hv).1.le) (fun x hx => hbit x (hδlt x hx))
    (fun u hu x hx => hbit x ((hUrow u hu).2 x hx))
    (fun v hv x hx => hbit x ((hVrow v hv).2 x hx))

private theorem hybrid_mixList {w s m : ℕ} {err : ℝ≥0} {A B : List (List ℕ)}
    (F : List (List ℕ) → PMF (List Bool)) (hA : A.length = m) (hB : B.length = m)
    (hsupp : ∀ bs ∈ (F A).support, bs.length ≤ w)
    (hstep : ∀ k < m, CircuitIndistinguishableAt w s err
      (F (dpvsMixRows A B k)) (F (dpvsMixRows A B (k + 1)))) :
    CircuitIndistinguishableAt w s ((m : ℝ≥0) * err) (F A) (F B) := by
  have h0 : F (dpvsMixRows A B 0) = F A := by simp [dpvsMixRows]
  have h1 : F (dpvsMixRows A B m) = F B := by
    simp [dpvsMixRows, List.take_of_length_le hB.le, List.drop_of_length_le hA.le]
  rw [← h0, ← h1]
  exact CircuitIndistinguishableAt.hybrid (fun k => F (dpvsMixRows A B k)) m err
    (by rwa [h0]) hstep

private theorem zmod_shift_transport {q₁ q₂ N m k : ℕ} (hq : q₁ = q₂) {rIdx sIdx : Fin N}
    {δ : List ℕ} {A B C : List (List ℕ)} (hB : B.length = m) (hk : k < m)
    (h1 : toZModVec q₂ N δ rIdx = 0) (h2 : toZModVec q₂ N δ sIdx = 0)
    (h3 : ∀ c ∈ C, dotProduct (toZModVec q₂ N c) (toZModVec q₂ N δ) = 0)
    (h4 : toZModVec q₂ N (B.getD k []) = toZModVec q₂ N (A.getD k []) + toZModVec q₂ N δ) :
    toZModVec q₁ N δ rIdx = 0 ∧ toZModVec q₁ N δ sIdx = 0 ∧
      (∀ c ∈ C, dotProduct (toZModVec q₁ N c) (toZModVec q₁ N δ) = 0) ∧
      (∀ i : Fin m, toZModVec q₁ N ((dpvsMixRows A B (k + 1)).getD i.val []) =
        toZModVec q₁ N ((dpvsMixRows A B k).getD i.val []) +
          if i = ⟨k, hk⟩ then toZModVec q₁ N δ else 0) := by
  subst hq
  exact ⟨h1, h2, h3, toZModVec_dpvsMixRows_step (hB.symm ▸ hk) hk h4⟩

private theorem fhIPFE_stage_err_le {q N qOther κ d : ℕ} {err invOrd : ℝ≥0}
    (hinv : invOrd ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹) :
    (q : ℝ≥0) * (2 * (err + invOrd + (4 * (q : ℝ≥0)) / (2 : ℝ≥0) ^ κ) +
      2 * ((((N * N + qOther : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) + (N : ℝ≥0) * invOrd)) ≤
    ((2 * q : ℕ) : ℝ≥0) * err + ((4 * q * (N + 1) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ +
      ((2 * q * (4 * q + N * N + qOther) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have halg : (q : ℝ≥0) * (2 * (err + invOrd + (4 * (q : ℝ≥0)) / (2 : ℝ≥0) ^ κ) +
      2 * ((((N * N + qOther : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) + (N : ℝ≥0) * invOrd)) =
    ((2 * q : ℕ) : ℝ≥0) * err + ((2 * q * (N + 1) : ℕ) : ℝ≥0) * invOrd +
      ((2 * q * (4 * q + N * N + qOther) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
    push_cast
    ring
  rw [halg]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  calc ((2 * q * (N + 1) : ℕ) : ℝ≥0) * invOrd
      ≤ ((2 * q * (N + 1) : ℕ) : ℝ≥0) * (2 * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv zero_le
    _ = ((4 * q * (N + 1) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ := by
      push_cast
      ring

private def fhIPFEPrefB (S : PrimePairingSetup) (ℓ qA qB : ℕ → ℕ) (κ : ℕ) : ℕ :=
  6 * (2 * ℓ κ + 2) + 2 * ((2 * ℓ κ + 2) * (2 * (encNat (S.primeOrder κ)).length + 1)) +
    2 * ((qA κ + qB κ) * (2 * ((2 * ℓ κ + 2) * (2 * (encNat (S.primeOrder κ)).length + 1)) + 1)) +
    6

private theorem polynomiallyBounded_fhIPFEPrefB (S : PrimePairingSetup) {ℓ qA qB : ℕ → ℕ}
    (hℓ : PolynomiallyBounded ℓ) (hqA : PolynomiallyBounded qA) (hqB : PolynomiallyBounded qB) :
    PolynomiallyBounded (fhIPFEPrefB S ℓ qA qB) := by
  have _ := polynomiallyBounded_encNat_primeOrder S
  unfold fhIPFEPrefB
  fun_prop

private def ValidRowBound (q N : ℕ) (Z : List (List ℕ)) : Prop :=
  ∀ z ∈ Z, z.length = N ∧ ∀ x ∈ z, x < q

private def ValidShiftStep (q ℓ m : ℕ) (A₀ A₁ B : List (List ℕ)) (δ : ℕ → List ℕ) : Prop :=
  ∀ k < m, (δ k).length = 2 * ℓ + 2 ∧ (∀ x ∈ δ k, x < q) ∧
    toZModVec q (2 * ℓ + 2) (δ k) ⟨2 * ℓ, by omega⟩ = 0 ∧
    toZModVec q (2 * ℓ + 2) (δ k) ⟨2 * ℓ + 1, by omega⟩ = 0 ∧
    (∀ b ∈ B, dotProduct (toZModVec q (2 * ℓ + 2) b) (toZModVec q (2 * ℓ + 2) (δ k)) = 0) ∧
    toZModVec q (2 * ℓ + 2) (A₁.getD k []) =
      toZModVec q (2 * ℓ + 2) (A₀.getD k []) + toZModVec q (2 * ℓ + 2) (δ k)

private theorem fhIPFE_mixList_row_pref {S : PrimePairingSetup} {ℓ qA qB : ℕ → ℕ} {κ : ℕ}
    {A₀ A₁ B : List (List ℕ)} {δ : List ℕ} {rIdx sIdx : ℕ}
    (hA₀ : A₀.length = qA κ) (hA₁ : A₁.length = qA κ) (hB : B.length = qB κ)
    (hA₀r : ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) A₀)
    (hA₁r : ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) A₁)
    (hBr : ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) B)
    (hδlen : δ.length = 2 * ℓ κ + 2) (hδlt : ∀ x ∈ δ, x < S.primeOrder κ)
    (hr : rIdx ≤ 2 * ℓ κ + 2) (hs : sIdx ≤ 2 * ℓ κ + 2) :
    ∀ t, (dpvsShiftPrefix (2 * ℓ κ + 2) rIdx sIdx δ (dpvsMixRows A₀ A₁ t) B).length ≤
      fhIPFEPrefB S ℓ qA qB κ :=
  let hM : ∀ t, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (dpvsMixRows A₀ A₁ t) :=
    fun _ a ha => (mem_dpvsMixRows ha).elim (hA₀r a) (hA₁r a)
  fun t => dpvsShiftPrefix_bound_of_lt hr hs hδlen
    (length_dpvsMixRows hA₀ hA₁) hB (hM t) hBr hδlt

private theorem fhIPFE_subExp_stage {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {descLen wIn wOut wPref wExtra pStep ℓ qA qB : ℕ → ℕ} {d₀ : ℕ}
    {A₀ A₁ : ℕ → List (List ℕ)} (H : ℕ → List (List ℕ) → PMF (List Bool))
    (hdesc : ∀ κ, ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (hdescPoly : PolynomiallyBounded descLen) (hwInPoly : PolynomiallyBounded wIn)
    (hwOutPoly : PolynomiallyBounded wOut) (hwPrefPoly : PolynomiallyBounded wPref)
    (hwExtraPoly : PolynomiallyBounded wExtra) (hpStepPoly : PolynomiallyBounded pStep)
    (hℓ : PolynomiallyBounded ℓ) (hqA : PolynomiallyBounded qA) (hqB : PolynomiallyBounded qB)
    (hsub : SubExpCircuitIndistinguishableWithExp d₀ wIn
      (F.ddhRealWordEnsemble setup) (F.ddhRandomWordEnsemble setup))
    (hinv : ∀ᶠ κ in atTop, F.expectedInvOrder setup κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹)
    (hA₀ : ∀ κ, (A₀ κ).length = qA κ) (hA₁ : ∀ κ, (A₁ κ).length = qA κ)
    (hS₀ : ∀ κ, ∀ bs ∈ (H κ (A₀ κ)).support, bs.length ≤ wOut κ)
    (hS₁ : ∀ κ, ∀ bs ∈ (H κ (A₁ κ)).support, bs.length ≤ wOut κ)
    (hstep : ∀ κ (k : ℕ) (_ : k < qA κ) sizeBound err,
      CircuitIndistinguishableAt (F.singleSecretMultiDDHWordWidth descLen qA κ)
        (sizeBound + pStep
          (wPref κ + F.singleSecretMultiDDHWordWidth descLen qA κ + wExtra κ + wOut κ)) err
        (F.singleSecretMultiDDHRealWordEnsemble setup qA κ)
        (F.singleSecretMultiDDHRandomWordEnsemble setup qA κ) →
      CircuitIndistinguishableAt (wOut κ) sizeBound
        (2 * err + 2 * ((((2 * ℓ κ + 2) * (2 * ℓ κ + 2) + qB κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
          ((2 * ℓ κ + 2 : ℕ) : ℝ≥0) * F.expectedInvOrder setup κ))
        (H κ (dpvsMixRows (A₀ κ) (A₁ κ) k)) (H κ (dpvsMixRows (A₀ κ) (A₁ κ) (k + 1)))) :
    SubExpCircuitIndistinguishableWithExp (d₀ + 1) wOut
      (fun κ => H κ (A₀ κ)) (fun κ => H κ (A₁ κ)) := by
  obtain ⟨pM, hpMPoly, -, hpM⟩ := F.circuitIndistinguishableAt_singleSecretMultiDDH_of_ddh
  let wM := F.singleSecretMultiDDHWordWidth descLen qA
  let ov (κ : ℕ) := pStep (wPref κ + wM κ + wExtra κ + wOut κ) + pM (2 * qA κ + 1 + wIn κ + wM κ)
  have _ := F.polynomiallyBounded_singleSecretMultiDDHWordWidth hdescPoly hqA
  refine subExp_of_concrete_poly_reduction (overhead := ov) (loss := fun κ => 2 * qA κ)
    (invScale := fun κ => 4 * qA κ * (2 * ℓ κ + 2 + 1))
    (sampPoly := fun κ => 2 * qA κ * (4 * qA κ + (2 * ℓ κ + 2) * (2 * ℓ κ + 2) + qB κ))
    hsub hS₀ hS₁ ((hpStepPoly.comp (by fun_prop)).add (hpMPoly.comp (by fun_prop)))
    (by fun_prop) (by fun_prop) (by fun_prop) ?_
  filter_upwards [hinv] with κ hκInv sizeBound err hddh
  have hm := hpM (descLen := descLen) (count := qA)
    (sizeBound := sizeBound + pStep (wPref κ + wM κ + wExtra κ + wOut κ)) (fun d hd => hdesc κ d hd)
    (hddh.mono (by
      dsimp only [ov, wM]
      omega) le_rfl)
  exact (hybrid_mixList (H κ) (hA₀ κ) (hA₁ κ) (hS₀ κ) fun k hk => hstep κ k hk sizeBound _ hm).mono
    le_rfl (fhIPFE_stage_err_le hκInv)

private theorem fhIPFE_subExp_left_stage {S : PrimePairingSetup} {w₀ : ℕ → ℕ} {d₀ : ℕ}
    (hw₀Poly : PolynomiallyBounded w₀)
    (hsub₀ : SubExpCircuitIndistinguishableWithExp d₀ w₀
      (S.P.G₀.ddhRealWordEnsemble S.setupLaw) (S.P.G₀.ddhRandomWordEnsemble S.setupLaw))
    (hinv₀ : ∀ᶠ κ in atTop,
      S.P.G₀.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹)
    {ℓ qK qC : ℕ → ℕ} (U₀ U₁ V : ℕ → List (List ℕ)) (Δ : ℕ → ℕ → List ℕ)
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hU₀ : ∀ κ, (U₀ κ).length = qK κ) (hU₁ : ∀ κ, (U₁ κ).length = qK κ)
    (hV : ∀ κ, (V κ).length = qC κ)
    (hU₀row : ∀ κ, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (U₀ κ))
    (hU₁row : ∀ κ, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (U₁ κ))
    (hVrow : ∀ κ, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (V κ))
    (hΔ : ∀ κ, ValidShiftStep (S.primeOrder κ) (ℓ κ) (qK κ) (U₀ κ) (U₁ κ) (V κ) (Δ κ)) :
    SubExpCircuitIndistinguishableWithExp (d₀ + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
      (fun κ => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
        (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ (U₀ κ) (V κ))
      (fun κ => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
        (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ (U₁ κ) (V κ)) := by
  obtain ⟨pL, hpLPoly, hpLMono, hpL⟩ :=
    circuitIndistinguishableAt_dpvsIdealView_shift_left S.P.G₀ S.P.G₁
  refine fhIPFE_subExp_stage (F := S.P.G₀) (setup := S.setupLaw) (descLen := S.descLenBound)
    (wPref := fhIPFEPrefB S ℓ qK qC) (wExtra := fun _ => 0) (pStep := pL) (qA := qK) (qB := qC)
    (fun κ U' => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
      (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ U' (V κ))
    (fun _ _ hd => S.length_encDesc_le_descLenBound hd) S.polynomiallyBounded_descLenBound hw₀Poly
    (polynomiallyBounded_dpvsWordWidth S.P.G₀ S.P.G₁ S.polynomiallyBounded_descLenBound
      (by fun_prop) hqK hqC)
    (polynomiallyBounded_fhIPFEPrefB S hℓ hqK hqC) (by fun_prop) hpLPoly hℓ hqK hqC hsub₀ hinv₀
    hU₀ hU₁ (fun κ => dpvsIdealEnsemble_support_le S (hU₀ κ).le (hV κ).le)
    (fun κ => dpvsIdealEnsemble_support_le S (hU₁ κ).le (hV κ).le) fun κ k hk _ _ hm => ?_
  obtain ⟨hΔlen, hΔlt, hΔr, hΔs, hΔorth, hΔsh⟩ := hΔ κ k hk
  have hP := fhIPFE_mixList_row_pref (hU₀ κ) (hU₁ κ) (hV κ) (hU₀row κ) (hU₁row κ)
    (hVrow κ) hΔlen hΔlt (rIdx := 2 * ℓ κ) (sIdx := 2 * ℓ κ + 1) (by omega) (by omega)
  have hT (d : S.P.G₀.Desc) (hd : d ∈ (S.setupLaw κ).support) :=
    zmod_shift_transport (S.order_eq_primeOrder hd) (hU₁ κ) hk hΔr hΔs hΔorth hΔsh
  exact hpL (setup := S.setupLaw) (descLen := S.descLenBound) (N := fun κ => 2 * ℓ κ + 2)
    (qU := qK) (qV := qC) ⟨2 * ℓ κ, by omega⟩ ⟨2 * ℓ κ + 1, by omega⟩ (Δ κ k)
    (dpvsMixRows (U₀ κ) (U₁ κ) k) (dpvsMixRows (U₀ κ) (U₁ κ) (k + 1)) (V κ) ⟨k, hk⟩
    (fun _ hd => S.length_encDesc_le_descLenBound hd) (length_dpvsMixRows (hU₀ κ) (hU₁ κ))
    (length_dpvsMixRows (hU₀ κ) (hU₁ κ)) (hV κ).le
    (fun d hd => (hT d hd).1) (fun d hd => (hT d hd).2.1) (fun d hd => (hT d hd).2.2.1)
    (fun d hd => (hT d hd).2.2.2)
    (hm.mono (Nat.add_le_add_left (hpLMono (Nat.add_le_add_right
      (Nat.le_trans (Nat.add_le_add_right (max_le (hP k) (hP (k + 1))) _)
        (Nat.le_add_right _ 0)) _)) _) le_rfl)

private theorem fhIPFE_subExp_right_stage {S : PrimePairingSetup} {w₁ : ℕ → ℕ} {d₁ : ℕ}
    (hw₁Poly : PolynomiallyBounded w₁)
    (hsub₁ : SubExpCircuitIndistinguishableWithExp d₁ w₁
      (S.P.G₁.toFamily.ddhRealWordEnsemble S.setupLaw)
      (S.P.G₁.toFamily.ddhRandomWordEnsemble S.setupLaw))
    (hinv₁ : ∀ᶠ κ in atTop,
      S.P.G₁.toFamily.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₁ κ)⁻¹)
    {ℓ qK qC : ℕ → ℕ} (U V₀ V₁ : ℕ → List (List ℕ)) (Δ : ℕ → ℕ → List ℕ)
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hU : ∀ κ, (U κ).length = qK κ) (hV₀ : ∀ κ, (V₀ κ).length = qC κ)
    (hV₁ : ∀ κ, (V₁ κ).length = qC κ)
    (hUrow : ∀ κ, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (U κ))
    (hV₀row : ∀ κ, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (V₀ κ))
    (hV₁row : ∀ κ, ValidRowBound (S.primeOrder κ) (2 * ℓ κ + 2) (V₁ κ))
    (hΔ : ∀ κ, ValidShiftStep (S.primeOrder κ) (ℓ κ) (qC κ) (V₀ κ) (V₁ κ) (U κ) (Δ κ)) :
    SubExpCircuitIndistinguishableWithExp (d₁ + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
      (fun κ => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
        (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ (U κ) (V₀ κ))
      (fun κ => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
        (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ (U κ) (V₁ κ)) := by
  obtain ⟨pR, hpRPoly, hpRMono, hpR⟩ :=
    circuitIndistinguishableAt_dpvsIdealView_shift_right S.P.G₀ S.P.G₁
  refine fhIPFE_subExp_stage (F := S.P.G₁.toFamily) (setup := S.setupLaw)
    (descLen := S.descLenBound) (wPref := fhIPFEPrefB S ℓ qC qK)
    (wExtra := dpvsWordWidth S.P.G₁.toFamily (asCompanionOf S.P.G₀ S.P.G₁) S.descLenBound
      (fun κ => 2 * ℓ κ + 2) qC qK) (pStep := pR) (qA := qC) (qB := qK)
    (fun κ V' => dpvsIdealEnsemble S.P.G₀ S.P.G₁ S.setupLaw κ
      (⟨2 * ℓ κ, by omega⟩ : Fin (2 * ℓ κ + 2)) ⟨2 * ℓ κ + 1, by omega⟩ (U κ) V')
    (fun _ _ hd => S.length_encDesc_le_descLenBound hd) S.polynomiallyBounded_descLenBound hw₁Poly
    (polynomiallyBounded_dpvsWordWidth S.P.G₀ S.P.G₁ S.polynomiallyBounded_descLenBound
      (by fun_prop) hqK hqC)
    (polynomiallyBounded_fhIPFEPrefB S hℓ hqC hqK)
    (polynomiallyBounded_dpvsWordWidth S.P.G₁.toFamily (asCompanionOf S.P.G₀ S.P.G₁)
      S.polynomiallyBounded_descLenBound (by fun_prop) hqC hqK)
    hpRPoly hℓ hqC hqK hsub₁ hinv₁ hV₀ hV₁
    (fun κ => dpvsIdealEnsemble_support_le S (hU κ).le (hV₀ κ).le)
    (fun κ => dpvsIdealEnsemble_support_le S (hU κ).le (hV₁ κ).le) fun κ k hk _ _ hm => ?_
  obtain ⟨hΔlen, hΔlt, hΔr, hΔs, hΔorth, hΔsh⟩ := hΔ κ k hk
  have hP := fhIPFE_mixList_row_pref (hV₀ κ) (hV₁ κ) (hU κ) (hV₀row κ) (hV₁row κ)
    (hUrow κ) hΔlen hΔlt (rIdx := 2 * ℓ κ + 1) (sIdx := 2 * ℓ κ) (by omega) (by omega)
  have hT (d : S.P.G₀.Desc) (hd : d ∈ (S.setupLaw κ).support) :=
    zmod_shift_transport (S.order_eq_primeOrder hd) (hV₁ κ) hk hΔr hΔs hΔorth hΔsh
  exact hpR (setup := S.setupLaw) (descLen := S.descLenBound) (N := fun κ => 2 * ℓ κ + 2)
    (qU := qK) (qV := qC) ⟨2 * ℓ κ, by omega⟩ ⟨2 * ℓ κ + 1, by omega⟩ (Δ κ k)
    (U κ) (dpvsMixRows (V₀ κ) (V₁ κ) k) (dpvsMixRows (V₀ κ) (V₁ κ) (k + 1)) ⟨k, hk⟩
    (fun _ hd => S.length_encDesc_le_descLenBound hd) (hU κ).le
    (length_dpvsMixRows (hV₀ κ) (hV₁ κ)) (length_dpvsMixRows (hV₀ κ) (hV₁ κ))
    (fun d hd => (hT d hd).1) (fun d hd => (hT d hd).2.1) (fun d hd => (hT d hd).2.2.1)
    (fun d hd => (hT d hd).2.2.2)
    (hm.mono (Nat.add_le_add_left (hpRMono (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (max_le (hP k) (hP (k + 1))) _) _) _)) _) le_rfl)

private theorem zip_slotVec_getD {q ℓ k : ℕ} {A B : List (List ℕ)}
    (hk0 : k < A.length) (hk1 : k < B.length) :
    ((A.zip B).map fun p => slotVec q ℓ p.1 p.2).getD k [] = slotVec q ℓ A[k] B[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hk0, hk1] : k < (A.zip B).length), List.getElem_zip]
  rfl

private theorem fhIPFE_stage1_shift {q ℓ qK : ℕ} (hq : 0 < q) (X₀ X₁ Y₀ : List (List ℕ))
    (hX₀ : X₀.length = qK) (hX₁ : X₁.length = qK) :
    ValidShiftStep q ℓ qK (X₀.map fun x => slotVec q ℓ x [])
      ((X₀.zip X₁).map fun p => slotVec q ℓ p.1 p.2) (Y₀.map fun y => slotVec q ℓ y [])
      (fun k => slotVec q ℓ [] (X₁.getD k [])) := fun k hk => by
  have hk0 : k < X₀.length := hX₀.symm ▸ hk
  have hk1 : k < X₁.length := hX₁.symm ▸ hk
  refine ⟨length_slotVec q ℓ [] _, slotVec_mem_lt hq ℓ [] _, toZModVec_slotVec_last_left q ℓ [] _,
    toZModVec_slotVec_last_right q ℓ [] _,
    fun _ hv => let ⟨_, _, hy⟩ := List.mem_map.mp hv
      hy ▸ (dotProduct_slotVec ..).trans (by simp [dotProduct, toZModVec_apply]),
    funext fun i => ?_⟩
  rw [zip_slotVec_getD hk0 hk1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk0,
    List.getElem?_eq_getElem hk1, Option.map_some, Option.getD_some, Pi.add_apply,
    toZModVec_slotVec_apply]
  split_ifs <;> simp

private theorem fhIPFE_stage2_shift {q ℓ qK qC : ℕ} (hq : 0 < q) (X₀ Y₀ X₁ Y₁ : List (List ℕ))
    (hX₀ : X₀.length = qK) (hX₁ : X₁.length = qK) (hY₀ : Y₀.length = qC) (hY₁ : Y₁.length = qC)
    (hIP : ∀ (i : Fin qK) (j : Fin qC),
      dotProduct (toZModVec q ℓ (X₀.getD i.val [])) (toZModVec q ℓ (Y₀.getD j.val [])) =
        dotProduct (toZModVec q ℓ (X₁.getD i.val [])) (toZModVec q ℓ (Y₁.getD j.val []))) :
    ValidShiftStep q ℓ qC (Y₀.map fun y => slotVec q ℓ y []) (Y₁.map fun y => slotVec q ℓ [] y)
      ((X₀.zip X₁).map fun p => slotVec q ℓ p.1 p.2)
      (fun k => slotVec q ℓ (negVec q ℓ (Y₀.getD k [])) (Y₁.getD k [])) := fun k hk => by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨length_slotVec q ℓ _ _, slotVec_mem_lt hq ℓ _ _, toZModVec_slotVec_last_left q ℓ _ _,
    toZModVec_slotVec_last_right q ℓ _ _, fun u hu => ?_, funext fun i => ?_⟩
  · rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, hX₀, hX₁, min_self] at hi
    rw [List.getElem_zip, dotProduct_slotVec, toZModVec_negVec, dotProduct_neg]
    have heq := hIP ⟨i, hi⟩ ⟨k, hk⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hX₀.symm ▸ hi),
      List.getElem?_eq_getElem (hX₁.symm ▸ hi), Option.getD_some] at heq
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD] at heq
    rw [heq, neg_add_cancel]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (hY₀.symm ▸ hk), List.getElem?_eq_getElem (hY₁.symm ▸ hk),
      Option.map_some, Option.getD_some, Pi.add_apply, toZModVec_slotVec_apply]
    by_cases h1 : i.val < ℓ
    · simpa [h1, toZModVec_apply, List.getD_eq_getElem?_getD] using (congrArg
        ((Y₀[k].getD i.val 0 : ZMod q) + ·) (congrFun (toZModVec_negVec ℓ Y₀[k]) ⟨i.val, h1⟩)).symm
    · split_ifs <;> simp

private theorem fhIPFE_stage3_shift {q ℓ qK : ℕ} (hq : 0 < q) (X₀ X₁ Y₁ : List (List ℕ))
    (hX₀ : X₀.length = qK) (hX₁ : X₁.length = qK) :
    ValidShiftStep q ℓ qK ((X₀.zip X₁).map fun p => slotVec q ℓ p.1 p.2)
      (X₁.map fun x => slotVec q ℓ [] x) (Y₁.map fun y => slotVec q ℓ [] y)
      (fun k => slotVec q ℓ (negVec q ℓ (X₀.getD k [])) []) := fun k hk => by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨length_slotVec q ℓ _ _, slotVec_mem_lt hq ℓ _ _, toZModVec_slotVec_last_left q ℓ _ _,
    toZModVec_slotVec_last_right q ℓ _ _, fun _ hv => let ⟨_, _, hy⟩ := List.mem_map.mp hv
    hy ▸ (dotProduct_slotVec ..).trans (by simp [dotProduct, toZModVec_apply]), funext fun i => ?_⟩
  rw [zip_slotVec_getD (hX₀.symm ▸ hk) (hX₁.symm ▸ hk)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (hX₀.symm ▸ hk), List.getElem?_eq_getElem (hX₁.symm ▸ hk),
    Option.map_some, Option.getD_some, Pi.add_apply, toZModVec_slotVec_apply]
  by_cases h1 : i.val < ℓ
  · simpa [h1, toZModVec_apply, List.getD_eq_getElem?_getD] using (congrArg
      ((X₀[k].getD i.val 0 : ZMod q) + ·) (congrFun (toZModVec_negVec ℓ X₀[k]) ⟨i.val, h1⟩)).symm
  · split_ifs <;> simp

private theorem validRowBound_map_slotVec {β : Type} {q ℓ : ℕ} (hq : 0 < q)
    (Z : List β) (f g : β → List ℕ) :
    ValidRowBound q (2 * ℓ + 2) (Z.map fun z => slotVec q ℓ (f z) (g z)) := fun _ hu => by
  rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
  exact ⟨length_slotVec _ _ _ _, slotVec_mem_lt hq _ _ _⟩

/-- **Sub-exponential multi-key, multi-ciphertext selective (static-query) IND function-hiding
security from `SubExpSXDH`**: there exists a universal reciprocal exponent `d > 0` (depending only
on `hSXDH`) such that for any polynomially bounded dimension `ℓ` and query-count schedules `qK, qC`
and any two query families `(X₀, Y₀), (X₁, Y₁)` with identical `qK × qC` inner-product matrices
modulo `S.primeOrder κ`, the real FH-IPFE views are sub-exponentially indistinguishable against
De Morgan circuits at exponent `d`. -/
theorem SubExpSXDH.fhIPFE_subExpIndSecure {S : PrimePairingSetup} (hSXDH : SubExpSXDH S) :
    ∃ d : ℕ, 0 < d ∧
      ∀ {ℓ qK qC : ℕ → ℕ} (X₀ Y₀ X₁ Y₁ : ℕ → List (List ℕ)),
        PolynomiallyBounded ℓ → PolynomiallyBounded qK → PolynomiallyBounded qC →
        (∀ κ, (X₀ κ).length = qK κ) → (∀ κ, (X₁ κ).length = qK κ) →
        (∀ κ, (Y₀ κ).length = qC κ) → (∀ κ, (Y₁ κ).length = qC κ) →
        (∀ κ (i : Fin (qK κ)) (j : Fin (qC κ)),
          dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₀ κ).getD i.val []))
            (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₀ κ).getD j.val [])) =
          dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₁ κ).getD i.val []))
            (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₁ κ).getD j.val []))) →
        SubExpCircuitIndistinguishableWithExp d
          (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
          (fhIPFEViewEnsemble S ℓ X₀ Y₀)
          (fhIPFEViewEnsemble S ℓ X₁ Y₁) := by
  obtain ⟨w₀, hw₀Poly, d₀, hsub₀, hinv₀⟩ := hSXDH.left.exists_width_exp_and_expected_inv_order_le
  obtain ⟨w₁, hw₁Poly, d₁, hsub₁, hinv₁⟩ := hSXDH.right.exists_width_exp_and_expected_inv_order_le
  let dFin := max (max (max (d₀ + 1) (d₀ + 1) + 1) (d₁ + 1) + 1) (max (d₀ + 1) (d₀ + 1) + 1) + 1
  refine ⟨dFin, Nat.succ_pos _, fun {ℓ qK qC} X₀ Y₀ X₁ Y₁ hℓ hqK hqC hX₀ hX₁ hY₀ hY₁ hIP => ?_⟩
  let U0 (κ : ℕ) := (X₀ κ).map fun x => slotVec (S.primeOrder κ) (ℓ κ) x []
  let U1 (κ : ℕ) := ((X₀ κ).zip (X₁ κ)).map fun p => slotVec (S.primeOrder κ) (ℓ κ) p.1 p.2
  let U2 (κ : ℕ) := (X₁ κ).map fun x => slotVec (S.primeOrder κ) (ℓ κ) [] x
  let V0 (κ : ℕ) := (Y₀ κ).map fun y => slotVec (S.primeOrder κ) (ℓ κ) y []
  let V1 (κ : ℕ) := (Y₁ κ).map fun y => slotVec (S.primeOrder κ) (ℓ κ) [] y
  have hqPos (κ : ℕ) : 0 < S.primeOrder κ := (S.primeOrder_prime κ).out.pos
  have hU1len (κ : ℕ) : (U1 κ).length = qK κ := by simp [U1, hX₀ κ, hX₁ κ]
  have hV0len (κ : ℕ) : (V0 κ).length = qC κ := by simp [V0, hY₀ κ]
  have hV1len (κ : ℕ) : (V1 κ).length = qC κ := by simp [V1, hY₁ κ]
  have hU1r (κ : ℕ) :=
    validRowBound_map_slotVec (ℓ := ℓ κ) (hqPos κ) ((X₀ κ).zip (X₁ κ)) Prod.fst Prod.snd
  have hV0r (κ : ℕ) := validRowBound_map_slotVec (ℓ := ℓ κ) (hqPos κ) (Y₀ κ) id fun _ => []
  have hV1r (κ : ℕ) := validRowBound_map_slotVec (ℓ := ℓ κ) (hqPos κ) (Y₁ κ) (fun _ => []) id
  have hS1 := fhIPFE_subExp_left_stage hw₀Poly hsub₀ hinv₀ U0 U1 V0
    (fun κ k => slotVec (S.primeOrder κ) (ℓ κ) [] ((X₁ κ).getD k [])) hℓ hqK hqC
    (fun κ => by simp [U0, hX₀ κ]) hU1len hV0len
    (fun κ => validRowBound_map_slotVec (hqPos κ) (X₀ κ) id fun _ => []) hU1r hV0r
    fun κ => fhIPFE_stage1_shift (hqPos κ) (X₀ κ) (X₁ κ) (Y₀ κ) (hX₀ κ) (hX₁ κ)
  have hS2 := fhIPFE_subExp_right_stage hw₁Poly hsub₁ hinv₁ U1 V0 V1
    (fun κ k => slotVec (S.primeOrder κ) (ℓ κ) (negVec (S.primeOrder κ) (ℓ κ) ((Y₀ κ).getD k []))
      ((Y₁ κ).getD k [])) hℓ hqK hqC hU1len hV0len hV1len hU1r hV0r hV1r
    fun κ => fhIPFE_stage2_shift (hqPos κ) (X₀ κ) (Y₀ κ) (X₁ κ) (Y₁ κ)
      (hX₀ κ) (hX₁ κ) (hY₀ κ) (hY₁ κ) (hIP κ)
  have hS3 := fhIPFE_subExp_left_stage hw₀Poly hsub₀ hinv₀ U1 U2 V1
    (fun κ k => slotVec (S.primeOrder κ) (ℓ κ) (negVec (S.primeOrder κ) (ℓ κ) ((X₀ κ).getD k []))
      []) hℓ hqK hqC hU1len (fun κ => by simp [U2, hX₁ κ]) hV1len hU1r
    (fun κ => validRowBound_map_slotVec (hqPos κ) (X₁ κ) (fun _ => []) id) hV1r
    fun κ => fhIPFE_stage3_shift (hqPos κ) (X₀ κ) (X₁ κ) (Y₁ κ) (hX₀ κ) (hX₁ κ)
  have hswap := funext fun κ =>
    dpvsIdealEnsemble_slotSwap S.P.G₀ S.P.G₁ S.setupLaw (κ := κ) (q := S.primeOrder κ) (ℓ := ℓ κ)
      (X₁ κ) (Y₁ κ)
  exact (((fhIPFE_subExp_real_ideal hsub₀ hinv₀ X₀ Y₀ hℓ hqK hqC hX₀ hY₀).trans hS1).trans
    hS2).trans ((hswap ▸ hS3).trans
      (fhIPFE_subExp_real_ideal hsub₀ hinv₀ X₁ Y₁ hℓ hqK hqC hX₁ hY₁).symm)

/-- **Sub-exponential multi-key, multi-ciphertext selective (static-query) SIM function-hiding
security from `SubExpSXDH`**: there exists a universal reciprocal exponent `d > 0` (depending only
on `hSXDH`) such that for any polynomially bounded dimension `ℓ` and query-count schedules `qK, qC`
and any query families `(X, Y)`, the real FH-IPFE view is sub-exponentially indistinguishable
against De Morgan circuits from the output of the strict-PPT simulator `fhIPFESimComp` given only
`(κ, ℓ, qC)` and the `qK × qC` inner-product leakage matrix `innerProdMatrix`. -/
theorem SubExpSXDH.fhIPFE_subExpSimSecure {S : PrimePairingSetup} (hSXDH : SubExpSXDH S) :
    ∃ d : ℕ, 0 < d ∧
      ∀ {ℓ qK qC : ℕ → ℕ} (X Y : ℕ → List (List ℕ)),
        PolynomiallyBounded ℓ → PolynomiallyBounded qK → PolynomiallyBounded qC →
        (∀ κ, (X κ).length = qK κ) → (∀ κ, (Y κ).length = qC κ) →
        SubExpCircuitIndistinguishableWithExp d
          (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
          (fhIPFEViewEnsemble S ℓ X Y)
          (fhIPFESimEnsemble S ℓ qC
            (fun κ => innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ))) := by
  obtain ⟨d, hd, hInd⟩ := SubExpSXDH.fhIPFE_subExpIndSecure hSXDH
  refine ⟨d, hd, fun {ℓ qK qC} X Y hℓ hqK hqC hX hY => ?_⟩
  let X' : ℕ → List (List ℕ) := fun κ =>
    (factorInnerProdMatrix (S.primeOrder κ) (ℓ κ) (qC κ)
      (innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ))).1
  let Y' : ℕ → List (List ℕ) := fun κ =>
    (factorInnerProdMatrix (S.primeOrder κ) (ℓ κ) (qC κ)
      (innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ))).2
  have hspec (κ : ℕ) := factorInnerProdMatrix_spec (q := S.primeOrder κ) (ℓ := ℓ κ) (X κ) (Y κ)
  exact hInd X Y X' Y' hℓ hqK hqC hX
    (fun κ => by
      dsimp only [X']
      rw [← hY κ]
      exact (hspec κ).1.trans (hX κ))
    hY
    (fun κ => by
      dsimp only [Y']
      rw [← hY κ]
      exact (hspec κ).2.1)
    (fun κ i j => by
      have hij := (hspec κ).2.2 ⟨i.val, (hX κ).symm ▸ i.isLt⟩ ⟨j.val, (hY κ).symm ▸ j.isLt⟩
      simpa only [X', Y', ← hY κ] using hij.symm)

end Cslib.Crypto.AdvancedEnc.IPFE
