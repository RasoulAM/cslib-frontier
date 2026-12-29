/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation.Convolution
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation.TrapGen

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Janson
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Uniform Strict-PPT Micciancio-Peikert `SamplePre` and `DualRegev` Upgrade

This module completes the certified uniform strict-PPT upgrade of
`CslibFrontier/Crypto/Computational/LWE/Trapdoor/MP12.lean` over general moduli
`1 <= q <= 2 ^ w` (including prime moduli `q = p` and powers of two `q = 2 ^ w`), following
[MicciancioPeikert2012] (numbering below follows the customary IACR ePrint 2011/501 Sections 5.2
and 5.4, whose full text was not inspected locally per `manual/sources.md`), combining the
convolution theorem in `Perturbation.Convolution` with the decoupled trapdoor generator `pptTrapGen`
in `Perturbation.TrapGen`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.MPSamplePreInput`, `Cslib.Crypto.LWE.Trapdoor.samplePreResidual`,
  `Cslib.Crypto.LWE.Trapdoor.samplePreCombine`, `Cslib.Crypto.LWE.Trapdoor.pptSamplePre`:
  certified strict-PPT MP12 Section 5.4 preimage sampler.
* `Cslib.Crypto.LWE.Trapdoor.mp12SamplePreError`: explicit 3-term TV-distance bound combining
  perturbation sampling, gadget sampling, and MP12 Section 5.4 convolution error.
* `Cslib.Crypto.LWE.Trapdoor.MP12TrapdoorPPT`,
  `Cslib.Crypto.LWE.Trapdoor.MP12TrapdoorPPT.toDualRegev`: certified strict-PPT trapdoor parameter
  bundle and `DualRegev.GPVTrapdoor` adapter (with `@[simp, scoped grind =]` unfolding interface
  equations `MP12TrapdoorPPT.toDualRegev_trapGen` and `MP12TrapdoorPPT.toDualRegev_samplePre`).

## Main results

* `Cslib.Crypto.LWE.Trapdoor.isPPTOn_pptSamplePre`: unconditional `@[program_certificate]` uniform
  strict-PPT certificate for `pptSamplePre` (alongside `isPPTOn_pptTrapGen`).
* `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSamplePre_syndrome`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSamplePre_norm_le`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSamplePre_natAbs_le`: exact syndrome equation and
  unconditional Euclidean / `ℓ_∞` norm bounds on 100% of support (zero truncation filter).
* `Cslib.Crypto.LWE.Trapdoor.closeTo_pptSamplePre_modCosetGaussian`,
  `Cslib.Crypto.LWE.Trapdoor.closeTo_pptSamplePre_modCosetGaussian_of_double_gap`: concrete TV
  distance to `modCosetGaussian` over general `1 <= q <= 2 ^ w`.
* `Cslib.Crypto.LWE.Trapdoor.MP12TrapdoorPPT.mem_support_toDualRegev_trapGen_iff`,
  `Cslib.Crypto.LWE.Trapdoor.MP12TrapdoorPPT.samplesShortPreimages`,
  `Cslib.Crypto.LWE.Trapdoor.MP12TrapdoorPPT.closeTo_samplePre`,
  `Cslib.Crypto.LWE.Trapdoor.MP12TrapdoorPPT.unified_soundness`: two-way support characterization,
  regularity, `SamplesShortPreimages`, and `gpvCosetGaussian` closeness for
  `MP12TrapdoorPPT.toDualRegev`.
* `Cslib.Crypto.LWE.Trapdoor.negligible_mp12SamplePreError`: asymptotic negligibility of the
  preimage-sampling TV distance.

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customarily Sections 5.2 and 5.4, EUROCRYPT 2012 / IACR ePrint
  2011/501).
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008].
* Builds natively on in-repo `Trapdoor/{Basic,Gadget,Regularity,SamplePre,MP12}` (Abdulrahman
  Diaa, Karn Seth, Samuel Schlesinger), `Algorithms/LatticeReduction/SampleD` (Abdulrahman Diaa),
  `Crypto/Computational/Lattice/SampleDPolyTime` (Samuel Schlesinger, Phillipp Schoppmann),
  `Computability/Probabilistic/DiscreteGaussian1D` (Mayank Rathee),
  `Algorithms/LinearAlgebra/BareissElimination` (Samuel Schlesinger), and `Perturbation/*`.
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable

/-! ### 1. Certified uniform strict-PPT `pptSamplePre` -/

section PPTSamplePre

/-- Runtime input bundle for `pptSamplePre`: modulus `q`, gadget bit width `w`, public matrix
`A : n × (mbar + n * w)`, flattened trapdoor `R : mbar × (n * w)`, inverse tag `Hinv : n × n`,
target syndrome `u : List ℕ`, rational squared Gaussian widths `s²` and `s_G²`, and `sampleZ`
precision parameters `(tail, prec, maxTrials)`. -/
structure MPSamplePreInput where
  /-- Modulus `q` (`1 <= q <= 2 ^ width`, binary). -/
  modulus : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Public matrix `A` of size `n × (mbar + n * w)`. -/
  publicMatrix : IntTable
  /-- Flattened short trapdoor `R` of size `mbar × (n * w)`. -/
  trapdoor : IntTable
  /-- Inverse tag matrix `Hinv` of size `n × n`. -/
  tagInv : IntTable
  /-- Target syndrome `u` of length `n` (canonical residues in `[0, q)`). -/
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

namespace MPSamplePreInput

/-- Framing encoding of `MPSamplePreInput`. -/
enc_structure enc : MPSamplePreInput where
  modulus : encNat, width : encUnary, publicMatrix : IntTable.enc, trapdoor : IntTable.enc,
  tagInv : IntTable.enc, syndrome : encNatList, sSq : encRat, sGSq : encRat,
  tail : encUnary, prec : encUnary, maxTrials : encUnary

end MPSamplePreInput

open scoped MPSamplePreInput

/-- Compute the residual gadget syndrome `v = Hinv * (u - A * p) mod q` as canonical residues in
`[0, q)`. -/
@[expose] def samplePreResidual (q : ℕ) (A Hinv : IntTable)
    (u : List ℕ) (p : List ℤ) : List ℕ :=
  let diff : List ℤ := (List.range u.length).map fun j =>
    (u.getD j 0 : ℤ) -
      ((List.range A.numCols).map fun c => A.entry j c * p.getD c 0).sum
  (List.range u.length).map fun i =>
    (((List.range u.length).map fun j => Hinv.entry i j * diff.getD j 0).sum % (q : ℤ)).toNat

/-- Combine a perturbation `p` (length `mbar + n * w`) and gadget coset sample `z` (length
`n * w`) via `x = p + [R; I] z`. -/
@[expose] def samplePreCombine (R : IntTable) (p z : List ℤ) : List ℤ :=
  (List.range (R.numRows + R.numCols)).map fun i =>
    p.getD i 0 +
      if i < R.numRows then
        ((List.range R.numCols).map fun k => R.entry i k * z.getD k 0).sum
      else z.getD (i - R.numRows) 0

/-- Certified uniform strict-PPT Micciancio-Peikert Section 5.4 preimage sampler:
samples ellipsoidal perturbation `p ← pptSamplePerturbation`, computes the residual gadget
syndrome `v = Hinv * (u - A * p) mod q`, samples `z ← pptSampleGadgetCoset`, and returns
`x = p + [R; I] z`. -/
@[expose] noncomputable def pptSamplePre (inp : MPSamplePreInput) : ProbComp (List ℤ) := do
  let p ← pptSamplePerturbation
    ⟨inp.trapdoor, inp.sSq, inp.sGSq, inp.tail, inp.prec, inp.maxTrials⟩
  let v := samplePreResidual inp.modulus inp.publicMatrix inp.tagInv inp.syndrome p
  let z ← pptSampleGadgetCoset
    ⟨inp.modulus, inp.width, v, inp.sGSq, inp.tail, inp.prec, inp.maxTrials⟩
  return samplePreCombine inp.trapdoor p z

section SamplePrePPT

private structure SamplePreRowCtx where
  inp : MPSamplePreInput
  p : List ℤ
  row : ℕ

private enc_structure samplePreRowCtxEnc : SamplePreRowCtx where
  inp : MPSamplePreInput.enc, p : encIntList, row : encUnary

private structure SamplePreCombineCtx where
  trapdoor : IntTable
  p : List ℤ
  z : List ℤ
  row : ℕ

private enc_structure samplePreCombineCtxEnc : SamplePreCombineCtx where
  trapdoor : IntTable.enc, p : encIntList, z : encIntList, row : encUnary

attribute [local irreducible] encIntBin encNat encUnary encRat IntTable.enc
  MPSamplePreInput.enc PerturbationInput.enc GadgetCosetInput.enc
  samplePreRowCtxEnc samplePreCombineCtxEnc

private theorem computableInPolyTime_rowDot {α : Type} {enc : α ↪ List Bool}
    {M : α → IntTable} {v : α → List ℤ} {row len : α → ℕ}
    (hM : ComputableInPolyTime M enc IntTable.enc)
    (hv : ComputableInPolyTime v enc encIntList)
    (hrow : ComputableInPolyTime row enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime
      (fun a => ((List.range (len a)).map fun k => (M a).entry (row a) k * (v a).getD k 0).sum)
      enc encIntBin := by
  have hterm : ComputableInPolyTime
      (fun s : α × ℕ => (M s.1).entry (row s.1) s.2 * (v s.1).getD s.2 0)
      (encProd enc encUnary) encIntBin := by
    have _ := hM.comp (ComputableInPolyTime.fst enc encUnary)
    have _ := hv.comp (ComputableInPolyTime.fst enc encUnary)
    have _ := hrow.comp (ComputableInPolyTime.fst enc encUnary)
    polytime
  exact ComputableInPolyTime.intBin_sum.comp
    (ComputableInPolyTime.mapWithInput
      (f := fun a k => (M a).entry (row a) k * (v a).getD k 0)
      (ComputableInPolyTime.unary_range' hlen) hterm)

private theorem computableInPolyTime_samplePreRowPack :
    ComputableInPolyTime
      (fun q : (MPSamplePreInput × List ℤ) × ℕ => SamplePreRowCtx.mk q.1.1 q.1.2 q.2)
      (encProd (encProd MPSamplePreInput.enc encIntList) encUnary) samplePreRowCtxEnc :=
  samplePreRowCtxEnc_mk_polyTime (by polytime) (by polytime) (by polytime)

private theorem computableInPolyTime_samplePreDiff :
    ComputableInPolyTime
      (fun pair : MPSamplePreInput × List ℤ =>
        (List.range pair.1.syndrome.length).map fun j =>
          (pair.1.syndrome.getD j 0 : ℤ) -
            ((List.range pair.1.publicMatrix.numCols).map fun c =>
              pair.1.publicMatrix.entry j c * pair.2.getD c 0).sum)
      (encProd MPSamplePreInput.enc encIntList) encIntList := by
  have hrow := ComputableInPolyTime.intBin_sub'
    (by polytime : ComputableInPolyTime (fun ctx : SamplePreRowCtx =>
      (ctx.inp.syndrome.getD ctx.row 0 : ℤ)) samplePreRowCtxEnc encIntBin)
    (computableInPolyTime_rowDot (enc := samplePreRowCtxEnc)
      (M := fun ctx => ctx.inp.publicMatrix) (v := fun ctx => ctx.p)
      (row := fun ctx => ctx.row) (len := fun ctx => ctx.inp.publicMatrix.numCols)
      (by polytime) (by polytime) (by polytime) (by polytime))
  have hrow' := hrow.comp computableInPolyTime_samplePreRowPack
  dsimp only [Function.comp_def] at hrow'
  exact ComputableInPolyTime.mapWithInput
    (f := fun (pair : MPSamplePreInput × List ℤ) j =>
      (pair.1.syndrome.getD j 0 : ℤ) -
        ((List.range pair.1.publicMatrix.numCols).map fun c =>
          pair.1.publicMatrix.entry j c * pair.2.getD c 0).sum)
    (by polytime) hrow'

private theorem computableInPolyTime_samplePreResidual :
    ComputableInPolyTime
      (fun pair : MPSamplePreInput × List ℤ =>
        samplePreResidual pair.1.modulus pair.1.publicMatrix pair.1.tagInv
          pair.1.syndrome pair.2)
      (encProd MPSamplePreInput.enc encIntList) encNatList := by
  unfold samplePreResidual
  have hrow := ComputableInPolyTime.intBin_emodNat'
    (computableInPolyTime_rowDot (enc := samplePreRowCtxEnc)
      (M := fun ctx => ctx.inp.tagInv) (v := fun ctx => ctx.p)
      (row := fun ctx => ctx.row) (len := fun ctx => ctx.inp.syndrome.length)
      (by polytime) (by polytime) (by polytime) (by polytime))
    (by polytime : ComputableInPolyTime (fun ctx : SamplePreRowCtx => ctx.inp.modulus)
      samplePreRowCtxEnc encNat)
  have hrow' := hrow.comp computableInPolyTime_samplePreRowPack
  dsimp only [Function.comp_def] at hrow'
  have hres := ComputableInPolyTime.mapWithInput
    (f := fun (pair : MPSamplePreInput × List ℤ) i =>
      (((List.range pair.1.syndrome.length).map fun j =>
        pair.1.tagInv.entry i j * pair.2.getD j 0).sum % (pair.1.modulus : ℤ)).toNat)
    (by polytime : ComputableInPolyTime
      (fun pair : MPSamplePreInput × List ℤ => List.range pair.1.syndrome.length)
      (encProd MPSamplePreInput.enc encIntList) (encList encUnary)) hrow'
  exact (hres.comp
    (ComputableInPolyTime.pair (ComputableInPolyTime.fst _ _)
      computableInPolyTime_samplePreDiff)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_samplePreCombine :
    ComputableInPolyTime
      (fun q : (MPSamplePreInput × List ℤ) × List ℤ =>
        samplePreCombine q.1.1.trapdoor q.1.2 q.2)
      (encProd (encProd MPSamplePreInput.enc encIntList) encIntList) encIntList := by
  unfold samplePreCombine
  have hrow := ComputableInPolyTime.intBin_add'
    (by polytime : ComputableInPolyTime (fun ctx : SamplePreCombineCtx =>
      ctx.p.getD ctx.row 0) samplePreCombineCtxEnc encIntBin)
    (ComputableInPolyTime.ite_decide
      (by polytime : ComputableInPolyTime (fun ctx : SamplePreCombineCtx =>
        decide (ctx.row < ctx.trapdoor.numRows)) samplePreCombineCtxEnc encBool)
      (computableInPolyTime_rowDot (enc := samplePreCombineCtxEnc)
        (M := fun ctx => ctx.trapdoor) (v := fun ctx => ctx.z)
        (row := fun ctx => ctx.row) (len := fun ctx => ctx.trapdoor.numCols)
        (by polytime) (by polytime) (by polytime) (by polytime))
      (by polytime : ComputableInPolyTime (fun ctx : SamplePreCombineCtx =>
        ctx.z.getD (ctx.row - ctx.trapdoor.numRows) 0) samplePreCombineCtxEnc encIntBin))
  have hrow' := hrow.comp
    (samplePreCombineCtxEnc_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) :
      ComputableInPolyTime
        (fun r : ((MPSamplePreInput × List ℤ) × List ℤ) × ℕ =>
          SamplePreCombineCtx.mk r.1.1.1.trapdoor r.1.1.2 r.1.2 r.2)
        (encProd (encProd (encProd MPSamplePreInput.enc encIntList) encIntList) encUnary)
        samplePreCombineCtxEnc)
  dsimp only [Function.comp_def] at hrow'
  exact ComputableInPolyTime.mapWithInput
    (f := fun (q : (MPSamplePreInput × List ℤ) × List ℤ) i =>
      q.1.2.getD i 0 +
        if i < q.1.1.trapdoor.numRows then
          ((List.range q.1.1.trapdoor.numCols).map fun k =>
            q.1.1.trapdoor.entry i k * q.2.getD k 0).sum
        else q.2.getD (i - q.1.1.trapdoor.numRows) 0)
    (by polytime) hrow'

/-- Unconditional uniform strict-PPT certificate for `pptSamplePre`. -/
@[program_certificate]
theorem isPPTOn_pptSamplePre :
    IsPPTOn MPSamplePreInput.enc encIntList pptSamplePre := by
  have hid := ComputableInPolyTime.id' (encIn := MPSamplePreInput.enc)
  have hfst := ComputableInPolyTime.fst MPSamplePreInput.enc encIntList
  have _ : ComputableInPolyTime
      (fun inp : MPSamplePreInput =>
        PerturbationInput.mk inp.trapdoor inp.sSq inp.sGSq inp.tail inp.prec inp.maxTrials)
      MPSamplePreInput.enc PerturbationInput.enc :=
    PerturbationInput.enc_mk_polyTime
      (MPSamplePreInput.enc_trapdoor_polyTime hid)
      (MPSamplePreInput.enc_sSq_polyTime hid)
      (MPSamplePreInput.enc_sGSq_polyTime hid)
      (MPSamplePreInput.enc_tail_polyTime hid)
      (MPSamplePreInput.enc_prec_polyTime hid)
      (MPSamplePreInput.enc_maxTrials_polyTime hid)
  have _ : ComputableInPolyTime
      (fun pair : MPSamplePreInput × List ℤ =>
        GadgetCosetInput.mk pair.1.modulus pair.1.width
          (samplePreResidual pair.1.modulus pair.1.publicMatrix pair.1.tagInv
            pair.1.syndrome pair.2)
          pair.1.sGSq pair.1.tail pair.1.prec pair.1.maxTrials)
      (encProd MPSamplePreInput.enc encIntList) GadgetCosetInput.enc :=
    GadgetCosetInput.enc_mk_polyTime
      (MPSamplePreInput.enc_modulus_polyTime hfst)
      (MPSamplePreInput.enc_width_polyTime hfst)
      computableInPolyTime_samplePreResidual
      (MPSamplePreInput.enc_sGSq_polyTime hfst)
      (MPSamplePreInput.enc_tail_polyTime hfst)
      (MPSamplePreInput.enc_prec_polyTime hfst)
      (MPSamplePreInput.enc_maxTrials_polyTime hfst)
  have _ := isPPTOn_pptSamplePerturbation
  have _ := isPPTOn_pptSampleGadgetCoset
  have _ := computableInPolyTime_samplePreCombine
  realize_ppt [pptSamplePre]

end SamplePrePPT

private theorem samplePreResidual_eq {n m q : ℕ} (hq : 1 ≤ q)
    (A : _root_.Matrix (Fin n) (Fin m) (ZMod q))
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q))
    (u : Fin n → ZMod q) (p : List ℤ) :
    samplePreResidual q (encodeModMatrix A) (encodeModMatrix Hinv)
        (List.ofFn fun i => (u i).val) p =
      List.ofFn fun i : Fin n =>
        ((Hinv *ᵥ (u - A *ᵥ (Int.cast ∘ fun c : Fin m => p.getD c.val 0))) i).val := by
  have : NeZero q := ⟨by omega⟩
  refine List.ext_getElem (by simp [samplePreResidual]) fun i hi _ => ?_
  have hin : i < n := by simpa [samplePreResidual] using hi
  simp only [samplePreResidual, List.length_ofFn, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  set iFin : Fin n := ⟨i, hin⟩
  have hcast :
      ((((((List.range n).map fun j =>
          (encodeModMatrix Hinv).entry i j *
            ((List.range n).map fun j =>
              ((List.ofFn fun r => (u r).val).getD j 0 : ℤ) -
                ((List.range (encodeModMatrix A).numCols).map fun c =>
                  (encodeModMatrix A).entry j c * p.getD c 0).sum).getD j 0).sum) % (q : ℤ)).toNat :
        ℕ) : ZMod q) =
      (Hinv *ᵥ (u - A *ᵥ (Int.cast ∘ fun c : Fin m => p.getD c.val 0))) iFin := by
    rw [← Int.cast_natCast (R := ZMod q),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ZMod.intCast_mod,
      List.sum_map_range, Int.cast_sum]
    simp only [_root_.Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
      List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some, Option.getD_some,
      Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    congr 1
    · simp [encodeModMatrix, RowTable.entry_tabulate_of_lt _ iFin.isLt j.isLt, iFin, hin, j.isLt]
    · congr 1
      have hcols : (encodeModMatrix A).numCols = m := by simp [encodeModMatrix]
      rw [hcols, List.sum_map_range, Int.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [encodeModMatrix, RowTable.entry_tabulate_of_lt _ j.isLt c.isLt, j.isLt, c.isLt]
  have hlt :
      (((((List.range n).map fun j =>
          (encodeModMatrix Hinv).entry i j *
            ((List.range n).map fun j =>
              ((List.ofFn fun r => (u r).val).getD j 0 : ℤ) -
                ((List.range (encodeModMatrix A).numCols).map fun c =>
                  (encodeModMatrix A).entry j c * p.getD c 0).sum).getD j 0).sum) %
          (q : ℤ)).toNat) < q := by
    have := Int.emod_lt_of_pos
      (((List.range n).map fun j =>
          (encodeModMatrix Hinv).entry i j *
            ((List.range n).map fun j =>
              ((List.ofFn fun r => (u r).val).getD j 0 : ℤ) -
                ((List.range (encodeModMatrix A).numCols).map fun c =>
                  (encodeModMatrix A).entry j c * p.getD c 0).sum).getD j 0).sum)
      (by omega : (0 : ℤ) < q)
    omega
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem samplePreCombine_getD {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (p z : List ℤ) (i : Fin (mbar + n * w)) :
    (samplePreCombine (RowTable.ofMatrix (flattenTrapdoor R)) p z).getD i.val 0 =
      p.getD i.val 0 +
        (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ fun k => z.getD k.val 0) i := by
  have hi_lt : i.val <
      (RowTable.ofMatrix (flattenTrapdoor R)).numRows +
        (RowTable.ofMatrix (flattenTrapdoor R)).numCols := by
    simp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix]
    exact i.isLt
  simp only [samplePreCombine, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi_lt, Option.map_some, Option.getD_some]
  congr 1
  simp only [_root_.Matrix.mulVec, dotProduct, perturbationLiftMatrix]
  rcases hi : finSumFinEquiv.symm i with r | c
  · have hEq : i = finSumFinEquiv (Sum.inl r) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
    subst hEq
    split_ifs with hcond
    · rw [RowTable.numCols_ofMatrix, List.sum_map_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [RowTable.entry_ofMatrix_of_lt _ r.isLt k.isLt]
    · exact (hcond (by simp [RowTable.numRows_ofMatrix])).elim
  · have hEq : i = finSumFinEquiv (Sum.inr c) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
    subst hEq
    split_ifs with hcond
    · simp only [RowTable.numRows_ofMatrix, finSumFinEquiv_apply_right, Fin.val_natAdd] at hcond
      omega
    · rw [RowTable.numRows_ofMatrix, Finset.sum_eq_single c (fun k _ hne => by simp [hne.symm])
        (fun hm => (hm (Finset.mem_univ c)).elim)]
      simp

/-- Exact unconditional preimage equation on 100% of `pptSamplePre` support: every output `x` has
length `mbar + n * w` and satisfies `mpToModMatrix A *ᵥ x = u` modulo `q`. -/
theorem mem_support_pptSamplePre_syndrome {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    (u : Fin n → ZMod q) (sSq sGSq : ℚ) (tail prec maxTrials : ℕ) {x : List ℤ}
    (hx : x ∈ (ProbComp.eval (pptSamplePre
      ⟨q, w, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
        encodeModMatrix Hinv, List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support) :
    x.length = mbar + n * w ∧
      mpToModMatrix A *ᵥ (Int.cast ∘ fun i : Fin (mbar + n * w) => x.getD i.val 0) = u := by
  supp_cases hx [pptSamplePre] with ⟨p, _, z, hz, rfl⟩
  rw [samplePreResidual_eq hq (mpToModMatrix A) Hinv u p] at hz
  set v : Fin n → ZMod q := Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ fun c => p.getD c.val 0))
  have hGz := (mem_support_pptSampleGadgetCoset_syndrome hq hqw v sGSq tail prec maxTrials hz).2
  refine ⟨by simp [samplePreCombine], ?_⟩
  have hx_vec : (fun i : Fin (mbar + n * w) =>
        (samplePreCombine (RowTable.ofMatrix (flattenTrapdoor R)) p z).getD i.val 0) =
      (fun i => p.getD i.val 0) +
        perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ fun k => z.getD k.val 0 :=
    funext (samplePreCombine_getD R p z)
  rw [hx_vec]
  let zMat : Fin n × Fin w → ℤ := fun q' => z.getD (q'.1.val * w + q'.2.val) 0
  have hzFlat : (fun k : Fin (n * w) => z.getD k.val 0) =
      fun k => zMat (finProdFinEquiv.symm k) := funext fun k => by
    have hk_eq : (finProdFinEquiv.symm k).1.val * w + (finProdFinEquiv.symm k).2.val = k.val :=
      Nat.div_add_mod' k.val w
    simp only [zMat, hk_eq]
  rw [hzFlat]
  have hlift := mpToModMatrix_mulVec_lift_eq hTrap.1 (fun i => p.getD i.val 0) zMat
  dsimp only at hlift
  rw [hlift, hGz, show H *ᵥ v = u - mpToModMatrix A *ᵥ (Int.cast ∘ fun c => p.getD c.val 0) by
    simp [v, _root_.Matrix.mulVec_mulVec, hH], add_sub_cancel]

private theorem norm_perturbationLiftMatrix_mulVec_le {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) (z : Fin (n * w) → ℤ) :
    ‖gpvIntToEuclid (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ z)‖ ≤
      Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * ‖gpvIntToEuclid z‖ := by
  let vz : EuclideanSpace ℝ (Fin (n * w)) := gpvIntToEuclid z
  let liftz : EuclideanSpace ℝ (Fin (mbar + n * w)) :=
    gpvIntToEuclid (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ z)
  have hsum : ‖liftz‖ ^ 2 = ‖intMatrixCLM (flattenTrapdoor R) vz‖ ^ 2 + ‖vz‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => by
        simp [liftz, vz, gpvIntToEuclid, _root_.Matrix.mulVec, dotProduct, perturbationLiftMatrix,
          intMatrixCLM_apply]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hc : liftz (finSumFinEquiv (Sum.inr c)) = vz c := by
        simp only [liftz, vz, gpvIntToEuclid, _root_.Matrix.mulVec, dotProduct,
          perturbationLiftMatrix, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single c (fun k _ hne => by simp [hne.symm])
          (fun hm => (hm (Finset.mem_univ c)).elim)]
        simp
      rw [hc]
  have hop := pow_le_pow_left₀ (norm_nonneg _) (norm_intMatrixCLM_le (flattenTrapdoor R) vz) 2
  rw [mul_pow, trapdoorSpectralNorm_flattenTrapdoor R] at hop
  have hsq : ‖liftz‖ ^ 2 ≤ (Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * ‖vz‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Unconditional Euclidean norm bound on 100% of `pptSamplePre` support (zero truncation filter):
`‖x‖_2 <= s * √(mbar + n * w) * (tail + 3 / r_p) + √(1 + s₁(R)²) * √(n * w) * (tail * s_G + 3√5)`.
-/
theorem mem_support_pptSamplePre_norm_le {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)) (u : Fin n → ZMod q)
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ))
    (tail prec maxTrials : ℕ) {x : List ℤ}
    (hx : x ∈ (ProbComp.eval (pptSamplePre
      ⟨q, w, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
        encodeModMatrix Hinv, List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support) :
    let rp := Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))
    ‖gpvIntToEuclid fun i : Fin (mbar + n * w) => x.getD i.val 0‖ ≤
      s * Real.sqrt (mbar + n * w : ℕ) * ((tail : ℝ) + 3 / rp) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (n * w : ℕ) *
          ((tail : ℝ) * sG + 3 * Real.sqrt 5) := by
  intro rp
  have hsGSq : (0 : ℚ) ≤ sGSq := by
    exact_mod_cast (by rw [hsG_eq]; positivity : (0 : ℝ) ≤ (sGSq : ℝ))
  supp_cases hx [pptSamplePre] with ⟨p, hp, z, hz, rfl⟩
  rw [samplePreResidual_eq hq (mpToModMatrix A) Hinv u p] at hz
  have hspec_eq := trapdoorSpectralNorm_flattenTrapdoor R
  have hp_norm := mem_support_pptSamplePerturbation_norm_le hsGSq (flattenTrapdoor R)
    (hspec_eq.symm ▸ hgap) tail prec maxTrials hp
  rw [hspec_eq, show Real.sqrt (sSq : ℝ) = s by rw [hs_eq, Real.sqrt_sq hs.le]] at hp_norm
  have hz_norm := mem_support_pptSampleGadgetCoset_norm_le hq hqw _ sGSq sG hsG hsG_eq
    tail prec maxTrials hz
  let vp : EuclideanSpace ℝ (Fin (mbar + n * w)) := gpvIntToEuclid fun i => p.getD i.val 0
  let liftz : EuclideanSpace ℝ (Fin (mbar + n * w)) :=
    gpvIntToEuclid (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ fun k => z.getD k.val 0)
  have hvec : gpvIntToEuclid (fun i : Fin (mbar + n * w) =>
      (samplePreCombine (RowTable.ofMatrix (flattenTrapdoor R)) p z).getD i.val 0) =
      vp + liftz := by
    ext i
    simp only [vp, liftz, gpvIntToEuclid, PiLp.add_apply]
    rw [samplePreCombine_getD R p z i]
    push_cast
    rfl
  have hlift_norm := norm_perturbationLiftMatrix_mulVec_le R (fun k => z.getD k.val 0)
  rw [hvec]
  calc ‖vp + liftz‖ ≤ ‖vp‖ + ‖liftz‖ := norm_add_le vp liftz
    _ ≤ s * Real.sqrt (mbar + n * w : ℕ) * ((tail : ℝ) + 3 / rp) +
          Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) *
            (Real.sqrt (n * w : ℕ) * ((tail : ℝ) * sG + 3 * Real.sqrt 5)) :=
        add_le_add hp_norm
          (hlift_norm.trans (mul_le_mul_of_nonneg_left hz_norm (Real.sqrt_nonneg _)))
    _ = _ := by ring

/-- Coordinatewise `ℓ_∞` norm bound corollary of `mem_support_pptSamplePre_norm_le`. -/
theorem mem_support_pptSamplePre_natAbs_le {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)) (u : Fin n → ZMod q)
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ))
    (tail prec maxTrials bound : ℕ)
    (hbound : s * Real.sqrt (mbar + n * w : ℕ) *
        ((tail : ℝ) + 3 / Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (n * w : ℕ) *
          ((tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (bound : ℝ))
    {x : List ℤ}
    (hx : x ∈ (ProbComp.eval (pptSamplePre
      ⟨q, w, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
        encodeModMatrix Hinv, List.ofFn fun i => (u i).val,
        sSq, sGSq, tail, prec, maxTrials⟩)).support)
    (i : Fin (mbar + n * w)) :
    (x.getD i.val 0).natAbs ≤ bound := by
  have hnorm := mem_support_pptSamplePre_norm_le hq hqw A R Hinv u hs hsG hs_eq hsG_eq hgap
    tail prec maxTrials hx
  have hcoord : ((x.getD i.val 0).natAbs : ℝ) ≤
      ‖gpvIntToEuclid fun j : Fin (mbar + n * w) => x.getD j.val 0‖ := by
    have h1 := PiLp.norm_apply_le (gpvIntToEuclid fun j : Fin (mbar + n * w) => x.getD j.val 0) i
    simpa only [gpvIntToEuclid, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] using h1
  exact_mod_cast (hcoord.trans hnorm).trans hbound

/-- Explicit 3-term TV-distance bound for `pptSamplePre`:
perturbation-sampling error + gadget-sampling error + MP12 Section 5.4 convolution error. -/
@[expose] noncomputable def mp12SamplePreError (n mbar w tail prec maxTrials : ℕ)
    (εp εG εz : ℝ) : ℝ :=
  (((mbar + n * w : ℕ) : ℝ) * sampleDOneDimErr tail prec maxTrials εp +
    (1 - ((1 - εp) / (1 + εp)) ^ (mbar + n * w))) +
  ((n : ℝ) * ((w : ℝ) * sampleDOneDimErr tail prec maxTrials εG +
    (1 - ((1 - εG) / (1 + εG)) ^ w))) +
  mp12ConvError n w εG εz

private theorem sampleBlockError_nonneg (k tail prec maxTrials : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    0 ≤ (k : ℝ) * sampleDOneDimErr tail prec maxTrials ε +
      (1 - ((1 - ε) / (1 + ε)) ^ k) :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sampleDOneDimErr_nonneg tail prec maxTrials hε0.le (by linarith)))
    (sub_nonneg.mpr (pow_le_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))))

/-- **Concrete statistical-closeness theorem for `pptSamplePre` over general `1 <= q <= 2 ^ w`:**
combining `closeTo_pptSamplePerturbation`, `closeTo_pptSampleGadgetCoset`, and the MP12 Section 5.4
convolution theorem (`idealPerturbationSamplePre_closeTo_modCosetGaussian`), the decoded output of
`pptSamplePre` is within `mp12SamplePreError` of the exact spherical coset discrete Gaussian
`modCosetGaussian (mpToModMatrix A) s hs t` for any preimage `t` of `u`. -/
theorem closeTo_pptSamplePre_modCosetGaussian {n mbar w q : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (tail prec maxTrials : ℕ) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    {εp εG εz : ℝ} (hεp0 : 0 < εp) (hεp_half : εp ≤ 1 / 2)
    (hεG0 : 0 < εG) (hεG_half : εG ≤ 1 / 2) (hεz0 : 0 < εz)
    (hδG : (1 + εG) ^ w < 2)
    (hrp1 : 1 ≤ Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)))
    (hηp : ZLattice.smoothingParameter ZLattice.intLatticeReal εp ≤
      Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)))
    (hsG1 : Real.sqrt 5 ≤ sG)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal εG ≤ sG)
    (hηz : s * ZLattice.smoothingParameter ZLattice.intLatticeReal εz ≤
      sG * Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)))
    {u : Fin n → ZMod q} {t : Fin (mbar + n * w) → ℤ}
    (ht_syn : mpToModMatrix A *ᵥ (Int.cast ∘ t) = u) :
    CloseTo
      ((ProbComp.eval (pptSamplePre
        ⟨q, w, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
          encodeModMatrix Hinv, List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0)
      (modCosetGaussian (mpToModMatrix A) s hs t)
      (Real.toNNReal (mp12SamplePreError n mbar w tail prec maxTrials εp εG εz) : ℝ≥0) := by
  have hsG : 0 < sG := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsG1
  have hsGSq : (0 : ℚ) ≤ sGSq := by
    exact_mod_cast (by rw [hsG_eq]; positivity : (0 : ℝ) ≤ (sGSq : ℝ))
  have hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ) := by
    by_contra hle
    linarith [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hle))]
  have hspec_eq := trapdoorSpectralNorm_flattenTrapdoor R
  have hgap_f : (sGSq : ℝ) * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < (sSq : ℝ) :=
    hspec_eq.symm ▸ hgap
  have hgap_r : sG ^ 2 * (1 + trapdoorSpectralNorm (flattenTrapdoor R) ^ 2) < s ^ 2 := by
    rwa [← hs_eq, ← hsG_eq]
  have hp_close := closeTo_pptSamplePerturbation hsGSq (flattenTrapdoor R) hgap_f
    tail prec maxTrials hεp0 hεp_half (hspec_eq.symm ▸ hrp1) (hspec_eq.symm ▸ hηp) hprec
  have hconv := idealPerturbationSamplePre_closeTo_modCosetGaussian hq hqw hTrap hH hs hsG hgap_r
    hεG0 hεz0 hδG hηG (by rwa [← hs_eq, ← hsG_eq, hspec_eq]) ht_syn
  let combine (p : Fin (mbar + n * w) → ℤ) (z : Fin n × Fin w → ℤ) : Fin (mbar + n * w) → ℤ :=
    p + perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ fun k => z (finProdFinEquiv.symm k)
  let contPPT (p : Fin (mbar + n * w) → ℤ) : PMF (Fin (mbar + n * w) → ℤ) :=
    let v : Fin n → ZMod q := Hinv *ᵥ (u - mpToModMatrix A *ᵥ (Int.cast ∘ p))
    ((ProbComp.eval (pptSampleGadgetCoset
      ⟨q, w, List.ofFn fun i => (v i).val, sGSq, tail, prec, maxTrials⟩)).map
      fun l q' => l.getD (q'.1.val * w + q'.2.val) 0).map (combine p)
  have hLHS :
      ((ProbComp.eval (pptSamplePre
        ⟨q, w, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
          encodeModMatrix Hinv, List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0) =
      ((ProbComp.eval (pptSamplePerturbation
        ⟨RowTable.ofMatrix (flattenTrapdoor R), sSq, sGSq, tail, prec, maxTrials⟩)).map
        fun l i => l.getD i.val 0).bind contPPT := by
    simp only [pptSamplePre, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    dsimp only [Function.comp_apply, contPPT]
    rw [samplePreResidual_eq hq (mpToModMatrix A) Hinv u p, PMF.map_comp, PMF.map]
    refine congrArg (PMF.bind _) (funext fun z => congrArg PMF.pure (funext fun i => ?_))
    rw [samplePreCombine_getD R p z i]
    exact congrArg
      (fun v => p.getD i.val 0 + (perturbationLiftMatrix (K := ℤ) (flattenTrapdoor R) *ᵥ v) i)
      (funext fun k : Fin (n * w) => congrArg (z.getD · 0) (Nat.div_add_mod' k.val w).symm)
  have hbind1 := CloseTo.bind hp_close (fun p _ => CloseTo.refl (contPPT p))
  have hbind2 : CloseTo _ (idealPerturbationSamplePre A R Hinv s sG hsG hgap_r u) _ :=
    (CloseTo.bind (CloseTo.refl (idealPerturbationLaw (sSq := s ^ 2) (sGSq := sG ^ 2) (sq_nonneg sG)
      (flattenTrapdoor R) hgap_r)) fun p _ =>
      (closeTo_pptSampleGadgetCoset hq hqw _ sGSq sG hsG hsG_eq tail prec maxTrials
        hεG0 hεG_half hsG1 hηG hprec).map (combine p)).mono (by rw [zero_add])
  rw [hLHS]
  rw [show idealPerturbationLaw (by exact_mod_cast hsGSq) (flattenTrapdoor R) hgap_f =
      idealPerturbationLaw (sq_nonneg sG) (flattenTrapdoor R) hgap_r by simp only [hs_eq, hsG_eq]]
    at hbind1
  game_trans using [hbind1, hbind2, hconv]
  have herr_p := sampleBlockError_nonneg (mbar + n * w) tail prec maxTrials hεp0 hεp_half
  have herr_G := mul_nonneg (Nat.cast_nonneg n)
    (sampleBlockError_nonneg w tail prec maxTrials hεG0 hεG_half)
  change ENNReal.ofReal _ + 0 + ENNReal.ofReal _ + ENNReal.ofReal _ ≤ ENNReal.ofReal _
  rw [add_zero, ← ENNReal.ofReal_add herr_p herr_G, ← ENNReal.ofReal_add (add_nonneg herr_p herr_G)
    (mp12ConvError_nonneg n w hεG0.le hεz0.le)]
  exact le_rfl

/-- Simplified double-gap corollary of `closeTo_pptSamplePre_modCosetGaussian`: whenever
`√5 <= s_G`, `√5 * η_ε(ℤ) <= s_G`, and `2 * s_G² * (1 + s₁(R)²) <= s²` (matching
[MicciancioPeikert2012], customarily Theorem 5.4, with optimal `s = O(s₁(R) · η_ε(ℤ))`), all
perturbation and conditional-smoothing hypotheses are discharged automatically. -/
theorem closeTo_pptSamplePre_modCosetGaussian_of_double_gap {n mbar w q : ℕ}
    (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod q)}
    (hTrap : IsHTagTrapdoorMod q w A R H) (hH : H * Hinv = 1)
    {sSq sGSq : ℚ} {s sG : ℝ} (hs : 0 < s)
    (hs_eq : (sSq : ℝ) = s ^ 2) (hsG_eq : (sGSq : ℝ) = sG ^ 2)
    (hdouble : 2 * (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ (sSq : ℝ))
    (tail prec maxTrials : ℕ) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hδG : (1 + ε) ^ w < 2)
    (hsG1 : Real.sqrt 5 ≤ sG)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ sG)
    {u : Fin n → ZMod q} {t : Fin (mbar + n * w) → ℤ}
    (ht_syn : mpToModMatrix A *ᵥ (Int.cast ∘ t) = u) :
    CloseTo
      ((ProbComp.eval (pptSamplePre
        ⟨q, w, encodeModMatrix (mpToModMatrix A), RowTable.ofMatrix (flattenTrapdoor R),
          encodeModMatrix Hinv, List.ofFn fun i => (u i).val,
          sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0)
      (modCosetGaussian (mpToModMatrix A) s hs t)
      (Real.toNNReal (mp12SamplePreError n mbar w tail prec maxTrials ε ε ε) : ℝ≥0) := by
  have hsG : 0 < sG := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hsG1
  have hsGSq_pos : (0 : ℝ) < (sGSq : ℝ) := by rw [hsG_eq]; positivity
  have hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ) := by
    nlinarith [sq_nonneg (trapdoorSpectralNorm R)]
  have hrp_ge_sG : sG ≤ Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) := by
    rw [← Real.sqrt_sq hsG.le]
    exact Real.sqrt_le_sqrt (by rw [← hsG_eq]; nlinarith [sq_nonneg (trapdoorSpectralNorm R)])
  have hrp_ge_half : s / Real.sqrt 2 ≤
      Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) := by
    have h2 : (s / Real.sqrt 2) ^ 2 ≤
        (sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hs_eq]
      linarith
    exact (Real.le_sqrt (by positivity) (sub_pos.mpr hgap).le).mpr h2
  have h1_le_sqrt5 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_le_sqrt5 : Real.sqrt 2 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  have hrp1 : 1 ≤ Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) :=
    (h1_le_sqrt5.trans hsG1).trans hrp_ge_sG
  have hηp : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) := by
    have hη0 := ZLattice.smoothingParameter_nonneg ZLattice.intLatticeReal ε
    calc ZLattice.smoothingParameter ZLattice.intLatticeReal ε
        = 1 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε := (one_mul _).symm
      _ ≤ Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε :=
          mul_le_mul_of_nonneg_right h1_le_sqrt5 hη0
      _ ≤ sG := hηG
      _ ≤ _ := hrp_ge_sG
  have hηz : s * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      sG * Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) := by
    have hη0 := ZLattice.smoothingParameter_nonneg ZLattice.intLatticeReal ε
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc s * ZLattice.smoothingParameter ZLattice.intLatticeReal ε
        = (Real.sqrt 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε) *
            (s / Real.sqrt 2) := by field_simp
      _ ≤ (Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε) *
            Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsqrt2_le_sqrt5 hη0) hrp_ge_half (by positivity)
            (by positivity)
      _ ≤ sG * Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) :=
          mul_le_mul_of_nonneg_right hηG (Real.sqrt_nonneg _)
  exact closeTo_pptSamplePre_modCosetGaussian hq hqw hTrap hH hs hs_eq hsG_eq
    tail prec maxTrials hprec hε0 hε_half hε0 hε_half hε0 hδG hrp1 hηp hsG1 hηG hηz ht_syn

end PPTSamplePre

/-! ### 2. Direct `DualRegev.GPVTrapdoor` PPT upgrade (`MP12TrapdoorPPT`) and negligibility -/

section DualRegevUpgrade

/-- Certified strict-PPT Micciancio-Peikert trapdoor parameter bundle backed by certified
`IsPPTOn` (`pptTrapGen` + `pptSamplePre`) with zero lookup-table quantization and zero truncation
filter. -/
structure MP12TrapdoorPPT (n mbar w : ℕ) where
  /-- Centered-binomial trapdoor entry bound `η_R`. -/
  trapdoorBound : ℕ
  /-- Extra fair-bit precision for `pptTrapGen` (zero bias at `q = 2 ^ w` for any value). -/
  uniformPrec : ℕ
  /-- Target rational squared Gaussian width `s² > 0`. -/
  sSq : ℚ
  /-- Positivity of `s²`. -/
  sSq_pos : 0 < sSq
  /-- Gadget rational squared Gaussian width `s_G² > 0`. -/
  sGSq : ℚ
  /-- Positivity of `s_G²`. -/
  sGSq_pos : 0 < sGSq
  /-- Unary tail-cutoff multiplier for `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic precision for `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap for `sampleZ`. -/
  maxTrials : ℕ
  /-- Coordinatewise `ℓ_∞` preimage bound for `DualRegev.GPVTrapdoor.SamplesShortPreimages`. -/
  bound : ℕ

/-- Target Gaussian width `s = √sSq > 0` of `P : MP12TrapdoorPPT n mbar w`. -/
@[expose] noncomputable def MP12TrapdoorPPT.width {n mbar w : ℕ}
    (P : MP12TrapdoorPPT n mbar w) : ℝ :=
  Real.sqrt (P.sSq : ℝ)

/-- Positivity of `P.width`. -/
theorem MP12TrapdoorPPT.width_pos {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w) : 0 < P.width :=
  Real.sqrt_pos.mpr (by exact_mod_cast P.sSq_pos)

/-- Exact squaring identity `(P.sSq : ℝ) = P.width ^ 2`. -/
theorem MP12TrapdoorPPT.width_sq {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w) :
    (P.sSq : ℝ) = P.width ^ 2 :=
  (Real.sq_sqrt (by exact_mod_cast P.sSq_pos.le : (0 : ℝ) ≤ (P.sSq : ℝ))).symm

/-- Gadget Gaussian width `s_G = √sGSq > 0` of `P : MP12TrapdoorPPT n mbar w`. -/
@[expose] noncomputable def MP12TrapdoorPPT.gadgetWidth {n mbar w : ℕ}
    (P : MP12TrapdoorPPT n mbar w) : ℝ :=
  Real.sqrt (P.sGSq : ℝ)

/-- Positivity of `P.gadgetWidth`. -/
theorem MP12TrapdoorPPT.gadgetWidth_pos {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w) :
    0 < P.gadgetWidth :=
  Real.sqrt_pos.mpr (by exact_mod_cast P.sGSq_pos)

/-- Exact squaring identity `(P.sGSq : ℝ) = P.gadgetWidth ^ 2`. -/
theorem MP12TrapdoorPPT.gadgetWidth_sq {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w) :
    (P.sGSq : ℝ) = P.gadgetWidth ^ 2 :=
  (Real.sq_sqrt (by exact_mod_cast P.sGSq_pos.le : (0 : ℝ) ≤ (P.sGSq : ℝ))).symm

/-- Certified strict-PPT `DualRegev.GPVTrapdoor` backed directly by `pptTrapGen` and `pptSamplePre`
(zero lookup table, zero rejection truncation). -/
noncomputable def MP12TrapdoorPPT.toDualRegev {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w) :
    DualRegev.GPVTrapdoor n (mbar + n * w) w (GPVMPTrapdoorData n mbar w) where
  trapGen := do
    let out ← pptTrapGen ⟨n, mbar, w, 2 ^ w, P.uniformPrec, P.trapdoorBound,
      encodeModMatrix (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))⟩
    return ((decodeModMatrix (r := n) (c := mbar + n * w) (2 ^ w) out.publicMatrix)ᵀ,
      ⟨decodeModMatrix (2 ^ w) out.baseMatrix, decodeTrapdoorMatrix out.trapdoor⟩)
  samplePre dat u := do
    let A := untaggedMatrix w dat.Abar dat.R
    let x ← pptSamplePre ⟨2 ^ w, w, encodeModMatrix (mpToModMatrix A),
      RowTable.ofMatrix (flattenTrapdoor dat.R),
      encodeModMatrix (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))),
      List.ofFn fun i => (u i).val, P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩
    return fun i => x.getD i.val 0

/-- Unfolding equation for `P.toDualRegev.trapGen`. -/
@[simp, scoped grind =] theorem MP12TrapdoorPPT.toDualRegev_trapGen {n mbar w : ℕ}
    (P : MP12TrapdoorPPT n mbar w) :
    P.toDualRegev.trapGen = do
      let out ← pptTrapGen ⟨n, mbar, w, 2 ^ w, P.uniformPrec, P.trapdoorBound,
        encodeModMatrix (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))⟩
      return ((decodeModMatrix (r := n) (c := mbar + n * w) (2 ^ w) out.publicMatrix)ᵀ,
        ⟨decodeModMatrix (2 ^ w) out.baseMatrix, decodeTrapdoorMatrix out.trapdoor⟩) := by
  rfl

/-- Unfolding equation for `P.toDualRegev.samplePre`. -/
@[simp, scoped grind =] theorem MP12TrapdoorPPT.toDualRegev_samplePre {n mbar w : ℕ}
    (P : MP12TrapdoorPPT n mbar w) (dat : GPVMPTrapdoorData n mbar w) (u : Fin n → ZMod (2 ^ w)) :
    P.toDualRegev.samplePre dat u = do
      let A := untaggedMatrix w dat.Abar dat.R
      let x ← pptSamplePre ⟨2 ^ w, w, encodeModMatrix (mpToModMatrix A),
        RowTable.ofMatrix (flattenTrapdoor dat.R),
        encodeModMatrix (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))),
        List.ofFn fun i => (u i).val, P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩
      return fun i => x.getD i.val 0 := by
  rfl

/-- Two-way support characterization for `P.toDualRegev.trapGen`, allowing external callers to
discharge keypair-support hypotheses without `import all`. -/
theorem MP12TrapdoorPPT.mem_support_toDualRegev_trapGen_iff {n mbar w : ℕ}
    (P : MP12TrapdoorPPT n mbar w)
    (A : _root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)))
    (dat : GPVMPTrapdoorData n mbar w) :
    (A, dat) ∈ (ProbComp.eval P.toDualRegev.trapGen).support ↔
      (∀ j p, (dat.R j p).natAbs ≤ P.trapdoorBound) ∧
        A = gpvMPToDualRegevMatrix (untaggedMatrix w dat.Abar dat.R) := by
  let f : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
        _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ →
      _root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)) × GPVMPTrapdoorData n mbar w :=
    fun p => (gpvMPToDualRegevMatrix p.1, ⟨fun i j => p.1 i (Sum.inl j), p.2⟩)
  let ideal := gpvMPTrapdoorIdeal n mbar w P.trapdoorBound 0 1 one_pos 1 one_pos
  have heval : ProbComp.eval P.toDualRegev.trapGen = ProbComp.eval ideal.trapGen := by
    have h1 : ProbComp.eval P.toDualRegev.trapGen =
        (ProbComp.eval (genTrap n mbar w P.trapdoorBound 1)).map f := by
      rw [← eval_pptTrapGen_two_pow_eq_genTrap n mbar w P.uniformPrec P.trapdoorBound 1,
        PMF.map_comp, toDualRegev_trapGen, ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]
      change (ProbComp.eval (pptTrapGen _)).map _ = _
      refine PMF.map_congr_on_support _ _ _ fun out hout => ?_
      have hmem := (mem_support_pptTrapGen Nat.one_le_two_pow
        (isUnit_one : IsUnit (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))))
        P.uniformPrec P.trapdoorBound hout).2.1
      simp only [Function.comp_apply, f, hmem, taggedMatrixMod_two_pow, taggedMatrix,
        _root_.Matrix.fromCols_apply_inl]
      refine Prod.ext ?_ rfl
      ext c i
      rfl
    have h2 : (ProbComp.eval (genTrap n mbar w P.trapdoorBound 1)).map f =
        ProbComp.eval ideal.trapGen := by
      simp only [ideal, genTrap, gpvMPTrapdoorIdeal_trapGen, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, f, untaggedMatrix, taggedMatrix,
        _root_.Matrix.fromCols_apply_inl]
    exact h1.trans h2
  rw [heval]
  exact mem_support_gpvMPTrapdoorIdeal_trapGen_iff n mbar w P.trapdoorBound 0 1 one_pos
    1 one_pos A dat

private theorem double_gap_of_entry_bound {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w)
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hR : ∀ j p, (R j p).natAbs ≤ P.trapdoorBound) :
    2 * (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ (P.sSq : ℝ) := by
  have hsq := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul] at hsq
  have hsGSq_nn : (0 : ℝ) ≤ (P.sGSq : ℝ) := by exact_mod_cast P.sGSq_pos.le
  calc 2 * (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)
      ≤ 2 * (P.sGSq : ℝ) *
          (1 + (mbar : ℝ) * ((n : ℝ) * (w : ℝ)) * (P.trapdoorBound : ℝ) ^ 2) := by gcongr
    _ = 2 * (P.sGSq : ℝ) *
          (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) := by ring
    _ ≤ (P.sSq : ℝ) := hdouble

/-- Unconditional `DualRegev.GPVTrapdoor.SamplesShortPreimages` for `MP12TrapdoorPPT.toDualRegev`
(zero truncation filter). -/
theorem MP12TrapdoorPPT.samplesShortPreimages {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w)
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (hbound : P.width * Real.sqrt (mbar + n * w : ℕ) *
        ((P.tail : ℝ) + 3 / P.gadgetWidth) +
        Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) *
          Real.sqrt (n * w : ℕ) * ((P.tail : ℝ) * P.gadgetWidth + 3 * Real.sqrt 5) ≤
        (P.bound : ℝ)) :
    P.toDualRegev.SamplesShortPreimages P.bound := by
  rintro ⟨A, ⟨Abar, R⟩⟩ hkeys u e he
  obtain ⟨hR, rfl⟩ := (P.mem_support_toDualRegev_trapGen_iff A ⟨Abar, R⟩).mp hkeys
  supp_cases he [MP12TrapdoorPPT.toDualRegev] with ⟨x, hx, rfl⟩
  have hTrap : IsHTagTrapdoorMod (2 ^ w) w (untaggedMatrix w Abar R) R 1 := by
    rw [untaggedMatrix, ← taggedMatrixMod_two_pow]
    exact isHTagTrapdoorMod_taggedMatrixMod (2 ^ w) w Abar R isUnit_one
  have hsyn := (mem_support_pptSamplePre_syndrome Nat.one_le_two_pow le_rfl hTrap (mul_one _) u
    P.sSq P.sGSq P.tail P.prec P.maxTrials hx).2
  have hcast : DualRegev.castVector w (fun i => x.getD i.val 0) ᵥ*
      gpvMPToDualRegevMatrix (untaggedMatrix w Abar R) = u := by
    rw [← hsyn]
    funext i
    simp only [_root_.Matrix.vecMul, _root_.Matrix.mulVec, dotProduct, gpvMPToDualRegevMatrix,
      mpToModMatrix, DualRegev.castVector, Function.comp_apply, mul_comm]
  refine ⟨hcast, fun i => ?_⟩
  have hdR := double_gap_of_entry_bound P hdouble hR
  have hgapR : (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (P.sSq : ℝ) := by
    cast_nlinarith [P.sGSq_pos, sq_nonneg (trapdoorSpectralNorm R)]
  have hrp_ge : P.gadgetWidth ≤
      Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) := by
    rw [← Real.sqrt_sq P.gadgetWidth_pos.le]
    exact Real.sqrt_le_sqrt
      (by rw [← P.gadgetWidth_sq]; nlinarith [sq_nonneg (trapdoorSpectralNorm R)])
  have hsqR := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul] at hsqR
  have hboundR : P.width * Real.sqrt (mbar + n * w : ℕ) *
      ((P.tail : ℝ) +
        3 / Real.sqrt ((P.sSq : ℝ) - (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
      Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (n * w : ℕ) *
        ((P.tail : ℝ) * P.gadgetWidth + 3 * Real.sqrt 5) ≤ (P.bound : ℝ) := by
    have hdiv_le := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) P.gadgetWidth_pos hrp_ge
    have hsq_le : Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) ≤
        Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hw_nn := P.width_pos.le
    have hg_nn := P.gadgetWidth_pos.le
    exact (by gcongr : _ ≤ P.width * Real.sqrt (mbar + n * w : ℕ) *
        ((P.tail : ℝ) + 3 / P.gadgetWidth) +
        Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) *
          Real.sqrt (n * w : ℕ) * ((P.tail : ℝ) * P.gadgetWidth + 3 * Real.sqrt 5)).trans hbound
  exact mem_support_pptSamplePre_natAbs_le Nat.one_le_two_pow le_rfl (untaggedMatrix w Abar R) R 1 u
    P.width_pos P.gadgetWidth_pos P.width_sq P.gadgetWidth_sq hgapR P.tail P.prec
    P.maxTrials P.bound hboundR hx i

/-- Concrete `CloseTo` closeness of `MP12TrapdoorPPT.toDualRegev.samplePre` to `gpvCosetGaussian`.
-/
theorem MP12TrapdoorPPT.closeTo_samplePre {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w)
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (hprec : 8 * (2 * P.tail + 6) ≤ 2 ^ P.prec)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hδG : (1 + ε) ^ w < 2)
    (hsG1 : Real.sqrt 5 ≤ P.gadgetWidth)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ P.gadgetWidth)
    {A : _root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))}
    {Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))}
    {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hkeys : (A, ⟨Abar, R⟩) ∈ (ProbComp.eval P.toDualRegev.trapGen).support)
    (u : Fin n → ZMod (2 ^ w)) :
    let t := gpvMPInvertSyndrome (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
    CloseTo (ProbComp.eval (P.toDualRegev.samplePre ⟨Abar, R⟩ u))
      (gpvCosetGaussian A P.width P.width_pos t)
      (Real.toNNReal (mp12SamplePreError n mbar w P.tail P.prec P.maxTrials ε ε ε) : ℝ≥0) := by
  intro t
  obtain ⟨hR, rfl⟩ := (P.mem_support_toDualRegev_trapGen_iff A ⟨Abar, R⟩).mp hkeys
  have hTrap : IsHTagTrapdoorMod (2 ^ w) w (untaggedMatrix w Abar R) R 1 := by
    rw [untaggedMatrix, ← taggedMatrixMod_two_pow]
    exact isHTagTrapdoorMod_taggedMatrixMod (2 ^ w) w Abar R isUnit_one
  have ht_syn : mpToModMatrix (untaggedMatrix w Abar R) *ᵥ (Int.cast ∘ t) = u := by
    have h0 := gpvCastVector_mpInvertSyndrome_vecMul Abar R (mul_one _) u
    rw [← h0]
    funext i
    simp only [_root_.Matrix.mulVec, _root_.Matrix.vecMul, dotProduct, mpToModMatrix,
      gpvMPToDualRegevMatrix, DualRegev.castVector, Function.comp_apply, mul_comm, untaggedMatrix,
      t]
  have hclose := closeTo_pptSamplePre_modCosetGaussian_of_double_gap Nat.one_le_two_pow le_rfl
    hTrap (mul_one _) P.width_pos P.width_sq P.gadgetWidth_sq
    (double_gap_of_entry_bound P hdouble hR) P.tail P.prec P.maxTrials hprec hε0 hε_half hδG
    hsG1 hηG ht_syn
  rw [modCosetGaussian_two_pow] at hclose
  simpa only [MP12TrapdoorPPT.toDualRegev_samplePre, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, Function.comp_def] using hclose

/-- **Unified soundness of `MP12TrapdoorPPT`** (backed by `@[program_certificate]`
`isPPTOn_pptTrapGen` and `isPPTOn_pptSamplePre`): simultaneously establishes:
1. Public-matrix regularity within `lhlBound n mbar w` of exact uniform on `DualRegev` matrices;
2. Unconditional `P.toDualRegev.SamplesShortPreimages P.bound` (zero truncation filter);
3. Concrete `CloseTo` closeness of every supported preimage sampler `P.toDualRegev.samplePre dat u`
   to `gpvCosetGaussian A P.width P.width_pos t` within `Real.toNNReal (mp12SamplePreError ...)`.
-/
theorem MP12TrapdoorPPT.unified_soundness {n mbar w : ℕ} (P : MP12TrapdoorPPT n mbar w)
    (hη : 1 ≤ P.trapdoorBound)
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (hprec : 8 * (2 * P.tail + 6) ≤ 2 ^ P.prec)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hδG : (1 + ε) ^ w < 2)
    (hsG1 : Real.sqrt 5 ≤ P.gadgetWidth)
    (hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ P.gadgetWidth)
    (hbound : P.width * Real.sqrt (mbar + n * w : ℕ) *
        ((P.tail : ℝ) + 3 / P.gadgetWidth) +
        Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (P.trapdoorBound : ℝ) ^ 2) *
          Real.sqrt (n * w : ℕ) * ((P.tail : ℝ) * P.gadgetWidth + 3 * Real.sqrt 5) ≤
        (P.bound : ℝ)) :
    CloseTo ((ProbComp.eval P.toDualRegev.trapGen).map Prod.fst)
        (PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))))
        (lhlBound n mbar w) ∧
      P.toDualRegev.SamplesShortPreimages P.bound ∧
      ∀ {A : _root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))}
        {Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))}
        {R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ},
        (A, ⟨Abar, R⟩) ∈ (ProbComp.eval P.toDualRegev.trapGen).support →
        ∀ u : Fin n → ZMod (2 ^ w),
          let t := gpvMPInvertSyndrome (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
          CloseTo (ProbComp.eval (P.toDualRegev.samplePre ⟨Abar, R⟩ u))
            (gpvCosetGaussian A P.width P.width_pos t)
            (Real.toNNReal (mp12SamplePreError n mbar w P.tail P.prec P.maxTrials ε ε ε) :
              ℝ≥0) := by
  have hreg : CloseTo ((ProbComp.eval P.toDualRegev.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
    have h := closeTo_pptTrapGen_two_pow_publicMatrix_uniform (n := n) (mbar := mbar) (w := w)
      (uniformPrec := P.uniformPrec) hη (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    convert h using 1
    simp only [MP12TrapdoorPPT.toDualRegev_trapGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  exact ⟨hreg, P.samplesShortPreimages hdouble hbound,
    fun hkeys u => P.closeTo_samplePre hdouble hprec hε0 hε_half hδG hsG1 hηG hkeys u⟩

private theorem sampleDOneDimErr_le_linear {tail prec maxTrials κ : ℕ}
    (hκ1 : 1 ≤ κ) (ht : κ ≤ tail ^ 2) (hprec : κ ≤ prec)
    (hmax : 16 * (2 * tail + 6) * κ ≤ maxTrials) :
    sampleDOneDimErr tail prec maxTrials ((1 / 2 : ℝ) ^ κ) ≤
      (8 * (tail : ℝ) + 31) * (1 / 2 : ℝ) ^ κ := by
  set ε : ℝ := (1 / 2 : ℝ) ^ κ
  have hε0 : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hκ1).trans_eq (pow_one _)
  set D : ℝ := 16 * (2 * (tail : ℝ) + 6)
  have hD_ge1 : (1 : ℝ) ≤ D := by
    dsimp only [D]
    linarith [Nat.cast_nonneg (α := ℝ) tail]
  have hmax_r : D * (κ : ℝ) ≤ (maxTrials : ℝ) := by
    dsimp only [D]
    exact_mod_cast hmax
  have htrial_le : (1 - 1 / D) ^ maxTrials ≤ ε :=
    (Real.one_sub_pow_le_exp (div_le_one_of_le₀ hD_ge1 (by positivity)) (by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith)).trans (Real.exp_le_half_pow κ le_rfl)
  have hexp_le : Real.exp (-Real.pi * (tail : ℝ) ^ 2) ≤ ε :=
    Real.exp_le_half_pow κ (by cast_nlinarith [Real.two_le_pi])
  unfold sampleDOneDimErr
  have h2 : (8 * (tail : ℝ) + 24) / (2 : ℝ) ^ prec ≤ (8 * (tail : ℝ) + 24) * ε := by
    have hpow : (1 : ℝ) / (2 : ℝ) ^ prec ≤ ε := by
      rw [← one_div_pow]
      exact pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hprec
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have h3 : (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (tail : ℝ) ^ 2)) ≤ 6 * ε := by
    have hrat : (1 + ε) / (1 - ε) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hprod := mul_le_mul hrat
      (show 2 * Real.exp (-Real.pi * (tail : ℝ) ^ 2) ≤ 2 * ε by linarith)
      (by positivity) (by norm_num)
    linarith
  linarith

private theorem mp12ConvError_le_linear {n w : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) :
    mp12ConvError n w ε ε ≤ 8 * ((n * w : ℕ) : ℝ) * ε := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mp12ConvError]
  set δG := (1 + ε) ^ w - 1
  set δz := (1 + ε) ^ (n * w) - 1
  have hδG0 : 0 ≤ δG := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hδz0 : 0 ≤ δz := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have habs {δ : ℝ} (hδ : 0 ≤ δ) : |(1 - δ) / (1 + δ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + δ), div_le_one (by linarith : 0 < 1 + δ), abs_le]
    constructor <;> linarith
  have hpow_abs : |((1 - δG) / (1 + δG)) ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (habs hδG0)
  by_cases hsmall : ((n * w : ℕ) : ℝ) * ε ≤ 1 / 4
  · have hw_le : (w : ℝ) ≤ ((n * w : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left w (Nat.pos_of_ne_zero hn)
    have hδG_le : δG ≤ 2 * (w : ℝ) * ε := by
      linarith [Cslib.one_add_pow_le_one_add_two_mul hε0 (N := w) (by nlinarith)]
    have hδz_le : δz ≤ 2 * ((n * w : ℕ) : ℝ) * ε := by
      linarith [Cslib.one_add_pow_le_one_add_two_mul hε0 (N := n * w) (by linarith)]
    have hsplit : mp12ConvError n w ε ε =
        (1 - ((1 - δG) / (1 + δG)) ^ n) +
          ((1 - δG) / (1 + δG)) ^ n * (1 - (1 - δz) / (1 + δz)) := by
      simp only [mp12ConvError, δG, δz]
      ring
    have h1 := Cslib.one_sub_div_pow_le hδG0 n
    have h2 : 1 - (1 - δz) / (1 + δz) ≤ 2 * δz := by
      simpa using Cslib.one_sub_div_pow_le hδz0 1
    have h2' : 0 ≤ 1 - (1 - δz) / (1 + δz) :=
      sub_nonneg.mpr (abs_le.mp (habs hδz0)).2
    have hprod : ((1 - δG) / (1 + δG)) ^ n * (1 - (1 - δz) / (1 + δz)) ≤ 2 * δz := by
      nlinarith [(abs_le.mp hpow_abs).2]
    have hmul : 2 * (n : ℝ) * δG ≤ 4 * ((n * w : ℕ) : ℝ) * ε := by
      cast_nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  · have hprod_abs : |((1 - δG) / (1 + δG)) ^ n * ((1 - δz) / (1 + δz))| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hpow_abs (abs_nonneg _)).trans (by linarith [habs hδz0])
    change 1 - ((1 - δG) / (1 + δG)) ^ n * ((1 - δz) / (1 + δz)) ≤ _
    linarith [(abs_le.mp hprod_abs).1]

/-- Unconditional linear-in-`2^(-κ)` upper bound on `mp12SamplePreError` for all `1 <= κ`. -/
theorem mp12SamplePreError_le_linear {n mbar w tail prec maxTrials κ : ℕ}
    (hκ1 : 1 ≤ κ) (ht : κ ≤ tail ^ 2) (hprec : κ ≤ prec)
    (hmax : 16 * (2 * tail + 6) * κ ≤ maxTrials) :
    mp12SamplePreError n mbar w tail prec maxTrials
        ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ) ≤
      (((mbar + n * w + 1) * (16 * tail + 74) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ κ := by
  set ε : ℝ := (1 / 2 : ℝ) ^ κ
  have hε0 : 0 < ε := by positivity
  have hstep_le := sampleDOneDimErr_le_linear hκ1 ht hprec hmax
  have hconv_le := mp12ConvError_le_linear (n := n) (w := w) hε0.le
  have hp_rat := Cslib.one_sub_div_pow_le hε0.le (mbar + n * w)
  have hG_rat := Cslib.one_sub_div_pow_le hε0.le w
  have hm1 : ((mbar + n * w : ℕ) : ℝ) * sampleDOneDimErr tail prec maxTrials ε ≤
      ((mbar + n * w : ℕ) : ℝ) * ((8 * (tail : ℝ) + 31) * ε) :=
    mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg _)
  have hm2 : (n : ℝ) * ((w : ℝ) * sampleDOneDimErr tail prec maxTrials ε +
      (1 - ((1 - ε) / (1 + ε)) ^ w)) ≤
      (n : ℝ) * ((w : ℝ) * ((8 * (tail : ℝ) + 31) * ε) + 2 * (w : ℝ) * ε) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg _))
      hG_rat) (Nat.cast_nonneg _)
  unfold mp12SamplePreError
  have hdiff : ((mbar : ℝ) + (n : ℝ) * (w : ℝ) + 1) * (16 * (tail : ℝ) + 74) * ε -
      (((mbar : ℝ) + (n : ℝ) * (w : ℝ)) * ((8 * (tail : ℝ) + 31) * ε) +
        2 * ((mbar : ℝ) + (n : ℝ) * (w : ℝ)) * ε +
        (n : ℝ) * ((w : ℝ) * ((8 * (tail : ℝ) + 31) * ε) + 2 * (w : ℝ) * ε) +
        8 * ((n : ℝ) * (w : ℝ)) * ε) =
      ((8 * (tail : ℝ) + 41) * (mbar : ℝ) + (16 * (tail : ℝ) + 74)) * ε := by ring
  have hpos : 0 ≤ ((8 * (tail : ℝ) + 41) * (mbar : ℝ) + (16 * (tail : ℝ) + 74)) * ε := by
    positivity
  cast_linarith

/-- **Asymptotic negligibility of `mp12SamplePreError`**: for any polynomially bounded dimensions
`(n κ, mbar κ, w κ)` and polynomial `tail κ` satisfying `κ <= tail κ ^ 2`, `κ <= prec κ`, and
`16 * (2 * tail κ + 6) * κ <= maxTrials κ` with `ε κ = (1 / 2) ^ κ`, the total preimage-sampling TV
distance `mp12SamplePreError` is `Negligible` in `κ`. -/
theorem negligible_mp12SamplePreError {n mbar w tail prec maxTrials : ℕ → ℕ}
    (hn : PolynomiallyBounded n) (hmbar : PolynomiallyBounded mbar)
    (hw : PolynomiallyBounded w) (htail : PolynomiallyBounded tail)
    (ht_ge : ∀ᶠ κ in Filter.atTop, κ ≤ tail κ ^ 2)
    (hprec_ge : ∀ᶠ κ in Filter.atTop, κ ≤ prec κ)
    (hmax_ge : ∀ᶠ κ in Filter.atTop, 16 * (2 * tail κ + 6) * κ ≤ maxTrials κ) :
    Negligible fun κ =>
      Real.toNNReal
        (mp12SamplePreError (n κ) (mbar κ) (w κ) (tail κ) (prec κ) (maxTrials κ)
          ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ)) := by
  have hev : ∀ᶠ κ in Filter.atTop,
      (Real.toNNReal
          (mp12SamplePreError (n κ) (mbar κ) (w κ) (tail κ) (prec κ) (maxTrials κ)
            ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ) ((1 / 2 : ℝ) ^ κ)) : ℝ) ≤
        (((mbar κ + n κ * w κ + 1) * (16 * tail κ + 74) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ κ := by
    filter_upwards [Filter.eventually_ge_atTop 1, ht_ge, hprec_ge, hmax_ge] with κ hκ1 htκ hpκ hmκ
    rw [Real.coe_toNNReal']
    exact max_le (mp12SamplePreError_le_linear hκ1 htκ hpκ hmκ) (by positivity)
  negligible eventually hev

end DualRegevUpgrade

end Cslib.Crypto.LWE.Trapdoor
