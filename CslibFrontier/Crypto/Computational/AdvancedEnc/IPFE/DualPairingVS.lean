/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualPairingAlgebra
public import CslibFrontier.Crypto.Computational.Pairing.SubExpMDDH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# `k = 1` Dual Pairing Vector Space Orthogonal-Shift Indistinguishability

Provides the uniform strict-PPT orthogonal-shift reduction sampler (`dpvsShiftStepComp`) and
concrete circuit indistinguishability theorems in both source groups
(`circuitIndistinguishableAt_dpvsIdealView_shift_left` and
`circuitIndistinguishableAt_dpvsIdealView_shift_right`) from `SingleSecretMultiDDH`, built on
`DualPairingAlgebra.lean` and `DualBasisSample.lean`.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.DPVSShiftInput`,
  `Cslib.Crypto.AdvancedEnc.IPFE.encDPVSShiftInput`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsShiftPrefix`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsEncodeShiftLeft`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsEncodeShiftRight`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsShiftStepComp`:
  structured shift-reduction inputs, hard-wired prefix encoding, and uniform strict-PPT reduction
  sampler.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.isPPTOn_dpvsShiftStepComp`: uniform strict-PPT certificate for
  `dpvsShiftStepComp`.
* `Cslib.Crypto.AdvancedEnc.IPFE.length_dpvsShiftPrefix_le`: uniform polynomial bit-length bound on
  the hard-wired prefix `dpvsShiftPrefix`.
* `Cslib.Crypto.AdvancedEnc.IPFE.circuitIndistinguishableAt_dpvsIdealView_shift_left`,
  `Cslib.Crypto.AdvancedEnc.IPFE.circuitIndistinguishableAt_dpvsIdealView_shift_right`:
  concrete circuit orthogonal-shift indistinguishability in both source groups from
  `SingleSecretMultiDDH`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; dual pairing vector space and function-hiding IPFE
  background).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Builds on in-repo `cslib-frontier` foundations
  (https://github.com/cslib-community/cslib-frontier, commit
  `9b99f55d34c2c21db2bed0531f4c37d5aced45f1`, Apache-2.0).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

/-! ### Orthogonal-shift PPT reduction sampler and concrete circuit indistinguishability -/

/-- Structured input to the uniform strict-PPT DPVS orthogonal-shift reduction sampler
`dpvsShiftStepComp`. Keeping `ddhChallenge` as the final field allows zero-cost prefix hard-wiring
via `CircuitIndistinguishableAt.bind_map_append`. -/
structure DPVSShiftInput (F : PrimeOrderGroupFamily) where
  /-- Ambient basis dimension `N` (unary). -/
  dim : ℕ
  /-- Left randomness coordinate index `rIdx` (unary). -/
  rIdx : ℕ
  /-- Right randomness coordinate index `sIdx` (unary). -/
  sIdx : ℕ
  /-- Orthogonal shift vector `δ` of length `dim`. -/
  shiftVec : List ℕ
  /-- Left unmasked vectors `U` (each of length `dim`). -/
  leftVecs : List (List ℕ)
  /-- Right unmasked vectors `V` (each of length `dim`). -/
  rightVecs : List (List ℕ)
  /-- Single-secret Multi-DDH challenge in `F`. -/
  ddhChallenge : F.SingleSecretMultiDDHInput

/-- Framed binary encoding of `DPVSShiftInput F` with `ddhChallenge` last. -/
enc_structure encDPVSShiftInput (F : PrimeOrderGroupFamily) : DPVSShiftInput F where
  dim : encUnary,
  rIdx : encUnary,
  sIdx : encUnary,
  shiftVec : (encList encNat),
  leftVecs : encMatNat,
  rightVecs : encMatNat,
  ddhChallenge : F.encSingleSecretMultiDDHInput

/-- Deterministic encoding of one left-side vector in `dpvsShiftStepComp`: given basis `BMat`,
precomputed `bRCol = B *ᵥ e_{rIdx}` and `bShift = B *ᵥ δ`, vector `u`, and challenge pair
`(rElem, wElem)`, computes `[B *ᵥ (u_0 + r • e_{rIdx} + w • δ)]₀`. -/
@[expose] def dpvsEncodeShiftLeft (F : PrimeOrderGroupFamily) (d : F.Desc) (rIdx : ℕ)
    (BMat : List (List ℕ)) (bRCol bShift u : List ℕ) (rElem wElem : List Bool) : List (List Bool) :=
  let u0 := u.set rIdx 0
  let bu := matVecMulMod (F.order d) BMat u0
  let gWord := F.encode d (F.generator d)
  ((bu.zip bRCol).zip bShift).map fun ((bui, bri), bsi) =>
    F.add (d, F.add (d, F.smul (d, bui, gWord), F.smul (d, bri, rElem)),
      F.smul (d, bsi, wElem))

/-- Deterministic encoding of one right-side vector in `dpvsShiftStepComp`: zero-pads/truncates
`v` to `BStarMat.length`, replaces coordinate `sIdx` with `sv`, multiplies by `BStarMat`, and
encodes in `C`. -/
@[expose] def dpvsEncodeShiftRight (F : PrimeOrderGroupFamily) (C : F.Companion) (d : F.Desc)
    (sIdx : ℕ) (BStarMat : List (List ℕ)) (v : List ℕ) (sv : ℕ) : List (List Bool) :=
  let v' := (padZero BStarMat.length v).set sIdx sv
  let bv := matVecMulMod (F.order d) BStarMat v'
  let gWord := C.encode d (C.generator d)
  bv.map fun c => C.smul (d, c, gWord)

/-- Uniform strict-PPT reduction sampler embedding a `SingleSecretMultiDDHInput` challenge into
a `DPVSView F` along shift direction `shiftVec` at randomness slot `rIdx`. -/
@[expose] noncomputable def dpvsShiftStepComp (F : PrimeOrderGroupFamily) (C : F.Companion)
    (input : DPVSShiftInput F) : ProbComp (DPVSView F) := do
  let ch := input.ddhChallenge
  let d := ch.groupParameters
  let (BMat, BStarMat) ← sampleDualBasis F ch.secParam input.dim d
  let sVals ← OracleComp.replicate input.rightVecs.length (F.sampleExp ch.secParam d)
  let bRCol := BMat.map fun row => row.getD input.rIdx 0
  let bShift := matVecMulMod (F.order d) BMat input.shiftVec
  let leftWords := (input.leftVecs.zip ch.pairs).map fun (u, (rElem, wElem)) =>
    dpvsEncodeShiftLeft F d input.rIdx BMat bRCol bShift u
      (F.encode d rElem) (F.encode d wElem)
  let rightWords := (input.rightVecs.zip sVals).map fun (v, sv) =>
    dpvsEncodeShiftRight F C d input.sIdx BStarMat v sv
  return ⟨d, leftWords, rightWords⟩

private theorem computableInPolyTime_dpvsEncodeShiftLeft (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun ⟨⟨⟨d, rIdx⟩, ⟨BMat, colR, colS⟩⟩, ⟨u, w₁, w₂⟩⟩ =>
        dpvsEncodeShiftLeft F d rIdx BMat colR colS u w₁ w₂)
      (encProd (encProd (encProd F.encDesc encUnary)
          (encProd encMatNat (encProd (encList encNat) (encList encNat))))
        (encProd (encList encNat) (encProd encBits encBits)))
      encElemVec := by
  have hstep : ComputableInPolyTime
      (fun q : (F.Desc × List Bool × List Bool) × ((ℕ × ℕ) × ℕ) =>
        F.add (q.1.1, F.add (q.1.1,
          F.smul (q.1.1, q.2.1.1, F.encode q.1.1 (F.generator q.1.1)),
          F.smul (q.1.1, q.2.1.2, q.1.2.1)), F.smul (q.1.1, q.2.2, q.1.2.2)))
      (encProd (encProd F.encDesc (encProd encBits encBits))
        (encProd (encProd encNat encNat) encNat)) encBits := by polytime
  unfold dpvsEncodeShiftLeft
  refine ComputableInPolyTime.mapWith hstep
    (encIn := encProd (encProd (encProd F.encDesc encUnary)
      (encProd encMatNat (encProd (encList encNat) (encList encNat))))
      (encProd (encList encNat) (encProd encBits encBits)))
    (par := fun ⟨⟨⟨d, _⟩, _⟩, ⟨_, w₁, w₂⟩⟩ => (d, w₁, w₂))
    (list := fun ⟨⟨⟨d, rIdx⟩, ⟨BMat, colR, colS⟩⟩, ⟨u, _, _⟩⟩ =>
      ((matVecMulMod (F.order d) BMat (u.set rIdx 0)).zip colR).zip colS)
    (by polytime) (by polytime)

private theorem computableInPolyTime_dpvsEncodeShiftRight (F : PrimeOrderGroupFamily)
    (C : F.Companion) :
    ComputableInPolyTime
      (fun ⟨⟨⟨d, sIdx⟩, BStarMat⟩, ⟨v, t⟩⟩ => dpvsEncodeShiftRight F C d sIdx BStarMat v t)
      (encProd (encProd (encProd F.encDesc encUnary) encMatNat) (encProd (encList encNat) encNat))
      encElemVec := by
  have _ : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List (List ℕ)) × (List ℕ × ℕ) => q.1.2.length)
      (encProd (encProd (encProd F.encDesc encUnary) encMatNat) (encProd (encList encNat) encNat))
      encUnary :=
    ComputableInPolyTime.length_list' (encA := encList encNat) (by polytime)
  unfold dpvsEncodeShiftRight
  exact ComputableInPolyTime.mapWith
    (by realize_ppt : ComputableInPolyTime
      (fun q : F.Desc × ℕ => C.smul (q.1, q.2, C.encode q.1 (C.generator q.1)))
      (encProd F.encDesc encNat) encBits)
    (by polytime) (by polytime)

private theorem computableInPolyTime_dpvsShiftStepPost (F : PrimeOrderGroupFamily)
    (C : F.Companion) :
    ComputableInPolyTime
      (fun m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ) =>
        let x := m.1
        let d := x.ddhChallenge.groupParameters
        let BMat := m.2.1.1
        let BStarMat := m.2.1.2
        let bRCol := BMat.map fun row => row.getD x.rIdx 0
        let bShift := matVecMulMod (F.order d) BMat x.shiftVec
        let leftWords := (x.leftVecs.zip (x.ddhChallenge.pairs.map fun q =>
            (F.encode d q.1, F.encode d q.2))).map fun p =>
          dpvsEncodeShiftLeft F d x.rIdx BMat bRCol bShift p.1 p.2.1 p.2.2
        let rightWords := (x.rightVecs.zip m.2.2).map fun p =>
          dpvsEncodeShiftRight F C d x.sIdx BStarMat p.1 p.2
        (⟨d, leftWords, rightWords⟩ : DPVSView F))
      (encProd (encDPVSShiftInput F) (encProd (encProd encMatNat encMatNat) (encList encNat)))
      (encDPVSView F) := by
  let encMid := encProd (encDPVSShiftInput F)
    (encProd (encProd encMatNat encMatNat) (encList encNat))
  have _ : ComputableInPolyTime
      (fun m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ) =>
        m.1.ddhChallenge.pairs.map fun q =>
          (F.encode m.1.ddhChallenge.groupParameters q.1,
            F.encode m.1.ddhChallenge.groupParameters q.2))
      encMid (encList (encProd encBits encBits)) :=
    (F.encSingleSecretMultiDDHInput_pairs_polyTime (by polytime)).of_enc_eq fun m =>
      (F.encList_encCarrierPair _ _).symm
  have _ : ComputableInPolyTime
      (fun m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ) =>
        m.2.1.1.map fun row => row.getD m.1.rIdx 0) encMid (encList encNat) :=
    ComputableInPolyTime.mapWith
      (by polytime : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD p.1 0)
        (encProd encUnary (encList encNat)) encNat)
      (by polytime) (by polytime)
  have hLeft := ComputableInPolyTime.mapWith (encIn := encMid)
    (computableInPolyTime_dpvsEncodeShiftLeft F)
    (par := fun (m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ)) =>
      ((m.1.ddhChallenge.groupParameters, m.1.rIdx),
        (m.2.1.1, m.2.1.1.map fun row => row.getD m.1.rIdx 0,
          matVecMulMod (F.order m.1.ddhChallenge.groupParameters) m.2.1.1 m.1.shiftVec)))
    (list := fun (m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ)) =>
      m.1.leftVecs.zip (m.1.ddhChallenge.pairs.map fun q =>
        (F.encode m.1.ddhChallenge.groupParameters q.1,
          F.encode m.1.ddhChallenge.groupParameters q.2)))
    (by polytime) (by polytime)
  have hRight := ComputableInPolyTime.mapWith (encIn := encMid)
    (computableInPolyTime_dpvsEncodeShiftRight F C)
    (par := fun (m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ)) =>
      ((m.1.ddhChallenge.groupParameters, m.1.sIdx), m.2.1.2))
    (list := fun (m : DPVSShiftInput F × ((List (List ℕ) × List (List ℕ)) × List ℕ)) =>
      m.1.rightVecs.zip m.2.2)
    (by polytime) (by polytime)
  exact encDPVSView_mk_polyTime F (by polytime) hLeft hRight

/-- `dpvsShiftStepComp` is uniform strict PPT with zero hypotheses. -/
theorem isPPTOn_dpvsShiftStepComp (F : PrimeOrderGroupFamily) (C : F.Companion) :
    IsPPTOn (encDPVSShiftInput F) (encDPVSView F) (dpvsShiftStepComp F C) := by
  let encIn := encDPVSShiftInput F
  let encMid := encProd encIn (encProd (encProd encMatNat encMatNat) (encList encNat))
  have hsamp : IsPPTOn encIn encMid fun x => do
      let Bpair ← sampleDualBasis F x.ddhChallenge.secParam x.dim x.ddhChallenge.groupParameters
      let sVals ← OracleComp.replicate x.rightVecs.length
        (F.sampleExp x.ddhChallenge.secParam x.ddhChallenge.groupParameters)
      return (x, (Bpair, sVals)) := by
    have _ := isPPTOn_sampleDualBasis F (encIn := encIn)
      (n := fun x => x.ddhChallenge.secParam) (N := fun x => x.dim)
      (d := fun x => x.ddhChallenge.groupParameters) (by polytime) (by polytime) (by polytime)
    have _ := (F.isPPTOn_sampleExp (encIn := encProd encIn (encProd encMatNat encMatNat))
      (n := fun p => p.1.ddhChallenge.secParam)
      (d := fun p => p.1.ddhChallenge.groupParameters) (by polytime) (by polytime)).replicate
      (count := fun p => p.1.rightVecs.length) (by polytime)
    realize_ppt
  refine (hsamp.map (computableInPolyTime_dpvsShiftStepPost F C)).congr fun x => ?_
  simp only [dpvsShiftStepComp, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map_bind, PMF.pure_map, List.zip_map_right, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq]

private theorem toZModVec_set_zero {q N : ℕ} (u : List ℕ) (idx : Fin N) :
    toZModVec q N (u.set idx.val 0) = Function.update (toZModVec q N u) idx 0 := by
  funext i
  simp only [toZModVec_apply, Function.update_apply, List.getD_eq_getElem?_getD]
  by_cases h : i = idx
  · subst h
    by_cases hlt : i.val < u.length
    · rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_set_self (by simp [hlt])]
      simp
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      simp
  · rw [List.getElem?_set_ne (fun heq => h (Fin.ext heq.symm))]
    simp [h]

private theorem toZModVec_padZero_set {q N : ℕ} (v : List ℕ) (idx : Fin N) (a : ℕ) :
    toZModVec q N ((padZero N v).set idx.val a) =
      Function.update (toZModVec q N v) idx (a : ZMod q) := by
  funext i
  simp only [toZModVec_apply, Function.update_apply, List.getD_eq_getElem?_getD]
  by_cases h : i = idx
  · subst h
    rw [List.getElem?_eq_getElem (by simp), List.getElem_set_self (by simp)]
    simp
  · rw [List.getElem?_set_ne (fun heq => h (Fin.ext heq.symm)),
      List.getElem?_eq_getElem (by simp), Option.getD_some, getElem_padZero,
      List.getD_eq_getElem?_getD]
    simp [h]

private theorem dpvsEncodeShiftLeft_ofZModMat (F : PrimeOrderGroupFamily) (d : F.Desc) {N : ℕ}
    (rIdx : Fin N) (B : GL (Fin N) (ZMod (F.order d)))
    (δ u : List ℕ) (r w : ZMod (F.order d)) :
    dpvsEncodeShiftLeft F d rIdx.val (ofZModMat B.val)
        ((ofZModMat B.val).map fun row => row.getD rIdx.val 0)
        (matVecMulMod (F.order d) (ofZModMat B.val) δ) u
        (F.encode d (r • F.generator d)) (F.encode d (w • F.generator d)) =
      List.ofFn fun k : Fin N =>
        F.encode d ((B.val *ᵥ
          (Function.update (toZModVec (F.order d) N u) rIdx r +
            w • toZModVec (F.order d) N δ)) k • F.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hbR : ((ofZModMat B.val).map fun row => row.getD rIdx.val 0) =
      List.ofFn fun k : Fin N => (B.val k rIdx).val :=
    List.ext_getElem (by simp [ofZModMat]) fun k hk _ => by
      simp only [List.length_map, ofZModMat, List.length_ofFn] at hk
      simp [ofZModMat, List.getD_eq_getElem?_getD, rIdx.isLt]
  unfold dpvsEncodeShiftLeft
  dsimp only
  rw [matVecMulMod_ofZModMat _ _, matVecMulMod_ofZModMat _ _, toZModVec_set_zero, hbR]
  refine List.ext_getElem (by simp [zmodVecToNatList]) fun k hk _ => ?_
  simp only [List.length_map, List.length_zip, length_zmodVecToNatList, List.length_ofFn,
    min_self] at hk
  simp only [List.getElem_map, List.getElem_zip, zmodVecToNatList, List.getElem_ofFn,
    F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, smul_smul, ← add_smul]
  congr 2
  have hBvec : (B.val *ᵥ (Function.update (toZModVec (F.order d) N u) rIdx r +
        w • toZModVec (F.order d) N δ)) ⟨k, hk⟩ =
      (B.val *ᵥ Function.update (toZModVec (F.order d) N u) rIdx 0) ⟨k, hk⟩ +
        B.val ⟨k, hk⟩ rIdx * r +
        (B.val *ᵥ toZModVec (F.order d) N δ) ⟨k, hk⟩ * w := by
    have hvec : Function.update (toZModVec (F.order d) N u) rIdx r +
          w • toZModVec (F.order d) N δ =
        Function.update (toZModVec (F.order d) N u) rIdx 0 + r • Pi.single rIdx 1 +
          w • toZModVec (F.order d) N δ := by
      funext i
      by_cases h : i = rIdx
      · subst h
        simp
      · simp [h, Pi.single_eq_of_ne]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_single]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, op_smul_eq_smul,
      one_smul]
    ring
  exact hBvec.symm

private theorem dpvsEncodeShiftRight_ofZModMat (F : PrimeOrderGroupFamily) (C : F.Companion)
    (d : F.Desc) {N : ℕ} (sIdx : Fin N) (B : GL (Fin N) (ZMod (F.order d)))
    (v : List ℕ) (sv : ℕ) :
    dpvsEncodeShiftRight F C d sIdx.val (ofZModMat (dualMat B)) v sv =
      List.ofFn fun k : Fin N =>
        C.encode d ((dualMat B *ᵥ
          Function.update (toZModVec (F.order d) N v) sIdx (sv : ZMod (F.order d))) k •
          C.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  unfold dpvsEncodeShiftRight
  dsimp only
  rw [show (ofZModMat (dualMat B)).length = N by simp [ofZModMat],
    matVecMulMod_ofZModMat _ _, toZModVec_padZero_set, zmodVecToNatList, List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun k => by simp [C.smul_encode])

private theorem dpvsShiftStepComp_support_le (F : PrimeOrderGroupFamily) (C : F.Companion)
    {descLen N qU qV : ℕ → ℕ} {κ : ℕ} {x : DPVSShiftInput F}
    (hdesc : (F.encDesc x.ddhChallenge.groupParameters).length ≤ descLen κ)
    (hdim : x.dim = N κ) (hU : x.leftVecs.length ≤ qU κ) (hV : x.rightVecs.length ≤ qV κ) :
    ∀ v ∈ (ProbComp.eval (dpvsShiftStepComp F C x)).support,
      (encDPVSView F v).length ≤ dpvsWordWidth F C descLen N qU qV κ := by
  intro v hv
  set d := x.ddhChallenge.groupParameters
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  supp_cases hv [dpvsShiftStepComp] with ⟨⟨BMat, BStarMat⟩, hB, sVals, hsVals, rfl⟩
  obtain ⟨B, rfl, rfl⟩ := mem_support_sampleDualBasis F hB
  obtain ⟨hsLen, -⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsVals
  refine length_encDPVSView_le F C _ hdesc
    (by
      simp only [List.length_map, List.length_zip]
      exact (min_le_left _ _).trans hU)
    (by
      simp only [List.length_map, List.length_zip, hsLen, min_self]
      exact hV) ?_ ?_
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨⟨u, ⟨rE, wE⟩⟩, _, rfl⟩
    refine ⟨by simp [dpvsEncodeShiftLeft, matVecMulMod, ofZModMat, hdim], fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨⟨⟨a, b⟩, c⟩, _, rfl⟩
    simp only [F.smul_encode, F.add_encode]
    exact ⟨_, rfl⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨⟨vVec, sv⟩, _, rfl⟩
    refine ⟨by simp [dpvsEncodeShiftRight, matVecMulMod, ofZModMat, hdim], fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨c, _, rfl⟩
    simp only [C.smul_encode]
    exact ⟨_, rfl⟩

private theorem dpvsShiftStepComp_ideal_real_eq (F : PrimeOrderGroupFamily) (C : F.Companion)
    (d : F.Desc) {N : ℕ} (rIdx sIdx : Fin N)
    {δ : List ℕ} {U V : List (List ℕ)}
    (hδr : toZModVec (F.order d) N δ rIdx = 0) (hδs : toZModVec (F.order d) N δ sIdx = 0)
    (hVorth : ∀ v ∈ V,
      dotProduct (toZModVec (F.order d) N v) (toZModVec (F.order d) N δ) = 0)
    (α : ZMod (F.order d)) :
    ((PMF.uniformOfFintype (Fin U.length → ZMod (F.order d))).bind fun r =>
      (PMF.uniformOfFintype (GL (Fin N) (ZMod (F.order d)))).bind fun B =>
        (PMF.uniformOfFintype (Fin V.length → ZMod (F.order d))).map fun s =>
          encDPVSView F ⟨d,
            (U.zip (List.ofFn fun i =>
                (r i • F.generator d, (α * r i) • F.generator d))).map fun p =>
              dpvsEncodeShiftLeft F d rIdx.val (ofZModMat B.val)
                ((ofZModMat B.val).map fun row => row.getD rIdx.val 0)
                (matVecMulMod (F.order d) (ofZModMat B.val) δ) p.1
                (F.encode d p.2.1) (F.encode d p.2.2),
            (V.zip (List.ofFn fun j => (s j).val)).map fun p =>
              dpvsEncodeShiftRight F C d sIdx.val (ofZModMat (dualMat B)) p.1 p.2⟩) =
      dpvsIdealView F C d rIdx sIdx
        (U.map (toZModVec (F.order d) N)) (V.map (toZModVec (F.order d) N)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  unfold dpvsIdealView
  rw [PMF.bind_comm]
  relabel_uniform (Equiv.mulRight (orthoShear (toZModVec (F.order d) N δ) rIdx hδr α))
  relabel_uniform (Equiv.arrowCongr (finCongr (List.length_map _).symm) (Equiv.refl _))
  relabel_uniform (Equiv.arrowCongr (finCongr (List.length_map _).symm) (Equiv.refl _))
  congr 1
  congr 1
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      dpvsEncodeShiftLeft_ofZModMat F d rIdx _ δ]
    refine List.ofFn_inj.mpr (funext fun k => congrArg (F.encode d)
      (congrArg (· • F.generator d) ?_))
    simp only [Equiv.coe_mulRight, Units.val_mul, ← Matrix.mulVec_mulVec, Equiv.arrowCongr_apply,
      Function.comp_apply, finCongr_symm, finCongr_apply, Equiv.refl_apply, Fin.getElem_fin,
      List.getElem_map, Fin.cast_mk]
    congr 2
    funext m
    rw [orthoShear_mulVec, Function.update_self]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hj
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      dpvsEncodeShiftRight_ofZModMat F C d sIdx, ZMod.natCast_zmod_val]
    refine List.ofFn_inj.mpr (funext fun k => congrArg (C.encode d)
      (congrArg (· • C.generator d) ?_))
    have horth (t : ZMod (F.order d)) : dotProduct
        (Function.update (toZModVec (F.order d) N V[j]) sIdx t)
        (toZModVec (F.order d) N δ) = 0 :=
      (Finset.sum_congr rfl fun m _ => by
        by_cases hm : m = sIdx
        · subst hm
          simp only [hδs, mul_zero]
        · simp only [Function.update_of_ne hm]).trans (hVorth V[j] (List.getElem_mem hj))
    simp only [Equiv.coe_mulRight, dualMat_mul, ← Matrix.mulVec_mulVec, Equiv.arrowCongr_apply,
      Function.comp_apply, finCongr_symm, finCongr_apply, Equiv.refl_apply, Fin.getElem_fin,
      List.getElem_map, Fin.cast_mk,
      dualMat_orthoShear_mulVec_of_orthog (toZModVec (F.order d) N δ) rIdx hδr α (horth _)]

private theorem dpvsShiftStepComp_closeTo_real (F : PrimeOrderGroupFamily) (C : F.Companion)
    (κ : ℕ) (d : F.Desc) {N qU : ℕ} (rIdx sIdx : Fin N)
    {δ : List ℕ} {U V : List (List ℕ)} (hUlen : U.length = qU)
    (hδr : toZModVec (F.order d) N δ rIdx = 0) (hδs : toZModVec (F.order d) N δ sIdx = 0)
    (hVorth : ∀ v ∈ V,
      dotProduct (toZModVec (F.order d) N v) (toZModVec (F.order d) N δ) = 0) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.multiDDHRealTupleLaw d (Fin qU) α).bind fun tup =>
          (ProbComp.eval (dpvsShiftStepComp F C
            ⟨N, rIdx.val, sIdx.val, δ, U, V,
              ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩)).map (encDPVSView F))
      (dpvsIdealView F C d rIdx sIdx
        (U.map (toZModVec (F.order d) N)) (V.map (toZModVec (F.order d) N)))
      ((((N * N + V.length : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (N : ℝ≥0) / (F.order d : ℝ≥0) : ℝ≥0) :
        ℝ≥0∞) := by
  subst hUlen
  let post (α : ZMod (F.order d)) (r : Fin U.length → ZMod (F.order d))
      (Bpair : List (List ℕ) × List (List ℕ)) (sVals : List ℕ) : List Bool :=
    encDPVSView F ⟨d,
      (U.zip (List.ofFn fun i =>
          (r i • F.generator d, (α * r i) • F.generator d))).map fun p =>
        dpvsEncodeShiftLeft F d rIdx.val Bpair.1 (Bpair.1.map fun row => row.getD rIdx.val 0)
          (matVecMulMod (F.order d) Bpair.1 δ) p.1
          (F.encode d p.2.1) (F.encode d p.2.2),
      (V.zip sVals).map fun p =>
        dpvsEncodeShiftRight F C d sIdx.val Bpair.2 p.1 p.2⟩
  have hideal :
      (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
        (PMF.uniformOfFintype (Fin U.length → ZMod (F.order d))).bind fun r =>
          ((PMF.uniformOfFintype (GL (Fin N) (ZMod (F.order d)))).map fun B =>
              (ofZModMat B.val, ofZModMat (dualMat B))).bind fun Bpair =>
            ((PMF.uniformOfFintype (Fin V.length → ZMod (F.order d))).map
              fun s => List.ofFn fun j => (s j).val).map (post α r Bpair)) =
      dpvsIdealView F C d rIdx sIdx
        (U.map (toZModVec (F.order d) N)) (V.map (toZModVec (F.order d) N)) := by
    simp only [pmf_norm, post]
    simp_rw [dpvsShiftStepComp_ideal_real_eq F C d rIdx sIdx hδr hδs hVorth]
    exact PMF.bind_const _ _
  rw [← hideal]
  simp only [dpvsShiftStepComp, multiDDHRealTupleLaw, pmf_norm, post]
  peel_binds α r
  simpa only [pmf_norm, PMF.map, Function.comp_def, post] using
    ((closeTo_sampleDualBasis_uniformGL F κ N d).bind fun Bpair _ =>
      (closeTo_replicate_sampleExp_ofFn F κ V.length d).map (post α r Bpair)).mono (le_of_eq <| by
        rw [← ENNReal.coe_add, add_right_comm, ← add_div, ← Nat.cast_add])

private theorem dpvsShiftStepComp_random_eq (F : PrimeOrderGroupFamily) (C : F.Companion)
    (κ : ℕ) (d : F.Desc) {N qU : ℕ} (rIdx sIdx : Fin N)
    {δ : List ℕ} {U₀ U₁ V : List (List ℕ)} (iStar : Fin qU)
    (hU₀ : U₀.length = qU) (hU₁ : U₁.length = qU)
    (hδr : toZModVec (F.order d) N δ rIdx = 0)
    (hUshift : ∀ i : Fin qU,
      toZModVec (F.order d) N (U₁.getD i.val []) =
        toZModVec (F.order d) N (U₀.getD i.val []) +
          if i = iStar then toZModVec (F.order d) N δ else 0) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.multiDDHRandomTupleLaw d (Fin qU)).bind fun tup =>
        (ProbComp.eval (dpvsShiftStepComp F C
          ⟨N, rIdx.val, sIdx.val, δ, U₀, V,
            ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩)).map (encDPVSView F)) =
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.multiDDHRandomTupleLaw d (Fin qU)).bind fun tup =>
        (ProbComp.eval (dpvsShiftStepComp F C
          ⟨N, rIdx.val, sIdx.val, δ, U₁, V,
            ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩)).map (encDPVSView F)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let e : (Fin qU → ZMod (F.order d) × ZMod (F.order d)) ≃
      (Fin qU → ZMod (F.order d) × ZMod (F.order d)) :=
    { toFun := fun f i => if i = iStar then ((f i).1, (f i).2 - 1) else f i
      invFun := fun f i => if i = iStar then ((f i).1, (f i).2 + 1) else f i
      left_inv := fun f => funext fun i => by by_cases h : i = iStar <;> simp [h]
      right_inv := fun f => funext fun i => by by_cases h : i = iStar <;> simp [h] }
  simp only [multiDDHRandomTupleLaw, dpvsShiftStepComp, pmf_norm]
  congr 1
  funext α
  relabel_uniform e
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨BMat, BStarMat⟩ hB => ?_
  obtain ⟨B, rfl, rfl⟩ := mem_support_sampleDualBasis F hB
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sVals _ => ?_
  congr 2
  congr 1
  refine List.ext_getElem (by simp [hU₀, hU₁]) fun i hi _ => ?_
  simp only [List.length_map, List.length_zip, List.length_ofFn, hU₀, min_self] at hi
  have hi₀ : i < U₀.length := hU₀.symm ▸ hi
  have hi₁ : i < U₁.length := hU₁.symm ▸ hi
  have hsh := hUshift ⟨i, hi⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₀, Option.getD_some] at hsh
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    dpvsEncodeShiftLeft_ofZModMat F d rIdx B δ]
  refine List.ofFn_inj.mpr (funext fun k => congrArg (F.encode d)
    (congrArg (· • F.generator d) ?_))
  congr 1
  funext m
  by_cases hstar : (⟨i, hi⟩ : Fin qU) = iStar
  · simp only [e, Equiv.coe_fn_mk, hstar, ↓reduceIte] at hsh ⊢
    by_cases hm : m = rIdx
    · subst hm
      simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, hδr, mul_zero,
        add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hm, smul_eq_mul, hsh]
      ring
  · simp [e, hstar, hsh]


/-- Hard-wired prefix of `encDPVSShiftInput` before `ddhChallenge`. -/
@[expose] def dpvsShiftPrefix (N rIdx sIdx : ℕ) (δ : List ℕ)
    (U V : List (List ℕ)) : List Bool :=
  Cslib.Encoding.delimit (encUnary N) ++
    (Cslib.Encoding.delimit (encUnary rIdx) ++
      (Cslib.Encoding.delimit (encUnary sIdx) ++
        (Cslib.Encoding.delimit (encList encNat δ) ++
          (Cslib.Encoding.delimit (encMatNat U) ++
            Cslib.Encoding.delimit (encMatNat V)))))

/-- Uniform length upper bound on `dpvsShiftPrefix` when every entry has binary encoding length at
most `b`, `δ` and all rows have length at most `N`, `rIdx, sIdx ≤ N`, `U.length ≤ qU`, and
`V.length ≤ qV`. -/
theorem length_dpvsShiftPrefix_le {N rIdx sIdx b qU qV : ℕ} {δ : List ℕ} {U V : List (List ℕ)}
    (hr : rIdx ≤ N) (hs : sIdx ≤ N) (hδlen : δ.length ≤ N)
    (hUlen : U.length ≤ qU) (hVlen : V.length ≤ qV)
    (hUrow : ∀ u ∈ U, u.length ≤ N) (hVrow : ∀ v ∈ V, v.length ≤ N)
    (hδb : ∀ x ∈ δ, (encNat x).length ≤ b)
    (hUb : ∀ u ∈ U, ∀ x ∈ u, (encNat x).length ≤ b)
    (hVb : ∀ v ∈ V, ∀ x ∈ v, (encNat x).length ≤ b) :
    (dpvsShiftPrefix N rIdx sIdx δ U V).length ≤
      6 * N + 2 * (N * (2 * b + 1)) + 2 * ((qU + qV) * (2 * (N * (2 * b + 1)) + 1)) + 6 := by
  have hδ : (encList encNat δ).length ≤ N * (2 * b + 1) :=
    (length_encList_le encNat δ hδb).trans (Nat.mul_le_mul_right _ hδlen)
  have hU : (encMatNat U).length ≤ qU * (2 * (N * (2 * b + 1)) + 1) :=
    (length_encList_le (encList encNat) U fun u hu =>
      (length_encList_le encNat u (hUb u hu)).trans (Nat.mul_le_mul_right _ (hUrow u hu))).trans
      (Nat.mul_le_mul_right _ hUlen)
  have hV : (encMatNat V).length ≤ qV * (2 * (N * (2 * b + 1)) + 1) :=
    (length_encList_le (encList encNat) V fun v hv =>
      (length_encList_le encNat v (hVb v hv)).trans (Nat.mul_le_mul_right _ (hVrow v hv))).trans
      (Nat.mul_le_mul_right _ hVlen)
  simp only [dpvsShiftPrefix, List.length_append, Cslib.Encoding.length_delimit, encUnary_apply,
    List.length_replicate]
  have hdist : 2 * ((qU + qV) * (2 * (N * (2 * b + 1)) + 1)) =
      2 * (qU * (2 * (N * (2 * b + 1)) + 1)) + 2 * (qV * (2 * (N * (2 * b + 1)) + 1)) := by ring
  omega

private theorem encDPVSShiftInput_eq_prefix_append (F : PrimeOrderGroupFamily)
    (N rIdx sIdx : ℕ) (δ : List ℕ) (U V : List (List ℕ))
    (ch : F.SingleSecretMultiDDHInput) :
    encDPVSShiftInput F ⟨N, rIdx, sIdx, δ, U, V, ch⟩ =
      dpvsShiftPrefix N rIdx sIdx δ U V ++ F.encSingleSecretMultiDDHInput ch := by
  simp [encDPVSShiftInput_apply, encProd_apply, dpvsShiftPrefix, List.append_assoc]

private theorem circuitIndistinguishableAt_of_closeTo_setup {w sizeBound : ℕ} {ε : ℝ≥0}
    {α : Type} (μ : PMF α) {f g : α → PMF (List Bool)} {err : α → ℝ≥0∞}
    (hX : ∀ bs ∈ (μ.bind f).support, bs.length ≤ w)
    (hY : ∀ bs ∈ (μ.bind g).support, bs.length ≤ w)
    (hclose : ∀ a ∈ μ.support, CloseTo (f a) (g a) (err a))
    (hsum : (∑' a, μ a * err a) ≤ (ε : ℝ≥0∞)) :
    CircuitIndistinguishableAt w sizeBound ε (μ.bind f) (μ.bind g) :=
  circuitIndistinguishableAt_of_forall_advantage_le hX hY fun test =>
    Game.advantage_map_le_of_closeTo ((CloseTo.bind_right_tsum μ hclose).mono hsum) test

private theorem tsum_setup_invOrder_eq (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (κ N : ℕ) (c : ℝ≥0) :
    (∑' d, setup κ d * ((c + (N : ℝ≥0) / (F.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) =
      ((c + (N : ℝ≥0) * F.expectedInvOrder setup κ : ℝ≥0) : ℝ≥0∞) := by
  simp only [ENNReal.coe_add, mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    div_eq_mul_inv, ENNReal.coe_mul,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order _).ne_zero), ENNReal.coe_natCast]
  congr 1
  have htsum : (∑' d, setup κ d * ((N : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)) =
      (N : ℝ≥0∞) * ∑' d, setup κ d * (F.order d : ℝ≥0∞)⁻¹ :=
    (tsum_congr fun _ => by ring).trans ENNReal.tsum_mul_left
  rw [htsum, expectedInvOrder, ENNReal.coe_toNNReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc ∑' d, setup κ d * (F.order d : ℝ≥0∞)⁻¹
      ≤ ∑' d, setup κ d * 1 :=
        tsum_le_tsum fun d => mul_le_mul_right
          (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).pos)) _
    _ = 1 := by simp [PMF.tsum_coe]

private theorem dpvsShiftReal_hop (F : PrimeOrderGroupFamily) (C : F.Companion)
    {setup : ℕ → PMF F.Desc} {descLen N qU qV : ℕ → ℕ} {κ sizeBound : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    {rIdx sIdx : Fin (N κ)} {δ : List ℕ} {U V : List (List ℕ)}
    (hUlen : U.length = qU κ) (hVlen : V.length ≤ qV κ)
    (hδr : ∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ rIdx = 0)
    (hδs : ∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ sIdx = 0)
    (hVorth : ∀ d ∈ (setup κ).support, ∀ v ∈ V,
      dotProduct (toZModVec (F.order d) (N κ) v) (toZModVec (F.order d) (N κ) δ) = 0) :
    let realIn : PMF (DPVSShiftInput F) :=
      (setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.multiDDHRealTupleLaw d (Fin (qU κ)) α).map fun tup =>
          ⟨N κ, rIdx.val, sIdx.val, δ, U, V, ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩
    CircuitIndistinguishableAt (dpvsWordWidth F C descLen N qU qV κ) sizeBound
      (((N κ * N κ + qV κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
        (N κ : ℝ≥0) * F.expectedInvOrder setup κ)
      (realIn.bind fun x => (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F))
      (dpvsIdealEnsemble F C setup κ rIdx sIdx U V) := by
  intro realIn
  have hLlen : ∀ bs ∈ (realIn.bind fun x =>
      (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F)).support,
      bs.length ≤ dpvsWordWidth F C descLen N qU qV κ := fun bs hbs => by
    supp_cases hbs with ⟨x, hx, v, hv, rfl⟩
    supp_cases hx [realIn] with ⟨d, hd, α, tup, -, rfl⟩
    exact dpvsShiftStepComp_support_le F C (hdesc d hd) rfl hUlen.le hVlen v hv
  have hRlen := dpvsIdealEnsemble_length_le F C setup (N := N) hdesc (rIdx := rIdx) (sIdx := sIdx)
    hUlen.le hVlen
  have hrew : (realIn.bind fun x => (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F)) =
      (setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.multiDDHRealTupleLaw d (Fin (qU κ)) α).bind fun tup =>
          (ProbComp.eval (dpvsShiftStepComp F C ⟨N κ, rIdx.val, sIdx.val, δ, U, V,
            ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩)).map (encDPVSView F) := by
    simp [realIn, pmf_norm]
  rw [hrew]
  refine circuitIndistinguishableAt_of_closeTo_setup (setup κ) (hrew ▸ hLlen) hRlen
    (err := fun d => ((((N κ * N κ + qV κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
      (N κ : ℝ≥0) / (F.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞))
    (fun d hd => ?_) (le_of_eq (tsum_setup_invOrder_eq F setup κ (N κ) _))
  refine (dpvsShiftStepComp_closeTo_real F C κ d rIdx sIdx hUlen
    (hδr d hd) (hδs d hd) (hVorth d hd)).mono ?_
  gcongr

private theorem dpvsShiftRand_eq (F : PrimeOrderGroupFamily) (C : F.Companion)
    {setup : ℕ → PMF F.Desc} {N qU : ℕ → ℕ} {κ : ℕ}
    {rIdx sIdx : Fin (N κ)} {δ : List ℕ} {U₀ U₁ V : List (List ℕ)} {iStar : Fin (qU κ)}
    (hU₀ : U₀.length = qU κ) (hU₁ : U₁.length = qU κ)
    (hδr : ∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ rIdx = 0)
    (hUshift : ∀ d ∈ (setup κ).support, ∀ i : Fin (qU κ),
      toZModVec (F.order d) (N κ) (U₁.getD i.val []) =
        toZModVec (F.order d) (N κ) (U₀.getD i.val []) +
          if i = iStar then toZModVec (F.order d) (N κ) δ else 0) :
    (((setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.multiDDHRandomTupleLaw d (Fin (qU κ))).map fun tup =>
        (⟨N κ, rIdx.val, sIdx.val, δ, U₀, V, ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩ :
          DPVSShiftInput F)).bind fun x =>
      (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F)) =
    (((setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.multiDDHRandomTupleLaw d (Fin (qU κ))).map fun tup =>
        (⟨N κ, rIdx.val, sIdx.val, δ, U₁, V, ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩ :
          DPVSShiftInput F)).bind fun x =>
      (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F)) := by
  simp only [pmf_norm]
  exact Cslib.Probability.PMF.bind_congr_on_support (setup κ) _ _ fun d hd =>
    dpvsShiftStepComp_random_eq F C κ d rIdx sIdx iStar hU₀ hU₁ (hδr d hd) (hUshift d hd)

private theorem dpvsShiftMid_hop (F : PrimeOrderGroupFamily) (C : F.Companion)
    {p₀ : ℕ → ℕ}
    (hp₀ : ∀ {wIn wOut sizeBound : ℕ} {err : ℝ≥0} {X Y : PMF (DPVSShiftInput F)},
      (∀ a ∈ X.support, ∀ b ∈ (ProbComp.eval (dpvsShiftStepComp F C a)).support,
        (encDPVSView F b).length ≤ wOut) →
      (∀ a ∈ Y.support, ∀ b ∈ (ProbComp.eval (dpvsShiftStepComp F C a)).support,
        (encDPVSView F b).length ≤ wOut) →
      CircuitIndistinguishableAt wIn (sizeBound + p₀ (wIn + wOut)) err
        (X.map (encDPVSShiftInput F)) (Y.map (encDPVSShiftInput F)) →
      CircuitIndistinguishableAt wOut sizeBound err
        (X.bind fun a => (ProbComp.eval (dpvsShiftStepComp F C a)).map (encDPVSView F))
        (Y.bind fun a => (ProbComp.eval (dpvsShiftStepComp F C a)).map (encDPVSView F)))
    {setup : ℕ → PMF F.Desc} {descLen N qU qV : ℕ → ℕ} {κ sizeBound prefMax : ℕ} {err : ℝ≥0}
    (rIdx sIdx : Fin (N κ)) (δ : List ℕ) (U V : List (List ℕ))
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (hUlen : U.length ≤ qU κ) (hV : V.length ≤ qV κ)
    (hpref : (dpvsShiftPrefix (N κ) rIdx.val sIdx.val δ U V).length ≤ prefMax)
    (hind : CircuitIndistinguishableAt (F.singleSecretMultiDDHWordWidth descLen qU κ)
      (sizeBound + (p₀ (prefMax + F.singleSecretMultiDDHWordWidth descLen qU κ +
        dpvsWordWidth F C descLen N qU qV κ) + 2)) err
      (F.singleSecretMultiDDHRealWordEnsemble setup qU κ)
      (F.singleSecretMultiDDHRandomWordEnsemble setup qU κ)) :
    let realIn : PMF (DPVSShiftInput F) :=
      (setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.multiDDHRealTupleLaw d (Fin (qU κ)) α).map fun tup =>
          ⟨N κ, rIdx.val, sIdx.val, δ, U, V, ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩
    let randIn : PMF (DPVSShiftInput F) :=
      (setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.multiDDHRandomTupleLaw d (Fin (qU κ))).map fun tup =>
          ⟨N κ, rIdx.val, sIdx.val, δ, U, V, ⟨κ, d, α • F.generator d, List.ofFn tup⟩⟩
    CircuitIndistinguishableAt (dpvsWordWidth F C descLen N qU qV κ) sizeBound err
      (realIn.bind fun x => (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F))
      (randIn.bind fun x => (ProbComp.eval (dpvsShiftStepComp F C x)).map (encDPVSView F)) := by
  intro realIn randIn
  set wSingle := F.singleSecretMultiDDHWordWidth descLen qU κ
  set wOut := dpvsWordWidth F C descLen N qU qV κ
  have hmapReal : realIn.map (encDPVSShiftInput F) =
      (F.singleSecretMultiDDHRealWordEnsemble setup qU κ).map
        (dpvsShiftPrefix (N κ) rIdx.val sIdx.val δ U V ++ ·) := by
    simp only [realIn, singleSecretMultiDDHRealWordEnsemble, PMF.map_bind, PMF.map_comp,
      Function.comp_def, encDPVSShiftInput_eq_prefix_append]
  have hmapRand : randIn.map (encDPVSShiftInput F) =
      (F.singleSecretMultiDDHRandomWordEnsemble setup qU κ).map
        (dpvsShiftPrefix (N κ) rIdx.val sIdx.val δ U V ++ ·) := by
    simp only [randIn, singleSecretMultiDDHRandomWordEnsemble, PMF.map_bind, PMF.map_comp,
      Function.comp_def, encDPVSShiftInput_eq_prefix_append]
  have hprefInd : CircuitIndistinguishableAt (prefMax + wSingle)
      (sizeBound + p₀ (prefMax + wSingle + wOut)) err
      (realIn.map (encDPVSShiftInput F)) (randIn.map (encDPVSShiftInput F)) := by
    rw [hmapReal, hmapRand]
    simpa only [PMF.pure_bind] using CircuitIndistinguishableAt.bind_map_append
      (wX := wSingle) (wTotal := prefMax + wSingle)
      (sizeBound := sizeBound + p₀ (prefMax + wSingle + wOut)) (PMF.pure ())
      (fun _ => dpvsShiftPrefix (N κ) rIdx.val sIdx.val δ U V)
      (fun _ => F.singleSecretMultiDDHRealWordEnsemble setup qU κ)
      (fun _ => F.singleSecretMultiDDHRandomWordEnsemble setup qU κ)
      (fun _ _ => by omega) (fun _ _ => hind.mono (by omega) le_rfl)
  refine hp₀ ?_ ?_ hprefInd
  · intro x hx v hv
    supp_cases hx [realIn] with ⟨d, hd, α, tup, -, rfl⟩
    exact dpvsShiftStepComp_support_le F C (hdesc d hd) rfl hUlen hV v hv
  · intro x hx v hv
    supp_cases hx [randIn] with ⟨d, hd, α, tup, -, rfl⟩
    exact dpvsShiftStepComp_support_le F C (hdesc d hd) rfl hUlen hV v hv

/-- **Master concrete orthogonal-shift theorem on the left group `F`**: shifting a single left
vector `U₀[iStar]` by `+ δ` (orthogonal to all right vectors `V` and supported off `rIdx, sIdx`)
reduces to two calls to `SingleSecretMultiDDH` in `F` with a setup- and vector-independent
monotone polynomial circuit-size overhead `p`. -/
theorem circuitIndistinguishableAt_dpvsIdealView_shift_left
    (F : PrimeOrderGroupFamily) (C : F.Companion) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {setup : ℕ → PMF F.Desc} {descLen N qU qV : ℕ → ℕ} {κ sizeBound : ℕ} {err : ℝ≥0}
        (rIdx sIdx : Fin (N κ)) (δ : List ℕ) (U₀ U₁ V : List (List ℕ)) (iStar : Fin (qU κ)),
        (∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ) →
        U₀.length = qU κ → U₁.length = qU κ → V.length ≤ qV κ →
        (∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ rIdx = 0) →
        (∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ sIdx = 0) →
        (∀ d ∈ (setup κ).support, ∀ v ∈ V,
          dotProduct (toZModVec (F.order d) (N κ) v) (toZModVec (F.order d) (N κ) δ) = 0) →
        (∀ d ∈ (setup κ).support, ∀ i : Fin (qU κ),
          toZModVec (F.order d) (N κ) (U₁.getD i.val []) =
            toZModVec (F.order d) (N κ) (U₀.getD i.val []) +
              if i = iStar then toZModVec (F.order d) (N κ) δ else 0) →
        CircuitIndistinguishableAt (F.singleSecretMultiDDHWordWidth descLen qU κ)
          (sizeBound + p (max (dpvsShiftPrefix (N κ) rIdx.val sIdx.val δ U₀ V).length
            (dpvsShiftPrefix (N κ) rIdx.val sIdx.val δ U₁ V).length +
            F.singleSecretMultiDDHWordWidth descLen qU κ +
            dpvsWordWidth F C descLen N qU qV κ)) err
          (F.singleSecretMultiDDHRealWordEnsemble setup qU κ)
          (F.singleSecretMultiDDHRandomWordEnsemble setup qU κ) →
        CircuitIndistinguishableAt (dpvsWordWidth F C descLen N qU qV κ) sizeBound
          (2 * err + 2 * (((N κ * N κ + qV κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
            (N κ : ℝ≥0) * F.expectedInvOrder setup κ))
          (dpvsIdealEnsemble F C setup κ rIdx sIdx U₀ V)
          (dpvsIdealEnsemble F C setup κ rIdx sIdx U₁ V) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hp₀⟩ :=
    circuitIndistinguishableAt_bind_isPPTOn (isPPTOn_dpvsShiftStepComp F C)
  refine ⟨fun n => p₀ n + 2, by fun_prop, fun a b hab => Nat.add_le_add_right (hp₀Mono hab) 2,
    fun {setup descLen N qU qV κ sizeBound err} rIdx sIdx δ U₀ U₁ V iStar hdesc hU₀ hU₁ hV
      hδr hδs hVorth hUshift hind => ?_⟩
  have hreal0 := (dpvsShiftReal_hop F C (sizeBound := sizeBound) hdesc hU₀ hV hδr hδs hVorth).symm
  have hreal1 := dpvsShiftReal_hop F C (sizeBound := sizeBound) hdesc hU₁ hV hδr hδs hVorth
  have hmid0 := dpvsShiftMid_hop F C hp₀ rIdx sIdx δ U₀ V hdesc hU₀.le hV (le_max_left _ _) hind
  have hmid1 := (dpvsShiftMid_hop F C hp₀ rIdx sIdx δ U₁ V hdesc hU₁.le hV (le_max_right _ _)
    hind).symm
  dsimp only at hmid0
  rw [dpvsShiftRand_eq F C hU₀ hU₁ hδr hUshift] at hmid0
  refine (((hreal0.trans hmid0).trans hmid1).trans hreal1).mono le_rfl ?_
  ring_nf
  exact le_rfl

private noncomputable def dpvsSwappedRawView (F : PrimeOrderGroupFamily) (C : F.Companion)
    (setup : ℕ → PMF F.Desc) (κ : ℕ) {N : ℕ} (rIdx sIdx : Fin N)
    (U V : List (List ℕ)) : PMF (DPVSView C.toFamily) :=
  (setup κ).bind fun d =>
    let Um := U.map (toZModVec (F.order d) N)
    let Vm := V.map (toZModVec (F.order d) N)
    (PMF.uniformOfFintype (GL (Fin N) (ZMod (F.order d)))).bind fun B =>
      (PMF.uniformOfFintype (Fin Vm.length → ZMod (F.order d))).bind fun s =>
        (PMF.uniformOfFintype (Fin Um.length → ZMod (F.order d))).map fun r =>
          ⟨d,
            List.ofFn fun j : Fin Vm.length => List.ofFn fun k : Fin N =>
              C.encode d ((B.val *ᵥ Function.update Vm[j] sIdx (s j)) k • C.generator d),
            List.ofFn fun i : Fin Um.length => List.ofFn fun k : Fin N =>
              F.encode d ((dualMat B *ᵥ Function.update Um[i] rIdx (r i)) k • F.generator d)⟩

private theorem dpvsSwappedRawView_support_le (F : PrimeOrderGroupFamily) (C : F.Companion)
    {setup : ℕ → PMF F.Desc} {descLen N qU qV : ℕ → ℕ} {κ : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    {rIdx sIdx : Fin (N κ)} {U V : List (List ℕ)} (hU : U.length ≤ qU κ) (hV : V.length ≤ qV κ) :
    ∀ v ∈ (dpvsSwappedRawView F C setup κ rIdx sIdx U V).support,
      ∀ v' ∈ (ProbComp.eval (pure (DPVSView.swap (F := C.toFamily)
        (C := asCompanionOf F C) v))).support,
        (encDPVSView F v').length ≤ dpvsWordWidth F C descLen N qU qV κ := by
  intro v hv v' hv'
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv'
  subst hv'
  supp_cases hv [dpvsSwappedRawView] with ⟨d, hd, B, s, r, rfl⟩
  refine length_encDPVSView_le F C _ (hdesc d hd) (by simpa [DPVSView.swap] using hU)
    (by simpa [DPVSView.swap] using hV)
    (fun row hrow => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      refine ⟨by simp, fun w hw => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
      exact ⟨_, rfl⟩)
    (fun row hrow => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
      refine ⟨by simp, fun w hw => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
      exact ⟨_, rfl⟩)

/-- **Symmetric concrete orthogonal-shift theorem on the right companion group `C`**: shifting a
single right vector `V₀[jStar]` by `+ δ` (orthogonal to all left vectors `U` and supported off
`rIdx, sIdx`) reduces to two calls to `SingleSecretMultiDDH` in `C.toFamily`, derived from
`circuitIndistinguishableAt_dpvsIdealView_shift_left` via `DPVSView.swap` and `dualGLEquiv`. -/
theorem circuitIndistinguishableAt_dpvsIdealView_shift_right
    (F : PrimeOrderGroupFamily) (C : F.Companion) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {setup : ℕ → PMF F.Desc} {descLen N qU qV : ℕ → ℕ} {κ sizeBound : ℕ} {err : ℝ≥0}
        (rIdx sIdx : Fin (N κ)) (δ : List ℕ) (U V₀ V₁ : List (List ℕ)) (jStar : Fin (qV κ)),
        (∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ) →
        U.length ≤ qU κ → V₀.length = qV κ → V₁.length = qV κ →
        (∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ rIdx = 0) →
        (∀ d ∈ (setup κ).support, toZModVec (F.order d) (N κ) δ sIdx = 0) →
        (∀ d ∈ (setup κ).support, ∀ u ∈ U,
          dotProduct (toZModVec (F.order d) (N κ) u) (toZModVec (F.order d) (N κ) δ) = 0) →
        (∀ d ∈ (setup κ).support, ∀ j : Fin (qV κ),
          toZModVec (F.order d) (N κ) (V₁.getD j.val []) =
            toZModVec (F.order d) (N κ) (V₀.getD j.val []) +
              if j = jStar then toZModVec (F.order d) (N κ) δ else 0) →
        CircuitIndistinguishableAt (C.toFamily.singleSecretMultiDDHWordWidth descLen qV κ)
          (sizeBound + p (max (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₀ U).length
            (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₁ U).length +
            C.toFamily.singleSecretMultiDDHWordWidth descLen qV κ +
            dpvsWordWidth C.toFamily (asCompanionOf F C) descLen N qV qU κ +
            dpvsWordWidth F C descLen N qU qV κ)) err
          (C.toFamily.singleSecretMultiDDHRealWordEnsemble setup qV κ)
          (C.toFamily.singleSecretMultiDDHRandomWordEnsemble setup qV κ) →
        CircuitIndistinguishableAt (dpvsWordWidth F C descLen N qU qV κ) sizeBound
          (2 * err + 2 * (((N κ * N κ + qU κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
            (N κ : ℝ≥0) * C.toFamily.expectedInvOrder setup κ))
          (dpvsIdealEnsemble F C setup κ rIdx sIdx U V₀)
          (dpvsIdealEnsemble F C setup κ rIdx sIdx U V₁) := by
  obtain ⟨pL, hpLPoly, hpLMono, hpL⟩ :=
    circuitIndistinguishableAt_dpvsIdealView_shift_left C.toFamily (asCompanionOf F C)
  obtain ⟨pS, hpSPoly, hpSMono, hpS⟩ := circuitIndistinguishableAt_bind_isPPTOn
    ((computableInPolyTime_dpvsView_swap C.toFamily (asCompanionOf F C)).isPPTOn :
      IsPPTOn (encDPVSView C.toFamily) (encDPVSView F)
        (fun v => pure (DPVSView.swap (F := C.toFamily) (C := asCompanionOf F C) v)))
  refine ⟨fun n => pS n + pL n, by fun_prop,
    fun a b hab => add_le_add (hpSMono hab) (hpLMono hab),
    fun {setup descLen N qU qV κ sizeBound err} rIdx sIdx δ U V₀ V₁ jStar hdesc hU hV₀ hV₁
      hδr hδs hUorth hVshift hind => ?_⟩
  set wSwap := dpvsWordWidth C.toFamily (asCompanionOf F C) descLen N qV qU κ
  set wOut := dpvsWordWidth F C descLen N qU qV κ
  set bigArg := max (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₀ U).length
    (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₁ U).length +
    C.toFamily.singleSecretMultiDDHWordWidth descLen qV κ + wSwap + wOut
  have hinner := hpL (setup := setup) (descLen := descLen) (N := N) (qU := qV) (qV := qU)
    (sizeBound := sizeBound + pS (wSwap + wOut)) sIdx rIdx δ V₀ V₁ U jStar hdesc hV₀ hV₁ hU
    hδs hδr hUorth hVshift
    (hind.mono (by
      have h1 : pL (max (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₀ U).length
        (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₁ U).length +
        C.toFamily.singleSecretMultiDDHWordWidth descLen qV κ + wSwap) ≤ pL bigArg :=
        hpLMono (by omega)
      have h2 : pS (wSwap + wOut) ≤ pS bigArg := hpSMono (by omega)
      change sizeBound + pS (wSwap + wOut) +
          pL (max (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₀ U).length
            (dpvsShiftPrefix (N κ) sIdx.val rIdx.val δ V₁ U).length +
            C.toFamily.singleSecretMultiDDHWordWidth descLen qV κ + wSwap) ≤
        sizeBound + (pS bigArg + pL bigArg)
      omega) le_rfl)
  have hrawMap (V : List (List ℕ)) :
      (dpvsSwappedRawView F C setup κ rIdx sIdx U V).map (encDPVSView C.toFamily) =
      dpvsIdealEnsemble C.toFamily (asCompanionOf F C) setup κ sIdx rIdx V U := by
    simp [dpvsSwappedRawView, dpvsIdealEnsemble, dpvsIdealView, pmf_norm]
  have hrawBind (V : List (List ℕ)) :
      ((dpvsSwappedRawView F C setup κ rIdx sIdx U V).bind fun v =>
        (ProbComp.eval (pure (DPVSView.swap (F := C.toFamily) (C := asCompanionOf F C) v))).map
          (encDPVSView F)) = dpvsIdealEnsemble F C setup κ rIdx sIdx U V := by
    simp only [dpvsIdealEnsemble, dpvsIdealView_swap, dpvsSwappedRawView, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
  rw [← hrawMap V₀, ← hrawMap V₁] at hinner
  simpa only [hrawBind V₀, hrawBind V₁] using
    hpS (dpvsSwappedRawView_support_le F C hdesc hU hV₀.le)
      (dpvsSwappedRawView_support_le F C hdesc hU hV₁.le) hinner

end Cslib.Crypto.AdvancedEnc.IPFE
