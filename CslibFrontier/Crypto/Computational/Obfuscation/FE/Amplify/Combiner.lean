/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.CombinerCore
public import CslibFrontier.Crypto.Computational.SubExp.Basic
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Computational.SubExp.PostProcess
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Traverse.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Security of the homogeneous parallel Trojan-SKE `CompactSKFE` combiner

Proves concrete multi-ciphertext IND security preservation for the homogeneous parallel Trojan-SKE
combiner `combineSKFE E H S` (`CombinerCore.lean`) on a single base `CompactSKFE` scheme `E` over
arbitrary nonlinear multi-output De Morgan circuits (`MultiBoolCircuit`), with all De Morgan
reduction circuits synthesized internally (zero caller-supplied `∃ F` reduction circuits and zero
redundant slot-length hypotheses).

## Architecture

1. **Internal De Morgan circuit reduction compiler**:
   - `slotViewsDist_ind_of_slot_at`: compiles slot-`i` insertion into `packCombinedView` and
     consumes it via `ProbComp.eval_mapM_range_splice` to lift single-slot security.
2. **Trojan-SKE per-slot and multi-slot hybrid switching**:
   - `trojanSlotChallenge_admissible`: proves admissibility of the `ABSV15` Trojan FE challenge
     `(s_i, 0, false)` vs `(0, K_i, true)` for any nonlinear circuit `f_i`.
   - `slotViewWithMode_real_to_trojanKey` (Hop 1, 1-time SKE IND) and
     `slotViewWithMode_trojanKey_to_trojanFull` (Hop 2, base FE IND).
   - `slotViewsDist_switch_one` & `slotViewsDist_switch_subset`: multi-slot hybrid switching any
     subset `secSlots : List ℕ` (without requiring `secSlots.Nodup`) from `.real` to `.trojanFull`
     at cost `|secSlots| * (errSke + errFE)`.
3. **Homogeneous parallel-combiner security preservation and `SetHSS` reduction**:
   - `setHSSSelectiveGame`: Kitagawa-Nishimaki (`arXiv:2209.13081`, Def. 2.15, p. 14)
     selective-privacy game exposing `(H.encParam param, sp)` plus `f_i(s_i)` on `i ∈ secSlots`
     and `s_i` on `i ∉ secSlots`.
   - `combineSKFE_isINDAt_of_subset`: complete Hyb 0 → Hyb 1 → Hyb 2 → Hyb 3
     (`setHSSSelectiveGame`) → Hyb 4 → Hyb 5 homogeneous parallel-combiner security preservation
     under global `E.IsINDAt` (with error `2 * secSlots.length * (errSke + errFE) + errHSS`). The
     underlying per-slot hybrid and `SetHSS` reduction primitives (`slotViewsDist_ind_of_slot_at`,
     `slotViewsDist_switch_one`, `slotViewsDist_switch_subset`, `renderTrojanFromSetHSSView_isPPT`,
     `bind_renderTrojanFromSetHSSView_eq`, `combineSKFE_viewDist_to_trojan_subset`) are the
     building blocks reused by downstream amplification.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.Amplify.trojanSlotChallenge`: single-slot `ABSV15` Trojan FE
  challenge.
* `Cslib.Crypto.Obfuscation.FE.Amplify.SetHSSView`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.setHSSSelectiveView`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.setHSSSelectiveGame`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.HssRedAux`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.renderTrojanFromSetHSSView`: `SetHSS` selective-privacy
  game and Trojan-hybrid reduction.

## Main results

* `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewsDist_ind_of_slot_at`: single-slot lifting
  reduction into packed `Q`-slot views.
* `Cslib.Crypto.Obfuscation.FE.Amplify.trojanSlotChallenge_admissible`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewWithMode_real_to_trojanKey`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewWithMode_trojanKey_to_trojanFull`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewsDist_switch_one`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewsDist_switch_subset`: per-slot and multi-slot
  Trojan hybrid theorems.
* `Cslib.Crypto.Obfuscation.FE.Amplify.renderTrojanFromSetHSSView_isPPT`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.bind_renderTrojanFromSetHSSView_eq`: PPT efficiency and
  exact hybrid identity of the `SetHSS` reduction.
* `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE_viewDist_to_trojan_subset`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE_isINDAt_of_subset`: one-sided Trojan-hybrid
  switching and homogeneous parallel-combiner security preservation under global `E.IsINDAt` for
  arbitrary nonlinear circuits.

## References

* P. Ananth, Z. Brakerski, G. Segev, V. Vaikuntanathan, *From Selective to Adaptive Security in
  Functional Encryption*, CRYPTO 2015 (ePrint 2015/794).
* A. Jain, A. Korb, N. Manohar, A. Sahai, *Amplifying the Security of Functional Encryption,
  Unconditionally*, CRYPTO 2020 (ePrint 2020/951).
* F. Kitagawa, R. Nishimaki, *Functional Encryption with Secure Key Leasing*, arXiv:2209.13081,
  Definition 2.15 (p. 14) and Section 5.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.3 Item 3 (p. 22).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.Amplify

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Obfuscation
open Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Slot-insertion De Morgan circuit compiler and slot-lifting reduction -/

private structure PackInsertAux where
  hssParamWord : List Bool
  auxCount : ℕ
  recAux : List Bool
  slotIdx : ℕ
  otherViews : List (List Bool)

private enc_structure encPackInsertAux : PackInsertAux where
  hssParamWord : encBits, auxCount : encUnary, recAux : encBits, slotIdx : encUnary,
  otherViews : (encList encBits)

private theorem packCombinedView_insertIdx_circuit_family :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (aux : PackInsertAux) (wSlot wTotal : ℕ),
        ∃ F : Circuit signature (2 * wSlot + 1) (2 * wTotal + 1),
          F.size ≤ p ((encPackInsertAux aux).length + (2 * wSlot + 1) + (2 * wTotal + 1)) ∧
          ∀ v : List Bool, v.length ≤ wSlot →
            F.eval interpretation (toFixedBitString wSlot v) =
              toFixedBitString wTotal
                (packCombinedView aux.hssParamWord aux.auxCount aux.recAux
                  (aux.otherViews.insertIdx aux.slotIdx v)) := by
  have hIns : ComputableInPolyTime
      (fun q : PackInsertAux × List Bool =>
        if q.1.slotIdx ≤ q.1.otherViews.length then
          q.1.otherViews.take q.1.slotIdx ++ q.2 :: q.1.otherViews.drop q.1.slotIdx
        else q.1.otherViews)
      (encProd encPackInsertAux encBits) (encList encBits) := by polytime
  have hInsEq : ComputableInPolyTime
      (fun q : PackInsertAux × List Bool => q.1.otherViews.insertIdx q.1.slotIdx q.2)
      (encProd encPackInsertAux encBits) (encList encBits) :=
    hIns.of_enc_eq fun ⟨aux, v⟩ => congrArg (encList encBits) <| by
      split_ifs with h
      · exact List.insertIdx_eq_take_append_cons_drop v h
      · exact List.insertIdx_of_length_lt (Nat.lt_of_not_ge h)
  have hArg : ComputableInPolyTime
      (fun q : PackInsertAux × List Bool =>
        (⟨q.1.hssParamWord, q.1.auxCount, q.1.recAux,
          q.1.otherViews.insertIdx q.1.slotIdx (undelimit q.2)⟩ : PackViewInput))
      (encProd encPackInsertAux encBits) encPackViewInput := by
    have _ := hInsEq.comp (by polytime :
      ComputableInPolyTime (fun q : PackInsertAux × List Bool => (q.1, undelimit q.2))
        (encProd encPackInsertAux encBits) (encProd encPackInsertAux encBits))
    polytime
  have hF : ComputableInPolyTime
      (fun q : PackInsertAux × List Bool =>
        delimit (packCombinedView q.1.hssParamWord q.1.auxCount q.1.recAux
          (q.1.otherViews.insertIdx q.1.slotIdx (undelimit q.2))))
      (encProd encPackInsertAux encBits) encBits :=
    (ComputableInPolyTime.delimit.comp (packCombinedView_polyTime.comp hArg)).of_enc_eq fun _ => rfl
  obtain ⟨p, hpPoly, hpMono, hp⟩ := exists_multiOutput_circuit_of_computableInPolyTime_aux hF
  refine ⟨p, hpPoly, hpMono, fun aux wSlot wTotal => ?_⟩
  obtain ⟨F, hFsize, hFeval⟩ := hp aux (2 * wSlot + 1) (2 * wTotal + 1)
  exact ⟨F, hFsize, fun v hv => by
    have h := hFeval (toFixedBitString wSlot v)
    rw [undelimit_ofFn_toFixedBitString hv] at h
    exact h⟩

private theorem length_encPackInsertAux_le {aux : PackInsertAux} {Q wSlot wTotal : ℕ}
    (hi : aux.slotIdx ≤ Q) (hLen : aux.otherViews.length ≤ Q)
    (hBound : ∀ v ∈ aux.otherViews, v.length ≤ wSlot) :
    (encPackInsertAux aux).length + (2 * wSlot + 1) + (2 * wTotal + 1) ≤
      6 * (aux.hssParamWord.length + aux.auxCount + aux.recAux.length + Q + wSlot + wTotal + 1) ^
        2 := by
  have hO : (encList encBits aux.otherViews).length ≤ Q * (2 * wSlot + 1) :=
    (length_encList_le encBits aux.otherViews fun a ha => by
      simpa only [Turing.MultiTapeTM.encBits_apply] using hBound a ha).trans
      (Nat.mul_le_mul_right _ hLen)
  simp only [encPackInsertAux_apply, encPackInsertAuxFields, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, encUnary_apply, List.length_append, length_delimit,
    List.length_replicate]
  nlinarith

/-- **Slot-lifting reduction**: substituting `A` vs `B` at slot `i < Q` inside `Q` independent
slot draws and packing via `packCombinedView` preserves `CircuitIndistinguishableAt` with
internal monotone polynomial circuit-size overhead `pPack`. -/
theorem slotViewsDist_ind_of_slot_at :
    ∃ pPack : ℕ → ℕ, PolynomiallyBounded pPack ∧ Monotone pPack ∧
      ∀ {Q i auxCount wSlot wTotal T : ℕ} {err : ℝ≥0}
        (hssParamWord recAux : List Bool) (slotProg : ℕ → ProbComp (List Bool))
        (A B : ProbComp (List Bool)),
        i < Q →
        combinedViewWidth hssParamWord.length recAux.length Q auxCount wSlot ≤ wTotal →
        (∀ j < Q, j ≠ i → ∀ v ∈ (ProbComp.eval (slotProg j)).support, v.length ≤ wSlot) →
        CircuitIndistinguishableAt wSlot
          (T + pPack (hssParamWord.length + auxCount + recAux.length + Q + wSlot + wTotal)) err
          (ProbComp.eval A) (ProbComp.eval B) →
        CircuitIndistinguishableAt wTotal T err
          ((ProbComp.eval ((List.range Q).mapM fun j => if j = i then A else slotProg j)).map
            (packCombinedView hssParamWord auxCount recAux))
          ((ProbComp.eval ((List.range Q).mapM fun j => if j = i then B else slotProg j)).map
            (packCombinedView hssParamWord auxCount recAux)) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hCirc⟩ := packCombinedView_insertIdx_circuit_family
  refine ⟨fun n => p₀ (6 * (n + 1) ^ 2), hp₀Poly.comp (by fun_prop),
    fun _ _ hab => hp₀Mono (by gcongr), fun {Q i auxCount wSlot wTotal T err} hssParamWord recAux
      slotProg A B hi hWidth hOtherLen hSlot => ?_⟩
  have hAlen := hSlot.1
  have hBlen := hSlot.2.1
  rw [ProbComp.eval_mapM_range_splice hi slotProg A, ProbComp.eval_mapM_range_splice hi slotProg B,
    PMF.map_bind, PMF.map_bind]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun others hothers => ?_
  obtain ⟨front, hfront, back, hback, rfl⟩ := by
    simpa only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] using hothers
  have hF1 := (ProbComp.mem_support_mapM_iff _ _ _).mp hfront
  have hF2 := (ProbComp.mem_support_mapM_iff _ _ _).mp hback
  have hLenO : (front ++ back).length = Q - 1 := by
    have h1 := hF1.length_eq; have h2 := hF2.length_eq
    simp only [List.length_append, List.length_range, List.length_map] at *; omega
  have hMemO : ∀ v ∈ front ++ back, v.length ≤ wSlot := fun v hv => by
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv1
      have hki : k < i := by have := hF1.length_eq; simp at this; omega
      have hmem := (List.forall₂_iff_get.mp hF1).2 k (by simp [hki]) hk
      simp only [List.get_eq_getElem, List.getElem_range] at hmem
      exact hOtherLen k (by omega) (by omega) _ hmem
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv2
      have hk' : k < Q - i - 1 := by have := hF2.length_eq; simp at this; omega
      have hmem := (List.forall₂_iff_get.mp hF2).2 k (by simp [hk']) hk
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at hmem
      exact hOtherLen (i + 1 + k) (by omega) (by omega) _ hmem
  let aux : PackInsertAux := ⟨hssParamWord, auxCount, recAux, i, front ++ back⟩
  obtain ⟨F, hFsize, hFeval⟩ := hCirc aux wSlot wTotal
  have hFbound : F.size ≤
      p₀ (6 * (hssParamWord.length + auxCount + recAux.length + Q + wSlot + wTotal + 1) ^ 2) :=
    hFsize.trans (hp₀Mono (length_encPackInsertAux_le hi.le (by dsimp only [aux]; omega) hMemO))
  have hOutLen (v : List Bool) (hv : v.length ≤ wSlot) :
      (packCombinedView hssParamWord auxCount recAux ((front ++ back).insertIdx i v)).length ≤
        wTotal :=
    (length_packCombinedView_le (by rw [List.length_insertIdx]; split_ifs <;> omega)
      (fun u hu => (List.mem_insertIdx (by omega)).mp hu |>.elim (· ▸ hv) (hMemO u))).trans hWidth
  simpa only [PMF.map_comp, Function.comp_def] using CircuitIndistinguishableAt.map_circuit F
    hFbound (fun v hv => hOutLen v (hAlen v hv)) (fun v hv => hOutLen v (hBlen v hv))
    (fun v hv => hFeval v (hAlen v hv)) (fun v hv => hFeval v (hBlen v hv)) hSlot

/-! ### Shared PPT ciphertext-encryption stage and admissible Trojan challenges -/

private structure SlotCtsIn where
  secParam : ℕ
  msk : List Bool
  ctPlain : List Bool
  auxSlotShares : List (List Bool)

private enc_structure encSlotCtsIn : SlotCtsIn where
  secParam : encUnary, msk : encBits, ctPlain : encBits, auxSlotShares : (encList encBits)

private noncomputable def renderSlotCts (E : CompactSKFE) (S : TrojanSKE)
    (c : SlotCtsIn) : ProbComp (List Bool × List (List Bool)) := do
  let ct ← E.enc c.secParam c.msk c.ctPlain
  let pad0 := List.replicate (S.keyLen c.secParam) false ++ [false]
  let auxCts ← c.auxSlotShares.mapM fun a => E.enc c.secParam c.msk (a ++ pad0)
  pure (ct, auxCts)

private theorem renderSlotCts_isPPT {E : CompactSKFE} {S : TrojanSKE}
    (hE : E.IsPPT) (hS : S.IsPPT) :
    IsPPTOn encSlotCtsIn (encProd encBits (encList encBits)) (renderSlotCts E S) := by
  have _ := hS.keyLen_poly
  have _ : IsPPTOn encSlotCtsIn encBits (fun c => E.enc c.secParam c.msk c.ctPlain) :=
    hE.enc_ppt.preprocess (by polytime :
      ComputableInPolyTime (fun c : SlotCtsIn => (⟨c.secParam, c.msk, c.ctPlain⟩ : FEEncInput))
        encSlotCtsIn encFEEncInput)
  have _ : IsPPTOn (encProd encSlotCtsIn encBits) (encList encBits)
      (fun p => p.1.auxSlotShares.mapM fun a =>
        E.enc p.1.secParam p.1.msk
          (a ++ (List.replicate (S.keyLen p.1.secParam) false ++ [false]))) :=
    IsPPTOn.mapMWith (hE.enc_ppt.preprocess (by polytime :
      ComputableInPolyTime (fun w : (SlotCtsIn × List Bool) × List Bool =>
        (⟨w.1.1.secParam, w.1.1.msk,
          w.2 ++ (List.replicate (S.keyLen w.1.1.secParam) false ++ [false])⟩ : FEEncInput))
        (encProd (encProd encSlotCtsIn encBits) encBits) encFEEncInput)) (by polytime)
  realize_ppt [renderSlotCts]

/-- The Trojan FE challenge at a single slot comparing `(s, 0^{keyLen}, false)` against
`(0^{shareLen}, K, true)` under `trojanCircuit f (S.decCircuit κ sct f.numOutputs)`. -/
@[expose] def trojanSlotChallenge (H : CircuitSetHSS) (S : TrojanSKE)
    (κ : ℕ) (param : H.Param) (msgLen : ℕ) (f : MultiBoolCircuit)
    (s K sct : List Bool) : FEChallenge where
  circuit := trojanCircuit f (S.decCircuit κ sct f.numOutputs)
  msg₀ := s ++ List.replicate (S.keyLen κ) false ++ [false]
  msg₁ := List.replicate (H.shareLen κ param msgLen) false ++ K ++ [true]

/-- **Admissibility of `trojanSlotChallenge` for arbitrary nonlinear circuits**: whenever `f` obeys
the `SetHSS` shape bounds and `sct ∈ S.enc κ K (f.evalList s)`, the Trojan challenge is admissible
at gate-count bound `trojanSlotSizeBound`. -/
theorem trojanSlotChallenge_admissible {H : CircuitSetHSS} {S : TrojanSKE} (hS : S.Correct)
    {κ msgLen sizeBound : ℕ} {param : H.Param} {f : MultiBoolCircuit}
    (hfIn : f.numInputs = H.shareLen κ param msgLen)
    (hfSize : f.circuit.size ≤ H.slotSizeBound κ param msgLen sizeBound)
    (hfOut : f.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound)
    {s K sct : List Bool} (hs : s.length = H.shareLen κ param msgLen)
    (hK : K ∈ (ProbComp.eval (S.keyGen κ)).support)
    (hsct : sct ∈ (ProbComp.eval (S.enc κ K (f.evalList s))).support) :
    (trojanSlotChallenge H S κ param msgLen f s K sct).Admissible
      (trojanSlotSizeBound H S κ param msgLen sizeBound) where
  size_le := by
    simp only [trojanSlotChallenge, trojanCircuit_size, trojanSlotSizeBound]
    have hds := (hS.decSize_le κ sct f.numOutputs).trans (hS.decSize_mono κ hfOut)
    omega
  msg₀_length := by
    simp [trojanSlotChallenge, hs, hfIn, Nat.add_assoc]
  msg₁_length := by
    simp [trojanSlotChallenge, hS.keyLen_spec κ K hK, hfIn, Nat.add_assoc]
  eval_eq := by
    have hKl := hS.keyLen_spec κ K hK
    have hfLen : (f.evalList s).length = f.numOutputs := by simp [MultiBoolCircuit.evalList]
    simp only [trojanSlotChallenge]
    rw [trojanCircuit_evalList_false f _ (hs.trans hfIn.symm) (by simp),
      trojanCircuit_evalList_true f _ (by simp [hfIn]) hKl]
    have hdec := hS.dec_enc κ K hK (f.evalList s) sct hsct
    rw [hfLen] at hdec
    exact hdec.symm

/-! ### Per-slot and multi-slot Trojan hybrid switching -/

private structure SkeSlotRedAux where
  secParam : ℕ
  slotShareLen : ℕ
  slotSizeBound : ℕ
  slotCircuit : MultiBoolCircuit
  share : List Bool
  auxSlotShares : List (List Bool)

private enc_structure encSkeSlotRedAux : SkeSlotRedAux where
  secParam : encUnary, slotShareLen : encUnary, slotSizeBound : encUnary,
  slotCircuit : encMultiBoolCircuit, share : encBits, auxSlotShares : (encList encBits)

private structure SkeSlotIn where
  aux : SkeSlotRedAux
  sct : List Bool

private enc_structure encSkeSlotIn : SkeSlotIn where
  aux : encSkeSlotRedAux, sct : encBits

private noncomputable def renderSkeSlotView (E : CompactSKFE) (S : TrojanSKE)
    (inp : SkeSlotIn) : ProbComp (List Bool) := do
  let msk ← E.setup inp.aux.secParam inp.aux.slotShareLen inp.aux.slotSizeBound
  let sk ← E.keyGen inp.aux.secParam msk
    (trojanCircuit inp.aux.slotCircuit
      (S.decCircuit inp.aux.secParam inp.sct inp.aux.slotCircuit.numOutputs))
  let pad0 := List.replicate (S.keyLen inp.aux.secParam) false ++ [false]
  let cts ← renderSlotCts E S
    ⟨inp.aux.secParam, msk, inp.aux.share ++ pad0, inp.aux.auxSlotShares⟩
  pure (encSKFEView ⟨sk, cts.1, cts.2⟩)

private theorem renderSkeSlotView_isPPT {E : CompactSKFE} {S : TrojanSKE}
    (hE : E.IsPPT) (hS : S.IsPPT) :
    IsPPTOn (encProd encSkeSlotRedAux encBits) encBits
      (fun p => renderSkeSlotView E S ⟨p.1, p.2⟩) := by
  have _ := hS.keyLen_poly
  have _ := computableInPolyTime_numOutputs
  have hTroj : ComputableInPolyTime
      (fun p : SkeSlotIn =>
        trojanCircuit p.aux.slotCircuit
          (S.decCircuit p.aux.secParam p.sct p.aux.slotCircuit.numOutputs))
      encSkeSlotIn encMultiBoolCircuit :=
    computableInPolyTime_trojanCircuit (by polytime)
      (hS.keyLen_poly.comp (by polytime))
      (hS.decCircuit_code_poly.comp (by polytime :
        ComputableInPolyTime (fun p : SkeSlotIn =>
          ((p.aux.secParam, p.sct), p.aux.slotCircuit.numOutputs))
          encSkeSlotIn (encProd (encProd encUnary encBits) encUnary)))
  have _ : IsPPTOn encSkeSlotIn encBits
      (fun p => E.setup p.aux.secParam p.aux.slotShareLen p.aux.slotSizeBound) :=
    hE.setup_ppt.preprocess (prepare := fun p : SkeSlotIn =>
      ⟨p.aux.secParam, p.aux.slotShareLen, p.aux.slotSizeBound⟩) (by polytime)
  have _ : IsPPTOn (encProd encSkeSlotIn encBits) encBits
      (fun q => E.keyGen q.1.aux.secParam q.2
        (trojanCircuit q.1.aux.slotCircuit
          (S.decCircuit q.1.aux.secParam q.1.sct q.1.aux.slotCircuit.numOutputs))) :=
    hE.keyGen_ppt.preprocess (prepare := fun q : SkeSlotIn × List Bool =>
      ⟨q.1.aux.secParam, q.2, trojanCircuit q.1.aux.slotCircuit
        (S.decCircuit q.1.aux.secParam q.1.sct q.1.aux.slotCircuit.numOutputs)⟩) (by polytime)
  have _ : IsPPTOn (encProd (encProd encSkeSlotIn encBits) encBits)
      (encProd encBits (encList encBits))
      (fun r => renderSlotCts E S ⟨r.1.1.aux.secParam, r.1.2,
        r.1.1.aux.share ++ (List.replicate (S.keyLen r.1.1.aux.secParam) false ++ [false]),
        r.1.1.aux.auxSlotShares⟩) :=
    (renderSlotCts_isPPT hE hS).preprocess
      (prepare := fun r : (SkeSlotIn × List Bool) × List Bool =>
        ⟨r.1.1.aux.secParam, r.1.2,
          r.1.1.aux.share ++ (List.replicate (S.keyLen r.1.1.aux.secParam) false ++ [false]),
          r.1.1.aux.auxSlotShares⟩) (by polytime)
  have _ : ComputableInPolyTime encSKFEView encSKFEView encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hIn : IsPPTOn encSkeSlotIn encBits (renderSkeSlotView E S) := by
    realize_ppt [renderSkeSlotView]
  exact hIn.preprocess (prepare := fun p : SkeSlotRedAux × List Bool => ⟨p.1, p.2⟩) (by polytime)

/-- **Hop 1 (single-slot SKE switch `.real` → `.trojanKey`)**: switches `sct` from encrypting
`0^{f.numOutputs}` to encrypting `f.evalList s` via 1-time SKE IND with internal monotone
polynomial circuit-size overhead `pSke`. -/
theorem slotViewWithMode_real_to_trojanKey {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hS : S.IsPPT) :
    ∃ pSke : ℕ → ℕ, PolynomiallyBounded pSke ∧ Monotone pSke ∧
      ∀ {κ sizeBound wSke wSlot T : ℕ} {errSke : ℝ≥0} (param : H.Param) (msgLen : ℕ)
        (f : MultiBoolCircuit) (s : List Bool) (auxSlotShares : List (List Bool)),
        (∀ v ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .real
          f s auxSlotShares)).support, v.length ≤ wSlot) →
        (∀ v ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .trojanKey
          f s auxSlotShares)).support, v.length ≤ wSlot) →
        CircuitIndistinguishableAt wSke
          (T + pSke (κ + trojanShareLen H S κ param msgLen +
            trojanSlotSizeBound H S κ param msgLen sizeBound + (encMultiBoolCircuit f).length +
            s.length + (encList encBits auxSlotShares).length + wSke + wSlot)) errSke
          (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K (List.replicate f.numOutputs false)))
          (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K (f.evalList s))) →
        CircuitIndistinguishableAt wSlot T errSke
          (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .real
            f s auxSlotShares))
          (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .trojanKey
            f s auxSlotShares)) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hBridge⟩ :=
    circuitIndistinguishableAt_bind_of_isPPTOn
      (P := fun aux sct => renderSkeSlotView E S ⟨aux, sct⟩) (renderSkeSlotView_isPPT hE hS)
  refine ⟨fun n => p₀ (2 * n + 5), hp₀Poly.comp (by fun_prop),
    fun _ _ hab => hp₀Mono (by omega), fun {κ sizeBound wSke wSlot T errSke} param msgLen f s
      auxSlotShares hRealLen hKeyLen hSke => ?_⟩
  let aux : SkeSlotRedAux :=
    ⟨κ, trojanShareLen H S κ param msgLen, trojanSlotSizeBound H S κ param msgLen sizeBound,
      f, s, auxSlotShares⟩
  have hFactor (m : SlotMode) (hm : m = .real ∨ m = .trojanKey) :
      ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen m f s auxSlotShares) =
      (ProbComp.eval (S.keyGen κ >>= fun K =>
        S.enc κ K (if m = .real then List.replicate f.numOutputs false else f.evalList s))).bind
        fun sct => ProbComp.eval (renderSkeSlotView E S ⟨aux, sct⟩) := by
    rcases hm with rfl | rfl <;>
    · simp only [slotViewWithMode, renderSkeSlotView, renderSlotCts, aux, ↓reduceIte, reduceCtorEq,
        pmf_norm]
      rw [PMF.bind_comm]
      exact PMF.bind_congr_on_support _ _ _ fun K _ => PMF.bind_comm _ _ _
  have hEqR := hFactor .real (Or.inl rfl)
  have hEqK := hFactor .trojanKey (Or.inr rfl)
  simp only [↓reduceIte, reduceCtorEq] at hEqR hEqK
  have hAuxLe : (encSkeSlotRedAux aux).length + wSke + wSlot ≤
      2 * (κ + trojanShareLen H S κ param msgLen +
        trojanSlotSizeBound H S κ param msgLen sizeBound + (encMultiBoolCircuit f).length +
        s.length + (encList encBits auxSlotShares).length + wSke + wSlot) + 5 := by
    simp only [encSkeSlotRedAux_apply, encSkeSlotRedAuxFields, aux,
      Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply, encUnary_apply,
      List.length_append, length_delimit, List.length_replicate]
    omega
  rw [hEqR, hEqK]
  refine hBridge aux
    (fun sct hsct y hy => hRealLen y (by
      rw [hEqR]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨sct, hsct, hy⟩))
    (fun sct hsct y hy => hKeyLen y (by
      rw [hEqK]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨sct, hsct, hy⟩))
    (by simpa [Turing.MultiTapeTM.encBits_apply, PMF.map_id] using
      hSke.mono (Nat.add_le_add_left (hp₀Mono hAuxLe) T) le_rfl)

/-- **Hop 2 (single-slot base FE switch `.trojanKey` → `.trojanFull`)**: switches the challenge
ciphertext from `(s, 0, false)` to `(0, K, true)` directly via `E.IsINDAt` on the admissible
`trojanSlotChallenge` (0 extra gate overhead on the single slot). -/
theorem slotViewWithMode_trojanKey_to_trojanFull {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hS : S.Correct) {κ sizeBound wSlot T : ℕ} {errFE : ℝ≥0}
    (param : H.Param) (msgLen : ℕ) (f : MultiBoolCircuit) (s : List Bool)
    (auxSlotShares : List (List Bool))
    (hfIn : f.numInputs = H.shareLen κ param msgLen)
    (hfSize : f.circuit.size ≤ H.slotSizeBound κ param msgLen sizeBound)
    (hfOut : f.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound)
    (hs : s.length = H.shareLen κ param msgLen)
    (hAuxLen : ∀ a ∈ auxSlotShares, a.length = H.shareLen κ param msgLen)
    (hFE : ∀ (ch : FEChallenge) (aux : List (List Bool)),
      ch.Admissible (trojanSlotSizeBound H S κ param msgLen sizeBound) →
      ch.circuit.numInputs = trojanShareLen H S κ param msgLen →
      ch.circuit.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound →
      aux.length = auxSlotShares.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
      E.IsINDAt κ (trojanSlotSizeBound H S κ param msgLen sizeBound) wSlot T errFE ch aux) :
    CircuitIndistinguishableAt wSlot T errFE
      (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .trojanKey
        f s auxSlotShares))
      (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .trojanFull
        f s auxSlotShares)) := by
  let auxPlains := auxSlotShares.map fun a => a ++ (List.replicate (S.keyLen κ) false ++ [false])
  have hFactor (isFull : Bool) :
      ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen
          (if isFull then .trojanFull else .trojanKey) f s auxSlotShares) =
        (ProbComp.eval (S.keyGen κ)).bind fun K =>
          (ProbComp.eval (S.enc κ K (f.evalList s))).bind fun sct =>
            E.viewDist κ (trojanSlotSizeBound H S κ param msgLen sizeBound)
              (trojanCircuit f (S.decCircuit κ sct f.numOutputs))
              (if isFull then List.replicate (H.shareLen κ param msgLen) false ++ K ++ [true]
               else s ++ List.replicate (S.keyLen κ) false ++ [false])
              auxPlains := by
    cases isFull <;>
    · simp only [slotViewWithMode, CompactSKFE.viewDist, auxPlains, trojanShareLen, hfIn,
        trojanCircuit_numInputs, ↓reduceIte, reduceCtorEq, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, List.mapM_map, Function.comp_def, List.append_assoc]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun K _ => ?_
      rw [PMF.bind_comm]
  have h0 := hFactor false
  have h1 := hFactor true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rw [h0, h1]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun K hK =>
    CircuitIndistinguishableAt.bind_of_support _ _ _ fun sct hsct => ?_
  have hAdm := trojanSlotChallenge_admissible hS hfIn hfSize hfOut hs hK hsct
  have hAuxP : ∀ a ∈ auxPlains, a.length =
      (trojanSlotChallenge H S κ param msgLen f s K sct).circuit.numInputs := by
    intro a ha
    obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp ha
    simp [trojanSlotChallenge, hAuxLen sh hsh, hfIn, Nat.add_assoc]
  exact hFE (trojanSlotChallenge H S κ param msgLen f s K sct) auxPlains hAdm
    (by simp [trojanSlotChallenge, trojanShareLen, hfIn, Nat.add_assoc])
    (by simpa [trojanSlotChallenge] using hfOut) (by simp [auxPlains]) hAuxP

private theorem slotViewWithMode_length_le_of_fe {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hS : S.Correct) {κ sizeBound wSlot T : ℕ} {errFE : ℝ≥0}
    (param : H.Param) (msgLen : ℕ) (mode : SlotMode) (f : MultiBoolCircuit) (s : List Bool)
    (auxSlotShares : List (List Bool))
    (hfIn : f.numInputs = H.shareLen κ param msgLen)
    (hfSize : f.circuit.size ≤ H.slotSizeBound κ param msgLen sizeBound)
    (hfOut : f.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound)
    (hs : s.length = H.shareLen κ param msgLen)
    (hAuxLen : ∀ a ∈ auxSlotShares, a.length = H.shareLen κ param msgLen)
    (hFE : ∀ (ch : FEChallenge) (aux : List (List Bool)),
      ch.Admissible (trojanSlotSizeBound H S κ param msgLen sizeBound) →
      ch.circuit.numInputs = trojanShareLen H S κ param msgLen →
      ch.circuit.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound →
      aux.length = auxSlotShares.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
      E.IsINDAt κ (trojanSlotSizeBound H S κ param msgLen sizeBound) wSlot T errFE ch aux) :
    ∀ v ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen mode
      f s auxSlotShares)).support, v.length ≤ wSlot := by
  cases mode with
  | trojanKey =>
    exact (slotViewWithMode_trojanKey_to_trojanFull hS param msgLen f s auxSlotShares
      hfIn hfSize hfOut hs hAuxLen hFE).1
  | trojanFull =>
    exact (slotViewWithMode_trojanKey_to_trojanFull hS param msgLen f s auxSlotShares
      hfIn hfSize hfOut hs hAuxLen hFE).2.1
  | real =>
    let auxPlains := auxSlotShares.map fun a => a ++ (List.replicate (S.keyLen κ) false ++ [false])
    have hFactor :
        ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen .real f s auxSlotShares) =
          (ProbComp.eval (S.keyGen κ)).bind fun K =>
            (ProbComp.eval (S.enc κ K (List.replicate f.numOutputs false))).bind fun sct =>
              E.viewDist κ (trojanSlotSizeBound H S κ param msgLen sizeBound)
                (trojanCircuit f (S.decCircuit κ sct f.numOutputs))
                (s ++ List.replicate (S.keyLen κ) false ++ [false]) auxPlains := by
      simp only [slotViewWithMode, CompactSKFE.viewDist, auxPlains, trojanShareLen, hfIn,
        trojanCircuit_numInputs, ↓reduceIte, reduceCtorEq, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, List.mapM_map, Function.comp_def, List.append_assoc]
      rw [PMF.bind_comm]
      exact PMF.bind_congr_on_support _ _ _ fun K _ => PMF.bind_comm _ _ _
    intro v hv
    rw [hFactor] at hv
    obtain ⟨K, -, sct, -, hv'⟩ := by simpa only [PMF.mem_support_bind_iff] using hv
    let ch : FEChallenge := ⟨trojanCircuit f (S.decCircuit κ sct f.numOutputs),
      s ++ List.replicate (S.keyLen κ) false ++ [false],
      s ++ List.replicate (S.keyLen κ) false ++ [false]⟩
    have hAdm : ch.Admissible (trojanSlotSizeBound H S κ param msgLen sizeBound) :=
      ⟨by simp only [ch, trojanCircuit_size, trojanSlotSizeBound]
          have := (hS.decSize_le κ sct f.numOutputs).trans (hS.decSize_mono κ hfOut); omega,
        by simp [ch, hs, hfIn, Nat.add_assoc], by simp [ch, hs, hfIn, Nat.add_assoc], rfl⟩
    exact (hFE ch auxPlains hAdm (by simp [ch, trojanShareLen, hfIn, Nat.add_assoc]) hfOut
      (by simp [auxPlains]) fun a ha => by
        obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp ha
        simp [ch, hAuxLen sh hsh, hfIn, Nat.add_assoc]).1 v hv'

private theorem slotViewWithMode_getD_length_le {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hS : S.Correct) {κ sizeBound wSlot T : ℕ} {errFE : ℝ≥0}
    {param : H.Param} {msgLen : ℕ} {sp : CircuitSplit} {chShares : List (List Bool)}
    {auxShares : List (List (List Bool))}
    (hSpLen : sp.slotCircuits.length = H.numShares κ param)
    (hChLen : chShares.length = H.numShares κ param)
    (hCircs : ∀ f ∈ sp.slotCircuits, f.numInputs = H.shareLen κ param msgLen ∧
      f.circuit.size ≤ H.slotSizeBound κ param msgLen sizeBound ∧
      f.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound)
    (hChBits : ∀ s ∈ chShares, s.length = H.shareLen κ param msgLen)
    (hAuxSh : ∀ sh ∈ auxShares, sh.length = H.numShares κ param ∧
      ∀ a ∈ sh, a.length = H.shareLen κ param msgLen)
    (hFE : ∀ (ch : FEChallenge) (aux : List (List Bool)),
      ch.Admissible (trojanSlotSizeBound H S κ param msgLen sizeBound) →
      ch.circuit.numInputs = trojanShareLen H S κ param msgLen →
      ch.circuit.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound →
      aux.length = auxShares.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
      E.IsINDAt κ (trojanSlotSizeBound H S κ param msgLen sizeBound) wSlot T errFE ch aux)
    (j : ℕ) (hjQ : j < H.numShares κ param) (mode : SlotMode) :
    ∀ v ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param msgLen mode
      (sp.slotCircuits.getD j emptyCircuit) (chShares.getD j [])
      (auxShares.map fun sh => sh.getD j []))).support, v.length ≤ wSlot := by
  have hjSp : j < sp.slotCircuits.length := hjQ.trans_eq hSpLen.symm
  have hjCh : j < chShares.length := hjQ.trans_eq hChLen.symm
  have hfm : sp.slotCircuits.getD j emptyCircuit ∈ sp.slotCircuits := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjSp, Option.getD_some]
    exact List.getElem_mem hjSp
  obtain ⟨h1, h2, h3⟩ := hCircs _ hfm
  refine slotViewWithMode_length_le_of_fe hS param msgLen mode _ _ _ h1 h2 h3
    (by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjCh, Option.getD_some]
        exact hChBits _ (List.getElem_mem hjCh))
    (fun a ha => by
      obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hshL, hshB⟩ := hAuxSh sh hsh
      have hjSh : j < sh.length := hjQ.trans_eq hshL.symm
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjSh, Option.getD_some]
      exact hshB _ (List.getElem_mem hjSh))
    fun ch aux hAdm hIn hOut hLen hAux => hFE ch aux hAdm hIn hOut (by simpa using hLen) hAux

/-- **Single-slot Trojan switch inside the packed `Q`-slot view**: switches slot `i < Q` from
`.real` to `.trojanFull` at cost `errSke + errFE` while holding all other slots at `baseModes`.
All per-slot view length bounds follow internally from `hFE`. -/
theorem slotViewsDist_switch_one {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hS_ppt : S.IsPPT) (hS_corr : S.Correct) :
    ∃ (pSke pPack : ℕ → ℕ),
      PolynomiallyBounded pSke ∧ Monotone pSke ∧
      PolynomiallyBounded pPack ∧ Monotone pPack ∧
      ∀ {κ sizeBound wSke wSlot wTotal T fLen i : ℕ} {errSke errFE : ℝ≥0}
        (param : H.Param) (msgLen : ℕ) (sp : CircuitSplit)
        (chShares : List (List Bool)) (auxShares : List (List (List Bool)))
        (baseModes : ℕ → SlotMode),
        let Q := H.numShares κ param
        let l' := trojanShareLen H S κ param msgLen
        let S' := trojanSlotSizeBound H S κ param msgLen sizeBound
        let packCost := pPack ((H.encParam param).length + auxShares.length + sp.recAux.length +
          Q + wSlot + wTotal)
        let skeCost := pSke (κ + l' + S' + fLen + H.shareLen κ param msgLen + auxShares.length +
          wSke + wSlot)
        sp.slotCircuits.length = Q → chShares.length = Q → i < Q →
        (∀ f ∈ sp.slotCircuits, f.numInputs = H.shareLen κ param msgLen ∧
          f.circuit.size ≤ H.slotSizeBound κ param msgLen sizeBound ∧
          f.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound ∧
          (encMultiBoolCircuit f).length ≤ fLen) →
        (∀ s ∈ chShares, s.length = H.shareLen κ param msgLen) →
        (∀ sh ∈ auxShares, sh.length = Q ∧ ∀ a ∈ sh, a.length = H.shareLen κ param msgLen) →
        combinedViewWidth (H.encParam param).length sp.recAux.length Q auxShares.length wSlot ≤
          wTotal →
        (∀ m₀ m₁ : List Bool, m₀.length = m₁.length →
          m₀.length ≤ H.slotOutBound κ param msgLen sizeBound →
          CircuitIndistinguishableAt wSke (T + packCost + skeCost) errSke
            (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₀))
            (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₁))) →
        (∀ (ch : FEChallenge) (aux : List (List Bool)),
          ch.Admissible S' → ch.circuit.numInputs = l' →
          ch.circuit.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound →
          aux.length = auxShares.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
          E.IsINDAt κ S' wSlot (T + packCost) errFE ch aux) →
        CircuitIndistinguishableAt wTotal T (errSke + errFE)
          ((ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
            sp chShares auxShares (fun j => if j = i then .real else baseModes j))).map
            (packCombinedView (H.encParam param) auxShares.length sp.recAux))
          ((ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
            sp chShares auxShares (fun j => if j = i then .trojanFull else baseModes j))).map
            (packCombinedView (H.encParam param) auxShares.length sp.recAux)) := by
  obtain ⟨pSke₀, hpSkePoly, hpSkeMono, hHop1⟩ :=
    slotViewWithMode_real_to_trojanKey (H := H) hE hS_ppt
  obtain ⟨pPack, hpPackPoly, hpPackMono, hLift⟩ := slotViewsDist_ind_of_slot_at
  refine ⟨fun n => pSke₀ (3 * (n + 1) ^ 2), pPack, hpSkePoly.comp (by fun_prop),
    fun _ _ hab => hpSkeMono (by gcongr), hpPackPoly, hpPackMono,
    fun {κ sizeBound wSke wSlot wTotal T fLen i errSke errFE} param msgLen sp chShares auxShares
      baseModes => ?_⟩
  intro Q l' S' packCost skeCost hSpLen hChLen hiQ hCircs hChBits hAuxSh hWidth hSKE hFE
  have hSlotLen := slotViewWithMode_getD_length_le hS_corr hSpLen hChLen
    (fun f hf => let ⟨h1, h2, h3, _⟩ := hCircs f hf; ⟨h1, h2, h3⟩) hChBits hAuxSh hFE
  let slotProg (j : ℕ) := slotViewWithMode E H S κ sizeBound param msgLen (baseModes j)
    (sp.slotCircuits.getD j emptyCircuit) (chShares.getD j [])
    (auxShares.map fun sh => sh.getD j [])
  let fI := sp.slotCircuits.getD i emptyCircuit
  let sI := chShares.getD i []
  let auxI := auxShares.map fun sh => sh.getD i []
  have hEq (m : SlotMode) :
      slotViewsDistWithMode E H S κ sizeBound param msgLen sp chShares auxShares
          (fun j => if j = i then m else baseModes j) =
        (List.range Q).mapM fun j =>
          if j = i then slotViewWithMode E H S κ sizeBound param msgLen m fI sI auxI
          else slotProg j :=
    List.mapM_congr_left fun j _ => by by_cases hj : j = i <;> simp [hj, slotProg, fI, sI, auxI]
  rw [hEq .real, hEq .trojanFull]
  have hiSp : i < sp.slotCircuits.length := hiQ.trans_eq hSpLen.symm
  have hiCh : i < chShares.length := hiQ.trans_eq hChLen.symm
  have hfIMem : fI ∈ sp.slotCircuits := by
    simp only [fI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiSp, Option.getD_some]
    exact List.getElem_mem hiSp
  obtain ⟨hfIn, hfSize, hfOut, hfEncLen⟩ := hCircs fI hfIMem
  have hsILen : sI.length = H.shareLen κ param msgLen := by
    simp only [sI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiCh, Option.getD_some]
    exact hChBits _ (List.getElem_mem hiCh)
  have hAuxILen : ∀ a ∈ auxI, a.length = H.shareLen κ param msgLen := fun a ha => by
    obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hshL, hshB⟩ := hAuxSh sh hsh
    have hiSh : i < sh.length := hiQ.trans_eq hshL.symm
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiSh, Option.getD_some]
    exact hshB _ (List.getElem_mem hiSh)
  have hStep2 := slotViewWithMode_trojanKey_to_trojanFull hS_corr param msgLen fI sI auxI
    hfIn hfSize hfOut hsILen hAuxILen fun ch aux hAdm hIn hOut hLen hAux =>
      hFE ch aux hAdm hIn hOut (by simpa [auxI] using hLen) hAux
  have hEncAuxLe : (encList encBits auxI).length ≤
      auxShares.length * (2 * H.shareLen κ param msgLen + 1) :=
    (length_encList_le encBits auxI fun a ha => by
      simpa only [Turing.MultiTapeTM.encBits_apply] using (hAuxILen a ha).le).trans
      (by simp [auxI])
  have hStep1 := hHop1 param msgLen fI sI auxI (hSlotLen i hiQ .real) hStep2.1
    ((hSKE (List.replicate fI.numOutputs false) (fI.evalList sI)
      (by simp [MultiBoolCircuit.evalList]) (by simpa using hfOut)).mono
      (Nat.add_le_add_left (hpSkeMono (by dsimp only [l', S']; nlinarith)) _) le_rfl)
  exact hLift (H.encParam param) sp.recAux slotProg _ _ hiQ hWidth
    (fun j hj _ => hSlotLen j hj (baseModes j)) (hStep1.trans hStep2)

/-- **Multi-slot Trojan hybrid switching (`slotViewsDist_switch_subset`)**: switches any list
`secSlots : List ℕ` of slots (`∀ i ∈ secSlots, i < Q`, without requiring `secSlots.Nodup`) from
`.real` mode to `.trojanFull` mode via `|secSlots|` per-slot SKE + base-FE hops, incurring total
error `secSlots.length * (errSke + errFE)` with internal monotone polynomial size overheads. -/
theorem slotViewsDist_switch_subset {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hS_ppt : S.IsPPT) (hS_corr : S.Correct) :
    ∃ (pSke pPack : ℕ → ℕ),
      PolynomiallyBounded pSke ∧ Monotone pSke ∧
      PolynomiallyBounded pPack ∧ Monotone pPack ∧
      ∀ {κ sizeBound wSke wSlot wTotal T fLen : ℕ} {errSke errFE : ℝ≥0}
        (param : H.Param) (msgLen : ℕ) (sp : CircuitSplit)
        (chShares : List (List Bool)) (auxShares : List (List (List Bool)))
        (secSlots : List ℕ),
        let Q := H.numShares κ param
        let l' := trojanShareLen H S κ param msgLen
        let S' := trojanSlotSizeBound H S κ param msgLen sizeBound
        let packCost := pPack ((H.encParam param).length + auxShares.length + sp.recAux.length +
          Q + wSlot + wTotal)
        let skeCost := pSke (κ + l' + S' + fLen + H.shareLen κ param msgLen + auxShares.length +
          wSke + wSlot)
        sp.slotCircuits.length = Q →
        chShares.length = Q →
        (∀ f ∈ sp.slotCircuits, f.numInputs = H.shareLen κ param msgLen ∧
          f.circuit.size ≤ H.slotSizeBound κ param msgLen sizeBound ∧
          f.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound ∧
          (encMultiBoolCircuit f).length ≤ fLen) →
        (∀ s ∈ chShares, s.length = H.shareLen κ param msgLen) →
        (∀ sh ∈ auxShares, sh.length = Q ∧ ∀ a ∈ sh, a.length = H.shareLen κ param msgLen) →
        (∀ i ∈ secSlots, i < Q) →
        combinedViewWidth (H.encParam param).length sp.recAux.length Q auxShares.length wSlot ≤
          wTotal →
        (∀ m₀ m₁ : List Bool, m₀.length = m₁.length →
          m₀.length ≤ H.slotOutBound κ param msgLen sizeBound →
          CircuitIndistinguishableAt wSke (T + packCost + skeCost) errSke
            (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₀))
            (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₁))) →
        (∀ (ch : FEChallenge) (aux : List (List Bool)),
          ch.Admissible S' → ch.circuit.numInputs = l' →
          ch.circuit.numOutputs ≤ H.slotOutBound κ param msgLen sizeBound →
          aux.length = auxShares.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
          E.IsINDAt κ S' wSlot (T + packCost) errFE ch aux) →
        CircuitIndistinguishableAt wTotal T (secSlots.length * (errSke + errFE))
          ((ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
            sp chShares auxShares (fun _ => .real))).map
            (packCombinedView (H.encParam param) auxShares.length sp.recAux))
          ((ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
            sp chShares auxShares (fun i => if i ∈ secSlots then .trojanFull else .real))).map
            (packCombinedView (H.encParam param) auxShares.length sp.recAux)) := by
  obtain ⟨pSke, pPack, hpSkePoly, hpSkeMono, hpPackPoly, hpPackMono, hOne⟩ :=
    slotViewsDist_switch_one (H := H) hE hS_ppt hS_corr
  refine ⟨pSke, pPack, hpSkePoly, hpSkeMono, hpPackPoly, hpPackMono,
    fun {κ sizeBound wSke wSlot wTotal T fLen errSke errFE} param msgLen sp chShares auxShares
      secSlots => ?_⟩
  intro Q l' S' packCost skeCost hSpLen hChLen hCircs hChBits hAuxSh hSecLt hWidth hSKE hFE
  have hSlotLen := slotViewWithMode_getD_length_le hS_corr hSpLen hChLen
    (fun f hf => let ⟨h1, h2, h3, _⟩ := hCircs f hf; ⟨h1, h2, h3⟩) hChBits hAuxSh hFE
  let hyb (r : ℕ) : PMF (List Bool) :=
    (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
      sp chShares auxShares (fun j => if j ∈ secSlots.take r then .trojanFull else .real))).map
      (packCombinedView (H.encParam param) auxShares.length sp.recAux)
  have hHybLen (r : ℕ) : ∀ bs ∈ (hyb r).support, bs.length ≤ wTotal := fun bs hbs => by
    obtain ⟨views, hviews, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    have hF := (ProbComp.mem_support_mapM_iff _ _ _).mp hviews
    refine (length_packCombinedView_le (by simpa [List.length_range] using hF.length_eq.symm.le)
      fun v hv => ?_).trans hWidth
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hkQ : k < Q := by have := hF.length_eq; simp at this; omega
    have hmem := (List.forall₂_iff_get.mp hF).2 k (by simpa [List.length_range] using hkQ) hk
    simp only [List.get_eq_getElem, List.getElem_range] at hmem
    exact hSlotLen k hkQ _ _ hmem
  have hFinal : hyb secSlots.length =
      (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
        sp chShares auxShares (fun i => if i ∈ secSlots then .trojanFull else .real))).map
        (packCombinedView (H.encParam param) auxShares.length sp.recAux) := by simp [hyb]
  rw [← hFinal]
  refine CircuitIndistinguishableAt.hybrid hyb secSlots.length (errSke + errFE) (hHybLen 0)
    fun r hr => ?_
  set i := secSlots[r]
  have hiQ : i < Q := hSecLt i (List.getElem_mem hr)
  have hTakeSucc : secSlots.take (r + 1) = secSlots.take r ++ [i] :=
    List.take_succ_eq_append_getElem hr
  by_cases hAlready : i ∈ secSlots.take r
  · have hEqHyb : hyb (r + 1) = hyb r := by
      simp only [hyb, hTakeSucc, List.mem_append, List.mem_singleton]
      have hiff : ∀ j, (j ∈ secSlots.take r ∨ j = i) ↔ j ∈ secSlots.take r := fun j =>
        ⟨fun h => h.elim id (· ▸ hAlready), Or.inl⟩
      simp only [hiff]
    rw [hEqHyb]
    exact CircuitIndistinguishableAt.refl (hHybLen r)
  · have hEq0 : hyb r = (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
        sp chShares auxShares (fun j =>
          if j = i then .real else if j ∈ secSlots.take r then .trojanFull else .real))).map
        (packCombinedView (H.encParam param) auxShares.length sp.recAux) :=
      congrArg (PMF.map _) <| congrArg ProbComp.eval <| List.mapM_congr_left fun j _ => by
        by_cases hj : j = i <;> simp [hj, hAlready]
    have hEq1 : hyb (r + 1) = (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound param msgLen
        sp chShares auxShares (fun j =>
          if j = i then .trojanFull else if j ∈ secSlots.take r then .trojanFull else .real))).map
        (packCombinedView (H.encParam param) auxShares.length sp.recAux) :=
      congrArg (PMF.map _) <| congrArg ProbComp.eval <| List.mapM_congr_left fun j _ => by
        by_cases hj : j = i <;> simp [hj, hTakeSucc]
    rw [hEq0, hEq1]
    exact hOne (i := i) param msgLen sp chShares auxShares
      (fun j => if j ∈ secSlots.take r then .trojanFull else .real)
      hSpLen hChLen hiQ hCircs hChBits hAuxSh hWidth hSKE hFE

/-! ### `SetHSS` selective-privacy game and homogeneous parallel-combiner security -/

/-- Output view of the Kitagawa-Nishimaki (`arXiv:2209.13081`, Def. 2.15, p. 14) selective-privacy
`SetHSS` game on `(C, msg, secSlots)`: framed `H.encParam param`, circuit split `sp`, and per-slot
leakage (`f_i(s_i)` for `i ∈ secSlots`, raw share `s_i` for `i ∉ secSlots`). -/
structure SetHSSView where
  /-- Framed `SetHSS` setup parameter word `H.encParam param`. -/
  hssParamWord : List Bool
  /-- Circuit split `(slotCircuits, recAux)`. -/
  split : CircuitSplit
  /-- Per-slot payloads: `f_i.evalList s_i` for `i ∈ secSlots`, `s_i` otherwise. -/
  slotPayloads : List (List Bool)

/-- Framed binary encoding of `SetHSSView`. -/
enc_structure encSetHSSView : SetHSSView where
  hssParamWord : encBits, split : encCircuitSplit, slotPayloads : (encList encBits)

/-- Typed `ProbComp` sampling a `SetHSSView` in the Kitagawa-Nishimaki (`arXiv:2209.13081`,
Def. 2.15, p. 14) selective-privacy `SetHSS` game. -/
@[expose] noncomputable def setHSSSelectiveView (H : CircuitSetHSS) (κ : ℕ)
    (C : MultiBoolCircuit) (msg : List Bool) (secSlots : List ℕ) : ProbComp SetHSSView := do
  let param ← H.setup κ
  let sp ← H.splitCircuit κ param C
  let shares ← H.share κ param msg
  let payloads := (List.range (H.numShares κ param)).map fun i =>
    let f := sp.slotCircuits.getD i emptyCircuit
    let s := shares.getD i []
    if i ∈ secSlots then f.evalList s else s
  pure ⟨H.encParam param, sp, payloads⟩

/-- **Encoded selective-privacy `SetHSS` game** (Kitagawa-Nishimaki, `arXiv:2209.13081`,
Def. 2.15, p. 14): reveals `(H.encParam param, sp)` plus `f_i(s_i)` on `i ∈ secSlots` and raw
shares `s_i` on `i ∉ secSlots`. -/
@[expose] noncomputable def setHSSSelectiveGame (H : CircuitSetHSS) (κ : ℕ)
    (C : MultiBoolCircuit) (msg : List Bool) (secSlots : List ℕ) : PMF (List Bool) :=
  (ProbComp.eval (setHSSSelectiveView H κ C msg secSlots)).map encSetHSSView

/-- Auxiliary parameters for the PPT reduction from `setHSSSelectiveGame` to the Trojan hybrid. -/
structure HssRedAux where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Input message length `C.numInputs` (unary). -/
  msgLen : ℕ
  /-- Circuit gate-count bound `sizeBound` (unary). -/
  sizeBound : ℕ
  /-- Additional honest messages `auxMsgs` encrypted under the same combined `msk`. -/
  auxMsgs : List (List Bool)
  /-- List of secure slot indices `secSlots` switched to `.trojanFull`. -/
  secSlots : List ℕ

/-- Framed binary encoding of `HssRedAux`. -/
enc_structure encHssRedAux : HssRedAux where
  secParam : encUnary, msgLen : encUnary, sizeBound : encUnary,
  auxMsgs : (encList encBits), secSlots : (encList encUnary)

/-- PPT post-processor mapping a `SetHSSView` directly to the Trojan-hybrid combined FE view
(no raw challenge share `s_i` needed on `i ∈ aux.secSlots`). -/
@[expose] noncomputable def renderTrojanFromSetHSSView (E : CompactSKFE) (H : CircuitSetHSS)
    (S : TrojanSKE) (aux : HssRedAux) (v : SetHSSView) : ProbComp (List Bool) := do
  let param := H.decParam v.hssParamWord
  let auxShares ← aux.auxMsgs.mapM (H.share aux.secParam param)
  let slotViews ← (List.range (H.numShares aux.secParam param)).mapM fun i => do
    let l' := trojanShareLen H S aux.secParam param aux.msgLen
    let S' := trojanSlotSizeBound H S aux.secParam param aux.msgLen aux.sizeBound
    let f := v.split.slotCircuits.getD i emptyCircuit
    let payload := v.slotPayloads.getD i []
    let auxI := auxShares.map fun sh => sh.getD i []
    let msk ← E.setup aux.secParam l' S'
    let K ← S.keyGen aux.secParam
    let skeMsg := if i ∈ aux.secSlots then payload else List.replicate f.numOutputs false
    let sct ← S.enc aux.secParam K skeMsg
    let sk ← E.keyGen aux.secParam msk
      (trojanCircuit f (S.decCircuit aux.secParam sct f.numOutputs))
    let pad0 := List.replicate (S.keyLen aux.secParam) false ++ [false]
    let ctMsg := if i ∈ aux.secSlots then
      List.replicate (H.shareLen aux.secParam param aux.msgLen) false ++ K ++ [true]
      else payload ++ pad0
    let ct ← E.enc aux.secParam msk ctMsg
    let auxCts ← auxI.mapM fun a => E.enc aux.secParam msk (a ++ pad0)
    pure (encSKFEView ⟨sk, ct, auxCts⟩)
  pure (packCombinedView v.hssParamWord aux.auxMsgs.length v.split.recAux slotViews)

private structure TrojanSlotIn where
  aux : HssRedAux
  view : SetHSSView
  auxShares : List (List (List Bool))
  idx : ℕ

private enc_structure encTrojanSlotIn : TrojanSlotIn where
  aux : encHssRedAux, view : encSetHSSView, auxShares : (encList (encList encBits)),
  idx : encUnary

private structure TrojanSlotMid where
  inp : TrojanSlotIn
  msk : List Bool
  skeKey : List Bool

private enc_structure encTrojanSlotMid : TrojanSlotMid where
  inp : encTrojanSlotIn, msk : encBits, skeKey : encBits

private structure HssViewIn where
  aux : HssRedAux
  view : SetHSSView

private enc_structure encHssViewIn : HssViewIn where
  aux : encHssRedAux, view : encSetHSSView

private noncomputable def renderTrojanSlotSetup (E : CompactSKFE) (H : CircuitSetHSS)
    (S : TrojanSKE) (inp : TrojanSlotIn) : ProbComp TrojanSlotMid := do
  let param := H.decParam inp.view.hssParamWord
  let msk ← E.setup inp.aux.secParam (trojanShareLen H S inp.aux.secParam param inp.aux.msgLen)
    (trojanSlotSizeBound H S inp.aux.secParam param inp.aux.msgLen inp.aux.sizeBound)
  let K ← S.keyGen inp.aux.secParam
  pure ⟨inp, msk, K⟩

private noncomputable def renderTrojanSlotFinish (E : CompactSKFE) (H : CircuitSetHSS)
    (S : TrojanSKE) (mid : TrojanSlotMid) : ProbComp (List Bool) := do
  let inp := mid.inp
  let f := inp.view.split.slotCircuits.getD inp.idx emptyCircuit
  let payload := inp.view.slotPayloads.getD inp.idx []
  let skeMsg := if inp.idx ∈ inp.aux.secSlots then payload else List.replicate f.numOutputs false
  let sct ← S.enc inp.aux.secParam mid.skeKey skeMsg
  let sk ← E.keyGen inp.aux.secParam mid.msk
    (trojanCircuit f (S.decCircuit inp.aux.secParam sct f.numOutputs))
  let pad0 := List.replicate (S.keyLen inp.aux.secParam) false ++ [false]
  let ctPlain := if inp.idx ∈ inp.aux.secSlots then
    List.replicate (H.shareLen inp.aux.secParam (H.decParam inp.view.hssParamWord)
      inp.aux.msgLen) false ++ mid.skeKey ++ [true]
    else payload ++ pad0
  let cts ← renderSlotCts E S ⟨inp.aux.secParam, mid.msk, ctPlain,
    inp.auxShares.map fun sh => sh.getD inp.idx []⟩
  pure (encSKFEView ⟨sk, cts.1, cts.2⟩)

private def trojanSlotSetupIn (H : CircuitSetHSS) (S : TrojanSKE)
    (q : TrojanSlotIn) : FESetupInput :=
  ⟨q.aux.secParam,
    trojanShareLen H S q.aux.secParam (H.decParam q.view.hssParamWord) q.aux.msgLen,
    trojanSlotSizeBound H S q.aux.secParam (H.decParam q.view.hssParamWord)
      q.aux.msgLen q.aux.sizeBound⟩

private def trojanSlotCirc (m : TrojanSlotMid) : MultiBoolCircuit :=
  m.inp.view.split.slotCircuits.getD m.inp.idx emptyCircuit

private def trojanSlotSkeMsg (m : TrojanSlotMid) : List Bool :=
  if m.inp.idx ∈ m.inp.aux.secSlots then m.inp.view.slotPayloads.getD m.inp.idx []
  else List.replicate (trojanSlotCirc m).numOutputs false

private def trojanSlotCtsIn (H : CircuitSetHSS) (S : TrojanSKE)
    (r : (TrojanSlotMid × List Bool) × List Bool) : SlotCtsIn :=
  ⟨r.1.1.inp.aux.secParam, r.1.1.msk,
    if r.1.1.inp.idx ∈ r.1.1.inp.aux.secSlots then
      List.replicate (H.shareLen r.1.1.inp.aux.secParam
        (H.decParam r.1.1.inp.view.hssParamWord) r.1.1.inp.aux.msgLen) false ++
        r.1.1.skeKey ++ [true]
    else r.1.1.inp.view.slotPayloads.getD r.1.1.inp.idx [] ++
      (List.replicate (S.keyLen r.1.1.inp.aux.secParam) false ++ [false]),
    r.1.1.inp.auxShares.map fun sh => sh.getD r.1.1.inp.idx []⟩

private noncomputable def renderTrojanStaged (E : CompactSKFE) (H : CircuitSetHSS)
    (S : TrojanSKE) (inp : HssViewIn) : ProbComp (List Bool) := do
  let param := H.decParam inp.view.hssParamWord
  let auxShares ← inp.aux.auxMsgs.mapM (H.share inp.aux.secParam param)
  let slotViews ← (List.range (H.numShares inp.aux.secParam param)).mapM fun i =>
    renderTrojanSlotSetup E H S ⟨inp.aux, inp.view, auxShares, i⟩ >>=
      renderTrojanSlotFinish E H S
  pure (packCombinedView inp.view.hssParamWord inp.aux.auxMsgs.length inp.view.split.recAux
    slotViews)

private theorem renderTrojanSlotSetup_isPPT {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) :
    IsPPTOn encTrojanSlotIn encTrojanSlotMid (renderTrojanSlotSetup E H S) := by
  have _ := hH.decParam_poly
  have _ := hH.shareLen_poly
  have _ := hS.keyLen_poly
  have _ := hS.decSizeBound_poly
  have hParam : ComputableInPolyTime (fun q : TrojanSlotIn =>
      ((⟨q.aux.secParam, q.aux.msgLen, q.aux.sizeBound⟩ : FESetupInput),
        H.decParam q.view.hssParamWord)) encTrojanSlotIn (encProd encFESetupInput H.encParam) := by
    polytime
  have _ := hH.slotSizeBound_poly.comp' hParam
  have _ := hH.slotOutBound_poly.comp' hParam
  have _ : IsPPTOn encTrojanSlotIn encBits (fun q => E.setup (trojanSlotSetupIn H S q).secParam
      (trojanSlotSetupIn H S q).msgLen (trojanSlotSetupIn H S q).sizeBound) :=
    hE.setup_ppt.preprocess (prepare := trojanSlotSetupIn H S)
      (by polytime [trojanSlotSetupIn, trojanShareLen, trojanSlotSizeBound])
  have _ : IsPPTOn (encProd encTrojanSlotIn encBits) encBits
      (fun q => S.keyGen q.1.aux.secParam) := hS.keyGen_ppt.preprocess (by polytime)
  realize_ppt [renderTrojanSlotSetup]

private theorem renderTrojanSlotFinish_isPPT {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) :
    IsPPTOn encTrojanSlotMid encBits (renderTrojanSlotFinish E H S) := by
  have _ := hH.decParam_poly
  have _ := hH.shareLen_poly
  have _ := hS.keyLen_poly
  have _ := computableInPolyTime_numOutputs
  have _ := ComputableInPolyTime.listGetD (encA := encMultiBoolCircuit)
    (encL := encList encMultiBoolCircuit) emptyCircuit
  have hMem : ComputableInPolyTime
      (fun m : TrojanSlotMid => decide (m.inp.idx ∈ m.inp.aux.secSlots))
      encTrojanSlotMid encBool := by polytime
  have _ : IsPPTOn encTrojanSlotMid encBits
      (fun m => S.enc m.inp.aux.secParam m.skeKey (trojanSlotSkeMsg m)) :=
    hS.enc_ppt.preprocess (prepare := fun m : TrojanSlotMid =>
      ((m.inp.aux.secParam, m.skeKey), trojanSlotSkeMsg m))
      (by polytime [trojanSlotSkeMsg, trojanSlotCirc])
  have hTroj : ComputableInPolyTime (fun p : TrojanSlotMid × List Bool =>
      trojanCircuit (trojanSlotCirc p.1)
        (S.decCircuit p.1.inp.aux.secParam p.2 (trojanSlotCirc p.1).numOutputs))
      (encProd encTrojanSlotMid encBits) encMultiBoolCircuit :=
    computableInPolyTime_trojanCircuit (by polytime [trojanSlotCirc])
      (hS.keyLen_poly.comp' (by polytime))
      (hS.decCircuit_code_poly.comp' (by polytime [trojanSlotCirc] :
        ComputableInPolyTime (fun p : TrojanSlotMid × List Bool =>
          ((p.1.inp.aux.secParam, p.2), (trojanSlotCirc p.1).numOutputs))
          (encProd encTrojanSlotMid encBits) (encProd (encProd encUnary encBits) encUnary)))
  have _ : IsPPTOn (encProd encTrojanSlotMid encBits) encBits (fun p =>
      E.keyGen p.1.inp.aux.secParam p.1.msk (trojanCircuit (trojanSlotCirc p.1)
        (S.decCircuit p.1.inp.aux.secParam p.2 (trojanSlotCirc p.1).numOutputs))) :=
    hE.keyGen_ppt.preprocess (prepare := fun p : TrojanSlotMid × List Bool =>
      ⟨p.1.inp.aux.secParam, p.1.msk, trojanCircuit (trojanSlotCirc p.1)
        (S.decCircuit p.1.inp.aux.secParam p.2 (trojanSlotCirc p.1).numOutputs)⟩) (by polytime)
  have _ : IsPPTOn (encProd (encProd encTrojanSlotMid encBits) encBits)
      (encProd encBits (encList encBits)) (fun r => renderSlotCts E S (trojanSlotCtsIn H S r)) :=
    (renderSlotCts_isPPT hE hS).preprocess (prepare := trojanSlotCtsIn H S) (by
      have _ := hMem.comp' (by polytime :
        ComputableInPolyTime (fun r : (TrojanSlotMid × List Bool) × List Bool => r.1.1)
          (encProd (encProd encTrojanSlotMid encBits) encBits) encTrojanSlotMid)
      polytime [trojanSlotCtsIn])
  have _ : ComputableInPolyTime encSKFEView encSKFEView encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  realize_ppt [renderTrojanSlotFinish]

/-- `renderTrojanFromSetHSSView` is uniform strict PPT. -/
theorem renderTrojanFromSetHSSView_isPPT {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) :
    IsPPTOn (encProd encHssRedAux encSetHSSView) encBits
      (fun p => renderTrojanFromSetHSSView E H S p.1 p.2) := by
  have _ := hH.decParam_poly
  have _ := hH.numShares_poly
  have hSlot : IsPPTOn encTrojanSlotIn encBits
      (fun inp => renderTrojanSlotSetup E H S inp >>= renderTrojanSlotFinish E H S) :=
    (renderTrojanSlotSetup_isPPT hE hH hS).bind
      ((renderTrojanSlotFinish_isPPT hE hH hS).preprocess (by polytime))
  have _ : ComputableInPolyTime
      (fun a : (HssViewIn × List (List (List Bool))) × List (List Bool) =>
        packCombinedView a.1.1.view.hssParamWord a.1.1.aux.auxMsgs.length
          a.1.1.view.split.recAux a.2)
      (encProd (encProd encHssViewIn (encList (encList encBits))) (encList encBits)) encBits :=
    (packCombinedView_polyTime.comp (by polytime :
      ComputableInPolyTime (fun a : (HssViewIn × List (List (List Bool))) × List (List Bool) =>
        (⟨a.1.1.view.hssParamWord, a.1.1.aux.auxMsgs.length, a.1.1.view.split.recAux, a.2⟩ :
          PackViewInput))
        (encProd (encProd encHssViewIn (encList (encList encBits))) (encList encBits))
        encPackViewInput)).of_enc_eq fun _ => rfl
  have _ : IsPPTOn encHssViewIn (encList (encList encBits)) (fun inp =>
      inp.aux.auxMsgs.mapM (H.share inp.aux.secParam (H.decParam inp.view.hssParamWord))) :=
    IsPPTOn.mapMWith (hH.share_ppt.preprocess (prepare := fun q : HssViewIn × List Bool =>
      ((q.1.aux.secParam, H.decParam q.1.view.hssParamWord), q.2)) (by polytime)) (by polytime)
  have _ : IsPPTOn (encProd encHssViewIn (encList (encList encBits))) (encList encBits)
      (fun st => (List.range (H.numShares st.1.aux.secParam
        (H.decParam st.1.view.hssParamWord))).mapM fun i =>
          renderTrojanSlotSetup E H S ⟨st.1.aux, st.1.view, st.2, i⟩ >>=
            renderTrojanSlotFinish E H S) :=
    IsPPTOn.mapMWith (hSlot.preprocess
      (prepare := fun q : (HssViewIn × List (List (List Bool))) × ℕ =>
        ⟨q.1.1.aux, q.1.1.view, q.1.2, q.2⟩) (by polytime)) (by polytime)
  have hStaged : IsPPTOn encHssViewIn encBits (renderTrojanStaged E H S) := by
    realize_ppt [renderTrojanStaged]
  refine (hStaged.preprocess (prepare := fun p : HssRedAux × SetHSSView => ⟨p.1, p.2⟩)
    (by polytime)).congr fun ⟨aux, v⟩ => ?_
  simp only [renderTrojanStaged, renderTrojanFromSetHSSView, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun auxSh _ => ?_
  congr 1
  rw [ProbComp.eval_mapM, ProbComp.eval_mapM]
  exact List.mapM_congr_left fun i _ => by
    simp only [Function.comp_apply, renderTrojanSlotSetup, renderTrojanSlotFinish,
      renderSlotCts, pmf_norm]

/-- Feeding `setHSSSelectiveView` into `renderTrojanFromSetHSSView` produces the exact Trojan
hybrid distribution with slots `i ∈ secSlots` in `.trojanFull` mode and others in `.real` mode. -/
theorem bind_renderTrojanFromSetHSSView_eq {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (κ sizeBound : ℕ) (C : MultiBoolCircuit) (msg : List Bool)
    (auxMsgs : List (List Bool)) (secSlots : List ℕ) :
    (ProbComp.eval (setHSSSelectiveView H κ C msg secSlots)).bind
      (fun v => ProbComp.eval
        (renderTrojanFromSetHSSView E H S ⟨κ, C.numInputs, sizeBound, auxMsgs, secSlots⟩ v)) =
    (ProbComp.eval (sampleCombinedShares H κ C msg auxMsgs)).bind fun st =>
      (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound st.hssParam C.numInputs
        st.split st.challengeShares st.auxShares
        (fun i => if i ∈ secSlots then .trojanFull else .real))).map
        (packCombinedView (H.encParam st.hssParam) auxMsgs.length st.split.recAux) := by
  simp only [setHSSSelectiveView, renderTrojanFromSetHSSView, sampleCombinedShares,
    slotViewsDistWithMode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    H.decParam_encParam]
  refine PMF.bind_congr_on_support _ _ _ fun param _ =>
    PMF.bind_congr_on_support _ _ _ fun sp _ =>
      PMF.bind_congr_on_support _ _ _ fun chSh _ =>
        PMF.bind_congr_on_support _ _ _ fun auxSh _ => ?_
  have hMap : (List.range (H.numShares κ param)).mapM (fun i => do
        let l' := trojanShareLen H S κ param C.numInputs
        let S' := trojanSlotSizeBound H S κ param C.numInputs sizeBound
        let f := sp.slotCircuits.getD i emptyCircuit
        let payload := ((List.range (H.numShares κ param)).map fun j =>
          let fj := sp.slotCircuits.getD j emptyCircuit
          let sj := chSh.getD j []
          if j ∈ secSlots then fj.evalList sj else sj).getD i []
        let auxI := auxSh.map fun sh => sh.getD i []
        let msk ← E.setup κ l' S'
        let K ← S.keyGen κ
        let skeMsg := if i ∈ secSlots then payload else List.replicate f.numOutputs false
        let sct ← S.enc κ K skeMsg
        let sk ← E.keyGen κ msk (trojanCircuit f (S.decCircuit κ sct f.numOutputs))
        let pad0 := List.replicate (S.keyLen κ) false ++ [false]
        let ctMsg := if i ∈ secSlots then
          List.replicate (H.shareLen κ param C.numInputs) false ++ K ++ [true]
          else payload ++ pad0
        let ct ← E.enc κ msk ctMsg
        let auxCts ← auxI.mapM fun a => E.enc κ msk (a ++ pad0)
        pure (encSKFEView ⟨sk, ct, auxCts⟩)) =
      (List.range (H.numShares κ param)).mapM fun i =>
        slotViewWithMode E H S κ sizeBound param C.numInputs
          (if i ∈ secSlots then .trojanFull else .real)
          (sp.slotCircuits.getD i emptyCircuit) (chSh.getD i [])
          (auxSh.map fun sh => sh.getD i []) := by
    refine List.mapM_congr_left fun i hi => ?_
    have hiQ : i < H.numShares κ param := List.mem_range.mp hi
    have hpay : ((List.range (H.numShares κ param)).map fun j =>
          let fj := sp.slotCircuits.getD j emptyCircuit
          let sj := chSh.getD j []
          if j ∈ secSlots then fj.evalList sj else sj).getD i [] =
        if i ∈ secSlots then (sp.slotCircuits.getD i emptyCircuit).evalList (chSh.getD i [])
        else chSh.getD i [] := by simp [List.getD_eq_getElem?_getD, hiQ]
    rw [slotViewWithMode]
    by_cases him : i ∈ secSlots <;>
      simp only [hpay, him, ↓reduceIte, reduceCtorEq]
  rw [hMap, PMF.map]
  rfl

private theorem setHSSView_bounds_of_width {H : CircuitSetHSS} {κ wHSS : ℕ}
    {C : MultiBoolCircuit} {m : List Bool} {secSlots : List ℕ}
    (hBound : ∀ bs ∈ (setHSSSelectiveGame H κ C m secSlots).support, bs.length ≤ wHSS)
    {param : H.Param} (hparam : param ∈ (ProbComp.eval (H.setup κ)).support)
    {sp : CircuitSplit} (hsp : sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support) :
    (H.encParam param).length ≤ wHSS ∧ sp.recAux.length ≤ wHSS ∧
      ∀ f ∈ sp.slotCircuits, (encMultiBoolCircuit f).length ≤ wHSS := by
  obtain ⟨chSh, hchSh⟩ := (ProbComp.eval (H.share κ param m)).support_nonempty
  have hVmem : encSetHSSView ⟨H.encParam param, sp,
      (List.range (H.numShares κ param)).map fun i =>
        let f := sp.slotCircuits.getD i emptyCircuit
        let s := chSh.getD i []
        if i ∈ secSlots then f.evalList s else s⟩ ∈
      (setHSSSelectiveGame H κ C m secSlots).support := by
    rw [setHSSSelectiveGame, PMF.mem_support_map_iff]
    refine ⟨_, ?_, rfl⟩
    simp only [setHSSSelectiveView, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨param, hparam, sp, hsp, chSh, hchSh, rfl⟩
  have hVlen := hBound _ hVmem
  simp only [encSetHSSView_apply, encSetHSSViewFields, encCircuitSplit_apply,
    encCircuitSplitFields, Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
    List.length_append, length_delimit] at hVlen
  refine ⟨by omega, by omega, fun f hf => ?_⟩
  have hfl := length_le_encList_of_mem encMultiBoolCircuit hf
  omega

private theorem renderTrojanFromSetHSSView_length_le {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} {κ sizeBound wSlot wTotal : ℕ} {C : MultiBoolCircuit} {m : List Bool}
    {auxMsgs : List (List Bool)} {secSlots : List ℕ}
    (hWidth : ∀ param ∈ (ProbComp.eval (H.setup κ)).support,
      ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
        combinedViewWidth (H.encParam param).length sp.recAux.length
          (H.numShares κ param) auxMsgs.length wSlot ≤ wTotal)
    (hSlotLen : ∀ param ∈ (ProbComp.eval (H.setup κ)).support,
      ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
      ∀ chSh ∈ (ProbComp.eval (H.share κ param m)).support,
      ∀ auxSh ∈ (ProbComp.eval (auxMsgs.mapM (H.share κ param))).support,
      ∀ i < H.numShares κ param,
      ∀ v ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param C.numInputs
        (if i ∈ secSlots then .trojanFull else .real)
        (sp.slotCircuits.getD i emptyCircuit) (chSh.getD i [])
        (auxSh.map fun sh => sh.getD i []))).support, v.length ≤ wSlot)
    {v : SetHSSView} (hv : v ∈ (ProbComp.eval (setHSSSelectiveView H κ C m secSlots)).support)
    {y : List Bool} (hy : y ∈ (ProbComp.eval (renderTrojanFromSetHSSView E H S
      ⟨κ, C.numInputs, sizeBound, auxMsgs, secSlots⟩ v)).support) :
    y.length ≤ wTotal := by
  dsimp only [setHSSSelectiveView] at hv
  supp_cases hv with ⟨param, hparam, sp, hsp, chSh, hchSh, rfl⟩
  dsimp only [renderTrojanFromSetHSSView] at hy
  rw [H.decParam_encParam] at hy
  supp_cases hy with ⟨auxSh, hauxSh, views, hviews, rfl⟩
  have hF := (ProbComp.mem_support_mapM_iff _ _ _).mp hviews
  refine (length_packCombinedView_le (by simpa [List.length_range] using hF.length_eq.symm.le)
    fun u hu => ?_).trans (hWidth param hparam sp hsp)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  have hkQ : k < H.numShares κ param := by have := hF.length_eq; simp at this; omega
  have hkR : k < (List.range (H.numShares κ param)).length := by simp [hkQ]
  have hmem := (List.forall₂_iff_get.mp hF).2 k hkR hk
  have hpay : ((List.range (H.numShares κ param)).map fun j =>
        let fj := sp.slotCircuits.getD j emptyCircuit
        let sj := chSh.getD j []
        if j ∈ secSlots then fj.evalList sj else sj).getD k [] =
      if k ∈ secSlots then (sp.slotCircuits.getD k emptyCircuit).evalList (chSh.getD k [])
      else chSh.getD k [] := by simp [List.getD_eq_getElem?_getD, hkQ]
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_range] at hmem
  have hmem' : views[k] ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param C.numInputs
      (if k ∈ secSlots then .trojanFull else .real)
      (sp.slotCircuits.getD k emptyCircuit) (chSh.getD k [])
      (auxSh.map fun sh => sh.getD k []))).support := by
    rw [slotViewWithMode]
    by_cases hkm : k ∈ secSlots <;>
      simpa only [hpay, hkm, ↓reduceIte, reduceCtorEq] using hmem
  exact hSlotLen param hparam sp hsp chSh hchSh auxSh hauxSh k hkQ _ hmem'

/-- **One-sided Trojan-hybrid switch for `combineSKFE`**: switches all slots in `secSlots` of
`(combineSKFE E H S).viewDist` from `.real` to `.trojanFull` at cost
`|secSlots| * (errSke + errFE)`. -/
theorem combineSKFE_viewDist_to_trojan_subset {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} (hE : E.IsPPT) (hH_shape : H.HasShareShape)
    (hS_ppt : S.IsPPT) (hS_corr : S.Correct) :
    ∃ (pSke pPack : ℕ → ℕ),
      PolynomiallyBounded pSke ∧ Monotone pSke ∧
      PolynomiallyBounded pPack ∧ Monotone pPack ∧
      ∀ {κ sizeBound wSke wSlot wHSS wTotal T : ℕ} {errSke errFE : ℝ≥0}
        (C : MultiBoolCircuit) (msg : List Bool) (auxMsgs : List (List Bool))
        (secSlots : List ℕ),
        msg.length = C.numInputs →
        (∀ m ∈ auxMsgs, m.length = C.numInputs) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support,
          ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
            sp.slotCircuits.length = H.numShares κ param ∧
            ∀ fi ∈ sp.slotCircuits,
              fi.numInputs = H.shareLen κ param C.numInputs ∧
              fi.circuit.size ≤ H.slotSizeBound κ param C.numInputs sizeBound ∧
              fi.numOutputs ≤ H.slotOutBound κ param C.numInputs sizeBound) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support, ∀ i ∈ secSlots, i < H.numShares κ param) →
        (∀ bs ∈ (setHSSSelectiveGame H κ C msg secSlots).support, bs.length ≤ wHSS) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support,
          ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
            combinedViewWidth (H.encParam param).length sp.recAux.length
              (H.numShares κ param) auxMsgs.length wSlot ≤ wTotal) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support,
          let Q := H.numShares κ param
          let l' := trojanShareLen H S κ param C.numInputs
          let S' := trojanSlotSizeBound H S κ param C.numInputs sizeBound
          let packCost := pPack (wHSS + auxMsgs.length + wHSS + Q + wSlot + wTotal)
          let skeCost := pSke (κ + l' + S' + wHSS + H.shareLen κ param C.numInputs +
            auxMsgs.length + wSke + wSlot)
          (∀ m₀ m₁ : List Bool, m₀.length = m₁.length →
            m₀.length ≤ H.slotOutBound κ param C.numInputs sizeBound →
            CircuitIndistinguishableAt wSke (T + packCost + skeCost) errSke
              (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₀))
              (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₁))) ∧
          (∀ (ch : FEChallenge) (aux : List (List Bool)), ch.Admissible S' →
            ch.circuit.numInputs = l' →
            ch.circuit.numOutputs ≤ H.slotOutBound κ param C.numInputs sizeBound →
            aux.length = auxMsgs.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
            E.IsINDAt κ S' wSlot (T + packCost) errFE ch aux)) →
        CircuitIndistinguishableAt wTotal T (secSlots.length * (errSke + errFE))
          ((combineSKFE E H S).viewDist κ sizeBound C msg auxMsgs)
          ((ProbComp.eval (sampleCombinedShares H κ C msg auxMsgs)).bind fun st =>
            (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound st.hssParam C.numInputs
              st.split st.challengeShares st.auxShares
              (fun i => if i ∈ secSlots then .trojanFull else .real))).map
              (packCombinedView (H.encParam st.hssParam) auxMsgs.length st.split.recAux)) := by
  obtain ⟨pSke, pPack, hpSkePoly, hpSkeMono, hpPackPoly, hpPackMono, hSwitch⟩ :=
    slotViewsDist_switch_subset (H := H) hE hS_ppt hS_corr
  refine ⟨pSke, pPack, hpSkePoly, hpSkeMono, hpPackPoly, hpPackMono,
    fun {κ sizeBound wSke wSlot wHSS wTotal T errSke errFE} C msg auxMsgs secSlots
      hmLen hAux hSplitSpec hSecLt hBnd hWidth hSlotSec => ?_⟩
  rw [combineSKFE_viewDist_eq_bind_slots
    (fun param hparam x _ sh hsh => (hH_shape κ param hparam x sh hsh).1)
    (fun param hparam sp hsp => (hSplitSpec param hparam sp hsp).1)]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun st hst => ?_
  dsimp only [sampleCombinedShares] at hst
  supp_cases hst with ⟨param, hparam, sp, hsp, chSh, hchSh, auxSh, hauxSh, rfl⟩
  have hauxL : auxSh.length = auxMsgs.length :=
    ((ProbComp.mem_support_mapM_iff _ _ _).mp hauxSh).length_eq.symm
  obtain ⟨hParamW, hRecW, hCircW⟩ := setHSSView_bounds_of_width hBnd hparam hsp
  obtain ⟨hSpL, hSpCirc⟩ := hSplitSpec param hparam sp hsp
  obtain ⟨hChL, hChB⟩ := hH_shape κ param hparam msg chSh hchSh
  obtain ⟨hSkeP, hFeP⟩ := hSlotSec param hparam
  have hAuxSpec : ∀ sh ∈ auxSh, sh.length = H.numShares κ param ∧
      ∀ a ∈ sh, a.length = H.shareLen κ param C.numInputs := fun sh hsh => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsh
    have hF := (ProbComp.mem_support_mapM_iff _ _ _).mp hauxSh
    have hkA : k < auxMsgs.length := by have := hF.length_eq; omega
    have hmem := (List.forall₂_iff_get.mp hF).2 k hkA hk
    obtain ⟨h1, h2⟩ := hH_shape κ param hparam _ _ hmem
    exact ⟨h1, fun b hb => (h2 b hb).trans (congrArg _ (hAux _ (List.getElem_mem hkA)))⟩
  have hPackMono : pPack ((H.encParam param).length + auxMsgs.length + sp.recAux.length +
      H.numShares κ param + wSlot + wTotal) ≤
      pPack (wHSS + auxMsgs.length + wHSS + H.numShares κ param + wSlot + wTotal) :=
    hpPackMono (by omega)
  simpa only [hauxL] using hSwitch (fLen := wHSS) param C.numInputs sp chSh auxSh secSlots
    hSpL hChL (fun f hf => let ⟨h1, h2, h3⟩ := hSpCirc f hf; ⟨h1, h2, h3, hCircW f hf⟩)
    (fun s hs => (hChB s hs).trans (congrArg _ hmLen)) hAuxSpec (hSecLt param hparam)
    (by simpa [hauxL] using hWidth param hparam sp hsp)
    (fun m₀ m₁ hlen hle => (hSkeP m₀ m₁ hlen hle).mono (by simp only [hauxL]; omega) le_rfl)
    (fun ch aux hAdm hIn hOut hLen hAux' =>
      (hFeP ch aux hAdm hIn hOut (hLen.trans hauxL) hAux').mono (by simp only [hauxL]; omega)
        le_rfl)

/-- **Homogeneous parallel-combiner security preservation (`combineSKFE_isINDAt_of_subset`)**:
for a single base `CompactSKFE` scheme `E`, arbitrary nonlinear multi-output De Morgan circuits
`C`, any slot list `secSlots`, and arbitrary auxiliary plaintexts `auxMsgs`, `combineSKFE E H S`
preserves `(T, 2 * secSlots.length * (errSke + errFE) + errHSS)`-IND security under 1-time SKE IND,
global base FE IND (`E.IsINDAt`) on admissible Trojan challenges, and `SetHSS` selective privacy
(`setHSSSelectiveGame`), with all De Morgan reduction circuits synthesized internally and all
per-slot view length bounds derived from base FE security. The underlying per-slot hybrid and
`SetHSS` reduction primitives (`slotViewsDist_ind_of_slot_at`, `slotViewsDist_switch_subset`,
`renderTrojanFromSetHSSView_isPPT`, `combineSKFE_viewDist_to_trojan_subset`) are the building
blocks reused by downstream amplification. -/
theorem combineSKFE_isINDAt_of_subset {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hH_ppt : H.IsPPT) (hH_shape : H.HasShareShape)
    (hS_ppt : S.IsPPT) (hS_corr : S.Correct) :
    ∃ (pSke pPack pHSS : ℕ → ℕ),
      PolynomiallyBounded pSke ∧ Monotone pSke ∧
      PolynomiallyBounded pPack ∧ Monotone pPack ∧
      PolynomiallyBounded pHSS ∧ Monotone pHSS ∧
      ∀ {κ sizeBound wSke wSlot wHSS wTotal T : ℕ} {errSke errFE errHSS : ℝ≥0}
        (C : MultiBoolCircuit) (msg₀ msg₁ : List Bool) (auxMsgs : List (List Bool))
        (secSlots : List ℕ),
        msg₀.length = C.numInputs →
        msg₁.length = C.numInputs →
        (∀ m ∈ auxMsgs, m.length = C.numInputs) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support,
          ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
            sp.slotCircuits.length = H.numShares κ param ∧
            ∀ fi ∈ sp.slotCircuits,
              fi.numInputs = H.shareLen κ param C.numInputs ∧
              fi.circuit.size ≤ H.slotSizeBound κ param C.numInputs sizeBound ∧
              fi.numOutputs ≤ H.slotOutBound κ param C.numInputs sizeBound) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support, ∀ i ∈ secSlots, i < H.numShares κ param) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support,
          ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
            combinedViewWidth (H.encParam param).length sp.recAux.length
              (H.numShares κ param) auxMsgs.length wSlot ≤ wTotal) →
        (∀ param ∈ (ProbComp.eval (H.setup κ)).support,
          let Q := H.numShares κ param
          let l' := trojanShareLen H S κ param C.numInputs
          let S' := trojanSlotSizeBound H S κ param C.numInputs sizeBound
          let packCost := pPack (wHSS + auxMsgs.length + wHSS + Q + wSlot + wTotal)
          let skeCost := pSke (κ + l' + S' + wHSS + H.shareLen κ param C.numInputs +
            auxMsgs.length + wSke + wSlot)
          (∀ m₀ m₁ : List Bool, m₀.length = m₁.length →
            m₀.length ≤ H.slotOutBound κ param C.numInputs sizeBound →
            CircuitIndistinguishableAt wSke (T + packCost + skeCost) errSke
              (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₀))
              (ProbComp.eval (S.keyGen κ >>= fun K => S.enc κ K m₁))) ∧
          (∀ (ch : FEChallenge) (aux : List (List Bool)), ch.Admissible S' →
            ch.circuit.numInputs = l' →
            ch.circuit.numOutputs ≤ H.slotOutBound κ param C.numInputs sizeBound →
            aux.length = auxMsgs.length → (∀ a ∈ aux, a.length = ch.circuit.numInputs) →
            E.IsINDAt κ S' wSlot (T + packCost) errFE ch aux)) →
        CircuitIndistinguishableAt wHSS
          (T + pHSS ((encHssRedAux ⟨κ, C.numInputs, sizeBound, auxMsgs, secSlots⟩).length +
            wHSS + wTotal)) errHSS
          (setHSSSelectiveGame H κ C msg₀ secSlots)
          (setHSSSelectiveGame H κ C msg₁ secSlots) →
        (combineSKFE E H S).IsINDAt κ sizeBound wTotal T
          (2 * secSlots.length * (errSke + errFE) + errHSS) ⟨C, msg₀, msg₁⟩ auxMsgs := by
  obtain ⟨pSke, pPack, hpSkePoly, hpSkeMono, hpPackPoly, hpPackMono, hSide⟩ :=
    combineSKFE_viewDist_to_trojan_subset hE hH_shape hS_ppt hS_corr
  obtain ⟨pHSS, hpHSSPoly, hpHSSMono, hBridgeHSS⟩ :=
    circuitIndistinguishableAt_bind_of_isPPTOn (renderTrojanFromSetHSSView_isPPT hE hH_ppt hS_ppt)
  refine ⟨pSke, pPack, pHSS, hpSkePoly, hpSkeMono, hpPackPoly, hpPackMono, hpHSSPoly, hpHSSMono,
    fun {κ sizeBound wSke wSlot wHSS wTotal T errSke errFE errHSS} C msg₀ msg₁ auxMsgs secSlots
      hMsg₀ hMsg₁ hAux hSplitSpec hSecLt hWidth hSlotSec hHSS => ?_⟩
  have hLeft := hSide C msg₀ auxMsgs secSlots hMsg₀ hAux hSplitSpec hSecLt hHSS.1 hWidth hSlotSec
  have hRight := hSide C msg₁ auxMsgs secSlots hMsg₁ hAux hSplitSpec hSecLt hHSS.2.1 hWidth hSlotSec
  have hSlotLen (m : List Bool) (hm : m.length = C.numInputs) :
      ∀ param ∈ (ProbComp.eval (H.setup κ)).support,
      ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
      ∀ chSh ∈ (ProbComp.eval (H.share κ param m)).support,
      ∀ auxSh ∈ (ProbComp.eval (auxMsgs.mapM (H.share κ param))).support,
      ∀ i < H.numShares κ param,
      ∀ v ∈ (ProbComp.eval (slotViewWithMode E H S κ sizeBound param C.numInputs
        (if i ∈ secSlots then .trojanFull else .real)
        (sp.slotCircuits.getD i emptyCircuit) (chSh.getD i [])
        (auxSh.map fun sh => sh.getD i []))).support, v.length ≤ wSlot := by
    intro param hparam sp hsp chSh hchSh auxSh hauxSh i hiQ
    obtain ⟨hSpL, hSpCirc⟩ := hSplitSpec param hparam sp hsp
    obtain ⟨hChL, hChB⟩ := hH_shape κ param hparam m chSh hchSh
    have hF := (ProbComp.mem_support_mapM_iff _ _ _).mp hauxSh
    exact slotViewWithMode_getD_length_le hS_corr hSpL hChL hSpCirc
      (fun s hs => (hChB s hs).trans (congrArg _ hm))
      (fun sh hsh => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsh
        have hkA : k < auxMsgs.length := by have := hF.length_eq; omega
        obtain ⟨h1, h2⟩ := hH_shape κ param hparam _ _ ((List.forall₂_iff_get.mp hF).2 k hkA hk)
        exact ⟨h1, fun b hb => (h2 b hb).trans (congrArg _ (hAux _ (List.getElem_mem hkA)))⟩)
      (fun ch aux hAdm hIn hOut hLen hAux' =>
        (hSlotSec param hparam).2 ch aux hAdm hIn hOut (by simpa [hF.length_eq] using hLen) hAux')
      i hiQ _
  have hMid : CircuitIndistinguishableAt wTotal T errHSS
      ((ProbComp.eval (sampleCombinedShares H κ C msg₀ auxMsgs)).bind fun st =>
        (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound st.hssParam C.numInputs
          st.split st.challengeShares st.auxShares
          (fun i => if i ∈ secSlots then .trojanFull else .real))).map
          (packCombinedView (H.encParam st.hssParam) auxMsgs.length st.split.recAux))
      ((ProbComp.eval (sampleCombinedShares H κ C msg₁ auxMsgs)).bind fun st =>
        (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound st.hssParam C.numInputs
          st.split st.challengeShares st.auxShares
          (fun i => if i ∈ secSlots then .trojanFull else .real))).map
          (packCombinedView (H.encParam st.hssParam) auxMsgs.length st.split.recAux)) := by
    rw [← bind_renderTrojanFromSetHSSView_eq, ← bind_renderTrojanFromSetHSSView_eq]
    exact hBridgeHSS ⟨κ, C.numInputs, sizeBound, auxMsgs, secSlots⟩
      (fun _ hv _ hy => renderTrojanFromSetHSSView_length_le hWidth (hSlotLen msg₀ hMsg₀) hv hy)
      (fun _ hv _ hy => renderTrojanFromSetHSSView_length_le hWidth (hSlotLen msg₁ hMsg₁) hv hy)
      hHSS
  exact ((hLeft.trans hMid).trans hRight.symm).mono le_rfl (le_of_eq (by ring))

end Cslib.Crypto.Obfuscation.FE.Amplify
