/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
import CslibFrontier.Computability.WordRAM.NondetTuring.CoreQuery
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch

/-!
# Quasilinear `MultiTapeTM.ComputableInOWithOutput` verifier bounds

Assembles the memory-event emission, LSB radix sort, and sorted consistency scan stages on top of
`NondetTuring.CoreQuery` to prove unconditional quasilinear `MultiTapeTM.ComputableInOWithOutput`
time and
space bounds for `verifyAdditiveExec` and `verifyAdditiveExecList` on every certificate (valid or
malformed).

## Main results

* `Cslib.WordRAM.computableInO_verifyAdditiveExec`: unconditional quasilinear
  `ComputableInOWithOutput` bound
  for scalar-output verification.
* `Cslib.WordRAM.computableInO_verifyAdditiveExecList`: unconditional quasilinear
  `ComputableInOWithOutput`
  bound for list-output verification.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encUnary encProd encList radixSortLSB listMax
  undelimit frames streamState streamRun streamState_inv_exact length_encProd length_encList_le
  length_encNat_eq_size computableInO_streamMapWith computableInO_radixSortLSB
  encBool_length_le_two le_listMax listMax_le encList_append encBits_apply encNat_apply
  encUnary_apply length_padBits padBits_polyTime)

private abbrev TMCompO {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (T S : α → ℕ) : Prop := MultiTapeTM.ComputableInOWithOutput f encA encB T S

private abbrev TMPoly {α β : Type*} (f : α → β) (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Prop := MultiTapeTM.ComputableInPolyTime f encA encB

private theorem core_checkMemSorted :
    ∃ dc, ∀ {D Kev : ℕ}, 2 ≤ D →
      ∀ {evFn : CoreIn → List MemEvent}, CoreComp evFn (encList encMemEvent) D →
      (∀ qc, (evFn qc).length ≤ 4 * coreN qc) →
      (∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) →
      CoreComp (fun qc => checkMemSorted (evFn qc)) encBool (max D dc) := by
  have hstep : TMPoly (fun q : MemScanState × MemEvent => memScanNext q.1 q.2)
      (encProd encMemScanState encMemEvent) encMemScanState := by
    open MultiTapeTM.ComputableInPolyTime in
    have hst := fst encMemScanState encMemEvent
    have he := snd encMemScanState encMemEvent
    have hok := encMemScanState_ok_polyTime hst
    have hea := encMemEvent_addr_polyTime he
    have hev' := encMemEvent_val_polyTime he
    have hcur := (bool_and' (encMemScanState_hasPrev_polyTime hst)
      (decide_eq' (encMemScanState_prevAddr_polyTime hst) hea)).ite'
      (encMemScanState_prevVal_polyTime hst) (const 0)
    exact (encMemEvent_isWrite_polyTime he).ite'
      (encMemScanState_mk_polyTime hok (const true) hea hev')
      (encMemScanState_mk_polyTime (bool_and' hok (decide_eq' hev' hcur)) (const true) hea hcur)
  obtain ⟨dc, hfold⟩ := core_foldl_finish (fun q : MemScanState × MemEvent => memScanNext q.1 q.2)
    MemScanState.ok hstep (encMemScanState_ok_polyTime MultiTapeTM.ComputableInPolyTime.id')
  refine ⟨dc, fun {D Kev} hD {evFn} hev hlen hmax => ?_⟩
  have h := hfold (cN := 5) (K := 4 * Kev + 32) hD
    (core_const (⟨true, false, 0, 0⟩ : MemScanState) hD) hev
    (fun qc => by have := hlen qc; dsimp only [coreN] at this ⊢; omega)
    (fun qc j _ => by
      let s0 : MemScanState := ⟨true, false, 0, 0⟩
      obtain ⟨ha, hv⟩ := streamState_inv_exact (P := fun (s : MemScanState) (_ : ℕ) =>
          (encNat s.prevAddr).length ≤ Kev * coreW qc ∧ (encNat s.prevVal).length ≤ Kev * coreW qc)
        (Q := fun e => e ∈ evFn qc) (next := fun q => memScanNext q.1 q.2) (s := s0) (xs := evFn qc)
        ⟨by simp [s0], by simp [s0]⟩ (fun _ he => he)
        (fun s e _ ⟨ha, hv⟩ he => by
          have := hmax qc e he
          have := encMemEvent_addr_length_le e
          have := encMemEvent_val_length_le e
          have h0 : (encNat 0).length = 0 := by decide
          constructor <;> (simp only [memScanNext]; split_ifs <;> simp only at * <;> omega)) j
      rw [encMemScanState_apply, encMemScanStateFields, length_encProd, length_encProd,
        length_encProd]
      have hb1 :=
        encBool_length_le_two (streamState s0 (fun q => memScanNext q.1 q.2) (evFn qc) j).ok
      have hb2 :=
        encBool_length_le_two (streamState s0 (fun q => memScanNext q.1 q.2) (evFn qc) j).hasPrev
      have h1W := coreW_pos qc
      have : (4 * Kev + 32) * coreW qc = 4 * (Kev * coreW qc) + 32 * coreW qc := by ring
      dsimp only [s0] at hb1 hb2 ha hv ⊢
      omega)
    (fun qc e he => (hmax qc e he).trans (Nat.mul_le_mul_right _ (by omega)))
  exact h.of_enc_eq fun _ => rfl

private theorem core_bt_le_W (qc : CoreIn) : (qc.1.stepBound + 1).size ≤ coreW qc :=
  (Nat.size_le_size (by dsimp only [coreN]; omega : qc.1.stepBound + 1 ≤ coreN qc)).trans
    (by dsimp only [coreW]; omega)

private theorem core_keyMem_inO :
    ∃ dk, ∀ {D1 Kev : ℕ}, 2 ≤ D1 → 1 ≤ Kev →
      CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1 →
      ∀ (evFn : CoreIn → List MemEvent), CoreComp evFn (encList encMemEvent) D1 →
      (∀ qc, (evFn qc).length ≤ 4 * coreN qc) →
      (∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) →
      CoreComp (fun qc => (evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e))
        (encList (encProd encBits encMemEvent)) (max D1 dk) := by
  obtain ⟨dk, hkeyMap⟩ := computableInO_streamMapWith
    (fun p : ℕ × MemEvent => (memEventKey p.1 p.2, p.2)) (by
      open MultiTapeTM.ComputableInPolyTime in
      have hbt := fst encUnary encMemEvent
      have he := snd encUnary encMemEvent
      exact (bitsAppend (padBits_polyTime.comp
        (hbt.prod (natBits.comp (encMemEvent_time_polyTime he))))
        (natBits.comp (encMemEvent_addr_polyTime he))).prod he)
  refine ⟨dk, fun {D1 Kev} hD1 hKev hbtW evFn hev hlen_ev hmax_ev => ?_⟩
  let Dk := max D1 dk
  refine (hkeyMap.comp (core_prod_same hD1 hbtW hev)).weaken_same
    (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) fun qc => ?_
  dsimp only
  have hT := coreT_mono_exp (le_max_left D1 dk) qc
  have h1W := coreW_pos qc
  have hbt := core_bt_le_W qc
  have hm := listMax_le (hmax_ev qc)
  have hlen5 : (evFn qc).length + 1 ≤ 5 * coreN qc := by
    have := hlen_ev qc
    dsimp only [coreN] at this ⊢
    omega
  have hmul := core_mul_pow_T (cN := 5) (c := Kev + 2) (D := Dk) (by omega) (le_max_right D1 dk)
    hlen5 (show (encUnary (qc.1.stepBound + 1).size).length +
        listMax (fun e => (encMemEvent e).length) (evFn qc) + 1 ≤ (Kev + 2) * coreW qc by
      rw [encUnary_apply, List.length_replicate]
      nlinarith)
  have hpair : (encProd encUnary (encList encMemEvent)
      ((qc.1.stepBound + 1).size, evFn qc)).length ≤ (12 * Kev + 4) * coreT Dk qc := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    dsimp only
    have h1 := core_encList_le encMemEvent (D := Dk) (cN := 4) (K := Kev) (by omega) hKev
      (hlen_ev qc) (hmax_ev qc)
    have h2 : 2 * (qc.1.stepBound + 1).size + 1 ≤ 4 * coreT Dk qc :=
      (by have := coreN_pos qc; nlinarith :
        2 * (qc.1.stepBound + 1).size + 1 ≤ 4 * (coreN qc * coreW qc)).trans
        (Nat.mul_le_mul_left 4 (coreNW_le_coreT (by omega) qc))
    have : (12 * Kev + 4) * coreT Dk qc = 3 * 4 * Kev * coreT Dk qc + 4 * coreT Dk qc := by ring
    omega
  have hsp : (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) * (coreT Dk qc + 1) =
      5 * (Kev + 2) ^ Dk * coreT Dk qc + (12 * Kev + 4) * coreT Dk qc + 12 * coreT Dk qc +
        (5 * (Kev + 2) ^ Dk + 12 * Kev + 16) := by ring
  dsimp only [Dk] at hT hmul hpair hsp ⊢
  omega

private theorem memEventKey_pair_len_le {Kev : ℕ} {qc : CoreIn}
    {L : List MemEvent} (hmax : ∀ e ∈ L, (encMemEvent e).length ≤ Kev * coreW qc)
    {p : List Bool × MemEvent}
    (hp : p ∈ L.map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)) :
    (encProd encBits encMemEvent p).length ≤ (3 * Kev + 3) * coreW qc := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  rw [length_encProd, encBits_apply]
  dsimp only
  have hkl : (memEventKey (qc.1.stepBound + 1).size e).length =
      (qc.1.stepBound + 1).size + (encNat e.addr).length := by
    rw [memEventKey, List.length_append, length_padBits, encNat_apply]
  have := encMemEvent_addr_length_le e
  have := hmax e he
  have := coreW_pos qc
  have := core_bt_le_W qc
  nlinarith

private theorem core_radixSort_memEvents_inO {D1 : ℕ} (hD1 : 2 ≤ D1) :
    ∃ Dr : ℕ, D1 ≤ Dr ∧ ∀ {Kev : ℕ}, 1 ≤ Kev →
      CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1 →
      CoreComp (fun qc => qc.1.w) encNat D1 →
      ∀ (evFn : CoreIn → List MemEvent), CoreComp evFn (encList encMemEvent) D1 →
      (∀ qc, (evFn qc).length ≤ 4 * coreN qc) →
      (∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) →
      CoreComp (fun qc => radixSortLSB ((qc.1.stepBound + 1).size + qc.1.w)
          ((evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)))
        (encList (encProd encBits encMemEvent)) Dr := by
  obtain ⟨dk, hkeyAll⟩ := core_keyMem_inO
  obtain ⟨db, haddP⟩ := core_poly_of_coreW (encA := encProd encUnary encNat) (encB := encNat) (by
    open MultiTapeTM.ComputableInPolyTime in
    exact binary_add.comp ((unary_to_binary.comp (fst encUnary encNat)).prod
      (snd encUnary encNat)))
  let encRList := encList (encProd encBits encMemEvent)
  obtain ⟨dr, hradixId⟩ := computableInO_radixSortLSB (encα := encMemEvent)
    (encIn := encProd encNat encRList) (b := Prod.fst) (L := Prod.snd)
    (MultiTapeTM.ComputableInOWithOutput.fst encNat encRList)
    (MultiTapeTM.ComputableInOWithOutput.snd encNat encRList)
    (M := fun q => listMax (fun p => (encProd encBits encMemEvent p).length) q.2)
    fun _ _ hp => le_listMax (f := fun p => (encProd encBits encMemEvent p).length) hp
  let Dr := max (max (max D1 dk) db) (dr + 1)
  have hDr : D1 ≤ Dr ∧ max D1 dk ≤ Dr ∧ max D1 db ≤ Dr ∧ dr + 1 ≤ Dr := by
    dsimp only [Dr]
    omega
  have hDr2 : 2 ≤ Dr := hD1.trans hDr.1
  refine ⟨Dr, hDr.1, fun {Kev} hKev hbtW hw evFn hev hlen_ev hmax_ev => ?_⟩
  have haddB := (haddP (core_prod_same hD1 hbtW hw) (K := 4) fun qc => by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    dsimp only
    linarith [core_bt_le_W qc, core_wLen_le_W qc, coreW_pos qc]).of_enc_eq
    (g := fun qc => (qc.1.stepBound + 1).size + qc.1.w) fun _ => rfl
  let M := 16 * (3 * Kev + 6) ^ Dr + 160 * Kev + 256
  suffices hbd : ∀ qc, _ ∧ _ from
    (hradixId.comp (haddB.prod (hkeyAll hD1 hKev hbtW evFn hev hlen_ev hmax_ev))).weaken
      ⟨M, fun qc => (hbd qc).1⟩ ⟨M, fun qc => (hbd qc).2⟩
  intro qc
  dsimp only [M, Function.comp_apply]
  set keyed := (evFn qc).map fun e => (memEventKey (qc.1.stepBound + 1).size e, e)
  set mEv := listMax (fun p => (encProd encBits encMemEvent p).length) keyed
  have h1W := coreW_pos qc
  have hbw : (qc.1.stepBound + 1).size + qc.1.w + 1 ≤ 2 * coreW qc := by
    have hbt := core_bt_le_W qc
    unfold coreW at hbt ⊢
    omega
  have hsz_bw : (encNat ((qc.1.stepBound + 1).size + qc.1.w)).length ≤ 2 * coreW qc :=
    (length_encNat_eq_size _).trans_le ((Nat.size_le_self _).trans (by omega))
  have hm_ev := listMax_le (l := keyed) fun _ hp => memEventKey_pair_len_le (hmax_ev qc) hp
  have hpow := coreW_pow_le (c := 3 * Kev + 6) (D := dr) (by omega) le_rfl
    (show (encNat ((qc.1.stepBound + 1).size + qc.1.w)).length + mEv + 1 ≤
      (3 * Kev + 6) * coreW qc by nlinarith)
  have hNW := coreNW_le_coreT (D := Dr) (by omega) qc
  have hKdr : (3 * Kev + 6) ^ dr ≤ (3 * Kev + 6) ^ Dr :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlen5 : (evFn qc).length + 1 ≤ 5 * coreN qc := by linarith [hlen_ev qc, coreN_pos qc]
  have hrad1 : ((qc.1.stepBound + 1).size + qc.1.w + 1) * (((evFn qc).length + 1) *
      ((encNat ((qc.1.stepBound + 1).size + qc.1.w)).length + mEv + 1) ^ dr + 1) ≤
      12 * ((3 * Kev + 6) ^ Dr * coreT Dr qc) := by
    have h1 : ((evFn qc).length + 1) *
        ((encNat ((qc.1.stepBound + 1).size + qc.1.w)).length + mEv + 1) ^ dr + 1 ≤
        6 * ((3 * Kev + 6) ^ dr * (coreN qc * (coreW qc) ^ dr)) := by
      have := Nat.mul_pos (Nat.one_le_pow dr (3 * Kev + 6) (by omega))
        (Nat.mul_pos (coreN_pos qc) (Nat.one_le_pow dr (coreW qc) h1W))
      nlinarith [Nat.add_le_add_right (Nat.mul_le_mul hlen5 hpow) 1]
    exact ((Nat.mul_le_mul hbw h1).trans_eq (by
      rw [pow_succ']
      ring)).trans (Nat.mul_le_mul_left 12 (Nat.mul_le_mul hKdr ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right h1W hDr.2.2.2)).trans (Nat.le_add_left _ _))))
  have hrad2 : ((evFn qc).length + 1) * (mEv + 1) ≤ (32 * Kev + 32) * coreT Dr qc :=
    ((Nat.mul_le_mul hlen5 (by nlinarith : mEv + 1 ≤ (4 * Kev + 4) * coreW qc)).trans_eq
      (by ring : 5 * coreN qc * ((4 * Kev + 4) * coreW qc) =
        (20 * Kev + 20) * (coreN qc * coreW qc))).trans (Nat.mul_le_mul (by omega) hNW)
  have hrad3 := hpow.trans (Nat.mul_le_mul hKdr
    ((Nat.pow_le_pow_right h1W (by omega : dr ≤ Dr)).trans (coreW_pow_le_coreT qc)))
  have hpair_in : (encProd encNat encRList ((qc.1.stepBound + 1).size + qc.1.w, keyed)).length ≤
      (36 * Kev + 42) * coreT Dr qc := by
    rw [length_encProd]
    have hl1 := core_encList_le (encProd encBits encMemEvent) (D := Dr) (cN := 4)
      (K := 3 * Kev + 3) (by omega) (by omega) (by simpa only [List.length_map] using hlen_ev qc)
      fun _ hp => memEventKey_pair_len_le (hmax_ev qc) hp
    have hw_T := (Nat.le_self_pow (by omega : Dr ≠ 0) _).trans (coreW_pow_le_coreT (D := Dr) qc)
    dsimp only
    nlinarith
  have hin := core_in_le hDr2 qc
  have hT1 := coreT_mono_exp hDr.2.2.1 qc
  have hTk := coreT_mono_exp hDr.2.1 qc
  have hsp : (16 * (3 * Kev + 6) ^ Dr + 160 * Kev + 256) * (coreT Dr qc + 1) =
      16 * ((3 * Kev + 6) ^ Dr * coreT Dr qc) + (32 * Kev + 32) * coreT Dr qc +
        3 * ((36 * Kev + 42) * coreT Dr qc) + 20 * Kev * coreT Dr qc + 98 * coreT Dr qc +
        (16 * (3 * Kev + 6) ^ Dr + 160 * Kev + 256) := by ring
  rw [List.length_map]
  exact ⟨by omega, by omega⟩

private theorem core_sortAndCheck_inO {D1 : ℕ} (hD1 : 2 ≤ D1) :
    ∃ Dfinal : ℕ, D1 ≤ Dfinal ∧ ∀ {Kev : ℕ}, 1 ≤ Kev →
      CoreComp (fun qc => (qc.1.stepBound + 1).size) encUnary D1 →
      CoreComp (fun qc => qc.1.w) encNat D1 →
      ∀ (evFn : CoreIn → List MemEvent), CoreComp evFn (encList encMemEvent) D1 →
      (∀ qc, (evFn qc).length ≤ 4 * coreN qc) →
      (∀ qc, ∀ e ∈ evFn qc, (encMemEvent e).length ≤ Kev * coreW qc) →
      CoreComp (fun qc => checkMemSorted (sortMemEvents (qc.1.stepBound + 1).size qc.1.w (evFn qc)))
        encBool Dfinal := by
  obtain ⟨Dr, hD1_Dr, hradixAll⟩ := core_radixSort_memEvents_inO hD1
  have hDr2 : 2 ≤ Dr := hD1.trans hD1_Dr
  obtain ⟨du, hmapSnd⟩ := core_streamMap_inO (Prod.snd : List Bool × MemEvent → MemEvent)
    (MultiTapeTM.ComputableInPolyTime.snd encBits encMemEvent)
  obtain ⟨dc, hchkAll⟩ := core_checkMemSorted
  refine ⟨max (max Dr du) dc, hD1_Dr.trans ((le_max_left Dr du).trans (le_max_left _ _)),
    fun {Kev} hKev hbtW hw evFn hev hlen_ev hmax_ev => ?_⟩
  have hsortedW := hmapSnd (cN := 5) (K := 3 * Kev + 3)
    (hradixAll hKev hbtW hw evFn hev hlen_ev hmax_ev)
    (fun qc => by
      simp only [radixSortLSB, MultiTapeTM.length_radixStep, List.length_map]
      linarith [hlen_ev qc, coreN_pos qc])
    (fun qc _ hp => by
      rw [radixSortLSB, MultiTapeTM.mem_radixStep_iff] at hp
      exact memEventKey_pair_len_le (hmax_ev qc) hp)
  exact hchkAll (hDr2.trans (le_max_left Dr du))
    (hsortedW.of_enc_eq (g := fun qc => sortMemEvents (qc.1.stepBound + 1).size qc.1.w (evFn qc))
      fun _ => rfl)
    (fun qc => by
      simp only [sortMemEvents, radixSortLSB, List.length_map, MultiTapeTM.length_radixStep]
      exact hlen_ev qc)
    (fun qc e he => by
      simp only [sortMemEvents, radixSortLSB, List.mem_map, MultiTapeTM.mem_radixStep_iff] at he
      obtain ⟨_, ⟨e', he', rfl⟩, rfl⟩ := he
      exact hmax_ev qc e' he')

private theorem core_outChecks_inO :
    ∃ d : ℕ, ∀ {r Dct : ℕ} (p : Program .additive r), 2 ≤ Dct →
      CoreComp (fun qc => qc.1.w) encNat Dct →
      CoreComp (fun qc => (coreHaltFn p qc).getD 0) encNat Dct →
      CoreComp (fun qc => qc.1.outSpec.getLeft?.getD 0) encNat Dct →
      CoreComp (fun qc => qc.1.input.length) encNat Dct →
      CoreComp (fun qc => (qc.1.outSpec.getRight?.getD []).length) encNat Dct →
      (∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
        (coreKsnap p.length r + 1) * coreW qc) →
      (∀ qc : CoreIn, (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc) →
      CoreComp (fun qc => decide (Fits qc.1.w qc.1.input.length)) encBool (max Dct d) ∧
      CoreComp (fun qc => decide ((coreHaltFn p qc).getD 0 = qc.1.outSpec.getLeft?.getD 0))
        encBool (max Dct d) ∧
      CoreComp (fun qc => decide (Fits qc.1.w
        ((coreHaltFn p qc).getD 0 + (qc.1.outSpec.getRight?.getD []).length)))
        encBool (max Dct d) := by
  obtain ⟨dfit, hfitP⟩ := core_poly_of_coreW
    (nat_fits_polyTime (MultiTapeTM.ComputableInPolyTime.fst encNat encNat)
      (MultiTapeTM.ComputableInPolyTime.snd encNat encNat))
  obtain ⟨deq, heqP⟩ := core_poly_of_coreW (by
    open MultiTapeTM.ComputableInPolyTime in
    exact decide_eq' (fst encNat encNat) (snd encNat encNat))
  obtain ⟨drc, hrcP⟩ := core_poly_of_coreW
    (nat_fits_polyTime (MultiTapeTM.ComputableInPolyTime.fst encNat (encProd encNat encNat))
      (MultiTapeTM.ComputableInPolyTime.binary_add.comp
        (MultiTapeTM.ComputableInPolyTime.snd encNat (encProd encNat encNat))))
  let d := max (max dfit deq) drc
  refine ⟨d, fun {r Dct} p hDct2 hw hvW houtVal hlenInpW hlenOutW hv_len hol_len => ?_⟩
  have hfitIn0 := hfitP (core_prod_same hDct2 hw hlenInpW) (K := 4) fun qc => by
    rw [length_encProd]
    dsimp only [Function.comp_apply]
    have := core_wLen_le_W qc
    have := core_natLen_le_W (qc := qc)
      (show qc.1.input.length ≤ coreN qc by dsimp [coreN]; omega)
    have := coreW_pos qc
    omega
  have hleftCond0 := heqP (core_prod_same hDct2 hvW houtVal)
    (K := 2 * coreKsnap p.length r + 8) fun ⟨⟨w, inp, sb, os⟩, cert⟩ => by
      rw [length_encProd]
      dsimp only [Function.comp_apply]
      have := hv_len (⟨w, inp, sb, os⟩, cert)
      have : (encNat (os.getLeft?.getD 0)).length ≤ coreW (⟨w, inp, sb, os⟩, cert) := by
        cases os with
        | inr _ => simp
        | inl _ =>
          dsimp only [coreW, outSpecMaxBits]
          simp
          omega
      have := coreW_pos (⟨w, inp, sb, os⟩, cert)
      nlinarith
  have hrightCond0 := hrcP (core_prod_same hDct2 hw (core_prod_same hDct2 hvW hlenOutW))
    (K := 4 * coreKsnap p.length r + 16) fun qc => by
      rw [length_encProd, length_encProd]
      dsimp only [Function.comp_apply]
      have := core_wLen_le_W qc
      have := hv_len qc
      have := core_natLen_le_W (qc := qc) ((Nat.le_succ _).trans (hol_len qc))
      have := coreW_pos qc
      nlinarith
  exact ⟨core_lift (max_le_max_left Dct ((le_max_left _ _).trans (le_max_left _ _))) hfitIn0,
    core_lift (max_le_max_left Dct ((le_max_right _ _).trans (le_max_left _ _))) hleftCond0,
    core_lift (max_le_max_left Dct (le_max_right _ _)) hrightCond0⟩

private theorem core_allMemEvents_inO {Dct : ℕ} (hDct2 : 2 ≤ Dct) :
    ∃ D1, Dct ≤ D1 ∧ ∀ {r : ℕ} (p : Program .additive r),
      CoreComp (fun qc => qc.1.input) (encList encNat) Dct →
      CoreComp (fun qc => qc.1.outSpec.isLeft) encBool Dct →
      CoreComp (fun qc => qc.1.outSpec.getRight?.getD []) (encList encNat) Dct →
      CoreComp (coreSafeSnaps p) (encList (encTraceSnap r)) Dct →
      CoreComp (fun qc => (coreSafeSnaps p qc).length) encNat Dct →
      CoreComp (fun qc => (coreHaltFn p qc).getD 0) encNat Dct →
      (∀ qc, (coreSafeSnaps p qc).length ≤ qc.1.stepBound) →
      (∀ qc s, s ∈ coreSafeSnaps p qc →
        (encTraceSnap r s).length ≤ coreKsnap p.length r * coreW qc) →
      (∀ qc, (encNat ((coreHaltFn p qc).getD 0)).length ≤
        (coreKsnap p.length r + 1) * coreW qc) →
      (∀ qc, (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc) →
      (∀ qc, listMax (fun a => (encNat a).length)
        (qc.1.outSpec.getRight?.getD []) ≤ coreW qc) →
      let Kev := 16 * coreKsnap p.length r + 64
      let allEv := fun qc : CoreIn =>
        initMemEvents qc.1.input ++ traceMemEvents p (coreSafeSnaps p qc) ++
        if qc.1.outSpec.isLeft then [] else
          listOutEvents ((coreHaltFn p qc).getD 0) (coreSafeSnaps p qc).length
            (qc.1.outSpec.getRight?.getD [])
      CoreComp allEv (encList encMemEvent) D1 ∧
        (∀ qc, (allEv qc).length ≤ 4 * coreN qc) ∧
        (∀ qc e, e ∈ allEv qc → (encMemEvent e).length ≤ Kev * coreW qc) := by
  obtain ⟨dmb1, hmbT⟩ := core_memBlock_inO true
  obtain ⟨dmb2, hmbF⟩ := core_memBlock_inO false
  obtain ⟨dtr, htrAll⟩ := core_traceMemEvents_inO
  let D1 := max Dct (max dmb1 (max dmb2 dtr))
  have hD1_ge2 : 2 ≤ D1 := hDct2.trans (le_max_left _ _)
  refine ⟨D1, le_max_left _ _, fun {r} p hinp hisLeft houtList hsafeSnaps
      hsnapsLen hvW hsafeSnaps_len hsafeSnaps_elem hv_len hol_len hol_max => ?_⟩
  dsimp only
  have hinitEv0 := hmbT (K := 1) hDct2
    (core_const 0 hDct2) (core_const 0 hDct2) hinp
    (fun _ => by simp) (fun _ => by simp)
    (fun qc => by dsimp only [Function.comp_apply, coreN]; omega)
    (fun qc => by dsimp only [Function.comp_apply, coreW]; omega)
  have hlistOutEv0 := hmbF (K := coreKsnap p.length r + 1)
    hDct2 hvW hsnapsLen houtList hv_len
    (fun qc => core_natLen_le_W (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
    hol_len hol_max
  obtain ⟨htrace_bd, htraceEv0⟩ := htrAll p hDct2 hsafeSnaps hsafeSnaps_len hsafeSnaps_elem
  have hextraEvW := core_ite hD1_ge2 (core_lift (le_max_left _ _) hisLeft) (core_const [] hD1_ge2)
    (core_lift (D := D1) (by omega) hlistOutEv0)
  have hevAllW := (((core_lift (D := D1) (by omega) hinitEv0).append
    (core_lift (D := D1) (by omega) htraceEv0) fun _ => encList_append _ _ _).append hextraEvW
    fun _ => encList_append _ _ _).weaken_same (T' := coreT D1) 4 fun _ => by omega
  let Kev := 16 * coreKsnap p.length r + 64
  have hinit_bd := fun qc => memBlockEvents_encLen_le (K := coreKsnap p.length r + 1) (isW := true)
    (base := 0) (time := 0) (xs := qc.1.input) (qc := qc) (by simp) (by simp)
    (by dsimp only [coreN]; omega) (by dsimp only [coreW]; omega)
  have hlo_bd := fun qc => memBlockEvents_encLen_le (K := coreKsnap p.length r + 1) (isW := false)
    (base := (coreHaltFn p qc).getD 0) (time := (coreSafeSnaps p qc).length)
    (xs := qc.1.outSpec.getRight?.getD []) (qc := qc) (hv_len qc)
    (core_natLen_le_W (by have := hsafeSnaps_len qc; dsimp only [coreN]; omega))
    (hol_len qc) (hol_max qc)
  refine ⟨hevAllW, fun qc => ?_, fun qc e he => ?_⟩
  · rw [List.length_append, List.length_append]
    have := (hinit_bd qc).1
    have := (htrace_bd qc).1
    have := (hlo_bd qc).1
    split_ifs
    · simp only [List.length_nil]
      dsimp only [initMemEvents] at *
      omega
    · dsimp only [initMemEvents, listOutEvents] at *
      omega
  · have hKev_ge : (4 * (coreKsnap p.length r + 1) + 40) * coreW qc ≤ Kev * coreW qc :=
      Nat.mul_le_mul_right _ (by dsimp only [Kev]; omega)
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ((hinit_bd qc).2 e he).trans hKev_ge
    · exact (htrace_bd qc).2 e he
    · split_ifs at he with hL
      · simp at he
      · exact ((hlo_bd qc).2 e he).trans hKev_ge

private theorem computableInO_verifyAdditiveCore :
    ∃ d, ∀ {r : ℕ} (p : Program .additive r), CoreComp (fun qc =>
        verifyAdditiveCore p qc.1.w qc.1.input qc.1.stepBound qc.1.outSpec qc.2) encBool d := by
  obtain ⟨Dct, hDct2, hpreAll⟩ := core_pre_snaps_halt
  obtain ⟨dbt, hbtP⟩ := core_poly_of_coreW
    (by open MultiTapeTM.ComputableInPolyTime in exact binary_size.comp (binary_add' id' (const 1)))
  obtain ⟨dEv, hDct_ev, hevAllP⟩ := core_allMemEvents_inO hDct2
  obtain ⟨doc, hocP⟩ := core_outChecks_inO
  let D1 := max dEv (max dbt doc)
  have hDct1 : Dct ≤ D1 := hDct_ev.trans (le_max_left _ _)
  have hD1_ge2 : 2 ≤ D1 := hDct2.trans hDct1
  obtain ⟨Dfinal, hD1_fin, hsortAllP⟩ := core_sortAndCheck_inO hD1_ge2
  have hDf2 : 2 ≤ Dfinal := hD1_ge2.trans hD1_fin
  have hDctF : Dct ≤ Dfinal := hDct1.trans hD1_fin
  refine ⟨Dfinal, fun {r} p => ?_⟩
  obtain ⟨hpfW, hsafeSnapsW, hhaltW, hsafeSnaps_len, hsafeSnaps_elem, hv_len⟩ := hpreAll p
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encCoreQuery encBits
  have hout0 := encCoreQuery_outSpec_inO.comp_linear hq
  have hw := core_of_linear (encCoreQuery_w_inO.comp_linear hq) hDct2
  have hinp := core_of_linear (encCoreQuery_input_inO.comp_linear hq) hDct2
  have hsb := core_of_linear (encCoreQuery_stepBound_inO.comp_linear hq) hDct2
  have hisLeft := core_of_linear
    ((MultiTapeTM.ComputableInOWithOutput.isLeft_deg encNat (encList encNat)).inO_one.comp_linear
      hout0) hDct2
  have houtVal := core_of_linear (MultiTapeTM.ComputableInOWithOutput.optionGetD 0
    ((MultiTapeTM.ComputableInOWithOutput.getLeft? encNat (encList encNat)).comp_linear hout0))
      hDct2
  have houtList := core_of_linear (MultiTapeTM.ComputableInOWithOutput.optionGetD ([] : List ℕ)
    ((MultiTapeTM.ComputableInOWithOutput.getRight? encNat (encList encNat)).comp_linear hout0))
      hDct2
  have hvW := MultiTapeTM.ComputableInOWithOutput.optionGetD 0 hhaltW
  have hol_len : ∀ qc : CoreIn,
      (qc.1.outSpec.getRight?.getD []).length + 1 ≤ coreN qc := fun ⟨⟨_, _, _, os⟩, _⟩ => by
    cases os <;> simp [outSpecLen, coreN]
    omega
  have hol_max : ∀ qc : CoreIn,
      listMax (fun a => (encNat a).length) (qc.1.outSpec.getRight?.getD []) ≤ coreW qc :=
    fun ⟨⟨_, _, _, os⟩, _⟩ => by
      cases os with
      | inl _ => simp [listMax]
      | inr _ =>
        dsimp only [coreW, outSpecMaxBits, Option.getD_some, Sum.getRight?]
        omega
  have hlenInpW := (MultiTapeTM.ComputableInOWithOutput.listLengthBin encNat).comp_linear hinp
  have hlenOutW := (MultiTapeTM.ComputableInOWithOutput.listLengthBin encNat).comp_linear houtList
  have hsnapsLenW :=
    (MultiTapeTM.ComputableInOWithOutput.listLengthBin (encTraceSnap r)).comp_linear hsafeSnapsW
  have hbtW0 := hbtP hsb (K := 1)
    fun qc => by simpa using core_natLen_le_W (qc := qc) (by dsimp only [coreN]; omega)
  obtain ⟨hevAll0, hev_len, hev_elem⟩ := hevAllP p hinp hisLeft houtList hsafeSnapsW hsnapsLenW hvW
    hsafeSnaps_len hsafeSnaps_elem hv_len hol_len hol_max
  obtain ⟨hfitIn0, hleftCond0, hrightCond0⟩ := hocP p hDct2 hw hvW houtVal hlenInpW hlenOutW
    hv_len hol_len
  have hsortAll := hsortAllP (show 1 ≤ 16 * coreKsnap p.length r + 64 by omega)
    (core_lift (by omega) hbtW0) (core_lift hDct1 hw) _ (core_lift (le_max_left _ _) hevAll0)
    hev_len hev_elem
  have hcf := core_const (encA := encBool) false hDf2
  have hfull := core_ite hDf2 (core_lift hDctF hpfW)
    (core_ite hDf2 (core_lift (by omega) hfitIn0)
      (core_ite hDf2 (core_lift hDctF (MultiTapeTM.ComputableInOWithOutput.optionIsSome hhaltW))
        (core_ite hDf2 (core_lift hDctF hisLeft)
          (core_ite hDf2 (core_lift (by omega) hleftCond0) hsortAll hcf)
          (core_ite hDf2 (core_lift (by omega) hrightCond0) hsortAll hcf)) hcf) hcf) hcf
  refine hfull.of_enc_eq fun qc => ?_
  congr 1
  rcases qc with ⟨⟨w, inp, sb, os⟩, cert⟩
  unfold verifyAdditiveCore
  dsimp only [Function.comp_apply, corePrePred, coreSafeSnaps, coreHaltFn]
  by_cases hp : prefilterFrames (additiveTraceSnapBound p.length r w) sb (undelimit cert) = true
  · simp only [hp, ↓reduceIte]
    by_cases hf : decide (Fits w inp.length) = true
    · simp only [hf, ↓reduceIte]
      cases hchk : checkTraceAndHalt p w sb ((frames (undelimit cert)).map (decodeTraceSnap r)) with
      | none => simp
      | some v =>
        cases os <;> simp [initMemEvents, listOutEvents] <;> rfl
    · simp [hf]
  · simp [hp]

private theorem core_of_query_inO :
    ∃ d, ∀ {Q : Type} {encQ : Q ↪ List Bool} {r : ℕ} (p : Program .additive r)
      (toCore : Q × List Bool → CoreQuery × List Bool),
      TMCompO toCore (encProd encQ encBits)
        (encProd encCoreQuery encBits) (fun qc => (encProd encQ encBits qc).length)
        (fun qc => (encProd encQ encBits qc).length) →
      (∀ qc, (encProd encQ encBits qc).length ≤
        2 * (encProd encCoreQuery encBits (toCore qc)).length + 8) →
      ∀ (g : Q × List Bool → Bool),
      (∀ qc, g qc = verifyAdditiveCore p (toCore qc).1.w (toCore qc).1.input
        (toCore qc).1.stepBound (toCore qc).1.outSpec (toCore qc).2) →
      TMCompO g (encProd encQ encBits) encBool
        (fun qc => coreT d (toCore qc)) (fun qc => coreT d (toCore qc)) := by
  obtain ⟨d, hcoreAll⟩ := computableInO_verifyAdditiveCore
  refine ⟨max d 2, fun {Q encQ r} p toCore htoCore hlen g hg =>
    (((hcoreAll p).comp htoCore).of_enc_eq (g := g)
      fun qc => congrArg encBool (hg qc)).weaken_same 256 fun qc => ?_⟩
  have := hlen qc
  have := length_encCoreIn_le (toCore qc)
  have := coreT_mono_exp (le_max_left d 2) (toCore qc)
  have := coreT_mono_exp (le_max_right d 2) (toCore qc)
  omega

/-- **Quasilinear `MultiTapeTM` complexity of `verifyAdditiveExec` at a uniform degree `d`
independent of register count `r` and program `p`.** Runs unconditionally on every certificate
`cert : List Bool` (valid or malformed) in time and space
`O(|cert| · (log(w + stepBound + 2))^d + (|input| + stepBound + 1) · (w + maxBits(input) +
|outVal| + log(|input| + stepBound + 2))^d)`. -/
public theorem computableInO_verifyAdditiveExec :
    ∃ d, ∀ {r : ℕ} (p : Program .additive r), MultiTapeTM.ComputableInOWithOutput
      (fun qc : AdditiveExecQuery × List Bool => verifyAdditiveExec p qc.1 qc.2)
      encAdditiveExecQueryCert encBool
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + (encNat qc.1.outVal).length +
            Nat.size (qc.1.input.length + qc.1.stepBound + 1) + 1) ^ d)
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input + (encNat qc.1.outVal).length +
            Nat.size (qc.1.input.length + qc.1.stepBound + 1) + 1) ^ d) := by
  obtain ⟨d, hcoreQ⟩ := core_of_query_inO
  refine ⟨d, fun {r} p => ?_⟩
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encAdditiveExecQuery encBits
  have h := hcoreQ p
    (fun qc : AdditiveExecQuery × List Bool =>
      (⟨qc.1.w, qc.1.input, qc.1.stepBound, .inl qc.1.outVal⟩, qc.2))
    (((encCoreQuery_mk_inO (encAdditiveExecQuery_w_inO.comp_linear hq)
      (encAdditiveExecQuery_input_inO.comp_linear hq)
      (encAdditiveExecQuery_stepBound_inO.comp_linear hq)
      ((MultiTapeTM.ComputableInOWithOutput.inl encNat (encList encNat)).comp_linear
        (encAdditiveExecQuery_outVal_inO.comp_linear hq))).prod
      (MultiTapeTM.ComputableInOWithOutput.snd encAdditiveExecQuery encBits)).weaken_same 8 fun _ =>
        by omega)
    (fun qc => by
      simp only [length_encProd, encAdditiveExecQuery_apply, encAdditiveExecQueryFields,
        encCoreQuery_apply, encCoreQueryFields, MultiTapeTM.encSum_inl, List.length_cons]
      omega)
    (fun qc => verifyAdditiveExec p qc.1 qc.2) (fun qc => verifyAdditiveExec_eq p qc.1 qc.2)
  exact h.weaken_same 1 fun qc => by
    simp only [coreT, coreN, coreW, outSpecLen, outSpecMaxBits, Nat.add_zero]
    omega

/-- **Quasilinear `MultiTapeTM` complexity of `verifyAdditiveExecList` at a uniform degree `d`
independent of register count `r` and program `p`.** Runs unconditionally on every certificate
`cert : List Bool` (valid or malformed) in time and space linear in
`|cert| + |input| + |outList| + stepBound + 1` times `poly(w, maxBits, log(N))`. -/
public theorem computableInO_verifyAdditiveExecList :
    ∃ d, ∀ {r : ℕ} (p : Program .additive r), MultiTapeTM.ComputableInOWithOutput
      (fun qc : AdditiveExecListQuery × List Bool => verifyAdditiveExecList p qc.1 qc.2)
      encAdditiveExecListQueryCert encBool
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input +
            listMax (fun x => (encNat x).length) qc.1.outList +
            Nat.size (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) + 1) ^ d)
      (fun qc => qc.2.length * (Nat.size (qc.1.w + qc.1.stepBound + 1) + 1) ^ d +
        (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) *
          (qc.1.w + listMax (fun x => (encNat x).length) qc.1.input +
            listMax (fun x => (encNat x).length) qc.1.outList +
            Nat.size (qc.1.input.length + qc.1.outList.length + qc.1.stepBound + 1) + 1) ^ d) := by
  obtain ⟨d, hcoreQ⟩ := core_of_query_inO
  refine ⟨d, fun {r} p => ?_⟩
  have hq := MultiTapeTM.ComputableInOWithOutput.fst encAdditiveExecListQuery encBits
  have h := hcoreQ p
    (fun qc : AdditiveExecListQuery × List Bool =>
      (⟨qc.1.w, qc.1.input, qc.1.stepBound, .inr qc.1.outList⟩, qc.2))
    (((encCoreQuery_mk_inO (encAdditiveExecListQuery_w_inO.comp_linear hq)
      (encAdditiveExecListQuery_input_inO.comp_linear hq)
      (encAdditiveExecListQuery_stepBound_inO.comp_linear hq)
      ((MultiTapeTM.ComputableInOWithOutput.inr encNat (encList encNat)).comp_linear
        (encAdditiveExecListQuery_outList_inO.comp_linear hq))).prod
      (MultiTapeTM.ComputableInOWithOutput.snd encAdditiveExecListQuery encBits)).weaken_same 8
        fun _ => by
        omega)
    (fun qc => by
      simp only [length_encProd, encAdditiveExecListQuery_apply, encAdditiveExecListQueryFields,
        encCoreQuery_apply, encCoreQueryFields, MultiTapeTM.encSum_inr, List.length_cons]
      omega)
    (fun qc => verifyAdditiveExecList p qc.1 qc.2) (fun qc => verifyAdditiveExecList_eq p qc.1 qc.2)
  exact h.weaken_same 1 fun qc => by
    simp only [coreT, coreN, coreW, outSpecLen, outSpecMaxBits]
    omega

end Cslib.WordRAM
