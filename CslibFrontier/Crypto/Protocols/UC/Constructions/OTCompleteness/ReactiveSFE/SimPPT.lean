/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulator
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Certificates and `compSim` Closure for `reactiveSFESim`

Original library certification (no cited external theorem; part of `#1212`, `#5285`, and `#10521`)
proving polynomial-time computability of `reactiveSFECap` and `reactiveSFESyncWire`, the constant
`3 * n + 14` global reply-length bound `reactiveSFESim_isReplyBounded`, the uniform strict-PPT
certificate `reactiveSFESim_isPPT`, and **unrestricted** `compSim` closure
`isPPT_compSim_reactiveSFESim` (no `SteadyAdversaryAdmissible` or request-cost condition), mirroring
`MaliciousGMW.CircuitFamily.SimPPT`.

## Model boundary and encoding choices

* **Fixed party count and word-port UC.** Word-port certificates fix a constant `n ≥ 1`
  (`[NeZero n]`) in the static-corruption, single-session, pull-based word-port UC model (not ITM UC
  [Canetti2020]). `computableInPolyTime_reactiveSFECap_unary` and
  `computableInPolyTime_reactiveSFESyncWire` hold for every `n : ℕ` (including `n = 0`).
* **Uniformity premises.** `reactiveSFESim_isPPT` and `isPPT_compSim_reactiveSFESim` require
  unary-to-unary `ReactiveSFEParams.maxRounds`, `ReactiveSFEParams.wState`, and
  `ReactiveSFEParams.wIn` (to initialize and normalize the `reactiveSFECap`-row `DenseAuthState`)
  plus polynomial-time `κ ↦ (C κ).code`. `computableInPolyTime_reactiveSFESyncWire` accepts binary
  `encNat` capacity, round, and wire indices. `reactiveSFESim_isReplyBounded` needs no uniformity or
  `PolynomiallyBounded` output-width hypothesis because `reactiveSFESim` never emits
  `.inl (some (.output _))`.
* **No finite-domain fallback on wires, states, or circuits.** State uses the computable
  `denseAuthStateDecoder n`; wire lookups and updates reuse `computable_setRow_binary`,
  `computable_dense_openedBit`, `computable_dense_wireAt`, and `computable_spec_lookupInBounds`
  alongside `ComputableInPolyTime.listGetD_binary`; status and output-bit reply decoding reuse
  `computable_idealReply_submitted`, `computable_sfeReply_openBit`, and
  `computable_optBool_map_opened`; corruption-set nonemptiness reuses `computable_finset_nonempty`.
  Only the fixed-`n` corruption set `Finset (Fin n)` and `Unit` channel tag use `encFinite`,
  matching `encPPTParam n`. All public declarations in this module are theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.computableInPolyTime_reactiveSFECap_unary`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_reactiveSFESyncWire`: polynomial-time
  computability of the total capacity and single-wire synchronization (all `n`).
* `Cslib.Crypto.Protocols.UC.reactiveSFESim_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_reactiveSFESim`: constant global reply bound, uniform
  strict PPT, and unrestricted `compSim` closure.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open Cslib.Complexity (CircuitCode)

noncomputable section SimPPT

open ComputableInPolyTime

private abbrev encOptBool : Option Bool ↪ List Bool := encSilentOption encBool

private abbrev encRSimOut (n : ℕ) [NeZero n] :
    (ReactiveSFERealR n × DenseAuthState n) ↪ List Bool :=
  encProd (reactiveSFERealNetPort n).reply (encDenseAuthState n)

private noncomputable abbrev encCSet (n : ℕ) : Finset (Fin n) ↪ List Bool :=
  encFinite (Finset (Fin n))

private structure RSimCtx (n : ℕ) : Type where
  secParam : ℕ
  replyBound : ℕ
  corrupted : Finset (Fin n)
  state : DenseAuthState n

private enc_structure encRSimCtx (n : ℕ) : RSimCtx n where
  secParam : encUnary,
  replyBound : encUnary,
  corrupted : (encCSet n),
  state : (encDenseAuthState n)

private theorem comp_wrapSub (n : ℕ) [NeZero n] {γ : Type} {e : γ ↪ List Bool}
    {r : γ → RoutedNetR AuthGMWOutput (AuthGMWBackR n)} {s : γ → DenseAuthState n}
    (hr : ComputableInPolyTime r e
      (encSum (authGMWPartyPort n).reply (authGMWBackPort n).reply))
    (hs : ComputableInPolyTime s e (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => ((.inr (.inr (r a)) : ReactiveSFERealR n), s a))
      e (encRSimOut n) :=
  ((sumInr _ _).comp ((sumInr _ _).comp hr)).prod hs

private theorem comp_zeroBarrier (n : ℕ) {γ : Type} {e : γ ↪ List Bool} {wS wI : γ → ℕ}
    (hwS : ComputableInPolyTime wS e encUnary) (hwI : ComputableInPolyTime wI e encUnary) :
    ComputableInPolyTime (fun a => gmwZeroBarrier 1 (wS a + n * wI a)) e encNat :=
  binary_add' (binary_mul' (const 2) (binary_mul' (const 1)
    (unary_to_binary.comp (unary_add' hwS (unary_mul' (const n) hwI))))) (const 1)

private theorem comp_wrapBack (n : ℕ) [NeZero n] {γ : Type} {e : γ ↪ List Bool}
    {r : γ → AuthGMWBackR n} {s : γ → DenseAuthState n}
    (hr : ComputableInPolyTime r e (authGMWBackPort n).reply)
    (hs : ComputableInPolyTime s e (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => ((.inr (.inr (.inr (r a))) : ReactiveSFERealR n), s a))
      e (encRSimOut n) :=
  comp_wrapSub n ((sumInr _ _).comp hr) hs

/-! ### Capacity and per-component polynomial-time certificates -/

/-- `reactiveSFECap n cfg C` is unary-to-unary polynomial-time computable (all `n : ℕ`). -/
theorem computableInPolyTime_reactiveSFECap_unary (n : ℕ) {cfg : ReactiveSFEParams}
    {C : ReactiveSFECircuitFamily n cfg}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (reactiveSFECap n cfg C) encUnary encUnary :=
  unary_mul' hR (computableInPolyTime_reactiveSFECodeStride n hwS hwI hC)

/-- `reactiveSFESyncWire` is polynomial-time computable over `encDenseAuthState n` with binary
capacity, round, and wire indices (all `n : ℕ`, including `n = 0`). -/
@[fun_prop] theorem computableInPolyTime_reactiveSFESyncWire (n : ℕ) {γ : Type} {e : γ ↪ List Bool}
    {M wS wI r w : γ → ℕ} {code : γ → CircuitCode} {cs : γ → Finset (Fin n)}
    {sub : γ → Fin n → Bool} {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M e encNat) (hwS : ComputableInPolyTime wS e encUnary)
    (hwI : ComputableInPolyTime wI e encUnary) (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hcs : ComputableInPolyTime cs e (encFinite (Finset (Fin n))))
    (hsub : ComputableInPolyTime sub e (encBitString n))
    (hr : ComputableInPolyTime r e encNat) (hw : ComputableInPolyTime w e encNat)
    (hs : ComputableInPolyTime s e (encDenseAuthState n)) :
    ComputableInPolyTime
      (fun a => reactiveSFESyncWire (M a) (wS a) (wI a) (code a) (cs a) (sub a) (r a) (w a) (s a))
      e (encDenseAuthState n) := by
  have hop := computable_spec_lookupInBounds n
    (computableInPolyTime_reactiveSFERoundWireSpec n hwS hwI hcode hr) hM hw
  have hmem (j : Fin n) := computable_finset_mem hcs (const (encOut := encFinEnum (Fin n)) j)
  have hsubJ (j : Fin n) := computable_bitString_apply hsub (const j)
  have hiv := computable_setRow_binary (encDenseAuthState_inputVal_polyTime n hs) hw <|
    finFn fun j =>
      (hmem j).ite_decide
        ((finFn_apply encOptBool j).comp
          (listGetD_binary (fun _ => none) (encDenseAuthState_inputVal_polyTime n hs) hw))
        ((bool_and' (hsubJ j) (ComputableInPolyTime.beq hop (const (some (.input j))))).ite'
          (const (some false)) (const none))
  have hwc := computable_setRow_binary (encDenseAuthState_wireCmd_polyTime n hs) hw <|
    finFn fun j =>
      (hmem j).ite_decide
        ((finFn_apply _ j).comp
          (listGetD_binary (fun _ => none) (encDenseAuthState_wireCmd_polyTime n hs) hw))
        ((hsubJ j).ite' hop (const none))
  have hov := computable_setRow_binary (encDenseAuthState_openVote_polyTime n hs) hw <|
    finFn fun p =>
      (listToBits.comp (ofFn fun j : Fin n =>
        (hmem j).ite_decide
          (computable_bitString_apply ((finFn_apply _ p).comp
            (listGetD_binary (fun _ _ => false) (encDenseAuthState_openVote_polyTime n hs) hw))
            (const j))
          ((hsubJ j).ite'
            (ComputableInPolyTime.contains
              (computableInPolyTime_reactiveSFERoundOpenWires n hwS hwI hcode hr (const p)) hw)
            (const false)))).of_enc_eq fun _ => rfl
  dsimp only [reactiveSFESyncWire, reactiveSFERoundSpecOp]
  simp only [Vector.get_ofFn, ← List.getD_eq_getElem?_getD]
  exact encDenseAuthState_mk_polyTime n (encDenseAuthState_wires_polyTime n hs) hiv hwc hov
    (encDenseAuthState_opened_polyTime n hs) (encDenseAuthState_aborted_polyTime n hs)
    (encDenseAuthState_canAbort_polyTime n hs)

/-- Lowered `reactiveSFEPollSubmitted` is strict oracle PPT for binary round index `r`. -/
private theorem isOraclePPTOn_reactiveSFEPollSubmitted (n : ℕ) [NeZero n] {γ : Type}
    {e : γ ↪ List Bool} {lim r : γ → ℕ} (hlim : ComputableInPolyTime lim e encUnary)
    (hr : ComputableInPolyTime r e encNat) :
    IsOraclePPTOn (Operation := Unit) e (encBitString n) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) (lim a)
        (reactiveSFEPollSubmitted n (r a)) := by
  let port := reactiveSFEIdealNetPort n
  have hq : ComputableInPolyTime (fun a => (Sum.inr (.query (r a)) : ReactiveSFEIdealQ n))
      e port.query :=
    (sumInr (reactiveSFEPartyPort n).query (reactiveSFEBackPort n).query).comp
      (((optionSome _).comp (hr.prod (const (encOut := encSilentOption (encFinEnum (Fin n)))
        none))).of_enc_eq fun _ => rfl)
  exact port.lowerWith_bind (port.isOraclePPTOn_netCall hq hlim)
    ((port.lowerWith_pure (lim := fun z => lim z.1)
      ((computable_idealReply_submitted n).comp (snd e port.reply))).of_eq
      fun ⟨_, rep⟩ => by rcases rep with _ | (_ | _) <;> rfl)

/-- Lowered `reactiveSFEFlushCorrupt` is strict oracle PPT for binary round index `r`. -/
private theorem isOraclePPTOn_reactiveSFEFlushCorrupt (n : ℕ) [NeZero n] {γ : Type}
    {e : γ ↪ List Bool} {lim wS wI r : γ → ℕ} {code : γ → CircuitCode} {cs : γ → Finset (Fin n)}
    {s : γ → DenseAuthState n}
    (hlim : ComputableInPolyTime lim e encUnary) (hwS : ComputableInPolyTime wS e encUnary)
    (hwI : ComputableInPolyTime wI e encUnary) (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hcs : ComputableInPolyTime cs e (encFinite (Finset (Fin n))))
    (hs : ComputableInPolyTime s e (encDenseAuthState n))
    (hr : ComputableInPolyTime r e encNat) :
    IsOraclePPTOn (Operation := Unit) e encUnit fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) (lim a)
        (reactiveSFEFlushCorrupt (wS a) (wI a) (code a) (cs a) (s a) (r a)) := by
  let port := reactiveSFEIdealNetPort n
  have hbase := binary_add'
    (binary_mul' hr (unary_to_binary.comp
      (computableInPolyTime_reactiveSFECodeStride n hwS hwI hcode)))
    (unary_to_binary.comp hwS)
  refine (WordInterface.net port).isOraclePPTOn_lowerWith_foldlM_const
    (List.finRange n) (const ()) fun c _ => ?_
  have ha := fst e encUnit
  have hoff := binary_add' (hbase.comp ha)
    (binary_mul' (const c.val) (unary_to_binary.comp (hwI.comp ha)))
  have hf := fst (encProd e encUnit) encUnary
  have hext : ComputableInPolyTime
      (fun p : γ × Unit => reactiveSFEExtractInput (wS p.1) (wI p.1) (code p.1) (s p.1) (r p.1) c)
      (encProd e encUnit) encBits := by
    simp only [reactiveSFEExtractInput, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      ← List.getD_eq_getElem?_getD]
    exact listToBits.comp (listTabulate (hwI.comp ha) (optionGetDWithInput
      ((finFn_apply encOptBool c).comp (listGetD_binary (fun _ => none)
        (encDenseAuthState_inputVal_polyTime n ((hs.comp ha).comp hf))
        (binary_add' (hoff.comp hf) (unary_to_binary.comp (snd _ encUnary)))))
      (const false)))
  have hq : ComputableInPolyTime
      (fun p : γ × Unit => (Sum.inl (c, .input (r p.1)
        (reactiveSFEExtractInput (wS p.1) (wI p.1) (code p.1) (s p.1) (r p.1) c)) :
        ReactiveSFEIdealQ n)) (encProd e encUnit) port.query :=
    (sumInl (reactiveSFEPartyPort n).query (reactiveSFEBackPort n).query).comp
      ((const c).prod (((hr.comp ha).prod ((optionSome encBits).comp hext)).of_enc_eq fun _ => rfl))
  exact port.lowerWith_ite
    (computable_finset_mem (hcs.comp ha) (const (encOut := encFinEnum (Fin n)) c))
    (port.lowerWith_queryPure (hlim.comp ha) hq (const ()))
    (port.lowerWith_pure (const ()))

/-- Lowered `reactiveSFEDeliverOpenSync` is strict oracle PPT for binary round and wire indices. -/
private theorem isOraclePPTOn_reactiveSFEDeliverOpenSync (n : ℕ) [NeZero n] {γ : Type}
    {e : γ ↪ List Bool} {lim wS wI r w : γ → ℕ} {code : γ → CircuitCode} {cs : γ → Finset (Fin n)}
    {s₁ s₂ : γ → DenseAuthState n} {p : γ → Fin n}
    (hlim : ComputableInPolyTime lim e encUnary) (hwS : ComputableInPolyTime wS e encUnary)
    (hwI : ComputableInPolyTime wI e encUnary) (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hcs : ComputableInPolyTime cs e (encFinite (Finset (Fin n))))
    (hs₁ : ComputableInPolyTime s₁ e (encDenseAuthState n))
    (hs₂ : ComputableInPolyTime s₂ e (encDenseAuthState n))
    (hr : ComputableInPolyTime r e encNat) (hw : ComputableInPolyTime w e encNat)
    (hp : ComputableInPolyTime p e (encFinEnum (Fin n))) :
    IsOraclePPTOn (Operation := Unit) e encUnit fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) (lim a)
        (reactiveSFEDeliverOpenSync (wS a) (wI a) (code a) (cs a) (s₁ a) (s₂ a) (r a) (w a)
          (p a)) := by
  let port := reactiveSFEIdealNetPort n
  have hall := allWithInput (test := fun a u => (s₂ a).opened.getD u (fun _ => false) (p a))
    (computableInPolyTime_reactiveSFERoundOpenWires n hwS hwI hcode hr hp)
    (computable_dense_openedBit (hs₂.comp (fst e encNat)) (snd e encNat) (hp.comp (fst e encNat)))
  have hdelQ : ComputableInPolyTime
      (fun a => (Sum.inr (.deliver (r a) (p a)) : ReactiveSFEIdealQ n)) e port.query :=
    (sumInr _ _).comp (((optionSome _).comp (hr.prod ((optionSome _).comp hp))).of_enc_eq
      fun _ => rfl)
  simp only [reactiveSFEDeliverOpenSync, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
  exact port.lowerWith_cond
    (bool_and' (computable_dense_openedBit hs₂ hw hp)
      (bool_not.comp (computable_dense_openedBit hs₁ hw hp)))
    (port.lowerWith_cond ((computable_finset_mem hcs hp).ite_decide (const true) hall)
      (port.lowerWith_queryPure hlim hdelQ (const ())) (port.lowerWith_pure (const ())))
    (port.lowerWith_pure (const ()))

/-- Lowered `reactiveSFECorruptOpenReply` is strict oracle PPT for binary capacity and wire index.
-/
private theorem isOraclePPTOn_reactiveSFECorruptOpenReply (n : ℕ) [NeZero n] {γ : Type}
    {e : γ ↪ List Bool} {lim M wS wI w : γ → ℕ} {code : γ → CircuitCode} {s : γ → DenseAuthState n}
    {i : γ → Fin n} (hlim : ComputableInPolyTime lim e encUnary)
    (hM : ComputableInPolyTime M e encNat) (hwS : ComputableInPolyTime wS e encUnary)
    (hwI : ComputableInPolyTime wI e encUnary) (hcode : ComputableInPolyTime code e Boolean.encCode)
    (hs : ComputableInPolyTime s e (encDenseAuthState n))
    (hi : ComputableInPolyTime i e (encFinEnum (Fin n))) (hw : ComputableInPolyTime w e encNat) :
    IsOraclePPTOn (Operation := Unit) e (authGMWPartyPort n).reply fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) (lim a)
        (reactiveSFECorruptOpenReply (M a) (wS a) (wI a) (code a) (s a) (i a) (w a)) := by
  let port := reactiveSFEIdealNetPort n
  have hmU := unary_add' hwS (unary_mul' (const n) hwI)
  have hstB := unary_to_binary.comp (computableInPolyTime_gmwCodeCap 1 hmU hcode)
  have hstart := binary_add'
    (unary_to_binary.comp (computableInPolyTime_gmwCodeOutBase 1 hmU hcode))
    (unary_to_binary.comp hwS)
  have hwOB := unary_to_binary.comp ((unary_div_const n).comp
    (unary_sub' (length_list' hcode.snd') hwS))
  have hloc := binary_mod' hw hstB
  have hfall := computable_optBool_map_opened n (computable_dense_wireAt hs hw)
  have hpost := computable_sfeReply_openBit n (binary_mod' (binary_sub' hloc hstart) hwOB) hfall
  have hq : ComputableInPolyTime
      (fun a => (Sum.inl (i a, .query (w a / gmwCodeCap 1 (wS a + n * wI a) (code a))) :
        ReactiveSFEIdealQ n)) e port.query :=
    (sumInl (reactiveSFEPartyPort n).query (reactiveSFEBackPort n).query).comp
      (hi.prod (((binary_div' hw hstB).prod
        (const (encOut := encSilentOption encBits) none)).of_enc_eq fun _ => rfl))
  exact port.lowerWith_cond (bool_and' (binary_lt' hw hM) (computable_dense_openedBit hs hw hi))
    (port.lowerWith_ite (hloc.decide_eq' (comp_zeroBarrier n hwS hwI))
      (port.lowerWith_pure (const (some (AuthGMWOutput.opened false))))
      (port.lowerWith_ite (binary_le' hstart hloc)
        (port.lowerWith_bind (port.isOraclePPTOn_netCall hq hlim)
          ((port.lowerWith_pure (lim := fun z => lim z.1) hpost).of_eq
            fun ⟨_, rep⟩ => by rcases rep with (_ | (_ | _)) | _ <;> rfl))
        (port.lowerWith_pure hfall)))
    (port.lowerWith_cond (encDenseAuthState_aborted_polyTime n hs)
      (port.lowerWith_pure (const (some AuthGMWOutput.aborted))) (port.lowerWith_pure (const none)))

section BackPPT

variable (n : ℕ) [NeZero n] {γ : Type} {e : γ ↪ List Bool}
  {lim M wS wI : γ → ℕ} {code : γ → CircuitCode} {cs : γ → Finset (Fin n)}
  {bq : γ → AuthGMWBackQ n} {s : γ → DenseAuthState n}
  (hlim : ComputableInPolyTime lim e encUnary) (hM : ComputableInPolyTime M e encNat)
  (hwS : ComputableInPolyTime wS e encUnary) (hwI : ComputableInPolyTime wI e encUnary)
  (hcode : ComputableInPolyTime code e Boolean.encCode)
  (hcs : ComputableInPolyTime cs e (encFinite (Finset (Fin n))))
  (hbq : ComputableInPolyTime bq e (authGMWBackPort n).query)
  (hs : ComputableInPolyTime s e (encDenseAuthState n))

include hlim hM hwS hwI hcode hcs hbq hs

private theorem ppt_simBack_post {w : γ → ℕ} {sub : γ → BitString n}
    (hw : ComputableInPolyTime w e encNat) (hsub : ComputableInPolyTime sub e (encBitString n)) :
    IsOraclePPTOn e (encRSimOut n) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) (lim a)
        (reactiveSFESimBackPost (M a) (wS a) (wI a) (code a) (cs a) (bq a) (w a) (s a)
          (sub a)) := by
  let port := reactiveSFEIdealNetPort n
  have hstB := unary_to_binary.comp (computableInPolyTime_reactiveSFECodeStride n hwS hwI hcode)
  have hr := binary_div' hw hstB
  let s₁Fn (a : γ) := reactiveSFESyncWire (M a) (wS a) (wI a) (code a) (cs a) (sub a)
    (w a / gmwCodeCap 1 (wS a + n * wI a) (code a)) (w a) (s a)
  let retFn (a : γ) : ReactiveSFERealR n × DenseAuthState n :=
    (.inr (.inr (.inr ((s₁Fn a).stepBackdoor (M a) (bq a)).1)),
      ((s₁Fn a).stepBackdoor (M a) (bq a)).2)
  have hs₁ : ComputableInPolyTime s₁Fn e (encDenseAuthState n) :=
    computableInPolyTime_reactiveSFESyncWire n hM hwS hwI hcode hcs hsub hr hw hs
  have hres := DenseAuthState.computableInPolyTime_stepBackdoor n hM hbq hs₁
  have hplain := port.lowerWith_pure (lim := lim) (f := retFn) (comp_wrapBack n hres.fst' hres.snd')
  have hisDW := (authGMWBackQ_elim_poly n (eg := encUnit) (ed := encBool)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => true) (fun _ _ => false) (fun _ _ => false)
    (const false) (const false) (const true) (const false) (const false)).comp ((const ()).prod hbq)
  have hdoP := (authGMWBackQ_elim_poly n (eg := encUnit)
    (ed := encSilentOption (encFinEnum (Fin n))) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ p => some p.2) (fun _ _ => none) (const none) (const none)
    (const none) ((optionSome _).comp (snd _ _).snd') (const none)).comp ((const ()).prod hbq)
  have hdw := port.lowerWith_bind (k := fun a _ => pure (retFn a))
    (port.lowerWith_cond (bool_and' (bool_and' ((binary_mod' hw hstB).decide_eq'
          (comp_zeroBarrier n hwS hwI)) (computable_dense_wireAt hs₁ hw).optionIsNone)
        (computable_dense_wireAt hres.snd' hw).optionIsSome)
      (isOraclePPTOn_reactiveSFEFlushCorrupt n hlim hwS hwI hcode hcs hs₁ hr)
      (port.lowerWith_pure (const ())))
    (hplain.preprocess (fst e encUnit))
  have hzp := fst e (encFinEnum (Fin n))
  have hdo := port.lowerWith_bind (k := fun zp _ => pure (retFn zp.1))
    (isOraclePPTOn_reactiveSFEDeliverOpenSync n (hlim.comp hzp) (hwS.comp hzp) (hwI.comp hzp)
      (hcode.comp hzp) (hcs.comp hzp) (hs₁.comp hzp) (hres.snd'.comp hzp) (hr.comp hzp)
      (hw.comp hzp) (snd e (encFinEnum (Fin n))))
    (hplain.preprocess (hzp.comp (fst _ encUnit)))
  refine (port.lowerWith_cond hisDW hdw
    ((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases (encFinEnum (Fin n))
      (hs := fun a p => reactiveSFEDeliverOpenSync (wS a) (wI a) (code a) (cs a) (s₁Fn a)
        (retFn a).2 (w a / gmwCodeCap 1 (wS a + n * wI a) (code a)) (w a) p >>=
          fun _ => pure (retFn a)) hdoP hdo hplain)).of_eq fun a => ?_
  refine congrArg (ProbOracleComp.lowerWith (WordInterface.net port) (lim a)) ?_
  simp only [Function.comp_apply, reactiveSFESimBackPost, reactiveSFEDeliverWireSync, retFn, s₁Fn]
  cases bq a <;> simp only [↓reduceIte, Bool.false_eq_true, Option.elim, reactiveSFECodeStride]
  refine congrArg (· >>= _) (if_congr ?_ rfl rfl)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr (and_congr ⟨@of_decide_eq_true _ _, @decide_eq_true _ _⟩ Iff.rfl) Iff.rfl

/-- Lowered `reactiveSFESimBack` is strict oracle PPT for binary capacity `M`. -/
private theorem isOraclePPTOn_reactiveSFESimBack :
    IsOraclePPTOn e (encRSimOut n) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) (lim a)
        (reactiveSFESimBack (M a) (wS a) (wI a) (code a) (cs a) (bq a) (s a)) := by
  let port := reactiveSFEIdealNetPort n
  have hst := DenseAuthState.computableInPolyTime_stepBackdoor n hM hbq hs
  have hsAb : ComputableInPolyTime (fun a => ({ s a with aborted := true } : DenseAuthState n))
      e (encDenseAuthState n) := by realize_ppt
  have hab := port.lowerWith_ite (computable_finset_nonempty hcs)
    (port.lowerWith_queryPure hlim (const (.inr .abort)) (comp_wrapBack n (const .ack) hsAb))
    (port.lowerWith_pure (comp_wrapBack n (const .ack) hs))
  have hw? := (authGMWBackQ_elim_poly n (eg := encUnit) (ed := encSilentOption encNat)
    (fun _ p => some p.1) (fun _ p => some p.1) (fun _ p => some p.1) (fun _ p => some p.1)
    (fun _ _ => none) ((optionSome encNat).comp (snd _ _).fst')
    ((optionSome encNat).comp (snd _ _).fst') ((optionSome encNat).comp (snd _ _).fst')
    ((optionSome encNat).comp (snd _ _).fst') (const none)).comp ((const ()).prod hbq)
  have hpw := fst e encNat
  have hstB := (unary_to_binary.comp
    (computableInPolyTime_reactiveSFECodeStride n hwS hwI hcode)).comp hpw
  have hz := fst (encProd e encNat) (encBitString n)
  have ha := hpw.comp hz
  have hsome := port.lowerWith_ite (binary_lt' (snd e encNat) (hM.comp hpw))
    (port.lowerWith_bind (k := fun aw => reactiveSFESimBackPost (M aw.1) (wS aw.1) (wI aw.1)
        (code aw.1) (cs aw.1) (bq aw.1) aw.2 (s aw.1))
      (isOraclePPTOn_reactiveSFEPollSubmitted n (hlim.comp hpw) (binary_div' (snd e encNat) hstB))
      (ppt_simBack_post n (hlim.comp ha) (hM.comp ha) (hwS.comp ha) (hwI.comp ha) (hcode.comp ha)
        (hcs.comp ha) (hbq.comp ha) (hs.comp ha) ((snd e encNat).comp hz) (snd _ _)))
    ((port.lowerWith_pure (lim := lim) (comp_wrapBack n hst.fst' hst.snd')).preprocess hpw)
  exact ((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases encNat
    (hs := fun a w => if w < M a then
        reactiveSFEPollSubmitted n (w / gmwCodeCap 1 (wS a + n * wI a) (code a)) >>=
          reactiveSFESimBackPost (M a) (wS a) (wI a) (code a) (cs a) (bq a) w (s a)
      else pure (.inr (.inr (.inr ((s a).stepBackdoor (M a) (bq a)).1)),
        ((s a).stepBackdoor (M a) (bq a)).2))
    hw? hsome hab).of_eq fun a => by
      dsimp only [Function.comp_apply, reactiveSFESimBack]
      cases bq a <;> rfl

end BackPPT

/-! ### Full simulator certificate -/

private theorem polyBounded_simState (n : ℕ) {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => denseAuthStateBound n (reactiveSFECap n cfg C p.secParam)) := by
  have hcapP := PolyBounded.of_polynomiallyBounded_comp hcap
    (encPPTParam_secParam_polyTime n .id').polyBounded
  dsimp only [denseAuthStateBound]
  growth_poly [hcapP]

section Cert

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

include hR hwS hwI hC

private theorem ppt_sim_party :
    IsOraclePPTOn (Operation := Unit) (encProd (encRSimCtx n) (authGMWPartyPort n).query)
      (encRSimOut n) fun (ctx, (i, x)) =>
        let M := reactiveSFECap n cfg C ctx.secParam
        let res := ctx.state.stepInput M i x
        ProbOracleComp.lowerWith (WordInterface.net (reactiveSFEIdealNetPort n)) ctx.replyBound
          (if ctx.corrupted = Finset.univ then pure (.inr (.inr (.inl res.1)), res.2)
          else if i ∈ ctx.corrupted then match x with
            | .queryOpen w => reactiveSFECorruptOpenReply M (cfg.wState ctx.secParam)
                (cfg.wIn ctx.secParam) (C ctx.secParam).code ctx.state i w >>=
                fun rep => pure (.inr (.inr (.inl rep)), ctx.state)
            | _ => pure (.inr (.inr (.inl res.1)), res.2)
          else pure (.inr (.inr (.inl none)), ctx.state)) := by
  let port := reactiveSFEIdealNetPort n
  have hM := unary_to_binary.comp (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC)
  have hctx := fst (encRSimCtx n) (authGMWPartyPort n).query
  have hi := (snd (encRSimCtx n) (authGMWPartyPort n).query).fst'
  have hx := (snd (encRSimCtx n) (authGMWPartyPort n).query).snd'
  have hκ := encRSimCtx_secParam_polyTime n hctx
  have hs := encRSimCtx_state_polyTime n hctx
  have hcs := encRSimCtx_corrupted_polyTime n hctx
  have hst := DenseAuthState.computableInPolyTime_stepInput n (hM.comp hκ) hi hx hs
  have hstep := port.lowerWith_pure (lim := fun p => p.1.replyBound)
    (comp_wrapSub n ((sumInl _ _).comp hst.fst') hst.snd')
  have hqo? := (authGMWInput_elim_poly n (eg := encUnit) (ed := encSilentOption encNat)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ w => some w)
    (const none) (const none) (const none) (const none)
    ((optionSome encNat).comp (snd _ _))).comp ((const ()).prod hx)
  have hpw := fst (encProd (encRSimCtx n) (authGMWPartyPort n).query) encNat
  have hκw := hκ.comp hpw
  have hqo := port.lowerWith_bind
    (k := fun (p : (RSimCtx n × (Fin n × AuthGMWInput n)) × ℕ) rep =>
      pure ((.inr (.inr (.inl rep)) : ReactiveSFERealR n), p.1.1.state))
    (isOraclePPTOn_reactiveSFECorruptOpenReply n (encRSimCtx_replyBound_polyTime n (hctx.comp hpw))
      (hM.comp hκw) (hwS.comp hκw) (hwI.comp hκw) (hC.comp hκw) (hs.comp hpw) (hi.comp hpw)
      (snd _ encNat))
    (port.lowerWith_pure (comp_wrapSub n ((sumInl _ _).comp (snd _ _))
      ((hs.comp hpw).comp (fst _ _))))
  exact port.lowerWith_ite (hcs.decide_eq' (const Finset.univ)) hstep
    (port.lowerWith_ite (computable_finset_mem hcs hi)
      (((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases encNat
        (hs := fun p w => reactiveSFECorruptOpenReply (reactiveSFECap n cfg C p.1.secParam)
          (cfg.wState p.1.secParam) (cfg.wIn p.1.secParam) (C p.1.secParam).code p.1.state p.2.1 w
          >>= fun rep => pure (.inr (.inr (.inl rep)), p.1.state))
        hqo? hqo hstep).of_eq fun ⟨_, _, x⟩ => by cases x <;> rfl)
      (port.lowerWith_pure (comp_wrapSub n (const (Sum.inl none)) hs)))

private def reactiveSFESimCert :
    PPTCertificate (reactiveSFESim n cfg C) (WordInterface.net (reactiveSFEIdealNetPort n))
      (WordInterface.net (reactiveSFERealNetPort n)) :=
  let hMU := computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC
  let port := reactiveSFEIdealNetPort n
  let real := reactiveSFERealNetPort n
  { codec _ _ := WordCodec.ofDecoder (denseAuthStateDecoder n)
    init := (DenseAuthState.computableInPolyTime_empty n
      (hMU.comp (encPPTParam_secParam_polyTime n .id'))
      (computable_finset_nonempty (encPPTParam_corrupted_polyTime n .id'))).encoding_comp.isPPTOn
    handle := by
      have hnoop {Q : Type} (eQ : Q ↪ List Bool) (r : ReactiveSFERealR n) :=
        port.lowerWith_pure (lim := fun p : RSimCtx n × Q => p.1.replyBound)
          ((const (encOut := real.reply) r).prod (encRSimCtx_state_polyTime n (fst _ eQ)))
      have hbc := fst (encRSimCtx n) (authGMWBackPort n).query
      have hbq := snd (encRSimCtx n) (authGMWBackPort n).query
      have hbκ := encRSimCtx_secParam_polyTime n hbc
      have hMB := (unary_to_binary.comp hMU).comp hbκ
      have hbs := encRSimCtx_state_polyTime n hbc
      have hbcs := encRSimCtx_corrupted_polyTime n hbc
      have hbst := DenseAuthState.computableInPolyTime_stepBackdoor n hMB hbq hbs
      have hbk := isOraclePPTOn_reactiveSFESimBack n (encRSimCtx_replyBound_polyTime n hbc) hMB
        (hwS.comp hbκ) (hwI.comp hbκ) (hC.comp hbκ) hbcs hbq hbs
      have hback := port.lowerWith_ite (lim := (·.1.replyBound))
        (hbcs.decide_eq' (const Finset.univ))
        (port.lowerWith_pure (lim := (·.1.replyBound)) (comp_wrapBack n hbst.fst' hbst.snd')) hbk
      have hdisp := IsOraclePPTOn.sumElimSnd (hnoop (reactiveSFEPartyPort n).query (.inl none))
        (IsOraclePPTOn.sumElimSnd (hnoop encUnit (.inr (.inl ())))
          (IsOraclePPTOn.sumElimSnd (ppt_sim_party n C hR hwS hwI hC) hback))
      have hp := fst (encPPTParam n) (encProd (encProd (encFinite Unit) encBits) encBits)
      have hrest := snd (encPPTParam n) (encProd (encProd (encFinite Unit) encBits) encBits)
      have hin := (encRSimCtx_mk_polyTime n (encPPTParam_secParam_polyTime n hp)
        (encPPTParam_replyBound_polyTime n hp) (encPPTParam_corrupted_polyTime n hp)
        (DenseAuthState.computableInPolyTime_normalizeCap n
          (hMU.comp (encPPTParam_secParam_polyTime n hp))
          ((denseAuthStateDecoder n).computableInPolyTime.comp hrest.snd'))).prod
        (real.queryDecoder.computableInPolyTime.comp hrest.fst'.snd')
      exact ((hdisp.map (of_eq (encOut := encProd encBits encBits)
        (f := fun r => (real.reply r.1, encDenseAuthState n r.2)) fun _ => rfl)).preprocess
        hin).of_eq fun ⟨_, ⟨⟨⟩, w⟩, _⟩ => by
          dsimp only [wordHandle, WordInterface.net, real, Function.comp_apply]
          rcases (reactiveSFERealNetPort n).queryDecoder.decode w with _ | (⟨⟩ | (_ | _)) <;> rfl
    normalize := WordCodec.computable_normalize_ofDecoder (denseAuthStateDecoder n)
    growth p _ := denseAuthStateBound n (reactiveSFECap n cfg C p.secParam)
    growth_poly := (polyBounded_simState n C hMU.polynomiallyBounded).comp
      (fst (encPPTParam n) encBits).polyBounded_length
    preserve p _ _ _ h := by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact (DenseAuthState.length_enc_le_of_valid (allOut_reactiveSFESimHandle n cfg C p.secParam
        p.corrupted _ _ (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).1).trans
        (Nat.le_add_left _ _) }

end Cert

end SimPPT

/-! ### Global reply bound, `Adversary.IsPPT`, and unrestricted `compSim` closure -/

/-- Global (all-state) `Machine.IsReplyBounded` for `reactiveSFESim`, witnessed by the constant
`3 * n + 14` (no `PolynomiallyBounded cfg.wOut` or uniformity hypothesis). -/
theorem reactiveSFESim_isReplyBounded (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Machine.IsReplyBounded (reactiveSFESim n cfg C)
      (WordInterface.net (reactiveSFEIdealNetPort n))
      (WordInterface.net (reactiveSFERealNetPort n)) :=
  ⟨fun _ => 3 * n + 14, PolyBounded.const _, fun p q s y hy => by
    have hno := (allOut_reactiveSFESimHandle n cfg C p.secParam p.corrupted q s
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2
    exact (length_gmwCircuitFamilyRealNetPort_reply_le n y.1 (B := 0)
      fun v hv => absurd hv (hno v)).trans (by
        dsimp only
        omega)⟩

/-- Uniform strict-PPT certificate for `reactiveSFESim n cfg C` (fixed `n ≥ 1`, static-corruption
pull-based word-port UC model; not ITM UC [Canetti2020]). -/
theorem reactiveSFESim_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFESim n cfg C).IsPPT (reactiveSFEIdealNetPort n) (reactiveSFERealNetPort n) :=
  ⟨reactiveSFESimCert n C hR hwS hwI hC⟩

/-- **Unrestricted strict-PPT `compSim` closure:** for every fixed `n ≥ 1`, control port `ctl`, and
arbitrary strict-PPT real-world adversary `A` (no `SteadyAdversaryAdmissible` or request-cost
condition), `compSim (reactiveSFESim n cfg C) A` is uniform strict PPT over
`(reactiveSFEIdealNetPort n, ctl)`. -/
theorem isPPT_compSim_reactiveSFESim (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFERealNetPort n) ctl) :
    (compSim (reactiveSFESim n cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl := by
  obtain ⟨certA⟩ := hA
  exact certA.isPPT_comp_of_replyBounded_boundedState
    (reactiveSFESimCert n C hR hwS hwI hC)
    (reactiveSFESim_isReplyBounded n cfg C)
    (fun p => denseAuthStateBound n (reactiveSFECap n cfg C p.secParam))
    (polyBounded_simState n C
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded)
    fun p q s _ hy =>
      (DenseAuthState.length_enc_le_of_valid
        (allOut_reactiveSFESimHandle n cfg C p.secParam p.corrupted q s
          (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).1).trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC

end
