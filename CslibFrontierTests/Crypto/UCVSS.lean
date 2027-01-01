/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Sampling.F4
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Finsupp.Encodable -- shake: keep
import Mathlib.Tactic.NormNum.Prime

/-!
# UC verifiable secret sharing protocol and functionality tests
-/

set_option linter.privateModule false

/-!
## Concrete Behavioral and Codec Tests for `UCVSS/Protocol`

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean` over the concrete Schnorr
group `(23, 11, 2)` (`n = 3, t = 1`, `dealer = 0`):

1. **Share codecs and domain boundaries (`codec23`, `shareDom`):** concrete round-trip encoding and
   decoding on `ZMod 11`, plus rejection of malformed bitstrings (`[false]`, out-of-range length
   `11`).
2. **Complaint detection & resolution validation (`hasComplaint`, `validResMap`):** concrete
   acceptance of valid resolution shares and rejection of tampered (`+ 1`) or missing shares via
   `schnorrGroups.smul_generator_injective`.
3. **Honest-dealer trace, bad-share complaint, open/reconstruction threshold, & negative
   boundaries:** checks dealer commit/share emission, honest share verification
   (`stepPartyCheckPure`), bad-share complaint emission (`bad_share_triggers_complaint`),
   corrupt party-`2` complaint routing (`VSSNetState.stepRouted`), dealer resolution
   (`stepDealerResolvePure`), honest `.dealt` finalization (`stepFinishDealPure`), opening and
   threshold reconstruction filtering tampered shares
   (`open_reconstruction_threshold_and_verified_filter`), non-dealer write rejection on `fvssNet`,
   premature check/open no-ops, corrupt-dealer commit-abort, and invalid-resolution abort
   (`finishDealOfReplies`).
-/
namespace CslibFrontierTests.Crypto.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS
open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Concrete `(23, 11, 2)` Schnorr group, parameters, and share codec -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private abbrev Q23 : Type := ZMod (schnorrGroups.order d23)
private abbrev G23 : Type := schnorrGroups.Carrier d23

private instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

private def g23 : G23 := schnorrGroups.generator d23

private noncomputable def params23 : Shamir.Params Q23 (Fin 3) where
  threshold := 1
  threshold_lt_card := by simp only [Fintype.card_fin]; omega
  point i := ((i.val + 1 : ℕ) : Q23)
  point_injective := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  point_nonzero i := by fin_cases i <;> decide

/-- Concrete unary-length (`< 11`) `ShareCodec` on `Q23 = ZMod 11` for test isolation. -/
private def codec23 : ShareCodec Q23 where
  enc x := List.replicate x.val true
  dec w := if h : w.all id ∧ w.length < schnorrGroups.order d23 then
    some (w.length : Q23) else none
  dec_enc x := by
    have hall : (List.replicate x.val true).all id = true := by simp [List.all_replicate]
    have hlt : (List.replicate x.val true).length < schnorrGroups.order d23 := by
      simpa using ZMod.val_lt x
    rw [dite_eq_left_of_eq_true (eq_true ⟨hall, hlt⟩)]
    simp

private theorem codec23_concrete_and_malformed :
    codec23.enc (0 : Q23) = [] ∧
      codec23.enc (4 : Q23) = [true, true, true, true] ∧
      codec23.dec [] = some (0 : Q23) ∧
      codec23.dec [true, true, true, true] = some (4 : Q23) ∧
      shareDom codec23 0 [true, true, true, true] = true ∧
      codec23.dec [false] = none ∧
      codec23.dec (List.replicate 11 true) = none ∧
      shareDom codec23 0 [false] = false ∧
      shareDom codec23 0 (List.replicate 11 true) = false :=
  ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Complaint detection and Feldman resolution validation (`validResMap`) -/

private theorem hasComplaint_concrete :
    hasComplaint (fun _ : Fin 3 => some false) = false ∧
      hasComplaint (Function.update (fun _ : Fin 3 => some false) 2 (some true)) = true :=
  ⟨rfl, rfl⟩

private theorem not_verifyShare_succ (r : Shamir.Randomness params23) (s : Q23) (j : Fin 3) :
    ¬ Shamir.Feldman.verifyShare params23 g23 (Shamir.Feldman.commit params23 g23 r s) j
      (Shamir.share params23 r s j + 1) := by
  intro hv
  have hgood := Shamir.Feldman.verifyShare_commit params23 g23 r s j
  have hsm : (Shamir.share params23 r s j + 1) • g23 = (Shamir.share params23 r s j) • g23 :=
    hv.trans hgood.symm
  have heq := schnorrGroups.smul_generator_injective d23 hsm
  simp at heq

private theorem validResMap_bad1_false (r : Shamir.Randomness params23) (s : Q23) :
    validResMap params23 g23 (Shamir.Feldman.commit params23 g23 r s)
      (Function.update (fun _ => some false) 1 (some true))
      (fun j => if j = 1 then some (Shamir.share params23 r s 1 + 1) else none) = false := by
  simp [validResMap, List.finRange, not_verifyShare_succ r s 1]

private theorem validResMap_d23_accepts_good_and_rejects_tampered :
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let compl : Fin 3 → Option Bool := Function.update (fun _ => some false) 1 (some true)
    let goodRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1) else none
    let badRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1 + 1) else none
    let missingRes : Fin 3 → Option Q23 := fun _ => none
    validResMap params23 g23 C_vec compl goodRes = true ∧
      validResMap params23 g23 C_vec compl badRes = false ∧
      validResMap params23 g23 C_vec compl missingRes = false := by
  intro r C_vec compl goodRes badRes missingRes
  have hgood : Shamir.Feldman.verifyShare params23 g23 C_vec 1 (Shamir.share params23 r 4 1) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r 4 1
  refine ⟨?_, validResMap_bad1_false r 4, ?_⟩
  · rw [validResMap, List.all_eq_true]; intro j _
    fin_cases j <;> simp [compl, goodRes, hgood]
  · simp [validResMap, List.finRange, compl, missingRes]

/-! ### 3. Honest-dealer trace with corrupt complaint (`C = {2}`) and negative boundaries -/

private theorem stepRouted_inl {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n)) (i : Fin n) (x : VSSSubIn n F G t)
    (stN : VSSNetState n F G t) :
    stN.stepRouted dealer codec C (.inl (i, x)) =
      if i ∈ C then (.inl (stN.onInput dealer codec i x).1, (stN.onInput dealer codec i x).2)
      else (.inl none, stN) :=
  routedPure_inl C _ _ i x stN

private theorem stepRouted_inr {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n)) (b : VSSNetBackQ n F G t)
    (stN : VSSNetState n F G t) :
    stN.stepRouted dealer codec C (.inr b) =
      (.inr (stN.onBackdoor b).1, (stN.onBackdoor b).2) := rfl

private theorem honest_dealer_step1 (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let st0 : VSSHybridState 3 Q23 G23 params23 := { dealerInput := some 4 }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p1 := stepDealerWithRand 0 params23 g23 codec23 r 4 st0 stN0
    p1.1.dealerSent = true ∧
      p1.2.commitBcast.submitted = some (Shamir.Feldman.commit params23 g23 r 4) ∧
      (p1.2.shareChan 0).msg = some (codec23.enc (Shamir.share params23 r 4 0)) ∧
      (p1.2.shareChan 1).msg = some (codec23.enc (Shamir.share params23 r 4 1)) := by
  intro C r st0 stN0 p1
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp [p1, stepDealerWithRand, sendSharesNet, List.finRange, VSSNetState.onInput,
      SmtState.input, shareDom, codec23.dec_enc, stN0, VSSNetState.init]

private theorem honest_dealer_fake_complaint_to_dealt (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let st0 : VSSHybridState 3 Q23 G23 params23 := { dealerInput := some 4 }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p1 := stepDealerWithRand 0 params23 g23 codec23 r 4 st0 stN0
    let stN2 := (p1.2.stepRouted 0 codec23 C (.inr (.commitB .finalize))).2
    let stN3 := (stN2.stepRouted 0 codec23 C (.inr (.commitB (.deliver 0)))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.commitB (.deliver 1)))).2
    let stN5 := (stN4.stepRouted 0 codec23 C (.inr (.shareB 0 .arm))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.shareB 1 .arm))).2
    let stN7 := flushSharesNet 0 codec23 (List.finRange 3) stN6
    let stN8 := (stN7.stepRouted 0 codec23 C (.inr (.shareB 0 .deliver))).2
    let stN9 := (stN8.stepRouted 0 codec23 C (.inr (.shareB 1 .deliver))).2
    let p10 := stepPartyCheckPure 0 params23 g23 codec23 0 p1.1 stN9
    let p11 := stepPartyCheckPure 0 params23 g23 codec23 1 p10.1 p10.2
    let stN12 := (p11.2.stepRouted 0 codec23 C (.inl (2, .sendComplain true))).2
    let stN13 := (stN12.stepRouted 0 codec23 C (.inr (.complainB 0 .finalize))).2
    let stN14 := (stN13.stepRouted 0 codec23 C (.inr (.complainB 1 .finalize))).2
    let stN15 := (stN14.stepRouted 0 codec23 C
      (.inr (.complainB 2 (.corruptBroadcast (some true))))).2
    let stN16 := (stN15.stepRouted 0 codec23 C (.inr (.complainB 0 (.deliver 0)))).2
    let stN17 := (stN16.stepRouted 0 codec23 C (.inr (.complainB 1 (.deliver 0)))).2
    let stN18 := (stN17.stepRouted 0 codec23 C (.inr (.complainB 2 (.deliver 0)))).2
    let p19 := stepDealerResolvePure 0 params23 codec23 p11.1 stN18
    let stN20 := (p19.2.stepRouted 0 codec23 C (.inr (.complainB 0 (.deliver 1)))).2
    let stN21 := (stN20.stepRouted 0 codec23 C (.inr (.complainB 1 (.deliver 1)))).2
    let stN22 := (stN21.stepRouted 0 codec23 C (.inr (.complainB 2 (.deliver 1)))).2
    let stN23 := (stN22.stepRouted 0 codec23 C (.inr (.resolveB .finalize))).2
    let stN24 := (stN23.stepRouted 0 codec23 C (.inr (.resolveB (.deliver 1)))).2
    let p25 := stepFinishDealPure 0 params23 g23 codec23 1 p19.1 stN24
    p10.1.checked 0 = true ∧
      p11.1.checked 1 = true ∧
      p19.1.dealerResolved = true ∧
      p25.1.dealOut 1 = some true ∧
      p25.1.partyView 1 = some .dealt := by
  intro C r st0 stN0 p1 stN2 stN3 stN4 stN5 stN6 stN7 stN8 stN9 p10 p11 stN12 stN13 stN14 stN15
    stN16 stN17 stN18 p19 stN20 stN21 stN22 stN23 stN24 p25
  have hchk0 : p10.1.checked 0 = true ∧ (p10.2.complainBcast 0).submitted = some false := by
    simp [p10, stepPartyCheckPure, p1, stepDealerWithRand, sendSharesNet, shareDom,
      Option.isNone, r, C, st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3,
      stN2, flushSharesNet, List.finRange, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor, Option.map,
      codec23.dec_enc, Shamir.Feldman.verifyShare_commit]
  have hchk1 : p11.1.checked 1 = true ∧ (p11.2.complainBcast 1).submitted = some false := by
    simp [p11, stepPartyCheckPure, p10, p1, stepDealerWithRand, sendSharesNet, shareDom,
      Option.isNone, r, C, st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3,
      stN2, flushSharesNet, List.finRange, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor, Option.map,
      codec23.dec_enc, Shamir.Feldman.verifyShare_commit]
  have hres : p19.1.dealerResolved = true := by
    simp [p19, stepDealerResolvePure, p11, stepPartyCheckPure, p10, p1, stepDealerWithRand,
      sendSharesNet, shareDom, Option.isNone, st0, stN0, VSSNetState.init, C, r, stN18, stN17,
      stN16, stN15, stN14, stN13, stN12, stN9, stN8, stN7, stN6, stN5, stN4, stN3, stN2,
      flushSharesNet, SmtState.input, SmtState.backdoor, codec23.dec_enc,
      Shamir.Feldman.verifyShare_commit, VSSNetState.stepRouted, routedPure, routeNet,
      VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
      BroadcastState.onBackdoor, Option.map, pollComplainMap, hasComplaint, List.finRange,
      Fin.forall_fin_succ]
  have hfin : p25.1.dealOut 1 = some true ∧ p25.1.openOut 1 = none := by
    simp [p25, stepFinishDealPure, finishDealOfReplies, validResMap, p19, stepDealerResolvePure,
      C, r, stN24, stN23, stN22, stN21, stN20, stN18, stN17, stN16, stN15, stN14, stN13, stN12,
      p11, stepPartyCheckPure, p10, p1, stepDealerWithRand, sendSharesNet, shareDom, Option.isNone,
      st0, stN0, VSSNetState.init, stN9, stN8, stN7, stN6, stN5, stN4, stN3, stN2, flushSharesNet,
      SmtState.input, SmtState.backdoor, codec23.dec_enc, Shamir.Feldman.verifyShare_commit,
      VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput, VSSNetState.onBackdoor,
      BroadcastState.onInput, BroadcastState.onBackdoor, Option.map, pollComplainMap, hasComplaint,
      List.finRange, Fin.forall_fin_succ]
  refine ⟨?_, hchk1.1, hres, hfin.1, ?_⟩
  · exact hchk0.1
  · simp [VSSHybridState.partyView, hfin.1, hfin.2]

private theorem negative_protocol_and_subroutine_boundaries (κ : ℕ) :
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ {0}
    let stNAbort := ((((stN0.stepRouted 0 codec23 {0}
      (.inr (.commitB (.corruptBroadcast none)))).2).stepRouted 0 codec23 {0}
      (.inr (.commitB (.deliver 1)))).2)
    (stN0.onInput 0 codec23 1 (.sendShare 0 [])).2 = stN0 ∧
      (stN0.onInput 0 codec23 1 (.sendCommit fun _ => 0)).2 = stN0 ∧
      (stepPartyCheckPure 0 params23 g23 codec23 1 st0 stN0).1.checked 1 = false ∧
      (stepOpenPure 0 params23 codec23 1 { st0 with openReq := fun _ => true } stN0).1.openSent 1 =
        false ∧
      (stepFinishDealPure 0 params23 g23 codec23 1 st0 stNAbort).1.partyView 1 =
        some .aborted := by
  intro st0 stN0 stNAbort
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [stepFinishDealPure, st0, stNAbort, VSSNetState.stepRouted, routedPure, routeNet,
    VSSNetState.onInput, VSSNetState.onBackdoor, BroadcastState.onInput,
    BroadcastState.onBackdoor, Option.map, VSSHybridState.partyView, stN0, VSSNetState.init]

private theorem bad_share_triggers_complaint (κ : ℕ) :
    let C : Finset (Fin 3) := {0}
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let badShare := Shamir.share params23 r 4 1 + 1
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let stN0 := VSSNetState.init 3 0 Q23 G23 params23.threshold κ C
    let stN1 := (stN0.stepRouted 0 codec23 C (.inr (.commitB (.corruptBroadcast (some C_vec))))).2
    let stN2 := (stN1.stepRouted 0 codec23 C (.inr (.commitB (.deliver 1)))).2
    let stN3 := (stN2.stepRouted 0 codec23 C (.inl (0, .sendShare 1 (codec23.enc badShare)))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.shareB 1 .arm))).2
    let stN5 := (stN4.stepRouted 0 codec23 C (.inl (0, .flushShare 1))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.shareB 1 .deliver))).2
    let p7 := stepPartyCheckPure 0 params23 g23 codec23 1 st0 stN6
    p7.1.checked 1 = true ∧
      p7.1.partyShare 1 = none ∧
      (p7.2.complainBcast 1).submitted = some true := by
  intro C r C_vec badShare st0 stN0 stN1 stN2 stN3 stN4 stN5 stN6 p7
  have hbad : ¬Shamir.Feldman.verifyShare params23 g23 C_vec 1 badShare :=
    not_verifyShare_succ r 4 1
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [p7, stepPartyCheckPure, st0, stN6, stN5, stN4, stN3, stN2, stN1, stN0, VSSNetState.init,
      stepRouted_inl, stepRouted_inr, VSSNetState.onInput, VSSNetState.onBackdoor,
      BroadcastState.onInput, BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor,
      shareDom, codec23.dec_enc, C, hbad, Option.isNone, Option.map]

private theorem reconstructFromOpens_one_good_one_bad (r : Shamir.Randomness params23) (s : Q23) :
    let C_vec := Shamir.Feldman.commit params23 g23 r s
    let f₁ : Fin 3 → Option Q23 := fun j =>
      if j = 0 then some (Shamir.share params23 r s 0)
      else if j = 2 then some (Shamir.share params23 r s 2 + 1)
      else none
    reconstructFromOpens params23 g23 C_vec f₁ = none := by
  intro C_vec f₁
  have hbad2 :
      ¬Shamir.Feldman.verifyShare params23 g23 C_vec 2 (Shamir.share params23 r s 2 + 1) :=
    not_verifyShare_succ r s 2
  dsimp only [reconstructFromOpens]
  split_ifs with hcard1
  · exfalso
    refine absurd (hcard1.trans (Finset.card_le_card (t := ({0} : Finset (Fin 3))) ?_)) (by
      simp [params23])
    intro j hj
    replace hj := (Finset.mem_filter.mp hj).2
    fin_cases j
    · simp
    · simp [f₁] at hj
    · simp [f₁, hbad2] at hj
  · rfl

private theorem reconstructFromOpens_two_good_one_bad (r : Shamir.Randomness params23) (s : Q23) :
    let C_vec := Shamir.Feldman.commit params23 g23 r s
    let f₂ : Fin 3 → Option Q23 := fun j =>
      if j = 2 then some (Shamir.share params23 r s 2 + 1) else some (Shamir.share params23 r s j)
    reconstructFromOpens params23 g23 C_vec f₂ = some s := by
  intro C_vec f₂
  have hver0 : Shamir.Feldman.verifyShare params23 g23 C_vec 0 (Shamir.share params23 r s 0) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r s 0
  have hver1 : Shamir.Feldman.verifyShare params23 g23 C_vec 1 (Shamir.share params23 r s 1) :=
    Shamir.Feldman.verifyShare_commit params23 g23 r s 1
  dsimp only [reconstructFromOpens]
  split_ifs with hcard2
  · congr 1
    refine schnorrGroups.smul_generator_injective d23
      ((Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params23 g23 C_vec hcard2 _
        ?_).trans (Shamir.Feldman.commit_zero params23 g23 r s))
    rintro ⟨j, hj⟩
    have hj' := (Finset.mem_filter.mp hj).2
    cases hfj : f₂ j with
    | none => simp [hfj] at hj'
    | some σ =>
      rw [hfj] at hj'
      dsimp only at hj' ⊢
      split_ifs at hj' ⊢ with hok
      · exact hok
      · simp at hj'
  · exfalso
    refine hcard2 (le_trans (by simp [params23])
      (Finset.card_le_card (s := ({0, 1} : Finset (Fin 3))) ?_))
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp [Finset.mem_filter, f₂, hver0]
    · simp [Finset.mem_filter, f₂, hver1]

private theorem open_reconstruction_threshold_and_verified_filter (κ : ℕ) :
    let C : Finset (Fin 3) := {2}
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let stH : VSSHybridState 3 Q23 G23 params23 :=
      { dealOut := fun j => if j = 2 then none else some true
        dealCommit := fun _ => some C_vec
        partyShare := fun j => some (Shamir.share params23 r 4 j)
        openReq := fun _ => true }
    let stN0 := VSSNetState.init 3 0 Q23 G23 1 κ C
    let p0 := stepOpenPure 0 params23 codec23 0 stH stN0
    let p1 := stepOpenPure 0 params23 codec23 1 p0.1 p0.2
    let stN1 := (p1.2.stepRouted 0 codec23 C (.inr (.openB 0 .finalize))).2
    let stN2 := (stN1.stepRouted 0 codec23 C (.inr (.openB 0 (.deliver 1)))).2
    let stN3 := (stN2.stepRouted 0 codec23 C
      (.inr (.openB 2 (.corruptBroadcast (some (Shamir.share params23 r 4 2 + 1)))))).2
    let stN4 := (stN3.stepRouted 0 codec23 C (.inr (.openB 2 (.deliver 1)))).2
    let pOne := stepFinishOpenPure params23 g23 1 p1.1 stN4
    let stN5 := (stN4.stepRouted 0 codec23 C (.inr (.openB 1 .finalize))).2
    let stN6 := (stN5.stepRouted 0 codec23 C (.inr (.openB 1 (.deliver 1)))).2
    let pTwo := stepFinishOpenPure params23 g23 1 p1.1 stN6
    p0.1.openSent 0 = true ∧
      p1.1.openSent 1 = true ∧
      pOne.1.openOut 1 = none ∧
      pOne.1.partyView 1 = some .dealt ∧
      pTwo.1.openOut 1 = some 4 ∧
      pTwo.1.partyView 1 = some (.reconstructed 4) := by
  intro C r C_vec stH stN0 p0 p1 stN1 stN2 stN3 stN4 pOne stN5 stN6 pTwo
  have hpoll4 : pollOpenMap 1 stN4 = fun j =>
      if j = 0 then some (Shamir.share params23 r 4 0)
      else if j = 2 then some (Shamir.share params23 r 4 2 + 1)
      else none := by
    ext j; fin_cases j <;>
      simp [pollOpenMap, stN4, stN3, stN2, stN1, p1, p0, stepOpenPure, stH, stN0,
        VSSNetState.init, VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput,
        VSSNetState.onBackdoor, BroadcastState.onInput, BroadcastState.onBackdoor, Option.isNone,
        Option.map, C]
  have hpoll6 : pollOpenMap 1 stN6 = fun j =>
      if j = 2 then some (Shamir.share params23 r 4 2 + 1)
      else some (Shamir.share params23 r 4 j) := by
    ext j; fin_cases j <;>
      simp [pollOpenMap, stN6, stN5, stN4, stN3, stN2, stN1, p1, p0, stepOpenPure, stH, stN0,
        VSSNetState.init, VSSNetState.stepRouted, routedPure, routeNet, VSSNetState.onInput,
        VSSNetState.onBackdoor, BroadcastState.onInput, BroadcastState.onBackdoor, Option.isNone,
        Option.map, C]
  have hrecOne : reconstructFromOpens params23 g23 C_vec (pollOpenMap 1 stN4) = none := by
    rw [hpoll4]; exact reconstructFromOpens_one_good_one_bad r 4
  have hrecTwo : reconstructFromOpens params23 g23 C_vec (pollOpenMap 1 stN6) = some 4 := by
    rw [hpoll6]; exact reconstructFromOpens_two_good_one_bad r 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [pOne, pTwo, stepFinishOpenPure, p1, p0, stepOpenPure, stH, hrecOne, hrecTwo,
      VSSHybridState.partyView]

private theorem invalid_resolution_forces_abort :
    let r : Shamir.Randomness params23 := fun _ => 3
    let C_vec := Shamir.Feldman.commit params23 g23 r (4 : Q23)
    let compl : Fin 3 → Option Bool := Function.update (fun _ => some false) 1 (some true)
    let badRes : Fin 3 → Option Q23 :=
      fun j => if j = 1 then some (Shamir.share params23 r 4 1 + 1) else none
    let st0 : VSSHybridState 3 Q23 G23 params23 := {}
    let st1 := finishDealOfReplies params23 g23 1 st0 C_vec compl
      (some (.resolveOut (.delivered (some badRes))))
    st1.dealOut 1 = some false ∧ st1.partyView 1 = some .aborted := by
  intro r C_vec compl badRes st0 st1
  have hval : validResMap params23 g23 C_vec compl badRes = false := validResMap_bad1_false r 4
  refine ⟨?_, ?_⟩ <;> simp [st1, st0, finishDealOfReplies, hval, VSSHybridState.partyView]

end CslibFrontierTests.Crypto.UCVSS

/-!
## Executable Trace and Module-Client Tests for Ideal VSS (`fvss`)

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`:

1. **Honest deal, open, and reconstruction trace (`n = 3, dealer = 0, C = {2}`)**: checks receipt
   delivery (`.dealt`), rejection of premature `deliverOpen` before `honestOpen` and `openReq`,
   unlocking of `openedSecret` on the first honest `openReq`, and consistent `.reconstructed 42`.
2. **Honest-dealer non-preemption, write-once `submitted`, early delivery, receipt-before-open, and
   corrupt-only `openReq` isolation**: checks that non-dealer `.deal 99`, second dealer `.deal 43`,
   `finalizeDeal` before `deal`, `deliverDeal 1` before `finalizeDeal`, `corruptDeal none` against
   an honest dealer, honest `.openReq` after `finalizeDeal` but before `deliverDeal 1`, and corrupt
   party `2`'s `.openReq`/`.deliverOpen 2` all fail to overwrite, pre-empt, or reveal the secret.
3. **Corrupt-dealer consistent reconstruction and binding (`n = 3, dealer = 0, C = {0}`)**: checks
   that once a corrupt dealer latches `some 77`, later `corruptDeal none`/`some 99` are ignored and
   both honest parties reconstruct `77`.
4. **Corrupt-dealer unanimous abort (`n = 3, dealer = 0, C = {0}`)**: checks that latching `none`
   delivers `.aborted` to both honest parties and turns later `corruptDeal`/`openReq`/`deliverOpen`
   into no-ops.
5. **Deal-phase parity-leakage privacy witness**: exercises `fvss_deal_privacy` with non-constant
   parity leakage `fun s : ℕ => s % 2` on distinct secrets `2` and `4` along a 4-query
   environment/adversary program `parityDealProg`.
6. **Commitment-leakage separation for `fvssCommitted`**: checks that `fvssCommitted 3 0 ℕ ℕ 1`
   produces distinct backdoor `.poll` replies for secrets `2` and `5`.
-/
namespace CslibFrontierTests.Crypto.UCVSSFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

private def runStep {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (st : VSSState n S) (act : (Fin n × VSSInput S) ⊕ VSSBackQ n S) : VSSState n S :=
  match act with
  | .inl (i, x) => (st.onInput dealer i x).2
  | .inr q => (st.onBackdoor dealer leak q).2

private def runTrace {n : ℕ} {S L : Type} (dealer : Fin n) (leak : S → L)
    (init : VSSState n S) (acts : List ((Fin n × VSSInput S) ⊕ VSSBackQ n S)) : VSSState n S :=
  acts.foldl (runStep dealer leak) init

/-! ### 1. Honest deal + open + reconstruct (`n = 3, dealer = 0, C = {2}`) -/

private def honestAfterDeal : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({2} : Finset (Fin 3)) }
    [ .inl (0, .deal 42),
      .inr .finalizeDeal,
      .inr (.deliverDeal 0),
      .inr (.deliverDeal 1),
      .inr (.deliverOpen 0) ]

private def honestAfterParty1Open : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestAfterDeal
    [ .inl (1, .openReq),
      .inr (.deliverOpen 0),
      .inr (.deliverOpen 1) ]

private def honestAfterBothOpen : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestAfterParty1Open
    [ .inl (0, .openReq),
      .inr (.deliverOpen 0) ]

private theorem honestDeal_open_reconstruct_trace :
    honestAfterDeal.partyView 0 = some .dealt ∧
      honestAfterDeal.partyView 1 = some .dealt ∧
      (honestAfterDeal.status fun _ => ()).openedSecret = none ∧
      honestAfterParty1Open.honestOpen = true ∧
      (honestAfterParty1Open.status fun _ => ()).openedSecret = some 42 ∧
      honestAfterParty1Open.partyView 0 = some .dealt ∧
      honestAfterParty1Open.partyView 1 = some (.reconstructed 42) ∧
      honestAfterBothOpen.partyView 0 = some (.reconstructed 42) ∧
      honestAfterBothOpen.partyView 1 = some (.reconstructed 42) := by
  decide

/-! ### 2. Non-preemption, write-once `submitted`, early delivery, receipt-before-open -/

private def honestPreemptAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({2} : Finset (Fin 3)) }
    [ .inl (1, .deal 99),
      .inr .finalizeDeal,
      .inr (.deliverDeal 1),
      .inr (.corruptDeal none),
      .inl (1, .openReq) ]

private def receiptBeforeOpenAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) honestPreemptAttempt
    [ .inl (0, .deal 42),
      .inl (0, .deal 43),
      .inr .finalizeDeal,
      .inl (1, .openReq),
      .inr (.deliverOpen 1) ]

private def corruptOnlyOpenAttempt : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) receiptBeforeOpenAttempt
    [ .inr (.deliverDeal 2),
      .inl (2, .openReq),
      .inr (.deliverOpen 2) ]

private theorem honestDealer_negative_rules_and_isolation :
    honestPreemptAttempt.submitted = none ∧
      honestPreemptAttempt.dealOutcome = none ∧
      honestPreemptAttempt.dealtDelivered = ∅ ∧
      honestPreemptAttempt.openReqs = ∅ ∧
      honestPreemptAttempt.honestOpen = false ∧
      receiptBeforeOpenAttempt.submitted = some 42 ∧
      receiptBeforeOpenAttempt.dealOutcome = some (some 42) ∧
      receiptBeforeOpenAttempt.honestOpen = false ∧
      receiptBeforeOpenAttempt.openReqs = ∅ ∧
      receiptBeforeOpenAttempt.openDelivered = ∅ ∧
      receiptBeforeOpenAttempt.partyView 1 = none ∧
      corruptOnlyOpenAttempt.honestOpen = false ∧
      (corruptOnlyOpenAttempt.status fun _ => ()).openedSecret = none ∧
      corruptOnlyOpenAttempt.openDelivered = ∅ ∧
      corruptOnlyOpenAttempt.partyView 2 = some .dealt := by
  decide

/-! ### 3. Corrupt-dealer consistent reconstruction & binding (`C = {0}`) -/

private def corruptDealtState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({0} : Finset (Fin 3)) }
    [ .inr (.corruptDeal (some 77)),
      .inr (.deliverDeal 1),
      .inr (.deliverDeal 2),
      .inr (.corruptDeal none),
      .inr (.corruptDeal (some 99)) ]

private def corruptReconstructedState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) corruptDealtState
    [ .inl (1, .openReq),
      .inl (2, .openReq),
      .inr (.deliverOpen 1),
      .inr (.deliverOpen 2) ]

private theorem corruptDealer_consistent_and_binding :
    corruptDealtState.dealOutcome = some (some 77) ∧
      corruptDealtState.partyView 1 = some .dealt ∧
      corruptDealtState.partyView 2 = some .dealt ∧
      corruptReconstructedState.partyView 1 = some (.reconstructed 77) ∧
      corruptReconstructedState.partyView 2 = some (.reconstructed 77) := by
  decide

/-! ### 4. Corrupt-dealer unanimous abort (`C = {0}`) -/

private def corruptAbortedState : VSSState 3 ℕ :=
  runTrace (0 : Fin 3) (fun _ : ℕ => ()) { corrupt := ({0} : Finset (Fin 3)) }
    [ .inr (.corruptDeal none),
      .inr (.deliverDeal 1),
      .inr (.deliverDeal 2),
      .inr (.corruptDeal (some 77)),
      .inl (1, .openReq),
      .inr (.deliverOpen 1) ]

private theorem corruptDealer_unanimous_abort :
    corruptAbortedState.dealOutcome = some none ∧
      corruptAbortedState.partyView 1 = some .aborted ∧
      corruptAbortedState.partyView 2 = some .aborted ∧
      corruptAbortedState.openReqs = ∅ ∧
      corruptAbortedState.openDelivered = ∅ := by
  decide

/-! ### 5. Deal-phase parity-leakage privacy witness -/

private def parityDealProg :
    VSSProg 3 ℕ ℕ (Option (VSSOutput ℕ) × RoutedNetR (VSSOutput ℕ) (VSSBackR 3 ℕ ℕ)) := do
  let _ ← queryAdv (.inr .finalizeDeal)
  let _ ← queryAdv (.inr (.deliverDeal 1))
  let back ← queryAdv (.inr .poll)
  let out1 ← queryParty 1 .poll
  return (out1, back)

/-- Under non-constant parity leakage `· % 2`, secrets `2` and `4` induce the exact same output
computation along the 4-query deal-phase program `parityDealProg`. -/
private theorem fvss_parity_deal_privacy (κ : ℕ) :
    (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2) =
      (Prod.fst <$> (corruptRouter ({2} : Finset (Fin 3))
        ((fvss 3 (0 : Fin 3) ℕ ℕ (· % 2)).toProtocol κ {2})).runFrom parityDealProg
        (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 4)).2) := by
  refine fvss_deal_privacy (0 : Fin 3) (· % 2) κ {2} (by decide) parityDealProg ?_
  dsimp only [parityDealProg]
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  refine (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ?_
  exact OracleComp.QueriesSatisfy.pure _

/-! ### 6. Commitment leakage witness for `fvssCommitted` -/

/-- In `fvssCommitted 3 0 ℕ ℕ (1 : ℕ)`, backdoor `.poll` produces distinct replies for secrets `2`
and `5`, witnessing that `fvssCommitted` leaks `s • (1 : ℕ)`. -/
private theorem fvssCommitted_leaks_commitment :
    let F := fvssCommitted 3 (0 : Fin 3) ℕ ℕ (1 : ℕ)
    let st2 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 2)).2
    let st5 := (({ corrupt := ({2} : Finset (Fin 3)) } : VSSState 3 ℕ).onInput 0 0 (.deal 5)).2
    ((F.onBackdoor .poll st2).eval).map Prod.fst ≠
      ((F.onBackdoor .poll st5).eval).map Prod.fst := by
  intro F st2 st5 h
  have hpure : PMF.pure (st2.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 =
      PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 := by
    simpa only [F, fvssCommitted, fvss, ProbComp.eval_pure, PMF.pure_map] using h
  have hmem : (st2.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1 ∈
      (PMF.pure (st5.onBackdoor (0 : Fin 3) (fun s : ℕ => s • (1 : ℕ)) .poll).1).support := by
    rw [← hpure, PMF.mem_support_pure_iff]
  rw [PMF.mem_support_pure_iff] at hmem
  have hst : (st2.status (fun s : ℕ => s • (1 : ℕ))).submittedLeak =
      (st5.status (fun s : ℕ => s • (1 : ℕ))).submittedLeak :=
    congrArg VSSStatus.submittedLeak (VSSBackR.status.inj hmem)
  have hsmul : (2 : ℕ) • (1 : ℕ) = (5 : ℕ) • (1 : ℕ) := by
    simpa only [st2, st5, VSSState.onInput, VSSState.status, Option.isNone_none, and_self,
      ↓reduceIte, Option.map_some, Option.some.injEq] using hst
  revert hsmul
  decide

end CslibFrontierTests.Crypto.UCVSSFunctionality

namespace CslibFrontierTests.Crypto.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.UCVSS
open scoped NNReal

private def simHiding23 : Adversary 3
    (RoutedNetQ 3 (VSSInput Q23) (VSSFullNetQ 3 Q23 G23 params23.threshold))
    (RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold))
    (RoutedNetQ 3 (VSSInput Q23) (VSSBackQ 3 Q23))
    (RoutedNetR (VSSOutput Q23) (VSSBackR 3 Q23 Unit)) := fun _ _ =>
  { State := Bool
    init := pure false
    handle := fun q s => match q with
      | .inl _ => pure (.inr (.inl .ack), s)
      | .inr (.inl .stepDealer) => do
        let _ ← Cslib.ProbOracleComp.query (.inr .poll)
        return (.inr (.inl .ack), true)
      | .inr (.inr (.inr (.commitB .poll))) =>
        let C_vec? := if s then some (fun (_ : Fin (params23.threshold + 1)) => g23) else none
        return (.inr (.inr (.inr (.commitR (.status C_vec? C_vec? ∅)))), s)
      | .inr _ => return (.inr (.inl .ack), s) }

example :
    Game.succProbability
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 ∧
      Game.succProbability
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 ∧
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0)
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23))
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23)
        ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
        (fvssHiding 3 0 Q23).toProtocol 1 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ RealizesWithin (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
        (fvssHiding 3 0 Q23) 1 (fun _ _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ Realizes (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (fvssHiding 3 0 Q23) := by
  have hg : g23 ≠ 0 := SchnorrGroup.generator_ne_zero d23
  have hreal :
      Game.succProbability
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 :=
    succProbability_vssProtocol_commitLeakTest 3 0 Q23 G23 params23 hg codec23 0
  have hideal :
      Game.succProbability
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 :=
    succProbability_fvssHiding_commitLeakTest 3 0 Q23 G23 params23.threshold g23 simHiding23 0
  have hadv :
      Game.advantage
        (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23)
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0)
        (ucGame (fvssHiding 3 0 Q23).toProtocol simHiding23
          (commitLeakTest 3 0 Q23 G23 params23.threshold g23) 0) = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest 3 0 Q23 G23 params23 hg codec23 simHiding23 0
  refine ⟨hreal, hideal, hadv,
    not_vssProtocol_indistinguishableWithin_fvssHiding 3 0 Q23 G23 params23 hg codec23
      simHiding23 (fun _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num),
    not_vssProtocol_emulatesDummyWithin_fvssHiding 3 0 Q23 G23 params23 hg codec23
      1 (fun _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num),
    not_vssProtocol_realizesWithin_fvssHiding 3 0 Q23 G23 params23 hg codec23
      1 (fun _ _ _ => (1 / 4 : ℝ≥0)) 0 (by norm_num),
    not_vssProtocol_realizes_fvssHiding 3 0 Q23 G23 params23 hg codec23⟩

section CommittedE2E

open Cslib
open Cslib.Crypto.Protocols.SecretSharing

private abbrev E2ESpec := execSpec 3 (VSSInput Q23) (VSSOutput Q23)
  (RoutedNetQ 3 (VSSInput Q23) (VSSFullNetQ 3 Q23 G23 params23.threshold))
  (RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold))

private abbrev E2EProg (α : Type) := ProbOracleComp E2ESpec α

private abbrev E2ESubQ := RoutedNetQ 3 (VSSSubIn 3 Q23 G23 params23.threshold)
  (VSSNetBackQ 3 Q23 G23 params23.threshold)

private def qParty (i : Fin 3) (x : VSSInput Q23) : E2EProg (Option (VSSOutput Q23)) :=
  ProbOracleComp.query (Sum.inl (i, x))

private def qHyb (q : VSSHybridNetQ 3) : E2EProg (RoutedNetR (VSSOutput Q23)
    (VSSFullNetR 3 Q23 G23 params23.threshold)) :=
  ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl q)))

private def runSub : List E2ESubQ → E2EProg Unit
  | [] => return ()
  | q :: qs => do
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inr q)))
    runSub qs

private noncomputable abbrev vssP (κ : ℕ) (C : Finset (Fin 3)) :=
  corruptRouter C (vssProtocol 3 0 Q23 G23 params23 g23 codec23 κ C)

private noncomputable def onHybP {κ : ℕ} {C : Finset (Fin 3)}
    (f : VSSHybridState 3 Q23 G23 params23 → VSSNetState 3 Q23 G23 params23.threshold →
      VSSHybridState 3 Q23 G23 params23 × VSSNetState 3 Q23 G23 params23.threshold)
    (st : (vssP κ C).State) : (vssP κ C).State :=
  f st.1 st.2

private theorem closeEval_runFrom_runSub (κ : ℕ) (C : Finset (Fin 3)) (qs : List E2ESubQ)
    {α : Type} (k : Unit → E2EProg α) (st : (vssP κ C).State) :
    Machine.closeEval ((vssP κ C).runFrom (runSub qs >>= k) st) =
      Machine.closeEval ((vssP κ C).runFrom (k ())
        (onHybP (fun stH stN =>
          (stH, qs.foldl (fun s q => (s.stepRouted 0 codec23 C q).2) stN)) st)) := by
  induction qs generalizing st with
  | nil =>
    dsimp [runSub, onHybP]
    rw [pure_bind]
    rfl
  | cons q qs ih =>
    have h1 : Machine.closeEval (((vssP κ C).handle (.inr (.inr (.inr q)))).run st) =
        PMF.pure (.inr (.inr (st.2.stepRouted 0 codec23 C q).1),
          onHybP (fun stH stN => (stH, (stN.stepRouted 0 codec23 C q).2)) st) :=
      closeEval_real_subNet 0 params23 g23 codec23 κ C q st.1 st.2
    rw [runSub, bind_assoc, Machine.closeEval_runFrom_query_pure (vssP κ C) _ st _ _ _ h1]
    exact ih _

private inductive E2EHonestStep
  | check
  | finishDeal
  | openStep
  | finishOpen

private abbrev E2EHonestStep.toQ (i : Fin 3) (s : E2EHonestStep) : VSSHybridNetQ 3 :=
  E2EHonestStep.casesOn s (.stepPartyCheck i) (.stepFinishDeal i) (.stepOpen i)
    (.stepFinishOpen i)

private noncomputable def E2EHonestStep.toPure (i : Fin 3) : E2EHonestStep →
    VSSHybridState 3 Q23 G23 params23 → VSSNetState 3 Q23 G23 params23.threshold →
    VSSHybridState 3 Q23 G23 params23 × VSSNetState 3 Q23 G23 params23.threshold
  | .check => stepPartyCheckPure 0 params23 g23 codec23 i
  | .finishDeal => stepFinishDealPure 0 params23 g23 codec23 i
  | .openStep => stepOpenPure 0 params23 codec23 i
  | .finishOpen => stepFinishOpenPure params23 g23 i

private theorem closeEval_runFrom_step (κ : ℕ) (C : Finset (Fin 3)) {i : Fin 3} (hi : i ∉ C)
    (step : E2EHonestStep) (st : (vssP κ C).State) {α : Type}
    (k : RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold) → E2EProg α) :
    Machine.closeEval ((vssP κ C).runFrom
        (ProbOracleComp.query (.inr (.inr (.inl (step.toQ i)))) >>= k) st) =
      Machine.closeEval ((vssP κ C).runFrom (k (.inr (.inl .ack)))
        (onHybP (step.toPure i) st)) := by
  refine Machine.closeEval_runFrom_query_pure (vssP κ C) _ st _ _ _ ?_
  cases step
  · exact (closeEval_real_stepPartyCheck 0 params23 g23 codec23 κ C i st.1 st.2).trans
      (by simp only [E2EHonestStep.toPure, hi, onHybP]; rfl)
  · exact (closeEval_real_stepFinishDeal 0 params23 g23 codec23 κ C i st.1 st.2).trans
      (by simp only [E2EHonestStep.toPure, hi, onHybP]; rfl)
  · exact (closeEval_real_stepOpen 0 params23 g23 codec23 κ C i st.1 st.2).trans
      (by simp only [E2EHonestStep.toPure, hi, onHybP]; rfl)
  · exact (closeEval_real_stepFinishOpen 0 params23 g23 codec23 κ C i st.1 st.2).trans
      (by simp only [E2EHonestStep.toPure, hi, onHybP]; rfl)

private theorem closeEval_runFrom_openReq (κ : ℕ) (C : Finset (Fin 3)) {i : Fin 3} (hi : i ∉ C)
    (st : (vssP κ C).State) {α : Type} (k : Option (VSSOutput Q23) → E2EProg α) :
    Machine.closeEval ((vssP κ C).runFrom
        (ProbOracleComp.query (.inl (i, .openReq)) >>= k) st) =
      Machine.closeEval ((vssP κ C).runFrom (k none)
        (onHybP (fun stH stN =>
          (if stH.dealOut i = some true then
            { stH with openReq := Function.update stH.openReq i true } else stH, stN)) st)) :=
  Machine.closeEval_runFrom_query_pure (vssP κ C) _ st _ _ _
    ((closeEval_real_party 0 params23 g23 codec23 κ C i .openReq st.1 st.2).trans
      (by
        dsimp [onHybP]
        simp only [hi, ↓reduceIte]
        split_ifs with h
        · simp only [h]
          rfl
        · simp only [h]
          rfl))

private theorem closeEval_runFrom_poll (κ : ℕ) (C : Finset (Fin 3)) {i : Fin 3} (hi : i ∉ C)
    (st : (vssP κ C).State) {α : Type} (k : Option (VSSOutput Q23) → E2EProg α) :
    Machine.closeEval ((vssP κ C).runFrom
        (ProbOracleComp.query (.inl (i, .poll)) >>= k) st) =
      Machine.closeEval ((vssP κ C).runFrom (k (st.1.partyView i)) st) :=
  Machine.closeEval_runFrom_query_pure (vssP κ C) _ st _ _ _
    ((closeEval_real_party 0 params23 g23 codec23 κ C i .poll st.1 st.2).trans
      (by simp only [hi]; rfl))

private theorem reconstructFromOpens_pair23 (r : Shamir.Randomness params23) (s : Q23)
    {i j : Fin 3} (hij : i ≠ j) :
    reconstructFromOpens params23 g23 (Shamir.Feldman.commit params23 g23 r s)
      (fun k => if k = i then some (Shamir.share params23 r s i)
        else if k = j then some (Shamir.share params23 r s j) else none) = some s := by
  dsimp only [reconstructFromOpens]
  split_ifs with hauth
  · refine congrArg some
      ((congrArg (Shamir.reconstruct params23 _) (funext fun ⟨k, hk⟩ => ?_)).trans
        (Shamir.reconstruct_share_eq_secret params23 r s hauth))
    have hk' := (Finset.mem_filter.mp hk).2
    rcases eq_or_ne k i with rfl | hki
    · simp [Shamir.Feldman.verifyShare_commit]
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hki, Shamir.Feldman.verifyShare_commit]
      · simp [hki, hkj] at hk'
  · refine False.elim (hauth (Nat.le_trans (by simp [params23])
      ((Finset.card_pair hij).symm.le.trans (Finset.card_le_card
        (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i,
             by simp [Shamir.Feldman.verifyShare_commit]⟩,
           Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
             by simp [hij.symm, Shamir.Feldman.verifyShare_commit]⟩)⟩)))))

private theorem reconstructFromOpens_pair23_ext (r : Shamir.Randomness params23) (s : Q23)
    {i j : Fin 3} (hij : i ≠ j) {shares : Fin 3 → Option Q23}
    (h : ∀ k : Fin 3, shares k = if k = i then some (Shamir.share params23 r s i)
      else if k = j then some (Shamir.share params23 r s j) else none) :
    reconstructFromOpens params23 g23 (Shamir.Feldman.commit params23 g23 r s) shares = some s := by
  rw [funext h]
  exact reconstructFromOpens_pair23 r s hij

private def honestE2EProg : E2EProg Bool := do
  let _ ← qParty 0 (.deal (5 : Q23))
  runSub [.inr (.shareB 0 .arm), .inr (.shareB 1 .arm)]
  let _ ← qHyb .stepDealer
  runSub [.inr (.commitB .finalize), .inr (.commitB (.deliver 0)),
    .inr (.commitB (.deliver 1)), .inr (.shareB 0 .deliver), .inr (.shareB 1 .deliver)]
  let _ ← qHyb (.stepPartyCheck 0)
  let _ ← qHyb (.stepPartyCheck 1)
  runSub [.inl (2, .sendComplain false), .inr (.complainB 0 .finalize),
    .inr (.complainB 1 .finalize), .inr (.complainB 2 (.corruptBroadcast (some false))),
    .inr (.complainB 0 (.deliver 0)), .inr (.complainB 1 (.deliver 0)),
    .inr (.complainB 2 (.deliver 0)), .inr (.complainB 0 (.deliver 1)),
    .inr (.complainB 1 (.deliver 1)), .inr (.complainB 2 (.deliver 1))]
  let _ ← qHyb (.stepFinishDeal 0)
  let _ ← qHyb (.stepFinishDeal 1)
  let r1 ← qParty 1 .poll
  let _ ← qParty 0 .openReq
  let _ ← qParty 1 .openReq
  let _ ← qHyb (.stepOpen 0)
  let _ ← qHyb (.stepOpen 1)
  runSub [.inr (.openB 0 .finalize), .inr (.openB 1 .finalize),
    .inr (.openB 0 (.deliver 1)), .inr (.openB 1 (.deliver 1))]
  let _ ← qHyb (.stepFinishOpen 1)
  let r2 ← qParty 1 .poll
  return decide (r1 = some .dealt ∧ r2 = some (.reconstructed (5 : Q23)))

private noncomputable def corruptE2EProg : E2EProg Bool := do
  let r0 : Shamir.Randomness params23 := fun _ => 3
  let C0 := Shamir.Feldman.commit params23 g23 r0 (4 : Q23)
  runSub [.inr (.commitB (.corruptBroadcast (some C0))), .inr (.commitB (.deliver 1)),
    .inr (.commitB (.deliver 2)), .inr (.shareB 1 .arm), .inr (.shareB 2 .arm),
    .inl (0, .sendShare 1 (codec23.enc (Shamir.share params23 r0 4 1))),
    .inl (0, .sendShare 2 (codec23.enc (Shamir.share params23 r0 4 2))),
    .inr (.shareB 1 .deliver), .inr (.shareB 2 .deliver)]
  let _ ← qHyb (.stepPartyCheck 1)
  let _ ← qHyb (.stepPartyCheck 2)
  runSub [.inl (0, .sendComplain false),
    .inr (.complainB 0 (.corruptBroadcast (some false))),
    .inr (.complainB 1 .finalize), .inr (.complainB 2 .finalize),
    .inr (.complainB 0 (.deliver 1)), .inr (.complainB 1 (.deliver 1)),
    .inr (.complainB 2 (.deliver 1)), .inr (.complainB 0 (.deliver 2)),
    .inr (.complainB 1 (.deliver 2)), .inr (.complainB 2 (.deliver 2))]
  let _ ← qHyb (.stepFinishDeal 1)
  let _ ← qHyb (.stepFinishDeal 2)
  let r1 ← qParty 1 .poll
  let _ ← qParty 1 .openReq
  let _ ← qParty 2 .openReq
  let _ ← qHyb (.stepOpen 1)
  let _ ← qHyb (.stepOpen 2)
  runSub [.inr (.openB 1 .finalize), .inr (.openB 2 .finalize),
    .inr (.openB 1 (.deliver 1)), .inr (.openB 2 (.deliver 1))]
  let _ ← qHyb (.stepFinishOpen 1)
  let r2 ← qParty 1 .poll
  return decide (r1 = some .dealt ∧ r2 = some (.reconstructed (4 : Q23)))

/-- End-to-end honest-dealer (`C = {2}`) completeness and `0`-error simulation witness: both
`vssProtocol` and `(fvssCommitted, vssSim)` succeed with probability `1`. -/
example (κ : ℕ) :
    let test : UCTest 3 (VSSInput Q23) (VSSOutput Q23)
        (RoutedNetQ 3 (VSSInput Q23) (VSSFullNetQ 3 Q23 G23 params23.threshold))
        (RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold)) :=
      ⟨{2}, fun _ _ => honestE2EProg, []⟩
    Game.succProbability (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23) test κ) = 1 ∧
      Game.succProbability (ucGame (fvssCommitted 3 0 Q23 G23 g23).toProtocol
        (vssSim 3 0 Q23 G23 params23 g23 codec23) test κ) = 1 := by
  intro test
  have heval : ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23) test κ =
      PMF.pure true := by
    let P := vssP κ {2}
    let s₀ : P.State := ({}, VSSNetState.init 3 0 Q23 G23 params23.threshold κ {2})
    rw [ucDummyGame, ucGame, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval P _,
      show P.init.eval = PMF.pure s₀ from ProbComp.eval_pure s₀, PMF.pure_bind]
    dsimp only [test, honestE2EProg, qParty, qHyb]
    let st₁ : P.State := onHybP (fun stH stN => ({ stH with dealerInput := some 5 }, stN)) s₀
    let st₂ : P.State := onHybP (fun stH stN =>
      (stH, List.foldl (fun s q => (s.stepRouted 0 codec23 {2} q).2) stN
        [.inr (.shareB 0 .arm), .inr (.shareB 1 .arm)])) st₁
    have hdeal : Machine.closeEval ((P.handle (.inl (0, .deal 5))).run s₀) = PMF.pure (none, st₁) :=
      (closeEval_real_party 0 params23 g23 codec23 κ {2} 0 (.deal 5) s₀.1 s₀.2).trans <| by
        simp only [st₁, s₀, onHybP]
        rfl
    rw [Machine.closeEval_runFrom_query_pure P _ s₀ _ _ _ hdeal, closeEval_runFrom_runSub,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
    have hstep : Machine.closeEval ((P.handle (.inr (.inr (.inl .stepDealer)))).run st₂) =
        (ProbComp.uniform (Shamir.Randomness params23)).eval.map fun r =>
          (.inr (.inl .ack), onHybP (stepDealerWithRand 0 params23 g23 codec23 r 5) st₂) :=
      (closeEval_real_stepDealer 0 params23 g23 codec23 κ {2} st₂.1 st₂.2).trans <| by
        simp only [st₂, st₁, onHybP]
        rfl
    rw [hstep, PMF.bind_map, ProbComp.eval_uniform, PMF.map_bind]
    simp only [Function.comp_def]
    refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
    have h01 : (0 : Fin 3) ∉ ({2} : Finset _) ∧ (1 : Fin 3) ∉ ({2} : Finset _) := by decide
    rw [closeEval_runFrom_runSub, closeEval_runFrom_step κ {2} h01.1 .check,
      closeEval_runFrom_step κ {2} h01.2 .check, closeEval_runFrom_runSub,
      closeEval_runFrom_step κ {2} h01.1 .finishDeal,
      closeEval_runFrom_step κ {2} h01.2 .finishDeal, closeEval_runFrom_poll κ {2} h01.2,
      closeEval_runFrom_openReq κ {2} h01.1, closeEval_runFrom_openReq κ {2} h01.2,
      closeEval_runFrom_step κ {2} h01.1 .openStep, closeEval_runFrom_step κ {2} h01.2 .openStep,
      closeEval_runFrom_runSub, closeEval_runFrom_step κ {2} h01.2 .finishOpen,
      closeEval_runFrom_poll κ {2} h01.2, Machine.runFrom_pure, Machine.closeEval_pure,
      PMF.pure_map]
    congr 1
    simp only [st₂, st₁, s₀, onHybP, E2EHonestStep.toPure, stepDealerWithRand, sendSharesNet,
      List.foldl, show (List.finRange 3) = [0, 1, 2] from rfl, VSSNetState.stepRouted,
      routedPure_inl, routedPure_inr, VSSNetState.init, VSSNetState.onInput, VSSNetState.onBackdoor,
      BroadcastState.onInput, BroadcastState.onBackdoor, SmtState.input, SmtState.backdoor,
      stepPartyCheckPure, Shamir.Feldman.verifyShare_commit, stepFinishDealPure, stepOpenPure,
      stepFinishOpenPure, VSSHybridState.partyView, pollComplainMap, hasComplaint, shareDom,
      Fin.forall_fin_succ, Fin.forall_fin_zero, codec23.dec_enc, Function.update_apply,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, Fin.isValue, Fin.reduceEq,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ↓reduceIte, decide_true, decide_false, true_and,
      or_true, or_false, Bool.false_eq_true, Option.isSome_some, beq_true, Option.isNone_none,
      Option.isSome_none, Option.map_some, Option.getD_some, Option.some_beq_some, Bool.not_false,
      Bool.not_true, Bool.and_true, Bool.or_false, List.any_cons, List.any_nil]
    rw [reconstructFromOpens_pair23_ext r 5 (by decide : (0 : Fin 3) ≠ 1)
      fun k => by fin_cases k <;> simp [pollOpenMap]]
    simp
  have hid : ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23) test κ =
      ucGame (fvssCommitted 3 0 Q23 G23 g23).toProtocol
        (vssSim 3 0 Q23 G23 params23 g23 codec23) test κ := by
    simp only [ucDummyGame, ucGame, exec_dummyAdversary]
    exact eval_exec_vssProtocol_eq_ideal 0 params23 (schnorrGroups.generator_ne_zero d23) codec23
      κ {2} (fun _ => by decide) (fun h => by simp at h) (test.env κ test.aux)
  simp [Game.succProbability, heval, ← hid]

/-- End-to-end corrupt-dealer (`C = {0}`) completeness and `0`-error simulation witness: both
`vssProtocol` and `(fvssCommitted, vssSim)` succeed with probability `1`. -/
example (κ : ℕ) :
    let test : UCTest 3 (VSSInput Q23) (VSSOutput Q23)
        (RoutedNetQ 3 (VSSInput Q23) (VSSFullNetQ 3 Q23 G23 params23.threshold))
        (RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold)) :=
      ⟨{0}, fun _ _ => corruptE2EProg, []⟩
    Game.succProbability (ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23) test κ) = 1 ∧
      Game.succProbability (ucGame (fvssCommitted 3 0 Q23 G23 g23).toProtocol
        (vssSim 3 0 Q23 G23 params23 g23 codec23) test κ) = 1 := by
  intro test
  have heval : ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23) test κ =
      PMF.pure true := by
    let P := vssP κ {0}
    let s₀ : P.State := ({}, VSSNetState.init 3 0 Q23 G23 params23.threshold κ {0})
    have hinit : P.init.eval = PMF.pure s₀ := ProbComp.eval_pure s₀
    dsimp only [ucDummyGame, ucGame, test]
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval P _, hinit, PMF.pure_bind]
    dsimp only [corruptE2EProg, qParty, qHyb]
    rw [closeEval_runFrom_runSub,
      closeEval_runFrom_step κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) .check,
      closeEval_runFrom_step κ {0} (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) .check,
      closeEval_runFrom_runSub,
      closeEval_runFrom_step κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) .finishDeal,
      closeEval_runFrom_step κ {0} (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) .finishDeal,
      closeEval_runFrom_poll κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))),
      closeEval_runFrom_openReq κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))),
      closeEval_runFrom_openReq κ {0} (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))),
      closeEval_runFrom_step κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) .openStep,
      closeEval_runFrom_step κ {0} (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) .openStep,
      closeEval_runFrom_runSub,
      closeEval_runFrom_step κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) .finishOpen,
      closeEval_runFrom_poll κ {0} (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))),
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    congr 1
    dsimp only [s₀, onHybP, E2EHonestStep.toPure]
    simp only [show (List.finRange 3) = [0, 1, 2] from rfl, List.foldl, VSSNetState.stepRouted,
      routedPure_inl, routedPure_inr, VSSNetState.init, VSSNetState.onInput,
      VSSNetState.onBackdoor, BroadcastState.onInput, BroadcastState.onBackdoor, SmtState.input,
      SmtState.backdoor, stepPartyCheckPure, Shamir.Feldman.verifyShare_commit,
      stepFinishDealPure, stepOpenPure, stepFinishOpenPure, VSSHybridState.partyView,
      pollComplainMap, hasComplaint, Fin.forall_fin_succ, Fin.forall_fin_zero,
      shareDom, codec23.dec_enc, Function.update_apply, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, Fin.isValue, Fin.reduceEq, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, ↓reduceIte, decide_true, decide_false, true_and, or_true,
      or_false, Bool.false_eq_true, Option.isSome_some, Option.isSome_none,
      Option.isNone_none, Option.map_some, Option.getD_some, Option.some_beq_some,
      beq_true, Bool.not_false, Bool.not_true, Bool.and_true, Bool.or_false,
      List.any_cons, List.any_nil]
    rw [reconstructFromOpens_pair23_ext (fun _ => 3) 4 (by decide : (1 : Fin 3) ≠ 2)
      fun k => by fin_cases k <;> simp [pollOpenMap]]
    simp
  have hid : ucDummyGame (vssProtocol 3 0 Q23 G23 params23 g23 codec23) test κ =
      ucGame (fvssCommitted 3 0 Q23 G23 g23).toProtocol
        (vssSim 3 0 Q23 G23 params23 g23 codec23) test κ := by
    simp only [ucDummyGame, ucGame, exec_dummyAdversary]
    exact eval_exec_vssProtocol_eq_ideal 0 params23 (schnorrGroups.generator_ne_zero d23)
      codec23 κ {0} (fun h => by simp at h) (fun _ => by simp [params23]) (test.env κ test.aux)
  simp [Game.succProbability, heval, ← hid]

end CommittedE2E

/-!
## `Profile.execCut`, Strict-PPT, and Separation Tests (`UCVSS/Ports`, `UCVSS/ExecCut`)

Exercises all 42 public declarations of `UCVSS/Ports.lean` (11) and `UCVSS/ExecCut.lean` (31):
`𝔽₄` (`n = 3, t = 1`, bounded `codecF4` and unbounded `codecF4Unb`, port round-trips, threshold
accept/reject, certificates, caps, concrete/asymptotic emulation, `fvssHiding` separation),
`(κ, z)`-scaling environments (`scaleBitsEnv`, `scaleShareEnv`) with `unarySampler`, non-steady
`saveShareAdv`, `#10521` echo-doubling separation (`vssDoublingAdv`, `vssFeedbackEnv`), and
odd-prime Schnorr `(23, 11, 2)` (`ZMod 11`: `t = 0` exact emulation, `t = 1` dyadic-free
results, and `1 / 11` dyadic-boundary refutations of `vssProtocol.IsPPT` and `vssSim.IsPPT`).
-/

section ExecCutTests

open Cslib Cslib.ForMathlib Cslib.Probability Cslib.Crypto.Protocols.SecretSharing
  Turing.MultiTapeTM

/-! ### 1. Concrete `𝔽₄` (`n = 3, t = 1, dealer = 0, g = 1`) setup and codecs -/

private abbrev F4 : Type := QuadraticAlgebra (ZMod 2) 1 1

private instance : DecidableEq F4 := Cslib.F4.equivBits.decidableEq

private def encF4 : F4 ↪ List Bool :=
  Cslib.F4.equivBits.toEmbedding.trans (encProd encBool encBool)

private def decF4 : Decoder encF4 :=
  (Decoder.bool.pair .bool).mapEquiv Cslib.F4.equivBits

private def f4Pt : Fin 3 → Bool × Bool
  | 0 => (true, false)
  | 1 => (false, true)
  | 2 => (true, true)

private def paramsF4 : Shamir.Params F4 (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := Cslib.F4.equivBits.symm (f4Pt i)
  point_injective i j h := by
    have hp := Cslib.F4.equivBits.symm.injective h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hp (by decide)
  point_nonzero i h := by
    have h0 : Cslib.F4.equivBits (0 : F4) = (false, false) := rfl
    have hp := congrArg Cslib.F4.equivBits h
    rw [Equiv.apply_symm_apply, h0] at hp
    fin_cases i <;> exact absurd hp (by decide)

private theorem hdyadF4 : ∃ k, Fintype.card F4 ^ paramsF4.threshold = 2 ^ k :=
  ⟨2, by simp [paramsF4, Cslib.F4.card]⟩

private theorem length_encF4 (x : F4) : (encF4 x).length = 4 := by
  change (encProd encBool encBool (Cslib.F4.equivBits x)).length = 4
  enc_len

private def codecF4 : ShareCodec F4 where
  enc := encF4
  dec w := if w.length ≤ 4 then some (decF4.decode w) else none
  dec_enc x := by simp [length_encF4, decF4.decode_enc]

private theorem codecF4_dec_poly :
    ComputableInPolyTime codecF4.dec encBits (encSilentOption encF4) := by
  have _ := decF4.computableInPolyTime
  realize_ppt [codecF4]

private theorem codecF4_dec_len (w : List Bool) (hw : (codecF4.dec w).isSome = true) :
    w.length ≤ 4 := by
  dsimp only [codecF4] at hw
  split_ifs at hw with h
  · exact h
  · simp at hw

private def codecF4Unb : ShareCodec F4 where
  enc := encF4
  dec w := some (decF4.decode w)
  dec_enc x := congrArg some (decF4.decode_enc x)

private theorem codecF4Unb_dec_poly :
    ComputableInPolyTime codecF4Unb.dec encBits (encSilentOption encF4) := by
  have _ := decF4.computableInPolyTime
  realize_ppt [codecF4Unb]

private abbrev partyPF4 := vssPartyPort 3 decF4
private abbrev backPF4 := vssBackPort 3 decF4 decF4
private abbrev protoNetPF4 := vssProtocolNetPort 3 1 decF4 decF4
private abbrev realPF4 := vssRealNetPort 3 1 decF4 decF4
private abbrev idealPF4 := vssIdealNetPort 3 decF4 decF4
private abbrev F4RealQ := RoutedNetQ 3 (VSSInput F4) (VSSFullNetQ 3 F4 F4 1)
private abbrev F4RealR := RoutedNetR (VSSOutput F4) (VSSFullNetR 3 F4 F4 1)
private def bitsPort : WordPort (List Bool) (List Bool) := WordPort.ofDecoder .bits .bits

private def unarySampler : Computational.Sampler := fun κ => pure (List.replicate κ true)

private theorem unarySampler_isPPT : IsPPTOn encUnary encBits unarySampler :=
  (ComputableInPolyTime.bitsReplicate true).isPPTOn

private theorem adm_empty : VSSCorruptAdmissible (0 : Fin 3) 1 ∅ :=
  ⟨fun _ => Nat.zero_le _, fun h => (Finset.notMem_empty _ h).elim⟩

private theorem adm_honest2 : VSSCorruptAdmissible (0 : Fin 3) 1 {2} :=
  ⟨fun _ => by decide, fun h => absurd h (by decide)⟩

private theorem adm_corrupt0 : VSSCorruptAdmissible (0 : Fin 3) 1 {0} :=
  ⟨fun h => absurd (by decide) h, fun _ => by decide⟩

/-! ### 2. Port round-trips, threshold boundaries, and `𝔽₄` certificates -/

private example (w : List Bool) (s : F4) :
    (vssInputPort decF4).queryDecoder.decode ((vssInputPort decF4).query (.deal s)) = .deal s ∧
    (vssInputPort decF4).replyDecoder.decode
      ((vssInputPort decF4).reply (.reconstructed s)) = .reconstructed s ∧
    partyPF4.queryDecoder.decode (partyPF4.query (1, .openReq)) = (1, .openReq) ∧
    backPF4.queryDecoder.decode (backPF4.query (.corruptDeal (some s))) = .corruptDeal (some s) ∧
    backPF4.replyDecoder.decode (backPF4.reply .ack) = .ack ∧
    vssSubInEquiv 3 F4 F4 1 (.sendShare 2 w) = .inl (2, w) ∧
    (vssSubInEquiv 3 F4 F4 1).symm (vssSubInEquiv 3 F4 F4 1 .recvShare) = .recvShare ∧
    vssSubOutEquiv 3 F4 F4 1 (.shareOut w) = .inl w ∧
    (vssSubOutEquiv 3 F4 F4 1).symm (vssSubOutEquiv 3 F4 F4 1 (.openOut (.delivered (some s)))) =
      .openOut (.delivered (some s)) ∧
    (vssSubInputPort 3 1 decF4 decF4).queryDecoder.decode
      ((vssSubInputPort 3 1 decF4 decF4).query (.sendShare 2 w)) = .sendShare 2 w ∧
    (vssNetBackPort 3 1 decF4 decF4).queryDecoder.decode
      ((vssNetBackPort 3 1 decF4 decF4).query (.commitB .poll)) = .commitB .poll ∧
    (vssHybridNetPort 3).queryDecoder.decode
      ((vssHybridNetPort 3).query (.stepPartyCheck 1)) = .stepPartyCheck 1 ∧
    protoNetPF4.queryDecoder.decode (protoNetPF4.query (.inl .stepDealer)) = .inl .stepDealer ∧
    realPF4.replyDecoder.decode (realPF4.reply (.inr (.inr (.inl (some (.shareOut w)))))) =
      .inr (.inr (.inl (some (.shareOut w)))) ∧
    idealPF4.queryDecoder.decode (idealPF4.query (.inr .finalizeDeal)) = .inr .finalizeDeal ∧
    (∀ B : ℕ, (codecF4Unb.dec (List.replicate (B + 1) true)).isSome = true ∧
      B < (List.replicate (B + 1) true).length) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, rfl, Equiv.symm_apply_apply _ _, rfl,
    Equiv.symm_apply_apply _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, fun _ => ⟨rfl, by simp⟩⟩

private example :
    VSSCorruptAdmissible (0 : Fin 3) 1 ∅ ∧
    VSSCorruptAdmissible (0 : Fin 3) 1 {2} ∧
    VSSCorruptAdmissible (0 : Fin 3) 1 {0} ∧
    ¬ VSSCorruptAdmissible (0 : Fin 3) 1 {1, 2} ∧
    ¬ VSSCorruptAdmissible (0 : Fin 3) 1 {0, 1} ∧
    ¬ VSSCorruptAdmissible (0 : Fin 3) 1 Finset.univ ∧
    ¬ (vssExecCutSource 3 0 1 decF4 decF4 realPF4).Tests partyPF4 realPF4
        (dummyAdversary 3 _ _) {1, 2} (commitLeakEnv 3 0 F4 F4 1 1) ∧
    ¬ (vssExecCutSource 3 0 1 decF4 decF4 realPF4).Tests partyPF4 realPF4
        (dummyAdversary 3 _ _) {0, 1} (commitLeakEnv 3 0 F4 F4 1 1) ∧
    ¬ (vssExecCutSource 3 0 1 decF4 decF4 realPF4).Tests partyPF4 realPF4
        (dummyAdversary 3 _ _) Finset.univ (commitLeakEnv 3 0 F4 F4 1 1) := by
  have h12 : ¬ VSSCorruptAdmissible (0 : Fin 3) 1 {1, 2} := fun h => by
    have := h.1 (by decide)
    norm_num at this
  have h01 : ¬ VSSCorruptAdmissible (0 : Fin 3) 1 {0, 1} := fun h => by
    have := h.2 (by decide)
    norm_num at this
  have hu : ¬ VSSCorruptAdmissible (0 : Fin 3) 1 Finset.univ := fun h => by
    have := h.2 (by decide)
    norm_num at this
  exact ⟨adm_empty, adm_honest2, adm_corrupt0, h12, h01, hu,
    fun h => h12 h.2.2, fun h => h01 h.2.2, fun h => hu h.2.2⟩

private example :
    (fvss 3 0 F4 (List Bool) (fun s => encF4 s)).IsPPT partyPF4
      (vssBackPort 3 decF4 .bits) ∧
    (fvssCommitted 3 0 F4 F4 (1 : F4)).IsPPT partyPF4 backPF4 ∧
    Machine.IsReplyBounded (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol WordInterface.empty
      (WordInterface.protocol partyPF4 backPF4) ∧
    SteadyAdversaryAdmissible idealPF4 realPF4 (vssSim 3 0 F4 F4 paramsF4 1 codecF4) ∧
    (vssSim 3 0 F4 F4 paramsF4 1 codecF4).IsPPT idealPF4 realPF4 ∧
    (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4).IsPPT partyPF4 protoNetPF4 ∧
    (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb).IsPPT partyPF4 protoNetPF4 ∧
    AdversaryRequestCostBounded idealPF4 realPF4 (vssSim 3 0 F4 F4 paramsF4 1 codecF4) ∧
    Computational.ExecCap partyPF4 backPF4 realPF4 (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
      (vssSim 3 0 F4 F4 paramsF4 1 codecF4) {2} (commitLeakEnv 3 0 F4 F4 1 1) :=
  ⟨fvss_isPPT 3 0 (fun s => encF4 s) decF4 .bits,
    fvss_isPPT 3 0 (fun s : F4 => s • (1 : F4)) decF4 decF4,
    fvss_isReplyBounded 3 0 (fun s : F4 => s • (1 : F4)) decF4 decF4,
    vssSim_steadyAdversaryAdmissible 3 0 paramsF4 1 codecF4 decF4 decF4 codecF4_dec_poly hdyadF4,
    vssSim_isPPT 3 0 paramsF4 1 codecF4 decF4 decF4 codecF4_dec_poly hdyadF4,
    vssProtocol_isPPT 3 0 paramsF4 1 codecF4 decF4 decF4 codecF4_dec_poly hdyadF4,
    vssProtocol_isPPT 3 0 paramsF4 1 codecF4Unb decF4 decF4 codecF4Unb_dec_poly hdyadF4,
    adversaryRequestCostBounded_vssSim 3 0 paramsF4 1 codecF4 decF4 decF4,
    execCap_fvss_of_cost 3 0 (fun s : F4 => s • (1 : F4)) decF4 decF4 realPF4
      (vssSim_isPPT 3 0 paramsF4 1 codecF4 decF4 decF4 codecF4_dec_poly hdyadF4) {2} _
      (commitLeakEnv_hasPolyRequestCost 3 0 1 (1 : F4) decF4 decF4)⟩

/-! ### 3. `(κ, z)`-scaling environments and `𝔽₄` concrete/asymptotic emulation -/

private def scaleBitsEnv : Environment 3 (VSSInput F4) (VSSOutput F4) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← queryParty 0 (.deal 1)
    let r ← queryAdv (List.replicate κ true ++ z)
    pure (decide (κ + z.length ≤ r.length))

private theorem scaleBitsEnv_isPPT : scaleBitsEnv.IsPPT partyPF4 bitsPort := by
  let iE := WordInterface.exec partyPF4 bitsPort
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hword : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true ++ e.aux)
      encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.bitsReplicate true).comp (by realize_ppt)) (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool => decide (p.1.secParam + p.1.aux.length ≤ p.2.length))
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ : EnvParam => .inl (0, .deal (1 : F4)))
    (.const _) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_queryBind
      (q := fun e : EnvParam => .inr (List.replicate e.secParam true ++ e.aux))
      (k := fun e w => pure (decide (e.secParam + e.aux.length ≤ w.length)))
      (.const (iE.channel (.inr []))) hword hlim
      (iE.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
        hpost))).congr fun _ _ _ _ => rfl

private theorem scaleBitsEnv_cost : HasPolyRequestCost partyPF4 bitsPort scaleBitsEnv := by
  let iE := WordInterface.exec partyPF4 bitsPort
  let c0 := iE.requestCost (.inr (.inl (0, .deal (1 : F4))))
  refine ⟨fun p => c0 + (p.1 + p.2.length + 1), by realize_ppt [c0], fun κ z => ?_⟩
  dsimp only [scaleBitsEnv, queryParty, queryAdv, ProbOracleComp.query]
  refine ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp only [c0, iE, WordInterface.requestCost, WordInterface.sum,
    WordInterface.net, bitsPort, WordPort.ofDecoder, Decoder.bits, Sum.elim_inr, encBits_apply,
    List.length_append, List.length_replicate]
  omega

private example (B : ℕ) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec partyPF4 bitsPort).requestCost
        (scaleBitsEnv (B + 1) []) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec partyPF4 bitsPort).requestCost
        (scaleBitsEnv 0 (List.replicate (B + 1) false)) B := by
  have hlb (κ : ℕ) (z : List Bool) (h : OracleComp.IsCostBounded
      (WordInterface.exec partyPF4 bitsPort).requestCost (scaleBitsEnv κ z) B) :
      κ + z.length + 1 ≤ B := by
    have h1 := ((OracleComp.IsCostBounded.liftBind_iff.mp h).2 none).mono (Nat.sub_le _ _)
    have h2 : (List.replicate κ true ++ z).length + 1 ≤ B :=
      (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
    simpa only [List.length_append, List.length_replicate] using h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hlb (B + 1) [] h
    simp at this
  · have := hlb 0 (List.replicate (B + 1) false) h
    simp at this

private def scaleShareEnv : Environment 3 (VSSInput F4) (VSSOutput F4) F4RealQ F4RealR :=
  fun κ z => do
    let _ ← queryAdv (.inr (.inr (.inl (0, .sendShare 1 (List.replicate κ true ++ z)))))
    pure true

private theorem scaleShareEnv_isPPT : scaleShareEnv.IsPPT partyPF4 realPF4 := by
  let iE := WordInterface.exec partyPF4 realPF4
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hword : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true ++ e.aux)
      encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.bitsReplicate true).comp (by realize_ppt)) (by realize_ppt)
  have hsub : ComputableInPolyTime
      (fun w : List Bool => (VSSSubIn.sendShare (n := 3) (F := F4) (G := F4) (t := 1) 1 w))
      encBits (vssSubInputPort 3 1 decF4 decF4).query :=
    ((ComputableInPolyTime.sumInl (encProd (encFinEnum (Fin 3)) encBits) encUnit).comp
      ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) 1).prod .id')).of_enc_eq
      fun _ => rfl
  have hq : ComputableInPolyTime
      (fun e : EnvParam => (Sum.inr (Sum.inr (Sum.inl
        ((0 : Fin 3), VSSSubIn.sendShare 1 (List.replicate e.secParam true ++ e.aux)))) : F4RealQ))
      encEnvParam realPF4.query :=
    (ComputableInPolyTime.sumInr partyPF4.query protoNetPF4.query).comp
      ((ComputableInPolyTime.sumInr (vssHybridNetPort 3).query _).comp
        ((ComputableInPolyTime.sumInl _ (vssNetBackPort 3 1 decF4 decF4).query).comp
          ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) 0).prod
            (hsub.comp hword))))
  exact (iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => .inr (.inr (.inr (.inl
      (0, .sendShare 1 (List.replicate e.secParam true ++ e.aux))))))
    (.const (iE.channel (.inr (.inr (.inr (.inl (0, .sendShare 1 []))))))) hq.encoding_comp hlim
    (iE.isOraclePPTOn_lowerWith_pure (ComputableInPolyTime.const true))).congr fun _ _ _ _ => rfl

private theorem scaleShareEnv_cost : HasPolyRequestCost partyPF4 realPF4 scaleShareEnv := by
  let iE := WordInterface.exec partyPF4 realPF4
  let k0 := 2 * (encFinEnum (Fin 3) 0).length + 2 * (encFinEnum (Fin 3) 1).length + 7
  refine ⟨fun p => p.1 + p.2.length + k0, by realize_ppt [k0], fun κ z => ?_⟩
  dsimp only [scaleShareEnv, queryAdv, ProbOracleComp.query]
  refine ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  have hlen (w : List Bool) :
      (realPF4.query (.inr (.inr (.inl (0, .sendShare 1 w))))).length =
        2 * (encFinEnum (Fin 3) 0).length + 2 * (encFinEnum (Fin 3) 1).length + w.length + 6 := by
    have hs : ((vssSubInputPort 3 1 decF4 decF4).query (.sendShare 1 w)).length =
        2 * (encFinEnum (Fin 3) 1).length + w.length + 2 := by
      change (encSum (encProd (encFinEnum (Fin 3)) encBits) encUnit (.inl (1, w))).length = _
      enc_len
    change (encSum partyPF4.query (encSum (vssHybridNetPort 3).query
      (encSum (encProd (encFinEnum (Fin 3)) (vssSubInputPort 3 1 decF4 decF4).query)
        (vssNetBackPort 3 1 decF4 decF4).query))
      (.inr (.inr (.inl (0, .sendShare 1 w))))).length = _
    enc_len [hs]
  change (realPF4.query _).length + 1 + 0 ≤ _
  rw [hlen, List.length_append, List.length_replicate]
  omega

private def vssDoublingAdv :
    ExecAdversary 3 (VSSInput F4) (VSSOutput F4)
      (VSSFullNetQ 3 F4 F4 1) (VSSFullNetR 3 F4 F4 1) (List Bool) (List Bool) :=
  fun _ _ => { State := Unit, init := pure (), handle := fun w () => pure (w ++ w, ()) }

private theorem vssDoublingAdv_steady :
    SteadyAdversaryAdmissible realPF4 bitsPort vssDoublingAdv := by
  have hstep : ComputableInPolyTime
      (fun x : (PPTParam 3 × Unit) × List Bool => (x.2 ++ x.2, ()))
      (encProd (encProd (encPPTParam 3) encUnit) bitsPort.query)
      (encProd bitsPort.reply encUnit) :=
    (ComputableInPolyTime.bitsAppend (.snd _ _) (.snd _ _)).prod (.const ())
  refine SteadyAdversaryAdmissible.of_decoder Decoder.unit (.const ())
    (realPF4.lowerWith_pure (lim := fun x => x.1.1.replyBound) hstep) 0 0
    (fun _ _ _ _ y _ => by
      cases y.2
      exact Nat.le_add_right _ _)
    (fun _ _ _ _ => OracleComp.IsCostBounded.pure _ _)

private theorem vssDoublingAdv_isPPT : vssDoublingAdv.IsPPT realPF4 bitsPort :=
  let ⟨cert, _⟩ := vssDoublingAdv_steady.steady
  ⟨cert⟩

private theorem f4_emul_at (C : Finset (Fin 3)) (hC : VSSCorruptAdmissible (0 : Fin 3) 1 C) :
    (∀ κ, Game.advantage
      (Computational.sampled (exec (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb)
        (dummyAdversary 3 _ _) C scaleShareEnv) unarySampler κ)
      (Computational.sampled (exec (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
        (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) C scaleShareEnv) unarySampler κ) = 0) ∧
    (∀ κ, Game.advantage
      (Computational.sampled (exec (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb)
        vssDoublingAdv C scaleBitsEnv) unarySampler κ)
      (Computational.sampled (exec (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
        (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) vssDoublingAdv) C scaleBitsEnv)
        unarySampler κ) = 0) ∧
    (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 realPF4).Tests partyPF4 realPF4
      (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) C scaleShareEnv ∧
    (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 bitsPort).Tests partyPF4 bitsPort
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) vssDoublingAdv) C scaleBitsEnv ∧
    IsPPT encBool (fun κ z => exec (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
      (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) C scaleShareEnv κ z) ∧
    Computational.ProtocolCap partyPF4 protoNetPF4
      (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb) vssDoublingAdv C scaleBitsEnv := by
  have h1 : (1 : F4) ≠ 0 := one_ne_zero
  have hdw := vss_execCut_dummy_concreteWitness 3 0 paramsF4 h1 codecF4Unb decF4 decF4
    codecF4Unb_dec_poly hdyadF4 id
  have hcw := vss_execCut_concreteWitness 3 0 paramsF4 h1 codecF4Unb decF4 decF4
    codecF4Unb_dec_poly hdyadF4 bitsPort (fun _ => 0) ⟨vssDoublingAdv_isPPT, vssDoublingAdv_steady⟩
  have hda := vss_execCut_dummy_witness 3 0 paramsF4 h1 codecF4Unb decF4 decF4
    codecF4Unb_dec_poly hdyadF4
  have hwa := vss_execCut_witness 3 0 paramsF4 h1 codecF4Unb decF4 decF4 codecF4Unb_dec_poly
    hdyadF4 bitsPort ⟨vssDoublingAdv_isPPT, vssDoublingAdv_steady⟩
  obtain ⟨b1, _, hm1, hr1⟩ := Computational.exists_polyRuntimeSchedule
    scaleShareEnv_isPPT unarySampler_isPPT id .id
  obtain ⟨b2, _, hm2, hr2⟩ := Computational.exists_polyRuntimeSchedule
    scaleBitsEnv_isPPT unarySampler_isPPT (fun _ => 0) (.const 0)
  exact ⟨fun κ => le_antisymm (hdw.bound κ (b1 κ) C scaleShareEnv unarySampler
      ⟨⟨scaleShareEnv_cost, hC⟩, hm1 κ, hr1 κ⟩) zero_le,
    fun κ => le_antisymm (hcw.bound κ (b2 κ) C scaleBitsEnv unarySampler
      ⟨⟨scaleBitsEnv_cost, hC⟩, hm2 κ, hr2 κ⟩) zero_le,
    hda.carry C scaleShareEnv ⟨scaleShareEnv_isPPT, scaleShareEnv_cost, hC⟩,
    hwa.carry C scaleBitsEnv ⟨scaleBitsEnv_isPPT, scaleBitsEnv_cost, hC⟩,
    isPPT_ideal_exec_vss_dummy_execCut 3 0 paramsF4 1 codecF4Unb decF4 decF4
      codecF4Unb_dec_poly hdyadF4 C scaleShareEnv_isPPT scaleShareEnv_cost,
    protocolCap_vssProtocol_of_cost 3 0 paramsF4 1 codecF4Unb decF4 decF4 bitsPort
      vssDoublingAdv_steady.requestCostBounded C scaleBitsEnv scaleBitsEnv_cost⟩

private example :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime partyPF4 bitsPort
        (vssExecCutSource 3 0 1 decF4 decF4 bitsPort) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime partyPF4 bitsPort
        (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 bitsPort) (fun _ => 0))
      (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb) (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
      (fun _ r => r) (fun _ _ => 0) ∧
    Computational.EmulatesOn partyPF4 bitsPort (vssExecCutSource 3 0 1 decF4 decF4 bitsPort)
      (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 bitsPort)
      (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb) (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol ∧
    (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 realPF4).Tests partyPF4 realPF4
      (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) {2} scaleShareEnv ∧
    (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 realPF4).Tests partyPF4 realPF4
      (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) {0} scaleShareEnv :=
  ⟨vss_execCut_concreteEmulates 3 0 paramsF4 one_ne_zero codecF4Unb decF4 decF4
      codecF4Unb_dec_poly hdyadF4 bitsPort (fun _ => 0),
    vss_execCut_emulatesOn 3 0 paramsF4 one_ne_zero codecF4Unb decF4 decF4
      codecF4Unb_dec_poly hdyadF4 bitsPort,
    (f4_emul_at {2} adm_honest2).2.2.1, (f4_emul_at {0} adm_corrupt0).2.2.1⟩

private example :
    (vssExecCutSource 3 0 1 decF4 decF4 realPF4).Eligible realPF4 (dummyAdversary 3 _ _) ∧
    (commitLeakEnv 3 0 F4 F4 1 (1 : F4)).IsPPT partyPF4 realPF4 ∧
    (∃ b : ℕ → Computational.RuntimeBudget, Computational.RuntimeBudget.IsPolynomial b ∧
      ∀ (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ), ε κ (b κ) < 1 / 2 →
        ¬ Computational.ConcreteEmulates
          (Computational.ConcreteProfile.ofRuntime partyPF4 realPF4
            (vssExecCutSource 3 0 1 decF4 decF4 realPF4) (fun _ => 0))
          (Computational.ConcreteProfile.ofRuntime partyPF4 realPF4
            (Computational.Profile.execCut partyPF4 (vssBackPort 3 decF4 .unit) realPF4
              (fvssHiding 3 0 F4).toProtocol) (fun _ => 0))
          (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4) (fvssHiding 3 0 F4).toProtocol
          (fun _ r => r) ε) ∧
    ¬ Computational.ConcreteEmulates
        (Computational.ConcreteProfile.ofRuntime partyPF4 realPF4
          (vssExecCutSource 3 0 1 decF4 decF4 realPF4) (fun _ => 0))
        (Computational.ConcreteProfile.ofRuntime partyPF4 realPF4
          (Computational.Profile.execCut partyPF4 (vssBackPort 3 decF4 .unit) realPF4
            (fvssHiding 3 0 F4).toProtocol) (fun _ => 0))
        (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4) (fvssHiding 3 0 F4).toProtocol
        (fun _ r => r) (fun _ _ => 1 / 4) ∧
    ¬ Computational.EmulatesOn partyPF4 realPF4
        (vssExecCutSource 3 0 1 decF4 decF4 realPF4)
        (Computational.Profile.execCut partyPF4 (vssBackPort 3 decF4 .unit) realPF4
          (fvssHiding 3 0 F4).toProtocol)
        (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4) (fvssHiding 3 0 F4).toProtocol ∧
    ¬ Computational.Realizes (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4) (fvssHiding 3 0 F4)
        partyPF4 realPF4 protoNetPF4 (vssBackPort 3 decF4 .unit) := by
  obtain ⟨b, hb, hnot⟩ := exists_budget_not_vssProtocol_concreteEmulates_fvssHiding 3 0 paramsF4
    (one_ne_zero : (1 : F4) ≠ 0) codecF4 decF4 decF4 (fun _ => 0) (.const 0)
  exact ⟨vssExecCutSource_eligible_dummy 3 0 1 decF4 decF4,
    commitLeakEnv_isPPT 3 0 1 (1 : F4) decF4 decF4,
    ⟨b, hb, hnot _ _⟩,
    hnot _ _ (fun _ _ => 1 / 4) 0 (by norm_num),
    not_vssProtocol_emulatesOn_fvssHiding 3 0 paramsF4 one_ne_zero codecF4 decF4 decF4 _,
    not_vssProtocol_realizes_fvssHiding_comp 3 0 paramsF4 one_ne_zero codecF4 decF4 decF4⟩

/-! ### 4. Non-steady adversary witness (`saveShareAdv`) -/

private def saveShareAdv :
    ExecAdversary 3 (VSSInput F4) (VSSOutput F4)
      (VSSFullNetQ 3 F4 F4 1) (VSSFullNetR 3 F4 F4 1) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := List Bool
      init := pure []
      handle := fun _ s => do
        let r ← ProbOracleComp.query (spec := netSpec F4RealQ F4RealR)
          (.inr (.inr (.inl (0, .recvShare))))
        pure (s, realPF4.reply r) }

private theorem saveShareAdv_isPPT : saveShareAdv.IsPPT realPF4 bitsPort := by
  let iN := WordInterface.net realPF4
  let iE := WordInterface.net bitsPort
  let eArg := encHandlerCall (encPPTParam 3) (encFinite iE.Channel) encBits
  let q0 : F4RealQ := .inr (.inr (.inl (0, .recvShare)))
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 3)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) eArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0))
      (by realize_ppt [eArg, encHandlerCall])
  have hmap := hq.map_with (f := fun x w => (x.2.2, w))
    (by realize_ppt [eArg, encHandlerCall] :
      ComputableInPolyTime (fun p : (PPTParam 3 × (iE.Channel × List Bool) × List Bool) ×
          List Bool => (p.1.2.2, p.2)) (encProd eArg encBits) (encProd encBits encBits))
  have hfst := (ComputableInPolyTime.fst (encPPTParam 3) encBits).polyBounded_length
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder .bits
    init := (ComputableInPolyTime.const (encIn := encPPTParam 3) (encOut := encBits)
      ([] : List Bool)).isPPTOn.congr fun _ => by
        change (pure [] : ProbComp (List Bool)).eval =
          (encBits <$> (pure [] : ProbComp (List Bool))).eval
        rw [map_pure, encBits_apply]
    handle := hmap.of_eq fun _ => by
      dsimp only [wordHandle, saveShareAdv, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder .bits
    growth := fun p _ => bound p
    growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
    preserve := fun p _ _ _ hy => ?_ }⟩
  dsimp only [wordHandle, saveShareAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hzr
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem saveShareAdv_cost : AdversaryRequestCostBounded realPF4 bitsPort saveShareAdv :=
  ⟨fun _ _ => (realPF4.query (.inr (.inr (.inl (0, .recvShare))))).length + 1, .const _,
    fun _ _ _ => ((OracleComp.IsCostBounded.query (cost := (WordInterface.net realPF4).requestCost)
      (Sum.inr (.inr (.inr (.inl (0, .recvShare)))))).bind fun _ => .pure _ 0).mono (le_of_eq (by
        simp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, Nat.add_zero]))⟩

private theorem not_steady_saveShareAdv :
    ¬ SteadyAdversaryAdmissible realPF4 bitsPort saveShareAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s0 : (saveShareAdv 0 ∅).State := []
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let m := 2 * L + 1
  let shareR (f : Fin m → Bool) : F4RealR := .inr (.inr (.inl (some (.shareOut (List.ofFn f)))))
  let replyOf (f : Fin m → Bool) : List Bool := realPF4.reply (shareR f)
  let cap := (Finset.univ : Finset (Fin m → Bool)).sup fun f => (replyOf f).length
  have hlen (f : Fin m → Bool) : ((cert.codec 0 ∅).enc (replyOf f)).length ≤ L := by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle saveShareAdv (WordInterface.net realPF4) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ ((), []) ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [saveShareAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf f),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨shareR f,
          (WordInterface.net realPF4).mem_support_lowerWith_query
            (.inr (.inr (.inl (0, .recvShare)))) (shareR f) cap
            (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f)), ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve ⟨0, cap, ∅⟩ ((), []) s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : (Fin m → Bool) → Fin (L + 1) × (Fin L → Bool) := fun f =>
    let w := (cert.codec 0 ∅).enc (replyOf f)
    (⟨w.length, Nat.lt_succ_of_le (hlen f)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun f₁ f₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf f₁)).length =
        ((cert.codec 0 ∅).enc (replyOf f₂)).length := congrArg (fun x => x.1.val) h
    have hw : (cert.codec 0 ∅).enc (replyOf f₁) = (cert.codec 0 ∅).enc (replyOf f₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen f₁)⟩
        simpa only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hlenEq ▸ hi), Option.getD_some] using hbit
    have hrep := realPF4.reply.injective ((cert.codec 0 ∅).enc.injective hw)
    exact List.ofFn_injective (VSSSubOut.shareOut.inj (Option.some.inj
      (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hrep)))))
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] at hcard
  have hlt : L + 1 < 2 ^ (L + 1) := Nat.lt_pow_self (by decide)
  have hm : 2 ^ m = 2 ^ (L + 1) * 2 ^ L := by
    rw [show m = (L + 1) + L by omega, pow_add]
  have hmul := Nat.mul_lt_mul_of_pos_right hlt (pow_pos (show 0 < 2 by decide) L)
  omega

private example : ¬ (vssExecCutSource 3 0 1 decF4 decF4 bitsPort).Eligible bitsPort saveShareAdv :=
  fun h => not_steady_saveShareAdv h.2

private example (C : Finset (Fin 3)) :
    Computational.ExecCap partyPF4 protoNetPF4 bitsPort
      (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb) saveShareAdv C scaleBitsEnv ∧
    Computational.ExecCap partyPF4 backPF4 bitsPort (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) saveShareAdv) C scaleBitsEnv ∧
    IsPPT encBool (fun κ z => exec (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4Unb)
      saveShareAdv C scaleBitsEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4Unb) saveShareAdv) C scaleBitsEnv κ z) :=
  ⟨execCap_vssProtocol_of_cost 3 0 paramsF4 1 codecF4Unb decF4 decF4 bitsPort
      saveShareAdv_isPPT saveShareAdv_cost C scaleBitsEnv scaleBitsEnv_cost,
    execCap_fvssCommitted_compSim_vssSim_of_cost 3 0 paramsF4 1 codecF4Unb decF4 decF4 bitsPort
      saveShareAdv_isPPT saveShareAdv_cost C scaleBitsEnv scaleBitsEnv_cost,
    isPPT_real_exec_vss_execCut 3 0 paramsF4 1 codecF4Unb decF4 decF4 codecF4Unb_dec_poly hdyadF4
      bitsPort saveShareAdv_isPPT saveShareAdv_cost C scaleBitsEnv_isPPT scaleBitsEnv_cost,
    isPPT_ideal_exec_vss_execCut 3 0 paramsF4 1 codecF4Unb decF4 decF4 codecF4Unb_dec_poly hdyadF4
      bitsPort saveShareAdv_isPPT saveShareAdv_cost C scaleBitsEnv_isPPT scaleBitsEnv_cost⟩

/-! ### 5. `#10521` echo-doubling separation -/

private def vssFeedbackStep (w : List Bool) :
    ProbOracleComp (execSpec 3 (VSSInput F4) (VSSOutput F4) (List Bool) (List Bool)) (List Bool) :=
  queryAdv w

private def vssFeedbackEnv : Environment 3 (VSSInput F4) (VSSOutput F4) (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$> OracleComp.iterate (κ + 1) vssFeedbackStep [true]

private theorem vssFeedbackEnv_isPPT : vssFeedbackEnv.IsPPT partyPF4 bitsPort := by
  let iE := WordInterface.exec partyPF4 bitsPort
  let stepFn : EnvParam → List Bool → FunctionOracleComp iE.Channel (List Bool) := fun e u =>
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (iE.channel (.inr u), iE.request (.inr u))
  have hStep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun pair : EnvParam × List Bool => stepFn pair.1 pair.2) :=
    IsOraclePPTOn.query_take_with (opEncoding := encFinite iE.Channel)
      (.const (iE.channel (.inr []))) (.snd encEnvParam encBits) (by realize_ppt)
  have hSize : PolyBounded (fun e : EnvParam => (encEnvParam e).length)
      (fun e => 1 + e.replyBound) :=
    ((PolyBounded.const 1).add PolyBounded.self).mono fun e => by
      have : e.replyBound ≤ (encEnvParam e).length := by enc_len [encEnvParam_apply]
      omega
  have hIter := (IsOraclePPTOn.iterateWith_spec (initial := fun _ : EnvParam => [true])
    (count := fun e : EnvParam => e.secParam + 1) (step := stepFn) (by realize_ppt)
    (.const (encOut := encBits) [true]) hStep
    (fun e _ w => w.length ≤ 1 + e.replyBound) (fun _ => by simp)
    (fun _ _ _ _ _ _ hmem => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
      exact (List.length_take_le _ _).trans (Nat.le_add_left _ _))
    (size := fun e => 1 + e.replyBound) hSize
    (fun _ _ _ _ h => by simpa [encBits_apply] using h)).1
  refine (hIter.map (ComputableInPolyTime.const (encOut := encBool) true)).congr fun e _ _ _ => ?_
  have hlo (k : ℕ) (w : List Bool) :
      ProbOracleComp.lowerWith iE e.replyBound (OracleComp.iterate k vssFeedbackStep w) =
      OracleComp.iterate k (fun u => List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (iE.channel (.inr u), iE.request (.inr u))) w := by
    induction k generalizing w with
    | zero => rw [OracleComp.iterate_zero, OracleComp.iterate_zero, ProbOracleComp.lowerWith_pure]
    | succ k ih =>
      rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind, ih]
      rfl
  simp [vssFeedbackEnv, ProbOracleComp.lowerWith_map, hlo, stepFn, iE]

private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {m : Machine I (execSpec 3 (VSSInput F4) (VSSOutput F4) (List Bool) (List Bool))} {L : ℕ}
    (oracle : iI.Channel × List Bool → StateT Unit PMF (List Bool))
    (hm : ∀ (w : List Bool) (s0 : m.State), ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith iI 0 ((m.handle (.inr w)).run s0)) () = PMF.pure ((w ++ w, s0), ()))
    (k : ℕ) (w : List Bool) (s0 : m.State)
    (hfit : RepliesFitOn m iI (WordInterface.exec partyPF4 bitsPort) 0 L oracle
      (OracleComp.iterate (k + 1) vssFeedbackStep w) s0 ()) :
    w.length * 2 ^ (k + 1) ≤ L := by
  induction k generalizing w s0 with
  | zero =>
    rw [OracleComp.iterate_succ_bind] at hfit
    cases hfit with
    | query fits _ =>
      have hlen := fits ((w ++ w, s0), ()) (by simp [hm])
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort,
        WordPort.ofDecoder, Decoder.bits, encBits_apply, List.length_append] at hlen
      omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind] at hfit
    cases hfit with
    | query _ next =>
      have hsub := ih (w ++ w) s0 (by
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using
          next ((w ++ w, s0), ()) (by simp [hm]))
      rw [List.length_append] at hsub
      calc w.length * 2 ^ (k + 2) = (w.length + w.length) * 2 ^ (k + 1) := by ring
        _ ≤ L := hsub

private theorem repliesFitOn_of_map {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {m : Machine I E} {limit L : ℕ} {State : Type}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)} {α β : Type} (f : α → β)
    {p : ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE limit L oracle (f <$> p) s0 s) :
    RepliesFitOn m iI iE limit L oracle p s0 s := by
  induction p using OracleComp.induction generalizing s0 s with
  | pure _ => exact .pure _ _ _
  | query_bind q _ ih =>
    rcases q with _ | _
    · cases h with
      | coin next => exact .coin fun a => ih a (next a)
    · cases h with
      | query fits next => exact .query fits fun x hx => ih x.1.1 (next x hx)

private theorem not_adversaryCap_vssFeedback {NQ NR : Type}
    {net : WordPort (RoutedNetQ 3 (VSSInput F4) NQ) (RoutedNetR (VSSOutput F4) NR)}
    (A : ExecAdversary 3 (VSSInput F4) (VSSOutput F4) NQ NR (List Bool) (List Bool))
    (C : Finset (Fin 3))
    (hm : ∀ (κ : ℕ) (w : List Bool) (s0 : (liftAdversary (A κ C)).State),
      ProbOracleComp.runWith (fun _ => StateT.lift (PMF.pure []))
        (ProbOracleComp.lowerWith (WordInterface.exec partyPF4 net) 0
          (((liftAdversary (A κ C)).handle (.inr w)).run s0)) () = PMF.pure ((w ++ w, s0), ())) :
    ¬ Computational.AdversaryCap partyPF4 net bitsPort A C vssFeedbackEnv := by
  rintro ⟨cap, hcap, hfit⟩
  obtain ⟨c₀, d₀, hbound⟩ := hcap.polyBounded.exists_le
  have hpow (κ : ℕ) : 2 ^ (κ + 1) ≤ c₀ * (2 * κ + 12) ^ d₀ := by
    let e : EnvParam := ⟨κ, 0, []⟩
    obtain ⟨s0, hs0⟩ := PMF.support_nonempty (liftAdversary (A κ C)).init.eval
    have hf := hfit e Unit (fun _ => StateT.lift (PMF.pure [])) () s0 hs0
    have hmul := two_pow_mul_le_of_repliesFitOn _ (hm κ) κ [true] s0
      (repliesFitOn_of_map (fun _ => true) hf)
    have henc : (encEnvParam e).length + 1 ≤ 2 * κ + 12 := by
      dsimp only [e]
      enc_len [encEnvParam_apply]
    simpa using hmul.trans ((hbound e).trans (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left henc d₀)))
  obtain ⟨k, hk⟩ := (eventually_mul_add_one_pow_lt_pow ((c₀ : ℝ) * 12 ^ d₀) d₀
    (by norm_num : (1 : ℝ) < 2)).exists
  have hleR : (2 : ℝ) ^ (k + 1) ≤ (c₀ : ℝ) * (2 * (k : ℝ) + 12) ^ d₀ := by exact_mod_cast hpow k
  have h2 : (2 * (k : ℝ) + 12) ^ d₀ ≤ (12 : ℝ) ^ d₀ * ((k : ℝ) + 1) ^ d₀ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d₀
  have hpow2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  nlinarith

private example (C : Finset (Fin 3)) :
    (vssExecCutSource 3 0 1 decF4 decF4 bitsPort).Eligible bitsPort vssDoublingAdv ∧
    (Computational.Profile.all idealPF4).Eligible bitsPort
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4) vssDoublingAdv) ∧
    (Computational.Profile.all idealPF4).Tests partyPF4 bitsPort
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4) vssDoublingAdv) C vssFeedbackEnv ∧
    Computational.ProtocolCap partyPF4 protoNetPF4
      (vssProtocol 3 0 F4 F4 paramsF4 1 codecF4) vssDoublingAdv C vssFeedbackEnv ∧
    Computational.ProtocolCap partyPF4 backPF4 (fvssCommitted 3 0 F4 F4 (1 : F4)).toProtocol
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4) vssDoublingAdv) C vssFeedbackEnv :=
  ⟨⟨vssDoublingAdv_isPPT, vssDoublingAdv_steady⟩,
    ⟨vssDoublingAdv_steady.isPPT_compSim
      (vssSim_isPPT 3 0 paramsF4 1 codecF4 decF4 decF4 codecF4_dec_poly hdyadF4), trivial⟩,
    ⟨vssFeedbackEnv_isPPT, trivial⟩,
    protocolCap_vssProtocol_of_dec_bound 3 0 paramsF4 1 codecF4 decF4 decF4 4 codecF4_dec_len _ C _,
    protocolCap_fvss 3 0 (fun s : F4 => s • (1 : F4)) decF4 decF4 _ C _⟩

private example (C : Finset (Fin 3)) :
    ¬ (vssExecCutTarget 3 0 (1 : F4) decF4 decF4 bitsPort).Tests partyPF4 bitsPort
      (compSim (vssSim 3 0 F4 F4 paramsF4 1 codecF4) vssDoublingAdv) C vssFeedbackEnv ∧
    ¬ (vssExecCutSource 3 0 1 decF4 decF4 bitsPort).Tests partyPF4 bitsPort
      vssDoublingAdv C vssFeedbackEnv := by
  let S := vssSim 3 0 F4 F4 paramsF4 1 codecF4
  have hIdeal : ¬ Computational.AdversaryCap partyPF4 idealPF4 bitsPort
      (compSim S vssDoublingAdv) C vssFeedbackEnv :=
    not_adversaryCap_vssFeedback _ C fun κ w ⟨⟨⟩, sS⟩ => by
      have hr : (S κ C).runFrom (pure (w ++ w, ())) sS = pure ((w ++ w, ()), sS) :=
        Machine.runFrom_pure _ _ _
      change ProbOracleComp.runWith _ (ProbOracleComp.lowerWith _ 0
        (Machine.liftRightProgram (partySpec 3 (VSSInput F4) (VSSOutput F4))
          ((Equiv.prodAssoc (List Bool) Unit (S κ C).State) <$>
            (S κ C).runFrom (pure (w ++ w, ())) sS))) () = PMF.pure ((w ++ w, ((), sS)), ())
      rw [hr, map_pure]
      change ProbOracleComp.runWith _
        (ProbOracleComp.lowerWith _ 0 (pure (w ++ w, ((), sS)))) () =
        PMF.pure ((w ++ w, ((), sS)), ())
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  have hReal : ¬ Computational.AdversaryCap partyPF4 realPF4 bitsPort
      vssDoublingAdv C vssFeedbackEnv :=
    not_adversaryCap_vssFeedback _ C fun _ w ⟨⟩ => by
      change ProbOracleComp.runWith _ (ProbOracleComp.lowerWith _ 0 (pure (w ++ w, ()))) () =
        PMF.pure ((w ++ w, ()), ())
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  exact ⟨fun h => hIdeal h.2.1,
    fun h => hReal (execCap_vssProtocol_of_cost 3 0 paramsF4 1 codecF4 decF4 decF4 bitsPort
      vssDoublingAdv_isPPT vssDoublingAdv_steady.requestCostBounded C _ h.2.1).1⟩

/-! ### 6. Odd-prime Schnorr `(23, 11, 2)` (`ZMod 11`): `t = 0`, `t = 1`, and dyadic sharpness -/

private instance : Finite G23 :=
  Nat.finite_of_card_ne_zero (by
    rw [schnorrGroups.card_carrier]
    decide)

private noncomputable def decQ23 : Decoder (encFinite Q23) := Decoder.finite Q23
private noncomputable def decG23 : Decoder (encFinite G23) := Decoder.finite G23

private def lookupUnary23 : ℕ → ℕ → Option Q23
  | 0, _ => none
  | k + 1, m => if m = k then some (k : Q23) else lookupUnary23 k m

private theorem codec23_dec_poly :
    ComputableInPolyTime codec23.dec encBits (encSilentOption (encFinite Q23)) := by
  have hlk : ∀ k, ComputableInPolyTime (lookupUnary23 k) encUnary
      (encSilentOption (encFinite Q23)) := by
    intro k
    induction k with
    | zero => exact .const none
    | succ k ih =>
      have heq : ComputableInPolyTime (fun m : ℕ => decide (m = k)) encUnary encBool := by
        realize_ppt
      exact ComputableInPolyTime.ite_decide heq (.const (some (k : Q23))) ih
  have hall : ComputableInPolyTime (fun w : List Bool => w.all id) encBits encBool :=
    ComputableInPolyTime.bitsAllWithInput .id' (.snd encBits encBool)
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary := by
    realize_ppt
  have hspec : ∀ k m, lookupUnary23 k m = if m < k then some (m : Q23) else none := by
    intro k m
    induction k with
    | zero => simp [lookupUnary23]
    | succ k ih =>
      dsimp only [lookupUnary23]
      by_cases hmk : m = k
      · simp [hmk]
      · simp only [hmk, ↓reduceIte, ih]
        by_cases hlt : m < k <;> simp [hlt, show (m < k + 1) ↔ m < k by omega]
  refine (ComputableInPolyTime.ite_decide (condition := fun w : List Bool => w.all id = true)
    (hall.of_enc_eq fun w => by cases w.all id <;> rfl) ((hlk 11).comp hlen)
    (.const none)).of_enc_eq fun w => congrArg (encSilentOption (encFinite Q23)) ?_
  dsimp only [codec23, Function.comp_apply]
  rw [hspec 11 w.length]
  have hord : (w.length < schnorrGroups.order d23) ↔ w.length < 11 := Iff.rfl
  by_cases ha : w.all id = true <;> by_cases hl : w.length < 11 <;>
    simp only [ha, hl, hord, Bool.false_eq_true, and_self, and_false, false_and, ↓reduceDIte,
      ↓reduceIte]

private noncomputable def params23_t0 : Shamir.Params Q23 (Fin 3) where
  threshold := 0
  threshold_lt_card := by decide
  point := params23.point
  point_injective := params23.point_injective
  point_nonzero := params23.point_nonzero

private example :
    (vssProtocol 3 0 Q23 G23 params23_t0 g23 codec23).IsPPT (vssPartyPort 3 decQ23)
      (vssProtocolNetPort 3 0 decQ23 decG23) ∧
    (vssSim 3 0 Q23 G23 params23_t0 g23 codec23).IsPPT (vssIdealNetPort 3 decQ23 decG23)
      (vssRealNetPort 3 0 decQ23 decG23) ∧
    Computational.EmulatesOn (vssPartyPort 3 decQ23) (vssRealNetPort 3 0 decQ23 decG23)
      (vssExecCutSource 3 0 0 decQ23 decG23 (vssRealNetPort 3 0 decQ23 decG23))
      (vssExecCutTarget 3 0 g23 decQ23 decG23 (vssRealNetPort 3 0 decQ23 decG23))
      (vssProtocol 3 0 Q23 G23 params23_t0 g23 codec23)
      (fvssCommitted 3 0 Q23 G23 g23).toProtocol ∧
    VSSCorruptAdmissible (0 : Fin 3) 0 ∅ ∧
    VSSCorruptAdmissible (0 : Fin 3) 0 {0} ∧
    Computational.ProtocolCap (vssPartyPort 3 decQ23) (vssProtocolNetPort 3 1 decQ23 decG23)
      (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (dummyAdversary 3 _ _) {2}
      (commitLeakEnv 3 0 Q23 G23 1 g23) ∧
    Computational.ExecCap (vssPartyPort 3 decQ23) (vssBackPort 3 decQ23 decG23)
      (vssRealNetPort 3 1 decQ23 decG23) (fvssCommitted 3 0 Q23 G23 g23).toProtocol
      (vssSim 3 0 Q23 G23 params23 g23 codec23) {0} (commitLeakEnv 3 0 Q23 G23 1 g23) ∧
    ¬ Computational.EmulatesOn (vssPartyPort 3 decQ23) (vssRealNetPort 3 1 decQ23 decG23)
      (vssExecCutSource 3 0 1 decQ23 decG23 (vssRealNetPort 3 1 decQ23 decG23))
      (Computational.Profile.execCut (vssPartyPort 3 decQ23) (vssBackPort 3 decQ23 .unit)
        (vssRealNetPort 3 1 decQ23 decG23) (fvssHiding 3 0 Q23).toProtocol)
      (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (fvssHiding 3 0 Q23).toProtocol ∧
    ¬ Computational.Realizes (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (fvssHiding 3 0 Q23)
      (vssPartyPort 3 decQ23) (vssRealNetPort 3 1 decQ23 decG23)
      (vssProtocolNetPort 3 1 decQ23 decG23) (vssBackPort 3 decQ23 .unit) := by
  have hd0 : ∃ k, Fintype.card Q23 ^ params23_t0.threshold = 2 ^ k := ⟨0, by simp [params23_t0]⟩
  have hg := schnorrGroups.generator_ne_zero d23
  have hlen23 (w : List Bool) (hw : (codec23.dec w).isSome = true) : w.length ≤ 10 := by
    dsimp only [codec23] at hw
    split_ifs at hw with h
    · have : w.length < 11 := h.2
      omega
    · simp at hw
  exact ⟨vssProtocol_isPPT 3 0 params23_t0 g23 codec23 decQ23 decG23 codec23_dec_poly hd0,
    vssSim_isPPT 3 0 params23_t0 g23 codec23 decQ23 decG23 codec23_dec_poly hd0,
    vss_execCut_emulatesOn 3 0 params23_t0 hg codec23 decQ23 decG23 codec23_dec_poly hd0 _,
    ⟨fun _ => Nat.zero_le _, fun h => (Finset.notMem_empty _ h).elim⟩,
    ⟨fun h => absurd (by decide) h, fun _ => by decide⟩,
    protocolCap_vssProtocol_of_dec_bound 3 0 params23 g23 codec23 decQ23 decG23 10 hlen23 _ _ _,
    execCap_fvssCommitted_vssSim_of_cost 3 0 params23 g23 codec23 decQ23 decG23 {0} _
      (commitLeakEnv_hasPolyRequestCost 3 0 1 g23 decQ23 decG23),
    not_vssProtocol_emulatesOn_fvssHiding 3 0 params23 hg codec23 decQ23 decG23 _,
    not_vssProtocol_realizes_fvssHiding_comp 3 0 params23 hg codec23 decQ23 decG23⟩

private def coeff1ZeroPred :
    RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold) → Bool
  | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) =>
      decide (C_vec ⟨1, Nat.lt_succ_self 1⟩ = 0)
  | _ => false

private def coeff1ZeroEnv :
    Environment 3 (VSSInput Q23) (VSSOutput Q23)
      (RoutedNetQ 3 (VSSInput Q23) (VSSFullNetQ 3 Q23 G23 params23.threshold))
      (RoutedNetR (VSSOutput Q23) (VSSFullNetR 3 Q23 G23 params23.threshold)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.deal 0)
    let _ ← queryAdv (.inr (.inl .stepDealer))
    let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
    pure (coeff1ZeroPred res)

private theorem coeff1ZeroEnv_isPPT :
    coeff1ZeroEnv.IsPPT (vssPartyPort 3 decQ23)
      (vssRealNetPort 3 params23.threshold decQ23 decG23) := by
  let realP := vssRealNetPort 3 params23.threshold decQ23 decG23
  let iE := WordInterface.exec (vssPartyPort 3 decQ23) realP
  have hfinB : Finite (VSSNetBackR 3 Q23 G23 params23.threshold) := by
    have _ : ∀ M [Finite M], Finite (BroadcastBackR 3 M) := fun M _ =>
      Finite.of_injective (fun r : BroadcastBackR 3 M => match r with
        | .ack => none | .status a b c => some (a, b, c)) fun x y h => by
          cases x <;> cases y <;> simp_all
    have _ : Finite SmtStatus := Finite.of_injective
      (fun s : SmtStatus => (s.submitted, s.live, s.receiverActive))
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simp_all
    exact Finite.of_injective (fun r : VSSNetBackR 3 Q23 G23 params23.threshold => match r with
      | .commitR x => Sum.inl x
      | .shareR x => Sum.inr (Sum.inl x)
      | .complainR x => Sum.inr (Sum.inr (Sum.inl x))
      | .resolveR x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))
      | .openR x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) fun x y h => by
        cases x <;> cases y <;> simp_all
  have hpred : ComputableInPolyTime coeff1ZeroPred realP.reply encBool :=
    (ComputableInPolyTime.sumElim (.const false) (ComputableInPolyTime.sumElim (.const false)
      (ComputableInPolyTime.sumElim (.const false) (ComputableInPolyTime.of_finite fun br =>
        coeff1ZeroPred (.inr (.inr (.inr br))))))).of_enc_eq
      fun r => by rcases r with _ | _ | _ | _ <;> rfl
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hpost := hpred.comp (realP.replyDecoder.computableInPolyTime.comp
    (ComputableInPolyTime.snd encEnvParam encBits))
  refine (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ : EnvParam => .inl (0, .deal 0))
    (.const _) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ : EnvParam => .inr (.inr (.inl .stepDealer)))
      (.const _) (.const _) hlim
      (iE.isOraclePPTOn_lowerWith_queryBind
        (q := fun _ : EnvParam => .inr (.inr (.inr (.inr (.commitB .poll)))))
        (k := fun _ w => pure (coeff1ZeroPred (realP.replyDecoder.decode w)))
        (.const _) (.const _) hlim
        (iE.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
          hpost)))).congr fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  dsimp only [coeff1ZeroEnv, queryParty, queryAdv]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext res
  change pure (coeff1ZeroPred (realP.replyDecoder.decode (realP.reply res))) = _
  rw [realP.replyDecoder.decode_enc]

private theorem coeff1ZeroEnv_cost :
    HasPolyRequestCost (vssPartyPort 3 decQ23)
      (vssRealNetPort 3 params23.threshold decQ23 decG23) coeff1ZeroEnv := by
  let iE := WordInterface.exec (vssPartyPort 3 decQ23)
    (vssRealNetPort 3 params23.threshold decQ23 decG23)
  refine ⟨fun _ => iE.requestCost (.inr (.inl (0, .deal 0))) +
      (iE.requestCost (.inr (.inr (.inr (.inl .stepDealer)))) +
        (iE.requestCost (.inr (.inr (.inr (.inr (.inr (.commitB .poll)))))) + 0)),
    .const _, fun _ _ => ?_⟩
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem eval_coeff1ZeroEnv_true :
    (exec (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (dummyAdversary 3 _ _) ∅
      coeff1ZeroEnv 0 []).eval true = (11 : ENNReal)⁻¹ := by
  let stN₀ := VSSNetState.init 3 0 Q23 G23 params23.threshold 0 ∅
  let P := vssP 0 ∅
  let s₀ : P.State := ({}, stN₀)
  let st₁ : P.State := ({ dealerInput := some 0 }, stN₀)
  let st₂ (r : Shamir.Randomness params23) : P.State :=
    stepDealerWithRand 0 params23 g23 codec23 r 0 { dealerInput := some 0 } stN₀
  have hp1 : Machine.closeEval ((P.handle (.inl (0, .deal 0))).run s₀) = PMF.pure (none, st₁) :=
    (closeEval_real_party 0 params23 g23 codec23 0 ∅ 0 (.deal 0) {} stN₀).trans (by
      simp only [Finset.notMem_empty, ↓reduceIte, decide_true, Option.isNone_none, Bool.not_false,
        Bool.and_self, st₁]
      rfl)
  have hp2 : Machine.closeEval ((P.handle (.inr (.inr (.inl .stepDealer)))).run st₁) =
      PMF.map (fun r => (Sum.inr (Sum.inl VSSHybridNetR.ack), st₂ r))
        (ProbComp.uniform (Shamir.Randomness params23)).eval :=
    (closeEval_real_stepDealer 0 params23 g23 codec23 0 ∅
      ({ dealerInput := some 0 } : VSSHybridState 3 Q23 G23 params23) stN₀).trans (by
      simp only [Finset.notMem_empty, ↓reduceIte, Bool.false_eq_true, st₂]
      rfl)
  have hp3 (r : Shamir.Randomness params23) :
      Machine.closeEval ((P.handle (.inr (.inr (.inr (.inr (.commitB .poll)))))).run (st₂ r)) =
      PMF.pure (.inr (.inr (.inr (.commitR
        (.status (some (Shamir.Feldman.commit params23 g23 r 0)) none ∅)))), st₂ r) :=
    (closeEval_real_subNet 0 params23 g23 codec23 0 ∅ (.inr (.commitB .poll))
      (st₂ r).1 (st₂ r).2).trans (by
      change PMF.pure (Sum.inr (Sum.inr (Sum.inr (VSSNetBackR.commitR
        (.status (st₂ r).2.commitBcast.submitted (st₂ r).2.commitBcast.outcome
          (st₂ r).2.commitBcast.delivered)))), st₂ r) = _
      simp [st₂, stepDealerWithRand, stN₀, VSSNetState.init, VSSNetState.onInput,
        BroadcastState.onInput])
  let i0 : Fin params23.threshold := ⟨0, Nat.zero_lt_one⟩
  have hev : (exec (vssProtocol 3 0 Q23 G23 params23 g23 codec23) (dummyAdversary 3 _ _) ∅
      coeff1ZeroEnv 0 []).eval =
      (PMF.uniformOfFintype (Shamir.Randomness params23)).bind
        (fun r => PMF.pure (decide (r i0 = 0))) := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure P _ (ProbComp.eval_pure s₀)]
    dsimp only [coeff1ZeroEnv]
    uc_norm [hp1, hp2, ProbComp.eval_uniform, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    uc_norm [hp3 r]
    congr 1
    change decide (Shamir.Feldman.commit params23 g23 r 0 i0.succ = 0) = decide (r i0 = 0)
    rw [Shamir.Feldman.commit_succ]
    have hiff : r i0 • g23 = 0 ↔ r i0 = 0 := by
      rw [← zero_smul Q23 g23]
      exact (schnorrGroups.smul_generator_injective d23).eq_iff
    simp [hiff]
  rw [hev, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (fun _ => 0)]
  · simp only [decide_true, PMF.pure_apply, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply]
    have hc : Fintype.card (Shamir.Randomness params23) = 11 :=
      (by simp only [Shamir.Randomness, Fintype.card_fun, Fintype.card_fin, Q23, ZMod.card] :
        Fintype.card (Shamir.Randomness params23) = schnorrGroups.order d23 ^ params23.threshold)
    simp [hc]
  · intro r _ hr
    have h0 : r i0 ≠ 0 := fun h => hr (funext fun i =>
      (show i = i0 from Fin.ext (Nat.lt_one_iff.mp i.isLt)) ▸ h)
    simp [h0]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

private theorem not_isPPT_of_prob_inv_eleven {prog : ℕ → List Bool → ProbComp Bool}
    (hp : IsPPT encBool prog) (h11 : (prog 0 []).eval true = (11 : ENNReal)⁻¹) : False := by
  obtain ⟨_, _, _, machine, _, _, hrun⟩ := hp.on.exists_halting_polyClock
  have heq := congrArg (fun p : PMF (List Bool) => p (encBool true)) (hrun (0, [])).1
  have hmap : ((prog 0 []).eval.map encBool) (encBool true) = (11 : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [h11]
  exact machine.eval_runClosed_apply_ne_inv _ _ (encBool true)
    (by norm_num : Nat.Prime 11) (by decide) (dvd_refl 11) (heq.symm.trans hmap)

private example : ¬ (vssProtocol 3 0 Q23 G23 params23 g23 codec23).IsPPT
    (vssPartyPort 3 decQ23) (vssProtocolNetPort 3 1 decQ23 decG23) := fun hP =>
  not_isPPT_of_prob_inv_eleven (isPPT_exec_of_cost
    (WordPort.computable_partyIndex (vssInputPort decQ23)) hP
    (Adversary.isPPT_dummyAdversary 3 _) (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded
    ∅ coeff1ZeroEnv_isPPT coeff1ZeroEnv_cost) eval_coeff1ZeroEnv_true

private example : ¬ (vssSim 3 0 Q23 G23 params23 g23 codec23).IsPPT
    (vssIdealNetPort 3 decQ23 decG23) (vssRealNetPort 3 1 decQ23 decG23) := by
  intro hS
  have hid := eval_exec_vssProtocol_eq_ideal 0 params23 (schnorrGroups.generator_ne_zero d23)
    codec23 0 ∅ (fun _ => Nat.zero_le _) (fun h => (Finset.notMem_empty _ h).elim)
    (coeff1ZeroEnv 0 [])
  have hd := congrArg ProbComp.eval
    (exec_dummyAdversary (vssProtocol 3 0 Q23 G23 params23 g23 codec23) ∅ coeff1ZeroEnv 0 [])
  exact not_isPPT_of_prob_inv_eleven (isPPT_exec_of_cost
    (WordPort.computable_partyIndex (vssInputPort decQ23))
    (fvss_isPPT 3 0 (fun s : Q23 => s • g23) decQ23 decG23).toProtocol hS
    (adversaryRequestCostBounded_vssSim 3 0 params23 g23 codec23 decQ23 decG23)
    ∅ coeff1ZeroEnv_isPPT coeff1ZeroEnv_cost)
    ((congrArg (fun p : PMF Bool => p true) (hd.trans hid).symm).trans eval_coeff1ZeroEnv_true)

/-! ### 7. `SmtState` codec and infinite-`L`/`G` regressions -/

private example (s : SmtState) (dom : ℕ → List Bool → Bool) (i : Fin 2) (x : SmtInput)
    (b : SmtBackdoor) :
    smtStateDecoder.decode (encSmtState s) = s ∧
    (encSmtState s).length = 2 * s.secParam + 2 * (encSilentOption encBits s.msg).length + 12 ∧
    ((SmtState.input dom i x s).2.secParam = s.secParam) ∧
    ((SmtState.backdoor b s).2.secParam = s.secParam ∧ (SmtState.backdoor b s).2.msg = s.msg) :=
  ⟨smtStateDecoder.decode_enc s, length_encSmtState s,
    (SmtState.input_facts dom i x s).1, SmtState.backdoor_facts b s⟩

private example {S L : Type} [Finite S] (leak : S → L)
    {encS : S ↪ List Bool} {encL : L ↪ List Bool} (decS : Decoder encS) (decL : Decoder encL)
    (A : ExecAdversary 3 (VSSInput S) (VSSOutput S) (VSSBackQ 3 S) (VSSBackR 3 S L)
      (List Bool) (List Bool))
    (hA : A.IsPPT (vssIdealNetPort 3 decS decL) bitsPort)
    (C : Finset (Fin 3)) (Z : Environment 3 (VSSInput S) (VSSOutput S) (List Bool) (List Bool))
    (hZ : HasPolyRequestCost (vssPartyPort 3 decS) bitsPort Z) :
    Machine.IsReplyBounded (fvss 3 0 S L leak).toProtocol WordInterface.empty
      (WordInterface.protocol (vssPartyPort 3 decS) (vssBackPort 3 decS decL)) ∧
    Computational.ProtocolCap (vssPartyPort 3 decS) (vssBackPort 3 decS decL)
      (fvss 3 0 S L leak).toProtocol A C Z ∧
    Computational.ExecCap (vssPartyPort 3 decS) (vssBackPort 3 decS decL) bitsPort
      (fvss 3 0 S L leak).toProtocol A C Z ∧
    Machine.IsReplyBounded (fvss 3 0 F4 (List Bool) encF4).toProtocol WordInterface.empty
      (WordInterface.protocol partyPF4 (vssBackPort 3 decF4 .bits)) ∧
    Computational.ExecCap partyPF4 (vssBackPort 3 decF4 .bits)
      (vssIdealNetPort 3 decF4 .bits) (fvss 3 0 F4 (List Bool) encF4).toProtocol
      (dummyAdversary 3 _ _) ∅ (fun _ _ => pure true) :=
  ⟨fvss_isReplyBounded 3 0 leak decS decL,
    protocolCap_fvss 3 0 leak decS decL A C Z,
    execCap_fvss_of_cost 3 0 leak decS decL bitsPort hA C Z hZ,
    fvss_isReplyBounded 3 0 encF4 decF4 .bits,
    execCap_fvss_of_cost 3 0 encF4 decF4 .bits (vssIdealNetPort 3 decF4 .bits)
      (Adversary.isPPT_dummyAdversary 3 _) ∅ (fun _ _ => pure true)
      ⟨fun _ => 0, .const 0, fun _ _ => .pure true 0⟩⟩

private example {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin 3)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    (commitLeakEnv 3 0 F G 1 g).IsPPT (vssPartyPort 3 decF) (vssRealNetPort 3 1 decF decG) ∧
    (commitLeakEnv 3 0 F4 (List Bool) 1 [true]).IsPPT partyPF4
      (vssRealNetPort 3 1 decF4 .bits) ∧
    (∃ b : ℕ → Computational.RuntimeBudget, Computational.RuntimeBudget.IsPolynomial b ∧
      ∀ (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ), ε κ (b κ) < 1 / 2 →
        ¬ Computational.ConcreteEmulates
          (Computational.ConcreteProfile.ofRuntime (vssPartyPort 3 decF)
            (vssRealNetPort 3 params.threshold decF decG)
            (vssExecCutSource 3 0 params.threshold decF decG
              (vssRealNetPort 3 params.threshold decF decG)) (fun _ => 0))
          (Computational.ConcreteProfile.ofRuntime (vssPartyPort 3 decF)
            (vssRealNetPort 3 params.threshold decF decG)
            (Computational.Profile.execCut (vssPartyPort 3 decF) (vssBackPort 3 decF .unit)
              (vssRealNetPort 3 params.threshold decF decG) (fvssHiding 3 0 F).toProtocol)
            (fun _ => 0))
          (vssProtocol 3 0 F G params g codec) (fvssHiding 3 0 F).toProtocol (fun _ r => r) ε) ∧
    ¬ Computational.EmulatesOn (vssPartyPort 3 decF)
        (vssRealNetPort 3 params.threshold decF decG)
        (vssExecCutSource 3 0 params.threshold decF decG
          (vssRealNetPort 3 params.threshold decF decG))
        (Computational.Profile.all (vssIdealNetPort 3 decF .unit))
        (vssProtocol 3 0 F G params g codec) (fvssHiding 3 0 F).toProtocol ∧
    ¬ Computational.Realizes (vssProtocol 3 0 F G params g codec) (fvssHiding 3 0 F)
        (vssPartyPort 3 decF) (vssRealNetPort 3 params.threshold decF decG)
        (vssProtocolNetPort 3 params.threshold decF decG) (vssBackPort 3 decF .unit) := by
  obtain ⟨b, hb, hnot⟩ := exists_budget_not_vssProtocol_concreteEmulates_fvssHiding 3 0 params
    hg codec decF decG (fun _ => 0) (.const 0)
  exact ⟨commitLeakEnv_isPPT 3 0 1 g decF decG,
    commitLeakEnv_isPPT 3 0 1 [true] decF4 .bits,
    ⟨b, hb, hnot _ _⟩,
    not_vssProtocol_emulatesOn_fvssHiding 3 0 params hg codec decF decG _,
    not_vssProtocol_realizes_fvssHiding_comp 3 0 params hg codec decF decG⟩

private example {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin 3)) (g : G) (codec : ShareCodec F)
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (A : ExecAdversary 3 (VSSInput F) (VSSOutput F)
      (VSSFullNetQ 3 F G params.threshold) (VSSFullNetR 3 F G params.threshold)
      (List Bool) (List Bool))
    (hA : A.IsPPT (vssRealNetPort 3 params.threshold decF decG) bitsPort)
    (hACost : AdversaryRequestCostBounded (vssRealNetPort 3 params.threshold decF decG) bitsPort A)
    (C : Finset (Fin 3)) (Z : Environment 3 (VSSInput F) (VSSOutput F) (List Bool) (List Bool))
    (hZ : HasPolyRequestCost (vssPartyPort 3 decF) bitsPort Z) :
    Computational.ProtocolCap (vssPartyPort 3 decF)
      (vssProtocolNetPort 3 params.threshold decF decG)
      (vssProtocol 3 0 F G params g codec) A C Z ∧
    Computational.ExecCap (vssPartyPort 3 decF)
      (vssProtocolNetPort 3 params.threshold decF decG) bitsPort
      (vssProtocol 3 0 F G params g codec) A C Z :=
  ⟨protocolCap_vssProtocol_of_cost 3 0 params g codec decF decG bitsPort hACost C Z hZ,
    execCap_vssProtocol_of_cost 3 0 params g codec decF decG bitsPort hA hACost C Z hZ⟩

private example :
    letI : Infinite (ℕ →₀ F4) := Infinite.of_injective (fun k => Finsupp.single k (1 : F4))
      (Finsupp.single_left_injective one_ne_zero)
    letI : Encodable (ℕ →₀ F4) := Encodable.ofCountable _
    letI : Denumerable (ℕ →₀ F4) := Denumerable.ofEncodableOfInfinite _
    let decInf := Decoder.unary.mapEquiv (Denumerable.eqv (ℕ →₀ F4))
    let gInf : ℕ →₀ F4 := Finsupp.single 0 1
    ¬ Finite (ℕ →₀ F4) ∧
    Computational.ProtocolCap partyPF4 (vssProtocolNetPort 3 1 decF4 decInf)
      (vssProtocol 3 0 F4 (ℕ →₀ F4) paramsF4 gInf codecF4Unb) (dummyAdversary 3 _ _) {0}
      (commitLeakEnv 3 0 F4 (ℕ →₀ F4) 1 gInf) ∧
    Computational.ExecCap partyPF4 (vssProtocolNetPort 3 1 decF4 decInf)
      (vssRealNetPort 3 1 decF4 decInf)
      (vssProtocol 3 0 F4 (ℕ →₀ F4) paramsF4 gInf codecF4Unb) (dummyAdversary 3 _ _) {0}
      (commitLeakEnv 3 0 F4 (ℕ →₀ F4) 1 gInf) := by
  let _ : Infinite (ℕ →₀ F4) := Infinite.of_injective (fun k => Finsupp.single k (1 : F4))
    (Finsupp.single_left_injective one_ne_zero)
  let _ : Encodable (ℕ →₀ F4) := Encodable.ofCountable _
  let _ : Denumerable (ℕ →₀ F4) := Denumerable.ofEncodableOfInfinite _
  let decInf := Decoder.unary.mapEquiv (Denumerable.eqv (ℕ →₀ F4))
  let gInf : ℕ →₀ F4 := Finsupp.single 0 1
  let realP := vssRealNetPort 3 1 decF4 decInf
  have hZ := commitLeakEnv_hasPolyRequestCost 3 0 1 gInf decF4 decInf
  have hCost := (steadyAdversaryAdmissible_dummy 3 realP).requestCostBounded
  exact ⟨not_finite_iff_infinite.mpr ‹_›,
    protocolCap_vssProtocol_of_cost 3 0 paramsF4 gInf codecF4Unb decF4 decInf realP hCost {0} _ hZ,
    execCap_vssProtocol_of_cost 3 0 paramsF4 gInf codecF4Unb decF4 decInf realP
      (Adversary.isPPT_dummyAdversary 3 realP) hCost {0} _ hZ⟩

end ExecCutTests

end CslibFrontierTests.Crypto.UCVSS
