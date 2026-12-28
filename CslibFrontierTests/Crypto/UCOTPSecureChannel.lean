/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# UC one-time-pad secure channel and certificate tests
-/

/-! ## Tests for the `(fke, fauth)`-hybrid one-time-pad secure channel -/

section

namespace Cslib.Crypto.Protocols.UC.OTPSecureChannelTests

/-! ### The XOR pad -/

/-- Masking is the pointwise exclusive or. -/
example : PadScheme.xor.mask 3 [true, false, true] [true, true, false] = [false, true, true] :=
  rfl

/-- Unmasking under the same key gives the message back. -/
example :
    PadScheme.xor.unmask 3 [true, false, true] [false, true, true] = [true, true, false] :=
  rfl

/-- The ciphertext and the message determine the key. -/
example : PadScheme.xor.unkey 3 [false, true, true] [true, true, false] = [true, false, true] :=
  rfl

/-- The domains are the words of `κ` bits. -/
example : PadScheme.xor.msgDom 3 [true, false, true] = true ∧
    PadScheme.xor.msgDom 3 [true, false] = false :=
  ⟨rfl, rfl⟩

/-! ### Steps of the protocol with the XOR pad

The key is `[true, false]` and the message is `[true, true]`, so the ciphertext is
`[false, true]`. -/

/-- The sender records its message and asks `fke` for the key, which is not out yet. -/
example :
    padRealSender .xor 2 (.send [true, true])
        ({}, { secParam := 2 },
          { secParam := 2, external := false, key := some [true, false] }) =
      (({ pending := some [true, true] } : PadState),
        ({ secParam := 2 } : AuthState),
        ({ secParam := 2, external := false, key := some [true, false],
           req0 := true } : KeState)) :=
  rfl

/-- With its key delivered, the sender submits the masked message to `fauth`. -/
example :
    padRealSender .xor 2 .recv
        ({ pending := some [true, true] }, { secParam := 2 },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true }) =
      (({ pending := some [true, true], sent := true } : PadState),
        ({ secParam := 2, slot := { msg := some [false, true] } } : AuthState),
        ({ secParam := 2, external := false, key := some [true, false], req0 := true,
           out0 := true } : KeState)) :=
  rfl

/-- The adversary sees the ciphertext on `fauth` (session `1`). -/
example :
    (padRealNet .xor ∅ 1 (.inr .leak)
        ({ pending := some [true, true], sent := true },
          { secParam := 2, slot := { msg := some [false, true] } },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true })).1 =
      .inr (some [false, true]) :=
  rfl

/-- Once the ciphertext is released and the receiver's key is delivered, the receiver outputs the
message. -/
example :
    (padRealReceiver .xor 2
        ({ pending := some [true, true], sent := true },
          { secParam := 2, slot := { msg := some [false, true], released := true } },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      some [true, true] :=
  rfl

/-- Before the release the receiver outputs nothing. -/
example :
    (padRealReceiver .xor 2
        ({ pending := some [true, true], sent := true },
          { secParam := 2, slot := { msg := some [false, true] } },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      none :=
  rfl

/-- The word of a corrupted sender reaches `fauth` (session `1`) through the routed port. -/
example :
    padRealNet .xor {0} 1 (.inl (0, .send [true, true]))
        ({}, { secParam := 2 }, { secParam := 2, external := true, key := none }) =
      (.inl none,
        (({} : PadState),
          ({ secParam := 2, slot := { msg := some [true, true] } } : AuthState),
          ({ secParam := 2, external := true, key := none } : KeState))) :=
  rfl

/-- The routed port of an honest sender refuses the word. -/
example :
    padRealNet .xor ∅ 1 (.inl (0, .send [true, true]))
        ({}, { secParam := 2 },
          { secParam := 2, external := false, key := some [true, false] }) =
      (.inl none,
        (({} : PadState),
          ({ secParam := 2 } : AuthState),
          ({ secParam := 2, external := false, key := some [true, false] } : KeState))) :=
  rfl

/-! ### Steps of the simulation with the XOR pad -/

/-- Without corruption the simulator shows the ciphertext it drew, whatever the message: here the
message is `[true, true]` and the draw is `[false, false]`. -/
example :
    (padIdealNet .xor 2 ∅ [false, false] 1 (.inr .leak)
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inr (some [false, false]) :=
  rfl

/-- With a corrupted receiver the simulator reads the message and masks it under the key the
adversary chose. -/
example :
    (padIdealNet .xor 2 {1} [] 1 (.inr .leak)
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := true, key := some [true, false], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inr (some [false, true]) :=
  rfl

/-- When the receiver can read in the simulator's copies, the simulator has the message
delivered, and `fsmt` hands it to the receiver. -/
example :
    (match padIdealNet .xor 2 ∅ [false, false] 1 (.inr .release)
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true, out1 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-- With a corrupted sender, once the receiver's key is out and the ciphertext `[false, true]` is
released, the simulator submits the unmasked message `[true, true]` to `fsmt` and has it delivered
so the honest receiver reads it. -/
example :
    (match padIdealNet .xor 2 {0} [] 1 (.inr .release)
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
           ke := { secParam := 2, external := true, key := some [true, false],
                   out1 := true } },
          { secParam := 2 }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-- When both parties are corrupted, the simulator answers from its copies without writing to or
delivering through `fsmt`. -/
example :
    (match padIdealNet .xor 2 {0, 1} [] 1 (.inr .leak)
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
           ke := { secParam := 2, external := true, key := some [true, false],
                   out1 := true } },
          { secParam := 2 }) with
      | (r, _, f) => (r, f.msg, f.delivered)) =
      (.inr (some [false, true]), none, false) :=
  rfl

/-- End-to-end execution regression through the `(fke, fauth)`-hybrid execution machines and
`eval_exec_pad_eq`: a concrete environment submits `[true, true]` to the honest sender, delivers
both keys on `fke` (session `0`), releases the ciphertext on `fauth` (session `1`), polls the
honest receiver, and observes `some [true, true]` with probability `1`. -/
example :
    (exec (padHybridProtocol .xor) (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← queryParty (0 : Fin 2) (.send [true, true])
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
          let _ ← queryParty (0 : Fin 2) .recv
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
          let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
          let out ← queryParty (1 : Fin 2) .recv
          pure (decide (out = some [true, true])))
        2 []).eval =
      PMF.pure true := by
  rw [eval_exec_pad_eq]
  change Machine.closeEval
      ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).link
        (do
          let _ ← queryParty (0 : Fin 2) (.send [true, true])
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
          let _ ← queryParty (0 : Fin 2) .recv
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
          let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
          let out ← queryParty (1 : Fin 2) .recv
          pure (decide (out = some [true, true])))) =
    PMF.pure true
  have hinit : (padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).init.eval =
      PMF.pure (PadSimState.initial 2 ∅, ({ secParam := 2 } : SmtState)) := by
    change ProbComp.eval
      ((pure ({ secParam := 2 } : SmtState) : ProbComp SmtState) >>= fun sP =>
        (pure (PadSimState.initial 2 ∅) : ProbComp PadSimState) >>= fun sA =>
          pure (sA, sP)) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    hinit]
  erw [PMF.pure_bind]
  have stepIn : ∀ {i : Fin 2} (hi : i ∉ (∅ : Finset (Fin 2))) (x : SmtInput)
      {s : PadSimState} {f : SmtState} {k : Option (List Bool) →
        ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool},
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (queryParty i x >>= k) (s, f)) =
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (k (SmtState.input PadScheme.xor.msgDom i x f).1)
        (s, (SmtState.input PadScheme.xor.msgDom i x f).2)) := by
    intro i hi x s f k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      padIdealMachine_handle_inl_of_notMem .xor PadScheme.xor.ctGen 2 ∅ hi x s f, pure_bind]
  have stepNet : ∀ (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      {s : PadSimState} {f : SmtState}
      {k : PadRealR → ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool},
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (queryAdv (.inr (.sub j a)) >>= k) (s, f)) =
      (if padDraws ∅ (s, f) then PadScheme.xor.ctGen 2 else pure []).eval.bind fun c =>
        Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
          (k (.inr (.inr ⟨j, (padIdealNet .xor 2 ∅ c j a (s, f)).1⟩)))
          (padIdealNet .xor 2 ∅ c j a (s, f)).2) := by
    intro j a s f k
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      padIdealMachine_handle_net .xor PadScheme.xor.ctGen 2 ∅ j a s f, PMF.bind_map]
    rfl
  have hstep1 : (PadSimState.initial 2 ∅,
      (SmtState.input PadScheme.xor.msgDom 0 (.send [true, true]) { secParam := 2 }).2) =
      (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] }) := rfl
  let st2 : PadSimState × SmtState :=
    ({ auth := { secParam := 2 },
       ke := { secParam := 2, external := false, key := some [], req0 := true, out0 := true } },
     { secParam := 2, msg := some [true, true], armed := true })
  have hdraw1 : padDraws ∅ (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] }) =
      false := rfl
  have hstep2 : (padIdealNet .xor 2 ∅ [] 0 (.inr (.deliver 0))
      (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] })).2 = st2 := rfl
  let st3 : PadSimState × SmtState := (st2.1, { st2.2 with live := true })
  have hstep3 : (st2.1, (SmtState.input PadScheme.xor.msgDom 0 .recv st2.2).2) = st3 := rfl
  have hdraw3 : padDraws ∅ st3 = true := rfl
  erw [stepIn (by simp), hstep1, stepNet, hdraw1]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hstep2, stepIn (by simp), hstep3, stepNet, hdraw3]
  simp only [↓reduceIte, PMF.map_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_).trans (PMF.bind_const _ _)
  have hlen : c.length = 2 := by simpa [PadScheme.xor] using PadScheme.xor.ctGen_dom 2 c hc
  let st4 : PadSimState × SmtState :=
    ({ auth := { secParam := 2, slot := { msg := some c, released := false } },
       ke := { secParam := 2, external := false, key := some [],
               req0 := true, out0 := true, out1 := true } },
     { secParam := 2, msg := some [true, true], armed := true, live := true })
  have hstep4 : (padIdealNet .xor 2 ∅ c 0 (.inr (.deliver 1)) st3).2 = st4 := by
    simp [st2, st3, st4, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
      PadSimState.materialise, PadSimState.putCt, PadSimState.stepSubP, PadSimState.flush,
      PadSimState.due, AuthSlot.submit, keRouted, smtRouted, routedPure, KeState.backdoor,
      KeState.setOut, SmtState.backdoor, PadScheme.xor, hlen]
  have hdraw4 : padDraws ∅ st4 = false := rfl
  let st5 : PadSimState × SmtState :=
    ({ auth := { secParam := 2, slot := { msg := some c, released := true } },
       ke := { secParam := 2, external := false, key := some [],
               req0 := true, out0 := true, out1 := true } },
     { secParam := 2, msg := some [true, true], armed := true, live := true, delivered := true })
  have hstep5 : (padIdealNet .xor 2 ∅ [] 1 (.inr .release) st4).2 = st5 := by
    simp [st4, st5, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
      PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush, PadSimState.due,
      AuthSlot.release, authRouted, smtRouted, routedPure, AuthState.backdoor, SmtState.backdoor,
      PadScheme.xor]
  erw [hstep4, stepNet, hdraw4]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hstep5, stepIn (by simp)]
  have hstep6 : (SmtState.input PadScheme.xor.msgDom 1 .recv st5.2).1 = some [true, true] := rfl
  erw [hstep6, Machine.runFrom_pure, Machine.closeEval_pure]
  simp [PMF.pure_map]

end Cslib.Crypto.Protocols.UC.OTPSecureChannelTests

end

/-!
## Tests for `OTPSecureChannel.Ports` and `OTPSecureChannel.Certificates`

Concrete round-trip evaluations for every port equivalence and binary word decoder in
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports`, concrete state
sanitization checks on off-invariant `PadSimState` values, and a running deterministic boundary
test of `padSimClean` at `κ = 1` with party `0` corrupt.
-/

section

namespace CslibFrontierTests.Crypto.UCOTPSecureChannelCertificates

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete word port decoder round-trips and off-image totality -/

example : smtIn.queryDecoder.decode (smtIn.query (.send [true, false, true])) =
    .send [true, false, true] := rfl
example : smtIn.queryDecoder.decode [] = .recv := rfl
example : smtIn.replyDecoder.decode (smtIn.reply [false, true]) = [false, true] := rfl

example : authIn.queryDecoder.decode (authIn.query (.send [false])) = .send [false] := rfl
example : authIn.queryDecoder.decode [] = .recv := rfl

example : authBack.queryDecoder.decode (authBack.query .release) = .release := rfl
example : authBack.queryDecoder.decode [] = .leak := rfl
example : authBack.replyDecoder.decode (authBack.reply (some [true, false])) =
    some [true, false] := rfl
example : authBack.replyDecoder.decode [] = none := rfl

example : smtBack.queryDecoder.decode (smtBack.query .arm) = .arm := rfl
example : smtBack.queryDecoder.decode (smtBack.query .deliver) = .deliver := rfl
example : smtBack.queryDecoder.decode [] = .status := rfl
example : smtBack.replyDecoder.decode (smtBack.reply ⟨true, true, false⟩) =
    ⟨true, true, false⟩ := rfl

example : keIn.queryDecoder.decode (keIn.query ()) = () := rfl
example : keIn.queryDecoder.decode [true, false, true] = () := rfl
example : keIn.replyDecoder.decode (keIn.reply [true]) = [true] := rfl

example : keBack.queryDecoder.decode (keBack.query (.deliver 1)) = .deliver 1 := rfl
example : keBack.queryDecoder.decode (keBack.query (.setKey [false, true])) =
    .setKey [false, true] := rfl
example : keBack.queryDecoder.decode [] = .status := rfl
example : keBack.replyDecoder.decode (keBack.reply (true, false)) = (true, false) := rfl

/-! ### Composite word port round-trips -/

example : smtParty.queryDecoder.decode (smtParty.query (1, .send [true])) =
    (1, .send [true]) := rfl
example : keParty.queryDecoder.decode (keParty.query (0, ())) = (0, ()) := rfl
example : authIdealNetPort.queryDecoder.decode
      (authIdealNetPort.query (.inl (0, .send [false, true]))) =
    .inl (0, .send [false, true]) := rfl
example : authIdealNetPort.queryDecoder.decode (authIdealNetPort.query (.inr .release)) =
    .inr .release := rfl
example : smtNet.queryDecoder.decode (smtNet.query (.inr .deliver)) = .inr .deliver := rfl
example : smtNet.replyDecoder.decode (smtNet.reply (.inr ⟨false, true, true⟩)) =
    .inr ⟨false, true, true⟩ := rfl
example : keNet.queryDecoder.decode (keNet.query (.inr (.setKey [true, false]))) =
    .inr (.setKey [true, false]) := rfl

/-! ### Concrete `PadSimState.clean` evaluation -/

example :
    let bad : PadSimState :=
      { auth := { secParam := 9, slot := { msg := some [true, false, true], released := true } }
        ke := { secParam := 7, external := true, key := some [true] } }
    bad.clean .xor 2 ∅ =
      { auth := { secParam := 2, slot := { msg := none, released := false } }
        ke := { secParam := 2, external := false, key := some [] } } := by
  simp only [PadSimState.clean, PadScheme.xor]; decide

example :
    let good : PadSimState :=
      { auth := { secParam := 9, slot := { msg := some [true, false], released := true } }
        ke := { secParam := 7, external := false, key := some [false, true] } }
    good.clean .xor 2 {0} =
      { auth := { secParam := 2, slot := { msg := some [true, false], released := true } }
        ke := { secParam := 2, external := true, key := some [false, true] } } := by
  simp only [PadSimState.clean, PadScheme.xor]; decide

/-! ### Running deterministic boundary regression test (`κ = 1`, `C = {0}`) -/

example :
    let Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR := fun _ _ => do
      let _ ← queryAdv (.inr (.sub 1 (.inl (0, .send [true, false]))))
      let r0 ← queryAdv (.inr (.sub 1 (.inr .leak)))
      let _ ← queryAdv (.inr (.sub 1 (.inl (0, .send [true]))))
      let r1 ← queryAdv (.inr (.sub 1 (.inr .leak)))
      pure (match r0, r1 with
        | .inr (.inr ⟨1, .inr none⟩), .inr (.inr ⟨1, .inr (some [true])⟩) => true
        | _, _ => false)
    (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) {0} Z 1 []).eval =
      PMF.pure true := by
  intro Z
  have hstep : ∀ (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (x : (execMachine (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) 1 {0}).State),
      Machine.closeEval (((execMachine (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor)
        1 {0}).handle (.inr (.inr (.sub j a)))).run x) =
        PMF.pure ((Sum.inr (Sum.inr ⟨j, (padIdealNet .xor 1 {0} [] j a
            (x.1.clean .xor 1 {0}, x.2)).1⟩) : PadRealR),
          (padIdealNet .xor 1 {0} [] j a (x.1.clean .xor 1 {0}, x.2)).2) := by
    rintro j a ⟨s, f⟩
    change PadSimState at s; change SmtState at f
    have hdraw : padDraws ({0} : Finset (Fin 2)) (s.clean .xor 1 {0}, f) = false := by
      simp only [padDraws, PadSimState.needsCt, Finset.mem_singleton, not_true_eq_false,
        decide_false, Bool.false_and]
    change Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen 1 {0}).handle
      (.inr (.inr (.sub j a)))).run (s.clean .xor 1 {0}, f)) = _
    rw [padIdealMachine_handle_net]
    simp only [hdraw, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]; rfl
  change Machine.closeEval ((execMachine (fsmt PadScheme.xor.msgDom).toProtocol
    (padSimClean .xor) 1 {0}).link (Z 1 [])) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_map, Z, queryAdv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.closeEval_pure, hstep]
  change (ProbComp.eval ((pure ({ secParam := 1 } : SmtState) : ProbComp SmtState) >>=
    fun sP => (pure (PadSimState.initial 1 {0}) : ProbComp PadSimState) >>=
      fun sA => pure (sA, sP))).bind _ = PMF.pure true
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
  refine congrArg PMF.pure ?_
  simp only [padIdealNet, padFetchP, PadSimState.initial, PadSimState.clean, PadSimState.observe,
    PadSimState.needsCt, PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush,
    PadSimState.due, authRouted, smtRouted, routedPure, routeNet, SmtState.backdoor,
    AuthState.input, AuthState.backdoor, AuthSlot.submit, PadScheme.xor]
  decide

end CslibFrontierTests.Crypto.UCOTPSecureChannelCertificates

/-!
## Execution-Capped `ExecCut` and `#10521` Target-Hardening Separation Tests

Exercises `CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/ExecCut.lean`:
1. Positive end-to-end tests across all static corruptions `C ∈ {∅, {0}, {1}, {0, 1}}` for
   all 15 public declarations of `ExecCut.lean`: `padExecCutSource`, `padExecCutTarget`,
   `fsmt_isPPT`, `padScheme_msgDom_length_poly`, `padHybridProtocol_isPPT`,
   `protocolCap_fsmt_of_efficient`, `protocolCap_padHybridProtocol_of_efficient`,
   `execCap_padHybridProtocol_of_cost`, `pad_execCut_dummy_witness` (restricted from the uncapped
   source `padSource` to `padExecCutSource` by `Computational.Witness.mono`),
   `pad_execCut_witness` (with a non-dummy stateful adversary `otpTagAdv`),
   `pad_emulatesOn_execCut`, `padHybridProtocol_boundedEmulation`, `xorPad_boundedEmulation`,
   `isPPT_ideal_exec_pad_execCut`, and `isPPT_real_exec_pad_execCut`, plus a `(κ, z)`-reading
   interactive honest execution (`PMF.pure true` for all `κ, z` at `C = ∅`).
2. Negative `#10521` separation: uncapped `padSource`/`padTarget` accept the strict-PPT
   echo-doubling adversary `otpEchoDoubleAdv` and `(κ + 1)`-round `otpFeedbackEnv` via
   `Computational.Profile.tests_all_iff` (`Close` via `absorbAdversary_otpEchoDouble_otpFeedback`),
   whereas hardened `padExecCutSource` and `padExecCutTarget` reject both `otpEchoDoubleAdv` and
   `compSim (padSimClean .xor) otpEchoDoubleAdv`.
-/

namespace CslibFrontierTests.Crypto.UCOTPSecureChannelExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Positive end-to-end `ExecCut`, `BoundedEmulation`, and `IsPPT` tests -/

private def otpCtrlPort : WordPort Bool Bool := .ofDecoder .bool .bool

private def otpInteractiveEnv : Environment 2 SmtInput (List Bool) PadRealQ PadRealR :=
  fun κ z => do
    let m := List.replicate κ (z.headD false)
    let _ ← queryParty 1 .recv
    let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
    let _ ← queryParty 0 (.send m)
    let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
    let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
    let res ← queryParty 1 .recv
    pure (decide (res = some m))

private theorem otpReplicateBit_isPPT {γ : Type} {enc : γ ↪ List Bool}
    {sec : γ → ℕ} {aux : γ → List Bool}
    (hsec : ComputableInPolyTime sec enc encUnary)
    (haux : ComputableInPolyTime aux enc encBits) :
    ComputableInPolyTime (fun x => List.replicate (sec x) ((aux x).headD false)) enc encBits :=
  (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime (fun x => (aux x).headD false)
      enc encBool) ((ComputableInPolyTime.bitsReplicate true).comp hsec)
    ((ComputableInPolyTime.bitsReplicate false).comp hsec)).of_enc_eq fun x => by
    cases (aux x).headD false <;> rfl

private theorem otpSendMsg_isPPT {γ : Type} {enc : γ ↪ List Bool}
    {sec : γ → ℕ} {aux : γ → List Bool}
    (hsec : ComputableInPolyTime sec enc encUnary)
    (haux : ComputableInPolyTime aux enc encBits) :
    ComputableInPolyTime
      (fun x => smtParty.query (0, .send (List.replicate (sec x) ((aux x).headD false))))
      enc encBits :=
  ((by realize_ppt : ComputableInPolyTime
    (fun m : List Bool => encProd (encFinEnum (Fin 2)) (encSilentOption encBits) (0, some m))
    encBits encBits).comp (otpReplicateBit_isPPT hsec haux)).of_enc_eq fun _ => rfl

private theorem otpInteractiveEnv_isPPT : otpInteractiveEnv.IsPPT smtParty padRealPort := by
  let iE := WordInterface.exec smtParty padRealPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hmsg : ComputableInPolyTime
      (fun e : EnvParam => List.replicate e.secParam (e.aux.headD false))
      encEnvParam encBits :=
    otpReplicateBit_isPPT (by realize_ppt) (by realize_ppt)
  have hsend := otpSendMsg_isPPT
    (by realize_ppt : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary)
    (by realize_ppt : ComputableInPolyTime EnvParam.aux encEnvParam encBits)
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const (smtParty.query (1, .recv)) (encOut := encBits)) hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const (padRealPort.query (.inr (.sub 0 (.inr (.deliver 0)))))
      (encOut := encBits)) hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hsend hlim
  have hq4 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const (padRealPort.query (.inr (.sub 1 (.inr .release))))
      (encOut := encBits)) hlim
  have hq5 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const (padRealPort.query (.inr (.sub 0 (.inr (.deliver 1)))))
      (encOut := encBits)) hlim
  have hq6 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const (smtParty.query (1, .recv)) (encOut := encBits)) hlim
  have hres : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        decide (smtParty.replyDecoder.decode p.2 =
          some (List.replicate p.1.secParam (p.1.aux.headD false))))
      (encProd encEnvParam encBits) encBool := by
    have _ := smtParty.replyDecoder.computableInPolyTime
    have _ := hmsg.comp (ComputableInPolyTime.fst encEnvParam encBits)
    realize_ppt
  refine (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq (hq6.bind_with
    (second := fun e w => pure (decide
      (smtParty.replyDecoder.decode w =
        some (List.replicate e.secParam (e.aux.headD false)))))
    hres.isOraclePPTOn)))))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [otpInteractiveEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
    WordInterface.lowerQuery, bind_map_left, iE, WordInterface.exec,
    WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem otpInteractiveEnv_hasCost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded (WordInterface.exec smtParty padRealPort).requestCost
        (otpInteractiveEnv κ z) (B (κ, z)) := by
  have _ := otpSendMsg_isPPT
    (by realize_ppt : ComputableInPolyTime Prod.fst (encProd encUnary encBits) encUnary)
    (by realize_ppt : ComputableInPolyTime Prod.snd (encProd encUnary encBits) encBits)
  let c1 := (smtParty.query (1, .recv)).length + 1
  let c2 := (padRealPort.query (.inr (.sub 0 (.inr (.deliver 0))))).length + 1
  let c4 := (padRealPort.query (.inr (.sub 1 (.inr .release)))).length + 1
  let c5 := (padRealPort.query (.inr (.sub 0 (.inr (.deliver 1))))).length + 1
  refine ⟨fun p => c1 + (c2 +
      (((smtParty.query (0, .send (List.replicate p.1 (p.2.headD false)))).length + 1) +
        (c4 + (c5 + (c1 + 0))))), by realize_ppt, fun κ z => ?_⟩
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0

private theorem padIdealMachine_closeEval_init_bind {α : Type} {κ : ℕ}
    (f : (padIdealMachine .xor PadScheme.xor.ctGen κ ∅).State → PMF α) :
    ((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).init).eval.bind f =
      f (PadSimState.initial κ ∅, { secParam := κ }) :=
  (congrArg (fun p => p.bind f) padIdealMachine_init).trans (PMF.pure_bind _ f)

private theorem padIdealMachine_handle_inl_bind {κ : ℕ} {i : Fin 2}
    (hi : i ∉ (∅ : Finset (Fin 2))) (q : SmtInput) (x : PadSimState × SmtState)
    (s : PadSimState) (f : SmtState) (hx : x = (s, f))
    (res : Option (List Bool) × SmtState) (hres : SmtState.input PadScheme.xor.msgDom i q f = res)
    {α : Type}
    (k : Option (List Bool) × (padIdealMachine .xor PadScheme.xor.ctGen κ ∅).State → PMF α) :
    (Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).handle
      (.inl (i, q))).run x)).bind k = k (res.1, (s, res.2)) := by
  subst hx
  subst hres
  refine (congrArg (fun p => (Machine.closeEval p).bind k)
    (padIdealMachine_handle_inl_of_notMem .xor PadScheme.xor.ctGen κ ∅ hi q s f)).trans ?_
  exact (congrArg (fun p => p.bind k) (Machine.closeEval_pure _)).trans (PMF.pure_bind _ k)

private theorem padIdealMachine_handle_net_bind_const {κ : ℕ} (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (x : PadSimState × SmtState)
    (s : PadSimState) (f : SmtState) (hx : x = (s, f)) (hd : padDraws ∅ (s, f) = false)
    {α : Type} (k : PadRealR × (padIdealMachine .xor PadScheme.xor.ctGen κ ∅).State → PMF α) :
    (Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).handle
      (.inr (.inr (.sub j a)))).run x)).bind k =
      k (Sum.inr (Sum.inr ⟨j, (padIdealNet .xor κ ∅ [] j a (s, f)).1⟩),
        (padIdealNet .xor κ ∅ [] j a (s, f)).2) := by
  subst hx
  have h1 : Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).handle
      (.inr (.inr (.sub j a)))).run (s, f)) =
      PMF.pure (Sum.inr (Sum.inr ⟨j, (padIdealNet .xor κ ∅ [] j a (s, f)).1⟩),
        (padIdealNet .xor κ ∅ [] j a (s, f)).2) := by
    rw [padIdealMachine_handle_net]
    simp only [hd, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    rfl
  exact (congrArg (fun p => p.bind k) h1).trans (PMF.pure_bind _ k)

private theorem padIdealMachine_handle_net_bind_draw {κ : ℕ} (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (s : PadSimState) (f : SmtState)
    (hd : padDraws ∅ (s, f) = true) {α : Type}
    (k : PadRealR × (padIdealMachine .xor PadScheme.xor.ctGen κ ∅).State → PMF α) :
    (Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).handle
      (.inr (.inr (.sub j a)))).run (s, f))).bind k =
      (PadScheme.xor.ctGen κ).eval.bind fun c =>
        k (Sum.inr (Sum.inr ⟨j, (padIdealNet .xor κ ∅ c j a (s, f)).1⟩),
          (padIdealNet .xor κ ∅ c j a (s, f)).2) := by
  have h1 : Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).handle
      (.inr (.inr (.sub j a)))).run (s, f)) =
      (PadScheme.xor.ctGen κ).eval.map fun c =>
        (Sum.inr (Sum.inr ⟨j, (padIdealNet .xor κ ∅ c j a (s, f)).1⟩),
          (padIdealNet .xor κ ∅ c j a (s, f)).2) := by
    rw [padIdealMachine_handle_net]
    simp only [hd, ↓reduceIte]
    rfl
  exact (congrArg (fun p => p.bind k) h1).trans (PMF.bind_map _ _ k)

private theorem otpInteractiveEnv_ideal_eval (κ : ℕ) (z : List Bool) :
    (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) ∅ otpInteractiveEnv κ z).eval =
      PMF.pure true := by
  rw [eval_exec_padSimCleanWith_eq .xor PadScheme.xor.ctGen ∅ otpInteractiveEnv κ z]
  let m := List.replicate κ (z.headD false)
  let s₀ := PadSimState.initial κ ∅
  let f₀ : SmtState := { secParam := κ }
  let p2 := padIdealNet .xor κ ∅ [] 0 (.inr (.deliver 0)) (s₀, { f₀ with receiverActive := true })
  let f3 : SmtState :=
    { f₀ with msg := some m, armed := true, live := true, receiverActive := true }
  have hm : PadScheme.xor.msgDom κ m = true := by simp [PadScheme.xor, m]
  have hd2 : padDraws ∅ (s₀, { f₀ with receiverActive := true }) = false := by
    simp [padDraws, PadSimState.needsCt, s₀, f₀, PadSimState.initial, SmtState.backdoor]
  have hf3 : p2.2.2 = { f₀ with armed := true, receiverActive := true } := by
    simp [p2, padIdealNet, padFetchP, PadSimState.initial, PadSimState.observe,
      PadSimState.needsCt, PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush,
      PadSimState.due, SmtState.backdoor, keRouted, routedPure, routeNet, KeState.backdoor,
      KeState.setOut, s₀, f₀]
  have hd4 : padDraws ∅ (p2.2.1, f3) = true := by
    simp [padDraws, PadSimState.needsCt, p2, f3, padIdealNet, padFetchP, s₀, f₀,
      PadSimState.initial, PadSimState.observe, PadSimState.materialise, PadSimState.stepSubP,
      PadSimState.flush, PadSimState.due, SmtState.backdoor, keRouted, routedPure, routeNet,
      KeState.backdoor, KeState.setOut]
  change Machine.closeEval
    ((padIdealMachine .xor PadScheme.xor.ctGen κ ∅).link (otpInteractiveEnv κ z)) = PMF.pure true
  simp only [Machine.link, otpInteractiveEnv, queryParty, queryAdv, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
  refine (padIdealMachine_closeEval_init_bind _).trans ?_
  refine (padIdealMachine_handle_inl_bind (by decide) .recv (s₀, f₀) s₀ f₀ rfl
    (none, { f₀ with receiverActive := true }) (by simp [SmtState.input, f₀]) _).trans ?_
  refine (padIdealMachine_handle_net_bind_const 0 (.inr (.deliver 0))
    (s₀, { f₀ with receiverActive := true }) s₀ { f₀ with receiverActive := true } rfl hd2
    _).trans ?_
  refine (padIdealMachine_handle_inl_bind (by decide) (.send m) p2.2 p2.2.1
    { f₀ with armed := true, receiverActive := true } (Prod.ext rfl hf3) (none, f3)
    (by simp [SmtState.input, f₀, f3, hm]) _).trans ?_
  refine (padIdealMachine_handle_net_bind_draw 1 (.inr .release) p2.2.1 f3 hd4 _).trans ?_
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_).trans (PMF.bind_const _ _)
  have hcd : PadScheme.xor.ctDom κ c = true := PadScheme.xor.ctGen_dom κ c hc
  let p4 := padIdealNet .xor κ ∅ c 1 (.inr .release) (p2.2.1, f3)
  have hd5 : padDraws ∅ (p4.2.1, p4.2.2) = false := by
    simp [p4, padDraws, PadSimState.needsCt, p2, f3, padIdealNet, padFetchP, s₀, f₀,
      PadSimState.initial, PadSimState.observe, PadSimState.materialise, PadSimState.stepSubP,
      PadSimState.flush, PadSimState.due, PadSimState.putCt, SmtState.backdoor, keRouted,
      authRouted, routedPure, routeNet, KeState.backdoor, KeState.setOut, AuthState.backdoor,
      AuthSlot.submit, AuthSlot.release, hcd]
  refine (padIdealMachine_handle_net_bind_const 0 (.inr (.deliver 1)) p4.2 p4.2.1 p4.2.2 rfl
    hd5 _).trans ?_
  let p5 := padIdealNet .xor κ ∅ [] 0 (.inr (.deliver 1)) (p4.2.1, p4.2.2)
  refine (padIdealMachine_handle_inl_bind (by decide) .recv p5.2 p5.2.1 p5.2.2 rfl
    (SmtState.input PadScheme.xor.msgDom 1 .recv p5.2.2) rfl _).trans ?_
  have hfin : (SmtState.input PadScheme.xor.msgDom 1 .recv p5.2.2).1 = some m := by
    simp [p5, p4, p2, f3, padIdealNet, padFetchP, s₀, f₀, PadSimState.initial,
      PadSimState.observe, PadSimState.needsCt, PadSimState.materialise, PadSimState.stepSubP,
      PadSimState.flush, PadSimState.due, PadSimState.putCt, SmtState.input, SmtState.backdoor,
      smtRouted, keRouted, authRouted, routedPure, routeNet, KeState.backdoor, KeState.setOut,
      AuthState.backdoor, AuthSlot.submit, AuthSlot.release, hcd]
  rw [hfin, decide_eq_true rfl]

private theorem otpInteractiveEnv_real_eval (κ : ℕ) (z : List Bool) :
    (exec (padHybridProtocol .xor) (dummyAdversary 2 PadRealQ PadRealR) ∅
      otpInteractiveEnv κ z).eval = PMF.pure true :=
  (eval_exec_pad_eq .xor ∅ otpInteractiveEnv κ z).trans
    ((eval_exec_padSimCleanWith_eq .xor PadScheme.xor.ctGen ∅ otpInteractiveEnv κ z).symm.trans
      (otpInteractiveEnv_ideal_eval κ z))

private def otpTagAdv :
    ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Bool Bool :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | false, s => pure (s, s)
        | true, _ => do
          let _ ← ProbOracleComp.query (spec := netSpec PadRealQ PadRealR) (.inr (.outer ()))
          pure (true, true) }

private theorem otpTagAdv_isPPT : otpTagAdv.IsPPT padRealPort otpCtrlPort := by
  let iI := WordInterface.net padRealPort
  let iE := WordInterface.net otpCtrlPort
  have hinrF : IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => pure (otpCtrlPort.reply (Decoder.bool.decode x.2.2),
        encBool (Decoder.bool.decode x.2.2))) := by
    unfold encHandlerCall otpCtrlPort
    exact (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        ((WordPort.ofDecoder Decoder.bool Decoder.bool).reply (Decoder.bool.decode x.2.2),
          encBool (Decoder.bool.decode x.2.2)))
      (encProd (encPPTParam 2) (encProd (encProd (encFinite iE.Channel) encBits) encBits))
      (encProd encBits encBits)).isOraclePPTOn
  have hinrT : IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : iI.Channel × List Bool => List Bool)
          ((), padRealPort.query (.inr (.outer ()))) >>= fun _ =>
        pure (otpCtrlPort.reply true, encBool true)) := by
    have hq := IsOraclePPTOn.query_take (Operation := iI.Channel) ()
      (ComputableInPolyTime.const (padRealPort.query (.inr (.outer ()))) (encOut := encBits))
      (by
        unfold encHandlerCall
        realize_ppt : ComputableInPolyTime
          (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => x.1.replyBound)
          (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) encUnary)
    refine hq.bind_with (second := fun _ _ => pure (otpCtrlPort.reply true, encBool true))
      (ComputableInPolyTime.const (otpCtrlPort.reply true, encBool true)).isOraclePPTOn
  have hcond : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        decide (otpCtrlPort.queryDecoder.decode x.2.1.2 = false))
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) encBool := by
    unfold encHandlerCall otpCtrlPort
    realize_ppt
  have hstep : IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x =>
        wordHandle otpTagAdv iI iE (fun _ _ => WordCodec.ofDecoder .bool) x.1 x.2.1 x.2.2) := by
    refine ((IsOraclePPTOn.ite hcond hinrF hinrT).congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_)
    rcases x with ⟨p, ⟨⟨⟩, req⟩, st⟩
    dsimp only [wordHandle, otpTagAdv, WordInterface.net, StateT.run, netSpec, iE, iI]
    cases otpCtrlPort.queryDecoder.decode req <;> simp [ProbOracleComp.lowerWith] <;> rfl
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder .bool
    init := (ComputableInPolyTime.const (encBool false)).isPPTOn
    handle := hstep
    normalize := (Decoder.bool.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)).of_enc_eq fun _ => rfl
    growth := fun _ _ => 1
    growth_poly := PolyBounded.const 1
    preserve := fun _ _ s _ hx => by
      obtain ⟨⟨_, y2⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      dsimp only [WordInterface.net, WordInterface.reply, otpCtrlPort, WordCodec.ofDecoder,
        Decoder.bool, WordPort.ofDecoder]
      exact Nat.le_succ 1 }⟩

private def otpTagEnv : Environment 2 SmtInput (List Bool) Bool Bool := fun κ z => do
  let _ ← queryAdv true
  let _ ← queryParty 0 (.send (List.replicate κ (z.headD false)))
  queryAdv false

private theorem otpTagEnv_isPPT : otpTagEnv.IsPPT smtParty otpCtrlPort := by
  let iE := WordInterface.exec smtParty otpCtrlPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hsend := otpSendMsg_isPPT
    (by realize_ppt : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary)
    (by realize_ppt : ComputableInPolyTime EnvParam.aux encEnvParam encBits)
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const (otpCtrlPort.query true) (encOut := encBits)) hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hsend hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const (otpCtrlPort.query false) (encOut := encBits)) hlim
  have hres : ComputableInPolyTime
      (fun p : EnvParam × List Bool => otpCtrlPort.replyDecoder.decode p.2)
      (encProd encEnvParam encBits) encBool := by
    have _ := otpCtrlPort.replyDecoder.computableInPolyTime
    realize_ppt
  refine (hq1.seq (hq2.seq (hq3.bind_with
    (second := fun _ w => pure (otpCtrlPort.replyDecoder.decode w))
    hres.isOraclePPTOn))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [otpTagEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rfl

private theorem otpTagEnv_hasCost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec smtParty otpCtrlPort).requestCost (otpTagEnv κ z) (B (κ, z)) := by
  have _ := otpSendMsg_isPPT
    (by realize_ppt : ComputableInPolyTime Prod.fst (encProd encUnary encBits) encUnary)
    (by realize_ppt : ComputableInPolyTime Prod.snd (encProd encUnary encBits) encBits)
  let c1 := (otpCtrlPort.query true).length + 1
  let c3 := (otpCtrlPort.query false).length + 1
  refine ⟨fun p => c1 +
      (((smtParty.query (0, .send (List.replicate p.1 (p.2.headD false)))).length + 1) +
        (c3 + 0)), by realize_ppt, fun κ z => ?_⟩
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

-- Positive end-to-end tests across all static corruptions `C ∈ {∅, {0}, {1}, {0, 1}}`:
-- exercises all 15 public declarations of `ExecCut.lean`.
example (C : Finset (Fin 2)) (draw : Computational.Sampler)
    (hdraw : IsPPTOn encUnary encBits draw) :
    let D := dummyAdversary 2 PadRealQ PadRealR
    let S := compSim (padSimClean .xor) otpTagAdv
    (padExecCutSource .xor padRealPort).Tests smtParty padRealPort D C otpInteractiveEnv ∧
    (padExecCutTarget .xor padRealPort).Tests smtParty padRealPort (padSimClean .xor) C
      otpInteractiveEnv ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (padHybridProtocol .xor) D C otpInteractiveEnv) draw κ)
      (Computational.sampled
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) C otpInteractiveEnv)
        draw κ)) ∧
    IsPPT encBool (fun κ z =>
      exec (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) C otpInteractiveEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (padHybridProtocol .xor) D C otpInteractiveEnv κ z) ∧
    (∀ κ z,
      (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) ∅
        otpInteractiveEnv κ z).eval = PMF.pure true ∧
      (exec (padHybridProtocol .xor) D ∅ otpInteractiveEnv κ z).eval = PMF.pure true) ∧
    (∃ S', Computational.Witness smtParty otpCtrlPort
      (padExecCutSource .xor otpCtrlPort) (padExecCutTarget .xor otpCtrlPort)
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol otpTagAdv S' ∧
      ∀ C' Z', (padExecCutSource .xor otpCtrlPort).Tests smtParty otpCtrlPort otpTagAdv C' Z' →
        IsPPT encBool (fun κ z => exec (fsmt PadScheme.xor.msgDom).toProtocol S' C' Z' κ z)) ∧
    (padExecCutTarget .xor otpCtrlPort).Tests smtParty otpCtrlPort S C otpTagEnv ∧
    IsPPT encBool (fun κ z =>
      exec (fsmt PadScheme.xor.msgDom).toProtocol S C otpTagEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (padHybridProtocol .xor) otpTagAdv C otpTagEnv κ z) ∧
    Computational.EmulatesOn smtParty otpCtrlPort
      (padExecCutSource .xor otpCtrlPort) (padExecCutTarget .xor otpCtrlPort)
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol ∧
    Computational.BoundedEmulation smtParty otpCtrlPort padHetNetPort smtBack
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol ∧
    (∃ B : ℕ → ℕ, ComputableInPolyTime B encUnary encUnary ∧
      ∀ κ m, PadScheme.xor.msgDom κ m = true → m.length ≤ B κ) ∧
    (fsmt PadScheme.xor.msgDom).IsPPT smtParty smtBack ∧
    (padHybridProtocol .xor).IsPPT smtParty padHetNetPort ∧
    Computational.ProtocolCap smtParty smtBack (fsmt PadScheme.xor.msgDom).toProtocol S C
      otpTagEnv ∧
    Computational.ProtocolCap smtParty padHetNetPort (padHybridProtocol .xor) otpTagAdv C
      otpTagEnv ∧
    Computational.ExecCap smtParty padHetNetPort otpCtrlPort (padHybridProtocol .xor)
      otpTagAdv C otpTagEnv := by
  intro D S
  have hD_elig : (padExecCutSource .xor padRealPort).Eligible padRealPort D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, trivial⟩
  have hD_test :
      (padExecCutSource .xor padRealPort).Tests smtParty padRealPort D C otpInteractiveEnv :=
    ⟨otpInteractiveEnv_isPPT,
      execCap_padHybridProtocol_of_cost .xor xorPad_efficient hD_elig.1 C otpInteractiveEnv
        otpInteractiveEnv_hasCost⟩
  have htag_elig : (padExecCutSource .xor otpCtrlPort).Eligible otpCtrlPort otpTagAdv :=
    ⟨otpTagAdv_isPPT, trivial⟩
  have htag_test :
      (padExecCutSource .xor otpCtrlPort).Tests smtParty otpCtrlPort otpTagAdv C otpTagEnv :=
    ⟨otpTagEnv_isPPT,
      execCap_padHybridProtocol_of_cost .xor xorPad_efficient htag_elig.1 C otpTagEnv
        otpTagEnv_hasCost⟩
  have hwD : Computational.Witness smtParty padRealPort
      (padExecCutSource .xor padRealPort) (padExecCutTarget .xor padRealPort)
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol D (padSimClean .xor) :=
    (pad_execCut_dummy_witness .xor xorPad_efficient).mono id (fun _ _ ht => ⟨ht.1, trivial⟩)
      fun _ _ _ ht => ht
  have hwT := pad_execCut_witness .xor xorPad_efficient otpCtrlPort htag_elig
  have hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => PadScheme.xor.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool := by realize_ppt [PadScheme.xor]
  refine ⟨hD_test, hwD.carry C otpInteractiveEnv hD_test,
    hwD.close C otpInteractiveEnv hD_test draw hdraw,
    hwD.isPPT_ideal_exec rfl (fun ht => ht.2) (WordPort.computable_partyIndex smtIn)
      (fsmt_isPPT hmsg).toProtocol hD_test,
    isPPT_real_exec_pad_execCut .xor xorPad_efficient hmsg padRealPort hD_elig C hD_test,
    fun κ z => ⟨otpInteractiveEnv_ideal_eval κ z, otpInteractiveEnv_real_eval κ z⟩,
    ((xorPad_boundedEmulation otpCtrlPort).exists_efficient_exec otpTagAdv htag_elig.1).imp
      fun S' hS' => ⟨hS'.1, fun C' Z' h => (hS'.2 C' Z' h).2⟩,
    hwT.carry C otpTagEnv htag_test,
    isPPT_ideal_exec_pad_execCut .xor xorPad_efficient hmsg otpCtrlPort htag_elig C htag_test,
    isPPT_real_exec_pad_execCut .xor xorPad_efficient hmsg otpCtrlPort htag_elig C htag_test,
    pad_emulatesOn_execCut .xor xorPad_efficient otpCtrlPort,
    padHybridProtocol_boundedEmulation .xor xorPad_efficient hmsg isPPTOn_sampleList otpCtrlPort,
    padScheme_msgDom_length_poly xorPad_efficient,
    fsmt_isPPT hmsg,
    padHybridProtocol_isPPT .xor xorPad_efficient hmsg isPPTOn_sampleList,
    protocolCap_fsmt_of_efficient .xor xorPad_efficient S C otpTagEnv,
    protocolCap_padHybridProtocol_of_efficient .xor xorPad_efficient otpTagAdv C otpTagEnv,
    htag_test.2⟩

/-! ### 2. Negative `#10521` separation: echo-doubling adversary vs `Profile.execCut` -/

private def otpBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def otpEchoDoubleAdv :
    ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w s := pure (w ++ w, s) }

private theorem otpEchoDoubleAdv_eligible :
    (padExecCutSource .xor otpBitsPort).Eligible otpBitsPort otpEchoDoubleAdv := by
  let iE := WordInterface.net otpBitsPort
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => x.2.1.2)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) encBits := by
    unfold encHandlerCall
    fun_prop
  have hstep : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        (otpBitsPort.reply (x.2.1.2 ++ x.2.1.2), ([] : List Bool)))
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) :=
    (hreq.bitsAppend hreq).prod (ComputableInPolyTime.const ([] : List Bool))
  refine ⟨⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (hstep.isOraclePPTOn).congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        rcases x with ⟨_, ⟨⟨⟩, _⟩, _⟩
        rfl)
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩, trivial⟩

private def otpFeedbackEnv :
    Environment 2 SmtInput (List Bool) (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => queryAdv (n := 2) (In := SmtInput) (Out := List Bool) (AdvR := List Bool) w) [true]
  pure true

private theorem otpFeedbackEnv_isPPT : otpFeedbackEnv.IsPPT smtParty otpBitsPort := by
  let iE := WordInterface.exec smtParty otpBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [otpFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem otpFeedbackEnv_polyBounded : otpFeedbackEnv.PolyBounded (Polynomial.X + 1) := by
  intro κ _
  have hiter : ∀ k w, OracleComp.IsQueryBounded
      (OracleComp.iterate k (fun u =>
        queryAdv (n := 2) (In := SmtInput) (Out := List Bool) (AdvR := List Bool) u) w) k := by
    intro k
    induction k with
    | zero =>
      intro w
      rw [OracleComp.iterate_zero]
      exact OracleComp.IsCostBounded.pure _ 0
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ_bind]
      have hq : OracleComp.IsQueryBounded
          (queryAdv (n := 2) (In := SmtInput) (Out := List Bool) (AdvR := List Bool) w) 1 :=
        OracleComp.IsCostBounded.query _
      exact (hq.bind fun u => ih u).mono (by omega)
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact ((hiter (κ + 1) [true]).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem repliesFitOn_query_bind_pure {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {M : Machine I E} {b L : ℕ} {q : ιE} {r : E q}
    {s s' : M.State} {cont : E q → ProbOracleComp E Bool}
    (hstep : (M.handle q).run s = pure (r, s'))
    (hfit : RepliesFitOn M iI iE b L (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (ProbOracleComp.query q >>= cont) s PUnit.unit) :
    (iE.reply q r).length ≤ L ∧
      RepliesFitOn M iI iE b L (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (cont r) s' PUnit.unit := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at hfit
  cases hfit with
  | pure _ _ _ | coin _ => cases hp
  | query fits next =>
    cases hp
    have hmem : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
        (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) PUnit.unit).support := by
      rw [hstep]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact ⟨fits _ hmem, next _ hmem⟩

private theorem not_adversaryCap_otpFeedbackEnv {NQ NR : Type}
    {net : WordPort (RoutedNetQ 2 SmtInput NQ) (RoutedNetR (List Bool) NR)}
    {S : ExecAdversary 2 SmtInput (List Bool) NQ NR (List Bool) (List Bool)}
    (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap smtParty net otpBitsPort S C otpFeedbackEnv := by
  have hpow : ∀ (κ L k : ℕ), 0 < k → ∀ w s,
      RepliesFitOn (liftAdversary (S κ C)) (WordInterface.exec smtParty net)
        (WordInterface.exec smtParty otpBitsPort) 0 L
        (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (OracleComp.iterate k (fun u =>
          queryAdv (n := 2) (In := SmtInput) (Out := List Bool) (AdvR := List Bool) u) w >>=
            fun _ => pure true) s PUnit.unit →
      2 ^ k * w.length ≤ L := by
    intro κ L k
    induction k with
    | zero =>
      intro hk
      omega
    | succ k ih =>
      intro _ w s hfit
      rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
      obtain ⟨s', hs'⟩ := hS κ w s
      have hlift : ((liftAdversary (S κ C)).handle (.inr w)).run s = pure (w ++ w, s') := by
        simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
        rw [hs', Machine.liftRightProgram_pure]
      obtain ⟨hlen, hnext⟩ := repliesFitOn_query_bind_pure hlift hfit
      change (w ++ w).length ≤ L at hlen
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' hnext
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := hpow κ (cap ⟨κ, 0, []⟩) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private theorem absorbAdversary_otpEchoDouble_otpFeedback
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    absorbAdversary C otpEchoDoubleAdv otpFeedbackEnv κ z = pure true := by
  let L := liftAdversary (n := 2) (In := SmtInput) (Out := List Bool) (otpEchoDoubleAdv κ C)
  have hiter : ∀ k w (s : L.State), L.runFrom
      (OracleComp.iterate k (fun u =>
        queryAdv (n := 2) (In := SmtInput) (Out := List Bool) (AdvR := List Bool) u) w >>=
          fun _ => pure true) s = pure (true, s) := by
    intro k
    induction k with
    | zero =>
      intro w s
      rw [OracleComp.iterate_zero, pure_bind, Machine.runFrom_pure]
    | succ k ih =>
      intro w s
      rw [OracleComp.iterate_succ_bind, bind_assoc, Machine.runFrom_bind, Machine.runFrom_query]
      have hstep : (L.handle (.inr w)).run s = pure (w ++ w, s) := rfl
      rw [hstep, pure_bind]
      exact ih (w ++ w) s
  change (ProbOracleComp.sample (pure PUnit.unit) >>= fun s =>
    Prod.fst <$> L.runFrom (otpFeedbackEnv κ z) s) = pure true
  rw [ProbOracleComp.sample_pure, pure_bind, otpFeedbackEnv]
  exact (congrArg (Prod.fst <$> ·) (hiter (κ + 1) [true] PUnit.unit)).trans (map_pure _ _)

-- `#10521` negative separation across all static corruption sets `C`: uncapped `padSource` and
-- `padTarget` accept `otpEchoDoubleAdv`, `compSim (padSimClean .xor) otpEchoDoubleAdv`, and
-- `otpFeedbackEnv`, whereas `padExecCutSource` and `padExecCutTarget` reject both.
example (C : Finset (Fin 2)) :
    let S := compSim (padSimClean .xor) otpEchoDoubleAdv
    let pairSrc : Computational.Profile 2 SmtInput (List Bool) PadHetNetQ PadHetNetR
        (List Bool) (List Bool) :=
      { network := padRealPort
        adversary := fun A => AdversaryRequestCostBounded padRealPort otpBitsPort A
        tester := fun _ _ Z => Z = otpFeedbackEnv }
    pairSrc.Eligible otpBitsPort otpEchoDoubleAdv ∧
    (padExecCutSource .xor otpBitsPort).Eligible otpBitsPort otpEchoDoubleAdv ∧
    (padSource (List Bool) (List Bool)).Eligible otpBitsPort otpEchoDoubleAdv ∧
    otpFeedbackEnv.IsPPT smtParty otpBitsPort ∧
    otpFeedbackEnv.PolyBounded (Polynomial.X + 1) ∧
    (padSource (List Bool) (List Bool)).Tests smtParty otpBitsPort otpEchoDoubleAdv C
      otpFeedbackEnv ∧
    (padTarget (List Bool) (List Bool)).Tests smtParty otpBitsPort S C otpFeedbackEnv ∧
    ¬ Computational.AdversaryCap smtParty padRealPort otpBitsPort otpEchoDoubleAdv C
      otpFeedbackEnv ∧
    ¬ Computational.AdversaryCap smtParty (WordPort.sum smtParty smtBack) otpBitsPort S C
      otpFeedbackEnv ∧
    ¬ (padExecCutSource .xor otpBitsPort).Tests smtParty otpBitsPort otpEchoDoubleAdv C
      otpFeedbackEnv ∧
    ¬ (padExecCutTarget .xor otpBitsPort).Tests smtParty otpBitsPort S C otpFeedbackEnv ∧
    Nonempty (Computational.Witness smtParty otpBitsPort pairSrc
      (padTarget (List Bool) (List Bool)) (padHybridProtocol .xor)
      (fsmt PadScheme.xor.msgDom).toProtocol otpEchoDoubleAdv S) ∧
    ¬ Nonempty (Computational.Witness smtParty otpBitsPort pairSrc
      (padExecCutTarget .xor otpBitsPort) (padHybridProtocol .xor)
      (fsmt PadScheme.xor.msgDom).toProtocol otpEchoDoubleAdv S) := by
  intro S pairSrc
  have hA := otpEchoDoubleAdv_eligible
  have hPairElig : pairSrc.Eligible otpBitsPort otpEchoDoubleAdv :=
    ⟨hA.1, ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩⟩
  have hw := pad_execCut_witness .xor xorPad_efficient otpBitsPort hA
  have hncA :
      ¬ Computational.AdversaryCap smtParty padRealPort otpBitsPort otpEchoDoubleAdv C
        otpFeedbackEnv :=
    not_adversaryCap_otpFeedbackEnv C fun _ _ _ => ⟨PUnit.unit, rfl⟩
  have hncS :
      ¬ Computational.AdversaryCap smtParty (WordPort.sum smtParty smtBack) otpBitsPort S C
        otpFeedbackEnv :=
    not_adversaryCap_otpFeedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, otpEchoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hrejS : ¬ (padExecCutTarget .xor otpBitsPort).Tests smtParty otpBitsPort S C
      otpFeedbackEnv := fun h =>
    hncS ((Computational.Profile.tests_execCut_iff smtParty smtBack otpBitsPort
      (fsmt PadScheme.xor.msgDom).toProtocol S C otpFeedbackEnv).mp h).2.1
  have hclose : ∀ C',
      Computational.Close (exec (padHybridProtocol .xor) otpEchoDoubleAdv C' otpFeedbackEnv)
        (exec (fsmt PadScheme.xor.msgDom).toProtocol S C' otpFeedbackEnv) := fun C' =>
    Computational.Close.of_eval_eq fun κ z => by
      rw [exec_eq_exec_dummy, exec_compSim]
      dsimp only [exec]
      rw [absorbAdversary_otpEchoDouble_otpFeedback]
      simp only [Machine.run, Machine.link, Machine.runFrom_pure, map_pure,
        Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  refine ⟨hPairElig, hA, ⟨hA.1, trivial⟩, otpFeedbackEnv_isPPT, otpFeedbackEnv_polyBounded,
    (Computational.Profile.tests_all_iff _ _ _ _ _ _).mpr otpFeedbackEnv_isPPT,
    (Computational.Profile.tests_all_iff _ _ _ _ _ _).mpr otpFeedbackEnv_isPPT,
    hncA, hncS,
    fun h => hrejS (hw.carry C otpFeedbackEnv h), hrejS,
    ⟨⟨⟨hw.eligible.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
      fun C' _ hZ => hZ.2 ▸ hclose C'⟩⟩,
    fun ⟨w⟩ => hrejS (w.carry C otpFeedbackEnv ⟨otpFeedbackEnv_isPPT, rfl⟩)⟩

end CslibFrontierTests.Crypto.UCOTPSecureChannelExecCut

end
