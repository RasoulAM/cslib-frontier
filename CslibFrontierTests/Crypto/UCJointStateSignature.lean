/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.ExecCut
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# UC joint-state signature and PPT tests
-/

/-! ## Tests for the joint-state signature construction -/

section

namespace Cslib.Crypto.Protocols.UC.JointStateSignatureTests

/-! ### Tags -/

/-- A tag is the session index in unary, the separator `false`, and the message. -/
example : tagSession (1 : Fin 3) [true] = [true, false, true] := rfl

/-- A tag is read back. -/
example : untagSession (m := 3) [true, false, true] = some (1, [true]) := rfl

/-- A word that names a session beyond the number of sessions is not a tagged message. -/
example : untagSession (m := 2) [true, true, false, true] = none := rfl

/-- A word without the separator is not a tagged message. -/
example : untagSession (m := 2) [true] = none := rfl

/-- A message is tagged differently in different sessions. -/
example (msg : List Bool) : tagSession (0 : Fin 2) msg ≠ tagSession (1 : Fin 2) msg :=
  fun h => absurd (tagSession_injective h).1 (by decide)

/-! ### The shared key reaches every session

The adversary schedules the signer's key requests with `JucNetQ.key` and registers the key
`[true]` with the shared functionality. -/

/-- The signer of the first session that asks for a key obtains the key that the adversary
registers with the shared functionality. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩
              (({} : JucState 2), { signerCorrupt := false })).2).2).2).2).1 =
      some (.key [true]) :=
  rfl

/-- A later session obtains the same key from the shared functionality, with no new key
generation: here the shared key `[true]` is registered already. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 1)))
        (jucRealParty ∅ 0 ⟨1, .keyGen⟩
          (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).2).1 =
      some (.key [true]) :=
  rfl

/-- Until the adversary schedules the request, the session has no key. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealParty ∅ 0 ⟨1, .keyGen⟩
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).1 = none :=
  rfl

/-- On the same scheduling query, the simulator delivers the key of its shared copy to the copy
of the session. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inl (.key 1)))
        (({ signerCorrupt := false, vk := some [true] } : SigState),
          (jucMultiInput 0 ⟨1, .keyGen⟩
            ({ secParam := 0, corrupted := ∅, sessions := fun _ => none } :
              MultiSessionState 2 (Fin 2) SigState)).2) with
      | (_, _, t) => (jucMultiInput 0 ⟨1, .pollKey⟩ t).1) =
      some (.key [true]) :=
  rfl

/-! ### A signature of one session does not verify in another

The shared functionality has the key `[true]` and has delivered the signature `[false]` on the
message `[true, true]` of session `0`, that is, on `tagSession 0 [true, true]`. The verifier of a
session asks for the verification of that signature on that message, the adversary schedules the
request and proposes a verdict to the shared functionality, and the verifier polls. -/

/-- In session `0` the signature is accepted, even if the adversary proposes to reject it. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- In session `1` the same signature on the same message is rejected, even if the adversary
proposes to accept it: the signer is honest and has signed nothing in session `1`. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified false) :=
  rfl

/-- With a corrupted signer nothing is promised: the adversary's proposal decides in session
`1`. -/
example :
    (jucRealParty (m := 2) {0} 1 ⟨1, .pollVerify⟩
      (jucRealNet {0} (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet {0} (.inr (.inl (.submit 1 1)))
          (jucRealParty {0} 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := true, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- The multi-session functionality with the simulator rejects in session `1` as well: the
simulator passes the verdict of its shared copy on, and the copy of session `1`, in which nothing
was signed, rejects by its own rule. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 1)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨1, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨1, .pollVerify⟩ t).1) =
      some (.verified false) :=
  rfl

/-- The multi-session functionality with the simulator accepts in session `0`, even if the
adversary proposes to reject. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 0)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨0, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨0, .pollVerify⟩ t).1) =
      some (.verified true) :=
  rfl

/-! ### What the simulator forwards -/

/-- The simulator passes the verdict of its shared copy on to the copy of the session named by
the tag. Here the request is for session `1` and the adversary proposes to accept; the shared
copy rejects, because the honest signer signed the message in session `0` only. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          signedPairs := [([false], tagSession (0 : Fin 2) [true, true])],
          pendingVerify := some ([true], tagSession (1 : Fin 2) [true, true], [false]) }
        (.inr (.deliverVerify true)) =
      some ⟨1, .deliverVerify false⟩ :=
  rfl

/-- A signature that the shared copy accepts for an honest signer goes to the copy of the
session named by the tag of the signed message. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      some ⟨1, .deliverSign [false]⟩ :=
  rfl

/-- A signature that the shared copy refuses, because it rejected the same triple before, is not
forwarded. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]),
          verifyTable := [(false, [true], tagSession (1 : Fin 2) [true, true], [false])] }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-- For a corrupted signer the simulator forwards no signature: the adversary acts for the signer
in every session itself. -/
example :
    jucForward (m := 2) {0}
        { signerCorrupt := true, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-! ### Honest and corrupted signer on the routed port of the shared functionality -/

/-- A corrupted signer reaches the shared functionality directly and can ask for a signature on
any word, tagged or not. -/
example :
    (match jucRealNet (m := 2) {0} (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := true, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      some [true] :=
  rfl

/-- The direct input of an honest signer is refused. -/
example :
    (match jucRealNet (m := 2) ∅ (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      none :=
  rfl

/-! ### End-to-end execution of `jucSigProtocol` and `jucSigSim`

From the initial state with two sessions and no corrupted parties, the environment drives key
generation for session `0`, signs `[true, true]` in session `0`, and verifies the resulting
signature in session `0` (adversary proposes `false`, accepted by completeness) and in session `1`
(adversary proposes `true`, rejected by cross-session isolation). Both the real execution of
`jucSigProtocol 2` with the dummy adversary and the ideal execution of
`(fsig.multiSession (Fin 2)).toProtocol` with `jucSigSim 2` evaluate to `PMF.pure true`. -/

/-- The environment driving the end-to-end keyGen, sign, and cross-session verify scenario. -/
def endToEndEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun _ _ => do
    let _ ← queryParty 0 ⟨0, .keyGen⟩
    let _ ← queryAdv (.inr (.inl (.key 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverKeyGen [true]))))
    let _ ← queryAdv (.inr (.inl (.key 0)))
    let k0 ← queryParty 0 ⟨0, .pollKey⟩
    let _ ← queryParty 0 ⟨0, .sign [true, true]⟩
    let _ ← queryAdv (.inr (.inl (.submit 0 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverSign [false]))))
    let s0 ← queryParty 0 ⟨0, .pollSign⟩
    let _ ← queryParty 1 ⟨0, .verify [true] [true, true] [false]⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 0)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify false))))
    let v0 ← queryParty 1 ⟨0, .pollVerify⟩
    let _ ← queryParty 1 ⟨1, .verify [true] [true, true] [false]⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 1)))
    let _ ← queryAdv (.inr (.inr (.inr (.deliverVerify true))))
    let v1 ← queryParty 1 ⟨1, .pollVerify⟩
    return decide (k0 = some (.key [true]) ∧ s0 = some (.signature [false]) ∧
      v0 = some (.verified true) ∧ v1 = some (.verified false))

private theorem jucSide_eq {a b : JucSide 2} (hs : ∀ j, a.slots j = b.slots j)
    (ha : a.active = b.active) : a = b := by
  cases a; cases b; congr 1; funext j; exact hs j

private theorem jucState_eq {a b : JucState 2}
    (hs : ∀ i j, (a.side i).slots j = (b.side i).slots j)
    (ha : ∀ i, (a.side i).active = (b.side i).active)
    (hk : ∀ j, a.keys j = b.keys j) : a = b := by
  cases a; cases b; congr 1
  · funext i; exact jucSide_eq (hs i) (ha i)
  · funext j; exact hk j

/-- Running `exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []` from the initial
state outputs `PMF.pure true`. -/
private theorem endToEnd_real_eval :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  have stepIn : ∀ (i : Fin 2) (req : SubSessionInput (Fin 2) SigInput)
      {st : JucState 2 × SigState}
      {k : Option SigOutput →
        ProbOracleComp
          (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
          Bool},
      (jucRealMachine 2 0 ∅).runFrom (queryParty i req >>= k) st =
        (jucRealMachine 2 0 ∅).runFrom
          (k (jucRealParty ∅ i req st).1) (jucRealParty ∅ i req st).2 := by
    intro i req ⟨s, e⟩ k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      jucRealMachine_handle_inl_of_notMem 2 0 ∅ (Finset.notMem_empty i) req s e, pure_bind]
  have stepNet : ∀ (q : JucRoutedQ 2) {st : JucState 2 × SigState}
      {k : JucRoutedR →
        ProbOracleComp
          (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
          Bool},
      (jucRealMachine 2 0 ∅).runFrom (queryAdv q >>= k) st =
        (jucRealMachine 2 0 ∅).runFrom
          (k (jucRealNet ∅ q st).1) (jucRealNet ∅ q st).2 := by
    intro q ⟨s, e⟩ k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      jucRealMachine_handle_net 2 0 ∅ q s e, pure_bind]
  let st0 : JucState 2 × SigState := ({}, { signerCorrupt := false })
  let st1 : JucState 2 × SigState :=
    ({ side := fun _ => {}, keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true] })
  let st2 : JucState 2 × SigState :=
    ({ side := fun i => if i = 0 then
          { slots := fun j => if j = 0 then { sigOut := some [false] } else {} }
        else {}
       keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true],
        sigOut := some [false],
        signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })
  let st3 : JucState 2 × SigState :=
    ({ side := fun i => if i = 0 then
          { slots := fun j => if j = 0 then { sigOut := some [false] } else {} }
        else
          { slots := fun j => if j = 0 then { verifyOut := some true } else {} }
       keys := fun j => if j = 0 then some [true] else none },
      { signerCorrupt := false, vk := some [true],
        sigOut := some [false],
        verifyOut := some true,
        signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })
  have hk0 : (jucRealParty ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩ st0).2).2).2).2).1 = some (.key [true]) := rfl
  have hst1 : (jucRealParty ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩ st0).2).2).2).2).2 = st1 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hs0 : (jucRealParty ∅ 0 ⟨0, .pollSign⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign [false]))))
        (jucRealNet ∅ (.inr (.inl (.submit 0 0)))
          (jucRealParty ∅ 0 ⟨0, .sign [true, true]⟩ st1).2).2).2).1 =
      some (.signature [false]) := rfl
  have hst2 : (jucRealParty ∅ 0 ⟨0, .pollSign⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverSign [false]))))
        (jucRealNet ∅ (.inr (.inl (.submit 0 0)))
          (jucRealParty ∅ 0 ⟨0, .sign [true, true]⟩ st1).2).2).2).2 = st2 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hv0 : (jucRealParty ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩ st2).2).2).2).1 =
      some (.verified true) := rfl
  have hst3 : (jucRealParty ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩ st2).2).2).2).2 = st3 :=
    Prod.ext (jucState_eq (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun j => by fin_cases j <;> rfl)) rfl
  have hv1 : (jucRealParty ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩ st3).2).2).2).1 =
      some (.verified false) := rfl
  have hlink : ∀ (p : ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
      Bool),
      (jucRealMachine 2 0 ∅).link p = Prod.fst <$> (jucRealMachine 2 0 ∅).runFrom p st0 :=
    fun _ => rfl
  have hval : Prod.fst <$> (jucRealMachine 2 0 ∅).runFrom (endToEndEnv 0 []) st0 = pure true := by
    dsimp only [endToEndEnv]
    erw [stepIn, stepNet, stepNet, stepNet, stepIn, hk0, hst1,
         stepIn, stepNet, stepNet, stepIn, hs0, hst2,
         stepIn, stepNet, stepNet, stepIn, hv0, hst3,
         stepIn, stepNet, stepNet, stepIn, hv1,
         Machine.runFrom_pure]
    rfl
  have hrun : (jucRealMachine 2 0 ∅).run (endToEndEnv 0 []) = pure true :=
    congrArg Machine.closeProgram ((hlink (endToEndEnv 0 [])).trans hval)
  rw [hrun]
  exact ProbComp.eval_pure true

/-- End-to-end real execution on `endToEndEnv` evaluates to `PMF.pure true`. -/
example :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ endToEndEnv 0 []).eval = PMF.pure true :=
  endToEnd_real_eval

/-- By `eval_exec_jucSig_eq`, the ideal execution of `(fsig.multiSession (Fin 2)).toProtocol` with
`jucSigSim 2` on `endToEndEnv` evaluates to `PMF.pure true` as well. -/
example :
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ endToEndEnv 0 []).eval =
      PMF.pure true :=
  (eval_exec_jucSig_eq 2 ∅ endToEndEnv 0 []).symm.trans endToEnd_real_eval

end Cslib.Crypto.Protocols.UC.JointStateSignatureTests

end

/-! ## Tests for the strict polynomial-time side of joint-state signatures

The words of the ports of `JointStateSignature/Ports.lean` at two sessions; the conditions of the
class `jucSigSource` for an adversary that is not the dummy adversary; and a strict
polynomial-time environment that runs the joint-state signature protocol in both sessions. The
output law of that environment is computed in both executions, and the three statements of
`JointStateSignature/Realize.lean` are applied to it.
-/

section

namespace Cslib.Crypto.Protocols.UC.JointStateSignaturePPTTests

open Turing.MultiTapeTM Cslib.Probability

/-- The word port with the single query `()` and the single reply `()`, both the empty word. -/
private def unitPort : WordPort Unit Unit where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encUnit
  replyDecoder := Decoder.unit

/-! ### Words of the ports at two sessions -/

/-- An input to a session carries the framed unary index of the session in front of the input. -/
example : (jucIOPort 2).query ⟨0, .keyGen⟩ = [false, false] ∧
    (jucIOPort 2).query ⟨1, .pollKey⟩ = [true, true, false, true, false] := ⟨rfl, rfl⟩

/-- A party input carries the index of the party and then the index of the session. -/
example : (jucPartyPort 2).query (1, ⟨0, .sign [true]⟩) =
    [true, true, false, false, true, true, false, true] := rfl

/-- Scheduling queries: `key j` has the tag `false` and `submit i j` the tag `true`; the reply is
the empty word. -/
example : (jucTickPort 2).query (.key 1) = [false, true, true, false] ∧
    (jucTickPort 2).query (.submit 1 0) = [true, true, true, false, false] ∧
    (jucTickPort 2).reply () = [] := ⟨rfl, rfl, rfl⟩

/-- A backdoor query carries the index of the copy that it addresses. -/
example : (jucBackPort 2).query ⟨1, .pollKeyGen⟩ = [true, true, false, false] ∧
    (jucBackPort 2).query ⟨0, .deliverSign [true]⟩ = [false, true, true, true, false, true] :=
  ⟨rfl, rfl⟩

/-- Behind routing: a scheduling query of the protocol, and a backdoor query to a copy. -/
example : (jucRealNetPort 2).query (.inr (.inl (.key 1))) =
      [true, false, false, true, true, false] ∧
    (jucIdealNetPort 2).query (.inr ⟨1, .pollKeyGen⟩) = [true, true, true, false, false] :=
  ⟨rfl, rfl⟩

/-- Replies: the answer to a scheduling query, and an absent output of a corrupted party. -/
example : (jucRealNetPort 2).reply (.inr (.inl ())) = [true, false] ∧
    (jucIdealNetPort 2).reply (.inl none) = [false] := ⟨rfl, rfl⟩

/-- Words are read back: the index of the party, the index of the session and the payload. -/
example : (jucPartyPort 2).queryDecoder.decode
      [true, true, false, false, true, true, false, true] = (1, ⟨0, .sign [true]⟩) ∧
    (jucTickPort 2).queryDecoder.decode [true, true, true, false, false] = .submit 1 0 ∧
    (jucBackPort 2).queryDecoder.decode [true, true, false, false] = ⟨1, .pollKeyGen⟩ ∧
    (jucRealNetPort 2).replyDecoder.decode [true, false] = .inr (.inl ()) := ⟨rfl, rfl, rfl, rfl⟩

/-- Decoders are total. The empty word decodes to the first query of each port, and a session
index that is out of range is reduced: the unary index `3` names the session `1`. -/
example : (jucTickPort 2).queryDecoder.decode [] = .key 0 ∧
    (jucBackPort 2).queryDecoder.decode [] = ⟨0, .pollKeyGen⟩ ∧
    (jucRealNetPort 2).queryDecoder.decode [] = .inl (0, ⟨0, .keyGen⟩) ∧
    (jucIdealNetPort 2).queryDecoder.decode [] = .inl (0, ⟨0, .keyGen⟩) ∧
    (jucTickPort 2).queryDecoder.decode
      [false, true, true, true, true, true, true, false] = .key 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reply words with missing or trailing bits. -/
example : (jucRealNetPort 2).replyDecoder.decode [] = .inl none ∧
    (jucIdealNetPort 2).replyDecoder.decode [true, true, true, true] = .inr .ack := ⟨rfl, rfl⟩

/-- The `enc_structure` simulator state codec keeps the framed slots-and-ledger tuple layout on
every state. -/
example (s : SigState) :
    jucSigSimCodec.enc s =
      encProd
        (encProd encBool (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
          (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
            (encSilentOption encBool)))))
        (encProd encBool (encProd (encSilentOption encBits)
          (encProd (encList (encProd encBits encBits))
            (encList (encProd encBool (encProd encBits (encProd encBits encBits)))))))
        ((s.keyGenPending, s.pendingSign, s.sigOut, s.pendingVerify, s.verifyOut),
          (s.signerCorrupt, s.vk, s.signedPairs, s.verifyTable)) :=
  jucSigSimCodec_enc s

/-! ### An adversary that is not the dummy adversary -/

/-- A concrete adversary other than the dummy adversary meets both conditions of the class
`jucSigSource`, with no assumption. Its control port carries no information (`unitPort`). On
every request it sends the scheduling query `key 0` to the network of the protocol, discards the
reply and answers `()`; it keeps no state.

Strict polynomial time is shown by a certificate built here: the state word is empty, an
activation is one lowered call, and the growth bound is `0`, which does not depend on the reply
bound. The request that the adversary sends has four bits, so the cost of an activation is `5`.
The composed simulator is then strict polynomial time (`isPPT_compSim_jucSigSim`) and simulates
the adversary on every strict polynomial-time environment (`jucSig_admissible_witness`). -/
example
    (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit)
    (hA : A = fun _ _ =>
      { State := PUnit
        init := pure PUnit.unit
        handle := fun _ => StateT.lift do
          let _ ← ProbOracleComp.query (Sum.inr (Sum.inl (JucNetQ.key 0)))
          pure () }) :
    (jucSigSource 2 unitPort).Eligible unitPort A ∧
      (jucSigTarget 2 Unit Unit).Eligible unitPort (compSim (jucSigSim 2) A) ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit),
        Z.IsPPT (jucPartyPort 2) unitPort →
          Computational.Close (exec (jucSigProtocol 2) A C Z)
            (exec (fsig.multiSession (Fin 2)).toProtocol (compSim (jucSigSim 2) A) C Z) := by
  have hadm : JucSigAdversaryAdmissible 2 unitPort A := by
    subst hA
    refine ⟨⟨{ codec := fun _ _ => punitWordCodec
               init := ?_
               handle := ?_
               normalize := ComputableInPolyTime.const
                 (encIn := encProd (encPPTParam 2) encBits) (encOut := encBits) []
               growth := fun _ _ => 0
               growth_poly := PolyBounded.const 0
               preserve := ?_ }, fun _ _ _ => le_rfl⟩, 5, 0, fun κ C q s => ?_⟩
    · change IsPPTOn (encPPTParam 2) encBits (fun _ => pure [])
      exact (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    · have hcall : IsOraclePPTOn (Operation := Unit)
          (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits
          (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
            (WordInterface.net (jucRealNetPort 2)).reply (Sum.inr (Sum.inl (JucNetQ.key 0))) <$>
              ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort 2)) x.1.replyBound
                (ProbOracleComp.query (Sum.inr (Sum.inl (JucNetQ.key 0))))) := by
        refine (WordInterface.net (jucRealNetPort 2)).isOraclePPTOn_lowerWith_query
          (query := fun _ : PPTParam 2 × (Unit × List Bool) × List Bool =>
            Sum.inr (Sum.inl (JucNetQ.key 0)))
          (limit := fun x => x.1.replyBound) (.const _) (.const _) ?_
        unfold encHandlerCall
        fun_prop
      have hpair := hcall.map (ComputableInPolyTime.const (encIn := encBits)
        (encOut := encProd encBits encBits) (([], []) : List Bool × List Bool))
      refine hpair.congr fun x State oracle s => ?_
      simp only [wordHandle, punitWordCodec, StateT.run, StateT.lift, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply]
      rfl
    · intro p request s result hresult
      dsimp only [wordHandle] at hresult
      rw [OracleComp.mem_supportWith_map_iff] at hresult
      rcases hresult with ⟨x, _, rfl⟩
      exact Nat.le_refl 0
    · refine OracleComp.IsCostBounded.mono
        (OracleComp.IsCostBounded.bind
          (OracleComp.IsCostBounded.bind
            (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.key 0)))))
            fun _ => OracleComp.IsCostBounded.pure () 0)
          fun a => OracleComp.IsCostBounded.pure (a, s) 0) ?_
      rw [Nat.pow_zero]
      decide
  have helig : (jucSigSource 2 unitPort).Eligible unitPort A := by
    obtain ⟨a, -⟩ := hadm.steady
    exact ⟨⟨a⟩, hadm⟩
  exact ⟨helig, ⟨isPPT_compSim_jucSigSim 2 hadm, trivial⟩,
    fun C Z hZ => (jucSig_admissible_witness 2 unitPort A helig).close C Z ⟨hZ, trivial⟩⟩

/-! ### A run of the protocol in two sessions -/

/-- An environment that runs the protocol in both sessions, with both parties honest. It gives
the verifier `1` a verification request in the session `0` and one in the session `1`, both for
the same key, message and signature. It has the verifier pass the request of the session `0` on
to the shared copy of `fsig` (`submit 1 0`) and answers it on the backdoor of that copy with the
verdict `false`; then it does the same for the session `1` (`submit 1 1`) with the verdict
`true`. Finally it polls the verifier in both sessions, and it outputs `true` exactly when the
session `0` reports the verdict `false` and the session `1` the verdict `true`.

The shared copy answers one verification request at a time, so the second request is passed on
only after the first verdict was delivered. No key is registered, so the shared copy takes the
proposed verdict unless it recorded one for the same request. The two requests reach it with the
tags of their sessions and are therefore different requests: the verdict `false` recorded for the
session `0` does not decide the request of the session `1`. -/
def twoSessionEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (1, ⟨0, SigInput.verify [] [true] []⟩))
    let _ ← ProbOracleComp.query (Sum.inl (1, ⟨1, SigInput.verify [] [true] []⟩))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 0))))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify false)))))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 1))))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))))
    let r₀ : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, ⟨0, SigInput.pollVerify⟩))
    let r₁ : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, ⟨1, SigInput.pollVerify⟩))
    return decide ((r₀, r₁) =
      (some (SigOutput.verified false), some (SigOutput.verified true)))

/-- One call of a program to a machine whose activation returns `res`: the run continues with the
reply and from the state of `res`. -/
private theorem fst_runFrom_query {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}
    (M : Machine I E) (q : ιE) (next : E q → ProbOracleComp E α) (x : M.State)
    {res : E q × M.State} (h : (M.handle q).run x = pure res) :
    Prod.fst <$> M.runFrom (ProbOracleComp.query q >>= next) x =
      Prod.fst <$> M.runFrom (next res.1) res.2 :=
  congrArg (Prod.fst <$> ·) ((Machine.runFrom_bind M _ next x).trans
    ((congrArg (· >>= fun y => M.runFrom (next y.1) y.2)
      ((Machine.runFrom_query M q x).trans h)).trans (pure_bind _ _)))

/-- A program that returns a value runs to that value. -/
private theorem fst_runFrom_pure {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}
    (M : Machine I E) (x : M.State) {a b : α} (h : a = b) :
    Prod.fst <$> M.runFrom (pure a) x = pure b := by
  subst h
  simp only [Machine.runFrom_pure, map_pure]

/-- An input to an honest party, as a step of the run of the protocol machine with no corrupted
party: the reply and the next state are those of `jucRealParty`. -/
private theorem fst_runFrom_party {α : Type} (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput (Fin 2) SigInput)
    (next : Option SigOutput → ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR) α)
    (x : JucState 2 × SigState) :
    Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom
        (ProbOracleComp.query (Sum.inl (i, req)) >>= next) x =
      Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (next (jucRealParty ∅ i req x).1)
        (jucRealParty ∅ i req x).2 := by
  obtain ⟨s, e⟩ := x
  exact fst_runFrom_query (jucRealMachine 2 κ ∅) (Sum.inl (i, req)) next (s, e)
    (jucRealMachine_handle_inl_of_notMem 2 κ ∅ (Finset.notMem_empty i) req s e)

/-- A network query, as a step of the run of the protocol machine with no corrupted party: the
reply and the next state are those of `jucRealNet`. -/
private theorem fst_runFrom_net {α : Type} (κ : ℕ) (q : JucRoutedQ 2)
    (next : JucRoutedR → ProbOracleComp
      (protocolSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR) α)
    (x : JucState 2 × SigState) :
    Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (ProbOracleComp.query (Sum.inr q) >>= next) x =
      Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (next (jucRealNet ∅ q x).1)
        (jucRealNet ∅ q x).2 := by
  obtain ⟨s, e⟩ := x
  exact fst_runFrom_query (jucRealMachine 2 κ ∅) (Sum.inr q) next (s, e)
    (jucRealMachine_handle_net 2 κ ∅ q s e)

/-- The output law of an execution of the protocol with the dummy adversary and no corrupted
party, from the result of the run of the environment against the protocol machine, started in
the initial states of the protocol and of the shared copy of `fsig`. -/
private theorem eval_exec_of_runFrom
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR)
    (κ : ℕ) (z : List Bool) {b : Bool}
    (h : Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (Z κ z)
      (({} : JucState 2),
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) } : SigState)) =
      pure b) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ Z κ z).eval = PMF.pure b := by
  have hlink : (jucRealMachine 2 κ ∅).link (Z κ z) = pure b := h
  rw [exec_dummyAdversary]
  change (Machine.closeProgram ((jucRealMachine 2 κ ∅).link (Z κ z))).eval = _
  rw [hlink, Machine.closeProgram_pure, ProbComp.eval_pure]

/-- **The output of the run is `true` in both executions**, at every security parameter and on
every input: in the execution of `jucSigProtocol 2` with the dummy adversary, and in the
execution of the multi-session functionality with the simulator `jucSigSim 2`.

The first law is computed. The execution with the dummy adversary is the run of the environment
against the protocol machine (`exec_dummyAdversary`), each of the eight calls is one activation
(`jucRealMachine_handle_inl_of_notMem`, `jucRealMachine_handle_net`), and the output after the
last call is a closed Boolean term, which reduces to `true`. The second law follows from the
equality of the two executions (`eval_exec_jucSig_eq`). -/
example (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv κ z).eval = PMF.pure true ∧
      (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ twoSessionEnv κ z).eval =
        PMF.pure true := by
  have hrun : Prod.fst <$> (jucRealMachine 2 κ ∅).runFrom (twoSessionEnv κ z)
      (({} : JucState 2),
        ({ signerCorrupt := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) } : SigState)) =
      pure true := by
    unfold twoSessionEnv
    refine (fst_runFrom_party κ 1 ⟨0, SigInput.verify [] [true] []⟩ _ _).trans ?_
    refine (fst_runFrom_party κ 1 ⟨1, SigInput.verify [] [true] []⟩ _ _).trans ?_
    refine (fst_runFrom_net κ (Sum.inr (Sum.inl (JucNetQ.submit 1 0))) _ _).trans ?_
    refine (fst_runFrom_net κ
      (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify false)))) _ _).trans ?_
    refine (fst_runFrom_net κ (Sum.inr (Sum.inl (JucNetQ.submit 1 1))) _ _).trans ?_
    refine (fst_runFrom_net κ
      (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))) _ _).trans ?_
    refine (fst_runFrom_party κ 1 ⟨0, SigInput.pollVerify⟩ _ _).trans ?_
    refine (fst_runFrom_party κ 1 ⟨1, SigInput.pollVerify⟩ _ _).trans ?_
    exact fst_runFrom_pure _ _ rfl
  have hreal := eval_exec_of_runFrom twoSessionEnv κ z hrun
  exact ⟨hreal, (eval_exec_jucSig_eq 2 ∅ twoSessionEnv κ z).symm.trans hreal⟩

/-- The environment `twoSessionEnv` is an accepted test of the class `jucSigSource` against the
dummy adversary, and the three statements hold on it.

The environment is strict polynomial time: it makes eight calls, reads each reply up to the reply
bound, and compares the last two. The dummy adversary meets both conditions of the class. This is
all that an accepted test asks. The execution of the protocol is therefore close to the execution
of the multi-session functionality with `jucSigSim 2` (`jucSig_dummy_witness`), with that
simulator composed with the dummy adversary (`jucSig_admissible_witness`), and with the simulator
that `jucSig_emulatesOn_admissible` gives for the dummy adversary, which is in the class
`jucSigTarget`. -/
example :
    (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
        (dummyAdversary 2 _ _) ∅ twoSessionEnv ∧
      Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅ twoSessionEnv) ∧
      Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol
          (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) ∅ twoSessionEnv) ∧
      ∃ Sim, (jucSigTarget 2 _ _).Eligible (jucRealNetPort 2) Sim ∧
        Computational.Close (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) ∅ twoSessionEnv)
          (exec (fsig.multiSession (Fin 2)).toProtocol Sim ∅ twoSessionEnv) := by
  have htest : (jucSigSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (dummyAdversary 2 _ _) ∅ twoSessionEnv := by
    refine ⟨?_, trivial⟩
    let get (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2) (e : EnvParam) :=
      ProbOracleComp.lowerWith (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2))
        e.replyBound (ProbOracleComp.query q)
    have hget (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2) :
        IsOraclePPTOn
          (Operation := (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).Channel)
          encEnvParam ((WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).reply q)
          (get q) :=
      IsOraclePPTOn.iff_encoded.mpr <|
        (WordInterface.exec (jucPartyPort 2)
          (jucRealNetPort 2)).isOraclePPTOn_lowerWith_query
          (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
          (by fun_prop)
    have hthen (q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ JucRoutedQ 2)
        {rest : EnvParam → FunctionOracleComp
          (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).Channel Bool}
        (hrest : IsOraclePPTOn encEnvParam encBool rest) :
        IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
      (hget q).bind_with (second := fun e _ => rest e)
        (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
    have hpair : ComputableInPolyTime
        (fun a : (EnvParam × Option SigOutput) × Option SigOutput =>
          decide ((a.1.2, a.2) =
            (some (SigOutput.verified false), some (SigOutput.verified true))))
        (encProd (encProd encEnvParam (jucPartyPort 2).reply) (jucPartyPort 2).reply) encBool :=
      (((ComputableInPolyTime.snd encEnvParam (jucPartyPort 2).reply).comp
        (ComputableInPolyTime.fst (encProd encEnvParam (jucPartyPort 2).reply)
          (jucPartyPort 2).reply)).prod
        (ComputableInPolyTime.snd (encProd encEnvParam (jucPartyPort 2).reply)
          (jucPartyPort 2).reply)).decide_eq' (.const _)
    have hlast : IsOraclePPTOn encEnvParam encBool (fun e =>
        get (Sum.inl (1, ⟨0, SigInput.pollVerify⟩)) e >>= fun r₀ : Option SigOutput =>
          (fun r₁ : Option SigOutput => decide ((r₀, r₁) =
            (some (SigOutput.verified false), some (SigOutput.verified true)))) <$>
            get (Sum.inl (1, ⟨1, SigInput.pollVerify⟩)) e) :=
      (hget (Sum.inl (1, ⟨0, SigInput.pollVerify⟩))).bind_with
        (second := fun e (r₀ : Option SigOutput) =>
          (fun r₁ : Option SigOutput => decide ((r₀, r₁) =
            (some (SigOutput.verified false), some (SigOutput.verified true)))) <$>
            get (Sum.inl (1, ⟨1, SigInput.pollVerify⟩)) e)
        (((hget (Sum.inl (1, ⟨1, SigInput.pollVerify⟩))).preprocess
          (ComputableInPolyTime.fst encEnvParam _)).map_with
          (f := fun (a : EnvParam × Option SigOutput) (r₁ : Option SigOutput) =>
            decide ((a.2, r₁) =
              (some (SigOutput.verified false), some (SigOutput.verified true)))) hpair)
    refine (hthen (Sum.inl (1, ⟨0, SigInput.verify [] [true] []⟩))
      (hthen (Sum.inl (1, ⟨1, SigInput.verify [] [true] []⟩))
        (hthen (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 0))))
          (hthen (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify false)))))
            (hthen (Sum.inr (Sum.inr (Sum.inl (JucNetQ.submit 1 1))))
              (hthen (Sum.inr (Sum.inr (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))))
                hlast)))))).congr
      fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    simp [twoSessionEnv, get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
  have hdummy : (jucSigSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 (jucRealNetPort 2), jucSigAdversaryAdmissible_dummy 2⟩
  refine ⟨htest, (jucSig_dummy_witness 2).close ∅ _ htest,
    (jucSig_admissible_witness 2 (jucRealNetPort 2) _ hdummy).close ∅ _ htest, ?_⟩
  obtain ⟨Sim, w⟩ :=
    jucSig_emulatesOn_admissible 2 (jucRealNetPort 2) (dummyAdversary 2 _ _) hdummy
  exact ⟨Sim, w.eligible, w.close ∅ _ htest⟩

/-- Concrete `0`-error `Game.IndistinguishableWithin` client on the 8-query environment
`twoSessionEnv`, exercising both `jucSig_dummy_indistinguishableWithin` and
`jucSig_indistinguishableWithin` across arbitrary static corruption `C` and sampler `draw`. -/
example (C : Finset (Fin 2)) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C twoSessionEnv)
          draw κ)
        (Computational.sampled (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) C
          twoSessionEnv) draw κ) = 0 ∧
      Game.advantage
          (Computational.sampled (exec (jucSigProtocol 2) (dummyAdversary 2 _ _) C twoSessionEnv)
            draw κ)
          (Computational.sampled (exec (fsig.multiSession (Fin 2)).toProtocol
            (compSim (jucSigSim 2) (dummyAdversary 2 _ _)) C twoSessionEnv) draw κ) = 0 := by
  have h1 := jucSig_dummy_indistinguishableWithin 2 C draw (fun _ (_ : Unit) _ => True)
    κ () twoSessionEnv trivial
  have h2 := jucSig_indistinguishableWithin 2 (dummyAdversary 2 _ _) C draw
    (fun _ (_ : Unit) _ => True) κ () twoSessionEnv trivial
  exact ⟨le_antisymm h1 zero_le, le_antisymm h2 zero_le⟩

/-! ### ExecCut hardening, steadiness-free `ExecCap`, and concrete `RuntimeBudget` tests (#10521) -/

/-- `jucSigProtocolNetPort` cleanly splits the unrouted network port of `jucSigProtocol m` from
`jucPartyPort m`, matching `jucRealNetPort m` definitionally. -/
example : WordPort.sum (jucPartyPort 2) (jucSigProtocolNetPort 2) = jucRealNetPort 2 ∧
    (jucSigProtocolNetPort 2).query (.inl (.key 1)) = [false, false, true, true, false] :=
  ⟨rfl, rfl⟩

/-- Environment sending a `.sign` query whose payload scales linearly with both `κ` and `z`. -/
private noncomputable def scalingSignEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit := fun κ z => do
  let _ ← ProbOracleComp.query (.inl (0, ⟨0, .sign (z ++ List.replicate κ true)⟩))
  pure true

private theorem scalingSignEnv_request_eq (w : List Bool) :
    (WordInterface.exec (jucPartyPort 2) unitPort).request (.inl (0, ⟨0, .sign w⟩)) =
      [false, false, true, true, false] ++ w := by
  rfl

private theorem scalingSignEnv_isPPT : scalingSignEnv.IsPPT (jucPartyPort 2) unitPort := by
  let iE := WordInterface.exec (jucPartyPort 2) unitPort
  let qf : EnvParam → (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ Unit :=
    fun e => Sum.inl (0, ⟨0, .sign (e.aux ++ List.replicate e.secParam true)⟩)
  have hch : ComputableInPolyTime (fun e => iE.channel (qf e))
      encEnvParam (encFinite iE.Channel) :=
    ComputableInPolyTime.const (Sum.inl ())
  have hreq : ComputableInPolyTime (fun e => iE.request (qf e)) encEnvParam encBits := by
    have hfun : (fun e => iE.request (qf e)) = fun e =>
        [false, false, true, true, false] ++ (e.aux ++ List.replicate e.secParam true) :=
      funext fun e => scalingSignEnv_request_eq _
    rw [hfun]
    realize_ppt
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hq := (iE.isOraclePPTOn_lowerWith_query hch hreq hlim).map_discard
    (ComputableInPolyTime.const (encOut := encBool) true)
  refine hq.of_eq fun e => ?_
  simp only [scalingSignEnv, iE, qf, bind_pure_comp, Functor.map_map]
  rfl

private theorem scalingSignEnv_cost_le (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded
      (WordInterface.exec (jucPartyPort 2) unitPort).requestCost
      (scalingSignEnv κ z) (6 + z.length + κ) := by
  let q : (Fin 2 × SubSessionInput (Fin 2) SigInput) ⊕ Unit :=
    Sum.inl (0, ⟨0, .sign (z ++ List.replicate κ true)⟩)
  have hstep : OracleComp.IsCostBounded
      (WordInterface.exec (jucPartyPort 2) unitPort).requestCost (scalingSignEnv κ z)
      ((WordInterface.exec (jucPartyPort 2) unitPort).requestCost (Sum.inr q) + 0) :=
    (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec 2 _ _ Unit Unit)) (Sum.inr q)).bind
      fun _ => OracleComp.IsCostBounded.pure true 0
  refine hstep.mono ?_
  change ((WordInterface.exec (jucPartyPort 2) unitPort).request q).length + 1 + 0 ≤ _
  rw [scalingSignEnv_request_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

private theorem scalingSignEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort 2) unitPort).requestCost
        (scalingSignEnv κ z) (B (κ, z)) :=
  ⟨fun p => 6 + p.2.length + p.1, by realize_ppt, scalingSignEnv_cost_le⟩

/-- Classical-selector request-cost bound for `scalingSignEnv` perturbed by an arbitrary (possibly
undecidable) predicate `P`, used to exercise the `PolyBounded` (non-`ComputableInPolyTime`)
request-cost premise of the four `*_of_cost` theorems. -/
private noncomputable def scalingSignCostBound (P : ℕ × List Bool → Prop)
    (p : ℕ × List Bool) : ℕ :=
  6 + p.2.length + p.1 + @ite _ (P p) (Classical.propDecidable (P p)) 1 0

private theorem scalingSignEnv_polyCost (P : ℕ × List Bool → Prop) :
    PolyBounded (fun p => (encProd encUnary encBits p).length) (scalingSignCostBound P) ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort 2) unitPort).requestCost
        (scalingSignEnv κ z) (scalingSignCostBound P (κ, z)) := by
  refine ⟨PolyBounded.of_forall_le 7 1 fun p => ?_, fun κ z => ?_⟩
  · dsimp only [scalingSignCostBound]
    rw [pow_one]
    split_ifs <;> enc_len
  · refine (scalingSignEnv_cost_le κ z).mono ?_
    dsimp only [scalingSignCostBound]
    omega

/-- A non-steady adversary whose encoded state stores the reply word received from the network
(`.inl (0, ⟨0, .pollKey⟩)`), so state growth scales with `PPTParam.replyBound` while its outgoing
request length remains constant (`AdversaryRequestCostBounded`). -/
private noncomputable def replyStoringAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (.inl (0, ⟨0, .pollKey⟩))
      pure ((), s ++ (jucRealNetPort 2).reply r) }

private theorem replyStoringAdv_isPPT :
    replyStoringAdv.IsPPT (jucRealNetPort 2) unitPort := by
  obtain ⟨bound, hpoly, hle⟩ :=
    (WordInterface.net (jucRealNetPort 2)).exists_polyBounded_reply_take (n := 2)
  refine ⟨
    { codec := fun _ _ => ⟨encBits, id, fun _ => rfl⟩
      init := by
        change IsPPTOn (encPPTParam 2) encBits (fun _ => pure ([] : List Bool))
        exact (ComputableInPolyTime.const (encIn := encPPTParam 2)
          (encOut := encBits) ([] : List Bool)).isPPTOn
      handle := ?_
      normalize := by realize_ppt
      growth := fun p _ => bound p
      growth_poly := ?_
      preserve := ?_ }⟩
  · have _ := (WordInterface.net (jucRealNetPort 2)).computable_replyNormalize
    let f : PPTParam 2 × (Unit × List Bool) × List Bool → List Bool → List Bool × List Bool :=
      fun x w => (([] : List Bool), x.2.2 ++
        (WordInterface.net (jucRealNetPort 2)).replyNormalize () w)
    have hcomp : ComputableInPolyTime (fun p : _ × List Bool => f p.1 p.2)
        (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits)
        (encProd encBits encBits) := by
      dsimp only [f]
      realize_ppt
    have hq := (IsOraclePPTOn.query_take_with
      (ComputableInPolyTime.const (encOut := encFinite Unit) ())
      (ComputableInPolyTime.const (encOut := encBits)
        ((jucRealNetPort 2).query (.inl (0, ⟨0, .pollKey⟩))))
      (by realize_ppt : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound)
        (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encUnary)).map_with
      (output := encProd encBits encBits) hcomp
    refine hq.of_eq fun x => ?_
    simp only [wordHandle, replyStoringAdv, StateT.run, ProbOracleComp.lowerWith,
      Functor.map_map, WordInterface.net, f]
    rfl
  · obtain ⟨c, d, hbd⟩ := hpoly.exists_le
    refine ⟨fun n => c * (n + 1) ^ d, by fun_prop, fun ⟨p, w⟩ => ?_⟩
    exact (hbd p).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))
  · intro p req s result hresult
    simp only [wordHandle, replyStoringAdv, StateT.run, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure] at hresult
    obtain ⟨w, hw, hret⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    obtain ⟨r, hr, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hw
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
    rw [← hret]
    obtain ⟨u, hu, hdec⟩ :=
      (WordInterface.net (jucRealNetPort 2)).exists_word_of_mem_support_lowerWith_query
        p.replyBound (.inl (0, ⟨0, .pollKey⟩)) hr
    have hbd := hle p (.inl (0, ⟨0, .pollKey⟩)) u
    rw [List.take_of_length_le hu, hdec] at hbd
    dsimp only [WordInterface.net] at hbd
    let s' : List Bool := s
    change (encBits (s' ++ (jucRealNetPort 2).reply r)).length ≤ (encBits s').length + bound p
    rw [encBits_apply, encBits_apply, List.length_append]
    exact Nat.add_le_add_left hbd s'.length

private theorem replyStoringAdv_not_steady :
    ¬ JucSigAdversaryAdmissible 2 unitPort replyStoringAdv := by
  rintro ⟨⟨a, hsteady⟩, -⟩
  let c := a.codec 0 ∅
  let L := (c.enc ([] : List Bool)).length + a.growth ⟨0, 0, ∅⟩ []
  let r : ℕ → JucRoutedR := fun k => .inl (some (.key (List.replicate k true)))
  let u : ℕ → List Bool := fun k => (jucRealNetPort 2).reply (r k)
  have hlen : ∀ k, (c.enc (u k)).length ≤ L := fun k => by
    let p : PPTParam 2 := ⟨0, (u k).length, ∅⟩
    have hmem : ([], c.enc (u k)) ∈ OracleComp.support (wordHandle replyStoringAdv
        (WordInterface.net (jucRealNetPort 2)) (WordInterface.net unitPort)
        a.codec p ((), []) (c.enc ([] : List Bool))) := by
      dsimp only [wordHandle, p]
      rw [show (a.codec 0 ∅).decode (c.enc ([] : List Bool)) = [] from c.decode_enc []]
      change ([], c.enc (u k)) ∈ OracleComp.support
        ((fun res : Unit × List Bool => ([], c.enc res.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort 2)) (u k).length
            (ProbOracleComp.query (.inl (0, ⟨0, .pollKey⟩)) >>= fun r' =>
              pure ((), [] ++ (jucRealNetPort 2).reply r')))
      rw [ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_map_iff]
      refine ⟨((), u k), OracleComp.mem_supportWith_bind_iff.mpr ⟨r k, ?_, ?_⟩, rfl⟩
      · rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
          OracleComp.mem_supportWith_map_iff]
        refine ⟨u k, OracleComp.mem_supportWith_map_iff.mpr
          ⟨u k, ?_, List.take_of_length_le le_rfl⟩,
          (jucRealNetPort 2).replyDecoder.decode_enc (r k)⟩
        rw [ProbOracleComp.supportWith_query]
        trivial
      · rw [ProbOracleComp.lowerWith_pure, List.nil_append]
        rfl
    exact (a.preserve p ((), []) ([] : List Bool) _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ (u k).length []) _)
  have : Finite { w : List Bool // w.length ≤ L } :=
    Finite.of_injective
      (fun (w : { w : List Bool // w.length ≤ L }) (i : Fin L) => w.val[i.val]?)
      fun w₁ w₂ h => by
        apply Subtype.ext
        apply List.ext_getElem?
        intro i
        by_cases hi : i < L
        · exact congrFun h ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  obtain ⟨k₁, k₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun k => (⟨c.enc (u k), hlen k⟩ : { w : List Bool // w.length ≤ L }))
  have hu : u k₁ = u k₂ := c.enc.injective (congrArg Subtype.val heq)
  have hlu : ∀ k, (u k).length = k + 3 := fun k => by
    change ([false, true, false] ++ List.replicate k true).length = k + 3
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have := congrArg List.length hu
  rw [hlu, hlu] at this
  omega

private theorem replyStoringAdv_cost :
    AdversaryRequestCostBounded (jucRealNetPort 2) unitPort replyStoringAdv := by
  let q0 : RoutedNetQ 2 (SubSessionInput (Fin 2) SigInput)
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) := .inl (0, ⟨0, .pollKey⟩)
  let c0 : ℕ := ((jucRealNetPort 2).query q0).length + 1
  refine ⟨fun _ _ => c0, ?_, fun _ _ s => ?_⟩
  · have hcomp : ComputableInPolyTime (fun _ : PPTParam 2 × List Bool => c0)
        (encProd (encPPTParam 2) encBits) encUnary := ComputableInPolyTime.const c0
    simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length
  · dsimp only [replyStoringAdv] at s ⊢
    refine (OracleComp.IsCostBounded.bind
      (n := (WordInterface.net (jucRealNetPort 2)).requestCost (Sum.inr q0))
      (m := 0) ?_ ?_).mono ?_
    · exact OracleComp.IsCostBounded.query (Sum.inr q0)
    · intro r
      exact OracleComp.IsCostBounded.pure _ 0
    · dsimp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, c0]
      omega

/-- Steadiness-free `ExecCap` and closed strict-PPT execution laws (`#10521`) instantiate directly
on the non-steady `replyStoringAdv`, `(κ, z)`-scaling `scalingSignEnv`, and the `noncomputable`
classical-selector `PolyBounded` bound `scalingSignCostBound P` for an arbitrary (possibly
undecidable) predicate `P : ℕ × List Bool → Prop`, with no `ComputableInPolyTime` hypothesis on the
bound. -/
example (P : ℕ × List Bool → Prop) (C : Finset (Fin 2)) :
    ¬ JucSigAdversaryAdmissible 2 unitPort replyStoringAdv ∧
    scalingSignCostBound (fun _ => True) (0, []) ≠
      scalingSignCostBound (fun _ => False) (0, []) ∧
    Computational.ExecCap (jucPartyPort 2) (jucBackPort 2) unitPort
      (fsig.multiSession (Fin 2)).toProtocol (compSim (jucSigSim 2) replyStoringAdv)
      C scalingSignEnv ∧
    Computational.ExecCap (jucPartyPort 2) (jucSigProtocolNetPort 2) unitPort
      (jucSigProtocol 2) replyStoringAdv C scalingSignEnv ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigSim 2) replyStoringAdv) C scalingSignEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (jucSigProtocol 2) replyStoringAdv C scalingSignEnv κ z) :=
  let hpoly := scalingSignEnv_polyCost P
  ⟨replyStoringAdv_not_steady,
    by simp [scalingSignCostBound],
    execCap_multiSig_compSim_jucSigSim_of_cost 2 replyStoringAdv_isPPT replyStoringAdv_cost C
      scalingSignEnv ⟨scalingSignCostBound P, hpoly.1, hpoly.2⟩,
    execCap_jucSigProtocol_of_cost 2 replyStoringAdv_isPPT replyStoringAdv_cost C
      scalingSignEnv ⟨scalingSignCostBound P, hpoly.1, hpoly.2⟩,
    isPPT_ideal_exec_jucSig_of_cost 2 replyStoringAdv_isPPT replyStoringAdv_cost C
      scalingSignEnv_isPPT ⟨scalingSignCostBound P, hpoly.1, hpoly.2⟩,
    isPPT_real_exec_jucSig_of_cost 2 replyStoringAdv_isPPT replyStoringAdv_cost C
      scalingSignEnv_isPPT ⟨scalingSignCostBound P, hpoly.1, hpoly.2⟩⟩

/-- A quiet steady adversary over `unitPort` sending no network queries (`growth = 0`,
`sends = 0`). -/
private noncomputable def unitQuietAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun _ => pure () }

private theorem unitQuietAdv_eligible :
    (jucSigExecCutSource 2 unitPort).Eligible unitPort unitQuietAdv := by
  let hcert : PPTCertificate unitQuietAdv (WordInterface.net (jucRealNetPort 2))
      (WordInterface.net unitPort) :=
    { codec := fun _ _ => punitWordCodec
      init := by
        change IsPPTOn (encPPTParam 2) encBits (fun _ => pure ([] : List Bool))
        exact (ComputableInPolyTime.const (encIn := encPPTParam 2)
          (encOut := encBits) ([] : List Bool)).isPPTOn
      handle := by
        change IsOraclePPTOn
          (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net unitPort).Channel) encBits)
          (encProd encBits encBits) (fun _ => pure (([] : List Bool), ([] : List Bool)))
        exact (ComputableInPolyTime.const
          (encIn := encHandlerCall (encPPTParam 2)
            (encFinite (WordInterface.net unitPort).Channel) encBits)
          (encOut := encProd encBits encBits) (([] : List Bool), ([] : List Bool))).isOraclePPTOn
      normalize := ComputableInPolyTime.const
        (encIn := encProd (encPPTParam 2) encBits) (encOut := encBits) ([] : List Bool)
      growth := fun _ _ => 0
      growth_poly := .const 0
      preserve := fun _ _ _ result hresult => by
        change result ∈ OracleComp.support (pure (([] : List Bool), ([] : List Bool))) at hresult
        simp only [OracleComp.support, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hresult
        rw [hresult]
        simp [punitWordCodec] }
  refine ⟨⟨hcert⟩, ⟨hcert, fun _ _ _ => le_rfl⟩, 0, 0, fun _ _ _ s => ?_⟩
  dsimp only [unitQuietAdv]
  change OracleComp.IsCostBounded (WordInterface.net (jucRealNetPort 2)).requestCost
    (pure ((), s)) (0 * _)
  simpa only [Nat.zero_mul] using OracleComp.IsCostBounded.pure ((), s) 0

/-- Concrete zero-error `RuntimeBudget` witness and emulation via `jucSigExecCutRuntimeSource`,
`jucSigExecCutRuntimeTarget`, `jucSig_execCut_concreteWitness`, and
`jucSig_execCut_concreteEmulates` paired with `exists_polyRuntimeSchedule` on `(κ, z)`-scaling
`scalingSignEnv`. -/
example (C : Finset (Fin 2)) :
    (∃ S, Computational.ConcreteWitness (jucSigExecCutRuntimeSource 2 unitPort)
      (jucSigExecCutRuntimeTarget 2 unitPort) (jucSigProtocol 2)
      (fsig.multiSession (Fin 2)).toProtocol unitQuietAdv S (fun _ b => b) (fun _ _ => 0)) ∧
    Computational.ConcreteEmulates (jucSigExecCutRuntimeSource 2 unitPort)
      (jucSigExecCutRuntimeTarget 2 unitPort) (jucSigProtocol 2)
      (fsig.multiSession (Fin 2)).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, Game.advantage
        (Computational.sampled (exec (jucSigProtocol 2) unitQuietAdv C scalingSignEnv)
          (fun _ => pure ([] : List Bool)) κ)
        (Computational.sampled (exec (fsig.multiSession (Fin 2)).toProtocol
          (compSim (jucSigSim 2) unitQuietAdv) C scalingSignEnv)
          (fun _ => pure ([] : List Bool)) κ) = 0 := by
  have hw := jucSig_execCut_concreteWitness 2 unitPort unitQuietAdv_eligible
  have hem := jucSig_execCut_concreteEmulates 2 unitPort
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule
    scalingSignEnv_isPPT
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) ([] : List Bool)).isPPTOn
    (fun _ => 0) (PolynomiallyBounded.const 0)
  refine ⟨⟨compSim (jucSigSim 2) unitQuietAdv, hw⟩, hem, budget, hpoly, fun κ => ?_⟩
  exact le_antisymm (hw.bound κ (budget κ) C scalingSignEnv (fun _ => pure [])
    ⟨scalingSignEnv_cost, hcap κ, hrun κ⟩) zero_le

/-! ### Echo-doubling separation between `jucSigTarget` (`Profile.all`) and `jucSigExecCutTarget` -/

/-- One signing-echo activation on corrupted signer `0`: on `false`, initializes `vk = some [true]`
and `sigOut = some [true]`; on `true`, polls `sigOut` and doubles its signature word. -/
private noncomputable def sigEchoStep (initDone : Bool) :
    ProbOracleComp (netSpec (RoutedNetQ 2 (SubSessionInput (Fin 1) SigInput)
      (SubSessionBackdoor (Fin 1) SigBackQ))
      (RoutedNetR SigOutput SigBackR)) (Unit × Bool) :=
  if initDone then do
    let sr ← ProbOracleComp.query (.inl (0, ⟨0, .pollSign⟩))
    let sig := match sr with | .inl (some (.signature s)) => s | _ => [true]
    let _ ← ProbOracleComp.query (.inl (0, ⟨0, .sign [false]⟩))
    let _ ← ProbOracleComp.query (.inr ⟨0, .deliverSign (sig ++ sig)⟩)
    pure ((), true)
  else do
    let _ ← ProbOracleComp.query (.inl (0, ⟨0, .keyGen⟩))
    let _ ← ProbOracleComp.query (.inr ⟨0, .deliverKeyGen [true]⟩)
    let _ ← ProbOracleComp.query (.inl (0, ⟨0, .sign [false]⟩))
    let _ ← ProbOracleComp.query (.inr ⟨0, .deliverSign [true]⟩)
    pure ((), true)

private noncomputable def sigEchoSim :
    ExecAdversary 2 (SubSessionInput (Fin 1) SigInput) SigOutput
      (SubSessionBackdoor (Fin 1) SigBackQ) SigBackR Unit Unit := fun _ _ =>
  { State := Bool
    init := pure false
    handle := fun _ => sigEchoStep }

private noncomputable def sigEchoEnv :
    Environment 2 (SubSessionInput (Fin 1) SigInput) SigOutput Unit Unit := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 2)
    (fun _ => ProbOracleComp.query (.inr ()) >>= fun _ => pure ()) ()
  pure true

private def sigEchoExtractWord (w : List Bool) : List Bool :=
  let u := (WordInterface.net (jucIdealNetPort 1)).replyNormalize () w
  if u.take 4 = [false, true, true, false] then u.drop 4 else [true]

private def sigEchoDoubleWord (w : List Bool) : List Bool :=
  sigEchoExtractWord w ++ sigEchoExtractWord w

private theorem sigEchoExtract_eq (w : List Bool) :
    sigEchoExtractWord w =
      match (jucIdealNetPort 1).replyDecoder.decode w with
      | .inl (some (.signature s)) => s
      | _ => [true] := by
  obtain ⟨r, hr⟩ : ∃ r, (jucIdealNetPort 1).replyDecoder.decode w = r := ⟨_, rfl⟩
  simp only [sigEchoExtractWord, WordInterface.net, hr]
  rcases r with (o | b)
  · rcases o with _ | (pk | sig | ok) <;> rfl
  · cases b <;> rfl

private theorem sigEcho_deliverSign_request_eq (w : List Bool) :
    (WordInterface.net (jucIdealNetPort 1)).request (.inr ⟨0, .deliverSign w⟩) =
      [true, false, true, true, true, false] ++ w := by
  rfl

private theorem sigEcho_query_discard_isOraclePPTOn {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {lim : α → ℕ} (hlim : ComputableInPolyTime lim encA encUnary)
    {qf : α → JucIdealQ 1}
    (hreq : ComputableInPolyTime
      (fun a => (WordInterface.net (jucIdealNetPort 1)).request (qf a)) encA encBits)
    (out : β) :
    IsOraclePPTOn encA encB (fun a => (fun _ => out) <$>
      ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort 1)) (lim a)
        (ProbOracleComp.query (qf a))) :=
  ((WordInterface.net (jucIdealNetPort 1)).isOraclePPTOn_lowerWith_query
    (ComputableInPolyTime.const (encOut := encFinite Unit) ()) hreq hlim).map_discard
    (ComputableInPolyTime.const (encOut := encB) out)

private theorem sigEcho_double_req_computable :
    ComputableInPolyTime
      (fun p : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        (WordInterface.net (jucIdealNetPort 1)).request
          (.inr ⟨0, .deliverSign (sigEchoDoubleWord p.2)⟩))
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits) encBits := by
  have _ := (WordInterface.net (jucIdealNetPort 1)).computable_replyNormalize
  have hfun : (fun p : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
      (WordInterface.net (jucIdealNetPort 1)).request
        (.inr ⟨0, .deliverSign (sigEchoDoubleWord p.2)⟩)) =
      fun p => [true, false, true, true, true, false] ++ sigEchoDoubleWord p.2 :=
    funext fun _ => sigEcho_deliverSign_request_eq _
  rw [hfun]
  dsimp only [sigEchoDoubleWord, sigEchoExtractWord]
  realize_ppt

private theorem sigEchoStep_true_isOraclePPTOn :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => ((fun res => (unitPort.reply res.1, encBool res.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort 1)) x.1.replyBound
          (sigEchoStep true))) := by
  let iI := WordInterface.net (jucIdealNetPort 1)
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound)
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encUnary := by realize_ppt
  have hlim2 := hlim.comp (ComputableInPolyTime.fst _ encBits)
  have hq := IsOraclePPTOn.query_take_with
    (ComputableInPolyTime.const (encOut := encFinite Unit) ())
    (ComputableInPolyTime.const (encOut := encBits) (iI.request (.inl (0, ⟨0, .pollSign⟩)))) hlim
  have hs1 := sigEcho_query_discard_isOraclePPTOn (encB := encUnit) hlim2
    (qf := fun _ => .inl (0, ⟨0, .sign [false]⟩))
    (ComputableInPolyTime.const (encOut := encBits) _) ()
  have hs2 := sigEcho_query_discard_isOraclePPTOn (encB := encProd encBits encBits) hlim2
    sigEcho_double_req_computable (([] : List Bool), [true])
  let nextProg : (PPTParam 2 × (Unit × List Bool) × List Bool) → List Bool →
      FunctionOracleComp Unit (List Bool × List Bool) := fun x w => do
    let _ ← (fun _ => ()) <$> ProbOracleComp.lowerWith iI x.1.replyBound
      (ProbOracleComp.query (.inl (0, ⟨0, .sign [false]⟩)))
    (fun _ => (([] : List Bool), [true])) <$> ProbOracleComp.lowerWith iI x.1.replyBound
      (ProbOracleComp.query (.inr ⟨0, .deliverSign (sigEchoDoubleWord w)⟩))
  refine (hq.bind_with (second := nextProg) (hs1.seq hs2)).of_eq fun x => ?_
  simp only [sigEchoStep, ↓reduceIte, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_bind, map_pure]
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    nextProg, iI, sigEchoDoubleWord, sigEchoExtract_eq]
  simp only [bind_map_left, WordInterface.net, encBool_apply, unitPort]
  rfl

private theorem sigEchoStep_false_isOraclePPTOn :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => ((fun res => (unitPort.reply res.1, encBool res.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort 1)) x.1.replyBound
          (sigEchoStep false))) := by
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound)
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encUnary := by realize_ppt
  have hq := fun q : JucIdealQ 1 => sigEcho_query_discard_isOraclePPTOn (encB := encUnit) hlim
    (qf := fun _ => q) (ComputableInPolyTime.const (encOut := encBits) _) ()
  have hfin := sigEcho_query_discard_isOraclePPTOn (encB := encProd encBits encBits) hlim
    (qf := fun _ => .inr ⟨0, .deliverSign [true]⟩)
    (ComputableInPolyTime.const (encOut := encBits) _) (([] : List Bool), [true])
  refine ((hq (.inl (0, ⟨0, .keyGen⟩))).seq ((hq (.inr ⟨0, .deliverKeyGen [true]⟩)).seq
    ((hq (.inl (0, ⟨0, .sign [false]⟩))).seq hfin))).of_eq fun x => ?_
  simp only [sigEchoStep, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_pure, bind_map_left, encBool_apply, unitPort]
  rfl

private theorem sigEchoSim_isPPT : sigEchoSim.IsPPT (jucIdealNetPort 1) unitPort := by
  refine ⟨
    { codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
      init := by
        change IsPPTOn (encPPTParam 2) encBits (fun _ => pure [false])
        exact (ComputableInPolyTime.const (encIn := encPPTParam 2)
          (encOut := encBits) [false]).isPPTOn
      handle := ?_
      normalize := by
        change ComputableInPolyTime
          (fun x : PPTParam 2 × List Bool => encBool (Decoder.bool.decode x.2))
          (encProd (encPPTParam 2) encBits) encBits
        realize_ppt
      growth := fun _ _ => 1
      growth_poly := .const 1
      preserve := fun p req s result hresult => ?_ }⟩
  · have hdec : ComputableInPolyTime
        (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => Decoder.bool.decode x.2.2)
        (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBool := by
      realize_ppt
    refine (IsOraclePPTOn.cond hdec sigEchoStep_true_isOraclePPTOn
      sigEchoStep_false_isOraclePPTOn).of_eq fun x => ?_
    change _ = wordHandle sigEchoSim (WordInterface.net (jucIdealNetPort 1))
      (WordInterface.net unitPort) _ x.1 x.2.1 x.2.2
    simp only [wordHandle, sigEchoSim, StateT.run]
    cases Decoder.bool.decode x.2.2 <;> rfl
  · simp only [wordHandle, sigEchoSim, StateT.run, OracleComp.mem_supportWith_map_iff] at hresult
    rcases hresult with ⟨⟨u, b⟩, _, hret⟩
    have h2 := congrArg Prod.snd hret
    rw [← h2]
    change (encBool b).length ≤ (encBool s).length + 1
    simp only [encBool_apply, List.length_singleton]
    omega

private theorem sigEchoEnv_isPPT : sigEchoEnv.IsPPT (jucPartyPort 1) unitPort := by
  let iE := WordInterface.exec (jucPartyPort 1) unitPort
  have hlim : ComputableInPolyTime (fun p : EnvParam × Unit => p.1.replyBound)
      (encProd encEnvParam encUnit) encUnary := by
    realize_ppt
  let stepFn : EnvParam → Unit → FunctionOracleComp iE.Channel Unit := fun e _ =>
    (fun _ => ()) <$> ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query (.inr ()))
  have hstep : IsOraclePPTOn (encProd encEnvParam encUnit) encUnit
      (fun p => stepFn p.1 p.2) :=
    (iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encOut := encFinite iE.Channel) (Sum.inr ()))
      (ComputableInPolyTime.const (encOut := encBits) []) hlim).map_discard
      (ComputableInPolyTime.const (encOut := encUnit) ())
  have hloop := (IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 2) (initial := fun _ => ()) (step := stepFn)
    (by realize_ppt) (ComputableInPolyTime.const (encOut := encUnit) ()) hstep
    (PolyBounded.const 0) fun _ _ _ _ => le_rfl).map_discard
    (ComputableInPolyTime.const (encOut := encBool) true)
  refine hloop.of_eq fun e => ?_
  have hiter : ∀ n : ℕ, ProbOracleComp.lowerWith iE e.replyBound
      (OracleComp.iterate n (fun _ => ProbOracleComp.query (.inr ()) >>= fun _ => pure ()) ()) =
      OracleComp.iterate n (fun _ => (fun _ => ()) <$>
        ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query (.inr ()))) () := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure, ih]
      rfl
  change _ = ProbOracleComp.lowerWith iE e.replyBound
    (OracleComp.iterate (e.secParam + 2)
      (fun _ => ProbOracleComp.query (.inr ()) >>= fun _ => pure ()) () >>= fun _ => pure true)
  rw [ProbOracleComp.lowerWith_bind, hiter, ProbOracleComp.lowerWith_pure, ← bind_pure_comp]

private def EchoProtoInv (k : ℕ) (s : MultiSessionState 2 (Fin 1) SigState) : Prop :=
  s.corrupted = {0} ∧ ∃ st : SigState, s.sessions 0 = some st ∧
    st.vk = some [true] ∧ st.pendingSign = none ∧ st.verifyTable = [] ∧
    ∃ sig : List Bool, st.sigOut = some sig ∧ k ≤ sig.length

private theorem jucFsig_handle_inl (κ : ℕ) (req : SigInput)
    (s : MultiSessionState 2 (Fin 1) SigState) :
    ((corruptRouter ({0} : Finset (Fin 2))
        ((fsig.multiSession (Fin 1)).toProtocol κ {0})).handle
      (.inr (.inl (0, ⟨0, req⟩)))).run s =
      let st := match s.sessions 0 with
        | some st => st
        | none => { signerCorrupt := decide ((0 : Fin 2) ∈ s.corrupted) }
      let res := fsigOnInput 0 req st
      pure (.inl res.1, { s with sessions := Function.update s.sessions 0 (some res.2) }) := by
  have hmem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  simp only [corruptRouter, routeNet_inl, hmem, ↓reduceIte, StateT.run_map,
    IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fsig, lazySessionStep]
  split <;> simp [*, StateT.run, ProbOracleComp.sample_pure]

private theorem jucFsig_handle_inr (κ : ℕ) (bq : SigBackQ)
    (s : MultiSessionState 2 (Fin 1) SigState) :
    ((corruptRouter ({0} : Finset (Fin 2))
        ((fsig.multiSession (Fin 1)).toProtocol κ {0})).handle
      (.inr (.inr ⟨0, bq⟩))).run s =
      let st := match s.sessions 0 with
        | some st => st
        | none => { signerCorrupt := decide ((0 : Fin 2) ∈ s.corrupted) }
      let res := fsigOnBackdoor bq st
      pure (.inr res.1, { s with sessions := Function.update s.sessions 0 (some res.2) }) := by
  simp only [corruptRouter, routeNet_inr, StateT.run_map,
    IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fsig, lazySessionStep]
  split <;> simp [*, StateT.run, ProbOracleComp.sample_pure]

private theorem update_zero_idem {α : Type} (f : Fin 1 → α) (a b : α) :
    Function.update (Function.update f 0 a) 0 b = Function.update f 0 b := by
  ext i
  fin_cases i
  simp

private theorem jucFsig_init_steps (κ : ℕ) :
    let M := corruptRouter ({0} : Finset (Fin 2)) ((fsig.multiSession (Fin 1)).toProtocol κ {0})
    let s₀ : MultiSessionState 2 (Fin 1) SigState :=
      { secParam := κ, corrupted := {0}, sessions := fun _ => none }
    ∃ s₁ s₂ s₃ s₄,
      (M.handle (.inr (.inl (0, ⟨0, .keyGen⟩)))).run s₀ = pure (.inl none, s₁) ∧
      (M.handle (.inr (.inr ⟨0, .deliverKeyGen [true]⟩))).run s₁ = pure (.inr .ack, s₂) ∧
      (M.handle (.inr (.inl (0, ⟨0, .sign [false]⟩)))).run s₂ = pure (.inl none, s₃) ∧
      (M.handle (.inr (.inr ⟨0, .deliverSign [true]⟩))).run s₃ = pure (.inr .ack, s₄) ∧
      EchoProtoInv 1 s₄ := by
  intro M s₀
  let st₁ := (fsigOnInput 0 .keyGen { signerCorrupt := true }).2
  let st₂ := (fsigOnBackdoor (.deliverKeyGen [true]) st₁).2
  let st₃ := (fsigOnInput 0 (.sign [false]) st₂).2
  let st₄ := (fsigOnBackdoor (.deliverSign [true]) st₃).2
  let mk (st : SigState) : MultiSessionState 2 (Fin 1) SigState :=
    { s₀ with sessions := Function.update s₀.sessions 0 (some st) }
  refine ⟨mk st₁, mk st₂, mk st₃, mk st₄, (jucFsig_handle_inl κ .keyGen s₀).trans rfl,
    (jucFsig_handle_inr κ (.deliverKeyGen [true]) (mk st₁)).trans ?_,
    (jucFsig_handle_inl κ (.sign [false]) (mk st₂)).trans ?_,
    (jucFsig_handle_inr κ (.deliverSign [true]) (mk st₃)).trans ?_,
    rfl, st₄, show Function.update s₀.sessions 0 (some st₄) 0 = some st₄ from
      Function.update_self _ _ _, rfl, rfl, rfl, [true], rfl, le_rfl⟩
  all_goals
    dsimp only [mk, fsig]
    rw [Function.update_self, update_zero_idem]
    rfl

private theorem jucFsig_double_steps {κ k : ℕ}
    {s : MultiSessionState 2 (Fin 1) SigState} (hs : EchoProtoInv k s) :
    let M := corruptRouter ({0} : Finset (Fin 2)) ((fsig.multiSession (Fin 1)).toProtocol κ {0})
    ∃ sig s₁ s₂ s₃, k ≤ sig.length ∧
      (M.handle (.inr (.inl (0, ⟨0, .pollSign⟩)))).run s =
        pure (.inl (some (.signature sig)), s₁) ∧
      (M.handle (.inr (.inl (0, ⟨0, .sign [false]⟩)))).run s₁ = pure (.inl none, s₂) ∧
      (M.handle (.inr (.inr ⟨0, .deliverSign (sig ++ sig)⟩))).run s₂ = pure (.inr .ack, s₃) ∧
      EchoProtoInv (2 * k) s₃ := by
  rcases hs with ⟨hC, st, hst, hvk, hpend, hvt, sig, hsig, hlen⟩
  let st₂ := (fsigOnInput 0 (.sign [false]) st).2
  let st₃ := (fsigOnBackdoor (.deliverSign (sig ++ sig)) st₂).2
  let s₁ : MultiSessionState 2 (Fin 1) SigState :=
    { s with sessions := Function.update s.sessions 0 (some st) }
  let s₂ : MultiSessionState 2 (Fin 1) SigState :=
    { s with sessions := Function.update s.sessions 0 (some st₂) }
  let s₃ : MultiSessionState 2 (Fin 1) SigState :=
    { s with sessions := Function.update s.sessions 0 (some st₃) }
  refine ⟨sig, s₁, s₂, s₃, hlen, ?_, ?_, ?_, ?_⟩
  · rw [jucFsig_handle_inl, hst]
    simp only [s₁, fsigOnInput, SigSlots.onInput, SigSlots.onSigner, hsig]
    cases st
    rfl
  · rw [jucFsig_handle_inl]
    dsimp only [s₁, s₂, st₂, fsig]
    rw [Function.update_self, update_zero_idem]
    simp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner, hvk, hpend]
    rfl
  · rw [jucFsig_handle_inr]
    dsimp only [s₂, s₃, st₃, fsig]
    rw [Function.update_self, update_zero_idem]
    simp only [fsigOnBackdoor, SigState.acceptsSig, st₂, fsigOnInput, SigSlots.onInput,
      SigSlots.onSigner, hvk, hpend, hvt, lookupVerify]
  · refine ⟨hC, st₃, ?_, ?_, ?_, ?_, sig ++ sig, ?_, ?_⟩
    · dsimp only [s₃]
      exact Function.update_self _ _ _
    · simp [st₃, st₂, fsigOnBackdoor, SigState.acceptsSig, fsigOnInput, SigSlots.onInput,
        SigSlots.onSigner, hvk, hpend, hvt, lookupVerify]
    · simp [st₃, st₂, fsigOnBackdoor, SigState.acceptsSig, fsigOnInput, SigSlots.onInput,
        SigSlots.onSigner, hvk, hpend, hvt, lookupVerify]
    · simp [st₃, st₂, fsigOnBackdoor, SigState.acceptsSig, fsigOnInput, SigSlots.onInput,
        SigSlots.onSigner, hvk, hpend, hvt, lookupVerify]
    · simp [st₃, st₂, fsigOnBackdoor, SigState.acceptsSig, fsigOnInput, SigSlots.onInput,
        SigSlots.onSigner, hvk, hpend, hvt, lookupVerify]
    · rw [List.length_append]
      omega

private theorem repliesFitOn_query_bind_step {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {M : Machine I E} {b L : ℕ} {q : ιE} {r : E q}
    {s s' : M.State} {cont : E q → ProbOracleComp E Bool}
    {oracle : iI.Channel × List Bool → StateT PUnit PMF (List Bool)}
    (hstep : (M.handle q).run s = pure (r, s'))
    (hfit : RepliesFitOn M iI iE b L oracle (ProbOracleComp.query q >>= cont) s PUnit.unit) :
    (iE.reply q r).length ≤ L ∧ RepliesFitOn M iI iE b L oracle (cont r) s' PUnit.unit := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at hfit
  cases hfit with
  | pure _ _ _ | coin _ => cases hp
  | query fits next =>
    cases hp
    have hmem : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) PUnit.unit).support := by
      rw [hstep, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact ⟨fits _ hmem, next _ hmem⟩

private noncomputable def echoIterProg (n : ℕ) :
    ProbOracleComp (execSpec 2 (SubSessionInput (Fin 1) SigInput) SigOutput Unit Unit) Bool :=
  OracleComp.iterate n (fun _ => ProbOracleComp.query (.inr ()) >>= fun _ => pure ()) () >>=
    fun _ => pure true

private theorem sigEcho_execReply_length (sig : List Bool) :
    sig.length ≤ ((WordInterface.exec (jucPartyPort 1) (jucIdealNetPort 1)).reply
      (.inr (.inl (0, ⟨0, .pollSign⟩))) (.inl (some (.signature sig)))).length := by
  let u := (jucIdealNetPort 1).reply (.inl (some (.signature sig)))
  have hex := sigEchoExtract_eq u
  have hnorm : (WordInterface.net (jucIdealNetPort 1)).replyNormalize () u = u := by
    dsimp only [WordInterface.net, u]
    rw [(jucIdealNetPort 1).replyDecoder.decode_enc]
  dsimp only [sigEchoExtractWord] at hex
  rw [hnorm, (jucIdealNetPort 1).replyDecoder.decode_enc] at hex
  dsimp only at hex
  change sig.length ≤ u.length
  split_ifs at hex with htake
  · rw [← hex, List.length_drop]
    omega
  · rw [← hex]
    dsimp only [u, jucIdealNetPort, WordPort.sum]
    simp

private theorem sigEcho_runFrom_succ (κ n : ℕ) (b : Bool) :
    Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg (n + 1)) b =
      (Machine.liftRightProgram _ (sigEchoStep b) >>= fun res =>
        Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg n) res.2) := by
  dsimp only [liftAdversary, Machine.liftRight, sigEchoSim, echoIterProg]
  rw [OracleComp.iterate_succ_bind]
  simp only [bind_assoc, pure_bind]
  rw [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
  rfl

private theorem sigEcho_runFrom_false (κ n : ℕ) :
    Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg (n + 1)) false = (do
      let _ ← ProbOracleComp.query (.inr (.inl (0, ⟨0, .keyGen⟩)))
      let _ ← ProbOracleComp.query (.inr (.inr ⟨0, .deliverKeyGen [true]⟩))
      let _ ← ProbOracleComp.query (.inr (.inl (0, ⟨0, .sign [false]⟩)))
      let _ ← ProbOracleComp.query (.inr (.inr ⟨0, .deliverSign [true]⟩))
      (Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg n) true)) := by
  rw [sigEcho_runFrom_succ]
  simp only [sigEchoStep, Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_bind,
    Machine.liftRightProgram_query, Machine.liftRightProgram_pure, bind_assoc, pure_bind]

private theorem sigEcho_runFrom_true (κ n : ℕ) :
    Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg (n + 1)) true = (do
      let sr ← ProbOracleComp.query (.inr (.inl (0, ⟨0, .pollSign⟩)))
      let sig := match sr with | .inl (some (.signature s)) => s | _ => [true]
      let _ ← ProbOracleComp.query (.inr (.inl (0, ⟨0, .sign [false]⟩)))
      let _ ← ProbOracleComp.query (.inr (.inr ⟨0, .deliverSign (sig ++ sig)⟩))
      (Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg n) true)) := by
  rw [sigEcho_runFrom_succ]
  simp only [sigEchoStep, ↓reduceIte, Machine.liftRightProgram_bind,
    Machine.liftRightProgram_query, Machine.liftRightProgram_pure, bind_assoc, pure_bind]
  rfl

private theorem sigEcho_repliesFitOn_pow {κ b L n k : ℕ}
    {s : MultiSessionState 2 (Fin 1) SigState} (hs : EchoProtoInv k s)
    (hfit : RepliesFitOn
      (corruptRouter ({0} : Finset (Fin 2)) ((fsig.multiSession (Fin 1)).toProtocol κ {0}))
      WordInterface.empty (WordInterface.exec (jucPartyPort 1) (jucIdealNetPort 1)) b L
      (fun q => q.1.elim)
      (Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg (n + 1)) true)
      s PUnit.unit) :
    2 ^ n * k ≤ L := by
  induction n generalizing k s with
  | zero =>
    rw [sigEcho_runFrom_true] at hfit
    obtain ⟨sig, s₁, s₂, s₃, hk, h1, _, _, _⟩ := jucFsig_double_steps hs
    obtain ⟨hlen, _⟩ := repliesFitOn_query_bind_step h1 hfit
    rw [pow_zero, one_mul]
    exact (hk.trans (sigEcho_execReply_length sig)).trans hlen
  | succ n ih =>
    rw [sigEcho_runFrom_true] at hfit
    obtain ⟨sig, s₁, s₂, s₃, hk, h1, h2, h3, hs₃⟩ := jucFsig_double_steps hs
    obtain ⟨_, hfit1⟩ := repliesFitOn_query_bind_step h1 hfit
    obtain ⟨_, hfit2⟩ := repliesFitOn_query_bind_step h2 hfit1
    obtain ⟨_, hfit3⟩ := repliesFitOn_query_bind_step h3 hfit2
    have hpow := ih hs₃ hfit3
    rw [pow_succ', mul_assoc, mul_left_comm 2 (2 ^ n) k]
    exact hpow

private theorem exists_mul_add_one_pow_lt_two_pow (c d : ℕ) :
    ∃ κ : ℕ, c * (κ + 1) ^ d < 2 ^ κ := by
  let t : ℕ := c + (d + 2) ^ d + 1
  have h1 : (d + 2) * t + 1 ≤ (d + 2) * (t + 1) := by nlinarith
  have hmul : c * (d + 2) ^ d ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
  have h3 : c * (d + 2) ^ d < (t + 1) ^ 2 := by nlinarith
  refine ⟨(d + 2) * t, ?_⟩
  calc c * ((d + 2) * t + 1) ^ d
      ≤ c * ((d + 2) * (t + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
    _ = (c * (d + 2) ^ d) * (t + 1) ^ d := by rw [Nat.mul_pow, mul_assoc]
    _ < (t + 1) ^ 2 * (t + 1) ^ d := Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by omega))
    _ = (t + 1) ^ (d + 2) := by rw [← Nat.pow_add, Nat.add_comm 2 d]
    _ ≤ (2 ^ t) ^ (d + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self (d + 2)
    _ = 2 ^ ((d + 2) * t) := by rw [← pow_mul, mul_comm]

private theorem sigEcho_not_in_jucSigExecCutTarget :
    ¬ (jucSigExecCutTarget 1 unitPort).tester sigEchoSim {0} sigEchoEnv := by
  intro h
  obtain ⟨cap, hcap, hreach⟩ := h.2
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκ⟩ := exists_mul_add_one_pow_lt_two_pow c d
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  let s₀ : MultiSessionState 2 (Fin 1) SigState :=
    { secParam := κ, corrupted := {0}, sessions := fun _ => none }
  have hs₀ : s₀ ∈ (corruptRouter ({0} : Finset (Fin 2))
      ((fsig.multiSession (Fin 1)).toProtocol κ {0})).init.eval.support := by
    simp only [corruptRouter, IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fsig,
      ProbComp.eval_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hfit0 : RepliesFitOn
      (corruptRouter ({0} : Finset (Fin 2)) ((fsig.multiSession (Fin 1)).toProtocol κ {0}))
      WordInterface.empty (WordInterface.exec (jucPartyPort 1) (jucIdealNetPort 1))
      0 (cap ⟨κ, 0, []⟩) (fun q => q.1.elim)
      (Prod.fst <$> (liftAdversary (sigEchoSim κ {0})).runFrom (echoIterProg (κ + 2)) false)
      s₀ PUnit.unit := by
    simpa only [absorbAdversary, Machine.link, sigEchoEnv, echoIterProg, liftAdversary,
      Machine.liftRight, sigEchoSim, ProbOracleComp.sample_pure, pure_bind] using
      hreach ⟨κ, 0, []⟩ PUnit (fun q => q.1.elim) PUnit.unit s₀ hs₀
  rw [sigEcho_runFrom_false] at hfit0
  obtain ⟨s₁, s₂, s₃, s₄, hi1, hi2, hi3, hi4, hs₄⟩ := jucFsig_init_steps κ
  obtain ⟨_, hfit1⟩ := repliesFitOn_query_bind_step hi1 hfit0
  obtain ⟨_, hfit2⟩ := repliesFitOn_query_bind_step hi2 hfit1
  obtain ⟨_, hfit3⟩ := repliesFitOn_query_bind_step hi3 hfit2
  obtain ⟨_, hfit4⟩ := repliesFitOn_query_bind_step hi4 hfit3
  have hpow := sigEcho_repliesFitOn_pow hs₄ hfit4
  omega

/-- `#10521` separation: `sigEchoSim` is eligible and `sigEchoEnv` is an admitted strict-PPT test
under uncapped `jucSigTarget` (`Profile.all`), yet rejected by `jucSigExecCutTarget`
(`Profile.execCut`). -/
example :
    (jucSigTarget 1 Unit Unit).Eligible unitPort sigEchoSim ∧
    (jucSigTarget 1 Unit Unit).Tests (jucPartyPort 1) unitPort sigEchoSim {0} sigEchoEnv ∧
    ¬ (jucSigExecCutTarget 1 unitPort).Tests (jucPartyPort 1) unitPort sigEchoSim {0}
      sigEchoEnv :=
  ⟨⟨sigEchoSim_isPPT, trivial⟩, ⟨sigEchoEnv_isPPT, trivial⟩,
    fun h => sigEcho_not_in_jucSigExecCutTarget h.2⟩

end Cslib.Crypto.Protocols.UC.JointStateSignaturePPTTests

end
