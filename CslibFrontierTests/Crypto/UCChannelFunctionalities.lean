/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingRealize
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# UC channel functionalities and PPT tests
-/

/-! ## Tests for the channel and key exchange functionalities and the kernel lemma -/

section

namespace Cslib.Crypto.Protocols.UC.ChannelFunctionalitiesTests

variable (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) (κ : ℕ)
  (w w' m m' k k' : List Bool)

/-! ### The authenticated channel -/

/-- The first valid word is recorded. -/
example : ((fauth fun _ _ => true).onInput 0 (.send w)).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- A word outside the domain is ignored. -/
example : ((fauth fun _ _ => false).onInput 0 (.send w)).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ } : AuthState)) := rfl

/-- A second submission is ignored, whatever the domain. -/
example : ((fauth dom).onInput 0 (.send w')).run
      ({ secParam := κ, slot := { msg := some w } } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- A release before a submission does nothing. -/
example : ((fauth dom).onBackdoor .release).run ({ secParam := κ } : AuthState) =
    pure (none, ({ secParam := κ } : AuthState)) := rfl

/-- The receiver reads nothing before the release. -/
example : ((fauth dom).onInput 1 .recv).run
      ({ secParam := κ, slot := { msg := some w } } : AuthState) =
    pure (none, ({ secParam := κ, slot := { msg := some w } } : AuthState)) := rfl

/-- After the release the receiver reads the recorded word. -/
example : ((fauth dom).onInput 1 .recv).run
      ({ secParam := κ, slot := { msg := some w, released := true } } : AuthState) =
    pure (some w,
      ({ secParam := κ, slot := { msg := some w, released := true } } : AuthState)) := rfl

/-! ### Secure message transmission -/

/-- A second submission is ignored, whatever the domain. -/
example : ((fsmt dom).onInput 0 (.send m')).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m } : SmtState)) := rfl

/-- A delivery before a submission does nothing. -/
example : ((fsmt dom).onBackdoor .deliver).run ({ secParam := κ } : SmtState) =
    pure (({ submitted := false, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ } : SmtState)) := rfl

/-- Before the transmission is armed, an activation of the sender does not make the message
live. -/
example : ((fsmt dom).onInput 0 .recv).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m } : SmtState)) := rfl

/-- Arming alone does not make the message live. -/
example : ((fsmt dom).onBackdoor .arm).run ({ secParam := κ, msg := some m } : SmtState) =
    pure (({ submitted := true, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, armed := true } : SmtState)) := rfl

/-- The message becomes live at the next activation of the sender after arming. -/
example : ((fsmt dom).onInput 0 .recv).run
      ({ secParam := κ, msg := some m, armed := true } : SmtState) =
    pure (none, ({ secParam := κ, msg := some m, armed := true, live := true } : SmtState)) :=
  rfl

/-- A message that is not live is not delivered. -/
example : ((fsmt dom).onBackdoor .deliver).run
      ({ secParam := κ, msg := some m, armed := true } : SmtState) =
    pure (({ submitted := true, live := false, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, armed := true } : SmtState)) := rfl

/-- The receiver reads nothing before the delivery. -/
example : ((fsmt dom).onInput 1 .recv).run
      ({ secParam := κ, msg := some m, live := true } : SmtState) =
    pure (none,
      ({ secParam := κ, msg := some m, live := true, receiverActive := true } : SmtState)) :=
  rfl

/-- A live message is delivered. -/
example : ((fsmt dom).onBackdoor .deliver).run
      ({ secParam := κ, msg := some m, live := true } : SmtState) =
    pure (({ submitted := true, live := true, receiverActive := false } : SmtStatus),
      ({ secParam := κ, msg := some m, live := true, delivered := true } : SmtState)) := rfl

/-- After the delivery the receiver reads the message. -/
example : ((fsmt dom).onInput 1 .recv).run
      ({ secParam := κ, msg := some m, delivered := true } : SmtState) =
    pure (some m,
      ({ secParam := κ, msg := some m, receiverActive := true, delivered := true } :
        SmtState)) := rfl

/-! ### Key exchange -/

/-- With no corrupted party the key is drawn from `keyGen κ` when the functionality starts. -/
example : (fke keyGen dom).init κ ∅ =
    (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$>
      keyGen κ := by
  simp [fke]

/-- With a corrupted party no key is drawn. -/
example : (fke keyGen dom).init κ {0} =
    pure ({ secParam := κ, external := true, key := none } : KeState) := by
  simp [fke]

/-- With no corrupted party, `setKey` is ignored. -/
example : ((fke keyGen dom).onBackdoor (.setKey k')).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure ((false, false), ({ secParam := κ, external := false, key := some k } : KeState)) :=
  rfl

/-- With a corrupted party, `deliver` has no effect before the key is chosen. -/
example (i : Fin 2) : ((fke keyGen dom).onBackdoor (.deliver i)).run
      ({ secParam := κ, external := true, key := none } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := none } : KeState)) := rfl

/-- With a corrupted party, the first `setKey` in the key domain fixes the key. -/
example : ((fke keyGen fun _ _ => true).onBackdoor (.setKey k)).run
      ({ secParam := κ, external := true, key := none } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := some k } : KeState)) :=
  rfl

/-- A second `setKey` is ignored, whatever the domain. -/
example : ((fke keyGen dom).onBackdoor (.setKey k')).run
      ({ secParam := κ, external := true, key := some k } : KeState) =
    pure ((false, false), ({ secParam := κ, external := true, key := some k } : KeState)) :=
  rfl

/-- A party activated before its `deliver` gets no key, and its request is recorded. -/
example : ((fke keyGen dom).onInput 0 ()).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure (none,
      ({ secParam := κ, external := false, key := some k, req0 := true } : KeState)) := rfl

/-- The query `deliver 0` lets party `0` obtain the key. -/
example : ((fke keyGen dom).onBackdoor (.deliver 0)).run
      ({ secParam := κ, external := false, key := some k } : KeState) =
    pure ((false, false),
      ({ secParam := κ, external := false, key := some k, out0 := true } : KeState)) := rfl

/-- After `deliver 0`, party `0` obtains the key at its next activation. -/
example : ((fke keyGen dom).onInput 0 ()).run
      ({ secParam := κ, external := false, key := some k, out0 := true } : KeState) =
    pure (some k,
      ({ secParam := κ, external := false, key := some k, req0 := true, out0 := true } :
        KeState)) := rfl

/-! ### The kernel lemma on a coin drawn early and a coin drawn late -/

noncomputable section

/-- A machine that draws its coin when it starts and returns it at every call. -/
def eagerCoin (coin : ProbComp Bool) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := coin
  handle _ b := pure (b, b)

/-- A machine that draws its coin at the first call and returns it at every call. -/
def lazyCoin (coin : ProbComp Bool) : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Option Bool
  init := pure none
  handle _ s :=
    match s with
    | some b => pure (b, some b)
    | none => do
      let b ← ProbOracleComp.sample coin
      pure (b, some b)

/-- The kernel from the late coin to the early one: a drawn coin is kept, and a coin not yet
drawn has the law of a fresh draw. -/
def coinKernel (coin : ProbComp Bool) : Option Bool → PMF Bool
  | some b => PMF.pure b
  | none => coin.eval

end

/-- Reading the kernel at a state in which the coin `c` is drawn returns `c`. -/
theorem pure_bind_coinKernel (coin : ProbComp Bool) (c : Bool) :
    ((PMF.pure (c, some c)).bind fun y : Bool × Option Bool =>
        (coinKernel coin y.2).map fun b => (y.1, b)) = PMF.pure (c, c) :=
  (PMF.pure_bind _ _).trans (PMF.pure_map _ _)

/-- The kernel commutes with the activation of the two machines. -/
theorem coinKernel_step (coin : ProbComp Bool) (q : Unit) (s : Option Bool) :
    (coinKernel coin s).bind
        (fun b => Machine.closeEval (((eagerCoin coin).handle q).run b)) =
      (Machine.closeEval (((lazyCoin coin).handle q).run s)).bind
        fun y => (coinKernel coin y.2).map fun b => (y.1, b) := by
  cases s with
  | none =>
    change coin.eval.bind (fun b => PMF.pure (b, b)) =
      (Machine.closeEval (ProbOracleComp.sample coin >>= fun b => pure (b, some b))).bind
        fun y => (coinKernel coin y.2).map fun b => (y.1, b)
    rw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.bind_bind]
    exact congrArg (PMF.bind coin.eval) (funext fun c => (pure_bind_coinKernel coin c).symm)
  | some c =>
    change (PMF.pure c).bind (fun b => PMF.pure (b, b)) =
      (PMF.pure (c, some c)).bind fun y => (coinKernel coin y.2).map fun b => (y.1, b)
    exact (PMF.pure_bind _ _).trans (pure_bind_coinKernel coin c).symm

/-- The two machines give every program the same outcome distribution, by the kernel
criterion. No relation between single states shows this: before its first call the late
machine holds no coin. -/
example (coin : ProbComp Bool) {α : Type} (program : ProbOracleComp (fun _ : Unit => Bool) α) :
    ((eagerCoin coin).run program).eval = ((lazyCoin coin).run program).eval := by
  refine Machine.eval_run_eq_of_kernel (eagerCoin coin) (lazyCoin coin) (fun _ => True)
    (coinKernel coin) (fun q s _ => coinKernel_step coin q s) (fun _ _ _ _ _ => trivial) ?_
    (fun _ _ => trivial) program
  change coin.eval = (PMF.pure none).bind (coinKernel coin)
  exact (PMF.pure_bind none (coinKernel coin)).symm

end Cslib.Crypto.Protocols.UC.ChannelFunctionalitiesTests

end

/-!
## Behavioral, codec, and efficiency tests for `fauth` (`Channel/Ports`, `Channel/PPT`)

Strict `module`-mode client exercising `fauth`, `authIn`, `authBack`, `encAuthSlot`,
`encAuthState`, and `fauth_isPPT` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/`) on
the bounded-length message domain `fun κ w => decide (w.length ≤ κ)`:
* initialization of `fauth` into `AuthState`, valid submission by party `0`, adversary `leak`,
  pre-release `recv` returning `none`, post-release `recv` returning the recorded word;
* empty-slot `release` being a no-op (and not exposing a subsequent submission), first-write-wins
  immutability (ignoring a second submission), wrong-party immunity (party `1` cannot send;
  party `0` cannot receive), and out-of-domain rejection;
* concrete `authIn` and `authBack` wire-encoding round-trips;
* `encAuthSlot` / `encAuthState` wire-layout preservation and total decoder round-trips;
* concrete non-vacuity of `fauth_isPPT` on a polytime domain.
-/

namespace CslibFrontierTests.Crypto.UCChannelPPT

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- End-to-end initialization, empty-slot release no-op, honest send, adversary leak,
pre/post-release receive, first-write-wins immutability, wrong-party immunity, and out-of-domain
rejection at `κ = 2`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let s0 : AuthState := { secParam := 2 }
    let sRel0 := (AuthState.backdoor .release s0).2
    let s1 := (AuthState.input lenDom 0 (.send [true]) s0).2
    let s2 := (AuthState.backdoor .release s1).2
    ((fauth lenDom).toProtocol 2 ∅).init = pure s0 ∧
      sRel0 = s0 ∧
      (AuthState.input lenDom 1 .recv
        (AuthState.input lenDom 0 (.send [true]) sRel0).2).1 = none ∧
      s1 = { secParam := 2, slot := { msg := some [true] } } ∧
      (AuthState.backdoor .leak s1).1 = some [true] ∧
      (AuthState.input lenDom 1 .recv s1).1 = none ∧
      (AuthState.input lenDom 1 .recv s2).1 = some [true] ∧
      (AuthState.input lenDom 0 .recv s2).1 = none ∧
      (AuthState.input lenDom 0 (.send [false]) s1).2 = s1 ∧
      (AuthState.input lenDom 1 (.send [false]) s0).2 = s0 ∧
      (AuthState.input lenDom 0 (.send [true, true, true]) s0).2 = s0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wire-encoding layout and total-decoder round-trips on `authIn` and `authBack`. -/
example :
    authIn.query .recv = [] ∧
      authIn.query (.send [true, false]) = [true, true, false] ∧
      authIn.queryDecoder.decode [true, true, false] = .send [true, false] ∧
      authBack.query .leak = [false] ∧
      authBack.query .release = [true] ∧
      authBack.queryDecoder.decode [true] = .release :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared `encAuthSlot` and `encAuthState` preserve the framed tuple layout
`(unary secParam, (option bits msg, bool released))` and round-trip via their total decoders. -/
example :
    let slot : AuthSlot := { msg := some [true, false], released := true }
    let st : AuthState := { secParam := 2, slot := slot }
    encAuthSlot slot = encProd (encSilentOption encBits) encBool (some [true, false], true) ∧
      encAuthState st = encProd encUnary (encProd (encSilentOption encBits) encBool)
        (2, (some [true, false], true)) ∧
      authSlotDecoder.decode (encAuthSlot slot) = slot ∧
      authStateDecoder.decode (encAuthState st) = st :=
  ⟨rfl, rfl, authSlotDecoder.decode_enc _, authStateDecoder.decode_enc _⟩

/-- Concrete non-vacuity of `fauth_isPPT` on bounded-length messages. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    (fauth lenDom).IsPPT (WordPort.party authIn) authBack :=
  fauth_isPPT (ComputableInPolyTime.unary_le' (by polytime) (by polytime))

end CslibFrontierTests.Crypto.UCChannelPPT

/-!
## Concrete channel security separations and `mapSmtEnv` non-triviality (`ChannelConcrete`)
-/

namespace CslibFrontierTests.Crypto.UCChannelConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def exactLenDom : ℕ → List Bool → Bool := fun κ w => w.length == κ

private def flipBits : List Bool → List Bool := List.map Bool.not

private def smtHonestDeliverEnv :
    Environment 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send [true, false])
    let _ ← queryAdv (.inr SmtBackdoor.arm)
    let _ ← queryParty 0 .recv
    let _ ← queryAdv (.inr SmtBackdoor.deliver)
    let got ← queryParty 1 .recv
    return got == some [true, false]

/-- Under ordinary `import` (unfolding `@[expose] def mapSmtEnv`), transforming sender inputs via
`flipBits` with non-inverse decoding `_root_.id` shifts an honest `fsmt` run from `PMF.pure true`
to `PMF.pure false` (`≠`), whereas pairing `flipBits` with its left-inverse restores
`PMF.pure true`. -/
private theorem test_fsmt_mapSmtEnv_nontrivial_and_invariant :
    (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits _root_.id smtHonestDeliverEnv) 2 []).eval = PMF.pure false ∧
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        smtHonestDeliverEnv 2 []).eval = PMF.pure true ∧
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits flipBits smtHonestDeliverEnv) 2 []).eval = PMF.pure true ∧
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits _root_.id smtHonestDeliverEnv) 2 []).eval ≠
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        smtHonestDeliverEnv 2 []).eval := by
  have horig :
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        smtHonestDeliverEnv 2 []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [smtHonestDeliverEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsmt, SmtState.input, SmtState.backdoor, exactLenDom,
      Finset.notMem_empty, ↓reduceIte, StateT.run]
  have hflip :
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits _root_.id smtHonestDeliverEnv) 2 []).eval = PMF.pure false := by
    have hinter :
        mapSmtEnv flipBits _root_.id smtHonestDeliverEnv 2 [] =
          (do
            let _ ← queryParty 0 (.send (flipBits [true, false]))
            let _ ← queryAdv (.inr SmtBackdoor.arm)
            let _ ← queryParty 0 .recv
            let _ ← queryAdv (.inr SmtBackdoor.deliver)
            let got ← queryParty 1 .recv
            return got == some [true, false]) := by
      simp [mapSmtEnv, smtHonestDeliverEnv, queryParty, queryAdv, mapChannelQuery]
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl, hinter]
    uc_norm [queryParty, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fsmt,
      SmtState.input, SmtState.backdoor, exactLenDom, flipBits, Finset.notMem_empty, ↓reduceIte,
      StateT.run]
  have hinv :
      (exec (fsmt exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapSmtEnv flipBits flipBits smtHonestDeliverEnv) 2 []).eval = PMF.pure true := by
    rw [exec_fsmt_mapSmtEnv_eq exactLenDom flipBits flipBits _ ∅ (Finset.notMem_empty 0)
      (Finset.notMem_empty 1) smtHonestDeliverEnv 2 []
      (fun w => by simp [exactLenDom, flipBits])
      (fun w _ => by simp [flipBits, Function.comp_def]), horig]
  refine ⟨hflip, horig, hinv, ?_⟩
  rw [hflip, horig]
  intro h
  have hfalse := congrArg (fun p : PMF Bool => p false) h
  simp at hfalse

private theorem test_fauth_confidentiality_not_within_two :
    ¬ Game.IndistinguishableWithin
      (fun Z κ => (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapAuthEnv flipBits flipBits Z) κ []).eval)
      (fun Z κ => (exec (fauth exactLenDom).toProtocol (dummyAdversary 2 _ _) ∅ Z κ []).eval)
      (fun κ q Z => Game.WithinQueries κ q Z) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 2 2 (authLeakAttack [true, false])
    (authLeakAttack_isQueryBounded [true, false] 2 []) ?_
  rw [advantage_authLeakAttack_eq_one exactLenDom flipBits flipBits [true, false] 2 []
    (by simp [exactLenDom]) (by decide)]
  norm_num

private theorem test_spoofableAuth_not_within_two :
    ¬ Game.SuccWithin
      (fun Z κ => channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none)
        (dummyAdversary 2 _ _) ∅ Z κ [])
      (fun κ q Z => Game.WithinQueries κ q Z) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 2 2 authSpoofAttack (authSpoofAttack_isQueryBounded 2 []) ?_
  refine lt_of_lt_of_eq (by norm_num) (succProbability_authSpoofAttack_eq_one 2 []).symm

/-- External `module` unfolding of both `authLeakAttack` and `authSpoofAttack`. -/
example (w₀ : List Bool) (κ : ℕ) (z : List Bool) :
    authLeakAttack w₀ κ z = (do
      let _ ← queryParty 0 (.send w₀)
      let leaked ← queryAdv (.inr AuthBackdoor.leak)
      return match leaked with
        | .inr (some w) => decide (w = w₀)
        | _ => false) ∧
    authSpoofAttack κ z = (do
      let _ ← queryAdv (.inr (SpoofBackdoor.inject [true]))
      let _ ← queryParty 1 .recv
      return true) := by
  refine ⟨?_, rfl⟩
  unfold authLeakAttack
  congr 1

end CslibFrontierTests.Crypto.UCChannelConcrete

/-! ## Tests for `fSyncNet`, `syncSigProtocol`, `syncSigSim`, and their strict-PPT certificates -/

namespace CslibFrontierTests.Crypto.UCSyncSig

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM Probability
open scoped NNReal

/-- Computable, length-growing (deliberately forgeable) `WordSignatureScheme` witness:
`pk = sk = true :: encUnary κ`, `sign sk m = sk ++ m`, `verify pk m sig = decide (sig = pk ++ m)`.
It rejects malformed signatures while admitting a concrete bad-event forgery witness. -/
private def tagWordSig : WordSignatureScheme where
  keyGen κ := pure (true :: encUnary κ, true :: encUnary κ)
  sign sk msg := pure (sk ++ msg)
  verify pk msg sig := decide (sig = pk ++ msg)
  keyGen_ppt :=
    let hu : ComputableInPolyTime (fun κ : ℕ => encUnary κ) encUnary encBits := .of_eq fun _ => rfl
    (show ComputableInPolyTime (fun κ : ℕ => (true :: encUnary κ, true :: encUnary κ))
      encUnary (encProd encBits encBits) by
        have _ := hu
        polytime).isPPTOn
  sign_ppt :=
    (show ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encProd encBits encBits) encBits by polytime).isPPTOn
  verify_polyTime := by polytime
  verify_sign _ pk sk hk msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hk hsig
    simp [hk.1, hk.2, hsig]

private def corrupt12 : Finset (Fin 3) := {1, 2}

private def pk0 : List Bool := [true]
private def pk1 : List Bool := [false, true]
private def pk2 : List Bool := [false, false]

private def keys12 : Fin 3 → SyncSigKeyPair
  | 0 => ⟨pk0, pk0⟩
  | 1 => ⟨[], []⟩
  | 2 => ⟨[], []⟩

private def sc0 : SyncSignedChain 3 := ⟨[true], [⟨0, pk0 ++ [true]⟩]⟩
private def badPkt : SyncSignedChain 3 := ⟨[false, true], [⟨0, [false]⟩]⟩
private def forgedPkt : SyncSignedChain 3 := ⟨[false, true], [⟨0, pk0 ++ [false, true]⟩]⟩

private theorem tag_signRoundBatch_zero (pks : Fin 3 → Option (List Bool))
    (prev : Finset (SyncSignedChain 3)) :
    signRoundBatch tagWordSig 0 0 pk0 0 pks prev {⟨[true], [0]⟩} = pure {sc0} := by
  have hvc : validSendChains tagWordSig 0 0 0 pks prev {⟨[true], [0]⟩} = {⟨[true], [0]⟩} := by
    simp [validSendChains, Finset.filter_singleton, canSendFrom]
  simp only [signRoundBatch, signRoundBatchM, validSendList, hvc, sortedFinsetList_singleton]
  simp [tagWordSig, assembleSignedBatch, extendSignedChain, sc0]

/-- Round-`0` PKI (rushing `publishKey`, rogue-key copy, first-write-wins, post-round-`0` freeze),
empty-corruption `inject` rejection, and zero call budget for `fSyncNet` at `n = 3, rounds = 3`. -/
private theorem test_syncNet_pki_and_empty_inject :
    let s0 : SyncNetState 3 (SyncSignedChain 3) := { corrupt := corrupt12 }
    let s1 := s0.registerKey 0 pk0
    let s2 := s1.registerKey 1 pk0
    let s3 := s2.registerKey 1 pk1
    let s4 := (s3.onBackdoor 3 (.inject 0 badPkt)).2
    let sPos : SyncNetState 3 (SyncSignedChain 3) := { s4 with currentRound := 1 }
    s3.pks 0 = some pk0 ∧ s3.pks 1 = some pk0 ∧ s4.pks 2 = none ∧
      (sPos.onInput 3 2 (.registerKey pk2)).2.pks 2 = none ∧
      ({ corrupt := ∅ } : SyncNetState 3 (SyncSignedChain 3)).onBackdoor 3 (.inject 0 badPkt) =
        (.injected false, { corrupt := ∅ }) ∧
      (fSyncNet 3 3 (SyncSignedChain 3)).toProtocol.PolyBounded 0 := by
  intro s0 s1 s2 s3 s4 sPos
  have h0 : s1.pks 0 = some pk0 := by simp [s1, s0, SyncNetState.registerKey]
  have h1 : s2.pks 1 = some pk0 := by simp [s2, s1, s0, SyncNetState.registerKey]
  have h2 : s3.pks 2 = none := by simp [s3, s2, s1, s0, SyncNetState.registerKey]
  refine ⟨s2.registerKey_pks_mono 1 0 pk1 pk0 (s1.registerKey_pks_mono 1 0 pk0 pk0 h0),
    s2.registerKey_pks_mono 1 1 pk1 pk0 h1, ?_, ?_,
    SyncNetState.onBackdoor_inject_empty 3 0 badPkt rfl,
    fSyncNet_polyBounded 3 3 (SyncSignedChain 3)⟩
  · rw [show s4.pks = s3.pks from s3.onBackdoor_pks 3 (.inject 0 badPkt), h2]
  · rw [SyncNetState.onInput_pks_of_pos 3 2 (.registerKey pk2) (s := sPos) (by decide)]
    exact (congrFun (s3.onBackdoor_pks 3 (.inject 0 badPkt)) 2).trans h2

/-- Dishonest-majority (`n = 3, sender = 0, rounds = 3, C = {1, 2}`) step trace: corrupt outer
party port is silent, honest `0` signs and registers `pk0`, `fSyncNet` accepts a malformed
injection, and honest `0`'s round-`1` `readInbox` keeps `sc0` while rejecting `badPkt`. Also
exhibits the bad-event forgery witness `forgedPkt` separating `tagWordSig` from ideal `isValid`. -/
private theorem test_syncSig_dishonest_majority_trace :
    let st0 : SyncSigProtoState 3 := (keys12, { corrupt := corrupt12 })
    let ch0 : SyncSigChain 3 (List Bool) := ⟨[true], [0]⟩
    let net1 := (st0.2.registerKey 0 pk0).onInput 3 0 (.sendRound 0 {sc0})
    let inj := net1.2.onBackdoor 3 (.inject 0 badPkt)
    let adv := inj.2.onBackdoor 3 .advanceRound
    ((syncSigProtocol tagWordSig 3 0 3 0 corrupt12).handle (.inl (1, .readInbox))).run st0 =
      pure (none, st0) ∧
    syncSigProtocolStep tagWordSig 0 3 corrupt12 (.inl (0, .sendRound 0 {ch0})) st0 =
      pure (some .ack, (keys12, net1.2)) ∧
    inj.1 = .injected true ∧
    adv.1 = .advanced true ∧
    syncSigProtocolStep tagWordSig 0 3 corrupt12 (.inl (0, .readInbox)) (keys12, adv.2) =
      pure (some (.inbox 1 {ch0}), (keys12, adv.2)) ∧
    forgedPkt.verify tagWordSig 0 adv.2.pks 0 = true ∧
    forgedPkt.toChain.isValid 0 corrupt12 (fun _ => {[true]}) 0 = false := by
  intro st0 ch0 net1 inj adv
  have h0C : (0 : Fin 3) ∉ corrupt12 := by decide
  have h1C : (1 : Fin 3) ∈ corrupt12 := by decide
  have hne : corrupt12.Nonempty := ⟨1, h1C⟩
  have hnet1 : net1.2 = { (st0.2.registerKey 0 pk0) with
      ready := Function.update (st0.2.registerKey 0 pk0).ready 0 true
      outbox := Function.update (st0.2.registerKey 0 pk0).outbox 0 {sc0} } := by
    simp [net1, st0, SyncNetState.onInput, h0C]
  have hinj : inj = (.injected true,
      { net1.2 with injected := Function.update net1.2.injected 0 {badPkt} }) := by
    simp [inj, hnet1, st0, SyncNetState.onBackdoor, SyncNetState.registerKey, hne]
  have hall : ∀ i : Fin 3, i ∉ inj.2.corrupt → inj.2.ready i = true := by
    intro i hi
    fin_cases i
    · simp [hinj, hnet1]
    · exact absurd (by decide : (1 : Fin 3) ∈ corrupt12) (by simpa [hinj, hnet1, st0] using hi)
    · exact absurd (by decide : (2 : Fin 3) ∈ corrupt12) (by simpa [hinj, hnet1, st0] using hi)
  have hadv : adv = (.advanced true, { inj.2 with
      currentRound := 1
      ready := fun _ => false
      outbox := fun _ => ∅
      injected := fun _ => ∅
      prevHonest := honestOutboxPkts corrupt12 inj.2.outbox
      prevInjected := inj.2.injected }) := by
    dsimp only [adv, SyncNetState.onBackdoor]
    rw [ite_eq_left ⟨by simp [hinj, hnet1, st0], hall⟩]
    simp [hinj, hnet1, st0]
  have hpks0 : adv.2.pks 0 = some pk0 := by
    simp [hadv, hinj, hnet1, st0, SyncNetState.registerKey]
  have hprev : adv.2.prevInbox 0 = {sc0, badPkt} := by
    have hho : honestOutboxPkts corrupt12 inj.2.outbox = {sc0} := by
      have hf : (Finset.univ.filter fun p : Fin 3 => p ∉ corrupt12) = {0} := by decide
      simp [honestOutboxPkts, hf, hinj, hnet1]
    simp only [SyncNetState.prevInbox, hadv, hho]
    simp only [hinj, Function.update_self, Finset.singleton_union]
  have hsc0v : sc0.verify tagWordSig 0 adv.2.pks 0 = true := by
    simp [SyncSignedChain.verify, sc0, hpks0, tagWordSig]
  have hbadv : badPkt.verify tagWordSig 0 adv.2.pks 0 = false := by
    simp [SyncSignedChain.verify, badPkt, hpks0, tagWordSig, pk0]
  have hver : (verifiedInbox tagWordSig 0 adv.2.pks 1 (adv.2.prevInbox 0)).image
      SyncSignedChain.toChain = {ch0} := by
    have hf : verifiedInbox tagWordSig 0 adv.2.pks 1 (adv.2.prevInbox 0) = {sc0} := by
      simp [verifiedInbox, hprev, Finset.filter_insert, Finset.filter_singleton, hsc0v, hbadv]
    rw [hf, Finset.image_singleton]
    rfl
  refine ⟨?_, ?_, congrArg Prod.fst hinj, congrArg Prod.fst hadv, ?_, ?_, ?_⟩
  · rw [syncSigProtocol_handle_eq]
    simp only [syncSigProtocolStep, h1C, ↓reduceIte]
    rfl
  · simp only [syncSigProtocolStep, h0C, ↓reduceIte, st0, ch0, keys12, and_self,
      show (0 : ℕ) < 3 by decide, tag_signRoundBatch_zero, map_pure, net1]
  · simp only [syncSigProtocolStep, h0C, ↓reduceIte, show adv.2.currentRound = 1 by simp [hadv],
      Nat.one_ne_zero, hver]
  · simp [SyncSignedChain.verify, forgedPkt, hpks0, tagWordSig]
  · simp [SyncSigChain.isValid, forgedPkt, SyncSignedChain.toChain, h0C]

/-- Multi-hop `0 → 1 → 2` honest chain signing, `verify_mono` across directory extension,
`verify_iff` rejection of an unregistered cosigner, and `length_assembleSignedBatch_le`. -/
private theorem test_syncSig_multihop_and_batch_bound :
    let pks01 : Fin 3 → Option (List Bool) := ![some pk0, some pk1, none]
    let pks012 : Fin 3 → Option (List Bool) := ![some pk0, some pk1, some pk2]
    let sc01 : SyncSignedChain 3 := ⟨[true], [⟨0, pk0 ++ [true]⟩, ⟨1, pk1 ++ [true]⟩]⟩
    let sc012 : SyncSignedChain 3 :=
      ⟨[true], [⟨0, pk0 ++ [true]⟩, ⟨1, pk1 ++ [true]⟩, ⟨2, pk2 ++ [true]⟩]⟩
    let ch01 : SyncSigChain 3 (List Bool) := ⟨[true], [0, 1]⟩
    let ch012 : SyncSigChain 3 (List Bool) := ⟨[true], [0, 1, 2]⟩
    verifiedInbox tagWordSig 0 pks01 0 {sc0} = ∅ ∧
    signRoundBatch tagWordSig 0 1 pk1 1 pks01 {sc0} {ch01} = pure {sc01} ∧
    signRoundBatch tagWordSig 0 2 pk2 2 pks012 {sc01} {ch012} = pure {sc012} ∧
    sc01.verify tagWordSig 0 pks012 1 = true ∧
    sc012.verify tagWordSig 0 pks01 2 = false ∧
    sc012.verify tagWordSig 0 pks012 2 = true ∧
    (encSignedChainSet 3 {sc01}).length ≤
      (encSignedChainSet 3 {sc0}).length + 33 * (encChainSet 3 {ch01}).length +
        4 * (encChainSet 3 {ch01}).length * 3 := by
  intro pks01 pks012 sc01 sc012 ch01 ch012
  have hv0 : verifiedInbox tagWordSig 0 pks01 1 {sc0} = {sc0} := by
    simp [verifiedInbox, Finset.filter_singleton, SyncSignedChain.verify, sc0, pks01, tagWordSig]
  have hvc1 : validSendChains tagWordSig 0 1 1 pks01 {sc0} {ch01} = {ch01} := by
    simp only [validSendChains, hv0]
    simp [Finset.filter_singleton, canSendFrom, ch01, sc0, SyncSignedChain.toChain]
  have hsc01v : sc01.verify tagWordSig 0 pks01 1 = true := by
    simp [SyncSignedChain.verify, sc01, pks01, tagWordSig]
  have hmono : ∀ j pk, pks01 j = some pk → pks012 j = some pk := by
    intro j pk h
    fin_cases j <;> simp_all [pks01, pks012]
  have hsc01v' := SyncSignedChain.verify_mono hmono hsc01v
  have hv1 : verifiedInbox tagWordSig 0 pks012 2 {sc01} = {sc01} := by
    simp [verifiedInbox, Finset.filter_singleton, hsc01v']
  have hvc2 : validSendChains tagWordSig 0 2 2 pks012 {sc01} {ch012} = {ch012} := by
    simp [validSendChains, hv1, Finset.filter_singleton, canSendFrom, ch012, sc01,
      SyncSignedChain.toChain]
  have hpick0 : pickPrefixEntries {sc0} ch01 = sc0.entries := by
    simp [pickPrefixEntries, pickPrefixChain?, sortedFinsetList_singleton, sc0, ch01,
      SyncSignedChain.toChain]
  have hpick1 : pickPrefixEntries {sc01} ch012 = sc01.entries := by
    simp [pickPrefixEntries, pickPrefixChain?, sortedFinsetList_singleton, sc01, ch012,
      SyncSignedChain.toChain]
  have hasm1 : assembleSignedBatch 1 1 {sc0} [ch01] [pk1 ++ [true]] = {sc01} := by
    simp only [assembleSignedBatch, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, extendSignedChain, Nat.one_ne_zero, ↓reduceIte, hpick0]
    simp [sc0, sc01, ch01]
  have hbnd := length_assembleSignedBatch_le tagWordSig 0 1 1 pks01 {sc0} {ch01}
    [pk1 ++ [true]] 3 (by
      simp only [validSendList, hvc1, sortedFinsetList_singleton, List.zip_cons_cons,
        List.zip_nil_right, List.mem_singleton, forall_eq]
      decide)
  simp only [hv0, validSendList, hvc1, sortedFinsetList_singleton, hasm1] at hbnd
  refine ⟨verifiedInbox_zero tagWordSig 0 pks01 {sc0}, ?_, ?_, hsc01v', ?_, ?_, hbnd⟩
  · simp only [signRoundBatch, signRoundBatchM, hv0, validSendList, hvc1,
      sortedFinsetList_singleton, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil]
    simp [tagWordSig, show ch01.msg = [true] from rfl, hasm1]
  · simp only [signRoundBatch, signRoundBatchM, hv1, validSendList, hvc2,
      sortedFinsetList_singleton, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil]
    simp only [tagWordSig, pure_bind, map_pure, assembleSignedBatch, List.zip_cons_cons,
      List.zip_nil_right, List.map_cons, List.map_nil, extendSignedChain,
      show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, hpick1]
    simp [sc01, sc012, ch012]
  · rw [Bool.eq_false_iff, ne_eq, SyncSignedChain.verify_iff]
    rintro ⟨_, _, _, hall⟩
    obtain ⟨_, hpk, _⟩ := hall ⟨2, pk2 ++ [true]⟩ (by simp [sc012])
    simp [pks01] at hpk
  · simp [SyncSignedChain.verify, sc012, pks012, tagWordSig]

/-- `syncSigSim` lazy signing on `inspectParty`, wire-port round-trips, and unconditional strict-PPT
certificates at `n = 3, sender = 0, rounds = 3` and boundary `n = 1, rounds = 0`. -/
private theorem test_syncSig_sim_ports_and_ppt :
    let st0 : SyncSigSimState 3 := { keys := keys12, net := { corrupt := corrupt12 } }
    let ch0 : SyncSigChain 3 (List Bool) := ⟨[true], [0]⟩
    let qInj : SyncSigRealQ 3 := .inr (.inr (.inr (.inject 0 badPkt)))
    let rView : SyncSigRealR 3 := .inr (.inr (.inr (.partyView 0 true {sc0})))
    ProbOracleComp.run
        (((syncSigSim tagWordSig 3 0 3 0 corrupt12).handle
          (.inr (.inr (.inr (.inspectParty 0))))).run st0)
        (fun _ => pure (.inr (.partyView 0 true {ch0}))) =
      pure (rView, st0.cacheOutbox 0 {sc0}) ∧
    (st0.cacheOutbox 0 {sc0}).net.pks 0 = some pk0 ∧
    (syncSigRealNetPort 3).queryDecoder.decode ((syncSigRealNetPort 3).query qInj) = qInj ∧
    (syncSigRealNetPort 3).replyDecoder.decode ((syncSigRealNetPort 3).reply rView) = rView ∧
    (syncSigProtocol tagWordSig 3 0 3).IsPPT (syncSigPartyPort 3) (syncSigFullNetPort 3) ∧
    (syncSigSim tagWordSig 3 0 3).IsPPT (syncSigIdealNetPort 3) (syncSigRealNetPort 3) ∧
    (compSim (syncSigSim tagWordSig 3 0 3)
      (dummyAdversary 3 (SyncSigRealQ 3) (SyncSigRealR 3))).IsPPT
      (syncSigIdealNetPort 3) (syncSigRealNetPort 3) ∧
    (syncSigProtocol tagWordSig 1 0 0).IsPPT (syncSigPartyPort 1) (syncSigFullNetPort 1) := by
  intro st0 ch0 qInj rView
  have h0C : (0 : Fin 3) ∉ corrupt12 := by decide
  refine ⟨?_, by simp [SyncSigSimState.cacheOutbox, st0, keys12, SyncNetState.registerKey],
    (syncSigRealNetPort 3).queryDecoder.decode_enc qInj,
    (syncSigRealNetPort 3).replyDecoder.decode_enc rView,
    syncSigProtocol_isPPT tagWordSig 3 0 3,
    syncSigSim_isPPT tagWordSig 3 0 3,
    isPPT_compSim_syncSigSim tagWordSig 3 0 3
      (steadyAdversaryAdmissible_dummy 3 (syncSigRealNetPort 3)),
    syncSigProtocol_isPPT tagWordSig 1 0 0⟩
  simp only [syncSigSim, StateT.run, h0C, not_false_eq_true, st0, show (0 : ℕ) < 3 by decide,
    and_self, ↓reduceIte, ProbOracleComp.run_bind, queryNet, ProbOracleComp.run_query, pure_bind,
    extractSyncSigPartyView, ProbOracleComp.run_sample, ProbOracleComp.run_pure, keys12, ch0,
    tag_signRoundBatch_zero, rView]

/-- 2-party distinguishing environment witnessing a forgery on the deliberately forgeable scheme
`tagWordSig` at `sender = 0, rounds = 1, C = {1}`: party `0` signs `[true]`, the adversary reads
`pk0` via `inspectKey 0`, injects a chain on unsigned `[false]` tagged with `key κ pk0`, advances
the round, and checks whether party `0` delivers `⟨[false], [0]⟩`. -/
private def forgeTagEnvWith (key : ℕ → List Bool → List Bool) :
    Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) := fun κ _ => do
  let _ ← queryParty 0 (.sendRound 0 {⟨[true], [0]⟩})
  let kr ← queryAdv (.inr (.inr (.inr (.inspectKey 0))))
  let pk := match kr with
    | .inr (.inr (.inr (.key (some k)))) => k
    | _ => []
  let _ ← queryAdv (.inr (.inr (.inr (.inject 0 ⟨[false], [⟨0, key κ pk ++ [false]⟩]⟩))))
  let _ ← queryAdv (.inr (.inr (.inr .advanceRound)))
  let out ← queryParty 0 .readInbox
  return match out with
    | some (.inbox _ cs) => decide (⟨[false], [0]⟩ ∈ cs)
    | _ => false

/-- `forgeTagEnvWith` using the inspected key verbatim. -/
private abbrev forgeTagEnv :
    Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) := forgeTagEnvWith fun _ pk => pk

/-- Concrete `tagWordSig` real-world execution of `forgeTagEnvWith key` accepts the forged chain
with probability `1` whenever `key κ` fixes the honest key `true :: encUnary κ`. -/
private theorem eval_real_forgeTagEnv {key : ℕ → List Bool → List Bool} {κ : ℕ}
    (hkey : key κ (true :: encUnary κ) = true :: encUnary κ) (z : List Bool) :
    (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) {1}
      (forgeTagEnvWith key) κ z).eval = PMF.pure true := by
  let pk : List Bool := true :: encUnary κ
  have hkey' : key κ pk = pk := hkey
  let keys : Fin 2 → SyncSigKeyPair :=
    fun i => if i ∈ ({1} : Finset (Fin 2)) then ⟨[], []⟩ else ⟨pk, pk⟩
  let scT : SyncSignedChain 2 := ⟨[true], [⟨0, pk ++ [true]⟩]⟩
  let scF : SyncSignedChain 2 := ⟨[false], [⟨0, pk ++ [false]⟩]⟩
  have hkeys : (sampleHonestKeys tagWordSig 2 κ {1}).eval = PMF.pure keys := by
    have hpi : sampleHonestKeys tagWordSig 2 κ {1} = OracleComp.pi fun i => pure (keys i) := by
      simp only [sampleHonestKeys, keys]
      congr 1
      funext i
      by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;> simp [hi, tagWordSig, pk]
    rw [hpi, ProbComp.eval_pi_pure]
  have hbatch : ∀ pks prev,
      signRoundBatch tagWordSig 0 0 pk 0 pks prev {⟨[true], [0]⟩} = pure {scT} := by
    intro pks prev
    have hvc : validSendChains tagWordSig 0 0 0 pks prev {⟨[true], [0]⟩} = {⟨[true], [0]⟩} := by
      simp [validSendChains, Finset.filter_singleton, canSendFrom]
    simp only [signRoundBatch, signRoundBatchM, validSendList, hvc, sortedFinsetList_singleton]
    simp [tagWordSig, assembleSignedBatch, extendSignedChain, scT]
  rw [eval_exec_syncSigReal_eq_joint, hkeys, PMF.pure_bind]
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  dsimp only [forgeTagEnvWith, queryParty, queryAdv]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    syncSigRealStep, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigJointInit, h01,
    ↓reduceIte, keys, hbatch, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.pure_map, PMF.pure_bind, SyncNetState.onInput, SyncNetState.onBackdoor,
    SyncNetState.registerKey_corrupt, SyncNetState.registerKey_currentRound,
    SyncNetState.registerKey_ready, routedPure_inr, Nat.zero_lt_one, and_self]
  refine congrArg PMF.pure (decide_eq_true_iff.mpr (Finset.mem_image.mpr ⟨scF, ?_, rfl⟩))
  simp [SyncNetState.prevInbox, verifiedInbox, SyncSignedChain.verify, SyncNetState.registerKey,
    tagWordSig, scF, hkey', show ∀ i : Fin 2, i ∉ ({1} : Finset (Fin 2)) → i = 0 by decide,
    show ({1} : Finset (Fin 2)).Nonempty from ⟨1, Finset.mem_singleton_self 1⟩]

private def ForgeTagNoFalse (s : SyncSigWordState 2) : Prop :=
  s.corrupt = {1} ∧ [false] ∉ s.signed 0 ∧
    (∀ ch ∈ s.outbox 0, ch.msg ∈ s.signed 0) ∧
    (∀ ch ∈ s.prevHonest, ch.msg ∈ s.signed 0 ∨ (0 : Fin 2) ∉ ch.signers) ∧
    (∀ ch ∈ s.prevInjected 0, ch.msg ∈ s.signed 0 ∨ (0 : Fin 2) ∉ ch.signers) ∧
    (∀ ch ∈ s.injected 0, ch.msg ∈ s.signed 0 ∨ (0 : Fin 2) ∉ ch.signers)

private theorem forgeTagNoFalse_idealNet_step (q : SyncSigIdealQ 2)
    (s : (fSyncSigWord 2 0 1).State) (hs : ForgeTagNoFalse s) :
    ∀ y ∈ (idealNetOracle (fSyncSigWord 2 0 1) {1} q s).support, ForgeTagNoFalse y.2 := by
  obtain ⟨hc, hnf, hob, hph, hpi, hinj⟩ := hs
  intro y hy
  rcases q with ⟨i, x⟩ | bq
  · rw [idealNetOracle_inl] at hy
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · rw [ite_eq_left hi] at hy
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      simp only [fSyncSigWord, StateT.run, ProbComp.eval_pure] at hp
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp (show p ∈
        (PMF.pure (SyncSigWordState.onInput 0 1 i x s)).support from hp)
      dsimp only
      cases x with
      | readInbox => simpa [SyncSigWordState.onInput] using ⟨hc, hnf, hob, hph, hpi, hinj⟩
      | sendRound _ _ =>
        simpa [SyncSigWordState.onInput, hc, hi] using ⟨hc, hnf, hob, hph, hpi, hinj⟩
    · rw [ite_eq_right hi] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨hc, hnf, hob, hph, hpi, hinj⟩
  · rw [idealNetOracle_inr] at hy
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    simp only [fSyncSigWord, StateT.run, ProbComp.eval_pure] at hp
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp (show p ∈
      (PMF.pure (SyncSigWordState.onBackdoor 0 1 bq s)).support from hp)
    dsimp only
    cases bq with
    | inspectParty _ => exact ⟨hc, hnf, hob, hph, hpi, hinj⟩
    | inject j ch =>
      dsimp only [SyncSigWordState.onBackdoor]
      split_ifs with hok
      · refine ⟨hc, hnf, hob, hph, hpi, fun c hc' => ?_⟩
        rcases eq_or_ne j 0 with rfl | hne
        · rcases Finset.mem_insert.mp (by simpa using hc') with rfl | hm
          · by_cases h0 : (0 : Fin 2) ∈ c.signers
            · exact Or.inl <| (SyncSigChain.isValid_iff.mp hok.2.2).2.2.2 0 h0 |>.resolve_left
                (by
                  rw [hc]
                  decide)
            · exact Or.inr h0
          · exact hinj c hm
        · exact hinj c (by simpa [Function.update_of_ne hne.symm] using hc')
      · exact ⟨hc, hnf, hob, hph, hpi, hinj⟩
    | advanceRound =>
      dsimp only [SyncSigWordState.onBackdoor]
      split_ifs
      · refine ⟨hc, hnf, fun _ h => by simp at h, fun c hc' => ?_, hinj,
          fun _ h => by simp at h⟩
        obtain ⟨p, hp, hcm⟩ := mem_honestOutboxChains_iff.mp hc'
        have hp0 : p = 0 := by
          rw [hc] at hp
          fin_cases p <;> simp_all
        exact Or.inl (hob c (hp0 ▸ hcm))
      · exact ⟨hc, hnf, hob, hph, hpi, hinj⟩

/-- No simulator `Sim` can make `fSyncSigWord 2 0 1` accept the unsigned chain `⟨[false], [0]⟩`
in party `0`'s inbox during `forgeTagEnvWith key`: `fSyncSigWord` rejects every injected chain
naming honest `0` on a message not in `signed 0`. -/
private theorem eval_ideal_forgeTagEnv_eq_false (key : ℕ → List Bool → List Bool)
    (Sim : ExecAdversary 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigBackQ 2 (List Bool)) (SyncSigBackR 2 (List Bool)) (SyncSigRealQ 2) (SyncSigRealR 2))
    (κ : ℕ) (z : List Bool) :
    (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} (forgeTagEnvWith key) κ z).eval =
      PMF.pure false := by
  have hsim : ∀ (q : SyncSigRealQ 2) (st : (Sim κ {1}).State × (fSyncSigWord 2 0 1).State),
      ForgeTagNoFalse st.2 →
      ∀ y ∈ (Machine.closeEval (((execMachine (fSyncSigWord 2 0 1).toProtocol Sim κ {1}).handle
        (.inr q)).run st)).support, ForgeTagNoFalse y.2.2 := by
    intro q ⟨sA, sF⟩ hs y hy
    have hy' := Eq.mp (congrArg (fun μ => y ∈ μ.support)
      (closeEval_execMachine_ideal_inr (fSyncSigWord 2 0 1) Sim κ {1} q sA sF)) hy
    obtain ⟨⟨r, sF'⟩, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'
    exact ProbOracleComp.runWith_invariant (idealNetOracle (fSyncSigWord 2 0 1) {1})
      ForgeTagNoFalse (fun q s hs a s' h => forgeTagNoFalse_idealNet_step q s hs (a, s') h)
      (((Sim κ {1}).handle q).run sA) sF hs r sF' hr
  suffices hsupp :
      ∀ b ∈ (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} (forgeTagEnvWith key) κ z).eval.support,
        b = false by
    have ht0 : (exec (fSyncSigWord 2 0 1).toProtocol Sim {1}
        (forgeTagEnvWith key) κ z).eval true = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun ht => absurd (hsupp true ht) (by decide)
    have hsum := (exec (fSyncSigWord 2 0 1).toProtocol Sim {1}
      (forgeTagEnvWith key) κ z).eval.tsum_coe
    rw [tsum_bool, ht0, add_zero] at hsum
    exact PMF.ext fun b => by cases b <;> simp [hsum, ht0]
  intro b hb
  dsimp only [exec] at hb
  rw [Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hb
  obtain ⟨s0, h0, hb1⟩ := hb
  obtain ⟨⟨b', st5'⟩, hb2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb1
  rw [Machine.closeEval_runFrom] at hb2
  simp only [forgeTagEnvWith, queryParty, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hb2
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb2
  obtain ⟨⟨r1, st1⟩, h1, ⟨kr, st2⟩, h2, ⟨r3, st3⟩, h3, ⟨r4, st4⟩, h4, ⟨out, st5⟩, h5, he⟩ := hb2
  obtain ⟨rfl, -⟩ := Prod.mk.inj he
  rcases s0 with ⟨sA0, sF0⟩
  have hs0 : sF0 = ({ corrupt := {1} } : SyncSigWordState 2) := by
    simp only [execMachine, Machine.comp, Machine.liftRight, liftAdversary, corruptRouter,
      IdealFunctionality.toProtocol, fSyncSigWord, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind] at h0
    obtain ⟨_, -, he0⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp he0)).2
  have hnf1 : ForgeTagNoFalse st1.2 := by
    have h1' := Eq.mp (congrArg (fun μ => (r1, st1) ∈ μ.support)
      (closeEval_execMachine_ideal_inl (fSyncSigWord 2 0 1) Sim κ {1} 0
        (.sendRound 0 {⟨[true], [0]⟩}) (sA0, sF0))) h1
    simp only [show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide, ↓reduceIte, fSyncSigWord,
      StateT.run, ProbComp.eval_pure, PMF.pure_map] at h1'
    have hst1 : st1.2 = (SyncSigWordState.onInput 0 1 0 (.sendRound 0 {⟨[true], [0]⟩}) sF0).2 :=
      congrArg Prod.snd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h1')).2
    rw [hst1, hs0]
    simp [ForgeTagNoFalse, SyncSigWordState.onInput, SyncSigWordState.canSendChain]
  have hnf4 := hsim _ st3 (hsim _ st2 (hsim _ st1 hnf1 _ h2) _ h3) _ h4
  have h5' := Eq.mp (congrArg (fun μ => (out, st5) ∈ μ.support)
    (closeEval_execMachine_ideal_inl (fSyncSigWord 2 0 1) Sim κ {1} 0 .readInbox st4)) h5
  simp only [show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide, ↓reduceIte, fSyncSigWord,
    StateT.run, SyncSigWordState.onInput, ProbComp.eval_pure, PMF.pure_map] at h5'
  rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h5')).1]
  simp only [decide_eq_false_iff_not]
  split_ifs with hr
  · exact Finset.notMem_empty _
  · intro hmem
    rcases Finset.mem_union.mp hmem with hm | hm
    · exact (hnf4.2.2.2.1 _ hm).elim hnf4.2.1 (by decide)
    · exact (hnf4.2.2.2.2.1 _ hm).elim hnf4.2.1 (by decide)

private def forgeTagCap (e : EnvParam) : ℕ :=
  2 * e.secParam + 128

private theorem forgeTagCap_poly :
    ComputableInPolyTime forgeTagCap encEnvParam encUnary := by
  unfold forgeTagCap
  fun_prop

private def forgeTagExtractPk : SyncSigRealR 2 → List Bool
  | .inr (.inr (.inr (.key (some k)))) => k
  | _ => []

private def forgeTagInboxHit : Option (SyncSigOut 2 (List Bool)) → Bool
  | some (.inbox _ cs) => decide (⟨[false], [0]⟩ ∈ cs)
  | _ => false

private theorem forgeTagExtractPk_poly :
    ComputableInPolyTime forgeTagExtractPk (syncSigRealNetPort 2).reply encBits := by
  let eBackSum := encSum (encSilentOption encBits)
    (encSum (encProd encNat (encProd encBool (encSignedChainSet 2))) (encSum encBool encBool))
  have hopt : ComputableInPolyTime (fun o : Option (List Bool) => o.elim [] id)
      (encSilentOption encBits) encBits :=
    ComputableInPolyTime.id'.optionElimWithInput (.const [])
      (ComputableInPolyTime.snd _ encBits)
  have hback : ComputableInPolyTime
      (Sum.elim (fun o : Option (List Bool) => o.elim [] id) fun _ => ([] : List Bool))
      eBackSum encBits :=
    ComputableInPolyTime.sumElim hopt (.const [])
  have heqv : ComputableInPolyTime (syncNetBackREquiv 2) (syncNetBackPort 2).reply eBackSum :=
    .of_eq fun _ => rfl
  have hfull := ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := (syncSigPartyPort 2).reply) ([] : List Bool))
    (ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := (syncSigProtoNetPort 2).reply) ([] : List Bool))
      (ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := (syncNetPartyPort 2).reply) ([] : List Bool))
        (hback.comp heqv)))
  exact hfull.of_enc_eq fun r => congrArg encBits (by
    rcases r with _ | _ | _ | (⟨_ | _⟩ | _ | _ | _) <;> rfl)

private theorem forgeTagInboxHit_poly :
    ComputableInPolyTime forgeTagInboxHit (syncSigPartyPort 2).reply encBool := by
  have heqv : ComputableInPolyTime (syncSigOutEquiv 2) (syncSigInPort 2).reply
      (encSilentOption (encProd encNat (encChainSet 2))) := .of_eq fun _ => rfl
  have hmem : ComputableInPolyTime
      (fun p : SyncSigOut 2 (List Bool) × (ℕ × Finset (SyncSigChain 2 (List Bool))) =>
        decide (⟨[false], [0]⟩ ∈ p.2.2))
      (encProd (syncSigInPort 2).reply (encProd encNat (encChainSet 2))) encBool :=
    computable_sortedFinset_mem (.const _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  let innerFn : SyncSigOut 2 (List Bool) → Bool :=
    fun o => (syncSigOutEquiv 2 o).elim false fun p => decide (⟨[false], [0]⟩ ∈ p.2)
  have hinner : ComputableInPolyTime innerFn (syncSigInPort 2).reply encBool :=
    heqv.optionElimWithInput (.const false) hmem
  have hbody : ComputableInPolyTime
      (fun p : Option (SyncSigOut 2 (List Bool)) × SyncSigOut 2 (List Bool) => innerFn p.2)
      (encProd (encSilentOption (syncSigInPort 2).reply) (syncSigInPort 2).reply) encBool :=
    hinner.comp (ComputableInPolyTime.snd (encSilentOption (syncSigInPort 2).reply) _)
  have hres : ComputableInPolyTime
      (fun out : Option (SyncSigOut 2 (List Bool)) => out.elim false fun o => innerFn o)
      (syncSigPartyPort 2).reply encBool :=
    ComputableInPolyTime.id'.optionElimWithInput (.const false) hbody
  exact hres.of_enc_eq fun out => congrArg encBool (by
    rcases out with _ | (_ | _) <;> rfl)

private theorem forgeTagInjectReq_poly :
    ComputableInPolyTime
      (fun pk : List Bool =>
        (syncSigRealNetPort 2).query
          (.inr (.inr (.inr (.inject 0 ⟨[false], [⟨0, pk ++ [false]⟩]⟩)))))
      encBits encBits := by
  let eFin := encFinEnum (Fin 2)
  let eQ2 := encProd eFin (encSyncSignedChain 2)
  let eQ1 := encSum eFin eQ2
  let eQ0 := encSum eFin eQ1
  have hsig : ComputableInPolyTime (fun pk : List Bool => pk ++ [false]) encBits encBits := by
    polytime
  have hent : ComputableInPolyTime (fun pk : List Bool => (⟨0, pk ++ [false]⟩ : SyncSignedEntry 2))
      encBits (encSyncSignedEntry 2) :=
    ((ComputableInPolyTime.const (0 : Fin 2)).prod hsig).of_enc_eq fun _ => rfl
  have hlst : ComputableInPolyTime
      (fun pk : List Bool => ([⟨0, pk ++ [false]⟩] : List (SyncSignedEntry 2)))
      encBits (encList (encSyncSignedEntry 2)) :=
    (ComputableInPolyTime.cons (encSyncSignedEntry 2)).comp (hent.prod (.const []))
  have hsc : ComputableInPolyTime
      (fun pk : List Bool => (⟨[false], [⟨0, pk ++ [false]⟩]⟩ : SyncSignedChain 2))
      encBits (encSyncSignedChain 2) :=
    ((ComputableInPolyTime.const [false]).prod hlst).of_enc_eq fun _ => rfl
  have hopt := (ComputableInPolyTime.optionSome eQ0).comp
    ((ComputableInPolyTime.sumInr eFin eQ1).comp
      ((ComputableInPolyTime.sumInr eFin eQ2).comp
        ((ComputableInPolyTime.const (0 : Fin 2)).prod hsc)))
  have hbq : ComputableInPolyTime
      (fun pk : List Bool => (SyncNetBackQ.inject 0 ⟨[false], [⟨0, pk ++ [false]⟩]⟩ :
        SyncNetBackQ 2 (SyncSignedChain 2)))
      encBits (syncNetBackPort 2).query := hopt.of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.sumInr (syncSigPartyPort 2).query
    (syncSigFullNetPort 2).query).comp
    ((ComputableInPolyTime.sumInr (syncSigProtoNetPort 2).query
      (WordPort.sum (syncNetPartyPort 2) (syncNetBackPort 2)).query).comp
      ((ComputableInPolyTime.sumInr (syncNetPartyPort 2).query
        (syncNetBackPort 2).query).comp hbq))).encoding_comp

/-- `forgeTagEnvWith key` is uniform strict oracle PPT over
`(syncSigPartyPort 2, syncSigRealNetPort 2)` for every polynomial-time `key`. -/
private theorem forgeTagEnv_isPPT {key : ℕ → List Bool → List Bool}
    (hkey : ComputableInPolyTime (fun p : ℕ × List Bool => key p.1 p.2)
      (encProd encUnary encBits) encBits) :
    (forgeTagEnvWith key).IsPPT (syncSigPartyPort 2) (syncSigRealNetPort 2) := by
  let iE := WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)
  let q1 : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 :=
    .inl (0, .sendRound 0 {⟨[true], [0]⟩})
  let q2 : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 :=
    .inr (.inr (.inr (.inr (.inspectKey 0))))
  let q3 : List Bool → (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 :=
    fun pk => .inr (.inr (.inr (.inr (.inject 0 ⟨[false], [⟨0, pk ++ [false]⟩]⟩))))
  let q4 : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 :=
    .inr (.inr (.inr (.inr .advanceRound)))
  let q5 : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 := .inl (0, .readInbox)
  let hqConst {γ : Type} {eg : γ ↪ List Bool} (q : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕
      SyncSigRealQ 2) {lim : γ → ℕ} (hlim : ComputableInPolyTime lim eg encUnary) :
      IsOraclePPTOn eg (iE.reply q) fun a =>
        ProbOracleComp.lowerWith iE (lim a) (ProbOracleComp.query q) :=
    IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query (.const _) (.const _) hlim)
  have h5 : IsOraclePPTOn (encProd encEnvParam (syncSigRealNetPort 2).reply) encBool fun z =>
      ProbOracleComp.lowerWith iE z.1.replyBound
        (ProbOracleComp.query q5 >>= fun out => pure (forgeTagInboxHit out)) :=
    iE.isOraclePPTOn_lowerWith_bind (hqConst q5 (by fun_prop))
      (iE.isOraclePPTOn_lowerWith_pure (forgeTagInboxHit_poly.comp (ComputableInPolyTime.snd _ _)))
  have h4 : IsOraclePPTOn (encProd encEnvParam (syncSigRealNetPort 2).reply) encBool fun z =>
      ProbOracleComp.lowerWith iE z.1.replyBound
        (ProbOracleComp.query q4 >>= fun _ =>
          ProbOracleComp.query q5 >>= fun out => pure (forgeTagInboxHit out)) :=
    iE.isOraclePPTOn_lowerWith_bind (hqConst q4 (by fun_prop))
      (h5.preprocess (ComputableInPolyTime.fst _ _))
  have h3 : IsOraclePPTOn (encProd encEnvParam (syncSigRealNetPort 2).reply) encBool fun z =>
      ProbOracleComp.lowerWith iE z.1.replyBound
        (ProbOracleComp.query (q3 (key z.1.secParam (forgeTagExtractPk z.2))) >>= fun _ =>
          ProbOracleComp.query q4 >>= fun _ =>
            ProbOracleComp.query q5 >>= fun out => pure (forgeTagInboxHit out)) := by
    have hq3 := IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
      (query := fun z : EnvParam × SyncSigRealR 2 =>
        q3 (key z.1.secParam (forgeTagExtractPk z.2)))
      (limit := fun z => z.1.replyBound) (.const (Sum.inr ()))
      (forgeTagInjectReq_poly.comp (hkey.comp
        ((show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).comp
          (ComputableInPolyTime.fst _ _) |>.prod
            (forgeTagExtractPk_poly.comp (ComputableInPolyTime.snd _ _)))))
      (by fun_prop))
    exact iE.isOraclePPTOn_lowerWith_bind hq3 (h4.preprocess (ComputableInPolyTime.fst _ _))
  have h2 : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query q2 >>= fun kr =>
          ProbOracleComp.query (q3 (key e.secParam (forgeTagExtractPk kr))) >>= fun _ =>
            ProbOracleComp.query q4 >>= fun _ =>
              ProbOracleComp.query q5 >>= fun out => pure (forgeTagInboxHit out)) :=
    iE.isOraclePPTOn_lowerWith_bind (hqConst q2 (by fun_prop)) h3
  exact iE.isOraclePPTOn_lowerWith_bind (hqConst q1 (by fun_prop))
    (h2.preprocess (ComputableInPolyTime.fst _ _))

private theorem forgeTag_fit_step {State : Type} (κ b L : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {q : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2}
    {r : execSpec 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) q}
    {keys : Fin 2 → SyncSigKeyPair} {net net' : SyncNetState 2 (SyncSignedChain 2)} {sO : State}
    {k : _ → ProbOracleComp (execSpec 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2)) Bool}
    (hstep : syncSigRoutedProtoStep tagWordSig 0 1 {1} keys q net = pure (r, net'))
    (hlen : ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply q r).length ≤ L)
    (hk : RepliesFitOn (corruptRouter {1} (syncSigProtocol tagWordSig 2 0 1 κ {1}))
      WordInterface.empty (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2))
      b L oracle (k r) (keys, net') sO) :
    RepliesFitOn (corruptRouter {1} (syncSigProtocol tagWordSig 2 0 1 κ {1}))
      WordInterface.empty (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2))
      b L oracle (ProbOracleComp.query q >>= k) (keys, net) sO := by
  have hrun : ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter {1} (syncSigProtocol tagWordSig 2 0 1 κ {1})).handle q).run (keys, net)))
      sO = PMF.pure ((r, (keys, net')), sO) :=
    (runWith_lowerWith_empty b oracle _ sO).trans
      ((congrArg (PMF.map fun a => (a, sO))
        (closeEval_corruptRouter_syncSigProtocol tagWordSig 0 1 κ {1} q (keys, net))).trans
        (by
          rw [hstep, ProbComp.eval_pure]
          dsimp only [PMF.map]
          exact (congrArg (fun μ => PMF.bind μ _) (PMF.pure_bind (r, net') _)).trans
            (PMF.pure_bind (r, (keys, net')) _)))
  refine RepliesFitOn.query (fun y hy => ?_) fun x hx => ?_
  · have hy' : y = ((r, (keys, net')), sO) :=
      (PMF.mem_support_pure_iff _ _).mp (Eq.mp (congrArg (fun μ => y ∈ μ.support) hrun) hy)
    simpa [hy'] using hlen
  · have hx' : x = ((r, (keys, net')), sO) :=
      (PMF.mem_support_pure_iff _ _).mp (Eq.mp (congrArg (fun μ => x ∈ μ.support) hrun) hx)
    rcases hx' with ⟨rfl, rfl⟩
    exact hk

private theorem forgeTag_steps_eq (κ : ℕ) :
    let pk : List Bool := true :: encUnary κ
    let keys : Fin 2 → SyncSigKeyPair :=
      fun i => if i ∈ ({1} : Finset (Fin 2)) then ⟨[], []⟩ else ⟨pk, pk⟩
    let scT : SyncSignedChain 2 := ⟨[true], [⟨0, pk ++ [true]⟩]⟩
    let scF : SyncSignedChain 2 := ⟨[false], [⟨0, pk ++ [false]⟩]⟩
    let net0 : SyncNetState 2 (SyncSignedChain 2) := { corrupt := {1} }
    let net1 := ((net0.registerKey 0 pk).onInput 1 0 (.sendRound 0 {scT})).2
    let net2 := (net1.onBackdoor 1 (.inject 0 scF)).2
    let net3 := (net2.onBackdoor 1 .advanceRound).2
    syncSigRoutedProtoStep tagWordSig 0 1 {1} keys
      (.inl (0, .sendRound 0 {⟨[true], [0]⟩})) net0 = pure (some .ack, net1) ∧
    syncSigRoutedProtoStep tagWordSig 0 1 {1} keys
      (.inr (.inr (.inr (.inr (.inspectKey 0))))) net1 =
      pure (.inr (.inr (.inr (.key (some pk)))), net1) ∧
    syncSigRoutedProtoStep tagWordSig 0 1 {1} keys
      (.inr (.inr (.inr (.inr (.inject 0 scF))))) net1 =
      pure (.inr (.inr (.inr (.injected true))), net2) ∧
    syncSigRoutedProtoStep tagWordSig 0 1 {1} keys
      (.inr (.inr (.inr (.inr .advanceRound)))) net2 =
      pure (.inr (.inr (.inr (.advanced true))), net3) ∧
    syncSigRoutedProtoStep tagWordSig 0 1 {1} keys (.inl (0, .readInbox)) net3 =
      pure (some (.inbox 1 {⟨[true], [0]⟩, ⟨[false], [0]⟩}), net3) := by
  intro pk keys scT scF net0 net1 net2 net3
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hne : ({1} : Finset (Fin 2)).Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have hbatch : ∀ pks prev,
      signRoundBatch tagWordSig (0 : Fin 2) 0 pk 0 pks prev {⟨[true], [0]⟩} = pure {scT} :=
      fun pks prev => by
    have hvc : validSendChains tagWordSig (0 : Fin 2) 0 0 pks prev {⟨[true], [0]⟩} =
        {⟨[true], [0]⟩} := by
      simp [validSendChains, Finset.filter_singleton, canSendFrom]
    simp only [signRoundBatch, signRoundBatchM, validSendList, hvc, sortedFinsetList_singleton]
    simp [tagWordSig, assembleSignedBatch, extendSignedChain, scT]
  have hcr1 : net1.currentRound = 0 := by
    simp [net1, net0, SyncNetState.onInput, h01, SyncNetState.registerKey]
  have hpks1 : net1.pks 0 = some pk := by
    simp [net1, net0, SyncNetState.onInput, h01, SyncNetState.registerKey]
  have hc1 : net1.corrupt = {1} := by
    simp [net1, net0, SyncNetState.onInput, h01, SyncNetState.registerKey]
  have hrdy1 : net1.ready 0 = true := by
    simp [net1, net0, SyncNetState.onInput, h01, SyncNetState.registerKey]
  have hcr2 : net2.currentRound = 0 := by
    simp [net2, SyncNetState.onBackdoor, hcr1, hne, hc1]
  have hc2 : net2.corrupt = {1} := by
    simp [net2, SyncNetState.onBackdoor, hcr1, hne, hc1]
  have hall2 : ∀ i : Fin 2, i ∉ net2.corrupt → net2.ready i = true := fun i hi => by
    fin_cases i
    · simp [net2, SyncNetState.onBackdoor, hcr1, hne, hc1, hrdy1]
    · exact absurd (by simp [hc2]) hi
  have hcond : ((0 : Fin 2) ∉ net2.corrupt → net2.ready 0 = true) ∧
      ((1 : Fin 2) ∉ net2.corrupt → net2.ready 1 = true) := ⟨hall2 0, hall2 1⟩
  have hcr3 : net3.currentRound = 1 := by
    dsimp only [net3, SyncNetState.onBackdoor]
    simp only [hcr2, Nat.zero_lt_one, true_and, Fin.forall_fin_two, ite_eq_left hcond]
  have hpks3 : net3.pks 0 = some pk := by
    dsimp only [net3, net2, SyncNetState.onBackdoor]
    split_ifs <;> exact hpks1
  have hprev3 : net3.prevInbox 0 = {scT, scF} := by
    have hf : (Finset.univ.filter fun p : Fin 2 => p ∉ ({1} : Finset (Fin 2))) = {0} := by decide
    have hho : honestOutboxPkts {1} net2.outbox = {scT} := by
      have hob2 : net2.outbox 0 = {scT} := by
        simp [net2, SyncNetState.onBackdoor, hne, net1, SyncNetState.onInput, h01, net0]
      rw [honestOutboxPkts, hf, Finset.singleton_biUnion, hob2]
    have hinj0 : net2.injected 0 = {scF} := by
      simp [net2, SyncNetState.onBackdoor, hne, net1, SyncNetState.onInput, h01, net0]
    have hcond1 : ((0 : Fin 2) ∉ ({1} : Finset (Fin 2)) → net2.ready 0 = true) ∧
        ((1 : Fin 2) ∉ ({1} : Finset (Fin 2)) → net2.ready 1 = true) := by
      simpa only [hc2] using hcond
    dsimp only [SyncNetState.prevInbox, net3, SyncNetState.onBackdoor]
    simp only [hcr2, Nat.zero_lt_one, true_and, Fin.forall_fin_two, hc2, hho, ite_eq_left hcond1,
      hinj0, Finset.singleton_union]
  have himg3 : (verifiedInbox tagWordSig 0 net3.pks 1 (net3.prevInbox 0)).image
      SyncSignedChain.toChain = {⟨[true], [0]⟩, ⟨[false], [0]⟩} := by
    have hf : verifiedInbox tagWordSig 0 net3.pks 1 (net3.prevInbox 0) = {scT, scF} := by
      simp [verifiedInbox, hprev3, Finset.filter_insert, Finset.filter_singleton,
        SyncSignedChain.verify, hpks3, tagWordSig, scT, scF]
    rw [hf, Finset.image_insert, Finset.image_singleton]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [syncSigRoutedProtoStep, syncSigProtocolStep, h01, keys, hbatch, net1, net0]
  · simp [syncSigRoutedProtoStep, syncSigProtocolStep, routedPure_inr, SyncNetState.onBackdoor,
      hpks1]
  · simp [syncSigRoutedProtoStep, syncSigProtocolStep, routedPure_inr, net2,
      SyncNetState.onBackdoor, hcr1, hne, hc1]
  · dsimp only [syncSigRoutedProtoStep, syncSigProtocolStep, routedPure_inr, net3,
      SyncNetState.onBackdoor]
    simp only [hcr2, Nat.zero_lt_one, true_and, Fin.forall_fin_two, ite_eq_left hcond, map_pure]
  · simp only [syncSigRoutedProtoStep, syncSigProtocolStep, h01, ↓reduceIte, hcr3,
      show (1 : ℕ) ≠ 0 by decide, himg3]
    rfl

private theorem forgeTagEnv_repliesFit (e : EnvParam) (State : Type)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (s0 : (corruptRouter {1} (syncSigProtocol tagWordSig 2 0 1 e.secParam {1})).State)
    (hs0 : s0 ∈ (corruptRouter {1}
      (syncSigProtocol tagWordSig 2 0 1 e.secParam {1})).init.eval.support) :
    RepliesFitOn (corruptRouter {1} (syncSigProtocol tagWordSig 2 0 1 e.secParam {1}))
      WordInterface.empty (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2))
      e.replyBound (forgeTagCap e) oracle (forgeTagEnv e.secParam e.aux) s0 sO := by
  let pk : List Bool := true :: encUnary e.secParam
  let keys : Fin 2 → SyncSigKeyPair :=
    fun i => if i ∈ ({1} : Finset (Fin 2)) then ⟨[], []⟩ else ⟨pk, pk⟩
  let scF : SyncSignedChain 2 := ⟨[false], [⟨0, pk ++ [false]⟩]⟩
  have hkeys : (sampleHonestKeys tagWordSig 2 e.secParam {1}).eval = PMF.pure keys := by
    have hpi : sampleHonestKeys tagWordSig 2 e.secParam {1} =
        OracleComp.pi fun i => pure (keys i) := by
      simp only [sampleHonestKeys, keys]
      exact congrArg OracleComp.pi (funext fun i => by
        by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;> simp [hi, tagWordSig, pk])
    rw [hpi, ProbComp.eval_pi_pure]
  have hs0_eq : s0 = (keys, ({ corrupt := {1} } : SyncNetState 2 (SyncSignedChain 2))) := by
    have hsinit := syncSigProtocol_init_eq tagWordSig (0 : Fin 2) 1 e.secParam {1}
    have hinit : (corruptRouter {1} (syncSigProtocol tagWordSig 2 0 1 e.secParam {1})).init.eval =
        PMF.pure (keys, ({ corrupt := {1} } : SyncNetState 2 (SyncSignedChain 2))) :=
      (congrArg ProbComp.eval hsinit).trans ((ProbComp.eval_map _ _).trans <| by
        rw [hkeys]
        dsimp only [PMF.map]
        simp only [PMF.pure_bind]
        rfl)
    have hs0' := Eq.mp (congrArg (fun μ => s0 ∈ μ.support) hinit) hs0
    exact (PMF.mem_support_pure_iff _ _).mp hs0'
  subst hs0_eq
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := forgeTag_steps_eq e.secParam
  let eBackR := encSum (encSilentOption encBits)
    (encSum (encProd encNat (encProd encBool (encSignedChainSet 2))) (encSum encBool encBool))
  have hl1 : ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply
      (.inl (0, .sendRound 0 {⟨[true], [0]⟩})) (some .ack)).length ≤ forgeTagCap e := by
    rw [show (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply
      (.inl (0, .sendRound 0 {⟨[true], [0]⟩})) (some .ack) =
      (syncSigPartyPort 2).reply (some .ack) from rfl, length_syncSigPartyPort_reply]
    dsimp only [forgeTagCap]
    omega
  have hl2 : ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply
      (.inr (.inr (.inr (.inr (.inspectKey 0)))))
      (.inr (.inr (.inr (.key (some pk)))))).length ≤ forgeTagCap e := by
    change (encSum (syncSigPartyPort 2).reply (encSum (syncSigProtoNetPort 2).reply
      (encSum (syncNetPartyPort 2).reply eBackR))
      (.inr (.inr (.inr (.inl (some pk)))))).length ≤ forgeTagCap e
    dsimp only [pk, forgeTagCap, encUnary_apply]
    enc_len [eBackR]
  have hl3 : ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply
      (.inr (.inr (.inr (.inr (.inject 0 scF)))))
      (.inr (.inr (.inr (.injected true))))).length ≤ forgeTagCap e := by
    change (encSum (syncSigPartyPort 2).reply (encSum (syncSigProtoNetPort 2).reply
      (encSum (syncNetPartyPort 2).reply eBackR))
      (.inr (.inr (.inr (.inr (.inr (.inl true))))))).length ≤ forgeTagCap e
    dsimp only [forgeTagCap]
    enc_len [eBackR]
  have hl4 : ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply
      (.inr (.inr (.inr (.inr .advanceRound))))
      (.inr (.inr (.inr (.advanced true))))).length ≤ forgeTagCap e := by
    change (encSum (syncSigPartyPort 2).reply (encSum (syncSigProtoNetPort 2).reply
      (encSum (syncNetPartyPort 2).reply eBackR))
      (.inr (.inr (.inr (.inr (.inr (.inr true))))))).length ≤ forgeTagCap e
    dsimp only [forgeTagCap]
    enc_len [eBackR]
  have hl5 : ((WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)).reply
      (.inl (0, .readInbox)) (some (.inbox 1 {⟨[true], [0]⟩, ⟨[false], [0]⟩}))).length ≤
      forgeTagCap e := by
    change ((syncSigPartyPort 2).reply (some (.inbox 1 {⟨[true], [0]⟩, ⟨[false], [0]⟩}))).length ≤
      forgeTagCap e
    rw [length_syncSigPartyPort_reply]
    dsimp only [encChainSet, forgeTagCap]
    have hn1 : (encNat 1).length ≤ 8 := by decide
    have hf0 : (encFinEnum (Fin 2) 0).length ≤ 8 := by decide
    rw [length_encSortedFinset, Finset.sum_insert (by decide), Finset.sum_singleton,
      length_encSyncSigChain, length_encSyncSigChain]
    enc_len [hn1, hf0]
  dsimp only [forgeTagEnv, forgeTagEnvWith, queryParty, queryAdv]
  exact forgeTag_fit_step e.secParam e.replyBound (forgeTagCap e) oracle hs1 hl1 <|
    forgeTag_fit_step e.secParam e.replyBound (forgeTagCap e) oracle hs2 hl2 <|
    forgeTag_fit_step e.secParam e.replyBound (forgeTagCap e) oracle hs3 hl3 <|
    forgeTag_fit_step e.secParam e.replyBound (forgeTagCap e) oracle hs4 hl4 <|
    forgeTag_fit_step e.secParam e.replyBound (forgeTagCap e) oracle hs5 hl5 (.pure _ _ _)

/-- `forgeTagEnv` is genuinely admitted by `syncSigSource`'s test profile against `dummyAdversary`
at `C = {1}` (`IsPPT`, `AdversaryCap`, and `ProtocolCap`). -/
private theorem forgeTagEnv_tests_syncSigSource :
    (syncSigSource tagWordSig 2 0 1 (syncSigRealNetPort 2)).Tests
      (syncSigPartyPort 2) (syncSigRealNetPort 2) (dummyAdversary 2 _ _) {1} forgeTagEnv := by
  refine ⟨forgeTagEnv_isPPT (.snd _ _), ?_, ?_⟩
  · apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      (Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)))
  · dsimp only [Computational.ProtocolCap]
    rw [absorbAdversary_dummy]
    exact ⟨forgeTagCap, forgeTagCap_poly, fun e State oracle sO s0 hs0 =>
      forgeTagEnv_repliesFit e State oracle sO s0 hs0⟩

/-- `syncSigProtocol tagWordSig 2 0 1` does not emulate `fSyncSigWord 2 0 1` from any source profile
that admits `dummyAdversary` and `forgeTagEnvWith key` at `C = {1}`, for any target profile. -/
private theorem not_emulatesOn_of_forgeTagEnv {key : ℕ → List Bool → List Bool}
    (hkey : ∀ κ, key κ (true :: encUnary κ) = true :: encUnary κ)
    {src : Computational.Profile 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigFullNetQ 2) (SyncSigFullNetR 2) (SyncSigRealQ 2) (SyncSigRealR 2)}
    {tgt : Computational.Profile 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigBackQ 2 (List Bool)) (SyncSigBackR 2 (List Bool)) (SyncSigRealQ 2) (SyncSigRealR 2)}
    (helig : src.Eligible (syncSigRealNetPort 2) (dummyAdversary 2 _ _))
    (htests : src.Tests (syncSigPartyPort 2) (syncSigRealNetPort 2) (dummyAdversary 2 _ _) {1}
      (forgeTagEnvWith key)) :
    ¬ Computational.EmulatesOn (syncSigPartyPort 2) (syncSigRealNetPort 2) src tgt
      (syncSigProtocol tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol := by
  intro hEm
  obtain ⟨Sim, hW⟩ := hEm (dummyAdversary 2 _ _) helig
  have hneg := hW.close {1} _ htests (fun _ => pure ([] : List Bool))
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have heq : (fun κ => Game.advantage
      (Computational.sampled
        (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) {1} (forgeTagEnvWith key))
        (fun _ => pure []) κ)
      (Computational.sampled
        (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} (forgeTagEnvWith key))
        (fun _ => pure []) κ)) = fun _ => (1 : ℝ≥0) := by
    funext κ
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_real_forgeTagEnv (hkey κ), eval_ideal_forgeTagEnv_eq_false]
    simp [Game.advantage, Game.succProbability]
  rw [heq] at hneg
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg

/-- Profiled computational UC falsification witness: `syncSigProtocol tagWordSig 2 0 1` does not
emulate `fSyncSigWord 2 0 1` over `(syncSigSource, syncSigTarget)` at `syncSigRealNetPort 2`. -/
private theorem not_emulatesOn_tagWordSig :
    ¬ Computational.EmulatesOn (syncSigPartyPort 2) (syncSigRealNetPort 2)
      (syncSigSource tagWordSig 2 0 1 (syncSigRealNetPort 2)) (syncSigTarget 2 _ _)
      (syncSigProtocol tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol :=
  not_emulatesOn_of_forgeTagEnv (fun _ => rfl) (syncSigSource_eligible_dummy tagWordSig 2 0 1)
    forgeTagEnv_tests_syncSigSource

/-- Instantiates `succProbability_eufCmaGame_syncSigCutForger` on `forgeTagEnv` (`n = 2, C = {1}`),
witnessing non-zero dyadic-scaled EUF-CMA success probability against `tagWordSig`. -/
private theorem forgeTagEnv_cutForger_witness (κ : ℕ) (z : List Bool) :
    ((2 - ({1} : Finset (Fin 2)).card : ℕ) : ℝ≥0) * Game.succProbability
        (tagWordSig.eufCmaGame (syncSigForger tagWordSig 2 0 1 {1} forgeTagEnv
          (fun _ => pure z)) κ).eval =
      ((dyadicSize (2 - ({1} : Finset (Fin 2)).card) : ℕ) : ℝ≥0) * Game.succProbability
        (tagWordSig.eufCmaGame (syncSigCutForger tagWordSig 2 0 1 {1} forgeTagEnv
          (fun _ => pure z) (fun κ mLen => κ + mLen + 2) forgeTagCap) κ).eval ∧
    Game.succProbability (tagWordSig.eufCmaGame (syncSigCutForger tagWordSig 2 0 1 {1} forgeTagEnv
      (fun _ => pure z) (fun κ mLen => κ + mLen + 2) forgeTagCap) κ).eval ≠ 0 := by
  have hsig : ∀ keys ∈ (tagWordSig.keyGen κ).eval.support, ∀ msg sig,
      sig ∈ (tagWordSig.sign keys.2 msg).eval.support → sig.length ≤ κ + msg.length + 2 := by
    intro keys hk msg sig hsig'
    simp only [tagWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk hsig'
    subst hk hsig'
    simp only [List.length_append, List.length_cons]
    enc_len
  have hcut := succProbability_eufCmaGame_syncSigCutForger tagWordSig 0 1 {1} forgeTagEnv
    (fun _ => pure z) (fun κ mLen => κ + mLen + 2) forgeTagCap κ hsig
    fun e State oracle sO s0 hs0 => forgeTagEnv_repliesFit e State oracle sO s0 hs0
  refine ⟨hcut, fun h0 => ?_⟩
  have hadv := advantage_syncSigProtocol_le_eufCma tagWordSig 0 1 (dummyAdversary 2 _ _) {1}
    forgeTagEnv (fun _ => pure z) κ
  have hreal : Computational.sampled
      (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) {1} forgeTagEnv)
      (fun _ => pure z) κ = PMF.pure true := by
    rw [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact eval_real_forgeTagEnv rfl z
  have hideal : Computational.sampled
      (exec (fSyncSigWord 2 0 1).toProtocol
        (compSim (syncSigSim tagWordSig 2 0 1) (dummyAdversary 2 _ _)) {1} forgeTagEnv)
      (fun _ => pure z) κ = PMF.pure false := by
    rw [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact eval_ideal_forgeTagEnv_eq_false _ _ κ z
  rw [hreal, hideal, absorbAdversary_dummy, hcut, h0, mul_zero] at hadv
  simp [Game.advantage, Game.succProbability] at hadv


/-- Adversarial separation witness (`tagWordSig`, `n = 2, sender = 0, rounds = 1, C = {1}`):
real-vs-ideal advantage is `1` for every simulator `Sim` (while `C = ∅` is `0`), matching the
concrete `(n - C.card)` bound and forcing `syncSigForger` to win `eufCmaGame` with probability
`1`. -/
private theorem test_syncSig_adversarial_separation (κ : ℕ) (z : List Bool) :
    (∀ Sim, advantage (syncSigProtocol tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol
        (dummyAdversary 2 _ _) Sim {1} forgeTagEnv κ z = 1) ∧
      Game.succProbability (tagWordSig.eufCmaGame
        (syncSigForger tagWordSig 2 0 1 {1} (absorbAdversary {1} (dummyAdversary 2 _ _) forgeTagEnv)
          (fun _ => pure z)) κ).eval = 1 ∧
      (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) ∅ forgeTagEnv κ z).eval =
        (exec (fSyncSigWord 2 0 1).toProtocol
          (compSim (syncSigSim tagWordSig 2 0 1) (dummyAdversary 2 _ _))
          ∅ forgeTagEnv κ z).eval := by
  have hreal := eval_real_forgeTagEnv (key := fun _ pk => pk) (κ := κ) rfl z
  have hadv : ∀ Sim,
      advantage (syncSigProtocol tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol
        (dummyAdversary 2 _ _) Sim {1} forgeTagEnv κ z = 1 := fun Sim => by
    have hideal := eval_ideal_forgeTagEnv_eq_false (fun _ pk => pk) Sim κ z
    rw [exec_dummyAdversary] at hreal
    simp [advantage, exec_dummyAdversary, hreal, hideal, Game.advantage_pure_false,
      Game.succProbability]
  have hbd := ucAdvantage_syncSigProtocol_le_eufCma tagWordSig 0 1
    (dummyAdversary 2 _ _) {1} forgeTagEnv κ z
  rw [hadv _, show (2 - ({1} : Finset (Fin 2)).card : ℕ) = 1 by decide, Nat.cast_one,
    one_mul] at hbd
  refine ⟨hadv, le_antisymm (Game.succProbability_le_one _) hbd,
    eval_exec_syncSigProtocol_of_empty tagWordSig 0 1 (dummyAdversary 2 _ _) forgeTagEnv κ z⟩

/-- Concrete `(n - C.card)` EUF-CMA advantage scaling across `C = ∅`, `{2}`, `{1, 2}`, and `univ`
at `n = 3` (including `fsyncSig` transfer, `C = univ` `0`-error endpoint, and `n = 1, rounds = 0`
boundary), plus `findSyncSigForgery`, `isOraclePPT_syncSigCutForger`,
`succProbability_eufCmaGame_syncSigCutForger`, `syncSig_emulatesOn_admissible`, and
`syncSig_emulatesOn_fsyncSig_admissible` checks. -/
private theorem test_syncSig_scaling_boundaries_and_emulatesOn (S : WordSignatureScheme)
    (hS : S.EUFCMA) (Z : Environment 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
      (SyncSigRealQ 3) (SyncSigRealR 3)) (draw : Computational.Sampler) (κ : ℕ) :
    let A := dummyAdversary 3 (SyncSigRealQ 3) (SyncSigRealR 3)
    Game.advantage (Computational.sampled (exec (syncSigProtocol S 3 0 2) A {2} Z) draw κ)
        (Computational.sampled (exec (fSyncSigWord 3 0 2).toProtocol
          (compSim (syncSigSim S 3 0 2) A) {2} Z) draw κ) ≤
      (2 : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (syncSigForger S 3 0 2 {2} (absorbAdversary {2} A Z) draw) κ).eval ∧
    Game.advantage (Computational.sampled (exec (syncSigProtocol S 3 0 2) A {1, 2} Z) draw κ)
        (Computational.sampled (exec (fsyncSig 3 0 2 (List Bool)).toProtocol
          (compSim (syncSigSim S 3 0 2) A) {1, 2} Z) draw κ) ≤
      Game.succProbability
        (S.eufCmaGame (syncSigForger S 3 0 2 {1, 2} (absorbAdversary {1, 2} A Z) draw) κ).eval ∧
    (exec (syncSigProtocol S 3 0 2) A ∅ Z κ []).eval =
      (exec (fSyncSigWord 3 0 2).toProtocol (compSim (syncSigSim S 3 0 2) A) ∅ Z κ []).eval ∧
    (exec (syncSigProtocol S 3 0 2) A Finset.univ Z κ []).eval =
      (exec (fSyncSigWord 3 0 2).toProtocol (compSim (syncSigSim S 3 0 2) A)
        Finset.univ Z κ []).eval ∧
    (honestSignersList ({2} : Finset (Fin 3))).length = 2 ∧
    (honestSignersList (Finset.univ : Finset (Fin 3))).length = 0 ∧
    (honestSignersList (∅ : Finset (Fin 1))).length = 1 ∧
    findSyncSigForgery tagWordSig 0 corrupt12 ![some pk0, some pk1, some pk2] 0
      (fun _ => {[true]}) (fun _ => {forgedPkt}) = some ⟨0, [false, true], pk0 ++ [false, true]⟩ ∧
    findSyncSigForgery tagWordSig 0 corrupt12 ![some pk0, some pk1, some pk2] 0
      (fun _ => {[true]}) (fun _ => {sc0}) = none ∧
    IsOraclePPT (encProd encBits encBits)
      (syncSigCutForger S 3 0 2 {2} (fun _ _ => pure true) (fun _ => pure [])
        (fun _ _ => 0) (fun _ => 0)) ∧
    (2 : ℝ≥0) * Game.succProbability (tagWordSig.eufCmaGame
      (syncSigForger tagWordSig 3 0 2 {2} (fun _ _ => pure true) (fun _ => pure [])) κ).eval =
      (4 : ℝ≥0) * Game.succProbability (tagWordSig.eufCmaGame
        (syncSigCutForger tagWordSig 3 0 2 {2} (fun _ _ => pure true) (fun _ => pure [])
          (fun κ m => κ + 1 + m) (fun _ => 0)) κ).eval ∧
    Computational.EmulatesOn (syncSigPartyPort 3) (syncSigRealNetPort 3)
      (syncSigSource S 3 0 2 (syncSigRealNetPort 3))
      (syncSigTarget 3 (SyncSigRealQ 3) (SyncSigRealR 3))
      (syncSigProtocol S 3 0 2) (fSyncSigWord 3 0 2).toProtocol ∧
    Computational.EmulatesOn (syncSigPartyPort 3) (syncSigRealNetPort 3)
      (syncSigSource S 3 0 2 (syncSigRealNetPort 3))
      (syncSigTarget 3 (SyncSigRealQ 3) (SyncSigRealR 3))
      (syncSigProtocol S 3 0 2) (fsyncSig 3 0 2 (List Bool)).toProtocol ∧
    Computational.Witness (syncSigPartyPort 1) (syncSigRealNetPort 1)
      (syncSigSource S 1 0 0 (syncSigRealNetPort 1))
      (syncSigTarget 1 (SyncSigRealQ 1) (SyncSigRealR 1))
      (syncSigProtocol S 1 0 0) (fSyncSigWord 1 0 0).toProtocol
      (dummyAdversary 1 _ _) (syncSigSim S 1 0 0) := by
  intro A
  have h1 := advantage_syncSigProtocol_le_eufCma S 0 2 A {2} Z draw κ
  rw [show (3 - ({2} : Finset (Fin 3)).card : ℕ) = 2 by decide, Nat.cast_ofNat] at h1
  have h2 := advantage_syncSigProtocol_fsyncSig_le_eufCma S 0 2 A {1, 2} Z draw κ
  rw [show (3 - ({1, 2} : Finset (Fin 3)).card : ℕ) = 1 by decide, Nat.cast_one, one_mul] at h2
  have hZ : Environment.IsPPT (n := 3)
      (fun _ _ => pure true : Environment 3 (SyncSigIn 3 (List Bool))
        (SyncSigOut 3 (List Bool)) (SyncSigRealQ 3) (SyncSigRealR 3))
      (syncSigPartyPort 3) (syncSigRealNetPort 3) :=
    (WordInterface.exec (syncSigPartyPort 3) (syncSigRealNetPort 3)).isOraclePPTOn_lowerWith_pure
      (.const true)
  have hsb : ∀ keys ∈ (tagWordSig.keyGen κ).eval.support, ∀ msg sig,
      sig ∈ (tagWordSig.sign keys.2 msg).eval.support → sig.length ≤ κ + 1 + msg.length := by
    intro keys hk msg sig hsig
    simp only [tagWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    simp only [tagWordSig, ProbComp.eval_pure, PMF.mem_support_pure_iff, hk] at hsig
    simp [hsig, encUnary_apply]
  have hcut := succProbability_eufCmaGame_syncSigCutForger (n := 3) tagWordSig 0 2 {2}
    (fun _ _ => pure true) (fun _ => pure []) (fun κ m => κ + 1 + m) (fun _ => 0) κ hsb
    (fun _ _ _ sO s0 _ => RepliesFitOn.pure true s0 sO)
  rw [show (3 - ({2} : Finset (Fin 3)).card : ℕ) = 2 by decide,
    show dyadicSize 2 = 4 by decide] at hcut
  simp only [Nat.cast_ofNat] at hcut
  refine ⟨h1, h2, eval_exec_syncSigProtocol_of_empty S 0 2 A Z κ [],
    eval_exec_syncSigProtocol_of_univ S 0 2 A Z κ [],
    length_honestSignersList {2}, length_honestSignersList Finset.univ,
    length_honestSignersList ∅, ?_, ?_,
    isOraclePPT_syncSigCutForger S 3 0 2 {2} hZ (ComputableInPolyTime.const []).isPPTOn
      (.const 0) (.const 0),
    hcut, syncSig_emulatesOn_admissible S hS 3 0 2 (syncSigRealNetPort 3),
    syncSig_emulatesOn_fsyncSig_admissible S hS 3 0 2 (syncSigRealNetPort 3),
    syncSig_dummy_witness S hS 1 0 0⟩
  · simp [findSyncSigForgery, verifiedInjectedEntries, List.finRange_succ,
      sortedFinsetList_singleton, SyncSignedChain.verify, forgedPkt, tagWordSig, corrupt12]
  · simp [findSyncSigForgery, verifiedInjectedEntries, List.finRange_succ,
      sortedFinsetList_singleton, SyncSignedChain.verify, sc0, tagWordSig, corrupt12]

end CslibFrontierTests.Crypto.UCSyncSig

/-! ## Tests for `SyncSig.ExecCut` (`Profile.execCut` hardening, `#1212`, `#10521`) -/

namespace CslibFrontierTests.Crypto.UCSyncSigExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM Probability
open scoped NNReal

/-! ### `(κ, z)`-reading interactive environment and scaling sampler -/

private def activeMsg (κ : ℕ) (z : List Bool) : List Bool := z ++ encUnary κ

private def activeInboxHas (msg : List Bool) : Option (SyncSigOut 3 (List Bool)) → Bool
  | some (.inbox _ cs) => decide (⟨msg, [0]⟩ ∈ cs)
  | _ => false

/-- Interactive 3-party environment reading both `κ` and `z`: submits a `(κ, z)`-scaling round-`0`
chain from sender `0`, readies parties `1` and `2`, injects a `(κ, z)`-scaling raw packet
(exercising `syncSigSim`'s buffered `injected` potential), inspects party `0` (lazy signing),
advances the round (flushing `injected`), reads party `1`'s inbox, and checks delivery of
`⟨z ++ encUnary κ, [0]⟩`. -/
private def activeSyncSigEnv :
    Environment 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
      (SyncSigRealQ 3) (SyncSigRealR 3) := fun κ z => do
  let msg := activeMsg κ z
  let _ ← queryParty 0 (.sendRound 0 {⟨msg, [0]⟩})
  let _ ← queryParty 1 (.sendRound 0 ∅)
  let _ ← queryParty 2 (.sendRound 0 ∅)
  let _ ← queryAdv (.inr (.inr (.inr (.inject 0 ⟨msg, [⟨0, z⟩]⟩))))
  let _ ← queryAdv (.inr (.inr (.inr (.inspectParty 0))))
  let _ ← queryAdv (.inr (.inr (.inr .advanceRound)))
  let out ← queryParty 1 .readInbox
  return activeInboxHas msg out

private theorem activeMsg_poly {γ : Type} {eg : γ ↪ List Bool}
    {κ : γ → ℕ} {z : γ → List Bool}
    (hκ : ComputableInPolyTime κ eg encUnary) (hz : ComputableInPolyTime z eg encBits) :
    ComputableInPolyTime (fun x => activeMsg (κ x) (z x)) eg encBits :=
  hz.bitsAppend hκ.encoding_comp

private theorem activeSendReq_poly :
    ComputableInPolyTime
      (fun msg : List Bool => (syncSigPartyPort 3).query (0, .sendRound 0 {⟨msg, [0]⟩}))
      encBits encBits := by
  have hch : ComputableInPolyTime
      (fun msg : List Bool => (⟨msg, [0]⟩ : SyncSigChain 3 (List Bool)))
      encBits (encSyncSigChain 3) :=
    computable_syncSigChain_mk .id' (.const [0])
  have hlst : ComputableInPolyTime
      (fun msg : List Bool => ([⟨msg, [0]⟩] : List (SyncSigChain 3 (List Bool))))
      encBits (encList (encSyncSigChain 3)) :=
    (ComputableInPolyTime.cons (encSyncSigChain 3)).comp (hch.prod (.const []))
  have hset : ComputableInPolyTime
      (fun msg : List Bool => ({⟨msg, [0]⟩} : Finset (SyncSigChain 3 (List Bool))))
      encBits (encChainSet 3) :=
    (computable_sortedFinset_ofList hlst).of_enc_eq fun _ => by simp
  have hopt := (ComputableInPolyTime.optionSome (encProd encNat (encChainSet 3))).comp
    ((ComputableInPolyTime.const (0 : ℕ)).prod hset)
  have hin : ComputableInPolyTime
      (fun msg : List Bool => (SyncSigIn.sendRound 0 {⟨msg, [0]⟩} : SyncSigIn 3 (List Bool)))
      encBits (syncSigInPort 3).query := hopt.of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.const (0 : Fin 3)).prod hin).encoding_comp

private theorem activeInjectReq_poly :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (syncSigRealNetPort 3).query
          (.inr (.inr (.inr (.inject 0 ⟨p.1, [⟨0, p.2⟩]⟩)))))
      (encProd encBits encBits) encBits := by
  let eFin := encFinEnum (Fin 3)
  let eQ2 := encProd eFin (encSyncSignedChain 3)
  let eQ1 := encSum eFin eQ2
  let eQ0 := encSum eFin eQ1
  have hent : ComputableInPolyTime
      (fun p : List Bool × List Bool => (⟨0, p.2⟩ : SyncSignedEntry 3))
      (encProd encBits encBits) (encSyncSignedEntry 3) :=
    ((ComputableInPolyTime.const (0 : Fin 3)).prod (.snd encBits encBits)).of_enc_eq fun _ => rfl
  have hlst := (ComputableInPolyTime.cons (encSyncSignedEntry 3)).comp (hent.prod (.const []))
  have hsc : ComputableInPolyTime
      (fun p : List Bool × List Bool => (⟨p.1, [⟨0, p.2⟩]⟩ : SyncSignedChain 3))
      (encProd encBits encBits) (encSyncSignedChain 3) :=
    ((ComputableInPolyTime.fst encBits encBits).prod hlst).of_enc_eq fun _ => rfl
  have hopt := (ComputableInPolyTime.optionSome eQ0).comp
    ((ComputableInPolyTime.sumInr eFin eQ1).comp
      ((ComputableInPolyTime.sumInr eFin eQ2).comp
        ((ComputableInPolyTime.const (0 : Fin 3)).prod hsc)))
  have hbq : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (SyncNetBackQ.inject 0 ⟨p.1, [⟨0, p.2⟩]⟩ : SyncNetBackQ 3 (SyncSignedChain 3)))
      (encProd encBits encBits) (syncNetBackPort 3).query := hopt.of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.sumInr (syncSigPartyPort 3).query
    (syncSigFullNetPort 3).query).comp
    ((ComputableInPolyTime.sumInr (syncSigProtoNetPort 3).query
      (WordPort.sum (syncNetPartyPort 3) (syncNetBackPort 3)).query).comp
      ((ComputableInPolyTime.sumInr (syncNetPartyPort 3).query
        (syncNetBackPort 3).query).comp hbq))).encoding_comp

private theorem activeInboxHas_poly :
    ComputableInPolyTime (fun p : List Bool × Option (SyncSigOut 3 (List Bool)) =>
        activeInboxHas p.1 p.2)
      (encProd encBits (syncSigPartyPort 3).reply) encBool := by
  let eOut := (syncSigInPort 3).reply
  let ePair := encProd encNat (encChainSet 3)
  let eIn := encProd encBits (encSilentOption eOut)
  have heqv : ComputableInPolyTime (syncSigOutEquiv 3) eOut (encSilentOption ePair) :=
    .of_eq fun _ => rfl
  have hmem : ComputableInPolyTime
      (fun w : (List Bool × Option (SyncSigOut 3 (List Bool))) × SyncSigOut 3 (List Bool) =>
        (syncSigOutEquiv 3 w.2).elim false fun rc => decide (⟨w.1.1, [0]⟩ ∈ rc.2))
      (encProd eIn eOut) encBool :=
    (heqv.comp (.snd eIn eOut)).optionElimWithInput (.const false)
      (computable_sortedFinset_mem
        (computable_syncSigChain_mk
          ((ComputableInPolyTime.fst encBits _).comp
            ((ComputableInPolyTime.fst eIn eOut).comp (.fst _ ePair)))
          (.const [0]))
        ((ComputableInPolyTime.snd encNat (encChainSet 3)).comp (.snd _ ePair)))
  have hcomb : ComputableInPolyTime
      (fun p : List Bool × Option (SyncSigOut 3 (List Bool)) =>
        p.2.elim false fun o =>
          (syncSigOutEquiv 3 o).elim false fun rc => decide (⟨p.1, [0]⟩ ∈ rc.2))
      eIn encBool :=
    (ComputableInPolyTime.snd encBits (encSilentOption eOut)).optionElimWithInput
      (.const false) hmem
  exact hcomb.of_enc_eq fun ⟨_, out⟩ => congrArg encBool (by
    rcases out with _ | (_ | _) <;> rfl)

private theorem activeSyncSigEnv_isPPT :
    activeSyncSigEnv.IsPPT (syncSigPartyPort 3) (syncSigRealNetPort 3) := by
  let iE := WordInterface.exec (syncSigPartyPort 3) (syncSigRealNetPort 3)
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hmsg : ComputableInPolyTime (fun e : EnvParam => activeMsg e.secParam e.aux)
      encEnvParam encBits := activeMsg_poly (by fun_prop) (by fun_prop)
  have haux : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hread : IsOraclePPTOn encEnvParam (syncSigPartyPort 3).reply fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (Sum.inl ((1 : Fin 3), SyncSigIn.readInbox))) :=
    IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
      (.const (Sum.inl ())) (.const _) hlim)
  have hfn : ComputableInPolyTime
      (fun z : EnvParam × Option (SyncSigOut 3 (List Bool)) =>
        activeInboxHas (activeMsg z.1.secParam z.1.aux) z.2)
      (encProd encEnvParam (syncSigPartyPort 3).reply) encBool :=
    activeInboxHas_poly.comp ((hmsg.comp (.fst _ _)).prod (.snd _ _))
  have htail := iE.isOraclePPTOn_lowerWith_bind
    (k := fun e out => pure (activeInboxHas (activeMsg e.secParam e.aux) out))
    hread (iE.isOraclePPTOn_lowerWith_pure hfn)
  have hq6 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inr (.inr (.inr (.inr .advanceRound))))
    (.const (Sum.inr ())) (.const _) hlim htail
  have hq5 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inr (.inr (.inr (.inr (.inspectParty 0)))))
    (.const (Sum.inr ())) (.const _) hlim hq6
  have hq4 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam =>
      Sum.inr (.inr (.inr (.inr (.inject 0 ⟨activeMsg e.secParam e.aux, [⟨0, e.aux⟩]⟩)))))
    (.const (Sum.inr ())) (activeInjectReq_poly.comp (hmsg.prod haux)) hlim hq5
  have hq3 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inl ((2 : Fin 3), SyncSigIn.sendRound 0 ∅))
    (.const (Sum.inl ())) (.const _) hlim hq4
  have hq2 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inl ((1 : Fin 3), SyncSigIn.sendRound 0 ∅))
    (.const (Sum.inl ())) (.const _) hlim hq3
  let q1 (e : EnvParam) : (Fin 3 × SyncSigIn 3 (List Bool)) ⊕ SyncSigRealQ 3 :=
    Sum.inl (0, .sendRound 0 {⟨activeMsg e.secParam e.aux, [0]⟩})
  have hsend : ComputableInPolyTime (fun e => iE.request (q1 e)) encEnvParam encBits :=
    activeSendReq_poly.comp hmsg
  have hq1 := iE.isOraclePPTOn_lowerWith_queryIgnore q1
    (.const (Sum.inl () : iE.Channel)) hsend hlim hq2
  exact hq1

private theorem activeSyncSigEnv_hasPolyCost :
    HasPolyRequestCost (syncSigPartyPort 3) (syncSigRealNetPort 3) activeSyncSigEnv := by
  have hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => activeMsg p.1 p.2)
      (encProd encUnary encBits) encBits :=
    activeMsg_poly (.fst _ _) (.snd _ _)
  have hs := ComputableInPolyTime.length_bits.comp (activeSendReq_poly.comp hmsg)
  have hi := ComputableInPolyTime.length_bits.comp
    (activeInjectReq_poly.comp (hmsg.prod (.snd _ _)))
  let c2 := ((syncSigPartyPort 3).query (1, .sendRound 0 ∅)).length + 1
  let c3 := ((syncSigPartyPort 3).query (2, .sendRound 0 ∅)).length + 1
  let c5 := ((syncSigRealNetPort 3).query (.inr (.inr (.inr (.inspectParty 0))))).length + 1
  let c6 := ((syncSigRealNetPort 3).query (.inr (.inr (.inr .advanceRound)))).length + 1
  let c7 := ((syncSigPartyPort 3).query (1, .readInbox)).length + 1
  refine ⟨fun p =>
      (((syncSigPartyPort 3).query (0, .sendRound 0 {⟨activeMsg p.1 p.2, [0]⟩})).length + 1) +
      (c2 + (c3 +
      ((((syncSigRealNetPort 3).query
          (.inr (.inr (.inr (.inject 0 ⟨activeMsg p.1 p.2, [⟨0, p.2⟩]⟩))))).length + 1) +
      (c5 + (c6 + (c7 + 0)))))),
    (hs.unary_add' (.const 1)).unary_add'
      ((ComputableInPolyTime.const c2).unary_add'
        ((ComputableInPolyTime.const c3).unary_add'
          ((hi.unary_add' (.const 1)).unary_add' (.const (c5 + (c6 + (c7 + 0))))))),
    fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ =>
                  (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- Unconditional positive instantiation on concrete `tagWordSig` (no `EUFCMA` premise):
`activeSyncSigEnv` is admitted by `syncSigExecCutSource` and satisfies real- and ideal-side
`ExecCap` and closed strict-PPT output laws (for `syncSigProtocol`, `fSyncSigWord`, and `fsyncSig`)
across `∅`, `{0}` (`{sender}`), `{1}` (`{non-sender}`), and `Finset.univ`. Also verifies that
`activeMsg` depends on both `κ` and `z` (distinct outputs when varying either argument). -/
private theorem test_syncSig_execCut_unconditional_tagWordSig :
    let port := syncSigRealNetPort 3
    let D := dummyAdversary 3 (SyncSigRealQ 3) (SyncSigRealR 3)
    let S := UCSyncSig.tagWordSig
    (syncSigExecCutSource 3 port).Eligible port D ∧
    (∀ C ∈ ([∅, {0}, {1}, Finset.univ] : List (Finset (Fin 3))),
      (syncSigExecCutSource 3 port).Tests (syncSigPartyPort 3) port D C activeSyncSigEnv ∧
      Computational.ExecCap (syncSigPartyPort 3) (syncSigFullNetPort 3) port
        (syncSigProtocol S 3 0 2) D C activeSyncSigEnv ∧
      Computational.ExecCap (syncSigPartyPort 3) (syncSigBackPort 3) port
        (fSyncSigWord 3 0 2).toProtocol (syncSigSim S 3 0 2) C activeSyncSigEnv ∧
      Computational.ExecCap (syncSigPartyPort 3) (syncSigBackPort 3) port
        (fSyncSigWord 3 0 2).toProtocol (compSim (syncSigSim S 3 0 2) D) C activeSyncSigEnv ∧
      IsPPT encBool (fun κ z => exec (fSyncSigWord 3 0 2).toProtocol
        (compSim (syncSigSim S 3 0 2) D) C activeSyncSigEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (fsyncSig 3 0 2 (List Bool)).toProtocol
        (compSim (syncSigSim S 3 0 2) D) C activeSyncSigEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (syncSigProtocol S 3 0 2) D C activeSyncSigEnv κ z)) ∧
    activeMsg 2 [true, false] = [true, false, true, true] ∧
    activeMsg 1 [true, false] ≠ activeMsg 2 [true, false] ∧
    activeMsg 2 [false, false] ≠ activeMsg 2 [true, false] := by
  intro port D S
  have hD := syncSigExecCutSource_eligible_dummy 3
  refine ⟨hD, fun C _ => ?_, by decide, by decide, by decide⟩
  have hZ : (syncSigExecCutSource 3 port).Tests (syncSigPartyPort 3) port D C activeSyncSigEnv :=
    ⟨activeSyncSigEnv_isPPT, activeSyncSigEnv_hasPolyCost⟩
  exact ⟨hZ,
    execCap_syncSigProtocol_of_cost S 3 0 2 port hD.1 hD.2.requestCostBounded C _ hZ.2,
    execCap_fSyncSigWord_syncSigSim_of_cost S 3 0 2 C _ hZ.2,
    execCap_fSyncSigWord_compSim_syncSigSim_of_cost S 3 0 2 port hD.1 hD.2.requestCostBounded
      C _ hZ.2,
    isPPT_ideal_exec_syncSig_execCut S 3 0 2 port hD.1 hD.2.requestCostBounded C hZ,
    isPPT_ideal_exec_fsyncSig_execCut S 3 0 2 port hD.1 hD.2.requestCostBounded C hZ,
    isPPT_real_exec_syncSig_execCut S 3 0 2 port hD.1 hD.2.requestCostBounded C hZ⟩

/-- Positive instantiation under `S.EUFCMA` on `activeSyncSigEnv` with scaling sampler
`κ ↦ pure (encUnary κ)` across `∅`, `{0}` (`{sender}`), `{1}` (`{non-sender}`), and `Finset.univ`,
covering both `fSyncSigWord` (`syncSigExecCutTarget`, including `Witness.isPPT_ideal_exec`) and
`fsyncSig` (`fsyncSigExecCutTarget`), plus the `n = 1, rounds = 0` boundary. -/
private theorem test_syncSig_execCut_positive_eufcma (S : WordSignatureScheme) (hS : S.EUFCMA) :
    let port := syncSigRealNetPort 3
    let D := dummyAdversary 3 (SyncSigRealQ 3) (SyncSigRealR 3)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (∀ C ∈ ([∅, {0}, {1}, Finset.univ] : List (Finset (Fin 3))),
      (syncSigExecCutTarget 3 0 2 port).Tests (syncSigPartyPort 3) port
        (syncSigSim S 3 0 2) C activeSyncSigEnv ∧
      (syncSigExecCutTarget 3 0 2 port).Tests (syncSigPartyPort 3) port
        (compSim (syncSigSim S 3 0 2) D) C activeSyncSigEnv ∧
      (fsyncSigExecCutTarget 3 0 2 port).Tests (syncSigPartyPort 3) port
        (syncSigSim S 3 0 2) C activeSyncSigEnv ∧
      (fsyncSigExecCutTarget 3 0 2 port).Tests (syncSigPartyPort 3) port
        (compSim (syncSigSim S 3 0 2) D) C activeSyncSigEnv ∧
      IsPPT encBool (fun κ z => exec (fSyncSigWord 3 0 2).toProtocol
        (syncSigSim S 3 0 2) C activeSyncSigEnv κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (syncSigProtocol S 3 0 2) D C activeSyncSigEnv) draw κ)
        (Computational.sampled (exec (fSyncSigWord 3 0 2).toProtocol
          (syncSigSim S 3 0 2) C activeSyncSigEnv) draw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (syncSigProtocol S 3 0 2) D C activeSyncSigEnv) draw κ)
        (Computational.sampled (exec (fsyncSig 3 0 2 (List Bool)).toProtocol
          (compSim (syncSigSim S 3 0 2) D) C activeSyncSigEnv) draw κ))) ∧
    Computational.EmulatesOn (syncSigPartyPort 3) port
      (syncSigExecCutSource 3 port) (syncSigExecCutTarget 3 0 2 port)
      (syncSigProtocol S 3 0 2) (fSyncSigWord 3 0 2).toProtocol ∧
    Computational.EmulatesOn (syncSigPartyPort 3) port
      (syncSigExecCutSource 3 port) (fsyncSigExecCutTarget 3 0 2 port)
      (syncSigProtocol S 3 0 2) (fsyncSig 3 0 2 (List Bool)).toProtocol ∧
    Computational.Witness (syncSigPartyPort 1) (syncSigRealNetPort 1)
      (syncSigExecCutSource 1 (syncSigRealNetPort 1))
      (syncSigExecCutTarget 1 0 0 (syncSigRealNetPort 1))
      (syncSigProtocol S 1 0 0) (fSyncSigWord 1 0 0).toProtocol
      (dummyAdversary 1 _ _) (syncSigSim S 1 0 0) := by
  intro port D draw
  have hD := syncSigExecCutSource_eligible_dummy 3
  have hdw := syncSig_execCut_dummy_witness S hS 3 0 2
  have haw := syncSig_execCut_admissible_witness S hS 3 0 2 port hD
  have hfdw := syncSig_execCut_fsyncSig_dummy_witness S hS 3 0 2
  have hfaw := syncSig_execCut_fsyncSig_admissible_witness S hS 3 0 2 port hD
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).isPPTOn
  refine ⟨fun C _ => ?_,
    syncSig_emulatesOn_execCut_admissible S hS 3 0 2 port,
    syncSig_emulatesOn_fsyncSig_execCut_admissible S hS 3 0 2 port,
    syncSig_execCut_dummy_witness S hS 1 0 0⟩
  have hZ : (syncSigExecCutSource 3 port).Tests (syncSigPartyPort 3) port D C activeSyncSigEnv :=
    ⟨activeSyncSigEnv_isPPT, activeSyncSigEnv_hasPolyCost⟩
  exact ⟨hdw.carry C _ hZ, haw.carry C _ hZ, hfdw.carry C _ hZ, hfaw.carry C _ hZ,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (syncSigInPort 3))
      (fSyncSigWord_isPPT 3 0 2).toProtocol hZ,
    hdw.close C _ hZ draw hdraw,
    hfaw.close C _ hZ draw hdraw⟩

/-! ### Echo-doubling adversary separation (`¬ AdversaryCap`, `#10521`) -/

private abbrev bitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder .bits .bits

/-- Stateless, zero-network-query adversary doubling every incoming bit string `w ↦ w ++ w`. -/
private def doubleAdv (NQ NR : Type) : Adversary 3 (List Bool) (List Bool) NQ NR :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun w _ => pure (w ++ w, ()) }

private theorem doubleAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (doubleAdv NQ NR).IsPPT net bitsPort := by
  let codec : WordCodec Unit := WordCodec.ofDecoder Decoder.unit
  have hbody : IsOraclePPTOn
      (encProd (encProd (encPPTParam 3) encUnit) bitsPort.query)
      (encProd bitsPort.reply encUnit)
      (fun x => ProbOracleComp.lowerWith (WordInterface.net net) x.1.1.replyBound
        (((doubleAdv NQ NR x.1.1.secParam x.1.1.corrupted).handle x.2).run x.1.2)) :=
    net.lowerWith_pure (by
      change ComputableInPolyTime (fun x : (PPTParam 3 × Unit) × List Bool => (x.2 ++ x.2, ()))
        (encProd (encProd (encPPTParam 3) encUnit) encBits) (encProd encBits encUnit)
      realize_ppt)
  refine ⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 3) (encOut := encBits)
      (codec.enc ())).isPPTOn
    handle := (PPTCertificate.ofDecoder_branch (iI := WordInterface.net net)
      Decoder.unit bitsPort hbody).of_eq fun _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
    growth := fun _ _ => 0
    growth_poly := .const 0
    preserve := fun _ _ _ _ hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact Nat.le_add_right _ _ }⟩

private theorem doubleAdv_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (doubleAdv NQ NR) where
  steady := by
    obtain ⟨c⟩ := doubleAdv_isPPT net
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton Unit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

/-- Strict-PPT environment iterating `κ + 1` sequential `queryAdv` calls starting from `[true]`. -/
private def iterEchoEnv {In Out : Type} :
    Environment 3 In Out (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$>
    OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
      (spec := execSpec 3 In Out (List Bool) (List Bool)) (Sum.inr w)) [true]

private theorem iterEchoEnv_isPPT {In Out : Type} (party : WordPort (Fin 3 × In) (Option Out)) :
    (iterEchoEnv (In := In) (Out := Out)).IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  have hrc : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1) encEnvParam encUnary := by
    realize_ppt
  have hq0 := iE.isOraclePPTOn_lowerWith_query
    (query := fun pair : EnvParam × List Bool => Sum.inr pair.2)
    (limit := fun pair => pair.1.replyBound)
    (.const (Sum.inr () : iE.Channel))
    (.snd encEnvParam encBits)
    (hrc.comp (.fst encEnvParam encBits))
  have hloop : IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
      OracleComp.iterate (e.secParam + 1)
        (fun w => ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := execSpec 3 In Out
            (List Bool) (List Bool)) (Sum.inr w))) [true] := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hcnt (.const [true])
      (hq0.of_eq fun _ => rfl)
      (by simpa only [encUnary_apply, List.length_replicate] using hrc.polyBounded_length)
      fun e _ _ hnext => ?_
    obtain ⟨u, hu, rfl⟩ := iE.exists_word_of_mem_support_lowerWith_query e.replyBound _ hnext
    exact hu.trans (Nat.le_add_left _ _)
  refine (hloop.map (.const true)).of_eq fun e => ?_
  rw [iterEchoEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  rfl

private theorem repliesFitOn_query_inv {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q >>= cont) s0 s) :
    ∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      (iE.reply q x.1.1).length ≤ L ∧
        RepliesFitOn m iI iE b L oracle (cont x.1.1) x.1.2 x.2 := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at h
  cases h with
  | pure _ _ _ => cases hp
  | coin _ => cases hp
  | query fits next =>
    cases hp
    exact fun x hx => ⟨fits x hx, next x hx⟩

private theorem repliesFitOn_double_iter {In Out NQ NR α : Type}
    (party : WordPort (Fin 3 × In) (Option Out))
    (net : WordPort NQ NR) (M : Machine (netSpec NQ NR) (netSpec (List Bool) (List Bool)))
    (s : M.State) (hstep : ∀ w, (M.handle w).run s = pure (w ++ w, s))
    (L k : ℕ) (w : List Bool)
    (cont : List Bool → ProbOracleComp (execSpec 3 In Out (List Bool) (List Bool)) α)
    (hfit : RepliesFitOn (liftAdversary M)
      (WordInterface.exec party net)
      (WordInterface.exec party bitsPort) 0 L
      (fun _ _ => PMF.pure ([], ()))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (Sum.inr u)) w >>= cont) s ()) :
    (0 < k → 2 ^ k * w.length ≤ L) ∧
      RepliesFitOn (liftAdversary M)
        (WordInterface.exec party net)
        (WordInterface.exec party bitsPort) 0 L
        (fun _ _ => PMF.pure ([], ()))
        (cont (Nat.iterate (fun u => u ++ u) k w)) s () := by
  induction k generalizing cont with
  | zero =>
    rw [OracleComp.iterate_zero, pure_bind] at hfit
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hfit⟩
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have hnext := (ih (fun u => ProbOracleComp.query (Sum.inr u) >>= cont) hfit).2
    let wₖ := Nat.iterate (fun u => u ++ u) k w
    have hinv := repliesFitOn_query_inv hnext
    let iI := WordInterface.exec party net
    let o : iI.Channel × List Bool → StateT Unit PMF (List Bool) := fun _ _ => PMF.pure ([], ())
    have hrun : (((liftAdversary (n := 3) (In := In) (Out := Out) M).handle (Sum.inr wₖ)).run s) =
        pure (wₖ ++ wₖ, s) := by
      rw [liftAdversary_handle_inr, hstep, Machine.liftRightProgram_pure]
    have hpure : ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI 0 (pure (wₖ ++ wₖ, s))) () =
        PMF.pure ((wₖ ++ wₖ, s), ()) := by
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    have heval : ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0
        (((liftAdversary (n := 3) (In := In) (Out := Out) M).handle (Sum.inr wₖ)).run s)) () =
        PMF.pure ((wₖ ++ wₖ, s), ()) :=
      (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0 p) ())
        hrun).trans hpure
    have hmem : ((wₖ ++ wₖ, s), ()) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0
        (((liftAdversary (n := 3) (In := In) (Out := Out) M).handle (Sum.inr wₖ)).run s))
          ()).support :=
      heval.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
    obtain ⟨hlen, hrest⟩ := hinv _ hmem
    have hlen' : (wₖ ++ wₖ).length ≤ L := hlen
    have hwk : ∀ j (u : List Bool),
        (Nat.iterate (fun v => v ++ v) j u).length = 2 ^ j * u.length := by
      intro j
      induction j with
      | zero =>
        intro u
        simp
      | succ j ihj =>
        intro u
        rw [Function.iterate_succ_apply, ihj, List.length_append, pow_succ]
        ring
    refine ⟨fun _ => ?_, by simpa only [wₖ, Function.iterate_succ_apply'] using hrest⟩
    rw [List.length_append, hwk k w] at hlen'
    have hpow : 2 ^ (k + 1) * w.length = 2 ^ k * w.length + 2 ^ k * w.length := by ring
    omega

private theorem not_adversaryCap_of_double {In Out NQ NR : Type}
    (party : WordPort (Fin 3 × In) (Option Out)) (net : WordPort NQ NR)
    (Adv : Adversary 3 (List Bool) (List Bool) NQ NR) (C : Finset (Fin 3))
    (hAdv : ∀ κ, ∃ s : (Adv κ C).State, s ∈ (Adv κ C).init.eval.support ∧
      ∀ w, ((Adv κ C).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap party net bitsPort Adv C iterEchoEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hcapLe : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s, hs, hstep⟩ := hAdv κ
  have hfit := hreach ⟨κ, 0, []⟩ Unit (fun _ _ => PMF.pure ([], ())) () s hs
  rw [iterEchoEnv, map_eq_bind_pure_comp] at hfit
  have hge := (repliesFitOn_double_iter party net (Adv κ C) s hstep
    (cap ⟨κ, 0, []⟩) (κ + 1) [true] _ hfit).1 (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hge
  omega

/-- Echo-doubling separation at `n = 3, sender = 0, rounds = 2, C = {0, 1}` (`#10521`):
`doubleAdv` is a non-dummy `SteadyAdversaryAdmissible` strict-PPT adversary (accepted with a
1-query `z`-reading environment), and uncapped `syncSigTarget` accepts `(doubleSim, C, iterEchoEnv)`
and `(compSim (syncSigSim ...) doubleReal, C, iterEchoEnv)`, whereas `¬ AdversaryCap` holds for
`doubleReal`, `doubleSim`, and `compSim (syncSigSim ...) doubleReal`, so `syncSigExecCutSource`,
`syncSigExecCutTarget`, and `fsyncSigExecCutTarget` all reject `iterEchoEnv`. -/
private theorem test_syncSig_execCut_echo_doubling_separation :
    let C : Finset (Fin 3) := {0, 1}
    let party := syncSigPartyPort 3
    let S := UCSyncSig.tagWordSig
    let doubleReal := doubleAdv (SyncSigRealQ 3) (SyncSigRealR 3)
    let doubleSim := doubleAdv (SyncSigIdealQ 3) (SyncSigIdealR 3)
    let comp := compSim (syncSigSim S 3 0 2) doubleReal
    let onePingEnv : Environment 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
        (List Bool) (List Bool) := fun _ z => (fun _ => true) <$> queryAdv z
    (syncSigExecCutSource 3 bitsPort).Eligible bitsPort doubleReal ∧
      IsPPT encBool (fun κ z => exec (fSyncSigWord 3 0 2).toProtocol comp C onePingEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (syncSigProtocol S 3 0 2) doubleReal C onePingEnv κ z) ∧
      (syncSigTarget 3 (List Bool) (List Bool)).Eligible bitsPort doubleSim ∧
      (syncSigTarget 3 (List Bool) (List Bool)).Tests party bitsPort doubleSim C iterEchoEnv ∧
      (syncSigTarget 3 (List Bool) (List Bool)).Tests party bitsPort comp C iterEchoEnv ∧
      ¬ Computational.AdversaryCap party (syncSigRealNetPort 3) bitsPort doubleReal C iterEchoEnv ∧
      ¬ Computational.AdversaryCap party (syncSigIdealNetPort 3) bitsPort doubleSim C iterEchoEnv ∧
      ¬ Computational.AdversaryCap party (syncSigIdealNetPort 3) bitsPort comp C iterEchoEnv ∧
      ¬ (syncSigExecCutTarget 3 0 2 bitsPort).Tests party bitsPort doubleSim C iterEchoEnv ∧
      ¬ (syncSigExecCutTarget 3 0 2 bitsPort).Tests party bitsPort comp C iterEchoEnv ∧
      ¬ (fsyncSigExecCutTarget 3 0 2 bitsPort).Tests party bitsPort comp C iterEchoEnv ∧
      ¬ (syncSigExecCutSource 3 bitsPort).Tests party bitsPort doubleReal C iterEchoEnv := by
  intro C party S doubleReal doubleSim comp onePingEnv
  have hReal : (syncSigExecCutSource 3 bitsPort).Eligible bitsPort doubleReal :=
    ⟨doubleAdv_isPPT _, doubleAdv_steady _⟩
  let iE := WordInterface.exec party bitsPort
  have hOnePPT : onePingEnv.IsPPT party bitsPort :=
    (iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => (Sum.inr e.aux : (Fin 3 × SyncSigIn 3 (List Bool)) ⊕ List Bool))
      (.const (Sum.inr () : iE.Channel))
      (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by realize_ppt)
      (show ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary by realize_ppt)
      (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true))).of_eq fun _ => by
        simp only [iE, onePingEnv, queryAdv, map_eq_bind_pure_comp, Function.comp_def]
  have hOne : (syncSigExecCutSource 3 bitsPort).Tests party bitsPort doubleReal C onePingEnv :=
    ⟨hOnePPT, fun p => p.2.length + 1, by realize_ppt, fun _ z =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost) (Sum.inr (Sum.inr z)))⟩
  have hNoReal := not_adversaryCap_of_double party (syncSigRealNetPort 3) doubleReal C
    fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩
  have hNoSim := not_adversaryCap_of_double party (syncSigIdealNetPort 3) doubleSim C
    fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩
  have hNoComp := not_adversaryCap_of_double party (syncSigIdealNetPort 3) comp C fun κ => by
    obtain ⟨sSim, hsSim⟩ := (syncSigSim S 3 0 2 κ C).init.eval.support_nonempty
    refine ⟨((), sSim), ?_, fun _ => rfl⟩
    simp only [comp, compSim, Machine.comp, doubleReal, doubleAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    exact (PMF.mem_support_bind_iff _ _ ((), sSim)).mpr
      ⟨sSim, hsSim, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  exact ⟨hReal,
    isPPT_ideal_exec_syncSig_execCut S 3 0 2 bitsPort hReal.1 hReal.2.requestCostBounded C hOne,
    isPPT_real_exec_syncSig_execCut S 3 0 2 bitsPort hReal.1 hReal.2.requestCostBounded C hOne,
    ⟨doubleAdv_isPPT _, trivial⟩,
    ⟨iterEchoEnv_isPPT party, trivial⟩,
    ⟨iterEchoEnv_isPPT party, trivial⟩,
    hNoReal, hNoSim, hNoComp,
    fun h => hNoSim h.2.1,
    fun h => hNoComp h.2.1,
    fun h => hNoComp h.2.1,
    fun h => hNoReal (execCap_syncSigProtocol_of_cost S 3 0 2 bitsPort
      hReal.1 hReal.2.requestCostBounded C iterEchoEnv h.2).1⟩

/-! ### Non-steady adversary witnessing minimal `AdversaryRequestCostBounded` hypothesis -/

/-- Strict-PPT, constant-request-cost adversary that queries a fixed `q0` (e.g. `inspectKey 0`),
returns its previously saved encoded reply, and saves the newly received encoded reply as its state
(hence NOT `SteadyAdversaryAdmissible`). -/
private def saveKeyAdvOn {NQ : Type} (net : WordPort NQ (SyncSigRealR 3)) (q0 : NQ) :
    Adversary 3 (List Bool) (List Bool) NQ (SyncSigRealR 3) :=
  fun _ _ =>
    { State := List Bool
      init := pure []
      handle := fun _ s => do
        let r ← ProbOracleComp.query (spec := netSpec NQ (SyncSigRealR 3)) q0
        pure (s, net.reply r) }

private theorem saveKeyAdvOn_isPPT {NQ : Type} (net : WordPort NQ (SyncSigRealR 3)) (q0 : NQ) :
    (saveKeyAdvOn net q0).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let iE := WordInterface.net bitsPort
  let EArg := encHandlerCall (encPPTParam 3) (encFinite iE.Channel) encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 3)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0)) (by
      unfold EArg encHandlerCall
      fun_prop)
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) fun x =>
      (fun w => (x.2.2, w)) <$> (iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0)) :=
    hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 3) encBits).polyBounded_length
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const (encIn := encPPTParam 3) (encOut := encBits)
      ([] : List Bool)).isPPTOn.congr fun _ => by
        dsimp only [saveKeyAdvOn]
        simp only [map_pure]
        rfl
    handle := hmap.of_eq fun x => by
      dsimp only [wordHandle, saveKeyAdvOn, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
    preserve := fun p _ _ y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [saveKeyAdvOn, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  subst hyz
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  change (encBits (net.reply (iN.decodeReply q0 u))).length ≤ _
  rw [encBits_apply]
  exact hb.trans (Nat.le_add_left _ _)

private theorem saveKeyAdvOn_costBounded {NQ : Type} (net : WordPort NQ (SyncSigRealR 3))
    (q0 : NQ) : AdversaryRequestCostBounded net bitsPort (saveKeyAdvOn net q0) :=
  ⟨fun _ _ => (net.query q0).length + 1,
    .const _, fun _ _ _ =>
      ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net net).requestCost)
        (Sum.inr q0)).bind
        fun _ => .pure _ 0).mono (by simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_saveKeyAdvOn {NQ : Type} (net : WordPort NQ (SyncSigRealR 3)) (q0 : NQ) :
    ¬ SteadyAdversaryAdmissible net bitsPort (saveKeyAdvOn net q0) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s0 : (saveKeyAdvOn net q0 0 ∅).State := []
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let m := 2 * L + 1
  let keyR (f : Fin m → Bool) : SyncSigRealR 3 := .inr (.inr (.inr (.key (some (List.ofFn f)))))
  let replyOf (f : Fin m → Bool) : List Bool := net.reply (keyR f)
  let cap := (Finset.univ : Finset (Fin m → Bool)).sup fun f => (replyOf f).length
  let req0 : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  have hlen : ∀ f : Fin m → Bool, ((cert.codec 0 ∅).enc (replyOf f)).length ≤ L := fun f => by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle (saveKeyAdvOn net q0) (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [saveKeyAdvOn, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf f),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨keyR f,
          (WordInterface.net net).mem_support_lowerWith_query
            q0 (keyR f) cap
            (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f)), ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve ⟨0, cap, ∅⟩ req0 s0 _ hmem).trans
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
    have hdec := congrArg net.replyDecoder.decode ((cert.codec 0 ∅).enc.injective hw)
    simp only [replyOf, keyR, net.replyDecoder.decode_enc, Sum.inr.injEq,
      SyncNetBackR.key.injEq, Option.some.injEq] at hdec
    exact List.ofFn_injective hdec
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  have hm : (L + 1) * 2 ^ L < 2 ^ m := calc
    (L + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private abbrev saveKeyAdv :=
  saveKeyAdvOn (syncSigRealNetPort 3) (.inr (.inr (.inr (.inspectKey 0))))

/-- Multi-activation `(κ, z)`-reading `bitsPort` environment exercising `saveKeyAdv` (first
registering sender `0`'s key via `sendRound`, then triggering two `saveKeyAdv` calls so the second
returns the saved key reply). -/
private def bitsPollEnv :
    Environment 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
      (List Bool) (List Bool) := fun κ z => do
  let _ ← queryParty 0 (.sendRound 0 {⟨activeMsg κ z, [0]⟩})
  let _ ← queryAdv z
  let saved ← queryAdv [true]
  return saved.headD false

private theorem bitsPollEnv_tests (A : ExecAdversary 3 (SyncSigIn 3 (List Bool))
    (SyncSigOut 3 (List Bool)) (SyncSigFullNetQ 3) (SyncSigFullNetR 3) (List Bool) (List Bool))
    (C : Finset (Fin 3)) :
    (syncSigExecCutSource 3 bitsPort).Tests (syncSigPartyPort 3) bitsPort A C bitsPollEnv := by
  let iE := WordInterface.exec (syncSigPartyPort 3) bitsPort
  refine ⟨?_, ?_⟩
  · have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have hmsg : ComputableInPolyTime (fun e : EnvParam => activeMsg e.secParam e.aux)
        encEnvParam encBits := activeMsg_poly (by fun_prop) (by fun_prop)
    have hq3 : IsOraclePPTOn encEnvParam encBits fun e =>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (Sum.inr ([true] : List Bool))) :=
      IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
        (.const (Sum.inr ())) (.const [true]) hlim)
    have htail := iE.isOraclePPTOn_lowerWith_bind
      (k := fun _ saved => pure (saved.headD false)) hq3
      (iE.isOraclePPTOn_lowerWith_pure
        (show ComputableInPolyTime (fun p : EnvParam × List Bool => p.2.headD false)
          (encProd encEnvParam encBits) encBool by realize_ppt))
    have hq2 := iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => Sum.inr e.aux) (.const (Sum.inr ()))
      (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by fun_prop) hlim htail
    let q1 (e : EnvParam) : (Fin 3 × SyncSigIn 3 (List Bool)) ⊕ List Bool :=
      Sum.inl (0, .sendRound 0 {⟨activeMsg e.secParam e.aux, [0]⟩})
    have hsend : ComputableInPolyTime (fun e => iE.request (q1 e)) encEnvParam encBits :=
      activeSendReq_poly.comp hmsg
    have hq1 := iE.isOraclePPTOn_lowerWith_queryIgnore q1
      (.const (Sum.inl () : iE.Channel)) hsend hlim hq2
    exact hq1
  · have hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => activeMsg p.1 p.2)
        (encProd encUnary encBits) encBits := activeMsg_poly (.fst _ _) (.snd _ _)
    have hs := ComputableInPolyTime.length_bits.comp (activeSendReq_poly.comp hmsg)
    have hz := ComputableInPolyTime.length_bits.comp (.snd encUnary encBits)
    exact ⟨fun p =>
        (((syncSigPartyPort 3).query (0, .sendRound 0 {⟨activeMsg p.1 p.2, [0]⟩})).length + 1) +
        ((p.2.length + 1) + (2 + 0)),
      (hs.unary_add' (.const 1)).unary_add'
        ((hz.unary_add' (.const 1)).unary_add' (.const (2 + 0))),
      fun _ _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- Minimal-hypothesis witness: `saveKeyAdv` is strict PPT and `AdversaryRequestCostBounded` yet
`¬ SteadyAdversaryAdmissible` (hence ineligible for `syncSigExecCutSource`), and
`execCap_syncSigProtocol_of_cost`, `execCap_fSyncSigWord_compSim_syncSigSim_of_cost`,
`isPPT_real_exec_syncSig_execCut`, and `isPPT_ideal_exec_syncSig_execCut` all accept it
unconditionally on `bitsPollEnv`. Also witnesses that `forgeTagEnv` (which forwards an untruncated
`inspectKey` reply into `inject`) is admitted by `syncSigSource` yet rejected by
`syncSigExecCutSource`. -/
private theorem test_syncSig_execCut_nonsteady_minimal_hyp :
    let S := UCSyncSig.tagWordSig
    ¬ SteadyAdversaryAdmissible (syncSigRealNetPort 3) bitsPort saveKeyAdv ∧
    ¬ (syncSigExecCutSource 3 bitsPort).Eligible bitsPort saveKeyAdv ∧
    Computational.ExecCap (syncSigPartyPort 3) (syncSigFullNetPort 3) bitsPort
      (syncSigProtocol S 3 0 2) saveKeyAdv {1} bitsPollEnv ∧
    Computational.ExecCap (syncSigPartyPort 3) (syncSigBackPort 3) bitsPort
      (fSyncSigWord 3 0 2).toProtocol (compSim (syncSigSim S 3 0 2) saveKeyAdv) {1} bitsPollEnv ∧
    IsPPT encBool (fun κ z => exec (syncSigProtocol S 3 0 2) saveKeyAdv {1} bitsPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fSyncSigWord 3 0 2).toProtocol
      (compSim (syncSigSim S 3 0 2) saveKeyAdv) {1} bitsPollEnv κ z) ∧
    (syncSigSource S 2 0 1 (syncSigRealNetPort 2)).Tests (syncSigPartyPort 2) (syncSigRealNetPort 2)
      (dummyAdversary 2 _ _) {1} UCSyncSig.forgeTagEnv ∧
    ¬ (syncSigExecCutSource 2 (syncSigRealNetPort 2)).Tests (syncSigPartyPort 2)
      (syncSigRealNetPort 2) (dummyAdversary 2 _ _) {1} UCSyncSig.forgeTagEnv := by
  intro S
  have hZ := bitsPollEnv_tests saveKeyAdv {1}
  have hP := saveKeyAdvOn_isPPT (syncSigRealNetPort 3) (.inr (.inr (.inr (.inspectKey 0))))
  have hC := saveKeyAdvOn_costBounded (syncSigRealNetPort 3) (.inr (.inr (.inr (.inspectKey 0))))
  have hNS := not_steady_saveKeyAdvOn (syncSigRealNetPort 3) (.inr (.inr (.inr (.inspectKey 0))))
  refine ⟨hNS, fun h => hNS h.2,
    execCap_syncSigProtocol_of_cost S 3 0 2 bitsPort hP hC {1} bitsPollEnv hZ.2,
    execCap_fSyncSigWord_compSim_syncSigSim_of_cost S 3 0 2 bitsPort hP hC {1} bitsPollEnv hZ.2,
    isPPT_real_exec_syncSig_execCut S 3 0 2 bitsPort hP hC {1} hZ,
    isPPT_ideal_exec_syncSig_execCut S 3 0 2 bitsPort hP hC {1} hZ,
    UCSyncSig.forgeTagEnv_tests_syncSigSource, ?_⟩
  rintro ⟨-, B, -, hB⟩
  let M := B (0, [])
  let bigPk : List Bool := List.replicate (M + 1) true
  have h0 := hB 0 []
  dsimp only [UCSyncSig.forgeTagEnv, UCSyncSig.forgeTagEnvWith, queryParty, queryAdv,
    ProbOracleComp.query, OracleComp.query] at h0
  have h1 := ((OracleComp.IsCostBounded.liftBind_iff.mp h0).2 none).mono (Nat.sub_le _ _)
  have h2 := ((OracleComp.IsCostBounded.liftBind_iff.mp h1).2
    (.inr (.inr (.inr (.key (some bigPk)))))).mono (Nat.sub_le _ _)
  have h3 : ((syncSigRealNetPort 2).query
      (.inr (.inr (.inr (.inject 0 ⟨[false], [⟨0, bigPk ++ [false]⟩]⟩))))).length + 1 ≤ M :=
    (OracleComp.IsCostBounded.liftBind_iff.mp h2).1
  have hge : (encSyncSignedChain 2 ⟨[false], [⟨0, bigPk ++ [false]⟩]⟩).length ≤
      ((syncNetBackPort 2).query (.inject 0 ⟨[false], [⟨0, bigPk ++ [false]⟩]⟩)).length := by
    change _ ≤ (encSilentOption (encSum (encFinEnum (Fin 2))
      (encSum (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin 2)) (encSyncSignedChain 2))))
      (some (.inr (.inr (0, ⟨[false], [⟨0, bigPk ++ [false]⟩]⟩))))).length
    enc_len
  have hsc : M + 1 ≤ (encSyncSignedChain 2 ⟨[false], [⟨0, bigPk ++ [false]⟩]⟩).length := by
    rw [length_encSyncSignedChain, Cslib.Encoding.length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, length_encSyncSignedEntry, List.length_append, bigPk, List.length_replicate]
    omega
  change ((syncNetBackPort 2).query
    (.inject 0 ⟨[false], [⟨0, bigPk ++ [false]⟩]⟩)).length + 3 + 1 ≤ M at h3
  omega

/-! ### Falsification without `S.EUFCMA` under `syncSigExecCutSource` -/

/-- Request-cost-bounded variant of `forgeTagEnv`: it recomputes the honest key from `κ` instead of
forwarding the untruncated `inspectKey` reply. -/
private abbrev forgeTagCostEnv :
    Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) := UCSyncSig.forgeTagEnvWith fun κ _ => true :: encUnary κ

private theorem forgeTagCostEnv_tests :
    (syncSigExecCutSource 2 (syncSigRealNetPort 2)).Tests (syncSigPartyPort 2)
      (syncSigRealNetPort 2) (dummyAdversary 2 _ _) {1} forgeTagCostEnv := by
  have hkey : ComputableInPolyTime (fun p : ℕ × List Bool => true :: encUnary p.1)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (.const [true]) (ComputableInPolyTime.fst _ _).encoding_comp
  have hi := ComputableInPolyTime.length_bits.comp (UCSyncSig.forgeTagInjectReq_poly.comp hkey)
  let c1 := ((syncSigPartyPort 2).query (0, .sendRound 0 {⟨[true], [0]⟩})).length + 1
  let c2 := ((syncSigRealNetPort 2).query (.inr (.inr (.inr (.inspectKey 0))))).length + 1
  let c4 := ((syncSigRealNetPort 2).query (.inr (.inr (.inr .advanceRound)))).length + 1
  let c5 := ((syncSigPartyPort 2).query (0, .readInbox)).length + 1
  exact ⟨UCSyncSig.forgeTagEnv_isPPT hkey, fun p =>
    c1 + (c2 + ((((syncSigRealNetPort 2).query (.inr (.inr (.inr (.inject 0
      ⟨[false], [⟨0, (true :: encUnary p.1) ++ [false]⟩]⟩))))).length + 1) + (c4 + (c5 + 0)))),
    (ComputableInPolyTime.const c1).unary_add' ((ComputableInPolyTime.const c2).unary_add'
      ((hi.unary_add' (.const 1)).unary_add' (.const (c4 + (c5 + 0))))),
    fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- `S.EUFCMA` cannot be dropped from `syncSig_emulatesOn_execCut_admissible`: on the forgeable
`tagWordSig` with `n = 2, sender = 0, rounds = 1`, emulation fails under `syncSigExecCutSource`
itself, witnessed by `forgeTagCostEnv` at `C = {1}`. -/
private theorem not_emulatesOn_execCut_tagWordSig :
    ¬ Computational.EmulatesOn (syncSigPartyPort 2) (syncSigRealNetPort 2)
      (syncSigExecCutSource 2 (syncSigRealNetPort 2))
      (syncSigExecCutTarget 2 0 1 (syncSigRealNetPort 2))
      (syncSigProtocol UCSyncSig.tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol :=
  UCSyncSig.not_emulatesOn_of_forgeTagEnv (fun _ => rfl) (syncSigExecCutSource_eligible_dummy 2)
    forgeTagCostEnv_tests

end CslibFrontierTests.Crypto.UCSyncSigExecCut

/-! ## Tests for multi-session shared-key `SyncSig` (`MultiWordProtocol`, `MultiWordCertificates`,
`MultiWordSim`) -/

namespace CslibFrontierTests.Crypto.UCMultiSyncSig

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.DolevStrong
  (MultiSyncSigIn MultiSyncSigBackQ MultiSyncSigWordState multiSyncSigInPort multiSyncSigPartyPort
    multiSyncSigBackPort multiSyncSigIdealNetPort fMultiSyncSigWord fMultiSyncSigWord_isPPT
    syncSigInFits)
open scoped NNReal

private abbrev tagS : WordSignatureScheme := UCSyncSig.tagWordSig
private def pk0 : List Bool := [true]

private theorem tagS_pk0_mem : (pk0, pk0) ∈ (tagS.keyGen 0).eval.support := by
  simp [tagS, UCSyncSig.tagWordSig, pk0, encUnary_apply]

private def mkBoundedKeys (n : ℕ) (C : Finset (Fin n)) : SyncSigBoundedKeys tagS n 0 where
  keys i := if i ∈ C then ⟨[], []⟩ else ⟨pk0, pk0⟩
  bounded i := by
    by_cases hi : i ∈ C
    · simp [hi]
    · simpa [hi] using syncSigKeyBound_ge tagS tagS_pk0_mem

private theorem tagS_signBatch_empty {n : ℕ} (k : MultiBCSid n) (i : Fin n) (sk : List Bool)
    (pks : Fin n → Option (List Bool)) (prev : Finset (SyncSignedChain n)) :
    signRoundBatch (taggedWordSig tagS k) k.sender i sk 0 pks prev ∅ = pure ∅ := by
  have hvc : validSendChains (taggedWordSig tagS k) k.sender i 0 pks prev ∅ = ∅ :=
    Finset.eq_empty_of_forall_notMem fun ch h => by
      dsimp only [validSendChains] at h
      exact Finset.notMem_empty ch (Finset.mem_of_mem_filter ch h)
  simp [signRoundBatch, signRoundBatchM, validSendList, hvc, sortedFinsetList, assembleSignedBatch]

private theorem tagS_signBatch_single {n : ℕ} (k : MultiBCSid n) (msg : List Bool)
    (pks : Fin n → Option (List Bool)) (prev : Finset (SyncSignedChain n)) :
    signRoundBatch (taggedWordSig tagS k) k.sender k.sender pk0 0 pks prev
        {⟨msg, [k.sender]⟩} =
      pure {⟨msg, [⟨k.sender, pk0 ++ tagSyncSigMsg k msg⟩]⟩} := by
  have hvc : validSendChains (taggedWordSig tagS k) k.sender k.sender 0 pks prev
      {⟨msg, [k.sender]⟩} = {⟨msg, [k.sender]⟩} := by
    simp [validSendChains, Finset.filter_singleton, canSendFrom]
  simp only [signRoundBatch, signRoundBatchM, validSendList, hvc, sortedFinsetList_singleton]
  simp [taggedWordSig, tagS, UCSyncSig.tagWordSig, assembleSignedBatch, extendSignedChain]

/-- Cross-session domain separation: a `taggedWordSig` signature and `SyncSignedChain` created in
session `⟨0, 0⟩` verify in `⟨0, 0⟩` and fail in both `⟨1, 0⟩` (different `sid`) and `⟨0, 1⟩` (same
`sid`, different `sender`). -/
private theorem test_taggedWordSig_domain_separation :
    let k00 : MultiBCSid 3 := ⟨0, 0⟩
    let k10 : MultiBCSid 3 := ⟨1, 0⟩
    let k01 : MultiBCSid 3 := ⟨0, 1⟩
    let msg : List Bool := [true, false]
    let sig := pk0 ++ tagSyncSigMsg k00 msg
    let sc : SyncSignedChain 3 := ⟨msg, [⟨0, sig⟩]⟩
    let pks : Fin 3 → Option (List Bool) := fun _ => some pk0
    (taggedWordSig tagS k00).sign pk0 msg = pure sig ∧
      (taggedWordSig tagS k00).verify pk0 msg sig = true ∧
      (taggedWordSig tagS k10).verify pk0 msg sig = false ∧
      (taggedWordSig tagS k01).verify pk0 msg sig = false ∧
      sc.verify (taggedWordSig tagS k00) 0 pks 0 = true ∧
      sc.verify (taggedWordSig tagS k10) 0 pks 0 = false := by
  intro k00 k10 k01 msg sig sc pks
  have hne10 : tagSyncSigMsg k00 msg ≠ tagSyncSigMsg k10 msg := fun h => by
    have := (tagSyncSigMsg_injective h).1
    simp [k00, k10] at this
  have hne01 : tagSyncSigMsg k00 msg ≠ tagSyncSigMsg k01 msg := fun h => by
    have := (tagSyncSigMsg_injective h).1
    simp [k00, k01] at this
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [taggedWordSig, tagS, UCSyncSig.tagWordSig, sig]
  · simp [taggedWordSig, tagS, UCSyncSig.tagWordSig, sig, hne10]
  · simp [taggedWordSig, tagS, UCSyncSig.tagWordSig, sig, hne01]
  · simp [SyncSignedChain.verify, sc, pks, taggedWordSig, tagS, UCSyncSig.tagWordSig, sig]
  · simp [SyncSignedChain.verify, sc, pks, taggedWordSig, tagS, UCSyncSig.tagWordSig, sig, hne10]

/-- Session-cap guards (`cap = 0` and `k.sid ≥ cap`), `C = ∅` injection rejection, per-session
distinct rogue-key registration for a corrupted party, and `MultiBCTableWF` preservation on
`fMultiSyncNet` and `multiSyncSigProtocolStep`. -/
private theorem test_multiSyncNet_guards_and_rogue_keys :
    let k00 : MultiBCSid 2 := ⟨0, 0⟩
    let k10 : MultiBCSid 2 := ⟨1, 0⟩
    let k20 : MultiBCSid 2 := ⟨2, 0⟩
    let pkt : SyncSignedChain 2 := ⟨[true], []⟩
    let sZero : MultiSyncNetState 2 (SyncSignedChain 2) := MultiSyncNetState.init 0 {1}
    let sEmp : MultiSyncNetState 2 (SyncSignedChain 2) := MultiSyncNetState.init 2 ∅
    let s0 : MultiSyncNetState 2 (SyncSignedChain 2) := MultiSyncNetState.init 2 {1}
    let s1 := (s0.onInput 2 1 (k00, .registerKey [false, true])).2
    let s2 := (s1.onInput 2 1 (k10, .registerKey [false, false])).2
    let s3 := (s2.onBackdoor 2 (k00, .inject 0 pkt)).2
    let bk := mkBoundedKeys 2 {1}
    sZero.onInput 2 0 (k00, .readInbox) = (none, sZero) ∧
      sZero.onBackdoor 2 (k00, .inspectKey 0) = (.key none, sZero) ∧
      sZero.onBackdoor 2 (k00, .inspectParty 0) = (.partyView 0 false ∅, sZero) ∧
      sZero.onBackdoor 2 (k00, .inject 0 pkt) = (.injected false, sZero) ∧
      sZero.onBackdoor 2 (k00, .advanceRound) = (.advanced false, sZero) ∧
      multiSyncSigProtocolStep tagS 2 4 {1} (.inl (0, (k20, .readInbox))) (bk, s0) =
        pure (none, (bk, s0)) ∧
      multiSyncSigProtocolStep tagS 2 4 {1} (.inr (.inl (k20, .publishKey 0))) (bk, s0) =
        pure (.inl .ack, (bk, s0)) ∧
      (sEmp.onBackdoor 2 (k00, .inject 0 pkt)).1 = .injected false ∧
      (s3.getSession k00).pks 1 = some [false, true] ∧
      (s3.getSession k10).pks 1 = some [false, false] ∧
      MultiBCTableWF 2 s3.sessions ∧ s3.sessions.length ≤ 4 ∧
      (fMultiSyncNet 2 2 (fun _ => 2) (SyncSignedChain 2)).toProtocol.PolyBounded 0 := by
  intro k00 k10 k20 pkt sZero sEmp s0 s1 s2 s3 bk
  have hwf1 : MultiBCTableWF 2 s1.sessions :=
    MultiSyncNetState.wf_onInput 2 1 _ (MultiBCTableWF.nil 2)
  have hwf2 : MultiBCTableWF 2 s2.sessions := MultiSyncNetState.wf_onInput 2 1 _ hwf1
  have hwf3 : MultiBCTableWF 2 s3.sessions := MultiSyncNetState.wf_onBackdoor 2 _ hwf2
  refine ⟨by simp [MultiSyncNetState.onInput, sZero, MultiSyncNetState.init],
    by simp [MultiSyncNetState.onBackdoor, sZero, MultiSyncNetState.init, syncNetBackReject],
    by simp [MultiSyncNetState.onBackdoor, sZero, MultiSyncNetState.init, syncNetBackReject],
    by simp [MultiSyncNetState.onBackdoor, sZero, MultiSyncNetState.init, syncNetBackReject],
    by simp [MultiSyncNetState.onBackdoor, sZero, MultiSyncNetState.init, syncNetBackReject],
    by simp [multiSyncSigProtocolStep, s0, MultiSyncNetState.init, k20],
    by simp [multiSyncSigProtocolStep, multiSyncSigNetQFits, multiSyncSigNetReject, s0,
      MultiSyncNetState.init, k20],
    by simp [MultiSyncNetState.onBackdoor, sEmp, MultiSyncNetState.init,
      MultiSyncNetState.getSession, SyncNetState.onBackdoor, k00],
    ?_, ?_, hwf3, hwf3.length_le, fMultiSyncNet_polyBounded 2 2 _ _⟩
  · simp only [s3, s2, s1, MultiSyncNetState.getSession_onBackdoor,
      MultiSyncNetState.getSession_onInput]
    simp [s0, MultiSyncNetState.init, MultiSyncNetState.onInput, MultiSyncNetState.getSession,
      SyncNetState.onBackdoor_pks, SyncNetState.onInput, SyncNetState.registerKey, k00, k10]
  · simp only [s3, s2, s1, MultiSyncNetState.getSession_onBackdoor,
      MultiSyncNetState.getSession_onInput]
    simp [s0, MultiSyncNetState.init, MultiSyncNetState.onInput, MultiSyncNetState.getSession,
      SyncNetState.onInput, SyncNetState.registerKey, k00, k10]

/-- Payload-cap boundary: `msgCap = 0` rejects a 1-bit `sendRound` without mutating state while
accepting an empty payload; at `msgCap = 1` with `C = {1}`, opaque `fMultiSyncNet` accepts a
validly signed 2-bit injection (visible in corrupt party `1`'s raw `readInbox` after `advanceRound`)
while honest party `0`'s `multiSyncSigProtocolStep` `readInbox` filters it out. -/
private theorem test_multiSyncSig_msgCap_boundary :
    let k : MultiBCSid 2 := ⟨0, 0⟩
    let C : Finset (Fin 2) := {1}
    let bk := mkBoundedKeys 2 C
    let s0 : MultiSyncNetState 2 (SyncSignedChain 2) := MultiSyncNetState.init 1 C
    let ch1 : SyncSigChain 2 (List Bool) := ⟨[true], [0]⟩
    let sc1 : SyncSignedChain 2 := ⟨[true], [⟨0, pk0 ++ tagSyncSigMsg k [true]⟩]⟩
    let bigPkt : SyncSignedChain 2 :=
      ⟨[true, false], [⟨0, pk0 ++ tagSyncSigMsg k [true, false]⟩]⟩
    let net1 := ((({ corrupt := C } : SyncNetState 2 (SyncSignedChain 2)).registerKey 0
      pk0).onInput 1 0 (.sendRound 0 {sc1})).2
    let s1 : MultiSyncNetState 2 (SyncSignedChain 2) := { s0 with sessions := [(k, net1)] }
    let inj0 := s1.onBackdoor 1 (k, .inject 0 bigPkt)
    let inj1 := inj0.2.onBackdoor 1 (k, .inject 1 bigPkt)
    let adv := inj1.2.onBackdoor 1 (k, .advanceRound)
    multiSyncSigProtocolStep tagS 1 0 C (.inl (0, (k, .sendRound 0 {ch1}))) (bk, s0) =
        pure (none, (bk, s0)) ∧
      (Prod.fst <$> multiSyncSigProtocolStep tagS 1 0 C
        (.inl (0, (k, .sendRound 0 {⟨[], [0]⟩}))) (bk, s0)) = pure (some .ack) ∧
      inj0.1 = .injected true ∧ inj1.1 = .injected true ∧ adv.1 = .advanced true ∧
      bigPkt.verify (taggedWordSig tagS k) 0 (adv.2.getSession k).pks 0 = true ∧
      bigPkt ∈ (adv.2.getSession k).prevInbox 1 ∧
      (Prod.fst <$> multiSyncSigProtocolStep tagS 1 1 C
        (.inl (0, (k, .readInbox))) (bk, adv.2)) = pure (some (.inbox 1 {ch1})) := by
  intro k C bk s0 ch1 sc1 bigPkt net1 s1 inj0 inj1 adv
  have h0C : (0 : Fin 2) ∉ C := by decide
  have hne : C.Nonempty := ⟨1, by decide⟩
  have hnet1 : net1 = {
      corrupt := C, currentRound := 0, pks := Function.update (fun _ => none) 0 (some pk0)
      ready := Function.update (fun _ => false) 0 true
      outbox := Function.update (fun _ => ∅) 0 {sc1} } := by
    simp [net1, SyncNetState.onInput, SyncNetState.registerKey, h0C]
  let injF0 := Function.update (fun _ : Fin 2 => (∅ : Finset (SyncSignedChain 2))) 0 {bigPkt}
  let injF1 := Function.update injF0 1 {bigPkt}
  have hinj0 : inj0 = (.injected true,
      { s0 with sessions := [(k, { net1 with injected := injF0 })] }) := by
    simp [inj0, s1, s0, injF0, MultiSyncNetState.init, MultiSyncNetState.onBackdoor,
      MultiSyncNetState.getSession, SyncNetState.onBackdoor, hnet1, hne, k,
      Cslib.ForMathlib.List.upsertAssoc]
  have hinj1 : inj1 = (.injected true,
      { s0 with sessions := [(k, { net1 with injected := injF1 })] }) := by
    simp [inj1, hinj0, s0, injF1, injF0, MultiSyncNetState.init, MultiSyncNetState.onBackdoor,
      MultiSyncNetState.getSession, SyncNetState.onBackdoor, hnet1, hne, k,
      Cslib.ForMathlib.List.upsertAssoc]
  let netAdv : SyncNetState 2 (SyncSignedChain 2) := {
    corrupt := C, currentRound := 1, pks := Function.update (fun _ => none) 0 (some pk0)
    prevHonest := honestOutboxPkts C (Function.update (fun _ => ∅) 0 {sc1})
    prevInjected := injF1 }
  have hadv : adv = (.advanced true, { s0 with sessions := [(k, netAdv)] }) := by
    simp [adv, hinj1, s0, MultiSyncNetState.init, MultiSyncNetState.onBackdoor,
      MultiSyncNetState.getSession, SyncNetState.onBackdoor, hnet1, C, k, netAdv,
      Cslib.ForMathlib.List.upsertAssoc]
  have hget : adv.2.getSession k = netAdv := by simp [hadv, MultiSyncNetState.getSession]
  refine ⟨by simp [multiSyncSigProtocolStep, syncSigInFits, ch1], ?_,
    by simp [hinj0], by simp [hinj1], by simp [hadv], ?_, ?_, ?_⟩
  · simp [multiSyncSigProtocolStep, syncSigInFits, syncSigProtocolStep, s0, MultiSyncNetState.init,
      MultiSyncNetState.getSession, h0C, k, bk, mkBoundedKeys,
      tagS_signBatch_single k [], filterSyncSigOut]
  · simp [hget, netAdv, SyncSignedChain.verify, bigPkt, taggedWordSig, tagS, UCSyncSig.tagWordSig]
  · simp [hget, netAdv, injF1, SyncNetState.prevInbox]
  · simp only [multiSyncSigProtocolStep, h0C, not_false_eq_true, hadv, s0, MultiSyncNetState.init,
      syncSigInFits, and_self, ↓reduceIte, syncSigProtocolStep, MultiSyncNetState.getSession,
      List.lookup_cons, beq_self_eq_true, Option.getD_some, map_pure, Option.map_some,
      filterSyncSigOut, k, Nat.zero_lt_one]
    congr 3
    ext ch
    simp only [Finset.mem_filter, Finset.mem_image, verifiedInbox, netAdv, injF1, injF0,
      one_ne_zero, ↓reduceIte, Nat.sub_self, SyncNetState.prevInbox, Finset.mem_union,
      mem_honestOutboxPkts_iff, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨sc, ⟨⟨p, hp, hsc⟩ | rfl, _⟩, rfl⟩, hlen⟩
      · fin_cases p
        · simp [show sc = sc1 by simpa using hsc, sc1, ch1, SyncSignedChain.toChain]
        · exact absurd (by decide : (1 : Fin 2) ∈ C) hp
      · simp [bigPkt, SyncSignedChain.toChain] at hlen
    · rintro rfl
      refine ⟨⟨sc1, ⟨Or.inl ⟨0, h0C, by simp⟩, ?_⟩, rfl⟩, by simp [ch1]⟩
      simp [SyncSignedChain.verify, sc1, taggedWordSig, tagS, UCSyncSig.tagWordSig, k]

/-- Non-vacuity of `multiSyncSigProtocol_isPPT`, `multiSyncSigSim_isPPT`, and
`isPPT_compSim_multiSyncSigSim` on `tagWordSig` for degenerate `(n = 1, rounds = 0, cap = 0)`,
polynomial `cap κ = κ + 1`, and super-polynomial `cap κ = 2 ^ κ` (witnessing that
`PolynomiallyBounded cap` is not required). -/
private theorem test_multiSyncSig_isPPT_poly_and_exp_cap :
    (multiSyncSigProtocol tagS 1 0 (fun _ => 0) (fun _ => 0)).IsPPT
        (multiSyncSigPartyPort 1) (multiSyncSigFullNetPort 1) ∧
      (multiSyncSigProtocol tagS 2 2 (fun κ => κ + 1) id).IsPPT
        (multiSyncSigPartyPort 2) (multiSyncSigFullNetPort 2) ∧
      (multiSyncSigProtocol tagS 2 2 (fun κ => 2 ^ κ) (fun κ => 2 ^ κ)).IsPPT
        (multiSyncSigPartyPort 2) (multiSyncSigFullNetPort 2) ∧
      (multiSyncSigSim tagS 2 2 (fun κ => 2 ^ κ)).IsPPT
        (multiSyncSigIdealNetPort 2) (multiSyncSigRealNetPort 2) ∧
      (compSim (multiSyncSigSim tagS 2 2 (fun κ => 2 ^ κ))
        (dummyAdversary 2 _ _)).IsPPT
        (multiSyncSigIdealNetPort 2) (multiSyncSigRealNetPort 2) := by
  have hlin : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hexp : ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow
  exact ⟨multiSyncSigProtocol_isPPT tagS 1 0 (.const 0) (.const 0),
    multiSyncSigProtocol_isPPT tagS 2 2 hlin ComputableInPolyTime.unary_to_binary,
    multiSyncSigProtocol_isPPT tagS 2 2 hexp hexp,
    multiSyncSigSim_isPPT tagS 2 2 hexp,
    isPPT_compSim_multiSyncSigSim tagS 2 2 hexp
      (steadyAdversaryAdmissible_dummy 2 (multiSyncSigRealNetPort 2))⟩

/-- External instantiation of the exported polynomial-time routing, guard, rejection, tagging, and
`msgCap` inbox-filter certificates (plus `length_tagSyncSigMsg`). -/
private theorem test_multiSyncSig_computable_helpers :
    ComputableInPolyTime (fun p : MultiBCSid 2 × List Bool => tagSyncSigMsg p.1 p.2)
        (encProd (encMultiBCSid 2) encBits) encBits ∧
      ComputableInPolyTime (multiSyncSigFullNetQEquiv 2)
        (multiSyncSigFullNetPort 2).query
        (encProd (encMultiBCSid 2) (syncSigFullNetPort 2).query) ∧
      ComputableInPolyTime
        (fun p : (Finset (Fin 2) × ℕ) × MultiSyncSigFullNetQ 2 =>
          multiSyncSigNetQFits p.1.1 p.1.2 p.2)
        (encProd (encProd (encFinite (Finset (Fin 2))) encNat) (multiSyncSigFullNetPort 2).query)
        encBool ∧
      ComputableInPolyTime (multiSyncSigNetReject (n := 2))
        (multiSyncSigFullNetPort 2).query (multiSyncSigFullNetPort 2).reply ∧
      ComputableInPolyTime
        (fun p : ℕ × SyncSigOut 2 (List Bool) => filterSyncSigOut p.1 p.2)
        (encProd encNat (syncSigInPort 2).reply) (syncSigInPort 2).reply ∧
      (tagSyncSigMsg (⟨0, 1⟩ : MultiBCSid 2) [true, false]).length =
        2 * (encMultiBCSid 2 ⟨0, 1⟩).length + 3 :=
  ⟨computable_tagSyncSigMsg 2, computable_multiSyncSigFullNetQEquiv 2,
    computable_multiSyncSigNetQFits 2, computable_multiSyncSigNetReject 2,
    computable_filterSyncSigOut 2, length_tagSyncSigMsg ⟨0, 1⟩ [true, false]⟩

private theorem tagS_inbox_single {k : MultiBCSid 2} {msg : List Bool} (hm : msg.length ≤ 2)
    (pks : Fin 2 → Option (List Bool)) (hpk : pks k.sender = some pk0)
    (ob : Fin 2 → Finset (SyncSignedChain 2))
    (hob : ∀ p, ob p = if p = k.sender then
      {⟨msg, [⟨k.sender, pk0 ++ tagSyncSigMsg k msg⟩]⟩} else ∅) :
    (((verifiedInbox (taggedWordSig tagS k) k.sender pks 1
      (honestOutboxPkts ∅ ob ∪ ∅)).image SyncSignedChain.toChain).filter
        fun ch => ch.msg.length ≤ 2) = {⟨msg, [k.sender]⟩} := by
  ext ch
  simp only [Finset.mem_filter, Finset.mem_image, verifiedInbox, one_ne_zero, ↓reduceIte,
    Nat.sub_self, Finset.union_empty, mem_honestOutboxPkts_iff, Finset.notMem_empty,
    not_false_eq_true, true_and, hob, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨sc, ⟨⟨p, hp⟩, _⟩, rfl⟩, _⟩
    by_cases hpe : p = k.sender
    · simp only [hpe, ↓reduceIte, Finset.mem_singleton] at hp
      simp [hp, SyncSignedChain.toChain]
    · simp [hpe] at hp
  · rintro rfl
    refine ⟨⟨⟨msg, [⟨k.sender, pk0 ++ tagSyncSigMsg k msg⟩]⟩,
      ⟨⟨k.sender, by simp⟩, ?_⟩, rfl⟩, hm⟩
    simp [SyncSignedChain.verify, hpk, taggedWordSig, tagS, UCSyncSig.tagWordSig]

private def twoSessEnv :
    Environment 2 (MultiSyncSigIn 2) (SyncSigOut 2 (List Bool))
      (MultiSyncSigRealQ 2) (SyncSigRealR 2) := fun _ _ => do
  let k0 : MultiBCSid 2 := ⟨0, 0⟩
  let k1 : MultiBCSid 2 := ⟨0, 1⟩
  let _ ← queryParty 0 (k0, .sendRound 0 {⟨[true], [0]⟩})
  let _ ← queryParty 1 (k0, .sendRound 0 ∅)
  let _ ← queryParty 1 (k1, .sendRound 0 {⟨[false, true], [1]⟩})
  let _ ← queryParty 0 (k1, .sendRound 0 ∅)
  let _ ← queryAdv (.inr (.inr (.inr (k0, .advanceRound))))
  let _ ← queryAdv (.inr (.inr (.inr (k1, .advanceRound))))
  let r0 ← queryParty 1 (k0, .readInbox)
  let r1 ← queryParty 0 (k1, .readInbox)
  return decide (r0 = some (.inbox 1 {⟨[true], [0]⟩}) ∧
    r1 = some (.inbox 1 {⟨[false, true], [1]⟩}))

/-- Concrete two-session `C = ∅` execution delivering distinct payloads for distinct senders
`⟨0, 0⟩` and `⟨0, 1⟩` without cross-talk (both real and simulated ideal worlds return
`PMF.pure true`), plus `C = Finset.univ` exact equality and `closeTo_multiSyncSigReal_ideal` with a
cross-session freeze witness at `C = {1}`. -/
private theorem test_multiSyncSig_exec_and_coupling :
    let cap : ℕ → ℕ := fun _ => 2
    let mc : ℕ → ℕ := fun _ => 2
    let dummy := dummyAdversary 2 (MultiSyncSigRealQ 2) (SyncSigRealR 2)
    let k0 : MultiBCSid 2 := ⟨0, 0⟩
    let k1 : MultiBCSid 2 := ⟨1, 0⟩
    let keys1 := (mkBoundedKeys 2 {1}).keys
    let fg : SyncSigForgery 2 := ⟨0, [false], pk0 ++ tagSyncSigMsg k0 [false]⟩
    let latched : MultiSyncSigJointState 2 :=
      { multiSyncSigJointInit {1} with latch := some ⟨k0, fg⟩ }
    (exec (multiSyncSigProtocol tagS 2 1 cap mc) dummy ∅ twoSessEnv 0 []).eval = PMF.pure true ∧
      (exec (fMultiSyncSigWord 2 1 cap mc).toProtocol
        (compSim (multiSyncSigSim tagS 2 1 cap) dummy) ∅ twoSessEnv 0 []).eval = PMF.pure true ∧
      (exec (multiSyncSigProtocol tagS 2 1 cap mc) dummy Finset.univ twoSessEnv 0 []).eval =
        (exec (fMultiSyncSigWord 2 1 cap mc).toProtocol
          (compSim (multiSyncSigSim tagS 2 1 cap) dummy) Finset.univ twoSessEnv 0 []).eval ∧
      multiSyncSigFrozenStep tagS 1 2 2 {1} keys1 (.inl (0, (k1, .readInbox))) latched =
        PMF.pure (none, latched) ∧
      CloseTo
        ((ProbOracleComp.runWith (multiSyncSigRealStep tagS 1 2 2 {1} keys1)
          (twoSessEnv 0 []) (multiSyncSigJointInit {1})).map Prod.fst)
        ((ProbOracleComp.runWith (multiSyncSigIdealStep tagS 1 2 2 {1} keys1)
          (twoSessEnv 0 []) (multiSyncSigJointInit {1})).map Prod.fst)
        ((ProbOracleComp.runWith (multiSyncSigFrozenStep tagS 1 2 2 {1} keys1)
          (twoSessEnv 0 []) (multiSyncSigJointInit {1})).toOuterMeasure
          {x | x.2.latch.isSome = true}) := by
  intro cap mc dummy k0 k1 keys1 fg latched
  have hreal : (exec (multiSyncSigProtocol tagS 2 1 cap mc) dummy ∅ twoSessEnv 0 []).eval =
      PMF.pure true := by
    rw [eval_exec_multiSyncSigReal_eq_joint]
    have hkeys : (sampleHonestKeys tagS 2 0 ∅).eval = PMF.pure (fun _ => ⟨pk0, pk0⟩) := by
      simp only [sampleHonestKeys, Finset.notMem_empty, ↓reduceIte, tagS, UCSyncSig.tagWordSig,
        encUnary_apply, List.replicate_zero, map_pure, ProbComp.eval_pi_pure, pk0]
    have hne : (⟨0, 1⟩ : MultiBCSid 2) ≠ ⟨0, 0⟩ := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hall0 : ∀ i : Fin 2,
        Function.update (Function.update (fun _ => false) (0 : Fin 2) true) 1 true i = true :=
      fun i => by fin_cases i <;> rfl
    have hall1 : ∀ i : Fin 2,
        Function.update (Function.update (fun _ => false) (1 : Fin 2) true) 0 true i = true :=
      fun i => by fin_cases i <;> rfl
    have hs0 := tagS_signBatch_single (⟨0, 0⟩ : MultiBCSid 2) [true]
    have hs1 := tagS_signBatch_single (⟨0, 1⟩ : MultiBCSid 2) [false, true]
    have he0 := tagS_signBatch_empty (⟨0, 0⟩ : MultiBCSid 2)
    have he1 := tagS_signBatch_empty (⟨0, 1⟩ : MultiBCSid 2)
    dsimp only at hs0 hs1 he0 he1
    have hf0 : syncSigInFits 2 (.sendRound 0 ({⟨[true], [0]⟩} : Finset (SyncSigChain 2 _))) =
        true := by simp [syncSigInFits]
    have hf1 : syncSigInFits 2 (.sendRound 0 ({⟨[false, true], [1]⟩} : Finset (SyncSigChain 2 _))) =
        true := by simp [syncSigInFits]
    have hfe : syncSigInFits 2 (.sendRound 0 (∅ : Finset (SyncSigChain 2 _))) = true := by
      simp [syncSigInFits]
    have hfr : syncSigInFits 2 (.readInbox : SyncSigIn 2 (List Bool)) = true := rfl
    rw [hkeys, PMF.pure_bind]
    simp only [twoSessEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, multiSyncSigRealStep,
      multiSyncSigLiftJointStep, multiSyncSigJointInit, syncSigJointInit,
      MultiSyncSigJointState.updateSession, syncSigRealStep, syncSigRoutedProtoStep,
      syncSigProtocolStep, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk,
      routedPure_inr, SyncNetState.onInput, SyncNetState.onBackdoor, SyncNetState.registerKey,
      Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm,
      Finset.notMem_empty, not_false_eq_true, cap, mc, hf0, hf1, hfe, hfr, hs0, hs1, he0, he1,
      hall0, hall1, map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, decide_true,
      ↓reduceIte, and_self, Nat.zero_lt_succ, Option.map_some, filterSyncSigOut,
      implies_true, Function.update_of_ne h10, Function.update_of_ne h10.symm]
    have hin0 := tagS_inbox_single (k := (⟨0, 0⟩ : MultiBCSid 2)) (msg := [true]) (by decide)
      (Function.update (Function.update (fun _ => none) 0 (some pk0)) 1 (some pk0)) (by simp)
      (Function.update (Function.update (fun _ => ∅) 0
        {⟨[true], [⟨0, pk0 ++ tagSyncSigMsg (⟨0, 0⟩ : MultiBCSid 2) [true]⟩]⟩}) 1 ∅)
      (fun p => by fin_cases p <;> simp)
    have hin1 := tagS_inbox_single (k := (⟨0, 1⟩ : MultiBCSid 2)) (msg := [false, true]) (by decide)
      (Function.update (Function.update (fun _ => none) 1 (some pk0)) 0 (some pk0)) (by simp)
      (Function.update (Function.update (fun _ => ∅) 1
        {⟨[false, true], [⟨1, pk0 ++ tagSyncSigMsg (⟨0, 1⟩ : MultiBCSid 2) [false, true]⟩]⟩}) 0 ∅)
      (fun p => by fin_cases p <;> simp)
    dsimp only at hin0 hin1
    rw [Finset.union_empty] at hin0 hin1
    simp [SyncNetState.prevInbox, hin0, hin1]
  have hok : SyncSigKeysOk tagS 0 {1} keys1 := fun i hi => by
    have hi' : i ≠ 1 := by simpa using hi
    simpa [keys1, mkBoundedKeys, hi'] using tagS_pk0_mem
  exact ⟨hreal,
    (eval_exec_multiSyncSigProtocol_of_empty tagS 1 cap mc dummy twoSessEnv 0 []).symm.trans hreal,
    eval_exec_multiSyncSigProtocol_of_univ tagS 1 cap mc dummy twoSessEnv 0 [],
    by simp [multiSyncSigFrozenStep, latched, multiSyncSigExecDefault],
    closeTo_multiSyncSigReal_ideal hok (twoSessEnv 0 [])⟩

/-- Direct module-mode coverage of the exported key-bound, wire-length, step-unfolding, ideal-joint,
and promoted single-session `SyncSig` interfaces (with no privileged imports). -/
private theorem test_multiSyncSig_step_and_key_api :
    let cap : ℕ → ℕ := fun _ => 2
    let mc : ℕ → ℕ := fun _ => 2
    let C : Finset (Fin 2) := {1}
    let k0 : MultiBCSid 2 := ⟨0, 0⟩
    let bk := mkBoundedKeys 2 C
    let st : MultiSyncSigProtoState tagS 2 0 := (bk, MultiSyncNetState.init 2 C)
    let nq : MultiSyncSigFullNetQ 2 := .inl (k0, .publishKey 0)
    let q : (Fin 2 × MultiSyncSigIn 2) ⊕ MultiSyncSigRealQ 2 := .inr (.inr nq)
    let sq : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigRealQ 2 := .inl (0, .readInbox)
    let sS : MultiSyncSigSimState tagS 2 0 := { keys := bk }
    let l : MultiSyncSigLatch 2 := ⟨k0, ⟨0, [], []⟩⟩
    (∃ c d, ∀ κ, syncSigKeyBound tagS κ = c * (κ + 1) ^ d) ∧
      ComputableInPolyTime (syncSigKeyBound tagS) encUnary encUnary ∧
      (∀ keys ∈ (sampleHonestKeys tagS 2 0 C).eval.support, SyncSigKeysBounded tagS 0 keys) ∧
      SyncSigBoundedKeys.keys <$> sampleHonestKeysBounded tagS 2 0 C =
        sampleHonestKeys tagS 2 0 C ∧
      (multiSyncSigFullNetQEquiv 2 nq).1.sid < 2 ∧
      2 * (encMultiBCSid 2 (multiSyncSigFullNetQEquiv 2 nq).1).length +
        ((syncSigFullNetPort 2).query (multiSyncSigFullNetQEquiv 2 nq).2).length + 1 ≤
        ((multiSyncSigFullNetPort 2).query nq).length ∧
      (multiSyncSigProtocol tagS 2 1 cap mc 0 C).init =
        (fun b => ((b, MultiSyncNetState.init 2 C) : MultiSyncSigProtoState tagS 2 0)) <$>
          sampleHonestKeysBounded tagS 2 0 C ∧
      ((multiSyncSigProtocol tagS 2 1 cap mc 0 C).handle (.inr nq)).run st =
        ProbOracleComp.sample (multiSyncSigProtocolStep tagS 1 2 C (.inr nq) st) ∧
      Machine.closeEval
          (((corruptRouter C (multiSyncSigProtocol tagS 2 1 cap mc 0 C)).handle q).run st) =
        (multiSyncSigRoutedProtoStep tagS 1 2 C bk.keys q st.2).eval.map
          (fun r => (r.1, (bk, r.2))) ∧
      (exec (fMultiSyncSigWord 2 1 cap mc).toProtocol
          (multiSyncSigSim tagS 2 1 cap) C twoSessEnv 0 []).eval =
        (sampleHonestKeys tagS 2 0 C).eval.bind (fun keys =>
          (ProbOracleComp.runWith (multiSyncSigIdealStep tagS 1 2 2 C keys)
            (twoSessEnv 0 []) (multiSyncSigJointInit C)).map Prod.fst) ∧
      sS.getSession C k0 = { corrupt := C } ∧
      multiSyncSigLiftIdealQ k0 (.inr .advanceRound) = .inr (k0, .advanceRound) ∧
      l.session = k0 ∧
      syncSigRealStep tagS 0 1 C bk.keys sq (syncSigJointInit C) =
        syncSigIdealStep tagS 0 1 C bk.keys sq (syncSigJointInit C) ∧
      (∀ a s', (a, s') ∈ (syncSigRealStep tagS 0 1 C bk.keys sq (syncSigJointInit C)).support →
        ¬ s'.latch.isSome = true → SyncSigJointGood tagS 0 C bk.keys s') ∧
      (Machine.closeEval ((execMachine (fSyncSigWord 2 0 1).toProtocol
          (syncSigSim tagS 2 0 1) 0 C).runFrom (pure true)
          (⟨bk.keys, { corrupt := C }⟩, { corrupt := C }))).map Prod.fst =
        (ProbOracleComp.runWith
          (fun u t => (syncSigEagerStep tagS 0 1 C bk.keys u t.1 t.2).eval)
          (pure true) ({ corrupt := C }, { corrupt := C })).map Prod.fst := by
  intro cap mc C k0 bk st nq q sq sS l
  have hok : SyncSigKeysOk tagS 0 C bk.keys := fun i hi => by
    have hi' : i ≠ 1 := by simpa [C] using hi
    simpa [bk, mkBoundedKeys, C, hi'] using tagS_pk0_mem
  have hg : SyncSigJointGood tagS 0 C bk.keys (syncSigJointInit C) :=
    SyncSigJointGood.init tagS 0 C bk.keys
  have _ := isOraclePPTOn_syncSigProtocolStep_party (m := 1) tagS 0 1
  have _ := isOraclePPTOn_syncSigProtocolStep_net (m := 1) tagS 0 1
  have _ := isOraclePPTOn_syncSigSim_handle (m := 1) tagS 0 1
  exact ⟨exists_syncSigKeyBound_eq tagS, computable_syncSigKeyBound tagS,
    fun _ hk => syncSigKeysBounded_of_mem_support hk,
    keys_map_sampleHonestKeysBounded tagS 2 0 C,
    multiSyncSigNetQFits_sid_lt (C := C) (by simp [multiSyncSigNetQFits, nq, k0, C]),
    length_multiSyncSigFullNetQEquiv_le nq,
    multiSyncSigProtocol_init_eq tagS 1 cap mc 0 C,
    multiSyncSigProtocol_handle_eq tagS 1 cap mc C (.inr nq) st,
    closeEval_corruptRouter_multiSyncSigProtocol tagS 1 cap mc C q st,
    eval_exec_multiSyncSigIdeal_eq_joint tagS 1 cap mc 0 C twoSessEnv [],
    rfl, rfl, rfl, syncSigRealStep_eq_syncSigIdealStep hg sq,
    fun a s' hm hl' => syncSigRealStep_preserves_good hok sq _ hg
      (by simp [syncSigJointInit]) a s' hm hl',
    eval_runFrom_fSyncSigWord_syncSigSim tagS 0 1 0 C bk.keys (pure true)⟩

/-! ### Tests for `MultiWordForgerCertificate`, `MultiWordRealize`, and `MultiWordExecCut`
(`#1212`, `#10521`) -/

private theorem activeMultiSendReq_poly (k : MultiBCSid 3) :
    ComputableInPolyTime
      (fun msg : List Bool =>
        (multiSyncSigPartyPort 3).query (0, (k, .sendRound 0 {⟨msg, [0]⟩})))
      encBits encBits := by
  have hdec := ((syncSigPartyPort 3).queryDecoder.computableInPolyTime.comp
    UCSyncSigExecCut.activeSendReq_poly).snd'
  have hin : ComputableInPolyTime
      (fun msg : List Bool => (SyncSigIn.sendRound 0 {⟨msg, [0]⟩} : SyncSigIn 3 (List Bool)))
      encBits (syncSigInPort 3).query :=
    hdec.of_enc_eq fun msg => by
      simp [Function.comp_apply, (syncSigPartyPort 3).queryDecoder.decode_enc]
  exact ((ComputableInPolyTime.const (0 : Fin 3)).prod
    ((ComputableInPolyTime.const k).prod hin)).encoding_comp

/-- Scaling `(κ, z)`-dependent 3-party multi-session environment: submits `activeMsg κ z =
z ++ encUnary κ` in two distinct sessions `⟨0, 0⟩` and `⟨1, 0⟩`, readies parties `1` and `2` in
`⟨0, 0⟩`, inspects party `0`, advances `⟨0, 0⟩`, reads party `1`'s inbox, and checks delivery of
`⟨activeMsg κ z, [0]⟩`. -/
private def activeMultiEnv :
    Environment 3 (MultiSyncSigIn 3) (SyncSigOut 3 (List Bool))
      (MultiSyncSigRealQ 3) (SyncSigRealR 3) := fun κ z => do
  let msg := UCSyncSigExecCut.activeMsg κ z
  let k0 : MultiBCSid 3 := ⟨0, 0⟩
  let k1 : MultiBCSid 3 := ⟨1, 0⟩
  let _ ← queryParty 0 (k0, .sendRound 0 {⟨msg, [0]⟩})
  let _ ← queryParty 0 (k1, .sendRound 0 {⟨msg, [0]⟩})
  let _ ← queryParty 1 (k0, .sendRound 0 ∅)
  let _ ← queryParty 2 (k0, .sendRound 0 ∅)
  let _ ← queryAdv (.inr (.inr (.inr (k0, .inspectParty 0))))
  let _ ← queryAdv (.inr (.inr (.inr (k0, .advanceRound))))
  let out ← queryParty 1 (k0, .readInbox)
  return UCSyncSigExecCut.activeInboxHas msg out

private theorem activeMultiEnv_isPPT :
    activeMultiEnv.IsPPT (multiSyncSigPartyPort 3) (multiSyncSigRealNetPort 3) := by
  let iE := WordInterface.exec (multiSyncSigPartyPort 3) (multiSyncSigRealNetPort 3)
  let k0 : MultiBCSid 3 := ⟨0, 0⟩
  let k1 : MultiBCSid 3 := ⟨1, 0⟩
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hmsg : ComputableInPolyTime
      (fun e : EnvParam => UCSyncSigExecCut.activeMsg e.secParam e.aux) encEnvParam encBits :=
    UCSyncSigExecCut.activeMsg_poly (by fun_prop) (by fun_prop)
  have hread : IsOraclePPTOn encEnvParam (multiSyncSigPartyPort 3).reply fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query (Sum.inl ((1 : Fin 3), (k0, SyncSigIn.readInbox)))) :=
    IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
      (.const (Sum.inl ())) (.const _) hlim)
  have hfn : ComputableInPolyTime
      (fun z : EnvParam × Option (SyncSigOut 3 (List Bool)) =>
        UCSyncSigExecCut.activeInboxHas (UCSyncSigExecCut.activeMsg z.1.secParam z.1.aux) z.2)
      (encProd encEnvParam (multiSyncSigPartyPort 3).reply) encBool :=
    UCSyncSigExecCut.activeInboxHas_poly.comp ((hmsg.comp (.fst _ _)).prod (.snd _ _))
  have htail := iE.isOraclePPTOn_lowerWith_bind
    (k := fun e out =>
      pure (UCSyncSigExecCut.activeInboxHas (UCSyncSigExecCut.activeMsg e.secParam e.aux) out))
    hread (iE.isOraclePPTOn_lowerWith_pure hfn)
  have hq6 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inr (.inr (.inr (.inr (k0, .advanceRound)))))
    (.const (Sum.inr ())) (.const _) hlim htail
  have hq5 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inr (.inr (.inr (.inr (k0, .inspectParty 0)))))
    (.const (Sum.inr ())) (.const _) hlim hq6
  have hq4 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inl ((2 : Fin 3), (k0, SyncSigIn.sendRound 0 ∅)))
    (.const (Sum.inl ())) (.const _) hlim hq5
  have hq3 := iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun _ : EnvParam => Sum.inl ((1 : Fin 3), (k0, SyncSigIn.sendRound 0 ∅)))
    (.const (Sum.inl ())) (.const _) hlim hq4
  let qS (k : MultiBCSid 3) (e : EnvParam) :
      (Fin 3 × MultiSyncSigIn 3) ⊕ MultiSyncSigRealQ 3 :=
    Sum.inl (0, (k, .sendRound 0 {⟨UCSyncSigExecCut.activeMsg e.secParam e.aux, [0]⟩}))
  have hs1 := (activeMultiSendReq_poly k1).comp hmsg
  have hs0 := (activeMultiSendReq_poly k0).comp hmsg
  have hq2 := iE.isOraclePPTOn_lowerWith_queryIgnore (qS k1)
    (.const (Sum.inl () : iE.Channel)) hs1 hlim hq3
  have hq1 := iE.isOraclePPTOn_lowerWith_queryIgnore (qS k0)
    (.const (Sum.inl () : iE.Channel)) hs0 hlim hq2
  exact hq1

private theorem activeMultiEnv_hasPolyCost :
    HasPolyRequestCost (multiSyncSigPartyPort 3) (multiSyncSigRealNetPort 3) activeMultiEnv := by
  let k0 : MultiBCSid 3 := ⟨0, 0⟩
  let k1 : MultiBCSid 3 := ⟨1, 0⟩
  have hmsg : ComputableInPolyTime
      (fun p : ℕ × List Bool => UCSyncSigExecCut.activeMsg p.1 p.2)
      (encProd encUnary encBits) encBits :=
    UCSyncSigExecCut.activeMsg_poly (.fst _ _) (.snd _ _)
  have hs0 := ComputableInPolyTime.length_bits.comp ((activeMultiSendReq_poly k0).comp hmsg)
  have hs1 := ComputableInPolyTime.length_bits.comp ((activeMultiSendReq_poly k1).comp hmsg)
  let c3 := ((multiSyncSigPartyPort 3).query (1, (k0, .sendRound 0 ∅))).length + 1
  let c4 := ((multiSyncSigPartyPort 3).query (2, (k0, .sendRound 0 ∅))).length + 1
  let c5 :=
    ((multiSyncSigRealNetPort 3).query (.inr (.inr (.inr (k0, .inspectParty 0))))).length + 1
  let c6 := ((multiSyncSigRealNetPort 3).query (.inr (.inr (.inr (k0, .advanceRound))))).length + 1
  let c7 := ((multiSyncSigPartyPort 3).query (1, (k0, .readInbox))).length + 1
  refine ⟨fun p =>
      (((multiSyncSigPartyPort 3).query
        (0, (k0, .sendRound 0 {⟨UCSyncSigExecCut.activeMsg p.1 p.2, [0]⟩}))).length + 1) +
      ((((multiSyncSigPartyPort 3).query
        (0, (k1, .sendRound 0 {⟨UCSyncSigExecCut.activeMsg p.1 p.2, [0]⟩}))).length + 1) +
      (c3 + (c4 + (c5 + (c6 + (c7 + 0)))))),
    (hs0.unary_add' (.const 1)).unary_add'
      ((hs1.unary_add' (.const 1)).unary_add' (.const (c3 + (c4 + (c5 + (c6 + (c7 + 0))))))),
    fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ =>
                  (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- Positive non-vacuity under `S.EUFCMA` across `n = 1` (`cap = 0, rounds = 0`), `n = 2`
(polynomial `cap κ = κ + 1`), and `n = 3` (super-polynomial `cap κ = msgCap κ = 2 ^ κ`) for
arbitrary static corruption sets `C`, with the scaling `(κ, z)`-dependent `activeMultiEnv` and
scaling sampler `κ ↦ pure (encUnary κ)`, including `Witness.isPPT_ideal_exec`. -/
private theorem test_multiSyncSig_realize_and_execCut_eufcma
    (S : WordSignatureScheme) (hS : S.EUFCMA) :
    let p1 := multiSyncSigRealNetPort 1
    let p2 := multiSyncSigRealNetPort 2
    let p3 := multiSyncSigRealNetPort 3
    let D3 := dummyAdversary 3 (MultiSyncSigRealQ 3) (SyncSigRealR 3)
    let zero : ℕ → ℕ := fun _ => 0
    let lin : ℕ → ℕ := fun κ => κ + 1
    let exp : ℕ → ℕ := fun κ => 2 ^ κ
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (multiSyncSigSource S 1 0 zero zero p1).Eligible p1 (dummyAdversary 1 _ _) ∧
    (multiSyncSigExecCutSource 1 p1).Eligible p1 (dummyAdversary 1 _ _) ∧
    Computational.Witness (multiSyncSigPartyPort 1) p1
      (multiSyncSigExecCutSource 1 p1) (multiSyncSigExecCutTarget 1 0 zero zero p1)
      (multiSyncSigProtocol S 1 0 zero zero) (fMultiSyncSigWord 1 0 zero zero).toProtocol
      (dummyAdversary 1 _ _) (multiSyncSigSim S 1 0 zero) ∧
    Computational.EmulatesOn (multiSyncSigPartyPort 1) p1
      (multiSyncSigSource S 1 0 zero zero p1) (multiSyncSigTarget 1 _ _)
      (multiSyncSigProtocol S 1 0 zero zero) (fMultiSyncSigWord 1 0 zero zero).toProtocol ∧
    Computational.EmulatesOn (multiSyncSigPartyPort 2) p2
      (multiSyncSigSource S 2 2 lin id p2) (multiSyncSigTarget 2 _ _)
      (multiSyncSigProtocol S 2 2 lin id) (fMultiSyncSigWord 2 2 lin id).toProtocol ∧
    Computational.EmulatesOn (multiSyncSigPartyPort 2) p2
      (multiSyncSigExecCutSource 2 p2) (multiSyncSigExecCutTarget 2 2 lin id p2)
      (multiSyncSigProtocol S 2 2 lin id) (fMultiSyncSigWord 2 2 lin id).toProtocol ∧
    Computational.EmulatesOn (multiSyncSigPartyPort 3) p3
      (multiSyncSigExecCutSource 3 p3) (multiSyncSigExecCutTarget 3 2 exp exp p3)
      (multiSyncSigProtocol S 3 2 exp exp) (fMultiSyncSigWord 3 2 exp exp).toProtocol ∧
    (∀ C : Finset (Fin 3),
      (multiSyncSigExecCutSource 3 p3).Tests (multiSyncSigPartyPort 3) p3 D3 C activeMultiEnv ∧
      (multiSyncSigSource S 3 2 exp exp p3).Tests (multiSyncSigPartyPort 3) p3 D3 C activeMultiEnv ∧
      (multiSyncSigExecCutTarget 3 2 exp exp p3).Tests (multiSyncSigPartyPort 3) p3
        (multiSyncSigSim S 3 2 exp) C activeMultiEnv ∧
      (multiSyncSigExecCutTarget 3 2 exp exp p3).Tests (multiSyncSigPartyPort 3) p3
        (compSim (multiSyncSigSim S 3 2 exp) D3) C activeMultiEnv ∧
      IsPPT encBool (fun κ z => exec (fMultiSyncSigWord 3 2 exp exp).toProtocol
        (multiSyncSigSim S 3 2 exp) C activeMultiEnv κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (multiSyncSigProtocol S 3 2 exp exp) D3 C activeMultiEnv)
          draw κ)
        (Computational.sampled (exec (fMultiSyncSigWord 3 2 exp exp).toProtocol
          (multiSyncSigSim S 3 2 exp) C activeMultiEnv) draw κ)) ∧
      Computational.Close (exec (multiSyncSigProtocol S 3 2 exp exp) D3 C activeMultiEnv)
        (exec (fMultiSyncSigWord 3 2 exp exp).toProtocol
          (compSim (multiSyncSigSim S 3 2 exp) D3) C activeMultiEnv)) := by
  intro p1 p2 p3 D3 zero lin exp draw
  have hlin : ComputableInPolyTime lin encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hexp : ComputableInPolyTime exp encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hD3 := multiSyncSigExecCutSource_eligible_dummy 3
  have hdw := multiSyncSig_execCut_dummy_witness S hS 3 2 hexp hexp
  have haw := multiSyncSig_execCut_admissible_witness S hS 3 2 hexp hexp p3 hD3
  have _ := multiSyncSig_dummy_witness S hS 2 2 hlin ComputableInPolyTime.unary_to_binary
  have _ := multiSyncSig_witness S hS 3 2 hexp hexp p3 D3
    (multiSyncSigSource_eligible_dummy S 3 2 exp exp)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).isPPTOn
  refine ⟨multiSyncSigSource_eligible_dummy S 1 0 zero zero,
    multiSyncSigExecCutSource_eligible_dummy 1,
    multiSyncSig_execCut_dummy_witness S hS 1 0 (.const 0) (.const 0),
    multiSyncSig_emulatesOn_admissible S hS 1 0 (.const 0) (.const 0) p1,
    multiSyncSig_emulatesOn_admissible S hS 2 2 hlin ComputableInPolyTime.unary_to_binary p2,
    multiSyncSig_emulatesOn_execCut_admissible S hS 2 2 hlin
      ComputableInPolyTime.unary_to_binary p2,
    multiSyncSig_emulatesOn_execCut_admissible S hS 3 2 hexp hexp p3, fun C => ?_⟩
  have hZ : (multiSyncSigExecCutSource 3 p3).Tests (multiSyncSigPartyPort 3) p3 D3 C
      activeMultiEnv := ⟨activeMultiEnv_isPPT, activeMultiEnv_hasPolyCost⟩
  have hEC := execCap_multiSyncSigProtocol_of_cost S 3 2 exp exp p3 hD3.1
    hD3.2.requestCostBounded C activeMultiEnv hZ.2
  exact ⟨hZ, ⟨hZ.1, hEC⟩, hdw.carry C _ hZ, haw.carry C _ hZ,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (multiSyncSigInPort 3))
      (fMultiSyncSigWord_isPPT 3 2 hexp hexp).toProtocol hZ,
    hdw.close C _ hZ draw hdraw,
    multiSyncSig_close S hS 3 2 hexp hexp D3 C activeMultiEnv
      (by simpa only [D3, absorbAdversary_dummy] using hZ.1) hEC.2⟩

/-- Cap-hypothesis-free / `PolynomiallyBounded`-only checks, unconditional `tagWordSig`
closed-`IsPPT` and forger-certificate instantiations (`n = 0, 1, 3`, arbitrary `C`), `(κ, z)`
payload scaling, and `MultiSyncSigSimState.injectedSize` potential checks. -/
private theorem test_multiSyncSig_caps_and_unconditional (P Q : ℕ → Prop) :
    let polyCap : ℕ → ℕ := fun κ => @ite _ (P κ) (Classical.propDecidable _) (κ + 1) 0
    let polyMc : ℕ → ℕ := fun κ => @ite _ (Q κ) (Classical.propDecidable _) (2 * κ + 1) 0
    let superCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let exp : ℕ → ℕ := fun κ => 2 ^ κ
    let p3 := multiSyncSigRealNetPort 3
    let D3 := dummyAdversary 3 (MultiSyncSigRealQ 3) (SyncSigRealR 3)
    let DI3 := dummyAdversary 3 (MultiSyncSigIdealQ 3) (SyncSigIdealR 3)
    let idealRead : Environment 3 (MultiSyncSigIn 3) (SyncSigOut 3 (List Bool))
        (MultiSyncSigIdealQ 3) (SyncSigIdealR 3) := fun _ _ => pure true
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    PolynomiallyBounded polyCap ∧ PolynomiallyBounded polyMc ∧
    (∀ (cap mc : ℕ → ℕ), (cap = polyCap ∧ mc = polyMc) ∨ (cap = superCap ∧ mc = superCap) →
      ∀ C : Finset (Fin 3),
        Computational.ProtocolCap (multiSyncSigPartyPort 3) (multiSyncSigBackPort 3)
          (fMultiSyncSigWord 3 2 cap mc).toProtocol DI3 C idealRead ∧
        Computational.ProtocolCap (multiSyncSigPartyPort 3) (multiSyncSigFullNetPort 3)
          (multiSyncSigProtocol tagS 3 2 cap mc) D3 C activeMultiEnv ∧
        Computational.ExecCap (multiSyncSigPartyPort 3) (multiSyncSigFullNetPort 3) p3
          (multiSyncSigProtocol tagS 3 2 cap mc) D3 C activeMultiEnv ∧
        Computational.ExecCap (multiSyncSigPartyPort 3) (multiSyncSigBackPort 3) p3
          (fMultiSyncSigWord 3 2 cap mc).toProtocol (multiSyncSigSim tagS 3 2 cap) C
          activeMultiEnv ∧
        Computational.ExecCap (multiSyncSigPartyPort 3) (multiSyncSigBackPort 3) p3
          (fMultiSyncSigWord 3 2 cap mc).toProtocol (compSim (multiSyncSigSim tagS 3 2 cap) D3) C
          activeMultiEnv) ∧
    (∀ C : Finset (Fin 3),
      IsPPT encBool (fun κ z => exec (multiSyncSigProtocol tagS 3 2 exp exp) D3 C
        activeMultiEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (fMultiSyncSigWord 3 2 exp exp).toProtocol
        (compSim (multiSyncSigSim tagS 3 2 exp) D3) C activeMultiEnv κ z) ∧
      ∃ (sb : ℕ → ℕ → ℕ) (rc : EnvParam → ℕ),
        IsOraclePPT (encProd encBits encBits)
          (multiSyncSigCutForger tagS 3 2 exp exp C activeMultiEnv draw sb rc) ∧
        ∀ κ, ((3 - C.card : ℕ) : ℝ≥0) * Game.succProbability
            (tagS.eufCmaGame (multiSyncSigForger tagS 3 2 exp exp C activeMultiEnv draw) κ).eval =
          ((dyadicSize (3 - C.card) : ℕ) : ℝ≥0) * Game.succProbability
            (tagS.eufCmaGame (multiSyncSigCutForger tagS 3 2 exp exp C activeMultiEnv draw sb rc)
              κ).eval) ∧
    (∀ (C0 : Finset (Fin 0)) (κ : ℕ) (z : List Bool),
      advantage (multiSyncSigProtocol tagS 0 1 superCap superCap)
        (fMultiSyncSigWord 0 1 superCap superCap).toProtocol
        (dummyAdversary 0 _ _) (compSim (multiSyncSigSim tagS 0 1 superCap) (dummyAdversary 0 _ _))
        C0 (fun _ _ => pure true) κ z = 0) ∧
    (∀ κ z, (UCSyncSigExecCut.activeMsg κ z).length = z.length + κ) ∧
    ({ keys := mkBoundedKeys 2 {1} } : MultiSyncSigSimState tagS 2 0).injectedSize = 0 := by
  intro polyCap polyMc superCap exp p3 D3 DI3 idealRead draw
  have hD3 := multiSyncSigExecCutSource_eligible_dummy 3
  have hexp : ComputableInPolyTime exp encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits)
      fun _ => rfl).isPPTOn
  have hIdCost : ∀ C, HasPolyRequestCost (multiSyncSigPartyPort 3) (multiSyncSigIdealNetPort 3)
      (absorbAdversary C DI3 idealRead) := fun C => by
    rw [absorbAdversary_dummy]
    exact ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have _ := isCostBounded_multiSyncSigSim tagS 1 superCap 0 {1} (.inl (0, (⟨0, 0⟩, .readInbox)))
    { keys := mkBoundedKeys 2 {1} }
  have _ := injectedSize_multiSyncSigSim_step_le tagS 1 superCap 0 {1}
    (.inl (0, (⟨0, 0⟩, .readInbox))) { keys := mkBoundedKeys 2 {1} }
  have _ := isOraclePPT_multiSyncSigCutForger tagS 1 0 (.const 0) (.const 0) ∅
    (Z := fun _ _ => pure true)
    ((WordInterface.exec (multiSyncSigPartyPort 1)
      (multiSyncSigRealNetPort 1)).isOraclePPTOn_lowerWith_pure (.const true))
    hdraw (sigBound := fun _ _ => 0) (.const 0) (replyCap := fun _ => 0) (.const 0)
  refine ⟨PolynomiallyBounded.of_forall_le 1 1 fun κ => by
      simp only [polyCap, pow_one]
      split_ifs <;> omega,
    PolynomiallyBounded.of_forall_le 2 1 fun κ => by
      simp only [polyMc, pow_one]
      split_ifs <;> omega,
    fun cap mc _ C => ⟨protocolCap_fMultiSyncSigWord_of_cost 3 2 cap mc DI3 C idealRead (hIdCost C),
      protocolCap_multiSyncSigProtocol_of_cost tagS 3 2 cap mc D3 C activeMultiEnv
        (by simpa only [D3, absorbAdversary_dummy] using activeMultiEnv_hasPolyCost),
      execCap_multiSyncSigProtocol_of_cost tagS 3 2 cap mc p3 hD3.1 hD3.2.requestCostBounded C _
        activeMultiEnv_hasPolyCost,
      execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost tagS 3 2 cap mc C _
        activeMultiEnv_hasPolyCost,
      execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost tagS 3 2 cap mc p3 hD3.1
        hD3.2.requestCostBounded C _ activeMultiEnv_hasPolyCost⟩,
    fun C => ?_, fun C0 κ z => ?_,
    fun κ z => by simp [UCSyncSigExecCut.activeMsg, encUnary_apply], rfl⟩
  · have hZ : (multiSyncSigExecCutSource 3 p3).Tests (multiSyncSigPartyPort 3) p3 D3 C
        activeMultiEnv := ⟨activeMultiEnv_isPPT, activeMultiEnv_hasPolyCost⟩
    obtain ⟨sb, hsbP, hsbL⟩ := tagS.toSignatureScheme.exists_sign_length_bound
    obtain ⟨rc, hrcP, hfit⟩ := (execCap_multiSyncSigProtocol_of_cost tagS 3 2 exp exp p3 hD3.1
      hD3.2.requestCostBounded C _ hZ.2).2
    rw [absorbAdversary_dummy] at hfit
    exact ⟨isPPT_real_exec_multiSyncSig_execCut tagS 3 2 hexp hexp p3 hD3.1 hD3.2.requestCostBounded
        C hZ,
      isPPT_ideal_exec_multiSyncSig_execCut tagS 3 2 hexp hexp p3 hD3.1 hD3.2.requestCostBounded
        C hZ,
      sb, rc, isOraclePPT_multiSyncSigCutForger tagS 3 2 hexp hexp C hZ.1 hdraw hsbP hrcP,
      fun κ => succProbability_eufCmaGame_multiSyncSigCutForger tagS 2 exp exp C activeMultiEnv
        draw sb rc κ (hsbL κ) hfit⟩
  · have hle := ucAdvantage_multiSyncSigProtocol_le_eufCma tagS 1 superCap superCap
      (dummyAdversary 0 _ _) C0 (fun _ _ => pure true) κ z
    simpa only [Nat.zero_sub, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero] using hle

/-- Multi-activation `(κ, z)`-reading `bitsPort` environment exercising `saveKeyAdvOn` on
`multiSyncSigRealNetPort 3`. -/
private def multiBitsPollEnv :
    Environment 3 (MultiSyncSigIn 3) (SyncSigOut 3 (List Bool))
      (List Bool) (List Bool) := fun κ z => do
  let _ ← queryParty 0 (⟨0, 0⟩, .sendRound 0 {⟨UCSyncSigExecCut.activeMsg κ z, [0]⟩})
  let _ ← queryAdv z
  let saved ← queryAdv [true]
  return saved.headD false

private theorem multiBitsPollEnv_tests
    (A : ExecAdversary 3 (MultiSyncSigIn 3) (SyncSigOut 3 (List Bool))
      (MultiSyncSigFullNetQ 3) (SyncSigFullNetR 3) (List Bool) (List Bool))
    (C : Finset (Fin 3)) :
    (multiSyncSigExecCutSource 3 UCSyncSigExecCut.bitsPort).Tests (multiSyncSigPartyPort 3)
      UCSyncSigExecCut.bitsPort A C multiBitsPollEnv := by
  let iE := WordInterface.exec (multiSyncSigPartyPort 3) UCSyncSigExecCut.bitsPort
  let k0 : MultiBCSid 3 := ⟨0, 0⟩
  refine ⟨?_, ?_⟩
  · have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have hmsg : ComputableInPolyTime
        (fun e : EnvParam => UCSyncSigExecCut.activeMsg e.secParam e.aux) encEnvParam encBits :=
      UCSyncSigExecCut.activeMsg_poly (by fun_prop) (by fun_prop)
    have hq3 : IsOraclePPTOn encEnvParam encBits fun e =>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (Sum.inr ([true] : List Bool))) :=
      IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
        (.const (Sum.inr ())) (.const [true]) hlim)
    have htail := iE.isOraclePPTOn_lowerWith_bind
      (k := fun _ saved => pure (saved.headD false)) hq3
      (iE.isOraclePPTOn_lowerWith_pure
        (show ComputableInPolyTime (fun p : EnvParam × List Bool => p.2.headD false)
          (encProd encEnvParam encBits) encBool by realize_ppt))
    have hq2 := iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => Sum.inr e.aux) (.const (Sum.inr ()))
      (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by fun_prop) hlim htail
    let q1 (e : EnvParam) : (Fin 3 × MultiSyncSigIn 3) ⊕ List Bool :=
      Sum.inl (0, (k0, .sendRound 0 {⟨UCSyncSigExecCut.activeMsg e.secParam e.aux, [0]⟩}))
    have hsend := (activeMultiSendReq_poly k0).comp hmsg
    have hq1 := iE.isOraclePPTOn_lowerWith_queryIgnore q1
      (.const (Sum.inl () : iE.Channel)) hsend hlim hq2
    exact hq1
  · have hmsg : ComputableInPolyTime
        (fun p : ℕ × List Bool => UCSyncSigExecCut.activeMsg p.1 p.2)
        (encProd encUnary encBits) encBits :=
      UCSyncSigExecCut.activeMsg_poly (.fst _ _) (.snd _ _)
    have hs := ComputableInPolyTime.length_bits.comp ((activeMultiSendReq_poly k0).comp hmsg)
    have hz := ComputableInPolyTime.length_bits.comp (.snd encUnary encBits)
    exact ⟨fun p =>
        (((multiSyncSigPartyPort 3).query
          (0, (k0, .sendRound 0 {⟨UCSyncSigExecCut.activeMsg p.1 p.2, [0]⟩}))).length + 1) +
        ((p.2.length + 1) + (2 + 0)),
      (hs.unary_add' (.const 1)).unary_add'
        ((hz.unary_add' (.const 1)).unary_add' (.const (2 + 0))),
      fun _ _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- Concrete non-steady adversary witness for `MultiWordExecCut`: `saveKeyAdvOn` on
`multiSyncSigRealNetPort 3` is NOT `SteadyAdversaryAdmissible` (hence ineligible for both
`multiSyncSigSource` and `multiSyncSigExecCutSource`), yet `execCap_multiSyncSigProtocol_of_cost`,
`execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost`, `isPPT_real_exec_multiSyncSig_execCut`,
and `isPPT_ideal_exec_multiSyncSig_execCut` all hold for every `C : Finset (Fin 3)` on
`multiBitsPollEnv`. Also witnesses that a reply-forwarding `inspectKey`→`registerKey` environment is
rejected by `multiSyncSigExecCutSource`. -/
private theorem test_multiSyncSig_execCut_nonsteady_minimal_hyp :
    let bp := UCSyncSigExecCut.bitsPort
    let q0 : MultiSyncSigRealQ 3 := .inr (.inr (.inr (⟨0, 0⟩, .inspectKey 0)))
    let A := UCSyncSigExecCut.saveKeyAdvOn (multiSyncSigRealNetPort 3) q0
    let lin : ℕ → ℕ := fun κ => κ + 1
    let exp : ℕ → ℕ := fun κ => 2 ^ κ
    let fwdEnv : Environment 2 (MultiSyncSigIn 2) (SyncSigOut 2 (List Bool))
        (MultiSyncSigRealQ 2) (SyncSigRealR 2) := fun _ _ => do
      let kr ← queryAdv (.inr (.inr (.inr (⟨0, 0⟩, .inspectKey 0))))
      let _ ← queryAdv (.inr (.inr (.inl (1, (⟨0, 0⟩,
        .registerKey (UCSyncSig.forgeTagExtractPk kr))))))
      return true
    ¬ SteadyAdversaryAdmissible (multiSyncSigRealNetPort 3) bp A ∧
    ¬ (multiSyncSigExecCutSource 3 bp).Eligible bp A ∧
    ¬ (multiSyncSigSource tagS 3 2 lin exp bp).Eligible bp A ∧
    (∀ C : Finset (Fin 3),
      Computational.ExecCap (multiSyncSigPartyPort 3) (multiSyncSigFullNetPort 3) bp
        (multiSyncSigProtocol tagS 3 2 lin exp) A C multiBitsPollEnv ∧
      Computational.ExecCap (multiSyncSigPartyPort 3) (multiSyncSigBackPort 3) bp
        (fMultiSyncSigWord 3 2 lin exp).toProtocol (compSim (multiSyncSigSim tagS 3 2 lin) A) C
        multiBitsPollEnv ∧
      IsPPT encBool (fun κ z => exec (multiSyncSigProtocol tagS 3 2 lin exp) A C
        multiBitsPollEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (fMultiSyncSigWord 3 2 lin exp).toProtocol
        (compSim (multiSyncSigSim tagS 3 2 lin) A) C multiBitsPollEnv κ z)) ∧
    ¬ (multiSyncSigExecCutSource 2 (multiSyncSigRealNetPort 2)).Tests (multiSyncSigPartyPort 2)
      (multiSyncSigRealNetPort 2) (dummyAdversary 2 _ _) {1} fwdEnv := by
  intro bp q0 A lin exp fwdEnv
  have hP := UCSyncSigExecCut.saveKeyAdvOn_isPPT (multiSyncSigRealNetPort 3) q0
  have hC := UCSyncSigExecCut.saveKeyAdvOn_costBounded (multiSyncSigRealNetPort 3) q0
  have hNS := UCSyncSigExecCut.not_steady_saveKeyAdvOn (multiSyncSigRealNetPort 3) q0
  have hlin : ComputableInPolyTime lin encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hexp : ComputableInPolyTime exp encUnary encNat := ComputableInPolyTime.binary_two_pow
  refine ⟨hNS, fun h => hNS h.2, fun h => hNS h.2, fun C => ?_, ?_⟩
  · have hZ := multiBitsPollEnv_tests A C
    exact ⟨execCap_multiSyncSigProtocol_of_cost tagS 3 2 lin exp bp hP hC C _ hZ.2,
      execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost tagS 3 2 lin exp bp hP hC C _ hZ.2,
      isPPT_real_exec_multiSyncSig_execCut tagS 3 2 hlin hexp bp hP hC C hZ,
      isPPT_ideal_exec_multiSyncSig_execCut tagS 3 2 hlin hexp bp hP hC C hZ⟩
  · rintro ⟨-, B, -, hB⟩
    let M := B (0, [])
    let bigPk : List Bool := List.replicate (M + 1) true
    have h0 := hB 0 []
    dsimp only [fwdEnv, queryAdv, ProbOracleComp.query, OracleComp.query] at h0
    have h1 := ((OracleComp.IsCostBounded.liftBind_iff.mp h0).2
      (.inr (.inr (.inr (.key (some bigPk)))))).mono (Nat.sub_le _ _)
    have h2 : ((multiSyncSigRealNetPort 2).query
        (.inr (.inr (.inl (1, (⟨0, 0⟩, .registerKey bigPk)))))).length + 1 ≤ M :=
      (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
    change (encProd (encFinEnum (Fin 2)) (encProd (encMultiBCSid 2) (syncNetInPort 2).query)
      (1, (⟨0, 0⟩, .registerKey bigPk))).length + 3 + 1 ≤ M at h2
    have hpk : bigPk.length ≤ ((syncNetInPort 2).query (.registerKey bigPk)).length := by
      change bigPk.length ≤ (encSilentOption (encSum encBits
        (encProd encNat (encSignedChainSet 2))) (some (.inl bigPk))).length
      enc_len
    simp only [length_encProd] at h2
    have hlen : bigPk.length = M + 1 := List.length_replicate
    omega

/-- Echo-doubling separation at `n = 3, rounds = 2, C = {0, 1}` (`#10521`): uncapped
`multiSyncSigTarget` accepts `(doubleSim, C, iterEchoEnv)` and `(comp, C, iterEchoEnv)`, while
`¬ AdversaryCap` holds for `doubleReal`, `doubleSim`, and `comp`, so both
`multiSyncSigExecCutTarget` and `multiSyncSigExecCutSource` reject `iterEchoEnv`, whereas a 1-ping
`z`-reading environment is accepted with closed real and ideal `IsPPT`. -/
private theorem test_multiSyncSig_execCut_echo_doubling_separation :
    let C : Finset (Fin 3) := {0, 1}
    let party := multiSyncSigPartyPort 3
    let bp := UCSyncSigExecCut.bitsPort
    let lin : ℕ → ℕ := fun κ => κ + 1
    let doubleReal := UCSyncSigExecCut.doubleAdv (MultiSyncSigRealQ 3) (SyncSigRealR 3)
    let doubleSim := UCSyncSigExecCut.doubleAdv (MultiSyncSigIdealQ 3) (SyncSigIdealR 3)
    let comp := compSim (multiSyncSigSim tagS 3 2 lin) doubleReal
    let echo : Environment 3 (MultiSyncSigIn 3) (SyncSigOut 3 (List Bool))
        (List Bool) (List Bool) :=
      UCSyncSigExecCut.iterEchoEnv
    let onePing : Environment 3 (MultiSyncSigIn 3) (SyncSigOut 3 (List Bool))
        (List Bool) (List Bool) := fun _ z => (fun _ => true) <$> queryAdv z
    (multiSyncSigExecCutSource 3 bp).Eligible bp doubleReal ∧
      IsPPT encBool (fun κ z => exec (fMultiSyncSigWord 3 2 lin lin).toProtocol comp C
        onePing κ z) ∧
      IsPPT encBool (fun κ z => exec (multiSyncSigProtocol tagS 3 2 lin lin) doubleReal C
        onePing κ z) ∧
      (multiSyncSigTarget 3 (List Bool) (List Bool)).Eligible bp doubleSim ∧
      (multiSyncSigTarget 3 (List Bool) (List Bool)).Tests party bp doubleSim C echo ∧
      (multiSyncSigTarget 3 (List Bool) (List Bool)).Tests party bp comp C echo ∧
      ¬ Computational.AdversaryCap party (multiSyncSigRealNetPort 3) bp doubleReal C echo ∧
      ¬ Computational.AdversaryCap party (multiSyncSigIdealNetPort 3) bp doubleSim C echo ∧
      ¬ Computational.AdversaryCap party (multiSyncSigIdealNetPort 3) bp comp C echo ∧
      ¬ (multiSyncSigExecCutTarget 3 2 lin lin bp).Tests party bp doubleSim C echo ∧
      ¬ (multiSyncSigExecCutTarget 3 2 lin lin bp).Tests party bp comp C echo ∧
      ¬ (multiSyncSigExecCutSource 3 bp).Tests party bp doubleReal C echo := by
  intro C party bp lin doubleReal doubleSim comp echo onePing
  have hlin : ComputableInPolyTime lin encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hReal : (multiSyncSigExecCutSource 3 bp).Eligible bp doubleReal :=
    ⟨UCSyncSigExecCut.doubleAdv_isPPT _, UCSyncSigExecCut.doubleAdv_steady _⟩
  let iE := WordInterface.exec party bp
  have hOnePPT : onePing.IsPPT party bp :=
    (iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => (Sum.inr e.aux : (Fin 3 × MultiSyncSigIn 3) ⊕ List Bool))
      (.const (Sum.inr () : iE.Channel))
      (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by realize_ppt)
      (show ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary by realize_ppt)
      (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true))).of_eq fun _ => by
        simp only [iE, onePing, queryAdv, map_eq_bind_pure_comp, Function.comp_def]
  have hOne : (multiSyncSigExecCutSource 3 bp).Tests party bp doubleReal C onePing :=
    ⟨hOnePPT, fun p => p.2.length + 1, by realize_ppt, fun _ z =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost) (Sum.inr (Sum.inr z)))⟩
  have hNoReal := UCSyncSigExecCut.not_adversaryCap_of_double party (multiSyncSigRealNetPort 3)
    doubleReal C fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩
  have hNoSim := UCSyncSigExecCut.not_adversaryCap_of_double party (multiSyncSigIdealNetPort 3)
    doubleSim C fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩
  have hNoComp := UCSyncSigExecCut.not_adversaryCap_of_double party (multiSyncSigIdealNetPort 3)
    comp C fun κ => by
      obtain ⟨sSim, hsSim⟩ := (multiSyncSigSim tagS 3 2 lin κ C).init.eval.support_nonempty
      refine ⟨((), sSim), ?_, fun _ => rfl⟩
      simp only [comp, compSim, Machine.comp, doubleReal, UCSyncSigExecCut.doubleAdv,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      exact (PMF.mem_support_bind_iff _ _ ((), sSim)).mpr
        ⟨sSim, hsSim, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  exact ⟨hReal,
    isPPT_ideal_exec_multiSyncSig_execCut tagS 3 2 hlin hlin bp hReal.1 hReal.2.requestCostBounded
      C hOne,
    isPPT_real_exec_multiSyncSig_execCut tagS 3 2 hlin hlin bp hReal.1 hReal.2.requestCostBounded
      C hOne,
    ⟨UCSyncSigExecCut.doubleAdv_isPPT _, trivial⟩,
    ⟨UCSyncSigExecCut.iterEchoEnv_isPPT party, trivial⟩,
    ⟨UCSyncSigExecCut.iterEchoEnv_isPPT party, trivial⟩,
    hNoReal, hNoSim, hNoComp, fun h => hNoSim h.2.1, fun h => hNoComp h.2.1,
    fun h => hNoReal (execCap_multiSyncSigProtocol_of_cost tagS 3 2 lin lin bp
      hReal.1 hReal.2.requestCostBounded C echo h.2).1⟩

/-- Reachable `¬ Machine.IsReplyBounded` separation for both `multiSyncSigSim` and
`multiSyncSigProtocol` even at `n = 2, rounds = 1, cap = 1, msgCap = 0, C = {1}`: corrupt party `1`
registers an arbitrary-length `pk` in session `⟨0, 0⟩` from the initial state, and `inspectKey 1`
echoes it verbatim (explaining why `Computational.BoundedEmulation` cannot be obtained via
`Machine.IsReplyBounded`). -/
private theorem test_multiSyncSig_not_isReplyBounded :
    let cap : ℕ → ℕ := fun _ => 1
    let mc : ℕ → ℕ := fun _ => 0
    let k0 : MultiBCSid 2 := ⟨0, 0⟩
    let C : Finset (Fin 2) := {1}
    let bk := mkBoundedKeys 2 C
    (∀ pk : List Bool,
      let net1 := ({ corrupt := C } : SyncNetState 2 (SyncSignedChain 2)).registerKey 1 pk
      ((multiSyncSigSim tagS 2 1 cap 0 C).handle
          (.inr (.inr (.inl (1, (k0, .registerKey pk)))))).run { keys := bk } =
        pure (.inr (.inr (.inl (some .ack))), { keys := bk, sessions := [(k0, net1)] })) ∧
    ¬ Machine.IsReplyBounded (multiSyncSigSim tagS 2 1 cap)
      (WordInterface.net (multiSyncSigIdealNetPort 2))
      (WordInterface.net (multiSyncSigRealNetPort 2)) ∧
    ¬ Machine.IsReplyBounded (multiSyncSigProtocol tagS 2 1 cap mc)
      WordInterface.empty
      (WordInterface.protocol (multiSyncSigPartyPort 2) (multiSyncSigFullNetPort 2)) := by
  intro cap mc k0 C bk
  have hkeyLen : ∀ pk : List Bool,
      pk.length < ((multiSyncSigFullNetPort 2).reply (.inr (.inr (.key (some pk))))).length :=
    fun pk => by
      change pk.length < (encSilentOption encBits (some pk)).length + 3
      enc_len
  refine ⟨fun pk => by
      simp [multiSyncSigSim, StateT.run, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv,
        syncSigSim, MultiSyncSigSimState.getSession,
        Cslib.ForMathlib.List.upsertAssoc, cap, k0, C],
    ?_, ?_⟩
  · rintro ⟨bound, -, hle⟩
    let p : PPTParam 2 := ⟨0, 0, C⟩
    let pk := List.replicate (bound p + 1) true
    let net1 := ({ corrupt := C } : SyncNetState 2 (SyncSignedChain 2)).registerKey 1 pk
    let s1 : MultiSyncSigSimState tagS 2 0 := { keys := bk, sessions := [(k0, net1)] }
    let q : MultiSyncSigRealQ 2 := .inr (.inr (.inr (k0, .inspectKey 1)))
    have hstep : ((multiSyncSigSim tagS 2 1 cap 0 C).handle q).run s1 =
        pure (.inr (.inr (.inr (.key (some pk)))), s1) := by
      simp [multiSyncSigSim, StateT.run, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv,
        syncSigSim, MultiSyncSigSimState.getSession, SyncNetState.onBackdoor,
        SyncNetState.registerKey, Cslib.ForMathlib.List.upsertAssoc, q, s1, net1, cap, k0, C]
    have hmem : ((.inr (.inr (.inr (.key (some pk)))) : SyncSigRealR 2), s1) ∈
        OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net (multiSyncSigIdealNetPort 2)) 0
          (((multiSyncSigSim tagS 2 1 cap 0 C).handle q).run s1)) :=
      Eq.mpr (congrArg (fun c => _ ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (multiSyncSigIdealNetPort 2)) 0 c)) hstep)
        (by simp [ProbOracleComp.lowerWith_pure])
    have hb : ((multiSyncSigFullNetPort 2).reply (.inr (.inr (.key (some pk))))).length + 1 ≤
        bound p := hle p q s1 _ hmem
    have hl : bound p + 1 < _ := List.length_replicate.symm.trans_lt (hkeyLen pk)
    omega
  · rintro ⟨bound, -, hle⟩
    let p : PPTParam 2 := ⟨0, 0, C⟩
    let pk := List.replicate (bound p + 1) true
    let net1 := ({ corrupt := C } : SyncNetState 2 (SyncSignedChain 2)).registerKey 1 pk
    let st1 : MultiSyncSigProtoState tagS 2 0 :=
      (bk, { cap := 1, corrupt := C, sessions := [(k0, net1)] })
    let nq : MultiSyncSigFullNetQ 2 := .inr (.inr (k0, .inspectKey 1))
    have hstep : ((multiSyncSigProtocol tagS 2 1 cap mc 0 C).handle (.inr nq)).run st1 =
        pure (.inr (.inr (.key (some pk))), st1) :=
      (multiSyncSigProtocol_handle_eq tagS 1 cap mc C (.inr nq) st1).trans (by
        simp only [multiSyncSigProtocolStep, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv,
          Equiv.coe_fn_mk, syncSigProtocolStep, routedPure_inr, MultiSyncNetState.getSession,
          SyncNetState.onBackdoor, SyncNetState.registerKey, Cslib.ForMathlib.List.upsertAssoc,
          ProbOracleComp.sample_pure, map_pure, nq, st1, net1, k0, C, Nat.zero_lt_one, decide_true,
          ↓reduceIte]
        rfl)
    have hmem : ((.inr (.inr (.key (some pk))) : SyncSigFullNetR 2), st1) ∈
        OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (((multiSyncSigProtocol tagS 2 1 cap mc 0 C).handle (.inr nq)).run st1)) :=
      Eq.mpr (congrArg (fun c => _ ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0 c)) hstep)
        (by simp [ProbOracleComp.lowerWith_pure])
    have hb : ((multiSyncSigFullNetPort 2).reply (.inr (.inr (.key (some pk))))).length ≤
        bound p := hle p (.inr nq) st1 _ hmem
    have hl : bound p + 1 < _ := List.length_replicate.symm.trans_lt (hkeyLen pk)
    omega

/-- Concrete 4-query, `HasPolyRequestCost` forgery environment against `tagWordSig` in session
`⟨0, 0⟩` at `n = 2, rounds = 1, C = {1}`: readies honest `0` with `∅` (registering `pk = true ::
encUnary κ` without signing `[false]`), injects a forged `tagSyncSigMsg ⟨0, 0⟩ [false]` signature,
advances the round, and checks whether `⟨[false], [0]⟩` lands in party `0`'s inbox. -/
private def multiForgeEnv :
    Environment 2 (MultiSyncSigIn 2) (SyncSigOut 2 (List Bool))
      (MultiSyncSigRealQ 2) (SyncSigRealR 2) := fun κ _ => do
  let k0 : MultiBCSid 2 := ⟨0, 0⟩
  let sig := (true :: encUnary κ) ++ tagSyncSigMsg k0 [false]
  let _ ← queryParty 0 (k0, .sendRound 0 ∅)
  let _ ← queryAdv (.inr (.inr (.inr (k0, .inject 0 ⟨[false], [⟨0, sig⟩]⟩))))
  let _ ← queryAdv (.inr (.inr (.inr (k0, .advanceRound))))
  let out ← queryParty 0 (k0, .readInbox)
  return UCSyncSig.forgeTagInboxHit out

private theorem multiForgeInjectReq_poly :
    ComputableInPolyTime
      (fun κ : ℕ =>
        (multiSyncSigRealNetPort 2).query (.inr (.inr (.inr ((⟨0, 0⟩ : MultiBCSid 2),
          .inject 0 ⟨[false], [⟨0, (true :: encUnary κ) ++
            tagSyncSigMsg (⟨0, 0⟩ : MultiBCSid 2) [false]⟩]⟩)))))
      encUnary encBits := by
  let k0 : MultiBCSid 2 := ⟨0, 0⟩
  let eFin := encFinEnum (Fin 2)
  let eQ2 := encProd eFin (encSyncSignedChain 2)
  let eQ1 := encSum eFin eQ2
  let eQ0 := encSum eFin eQ1
  have hsig : ComputableInPolyTime
      (fun κ : ℕ => (true :: encUnary κ) ++ tagSyncSigMsg k0 [false]) encUnary encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true])
      (ComputableInPolyTime.id' : ComputableInPolyTime id encUnary encUnary).encoding_comp)
      |>.bitsAppend (.const (tagSyncSigMsg k0 [false]))
  have hent : ComputableInPolyTime
      (fun κ : ℕ => (⟨0, (true :: encUnary κ) ++ tagSyncSigMsg k0 [false]⟩ : SyncSignedEntry 2))
      encUnary (encSyncSignedEntry 2) :=
    ((ComputableInPolyTime.const (0 : Fin 2)).prod hsig).of_enc_eq fun _ => rfl
  have hlst := (ComputableInPolyTime.cons (encSyncSignedEntry 2)).comp (hent.prod (.const []))
  have hsc : ComputableInPolyTime
      (fun κ : ℕ => (⟨[false], [⟨0, (true :: encUnary κ) ++ tagSyncSigMsg k0 [false]⟩]⟩ :
        SyncSignedChain 2)) encUnary (encSyncSignedChain 2) :=
    ((ComputableInPolyTime.const ([false] : List Bool)).prod hlst).of_enc_eq fun _ => rfl
  have hbq : ComputableInPolyTime
      (fun κ : ℕ => (SyncNetBackQ.inject 0
        ⟨[false], [⟨0, (true :: encUnary κ) ++ tagSyncSigMsg k0 [false]⟩]⟩ :
        SyncNetBackQ 2 (SyncSignedChain 2))) encUnary (syncNetBackPort 2).query :=
    ((ComputableInPolyTime.optionSome eQ0).comp
      ((ComputableInPolyTime.sumInr eFin eQ1).comp
        ((ComputableInPolyTime.sumInr eFin eQ2).comp
          ((ComputableInPolyTime.const (0 : Fin 2)).prod hsc)))).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.sumInr (multiSyncSigPartyPort 2).query
    (multiSyncSigFullNetPort 2).query).comp
    ((ComputableInPolyTime.sumInr (multiSyncSigProtoNetPort 2).query
      (WordPort.sum (multiSyncNetPartyPort 2) (multiSyncNetBackPort 2)).query).comp
      ((ComputableInPolyTime.sumInr (multiSyncNetPartyPort 2).query
        (multiSyncNetBackPort 2).query).comp
        ((ComputableInPolyTime.const k0).prod hbq)))).encoding_comp

private theorem multiForgeEnv_tests :
    (multiSyncSigExecCutSource 2 (multiSyncSigRealNetPort 2)).Tests (multiSyncSigPartyPort 2)
      (multiSyncSigRealNetPort 2) (dummyAdversary 2 _ _) {1} multiForgeEnv := by
  let iE := WordInterface.exec (multiSyncSigPartyPort 2) (multiSyncSigRealNetPort 2)
  let k0 : MultiBCSid 2 := ⟨0, 0⟩
  refine ⟨?_, ?_⟩
  · have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have hκ : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary := by fun_prop
    have hread : IsOraclePPTOn encEnvParam (multiSyncSigPartyPort 2).reply fun e =>
        ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (Sum.inl ((0 : Fin 2), (k0, SyncSigIn.readInbox)))) :=
      IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
        (.const (Sum.inl ())) (.const _) hlim)
    have htail := iE.isOraclePPTOn_lowerWith_bind
      (k := fun _ out => pure (UCSyncSig.forgeTagInboxHit out)) hread
      (iE.isOraclePPTOn_lowerWith_pure (UCSyncSig.forgeTagInboxHit_poly.comp (.snd _ _)))
    have hq3 := iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun _ : EnvParam => Sum.inr (.inr (.inr (.inr (k0, .advanceRound)))))
      (.const (Sum.inr ())) (.const _) hlim htail
    have hq2 := iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => Sum.inr (.inr (.inr (.inr (k0, .inject 0
        ⟨[false], [⟨0, (true :: encUnary e.secParam) ++ tagSyncSigMsg k0 [false]⟩]⟩)))))
      (.const (Sum.inr ())) (multiForgeInjectReq_poly.comp hκ) hlim hq3
    exact iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun _ : EnvParam => Sum.inl ((0 : Fin 2), (k0, .sendRound 0 ∅)))
      (.const (Sum.inl ())) (.const _) hlim hq2
  · have hi := ComputableInPolyTime.length_bits.comp
      (multiForgeInjectReq_poly.comp (ComputableInPolyTime.fst encUnary encBits))
    let c1 := ((multiSyncSigPartyPort 2).query (0, (k0, .sendRound 0 ∅))).length + 1
    let c3 :=
      ((multiSyncSigRealNetPort 2).query (.inr (.inr (.inr (k0, .advanceRound))))).length + 1
    let c4 := ((multiSyncSigPartyPort 2).query (0, (k0, .readInbox))).length + 1
    exact ⟨fun p => c1 + ((((multiSyncSigRealNetPort 2).query (.inr (.inr (.inr (k0, .inject 0
        ⟨[false], [⟨0, (true :: encUnary p.1) ++ tagSyncSigMsg k0 [false]⟩]⟩))))).length + 1) +
        (c3 + (c4 + 0))),
      (ComputableInPolyTime.const c1).unary_add'
        ((hi.unary_add' (.const 1)).unary_add' (.const (c3 + (c4 + 0)))),
      fun _ _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem eval_real_multiForgeEnv (κ : ℕ) (z : List Bool) :
    (exec (multiSyncSigProtocol tagS 2 1 (fun _ => 1) (fun _ => 1))
      (dummyAdversary 2 _ _) {1} multiForgeEnv κ z).eval = PMF.pure true := by
  let k0 : MultiBCSid 2 := ⟨0, 0⟩
  let pk : List Bool := true :: encUnary κ
  let keys : Fin 2 → SyncSigKeyPair := fun i => if i ∈ ({1} : Finset (Fin 2)) then ⟨[], []⟩
    else ⟨pk, pk⟩
  have hkeys : (sampleHonestKeys tagS 2 κ {1}).eval = PMF.pure keys := by
    have hpi : sampleHonestKeys tagS 2 κ {1} = OracleComp.pi fun i => pure (keys i) :=
      congrArg OracleComp.pi (funext fun i => by
        by_cases hi : i = 1 <;>
          simp [hi, tagS, UCSyncSig.tagWordSig, pk, keys])
    rw [hpi, ProbComp.eval_pi_pure]
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hne : ({1} : Finset (Fin 2)).Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have hall : ∀ i : Fin 2, i ∉ ({1} : Finset (Fin 2)) →
      Function.update (fun _ : Fin 2 => false) 0 true i = true := by decide
  have hfe : syncSigInFits 1 (SyncSigIn.sendRound 0 (∅ : Finset (SyncSigChain 2 (List Bool)))) =
      true := by simp [syncSigInFits]
  have hfr : syncSigInFits 1 (SyncSigIn.readInbox : SyncSigIn 2 (List Bool)) = true := rfl
  have he0 := tagS_signBatch_empty k0 0 pk (fun _ => none) ∅
  rw [eval_exec_multiSyncSigReal_eq_joint, hkeys, PMF.pure_bind]
  simp only [multiForgeEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, multiSyncSigRealStep,
    multiSyncSigLiftJointStep, multiSyncSigJointInit, syncSigJointInit,
    MultiSyncSigJointState.updateSession, syncSigRealStep, syncSigRoutedProtoStep,
    syncSigProtocolStep, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk,
    routedPure_inr, SyncNetState.onInput, SyncNetState.onBackdoor, SyncNetState.registerKey,
    Function.update_self, h01, not_false_eq_true, hne, hfe, hfr, keys, he0, map_pure,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, decide_true, ↓reduceIte, and_self,
    Nat.zero_lt_one, Option.map_some, filterSyncSigOut, k0]
  simp only [true_and, eq_true hall, ↓reduceIte, UCSyncSig.forgeTagInboxHit]
  refine congrArg PMF.pure (decide_eq_true (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨⟨[false],
      [⟨0, pk ++ tagSyncSigMsg (⟨0, 0⟩ : MultiBCSid 2) [false]⟩]⟩, ?_, rfl⟩, by decide⟩))
  simp [verifiedInbox, SyncNetState.prevInbox, SyncSignedChain.verify, taggedWordSig, tagS,
    UCSyncSig.tagWordSig, pk]

private def MultiForgeNoFalse (s : MultiSyncSigWordState 2) : Prop :=
  s.corrupt = {1} ∧ UCSyncSig.ForgeTagNoFalse (s.getSession ⟨0, 0⟩)

private theorem multiForgeNoFalse_idealNet_step
    (q : MultiSyncSigIdealQ 2) (s : MultiSyncSigWordState 2) (hs : MultiForgeNoFalse s) :
    ∀ a s', (a, s') ∈ (idealNetOracle (fMultiSyncSigWord 2 1 (fun _ => 1) (fun _ => 1))
      {1} q s).support → MultiForgeNoFalse s' := by
  let k0 : MultiBCSid 2 := ⟨0, 0⟩
  intro a s' hy
  have hup : ∀ (k : MultiBCSid 2) (sq : SyncSigIdealQ 2) (v : SyncSigWordState 2) r,
      (k = k0 → (r, v) ∈ (idealNetOracle (fSyncSigWord 2 0 1) {1} sq (s.getSession k0)).support) →
      MultiForgeNoFalse { s with sessions := Cslib.ForMathlib.List.upsertAssoc k v s.sessions } :=
    fun k sq v r hv => ⟨hs.1, by
      simp only [MultiSyncSigWordState.getSession, Cslib.ForMathlib.List.lookup_upsertAssoc]
      rcases eq_or_ne (⟨0, 0⟩ : MultiBCSid 2) k with rfl | hne
      · simpa only [↓reduceIte, Option.getD_some] using
          UCSyncSig.forgeTagNoFalse_idealNet_step sq (s.getSession k0) hs.2 (r, v) (hv rfl)
      · simpa only [hne, ↓reduceIte, MultiSyncSigWordState.getSession] using hs.2⟩
  rcases q with ⟨i, k, x⟩ | ⟨k, bq⟩
  · have hy := Eq.mp (congrArg (fun μ => (a, s') ∈ μ.support)
      (idealNetOracle_inl (fMultiSyncSigWord 2 1 (fun _ => 1) (fun _ => 1)) {1} i (k, x) s)) hy
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · simp only [hi, ↓reduceIte, fMultiSyncSigWord, StateT.run, ProbComp.eval_pure,
        PMF.pure_map] at hy
      rw [show s' = (MultiSyncSigWordState.onInput 1 i (k, x) s).2 from
        (Prod.mk.inj ((PMF.mem_support_pure_iff _ (a, s')).mp hy)).2]
      dsimp only [MultiSyncSigWordState.onInput]
      split_ifs
      · exact hup k (.inl (i, x)) _ (.inl (SyncSigWordState.onInput 0 1 i x (s.getSession k0)).1)
          fun hk => by
            subst hk
            simp only [idealNetOracle_inl, hi, ↓reduceIte, fSyncSigWord, StateT.run,
              ProbComp.eval_pure, PMF.pure_map, PMF.support_pure, k0]
            exact Set.mem_singleton_self _
      · exact hs
    · rw [ite_eq_right hi] at hy
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ (a, s')).mp hy)).2 ▸ hs
  · simp only [idealNetOracle_inr, fMultiSyncSigWord, StateT.run, ProbComp.eval_pure,
      PMF.pure_map] at hy
    rw [show s' = (MultiSyncSigWordState.onBackdoor 1 (k, bq) s).2 from
      (Prod.mk.inj ((PMF.mem_support_pure_iff _ (a, s')).mp hy)).2]
    dsimp only [MultiSyncSigWordState.onBackdoor]
    split_ifs
    · exact hup k (.inr bq) _ (.inr (SyncSigWordState.onBackdoor 0 1 bq (s.getSession k0)).1)
        fun hk => by
          subst hk
          simp only [idealNetOracle_inr, fSyncSigWord, StateT.run, ProbComp.eval_pure, PMF.pure_map,
            PMF.support_pure, k0]
          exact Set.mem_singleton_self _
    · exact hs

private theorem eval_ideal_multiForgeEnv
    (Sim : ExecAdversary 2 (MultiSyncSigIn 2) (SyncSigOut 2 (List Bool))
      (MultiSyncSigBackQ 2) (SyncSigBackR 2 (List Bool))
      (MultiSyncSigRealQ 2) (SyncSigRealR 2)) (κ : ℕ) (z : List Bool) :
    (exec (fMultiSyncSigWord 2 1 (fun _ => 1) (fun _ => 1)).toProtocol Sim {1}
      multiForgeEnv κ z).eval = PMF.pure false := by
  set F := fMultiSyncSigWord 2 1 (fun _ => 1) (fun _ => 1)
  have hsim : ∀ (q : MultiSyncSigRealQ 2) (st : (Sim κ {1}).State × F.State),
      MultiForgeNoFalse st.2 →
      ∀ y ∈ (Machine.closeEval (((execMachine F.toProtocol Sim κ {1}).handle
        (.inr q)).run st)).support, MultiForgeNoFalse y.2.2 := fun q ⟨sA, sF⟩ hs y hy => by
    obtain ⟨⟨r, sF'⟩, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      (Eq.mp (congrArg (fun μ => y ∈ μ.support)
        (closeEval_execMachine_ideal_inr F Sim κ {1} q sA sF)) hy)
    exact ProbOracleComp.runWith_invariant (idealNetOracle F {1}) MultiForgeNoFalse
      multiForgeNoFalse_idealNet_step (((Sim κ {1}).handle q).run sA) sF hs r sF' hr
  suffices hsupp : ∀ b ∈ (exec F.toProtocol Sim {1} multiForgeEnv κ z).eval.support, b = false by
    have ht0 := (PMF.apply_eq_zero_iff _ _).mpr fun ht => absurd (hsupp true ht) (by decide)
    have hsum := (exec F.toProtocol Sim {1} multiForgeEnv κ z).eval.tsum_coe
    rw [tsum_bool, ht0, add_zero] at hsum
    exact PMF.ext fun b => by cases b <;> simp [hsum, ht0]
  intro b hb
  rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hb
  obtain ⟨s0, h0, hb1⟩ := hb
  obtain ⟨⟨_, _⟩, hb2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb1
  rw [Machine.closeEval_runFrom] at hb2
  simp only [multiForgeEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hb2
  obtain ⟨⟨r1, st1⟩, h1, ⟨r2, st2⟩, h2, ⟨r3, st3⟩, h3, ⟨out, st4⟩, h4, rfl, -⟩ := hb2
  rcases s0 with ⟨sA0, sF0⟩
  have hs0 : sF0 = MultiSyncSigWordState.init 1 1 {1} := by
    simp only [execMachine, Machine.comp, Machine.liftRight, liftAdversary, corruptRouter,
      IdealFunctionality.toProtocol, F, fMultiSyncSigWord, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind] at h0
    obtain ⟨_, -, he0⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp he0)).2
  have h1' := Eq.mp (congrArg (fun μ => (r1, st1) ∈ μ.support)
    (closeEval_execMachine_ideal_inl F Sim κ {1} 0 (⟨0, 0⟩, .sendRound 0 ∅) (sA0, sF0))) h1
  simp only [show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide, ↓reduceIte, F, fMultiSyncSigWord,
    StateT.run, ProbComp.eval_pure, PMF.pure_map] at h1'
  have hnf1 : MultiForgeNoFalse st1.2 := by
    rw [show st1.2 = (MultiSyncSigWordState.onInput 1 0 (⟨0, 0⟩, .sendRound 0 ∅) sF0).2 from
      congrArg Prod.snd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h1')).2, hs0]
    dsimp only [MultiForgeNoFalse, UCSyncSig.ForgeTagNoFalse]
    decide
  have hnf3 := hsim _ st2 (hsim _ st1 hnf1 _ h2) _ h3
  have h4' := Eq.mp (congrArg (fun μ => (out, st4) ∈ μ.support)
    (closeEval_execMachine_ideal_inl F Sim κ {1} 0 (⟨0, 0⟩, .readInbox) st3)) h4
  simp only [show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide, ↓reduceIte, F, fMultiSyncSigWord,
    StateT.run, ProbComp.eval_pure, PMF.pure_map] at h4'
  rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h4')).1]
  obtain ⟨-, -, hnf, -, hph, hpi, -⟩ := hnf3
  dsimp only [MultiSyncSigWordState.onInput, SyncSigWordState.onInput]
  split_ifs <;> simp only [UCSyncSig.forgeTagInboxHit, decide_eq_false_iff_not,
    Finset.notMem_empty, not_false_eq_true, SyncSigWordState.prevInbox, Finset.mem_union]
  exact fun h => h.elim (fun hm => (hph _ hm).elim hnf (by decide))
    (fun hm => (hpi _ hm).elim hnf (by decide))

/-- Concrete `tagWordSig` forgery witness (`n = 2, C = {1}`):
`advantage_multiSyncSigProtocol_le_eufCma` and `succProbability_eufCmaGame_multiSyncSigCutForger`
force `multiSyncSigForger` to win with probability `1` and a strict oracle-PPT
`multiSyncSigCutForger` to win with strictly positive probability. Also exercises
`MultiSyncSigForgeState.{getSession, updateSession}`, `multiSyncSigForgeMachine` freezing,
`multiSyncSigForgerAt`, and `multiSyncSigWindowEnv`. -/
private theorem test_multiSyncSig_forge_witness (κ : ℕ) :
    let one : ℕ → ℕ := fun _ => 1
    let draw : Computational.Sampler := fun _ => pure []
    let k0 : MultiBCSid 2 := ⟨0, 0⟩
    let s0 : MultiSyncSigForgeState 2 := { keys := (mkBoundedKeys 2 {1}).keys }
    let fs1 : SyncSigForgeState 2 :=
      { keys := s0.keys, net := { corrupt := {1} },
        latch := some ⟨0, [false], pk0 ++ tagSyncSigMsg k0 [false]⟩ }
    let s1 := s0.updateSession k0 fs1
    Game.succProbability (tagS.eufCmaGame
      (multiSyncSigForger tagS 2 1 one one {1} multiForgeEnv draw) κ).eval = 1 ∧
    (∃ (sb : ℕ → ℕ → ℕ) (rc : EnvParam → ℕ),
      IsOraclePPT (encProd encBits encBits)
        (multiSyncSigCutForger tagS 2 1 one one {1} multiForgeEnv draw sb rc) ∧
      Game.succProbability (tagS.eufCmaGame
        (multiSyncSigCutForger tagS 2 1 one one {1} multiForgeEnv draw sb rc) κ).eval ≠ 0) ∧
    s1.getSession {1} k0 = fs1 ∧
    s1.getSession {1} ⟨0, 1⟩ = { keys := s0.keys, net := { corrupt := {1} } } ∧
    s1.latch = some ⟨k0, ⟨0, [false], pk0 ++ tagSyncSigMsg k0 [false]⟩⟩ ∧
    ((multiSyncSigForgeMachine tagS 2 1 1 1 {1} 0).handle (.inl (0, (k0, .readInbox)))).run s1 =
      pure (none, s1) ∧
    multiSyncSigWindowEnv 2 (fun _ _ => pure true) (fun _ => 0) 0 [] = pure true ∧
    (tagS.eufCmaGame (multiSyncSigForgerAt tagS 2 1 one one {1} (fun _ _ => pure true) draw 0)
      0).eval = PMF.pure false := by
  intro one draw k0 s0 fs1 s1
  have hD := multiSyncSigExecCutSource_eligible_dummy 2
  have hZ := multiForgeEnv_tests
  have hadv := advantage_multiSyncSigProtocol_le_eufCma tagS 1 one one
    (dummyAdversary 2 _ _) {1} multiForgeEnv draw κ
  rw [absorbAdversary_dummy] at hadv
  simp only [Computational.sampled, one, draw, ProbComp.eval_pure, PMF.pure_bind,
    eval_real_multiForgeEnv, eval_ideal_multiForgeEnv, Game.advantage_pure_false,
    Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
    Finset.card_singleton, Nat.reduceSub, Nat.cast_one, one_mul] at hadv
  have hge1 : (1 : ℝ≥0) ≤ Game.succProbability (tagS.eufCmaGame
      (multiSyncSigForger tagS 2 1 one one {1} multiForgeEnv draw) κ).eval := hadv
  have hle1 : Game.succProbability (tagS.eufCmaGame
      (multiSyncSigForger tagS 2 1 one one {1} multiForgeEnv draw) κ).eval ≤ 1 := by
    simpa [Game.succProbability] using
      ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)
  have heq1 := le_antisymm hle1 hge1
  obtain ⟨sb, hsbP, hsbL⟩ := tagS.toSignatureScheme.exists_sign_length_bound
  obtain ⟨rc, hrcP, hfit⟩ := (execCap_multiSyncSigProtocol_of_cost tagS 2 1 one one
    (multiSyncSigRealNetPort 2) hD.1 hD.2.requestCostBounded {1} multiForgeEnv hZ.2).2
  rw [absorbAdversary_dummy] at hfit
  have hsc := succProbability_eufCmaGame_multiSyncSigCutForger tagS 1 one one {1} multiForgeEnv
    draw sb rc κ (hsbL κ) hfit
  refine ⟨heq1, ⟨sb, rc,
      isOraclePPT_multiSyncSigCutForger tagS 2 1 (.const 1) (.const 1) {1} hZ.1
        (ComputableInPolyTime.const ([] : List Bool)).isPPTOn hsbP hrcP,
      fun hz => by simp [heq1, hz] at hsc⟩,
    by simp [s1, MultiSyncSigForgeState.getSession, MultiSyncSigForgeState.updateSession,
      Cslib.ForMathlib.List.upsertAssoc, s0],
    rfl,
    rfl,
    by simp [multiSyncSigForgeMachine, StateT.run, s1, MultiSyncSigForgeState.updateSession,
      s0, fs1, multiSyncSigExecDefault],
    by simp [multiSyncSigWindowEnv],
    by
      have hf : ∀ pk, multiSyncSigForgerAt tagS 2 1 one one {1} (fun _ _ => pure true) draw 0 0 pk =
          (ProbOracleComp.sample (sampleHonestKeys tagS 2 0 {1}) >>=
            fun _ => pure (([], []) : List Bool × List Bool)) := fun _ => by
        simp only [multiSyncSigForgerAt, draw, ProbOracleComp.sample_pure, pure_bind]
        exact congrArg (Bind.bind _) (funext fun _ => rfl)
      simp only [WordSignatureScheme.eufCmaGame, hf]
      have hmc : ∀ {α : Type} (p : PMF α), p.map (fun _ => false) = PMF.pure false :=
        fun p => p.map_const false
      simp [tagS, UCSyncSig.tagWordSig, hmc]⟩

/-- `S.EUFCMA` cannot be dropped from either `multiSyncSig_emulatesOn_admissible` or
`multiSyncSig_emulatesOn_execCut_admissible`: on forgeable `tagWordSig` at `n = 2, rounds = 1,
cap = msgCap = 1`, both emulations fail, witnessed by `multiForgeEnv` at `C = {1}`. -/
private theorem test_multiSyncSig_not_emulatesOn_tagWordSig :
    let one : ℕ → ℕ := fun _ => 1
    let p2 := multiSyncSigRealNetPort 2
    ¬ Computational.EmulatesOn (multiSyncSigPartyPort 2) p2
      (multiSyncSigExecCutSource 2 p2) (multiSyncSigExecCutTarget 2 1 one one p2)
      (multiSyncSigProtocol tagS 2 1 one one) (fMultiSyncSigWord 2 1 one one).toProtocol ∧
    ¬ Computational.EmulatesOn (multiSyncSigPartyPort 2) p2
      (multiSyncSigSource tagS 2 1 one one p2) (multiSyncSigTarget 2 _ _)
      (multiSyncSigProtocol tagS 2 1 one one) (fMultiSyncSigWord 2 1 one one).toProtocol := by
  intro one p2
  have hkill : ∀ {src tgt},
      src.Eligible p2 (dummyAdversary 2 _ _) →
      src.Tests (multiSyncSigPartyPort 2) p2 (dummyAdversary 2 _ _) {1} multiForgeEnv →
      ¬ Computational.EmulatesOn (multiSyncSigPartyPort 2) p2 src tgt
        (multiSyncSigProtocol tagS 2 1 one one) (fMultiSyncSigWord 2 1 one one).toProtocol := by
    intro src tgt helig htests hEm
    obtain ⟨Sim, hW⟩ := hEm (dummyAdversary 2 _ _) helig
    have hneg := hW.close {1} _ htests (fun _ => pure ([] : List Bool))
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    have heq : (fun κ => Game.advantage
        (Computational.sampled (exec (multiSyncSigProtocol tagS 2 1 one one)
          (dummyAdversary 2 _ _) {1} multiForgeEnv) (fun _ => pure []) κ)
        (Computational.sampled (exec (fMultiSyncSigWord 2 1 one one).toProtocol
          Sim {1} multiForgeEnv) (fun _ => pure []) κ)) = fun _ => (1 : ℝ≥0) := funext fun κ => by
      simp only [Computational.sampled, one, ProbComp.eval_pure, PMF.pure_bind,
        eval_real_multiForgeEnv, eval_ideal_multiForgeEnv, Game.advantage_pure_false]
      simp [Game.succProbability]
    rw [heq] at hneg
    exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg
  have hD := multiSyncSigExecCutSource_eligible_dummy 2
  have hZ := multiForgeEnv_tests
  exact ⟨hkill hD hZ,
    hkill (multiSyncSigSource_eligible_dummy tagS 2 1 one one)
      ⟨hZ.1, execCap_multiSyncSigProtocol_of_cost tagS 2 1 one one p2 hD.1
        hD.2.requestCostBounded {1} multiForgeEnv hZ.2⟩⟩

/-- Direct module-mode coverage of all 11 promoted `ForgerCertificate` declarations and all 14
promoted `MultiWordCertificates` declarations (no privileged imports). -/
private theorem test_multiSyncSig_promoted_api :
    let k0 : MultiBCSid 2 := ⟨0, 0⟩
    let C : Finset (Fin 2) := {1}
    let ks := (mkBoundedKeys 2 C).keys
    let net : SyncNetState 2 (SyncSignedChain 2) := { corrupt := C }
    let fs : SyncSigForgeState 2 := { keys := ks, net := net }
    let nq : MultiSyncSigFullNetQ 2 := .inl (k0, .publishKey 0)
    let sb : ℕ → ℕ → ℕ := fun _ _ => 0
    (keyTaggedWordSig tagS 2).sign (tagSyncSigMsg k0 pk0) [true] =
        tagS.sign pk0 (tagSyncSigMsg k0 [true]) ∧
      (⟨[true], []⟩ : SyncSignedChain 2).verify (keyTaggedWordSig tagS 2) 0
          (tagSyncSigNet k0 net).pks 0 =
        (⟨[true], []⟩ : SyncSignedChain 2).verify (taggedWordSig tagS k0) 0 net.pks 0 ∧
      (tagSyncSigNet k0 net).registerKey 1 (tagSyncSigMsg k0 pk0) =
        tagSyncSigNet k0 (net.registerKey 1 pk0) ∧
      (tagSyncSigKeys k0 ks 0).pk = tagSyncSigMsg k0 (ks 0).pk ∧
      encSyncSigForgery 1 ⟨0, [true], []⟩ ≠ encSyncSigForgery 1 ⟨0, [false], []⟩ ∧
      (encSyncSigForgeRaw 1 fs).length ≤ (encSyncSigForgePadded 1 1 0 0 fs).length ∧
      ProbOracleComp.simulate (fun req => syncSigCutTargetSign sb 0 req.2)
          (((syncSigForgeMachine tagS 2 0 1 C 0).handle (.inl (0, .readInbox))).run fs) =
        syncSigForgeCutStep tagS 0 1 C 0 sb 0 (.inl (0, .readInbox)) fs ∧
      (encMultiBCSid 2 (multiSyncSigFullNetQEquiv 2 nq).1).length ≤
          ((multiSyncSigFullNetPort 2).query nq).length ∧
      ((syncSigFullNetPort 2).query (tagSyncSigFullNetQ (multiSyncSigFullNetQEquiv 2 nq).1
          (multiSyncSigFullNetQEquiv 2 nq).2)).length ≤
        ((multiSyncSigFullNetPort 2).query nq).length := by
  intro k0 C ks net fs nq sb
  obtain ⟨cS, dS, hsign⟩ := tagS.sign_ppt.length_le
  have _ := isOraclePPTOn_syncSigForgeCutStep_party (m := 1) tagS 0 1 C 0
    (sigBound := sb) (.const 0)
  have _ := isOraclePPTOn_syncSigForgeCutStep_net (m := 1) tagS 0 1 C 0 sb 0
  have _ := fun y => length_syncSigForgeCutStep_le (rounds := 1) (cB := 0) (dB := 0) hsign
    (sigBound := sb) (fun _ _ => Nat.zero_le _) 0 C 0 0 (.inl (0, .readInbox)) fs (y := y)
  have _ := syncSigProtocolStep_keyTagged_inl tagS k0 0 1 C (0, .readInbox) ks net
  have _ := syncSigProtocolStep_keyTagged_inr tagS k0 0 1 C (.inl (.publishKey 0)) ks net
  have _ := computable_tagSyncSigFullNetQ 2
  have _ := computable_untagSyncSigFullNetR 1
  have _ : SyncSigFullNetR 2 := untagSyncSigFullNetR 2 (.inl .ack)
  have _ : PMF (List Bool × List (List Bool)) := signStep tagS pk0 ((), [true]) []
  have _ := eval_eufCmaGame_eq tagS (fun _ _ => pure ([], [])) 0
  have _ := @exists_mem_support_syncSigSim_keyTagged 2 _ tagS k0 1 0 0 C (.inl (.publishKey 0))
    ⟨ks, net⟩
  obtain ⟨hk, hql⟩ := length_tagSyncSigFullNetQ_equiv_le nq
  refine ⟨keyTaggedWordSig_sign_tag tagS k0 pk0 [true],
    verify_keyTaggedWordSig tagS k0 0 net 0 ⟨[true], []⟩,
    registerKey_tagSyncSigNet k0 net 1 pk0, rfl,
    (fun h => by cases (encSyncSigForgery 1).injective h), ?_,
    simulate_syncSigForgeMachine_handle tagS 0 1 C 0 sb 0 (.inl (0, .readInbox)) fs,
    hk, hql⟩
  change _ ≤ (encProd (encSyncSigForgeRaw 1) encUnary (fs, _)).length
  enc_len

end CslibFrontierTests.Crypto.UCMultiSyncSig

/-! ## Tests for `UCAdaptiveOTPChannel.ErasingSampling{,PPT,Realize}`

Non-vacuous positive and negative witnesses on the concrete prime-order Schnorr group
`(p = 23, q = 11, g = 2)` via `schnorrDecodableGroups` (plus an abstract `F` assuming
`F.toPrimeOrderGroupFamily.DDH`, never assuming DDH for toy `d23`), exercising the sanitization,
wraparound arithmetic, word-port codec, strict-PPT, completeness, and realization contracts of
`ErasingSampling`, `ErasingSamplingPPT`, and `ErasingSamplingRealize`.
-/
namespace CslibFrontierTests.Crypto.UCAdaptiveOTPChannelSampling

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

private abbrev F23 := schnorrDecodableGroups

private def d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev constD23 : ℕ → F23.Desc := fun _ => d23

private abbrev g23 : F23.Carrier d23 := F23.generator d23

private abbrev badWord23 : List Bool := (d23.modulus - 1).bits

private theorem badWord23_not_isElem : F23.isElem (d23, badWord23) = false :=
  schnorrDecodableGroups_isElem_modulus_sub_one_false d23 (by decide)

private theorem badWord23_decode_none : F23.decode d23 badWord23 = none := by
  have h := badWord23_not_isElem
  simp only [DecodablePrimeOrderGroupFamily.isElem] at h
  cases hd : F23.decode d23 badWord23 with
  | none => rfl
  | some _ => simp [hd] at h

/-! ### `ErasingSampling`: sanitization, word-level arithmetic, and preservation -/

-- Positive + negative sanitization on `d23`: valid `encode g23` is retained, order-2 twist
-- residue `badWord23` is dropped, and `senderExp := some 15` is clamped to `some 4` (`≠ s`).
example :
    let wG := F23.encode d23 g23
    let dirty : BHState := { pubA := some badWord23, pubB := some wG, senderExp := some 15 }
    let clean : BHState := { pubA := none, pubB := some wG, senderExp := some 4 }
    bhSanitizeOpt F23 d23 (some wG) = some wG ∧
    bhSanitizeOpt F23 d23 (some badWord23) = none ∧
    bhSanitizeOpt F23 d23 (bhSanitizeOpt F23 d23 (some badWord23)) = none ∧
    bhSanitizeState F23 d23 dirty = clean ∧
    bhSanitizeState F23 d23 dirty ≠ dirty ∧
    bhSanitizeState F23 d23 (bhSanitizeState F23 d23 dirty) = clean ∧
    bhSanitizeState F23 d23 { corrupted := {0} } = { corrupted := {0} } := by
  intro wG dirty clean
  have hg : F23.isElem (d23, wG) = true := F23.isElem_encode d23 g23
  have hb : F23.isElem (d23, badWord23) = false := badWord23_not_isElem
  have hclean : bhSanitizeState F23 d23 dirty = clean := by
    have h15 : 15 % F23.order d23 = 4 := by decide
    simp only [bhSanitizeState, bhSanitizeOpt, dirty, clean, hg, hb, h15, Option.map_some,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨bhSanitizeOpt_some_of_isElem hg, by simp [bhSanitizeOpt, hb],
    (bhSanitizeOpt_idemp F23 d23 (some badWord23)).trans (by simp [bhSanitizeOpt, hb]),
    hclean, ?_, ?_, bhSanitizeState_empty F23 d23 {0}⟩
  · intro heq
    have := congrArg BHState.pubA (hclean.symm.trans heq)
    cases this
  · have hid := bhSanitizeState_idemp F23 d23 dirty
    rw [hclean] at hid
    rw [hclean]
    exact hid

-- Sanitization preservation across populated state updates, scalar multiplication, and initial
-- corruptions on `d23`.
example :
    let wG := F23.encode d23 g23
    let w2 := F23.smul (d23, 2, wG)
    let sPop : BHState :=
      ⟨some wG, none, none, none, none, some 2, none, false, false, none, none, ∅⟩
    let sFlag := { sPop with recvActive := true, corrupted := {0} }
    let sB : BHState := { pubB := some wG }
    bhSanitizeState F23 d23 sPop = sPop ∧
    bhSanitizeState F23 d23 sFlag = sFlag ∧
    bhSanitizeState F23 d23 (bhDeliverB F23 d23 badWord23 sB) = bhDeliverB F23 d23 badWord23 sB ∧
    (bhOTPChannelSampled F23 constD23).applyInitialCorruptions 0 {1} {} = { corrupted := {1} } ∧
    bhSanitizeOpt F23 d23 (some w2) = some w2 := by
  intro wG w2 sPop sFlag sB
  have hg : F23.isElem (d23, wG) = true := F23.isElem_encode d23 g23
  have hord : 2 < F23.order d23 := by decide
  have hpop : bhSanitizeState F23 d23 sPop = sPop :=
    bhSanitizeState_with (bhSanitizeOpt_some_of_isElem hg) rfl rfl rfl rfl
      (by simp [Nat.mod_eq_of_lt hord]) rfl rfl rfl
  have hsB : bhSanitizeState F23 d23 sB = sB :=
    bhSanitizeState_with rfl rfl (bhSanitizeOpt_some_of_isElem hg) rfl rfl rfl rfl rfl rfl
  exact ⟨hpop, bhSanitizeState_withFlags hpop true {0},
    bhSanitizeState_bhDeliverB badWord23 hsB,
    applyInitialCorruptions_bhOTPChannelSampled F23 constD23 0 {1},
    bhSanitizeOpt_some_of_isElem (F23.isElem_smul_of_isElem 2 hg)⟩

-- Instantiated wraparound group subtraction modulo `q = 11` (`2 • g - 5 • g = 8 • g`), concrete
-- nonidentity sender encryption and receiver delivery with key erasure, and rejection of the
-- malformed order-2 twist residue `badWord23` by `F23.decode`, `bhWordSubOpt`, and
-- `bhDeliverCWord`.
example :
    let desc : F23.Desc := d23
    let g : F23.Carrier desc := F23.generator desc
    let wC := F23.encode desc ((2 : ℕ) • g)
    let wK := F23.encode desc ((5 : ℕ) • g)
    let wM := F23.encode desc ((8 : ℕ) • g)
    let sFin : BHState := { senderExp := some 2, pendingMsg := some wM, deliveredB := some wM }
    let sDel : BHState := { recvKey := some wK, pubC := none, corrupted := {0} }
    (2 : ℕ) • g - (5 : ℕ) • g = (8 : ℕ) • g ∧
    (8 : ℕ) • g ≠ 0 ∧
    F23.toPrimeOrderGroupFamily.wordSub desc wC wK = wM ∧
    bhWordSubOpt F23 desc (some wC) (some wK) = some wM ∧
    bhWordSubOpt F23 desc (some wC) (some badWord23) = none ∧
    bhFinishSenderWord F23 desc sFin =
      { sFin with senderExp := none, pendingMsg := none, senderSent := true, pubC := some wC } ∧
    bhDeliverCWord F23 desc wC sDel = { sDel with recvKey := none, delivered := some wM } ∧
    bhDeliverCWord F23 desc badWord23 sDel = sDel ∧
    F23.decode desc badWord23 = none ∧
    F23.isElem (desc, badWord23) = false := by
  intro desc g wC wK wM sFin sDel
  have hbad : F23.decode desc badWord23 = none := badWord23_decode_none
  have hwrap : (2 : ℕ) • g - (5 : ℕ) • g = (8 : ℕ) • g := by
    rw [sub_eq_iff_eq_add, ← add_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod (F23.order desc)),
      ← Nat.cast_smul_eq_nsmul (ZMod (F23.order desc))]
    congr 1
  have henc : (8 : ℕ) • g + (2 : ℕ) • ((8 : ℕ) • g) = (2 : ℕ) • g := by
    rw [smul_smul, ← add_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod (F23.order desc)),
      ← Nat.cast_smul_eq_nsmul (ZMod (F23.order desc))]
    congr 1
  have hne : (8 : ℕ) • g ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F23.order desc))]
    refine smul_ne_zero ?_ (F23.generator_ne_zero desc)
    change ((8 : ℕ) : ZMod 11) ≠ 0
    decide
  have hws : F23.toPrimeOrderGroupFamily.wordSub desc wC wK = wM := by
    simp only [wC, wK, wM, PrimeOrderGroupFamily.wordSub_encode, hwrap]
  have hsub1 := bhWordSubOpt_eq F23 desc (some wC) (some wK)
  have hsub2 := bhWordSubOpt_eq F23 desc (some wC) (some badWord23)
  simp only [Option.bind_some, hbad, wC, wK, F23.decode_encode, hwrap] at hsub1 hsub2
  have hbe : F23.isElem (desc, badWord23) = false := isElem_of_decode_eq_none hbad
  refine ⟨hwrap, hne, hws, hsub1, hsub2, ?_, ?_, ?_, hbad, hbe⟩
  · rw [bhFinishSenderWord_eq]
    simp only [bhFinishSender, sFin, wM, wC, Bool.not_false, ↓reduceIte, F23.decode_encode,
      Nat.cast_smul_eq_nsmul, henc]
  · rw [bhDeliverCWord_eq]
    simp only [bhDeliverC, sDel, wC, wK, wM, Option.isNone_none, Finset.mem_singleton,
      decide_true, Bool.and_self, Bool.or_true, ↓reduceIte, Option.bind_some, F23.decode_encode,
      hwrap]
  · simp only [bhDeliverCWord, bhWordSubOpt, sDel, hbe, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ite_self]

-- Support sanitization on active sampled transitions and malformed-input rejection on `d23`.
example (κ : ℕ) :
    let wG := F23.encode d23 g23
    let base : BHState := { corrupted := ∅ }
    let sRecv : BHState := { deliveredA := some wG }
    let sAct : BHState := { pubA := some wG, recvActive := true }
    let sCor0 : BHState := { corrupted := {0} }
    (∀ p ∈ (bhSenderStepSampled F23 κ d23 (.send wG) base).eval.support,
      bhSanitizeState F23 d23 p.2 = p.2) ∧
    (∀ s' ∈ (bhRecvDeriveSampled F23 κ d23 wG base).eval.support,
      bhSanitizeState F23 d23 s' = s') ∧
    (∀ p ∈ (bhRecvStepSampled F23 κ d23 sRecv).eval.support,
      bhSanitizeState F23 d23 p.2 = p.2) ∧
    (∀ p ∈ (bhDeliverASampled F23 κ d23 wG sAct).eval.support,
      bhSanitizeState F23 d23 p.2 = p.2) ∧
    bhSenderStepSampled F23 κ d23 (.send badWord23) base = pure (none, base) ∧
    bhDeliverASampled F23 κ d23 badWord23 sCor0 = pure (.ack, sCor0) := by
  intro wG base sRecv sAct sCor0
  have h0 : bhSanitizeState F23 d23 base = base := bhSanitizeState_empty F23 d23 ∅
  have hg : F23.isElem (d23, wG) = true := isElem_of_decode_eq_some (F23.decode_encode d23 g23)
  have hRecv : bhSanitizeState F23 d23 sRecv = sRecv := bhSanitizeState_setDeliveredA h0 hg
  have hAct : bhSanitizeState F23 d23 sAct = sAct :=
    bhSanitizeState_with (bhSanitizeOpt_some_of_isElem hg) rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨fun _ hp => bhSanitizeState_bhSenderStepSampled h0 hp,
    fun _ hp => bhSanitizeState_bhRecvDeriveSampled h0 hg hp,
    fun _ hp => bhSanitizeState_bhRecvStepSampled hRecv hp,
    fun _ hp => bhSanitizeState_bhDeliverASampled hAct hp, ?_, ?_⟩
  · simp only [bhSenderStepSampled, bhFinishSenderWord, base, badWord23_not_isElem,
      Bool.and_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  · simp only [bhDeliverASampled, sCor0, badWord23_not_isElem, Bool.false_eq_true, ↓reduceIte,
      ite_self]

/-! ### `ErasingSamplingPPT`: word-port round-trip, reply bounds, and strict-PPT certificates -/

-- `fsmtAdaptiveNetPort` is a total `WordPort` (so malformed words outside the encoder image decode
-- to deterministic defaults rather than `Option.none`, unlike `F23.decode` above): check a valid
-- query round-trip, separation of two valid reply encodings, and fallback decoding of truncated
-- out-of-range query words (`[]`, `[true, true, true]`) and reply words (`[]`, `[true]`).
example :
    let q : AdaptiveNetQ 2 SmtInput SmtBackdoor := .net .deliver
    fsmtAdaptiveNetPort.queryDecoder.decode (fsmtAdaptiveNetPort.query q) = q ∧
    fsmtAdaptiveNetPort.reply (.net { submitted := true, live := false, receiverActive := false })
      ≠ fsmtAdaptiveNetPort.reply (.net { submitted := false, live := false,
                                          receiverActive := false }) ∧
    (∀ q', fsmtAdaptiveNetPort.query q' ≠ []) ∧
    fsmtAdaptiveNetPort.queryDecoder.decode [] = .party 0 .recv ∧
    (∀ q', fsmtAdaptiveNetPort.query q' ≠ [true, true, true]) ∧
    fsmtAdaptiveNetPort.queryDecoder.decode [true, true, true] = .net .arm ∧
    (∀ r', fsmtAdaptiveNetPort.reply r' ≠ []) ∧
    fsmtAdaptiveNetPort.replyDecoder.decode [] = .party none ∧
    (∀ r', fsmtAdaptiveNetPort.reply r' ≠ [true]) ∧
    fsmtAdaptiveNetPort.replyDecoder.decode [true] = .corrupt none := by
  intro q
  refine ⟨fsmtAdaptiveNetPort.queryDecoder.decode_enc q, fun h => ?_, ?_, rfl, ?_, rfl,
    ?_, rfl, ?_, rfl⟩
  · have hinj := fsmtAdaptiveNetPort.reply.injective h
    cases hinj
  · rintro (_ | _ | _) <;> exact List.cons_ne_nil _ _
  · rintro (_ | _ | (_ | _ | _)) h <;>
      simp [fsmtAdaptiveNetPort, WordPort.adaptiveNet, smtBack, SmtBackdoor.equivOptionBool] at h
  · rintro (_ | _ | _) <;> exact List.cons_ne_nil _ _
  · rintro (_ | _ | _) h <;> simp [fsmtAdaptiveNetPort, WordPort.adaptiveNet] at h

-- Reply bounds and strict-PPT certificates on `constD23` for both `CorruptionMode.static` and
-- `CorruptionMode.adaptive`, plus `isPPT_compAdaptiveSim_bhOTPSimSampled` on the dummy
-- adversary.
example :
    let D0 := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      (fun _ => ∅) BHNetQ BHNetR
    Machine.IsReplyBounded (n := 0) (fun κ _ => (bhOTPChannelSampled F23 constD23).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty bhNetPort) ∧
    Machine.IsPPTFamily (n := 0) (fun κ _ => (bhOTPChannelSampled F23 constD23).machine κ)
      WordInterface.empty (WordInterface.protocol smtParty bhNetPort) ∧
    (bhOTPChannelSampled F23 constD23).toStatic.IsPPT smtParty bhNetPort ∧
    Machine.IsReplyBounded (fun κ C => adaptiveRouter .static
      (bhOTPChannelSampled F23 constD23) κ C) WordInterface.empty bhDummyInterface ∧
    Machine.IsReplyBounded (fun κ C => adaptiveRouter .adaptive
      (bhOTPChannelSampled F23 constD23) κ C) WordInterface.empty bhDummyInterface ∧
    Machine.IsPPTFamily (fun κ C => adaptiveRouter .static
      (bhOTPChannelSampled F23 constD23) κ C) WordInterface.empty bhDummyInterface ∧
    Machine.IsPPTFamily (fun κ C => adaptiveRouter .adaptive
      (bhOTPChannelSampled F23 constD23) κ C) WordInterface.empty bhDummyInterface ∧
    Machine.IsReplyBounded (n := 0)
      (fun κ _ => (bhOTPSimSampled F23 constD23 (fun _ => ∅)).machine κ)
      (WordInterface.net fsmtAdaptiveNetPort) (WordInterface.net bhAdaptiveNetPort) ∧
    (bhOTPSimSampled F23 constD23 (fun _ => ∅)).IsPPT fsmtAdaptiveNetPort bhAdaptiveNetPort ∧
    (compAdaptiveSim (bhOTPSimSampled F23 constD23 (fun _ => ∅)) D0).IsPPT
      fsmtAdaptiveNetPort bhAdaptiveNetPort := by
  intro D0
  have hd : ComputableInPolyTime constD23 encUnary F23.encDesc := .const d23
  have hC₀ : ComputableInPolyTime (fun _ : ℕ => (∅ : Finset (Fin 2))) encUnary
      (encFinite (Finset (Fin 2))) := .const ∅
  have hB : PolynomiallyBounded fun κ => F23.elemLenBound (constD23 κ) := by
    dsimp only [constD23]
    fun_prop
  have hD0 : D0.IsPPT bhAdaptiveNetPort bhAdaptiveNetPort :=
    Machine.isPPTFamily_id (WordInterface.net bhAdaptiveNetPort)
  exact ⟨bhOTPChannelSampled_machine_isReplyBounded F23 hB,
    bhOTPChannelSampled_machine_isPPT F23 hd,
    bhOTPChannelSampled_toStatic_isPPT F23 hd,
    bhOTPChannelSampled_router_isReplyBounded .static F23 hB,
    bhOTPChannelSampled_router_isReplyBounded .adaptive F23 hB,
    bhOTPChannelSampled_router_isPPT .static F23 hd,
    bhOTPChannelSampled_router_isPPT .adaptive F23 hd,
    bhOTPSimSampled_isReplyBounded F23 (fun _ => ∅) hB,
    bhOTPSimSampled_isPPT F23 hd hC₀,
    isPPT_compAdaptiveSim_bhOTPSimSampled F23 hd hC₀ bhAdaptiveNetPort hD0⟩

/-! ### `ErasingSamplingRealize`: completeness, dyadic closeness, DDH-free, and DDH bounds -/

-- Honest completeness (real and ideal), dyadic sampling closeness (both corruption modes and
-- `compAdaptiveSim`), and nonempty-`C₀` DDH-free bounds (concrete, `IndistinguishableWithin`, and
-- `Computational.Close`) on `constD23` with non-identity message `g23`.
example (κ : ℕ) (z : List Bool) :
    let D0 := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      (fun _ => ∅) BHNetQ BHNetR
    let D1 := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      (fun _ => {0}) BHNetQ BHNetR
    let S0 := bhOTPSimSampled F23 constD23 (fun _ => ∅)
    let S1 := bhOTPSimSampled F23 constD23 (fun _ => {0})
    let Zg := bhHonestEnv F23 constD23 (fun _ => g23)
    (adaptiveExec .adaptive (bhOTPChannelSampled F23 constD23) D0 Zg κ z).eval = PMF.pure true ∧
    (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23) S0 Zg κ z).eval = PMF.pure true ∧
    CloseTo (adaptiveExec .static (bhOTPChannelSampled F23 constD23) D0 Zg κ z).eval
      (adaptiveExec .static (bhOTPChannel F23 constD23) D0 Zg κ z).eval (2 / 2 ^ κ : ℝ≥0) ∧
    CloseTo (adaptiveExec .adaptive (bhOTPChannelSampled F23 constD23) D0 Zg κ z).eval
      (adaptiveExec .adaptive (bhOTPChannel F23 constD23) D0 Zg κ z).eval (2 / 2 ^ κ : ℝ≥0) ∧
    CloseTo (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23) S0 Zg κ z).eval
      (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23)
        (bhOTPSim F23 constD23 (fun _ => ∅)) Zg κ z).eval (3 / 2 ^ κ : ℝ≥0) ∧
    CloseTo (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23)
        (compAdaptiveSim S0 D0) Zg κ z).eval
      (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23)
        (compAdaptiveSim (bhOTPSim F23 constD23 (fun _ => ∅)) D0) Zg κ z).eval (3 / 2 ^ κ : ℝ≥0) ∧
    adaptiveAdvantage .adaptive (bhOTPChannelSampled F23 constD23)
      (fsmtGroupAdaptive F23 constD23) D1 (compAdaptiveSim S1 D1) Zg κ z ≤ (4 : ℝ≥0) / 2 ^ κ ∧
    Game.IndistinguishableWithin
      (adaptiveWorld .adaptive (bhOTPChannelSampled F23 constD23) D1)
      (adaptiveWorld .adaptive (fsmtGroupAdaptive F23 constD23) (compAdaptiveSim S1 D1))
      (fun k (r : ULift.{1} ℕ) test => AdaptiveEnvWithin k r.down test)
      (fun k _ => (4 : ℝ≥0) / 2 ^ k) ∧
    Computational.Close (adaptiveExec .adaptive (bhOTPChannelSampled F23 constD23) D1 Zg)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23) (compAdaptiveSim S1 D1) Zg) := by
  intro D0 D1 S0 S1 Zg
  have hne : ∀ k : ℕ, D1.initial k ≠ ∅ := fun _ => by
    dsimp only [D1, adaptiveDummyAdversary]
    decide
  exact ⟨eval_adaptiveExec_bhOTPChannelSampled_honest_complete F23 constD23 (fun _ => g23) κ z,
    eval_adaptiveExec_fsmt_bhOTPSimSampled_honest_complete F23 constD23 (fun _ => g23) κ z,
    closeTo_eval_adaptiveExec_bhOTPChannelSampled .static F23 constD23 D0 Zg κ z,
    closeTo_eval_adaptiveExec_bhOTPChannelSampled .adaptive F23 constD23 D0 Zg κ z,
    closeTo_eval_adaptiveExec_bhOTPSimSampled F23 constD23 (fun _ => ∅) Zg κ z,
    closeTo_eval_adaptiveExec_compAdaptiveSim_bhOTPSimSampled F23 constD23 (fun _ => ∅) D0 Zg κ z,
    advantage_bhOTPChannelSampled_fsmt_of_nonempty F23 constD23 D1 Zg κ (hne κ) z,
    bhOTPChannelSampled_fsmt_indistinguishableWithin_of_nonempty F23 constD23 D1 hne _,
    close_bhOTPChannelSampled_fsmt_of_nonempty F23 constD23 D1 hne Zg⟩

-- Negative boundary witness: twist-residue `badWord23` is rejected by `bhDeliverB` whereas valid
-- `encode g23` is accepted (and `∅` fails `C₀ ≠ ∅` required by the DDH-free theorems).
example :
    let wG := F23.encode d23 g23
    let base : BHState := { pubB := some wG }
    bhDeliverB F23 d23 badWord23 base = base ∧
    bhDeliverB F23 d23 wG base ≠ base ∧
    ¬ ((∅ : Finset (Fin 2)) ≠ ∅) := by
  intro wG base
  have hb : F23.isElem (d23, badWord23) = false := badWord23_not_isElem
  have hg : F23.isElem (d23, wG) = true := F23.isElem_encode d23 g23
  refine ⟨by
      simp only [bhDeliverB, base, hb, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte],
    fun heq => ?_, by decide⟩
  have h := congrArg BHState.deliveredB heq
  simp only [bhDeliverB, base, hg, Option.isNone_none, Bool.true_and, decide_true,
    Bool.true_or, ↓reduceIte] at h
  cases h

-- Concrete DDH + sampling bounds on `constD23` (sampled, fixed, and `compAdaptiveSim`).
example (κ : ℕ) (z : List Bool) :
    let gen := fun n => PMF.pure (constD23 n)
    let Z0 := bhZeroPadEnv F23 constD23
    let D0 := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      (fun _ => ∅) BHNetQ BHNetR
    let S0 := bhOTPSimSampled F23 constD23 (fun _ => ∅)
    let draw : Computational.Sampler := fun _ => pure z
    Game.advantage
      (Computational.sampled (adaptiveExec .adaptive (bhOTPChannelSampled F23 constD23) D0 Z0)
        draw κ)
      (Computational.sampled (adaptiveExec .adaptive (fsmtGroupAdaptive F23 constD23) S0 Z0)
        draw κ) ≤
      Game.advantage
        (F23.ddhRealGame gen (bhDDHDistinguisherSampled F23 (fun _ => ∅) Z0 draw) κ)
        (F23.ddhRandomGame gen (bhDDHDistinguisherSampled F23 (fun _ => ∅) Z0 draw) κ) +
        (5 : ℝ≥0) / 2 ^ κ ∧
    adaptiveAdvantage .adaptive (bhOTPChannelSampled F23 constD23)
      (fsmtGroupAdaptive F23 constD23) D0 S0 Z0 κ z ≤
      Game.advantage
        (F23.ddhRealGame gen (bhDDHDistinguisher F23 (fun _ => ∅) Z0 z) κ)
        (F23.ddhRandomGame gen (bhDDHDistinguisher F23 (fun _ => ∅) Z0 z) κ) +
        (5 : ℝ≥0) / 2 ^ κ ∧
    adaptiveAdvantage .adaptive (bhOTPChannelSampled F23 constD23)
      (fsmtGroupAdaptive F23 constD23) D0 (compAdaptiveSim S0 D0) Z0 κ z ≤
      Game.advantage
        (F23.ddhRealGame gen (bhDDHDistinguisher F23 (fun _ => ∅)
          (absorbAdaptiveAdversary D0 Z0) z) κ)
        (F23.ddhRandomGame gen (bhDDHDistinguisher F23 (fun _ => ∅)
          (absorbAdaptiveAdversary D0 Z0) z) κ) + (5 : ℝ≥0) / 2 ^ κ :=
  ⟨advantage_bhOTPChannelSampled_fsmt_sampled_le_ddh F23 constD23 (fun _ => ∅) _ _ κ,
   advantage_bhOTPChannelSampled_fsmt_le_ddh F23 constD23 (fun _ => ∅) _ κ z,
   advantage_bhOTPChannelSampled_fsmt_compAdaptiveSim_le_ddh F23 constD23 _ _ κ z⟩

-- Asymptotic `Computational.Close` for an abstract group family `F` assuming `DDH` (never
-- assuming `DDH` for fixed-width `d23`).
example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (hzero : ComputableInPolyTime (fun κ => F.encode (d κ) 0) encUnary encBits)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      C₀ BHNetQ BHNetR
    let S := bhOTPSimSampled F d C₀
    Computational.Close (adaptiveExec .adaptive (bhOTPChannelSampled F d) D (bhZeroPadEnv F d))
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S (bhZeroPadEnv F d)) ∧
    Computational.Close (adaptiveExec .adaptive (bhOTPChannelSampled F d) D (bhZeroPadEnv F d))
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (compAdaptiveSim S D)
        (bhZeroPadEnv F d)) := by
  intro D S
  have hZ0 := isOraclePPTOn_bhZeroPadEnv F hzero
  have hA : D.IsPPT bhAdaptiveNetPort bhAdaptiveNetPort :=
    Machine.isPPTFamily_id (WordInterface.net bhAdaptiveNetPort)
  have hrb := (Machine.isReplyBounded_id (n := 0) (WordInterface.net bhAdaptiveNetPort)).liftRight
    (iL := bhAdaptivePartyInterface)
  exact ⟨close_bhOTPChannelSampled_fsmt_of_ddh F hddh hZ0,
    close_bhOTPChannelSampled_fsmt_compAdaptiveSim_of_ddh F hddh hA hZ0
      (Computational.ReplyCapOn.of_global _ ∅ hrb)⟩

end CslibFrontierTests.Crypto.UCAdaptiveOTPChannelSampling
