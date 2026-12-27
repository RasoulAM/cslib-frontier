/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.StateCodec
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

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
`pk0` via `inspectKey 0`, injects a forged chain on unsigned `[false]`, advances the round, and
checks whether party `0` delivers `⟨[false], [0]⟩`. -/
private def forgeTagEnv :
    Environment 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigRealQ 2) (SyncSigRealR 2) := fun _ _ => do
  let _ ← queryParty 0 (.sendRound 0 {⟨[true], [0]⟩})
  let kr ← queryAdv (.inr (.inr (.inr (.inspectKey 0))))
  let pk := match kr with
    | .inr (.inr (.inr (.key (some k)))) => k
    | _ => []
  let _ ← queryAdv (.inr (.inr (.inr (.inject 0 ⟨[false], [⟨0, pk ++ [false]⟩]⟩))))
  let _ ← queryAdv (.inr (.inr (.inr .advanceRound)))
  let out ← queryParty 0 .readInbox
  return match out with
    | some (.inbox _ cs) => decide (⟨[false], [0]⟩ ∈ cs)
    | _ => false

/-- Concrete `tagWordSig` real-world execution of `forgeTagEnv` accepts the forged chain with
probability `1` for every security parameter `κ` and auxiliary input `z`. -/
private theorem eval_real_forgeTagEnv (κ : ℕ) (z : List Bool) :
    (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) {1} forgeTagEnv κ z).eval =
      PMF.pure true := by
  let pk : List Bool := true :: encUnary κ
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
  dsimp only [forgeTagEnv, queryParty, queryAdv]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    syncSigRealStep, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigJointInit, h01,
    ↓reduceIte, keys, hbatch, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.pure_map, PMF.pure_bind, SyncNetState.onInput, SyncNetState.onBackdoor,
    SyncNetState.registerKey_corrupt, SyncNetState.registerKey_currentRound,
    SyncNetState.registerKey_ready, routedPure_inr, Nat.zero_lt_one, and_self]
  refine congrArg PMF.pure (decide_eq_true_iff.mpr (Finset.mem_image.mpr ⟨scF, ?_, rfl⟩))
  simp [SyncNetState.prevInbox, verifiedInbox, SyncSignedChain.verify, SyncNetState.registerKey,
    tagWordSig, scF, show ∀ i : Fin 2, i ∉ ({1} : Finset (Fin 2)) → i = 0 by decide,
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
in party `0`'s inbox during `forgeTagEnv`: `fSyncSigWord` rejects every injected chain naming
honest `0` on a message not in `signed 0`. -/
private theorem eval_ideal_forgeTagEnv_eq_false
    (Sim : ExecAdversary 2 (SyncSigIn 2 (List Bool)) (SyncSigOut 2 (List Bool))
      (SyncSigBackQ 2 (List Bool)) (SyncSigBackR 2 (List Bool)) (SyncSigRealQ 2) (SyncSigRealR 2))
    (κ : ℕ) (z : List Bool) :
    (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} forgeTagEnv κ z).eval = PMF.pure false := by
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
      ∀ b ∈ (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} forgeTagEnv κ z).eval.support,
        b = false by
    have ht0 : (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} forgeTagEnv κ z).eval true = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun ht => absurd (hsupp true ht) (by decide)
    have hsum := (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} forgeTagEnv κ z).eval.tsum_coe
    rw [tsum_bool, ht0, add_zero] at hsum
    exact PMF.ext fun b => by cases b <;> simp [hsum, ht0]
  intro b hb
  dsimp only [exec] at hb
  rw [Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hb
  obtain ⟨s0, h0, hb1⟩ := hb
  obtain ⟨⟨b', st5'⟩, hb2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb1
  rw [Machine.closeEval_runFrom] at hb2
  simp only [forgeTagEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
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

/-- `forgeTagEnv` is uniform strict oracle PPT over `(syncSigPartyPort 2, syncSigRealNetPort 2)`.
-/
private theorem forgeTagEnv_isPPT :
    forgeTagEnv.IsPPT (syncSigPartyPort 2) (syncSigRealNetPort 2) := by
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
        (ProbOracleComp.query (q3 (forgeTagExtractPk z.2)) >>= fun _ =>
          ProbOracleComp.query q4 >>= fun _ =>
            ProbOracleComp.query q5 >>= fun out => pure (forgeTagInboxHit out)) := by
    have hq3 := IsOraclePPTOn.iff_encoded.mpr (iE.isOraclePPTOn_lowerWith_query
      (query := fun z : EnvParam × SyncSigRealR 2 => q3 (forgeTagExtractPk z.2))
      (limit := fun z => z.1.replyBound) (.const (Sum.inr ()))
      (forgeTagInjectReq_poly.comp (forgeTagExtractPk_poly.comp (ComputableInPolyTime.snd _ _)))
      (by fun_prop))
    exact iE.isOraclePPTOn_lowerWith_bind hq3 (h4.preprocess (ComputableInPolyTime.fst _ _))
  have h2 : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query q2 >>= fun kr =>
          ProbOracleComp.query (q3 (forgeTagExtractPk kr)) >>= fun _ =>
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
  dsimp only [forgeTagEnv, queryParty, queryAdv]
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
  refine ⟨forgeTagEnv_isPPT, ?_, ?_⟩
  · apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      (Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (syncSigPartyPort 2) (syncSigRealNetPort 2)))
  · dsimp only [Computational.ProtocolCap]
    rw [absorbAdversary_dummy]
    exact ⟨forgeTagCap, forgeTagCap_poly, fun e State oracle sO s0 hs0 =>
      forgeTagEnv_repliesFit e State oracle sO s0 hs0⟩

/-- Profiled computational UC falsification witness: `syncSigProtocol tagWordSig 2 0 1` does not
emulate `fSyncSigWord 2 0 1` over `(syncSigSource, syncSigTarget)` at `syncSigRealNetPort 2`. -/
private theorem not_emulatesOn_tagWordSig :
    ¬ Computational.EmulatesOn (syncSigPartyPort 2) (syncSigRealNetPort 2)
      (syncSigSource tagWordSig 2 0 1 (syncSigRealNetPort 2)) (syncSigTarget 2 _ _)
      (syncSigProtocol tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol := by
  intro hEm
  obtain ⟨Sim, hW⟩ := hEm (dummyAdversary 2 _ _) (syncSigSource_eligible_dummy tagWordSig 2 0 1)
  have hclose := hW.close {1} forgeTagEnv forgeTagEnv_tests_syncSigSource
  have hneg := hclose (fun _ => pure ([] : List Bool))
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have heq : (fun κ => Game.advantage
      (Computational.sampled
        (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) {1} forgeTagEnv)
        (fun _ => pure []) κ)
      (Computational.sampled
        (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} forgeTagEnv)
        (fun _ => pure []) κ)) = fun _ => (1 : ℝ≥0) := by
    funext κ
    have hreal : Computational.sampled
        (exec (syncSigProtocol tagWordSig 2 0 1) (dummyAdversary 2 _ _) {1} forgeTagEnv)
        (fun _ => pure []) κ = PMF.pure true := by
      rw [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
      exact eval_real_forgeTagEnv κ []
    have hideal : Computational.sampled
        (exec (fSyncSigWord 2 0 1).toProtocol Sim {1} forgeTagEnv)
        (fun _ => pure []) κ = PMF.pure false := by
      rw [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
      exact eval_ideal_forgeTagEnv_eq_false Sim κ []
    simp [Game.advantage, Game.succProbability, hreal, hideal]
  rw [heq] at hneg
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg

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
    exact eval_real_forgeTagEnv κ z
  have hideal : Computational.sampled
      (exec (fSyncSigWord 2 0 1).toProtocol
        (compSim (syncSigSim tagWordSig 2 0 1) (dummyAdversary 2 _ _)) {1} forgeTagEnv)
      (fun _ => pure z) κ = PMF.pure false := by
    rw [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact eval_ideal_forgeTagEnv_eq_false _ κ z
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
  have hreal := eval_real_forgeTagEnv κ z
  have hadv : ∀ Sim,
      advantage (syncSigProtocol tagWordSig 2 0 1) (fSyncSigWord 2 0 1).toProtocol
        (dummyAdversary 2 _ _) Sim {1} forgeTagEnv κ z = 1 := fun Sim => by
    have hideal := eval_ideal_forgeTagEnv_eq_false Sim κ z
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
