/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.StateCodec
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.ChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyExchange
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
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

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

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

end CslibFrontierTests.Crypto.UCSyncSig
