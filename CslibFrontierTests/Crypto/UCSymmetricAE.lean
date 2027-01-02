/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHComAndExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryptionConcrete
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Tests for Ideal Symmetric AE (`fae`) and UC Realization (`aeProtocol`)

Strict private `module` client exercising `faeFixedLen`, `aeProtocol`, `aeSim`, `ucToAEAdversary`,
non-dummy adversary admission, and `UC.Computational.EmulatesOn`:
* honest (`C = ∅`) length-only leakage, replay tolerance, first-write-wins collision immutability,
  immediate-poll rejection of unknown ciphertexts, and late-registration freshness;
* corrupted-party (`C = {0}`, `C = {1}`) key exposure, plaintext leakage, valid-length delivery,
  invalid-length `deliverRecv` filtering, and concrete real/ideal agreement via
  `eval_exec_aeProtocol_of_nonempty`;
* tight `1:1` honest-case reduction `advantage_uc_ae_eq_realIdealAE` witnessing unit advantage `1`
  on the non-hiding `taggedCipher`;
* admission of a concrete non-dummy strict-PPT adversary `keyProbeAdv` on custom control port
  `unitNetControlPort` (with `Computational.AdversaryCap` for `C = ∅` and unconditional admission
  for `C = {0}`) under `emulatesOn_aeProtocol`;
* `Profile.execCut` target hardening and `Computational.BoundedEmulation` (`#10521`): positive
  non-vacuity on a scaling `(κ, z)`-reading strict-PPT environment (including `prfEncryptThenMAC`
  and `keyProbeAdv`), minimal-hypothesis `protocolCap_fae_of_length`, unconditional refutation of
  `aeProtocol taggedCipher` emulation against every simulator, admission of reply-forwarding
  (non-request-cost-bounded) and non-`Machine.IsReplyBounded` / unbounded-output tests, and
  echo-doubling separation from `aeTargetProfile` and (for `C.Nonempty`) `aeSourceProfile`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCSymmetricAE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

private noncomputable def taggedCipher : SymmetricCipher where
  keyGen κ := pure (List.replicate κ true)
  encrypt _ _ msg := pure (true :: msg)
  decrypt _ _ ct := match ct with | true :: msg => some msg | _ => none
  keyGen_ppt :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
      (f := fun κ => List.replicate κ true) fun _ => rfl).isPPTOn
  encrypt_ppt :=
    ((((ComputableInPolyTime.sumInr encBits encBits).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).of_enc_eq
      fun ⟨_, _, _⟩ => rfl) :
      ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => true :: x.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits).isPPTOn
  decrypt_polyTime := by
    have hct : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hhead : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2.headD false)
        (encProd encUnary (encProd encBits encBits)) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hct
    have htail : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2.tail)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      (ListEncoding.tail (enc₁ := encBool) (enc := encBits)).computableInPolyTime.comp hct
    exact (ComputableInPolyTime.ite hhead
      ((ComputableInPolyTime.optionSome encBits).comp htail)
      (ComputableInPolyTime.const none)).of_enc_eq fun ⟨_, _, ct⟩ => by
        cases ct with | nil => rfl | cons b _ => cases b <;> rfl
  decrypt_encrypt := by
    intro _ _ _ _ _ _ hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct; subst hct; rfl

private theorem taggedCipher_keyGen (κ : ℕ) :
    taggedCipher.keyGen κ = pure (List.replicate κ true) := rfl
private theorem taggedCipher_encrypt (κ : ℕ) (k msg : List Bool) :
    taggedCipher.encrypt κ k msg = pure (true :: msg) := rfl
private theorem taggedCipher_decrypt (κ : ℕ) (k ct : List Bool) :
    taggedCipher.decrypt κ k ct = match ct with | true :: msg => some msg | _ => none := rfl
private theorem taggedCipher_ctLenLE (n : ℕ) : taggedCipher.CiphertextLengthLE n (n + 1) := by
  intro _ _ msg hmsg ct hct
  rw [taggedCipher_encrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct; simp [hmsg]
private theorem taggedCipher_keyLenBound_two : 2 ≤ keyLenBound taggedCipher 2 := by
  simpa using keyLenBound_ge taggedCipher 2 [true, true]
    (by simp [taggedCipher_keyGen, ProbComp.eval_pure])
private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = Prod.map f id <$> x s := StateT.run_map f x s

local macro "run_fae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, IdealFunctionality.toProtocol,
    faeFixedLen, fae, AEState.input, AEState.backdoor, AEReady1.resolve,
    insertTableIfAbsent, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    StateT.run_map, ProbOracleComp.sample_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  simp only [StateT.run, stateT_map_apply, map_pure, ProbOracleComp.sample_pure,
    Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Fin.isValue,
    Finset.not_nonempty_empty, Finset.singleton_nonempty, Finset.notMem_empty,
    Finset.mem_singleton, zero_ne_one, one_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Bool.and_eq_true,
    Option.isNone_iff_eq_none, beq_iff_eq, List.lookup_isSome_iff, Prod.exists, exists_and_right,
    exists_eq_right', exists_eq_right, exists_eq_left', Option.filter_none,
    Option.filter_eq_some_iff, Option.filter_eq_none_iff, forall_eq', not_false_eq_true,
    Bool.decide_and, Option.some.injEq, AEOutput.received.injEq, Bool.and_self_left,
    Sum.inl.injEq, Sum.inr.injEq, AEBackR.pendingSend.injEq, Option.map_eq_some_iff,
    Option.map_eq_none_iff, and_false, decide_true, decide_false, and_self, Bool.false_eq_true,
    AEBackPending.leakage.injEq, AEBackPending.plaintext.injEq, List.lookup_nil,
    Option.isSome_none, List.lookup_cons_self, Option.isSome_some, List.lookup_singleton,
    List.cons_beq_cons, beq_true, BEq.rfl, Bool.and_true, Bool.and_self, Prod.map_fst,
    Prod.map_snd, id_eq]))

private abbrev faeSpec :=
  execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR)
private abbrev realAESpec :=
  execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
private abbrev qFae (q : (Fin 2 × AEInput) ⊕ RoutedNetQ 2 AEInput AEBackQ) :
    ProbOracleComp faeSpec (faeSpec q) :=
  ProbOracleComp.query (spec := faeSpec) q
private abbrev qReal (q : (Fin 2 × AEInput) ⊕ RoutedNetQ 2 AEInput AENetQ) :
    ProbOracleComp realAESpec (realAESpec q) :=
  ProbOracleComp.query (spec := realAESpec) q

private def faeHonestSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inl (0, .send [true]))
    let r0 ← qFae (.inr (.inr .readPendingSend))
    let _ ← qFae (.inl (0, .send [true, false]))
    let r1 ← qFae (.inr (.inr .readPendingSend))
    let _ ← qFae (.inr (.inr (.deliverSend [true, true])))
    let _ ← qFae (.inr (.inr (.deliverRecv [true, true] none)))
    let p1 ← qFae (.inl (1, .poll))
    let _ ← qFae (.inr (.inr (.deliverRecv [true, true] none)))
    let p2 ← qFae (.inl (1, .poll))
    let _ ← qFae (.inl (0, .send [false, true]))
    let _ ← qFae (.inr (.inr (.deliverSend [true, true])))
    let _ ← qFae (.inr (.inr (.deliverRecv [true, true] none)))
    let p3 ← qFae (.inl (1, .poll))
    let _ ← qFae (.inr (.inr (.deliverRecv [false, false] (some [false, false]))))
    let p4 ← qFae (.inl (1, .poll))
    return decide (r0 = Sum.inr (.pendingSend none) ∧
      r1 = Sum.inr (.pendingSend (some (.leakage 2))) ∧
      p1 = some (.received (some [true, false])) ∧ p2 = some (.received (some [true, false])) ∧
      p3 = some (.received (some [true, false])) ∧ p4 = some (.received none))

/-- Concrete honest (`C = ∅`) execution of `faeFixedLen`: wrong-length filtering, length-only
leakage, replay tolerance, first-write-wins collision immutability, and immediate-poll rejection. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) ∅ faeHonestSchedule 2 []).eval =
    PMF.pure true := by unfold faeHonestSchedule qFae; run_fae

private def faeLateRegSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inr (.inr (.deliverRecv [false, true] none)))
    let _ ← qFae (.inl (0, .send [true, false]))
    let _ ← qFae (.inr (.inr (.deliverSend [false, true])))
    let p ← qFae (.inl (1, .poll))
    return decide (p = some (.received (some [true, false])))

/-- Late-registration freshness distinction under `C = ∅`: registering an initially unknown
ciphertext between `deliverRecv` and `poll` opens the pending slot to the registered message. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) ∅ faeLateRegSchedule 2 []).eval =
    PMF.pure true := by unfold faeLateRegSchedule qFae; run_fae

private def faeCorruptSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inl (0, .send [true, false]))
    let r ← qFae (.inr (.inr .readPendingSend))
    let _ ← qFae (.inr (.inr (.deliverRecv [false] (some [false, true]))))
    let p ← qFae (.inr (.inl (1, .poll)))
    return decide (r = Sum.inr (.pendingSend (some (.plaintext [true, false]))) ∧
      p = Sum.inl (some (.received (some [false, true]))))

/-- Corrupted (`C = {1}`) behavior of `faeFixedLen`: plaintext leakage and valid-length delivery. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1} faeCorruptSchedule 2 []).eval =
    PMF.pure true := by unfold faeCorruptSchedule qFae; run_fae

private def faeCorruptInvalidLenSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← qFae (.inr (.inr (.deliverRecv [false] (some [true]))))
    let p ← qFae (.inr (.inl (1, .poll)))
    return decide (p = Sum.inl (some (.received none)))

/-- Corrupted (`C = {1}`) `deliverRecv` filters out invalid-length payloads on `faeFixedLen`. -/
example :
    (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1}
      faeCorruptInvalidLenSchedule 2 []).eval = PMF.pure true := by
  unfold faeCorruptInvalidLenSchedule qFae; run_fae

private def honestAESchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let k? ← qReal (.inr (.inr .getKey))
    let _ ← qReal (.inl (0, .send [true, false]))
    let c? ← qReal (.inr (.inr .deliverSend))
    match (c? : RoutedNetR AEOutput AENetR) with
    | Sum.inr (some c) =>
      let _ ← qReal (.inr (.inr (.deliverRecv c)))
      let pGood ← qReal (.inl (1, .poll))
      let _ ← qReal (.inr (.inr (.deliverRecv [false, true, false])))
      let pBad ← qReal (.inl (1, .poll))
      return decide (k? = Sum.inr none ∧ pGood = some (.received (some [true, false])) ∧
        pBad = some (.received none))
    | _ => return false

local macro "run_real_ae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, aeProtocol, RealAEState.partyStep,
    RealAEState.netStep, taggedCipher_keyGen, taggedCipher_encrypt, taggedCipher_decrypt,
    SymmetricCipher.decryptChecked, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, Machine.closeProgram_sample, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_map, Machine.runFrom_pure, StateT.run_map, StateT.run,
    stateT_map_apply, map_pure, bind_pure_comp, ProbOracleComp.sample_pure, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
    List.reduceReplicate, Fin.isValue, Finset.not_nonempty_empty, Finset.singleton_nonempty,
    Finset.notMem_empty, Finset.mem_singleton, one_ne_zero, ↓reduceIte, ↓dreduceIte,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, BEq.rfl, Bool.and_true,
    Bool.true_and, Option.isNone_iff_eq_none, Bool.and_eq_true, beq_iff_eq, Bool.decide_and,
    decide_true, Function.comp_apply, Prod.map_apply, Prod.map_snd, id_eq, Option.filter_none,
    Option.some.injEq, AEOutput.received.injEq, Option.filter_eq_some_iff, Sum.inr.injEq,
    and_self]))

/-- Real `aeProtocol taggedCipher` passes all honest checks. -/
example : (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅ honestAESchedule 2 []).eval =
    PMF.pure true := by unfold honestAESchedule qReal; run_real_ae

/-- Ideal `faeFixedLen` + `aeSim taggedCipher` passes all honest functional checks. -/
example :
    (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅
      honestAESchedule 2 []).eval = PMF.pure true := by
  simp only [exec, execMachine, compSim, dummyAdversary, Machine.run_comp, Machine.liftRight_comp,
    Machine.liftRight_id, Machine.link_comp, Machine.link_id]
  simp only [Machine.link, Machine.liftRight, honestAESchedule, qReal, aeSim, aeSimOf,
    taggedCipher_keyGen, taggedCipher_encrypt, Machine.runFrom_bind, Machine.runFrom_query,
    ProbOracleComp.sample_pure]
  simp only [Machine.run, Machine.link, faeFixedLen, fae, AEState.input, Fin.isValue,
    Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, AEReady1.resolve, AEState.backdoor,
    insertTableIfAbsent, List.lookup_isSome_iff, Prod.exists, exists_and_right, exists_eq_right',
    IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, corruptRouter,
    Finset.notMem_empty, ↓dreduceIte, Finset.not_nonempty_empty, decide_false, List.reduceReplicate,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Machine.liftRightProgram_pure, StateT.lift,
    bind_pure_comp, pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Bool.decide_and, bind_assoc, bind_map_left, decide_true, Bool.true_and, map_bind,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, taggedCipher_keyLenBound_two,
    Machine.runFrom_bind, Machine.runFrom_query, routeNet_inr, stateT_map_apply, map_pure,
    Prod.map_apply, id_eq, Machine.runFrom_map, Functor.map_map, Prod.map_fst, and_self,
    Option.map_some, Machine.liftRightProgram_map, List.lookup_nil, Option.isSome_none,
    Option.filter_none, one_ne_zero, Option.some.injEq, AEOutput.received.injEq,
    List.lookup_cons_self, List.lookup_singleton, List.cons_beq_cons, beq_true, beq_false,
    Bool.not_true, BEq.rfl, Bool.and_true, Bool.and_self, Machine.closeProgram_pure,
    ProbComp.eval_pure]

/-! ### Honest-case `1:1` reduction bridge and unit-advantage separation -/

private def distinguishEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let _ ← qReal (.inl (0, .send [true, false]))
    let c? ← qReal (.inr (.inr .deliverSend))
    return decide (c? = Sum.inr (some [true, true, false]))

/-- Real/ideal unit-advantage equality for `distinguishEnv` on the non-hiding `taggedCipher` at
`κ = 2`, `C = ∅`, both in UC execution and through `ucToAEAdversary`. -/
private theorem distinguishEnv_uc_and_ae_advantage :
    Game.advantage
      (Computational.sampled (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅
        distinguishEnv) (fun _ => pure []) 2)
      (Computational.sampled (exec faeFixedLen.toProtocol
        (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅ distinguishEnv)
        (fun _ => pure []) 2) = 1 ∧
    Game.advantage
      (ProbComp.eval (taggedCipher.aeRealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2))
      (ProbComp.eval (taggedCipher.aeIdealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2)) = 1 := by
  have hReal : Computational.sampled
      (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅ distinguishEnv)
      (fun _ => pure []) 2 = PMF.pure true := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    unfold distinguishEnv qReal; run_real_ae
  have hIdeal : Computational.sampled
      (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅
        distinguishEnv) (fun _ => pure []) 2 = PMF.pure false := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    simp only [exec, execMachine, compSim, dummyAdversary, Machine.run_comp,
      Machine.liftRight_comp, Machine.liftRight_id, Machine.link_comp, Machine.link_id]
    simp only [Machine.link, Machine.liftRight, distinguishEnv, qReal, aeSim, aeSimOf,
      taggedCipher_keyGen, taggedCipher_encrypt, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, ProbOracleComp.sample_pure]
    simp only [Machine.run, Machine.link, faeFixedLen, fae, AEState.input, Fin.isValue,
      Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, AEReady1.resolve, AEState.backdoor,
      insertTableIfAbsent, List.lookup_isSome_iff, Prod.exists, exists_and_right, exists_eq_right',
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure, corruptRouter,
      Finset.notMem_empty, ↓dreduceIte, Finset.not_nonempty_empty, decide_false,
      List.reduceReplicate, StateT.lift, bind_pure_comp, pure_bind, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, map_bind, bind_map_left, Functor.map_map, List.length_cons,
      List.length_nil, zero_add, Nat.reduceAdd, taggedCipher_keyLenBound_two, ↓reduceIte,
      Machine.runFrom_bind, Machine.runFrom_query, routeNet_inr, stateT_map_apply, map_pure,
      Prod.map_apply, id_eq, Machine.runFrom_map, Prod.map_fst, and_self, Bool.false_eq_true,
      Option.map_some, Machine.liftRightProgram_map, List.lookup_nil, Option.isSome_none,
      Sum.inr.injEq, Option.some.injEq, List.cons.injEq, and_true, and_false,
      Machine.closeProgram_pure, ProbComp.eval_pure]
  have hUC : Game.advantage
      (Computational.sampled (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅
        distinguishEnv) (fun _ => pure []) 2)
      (Computational.sampled (exec faeFixedLen.toProtocol
        (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅ distinguishEnv)
        (fun _ => pure []) 2) = 1 := by
    rw [hReal, hIdeal]; simp [Game.advantage, Game.succProbability]
  refine ⟨hUC, ?_⟩
  rw [← advantage_uc_ae_eq_realIdealAE taggedCipher (fun n => n + 1) taggedCipher_ctLenLE]
  exact hUC

/-- Distinguisher checking whether the emitted ciphertext equals `true :: [true, false]` achieves
advantage `1` on the non-hiding `taggedCipher`, matched identically by `ucToAEAdversary` via
`advantage_uc_ae_eq_realIdealAE`. -/
example :
    Game.advantage
      (ProbComp.eval (taggedCipher.aeRealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2))
      (ProbComp.eval (taggedCipher.aeIdealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2)) = 1 :=
  distinguishEnv_uc_and_ae_advantage.2

/-! ### Corrupted-party concrete execution (`C = {0}`) -/

private def corrupt0Schedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let k? ← qReal (.inr (.inr .getKey))
    let _ ← qReal (.inr (.inl (0, .send [true, false])))
    let c? ← qReal (.inr (.inr .deliverSend))
    let _ ← qReal (.inr (.inr (.deliverRecv [true, false, true])))
    let p1 ← qReal (.inl (1, .poll))
    return decide (k? = Sum.inr (some [true, true]) ∧ c? = Sum.inr (some [true, true, false]) ∧
      p1 = some (.received (some [false, true])))

/-- Real and ideal worlds both evaluate to `PMF.pure true` for `C = {0}` and coincide via
`eval_exec_aeProtocol_of_nonempty`. -/
example :
    (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0} corrupt0Schedule 2 []).eval =
      PMF.pure true ∧
    (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) {0}
      corrupt0Schedule 2 []).eval = PMF.pure true := by
  have hReal : (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0}
      corrupt0Schedule 2 []).eval = PMF.pure true := by unfold corrupt0Schedule qReal; run_real_ae
  refine ⟨hReal, ?_⟩
  rw [← eval_exec_aeProtocol_of_nonempty taggedCipher (dummyAdversary 2 _ _)
    (by simp : ({0} : Finset (Fin 2)).Nonempty) corrupt0Schedule 2 []]; exact hReal

/-! ### Non-dummy strict-PPT adversary admission and `AdversaryCap` -/

private def unitNetControlPort : WordPort Unit AENetR where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encSilentOption encBits
  replyDecoder := Decoder.option Decoder.bits

private def keyProbeAdv :
    ExecAdversary 2 AEInput AEOutput AENetQ AENetR Unit AENetR :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun () () => do
      match ← ProbOracleComp.query (spec := netSpec _ _) (.inr .getKey) with
      | .inr r => pure (r, ())
      | .inl _ => pure (none, ())
  }

private theorem keyProbeAdv_isPPT : keyProbeAdv.IsPPT aeRealNetPort unitNetControlPort := by
  let Call := PPTParam 2 × ((WordInterface.net unitNetControlPort).Channel × List Bool) × List Bool
  let encC : Call ↪ List Bool :=
    encHandlerCall (encPPTParam 2)
      (encFinite (WordInterface.net unitNetControlPort).Channel) encBits
  have hRb : ComputableInPolyTime (fun x : Call => x.1.replyBound) encC encUnary :=
    encPPTParam_replyBound_polyTime 2 (ComputableInPolyTime.fst _ _)
  have hDec :
      ComputableInPolyTime (fun z : Call × List Bool => aeRealNetPort.replyDecoder.decode z.2)
      (encProd encC encBits) (encSum aePartyPort.reply (encSilentOption encBits)) :=
    (aeRealNetPort.replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd encC encBits)).of_enc_eq fun _ => by
        simp [aeRealNetPort, WordPort.sum, aeNetPort]
  have hPost : ComputableInPolyTime (fun z : Call × List Bool =>
      match aeRealNetPort.replyDecoder.decode z.2 with
      | .inr r => (unitNetControlPort.reply r, encUnit ())
      | .inl _ => (unitNetControlPort.reply none, encUnit ()))
      (encProd encC encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.sumElimWithInput
      (left := fun _ (_ : Option AEOutput) => (unitNetControlPort.reply none, encUnit ()))
      (right := fun _ (r : Option (List Bool)) => (unitNetControlPort.reply r, encUnit ()))
      hDec (ComputableInPolyTime.const (unitNetControlPort.reply none, encUnit ()))
      ((ComputableInPolyTime.snd (encProd encC encBits)
        (encSilentOption encBits)).encoding_comp.prod
        (ComputableInPolyTime.const (encUnit ())))).of_enc_eq fun z => by
          cases aeRealNetPort.replyDecoder.decode z.2 <;> rfl
  have hHandle : IsOraclePPTOn (Operation := (WordInterface.net aeRealNetPort).Channel)
      encC (encProd encBits encBits)
      (fun x => wordHandle keyProbeAdv (WordInterface.net aeRealNetPort)
        (WordInterface.net unitNetControlPort) (fun _ _ => WordCodec.ofDecoder Decoder.unit)
        x.1 x.2.1 x.2.2) :=
    ((IsOraclePPTOn.query_take () (ComputableInPolyTime.const (aeRealNetPort.query (.inr .getKey)))
      hRb).map_with (f := fun _ w => match aeRealNetPort.replyDecoder.decode w with
        | .inr r => (unitNetControlPort.reply r, encUnit ())
        | .inl _ => (unitNetControlPort.reply none, encUnit ())) hPost).congr
      fun ⟨p, ⟨⟨⟩, req⟩, st⟩ _ oracle s => by
        dsimp only [wordHandle, keyProbeAdv, WordCodec.ofDecoder, Decoder.unit, WordInterface.net,
          StateT.run]
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          PMF.bind_map, Function.comp_def, Prod.map, id_eq]
        rw [PMF.map]; congr 1; funext ⟨w, s'⟩
        dsimp only [Function.comp_def, Prod.map, id_eq]
        cases aeRealNetPort.replyDecoder.decode (List.take p.replyBound w) <;>
          simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
            Prod.map, id_eq] <;> rfl
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.unit
    init := (ComputableInPolyTime.const (encUnit ())).isPPTOn.congr fun _ => by
      simp [keyProbeAdv]; rfl
    handle := hHandle
    normalize := ComputableInPolyTime.const (encUnit ())
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p ⟨⟨⟩, req⟩ () ⟨r, s'⟩ hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨⟨_, ⟨⟩⟩, _, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      cases (Prod.mk.inj hEq).2; simp }⟩

private theorem keyProbeAdv_isReplyBounded :
    Machine.IsReplyBounded keyProbeAdv
      (WordInterface.net aeRealNetPort) (WordInterface.net unitNetControlPort) := by
  obtain ⟨bTake, hbTake_poly, hbTake⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net aeRealNetPort)
  refine ⟨bTake, hbTake_poly, fun p () () x hx => ?_⟩
  dsimp only [keyProbeAdv, StateT.run] at hx
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.net] at hx
  obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  obtain ⟨t, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
  cases hr' : aeRealNetPort.replyDecoder.decode (List.take p.replyBound w) with
  | inl _ =>
    simp only [hr', ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    simp [WordInterface.net, unitNetControlPort]
  | inr o =>
    simp only [hr', ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have h1 := hbTake p (.inr .getKey) w
    dsimp only [WordInterface.net] at h1; rw [hr'] at h1
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, unitNetControlPort,
      encSum_inr, List.length_cons] at h1 ⊢; omega

private theorem keyProbeAdv_cap (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput Unit AENetR) :
    Computational.AdversaryCap aePartyPort aeRealNetPort unitNetControlPort keyProbeAdv C Z :=
  Computational.ReplyCap.of_global Z C keyProbeAdv_isReplyBounded.liftRight

/-- Non-dummy strict-PPT adversary `keyProbeAdv` on custom control port `unitNetControlPort`
is admitted by `emulatesOn_aeProtocol` (using `keyProbeAdv_cap` when `C = ∅`, and without needing
any reply cap when `C.Nonempty`). -/
example (E : SymmetricCipher) (hAE : E.RealIdealAE)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Unit AENetR)
    (hZ : Z.IsPPT aePartyPort unitNetControlPort) :
    ∃ S, Computational.Close (exec (aeProtocol E) keyProbeAdv C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_aeProtocol E unitNetControlPort hAE keyProbeAdv
    ⟨keyProbeAdv_isPPT, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, fun _ => keyProbeAdv_cap C Z⟩⟩

/-! ### Concrete `1:1` query-bounded UC bounds and `C = ∅` non-vacuity -/

private theorem distinguishEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    (distinguishEnv κ z).IsQueryBounded 2 := by
  unfold distinguishEnv qReal
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)

/-- Applying `uc_ae_indistinguishableWithin_of_queryWithin` on `C = ∅` with the evaluated
`2`-query tester `distinguishEnv` gives a `2`-query `ucToAEAdversary` for arbitrary `aux` and
refutes `1 / 2`-security for `taggedCipher`. -/
example (aux : List Bool) :
    (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
      (fun _ => pure []) 2 aux).IsQueryBounded 2 ∧
    ¬ Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (taggedCipher.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (taggedCipher.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) (fun _ _ => (1 / 2 : NNReal)) := by
  have hqA : ∀ z ∈ (ProbComp.eval (pure [] : ProbComp (List Bool))).support,
      (absorbAdversary ∅ (dummyAdversary 2 _ _) distinguishEnv 2 z).IsQueryBounded 2 :=
    fun z _ => by simpa only [absorbAdversary_dummy] using distinguishEnv_isQueryBounded 2 z
  refine ⟨isQueryBounded_ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _)
      distinguishEnv (fun _ => pure []) 2 2 aux hqA, fun hAE => ?_⟩
  have huc := uc_ae_indistinguishableWithin_of_queryWithin hAE (dummyAdversary 2 _ _) ∅
    2 2 (distinguishEnv, fun _ => pure []) (fun _ => hqA)
  dsimp only at huc
  rw [distinguishEnv_uc_and_ae_advantage.1] at huc
  have hlt : (1 : ℝ) ≤ 1 / 2 := by simpa using NNReal.coe_le_coe.mpr huc
  norm_num at hlt

/-- External-`module` unfolding witness for `@[expose]` on `aeConfAttack` and `aeForgeAttack` in
`AuthenticatedEncryptionConcrete.lean`: under plain `import`, both two-query attack environments
unfold definitionally to their exact `do` blocks. -/
example (κ : ℕ) (z : List Bool) :
    aeConfAttack κ z =
      (do
        let _ ← queryParty (n := 2) (In := AEChallengeInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEChallengeInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          0 (.sendPair (List.replicate κ false) (List.replicate κ true))
        let r ← queryAdv (n := 2) (In := AEChallengeInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEChallengeInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          (.inr .readPendingSend)
        pure <| decide (r = .inr (.pendingSend (some (.plaintext (List.replicate κ false)))))) ∧
    aeForgeAttack κ z =
      (do
        let _ ← queryAdv (n := 2) (In := AEInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          (.inr (.deliverRecv [] (some [true])))
        let _ ← queryParty (n := 2) (In := AEInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEInput AEBackQ)
          (AdvR := RoutedNetR AEOutput AEBackR)
          1 .poll
        pure true) :=
  ⟨rfl, rfl⟩

/-! ### `Profile.execCut` target hardening, `BoundedEmulation`, and separation (`#10521`) -/

private def aeScaleDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem aeScaleDraw_isPPT : IsPPTOn encUnary encBits aeScaleDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private theorem computable_aeDeliverRecv_query :
    ComputableInPolyTime (fun c : List Bool => aeRealNetPort.query (.inr (.deliverRecv c)))
      encBits encBits :=
  (by realize_ppt : ComputableInPolyTime (fun c : List Bool => true :: true :: false :: c)
    encBits encBits).of_enc_eq fun _ => rfl

/-- Scaling `(κ, z)`-reading interactive environment: sends the valid `κ`-bit plaintext `0^κ` to
party `0`, delivers candidate ciphertext `true :: z` to receiver `1`, polls party `1`, and checks
whether party `1` outputs `1^κ`. -/
private def aeScaleEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun κ z => do
    let _ ← qReal (.inl (0, .send (List.replicate κ false)))
    let _ ← qReal (.inr (.inr (.deliverRecv (true :: z))))
    let p ← qReal (.inl (1, .poll))
    return decide (p = some (.received (some (List.replicate κ true))))

private theorem aeScaleEnv_isPPT : aeScaleEnv.IsPPT aePartyPort aeRealNetPort := by
  have hsend : ComputableInPolyTime
      (fun e : EnvParam => aePartyPort.query (0, .send (List.replicate e.secParam false)))
      encEnvParam encBits := by
    have hq : ComputableInPolyTime
        (fun e : EnvParam => ((0 : Fin 2), AEInput.send (List.replicate e.secParam false)))
        encEnvParam (encProd (encFinEnum (Fin 2)) encAEInput) := by
      realize_ppt
    exact hq.encoding_comp
  have hdel : ComputableInPolyTime
      (fun e : EnvParam => aeRealNetPort.query (.inr (.deliverRecv (true :: e.aux))))
      encEnvParam encBits :=
    computable_aeDeliverRecv_query.comp (by realize_ppt)
  have hchk : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        decide (p.2 = true :: true :: List.replicate p.1.secParam true))
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  have hpoll := aeExecWire.isOraclePPTOn_lowerWith_queryBind
    (ea := encEnvParam) (ec := encBool) (lim := EnvParam.replyBound)
    (q := fun _ => Sum.inl (1, .poll))
    (k := fun e w => pure (decide (w = true :: true :: List.replicate e.secParam true)))
    (.const (Sum.inl ())) (.const _) (by fun_prop)
    (hchk.isOraclePPTOn.of_eq fun _ => by simp only [ProbOracleComp.lowerWith_pure])
  have h23 := aeExecWire.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inr (.inr (.deliverRecv (true :: e.aux))))
    (.const (Sum.inr ())) hdel (by fun_prop) hpoll
  have h123 := aeExecWire.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inl (0, .send (List.replicate e.secParam false)))
    (.const (Sum.inl ())) hsend (by fun_prop) h23
  refine h123.of_eq fun e => congrArg (ProbOracleComp.lowerWith aeExecWire e.replyBound) ?_
  dsimp only [aeScaleEnv, qReal]
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
    congrArg (_ >>= ·) (funext fun r => ?_)))
  exact congrArg pure (decide_eq_decide.mpr
    (aePartyPort.reply.injective.eq_iff (a := r)
      (b := some (.received (some (List.replicate e.secParam true))))))

private theorem aeScaleEnv_cost :
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded aeExecWire.requestCost (aeScaleEnv κ z) (B (κ, z)) := by
  let c0 := (aePartyPort.query (0, .send [])).length
  let c2 := (aePartyPort.query (1, .poll)).length + 1
  let B : ℕ × List Bool → ℕ := fun p => (c0 + p.1 + 1) + (p.2.length + 5) + c2
  refine ⟨B, by realize_ppt [B], fun κ z => ?_⟩
  have h0 : (aePartyPort.query (0, .send (List.replicate κ false))).length = c0 + κ := by
    change (encProd (encFinEnum (Fin 2)) encAEInput
      (0, .send (List.replicate κ false))).length =
      (encProd (encFinEnum (Fin 2)) encAEInput (0, .send [])).length + κ
    simp only [length_encProd]
    change _ + (List.replicate κ false).length.succ = _ + 1 + κ
    rw [List.length_replicate]
    omega
  have h1 : (aeRealNetPort.query (.inr (.deliverRecv (true :: z)))).length = z.length + 4 := rfl
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · change (aePartyPort.query (0, .send (List.replicate κ false))).length + 1 ≤ B (κ, z)
    dsimp only [B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
  · change (aeRealNetPort.query (.inr (.deliverRecv (true :: z)))).length + 1 ≤
      B (κ, z) - ((aePartyPort.query (0, .send (List.replicate κ false))).length + 1)
    dsimp only [B]
    omega
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => .pure _ _⟩
  change c2 ≤ B (κ, z) -
    ((aePartyPort.query (0, .send (List.replicate κ false))).length + 1) -
    ((aeRealNetPort.query (.inr (.deliverRecv (true :: z)))).length + 1)
  dsimp only [B]
  omega

/-- Unconditional `#10521` checks across arbitrary `C : Finset (Fin 2)`: `aeScaleEnv` has no
constant `requestCost` bound along either `κ` or `z.length`; `faeFixedLen_isPPT`, all `ProtocolCap`
and `ExecCap` theorems (including `protocolCap_fae_of_length` on an arbitrary non-computable
`sel : ℕ → Bool` and `p : ℕ → List Bool → Bool` and arbitrary `S`, `Z`), and both closed strict-PPT
output laws hold unconditionally, including on `prfEncryptThenMAC` over the identity family. -/
example (E : SymmetricCipher) (C : Finset (Fin 2)) (sel : ℕ → Bool)
    (p : ℕ → List Bool → Bool) {Q R : Type}
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    let idEtM := prfEncryptThenMAC (fun _ x => x) (by realize_ppt) (fun _ _ h => h)
    let msgBound : ℕ → ℕ := fun κ => if sel κ then κ ^ 2 + 1 else 0
    (¬ ∃ B0 : ℕ, ∀ κ, OracleComp.IsCostBounded aeExecWire.requestCost (aeScaleEnv κ []) B0) ∧
    (¬ ∃ B0 : ℕ, ∀ z, OracleComp.IsCostBounded aeExecWire.requestCost (aeScaleEnv 0 z) B0) ∧
    faeFixedLen.IsPPT aePartyPort aeBackPort ∧
    Computational.ProtocolCap aePartyPort aeBackPort
      (fae (fun κ m => p κ m && decide (m.length ≤ msgBound κ))).toProtocol S C Z ∧
    Computational.ProtocolCap aePartyPort aeBackPort faeFixedLen.toProtocol S C Z ∧
    Computational.ExecCap aePartyPort aeNetPort aeRealNetPort (aeProtocol E) D C aeScaleEnv ∧
    Computational.ExecCap aePartyPort aeBackPort aeRealNetPort
      faeFixedLen.toProtocol (aeSim E) C aeScaleEnv ∧
    Computational.ExecCap aePartyPort aeBackPort aeRealNetPort
      faeFixedLen.toProtocol (compSim (aeSim E) D) C aeScaleEnv ∧
    Computational.AdversaryCap aePartyPort aeIdealNetPort aeRealNetPort
      (compSim (aeSim E) D) C aeScaleEnv ∧
    IsPPT encBool (fun κ z => exec faeFixedLen.toProtocol (compSim (aeSim E) D) C aeScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (aeProtocol E) D C aeScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (aeProtocol idEtM) D C aeScaleEnv κ z) := by
  intro D idEtM msgBound
  have hnoK : ¬ ∃ B0 : ℕ, ∀ κ,
      OracleComp.IsCostBounded aeExecWire.requestCost (aeScaleEnv κ []) B0 := by
    rintro ⟨B0, hB0⟩
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1))).1
    change (encProd (encFinEnum (Fin 2)) encAEInput
      (0, .send (List.replicate (B0 + 1) false))).length + 1 ≤ B0 at hle
    rw [length_encProd] at hle
    change _ + (List.replicate (B0 + 1) false).length.succ + 1 ≤ B0 at hle
    rw [List.length_replicate] at hle
    omega
  have hnoZ : ¬ ∃ B0 : ℕ, ∀ z,
      OracleComp.IsCostBounded aeExecWire.requestCost (aeScaleEnv 0 z) B0 := by
    rintro ⟨B0, hB0⟩
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (List.replicate B0 false))).2 none
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
    change (List.replicate B0 false).length + 4 + 1 ≤ B0 - _ at hle
    rw [List.length_replicate] at hle
    omega
  have hpoly : PolynomiallyBounded msgBound :=
    PolynomiallyBounded.of_forall_le 2 2 fun κ => by
      have h1 : κ ^ 2 ≤ (κ + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ κ) 2
      have h2 : 1 ≤ (κ + 1) ^ 2 := Nat.one_le_pow 2 (κ + 1) (Nat.succ_pos κ)
      dsimp only [msgBound]
      split_ifs <;> omega
  have hD := aeExecCutSource_eligible_dummy
  have hT := aeExecCutSource_tests_dummy C aeScaleEnv_isPPT
  have hRealCap := execCap_aeProtocol_of_cost E aeRealNetPort hD.1 C aeScaleEnv aeScaleEnv_cost
  have hAdvCap := (execCap_aeProtocol_iff E aeRealNetPort D C aeScaleEnv).mp hRealCap
  have hIdealCap := execCap_faeFixedLen_compSim_aeSim E aeRealNetPort hAdvCap
  have hIdealAdvCap :=
    (execCap_faeFixedLen_iff aeRealNetPort (compSim (aeSim E) D) C aeScaleEnv).mp hIdealCap
  exact ⟨hnoK, hnoZ, faeFixedLen_isPPT,
    protocolCap_fae_of_length hpoly (fun _ _ h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2) S C Z,
    protocolCap_faeFixedLen S C Z, hRealCap, execCap_faeFixedLen_aeSim E C aeScaleEnv, hIdealCap,
    hIdealAdvCap,
    isPPT_ideal_exec_aeProtocol_execCut E aeRealNetPort hD.1 C hT,
    isPPT_real_exec_aeProtocol_execCut E aeRealNetPort hD.1 C hT,
    isPPT_real_exec_aeProtocol_execCut idEtM aeRealNetPort hD.1 C hT⟩

/-- Positive non-vacuity of `witness_aeProtocol_execCut_dummy`, `witness_aeProtocol_execCut`,
`emulatesOn_aeProtocol_execCut`, and `boundedEmulation_aeProtocol` (including
`BoundedEmulation.exists_efficient_exec` and `Witness.isPPT_ideal_exec`) on the scaling
`(aeScaleEnv, aeScaleDraw)` pair and on the non-dummy adversary `keyProbeAdv`, across every static
corruption set `C : Finset (Fin 2)`. -/
example (E : SymmetricCipher) (hAE : E.RealIdealAE) (C : Finset (Fin 2))
    (Zk : Environment 2 AEInput AEOutput Unit AENetR)
    (hZk : Zk.IsPPT aePartyPort unitNetControlPort) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (aeProtocol E) D C aeScaleEnv) aeScaleDraw κ)
      (Computational.sampled (exec faeFixedLen.toProtocol (aeSim E) C aeScaleEnv)
        aeScaleDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (aeProtocol E) D C aeScaleEnv) aeScaleDraw κ)
      (Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) D) C aeScaleEnv)
        aeScaleDraw κ)) ∧
    (∃ S, (aeExecCutTarget aeRealNetPort).Tests aePartyPort aeRealNetPort S C aeScaleEnv ∧
      IsPPT encBool (fun κ z => exec faeFixedLen.toProtocol S C aeScaleEnv κ z) ∧
      Computational.Close (exec (aeProtocol E) D C aeScaleEnv)
        (exec faeFixedLen.toProtocol S C aeScaleEnv)) ∧
    (∃ S, IsPPT encBool (fun κ z => exec (aeProtocol E) D C aeScaleEnv κ z) ∧
      IsPPT encBool (fun κ z => exec faeFixedLen.toProtocol S C aeScaleEnv κ z)) ∧
    (∃ S, (aeExecCutTarget unitNetControlPort).Tests aePartyPort unitNetControlPort S C Zk ∧
      Computational.Close (exec (aeProtocol E) keyProbeAdv C Zk)
        (exec faeFixedLen.toProtocol S C Zk)) := by
  intro D
  have hD := aeExecCutSource_eligible_dummy
  have hT := aeExecCutSource_tests_dummy C aeScaleEnv_isPPT
  have hTE : (Computational.Profile.execCut aePartyPort aeNetPort aeRealNetPort
      (aeProtocol E)).Tests aePartyPort aeRealNetPort D C aeScaleEnv :=
    ⟨aeScaleEnv_isPPT, (execCap_aeProtocol_iff E aeRealNetPort D C aeScaleEnv).mpr hT.2.2⟩
  obtain ⟨S, wS⟩ := emulatesOn_aeProtocol_execCut E aeRealNetPort hAE D hD
  obtain ⟨SB, _, hSB⟩ := (boundedEmulation_aeProtocol E aeRealNetPort hAE).exists_efficient_exec
    D hD.1
  obtain ⟨Sk, wSk⟩ := emulatesOn_aeProtocol_execCut E unitNetControlPort hAE keyProbeAdv
    ⟨keyProbeAdv_isPPT, trivial⟩
  have hTk : (aeExecCutSource unitNetControlPort).Tests aePartyPort unitNetControlPort
      keyProbeAdv C Zk := ⟨hZk, trivial, keyProbeAdv_cap C Zk⟩
  exact ⟨(witness_aeProtocol_execCut_dummy E hAE).close C aeScaleEnv hT
      aeScaleDraw aeScaleDraw_isPPT,
    (witness_aeProtocol_execCut E aeRealNetPort hAE D hD).close C aeScaleEnv hT
      aeScaleDraw aeScaleDraw_isPPT,
    ⟨S, wS.carry C aeScaleEnv hT,
      wS.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex aeInputPort)
        faeFixedLen_isPPT.toProtocol hT,
      wS.close C aeScaleEnv hT⟩,
    ⟨SB, hSB C aeScaleEnv hTE⟩,
    ⟨Sk, wSk.carry C Zk hTk, wSk.close C Zk hTk⟩⟩

/-- Positive non-vacuity of the PRF Encrypt-then-MAC `Profile.execCut` lifts
`emulatesOn_prfEncryptThenMAC_execCut` and `boundedEmulation_prfEncryptThenMAC` on the scaling
`(aeScaleEnv, aeScaleDraw)` pair across every static corruption set `C : Finset (Fin 2)`. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (C : Finset (Fin 2)) :
    let E := prfEncryptThenMAC family hprf.polyTime hprf.length_eq
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    (∃ S, (aeExecCutTarget aeRealNetPort).Tests aePartyPort aeRealNetPort S C aeScaleEnv ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (aeProtocol E) D C aeScaleEnv) aeScaleDraw κ)
        (Computational.sampled (exec faeFixedLen.toProtocol S C aeScaleEnv) aeScaleDraw κ))) ∧
    (∃ S, IsPPT encBool (fun κ z => exec (aeProtocol E) D C aeScaleEnv κ z) ∧
      IsPPT encBool (fun κ z => exec faeFixedLen.toProtocol S C aeScaleEnv κ z)) := by
  intro E D
  have hD := aeExecCutSource_eligible_dummy
  have hT := aeExecCutSource_tests_dummy C aeScaleEnv_isPPT
  obtain ⟨S, wS⟩ := emulatesOn_prfEncryptThenMAC_execCut hprf aeRealNetPort D hD
  obtain ⟨SB, _, hSB⟩ :=
    (boundedEmulation_prfEncryptThenMAC hprf aeRealNetPort).exists_efficient_exec D hD.1
  have hTE : (Computational.Profile.execCut aePartyPort aeNetPort aeRealNetPort
      (aeProtocol E)).Tests aePartyPort aeRealNetPort D C aeScaleEnv :=
    ⟨aeScaleEnv_isPPT, hT.2.2, protocolCap_aeProtocol E D C aeScaleEnv⟩
  exact ⟨⟨S, wS.carry C aeScaleEnv hT, wS.close C aeScaleEnv hT aeScaleDraw aeScaleDraw_isPPT⟩,
    ⟨SB, hSB C aeScaleEnv hTE⟩⟩

/-- Invariant that an honest `faeFixedLen` state has only ever recorded `0^κ`. -/
private structure OnlyFalse (κ : ℕ) (s : AEState) : Prop where
  honest : s.anyCorrupt = false
  pending0 : ∀ m, s.pending0 = some m → m = List.replicate κ false
  ready1 : ∀ r, s.ready1 = some r → ∃ c, r = .tableRef c
  table : ∀ c m, s.table.lookup c = some m → m = List.replicate κ false

private theorem idealNetOracle_preserves_onlyFalse {κ : ℕ} {α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR)) α)
    {s : faeFixedLen.State} (hs : OnlyFalse κ s) {x : α × faeFixedLen.State}
    (hx : x ∈ (ProbOracleComp.runWith (idealNetOracle faeFixedLen ∅) prog s).support) :
    OnlyFalse κ x.2 := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    rw [ProbOracleComp.runWith_pure] at hx
    exact (PMF.mem_support_pure_iff _ _).mp hx ▸ hs
  | sample_bind k cont ih =>
    rw [ProbOracleComp.runWith_sample_bind] at hx
    obtain ⟨u, -, hx'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    exact ih u hs hx'
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
    obtain ⟨⟨r, s'⟩, hq, hx'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    refine ih r ?_ hx'
    rcases q with ⟨i, inp⟩ | bq
    · simp only [idealNetOracle_inl, Finset.notMem_empty, ↓reduceIte] at hq
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hq)).2 ▸ hs
    · rw [idealNetOracle_inr] at hq
      dsimp only [faeFixedLen, fae, StateT.run] at hq
      rw [ProbComp.eval_pure, PMF.pure_map] at hq
      obtain rfl := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hq)).2
      cases bq with
      | readPendingSend => exact hs
      | deliverSend c =>
        dsimp only [AEState.backdoor]
        cases hp : s.pending0 with
        | none => exact hs
        | some m =>
          refine ⟨hs.honest, (fun _ h => nomatch h), hs.ready1, fun c' m' hlu => ?_⟩
          simp only [hs.honest, Bool.false_eq_true, ↓reduceIte, lookup_insertTableIfAbsent] at hlu
          split_ifs at hlu <;>
            first | exact hs.table c' m' hlu | exact Option.some.inj hlu ▸ hs.pending0 m hp
      | deliverRecv c _ =>
        exact ⟨hs.honest, hs.pending0, fun _ hr' =>
          ⟨c, by simpa [AEState.backdoor, hs.honest] using hr'.symm⟩, hs.table⟩

private theorem eval_ideal_aeScaleEnv_eq_false
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (κ : ℕ) (z : List Bool) :
    (exec faeFixedLen.toProtocol S ∅ aeScaleEnv (κ + 1) z).eval = PMF.pure false := by
  have hne : List.replicate (κ + 1) false ≠ List.replicate (κ + 1) true := fun h => by
    simpa [List.replicate_succ] using congrArg (List.headD · false) h
  have hconst {α : Type} {p : PMF α} {f : α → PMF Bool}
      (h : ∀ a ∈ p.support, f a = PMF.pure false) : p.bind f = PMF.pure false :=
    (PMF.bind_congr_on_support _ _ _ h).trans (PMF.bind_const _ _)
  let St := (S (κ + 1) ∅).State × faeFixedLen.State
  let o (q) (s : St) : PMF (realAESpec q × St) :=
    Machine.closeEval (((execMachine faeFixedLen.toProtocol S (κ + 1) ∅).handle q).run s)
  let step : ∀ i x, faeFixedLen.State → realAESpec (.inl (i, x)) × faeFixedLen.State :=
    AEState.input (fun κ m => m.length == κ)
  have ho_inl (i : Fin 2) (x : AEInput) (st : St) :
      o (.inl (i, x)) st = PMF.pure ((step i x st.2).1, (st.1, (step i x st.2).2)) :=
    (closeEval_execMachine_ideal_inl_of_notMem faeFixedLen S (κ + 1) (Finset.notMem_empty i)
      x st).trans ((congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _))
  have ho_inr (q) (st : St) : o (.inr q) st = (ProbOracleComp.runWith (idealNetOracle faeFixedLen ∅)
      (((S (κ + 1) ∅).handle q).run st.1) st.2).map (fun ((r, a'), b') => (r, (a', b'))) :=
    closeEval_execMachine_ideal_inr faeFixedLen S (κ + 1) ∅ q st.1 st.2
  rw [exec, Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith]
  refine hconst fun ⟨sS, sF⟩ hinit => ?_
  supp_cases hinit [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, faeFixedLen, fae, Finset.not_nonempty_empty, decide_false]
  let st0 : St := (sS, { secParam := κ + 1, anyCorrupt := false })
  change PMF.map Prod.fst (ProbOracleComp.runWith o (aeScaleEnv (κ + 1) z) st0) = PMF.pure false
  dsimp only [aeScaleEnv, qReal]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ho_inl, PMF.pure_bind]
  dsimp only
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ho_inr, PMF.bind_map, PMF.map_bind]
  refine hconst fun ⟨⟨_, _⟩, sF'⟩ hrun => ?_
  have hinv := idealNetOracle_preserves_onlyFalse _ (by
    dsimp only [step, st0, AEState.input]
    simp only [↓reduceIte, Option.isNone_none, List.length_replicate, beq_self_eq_true,
      Bool.and_self]
    exact ⟨rfl, fun _ h => (Option.some.inj h).symm, (fun _ h => nomatch h),
      (fun _ _ h => nomatch h)⟩) hrun
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ho_inl, PMF.pure_bind]
  dsimp only
  rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  dsimp only [step, AEState.input]
  simp only [one_ne_zero, ↓reduceIte]
  cases hr : sF'.ready1 with
  | none => simp
  | some r =>
    obtain ⟨c, rfl⟩ := hinv.ready1 r hr
    cases hlu : sF'.table.lookup c with
    | none => simp [AEReady1.resolve, hlu]
    | some m => simp [AEReady1.resolve, hlu, hinv.table c m hlu, hne]

/-- Unconditional soundness witness: the unauthenticated `taggedCipher` fails both
`Computational.EmulatesOn` (into `aeExecCutTarget`) and `Computational.BoundedEmulation` against
every simulator `S`, witnessed by the scaling `(aeScaleEnv, aeScaleDraw)` pair at `C = ∅`. -/
example :
    ¬ Computational.EmulatesOn aePartyPort aeRealNetPort
        (aeExecCutSource aeRealNetPort) (aeExecCutTarget aeRealNetPort)
        (aeProtocol taggedCipher) faeFixedLen.toProtocol ∧
    ¬ Computational.BoundedEmulation aePartyPort aeRealNetPort aeNetPort aeBackPort
        (aeProtocol taggedCipher) faeFixedLen.toProtocol := by
  let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
  have hR (κ : ℕ) : (exec (aeProtocol taggedCipher) D ∅ aeScaleEnv (κ + 1)
      (List.replicate (κ + 1) true)).eval = PMF.pure true := by
    unfold aeScaleEnv qReal
    run_real_ae
    simp [List.length_replicate]
  have hno : ∀ S, ¬ Computational.Close (exec (aeProtocol taggedCipher) D ∅ aeScaleEnv)
      (exec faeFixedLen.toProtocol S ∅ aeScaleEnv) := fun S hclose => by
    have hneg := Negligible.shift (hclose aeScaleDraw aeScaleDraw_isPPT) 1
    refine not_negligible_const (c := 1) one_ne_zero ?_
    simpa [Computational.sampled, aeScaleDraw, ProbComp.eval_pure, hR,
      eval_ideal_aeScaleEnv_eq_false S, Game.advantage, Game.succProbability] using hneg
  have hD := aeExecCutSource_eligible_dummy
  have hT := aeExecCutSource_tests_dummy ∅ aeScaleEnv_isPPT
  exact ⟨fun h => (h D hD).elim fun S w => hno S (w.close ∅ aeScaleEnv hT),
    fun h => (h.emulates D ⟨hD.1, trivial⟩).elim fun S w => hno S (w.close ∅ aeScaleEnv
      ⟨aeScaleEnv_isPPT, hT.2.2, protocolCap_aeProtocol taggedCipher D ∅ aeScaleEnv⟩)⟩

/-- Environment that queries `deliverSend` and forwards any returned ciphertext `c` verbatim into
`deliverRecv c` (without truncating it), so its `WordInterface.requestCost` is unbounded over
arbitrary oracle replies. -/
private def aeForwardEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let r ← qReal (.inr (.inr .deliverSend))
    let c := match (r : RoutedNetR AEOutput AENetR) with
      | .inr (some c) => c
      | _ => []
    let _ ← qReal (.inr (.inr (.deliverRecv c)))
    return true

private theorem aeForwardEnv_isPPT : aeForwardEnv.IsPPT aePartyPort aeRealNetPort := by
  let extract : List Bool → List Bool := fun w =>
    if w.headD false && w.tail.headD false then w.tail.tail else []
  have hextract : ComputableInPolyTime extract encBits encBits := by
    realize_ppt [extract]
  have hdel : ComputableInPolyTime
      (fun p : EnvParam × List Bool => aeRealNetPort.query (.inr (.deliverRecv (extract p.2))))
      (encProd encEnvParam encBits) encBits :=
    computable_aeDeliverRecv_query.comp (hextract.comp (.snd _ _))
  have h2 := aeExecWire.isOraclePPTOn_lowerWith_queryIgnore
    (ea := encProd encEnvParam encBits) (ec := encBool)
    (lim := fun p => p.1.replyBound)
    (fun p => Sum.inr (.inr (.deliverRecv (extract p.2))))
    (k := fun _ => pure true)
    (.const (Sum.inr ())) hdel (by fun_prop)
    ((ComputableInPolyTime.const true).isOraclePPTOn.of_eq fun _ =>
      (ProbOracleComp.lowerWith_pure _ _ true).symm)
  have h12 := aeExecWire.isOraclePPTOn_lowerWith_queryBind
    (ea := encEnvParam) (ec := encBool) (lim := EnvParam.replyBound)
    (q := fun _ => Sum.inr (.inr .deliverSend))
    (k := fun _ w =>
      ProbOracleComp.query (Sum.inr (.inr (.deliverRecv (extract w)))) >>= fun _ => pure true)
    (.const (Sum.inr ())) (.const _) (by fun_prop) h2
  refine h12.of_eq fun e => congrArg (ProbOracleComp.lowerWith aeExecWire e.replyBound) ?_
  dsimp only [aeForwardEnv, qReal]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  rcases r with _ | (_ | c) <;> rfl

/-- Reply-forwarding admission and non-`Machine.IsReplyBounded` / unbounded-output checks:
`aeForwardEnv` has no `WordInterface.requestCost` bound even at `(0, [])`, yet `aeExecCutSource` and
`aeExecCutTarget` admit it against `dummyAdversary` and `aeSim E` for every `E` and `C`;
meanwhile `taggedCipher` has no `κ`-only bound on `encrypt` or `decrypt` output lengths, and
neither `aeProtocol E` nor `faeFixedLen.toProtocol` is globally `Machine.IsReplyBounded`. -/
example (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ) (k : List Bool) (B : ℕ) :
    let D := dummyAdversary 2 (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR)
    (¬ ∃ M : ℕ, OracleComp.IsCostBounded aeExecWire.requestCost (aeForwardEnv 0 []) M) ∧
    (aeExecCutSource aeRealNetPort).Tests aePartyPort aeRealNetPort D C aeForwardEnv ∧
    (aeExecCutTarget aeRealNetPort).Tests aePartyPort aeRealNetPort (aeSim E) C aeForwardEnv ∧
    (∃ m ct, ct ∈ (taggedCipher.encrypt κ k m).eval.support ∧ B < ct.length) ∧
    (∃ ct m, taggedCipher.decrypt κ k ct = some m ∧ B < m.length) ∧
    ¬ Machine.IsReplyBounded (aeProtocol E) WordInterface.empty
        (WordInterface.protocol aePartyPort aeNetPort) ∧
    ¬ Machine.IsReplyBounded faeFixedLen.toProtocol WordInterface.empty
        (WordInterface.protocol aePartyPort aeBackPort) := by
  intro D
  have hnoCost : ¬ ∃ M : ℕ,
      OracleComp.IsCostBounded aeExecWire.requestCost (aeForwardEnv 0 []) M := by
    rintro ⟨M, hM⟩
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp hM).2
      (.inr (some (List.replicate M false)))
    have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
    change (List.replicate M false).length + 3 + 1 ≤ M - _ at hle
    rw [List.length_replicate] at hle
    omega
  have hnoReal : ¬ Machine.IsReplyBounded (aeProtocol E) WordInterface.empty
      (WordInterface.protocol aePartyPort aeNetPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, {0}⟩
    let big := List.replicate (bound p + 1) false
    let st : RealAEState := { key := big }
    let res : protocolSpec 2 AEInput AEOutput AENetQ AENetR (.inr .getKey) ×
        (aeProtocol E 0 {0}).State := (some big, st)
    have hrun : ((aeProtocol E 0 {0}).handle (.inr .getKey)).run st = pure res := by
      simp [aeProtocol, RealAEState.netStep, StateT.run, st, res]
    have hmem : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        (((aeProtocol E 0 {0}).handle (.inr .getKey)).run st)) := by
      rw [hrun, ProbOracleComp.lowerWith_pure]
      simp [OracleComp.support]
    have hle := hbound p (.inr .getKey) st res hmem
    change big.length + 1 ≤ bound p at hle
    simp only [big, List.length_replicate] at hle
    omega
  have hnoIdeal : ¬ Machine.IsReplyBounded faeFixedLen.toProtocol WordInterface.empty
      (WordInterface.protocol aePartyPort aeBackPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let big := List.replicate (bound p + 1) false
    let st : AEState :=
      { secParam := 0, anyCorrupt := false, ready1 := some (.plaintext (some big)) }
    let res : protocolSpec 2 AEInput AEOutput AEBackQ AEBackR (.inl (1, .poll)) ×
        (faeFixedLen.toProtocol 0 ∅).State :=
      (some (.received (some big)), { st with ready1 := none })
    have hmem : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        (((faeFixedLen.toProtocol 0 ∅).handle (.inl (1, .poll))).run st)) := by
      have hrun : ((faeFixedLen.toProtocol 0 ∅).handle (.inl (1, .poll))).run st = pure res := rfl
      rw [hrun, ProbOracleComp.lowerWith_pure]
      simp [OracleComp.support]
    have hle := hbound p (.inl (1, .poll)) st res hmem
    change big.length + 2 ≤ bound p at hle
    simp only [big, List.length_replicate] at hle
    omega
  exact ⟨hnoCost, aeExecCutSource_tests_dummy C aeForwardEnv_isPPT,
    ⟨aeForwardEnv_isPPT, execCap_faeFixedLen_aeSim E C aeForwardEnv⟩,
    ⟨List.replicate B false, true :: List.replicate B false,
      by simp [taggedCipher_encrypt, ProbComp.eval_pure], by simp⟩,
    ⟨true :: List.replicate (B + 1) false, List.replicate (B + 1) false, rfl, by simp⟩,
    hnoReal, hnoIdeal⟩

/-! ### Control-port echo-doubling admission and `#10521` separation -/

private def aeBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Stateless strict-PPT adversary issuing zero network queries and echoing `w` as `w ++ w`. -/
private def aeDoublingAdv :
    ExecAdversary 2 AEInput AEOutput AENetQ AENetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem aeDoublingAdv_isPPT : aeDoublingAdv.IsPPT aeRealNetPort aeBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
      EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private abbrev aeCtrlSpec := execSpec 2 AEInput AEOutput (List Bool) (List Bool)

/-- Single-query environment sending `z` once to the control port (so `aeDoublingAdv` returns
`z ++ z`, unbounded in `z` for fixed `κ`, yet polynomially bounded in `(κ, z)`). -/
private def aeOnceEnv : Environment 2 AEInput AEOutput (List Bool) (List Bool) := fun _ z => do
  let _ ← ProbOracleComp.query (spec := aeCtrlSpec) (.inr z)
  return true

/-- `aeDoublingAdv` is not globally `Machine.IsReplyBounded`, yet `aeExecCutSource` and
`aeExecCutTarget` admit `(aeDoublingAdv, C, aeOnceEnv)` (and `compSim (aeSim E) aeDoublingAdv`)
for every `E` and `C` via `execCap_aeProtocol_of_cost` and `execCap_faeFixedLen_compSim_aeSim`,
even though the control reply `z ++ z` has no `κ`-only length bound. -/
example (E : SymmetricCipher) (C : Finset (Fin 2)) (B : ℕ) :
    ¬ Machine.IsReplyBounded aeDoublingAdv
        (WordInterface.net aeRealNetPort) (WordInterface.net aeBitsPort) ∧
    (∃ z : List Bool, B < (z ++ z).length) ∧
    (aeExecCutSource aeBitsPort).Tests aePartyPort aeBitsPort aeDoublingAdv C aeOnceEnv ∧
    (aeExecCutTarget aeBitsPort).Tests aePartyPort aeBitsPort
      (compSim (aeSim E) aeDoublingAdv) C aeOnceEnv := by
  have hnoRB : ¬ Machine.IsReplyBounded aeDoublingAdv
      (WordInterface.net aeRealNetPort) (WordInterface.net aeBitsPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let w := List.replicate (bound p + 1) true
    have hmem : (w ++ w, PUnit.unit) ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net aeRealNetPort) 0
          (((aeDoublingAdv 0 ∅).handle w).run PUnit.unit)) :=
      Set.mem_singleton_self _
    have hle := hbound p w PUnit.unit (w ++ w, PUnit.unit) hmem
    change (w ++ w).length ≤ bound p at hle
    simp only [w, List.length_append, List.length_replicate] at hle
    omega
  have hOncePPT : aeOnceEnv.IsPPT aePartyPort aeBitsPort :=
    (WordInterface.exec aePartyPort aeBitsPort).isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => Sum.inr e.aux) (.const (Sum.inr ()))
      (by
        change ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits
        fun_prop)
      (by fun_prop)
      ((ComputableInPolyTime.const true).isOraclePPTOn.of_eq fun _ => by
        simp only [ProbOracleComp.lowerWith_pure])
  have hOnceCost : ∃ M : ℕ × List Bool → ℕ,
      ComputableInPolyTime M (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec aePartyPort aeBitsPort).requestCost (aeOnceEnv κ z) (M (κ, z)) :=
    ⟨fun p => p.2.length + 1, by realize_ppt, fun _ z =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩⟩
  have hCap := execCap_aeProtocol_of_cost E aeBitsPort aeDoublingAdv_isPPT C aeOnceEnv hOnceCost
  exact ⟨hnoRB, ⟨List.replicate (B + 1) true, by
      simp only [List.length_append, List.length_replicate]
      omega⟩,
    ⟨hOncePPT, trivial, hCap.1⟩,
    ⟨hOncePPT, execCap_faeFixedLen_compSim_aeSim E aeBitsPort hCap.1⟩⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds. -/
private def aeFeedbackEnv : Environment 2 AEInput AEOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := aeCtrlSpec) (.inr w)) [true]
  pure true

private theorem aeFeedbackEnv_isPPT : aeFeedbackEnv.IsPPT aePartyPort aeBitsPort := by
  let iE := WordInterface.exec aePartyPort aeBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by
      simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
        hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [aeFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem ae_two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {M : Machine I aeCtrlSpec}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp aeCtrlSpec Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec aePartyPort aeBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (spec := aeCtrlSpec) (.inr u)) w >>=
        cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := aeCtrlSpec) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem ae_not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap aePartyPort net aeBitsPort S C aeFeedbackEnv := by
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
  have h := ae_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Negative separation (`#10521`): `aeDoublingAdv` is eligible in `aeExecCutSource aeBitsPort`,
uncapped `aeTargetProfile` admits `(compSim (aeSim E) aeDoublingAdv, C, aeFeedbackEnv)` for every
`C`, and `aeSourceProfile` admits `(aeDoublingAdv, C, aeFeedbackEnv)` whenever `C.Nonempty` (while
both `ProtocolCap`s hold unconditionally), yet `aeExecCutTarget`, `aeExecCutSource`, and
`Profile.execCut` on `aeProtocol E` all reject the pair because `AdversaryCap` fails. -/
example (E : SymmetricCipher) (C : Finset (Fin 2)) :
    let Sim := compSim (aeSim E) aeDoublingAdv
    (aeExecCutSource aeBitsPort).Eligible aeBitsPort aeDoublingAdv ∧
    (aeTargetProfile (List Bool) (List Bool)).Tests aePartyPort aeBitsPort Sim C aeFeedbackEnv ∧
    (C.Nonempty →
      (aeSourceProfile aeBitsPort).Tests aePartyPort aeBitsPort aeDoublingAdv C aeFeedbackEnv) ∧
    Computational.ProtocolCap aePartyPort aeNetPort (aeProtocol E) aeDoublingAdv C aeFeedbackEnv ∧
    Computational.ProtocolCap aePartyPort aeBackPort faeFixedLen.toProtocol Sim C aeFeedbackEnv ∧
    ¬ (aeExecCutTarget aeBitsPort).Tests aePartyPort aeBitsPort Sim C aeFeedbackEnv ∧
    ¬ (aeExecCutSource aeBitsPort).Tests aePartyPort aeBitsPort aeDoublingAdv C aeFeedbackEnv ∧
    ¬ (Computational.Profile.execCut aePartyPort aeNetPort aeBitsPort (aeProtocol E)).Tests
        aePartyPort aeBitsPort aeDoublingAdv C aeFeedbackEnv := by
  intro Sim
  have hrejI : ¬ (aeExecCutTarget aeBitsPort).Tests aePartyPort aeBitsPort Sim C aeFeedbackEnv :=
    fun h => ae_not_adversaryCap_feedbackEnv C (fun _ _ s => ⟨s, by
      simp only [Sim, compSim, Machine.comp, aeDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩) ((execCap_faeFixedLen_iff aeBitsPort Sim C aeFeedbackEnv).mp h.2)
  have hrejR : ¬ Computational.AdversaryCap aePartyPort aeRealNetPort aeBitsPort
      aeDoublingAdv C aeFeedbackEnv :=
    fun h => hrejI ⟨aeFeedbackEnv_isPPT, execCap_faeFixedLen_compSim_aeSim E aeBitsPort h⟩
  exact ⟨⟨aeDoublingAdv_isPPT, trivial⟩, ⟨aeFeedbackEnv_isPPT, trivial⟩,
    fun hC => ⟨aeFeedbackEnv_isPPT, fun h0 => (Finset.ne_empty_iff_nonempty.mpr hC) h0 |>.elim⟩,
    protocolCap_aeProtocol E aeDoublingAdv C aeFeedbackEnv,
    protocolCap_faeFixedLen Sim C aeFeedbackEnv,
    hrejI, fun h => hrejR h.2.2, fun h => hrejR h.2.1⟩

end CslibFrontierTests.Crypto.UCSymmetricAE

/-!
## Execution-capped emulation for two-party malicious GMW over `(fHComAndWord, fMulOTWord)`

External `module`-mode client tests for `MaliciousGMW2WordOfHComAndExecCut` (`#1212`, `#10521`),
reusing `UCSymmetricAE.aeBitsPort`, `UCSymmetricAE.aeScaleDraw`, and
`UCSymmetricAE.aeScaleDraw_isPPT` with all new declarations kept `private`:
* interactive `(κ, z)`-scaling environment `sfeScaleEnv` (polling party `0` `κ + z.length` times,
  feeding `z.headD false` to party `1`, issuing two control queries, and polling party `1`), proved
  strict PPT, polynomially cost-bounded, and unbounded by any constant in `κ` alone or in
  `z.length` alone;
* positive non-vacuity across all four static corruption sets `∅`, `{0}`, `{1}`, and `{0, 1}` on
  `andOrCircuit` (with `fHComAndWord` session-`0` and `fMulOTWord` session-`1` queries), plus
  polymorphic `Computational.EmulatesOn` on `andOrCircuit`, asymmetric `asymCircuit` (`2`-in,
  `1`-out), and zero-width wiring, concrete `0 < err < 1` at `κ = 12`, and exact zero error when
  both parties share corruption status;
* minimal-hypothesis `execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost` on a non-PPT-assumed
  environment driven by an arbitrary (possibly non-computable) `PolynomiallyBounded` poll schedule;
* stateful reply-stashing adversary `saveReplyAdv` (strict PPT and `AdversaryRequestCostBounded`,
  proved `¬ SteadyAdversaryAdmissible`), rejected by source eligibility yet accepted by the
  real-side `ExecCap` and both closed strict-PPT output laws;
* `#10521` echo-doubling separation via steady `doublingAdv` and `(κ + 1)`-round `feedbackEnv`
  (accepted by uncapped source and target, rejected by real/ideal `AdversaryCap` and `ExecCap`,
  both capped profiles, and any witness from uncapped source to capped target), paired with positive
  admission of `doublingAdv` on `sfeScaleEnv` and a growing-payload `(κ, z)` control environment;
* broken-endpoint refutations of `Computational.EmulatesOn` against an immediately outputting
  `eager` protocol on both the real and ideal sides.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2OfHComAndExecCut

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private abbrev RealQ (wIn : ℕ := 1) : Type :=
  RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfHComAndNetQ

private abbrev RealR (wOut : ℕ := 1) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfHComAndNetR

private abbrev SfeSpec (Q R : Type) :=
  execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R

private abbrev bitsPort : WordPort (List Bool) (List Bool) := UCSymmetricAE.aeBitsPort

private abbrev dummy1 : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR RealQ RealR :=
  dummyAdversary 2 _ _

/-- Closed two-party, one-bit test circuit computing `(x₀ ∧ x₁, x₀ ∨ x₁)`. -/
private def andOrCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  { size := 2
    program :=
      .gate
        (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
        ⟨.or, fun | 0 => .input 0 | 1 => .input 1⟩
    outputs := fun | 0 => .gate ⟨0, by decide⟩ | 1 => .gate ⟨1, by decide⟩ }

/-- Asymmetric two-party test circuit (`wIn = 2`, `wOut = 1`) computing `(x₀ ∧ x₂, ¬ x₁)`. -/
private def asymCircuit : Circuit Boolean.signature (2 * 2) (2 * 1) :=
  { size := 2
    program :=
      .gate
        (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 2⟩)
        ⟨.not, fun _ => .input 1⟩
    outputs := fun | 0 => .gate ⟨0, by decide⟩ | 1 => .gate ⟨1, by decide⟩ }

private abbrev andOrSFE : Protocol 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (SFEBackdoor 2) (SFEBackdoorReply 2) :=
  (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol

/-- Committed-AND query routed to `fHComAndWord` (session `0`). -/
private def hcomAndSessionQuery : RealQ :=
  .inr (.inr (.inr (.inr (.inr (.sub 0 (.inl (0, .proveAnd 0 1 2)))))))

/-- Backdoor query routed to `fMulOTWord` (session `1`). -/
private def mulOTSessionQuery : RealQ :=
  .inr (.inr (.inr (.inr (.inr (.sub 1 (.inr (⟨⟨⟨0, 0, 0, 0⟩, 0, 0⟩, .query⟩ :
    SubSessionBackdoor MulOTSID OTBackdoor)))))))

/-! ### Control-port-polymorphic `(κ, z)`-scaling environment -/

private def pollStep {Q R : Type} (_ : Unit) : ProbOracleComp (SfeSpec Q R) Unit :=
  (fun _ => ()) <$> ProbOracleComp.query (spec := SfeSpec Q R) (.inl ((0 : Fin 2), .query))

private theorem pollIter_cost {Q R : Type} (control : WordPort Q R)
    {cont : ProbOracleComp (SfeSpec Q R) Bool} {m : ℕ}
    (hcont : OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 1 1) control).requestCost cont m) :
    ∀ k : ℕ, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 1 1) control).requestCost
      (OracleComp.iterate k (pollStep (Q := Q) (R := R)) () >>= fun _ => cont)
      (k * (((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1) + m)
  | 0 => by simpa [OracleComp.iterate_zero] using hcont
  | k + 1 => by
    let iE := WordInterface.exec (sfePartyPort 2 1 1) control
    let c := ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1
    rw [OracleComp.iterate_succ_bind, bind_assoc]
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := iE.requestCost)
        (Sum.inr (Sum.inl ((0 : Fin 2), .query))))).bind fun _ =>
          pollIter_cost control hcont k).mono ?_
    change c + (k * c + m) ≤ (k + 1) * c + m
    rw [Nat.succ_mul]
    omega

private theorem le_of_pollIter_cost {Q R : Type} (control : WordPort Q R)
    {cont : ProbOracleComp (SfeSpec Q R) Bool} :
    ∀ (k B : ℕ), OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 1 1) control).requestCost
      (OracleComp.iterate k (pollStep (Q := Q) (R := R)) () >>= fun _ => cont) B → k ≤ B
  | 0, _, _ => Nat.zero_le _
  | k + 1, B, h => by
    rw [OracleComp.iterate_succ_bind, bind_assoc, pollStep, bind_map_left] at h
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have hpos : 1 ≤ ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1 := Nat.succ_pos _
    have hle : ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1 ≤ B := h1
    have ih := le_of_pollIter_cost control k _ (hcont none)
    change k ≤ B - (((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1) at ih
    omega

/-- Interactive environment polling party `0` `κ + z.length` times, submitting `z.headD false` to
party `1`, issuing two control queries `q₁` and `q₂`, and polling party `1`. -/
private def sfeScaleEnv {Q R : Type} (q₁ q₂ : Q) :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R := fun κ z => do
  let _ ← OracleComp.iterate (κ + z.length) (pollStep (Q := Q) (R := R)) ()
  let _ ← ProbOracleComp.query (spec := SfeSpec Q R)
    (.inl ((1 : Fin 2), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := SfeSpec Q R) (.inr q₁)
  let _ ← ProbOracleComp.query (spec := SfeSpec Q R) (.inr q₂)
  let o ← ProbOracleComp.query (spec := SfeSpec Q R) (.inl ((1 : Fin 2), .query))
  pure (o.isSome || z.headD false)

private theorem computable_sfeInput1 {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime
      (fun a => (sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => b a)) enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => true)))
    (.const ((sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => false))) using 2 with a
  cases b a <;> rfl

private theorem sfeScaleEnv_isPPT {Q R : Type} (control : WordPort Q R) (q₁ q₂ : Q) :
    (sfeScaleEnv (R := R) q₁ q₂).IsPPT (sfePartyPort 2 1 1) control := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  let step (e : EnvParam) (_ : Unit) : FunctionOracleComp iE.Channel Unit :=
    (fun _ => ()) <$> (List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inl (), (sfePartyPort 2 1 1).query ((0 : Fin 2), .query)))
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encUnit
      (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take (Sum.inl () : iE.Channel) (.const _) (by fun_prop)).map
      (ComputableInPolyTime.const (encOut := encUnit) ())
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + e.aux.length) (step := step)
    hcnt (ComputableInPolyTime.const (encOut := encUnit) ()) hstep (PolyBounded.const 0)
    fun _ _ _ _ => Nat.le_add_right _ _
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput1 hb) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q₁)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q₂)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 2 1 1).query ((1 : Fin 2), .query))) hlim
  have _ := (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 2 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  refine (hloop.seq (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((sfePartyPort 2 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [sfeScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    bind_map_left]
  refine congrArg (fun p => p >>= _) ?_
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun f => OracleComp.iterate (e.secParam + e.aux.length) f ())
    (funext fun _ => ?_)
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, pollStep,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]
  rfl

private theorem sfeScaleEnv_cost {Q R : Type} (control : WordPort Q R) (q₁ q₂ : Q) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 1 1) control).requestCost
        (sfeScaleEnv (R := R) q₁ q₂ κ z) (B (κ, z)) := by
  let c0 := ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1
  have _ := computable_sfeInput1 (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt)
  refine ⟨fun p => (p.1 + p.2.length) * c0 +
      (((sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => p.2.headD false)).length + 1 +
      (((control.query q₁).length + 1) + (((control.query q₂).length + 1) +
      ((((sfePartyPort 2 1 1).query ((1 : Fin 2), .query)).length + 1) + 0)))),
    by realize_ppt [c0], fun κ z => pollIter_cost control ?_ (κ + z.length)⟩
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private abbrev realScaleEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) RealQ RealR :=
  sfeScaleEnv hcomAndSessionQuery mulOTSessionQuery

private abbrev bitsScaleEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  sfeScaleEnv [true] [false, true]

/-- Positive check on `andOrCircuit` across every static corruption set `Cset : Finset (Fin 2)`
using `realScaleEnv` (querying both `fHComAndWord` session `0` and `fMulOTWord` session `1`) and
`UCSymmetricAE.aeScaleDraw`, plus proof that `sfeScaleEnv` has no constant `requestCost` bound in
either `κ` or `z.length` alone. -/
private example (Cset : Finset (Fin 2)) (κ₀ : ℕ) (z₀ : List Bool) :
    let port := maliciousGMW2WordOfHComAndRealNetPort 1 1
    let π := maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit
    let S := maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit
    let src := maliciousGMW2WordOfHComAndExecCutSource 1 1 port
    let tgt := maliciousGMWAuthExecCutTarget 2 1 1 andOrCircuit port
    let iE := WordInterface.exec (sfePartyPort 2 1 1) port
    (¬ ∃ B₀ : ℕ, ∀ κ, OracleComp.IsCostBounded iE.requestCost (realScaleEnv κ z₀) B₀) ∧
    (¬ ∃ B₀ : ℕ, ∀ z, OracleComp.IsCostBounded iE.requestCost (realScaleEnv κ₀ z) B₀) ∧
    src.Eligible port dummy1 ∧
    src.Tests (sfePartyPort 2 1 1) port dummy1 Cset realScaleEnv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) port andOrSFE S Cset realScaleEnv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort port π dummy1
      Cset realScaleEnv ∧
    tgt.Tests (sfePartyPort 2 1 1) port S Cset realScaleEnv ∧
    tgt.Tests (sfePartyPort 2 1 1) port (compSim S dummy1) Cset realScaleEnv ∧
    IsPPT encBool (fun κ z => exec andOrSFE S Cset realScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec andOrSFE (compSim S dummy1) Cset realScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec π dummy1 Cset realScaleEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π dummy1 Cset realScaleEnv) UCSymmetricAE.aeScaleDraw κ)
      (Computational.sampled (exec andOrSFE S Cset realScaleEnv) UCSymmetricAE.aeScaleDraw κ)) := by
  intro port π S src tgt iE
  have hD : src.Eligible port dummy1 := maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1
  have hZ : src.Tests (sfePartyPort 2 1 1) port dummy1 Cset realScaleEnv :=
    ⟨sfeScaleEnv_isPPT port _ _, sfeScaleEnv_cost port _ _⟩
  have hdummy := maliciousGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier andOrCircuit
  have hadm :=
    maliciousGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier andOrCircuit port hD
  refine ⟨fun ⟨B₀, hB⟩ => ?_, fun ⟨B₀, hB⟩ => ?_, hD, hZ,
    execCap_fsfe_circuitFunctionality_of_cost 2 1 1 andOrCircuit
      (maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite 1 1 andOrCircuit) Cset _ hZ.2,
    execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost 1 1 andOrCircuit hD.1 hD.2.requestCostBounded
      Cset _ hZ.2,
    hdummy.carry Cset _ hZ, hadm.carry Cset _ hZ,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 andOrCircuit).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit port hD.1
      hD.2.requestCostBounded Cset hZ,
    isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit port hD.1
      hD.2.requestCostBounded Cset hZ,
    hdummy.close Cset _ hZ UCSymmetricAE.aeScaleDraw UCSymmetricAE.aeScaleDraw_isPPT⟩
  · have hle := le_of_pollIter_cost port (B₀ + 1 + z₀.length) B₀ (hB (B₀ + 1))
    omega
  · have hle := le_of_pollIter_cost port (κ₀ + (List.replicate (B₀ + 1) false).length) B₀
      (hB (List.replicate (B₀ + 1) false))
    rw [List.length_replicate] at hle
    omega

/-- Polymorphic `Computational.EmulatesOn` across `andOrCircuit`, asymmetric `asymCircuit`
(`wIn = 2`, `wOut = 1`), and zero-width wiring (`wIn = wOut = 0`), explicit instantiation of all
four static corruption sets, concrete sub-`1` error `1190 / 8192` at `κ = 12`, and exact zero error
at `∅` and `{0, 1}`. -/
private example {Q R : Type} (control : WordPort Q R) (z : List Bool) :
    let zeroC : Circuit Boolean.signature (2 * 0) (2 * 0) :=
      Circuit.wiring Boolean.signature _root_.id
    let π := maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit
    let S := maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit
    let err12 : ℝ≥0 :=
      (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 12 : ℝ≥0) * ((12 + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (12 + 1)
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMW2WordOfHComAndExecCutSource 1 1 control)
      (maliciousGMWAuthExecCutTarget 2 1 1 andOrCircuit control) π andOrSFE ∧
    Computational.EmulatesOn (sfePartyPort 2 2 1) control
      (maliciousGMW2WordOfHComAndExecCutSource 2 1 control)
      (maliciousGMWAuthExecCutTarget 2 2 1 asymCircuit control)
      (maliciousGMW2WordProtocolOfHComAnd 2 1 asymCircuit)
      (fsfe (MPC.circuitFunctionality 2 2 1 asymCircuit)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 0 0) control
      (maliciousGMW2WordOfHComAndExecCutSource 0 0 control)
      (maliciousGMWAuthExecCutTarget 2 0 0 zeroC control)
      (maliciousGMW2WordProtocolOfHComAnd 0 0 zeroC)
      (fsfe (MPC.circuitFunctionality 2 0 0 zeroC)).toProtocol ∧
    (0 < err12 ∧ err12 < 1) ∧
    (∀ Cset ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
      IsPPT encBool (fun κ w => exec π dummy1 Cset realScaleEnv κ w) ∧
      IsPPT encBool (fun κ w => exec andOrSFE (compSim S dummy1) Cset realScaleEnv κ w) ∧
      advantage π andOrSFE dummy1 S Cset realScaleEnv 12 z < 1) ∧
    advantage π andOrSFE dummy1 S ∅ realScaleEnv 12 z = 0 ∧
    advantage π andOrSFE dummy1 S {0, 1} realScaleEnv 12 z = 0 := by
  intro zeroC π S err12
  let port := maliciousGMW2WordOfHComAndRealNetPort 1 1
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 12 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  have herr : 0 < err12 ∧ err12 < 1 := by
    have heq : err12 = ((1190 : ℕ) : ℝ≥0) / ((8192 : ℕ) : ℝ≥0) := by
      dsimp only [err12]
      rw [hcap, inv_pow, ← div_eq_mul_inv]
      norm_num
    rw [heq]
    exact ⟨div_pos (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide)),
      (div_lt_one (Nat.cast_pos.mpr (by decide))).mpr (Nat.cast_lt.mpr (by decide))⟩
  have hD := maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1
  have hZP := sfeScaleEnv_isPPT port hcomAndSessionQuery mulOTSessionQuery
  have hZC := sfeScaleEnv_cost port hcomAndSessionQuery mulOTSessionQuery
  refine ⟨maliciousGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier _ control,
    maliciousGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier _ control,
    maliciousGMW2WordOfHComAnd_emulatesOn_execCut_admissible_of_syncBarrier _ control,
    herr, fun Cset _ => ⟨
      isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit port hD.1
        hD.2.requestCostBounded Cset ⟨hZP, hZC⟩,
      isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit port hD.1
        hD.2.requestCostBounded Cset ⟨hZP, hZC⟩,
      (advantage_maliciousGMW2WordProtocolOfHComAnd_dummy_le 1 1 andOrCircuit Cset realScaleEnv
        12 z).trans_lt herr.2⟩, ?_, ?_⟩
  · rw [advantage, eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq 1 1 andOrCircuit (by decide),
      Game.advantage_self]
  · rw [advantage, eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq 1 1 andOrCircuit (by decide),
      Game.advantage_self]

/-! ### Non-steady `AdversaryRequestCostBounded` witness and non-computable schedule -/

/-- Strict-PPT adversary issuing one fixed network query and stashing the encoded reply in state,
returning the previously stashed reply. -/
private noncomputable def saveReplyAdv :
    ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec RealQ RealR) (.inl ((0 : Fin 2), .query))
      return (s, (maliciousGMW2WordOfHComAndRealNetPort 1 1).reply r) }

private theorem saveReplyAdv_isPPT :
    saveReplyAdv.IsPPT (maliciousGMW2WordOfHComAndRealNetPort 1 1) bitsPort := by
  let net := maliciousGMW2WordOfHComAndRealNetPort 1 1
  let iN := WordInterface.net net
  let EArg :=
    encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net bitsPort).Channel) encBits
  let q0 : RealQ := .inl ((0 : Fin 2), .query)
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0)) (by
      unfold EArg encHandlerCall
      fun_prop)
  have hmap := hq.map_with (f := fun x w => (x.2.2, w))
    (by realize_ppt : ComputableInPolyTime (fun p : _ × List Bool => (p.1.2.2, p.2))
      (encProd EArg encBits) (encProd encBits encBits))
  have hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const (encIn := encPPTParam 2)
              ([] : List Bool)).isPPTOn.congr fun _ => by
                dsimp only [saveReplyAdv]
                rw [map_pure]
                rfl
            handle := hmap.of_eq fun _ => by
              dsimp only [wordHandle, saveReplyAdv, StateT.run, iN, net]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly :=
              ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
            preserve := fun p _ _ _ hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [saveReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem saveReplyAdv_costBounded :
    AdversaryRequestCostBounded (maliciousGMW2WordOfHComAndRealNetPort 1 1) bitsPort
      saveReplyAdv :=
  ⟨fun _ _ =>
      ((maliciousGMW2WordOfHComAndRealNetPort 1 1).query (.inl ((0 : Fin 2), .query))).length + 1,
    .const _, fun _ _ _ =>
      ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net (maliciousGMW2WordOfHComAndRealNetPort 1 1)).requestCost)
        (Sum.inr (Sum.inl ((0 : Fin 2), SFEInput.query)))).bind
        fun _ => .pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))⟩

private theorem not_steady_saveReplyAdv :
    ¬ SteadyAdversaryAdmissible (maliciousGMW2WordOfHComAndRealNetPort 1 1) bitsPort
      saveReplyAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := maliciousGMW2WordOfHComAndRealNetPort 1 1
  let s0 : (saveReplyAdv 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : RealR := .inr (.inr (.inr (.inr (.inl (some (.committed k.val))))))
  let replyOf (k : Fin N) : List Bool := net.reply (rawOf k)
  let cap := (Finset.univ : Finset (Fin N)).sup fun k => (replyOf k).length
  have hlen : ∀ k : Fin N, ((cert.codec 0 ∅).enc (replyOf k)).length ≤ L := fun k => by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf k)) ∈ OracleComp.support
        (wordHandle saveReplyAdv (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ ((), []) ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [saveReplyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf k),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨rawOf k,
          (WordInterface.net net).mem_support_lowerWith_query (.inl ((0 : Fin 2), .query))
            (rawOf k) cap (Finset.le_sup (f := fun j => (replyOf j).length) (Finset.mem_univ k)),
          by
            rw [ProbOracleComp.lowerWith_pure]
            exact Set.mem_singleton_self _⟩, rfl⟩
    exact (cert.preserve ⟨0, cap, ∅⟩ ((), []) s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : Fin N → Fin (L + 1) × (Fin L → Bool) := fun k =>
    (⟨((cert.codec 0 ∅).enc (replyOf k)).length, Nat.lt_succ_of_le (hlen k)⟩,
      fun i => ((cert.codec 0 ∅).enc (replyOf k)).getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf k₁)).length =
        ((cert.codec 0 ∅).enc (replyOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (replyOf k₁) = (cert.codec 0 ∅).enc (replyOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        simpa only [φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hlenEq ▸ hi), Option.getD_some] using hbit
    have hdec := congrArg net.replyDecoder.decode ((cert.codec 0 ∅).enc.injective hw)
    simp only [replyOf, net.replyDecoder.decode_enc, rawOf] at hdec
    exact Fin.ext (HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj
      (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hdec)))))))
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, N] at hcard
  omega

/-- `saveReplyAdv` fails `SteadyAdversaryAdmissible` and source eligibility, yet satisfies the
real-side `ExecCap` and both closed strict-PPT output laws on `bitsScaleEnv` across every `Cset`. -/
private example (Cset : Finset (Fin 2)) :
    let π := maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit
    let S := maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit
    let src := maliciousGMW2WordOfHComAndExecCutSource 1 1 bitsPort
    ¬ SteadyAdversaryAdmissible (maliciousGMW2WordOfHComAndRealNetPort 1 1) bitsPort saveReplyAdv ∧
    ¬ src.Eligible bitsPort saveReplyAdv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort bitsPort
      π saveReplyAdv Cset bitsScaleEnv ∧
    IsPPT encBool (fun κ z => exec π saveReplyAdv Cset bitsScaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec andOrSFE (compSim S saveReplyAdv) Cset bitsScaleEnv κ z) := by
  intro π S src
  have hZ : src.Tests (sfePartyPort 2 1 1) bitsPort saveReplyAdv Cset bitsScaleEnv :=
    ⟨sfeScaleEnv_isPPT bitsPort _ _, sfeScaleEnv_cost bitsPort _ _⟩
  exact ⟨not_steady_saveReplyAdv, fun h => not_steady_saveReplyAdv h.2,
    execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost 1 1 andOrCircuit saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset bitsScaleEnv hZ.2,
    isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit bitsPort saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset hZ,
    isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit bitsPort saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset hZ⟩

/-- Minimal-hypothesis check on `execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost`: accepts an
arbitrary-predicate (not assumed `Environment.IsPPT`) environment whose poll count follows an
arbitrary (possibly non-computable) `PolynomiallyBounded` schedule `sched` (including the concrete
selector `fun κ => if sel κ then κ ^ 2 + 1 else 0`), paired with the non-steady `saveReplyAdv`. -/
private example (Cset : Finset (Fin 2)) (sched : ℕ → ℕ) (hsched : PolynomiallyBounded sched)
    (sel : ℕ → Bool) (pred : ℕ → List Bool → Bool) :
    let mkEnv (f : ℕ → ℕ) :
        Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
      fun κ z => OracleComp.iterate (f κ) pollStep () >>= fun _ => pure (pred κ z)
    let π := maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort bitsPort
      π saveReplyAdv Cset (mkEnv sched) ∧
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort bitsPort
      π saveReplyAdv Cset (mkEnv fun κ => if sel κ then κ ^ 2 + 1 else 0) := by
  intro mkEnv π
  have hof : ∀ f : ℕ → ℕ, PolynomiallyBounded f →
      Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort bitsPort
        π saveReplyAdv Cset (mkEnv f) := fun f hf => by
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hf
    let c0 := ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1
    refine execCap_maliciousGMW2WordProtocolOfHComAnd_of_cost 1 1 andOrCircuit saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset (mkEnv f)
      ⟨fun p => c * (p.1 + 1) ^ d * c0, by realize_ppt [c0], fun κ z => ?_⟩
    exact (pollIter_cost bitsPort (.pure (pred κ z) 0) (f κ)).mono
      (by simpa only [Nat.add_zero] using Nat.mul_le_mul_right c0 (hcd κ))
  refine ⟨hof sched hsched, hof _ (PolynomiallyBounded.of_forall_le 2 2 fun κ => ?_)⟩
  have h1 : κ ^ 2 ≤ (κ + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ κ) 2
  have h2 : 1 ≤ (κ + 1) ^ 2 := Nat.one_le_pow 2 (κ + 1) (Nat.succ_pos κ)
  split_ifs <;> omega

/-! ### Echo-doubling positive admission and `#10521` separation -/

/-- Stateless strict-PPT adversary issuing no network queries and answering `w` with `w ++ w`. -/
private def doublingAdv :
    ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT :
    doublingAdv.IsPPT (maliciousGMW2WordOfHComAndRealNetPort 1 1) bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
      EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady :
    SteadyAdversaryAdmissible (maliciousGMW2WordOfHComAndRealNetPort 1 1) bitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

/-- Single-query environment sending the growing `(κ + z.length)`-bit word `encUnary κ ++ z` on
`bitsPort`, so `doublingAdv` returns a `2 * (κ + z.length)`-bit reply. -/
private def bitsWordEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := SfeSpec (List Bool) (List Bool)) (.inr (encUnary κ ++ z))
    pure true

/-- Non-dummy steady `doublingAdv` is accepted by the hardened admissible witness on both
`bitsScaleEnv` (also proved unbounded in `κ`, with negligible sampled advantage) and the
growing-payload `bitsWordEnv` (with both closed strict-PPT output laws) across every
`Cset : Finset (Fin 2)`. -/
private example (Cset : Finset (Fin 2)) :
    let π := maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit
    let S := compSim (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) doublingAdv
    let tgt := maliciousGMWAuthExecCutTarget 2 1 1 andOrCircuit bitsPort
    (¬ ∃ B₀ : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 1 1) bitsPort).requestCost (bitsScaleEnv κ []) B₀) ∧
    tgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset bitsScaleEnv ∧
    tgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset bitsWordEnv ∧
    IsPPT encBool (fun κ z => exec π doublingAdv Cset bitsWordEnv κ z) ∧
    IsPPT encBool (fun κ z => exec andOrSFE S Cset bitsWordEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π doublingAdv Cset bitsScaleEnv) UCSymmetricAE.aeScaleDraw κ)
      (Computational.sampled (exec andOrSFE S Cset bitsScaleEnv) UCSymmetricAE.aeScaleDraw κ)) := by
  intro π S tgt
  have hA : (maliciousGMW2WordOfHComAndExecCutSource 1 1 bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hZS : (maliciousGMW2WordOfHComAndExecCutSource 1 1 bitsPort).Tests (sfePartyPort 2 1 1)
      bitsPort doublingAdv Cset bitsScaleEnv :=
    ⟨sfeScaleEnv_isPPT bitsPort _ _, sfeScaleEnv_cost bitsPort _ _⟩
  have hWP : bitsWordEnv.IsPPT (sfePartyPort 2 1 1) bitsPort :=
    (WordInterface.exec (sfePartyPort 2 1 1) bitsPort).isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => Sum.inr (encUnary e.secParam ++ e.aux)) (.const (Sum.inr ()))
      (by
        have hk : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam)
            encEnvParam encBits :=
          (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by
            fun_prop).encoding_comp
        change ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam ++ e.aux)
          encEnvParam encBits
        exact hk.bitsAppend (by fun_prop))
      (by fun_prop)
      ((ComputableInPolyTime.const true).isOraclePPTOn.of_eq fun _ =>
        (ProbOracleComp.lowerWith_pure _ _ true).symm)
  have hWC : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 1 1) bitsPort).requestCost (bitsWordEnv κ z)
        (B (κ, z)) :=
    ⟨fun p => p.1 + p.2.length + 1, by realize_ppt, fun κ z =>
      OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by
        change (encUnary κ ++ z).length + 1 ≤ κ + z.length + 1
        simp [encUnary_apply], fun _ => .pure _ _⟩⟩
  have wD :=
    maliciousGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier andOrCircuit bitsPort hA
  refine ⟨fun ⟨B₀, hB⟩ => ?_, wD.carry Cset _ hZS, wD.carry Cset _ ⟨hWP, hWC⟩,
    isPPT_real_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit bitsPort hA.1
      hA.2.requestCostBounded Cset ⟨hWP, hWC⟩,
    isPPT_ideal_exec_maliciousGMW2WordOfHComAnd_execCut 1 1 andOrCircuit bitsPort hA.1
      hA.2.requestCostBounded Cset ⟨hWP, hWC⟩,
    wD.close Cset _ hZS UCSymmetricAE.aeScaleDraw UCSymmetricAE.aeScaleDraw_isPPT⟩
  have hle := le_of_pollIter_cost bitsPort (B₀ + 1 + 0) B₀ (hB (B₀ + 1))
  omega

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds. -/
private def feedbackEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := SfeSpec (List Bool) (List Bool)) (.inr w)) [true]
    pure true

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT (sfePartyPort 2 1 1) bitsPort := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop)
    (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (SfeSpec (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (SfeSpec (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfePartyPort 2 1 1) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k
        (fun u => ProbOracleComp.query (spec := SfeSpec (List Bool) (List Bool)) (.inr u)) w >>=
        cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp :
      (ProbOracleComp.query (spec := SfeSpec (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) net bitsPort S Cset feedbackEnv := by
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
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Echo-doubling separation (`#10521`) across every static corruption set `Cset : Finset (Fin 2)`:
`doublingAdv` and `feedbackEnv` are admitted by uncapped `maliciousGMW2WordOfHComAndSource` and
`maliciousGMWAuthTarget`, yet fail `AdversaryCap` and `ExecCap` on both the real and ideal sides,
are rejected by both hardened profiles, and yield no `Computational.Witness` from the uncapped
source into `maliciousGMWAuthExecCutTarget` for `(doublingAdv, S)`. -/
private example (Cset : Finset (Fin 2)) :
    let π := maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit
    let S := compSim (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) doublingAdv
    let uncappedSrc := maliciousGMW2WordOfHComAndSource 1 1 bitsPort
    let cappedSrc := maliciousGMW2WordOfHComAndExecCutSource 1 1 bitsPort
    let uncappedTgt := maliciousGMWAuthTarget 2 1 1 (List Bool) (List Bool)
    let cappedTgt := maliciousGMWAuthExecCutTarget 2 1 1 andOrCircuit bitsPort
    cappedSrc.Eligible bitsPort doublingAdv ∧
    uncappedSrc.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset feedbackEnv ∧
    Computational.Witness (sfePartyPort 2 1 1) bitsPort uncappedSrc uncappedTgt π andOrSFE
      doublingAdv S ∧
    S.IsPPT (gmwAuthIdealNetPort 2 1 1) bitsPort ∧
    uncappedTgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset feedbackEnv ∧
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1)
      bitsPort doublingAdv Cset feedbackEnv ∧
    ¬ Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort bitsPort
      π doublingAdv Cset feedbackEnv ∧
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) (gmwAuthIdealNetPort 2 1 1)
      bitsPort S Cset feedbackEnv ∧
    ¬ Computational.ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) bitsPort
      andOrSFE S Cset feedbackEnv ∧
    ¬ cappedTgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset feedbackEnv ∧
    ¬ cappedSrc.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset feedbackEnv ∧
    ¬ Nonempty (Computational.Witness (sfePartyPort 2 1 1) bitsPort uncappedSrc cappedTgt
      π andOrSFE doublingAdv S) := by
  intro π S uncappedSrc cappedSrc uncappedTgt cappedTgt
  have hA : cappedSrc.Eligible bitsPort doublingAdv := ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hUncap : uncappedSrc.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset feedbackEnv :=
    ⟨feedbackEnv_isPPT, trivial⟩
  have hnoReal := not_adversaryCap_feedbackEnv (net := maliciousGMW2WordOfHComAndRealNetPort 1 1)
    (S := doublingAdv) Cset fun _ _ s => ⟨s, rfl⟩
  have hnoIdeal : ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) (gmwAuthIdealNetPort 2 1 1)
      bitsPort S Cset feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrejTgt : ¬ cappedTgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset feedbackEnv :=
    fun h => hnoIdeal h.2.1
  exact ⟨hA, hUncap, maliciousGMW2WordOfHComAndWitness_of_syncBarrier andOrCircuit bitsPort hA,
    isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite 1 1 andOrCircuit hA.2,
    ⟨feedbackEnv_isPPT, trivial⟩, hnoReal, fun h => hnoReal h.1, hnoIdeal, fun h => hnoIdeal h.1,
    hrejTgt,
    fun h => hrejTgt
      ((maliciousGMW2WordOfHComAnd_execCut_admissible_witness_of_syncBarrier andOrCircuit bitsPort
        hA).carry Cset feedbackEnv h),
    fun ⟨w⟩ => hrejTgt (w.carry Cset feedbackEnv hUncap)⟩

/-! ### Broken-endpoint refutations -/

/-- Broken endpoint answering every party query with output `1` before any input arrives. -/
private def eager {NQ NR : Type} (r : NR) :
    Protocol 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) NQ NR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output fun _ => true))
      | .inr _ => pure r }

/-- Single-query environment polling honest party `0` before any input or network activation. -/
private def onePollEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) RealQ RealR := fun _ _ => do
  let o ← ProbOracleComp.query (spec := SfeSpec RealQ RealR) (.inl ((0 : Fin 2), .query))
  pure o.isSome

private theorem exec_andOrSFE_onePollEnv
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) RealQ RealR) (κ : ℕ) (z : List Bool) :
    (exec andOrSFE S ∅ onePollEnv κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let M := execMachine andOrSFE S κ ∅
  let mkSt (sA : (S κ ∅).State) (sF : SFEState 2 (BitString 1)) : M.State := (sA, sF)
  have hinit : M.init.eval = (S κ ∅).init.eval.map fun sA => mkSt sA {} := by
    simp only [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      andOrSFE, fsfe, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map]
    rfl
  change (M.init.eval.bind fun s =>
    (Machine.closeEval (M.runFrom (onePollEnv κ z) s)).map Prod.fst) = PMF.pure false
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind (S κ ∅).init.eval) (funext fun sA => ?_)).trans (PMF.bind_const _ _)
  have hstep : Machine.closeEval ((M.handle (.inl ((0 : Fin 2), .query))).run (mkSt sA {})) =
      PMF.pure (none, mkSt sA {}) := by
    simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, andOrSFE, fsfe, IdealFunctionality.toProtocol, StateT.run,
      ProbOracleComp.sample_pure]
    rfl
  dsimp only [Function.comp_def, onePollEnv]
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hstep, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem exec_eager_onePollEnv {NQ NR : Type} (r : NR)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) NQ NR RealQ RealR)
    (κ : ℕ) (z : List Bool) :
    (exec (eager r) A ∅ onePollEnv κ z).eval = PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let M := execMachine (eager r) A κ ∅
  change (M.init.eval.bind fun s =>
    (Machine.closeEval (M.runFrom (onePollEnv κ z) s)).map Prod.fst) = PMF.pure true
  refine (congrArg (PMF.bind M.init.eval) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  have hstep : Machine.closeEval ((M.handle (.inl ((0 : Fin 2), .query))).run s) =
      PMF.pure (some (.output fun _ => true), s) := by
    simp only [M, execMachine, Machine.closeEval, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, eager, StateT.run]
    rfl
  dsimp only [onePollEnv]
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hstep, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-- Under the hardened profiles, `eager` fails to emulate `andOrSFE`, and
`maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit` fails to emulate `eager .ack`. -/
private example :
    let port := maliciousGMW2WordOfHComAndRealNetPort 1 1
    let src := maliciousGMW2WordOfHComAndExecCutSource 1 1 port
    let tgt := maliciousGMWAuthExecCutTarget 2 1 1 andOrCircuit port
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port src tgt (eager (.inl ())) andOrSFE ∧
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port src tgt
        (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) (eager .ack) := by
  intro port src tgt
  have hD : src.Eligible port dummy1 := maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1
  have _ := (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 2 1 1).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  have hP : onePollEnv.IsPPT (sfePartyPort 2 1 1) port :=
    ((WordInterface.exec (sfePartyPort 2 1 1) port).isOraclePPTOn_lowerWith_queryBind
      (ea := encEnvParam) (ec := encBool) (lim := EnvParam.replyBound)
      (q := fun _ => Sum.inl ((0 : Fin 2), .query))
      (k := fun _ w => pure ((sfePartyPort 2 1 1).replyDecoder.decode w).isSome)
      (.const (Sum.inl ())) (.const _) (by fun_prop)
      (hfin.isOraclePPTOn.of_eq fun _ => (ProbOracleComp.lowerWith_pure _ _ _).symm)).of_eq
      fun e => congrArg (ProbOracleComp.lowerWith _ e.replyBound)
        (congrArg (_ >>= ·) (funext fun r => by
          change pure ((sfePartyPort 2 1 1).replyDecoder.decode
            ((sfePartyPort 2 1 1).reply r)).isSome = pure r.isSome
          rw [Decoder.decode_enc]))
  have hT : src.Tests (sfePartyPort 2 1 1) port dummy1 ∅ onePollEnv :=
    ⟨hP, fun _ => ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1, .const _,
      fun _ _ => OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩⟩
  have hno : ∀ {x y : Computational.Run},
      (∀ κ z, (x κ z).eval = PMF.pure true) → (∀ κ z, (y κ z).eval = PMF.pure false) →
      ¬ Computational.Close x y := fun hx hy hcl =>
    not_negligible_const (c := 1) one_ne_zero (by
      simpa [Computational.sampled, hx, hy, Game.advantage, Game.succProbability] using
        hcl UCSymmetricAE.aeScaleDraw UCSymmetricAE.aeScaleDraw_isPPT)
  refine ⟨fun h => (h dummy1 hD).elim fun S w =>
      hno (exec_eager_onePollEnv _ dummy1) (exec_andOrSFE_onePollEnv S) (w.close ∅ _ hT),
    fun h => (h dummy1 hD).elim fun S w =>
      hno (exec_eager_onePollEnv _ S) (exec_andOrSFE_onePollEnv _)
        ((w.close ∅ _ hT).symm.trans
          ((maliciousGMW2WordOfHComAnd_execCut_dummy_witness_of_syncBarrier andOrCircuit).close
            ∅ _ hT))⟩

end CslibFrontierTests.Crypto.UCMaliciousGMW2OfHComAndExecCut
