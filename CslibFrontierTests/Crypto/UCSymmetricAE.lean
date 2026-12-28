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
      Set.mem_singleton _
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
