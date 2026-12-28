/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Lazy-to-eager simulation equivalence for `fSyncSigWord` and `syncSigSim`

Proves the first simulation hybrid for `#1212`: using `Machine.eval_run_eq_of_kernel` and
`ProbComp.eval_bind_pi_update_of` / `ProbComp.eval_bind_pi_update`, the ideal execution of
`(fSyncSigWord n sender rounds).toProtocol` with the straight-line lazy-signing simulator
`syncSigSim S n sender rounds` has the exact same output distribution as running the eager ideal
step `syncSigEagerStep` directly over `sampleHonestKeys`. Also collects the shared
`syncNet_registerKey_honestPk` and `syncSigApplyInjections` interface lemmas reused by
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Simulation.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.syncSigApplyInjections`,
  `Cslib.Crypto.Protocols.UC.syncSigIdealAdvance`,
  `Cslib.Crypto.Protocols.UC.syncSigEagerStep`: eager ideal-world simulation step.

## Main results

* `Cslib.Crypto.Protocols.UC.syncNet_registerKey_honestPk`: honest-party slot invariant of
  `SyncNetState.registerKey`.
* `Cslib.Crypto.Protocols.UC.mem_syncSigApplyInjections_injected`,
  `Cslib.Crypto.Protocols.UC.syncSigIdealAdvance_eq`: batch-injection and round-advance lemmas.
* `Cslib.Crypto.Protocols.UC.eval_runFrom_fSyncSigWord_syncSigSim`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fSyncSigWord_syncSigSim`: exact fixed-key and full
  lazy-to-eager equivalence for `fSyncSigWord` with `syncSigSim`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signature simulation context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Honest-key registration, `fSyncSigWord` batch-injection, and polling helpers -/

/-- `SyncNetState.registerKey` preserves honest parties' `none ∨ some (keys j).pk` invariant. -/
theorem syncNet_registerKey_honestPk {n : ℕ} {W : Type} {C : Finset (Fin n)}
    {keys : Fin n → SyncSigKeyPair} {s : SyncNetState n W}
    (hpk : ∀ j, j ∉ C → s.pks j = none ∨ s.pks j = some (keys j).pk)
    (i : Fin n) (pk : List Bool) (hi : i ∉ C → pk = (keys i).pk) :
    ∀ j, j ∉ C → (s.registerKey i pk).pks j = none ∨
      (s.registerKey i pk).pks j = some (keys j).pk := fun j hj => by
  rcases eq_or_ne j i with rfl | hne
  · obtain rfl := hi hj
    dsimp only [SyncNetState.registerKey]
    split_ifs
    · exact Or.inr (Function.update_self _ _ _)
    · exact hpk j hj
  · rw [SyncNetState.registerKey_pks_ne s hne pk]
    exact hpk j hj

private abbrev SimSt (n : ℕ) := SyncSigSimState n
private abbrev WordSt (n : ℕ) := SyncSigWordState n
private abbrev InjList (n : ℕ) := List (Fin n × SyncSigChain n (List Bool))
private abbrev NetSt (n : ℕ) := SyncNetState n (SyncSignedChain n)
private abbrev ChainSet (n : ℕ) := Finset (SyncSigChain n (List Bool))
private abbrev SChainSet (n : ℕ) := Finset (SyncSignedChain n)
private abbrev SimPair (n : ℕ) := SyncSigSimState n × SyncSigWordState n
private abbrev ExecQ (n : ℕ) := (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n

/-- Sequentially apply adversary chain injections to a `SyncSigWordState`. -/
@[expose] def syncSigApplyInjections {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (injs : List (Fin n × SyncSigChain n (List Bool))) (s : SyncSigWordState n) :
    SyncSigWordState n :=
  injs.foldl (fun st p => (st.onBackdoor sender rounds (.inject p.1 p.2)).2) s

/-- Apply `injs` and then advance the round of a `SyncSigWordState`. -/
@[expose] def syncSigIdealAdvance {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (injs : List (Fin n × SyncSigChain n (List Bool))) (s : SyncSigWordState n) :
    SyncSigWordState n :=
  ((syncSigApplyInjections sender rounds injs s).onBackdoor sender rounds .advanceRound).2

private theorem syncSigApplyInjections_fields {n : ℕ} (sender : Fin n) (rounds : ℕ) :
    ∀ (injs : InjList n) (s : SyncSigWordState n),
      let s' := syncSigApplyInjections sender rounds injs s
      s'.corrupt = s.corrupt ∧ s'.currentRound = s.currentRound ∧ s'.signed = s.signed ∧
        s'.ready = s.ready ∧ s'.outbox = s.outbox
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | p :: ps, s => by
    dsimp only [syncSigApplyInjections, List.foldl_cons]
    have ih := syncSigApplyInjections_fields sender rounds ps
      (s.onBackdoor sender rounds (.inject p.1 p.2)).2
    dsimp only [syncSigApplyInjections, SyncSigWordState.onBackdoor] at ih ⊢
    split_ifs at ih ⊢ <;> exact ih

/-- Valid `syncSigApplyInjections` inserts exactly the listed `(j, ch)` chains into `injected`. -/
theorem mem_syncSigApplyInjections_injected {n : ℕ} (sender : Fin n) (rounds : ℕ) :
    ∀ (injs : List (Fin n × SyncSigChain n (List Bool))) (s : SyncSigWordState n),
      s.corrupt.Nonempty → s.currentRound < rounds →
      (∀ p ∈ injs, p.2.isValid sender s.corrupt s.signed s.currentRound = true) →
      ∀ (j : Fin n) (ch : SyncSigChain n (List Bool)),
        ch ∈ (syncSigApplyInjections sender rounds injs s).injected j ↔
          ch ∈ s.injected j ∨ (j, ch) ∈ injs
  | [], _, _, _, _, _, _ => by simp [syncSigApplyInjections]
  | ⟨j₀, ch₀⟩ :: ps, s, hne, hlt, hv, j, ch => by
    let s₁ := { s with injected := Function.update s.injected j₀ (insert ch₀ (s.injected j₀)) }
    have hstep : (s.onBackdoor sender rounds (.inject j₀ ch₀)).2 = s₁ := by
      simp [s₁, SyncSigWordState.onBackdoor, hne, hlt, hv _ List.mem_cons_self]
    have ih := mem_syncSigApplyInjections_injected sender rounds ps s₁ hne hlt
      (fun p hp => hv p (List.mem_cons_of_mem _ hp)) j ch
    change ch ∈ (syncSigApplyInjections sender rounds ps
      (s.onBackdoor sender rounds (.inject j₀ ch₀)).2).injected j ↔ _
    rw [hstep, ih]
    rcases eq_or_ne j j₀ with rfl | hnj
    · simp [s₁, or_assoc, or_left_comm, or_comm]
    · simp [s₁, hnj]

/-- Explicit state produced by `syncSigIdealAdvance` when all honest parties are ready. -/
theorem syncSigIdealAdvance_eq {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (injs : List (Fin n × SyncSigChain n (List Bool))) (s : SyncSigWordState n)
    (hlt : s.currentRound < rounds)
    (hrdy : ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true) :
    syncSigIdealAdvance sender rounds injs s =
      { corrupt := s.corrupt, currentRound := s.currentRound + 1, signed := s.signed,
        ready := fun _ => false, outbox := fun _ => ∅, injected := fun _ => ∅,
        prevHonest := honestOutboxChains s.corrupt s.outbox,
        prevInjected := (syncSigApplyInjections sender rounds injs s).injected } := by
  obtain ⟨hc, hr, hsg, hrd, hob⟩ := syncSigApplyInjections_fields sender rounds injs s
  dsimp only [syncSigIdealAdvance, SyncSigWordState.onBackdoor]
  rw [ite_eq_left ⟨hr ▸ hlt, fun i hi => hrd ▸ hrdy i (hc ▸ hi)⟩]
  simp only [hc, hr, hsg, hob]

private theorem runWith_pi_pure {ι σ β : Type} {spec : ι → Type}
    (o : (q : ι) → StateT σ PMF (spec q)) (s : σ) :
    ∀ {k : ℕ} (f : Fin k → ProbOracleComp spec β) (g : Fin k → β),
      (∀ i, ProbOracleComp.runWith o (f i) s = PMF.pure (g i, s)) →
      ProbOracleComp.runWith o (OracleComp.pi f) s = PMF.pure (g, s)
  | 0, _, _, _ => by
    simp only [OracleComp.pi_zero, ProbOracleComp.runWith_pure]
    exact congrArg (fun x => PMF.pure (x, s)) (funext fun i => i.elim0)
  | _ + 1, f, g, hf => by
    simp only [OracleComp.pi_succ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, hf 0,
      PMF.pure_bind, runWith_pi_pure o s _ _ (fun i => hf i.succ), PMF.pure_map]
    exact congrArg (fun x => PMF.pure (x, s)) (funext (Fin.cases rfl fun _ => rfl))

private noncomputable def idealWordOracle {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : SyncSigIdealQ n) :
    StateT (SyncSigWordState n) PMF (SyncSigIdealR n) :=
  fun s => idealNetOracle (fSyncSigWord n sender rounds) C q s

@[local simp] private theorem idealWordOracle_inr {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : SyncSigBackQ n (List Bool)) (s : SyncSigWordState n) :
    idealWordOracle sender rounds C (.inr q) s =
      PMF.pure (.inr (s.onBackdoor sender rounds q).1, (s.onBackdoor sender rounds q).2) := by
  exact (idealNetOracle_inr (fSyncSigWord n sender rounds) C q s).trans
    (by simp [fSyncSigWord, StateT.run])

private theorem runWith_pollParties {n : ℕ} (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (s : SyncSigWordState n) :
    ProbOracleComp.runWith (idealWordOracle sender rounds C) (pollSyncSigParties n) s =
      PMF.pure (fun i => (⟨s.ready i, s.outbox i⟩ : SyncSigPartyView n), s) :=
  runWith_pi_pure _ s _ _ fun i => by
    simp only [queryNet, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      idealWordOracle_inr, SyncSigWordState.onBackdoor, PMF.pure_map, Prod.map_apply,
      extractSyncSigPartyView, id_eq]

private theorem runWith_mapM_inject {n : ℕ} (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n)) :
    ∀ (injs : InjList n) (s : SyncSigWordState n),
      ∃ rs : List (SyncSigIdealR n),
        ProbOracleComp.runWith (idealWordOracle sender rounds C)
            (injs.mapM fun p => queryNet (.inr (.inject p.1 p.2))) s =
          PMF.pure (rs, syncSigApplyInjections sender rounds injs s)
  | [], s => ⟨[], ProbOracleComp.runWith_pure _ [] s⟩
  | p :: ps, s => by
    obtain ⟨rs, hrs⟩ := runWith_mapM_inject sender rounds C ps
      (s.onBackdoor sender rounds (.inject p.1 p.2)).2
    refine ⟨.inr (s.onBackdoor sender rounds (.inject p.1 p.2)).1 :: rs, ?_⟩
    simp only [List.mapM_cons, queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, idealWordOracle_inr, PMF.pure_bind, hrs,
      syncSigApplyInjections, List.foldl_cons]

/-! ### Lazy-to-eager equivalence for `fSyncSigWord` with `syncSigSim` -/

private structure EagerState (n : ℕ) where
  keys : Fin n → SyncSigKeyPair
  net : SyncNetState n (SyncSignedChain n)
  ideal : SyncSigWordState n

/-- Eager ideal-world execution step: signs each honest party's round outbox immediately on
`sendRound` while advancing `fSyncSigWord` on the same schedule as `syncSigSim`. -/
@[expose] def syncSigEagerStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (net : SyncNetState n (SyncSignedChain n)) (ideal : SyncSigWordState n) :
    ProbComp (SyncSigExecSpec n q × (SyncNetState n (SyncSignedChain n) × SyncSigWordState n)) :=
  match q with
  | .inl (i, x) =>
    let o := ideal.onInput sender rounds i
    if i ∈ C then pure (none, (net, ideal))
    else match x with
      | .readInbox => pure ((o .readInbox).1, (net, ideal))
      | .sendRound r chains =>
        if r = ideal.currentRound ∧ ideal.currentRound < rounds ∧ ideal.ready i = false then
          let ideal' := (o (.sendRound r chains)).2
          (fun pkts => (some .ack,
            ((SyncSigSimState.cacheOutbox ⟨keys, net⟩ i pkts).net, ideal'))) <$>
            signRoundBatch S sender i (keys i).sk net.currentRound net.pks
              (net.prevInbox i) (ideal'.outbox i)
        else pure (some .ack, (net, ideal))
  | .inr (.inl _) => pure (.inl none, (net, ideal))
  | .inr (.inr (.inl (.publishKey i))) =>
    if i ∈ C then pure (.inr (.inl .ack), (net, ideal))
    else pure (.inr (.inl .ack), (net.registerKey i (keys i).pk, ideal))
  | .inr (.inr (.inr (.inl (i, x)))) =>
    if i ∈ C then
      match x with
      | .registerKey pk => pure (.inr (.inr (.inl (some .ack))), (net.registerKey i pk, ideal))
      | .sendRound _ _ => pure (.inr (.inr (.inl (some .ack))), (net, ideal))
      | .readInbox =>
        let prev := if net.currentRound = 0 then ∅ else net.prevInbox i
        pure (.inr (.inr (.inl (some (.inbox net.currentRound false net.pks prev)))), (net, ideal))
    else pure (.inr (.inr (.inl none)), (net, ideal))
  | .inr (.inr (.inr (.inr (.inspectKey i)))) =>
    pure (.inr (.inr (.inr (.key (net.pks i)))), (net, ideal))
  | .inr (.inr (.inr (.inr (.inspectParty i)))) =>
    pure (.inr (.inr (.inr (.partyView net.currentRound (net.ready i) (net.outbox i)))),
      (net, ideal))
  | .inr (.inr (.inr (.inr (.inject j pkt)))) =>
    let res := net.onBackdoor rounds (.inject j pkt)
    pure (.inr (.inr (.inr res.1)), (res.2, ideal))
  | .inr (.inr (.inr (.inr .advanceRound))) =>
    if net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ C → net.ready i = true then
      let injs := syncSigVerifiedInjections S sender net.pks net.currentRound net.injected
      let net' := (SyncSigSimState.advance C ⟨keys, net⟩ net.pks net.outbox).net
      pure (.inr (.inr (.inr (.advanced true))), (net',
        syncSigIdealAdvance sender rounds injs ideal))
    else pure (.inr (.inr (.inr (.advanced false))), (net, ideal))

private def eagerMachine {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds κ : ℕ)
    (C : Finset (Fin n)) : Machine OracleSpec.empty (SyncSigExecSpec n) where
  State := EagerState n
  init := (fun keys => ⟨keys, { corrupt := C }, { corrupt := C }⟩) <$> sampleHonestKeys S n κ C
  handle q := fun s =>
    ProbOracleComp.sample ((fun r => (r.1, ⟨s.keys, r.2.1, r.2.2⟩)) <$>
      syncSigEagerStep S sender rounds C s.keys q s.net s.ideal)

private structure SimInv {n : ℕ} (rounds : ℕ) (C : Finset (Fin n)) (s : SimPair n) : Prop where
  netCorrupt : s.1.net.corrupt = C
  idealCorrupt : s.2.corrupt = C
  roundEq : s.1.net.currentRound = s.2.currentRound
  corruptNotReady : ∀ i ∈ C, s.2.ready i = false ∧ s.1.net.ready i = false
  readyLe : ∀ i, s.1.net.ready i = true → s.2.ready i = true
  outboxEmpty : ∀ i, s.1.net.ready i = false → s.1.net.outbox i = ∅
  honestPk : ∀ i, i ∉ C → s.1.net.pks i = none ∨ s.1.net.pks i = some (s.1.keys i).pk
  honestPkSet : ∀ i, i ∉ C → (0 < s.1.net.currentRound ∨ s.1.net.ready i = true) →
    s.1.net.pks i = some (s.1.keys i).pk
  doneNotReady : rounds ≤ s.2.currentRound → ∀ i, s.2.ready i = false

private def mkEager {n : ℕ} (C : Finset (Fin n)) (st : SyncSigSimState n) (idl : SyncSigWordState n)
    (fullOut : Fin n → SChainSet n) : EagerState n :=
  ⟨st.keys, { st.net with
    pks := syncSigPksView C st.keys st.net.currentRound st.net.pks idl.ready
    ready := idl.ready, outbox := fullOut }, idl⟩

section LazyToEager

variable {n rounds κ : ℕ} (S : WordSignatureScheme) (sender : Fin n) (C : Finset (Fin n))

private noncomputable def simKernel (s : SimPair n) : PMF (EagerState n) :=
  (sampleMissingOutboxes S sender C s.1 (fun i => ⟨s.2.ready i, s.2.outbox i⟩)).eval.map
    (mkEager C s.1 s.2)

private theorem pksView_of_pos {n rounds : ℕ} {C : Finset (Fin n)} {st : SyncSigSimState n}
    {idl : SyncSigWordState n} (h : SimInv rounds C (st, idl)) (hr : 0 < st.net.currentRound) :
    syncSigPksView C st.keys st.net.currentRound st.net.pks idl.ready = st.net.pks :=
  funext fun j => by
    by_cases hj : j ∉ C
    · simpa [syncSigPksView, hj, hr] using (h.honestPkSet j hj (Or.inl hr)).symm
    · simp [syncSigPksView, hj]

private theorem pksView_regKey_comm (st : SyncSigSimState n) (rdy : Fin n → Bool) (i : Fin n)
    (pk : List Bool) (hpk : i ∉ C → pk = (st.keys i).pk) :
    ({ st.net with pks := syncSigPksView C st.keys st.net.currentRound st.net.pks rdy }.registerKey
      i pk).pks =
      syncSigPksView C st.keys st.net.currentRound (st.net.registerKey i pk).pks rdy := by
  funext j
  by_cases hr : st.net.currentRound = 0
  · rcases eq_or_ne j i with rfl | hne
    · by_cases hj : j ∉ C
      · obtain rfl := hpk hj
        cases hri : rdy j <;> cases hpi : st.net.pks j <;>
          simp [SyncNetState.registerKey, syncSigPksView, hr, hj, hri, hpi]
      · cases hpi : st.net.pks j <;>
          simp [SyncNetState.registerKey, syncSigPksView, hr, hj, hpi]
    · simp only [SyncNetState.registerKey_pks_ne _ hne, syncSigPksView]
  · simp [SyncNetState.registerKey, hr]

private theorem sampleMissing_regKey (st : SyncSigSimState n) (views : Fin n → SyncSigPartyView n)
    (i : Fin n) (pk : List Bool) :
    sampleMissingOutboxes S sender C { st with net := st.net.registerKey i pk } views =
      sampleMissingOutboxes S sender C st views := by
  dsimp only [sampleMissingOutboxes]
  congr 1
  funext j
  simp only [SyncNetState.registerKey_ready, SyncNetState.registerKey_currentRound,
    SyncNetState.registerKey_outbox,
    SyncNetState.prevInbox, SyncNetState.registerKey_prevHonest,
    SyncNetState.registerKey_prevInjected]
  split_ifs
  · exact signRoundBatchM_congr_pks S sender j _ _
      (fun hr => ⟨SyncNetState.registerKey_pks_of_pos hr i pk, rfl⟩) _
  · rfl

private theorem simInv_regKey {C : Finset (Fin n)} {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl))
    (i : Fin n) (pk : List Bool) (hpk : i ∉ C → pk = (st.keys i).pk) :
    SimInv rounds C ({ st with net := st.net.registerKey i pk }, idl) where
  netCorrupt := by simpa using h.netCorrupt
  idealCorrupt := h.idealCorrupt
  roundEq := by simpa using h.roundEq
  corruptNotReady j hj := by simpa using h.corruptNotReady j hj
  readyLe j hj := h.readyLe j (by simpa using hj)
  outboxEmpty j hj := by simpa using h.outboxEmpty j (by simpa using hj)
  honestPk := syncNet_registerKey_honestPk h.honestPk i pk hpk
  honestPkSet j hj hc :=
    st.net.registerKey_pks_mono i j pk _ (h.honestPkSet j hj (by simpa using hc))
  doneNotReady := h.doneNotReady

private abbrev IdealM (n : ℕ) (S : WordSignatureScheme) (sender : Fin n) (rounds κ : ℕ)
    (C : Finset (Fin n)) :=
  execMachine (fSyncSigWord n sender rounds).toProtocol (syncSigSim S n sender rounds) κ C

private abbrev SimStepOk (q : ExecQ n) (s : SimPair n) : Prop :=
  let M₂ := IdealM n S sender rounds κ C
  (simKernel S sender C s).bind (fun s₁ =>
    Machine.closeEval (((eagerMachine S sender rounds κ C).handle q).run s₁)) =
    (Machine.closeEval ((M₂.handle q).run s)).bind
      (fun y => (simKernel S sender C y.2).map (Prod.mk y.1)) ∧
    ∀ y ∈ (Machine.closeEval ((M₂.handle q).run s)).support, SimInv rounds C y.2

private theorem closeEval_sim_inl (i : Fin n) (x : SyncSigIn n (List Bool)) (st : SimSt n)
    (idl : WordSt n) :
    (Machine.closeEval (((IdealM n S sender rounds κ C).handle (.inl (i, x))).run (st, idl)) :
      PMF (SyncSigExecSpec n (.inl (i, x)) × SimPair n)) =
      if i ∈ C then PMF.pure (none, (st, idl))
      else PMF.pure ((idl.onInput sender rounds i x).1,
        (st, (idl.onInput sender rounds i x).2)) := by
  refine (closeEval_execMachine_ideal_inl (fSyncSigWord n sender rounds)
    (syncSigSim S n sender rounds) κ C i x (st, idl)).trans ?_
  by_cases hi : i ∈ C <;> simp [hi, fSyncSigWord, StateT.run]
  all_goals rfl

private theorem closeEval_sim_inr (q : SyncSigRealQ n) (st : SimSt n) (idl : WordSt n) :
    (Machine.closeEval (((IdealM n S sender rounds κ C).handle (.inr q)).run (st, idl)) :
      PMF (SyncSigExecSpec n (.inr q) × SimPair n)) =
      (ProbOracleComp.runWith (idealWordOracle sender rounds C)
        (((syncSigSim S n sender rounds κ C).handle q).run st) idl).map
        fun x : (SyncSigRealR n × SimSt n) × WordSt n => (x.1.1, x.1.2, x.2) :=
  closeEval_execMachine_ideal_inr (fSyncSigWord n sender rounds)
    (syncSigSim S n sender rounds) κ C q st idl

private theorem simStepOk_of_eq {q : ExecQ n} {s : SimPair n}
    (μ : PMF (SyncSigExecSpec n q × SimPair n))
    (hM : (Machine.closeEval (((IdealM n S sender rounds κ C).handle q).run s) :
      PMF (SyncSigExecSpec n q × SimPair n)) = μ)
    (hm : (simKernel S sender C s).bind (fun s₁ =>
        Machine.closeEval (((eagerMachine S sender rounds κ C).handle q).run s₁)) =
      μ.bind (fun y => (simKernel S sender C y.2).map (Prod.mk y.1)) ∧
      ∀ y ∈ μ.support, SimInv rounds C y.2) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C q s :=
  ⟨by
    change (simKernel S sender C s).bind _ =
      (Machine.closeEval (((IdealM n S sender rounds κ C).handle q).run s) :
        PMF (SyncSigExecSpec n q × SimPair n)).bind _
    rw [hM]
    exact hm.1,
   by
    change ∀ y ∈ (Machine.closeEval (((IdealM n S sender rounds κ C).handle q).run s) :
      PMF (SyncSigExecSpec n q × SimPair n)).support, _
    rw [hM]
    exact hm.2⟩

private theorem simStepOk_of_pure {q : ExecQ n} {st st' : SimSt n} {idl idl' : WordSt n}
    (r : SyncSigExecSpec n q)
    (hM : (Machine.closeEval (((IdealM n S sender rounds κ C).handle q).run (st, idl)) :
      PMF (SyncSigExecSpec n q × SimPair n)) = PMF.pure (r, (st', idl')))
    (heq : (simKernel S sender C (st, idl)).bind (fun s₁ =>
        Machine.closeEval (((eagerMachine S sender rounds κ C).handle q).run s₁)) =
      (simKernel S sender C (st', idl')).map (Prod.mk r))
    (hinv : SimInv rounds C (st', idl')) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C q (st, idl) :=
  simStepOk_of_eq S sender C (PMF.pure (r, (st', idl'))) hM
    ⟨by
      rw [PMF.pure_bind]
      exact heq,
      fun y hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ hinv⟩

private theorem simStepOk_stay {q : ExecQ n} {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) (r : SyncSigExecSpec n q)
    (hM : (Machine.closeEval (((IdealM n S sender rounds κ C).handle q).run (st, idl)) :
      PMF (SyncSigExecSpec n q × SimPair n)) = PMF.pure (r, (st, idl)))
    (he : ∀ fo, syncSigEagerStep S sender rounds C st.keys q (mkEager C st idl fo).net idl =
      pure (r, ((mkEager C st idl fo).net, idl))) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C q (st, idl) :=
  simStepOk_of_pure S sender C r hM (by
    simp only [simKernel, eagerMachine, StateT.run, Machine.closeEval_sample, ProbComp.eval_map,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine (congrArg (PMF.bind _) (funext fun fo => ?_)).trans (PMF.bind_pure_comp _ _)
    change (syncSigEagerStep S sender rounds C st.keys q
      (mkEager C st idl fo).net idl).eval.map
      (fun x => (x.1, (⟨st.keys, x.2.1, x.2.2⟩ : EagerState n))) =
      PMF.pure (r, mkEager C st idl fo)
    rw [he fo, ProbComp.eval_pure, PMF.pure_map]
    rfl) h

private theorem simStepOk_inr_pure {q : SyncSigRealQ n} {st st' : SimSt n} {idl : WordSt n}
    (r : SyncSigRealR n)
    (hs : ProbOracleComp.runWith (idealWordOracle sender rounds C)
      (((syncSigSim S n sender rounds κ C).handle q).run st) idl = PMF.pure ((r, st'), idl))
    (heq : (simKernel S sender C (st, idl)).bind (fun s₁ =>
        (syncSigEagerStep S sender rounds C s₁.keys (.inr q) s₁.net s₁.ideal).eval.map
          fun x => (x.1, (⟨s₁.keys, x.2.1, x.2.2⟩ : EagerState n))) =
      (simKernel S sender C (st', idl)).map (Prod.mk r))
    (hinv : SimInv rounds C (st', idl)) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr q) (st, idl) :=
  simStepOk_of_pure S sender C r
    ((closeEval_sim_inr (rounds := rounds) (κ := κ) S sender C q st idl).trans
      ((congrArg (PMF.map fun x : (SyncSigRealR n × SimSt n) × WordSt n =>
        (x.1.1, x.1.2, x.2)) hs).trans (PMF.pure_map _ _)))
    (by simpa only [eagerMachine, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_map] using heq)
    hinv

private theorem simStepOk_inr_stay {q : SyncSigRealQ n} {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) (r : SyncSigRealR n)
    (hs : ProbOracleComp.runWith (idealWordOracle sender rounds C)
      (((syncSigSim S n sender rounds κ C).handle q).run st) idl = PMF.pure ((r, st), idl))
    (he : ∀ fo, syncSigEagerStep S sender rounds C st.keys (.inr q)
      (mkEager C st idl fo).net idl = pure (r, ((mkEager C st idl fo).net, idl))) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr q) (st, idl) :=
  simStepOk_stay S sender C h r
    ((closeEval_sim_inr (rounds := rounds) (κ := κ) S sender C q st idl).trans
      ((congrArg (PMF.map fun x : (SyncSigRealR n × SimSt n) × WordSt n =>
        (x.1.1, x.1.2, x.2)) hs).trans (PMF.pure_map _ _))) he

private def missingProgs (st : SyncSigSimState n) (idl : SyncSigWordState n) (j : Fin n) :
    ProbComp (SChainSet n) :=
  if j ∉ C ∧ idl.ready j = true ∧ st.net.ready j = false then
    signRoundBatch S sender j (st.keys j).sk st.net.currentRound st.net.pks
      (st.net.prevInbox j) (idl.outbox j)
  else pure (st.net.outbox j)

private theorem simInv_cacheOutbox {C : Finset (Fin n)} {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) {i : Fin n} (hi : i ∉ C) (hir : idl.ready i = true)
    (pkts : SChainSet n) : SimInv rounds C (st.cacheOutbox i pkts, idl) :=
  ⟨by simpa [SyncSigSimState.cacheOutbox] using h.netCorrupt, h.idealCorrupt,
    by simpa [SyncSigSimState.cacheOutbox] using h.roundEq,
    fun j hj => by simpa [SyncSigSimState.cacheOutbox,
      Function.update_of_ne (fun he : j = i => hi (he ▸ hj))] using h.corruptNotReady j hj,
    fun j hj => (eq_or_ne j i).elim (fun h' => h' ▸ hir) fun hne =>
      h.readyLe j (by simpa [SyncSigSimState.cacheOutbox, hne] using hj),
    fun j hj => (eq_or_ne j i).elim (fun h' => by simp [h', SyncSigSimState.cacheOutbox] at hj)
      fun hne => by simpa [SyncSigSimState.cacheOutbox, hne] using
        h.outboxEmpty j (by simpa [SyncSigSimState.cacheOutbox, hne] using hj),
    (simInv_regKey h i (st.keys i).pk (fun _ => rfl)).honestPk,
    fun j hj hc => (eq_or_ne j i).elim
      (fun h' => by
        subst h'
        exact SyncNetState.registerKey_pks_self_of_or (h.honestPk j hj) fun hr =>
          h.honestPkSet j hj (Or.inl hr))
      fun hne => (simInv_regKey h i (st.keys i).pk (fun _ => rfl)).honestPkSet j hj
        (by simpa [SyncSigSimState.cacheOutbox, hne] using hc),
    h.doneNotReady⟩

private theorem simKernel_regKey (st : SyncSigSimState n) (idl : SyncSigWordState n)
    (i : Fin n) (pk : List Bool) (r : SyncSigRealR n) (hpk : i ∉ C → pk = (st.keys i).pk) :
    (simKernel S sender C (st, idl)).bind (fun s₁ =>
      PMF.pure (r, ⟨s₁.keys, s₁.net.registerKey i pk, s₁.ideal⟩)) =
      (simKernel S sender C ({ st with net := st.net.registerKey i pk }, idl)).map
        (fun s₁ => (r, s₁)) := by
  simp only [simKernel, sampleMissing_regKey, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun fo => congrArg (Prod.mk r) ?_)
  have hp := pksView_regKey_comm C st idl.ready i pk hpk
  rcases st with ⟨keys, ⟨cor, curR, pks, rdy, ob, inj, ph, pi⟩⟩
  simp only [mkEager, SyncNetState.registerKey_corrupt, SyncNetState.registerKey_currentRound,
    SyncNetState.registerKey_injected, SyncNetState.registerKey_prevHonest,
    SyncNetState.registerKey_prevInjected] at hp ⊢
  rw [← hp]
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

private theorem simStepOk_inr_regKey {q : SyncSigRealQ n} {st : SyncSigSimState n}
    {idl : SyncSigWordState n} (h : SimInv rounds C (st, idl)) (r : SyncSigRealR n)
    (i : Fin n) (pk : List Bool) (hpk : i ∉ C → pk = (st.keys i).pk)
    (hs : ProbOracleComp.runWith (idealWordOracle sender rounds C)
      (((syncSigSim S n sender rounds κ C).handle q).run st) idl =
      PMF.pure ((r, { st with net := st.net.registerKey i pk }), idl))
    (he : ∀ fo, syncSigEagerStep S sender rounds C st.keys (.inr q)
      (mkEager C st idl fo).net idl =
      pure (r, ((mkEager C st idl fo).net.registerKey i pk, idl))) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr q) (st, idl) :=
  simStepOk_inr_pure S sender C r hs (by
    refine (PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ => ?_).trans
      (simKernel_regKey S sender C st idl i pk r hpk)
    obtain ⟨fo, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs₁
    rw [show (mkEager C st idl fo).keys = st.keys from rfl,
      show (mkEager C st idl fo).ideal = idl from rfl, he fo, ProbComp.eval_pure, PMF.pure_map])
    (simInv_regKey h i pk hpk)

private theorem simKernel_step_send_inv {C : Finset (Fin n)} {st : SyncSigSimState n}
    {idl : SyncSigWordState n} (h : SimInv rounds C (st, idl))
    {i : Fin n} (hi : i ∉ C) (hlt : idl.currentRound < rounds)
    (sg : Finset (List Bool)) (ob : ChainSet n) :
    SimInv rounds C (st, { idl with
      signed := Function.update idl.signed i sg
      ready := Function.update idl.ready i true
      outbox := Function.update idl.outbox i ob }) := by
  refine ⟨h.netCorrupt, h.idealCorrupt, h.roundEq, fun j hj => ?_, fun j hj => ?_,
    h.outboxEmpty, h.honestPk, h.honestPkSet, fun hd => absurd hd (Nat.not_le_of_lt hlt)⟩
  · have hne : j ≠ i := fun he => hi (he ▸ hj)
    simpa [Function.update_of_ne hne] using h.corruptNotReady j hj
  · rcases eq_or_ne j i with rfl | hne
    · simp
    · simpa [Function.update_of_ne hne] using h.readyLe j hj

private theorem pksView_registerKey_ready {C : Finset (Fin n)} {st : SyncSigSimState n}
    {idl : SyncSigWordState n} (h : SimInv rounds C (st, idl)) {i : Fin n} (hi : i ∉ C)
    (fo : Fin n → SChainSet n) :
    ((mkEager C st idl fo).net.registerKey i (st.keys i).pk).pks =
      syncSigPksView C st.keys st.net.currentRound st.net.pks (Function.update idl.ready i true) :=
  funext fun j => by
    rcases eq_or_ne j i with rfl | hne
    · simp only [syncSigPksView, hi, not_false_eq_true, Function.update_self, true_or, and_self,
        ↓reduceIte]
      refine SyncNetState.registerKey_pks_self_of_or ?_ fun hr => by
        simp [mkEager, syncSigPksView, hi, show 0 < st.net.currentRound from hr]
      dsimp only [mkEager, syncSigPksView]
      split_ifs
      · exact Or.inr rfl
      · exact h.honestPk j hi
    · simp only [SyncNetState.registerKey_pks_ne _ hne, mkEager, syncSigPksView,
        Function.update_of_ne hne]

private theorem simKernel_step_send {st : SimSt n} {idl : WordSt n} (h : SimInv rounds C (st, idl))
    {i : Fin n} (hi : i ∉ C) (r : ℕ) (chains : ChainSet n)
    (hc : r = idl.currentRound ∧ idl.currentRound < rounds ∧ idl.ready i = false) :
    let idl' := (idl.onInput sender rounds i (.sendRound r chains)).2
    (simKernel S sender C (st, idl)).bind (fun s₁ =>
      Machine.closeEval (((eagerMachine S sender rounds κ C).handle
        (.inl (i, .sendRound r chains))).run s₁)) =
      (simKernel S sender C (st, idl')).map (Prod.mk (some .ack)) ∧
      SimInv rounds C (st, idl') := by
  intro idl'
  have hsr : st.net.ready i = false := Bool.eq_false_iff.mpr fun hb =>
    by simpa [hc.2.2] using h.readyLe i hb
  let filt := chains.filter fun ch => idl.canSendChain sender i ch = true
  have hidl' : idl' = { idl with
      signed := Function.update idl.signed i (filt.image SyncSigChain.msg ∪ idl.signed i)
      ready := Function.update idl.ready i true, outbox := Function.update idl.outbox i filt } := by
    have hnic : i ∉ idl.corrupt := h.idealCorrupt ▸ hi
    simp [idl', filt, SyncSigWordState.onInput, hnic, hc.1, hc.2.1, hc.2.2]
  set p' := signRoundBatch S sender i (st.keys i).sk st.net.currentRound st.net.pks
    (st.net.prevInbox i) (idl'.outbox i)
  have hprogs : sampleMissingOutboxes S sender C st (fun j => ⟨idl'.ready j, idl'.outbox j⟩) =
      OracleComp.pi (Function.update (missingProgs S sender C st idl) i p') :=
    congrArg OracleComp.pi (funext fun j => by
      rcases eq_or_ne j i with rfl | hne
      · simp [hidl', hi, hsr, p']
      · simp [hidl', Function.update_of_ne hne, missingProgs])
  refine ⟨?_, hidl' ▸ simKernel_step_send_inv h hi hc.2.1 _ _⟩
  have hL : (simKernel S sender C (st, idl)).bind (fun s₁ =>
      Machine.closeEval (((eagerMachine S sender rounds κ C).handle
        (.inl (i, .sendRound r chains))).run s₁)) =
      (ProbComp.eval (OracleComp.pi (missingProgs S sender C st idl))).bind fun fo =>
        p'.eval.map fun pkts => (some SyncSigOut.ack,
          (⟨st.keys, (SyncSigSimState.cacheOutbox ⟨st.keys, (mkEager C st idl fo).net⟩ i pkts).net,
            idl'⟩ : EagerState n)) := by
    simp only [simKernel, sampleMissingOutboxes, eagerMachine, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def, syncSigEagerStep]
    refine congrArg (PMF.bind _) (funext fun fo => ?_)
    simp only [hi, ↓reduceIte, ite_eq_left (show r = (mkEager C st idl fo).ideal.currentRound ∧
      (mkEager C st idl fo).ideal.currentRound < rounds ∧
      (mkEager C st idl fo).ideal.ready i = false from hc), ProbComp.eval_map, PMF.map_comp]
    exact congrArg (PMF.map _) (congrArg ProbComp.eval
      (signRoundBatchM_congr_pks S sender i _ _ (fun hr => ⟨pksView_of_pos h hr, rfl⟩) _))
  rw [hL]
  have hupd := congrArg (PMF.map fun fo =>
    ((some SyncSigOut.ack : Option (SyncSigOut n (List Bool))), mkEager C st idl' fo))
    (ProbComp.eval_bind_pi_update_of (missingProgs S sender C st idl) i p')
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hupd
  refine ((by
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    simp_rw [PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun pkts => congrArg (PMF.map · _) (funext fun fo => ?_))
    have hp := pksView_registerKey_ready h hi fo
    cases hnet : st.net
    simp only [mkEager, hnet] at hp
    simp [SyncSigSimState.cacheOutbox, mkEager, hidl', hnet, hp]) : _ = _).trans
      (hupd.trans (by simp [simKernel, hprogs, PMF.map_comp, Function.comp_def]))

private theorem simKernel_inspectParty_cached (st : SimSt n) (idl : WordSt n) {i : Fin n}
    (hreq : idl.ready i = st.net.ready i) (out : SChainSet n) (ho : out = st.net.outbox i) :
    (ProbComp.eval (OracleComp.pi (missingProgs S sender C st idl))).map (fun fo =>
        ((.inr (.inr (.inr (.partyView st.net.currentRound (idl.ready i) (fo i)))) :
          SyncSigRealR n), mkEager C st idl fo)) =
      (ProbComp.eval (OracleComp.pi (missingProgs S sender C st idl))).map fun fo =>
        ((.inr (.inr (.inr (.partyView st.net.currentRound (st.net.ready i) out))) :
          SyncSigRealR n), mkEager C st idl fo) := by
  have hpi_i : missingProgs S sender C st idl i = pure (st.net.outbox i) :=
    ite_eq_right fun ⟨_, h1, h2⟩ => by simp [hreq, h2] at h1
  refine PMF.bind_congr_on_support _ _ _ fun fo hfo => ?_
  have hfi := (ProbComp.mem_support_pi_iff (missingProgs S sender C st idl) fo).mp hfo i
  rw [hpi_i, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hfi
  simp [hreq, hfi, ho]

private theorem simKernel_inspectParty_sample (st : SyncSigSimState n) (idl : SyncSigWordState n)
    {i : Fin n} (hi : i ∉ C) (hsr : st.net.ready i = false) (hir : idl.ready i = true) :
    let progs := missingProgs S sender C st idl
    (ProbComp.eval (OracleComp.pi progs)).map (fun fo =>
        ((.inr (.inr (.inr (.partyView st.net.currentRound true (fo i)))) : SyncSigRealR n),
          mkEager C st idl fo)) =
      (signRoundBatch S sender i (st.keys i).sk st.net.currentRound st.net.pks
        (st.net.prevInbox i) (idl.outbox i)).eval.bind fun pkts =>
        (simKernel S sender C (st.cacheOutbox i pkts, idl)).map fun s₁ =>
          ((.inr (.inr (.inr (.partyView st.net.currentRound true pkts))) : SyncSigRealR n), s₁) :=
  by
  intro progs
  have hres := congrArg (PMF.map fun fo : Fin n → Finset (SyncSignedChain n) =>
      ((.inr (.inr (.inr (.partyView st.net.currentRound true (fo i)))) : SyncSigRealR n),
        mkEager C st idl fo)) (ProbComp.eval_bind_pi_update progs i).symm
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show progs i = signRoundBatch S sender i (st.keys i).sk st.net.currentRound st.net.pks
      (st.net.prevInbox i) (idl.outbox i) by simp [progs, missingProgs, hi, hir, hsr]] at hres
  refine hres.trans (congrArg (PMF.bind _) (funext fun pkts => ?_))
  have hsm : sampleMissingOutboxes S sender C (st.cacheOutbox i pkts)
      (fun j => ⟨idl.ready j, idl.outbox j⟩) =
      OracleComp.pi (Function.update progs i (pure pkts)) :=
    congrArg OracleComp.pi (funext fun j => by
      rcases eq_or_ne j i with rfl | hne
      · simp [SyncSigSimState.cacheOutbox]
      · simp only [SyncSigSimState.cacheOutbox, Function.update_of_ne hne,
          SyncNetState.registerKey_ready, SyncNetState.registerKey_currentRound,
          SyncNetState.registerKey_outbox, SyncNetState.prevInbox,
          SyncNetState.registerKey_prevHonest, SyncNetState.registerKey_prevInjected,
          progs, missingProgs]
        split_ifs
        · exact signRoundBatchM_congr_pks S sender j _ _
            (fun hr => ⟨SyncNetState.registerKey_pks_of_pos hr i _, rfl⟩) _
        · rfl)
  have hpk : syncSigPksView C st.keys st.net.currentRound
      (st.net.registerKey i (st.keys i).pk).pks idl.ready =
      syncSigPksView C st.keys st.net.currentRound st.net.pks idl.ready := funext fun j => by
    rcases eq_or_ne j i with rfl | hne
    · simp [syncSigPksView, hi, hir]
    · simp [syncSigPksView, SyncNetState.registerKey_pks_ne _ hne]
  have hupd := ProbComp.eval_bind_pi_update_of progs i (pure pkts)
  simp only [ProbComp.eval_pure, PMF.pure_bind] at hupd
  dsimp only [simKernel]
  rw [hsm, ← hupd]
  simp only [PMF.map_comp, Function.comp_def, Function.update_self, mkEager,
    SyncSigSimState.cacheOutbox, SyncNetState.registerKey_corrupt,
    SyncNetState.registerKey_currentRound, SyncNetState.registerKey_injected,
    SyncNetState.registerKey_prevHonest,
    SyncNetState.registerKey_prevInjected, hpk]

private theorem readyEq_of_not_inspect {C : Finset (Fin n)} {st : SyncSigSimState n}
    {idl : SyncSigWordState n} (h : SimInv rounds C (st, idl)) {i : Fin n}
    (hc : ¬ (i ∉ C ∧ st.net.currentRound < rounds ∧ st.net.ready i = false)) :
    idl.ready i = st.net.ready i := by
  by_cases hi : i ∈ C
  · rw [(h.corruptNotReady i hi).1, (h.corruptNotReady i hi).2]
  by_cases hlt : st.net.currentRound < rounds
  · cases hsr : st.net.ready i
    · exact (hc ⟨hi, hlt, hsr⟩).elim
    · exact h.readyLe i hsr
  have hd : idl.ready i = false := h.doneNotReady (h.roundEq ▸ Nat.le_of_not_lt hlt) i
  cases hsr : st.net.ready i
  · exact hd
  · exact absurd (h.readyLe i hsr) (by simp [hd])

private theorem simKernel_step_inspectParty_fresh {st : SyncSigSimState n}
    {idl : SyncSigWordState n} (h : SimInv rounds C (st, idl)) {i : Fin n} (hi : i ∉ C)
    (hlt : st.net.currentRound < rounds) (hsr : st.net.ready i = false) (hir : idl.ready i = true) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr (.inspectParty i)))))
      (st, idl) := by
  refine simStepOk_of_eq S sender C _
    (closeEval_sim_inr (rounds := rounds) (κ := κ) S sender C _ st idl) ?_
  simp only [simKernel, sampleMissingOutboxes, eagerMachine, syncSigSim, StateT.run, hi, hlt, hsr,
    not_false_eq_true, and_self, ↓reduceIte, queryNet, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, idealWordOracle_inr, SyncSigWordState.onBackdoor, PMF.pure_bind,
    extractSyncSigPartyView, hir, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    Machine.closeEval_sample, ProbComp.eval_map, syncSigEagerStep, ProbComp.eval_pure, PMF.pure_map,
    PMF.bind_map, PMF.bind_bind, Function.comp_def, mkEager]
  refine ⟨(PMF.bind_pure_comp _ _).trans (simKernel_inspectParty_sample S sender C st idl hi hsr
    hir), fun y hy => ?_⟩
  obtain ⟨_, hmy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨pkts, -, hpy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmy
  exact (PMF.mem_support_pure_iff _ _).mp hpy ▸ simInv_cacheOutbox h hi hir pkts

private theorem simStepOk_inspect_eq {st : SimSt n} {idl : WordSt n} (h : SimInv rounds C (st, idl))
    {i : Fin n} (hreq : idl.ready i = st.net.ready i) {out} (ho : out = st.net.outbox i)
    (hs : ProbOracleComp.runWith (idealWordOracle sender rounds C) (((syncSigSim S n sender rounds
      κ C).handle (.inr (.inr (.inr (.inspectParty i))))).run st) idl =
      PMF.pure ((.inr (.inr (.inr (.partyView st.net.currentRound (st.net.ready i) out))), st),
        idl)) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr (.inspectParty i)))))
      (st, idl) :=
  simStepOk_inr_pure S sender C _ hs (by
    simp only [simKernel, sampleMissingOutboxes, syncSigEagerStep, ProbComp.eval_pure,
      PMF.pure_map, PMF.bind_map, PMF.map_comp, Function.comp_def, mkEager]
    exact (PMF.bind_pure_comp _ _).trans
      (simKernel_inspectParty_cached S sender C st idl hreq out ho)) h

private theorem simKernel_step_inspectParty {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) (i : Fin n) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr (.inspectParty i)))))
      (st, idl) := by
  by_cases hc : i ∉ C ∧ st.net.currentRound < rounds ∧ st.net.ready i = false
  · cases hir : idl.ready i with
    | false =>
      exact simStepOk_inspect_eq S sender C h (hir.trans hc.2.2.symm)
        (h.outboxEmpty i hc.2.2).symm (by simp [syncSigSim, StateT.run, hc, queryNet,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          SyncSigWordState.onBackdoor, extractSyncSigPartyView, hir])
    | true =>
      exact simKernel_step_inspectParty_fresh S sender C h hc.1 hc.2.1 hc.2.2 hir
  exact simStepOk_inspect_eq S sender C h (readyEq_of_not_inspect h hc) rfl
    (by simp [syncSigSim, StateT.run, hc, ProbOracleComp.runWith_pure])

private theorem simKernel_step_advance_ok {st : SyncSigSimState n} {idl : SyncSigWordState n}
    (h : SimInv rounds C (st, idl)) (hlt : st.net.currentRound < rounds)
    (hall : ∀ i : Fin n, i ∉ C → idl.ready i = true) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr .advanceRound))))
      (st, idl) := by
  set pksNow := fun j => if j ∉ C then some (st.keys j).pk else st.net.pks j
  have hpks : syncSigPksView C st.keys st.net.currentRound st.net.pks idl.ready = pksNow :=
    funext fun j => by by_cases hj : j ∉ C <;> simp [syncSigPksView, pksNow, hj, hall]
  set injs := syncSigVerifiedInjections S sender pksNow st.net.currentRound st.net.injected
  obtain ⟨_, hrs⟩ := runWith_mapM_inject sender rounds C injs idl
  dsimp only [queryNet, injs, pksNow] at hrs
  have hidl' := syncSigIdealAdvance_eq sender rounds injs idl (h.roundEq ▸ hlt)
    (fun i hi => hall i (h.idealCorrupt ▸ hi))
  refine simStepOk_of_eq S sender C _
    (closeEval_sim_inr (rounds := rounds) (κ := κ) S sender C _ st idl) ?_
  simp only [syncSigSim, StateT.run, hlt, ↓reduceIte, ProbOracleComp.runWith_bind,
    runWith_pollParties, PMF.pure_bind, eq_true hall, hrs, ProbOracleComp.runWith_sample, queryNet,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, idealWordOracle_inr, PMF.bind_map,
    PMF.bind_bind, Function.comp_def, simKernel, eagerMachine, Machine.closeEval_sample,
    ProbComp.eval_map, syncSigEagerStep, mkEager, true_and, hpks, ProbComp.eval_pure, PMF.pure_map]
  constructor
  · refine congrArg (PMF.bind _) (funext fun fo => ?_)
    have hsm0 : (sampleMissingOutboxes S sender C (st.advance C pksNow fo)
        (fun i => ⟨(syncSigIdealAdvance sender rounds injs idl).ready i,
          (syncSigIdealAdvance sender rounds injs idl).outbox i⟩)).eval =
        PMF.pure (fun _ => ∅) := by simp [sampleMissingOutboxes, hidl', SyncSigSimState.advance]
    have hpk0 : syncSigPksView C st.keys (st.net.currentRound + 1) pksNow (fun _ => false) =
        pksNow := funext fun j => by by_cases hj : j ∉ C <;> simp [syncSigPksView, pksNow, hj]
    change _ = PMF.map _ (PMF.map _ (sampleMissingOutboxes S sender C (st.advance C pksNow fo)
      (fun i => ⟨(syncSigIdealAdvance sender rounds injs idl).ready i,
        (syncSigIdealAdvance sender rounds injs idl).outbox i⟩)).eval)
    rw [hsm0, PMF.pure_map, PMF.pure_map]
    simp only [SyncSigSimState.advance, syncSigIdealAdvance, injs, pksNow] at hidl' hpk0 ⊢
    simp only [mkEager, hidl', hpk0]
  · intro y hy
    obtain ⟨_, hmy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨fo, -, hpy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hpy
    change SimInv rounds C (st.advance C pksNow fo, syncSigIdealAdvance sender rounds injs idl)
    rw [hidl']
    exact ⟨h.netCorrupt, h.idealCorrupt, congrArg Nat.succ h.roundEq, fun _ _ => ⟨rfl, rfl⟩,
      fun _ hb => (by cases hb), fun _ _ => rfl,
      fun j hj => Or.inr (by simp [SyncSigSimState.advance, pksNow, hj]),
      fun j hj _ => by simp [SyncSigSimState.advance, pksNow, hj], fun _ _ => rfl⟩

private theorem simStepOk_inr_pure_r {q : SyncSigRealQ n} {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) (r : SyncSigRealR n)
    (hs : ((syncSigSim S n sender rounds κ C).handle q).run st = pure (r, st))
    (he : ∀ fo, syncSigEagerStep S sender rounds C st.keys (.inr q)
      (mkEager C st idl fo).net idl = pure (r, ((mkEager C st idl fo).net, idl))) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr q) (st, idl) :=
  simStepOk_inr_stay S sender C h r (hs ▸ ProbOracleComp.runWith_pure _ _ _) he

private theorem simKernel_step_party {st : SimSt n} {idl : WordSt n} (h : SimInv rounds C (st, idl))
    (i : Fin n) (x : SyncSigIn n (List Bool)) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inl (i, x)) (st, idl) := by
  have hM := closeEval_sim_inl (rounds := rounds) (κ := κ) S sender C i x st idl
  by_cases hi : i ∈ C
  · exact simStepOk_stay S sender C h none (by simpa only [hi, ↓reduceIte] using hM)
      fun _ => by simp [syncSigEagerStep, hi]
  rcases x with _ | ⟨r, chains⟩
  · exact simStepOk_stay S sender C h
      (some (.inbox idl.currentRound (if idl.currentRound = 0 then ∅ else idl.prevInbox i)))
      (by simpa only [hi, ↓reduceIte, SyncSigWordState.onInput] using hM)
      fun _ => by simp [syncSigEagerStep, hi, SyncSigWordState.onInput]
  by_cases hc : r = idl.currentRound ∧ idl.currentRound < rounds ∧ idl.ready i = false
  · obtain ⟨heq, hinv⟩ := simKernel_step_send S sender C h hi r chains hc
    exact simStepOk_of_pure S sender C (some .ack) (by simpa only [hi, ↓reduceIte,
      SyncSigWordState.onInput, h.idealCorrupt ▸ hi, hc.1, hc.2.1, hc.2.2,
      not_false_eq_true, and_self] using hM) heq hinv
  have hno : idl.onInput sender rounds i (.sendRound r chains) = (some .ack, idl) :=
    ite_eq_right fun h' => hc h'.2
  exact simStepOk_stay S sender C h (some .ack) (by simpa only [hi, ↓reduceIte, hno] using hM)
    fun _ => by simp [syncSigEagerStep, hi, hc]

private theorem simKernel_step_netParty {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) (i : Fin n) (x : SyncNetIn (SyncSignedChain n)) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inl (i, x)))))
      (st, idl) := by
  by_cases hi : i ∈ C
  · cases x with
    | registerKey pk =>
      exact simStepOk_inr_regKey S sender C h (.inr (.inr (.inl (some .ack)))) i pk (absurd hi)
        (by simp [syncSigSim, StateT.run, hi, ProbOracleComp.runWith_pure])
        fun _ => by simp [syncSigEagerStep, hi]
    | sendRound _ _ =>
      exact simStepOk_inr_pure_r S sender C h (.inr (.inr (.inl (some .ack))))
        (by simp [syncSigSim, StateT.run, hi]) fun _ => by simp [syncSigEagerStep, hi]
    | readInbox =>
      exact simStepOk_inr_stay S sender C h
        (.inr (.inr (.inl (some (.inbox st.net.currentRound false
          (syncSigPksView C st.keys st.net.currentRound st.net.pks idl.ready)
          (if st.net.currentRound = 0 then ∅ else st.net.prevInbox i))))))
        (by simp [syncSigSim, StateT.run, hi, runWith_pollParties]) fun _ => by
        simp only [syncSigEagerStep, mkEager, ite_eq_left hi]
        rfl
  exact simStepOk_inr_pure_r S sender C h (.inr (.inr (.inl none)))
    (by simp [syncSigSim, StateT.run, hi]) fun _ => by simp [syncSigEagerStep, hi]

private theorem simKernel_step_inject {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl)) (j : Fin n) (pkt : SyncSignedChain n) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr (.inject j pkt)))))
      (st, idl) := by
  by_cases hc : st.net.corrupt.Nonempty ∧ st.net.currentRound < rounds
  · let st' : SimSt n := { st with net := (st.net.onBackdoor rounds (.inject j pkt)).2 }
    exact simStepOk_inr_pure (st' := st') S sender C (.inr (.inr (.inr (.injected true))))
      (by simp [st', syncSigSim, StateT.run, SyncNetState.onBackdoor, hc,
        ProbOracleComp.runWith_pure])
      (by simpa only [st', simKernel, syncSigEagerStep, SyncNetState.onBackdoor, mkEager, hc,
        and_self, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.bind_map, PMF.map_comp,
        Function.comp_def, sampleMissingOutboxes, SyncNetState.prevInbox] using
        PMF.bind_pure_comp _ _)
      (by
        dsimp only [st', SyncNetState.onBackdoor]
        rw [ite_eq_left hc]
        exact ⟨h.netCorrupt, h.idealCorrupt, h.roundEq, h.corruptNotReady, h.readyLe,
          h.outboxEmpty, h.honestPk, h.honestPkSet, h.doneNotReady⟩)
  exact simStepOk_inr_pure_r S sender C h (.inr (.inr (.inr (.injected false))))
    (by simp [syncSigSim, StateT.run, SyncNetState.onBackdoor, hc])
    fun _ => by simp [syncSigEagerStep, SyncNetState.onBackdoor, mkEager, hc]

private theorem simKernel_step_advance_fail {st : SimSt n} {idl : WordSt n}
    (h : SimInv rounds C (st, idl))
    (hc : ¬ (st.net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ C → idl.ready i = true)) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr .advanceRound))))
      (st, idl) :=
  simStepOk_inr_stay S sender C h (.inr (.inr (.inr (.advanced false)))) (by
    by_cases hlt : st.net.currentRound < rounds
    · have hna : ¬ ∀ i : Fin n, i ∉ C → idl.ready i = true := fun ha => hc ⟨hlt, ha⟩
      simp [syncSigSim, StateT.run, hlt, ProbOracleComp.runWith_bind, runWith_pollParties,
        ProbOracleComp.runWith_pure, hna]
    · simp [syncSigSim, StateT.run, hlt, ProbOracleComp.runWith_pure])
    fun _ => by simp [syncSigEagerStep, mkEager, hc]

private theorem simKernel_step_back {st : SimSt n} {idl : WordSt n} (h : SimInv rounds C (st, idl))
    (bq : SyncNetBackQ n (SyncSignedChain n)) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C (.inr (.inr (.inr (.inr bq)))) (st, idl) := by
  cases bq with
  | inspectKey i => exact simStepOk_inr_stay S sender C h (.inr (.inr (.inr (.key (syncSigPksView C
      st.keys st.net.currentRound st.net.pks idl.ready i))))) (by by_cases hi : i ∈ C <;> simp
      [syncSigSim, StateT.run, hi, queryNet, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, SyncSigWordState.onBackdoor, extractSyncSigPartyView,
        syncSigPksView]) fun _ => by simp [syncSigEagerStep, mkEager]
  | inspectParty i => exact simKernel_step_inspectParty S sender C h i
  | inject j pkt => exact simKernel_step_inject S sender C h j pkt
  | advanceRound =>
    by_cases hc : st.net.currentRound < rounds ∧ ∀ i : Fin n, i ∉ C → idl.ready i = true
    · exact simKernel_step_advance_ok S sender C h hc.1 hc.2
    exact simKernel_step_advance_fail S sender C h hc

private theorem simKernel_step (q : ExecQ n) (s : SimPair n) (h : SimInv rounds C s) :
    SimStepOk (rounds := rounds) (κ := κ) S sender C q s := by
  rcases s with ⟨st, idl⟩
  rcases q with ⟨i, x⟩ | _ | ⟨⟨i⟩⟩ | ⟨i, x⟩ | bq
  · exact simKernel_step_party S sender C h i x
  · exact simStepOk_inr_pure_r S sender C h (.inl none) (by simp [syncSigSim, StateT.run])
      fun _ => by simp [syncSigEagerStep]
  · by_cases hi : i ∈ C
    · exact simStepOk_inr_pure_r S sender C h (.inr (.inl .ack))
        (by simp [syncSigSim, StateT.run, hi]) fun _ => by simp [syncSigEagerStep, hi]
    exact simStepOk_inr_regKey S sender C h (.inr (.inl .ack)) i (st.keys i).pk (fun _ => rfl)
      (by simp [syncSigSim, StateT.run, hi, ProbOracleComp.runWith_pure])
      fun _ => by simp [syncSigEagerStep, hi]
  · exact simKernel_step_netParty S sender C h i x
  · exact simKernel_step_back S sender C h bq

end LazyToEager

/-- Fixed-key lazy-to-eager simulation equivalence: for every key tuple `keys` and program `P`,
running `fSyncSigWord` with `syncSigSim` from initial state
`(⟨keys, { corrupt := C }⟩, { corrupt := C })` matches running `syncSigEagerStep` directly from
`({ corrupt := C }, { corrupt := C })`. -/
theorem eval_runFrom_fSyncSigWord_syncSigSim {n : ℕ} {α : Type} (S : WordSignatureScheme)
    (sender : Fin n) (rounds κ : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (SyncSigExecSpec n) α) :
    (Machine.closeEval
      ((execMachine (fSyncSigWord n sender rounds).toProtocol
        (syncSigSim S n sender rounds) κ C).runFrom P
        (⟨keys, { corrupt := C }⟩, { corrupt := C }))).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q t => (syncSigEagerStep S sender rounds C keys q t.1 t.2).eval)
        P ({ corrupt := C }, { corrupt := C })).map Prod.fst := by
  let s₀ : SimPair n := (⟨keys, { corrupt := C }⟩, { corrupt := C })
  have hs₀ : SimInv rounds C s₀ :=
    ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ hb => Bool.noConfusion hb, fun _ _ => rfl,
      fun _ _ => Or.inl rfl, fun _ _ hc => by simp [s₀] at hc, fun _ _ => rfl⟩
  have hpk0 : syncSigPksView C keys 0 (fun _ => none) (fun _ => false) = fun _ => none :=
    funext fun _ => by simp [syncSigPksView]
  have hk0 : simKernel S sender C s₀ =
      PMF.pure ⟨keys, { corrupt := C }, { corrupt := C }⟩ := by
    simp only [simKernel, s₀, sampleMissingOutboxes, Bool.false_eq_true, false_and, and_false,
      ↓reduceIte, ProbComp.eval_pi_pure, PMF.pure_map, mkEager, hpk0]
  have hker := congrArg (PMF.map Prod.fst)
    (Machine.closeEval_runFrom_kernel (eagerMachine S sender rounds κ C)
      (IdealM n S sender rounds κ C) (SimInv rounds C) (simKernel S sender C)
      (fun q s hs => (simKernel_step S sender C q s hs).1)
      (fun q s hs => (simKernel_step S sender C q s hs).2) P s₀ hs₀)
  have hL := congrArg (PMF.map Prod.fst)
    ((congrArg (fun μ : PMF (EagerState n) => μ.bind fun s₁ =>
      Machine.closeEval ((eagerMachine S sender rounds κ C).runFrom P s₁)) hk0).trans
      (PMF.pure_bind _ _))
  have hR : ((Machine.closeEval ((IdealM n S sender rounds κ C).runFrom P s₀)).bind
      fun y => (simKernel S sender C y.2).map fun s₁ => (y.1, s₁)).map Prod.fst =
      (Machine.closeEval ((IdealM n S sender rounds κ C).runFrom P s₀)).map Prod.fst :=
    (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun y =>
      (PMF.map_comp _ _ _).trans (PMF.bind_const _ (PMF.pure y.1))))
  have hmap := ProbOracleComp.runWith_map_state
    (fun q (t : NetSt n × WordSt n) => (syncSigEagerStep S sender rounds C keys q t.1 t.2).eval)
    (fun q (t : EagerState n) =>
      Machine.closeEval (((eagerMachine S sender rounds κ C).handle q).run t))
    (fun t => (⟨keys, t.1, t.2⟩ : EagerState n))
    (fun _ _ => by
      simp only [eagerMachine, StateT.run, Machine.closeEval_sample, ProbComp.eval_map])
    P ({ corrupt := C }, { corrupt := C })
  exact (hL.symm.trans (hker.trans hR)).symm.trans <|
    (congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom _ _ _).trans hmap.symm)).trans
      (PMF.map_comp _ _ _)

/-- Exact lazy-to-eager simulation equivalence: ideal execution of `fSyncSigWord` with `syncSigSim`
matches running `syncSigEagerStep` directly over `sampleHonestKeys` from initial state
`({ corrupt := C }, { corrupt := C })`. -/
theorem eval_exec_fSyncSigWord_syncSigSim {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n)) (z : List Bool) :
    (exec (fSyncSigWord n sender rounds).toProtocol (syncSigSim S n sender rounds) C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith
          (fun q t => (syncSigEagerStep S sender rounds C keys q t.1 t.2).eval)
          (Z κ z) (({ corrupt := C }, { corrupt := C }))).map Prod.fst := by
  change ((IdealM n S sender rounds κ C).run (Z κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval]
  have hinit : ((IdealM n S sender rounds κ C).init.eval : PMF (SimPair n)) =
      (sampleHonestKeys S n κ C).eval.map (fun k => (⟨k, { corrupt := C }⟩, { corrupt := C })) := by
    simp [IdealM, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fSyncSigWord, syncSigSim]
  refine (congrArg (fun μ : PMF (SimPair n) => μ.bind fun s =>
    (Machine.closeEval ((IdealM n S sender rounds κ C).runFrom (Z κ z) s)).map Prod.fst)
    hinit).trans ((PMF.bind_map _ _ _).trans ?_)
  exact congrArg (PMF.bind _) (funext fun keys =>
    eval_runFrom_fSyncSigWord_syncSigSim S sender rounds κ C keys (Z κ z))

end Cslib.Crypto.Protocols.UC

end
