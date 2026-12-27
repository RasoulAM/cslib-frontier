/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Relay
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators

/-!
# Closed Evaluation of Subroutine Calls for the Broadcast Relay

Evaluation laws for the three kinds of program compared by the relay equivalence (#1212):

* `runPairs`: programs calling the pairwise `fHCom2Word` sessions of `multiHComWordProtocol`;
* `runSlots`: programs calling the broadcast slot and the pairwise slots of
  `multiHComWordProtocolOfBC`;
* `runRelay`: programs of the relay calling the routed network of `multiHComWordProtocol`.

`runSlots_liftMultiHComPairs` identifies the first two on lifted programs, so no pairwise call has
to be evaluated twice. `SameDeliveries` records that honest activations never change which
commitments and openings have been delivered, nor the abort flag of a bank.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBCRelay

open Cslib.Probability

/-- States of the pairwise `fHCom2Word` sessions. -/
abbrev PairBanks (n : ℕ) : Type := Fin (pairCount n) → HCom2WordState

section

variable {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) {α β : Type}

/-! ### Pairwise sessions -/

/-- Distribution of a program calling the pairwise sessions of `multiHComWordProtocol n cap`. -/
@[expose] noncomputable def runPairs (prog : ProbOracleComp (MultiHComSubSpec n) α)
    (hm : PairBanks n) : PMF (α × PairBanks n) :=
  Machine.closeEval ((sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).runFrom
    (liftMultiParty prog) hm)

/-- Evaluating a pure program on the pairwise sessions returns its value and leaves the banks
unchanged. -/
theorem runPairs_pure (a : α) (hm : PairBanks n) :
    runPairs cap κ C (pure a) hm = PMF.pure (a, hm) :=
  Machine.closeEval_pure _

/-- `runPairs` commutes with mapping the result. -/
theorem runPairs_map (f : α → β) (prog : ProbOracleComp (MultiHComSubSpec n) α)
    (hm : PairBanks n) :
    runPairs cap κ C (f <$> prog) hm = (runPairs cap κ C prog hm).map fun y => (f y.1, y.2) :=
  (congrArg (fun p => Machine.closeEval
    ((sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).runFrom p hm))
      (liftHetMultiParty_map f prog)).trans (Machine.closeEval_runFrom_map
        (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C) f _ hm)

/-- `runPairs` evaluates a pure probabilistic sample without touching the banks. -/
theorem runPairs_sample (p : ProbComp α) (hm : PairBanks n) :
    runPairs cap κ C (ProbOracleComp.sample p) hm = p.eval.map fun a => (a, hm) :=
  (congrArg (fun p => Machine.closeEval
    ((sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).runFrom p hm))
      (liftHetMultiParty_sample p)).trans (Machine.closeEval_runFrom_sample
        (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C) p hm)

/-- Reply of the pairwise session shared by `i` and `j ≠ i` to a receiver poll `x` of party `i`. -/
@[expose] def pairReply (hm : PairBanks n) (i j : Fin n) (hne : i ≠ j) (x : HComInput) :
    Option HComOutput :=
  (((hm (findPair i j hne)).bank (1 - pairRoleOf i j)).stepReceiver x).1

/-- Party input `(i, x)` to the pairwise session `e`. -/
@[expose] def pairInput (e : Fin (pairCount n)) (i : Fin n) (x : HComInput) (s : HCom2WordState) :
    Option HComOutput × HCom2WordState :=
  match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | some role => s.stepInput role x
  | none => (none, s)

private theorem closeEval_pairInput (e : Fin (pairCount n)) (i : Fin n) (x : HComInput)
    (s : HCom2WordState) :
    Machine.closeEval (((multiHComPairSubsWord n cap e κ C).handle (.inl (i, x))).run s) =
      PMF.pure (pairInput e i x s) := by
  dsimp only [multiHComPairSubsWord, Protocol.embedPair, IdealFunctionality.toProtocol, fHCom2Word,
    StateT.run, pairInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact Machine.closeEval_pure _
  | some role => exact Machine.closeEval_sample _

private theorem closeEval_pairRouter_party (e : Fin (pairCount n)) (i : Fin n) (x : HComInput)
    (hm : PairBanks n) :
    Machine.closeEval (((sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).handle
        ⟨e, .inl (i, x)⟩).run hm) =
      if i ∈ C then PMF.pure (none, hm)
      else PMF.pure ((pairInput e i x (hm e)).1,
        Function.update hm e (pairInput e i x (hm e)).2) := by
  refine (Machine.closeEval_map _ _).trans ((congrArg (PMF.map _) (closeEval_corruptRouter_inl C
    (multiHComPairSubsWord n cap e κ C) i x (hm e))).trans ?_)
  split_ifs with hi
  · exact (PMF.pure_map _ _).trans (congrArg PMF.pure (Prod.ext rfl (Function.update_eq_self e hm)))
  · exact (congrArg (PMF.map _) (closeEval_pairInput cap κ C e i x (hm e))).trans
      (PMF.pure_map _ _)

/-- A receiver poll by an honest party reads the bank of its peer and changes nothing. -/
theorem runPairs_poll {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C) {x : HComInput}
    (hx : ∀ s : HCom2WordState, s.stepInput (pairRoleOf i j) x =
      (((s.bank (1 - pairRoleOf i j)).stepReceiver x).1, s))
    (k : Option HComOutput → ProbOracleComp (MultiHComSubSpec n) α) (hm : PairBanks n) :
    runPairs cap κ C (qPairSub i j hne x >>= k) hm =
      runPairs cap κ C (k (pairReply hm i j hne x)) hm := by
  refine (closeEval_runFrom_sessionRouter_liftMultiParty_query_pure C
    (fun e => multiHComPairSubsWord n cap e κ C) ⟨findPair i j hne, i, x⟩ hm
    (pairReply hm i j hne x) (hm (findPair i j hne)) k ?_).trans ?_
  · rw [corruptRouter_handle_inl_of_notMem C _ hi]
    refine (closeEval_pairInput cap κ C (findPair i j hne) i x _).trans ?_
    rw [pairInput, pairIndex_findPair_self hne]
    exact congrArg PMF.pure (hx _)
  · exact congrArg (runPairs cap κ C (k (pairReply hm i j hne x)))
      (Function.update_eq_self (findPair i j hne) hm)

/-- `hm'` has the same delivered commitments, delivered openings, and abort flags as `hm`. -/
@[expose] def SameDeliveries (hm hm' : PairBanks n) : Prop :=
  ∀ e role, ((hm' e).bank role).comDelivered = ((hm e).bank role).comDelivered ∧
    ((hm' e).bank role).openDelivered = ((hm e).bank role).openDelivered ∧
    ((hm' e).bank role).aborted = ((hm e).bank role).aborted

/-- A party input to one pairwise session changes no delivery record. -/
theorem sameDeliveries_pairInput (hm : PairBanks n) (e : Fin (pairCount n)) (i : Fin n)
    (x : HComInput) : SameDeliveries hm (Function.update hm e (pairInput e i x (hm e)).2) := by
  intro e' role'
  by_cases he : e' = e
  · subst he
    rw [Function.update_self]
    dsimp only [pairInput]
    cases pairIndex (pair0 e') (pair1 e') (pair0_ne_pair1 e') i with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some role =>
      cases x <;> dsimp only [HCom2WordState.stepInput, HComWordState.stepSender] <;>
        try exact ⟨rfl, rfl, rfl⟩
      all_goals split_ifs <;> fin_cases role <;> fin_cases role' <;> exact ⟨rfl, rfl, rfl⟩
  · rw [Function.update_of_ne he]
    exact ⟨rfl, rfl, rfl⟩

/-- No program calling only the party ports of the pairwise sessions changes a delivery record. -/
theorem sameDeliveries_of_mem_support (prog : ProbOracleComp (MultiHComSubSpec n) α)
    (hm : PairBanks n) {y : α × PairBanks n} (hy : y ∈ (runPairs cap κ C prog hm).support) :
    SameDeliveries hm y.2 := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C) (fun q => q.2.isLeft = true)
    SameDeliveries (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun h₁ h₂ e role => ?_) (liftMultiParty prog)
    ?_ hm hy fun q s y hq hy => ?_
  · obtain ⟨a₁, b₁, c₁⟩ := h₁ e role
    obtain ⟨a₂, b₂, c₂⟩ := h₂ e role
    exact ⟨a₂.trans a₁, b₂.trans b₁, c₂.trans c₁⟩
  · refine OracleComp.IsCostBounded.interpret (cost := fun _ => 0) (fun q => ?_)
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) _)
    rcases q with k | c
    · exact (OracleComp.IsCostBounded.query (Sum.inl k)).mono (by simp)
    · exact (OracleComp.IsCostBounded.query (Sum.inr _)).mono (by simp)
  · rcases q with ⟨e, ⟨i, x⟩ | _⟩
    · have hy' := (congrArg (fun p => y ∈ p.support)
        (closeEval_pairRouter_party cap κ C e i x s)).mp hy
      split_ifs at hy' <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      · exact fun _ _ => ⟨rfl, rfl, rfl⟩
      · exact sameDeliveries_pairInput s e i x
    · cases hq

/-! ### Broadcast and pairwise slots -/

/-- States of the subroutine slots of `multiHComWordProtocolOfBC n cap`. -/
abbrev SlotStates : Type := (j : Fin (pairCount n + 1)) → (multiHComBCSubFamily n cap j κ C).State

/-- Place a broadcast state at slot `0` and pairwise states at the slots `e.succ`. -/
@[expose] def slots (bc : MultiBCState n) (hm : PairBanks n) : SlotStates cap κ C :=
  Fin.cons (α := fun j => (multiHComBCSubFamily n cap j κ C).State) bc hm

/-- Distribution of a program calling the subroutine slots of `multiHComWordProtocolOfBC n cap`. -/
@[expose] noncomputable def runSlots (prog : ProbOracleComp (MultiHComBCSubSpec n) α)
    (s : SlotStates cap κ C) : PMF (α × SlotStates cap κ C) :=
  Machine.closeEval ((hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).runFrom
    (liftHetMultiParty prog) s)

/-- Evaluating a pure program on all subroutine slots returns its value and leaves the slots
unchanged. -/
theorem runSlots_pure (a : α) (s : SlotStates cap κ C) :
    runSlots cap κ C (pure a) s = PMF.pure (a, s) :=
  Machine.closeEval_pure _

/-- `runSlots` distributes over monadic bind. -/
theorem runSlots_bind (prog : ProbOracleComp (MultiHComBCSubSpec n) α)
    (k : α → ProbOracleComp (MultiHComBCSubSpec n) β) (s : SlotStates cap κ C) :
    runSlots cap κ C (prog >>= k) s =
      (runSlots cap κ C prog s).bind fun y => runSlots cap κ C (k y.1) y.2 :=
  (congrArg (fun p => Machine.closeEval
    ((hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).runFrom p s))
      (liftHetMultiParty_bind prog k)).trans (Machine.closeEval_runFrom_bind _ _ _ _)

/-- An honest input to the broadcast slot is one step of `fMultiBCWord`. -/
theorem runSlots_broadcast {i : Fin n} (hi : i ∉ C) (sid : MultiBCSid n)
    (x : BroadcastInput (List Bool)) (bc : MultiBCState n) (hm : PairBanks n) :
    runSlots cap κ C (qMultiHComBC i sid x) (slots cap κ C bc hm) =
      PMF.pure ((bc.onInput i (sid, x)).1, slots cap κ C (bc.onInput i (sid, x)).2 hm) := by
  have hstep : Machine.closeEval (((corruptRouter C
      (multiHComBCSubFamily n cap 0 κ C)).handle (.inl (i, (sid, x)))).run bc) =
        PMF.pure (bc.onInput i (sid, x)) := by
    exact (closeEval_corruptRouter_inl C (multiHComBCSubFamily n cap 0 κ C) i (sid, x) bc).trans
      ((ite_eq_right hi).trans (Machine.closeEval_sample _))
  have hq := (congrArg Machine.closeEval (Machine.runFrom_query
    (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C) ⟨0, .inl (i, (sid, x))⟩
      (slots cap κ C bc hm))).trans ((Machine.closeEval_map _ _).trans
        (congrArg (PMF.map _) hstep))
  refine hq.trans ((PMF.pure_map _ _).trans (congrArg PMF.pure (Prod.ext rfl ?_)))
  exact Fin.update_cons_zero (α := fun j => (multiHComBCSubFamily n cap j κ C).State) bc hm _

private theorem runFrom_liftMultiHComPairs (prog : ProbOracleComp (MultiHComSubSpec n) α)
    (bc : MultiBCState n) (hm : PairBanks n) :
    (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).runFrom
        (liftHetMultiParty (liftMultiHComPairs prog)) (slots cap κ C bc hm) =
      (fun y => (y.1, slots cap κ C bc y.2)) <$>
        (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).runFrom
          (liftMultiParty prog) hm := by
  let R' := hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C
  let R := sessionRouter C fun e => multiHComPairSubsWord n cap e κ C
  induction prog using OracleComp.induction generalizing hm with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with k | ⟨e, i, x⟩
    · refine (Machine.runFrom_coin_bind R' k
        (fun a => liftHetMultiParty (liftMultiHComPairs (cont a)))
        (slots cap κ C bc hm)).trans (Eq.trans ?_ (congrArg (_ <$> ·)
          (Machine.runFrom_coin_bind R k (fun a => liftMultiParty (cont a)) hm).symm))
      exact (bind_congr fun a => ih a hm).trans (map_bind _ _ _).symm
    · let P := (corruptRouter C (multiHComPairSubsWord n cap e κ C)).handle (.inl (i, x))
      refine (Machine.runFrom_call_bind R' ⟨e.succ, .inl (i, x)⟩
        (fun a => liftHetMultiParty (liftMultiHComPairs (cont a))) (slots cap κ C bc hm)).trans
          (Eq.trans ?_ (congrArg (_ <$> ·) (Machine.runFrom_call_bind R ⟨e, .inl (i, x)⟩
            (fun a => liftMultiParty (cont a)) hm).symm))
      refine Eq.trans ?_ (map_bind _ _ _).symm
      change ((fun y => (y.1, Function.update (slots cap κ C bc hm) e.succ y.2)) <$>
          P.run (hm e) >>= fun y => R'.runFrom (liftHetMultiParty
            (liftMultiHComPairs (cont y.1))) y.2) =
        ((fun y => (y.1, Function.update hm e y.2)) <$> P.run (hm e) >>= fun y =>
          (fun y => (y.1, slots cap κ C bc y.2)) <$> R.runFrom (liftMultiParty (cont y.1)) y.2)
      refine (bind_map_left _ _ _).trans (Eq.trans ?_ (bind_map_left _ _ _).symm)
      refine bind_congr fun y => Eq.trans ?_ (ih y.1 (Function.update hm e y.2))
      exact congrArg (R'.runFrom _) (Fin.cons_update
        (α := fun j => (multiHComBCSubFamily n cap j κ C).State) bc hm e y.2).symm

/-- A lifted pairwise program runs on the pairwise slots exactly as on the pairwise sessions. -/
theorem runSlots_liftMultiHComPairs (prog : ProbOracleComp (MultiHComSubSpec n) α)
    (bc : MultiBCState n) (hm : PairBanks n) :
    runSlots cap κ C (liftMultiHComPairs prog) (slots cap κ C bc hm) =
      (runPairs cap κ C prog hm).map fun y => (y.1, slots cap κ C bc y.2) :=
  (congrArg Machine.closeEval (runFrom_liftMultiHComPairs cap κ C prog bc hm)).trans
    (Machine.closeEval_map _ _)

/-! ### Relay programs -/

/-- Distribution of a relay program calling the routed network of `multiHComWordProtocol n cap`. -/
@[expose] noncomputable def runRelay (prog : ProbOracleComp (RelaySpec n) α)
    (st : MultiHComHybridWordState n × PairBanks n) :
    PMF (α × (MultiHComHybridWordState n × PairBanks n)) :=
  Machine.closeEval ((corruptRouter C (multiHComWordProtocol n cap κ C)).runFrom
    (liftNet (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n) prog) st)

/-- Evaluating a pure relay program returns its value and leaves the protocol state unchanged. -/
theorem runRelay_pure (a : α) (st : MultiHComHybridWordState n × PairBanks n) :
    runRelay cap κ C (pure a) st = PMF.pure (a, st) :=
  Machine.closeEval_pure _

/-- `runRelay` distributes over monadic bind. -/
theorem runRelay_bind (prog : ProbOracleComp (RelaySpec n) α)
    (k : α → ProbOracleComp (RelaySpec n) β) (st : MultiHComHybridWordState n × PairBanks n) :
    runRelay cap κ C (prog >>= k) st =
      (runRelay cap κ C prog st).bind fun y => runRelay cap κ C (k y.1) y.2 :=
  Machine.closeEval_runFrom_liftRightProgram_bind _ _ _ _ _

/-- `runRelay` commutes with mapping the result. -/
theorem runRelay_map (f : α → β) (prog : ProbOracleComp (RelaySpec n) α)
    (st : MultiHComHybridWordState n × PairBanks n) :
    runRelay cap κ C (f <$> prog) st = (runRelay cap κ C prog st).map fun y => (f y.1, y.2) :=
  (congrArg (fun p => Machine.closeEval
    ((corruptRouter C (multiHComWordProtocol n cap κ C)).runFrom p st))
      (Machine.liftRightProgram_map _ f prog)).trans (Machine.closeEval_runFrom_map
        (corruptRouter C (multiHComWordProtocol n cap κ C)) f _ st)

private theorem closeEval_relayQuery (q : MultiHComCompNetQ n)
    (st : MultiHComHybridWordState n × PairBanks n) :
    runRelay cap κ C (queryNet (NetR := MultiHComRealR n) (.inr q)) st =
      (Machine.closeEval (((multiHComWordProtocol n cap κ C).handle (.inr q)).run st)).map
        fun y => (.inr y.1, y.2) :=
  ((congrArg (fun p => Machine.closeEval
    ((corruptRouter C (multiHComWordProtocol n cap κ C)).runFrom p st))
      (Machine.liftRightProgram_query _ _)).trans (congrArg Machine.closeEval
        (Machine.runFrom_query (corruptRouter C (multiHComWordProtocol n cap κ C))
          (.inr (.inr q)) st))).trans
            (closeEval_corruptRouter_inr_inr C (multiHComWordProtocol n cap κ C) q st)

/-- A scheduling query of the relay runs the shared-transcript handler. -/
theorem runRelay_outer (q : MultiHComNetQ n) (st : MultiHComHybridWordState n)
    (hm : PairBanks n) :
    runRelay cap κ C (relayCall (.outer q)) (st, hm) =
      (runPairs cap κ C (MultiHComProtocolWord.netHandleWord κ (cap κ) C q st) hm).map
        fun ((r, st'), hm') => (.inl r, (st', hm')) := by
  refine (runRelay_map cap κ C _ _ (st, hm)).trans ?_
  have hcall := closeEval_relayQuery cap κ C (.outer q) (st, hm)
  refine (congrArg (PMF.map _) hcall).trans ((PMF.map_comp _ _ _).trans ?_)
  have hrun := (Machine.closeEval_comp_handle (multiHybridWrap (multiHComHybridWord n cap κ C))
    (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C) (.inr (.outer q)) st hm).trans
      (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval
        ((sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).runFrom p hm))
          (multiHybridWrap_handle_inr_outer (multiHComHybridWord n cap κ C) q st)).trans
            (Machine.closeEval_runFrom_map
              (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C) _ _ hm)))
  refine (congrArg (PMF.map _) hrun).trans ?_
  refine (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans ?_)
  rfl

/-- One routed step of the pairwise session `e`. -/
@[expose] def pairStep (e : Fin (pairCount n)) (q : RoutedNetQ n HComInput HCom2Backdoor)
    (s : HCom2WordState) : RoutedNetR HComOutput (Option HComOutput) × HCom2WordState :=
  routedPure C (pairInput e) (fun bq s => s.stepBackdoor bq) q s

/-- One routed activation of the pairwise session `e` is deterministic. -/
theorem closeEval_pairStep (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) (s : HCom2WordState) :
    Machine.closeEval (((corruptRouter C (multiHComPairSubsWord n cap e κ C)).handle
      (.inr q)).run s) = PMF.pure (pairStep C e q s) := by
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [pairStep]
    rw [routedPure_inl]
    split_ifs with hi
    · refine (closeEval_corruptRouter_inr_inl_mem C (multiHComPairSubsWord n cap e κ C) hi x
        s).trans ?_
      exact (congrArg (PMF.map _) (closeEval_pairInput cap κ C e i x s)).trans (PMF.pure_map _ _)
    · exact closeEval_corruptRouter_inr_inl_notMem C (multiHComPairSubsWord n cap e κ C) hi x s
  · refine (closeEval_corruptRouter_inr_inr C (multiHComPairSubsWord n cap e κ C) bq s).trans ?_
    refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
    exact PMF.pure_map _ _

/-- A direct query of the relay to a pairwise session is one routed step of that session. -/
theorem runRelay_sub (e : Fin (pairCount n)) (q : RoutedNetQ n HComInput HCom2Backdoor)
    (st : MultiHComHybridWordState n) (hm : PairBanks n) :
    runRelay cap κ C (relayCall (.sub e q)) (st, hm) =
      PMF.pure (.inr (pairStep C e q (hm e)).1,
        (st, Function.update hm e (pairStep C e q (hm e)).2)) := by
  refine (runRelay_map cap κ C _ _ (st, hm)).trans ?_
  have hcall := closeEval_relayQuery cap κ C (.sub e q) (st, hm)
  refine (congrArg (PMF.map _) hcall).trans ((PMF.map_comp _ _ _).trans ?_)
  let R := sessionRouter C fun e => multiHComPairSubsWord n cap e κ C
  have hstep : Machine.closeEval (R.runFrom (ProbOracleComp.query ⟨e, .inr q⟩) hm) =
      PMF.pure ((pairStep C e q (hm e)).1, Function.update hm e (pairStep C e q (hm e)).2) :=
    (congrArg Machine.closeEval (Machine.runFrom_query R ⟨e, .inr q⟩ hm)).trans
      ((Machine.closeEval_map _ _).trans ((congrArg (PMF.map _)
        (closeEval_pairStep cap κ C e q (hm e))).trans (PMF.pure_map _ _)))
  have hrun := (Machine.closeEval_comp_handle (multiHybridWrap (multiHComHybridWord n cap κ C))
    R (.inr (.sub e q)) st hm).trans (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval
      (R.runFrom p hm)) (multiHybridWrap_handle_inr_sub (multiHComHybridWord n cap κ C) e q
        st)).trans ((Machine.closeEval_runFrom_map R _ _ hm).trans (congrArg (PMF.map _) hstep))))
  refine (congrArg (PMF.map _) hrun).trans ?_
  exact (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans (PMF.pure_map _ _))

end

end Cslib.Crypto.Protocols.UC.MultiHComBCRelay

end
