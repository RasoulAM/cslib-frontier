/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Liveness.SynodProtocol
import CslibFrontier.Foundations.Semantics.LTS.TransitionSpec

/-!
# Internal simulation from `synodQuorumProtocol` to `synodLts`

Internal refinement invariant used only by `SynodProtocolCohort`; never re-exported through
`Liveness`.

## Main definitions

* `Cslib.Distributed.Paxos.netToSynod`: projection from `NetState` to `SynodState`.

## Main results

* `Cslib.Distributed.Paxos.netToSynod_reach`: reachability simulation into `synodLts`.
-/

public section

namespace Cslib.Distributed.Paxos

open Cslib

/-- Projection from co-located `NetState` to `SynodState`. -/
@[expose] def netToSynod {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : NetState P (SynodNodeState P V) (Msg P P V) V) : SynodState P P P V where
  msgs := s.msgs.image Packet.body
  proposers p := (s.proc p).state.prop
  acceptors a := (s.proc a).state.acc
  learners l := (s.proc l).state.learn

/-- Body-projection identity for uniform all-node broadcast packets. -/
private lemma union_image_broadcastPairs {P M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (pkts : Finset (Packet P M)) (p : P) (m : M) :
    (pkts ∪ (Finset.univ.image fun q : P => (q, m)).image fun db => ⟨p, db.1, db.2⟩).image
        Packet.body =
      insert m (pkts.image Packet.body) := by
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  change pkts.image Packet.body ∪ Finset.univ.image (fun _ : P => m) = _
  rw [Finset.image_const ⟨p, Finset.mem_univ p⟩, Finset.union_comm, Finset.singleton_union]

/-- Body-projection identity for optional all-node broadcast packets. -/
private lemma union_image_opt_broadcast {P M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (pkts : Finset (Packet P M)) (p : P) (out? : Option M) :
    (pkts ∪ (out?.elim ∅ fun m => Finset.univ.image fun q : P => (q, m)).image
        fun db => ⟨p, db.1, db.2⟩).image Packet.body =
      out?.elim (pkts.image Packet.body) fun m => insert m (pkts.image Packet.body) := by
  cases out? with
  | none => simp only [Option.elim_none, Finset.image_empty, Finset.union_empty]
  | some m => exact union_image_broadcastPairs pkts p m

/-- Body-projection identity for optional singleton-destination outgoing packets. -/
private lemma union_image_opt_singleton {P M : Type*} [DecidableEq P] [DecidableEq M]
    (pkts : Finset (Packet P M)) (p q : P) (out? : Option M) :
    (pkts ∪ (out?.elim ∅ fun m => ({(q, m)} : Finset (P × M))).image
        fun db => ⟨p, db.1, db.2⟩).image Packet.body =
      out?.elim (pkts.image Packet.body) fun m => insert m (pkts.image Packet.body) := by
  cases out? with
  | none => simp only [Option.elim_none, Finset.image_empty, Finset.union_empty]
  | some m =>
    simp only [Option.elim_some, Finset.image_union, Finset.image_singleton, Finset.union_comm,
      Finset.singleton_union]

/-- Preserves `out = state.learn.learned` across non-learning `applyResult` updates. -/
private lemma out_preserved_of_nonlearn {P V : Type*} [DecidableEq P] [DecidableEq V]
    {s : NetState P (SynodNodeState P V) (Msg P P V) V}
    (hout : ∀ q, (s.proc q).out = (s.proc q).state.learn.learned)
    {dest : P} {nst : SynodNodeState P V} {out : Finset (P × Msg P P V)}
    (hl_eq : nst.learn.learned = (s.proc dest).state.learn.learned) :
    ∀ q, ((AsyncQuorumProtocol.applyResult dest
      { nextState := nst, outgoing := out, decideVal := none } s).proc q).out =
      ((AsyncQuorumProtocol.applyResult dest
        { nextState := nst, outgoing := out, decideVal := none }
          s).proc q).state.learn.learned := by
  intro q
  by_cases hqd : q = dest <;> simp only [AsyncQuorumProtocol.applyResult, hqd, ↓reduceIte, hl_eq]
  · cases h : (s.proc dest).out <;> simpa [h] using hout dest
  · exact hout q

/-- Pointwise `if`-update simplification when the updated value equals the prior value. -/
private lemma ite_self_field {P α : Type*} [DecidableEq P] (f : P → α) (dest : P) {val : α}
    (hval : val = f dest) :
    (fun x => if x = dest then val else f x) = f := by
  funext x
  by_cases h : x = dest <;> simp only [h, ↓reduceIte, hval]

/-- Commutation of `netToSynod` with `AsyncQuorumProtocol.applyResult`. -/
private lemma netToSynod_applyResult {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : NetState P (SynodNodeState P V) (Msg P P V) V)
    (dest : P) (res : StepResult P (SynodNodeState P V) (Msg P P V) V)
    (msgs' : Finset (Msg P P V))
    (hmsgs : (s.msgs ∪ res.outgoing.image fun db => ⟨dest, db.1, db.2⟩).image Packet.body =
      msgs') :
    netToSynod (AsyncQuorumProtocol.applyResult dest res s) =
      { msgs := msgs'
        proposers := fun x =>
          if x = dest then res.nextState.prop else (netToSynod s).proposers x
        acceptors := fun x =>
          if x = dest then res.nextState.acc else (netToSynod s).acceptors x
        learners := fun x =>
          if x = dest then res.nextState.learn else (netToSynod s).learners x } := by
  refine SynodState.ext hmsgs (funext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_) <;>
    (dsimp only [netToSynod, AsyncQuorumProtocol.applyResult];
      by_cases hxd : x = dest <;> simp only [hxd, ↓reduceIte])

/-- Projection and output invariance under `StepResult.noop`. -/
private lemma applyResult_noop_sim {P V : Type*} [DecidableEq P] [DecidableEq V]
    {s : NetState P (SynodNodeState P V) (Msg P P V) V}
    (hout : ∀ q, (s.proc q).out = (s.proc q).state.learn.learned) (dest : P) :
    let u := AsyncQuorumProtocol.applyResult dest (StepResult.noop (s.proc dest).state) s
    (∀ q, (u.proc q).out = (u.proc q).state.learn.learned) ∧
      netToSynod u = netToSynod s := by
  refine ⟨out_preserved_of_nonlearn hout rfl, ?_⟩
  exact (netToSynod_applyResult s dest (StepResult.noop _) (netToSynod s).msgs
    (by simp only [StepResult.noop, netToSynod, Finset.image_empty, Finset.union_empty])).trans
    (SynodState.ext rfl (ite_self_field _ dest rfl) (ite_self_field _ dest rfl)
      (ite_self_field _ dest rfl))

/-- Guarded receive-step simulation: when `cond` holds, `res` simulates `sact`; otherwise
`StepResult.noop` preserves both `out` and `netToSynod`. -/
private lemma netToSynod_recv_sim {P V : Type*} [LinearOrder P] [DecidableEq V]
    (qs : QuorumSystem P)
    (s : NetState P (SynodNodeState P V) (Msg P P V) V)
    (hout : ∀ q, (s.proc q).out = (s.proc q).state.learn.learned)
    (dest : P) (cond : Prop) [Decidable cond]
    (res : StepResult P (SynodNodeState P V) (Msg P P V) V)
    (sact : SynodAction P P P V)
    (hen : cond → synodEnabled (netToSynod s) sact)
    (hout' : ∀ q, ((AsyncQuorumProtocol.applyResult dest res s).proc q).out =
      ((AsyncQuorumProtocol.applyResult dest res s).proc q).state.learn.learned)
    (hstep : netToSynod (AsyncQuorumProtocol.applyResult dest res s) =
      synodStep qs (netToSynod s) sact) :
    let u := AsyncQuorumProtocol.applyResult dest
      (if cond then res else StepResult.noop (s.proc dest).state) s
    (∀ q, (u.proc q).out = (u.proc q).state.learn.learned) ∧
      Relation.ReflGen (synodLts qs).UnlabelledTr (netToSynod s) (netToSynod u) := by
  by_cases hc : cond
  · dsimp only []
    rw [ite_eq_left hc]
    exact ⟨hout', .single ⟨sact, ⟨hen hc, hstep⟩⟩⟩
  · dsimp only []
    rw [ite_eq_right hc]
    obtain ⟨ho, heq⟩ := applyResult_noop_sim hout dest
    exact ⟨ho, heq ▸ .refl⟩

/-- Single-step simulation from `synodQuorumProtocol` to `synodLts`. -/
private lemma netToSynod_step {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
    (qs : QuorumSystem P)
    {s s' : NetState P (SynodNodeState P V) (Msg P P V) V}
    {act : NetAction P ℕ (Msg P P V)}
    (htr : (synodQuorumProtocol qs).lts.Tr s act s')
    (hout : ∀ q, (s.proc q).out = (s.proc q).state.learn.learned) :
    (∀ q, (s'.proc q).out = (s'.proc q).state.learn.learned) ∧
      Relation.ReflGen (synodLts qs).UnlabelledTr (netToSynod s) (netToSynod s') := by
  cases act with
  | localStep p r =>
    obtain ⟨hen, rfl⟩ := htr
    refine ⟨out_preserved_of_nonlearn hout rfl, .single ⟨.prepare p r, ⟨hen, ?_⟩⟩⟩
    exact (netToSynod_applyResult s p _ _ (union_image_broadcastPairs s.msgs p _)).trans
      (SynodState.ext rfl rfl (ite_self_field _ p rfl) (ite_self_field _ p rfl))
  | deliver pkt =>
    obtain ⟨hpkt_mem, rfl⟩ := htr
    have hbody_mem : pkt.body ∈ (netToSynod s).msgs :=
      Finset.mem_image.mpr ⟨pkt, hpkt_mem, rfl⟩
    rcases pkt with ⟨src, dest, body⟩
    dsimp only [synodQuorumProtocol]
    cases body with
    | phase1a b =>
      refine netToSynod_recv_sim qs s hout dest _ _ (.recvPhase1a dest b)
        (fun h => ⟨h, hbody_mem⟩) (out_preserved_of_nonlearn hout rfl) ?_
      exact (netToSynod_applyResult s dest _ _
        (union_image_opt_singleton s.msgs dest b.proposer _)).trans
        (SynodState.ext rfl (ite_self_field _ dest rfl) rfl (ite_self_field _ dest rfl))
    | phase1b a b mv =>
      refine netToSynod_recv_sim qs s hout dest _ _ (.recvPhase1b dest a b mv)
        (fun h => ⟨h.1, hbody_mem⟩) (out_preserved_of_nonlearn hout rfl) ?_
      exact (netToSynod_applyResult s dest _ _ (union_image_opt_broadcast s.msgs dest _)).trans
        (SynodState.ext rfl rfl (ite_self_field _ dest rfl) (ite_self_field _ dest rfl))
    | phase2a b v =>
      refine netToSynod_recv_sim qs s hout dest _ _ (.recvPhase2a dest b v)
        (fun h => ⟨h, hbody_mem⟩) (out_preserved_of_nonlearn hout rfl) ?_
      exact (netToSynod_applyResult s dest _ _ (union_image_opt_broadcast s.msgs dest _)).trans
        (SynodState.ext rfl (ite_self_field _ dest rfl) rfl (ite_self_field _ dest rfl))
    | phase2b a b v =>
      refine netToSynod_recv_sim qs s hout dest _ _ (.recvPhase2b dest a b v)
        (fun h => ⟨h.1, hbody_mem⟩) (fun q => ?_) ?_
      · by_cases hqd : q = dest <;>
          simp only [AsyncQuorumProtocol.applyResult, hqd, ↓reduceIte, hout]
        cases h : (s.proc dest).state.learn.learned <;>
          simp [LearnerState.recvPhase2bStep, h]
      · exact (netToSynod_applyResult s dest _ (netToSynod s).msgs
          (by simp only [netToSynod, Finset.image_empty, Finset.union_empty])).trans
          (SynodState.ext rfl (ite_self_field _ dest rfl) (ite_self_field _ dest rfl) rfl)
  | stutter =>
    obtain rfl := htr
    exact ⟨hout, .refl⟩

/-- Reachability and output simulation from `synodQuorumProtocol` to `synodLts`. -/
lemma netToSynod_reach {P V : Type*} [Fintype P] [LinearOrder P] [DecidableEq V]
    (qs : QuorumSystem P) {inp : P → V}
    {s : NetState P (SynodNodeState P V) (Msg P P V) V}
    (hreach : (synodQuorumProtocol qs).Reachable inp s) :
    Reachable qs inp (netToSynod s) ∧
      ∀ q, (s.proc q).out = ((netToSynod s).learners q).learned := by
  have hR : LTS.RefinesUnder
      ⟨(· = (synodQuorumProtocol qs).start inp), (synodQuorumProtocol qs).lts⟩
      ⟨(· = initState inp), synodLts qs⟩
      (fun u => ∀ q, (u.proc q).out = (u.proc q).state.learn.learned) netToSynod :=
    { inv := ⟨fun _ h => h ▸ fun _ => rfl, fun _ _ _ htr hi => (netToSynod_step qs htr hi).1⟩
      init := fun _ h => h ▸ SynodState.ext
        (by simp [netToSynod, AsyncQuorumProtocol.start, initState]) rfl rfl rfl
      step := fun _ _ _ hi htr => (netToSynod_step qs htr hi).2 }
  obtain ⟨_, rfl, hr⟩ := hR.preserves_reachable ⟨_, rfl, hreach⟩
  exact ⟨hr, hR.inv.of_reachable ⟨_, rfl, hreach⟩⟩

end Cslib.Distributed.Paxos
