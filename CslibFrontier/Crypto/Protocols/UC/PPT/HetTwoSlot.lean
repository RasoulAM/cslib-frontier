/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Second-Slot Simulator Lifting for Two-Slot Heterogeneous Composition

`PPT.HetSingleSlot` lifts a simulator for session `0` of a heterogeneous composition. This module
lifts a simulator `S` for session `1` of a two-session composition, by conjugating the session-`0`
lifting with the relay that exchanges the two session indices. The relay is stateless, so its
certificate comes from that of `dummyAdversary`, and `SteadyAdversaryAdmissible.compSim` combines
the three machines.

## Main definitions

* `Cslib.Crypto.Protocols.UC.relayAdversary`: the stateless adversary that translates each query and
  its reply.
* `Cslib.Crypto.Protocols.UC.twoSlotProto`: a two-session protocol family from its two protocols.
* `Cslib.Crypto.Protocols.UC.slot1Sim`: lifts a session-`1` simulator to the composed network.

## Main results

* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_relayAdversary`: a relay along a
  `WordInterface.PortMap` is `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.slot1Sim`: `slot1Sim` preserves
  `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_slot1_le`: replacing session `1` costs at
  most the advantage on that session.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_hetSessionHopEnv`: call budget of that environment at a
  fixed security parameter.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_congr`: sessions with the same execution law
  can be exchanged.

All statements are library infrastructure for this library's static-corruption, pull-based word-port
UC model, with no cited theorem and no claim about interactive Turing machine UC.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Stateless relays -/

section Relay

variable {n : ℕ} {Q R Q' R' : Type}

/-- The stateless adversary that answers a query `q` by querying `queryMap q` and translating the
reply with `replyBack q`. -/
@[expose] def relayAdversary (n : ℕ) (queryMap : Q → Q') (replyBack : Q → R' → R) :
    Adversary n Q R Q' R' := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q s =>
      (fun r => (replyBack q r, s)) <$> ProbOracleComp.query (spec := netSpec Q' R') (queryMap q) }

private theorem relayAdversary_runFrom {α : Type} (queryMap : Q → Q') (replyBack : Q → R' → R)
    (κ : ℕ) (C : Finset (Fin n)) (prog : ProbOracleComp (netSpec Q R) α)
    (s : (relayAdversary n queryMap replyBack κ C).State) :
    (relayAdversary n queryMap replyBack κ C).runFrom prog s =
      (fun a => (a, s)) <$> OracleComp.interpret
        (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec (netSpec Q' R'))
          (.inl k)) fun q => replyBack q <$> ProbOracleComp.query (spec := netSpec Q' R')
            (queryMap q)) prog := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, Machine.runFrom_call,
      OracleComp.interpret_bind, OracleComp.interpret_query, map_bind]
    rcases q with k | q
    · have hcoin : ProbOracleComp.sample (spec := netSpec Q' R') (ProbComp.unifFin k) =
          OracleComp.query (Sum.inl k) := by
        rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret]
        exact OracleComp.interpret_query _ _
      change (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s >>= _ =
        OracleComp.query (Sum.inl k) >>= _
      rw [StateT.run_lift, bind_assoc, hcoin]
      exact bind_congr fun a => (pure_bind _ _).trans (ih a)
    · change ((fun r => (replyBack q r, s)) <$> _) >>= _ = (replyBack q <$> _) >>= _
      rw [bind_map_left, bind_map_left]
      exact bind_congr fun r => ih (replyBack q r)

/-- A relay whose query and reply translations form a `WordInterface.PortMap` is
`SteadyAdversaryAdmissible`: it has one state, and its request is the translated query. -/
theorem steadyAdversaryAdmissible_relayAdversary {control : WordPort Q R} {net : WordPort Q' R'}
    (m : (WordInterface.net control).PortMap (WordInterface.net net)) :
    SteadyAdversaryAdmissible net control (relayAdversary n m.queryMap m.replyBack) := by
  obtain ⟨c⟩ := Adversary.isPPT_dummyAdversary n control
  obtain ⟨cR, eR, hR⟩ := m.replyMap_poly.polyBounded_length.exists_le
  let L (b : ℕ) : ℕ :=
    cR * (2 * (encFinite (WordInterface.net control).Channel ()).length + b + 2) ^ eR
  let shift (p : PPTParam n) : PPTParam n := ⟨p.secParam, L p.replyBound, p.corrupted⟩
  have hshift : ComputableInPolyTime shift (encPPTParam n) (encPPTParam n) := by
    unfold shift L
    realize_ppt
  have hstep := CertifiedStep.adapt (chOut := Unit) (g := fun p w => c.growth (shift p) w) c m
    shift hshift (fun _ => rfl) (fun _ => rfl)
    (fun p _ w => (hR ((), List.take p.replyBound w)).trans (Nat.mul_le_mul_left cR
      (Nat.pow_le_pow_left (by
        have := List.length_take_le p.replyBound w
        enc_len) eR))) () id .id' (fun _ _ => le_rfl)
  have hstep' : CertifiedStep c (WordInterface.net net) (fun p w => c.growth (shift p) w)
      (fun p ch w sw => wordHandle (relayAdversary n m.queryMap m.replyBack)
        (WordInterface.net net) (WordInterface.net control) c.codec p (ch, w) sw) :=
    hstep.congr fun p _ w sw => by
      refine congrArg (fun prog => _ <$> ProbOracleComp.lowerWith (WordInterface.net net)
        p.replyBound prog) (Eq.symm ?_)
      exact (congrArg m.adapt ((StateT.run_lift _ _).trans (bind_pure_comp _ _))).trans
        ((ProbOracleComp.simulate_map _ _ _).trans
          ((congrArg (_ <$> ·) (ProbOracleComp.simulate_query _ _)).trans (Functor.map_map _ _ _)))
  have hw := control.queryDecoder.computableInPolyTime.encoding_comp
  have hm := m.wordMap_poly
  let cert : PPTCertificate (relayAdversary n m.queryMap m.replyBack) (WordInterface.net net)
      (WordInterface.net control) :=
    { codec := c.codec
      init := c.init
      handle := hstep'.ppt
      normalize := c.normalize
      growth := fun p w => c.growth (shift p) w
      growth_poly := c.growth_poly.comp
        ((hshift.comp (.fst (encPPTParam n) encBits)).prod (.snd _ _)).polyBounded_length
      preserve := fun p req => hstep'.preserve p req.1 req.2 }
  refine ⟨cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
    fun _ w => (m.wordMap () (control.query (control.queryDecoder.decode w))).length + 1,
    by realize_ppt, fun _ w _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_⟩
  refine OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.query
    (cost := (WordInterface.net net).requestCost) (Sum.inr _)) (le_of_eq ?_)
  exact congrArg (List.length · + 1) (m.wordMap_request (control.queryDecoder.decode w)).symm

end Relay

/-! ### Exchanging the two session indices -/

section SlotSwap

variable {n : ℕ} {In Out NetQ NetR : Type} {Q R Q' R' : Fin 2 → Type}

/-- Send a query for session `j` to session `j.rev`, translating it with `f`. -/
@[expose] def swapSlotQuery (f : (j : Fin 2) → Q j → Q' j.rev) :
    RoutedNetQ n In (HetMultiNetQ 2 NetQ Q) → RoutedNetQ n In (HetMultiNetQ 2 NetQ Q')
  | .inl p => .inl p
  | .inr (.outer q) => .inr (.outer q)
  | .inr (.sub j q) => .inr (.sub j.rev (f j q))

/-- Return a reply of session `j` as a reply of session `j.rev`, translating it with `g`. -/
@[expose] def swapSlotReply (g : (j : Fin 2) → R' j → R j.rev) :
    RoutedNetR Out (NetR ⊕ ((j : Fin 2) × R' j)) → RoutedNetR Out (NetR ⊕ ((j : Fin 2) × R j))
  | .inl o => .inl o
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr ⟨j, r⟩) => .inr (.inr ⟨j.rev, g j r⟩)

private noncomputable def swapSlotWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then
    true :: true :: encProd (encFinite (Fin 2)) encBits
      (((Decoder.finite (Fin 2)).decode (undelimit w.tail.tail)).rev, dropDelimited w.tail.tail)
  else w

private theorem swapSlotWord_enc (j : Fin 2) (u : List Bool) :
    swapSlotWord (true :: true :: encProd (encFinite (Fin 2)) encBits (j, u)) =
      true :: true :: encProd (encFinite (Fin 2)) encBits (j.rev, u) := by
  simp only [swapSlotWord, List.headD_cons, List.tail_cons, Bool.and_self, ↓reduceIte,
    encProd_apply, encBits_apply, dropDelimited_delimit_append, undelimit_delimit_append,
    (Decoder.finite (Fin 2)).decode_enc]

private noncomputable def swapSlotPortMap (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) {port : (j : Fin 2) → WordPort (Q j) (R j)}
    {port' : (j : Fin 2) → WordPort (Q' j) (R' j)} (f : (j : Fin 2) → Q j → Q' j.rev)
    (g : (j : Fin 2) → R' j → R j.rev)
    (hf : ∀ j q, (port' j.rev).query (f j q) = (port j).query q)
    (hg : ∀ j w, (port j.rev).replyDecoder.decode w = g j ((port' j).replyDecoder.decode w)) :
    (WordInterface.net (party.sum (net.hetMultiNet port))).PortMap
      (WordInterface.net (party.sum (net.hetMultiNet port'))) where
  queryMap := swapSlotQuery f
  replyBack _ := swapSlotReply g
  channelMap _ := ()
  wordMap _ := swapSlotWord
  replyMap _ := swapSlotWord
  channelMap_channel _ := rfl
  wordMap_request q := by
    rcases q with p | q | ⟨j, q⟩
    · rfl
    · rfl
    · refine (swapSlotWord_enc j _).trans ?_
      rw [← hf j q]
      rfl
  decodeReply_replyMap _ w := by
    change (party.sum (net.hetMultiNet port)).replyDecoder.decode (swapSlotWord w) =
      swapSlotReply g ((party.sum (net.hetMultiNet port')).replyDecoder.decode w)
    rw [decodeReply_sum_hetMultiNet, decodeReply_sum_hetMultiNet]
    by_cases h : (w.headD false && w.tail.headD false) = true
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      rw [show swapSlotWord w = _ from ite_eq_left h, h1, h2]
      simp only [↓reduceIte, List.headD_cons, List.tail_cons, encProd_apply, encBits_apply,
        dropDelimited_delimit_append]
      have hdec (j : Fin 2) (u : List Bool) : (Decoder.finite (Fin (1 + 1))).decode
          (undelimit (delimit (encFinite (Fin 2) j) ++ u)) = j := by
        rw [undelimit_delimit_append]
        exact (Decoder.finite (Fin 2)).decode_enc j
      rw [hdec, hg]
      rfl
    · rw [show swapSlotWord w = w from ite_eq_right h]
      cases h1 : w.headD false <;> cases h2 : w.tail.headD false <;>
        simp_all only [Bool.and_true, Bool.false_eq_true, not_true_eq_false, ↓reduceIte,
          swapSlotReply]
  wordMap_poly := by
    unfold swapSlotWord
    realize_ppt
  replyMap_poly := by
    unfold swapSlotWord
    realize_ppt

end SlotSwap

/-! ### Lifting a session-`1` simulator -/

section Slot1Sim

variable {n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ₂ NR₂ : Fin 2 → Type} {NQ₁ NR₁ : Type}

/-- The two-session protocol family with `π₀` at session `0` and `π₁` at session `1`. -/
@[expose] def twoSlotProto {NQ₀ NR₀ : Type} (π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₀ NR₀)
    (π₁ : Protocol n (SubIn 1) (SubOut 1) NQ₁ NR₁) :
    (j : Fin 2) → Protocol n (SubIn j) (SubOut j)
      (Fin.cases (motive := fun _ => Type) NQ₀ (fun _ : Fin 1 => NQ₁) j)
      (Fin.cases (motive := fun _ => Type) NR₀ (fun _ : Fin 1 => NR₁) j) :=
  singleSlotProto (m := 1) (TailNQ := fun _ => NQ₁) (TailNR := fun _ => NR₁) π₀ fun | 0 => π₁

/-- Lift a simulator `S` for session `1` to the composed two-session network, forwarding all other
traffic: `singleSlotSim` between two relays that exchange the session indices. -/
@[expose] def slot1Sim (In Out NetQ NetR : Type)
    (S : Adversary n (RoutedNetQ n (SubIn 1) NQ₁) (RoutedNetR (SubOut 1) NR₁)
      (RoutedNetQ n (SubIn 1) (NQ₂ 1)) (RoutedNetR (SubOut 1) (NR₂ 1))) :
    ExecAdversary n In Out
      (HetMultiNetQ 2 NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((i : Fin 2) × RoutedNetR (SubOut i) (NR₂ i)))
      (RoutedNetQ n In (HetMultiNetQ 2 NetQ fun j => RoutedNetQ n (SubIn j)
        (Fin.cases (motive := fun _ => Type) (NQ₂ 0) (fun _ : Fin 1 => NQ₁) j)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin 2) × RoutedNetR (SubOut i)
        (Fin.cases (motive := fun _ => Type) (NR₂ 0) (fun _ : Fin 1 => NR₁) i)))) :=
  compSim
    (compSim
      (relayAdversary n
        (swapSlotQuery fun | 0 => fun q => q | 1 => fun q => q)
        (fun _ => swapSlotReply fun | 0 => fun r => r | 1 => fun r => r))
      (singleSlotSim (m := 1) (SubIn := fun j => SubIn j.rev) (SubOut := fun j => SubOut j.rev)
        (TailNQ := fun _ => NQ₂ 0) (TailNR := fun _ => NR₂ 0) In Out NetQ NetR S))
    (relayAdversary n
      (swapSlotQuery fun | 0 => fun q => q | 1 => fun q => q)
      (fun _ => swapSlotReply fun | 0 => fun r => r | 1 => fun r => r))

/-- `slot1Sim` preserves `SteadyAdversaryAdmissible`. -/
theorem SteadyAdversaryAdmissible.slot1Sim
    {S : Adversary n (RoutedNetQ n (SubIn 1) NQ₁) (RoutedNetR (SubOut 1) NR₁)
      (RoutedNetQ n (SubIn 1) (NQ₂ 1)) (RoutedNetR (SubOut 1) (NR₂ 1))}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin 2) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁ : WordPort NQ₁ NR₁) (back₂ : (j : Fin 2) → WordPort (NQ₂ j) (NR₂ j))
    (hS : SteadyAdversaryAdmissible ((subParty 1).sum (back₂ 1)) ((subParty 1).sum back₁) S) :
    SteadyAdversaryAdmissible (party.sum (net.hetMultiNet fun j => (subParty j).sum (back₂ j)))
      (party.sum (net.hetMultiNet fun j => (subParty j).sum
        (singleSlotPort (back₂ 0) (fun _ : Fin 1 => back₁) j)))
      (UC.slot1Sim In Out NetQ NetR S) := by
  have hS' := hS.singleSlotSim (m := 1) (SubIn := fun j => SubIn j.rev)
    (SubOut := fun j => SubOut j.rev) party net (fun j => subParty j.rev) back₁ (back₂ 1)
    (fun _ => back₂ 0)
  refine SteadyAdversaryAdmissible.compSim (steadyAdversaryAdmissible_relayAdversary
    (swapSlotPortMap party net _ _ ?_ ?_)) (hS'.compSim (steadyAdversaryAdmissible_relayAdversary
      (swapSlotPortMap party net _ _ ?_ ?_)))
  all_goals exact fun | 0, _ => rfl | 1, _ => rfl

/-- The simulator family that keeps session `0` and simulates session `1` with `S`. -/
@[expose] def slot1SimFamily
    (S : Adversary n (RoutedNetQ n (SubIn 1) NQ₁) (RoutedNetR (SubOut 1) NR₁)
      (RoutedNetQ n (SubIn 1) (NQ₂ 1)) (RoutedNetR (SubOut 1) (NR₂ 1))) :
    (j : Fin 2) → Adversary n
      (RoutedNetQ n (SubIn j)
        (Fin.cases (motive := fun _ => Type) (NQ₂ 0) (fun _ : Fin 1 => NQ₁) j))
      (RoutedNetR (SubOut j)
        (Fin.cases (motive := fun _ => Type) (NR₂ 0) (fun _ : Fin 1 => NR₁) j))
      (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))
  | 0 => dummyAdversary n _ _
  | 1 => S

private theorem compSim_relayAdversary_handle {QA RA QB RB QC RC QD RD : Type}
    (qIn : QC → QD) (rIn : QC → RD → RC) (qOut : QA → QB) (rOut : QA → RB → RA)
    (M : Adversary n QB RB QC RC) (κ : ℕ) (C : Finset (Fin n)) (q : QA)
    (s : (compSim (compSim (relayAdversary n qIn rIn) M) (relayAdversary n qOut rOut) κ C).State) :
    ((compSim (compSim (relayAdversary n qIn rIn) M) (relayAdversary n qOut rOut) κ C).handle q).run
        s = (fun x => (rOut q x.1, s.1, x.2, s.2.2)) <$> OracleComp.interpret
          (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec (netSpec QD RD))
            (.inl k)) fun q => rIn q <$> ProbOracleComp.query (spec := netSpec QD RD) (qIn q))
          (((M κ C).handle (qOut q)).run s.2.1) := by
  rcases s with ⟨s₁, s₂, s₃⟩
  change Equiv.prodAssoc _ _ _ <$> ((M κ C).comp (relayAdversary n qIn rIn κ C)).runFrom
    ((fun r => (rOut q r, s₁)) <$> ProbOracleComp.query (qOut q)) (s₂, s₃) = _
  refine (congrArg (_ <$> ·) ((Machine.runFrom_map _ _ _ _).trans
    (congrArg (_ <$> ·) (Machine.runFrom_query _ _ _)))).trans ?_
  refine (congrArg (fun prog => _ <$> _ <$> Equiv.prodAssoc _ _ _ <$> prog)
    (relayAdversary_runFrom qIn rIn κ C (((M κ C).handle (qOut q)).run s₂) s₃)).trans ?_
  refine ((congrArg (_ <$> ·) ((congrArg (_ <$> ·) (Functor.map_map _ _ _)).trans
    (Functor.map_map _ _ _))).trans (Functor.map_map _ _ _))

private theorem pi_two {ι : Type} {spec : OracleSpec ι} {α : Fin 2 → Type}
    (p : (j : Fin 2) → OracleComp spec (α j)) :
    OracleComp.pi p = p 0 >>= fun a => p 1 >>= fun b =>
      pure (Fin.cases a (Fin.cases b fun i => i.elim0)) := by
  rw [OracleComp.pi_succ]
  refine bind_congr fun a => ?_
  rw [OracleComp.pi_succ, map_bind]
  refine bind_congr fun b => ?_
  rw [OracleComp.pi_zero, map_pure, map_pure]
  exact congrArg pure (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

/-- Interpreting a single translated query. -/
private theorem interpret_map_query_map {QB RB QD RD α β : Type} (h : QB → QD) (k : QB → RD → RB)
    (F : α → β) (G : RB → α) (q : QB) :
    F <$> OracleComp.interpret (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec (netSpec QD RD)) (.inl k))
        fun q => k q <$> ProbOracleComp.query (spec := netSpec QD RD) (h q))
        (G <$> ProbOracleComp.query (spec := netSpec QB RB) q) =
      (fun r => F (G (k q r))) <$> ProbOracleComp.query (spec := netSpec QD RD) (h q) := by
  rw [OracleComp.interpret_map, ProbOracleComp.interpret_query, Functor.map_map, Functor.map_map]

/-- Running any protocol against `slot1Sim S` is running it against the parallel simulator that
keeps session `0` and simulates session `1` with `S`. -/
theorem exec_slot1Sim_eq
    (P : Protocol n In Out (HetMultiNetQ 2 NetQ fun j => RoutedNetQ n (SubIn j) (NQ₂ j))
      (NetR ⊕ ((i : Fin 2) × RoutedNetR (SubOut i) (NR₂ i))))
    (S : Adversary n (RoutedNetQ n (SubIn 1) NQ₁) (RoutedNetR (SubOut 1) NR₁)
      (RoutedNetQ n (SubIn 1) (NQ₂ 1)) (RoutedNetR (SubOut 1) (NR₂ 1)))
    (C : Finset (Fin n)) (Z) (κ : ℕ) (z : List Bool) :
    exec P (slot1Sim In Out NetQ NetR S) C Z κ z =
      exec P (hetMultiHybridSim (slot1SimFamily S)) C Z κ z := by
  simp only [exec, execMachine, Machine.run_comp]
  refine (congrArg (corruptRouter C (P κ C)).run ?_).symm
  rw [hetMultiHybridSim_apply]
  apply link_liftAdversary_eq_of_map_state
  refine ⟨fun s => fun | 0 => PUnit.unit | 1 => s.2.1, ?_, fun q s => ?_⟩
  · refine (pi_two fun j => (slot1SimFamily S j κ C).init).trans ?_
    change (pure PUnit.unit >>= fun _ => (S κ C).init >>= fun _ => _) =
      _ <$> ((pure PUnit.unit >>= fun u => (S κ C).init >>= fun s => pure (s, u)) >>= fun t =>
        pure PUnit.unit >>= fun u => pure (u, t))
    simp only [pure_bind, bind_assoc]
    exact Eq.trans (bind_congr fun s => (congrArg pure (funext (Fin.cases rfl
      (Fin.cases rfl fun i => i.elim0)))).trans (map_pure _ _).symm) (map_bind _ _ _).symm
  · refine Eq.trans ?_ (congrArg (Prod.map _root_.id _ <$> ·)
      (compSim_relayAdversary_handle _ _ _ _ _ κ C q s)).symm
    refine Eq.trans ?_ (Functor.map_map _ _ _).symm
    rcases q with p | q | ⟨j, q⟩
    · refine ((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans ((Functor.map_map _ _ _).trans
        (Eq.trans ?_ (interpret_map_query_map _ _ _ _ _).symm))
      exact congrArg (· <$> _) (funext fun r => by rcases r with _ | _ | ⟨_, _⟩ <;> rfl)
    · refine ((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans ((Functor.map_map _ _ _).trans
        (Eq.trans ?_ (interpret_map_query_map _ _ _ _ _).symm))
      exact congrArg (· <$> _) (funext fun r => by rcases r with _ | _ | ⟨_, _⟩ <;> rfl)
    · match j, q with
      | 0, q =>
        refine (OracleComp.interpret_map _ _ _).trans ((congrArg (_ <$> OracleComp.interpret _ ·)
          ((StateT.run_lift _ _).trans (bind_pure_comp _ _))).trans
            ((interpret_map_query_map _ _ _ _ _).trans
              (Eq.trans ?_ (interpret_map_query_map _ _ _ _ _).symm)))
        refine congrArg (· <$> _) (funext fun r => Prod.ext ?_ ?_)
        · rcases r with _ | _ | ⟨i, r⟩
          · rfl
          · rfl
          · match i, r with
            | 0, r => rfl
            | 1, r => rfl
        · exact Function.update_eq_self 0 _
      | 1, q =>
        refine (OracleComp.interpret_map _ _ _).trans ?_
        refine Eq.trans ?_ (congrArg (_ <$> ·) ((OracleComp.interpret_interpret _ _ _).trans
          (OracleComp.interpret_map _ _ _))).symm
        refine Eq.trans ?_ (Functor.map_map _ _ _).symm
        refine congr (congrArg Functor.map (funext fun x => Prod.ext rfl ?_)) ?_
        · exact funext fun | 0 => rfl | 1 => rfl
        · refine congrArg (OracleComp.interpret · _) (funext fun q' => ?_)
          rcases q' with k | q'
          · exact (OracleComp.interpret_query _ _).symm
          · refine Eq.trans ?_ ((OracleComp.interpret_map _ _ _).trans
              (congrArg (_ <$> ·) (ProbOracleComp.interpret_query _ _ _))).symm
            refine Eq.trans ?_ (Functor.map_map _ _ _).symm
            refine congrArg (· <$> _) (funext fun r => ?_)
            rcases r with _ | _ | ⟨i, r⟩
            · rfl
            · rfl
            · match i, r with
              | 0, r => rfl
              | 1, r => rfl

/-- Replacing session `1` (`φ 1 ⇝ π₁`) of a two-session composition costs at most the advantage on
that session against the environment that runs the rest of the composition. -/
theorem advantage_composeHetFamily_slot1_le
    (ρ : HetMultiHybridProtocol 2 n In Out NetQ NetR SubIn SubOut)
    (π₁ : Protocol n (SubIn 1) (SubOut 1) NQ₁ NR₁)
    (φ : (j : Fin 2) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : Adversary n (RoutedNetQ n (SubIn 1) NQ₁) (RoutedNetR (SubOut 1) NR₁)
      (RoutedNetQ n (SubIn 1) (NQ₂ 1)) (RoutedNetR (SubOut 1) (NR₂ 1)))
    (C : Finset (Fin n)) (Z) (κ : ℕ) (z : List Bool) :
    advantage (composeHetFamily ρ (twoSlotProto (φ 0) π₁))
        (composeHetFamily ρ φ) (dummyAdversary n _ _) (slot1Sim In Out NetQ NetR S) C Z κ z ≤
      advantage π₁ (φ 1) (dummyAdversary n _ _) S C
        (hetSessionHopEnv C ρ (twoSlotProto (φ 0) π₁) φ (slot1SimFamily S) Z 1)
        κ z := by
  rw [advantage, exec_slot1Sim_eq]
  refine (advantage_composeHetFamily_le_sum ρ _ φ (slot1SimFamily S) C Z κ z).trans_eq ?_
  rw [Fin.sum_univ_two]
  exact (congrArg (· + _) (Game.advantage_self _)).trans (zero_add _)

end Slot1Sim

/-! ### Session-wise equality and query budgets -/

section Compose

variable {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}

/-- Replacing every session of a heterogeneous composition by a protocol with the same execution law
against `dummyAdversary` leaves the execution law of the composition unchanged. -/
theorem eval_exec_composeHetFamily_congr {AdvQ AdvR : Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    {σ σ' : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)} {κ : ℕ}
    {C : Finset (Fin n)} (h : ∀ j D, (exec (σ j) (dummyAdversary n _ _) C D κ []).eval =
      (exec (σ' j) (dummyAdversary n _ _) C D κ []).eval)
    (A : ExecAdversary n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))) AdvQ AdvR)
    (Z : Environment n In Out AdvQ AdvR) (z : List Bool) :
    (exec (composeHetFamily ρ σ) A C Z κ z).eval =
      (exec (composeHetFamily ρ σ') A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (composeHetFamily ρ σ), exec_eq_exec_dummy (composeHetFamily ρ σ'),
    exec_composeHetFamily_dummy, exec_composeHetFamily_dummy]
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
    ((SSP.advantage_parFinDep_le_sum _ _ _).trans_eq
      (Finset.sum_eq_zero fun j _ => Game.advantage_eq_zero_iff.mpr ?_)))
  have he := h j fun _ _ => SSP.hybridDistinguisherDep (fun j => corruptRouter C (σ j κ C))
    (fun j => corruptRouter C (σ' j κ C)) (absorbHetMultiHybrid C ρ (absorbAdversary C A Z) κ z) j
  rwa [exec_dummyAdversary, exec_dummyAdversary] at he

/-- Call budget of the hop environment at a fixed security parameter and auxiliary input, where only
`Z κ z` is bounded rather than the whole family `Z`. -/
theorem isQueryBounded_hetSessionHopEnv {NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {C : Finset (Fin n)}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pρ pπ pφ pD : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ) (hS : ∀ j, (S j).PolyBounded pD) {Z} {κ q : ℕ}
    {z : List Bool} (hq : OracleComp.IsQueryBounded (Z κ z) q) (j : Fin m) :
    OracleComp.IsQueryBounded (hetSessionHopEnv C ρ π φ S Z j κ z)
      ((sessionHopPoly m (Polynomial.C q) pρ pπ pφ pD).eval κ) := by
  have h := hetSessionHopEnv_polyBounded (Z := fun _ _ => Z κ z) C hρ hπ hφ hS
    (fun _ _ => by rwa [Polynomial.eval_C]) j κ z
  rw [hetSessionHopEnv_apply] at h ⊢
  exact h

end Compose

end Cslib.Crypto.Protocols.UC

end
