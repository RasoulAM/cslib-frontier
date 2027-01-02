/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Semantics
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Operation

/-!
# Randomized Multi-Round Reactive SFE: Effects of Activations

Original library plumbing (no cited theorem) classifying every activation of the real execution
(`reactiveRandProtocol n cfg wRand F`) and the ideal execution (`fReactiveRandSFE n cfg wRand F`
with `reactiveRandHonestSim n cfg wRand`) into one of four effects `ReactiveRandOp n`: a no-op, a
round submission carrying an honest (`none`) or corrupted (`some r`) tape share, a round poll, or a
backdoor query. Both executions induce the same effect (`ReactiveRandOp.ofQuery`) and reply wrapper
(`ReactiveRandOp.wrapReply`), isolating the multi-round tape-share coupling in `Coupling` and
`Simulation`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReactiveRandOp`, `Cslib.Crypto.Protocols.UC.ReactiveRandOp.ofQuery`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandOp.wrapReply`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandOp.realStep`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandOp.idealStep`: activation effects, reply wrapper, and real
  vs. ideal step laws.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_reactiveRand_real_handle`,
  `Cslib.Crypto.Protocols.UC.closeEval_reactiveRand_ideal_handle`: handler reduction for the real
  and ideal executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution model background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- Effect of one activation on `fReactiveSFE` / `fReactiveRandSFE`. A submission carries `none`
when an honest party draws its own random share, and `some r` when a corrupted party supplies it. -/
inductive ReactiveRandOp (n : ℕ) : Type
  /-- Inert activation leaving the state unchanged. -/
  | noop
  /-- Round submission by party `i` in round `r` with input `x` and optional adversary share. -/
  | submit (r : ℕ) (i : Fin n) (x : List Bool) (tape : Option (List Bool))
  /-- Round output poll by party `i` in round `r`. -/
  | poll (r : ℕ) (i : Fin n)
  /-- Backdoor query. -/
  | back (q : ReactiveSFEBackdoor n)

/-- Activation effect shared by the real execution of `reactiveRandProtocol` and the ideal
execution of `fReactiveRandSFE` with `reactiveRandHonestSim`. -/
@[expose] def ReactiveRandOp.ofQuery {n : ℕ} (Cset : Finset (Fin n)) (a b : ℕ) :
    (Fin n × ReactiveSFEInput) ⊕ ReactiveRandRealQ n → ReactiveRandOp n
  | .inl (i, .input r x) => if i ∈ Cset then .noop else .submit r i x none
  | .inl (i, .query r) => if i ∈ Cset then .noop else .poll r i
  | .inr (.inr (.inr (.inl (i, .input r y)))) =>
    if i ∈ Cset then if y.length = a + b then .submit r i (y.take a) (some (y.drop a)) else .noop
    else .noop
  | .inr (.inr (.inr (.inl (i, .query r)))) => if i ∈ Cset then .poll r i else .noop
  | .inr (.inr (.inr (.inr q))) => .back q
  | .inr _ => .noop

/-- Reply wrapper shared by both executions for any activation query `q`. -/
@[expose] def ReactiveRandOp.wrapReply {n : ℕ} :
    (q : (Fin n × ReactiveSFEInput) ⊕ ReactiveRandRealQ n) → ReactiveSFEIdealR n →
      protocolSpec n ReactiveSFEInput (SFEOutput (List Bool))
        (ReactiveRandRealQ n) (ReactiveRandRealR n) q
  | .inl _, r => r.elim _root_.id fun _ => none
  | .inr (.inl _), _ => .inl none
  | .inr (.inr (.inl ())), _ => .inr (.inl ())
  | .inr (.inr (.inr _)), r => .inr (.inr r)

/-- Step law induced on deterministic `ReactiveSFEState n` by `ReactiveRandOp`. -/
@[expose] noncomputable def ReactiveRandOp.realStep {n : ℕ} (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool) (b : ℕ) (op : ReactiveRandOp n)
    (s : ReactiveSFEState n) : PMF (ReactiveSFEIdealR n × ReactiveSFEState n) :=
  let cfgD := reactiveRandDetCfg cfg wRand
  let FD := reactiveRandDetF n cfg wRand F
  match op with
  | .noop => PMF.pure (.inl none, s)
  | .submit r i x t => (randSFETapeLaw b t).bind fun ri =>
      PMF.pure (.inl none, (s.onInput cfgD FD i (.input r (x ++ ri))).2)
  | .poll r i => PMF.pure (.inl (s.onInput cfgD FD i (.query r)).1, s)
  | .back q => PMF.pure (.inr (s.onBackdoor cfgD q).1, (s.onBackdoor cfgD q).2)

/-- Step law induced on randomized `ReactiveRandSFEState n` by `ReactiveRandOp`. -/
@[expose] noncomputable def ReactiveRandOp.idealStep {n : ℕ} (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (op : ReactiveRandOp n) (s : ReactiveRandSFEState n) :
    PMF (ReactiveSFEIdealR n × ReactiveRandSFEState n) :=
  match op with
  | .noop => PMF.pure (.inl none, s)
  | .submit r i x _ => (s.onInput cfg F i (.input r x)).eval.map fun y => (.inl none, y.2)
  | .poll r i => (s.onInput cfg F i (.query r)).eval.map fun y => (.inl y.1, y.2)
  | .back q => PMF.pure (.inr (s.onBackdoor cfg q).1, (s.onBackdoor cfg q).2)

section Handlers

variable {n : ℕ}

private theorem closeEval_rHybrid_party (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    {NQ NR : Type} (P : Machine OracleSpec.empty
      (protocolSpec n ReactiveSFEInput (SFEOutput (List Bool)) NQ NR))
    (i : Fin n) (x : ReactiveSFEInput) (u : PUnit) (s : P.State) :
    Machine.closeEval ((((hybridWrap (reactiveRandHybrid n wRand κ Cset)).comp P).handle
        (.inl (i, x))).run (u, s)) =
      (match x with
        | .query r => PMF.pure (ReactiveSFEInput.query r)
        | .input r v => (BitString.uniformList (wRand κ)).map fun t => .input r (v ++ t)).bind
          fun x' => (Machine.closeEval ((P.handle (.inl (i, x'))).run s)).map
            fun (y : Option (SFEOutput (List Bool)) × P.State) => (y.1, (u, y.2)) := by
  have hq (x' : ReactiveSFEInput) : Machine.closeEval (P.runFrom (liftParty
      ((fun o => (o, u)) <$> ProbOracleComp.query (spec := partySpec n _ _) (i, x'))) s) =
      (Machine.closeEval ((P.handle (.inl (i, x'))).run s)).map fun y => ((y.1, u), y.2) := by
    simp only [liftParty_map, liftParty_query, Machine.runFrom_map, Machine.runFrom_query,
      Machine.closeEval_map]
    rfl
  refine (Machine.closeEval_comp_handle (hybridWrap (reactiveRandHybrid n wRand κ Cset)) P _ u
    s).trans ?_
  cases x with
  | query r =>
    dsimp only
    rw [PMF.pure_bind]
    exact (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval (P.runFrom (liftParty p) s))
      ((StateT.run_lift _ _).trans (bind_pure_comp _ _))).trans (hq (.query r)))).trans
      (PMF.map_comp _ _ _)
  | input r v =>
    refine (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval (P.runFrom (liftParty p) s))
      ((StateT.run_lift _ _).trans ((bind_assoc _ _ _).trans
        (bind_congr fun _ => bind_pure_comp _ _)))).trans
      (closeEval_runFrom_liftParty_sample_bind P _ _ s))).trans ((PMF.map_bind _ _ _).trans ?_)
    rw [BitString.eval_uniformBits, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun _ =>
      (congrArg (PMF.map _) (hq _)).trans (PMF.map_comp _ _ _))

private theorem onInput_query_snd (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool)
    (i : Fin n) (r : ℕ) (s : ReactiveSFEState n) :
    (s.onInput cfg F i (.query r)).2 = s := by
  dsimp only [ReactiveSFEState.onInput]
  split_ifs <;> rfl

private theorem onInput_input_fst (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool)
    (i : Fin n) (r : ℕ) (v : List Bool) (s : ReactiveSFEState n) :
    (s.onInput cfg F i (.input r v)).1 = none := by
  dsimp only [ReactiveSFEState.onInput]
  split_ifs <;> rfl

private theorem closeEval_rHybrid_sub (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    {NQ NR : Type} (P : Machine OracleSpec.empty
      (protocolSpec n ReactiveSFEInput (SFEOutput (List Bool)) NQ NR))
    (q : NQ) (u : PUnit) (s : P.State) :
    Machine.closeEval ((((hybridWrap (reactiveRandHybrid n wRand κ Cset)).comp P).handle
        (.inr (.inr q))).run (u, s)) =
      (Machine.closeEval ((P.handle (.inr q)).run s)).map fun y => (.inr y.1, (u, y.2)) := by
  have hq : Machine.closeEval (P.runFrom ((fun a => ((Sum.inr a : Unit ⊕ NR), u)) <$>
      ProbOracleComp.query (spec := protocolSpec n _ _ NQ NR) (.inr q)) s) =
      (Machine.closeEval ((P.handle (.inr q)).run s)).map fun y => ((.inr y.1, u), y.2) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
    rfl
  exact (Machine.closeEval_comp_handle (hybridWrap (reactiveRandHybrid n wRand κ Cset)) P _ u
    s).trans ((congrArg (fun p => (Machine.closeEval (P.runFrom p s)).map _)
      (hybridWrap_handle_inr_inr (reactiveRandHybrid n wRand κ Cset) q u)).trans
      ((congrArg (PMF.map _) hq).trans (PMF.map_comp _ _ _)))

private theorem closeEval_rHybrid_real_party (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n)) (i : Fin n)
    (x : ReactiveSFEInput) (u : PUnit) (s : ReactiveSFEState n) :
    let Q := (fReactiveSFE n (reactiveRandDetCfg cfg wRand)
      (reactiveRandDetF n cfg wRand F)).toProtocol κ Cset
    Machine.closeEval ((((hybridWrap (reactiveRandHybrid n wRand κ Cset)).comp
        (corruptRouter Cset Q)).handle (.inl (i, x))).run (u, s)) =
      if i ∈ Cset then PMF.pure (none, (u, s))
      else (ReactiveRandOp.realStep cfg wRand F (wRand κ)
        (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) (.inl (i, x))) s).map
          fun y => (y.1.elim _root_.id fun _ => none, (u, y.2)) := by
  intro Q
  have hP (x' : ReactiveSFEInput) := closeEval_corruptRouter_inl Cset Q i x' s
  refine (closeEval_rHybrid_party wRand κ Cset (corruptRouter Cset Q) i x u s).trans ?_
  split_ifs with hi
  · exact (congrArg (PMF.bind _) (funext fun x' => (congrArg (PMF.map _)
      ((hP x').trans (ite_eq_left hi))).trans (PMF.pure_map _ _))).trans (PMF.bind_const _ _)
  · refine (congrArg (PMF.bind _) (funext fun x' => (congrArg (PMF.map _)
      ((hP x').trans ((ite_eq_right hi).trans (Machine.closeEval_sample _)))).trans
        (PMF.pure_map _ _))).trans ?_
    cases x <;> simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, ReactiveRandOp.realStep,
      randSFETapeLaw, Option.elim_none, PMF.map_bind, PMF.pure_bind, PMF.pure_map, PMF.bind_map,
      Function.comp_def, onInput_input_fst, onInput_query_snd] <;> rfl

/-- Every activation of the routed real protocol `reactiveRandProtocol` has the effect
`ReactiveRandOp.realStep` of `ReactiveRandOp.ofQuery`. -/
theorem closeEval_reactiveRand_real_handle (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n))
    (q : (Fin n × ReactiveSFEInput) ⊕ ReactiveRandRealQ n) (u : PUnit) (s : ReactiveSFEState n)
    (hsec : s.secParam = κ) :
    Machine.closeEval (((corruptRouter Cset (reactiveRandProtocol n cfg wRand F κ Cset)).handle
        q).run (u, s)) =
      (ReactiveRandOp.realStep cfg wRand F (wRand κ)
        (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q) s).map
          fun y => (ReactiveRandOp.wrapReply q y.1, (u, y.2)) := by
  let Q := (fReactiveSFE n (reactiveRandDetCfg cfg wRand)
    (reactiveRandDetF n cfg wRand F)).toProtocol κ Cset
  have hparty := closeEval_rHybrid_real_party cfg wRand F κ Cset
  have hnoop (q') (h : ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q' = .noop) :
      ((ReactiveRandOp.realStep cfg wRand F (wRand κ)
        (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q') s).map
          fun y => (ReactiveRandOp.wrapReply q' y.1, (u, y.2))) =
        PMF.pure (ReactiveRandOp.wrapReply q' (.inl none), (u, s)) := h ▸ PMF.pure_map _ _
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟨⟩⟩ | q))
  · refine (closeEval_corruptRouter_inl _ _ i x _).trans ?_
    split_ifs with hi
    · exact (hnoop (.inl (i, x)) (by cases x <;> exact ite_eq_left hi)).symm
    · exact (hparty i x u s).trans (ite_eq_right hi)
  · by_cases hi : i ∈ Cset
    · exact (closeEval_corruptRouter_inr_inl_mem _ _ hi x _).trans
        ((congrArg (PMF.map _) ((hparty i x u s).trans (ite_eq_left hi))).trans
          ((PMF.pure_map _ _).trans (hnoop (.inr (.inl (i, x))) rfl).symm))
    · exact (closeEval_corruptRouter_inr_inl_notMem _ _ hi x _).trans
        (hnoop (.inr (.inl (i, x))) rfl).symm
  · exact (closeEval_corruptRouter_inr_inr _ _ _ _).trans ((PMF.pure_map _ _).trans
      (hnoop (.inr (.inr (.inl ()))) rfl).symm)
  · refine (closeEval_corruptRouter_inr_inr _ _ _ _).trans
      ((congrArg (PMF.map _) (closeEval_rHybrid_sub wRand κ Cset
        (corruptRouter Cset Q) q u s)).trans ((PMF.map_comp _ _ _).trans ?_))
    rcases q with ⟨i, x⟩ | q
    · by_cases hi : i ∈ Cset
      · refine (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inl_mem Cset Q hi x s).trans
          ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (PMF.pure_map _ _)))).trans
          ((PMF.pure_map _ _).trans ?_)
        cases x with
        | query r =>
          simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, ReactiveRandOp.realStep, PMF.pure_map,
            onInput_query_snd]
          rfl
        | input r y =>
          by_cases hy : y.length = cfg.wIn κ + wRand κ
          · simp only [ReactiveRandOp.ofQuery, hi, hy, ReactiveRandOp.realStep, randSFETapeLaw,
              Option.elim_some, PMF.pure_bind, PMF.pure_map, List.take_append_drop,
              onInput_input_fst, ↓reduceIte]
            rfl
          · simp [ReactiveRandOp.ofQuery, hi, hy, ReactiveRandOp.realStep,
              ReactiveSFEState.onInput, reactiveRandDetCfg, hsec]
            rfl
      · exact (congrArg (PMF.map _) (closeEval_corruptRouter_inr_inl_notMem Cset Q hi x s)).trans
          ((PMF.pure_map _ _).trans (hnoop (.inr (.inr (.inr (.inl (i, x)))))
            (by cases x <;> exact ite_eq_right hi)).symm)
    · exact (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inr Cset Q q s).trans
        ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (PMF.pure_map _ _)))).trans
        ((PMF.pure_map _ _).trans (PMF.pure_map _ _).symm)

private theorem closeEval_rHonestSim_handle (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n)) (q : ReactiveRandRealQ n)
    (u : PUnit) (s : ReactiveRandSFEState n) :
    let π := (fReactiveRandSFE n cfg wRand F).toProtocol
    Machine.closeEval (((execMachine π (reactiveRandHonestSim n cfg wRand) κ Cset).handle
        (.inr q)).run (u, s)) =
      (Machine.closeEval (((corruptRouter Cset (π κ Cset)).handle
        (.inr (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) q))).run s)).map
          fun (y : ReactiveSFEIdealR n × ReactiveRandSFEState n) =>
            (reactiveRandSimReply q y.1, (u, y.2)) := by
  intro π
  let P := corruptRouter Cset (π κ Cset)
  have hq (q' : ReactiveSFEIdealQ n) (s' : P.State) :
      Machine.closeEval (P.runFrom (liftNet ((fun r => (reactiveRandSimReply q r, u)) <$>
        queryNet q')) s') = (Machine.closeEval ((P.handle (.inr q')).run s')).map
          fun y => ((reactiveRandSimReply q y.1, u), y.2) := by
    simp only [liftNet, queryNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
      Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
    rfl
  exact (congrArg Machine.closeEval (execMachine_handle_inr π (reactiveRandHonestSim n cfg wRand)
    κ Cset q (u, s))).trans ((Machine.closeEval_map _ _).trans
      ((congrArg (fun p => PMF.map _ (Machine.closeEval (P.runFrom (liftNet p) s)))
        (reactiveRandHonestSim_handle_run n cfg wRand κ Cset q u)).trans
          ((congrArg (PMF.map _) (hq _ s)).trans (PMF.map_comp _ _ _))))

private theorem closeEval_rHonestSim_party (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n)) (i : Fin n)
    (x : ReactiveSFEInput) (u : PUnit) (s : ReactiveRandSFEState n) :
    let π := (fReactiveRandSFE n cfg wRand F).toProtocol
    Machine.closeEval (((execMachine π (reactiveRandHonestSim n cfg wRand) κ Cset).handle
        (.inl (i, x))).run (u, s)) =
      (ReactiveRandOp.idealStep cfg F (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ)
        (.inl (i, x))) s).map fun y => (ReactiveRandOp.wrapReply (.inl (i, x)) y.1, (u, y.2)) := by
  intro π
  by_cases hi : i ∈ Cset
  · rw [execMachine_handle_inl_of_mem _ _ _ _ hi,
      show ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) (.inl (i, x)) = .noop by
        cases x <;> exact ite_eq_left hi, ReactiveRandOp.idealStep, PMF.pure_map]
    rfl
  · refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem π
      (reactiveRandHonestSim n cfg wRand) κ Cset hi x (u, s))).trans ((Machine.closeEval_map _
        _).trans ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_))
    cases x with
    | query r =>
      simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, ReactiveRandOp.idealStep, PMF.map_comp]
      rfl
    | input r v =>
      have hnone : (s.onInput cfg F i (.input r v)).eval.map (fun y => (none, y.2)) =
          (s.onInput cfg F i (.input r v)).eval := by
        dsimp only [ReactiveRandSFEState.onInput]
        split_ifs <;> simp [ProbComp.eval_map, PMF.map_comp]
        rfl
      simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, ReactiveRandOp.idealStep, PMF.map_comp]
      change PMF.map (fun p => (p.1, (u, p.2))) (s.onInput cfg F i (.input r v)).eval = _
      conv_lhs => rw [← hnone, PMF.map_comp]
      rfl

/-- Every activation of the ideal execution with `reactiveRandHonestSim` has the effect
`ReactiveRandOp.idealStep` of `ReactiveRandOp.ofQuery`. -/
theorem closeEval_reactiveRand_ideal_handle (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (Cset : Finset (Fin n))
    (q : (Fin n × ReactiveSFEInput) ⊕ ReactiveRandRealQ n) (u : PUnit)
    (s : ReactiveRandSFEState n) :
    let π := (fReactiveRandSFE n cfg wRand F).toProtocol
    Machine.closeEval (((execMachine π (reactiveRandHonestSim n cfg wRand) κ Cset).handle q).run
        (u, s)) =
      (ReactiveRandOp.idealStep cfg F (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q)
        s).map fun y => (ReactiveRandOp.wrapReply q y.1, (u, y.2)) := by
  intro π
  rcases q with ⟨i, x⟩ | q
  · exact closeEval_rHonestSim_party cfg wRand F κ Cset i x u s
  have hback (b : ReactiveSFEBackdoor n) :
      Machine.closeEval (((corruptRouter Cset (π κ Cset)).handle (.inr (.inr b))).run s) =
        PMF.pure (.inr (s.onBackdoor cfg b).1, (s.onBackdoor cfg b).2) :=
    (closeEval_corruptRouter_inr_inr Cset (π κ Cset) b s).trans
      ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (PMF.pure_map _ _))
  refine (closeEval_rHonestSim_handle cfg wRand F κ Cset q u s).trans ?_
  have hnoopR (q') (h : ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) (.inr q') = .noop) :
      (ReactiveRandOp.idealStep cfg F (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) (.inr q'))
        s).map (fun y => (ReactiveRandOp.wrapReply (.inr q') y.1, (u, y.2))) =
        PMF.pure (ReactiveRandOp.wrapReply (.inr q') (.inl none), (u, s)) := h ▸ PMF.pure_map _ _
  have hheq {q₁ q₂ : ReactiveSFEIdealQ n} (h : q₁ = q₂) :
      Machine.closeEval (((corruptRouter Cset (π κ Cset)).handle (.inr q₁)).run s) =
        Machine.closeEval (((corruptRouter Cset (π κ Cset)).handle (.inr q₂)).run s) := h ▸ rfl
  rcases q with ⟨i, x⟩ | (⟨⟨⟩⟩ | (⟨i, x⟩ | q))
  · exact (congrArg (PMF.map _) (hback (.query 0))).trans
      ((PMF.pure_map _ _).trans (hnoopR (.inl (i, x)) rfl).symm)
  · exact (congrArg (PMF.map _) (hback (.query 0))).trans
      ((PMF.pure_map _ _).trans (hnoopR (.inr (.inl ())) rfl).symm)
  · by_cases hi : i ∈ Cset
    · cases x with
      | query r =>
        exact (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inl_mem Cset (π κ Cset) hi
          (.query r) s).trans (congrArg (PMF.map _) (Machine.closeEval_sample _)))).trans
          ((PMF.map_comp _ _ _).trans (by
            simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, ReactiveRandOp.idealStep,
              PMF.map_comp]
            rfl))
      | input r y =>
        by_cases hy : y.length = cfg.wIn κ + wRand κ
        · exact (congrArg (PMF.map _) ((hheq (ite_eq_left hy)).trans
            ((closeEval_corruptRouter_inr_inl_mem Cset (π κ Cset) hi
              (.input r (y.take (cfg.wIn κ))) s).trans (congrArg (PMF.map _)
                (Machine.closeEval_sample _))))).trans ((PMF.map_comp _ _ _).trans (by
              simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, hy, ReactiveRandOp.idealStep,
                PMF.map_comp]
              rfl))
        · exact (congrArg (PMF.map _) ((hheq (ite_eq_right hy)).trans (hback (.query 0)))).trans
            ((PMF.pure_map _ _).trans (hnoopR (.inr (.inr (.inl (i, .input r y))))
              (by simp only [ReactiveRandOp.ofQuery, hi, ↓reduceIte, hy])).symm)
    · have hno : ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ)
          (.inr (.inr (.inr (.inl (i, x))))) = .noop := by cases x <;> exact ite_eq_right hi
      cases x with
      | query r =>
        exact (congrArg (PMF.map _) (closeEval_corruptRouter_inr_inl_notMem Cset (π κ Cset) hi
          (.query r) s)).trans ((PMF.pure_map _ _).trans (hnoopR _ hno).symm)
      | input r y =>
        by_cases hy : y.length = cfg.wIn κ + wRand κ
        · exact (congrArg (PMF.map _) ((hheq (ite_eq_left hy)).trans
            (closeEval_corruptRouter_inr_inl_notMem Cset (π κ Cset) hi _ s))).trans
            ((PMF.pure_map _ _).trans (hnoopR _ hno).symm)
        · exact (congrArg (PMF.map _) ((hheq (ite_eq_right hy)).trans (hback (.query 0)))).trans
            ((PMF.pure_map _ _).trans (hnoopR _ hno).symm)
  · exact (congrArg (PMF.map _) (hback q)).trans ((PMF.pure_map _ _).trans (by
      simp [ReactiveRandOp.ofQuery, ReactiveRandOp.idealStep, ReactiveRandOp.wrapReply,
        reactiveRandSimReply]))

end Handlers

end Cslib.Crypto.Protocols.UC

end
