/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Hybrid

/-!
# Randomized SFE from Deterministic SFE: Effects of Activations

An activation of the coin-sharing protocol passes through two corruption routers, the protocol, and
the deterministic functionality. An activation of the ideal execution passes through a router, the
simulator, and the randomized functionality. This file shows that every activation has one of four
effects on the functionality, `RandSFEOp`: none, a submission, a poll, or a backdoor activation. The
effect is the same in both executions (`RandSFEOp.ofQuery`), and so is the way its reply is returned
(`RandSFEOp.wrapReply`). The comparison of the two executions in the `Coupling` module then deals
with these effects only.

This is original library plumbing; no cited theorem is formalized.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RandSFEOp`, `Cslib.Crypto.Protocols.UC.RandSFEOp.Reply`: effects and
  their replies.
* `Cslib.Crypto.Protocols.UC.RandSFEOp.ofSubroutineInput`,
  `Cslib.Crypto.Protocols.UC.RandSFEOp.ofQuery`, `Cslib.Crypto.Protocols.UC.RandSFEOp.wrapReply`:
  the effect of an activation and its reply.
* `Cslib.Crypto.Protocols.UC.randSFETapeLaw`, `Cslib.Crypto.Protocols.UC.RandSFEOp.realStep`,
  `Cslib.Crypto.Protocols.UC.RandSFEOp.idealStep`: effects on the deterministic and on the
  randomized functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_randSFE_real_handle`,
  `Cslib.Crypto.Protocols.UC.closeEval_randSFE_ideal_handle`: every activation of the real and of
  the ideal execution has the effect `RandSFEOp.ofQuery`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background on the execution model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- The effect of an activation on the functionality. A submission carries the share of the tape
if a corrupted party chose it, and `none` if an honest party draws it. -/
inductive RandSFEOp (n : ℕ) : Type
  | noop
  | submit (i : Fin n) (x : List Bool) (tape : Option (List Bool))
  | poll (i : Fin n)
  | back (q : SFEBackdoor n)

open RandSFEOp

/-- Reply of an effect, before it is wrapped for the port that caused it. -/
abbrev RandSFEOp.Reply (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)

/-- Effect of a corrupted party's input to the subroutine. -/
@[expose] def RandSFEOp.ofSubroutineInput {n : ℕ} (a b : ℕ) (i : Fin n) :
    SFEInput (List Bool) → RandSFEOp n
  | .input y => if y.length = a + b then .submit i (y.take a) (some (y.drop a)) else .noop
  | .query => .poll i

/-- Effect of an activation of the composed protocol, for input width `a` and tape width
`b`. -/
@[expose] def RandSFEOp.ofQuery {n : ℕ} (Cset : Finset (Fin n)) (a b : ℕ) :
    (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n → RandSFEOp n
  | .inl (i, .input x) => if i ∈ Cset then .noop else .submit i x none
  | .inl (i, .query) => if i ∈ Cset then .noop else .poll i
  | .inr (.inr (.inr (.inl (i, x)))) => if i ∈ Cset then ofSubroutineInput a b i x else .noop
  | .inr (.inr (.inr (.inr q))) => .back q
  | .inr _ => .noop

/-- Reply of an activation, given the reply of its effect. -/
@[expose] def RandSFEOp.wrapReply {n : ℕ} :
    (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n) → Reply n →
      protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) (RandSFERealQ n)
        (RandSFERealR n) q
  | .inl _, r => r.elim _root_.id fun _ => none
  | .inr (.inl _), _ => .inl none
  | .inr (.inr (.inl ())), _ => .inr (.inl ())
  | .inr (.inr (.inr _)), r => .inr (.inr r)

/-- Distribution of the share in a submission. -/
@[expose] noncomputable def randSFETapeLaw (b : ℕ) (tape : Option (List Bool)) : PMF (List Bool) :=
  tape.elim (BitString.uniformList b) PMF.pure

/-- An effect on the real functionality with deterministic activations `inp` and `bk`. -/
@[expose] noncomputable def RandSFEOp.realStep {n : ℕ} {S : Type}
    (inp : Fin n → SFEInput (List Bool) → S → Option (SFEOutput (List Bool)) × S)
    (bk : SFEBackdoor n → S → SFEBackdoorReply n × S) (b : ℕ) (op : RandSFEOp n) (s : S) :
    PMF (Reply n × S) :=
  match op with
  | .noop => PMF.pure (.inl none, s)
  | .submit i x t => (randSFETapeLaw b t).bind fun r =>
      PMF.pure (.inl none, (inp i (.input (x ++ r)) s).2)
  | .poll i => PMF.pure (.inl (inp i .query s).1, (inp i .query s).2)
  | .back q => PMF.pure (.inr (bk q s).1, (bk q s).2)

/-- An effect on the ideal functionality with activations `inp` and `bk`; the share is
ignored. -/
@[expose] noncomputable def RandSFEOp.idealStep {n : ℕ} {S : Type}
    (inp : Fin n → SFEInput (List Bool) → S → PMF (Option (SFEOutput (List Bool)) × S))
    (bk : SFEBackdoor n → S → SFEBackdoorReply n × S) (op : RandSFEOp n) (s : S) :
    PMF (Reply n × S) :=
  match op with
  | .noop => PMF.pure (.inl none, s)
  | .submit i x _ => (inp i (.input x) s).map fun y => (.inl none, y.2)
  | .poll i => (inp i .query s).map fun y => (.inl y.1, y.2)
  | .back q => PMF.pure (.inr (bk q s).1, (bk q s).2)

section Handlers

variable {n : ℕ} {NQ NR : Type}

/-- A party activation of the coin-sharing protocol draws a share and calls the subroutine. -/
private theorem closeEval_hybrid_party (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (P : Machine OracleSpec.empty
      (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR))
    (i : Fin n) (x : SFEInput (List Bool)) (u : PUnit) (s : P.State) :
    Machine.closeEval ((((hybridWrap (randSFEHybrid n wRand κ Cset)).comp P).handle
        (.inl (i, x))).run (u, s)) =
      (match x with
        | .query => PMF.pure SFEInput.query
        | .input v => (BitString.uniformList (wRand κ)).map fun r => .input (v ++ r)).bind
          fun x' => (Machine.closeEval ((P.handle (.inl (i, x'))).run s)).map
            fun (y : Option (SFEOutput (List Bool)) × P.State) => (y.1, (u, y.2)) := by
  have hq (x' : SFEInput (List Bool)) : Machine.closeEval (P.runFrom (liftParty
      ((fun o => (o, u)) <$> ProbOracleComp.query (spec := partySpec n _ _) (i, x'))) s) =
      (Machine.closeEval ((P.handle (.inl (i, x'))).run s)).map fun y => ((y.1, u), y.2) := by
    rw [liftParty_map, liftParty_query, Machine.runFrom_map, Machine.runFrom_query,
      Machine.closeEval_map]
    rfl
  refine (Machine.closeEval_comp_handle (hybridWrap (randSFEHybrid n wRand κ Cset)) P _ u s).trans
    ?_
  cases x with
  | query =>
    refine (congrArg (PMF.map _) (Eq.trans (congrArg (fun p => Machine.closeEval
      (P.runFrom (liftParty p) s)) ((StateT.run_lift _ _).trans (bind_pure_comp _ _)))
        (hq .query))).trans ?_
    exact (PMF.map_comp _ _ _).trans (PMF.pure_bind SFEInput.query fun x' =>
      (Machine.closeEval ((P.handle (.inl (i, x'))).run s)).map
        fun (y : Option (SFEOutput (List Bool)) × P.State) => (y.1, (u, y.2))).symm
  | input v =>
    have hrun : ((randSFEHybrid n wRand κ Cset).handle (.inl (i, .input v))).run u =
        ProbOracleComp.sample (BitString.uniformBits (wRand κ)) >>= fun r =>
          (fun o => (o, u)) <$> ProbOracleComp.query (spec := partySpec n _ _)
            (i, .input (v ++ r)) :=
      (StateT.run_lift _ _).trans ((bind_assoc _ _ _).trans
        (bind_congr fun _ => bind_pure_comp _ _))
    refine (congrArg (PMF.map _) ((congrArg (fun p => Machine.closeEval
      (P.runFrom (liftParty p) s)) hrun).trans
        (closeEval_runFrom_liftParty_sample_bind P _ _ s))).trans ((PMF.map_bind _ _ _).trans ?_)
    rw [BitString.eval_uniformBits, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun _ =>
      (congrArg (PMF.map _) (hq _)).trans (PMF.map_comp _ _ _))

/-- A network activation of the subroutine passes through the coin-sharing protocol. -/
private theorem closeEval_hybrid_sub (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (P : Machine OracleSpec.empty
      (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR))
    (q : NQ) (u : PUnit) (s : P.State) :
    Machine.closeEval ((((hybridWrap (randSFEHybrid n wRand κ Cset)).comp P).handle
        (.inr (.inr q))).run (u, s)) =
      (Machine.closeEval ((P.handle (.inr q)).run s)).map fun y => (.inr y.1, (u, y.2)) := by
  have hq : Machine.closeEval (P.runFrom ((fun a => ((Sum.inr a : Unit ⊕ NR), u)) <$>
      ProbOracleComp.query (spec := protocolSpec n _ _ NQ NR) (.inr q)) s) =
      (Machine.closeEval ((P.handle (.inr q)).run s)).map fun y => ((.inr y.1, u), y.2) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
    rfl
  refine (Machine.closeEval_comp_handle (hybridWrap (randSFEHybrid n wRand κ Cset)) P _ u s).trans
    ((congrArg (fun p => (Machine.closeEval (P.runFrom p s)).map _)
      (hybridWrap_handle_inr_inr (randSFEHybrid n wRand κ Cset) q u)).trans ?_)
  exact (congrArg (PMF.map _) hq).trans (PMF.map_comp _ _ _)

/-- An activation of the simulated network is the translated activation of the ideal
functionality. -/
private theorem closeEval_honestSim_handle (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n)) (q : RandSFERealQ n) (u : PUnit) (s : (π κ Cset).State) :
    Machine.closeEval (((execMachine π (randSFEHonestSim n wIn wRand) κ Cset).handle
        (.inr q)).run ((u, s) : PUnit × (π κ Cset).State)) =
      (Machine.closeEval (((corruptRouter Cset (π κ Cset)).handle
        (.inr (randSFESimQuery (wIn κ) (wRand κ) q))).run s)).map
          fun (y : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) ×
            (π κ Cset).State) => (randSFESimReply q y.1, (u, y.2)) := by
  have hq (P : Machine OracleSpec.empty (protocolSpec n (SFEInput (List Bool))
      (SFEOutput (List Bool)) (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)))) (s : P.State)
      (q' : RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n)) :
      Machine.closeEval (P.runFrom (liftNet ((fun r => (randSFESimReply q r, u)) <$>
        queryNet q')) s) = (Machine.closeEval ((P.handle (.inr q')).run s)).map
          fun y => ((randSFESimReply q y.1, u), y.2) := by
    change Machine.closeEval (P.runFrom (Machine.liftRightProgram
      (partySpec n (SFEInput (List Bool)) (SFEOutput (List Bool))) _) s) = _
    rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
      Machine.runFrom_query, Machine.closeEval_map]
    rfl
  let P := corruptRouter Cset (π κ Cset)
  refine (congrArg Machine.closeEval (execMachine_handle_inr π (randSFEHonestSim n wIn wRand) κ
    Cset q (u, s))).trans ((Machine.closeEval_map _ _).trans ?_)
  refine (congrArg (fun p => PMF.map _ (Machine.closeEval (P.runFrom (liftNet p) s)))
    (randSFEHonestSim_handle_run n wIn wRand κ Cset q u)).trans ?_
  exact (congrArg (PMF.map _) (hq P s _)).trans (PMF.map_comp _ _ _)

/-- The party port of the composed protocol has the effect `RandSFEOp.ofQuery` if the party is
honest, and none otherwise. -/
private theorem closeEval_real_party (wRand : ℕ → ℕ) (κ a : ℕ) (Cset : Finset (Fin n))
    (Q : Machine OracleSpec.empty (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)))
    (inp : Fin n → SFEInput (List Bool) → Q.State → Option (SFEOutput (List Bool)) × Q.State)
    (bk : SFEBackdoor n → Q.State → SFEBackdoorReply n × Q.State)
    (hinp : ∀ i x s, Machine.closeEval ((Q.handle (.inl (i, x))).run s) = PMF.pure (inp i x s))
    (hnone : ∀ i x s, (inp i (.input x) s).1 = none)
    (i : Fin n) (x : SFEInput (List Bool)) (u : PUnit) (s : Q.State) :
    Machine.closeEval ((((hybridWrap (randSFEHybrid n wRand κ Cset)).comp
        (corruptRouter Cset Q)).handle (.inl (i, x))).run (u, s)) =
      if i ∈ Cset then PMF.pure (none, (u, s))
      else (realStep inp bk (wRand κ) (ofQuery Cset a (wRand κ) (.inl (i, x))) s).map
        fun y => (y.1.elim _root_.id fun _ => none, (u, y.2)) := by
  have hP (x' : SFEInput (List Bool)) := closeEval_corruptRouter_inl Cset Q i x' s
  refine (closeEval_hybrid_party wRand κ Cset (corruptRouter Cset Q) i x u s).trans ?_
  split_ifs with hi
  · exact (congrArg (PMF.bind _) (funext fun x' => (congrArg (PMF.map _)
      ((hP x').trans (ite_eq_left hi))).trans (PMF.pure_map _ _))).trans (PMF.bind_const _ _)
  · refine (congrArg (PMF.bind _) (funext fun x' => (congrArg (PMF.map _)
      ((hP x').trans ((ite_eq_right hi).trans (hinp i x' s)))).trans (PMF.pure_map _ _))).trans ?_
    cases x <;> simp only [ofQuery, hi, ↓reduceIte, realStep, randSFETapeLaw, Option.elim_none,
      PMF.map_bind, PMF.pure_map, PMF.bind_map, PMF.pure_bind, Function.comp_def, hnone] <;> rfl

/-- Every activation of the real execution has the effect `RandSFEOp.ofQuery`. The hypotheses say
that the subroutine `Q` is deterministic, acknowledges submissions with `none`, and ignores inputs
of the wrong length. -/
theorem closeEval_randSFE_real_handle (wRand : ℕ → ℕ) (κ a : ℕ) (Cset : Finset (Fin n))
    (Q : Machine OracleSpec.empty (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)))
    (inp : Fin n → SFEInput (List Bool) → Q.State → Option (SFEOutput (List Bool)) × Q.State)
    (bk : SFEBackdoor n → Q.State → SFEBackdoorReply n × Q.State)
    (hinp : ∀ i x s, Machine.closeEval ((Q.handle (.inl (i, x))).run s) = PMF.pure (inp i x s))
    (hbk : ∀ q s, Machine.closeEval ((Q.handle (.inr q)).run s) = PMF.pure (bk q s))
    (hnone : ∀ i x s, (inp i (.input x) s).1 = none)
    (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n) (u : PUnit) (s : Q.State)
    (hrej : ∀ i y, y.length ≠ a + wRand κ → (inp i (.input y) s).2 = s) :
    Machine.closeEval (((corruptRouter Cset ((hybridWrap (randSFEHybrid n wRand κ Cset)).comp
        (corruptRouter Cset Q))).handle q).run (u, s)) =
      (realStep inp bk (wRand κ) (ofQuery Cset a (wRand κ) q) s).map
        fun y => (wrapReply q y.1, (u, y.2)) := by
  let P := corruptRouter Cset Q
  have hparty := closeEval_real_party wRand κ a Cset Q inp bk hinp hnone
  have hnoop (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n)
      (h : ofQuery Cset a (wRand κ) q = .noop) :
      ((realStep inp bk (wRand κ) (ofQuery Cset a (wRand κ) q) s).map
        fun y => (wrapReply q y.1, (u, y.2))) = PMF.pure (wrapReply q (.inl none), (u, s)) :=
    h ▸ PMF.pure_map _ _
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟨⟩⟩ | q))
  · refine (closeEval_corruptRouter_inl _ _ i x _).trans ?_
    split_ifs with hi
    · cases x <;> simp only [ofQuery, hi, ↓reduceIte, realStep, PMF.pure_map] <;> rfl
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
      ((congrArg (PMF.map _) (closeEval_hybrid_sub wRand κ Cset P q u s)).trans
        ((PMF.map_comp _ _ _).trans ?_))
    rcases q with ⟨i, x⟩ | q
    · by_cases hi : i ∈ Cset
      · refine (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inl_mem Cset Q hi x s).trans
          ((congrArg (PMF.map _) (hinp i x s)).trans (PMF.pure_map _ _)))).trans
            ((PMF.pure_map _ _).trans ?_)
        cases x with
        | query =>
          simp only [ofQuery, hi, ↓reduceIte, ofSubroutineInput, realStep, PMF.pure_map]
          rfl
        | input y =>
          by_cases hy : y.length = a + wRand κ <;>
            simp only [ofQuery, hi, ↓reduceIte, ofSubroutineInput, hy, realStep, randSFETapeLaw,
              Option.elim_some, PMF.pure_bind, PMF.pure_map, List.take_append_drop, hnone]
          · rfl
          · rw [hrej i y hy]
            rfl
      · exact (congrArg (PMF.map _) (closeEval_corruptRouter_inr_inl_notMem Cset Q hi x s)).trans
          ((PMF.pure_map _ _).trans
            (hnoop (.inr (.inr (.inr (.inl (i, x))))) (ite_eq_right hi)).symm)
    · exact (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inr Cset Q q s).trans
        ((congrArg (PMF.map _) (hbk q s)).trans (PMF.pure_map _ _)))).trans
          ((PMF.pure_map _ _).trans (PMF.pure_map _ _).symm)

/-- Every activation of the ideal execution has the effect `RandSFEOp.ofQuery`. The hypotheses say
that submissions are acknowledged with `none`, and that polls and status requests keep the state. -/
theorem closeEval_randSFE_ideal_handle (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n))
    (inp : Fin n → SFEInput (List Bool) → (π κ Cset).State →
      PMF (Option (SFEOutput (List Bool)) × (π κ Cset).State))
    (bk : SFEBackdoor n → (π κ Cset).State → SFEBackdoorReply n × (π κ Cset).State)
    (hinp : ∀ i x s, Machine.closeEval (((π κ Cset).handle (.inl (i, x))).run s) = inp i x s)
    (hbk : ∀ q s, Machine.closeEval (((π κ Cset).handle (.inr q)).run s) = PMF.pure (bk q s))
    (hnone : ∀ i x s, (inp i (.input x) s).map (fun y => (none, y.2)) = inp i (.input x) s)
    (hpoll : ∀ i s, (inp i .query s).map Prod.snd = PMF.pure s)
    (hstat : ∀ s, (bk .query s).2 = s)
    (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n) (u : PUnit) (s : (π κ Cset).State) :
    Machine.closeEval (((execMachine π (randSFEHonestSim n wIn wRand) κ Cset).handle q).run
        ((u, s) : PUnit × (π κ Cset).State)) =
      (idealStep inp bk (ofQuery Cset (wIn κ) (wRand κ) q) s).map
        fun y => (wrapReply q y.1, (u, y.2)) := by
  have hnoop (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n)
      (h : ofQuery Cset (wIn κ) (wRand κ) q = .noop) :
      ((idealStep inp bk (ofQuery Cset (wIn κ) (wRand κ) q) s).map
        fun y => (wrapReply q y.1, (u, y.2))) = PMF.pure (wrapReply q (.inl none), (u, s)) := by
    rw [h]
    exact PMF.pure_map _ _
  have hback (b : SFEBackdoor n) := (closeEval_corruptRouter_inr_inr Cset (π κ Cset) b s).trans
    ((congrArg (PMF.map _) (hbk b s)).trans (PMF.pure_map _ _))
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ Cset
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hi]
      exact (hnoop (.inl (i, x)) (by cases x <;> exact ite_eq_left hi)).symm
    · refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem π
        (randSFEHonestSim n wIn wRand) κ Cset hi x (u, s))).trans ((Machine.closeEval_map _ _).trans
          ((congrArg (PMF.map _) (hinp i x s)).trans ?_))
      cases x with
      | query =>
        simp only [ofQuery, hi, ↓reduceIte, idealStep, PMF.map_comp]
        rfl
      | input v =>
        simp only [ofQuery, hi, ↓reduceIte, idealStep, PMF.map_comp]
        conv_lhs => rw [← hnone, PMF.map_comp]
        rfl
  refine (closeEval_honestSim_handle wIn wRand κ Cset π q u s).trans ?_
  rcases q with ⟨i, x⟩ | (⟨⟨⟩⟩ | (⟨i, x⟩ | q))
  · refine (congrArg (PMF.map _) (hback .query)).trans ((PMF.pure_map _ _).trans ?_)
    rw [hstat]
    exact (hnoop (.inr (.inl (i, x))) rfl).symm
  · refine (congrArg (PMF.map _) (hback .query)).trans ((PMF.pure_map _ _).trans ?_)
    rw [hstat]
    exact (hnoop (.inr (.inr (.inl ()))) rfl).symm
  · by_cases hi : i ∈ Cset
    · have hin (x' : SFEInput (List Bool)) :=
        (closeEval_corruptRouter_inr_inl_mem Cset (π κ Cset) hi x' s).trans
          (congrArg (PMF.map _) (hinp i x' s))
      refine (congrArg (PMF.map _) (hin _)).trans ((PMF.map_comp _ _ _).trans ?_)
      cases x with
      | query =>
        simp only [ofQuery, hi, ↓reduceIte, ofSubroutineInput, idealStep, PMF.map_comp]
        rfl
      | input y =>
        by_cases hy : y.length = wIn κ + wRand κ
        · simp only [ofQuery, hi, ↓reduceIte, ofSubroutineInput, hy, idealStep, PMF.map_comp,
            stripTape]
          rfl
        · have h := congrArg (PMF.map fun s' => ((Sum.inr (.inr (.inl none)) : RandSFERealR n),
            ((u, s') : PUnit × (π κ Cset).State))) (hpoll i s)
          rw [PMF.map_comp, PMF.pure_map] at h
          refine Eq.trans ?_ (h.trans (hnoop (.inr (.inr (.inr (.inl (i, .input y)))))
            (by simp only [ofQuery, hi, ↓reduceIte, ofSubroutineInput, hy])).symm)
          simp only [stripTape, hy, ↓reduceIte]
          rfl
    · refine (congrArg (PMF.map _) (closeEval_corruptRouter_inr_inl_notMem Cset (π κ Cset) hi _
        s)).trans ((PMF.pure_map _ _).trans ?_)
      refine Eq.trans ?_ (hnoop (.inr (.inr (.inr (.inl (i, x))))) (ite_eq_right hi)).symm
      cases x <;> rfl
  · refine (congrArg (PMF.map _) (hback q)).trans ((PMF.pure_map _ _).trans ?_)
    simp only [ofQuery, idealStep, PMF.pure_map]
    rfl

end Handlers

end Cslib.Crypto.Protocols.UC
