/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.Defs
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact Ideal-World Execution Laws Against `fro` for Plain-Model RO Environments

This module proves the exact ideal-world execution laws at `C = empty` against `fro 2 sample`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`) for every simulator `S`
(even computationally unbounded):

* `Cslib.Crypto.Protocols.UC.RO.eval_exec_fro_splitViewROEnv_eq_pure_false`,
  `eval_exec_fro_directSplitROEnv_eq_pure_false`: `splitViewROEnv` and `directSplitROEnv` output
  `false` with probability `1`.
* `Cslib.Crypto.Protocols.UC.RO.eval_exec_fro_predictROEnv`: `predictROEnv` compares the locally
  simulated `party1Out P` against an independent draw from `(sample kappa (q kappa)).eval`,
  proved via a PMF-level marginal invariance law reusing `evalRandomOracle_repeat` and
  `ProbOracleComp.runWith_bind_inv`.
* `Cslib.Crypto.Protocols.UC.RO.succProbability_exec_fro_predictROEnv_le`,
  `succProbability_exec_fro_guessROEnv_le`: acceptance of `predictROEnv` and `guessROEnv` against
  `fro 2 sample` is at most any pointwise upper bound `pMax` on `(sample kappa (q kappa)).eval`.
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Cache-consistency invariants against `fro` -/

private theorem evalRandomOracle_lookup_some_preserved {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) {q q' : Query} {v : Value}
    {s s' : RandomOracleState Query Value} (hlk : s.cache.lookup q = some v) {v' : Value}
    (hr : (v', s') ∈ ((evalRandomOracle sample q').run s).eval.support) :
    s'.cache.lookup q = some v := by
  supp_cases hr [eval_evalRandomOracle] with ⟨⟨_, _⟩, hc, -, rfl⟩
  cases hq' : s.cache.lookup q' with
  | some _ =>
    supp_cases hc [memoize_of_some _ _ _ _ hq']
    exact hlk
  | none =>
    supp_cases hc [memoize_of_none _ _ _ hq']
    have hne : q ≠ q' := fun h => by
      rw [h, hq'] at hlk
      cases hlk
    have hbeq : (q == q') = false := beq_false_of_ne hne
    simp [List.lookup, hbeq, hlk]

private theorem evalRandomOracle_lookup_some_after {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (q : Query)
    (s : RandomOracleState Query Value) {v : Value} {s' : RandomOracleState Query Value}
    (hr : (v, s') ∈ ((evalRandomOracle sample q).run s).eval.support) :
    s'.cache.lookup q = some v := by
  supp_cases hr [eval_evalRandomOracle] with ⟨⟨v₀, _⟩, hc, hveq, rfl⟩
  cases hq : s.cache.lookup q with
  | some v1 =>
    supp_cases hc [memoize_of_some _ _ _ _ hq]
    exact hveq ▸ hq
  | none =>
    supp_cases hc [memoize_of_none _ _ _ hq]
    simpa using hveq

private theorem evalRandomOracle_eq_of_lookup_some {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) {q : Query} {v : Value}
    {s : RandomOracleState Query Value} (hlk : s.cache.lookup q = some v) :
    ((evalRandomOracle sample q).run s).eval = PMF.pure (v, s) := by
  simp [evalRandomOracle, StateT.run, memoize_of_some _ _ _ _ hlk]

private theorem fro_corruptRouter_lookup_some_step {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (q : Query) (v : Value)
    (nq : RoutedNetQ 2 Query Query) (t : ((fro 2 sample).toProtocol κ ∅).State)
    (ht : (t : RandomOracleState Query Value).cache.lookup q = some v) {r : RoutedNetR Value Value}
    {t' : ((fro 2 sample).toProtocol κ ∅).State}
    (hy : (r, t') ∈ (Machine.closeEval (((corruptRouter (∅ : Finset (Fin 2))
      ((fro 2 sample).toProtocol κ ∅)).handle (.inr nq)).run t)).support) :
    (t' : RandomOracleState Query Value).cache.lookup q = some v := by
  rcases nq with ⟨i, _⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i)] at hy
    change (r, t') ∈ (Machine.closeEval (pure (Sum.inl none, t))).support at hy
    rw [Machine.closeEval_pure] at hy
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ ht
  · rw [closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2)) ((fro 2 sample).toProtocol κ ∅) bq t]
      at hy
    obtain ⟨⟨v', s'⟩, hs', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    cases (Prod.mk.inj heq).2
    change (v', s') ∈ (Machine.closeEval (ProbOracleComp.sample
      ((evalRandomOracle sample bq).run t))).support at hs'
    rw [Machine.closeEval_sample] at hs'
    exact evalRandomOracle_lookup_some_preserved sample ht hs'

private def froSt {Query Value AdvQ AdvR : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value)
    (S : ExecAdversary 2 Query Value Query Value AdvQ AdvR) (κ : ℕ)
    (sA : (S κ ∅).State) (sP : RandomOracleState Query Value) :
    (execMachine (fro 2 sample).toProtocol S κ ∅).State :=
  (sA, sP)

private theorem closeEval_execMachine_fro_inl {Query Value AdvQ AdvR : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (S : ExecAdversary 2 Query Value Query Value AdvQ AdvR) (κ : ℕ)
    (i : Fin 2) (q : Query) (sA : (S κ ∅).State) (sP : RandomOracleState Query Value) :
    Machine.closeEval
        (((execMachine (fro 2 sample).toProtocol S κ ∅).handle (.inl (i, q))).run
          (froSt sample S κ sA sP)) =
      ((evalRandomOracle sample q).run sP).eval.map fun p =>
        (some p.1, froSt sample S κ sA p.2) := by
  rw [execMachine_handle_inl_of_notMem _ S κ ∅ (Finset.notMem_empty i), Machine.closeEval_map]
  change (Machine.closeEval (ProbOracleComp.sample
      ((evalRandomOracle sample q).run sP >>= fun p => pure (some p.1, p.2)))).map _ = _
  simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, froSt]
  rfl

private theorem fro_execMachine_lookup_some_step {Query Value AdvQ AdvR : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (S : ExecAdversary 2 Query Value Query Value AdvQ AdvR) (κ : ℕ) (q : Query) (v : Value)
    (eq : (Fin 2 × Query) ⊕ AdvQ)
    (st : (execMachine (fro 2 sample).toProtocol S κ ∅).State) (hs : st.2.cache.lookup q = some v)
    {r : execSpec 2 Query Value AdvQ AdvR eq}
    {st' : (execMachine (fro 2 sample).toProtocol S κ ∅).State}
    (hr : (r, st') ∈ (Machine.closeEval
      (((execMachine (fro 2 sample).toProtocol S κ ∅).handle eq).run st)).support) :
    st'.2.cache.lookup q = some v := by
  let sA : (S κ ∅).State := st.1
  let sP : RandomOracleState Query Value := st.2
  change (r, st') ∈ (Machine.closeEval
    (((execMachine (fro 2 sample).toProtocol S κ ∅).handle eq).run
      (froSt sample S κ sA sP))).support at hr
  rcases eq with ⟨i, q'⟩ | aq
  · rw [closeEval_execMachine_fro_inl, PMF.mem_support_map_iff] at hr
    obtain ⟨⟨_, s'⟩, hv', heq⟩ := hr
    cases (Prod.mk.inj heq).2
    exact evalRandomOracle_lookup_some_preserved sample hs hv'
  · rw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨⟨⟨_, _⟩, sP''⟩, hz, heq⟩ := hr
    cases (Prod.mk.inj heq).2
    rw [closeEval_runFrom_liftNet] at hz
    exact ProbOracleComp.runWith_invariant
      (oracle := fun nq t => Machine.closeEval
        (((corruptRouter (∅ : Finset (Fin 2)) ((fro 2 sample).toProtocol κ ∅)).handle
          (.inr nq)).run t))
      (invariant := fun t => t.cache.lookup q = some v)
      (fun nq t ht _ t' hy => fro_corruptRouter_lookup_some_step sample κ q v nq t ht hy)
      (((S κ ∅).handle aq).run sA) sP hs _ sP'' hz

private theorem fro_query0_then_prog_query1_support {Query Value AdvQ AdvR α β : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (S : ExecAdversary 2 Query Value Query Value AdvQ AdvR) (κ : ℕ) (q : Query)
    (preProg : ProbOracleComp (execSpec 2 Query Value AdvQ AdvR) α)
    (midProg : Option Value → ProbOracleComp (execSpec 2 Query Value AdvQ AdvR) β)
    (post : Option Value → Option Value → Bool) (b0 : Bool)
    (hpost : ∀ v : Value, post (some v) (some v) = b0) (z : List Bool) {b : Bool}
    (hb : b ∈ (exec (fro 2 sample).toProtocol S ∅
      (fun _ _ => do
        let _ ← preProg
        let v0? ← queryParty 0 q
        let _ ← midProg v0?
        let v1? ← queryParty 1 q
        pure (post v0? v1?)) κ z).eval.support) :
    b = b0 := by
  let M := execMachine (fro 2 sample).toProtocol S κ ∅
  simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
    ProbComp.eval_map] at hb
  supp_cases hb with ⟨st₀, _, out, hout, rfl⟩
  change out ∈ (Machine.closeEval (M.runFrom _ st₀)).support at hout
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨_, st₁⟩, _, hout⟩
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨v0?, st₂⟩, hq0, hout⟩
  have hv0 : ∃ v, v0? = some v ∧ st₂.2.cache.lookup q = some v := by
    let sA₁ : (S κ ∅).State := st₁.1
    let sP₁ : RandomOracleState Query Value := st₁.2
    change (v0?, st₂) ∈ (Machine.closeEval
      (((execMachine (fro 2 sample).toProtocol S κ ∅).handle (.inl (0, q))).run
        (froSt sample S κ sA₁ sP₁))).support at hq0
    rw [closeEval_execMachine_fro_inl, PMF.mem_support_map_iff] at hq0
    obtain ⟨⟨v, s'⟩, hv, heq⟩ := hq0
    have ⟨ho, hst⟩ := Prod.mk.inj heq
    subst ho
    subst hst
    exact ⟨v, rfl, evalRandomOracle_lookup_some_after sample q sP₁ hv⟩
  obtain ⟨v, rfl, hlk₂⟩ := hv0
  rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨_, st₃⟩, hmid, hout⟩
  have hlk₃ : st₃.2.cache.lookup q = some v := by
    rw [Machine.closeEval_runFrom] at hmid
    exact ProbOracleComp.runWith_invariant
      (oracle := fun eq t => Machine.closeEval ((M.handle eq).run t))
      (invariant := fun t => t.2.cache.lookup q = some v)
      (fun eq t ht _ t' hy => fro_execMachine_lookup_some_step sample S κ q v eq t ht hy)
      (midProg (some v)) st₂ hlk₂ _ st₃ hmid
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hout
  supp_cases hout with ⟨⟨v1?, st₄⟩, hq1, hout⟩
  have hv1 : v1? = some v := by
    let sA₃ : (S κ ∅).State := st₃.1
    let sP₃ : RandomOracleState Query Value := st₃.2
    change (v1?, st₄) ∈ (Machine.closeEval
      (((execMachine (fro 2 sample).toProtocol S κ ∅).handle (.inl (1, q))).run
        (froSt sample S κ sA₃ sP₃))).support at hq1
    rw [closeEval_execMachine_fro_inl, evalRandomOracle_eq_of_lookup_some sample hlk₃,
      PMF.pure_map, PMF.mem_support_pure_iff] at hq1
    exact (Prod.mk.inj hq1).1
  rw [hv1, Machine.runFrom_pure, Machine.closeEval_pure] at hout
  have hEq := congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout)
  simpa [hEq] using hpost v

/-- Exact ideal-world distribution: against `fro 2 sample` at `C = empty`, every simulator `S`
(even computationally unbounded) makes `splitViewROEnv` output `false` with probability `1`. -/
public theorem eval_exec_fro_splitViewROEnv_eq_pure_false {Query Value S0 S1 Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value]
    (sample : ℕ → Query → ProbComp Value) (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fro 2 sample).toProtocol S ∅ (splitViewROEnv P preSched midSched q) κ z).eval =
      PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    let preP : ProbOracleComp (execSpec 2 Query Value (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg))
        (RoutedNetR Value (Option Msg))) S1 := do
      let s1Virt ← ProbOracleComp.sample (P.init1 κ)
      runVirtual1Sched P κ (preSched κ) s1Virt
    let midP : Option Value → ProbOracleComp (execSpec 2 Query Value
        (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg))) S0 :=
      fun _ => do
      let s0Virt ← ProbOracleComp.sample (P.init0 κ)
      let s0Virt ← runVirtual0Sched P κ (preSched κ) s0Virt
      let (_, s0Virt) ← ProbOracleComp.sample (P.onInput0 κ (q κ) s0Virt)
      runVirtual0Sched P κ (midSched κ) s0Virt
    have hb' : b ∈ (exec (fro 2 sample).toProtocol S ∅
      (fun _ _ => do
        let _ ← preP
        let v0? ← queryParty 0 (q κ)
        let _ ← midP v0?
        let v1? ← queryParty 1 (q κ)
        pure (decide (v0?.isNone ∨ v0? ≠ v1?))) κ z).eval.support := by
      simpa only [exec, splitViewROEnv, preP, midP, bind_assoc] using hb
    exact fro_query0_then_prog_query1_support sample S κ (q κ) preP midP
      (fun v0? v1? => decide (v0?.isNone ∨ v0? ≠ v1?)) false (fun _ => by simp) z hb'

/-- Exact ideal-world distribution: against `fro 2 sample` at `C = empty`, every simulator `S`
(even computationally unbounded) makes `directSplitROEnv` output `false` with probability `1`. -/
public theorem eval_exec_fro_directSplitROEnv_eq_pure_false {Query Value Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value]
    (sample : ℕ → Query → ProbComp Value) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fro 2 sample).toProtocol S ∅ (directSplitROEnv q) κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    have hb' : b ∈ (exec (fro 2 sample).toProtocol S ∅
      (fun _ _ => do
        let _ ← (pure () : ProbOracleComp _ Unit)
        let v0? ← queryParty 0 (q κ)
        let _ ← (pure () : ProbOracleComp _ Unit)
        let v1? ← queryParty 1 (q κ)
        pure (decide (v0?.isNone ∨ v0? ≠ v1?))) κ z).eval.support := by
      simpa only [exec, directSplitROEnv, pure_bind] using hb
    exact fro_query0_then_prog_query1_support sample S κ (q κ) (pure ()) (fun _ => pure ())
      (fun v0? v1? => decide (v0?.isNone ∨ v0? ≠ v1?)) false (fun _ => by simp) z hb'

/-! ### Ideal-world PMF marginal invariance for `fro`, `predictROEnv`, and `guessROEnv` -/

private theorem eval_evalRandomOracle_map_fst_step {Query Value : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value) (q' q : Query)
    (s : RandomOracleState Query Value) :
    ((evalRandomOracle sample q').run s).eval.bind
        (fun p => ((evalRandomOracle sample q).run p.2).eval.map Prod.fst) =
      ((evalRandomOracle sample q).run s).eval.map Prod.fst := by
  by_cases hqq : q' = q
  · subst hqq
    have hrep := congrArg (fun prog => prog.eval.map fun x => x.1.2)
      (evalRandomOracle_repeat sample q' s)
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def,
      PMF.bind_bind, PMF.pure_bind] using hrep
  · cases hlk' : s.cache.lookup q' with
    | some v' =>
      simp [evalRandomOracle, StateT.run, memoize_of_some _ _ _ _ hlk']
    | none =>
      simp only [evalRandomOracle, StateT.run, memoize_of_none _ _ _ hlk', bind_assoc,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      have hbeq : (q == q') = false := beq_false_of_ne (Ne.symm hqq)
      drop_uniform with v'
      cases hlk : s.cache.lookup q with
      | some v =>
        have hlk2 : ((q', v') :: s.cache).lookup q = some v := by
          simp [List.lookup, hbeq, hlk]
        simp [memoize_of_some _ _ _ _ hlk, memoize_of_some _ _ _ _ hlk2]
      | none =>
        have hlk2 : ((q', v') :: s.cache).lookup q = none := by
          simp [List.lookup, hbeq, hlk]
        simp only [memoize_of_none _ _ _ hlk, memoize_of_none _ _ _ hlk2, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

private theorem fro_corruptRouter_marginal_step {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (q : Query)
    (nq : RoutedNetQ 2 Query Query) (t : ((fro 2 sample).toProtocol κ ∅).State) :
    (Machine.closeEval (((corruptRouter (∅ : Finset (Fin 2))
        ((fro 2 sample).toProtocol κ ∅)).handle (.inr nq)).run t)).bind
        (fun p => ((evalRandomOracle sample q).run p.2).eval.map Prod.fst) =
      ((evalRandomOracle sample q).run t).eval.map Prod.fst := by
  rcases nq with ⟨i, _⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
    change (Machine.closeEval (pure (Sum.inl none, t))).bind
        (fun p => ((evalRandomOracle sample q).run p.2).eval.map Prod.fst) = _
    rw [Machine.closeEval_pure, PMF.pure_bind]
  · rw [closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2)) ((fro 2 sample).toProtocol κ ∅) bq t]
    refine (PMF.bind_map _ _ _).trans ?_
    change (Machine.closeEval (ProbOracleComp.sample ((evalRandomOracle sample bq).run t))).bind
        (fun p => ((evalRandomOracle sample q).run p.2).eval.map Prod.fst) = _
    rw [Machine.closeEval_sample]
    exact eval_evalRandomOracle_map_fst_step sample bq q t

private theorem fro_execMachine_marginal_inv {Query Value AdvQ AdvR α : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (S : ExecAdversary 2 Query Value Query Value AdvQ AdvR) (κ : ℕ) (q : Query)
    (prog : ProbOracleComp (execSpec 2 Query Value AdvQ AdvR) α)
    (st : (execMachine (fro 2 sample).toProtocol S κ ∅).State) :
    (Machine.closeEval ((execMachine (fro 2 sample).toProtocol S κ ∅).runFrom prog st)).bind
        (fun x => ((evalRandomOracle sample q).run x.2.2).eval.map Prod.fst) =
      ((evalRandomOracle sample q).run st.2).eval.map Prod.fst := by
  rw [Machine.closeEval_runFrom]
  refine ProbOracleComp.runWith_bind_inv _
    (fun t => ((evalRandomOracle sample q).run t.2).eval.map Prod.fst)
    (fun eq t => ?_) prog st
  let sA : (S κ ∅).State := t.1
  let sP : RandomOracleState Query Value := t.2
  change (Machine.closeEval (((execMachine (fro 2 sample).toProtocol S κ ∅).handle eq).run
      (froSt sample S κ sA sP))).bind
      (fun p => ((evalRandomOracle sample q).run p.2.2).eval.map Prod.fst) =
    ((evalRandomOracle sample q).run sP).eval.map Prod.fst
  rcases eq with ⟨i, q'⟩ | aq
  · rw [closeEval_execMachine_fro_inl, PMF.bind_map]
    exact eval_evalRandomOracle_map_fst_step sample q' q sP
  · rw [execMachine_handle_inr, Machine.closeEval_map, PMF.bind_map, closeEval_runFrom_liftNet]
    exact ProbOracleComp.runWith_bind_inv _
      (fun s => ((evalRandomOracle sample q).run s).eval.map Prod.fst)
      (fun nq s => fro_corruptRouter_marginal_step sample κ q nq s)
      (((S κ ∅).handle aq).run sA) sP

/-- Exact ideal-world distribution of `predictROEnv` against `fro 2 sample` at `C = empty`: for
every simulator `S` (even computationally unbounded), the queried value from `fro` is distributed
as `(sample kappa (q kappa)).eval`, independent of the locally simulated `v1Sim?`. -/
public theorem eval_exec_fro_predictROEnv {Query Value S0 S1 Msg : Type} [BEq Query]
    [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fro 2 sample).toProtocol S ∅ (predictROEnv P preSched midSched q) κ z).eval =
      (party1Out P κ (preSched κ) (midSched κ) (q κ)).eval.bind fun v1? =>
        match v1? with
        | none => PMF.pure false
        | some y => (sample κ (q κ)).eval.map fun v => decide (v = y) := by
  let M := execMachine (fro 2 sample).toProtocol S κ ∅
  simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
    ProbComp.eval_map]
  let sP₀ : (corruptRouter (∅ : Finset (Fin 2)) ((fro 2 sample).toProtocol κ ∅)).State :=
    ({ secParam := κ, cache := [] } : RandomOracleState Query Value)
  have hinit : M.init.eval = (S κ ∅).init.eval.map (fun sA => ((sA, sP₀) : M.State)) := by
    simp [M, sP₀, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fro, PMF.map]
  refine (congrArg (fun μ : PMF M.State => μ.bind _) hinit).trans ((PMF.bind_map _ _ _).trans ?_)
  drop_uniform with sA
  let st₀ : M.State := (sA, sP₀)
  change (Machine.closeEval (M.runFrom (predictROEnv P preSched midSched q κ z) st₀)).map
    Prod.fst = _
  dsimp only [predictROEnv]
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun v1? => ?_)
  let pref : ProbOracleComp (execSpec 2 Query Value (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg))
      (RoutedNetR Value (Option Msg))) S1 := do
    let s1Virt ← ProbOracleComp.sample (P.init1 κ)
    runVirtual1Sched P κ (preSched κ) s1Virt
  have hrew : (Machine.closeEval (M.runFrom
      (do
        let _ ← pref
        let v0? ← queryParty 0 (q κ)
        pure (decide (v1?.isSome ∧ v0? = v1?))) st₀)).map Prod.fst =
      ((Machine.closeEval (M.runFrom pref st₀)).bind fun x =>
        ((evalRandomOracle sample (q κ)).run x.2.2).eval.map Prod.fst).map fun v =>
          decide (v1?.isSome ∧ some v = v1?) := by
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨_, st₁⟩ => ?_)
    let sA₁ : (S κ ∅).State := st₁.1
    let sP₁ : RandomOracleState Query Value := st₁.2
    change (Machine.closeEval (M.runFrom (queryParty 0 (q κ) >>= fun v0? =>
        pure (decide (v1?.isSome ∧ v0? = v1?))) (froSt sample S κ sA₁ sP₁))).map Prod.fst = _
    rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind]
    change (Machine.closeEval (((execMachine (fro 2 sample).toProtocol S κ ∅).handle
        (.inl (0, q κ))).run (froSt sample S κ sA₁ sP₁))).bind _ = _
    rw [closeEval_execMachine_fro_inl, PMF.bind_map]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    rfl
  simpa only [pref, bind_assoc] using hrew.trans <| by
    rw [fro_execMachine_marginal_inv sample S κ (q κ) pref st₀]
    have h0 : ((evalRandomOracle sample (q κ)).run st₀.2).eval.map Prod.fst =
        (sample κ (q κ)).eval := by
      simp only [st₀, sP₀, evalRandomOracle, StateT.run, memoize_nil, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
        PMF.bind_pure]
    rw [h0]
    cases v1? with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, decide_false,
        PMF.map, Function.comp_def]
      exact PMF.bind_const _ _
    | some y => simp

/-- Ideal-world acceptance bound for `predictROEnv`: if every point mass of `(sample kappa (q
kappa)).eval` is at most `pMax`, then against `fro 2 sample` every simulator `S` (even unbounded)
makes `predictROEnv` output `true` with probability at most `pMax`. -/
public theorem succProbability_exec_fro_predictROEnv_le {Query Value S0 S1 Msg : Type} [BEq Query]
    [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) {pMax : ℝ≥0} (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    Game.succProbability
        (exec (fro 2 sample).toProtocol S ∅ (predictROEnv P preSched midSched q) κ z).eval ≤
      pMax := by
  rw [eval_exec_fro_predictROEnv]
  refine Game.succProbability_bind_le_of_support _ _ fun v1? _ => ?_
  cases v1? with
  | none => simp [Game.succProbability]
  | some y =>
    dsimp only
    rw [Game.succProbability, Probability.PMF.map_apply_eq_of_unique _ (a₀ := y)
      (decide_eq_true rfl) fun _ _ h => of_decide_eq_true h]
    exact hpMax y

/-- Ideal-world acceptance bound for `guessROEnv`: if every point mass of `(sample kappa (q
kappa)).eval` is at most `pMax`, then against `fro 2 sample` every simulator `S` (even unbounded)
makes `guessROEnv` output `true` with probability at most `pMax`. -/
public theorem succProbability_exec_fro_guessROEnv_le {Query Value Msg : Type} [BEq Query]
    [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (q : ℕ → Query) (guess : ℕ → Option Value)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) {pMax : ℝ≥0} (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    Game.succProbability
        (exec (fro 2 sample).toProtocol S ∅ (guessROEnv q guess) κ z).eval ≤
      pMax := by
  let M := execMachine (fro 2 sample).toProtocol S κ ∅
  have heval : (exec (fro 2 sample).toProtocol S ∅ (guessROEnv q guess) κ z).eval =
      match guess κ with
      | none => PMF.pure false
      | some y => (sample κ (q κ)).eval.map fun v => decide (v = y) := by
    simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
      ProbComp.eval_map]
    let sP₀ : (corruptRouter (∅ : Finset (Fin 2)) ((fro 2 sample).toProtocol κ ∅)).State :=
      ({ secParam := κ, cache := [] } : RandomOracleState Query Value)
    have hinit : M.init.eval = (S κ ∅).init.eval.map (fun sA => ((sA, sP₀) : M.State)) := by
      simp [M, sP₀, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fro, PMF.map]
    refine (congrArg (fun μ : PMF M.State => μ.bind _) hinit).trans ((PMF.bind_map _ _ _).trans ?_)
    drop_uniform with sA
    let sA' : (S κ ∅).State := sA
    change (Machine.closeEval (M.runFrom (queryParty 0 (q κ) >>= fun v0? =>
        pure (decide ((guess κ).isSome ∧ v0? = guess κ))) (froSt sample S κ sA' sP₀))).map
      Prod.fst = _
    rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind]
    change (Machine.closeEval (((execMachine (fro 2 sample).toProtocol S κ ∅).handle
        (.inl (0, q κ))).run (froSt sample S κ sA' sP₀))).bind _ = _
    rw [closeEval_execMachine_fro_inl, PMF.bind_map]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind, evalRandomOracle, StateT.run,
      memoize_nil, ProbComp.eval_bind, ProbComp.eval_pure]
    cases guess κ with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, decide_false]
      exact PMF.bind_const _ _
    | some y => simp
  rw [heval]
  cases guess κ with
  | none => simp [Game.succProbability]
  | some y =>
    rw [Game.succProbability, Probability.PMF.map_apply_eq_of_unique _ (a₀ := y)
      (decide_eq_true rfl) fun _ _ h => of_decide_eq_true h]
    exact hpMax y

end Cslib.Crypto.Protocols.UC.RO
