/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Lazy
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.RandomOracle.LazyRO
import CslibFrontier.Tactic.PMFSwap

/-!
# Multi-key lazy-cache pseudorandom functions over arbitrary domains

Adaptive `Q`-key PRF experiment (`multiKeyPrfExperiment`) and explicit single-key hybrid reduction
(`multiKeyPrfReduction`) for arbitrary key samplers `keyGen : ProbComp Key` and arbitrary input
domains `[DecidableEq In]`, mirroring `CslibFrontier.Crypto.Primitives.PRF.Lazy`.

Unlike `CslibFrontier.Crypto.Primitives.PRF.MultiKey`, which samples eager uniform tables on a
finite domain `[Fintype D]` with `[Fintype Key]` and `Fin t`-indexed channels, this module samples
both real keys and ideal per-slot random functions lazily across `ℕ`-indexed key slots. This
supports infinite input domains (such as `Context × ℕ`) and arbitrary key distributions, while
achieving the exact factor-`Q` hybrid identity
`Experiment.advantage ... = (Q : ℝ≥0) * prfAdvantage ... (multiKeyPrfReduction ...)`.

All statements here are concrete, finite-query reduction lemmas over `ProbOracleComp` without
running-time claims.

## Main definitions

* `Cslib.Crypto.PRF.MultiKeyPrfQuery`: query targeting key slot `slot : ℕ` on `input : In`.
* `Cslib.Crypto.PRF.MultiKeyPrfState`: lazy state holding sampled real keys and per-slot caches.
* `Cslib.Crypto.PRF.evalIdealSlot`, `Cslib.Crypto.PRF.evalRealSlot`: single-slot lazy uniform
  random-function and real-key evaluation steps.
* `Cslib.Crypto.PRF.multiKeyPrfExperiment`: multi-key real (`ideal = false`) vs. lazy-ideal
  (`ideal = true`) PRF experiment.
* `Cslib.Crypto.PRF.multiKeyPrfReduction`: explicit single-key PRF hybrid reduction sampling a
  uniform challenge slot `< Q`.

## Main results

* `Cslib.Crypto.PRF.multiKeyPrfReduction_queryBound`: `multiKeyPrfReduction` preserves the
  evaluation-query budget `qEval`.
* `Cslib.Crypto.PRF.multiKeyPrfReduction_queriesSatisfy`: `multiKeyPrfReduction` preserves any
  input-domain predicate `p : In → Prop`.
* `Cslib.Crypto.PRF.multiKeyPrf_advantage_eq`: exact `Q`-key adaptive PRF hybrid identity.

## References

Concrete lazy-cache multi-key PRF hybrid reduction generalizing the parallel PRF composition of
[D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
Exercise 4.26, to arbitrary key samplers and infinite input domains.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Multi-key lazy PRF definitions -/

/-- Query to a multi-key PRF oracle targeting independent key slot `slot : ℕ` on `input : In`. -/
structure MultiKeyPrfQuery (In : Type) where
  /-- Key-slot index (token handle). -/
  slot : ℕ
  /-- PRF input evaluated under key `slot`. -/
  input : In
  deriving DecidableEq

/-- State of the `k`-cutoff multi-key PRF hybrid: slots `< k` use independent lazy uniform caches;
slots `≥ k` (or `> k` in the reduction) use lazily sampled independent real keys from `keyGen`. -/
structure MultiKeyPrfState (Key In Out : Type) where
  /-- Lazily sampled real PRF keys for real slots. -/
  keys : List (ℕ × Key)
  /-- Per-slot lazy random-function caches for ideal slots. -/
  caches : List (ℕ × List (In × Out))

/-- Evaluate a single-slot lazy uniform random function inside `MultiKeyPrfState`. -/
@[expose] noncomputable def evalIdealSlot {Key In Out : Type} [DecidableEq In]
    [Fintype Out] [Nonempty Out]
    (slot : ℕ) (x : In) (st : MultiKeyPrfState Key In Out) :
    ProbComp (Out × MultiKeyPrfState Key In Out) :=
  let tbl := (st.caches.lookup slot).getD []
  match tbl.lookup x with
  | some y => pure (y, st)
  | none => do
    let y ← ProbComp.uniform Out
    let tbl' := (x, y) :: tbl
    let caches' := (slot, tbl') :: st.caches.filter (fun p => p.1 != slot)
    return (y, { st with caches := caches' })

/-- Evaluate a single-slot lazily sampled real PRF key inside `MultiKeyPrfState`. -/
@[expose] def evalRealSlot {Key In Out : Type}
    (keyGen : ProbComp Key) (eval : Key → In → Out)
    (slot : ℕ) (x : In) (st : MultiKeyPrfState Key In Out) :
    ProbComp (Out × MultiKeyPrfState Key In Out) :=
  match st.keys.lookup slot with
  | some k => pure (eval k x, st)
  | none => do
    let k ← keyGen
    return (eval k x, { st with keys := (slot, k) :: st.keys })

/-- Multi-key PRF experiment: all slots real (`ideal = false`) vs. all slots independent lazy
uniform random functions (`ideal = true`). -/
@[expose] noncomputable def multiKeyPrfExperiment {Key In Out : Type}
    [DecidableEq In] [Fintype Out] [Nonempty Out]
    (keyGen : ProbComp Key) (eval : Key → In → Out)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) (ideal : Bool) : Experiment :=
  Prod.fst <$> ((P.runState fun q st =>
    if ideal then evalIdealSlot q.slot q.input st
    else evalRealSlot keyGen eval q.slot q.input st).run ⟨[], []⟩)

/-- Explicit single-key PRF reduction from a multi-key PRF distinguisher using slots `< Q`: guesses
a uniform target slot `slot* < Q`, answers slots `< slot*` with independent lazy uniform functions,
forwards slot `slot*` to the external single-key PRF oracle, and answers slots `> slot*` with
freshly sampled local keys. -/
@[expose] noncomputable def multiKeyPrfReduction {Key In Out : Type}
    [DecidableEq In] [Fintype Out] [Nonempty Out]
    (keyGen : ProbComp Key) (eval : Key → In → Out) (Q : ℕ)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) :
    ProbOracleComp (fun _ : In => Out) Bool :=
  match Q with
  | 0 => pure false
  | q + 1 => do
    let slotStar ← ProbOracleComp.sample (ProbComp.unifFin q)
    let (res, _) ← (ProbOracleComp.simulateState (fun qry st =>
      if qry.slot < slotStar.val then
        ProbOracleComp.sample (evalIdealSlot qry.slot qry.input st)
      else if qry.slot = slotStar.val then do
        let y ← ProbOracleComp.query qry.input
        return (y, st)
      else
        ProbOracleComp.sample (evalRealSlot keyGen eval qry.slot qry.input st)) P).run ⟨[], []⟩
    return res

private noncomputable def redHandler {Key In Out : Type} [DecidableEq In]
    [Fintype Out] [Nonempty Out]
    (keyGen : ProbComp Key) (eval : Key → In → Out)
    (s : ℕ) (qry : MultiKeyPrfQuery In) :
    StateT (MultiKeyPrfState Key In Out) (ProbOracleComp (fun _ : In => Out)) Out := fun st =>
  if qry.slot < s then
    ProbOracleComp.sample (evalIdealSlot qry.slot qry.input st)
  else if qry.slot = s then do
    let y ← ProbOracleComp.query qry.input
    return (y, st)
  else
    ProbOracleComp.sample (evalRealSlot keyGen eval qry.slot qry.input st)

/-! ### Query-budget and query-predicate certificates -/

/-- `multiKeyPrfReduction` preserves the evaluation-query budget `qEval`. -/
theorem multiKeyPrfReduction_queryBound {Key In Out : Type}
    [DecidableEq In] [Fintype Out] [Nonempty Out]
    (keyGen : ProbComp Key) (eval : Key → In → Out) (Q : ℕ)
    {P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool} {qEval : ℕ}
    (hP : P.IsQueryBounded qEval) :
    (multiKeyPrfReduction keyGen eval Q P).IsQueryBounded qEval := by
  cases Q with
  | zero => exact OracleComp.IsCostBounded.pure false qEval
  | succ q =>
    simp only [multiKeyPrfReduction]
    refine ProbOracleComp.isCostBounded_sample_bind fun slotStar => ?_
    have hsim : ((ProbOracleComp.simulateState (redHandler keyGen eval slotStar.val) P).run
        ⟨[], []⟩).IsQueryBounded qEval := by
      simpa only [Nat.one_mul] using ProbOracleComp.simulateState_isQueryBounded
        (redHandler keyGen eval slotStar.val) (k := 1) (fun qry st => by
          simp only [redHandler]
          split_ifs
          · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
          · exact (ProbOracleComp.IsQueryBounded.query qry.input).bind_pure
          · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
        hP ⟨[], []⟩
    exact hsim.bind_zero_right fun ⟨res, _⟩ => .pure res 0

/-- `multiKeyPrfReduction` preserves any input-domain predicate `p : In → Prop`. -/
theorem multiKeyPrfReduction_queriesSatisfy {Key In Out : Type}
    [DecidableEq In] [Fintype Out] [Nonempty Out]
    (keyGen : ProbComp Key) (eval : Key → In → Out) (Q : ℕ) {p : In → Prop}
    {P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool}
    (hP : P.QueriesSatisfy fun q => p q.input) :
    (multiKeyPrfReduction keyGen eval Q P).QueriesSatisfy p := by
  cases Q with
  | zero => exact OracleComp.QueriesSatisfy.pure false
  | succ q =>
    simp only [multiKeyPrfReduction]
    refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun slotStar => ?_
    have hsim := hP.simulateState (p' := p) (redHandler keyGen eval slotStar.val)
      (fun qry hqry st => by
        simp only [redHandler]
        split_ifs
        · exact ProbOracleComp.QueriesSatisfy.sample _
        · exact (ProbOracleComp.QueriesSatisfy.query hqry).bind fun y =>
            OracleComp.QueriesSatisfy.pure (y, st)
        · exact ProbOracleComp.QueriesSatisfy.sample _) ⟨[], []⟩
    exact hsim.bind fun ⟨res, _⟩ => OracleComp.QueriesSatisfy.pure res

/-! ### Hybrid analysis -/

/-- Filtering out entries for key `slot` leaves `List.lookup` unchanged at any key `i ≠ slot`. -/
theorem lookup_filter_bne_eq {β : Type*} (l : List (ℕ × β)) {i slot : ℕ} (hne : i ≠ slot) :
    (l.filter fun p => p.1 != slot).lookup i = l.lookup i := by
  have hpred : (fun p : ℕ × β => p.1 != slot) = fun p => !([slot].contains p.1) := by
    funext ⟨k, _⟩
    simp only [bne, List.contains_cons, List.contains_nil, Bool.or_false]
  rw [hpred, List.lookup_filter_not_contains]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne.mpr hne,
    Bool.false_eq_true, ↓reduceIte]

private lemma lookup_caches_update {In Out : Type} (caches : List (ℕ × List (In × Out)))
    (slot : ℕ) (tbl' : List (In × Out)) :
    (fun i => (((slot, tbl') :: caches.filter fun p => p.1 != slot).lookup i).getD []) =
      Function.update (fun i => (caches.lookup i).getD []) slot tbl' := by
  funext i
  by_cases hi : i = slot
  · subst hi
    simp only [List.lookup_cons_eq_ite, ↓reduceIte, Option.getD_some, Function.update_self]
  · simp only [List.lookup_cons_eq_ite, hi, ↓reduceIte, lookup_filter_bne_eq caches hi,
      Function.update_of_ne hi]

section HybridProof

variable {Key In Out : Type} [DecidableEq In] [Fintype Out] [Nonempty Out]

private structure FunState (Key In Out : Type) where
  keys : Oracle.Table ℕ Key
  caches : ℕ → List (In × Out)

private def toFunState (st : MultiKeyPrfState Key In Out) : FunState Key In Out :=
  ⟨Oracle.Table.ofList st.keys, fun i => (st.caches.lookup i).getD []⟩

private noncomputable def funEvalIdeal (slot : ℕ) (x : In) (fs : FunState Key In Out) :
    PMF (Out × FunState Key In Out) :=
  match (fs.caches slot).lookup x with
  | some y => PMF.pure (y, fs)
  | none => (PMF.uniformOfFintype Out).bind fun y =>
      PMF.pure (y, { fs with caches := Function.update fs.caches slot ((x, y) :: fs.caches slot) })

private noncomputable def funEvalReal (keyGen : ProbComp Key) (eval : Key → In → Out)
    (slot : ℕ) (x : In) (fs : FunState Key In Out) : PMF (Out × FunState Key In Out) :=
  match fs.keys.get slot with
  | some k => PMF.pure (eval k x, fs)
  | none => keyGen.eval.bind fun k =>
      PMF.pure (eval k x, { fs with keys := fs.keys.set slot k })

private noncomputable def funHybridOracle (keyGen : ProbComp Key) (eval : Key → In → Out)
    (k : ℕ) (qry : MultiKeyPrfQuery In) : StateT (FunState Key In Out) PMF Out := fun fs =>
  if qry.slot < k then funEvalIdeal qry.slot qry.input fs
  else funEvalReal keyGen eval qry.slot qry.input fs

private noncomputable def hybridOracle (keyGen : ProbComp Key) (eval : Key → In → Out)
    (k : ℕ) (qry : MultiKeyPrfQuery In) :
    StateT (MultiKeyPrfState Key In Out) ProbComp Out := fun st =>
  if qry.slot < k then evalIdealSlot qry.slot qry.input st
  else evalRealSlot keyGen eval qry.slot qry.input st

private noncomputable def hybridExp (keyGen : ProbComp Key) (eval : Key → In → Out)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) (k : ℕ) : Experiment :=
  Prod.fst <$> ((P.runState (hybridOracle keyGen eval k)).run ⟨[], []⟩)

private noncomputable def redSlotProg (keyGen : ProbComp Key) (eval : Key → In → Out)
    (s : ℕ) (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) :
    ProbOracleComp (fun _ : In => Out) Bool := do
  let (res, _) ← (ProbOracleComp.simulateState (redHandler keyGen eval s) P).run ⟨[], []⟩
  return res

private lemma evalIdealSlot_map_funState
    (fkeys : List (ℕ × Key) → Oracle.Table ℕ Key)
    (fcaches : (ℕ → List (In × Out)) → ℕ → List (In × Out))
    (slot : ℕ) (x : In) (st : MultiKeyPrfState Key In Out)
    (hread : fcaches (fun i => (st.caches.lookup i).getD []) slot =
      (st.caches.lookup slot).getD [])
    (hupd : ∀ tbl',
      fcaches (Function.update (fun i => (st.caches.lookup i).getD []) slot tbl') =
        Function.update (fcaches (fun i => (st.caches.lookup i).getD [])) slot tbl') :
    ((evalIdealSlot slot x st).eval).map
        (fun (a, st') => (a, (⟨fkeys st'.keys, fcaches fun i => (st'.caches.lookup i).getD []⟩ :
          FunState Key In Out))) =
      funEvalIdeal slot x ⟨fkeys st.keys, fcaches fun i => (st.caches.lookup i).getD []⟩ := by
  simp only [evalIdealSlot, funEvalIdeal, hread]
  cases ((st.caches.lookup slot).getD []).lookup x with
  | some y => simp only [pmf_norm]
  | none => simp only [pmf_norm, ProbComp.eval_uniform, lookup_caches_update, hupd]

omit [DecidableEq In] [Fintype Out] [Nonempty Out] in
private lemma evalRealSlot_map_funState (keyGen : ProbComp Key) (eval : Key → In → Out)
    (fkeys : Oracle.Table ℕ Key → Oracle.Table ℕ Key)
    (fcaches : List (ℕ × List (In × Out)) → ℕ → List (In × Out))
    (slot : ℕ) (x : In) (st : MultiKeyPrfState Key In Out)
    (hread : (fkeys (Oracle.Table.ofList st.keys)).get slot = st.keys.lookup slot)
    (hupd : ∀ k,
      fkeys ((Oracle.Table.ofList st.keys).set slot k) =
        (fkeys (Oracle.Table.ofList st.keys)).set slot k) :
    ((evalRealSlot keyGen eval slot x st).eval).map
        (fun (a, st') => (a, (⟨fkeys (Oracle.Table.ofList st'.keys), fcaches st'.caches⟩ :
          FunState Key In Out))) =
      funEvalReal keyGen eval slot x ⟨fkeys (Oracle.Table.ofList st.keys), fcaches st.caches⟩ := by
  simp only [evalRealSlot, funEvalReal, hread]
  cases st.keys.lookup slot with
  | some k => simp only [pmf_norm]
  | none => simp only [pmf_norm, Oracle.Table.ofList_cons, hupd]

private lemma eval_hybridExp_eq_fun (keyGen : ProbComp Key) (eval : Key → In → Out)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) (k : ℕ) :
    (hybridExp keyGen eval P k).eval =
      (ProbOracleComp.runWith (funHybridOracle keyGen eval k) P ⟨∅, fun _ => []⟩).map Prod.fst := by
  have hstep : ∀ qry st,
      ((hybridOracle keyGen eval k qry st).eval).map (fun (a, st') => (a, toFunState st')) =
        funHybridOracle keyGen eval k qry (toFunState st) := fun qry st => by
    simp only [hybridOracle, funHybridOracle, toFunState]
    split_ifs
    · exact evalIdealSlot_map_funState Oracle.Table.ofList id qry.slot qry.input st rfl
        (fun _ => rfl)
    · exact evalRealSlot_map_funState keyGen eval id (fun cs i => (cs.lookup i).getD [])
        qry.slot qry.input st rfl (fun _ => rfl)
  have hmap := ProbOracleComp.runWith_map_state
    (oracle := fun qry st => (hybridOracle keyGen eval k qry st).eval)
    (oracle' := funHybridOracle keyGen eval k) toFunState hstep P ⟨[], []⟩
  simp only [toFunState, Oracle.Table.ofList_nil, List.lookup_nil, Option.getD_none] at hmap
  simp only [hybridExp, ProbComp.eval_map, ProbOracleComp.eval_runState, ← hmap, PMF.map_comp,
    Function.comp_def]

private def reprIdealFun (s : ℕ) (st : MultiKeyPrfState Key In Out × List (In × Out)) :
    FunState Key In Out :=
  ⟨Oracle.Table.ofList st.1.keys,
    Function.update (fun i => (st.1.caches.lookup i).getD []) s st.2⟩

private lemma eval_redSlot_ideal (keyGen : ProbComp Key) (eval : Key → In → Out) (s : ℕ)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) :
    (prfExperiment keyGen eval (redSlotProg keyGen eval s P) true).eval =
      (hybridExp keyGen eval P (s + 1)).eval := by
  rw [eval_hybridExp_eq_fun]
  let O := memoize (m := ProbComp) (Key := In) fun _ => ProbComp.uniform Out
  have hrun : (prfExperiment keyGen eval (redSlotProg keyGen eval s P) true).eval =
      (ProbOracleComp.runWith (fun qry st =>
        ((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
          (((redHandler keyGen eval s qry).run st.1).runState O).run st.2).eval)
        P (⟨[], []⟩, [])).map Prod.fst := by
    simp only [prfExperiment, ↓reduceIte, redSlotProg, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
      ProbOracleComp.runState_simulateState, ProbComp.eval_map, ProbComp.eval_bind,
      ProbOracleComp.eval_runState, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    rfl
  rw [hrun]
  have hstep : ∀ qry st,
      (((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
        (((redHandler keyGen eval s qry).run st.1).runState O).run st.2).eval).map
          (fun (a, st') => (a, reprIdealFun s st')) =
        funHybridOracle keyGen eval (s + 1) qry (reprIdealFun s st) := by
    intro qry ⟨st, tbl⟩
    simp only [StateT.run, redHandler, funHybridOracle, reprIdealFun]
    split_ifs with hlt hlt1 heq <;> try omega
    · simp only [ProbOracleComp.runState_sample, StateT.lift, pmf_norm]
      simpa only [PMF.map, Function.comp_def] using
        evalIdealSlot_map_funState Oracle.Table.ofList (fun f => Function.update f s tbl)
          qry.slot qry.input st (Function.update_of_ne (Nat.ne_of_lt hlt) _ _)
          (fun _ => Function.update_comm (Nat.ne_of_lt hlt) _ _ _)
    · subst heq
      have hbody : ((ProbOracleComp.query qry.input >>= fun y => pure (y, st)).runState O).run
          tbl = O qry.input tbl >>= fun r => pure ((r.1, st), r.2) := by
        simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
          ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure]
        rfl
      change (((fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
          (((ProbOracleComp.query qry.input >>= fun y => pure (y, st)).runState O).run
            tbl)).eval).map _ = _
      rw [hbody]
      simp only [O, memoize, funEvalIdeal, Function.update_self]
      cases tbl.lookup qry.input with
      | some y => simp only [pmf_norm]
      | none => simp only [pmf_norm, ProbComp.eval_uniform, Function.update_idem]
    · simp only [ProbOracleComp.runState_sample, StateT.lift, pmf_norm]
      simpa only [PMF.map, Function.comp_def, id_eq] using
        evalRealSlot_map_funState keyGen eval id
          (fun cs => Function.update (fun i => (cs.lookup i).getD []) s tbl)
          qry.slot qry.input st rfl (fun _ => rfl)
  have hmap := ProbOracleComp.runWith_map_state _ _ (reprIdealFun s) hstep P (⟨[], []⟩, [])
  simp only [reprIdealFun, Oracle.Table.ofList_nil, List.lookup_nil, Option.getD_none,
    Function.update_eq_self] at hmap
  rw [← hmap, PMF.map_comp]
  rfl

private noncomputable def keyROPkg (eval : Key → In → Out) (s : ℕ) :
    OraclePkg (RandomOracle.ROSpec ℕ Key) (fun _ : MultiKeyPrfQuery In => Out)
      (ℕ → List (In × Out)) where
  handle qry cs :=
    if qry.slot < s then
      (fun (y, tbl') => (y, Function.update cs qry.slot tbl')) <$>
        ProbOracleComp.sample (memoize (fun _ => ProbComp.uniform Out) qry.input (cs qry.slot))
    else
      (fun k => (eval k qry.input, cs)) <$>
        ProbOracleComp.query (RandomOracle.ROQuery.get qry.slot)

private lemma eval_keyROPkg_eq_fun (keyGen : ProbComp Key) (eval : Key → In → Out) (s : ℕ)
    (O : (q : RandomOracle.ROQuery ℕ) →
      StateT (Oracle.Table ℕ Key) ProbComp (RandomOracle.ROSpec ℕ Key q))
    (hO : ∀ i, O (.get i) = RandomOracle.roLazy (fun _ => keyGen) (.get i))
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) (t₀ : Oracle.Table ℕ Key) :
    (ProbComp.eval ((((keyROPkg eval s).simulate P (fun _ => [])).runState O).run t₀)).map
        (fun x => x.1.1) =
      (ProbOracleComp.runWith (funHybridOracle keyGen eval s) P
        ⟨t₀, fun _ => []⟩).map Prod.fst := by
  rw [OraclePkg.runState_simulate, ProbComp.eval_map, ProbOracleComp.eval_runState, PMF.map_comp]
  have hmap := ProbOracleComp.runWith_map_state
    (fun q st => ProbComp.eval ((keyROPkg eval s).attach O q st))
    (funHybridOracle keyGen eval s) (fun st => ⟨st.2, st.1⟩)
    (fun qry ⟨cs, t⟩ => by
      change (ProbComp.eval (((keyROPkg eval s).attach O qry).run (cs, t))).map _ = _
      rw [OraclePkg.run_attach]
      change (ProbComp.eval ((fun x => (x.1.1, (x.1.2, x.2))) <$>
        (((keyROPkg eval s).handle qry cs).runState O).run t)).map _ = _
      simp only [keyROPkg, funHybridOracle]
      split_ifs
      · simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
          StateT.run_lift, funEvalIdeal, memoize]
        cases (cs qry.slot).lookup qry.input <;>
          simp [pmf_norm, ProbComp.eval_uniform, Function.update_eq_self]
        rfl
      · simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
          hO, RandomOracle.run_roLazy_get, funEvalReal]
        cases t.get qry.slot <;> simp [pmf_norm]
        rfl)
    P (fun _ => [], t₀)
  simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) hmap

private def reprRealFun (s : ℕ) (k : Key) (st : MultiKeyPrfState Key In Out) :
    FunState Key In Out :=
  ⟨(Oracle.Table.ofList st.keys).set s k, fun i => (st.caches.lookup i).getD []⟩

private lemma eval_redSlot_real_fixed (keyGen : ProbComp Key) (eval : Key → In → Out)
    (s : ℕ) (k : Key) (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) :
    ((redSlotProg keyGen eval s P).run fun x => pure (eval k x)).eval =
      (ProbOracleComp.runWith (funHybridOracle keyGen eval s) P
        ⟨(∅ : Oracle.Table ℕ Key).set s k, fun _ => []⟩).map Prod.fst := by
  have hrun : ((redSlotProg keyGen eval s P).run fun x => pure (eval k x)).eval =
      (ProbOracleComp.runWith (fun qry st =>
        (((redHandler keyGen eval s qry).run st).run fun x => pure (eval k x)).eval)
        P ⟨[], []⟩).map Prod.fst := by
    simp only [redSlotProg, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbOracleComp.run_simulateState, ProbComp.eval_bind, ProbOracleComp.eval_runState,
      ProbComp.eval_pure]
    rfl
  rw [hrun]
  have hstep : ∀ qry st,
      ((((redHandler keyGen eval s qry).run st).run fun x => pure (eval k x)).eval).map
          (fun (a, st') => (a, reprRealFun s k st')) =
        funHybridOracle keyGen eval s qry (reprRealFun s k st) := by
    intro qry st
    simp only [StateT.run, redHandler, funHybridOracle, reprRealFun]
    split_ifs with hlt heq
    · simp only [ProbOracleComp.run_sample]
      exact evalIdealSlot_map_funState (fun ks => (Oracle.Table.ofList ks).set s k)
        id qry.slot qry.input st rfl (fun _ => rfl)
    · subst heq
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
        funEvalReal, Oracle.Table.get_set_self, pmf_norm]
    · simp only [ProbOracleComp.run_sample]
      exact evalRealSlot_map_funState keyGen eval (fun t => t.set s k)
        (fun cs i => (cs.lookup i).getD []) qry.slot qry.input st
        (Oracle.Table.get_set_of_ne _ k heq) (fun _ => Oracle.Table.set_comm _ heq _ _)
  have hmap := ProbOracleComp.runWith_map_state _ _ (reprRealFun s k) hstep P ⟨[], []⟩
  simp only [reprRealFun, Oracle.Table.ofList_nil, List.lookup_nil, Option.getD_none] at hmap
  rw [← hmap, PMF.map_comp]
  rfl

private lemma eval_redSlot_real (keyGen : ProbComp Key) (eval : Key → In → Out) (s : ℕ)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) :
    (prfExperiment keyGen eval (redSlotProg keyGen eval s P) false).eval =
      (hybridExp keyGen eval P s).eval := by
  have hEL := congrArg (PMF.map Prod.fst) <|
    RandomOracle.eval_ro_eager_eq_lazy (fun _ => keyGen)
      (ProbOracleComp.query (RandomOracle.ROQuery.sample s) >>= fun _ =>
        (keyROPkg eval s).simulate P (fun _ => [])) ∅
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
    RandomOracle.run_roEager_sample, RandomOracle.run_roLazy_sample, Oracle.Table.get_empty,
    bind_assoc, pure_bind, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp,
    Function.comp_def] at hEL
  simp only [eval_keyROPkg_eq_fun keyGen eval s _ (RandomOracle.roEager_get _),
    eval_keyROPkg_eq_fun keyGen eval s _ (fun _ => rfl)] at hEL
  simpa only [prfExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    eval_redSlot_real_fixed, eval_hybridExp_eq_fun] using hEL

private lemma eval_multiKeyPrfReduction_eq_uniform (keyGen : ProbComp Key) (eval : Key → In → Out)
    (q : ℕ) (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool) (b : Bool) :
    (prfExperiment keyGen eval (multiKeyPrfReduction keyGen eval (q + 1) P) b).eval =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun s =>
        (hybridExp keyGen eval P (if b then s.val + 1 else s.val)).eval := by
  have hred : multiKeyPrfReduction keyGen eval (q + 1) P =
      ProbOracleComp.sample (ProbComp.unifFin q) >>= fun s =>
        redSlotProg keyGen eval s.val P := rfl
  rw [hred]
  cases b with
  | false =>
    simp only [prfExperiment, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_unifFin]
    pmf_swap with s
    simpa only [prfExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using
      eval_redSlot_real keyGen eval s.val P
  | true =>
    simp only [prfExperiment, ↓reduceIte, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, pmf_norm,
      ProbComp.eval_unifFin]
    congr 1 with s : 1
    simpa only [prfExperiment, ↓reduceIte, ProbComp.eval_map] using
      eval_redSlot_ideal keyGen eval s.val P

end HybridProof

/-- **Exact `Q`-key adaptive PRF hybrid identity:** for any program querying only slots `< Q`,
switching all `Q` keys from real `eval` to independent lazy uniform random functions has advantage
equal to `Q * prfAdvantage` of `multiKeyPrfReduction`. -/
theorem multiKeyPrf_advantage_eq {Key In Out : Type}
    [DecidableEq In] [Fintype Out] [Nonempty Out]
    (keyGen : ProbComp Key) (eval : Key → In → Out) (Q : ℕ)
    (P : ProbOracleComp (fun _ : MultiKeyPrfQuery In => Out) Bool)
    (hSlots : P.QueriesSatisfy fun q => q.slot < Q) :
    Experiment.advantage
        (multiKeyPrfExperiment keyGen eval P false)
        (multiKeyPrfExperiment keyGen eval P true) =
      (Q : ℝ≥0) * prfAdvantage keyGen eval (multiKeyPrfReduction keyGen eval Q P) := by
  cases Q with
  | zero =>
    have hcongr : (P.runState fun q st => evalRealSlot keyGen eval q.slot q.input st) =
        P.runState fun q st => evalIdealSlot q.slot q.input st :=
      OracleComp.QueriesSatisfy.interpret_congr hSlots fun q hq => by
        cases q with
        | inl _ => rfl
        | inr qry => exact absurd hq (Nat.not_lt_zero qry.slot)
    simp only [multiKeyPrfExperiment, Bool.false_eq_true, ↓reduceIte, hcongr, Experiment.advantage,
      Game.advantage_self, Nat.cast_zero, zero_mul]
  | succ q =>
    have h0_oracle : hybridOracle keyGen eval 0 =
        fun q st => evalRealSlot keyGen eval q.slot q.input st :=
      funext fun qry => funext fun st => by simp only [hybridOracle, Nat.not_lt_zero, ↓reduceIte]
    have h0 : (hybridExp keyGen eval P 0).eval =
        (multiKeyPrfExperiment keyGen eval P false).eval := by
      simp only [hybridExp, h0_oracle, multiKeyPrfExperiment, Bool.false_eq_true, ↓reduceIte]
    have h1 : (hybridExp keyGen eval P (q + 1)).eval =
        (multiKeyPrfExperiment keyGen eval P true).eval := by
      have hcongr : P.runState (hybridOracle keyGen eval (q + 1)) =
          P.runState fun q st => evalIdealSlot q.slot q.input st :=
        OracleComp.QueriesSatisfy.interpret_congr hSlots fun q hq => by
          cases q with
          | inl _ => rfl
          | inr qry =>
            simp only [Sum.elim_inr] at hq
            change hybridOracle keyGen eval (q + 1) qry = fun st =>
              evalIdealSlot qry.slot qry.input st
            funext st
            simp only [hybridOracle, hq, ↓reduceIte]
      simp only [hybridExp, multiKeyPrfExperiment, ↓reduceIte, hcongr]
    have havg := Game.advantage_hybrid_average
      (fun k => (hybridExp keyGen eval P k).eval) (q + 1) (q + 1) le_rfl
    simp only [Fin.is_lt, ↓reduceIte] at havg
    rw [Experiment.advantage, ← h0, ← h1, havg, prfAdvantage, Experiment.advantage,
      eval_multiKeyPrfReduction_eq_uniform keyGen eval q P false,
      eval_multiKeyPrfReduction_eq_uniform keyGen eval q P true]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let evalZero : Unit → ℕ → Bool := fun _ _ => false
    let P2 : ProbOracleComp (fun _ : MultiKeyPrfQuery ℕ => Bool) Bool := do
      let a ← ProbOracleComp.query ⟨0, 0⟩
      let b ← ProbOracleComp.query ⟨1, 0⟩
      return !a && !b
    (multiKeyPrfReduction (pure ()) evalZero 2 P2).IsQueryBounded 2 ∧
    (multiKeyPrfReduction (pure ()) evalZero 2 P2).QueriesSatisfy (fun n => n = 0) ∧
    Experiment.advantage (multiKeyPrfExperiment (pure ()) evalZero P2 false)
      (multiKeyPrfExperiment (pure ()) evalZero P2 true) = 3 / 4 ∧
    prfAdvantage (pure ()) evalZero (multiKeyPrfReduction (pure ()) evalZero 2 P2) = 3 / 8 ∧
    Experiment.advantage (multiKeyPrfExperiment (pure ()) evalZero (pure true) false)
      (multiKeyPrfExperiment (pure ()) evalZero (pure true) true) = 0 := by
  intro evalZero P2
  have hqb2 : P2.IsQueryBounded 2 :=
    ProbOracleComp.isCostBounded_query_bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure
  have hsat2 : P2.QueriesSatisfy fun q => q.input = 0 :=
    (ProbOracleComp.QueriesSatisfy.query (p := fun q : MultiKeyPrfQuery ℕ => q.input = 0)
      (q := ⟨0, 0⟩) rfl).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (p := fun q : MultiKeyPrfQuery ℕ => q.input = 0)
        (q := ⟨1, 0⟩) rfl).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
  have hslots2 : P2.QueriesSatisfy fun q => q.slot < 2 :=
    (ProbOracleComp.QueriesSatisfy.query (p := fun q : MultiKeyPrfQuery ℕ => q.slot < 2)
      (q := ⟨0, 0⟩) (by decide)).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (p := fun q : MultiKeyPrfQuery ℕ => q.slot < 2)
        (q := ⟨1, 0⟩) (by decide)).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
  have hadv2 : Experiment.advantage (multiKeyPrfExperiment (pure ()) evalZero P2 false)
      (multiKeyPrfExperiment (pure ()) evalZero P2 true) = 3 / 4 := by
    have hreal : (multiKeyPrfExperiment (pure ()) evalZero P2 false).eval = PMF.pure true := by
      simp only [multiKeyPrfExperiment, Bool.false_eq_true, ↓reduceIte, P2,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
        StateT.run_bind, StateT.run_pure]
      simp only [StateT.run, evalRealSlot, evalZero, List.lookup_nil, List.lookup_cons,
        show (1 == 0) = false by decide, Bool.not_false, Bool.and_true, pmf_norm]
    have hideal : (multiKeyPrfExperiment (pure ()) evalZero P2 true).eval =
        (PMF.uniformOfFintype Bool).bind fun a =>
          (PMF.uniformOfFintype Bool).map fun b => !a && !b := by
      simp only [multiKeyPrfExperiment, ↓reduceIte, P2, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure]
      simp only [StateT.run, evalIdealSlot, List.lookup_nil, Option.getD_none, List.filter_nil,
        List.lookup_cons, show (1 == 0) = false by decide, pmf_norm, ProbComp.eval_uniform]
      rfl
    have hmass : ((PMF.uniformOfFintype Bool).bind fun a =>
        (PMF.uniformOfFintype Bool).map fun b => !a && !b) true = 1 / 4 := by
      rw [PMF.bind_apply, tsum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, PMF.map_apply, tsum_bool,
        Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, reduceCtorEq, ↓reduceIte,
        mul_zero, add_zero, one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    apply NNReal.eq
    rw [Experiment.coe_advantage, hreal, hideal, PMF.pure_apply_self, hmass]
    norm_num
  have hhyb := multiKeyPrf_advantage_eq (pure ()) evalZero 2 P2 hslots2
  refine ⟨multiKeyPrfReduction_queryBound (pure ()) evalZero 2 hqb2,
    multiKeyPrfReduction_queriesSatisfy (pure ()) evalZero 2 hsat2, hadv2, ?_, ?_⟩
  · rw [hadv2] at hhyb
    have hhyb' : ((3 / 4 : ℝ≥0) : ℝ) = (2 : ℝ) *
        (prfAdvantage (pure ()) evalZero (multiKeyPrfReduction (pure ()) evalZero 2 P2) : ℝ) := by
      exact_mod_cast hhyb
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_ofNat] at hhyb' ⊢
    linarith
  · simpa only [Nat.cast_zero, zero_mul] using
      multiKeyPrf_advantage_eq (pure ()) evalZero 0 (pure true)
        (OracleComp.QueriesSatisfy.pure true)

end Cslib.Crypto.PRF
