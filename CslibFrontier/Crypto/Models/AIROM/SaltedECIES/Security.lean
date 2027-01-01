/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# BF-ROM and AI-ROM Security Bounds for Salted Hashed-ElGamal / ECIES

This module reduces single-challenge salted hashed-ElGamal / ECIES (`IND$-CPA` and left-vs-right
`IND-CPA`) in the `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` to the query-extraction `CDH` experiment
`saltedECIESExtractCDHExperiment` built on `saltedCDHExperiment`.

In the `(P, T)`-`BF-ROM`, fixed challenge coordinates `(a, x • g, r • g, (r * x) • g) ∈ O.fixed`
are split before the left-vs-right triangle inequality so both `IND$-CPA` and `IND-CPA` pay
`P / (|Salt| * q ^ 2)` once (plus `2 * T` respectively `4 * T` times the extraction success
probability).

The `(S, T)`-`AI-ROM` theorems `airom_saltedECIESRealRand_of_cdh_le` and
`airom_saltedECIESLR_of_cdh_le` are intermediate reduction steps, not standalone computational
security theorems: their `hcdh` hypothesis directly bounds the proof-built extraction game
`saltedECIESExtractCDHExperiment q g T (A.online σ)` for a computationally unbounded
`AIROMAdversary` without an adversary efficiency class or reduction efficiency certificate.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedECIES.eciesToCDH`: black-box `2 * T`-query `CDH` reduction using
  `ProbOracleComp.simulateState` and `OracleComp.traceHandler`.
* `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESExtractCDHExperiment`: query-extraction `CDH`
  experiment running `saltedCDHExperiment` on `eciesToCDH`.

## Main results

* `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_eciesToCDH`: query budget `2 * T`.
* `Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESRealRand_le`,
  `Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESLR_le`: concrete `(P, T)`-`BF-ROM` bounds.
* `Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESRealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESLR_of_cdh_le`: concrete `(S, T)`-`AI-ROM`
  reduction steps conditioned on an extraction-game bound.
-/

namespace Cslib.Crypto.AIROM.SaltedECIES

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### The `eciesToCDH` Reduction -/

/-- Black-box `2 * T`-query `CDH` reduction from a two-stage salted hashed-ElGamal adversary:
runs stage 1 with `OracleComp.traceHandler` logging queries, feeds stage 2 a fresh uniform
ciphertext while continuing to log, and outputs the fourth coordinate of a uniformly chosen logged
query via `List.getD`. -/
@[expose] public noncomputable def eciesToCDH {Salt G State Req : Type} [Zero G] {mLen : ℕ}
    (T : ℕ) (B : SaltedECIESOnline Salt G State Req mLen) :
    Salt × G × G → ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G :=
  fun (a, pk, u) =>
    match T with
    | 0 => pure 0
    | t + 1 =>
      let trace := OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedECIESDomain Salt G => BitString mLen))
        (fun d _ => [d])
      ((ProbOracleComp.simulateState trace (B (a, pk, none))).run [] >>= fun (r1, l1) =>
        match r1 with
        | Sum.inr _ => pure l1
        | Sum.inl (_, st) => do
          let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
          let (_, l2) ←
            (ProbOracleComp.simulateState trace (B (a, pk, some (st, (u, ct))))).run l1
          pure l2) >>= fun log =>
        ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun i =>
          pure ((log.map fun (_, _, _, w) => w).getD i.val 0)

/-- `eciesToCDH T B` makes at most `2 * T` random-oracle queries whenever `B` is `T`-query
bounded per stage. -/
public theorem isQueryBounded_eciesToCDH {Salt G State Req : Type} [Zero G] {mLen T : ℕ}
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : Salt × G × G) :
    (eciesToCDH T B c).IsQueryBounded (2 * T) := by
  rcases c with ⟨a, pk, u⟩
  cases T with
  | zero => exact .pure 0 0
  | succ t =>
    unfold eciesToCDH
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query (spec := fun _ : SaltedECIESDomain Salt G => BitString mLen))
      (fun d _ => [d])
    have htrace (d : SaltedECIESDomain Salt G) (l : List (SaltedECIESDomain Salt G)) :
        (trace d l).IsQueryBounded 1 := by
      simp only [trace, OracleComp.traceHandler_apply, map_eq_pure_bind]
      exact (IsQueryBounded.query d).bind fun _ => .pure _ 0
    have hpick (log : List (SaltedECIESDomain Salt G)) :
        (ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun i =>
          (pure ((log.map fun (_, _, _, w) => w).getD i.val 0) :
            ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G)
        ).IsQueryBounded 0 :=
      ((IsQueryBounded.sample _).bind fun _ => .pure _ 0).mono (Nat.zero_add _).le
    refine (((simulateState_isQueryBounded trace htrace (hB (a, pk, none)) []).bind (m := t + 1)
      fun ⟨r1, l1⟩ => ?_).mono (by omega) |>.bind (m := 0) hpick).mono (Nat.add_zero _).le
    dsimp only
    cases r1 with
    | inr _ => exact .pure l1 (t + 1)
    | inl p =>
      exact ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := t + 1) fun ct =>
        ((simulateState_isQueryBounded trace htrace
          (hB (a, pk, some (p.2, (u, ct)))) l1).mono (by omega) |>.bind (m := 0)
          fun ⟨_, l2⟩ => .pure l2 0).mono (Nat.add_zero _).le).mono (Nat.zero_add _).le

/-- Query-extraction `CDH` experiment running `saltedCDHExperiment q g` on `eciesToCDH T B`. -/
@[expose] public noncomputable def saltedECIESExtractCDHExperiment
    {Salt G State Req : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [AddCommGroup G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (T : ℕ)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool :=
  saltedCDHExperiment q g (eciesToCDH T B)

/-! ### Fixed-Challenge Reduction Helpers -/

section CoreReduction

variable {Salt G State Req : Type} {q mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def coreLoop (sel : Req → BitString mLen) (a : Salt) (pk u : G)
    (y : BitString mLen) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) ((Req × State) ⊕ Bool) := do
  match ← B (a, pk, none) with
  | Sum.inr b => pure (Sum.inr b)
  | Sum.inl (req, st) => B (a, pk, some (st, (u, sel req + y)))

private abbrev queryTrace (Salt G : Type) (mLen : ℕ) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedECIESDomain Salt G => BitString mLen))
    (fun d _ => [d])

private noncomputable def twoStageLog (a : Salt) (pk u : G)
    (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen)
      (List (SaltedECIESDomain Salt G)) :=
  (ProbOracleComp.simulateState (queryTrace Salt G mLen) (B (a, pk, none))).run [] >>=
    fun (r1, l1) => match r1 with
      | Sum.inr _ => pure l1
      | Sum.inl (_, st) => do
        let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
        let (_, l2) ← (ProbOracleComp.simulateState (queryTrace Salt G mLen)
          (B (a, pk, some (st, (u, ct))))).run l1
        pure l2

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem eval_run_trace {α : Type}
    (H : SaltedECIESDomain Salt G → BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) α)
    (init : List (SaltedECIESDomain Salt G)) :
    ProbComp.eval
        (((ProbOracleComp.simulateState (queryTrace Salt G mLen) p).run init).run
          fun d => pure (H d)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun d => PMF.pure (H d)) (fun d _ => [d])) p init := by
  rw [← ProbOracleComp.interpret_pure_eq_eval_run,
    ProbOracleComp.interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem unif_bind_match_add {α β : Type} (μ : PMF α) (fst : α → Sum (Req × State) Bool)
    (sel : Req → BitString mLen) (gInr : α → Bool → PMF β)
    (gInl : α → State → BitString mLen → PMF β) :
    (PMF.uniformOfFintype (BitString mLen)).bind (fun y => μ.bind fun s =>
      match fst s with
      | Sum.inr b => gInr s b
      | Sum.inl (req, st) => gInl s st (sel req + y)) =
    μ.bind fun s => match fst s with
      | Sum.inr b => gInr s b
      | Sum.inl (_, st) => (PMF.uniformOfFintype (BitString mLen)).bind (gInl s st) := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  cases fst s with
  | inr b => simp [PMF.bind_const]
  | inl p => exact Probability.PMF.uniformOfFintype_bind_add_left (sel p.1) (gInl s p.2)

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem eval_run_bind_sum (K : SaltedECIESDomain Salt G → BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen)
      ((Req × State) ⊕ Bool)) :
    (ProbComp.eval (p.run fun d => pure (K d))).bind (fun r' => ProbComp.eval
      ((match r' with | Sum.inr b => pure b | Sum.inl _ => pure false :
        ProbOracleComp _ Bool).run fun d => pure (K d))) =
    (ProbComp.eval (p.run fun d => pure (K d))).map (Sum.elim (fun _ => false) id) :=
  (congrArg _ (funext fun r' => by cases r' <;> simp [run_pure])).trans
    (PMF.bind_pure_comp ..).symm

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem length_twoStageLog_le {T : ℕ} (a : Salt) (pk u : G)
    (H : SaltedECIESDomain Salt G → BitString mLen)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    {l : List (SaltedECIESDomain Salt G)}
    (hl : l ∈ (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).support) :
    l.length ≤ 2 * T := by
  unfold twoStageLog at hl
  rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
  obtain ⟨⟨r1, l1⟩, h1, h2⟩ := hl
  rw [eval_run_trace] at h1
  have hl1 : l1.length ≤ T := by
    simpa only [List.length_nil, zero_add] using
      length_le_of_mem_support_runWith_traceHandler (hB (a, pk, none)) _ _ (fun _ _ => le_rfl) h1
  cases r1 with
  | inr _ =>
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h2
    subst h2
    omega
  | inl p =>
    rw [run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨ct, _, h3⟩ := h2
    rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h3
    obtain ⟨⟨_, l2⟩, h4, h5⟩ := h3
    rw [eval_run_trace] at h4
    have hl2 := length_le_of_mem_support_runWith_traceHandler
      (hB (a, pk, some (p.2, (u, ct)))) _ _ (fun _ _ => le_rfl) h4
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h5
    subst h5
    omega

private theorem prob_hit_le_eciesToCDH [DecidableEq G] {T : ℕ} (a : Salt) (pk u w : G)
    (H : SaltedECIESDomain Salt G → BitString mLen) {B : SaltedECIESOnline Salt G State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d))).toOuterMeasure
        {l | (a, pk, u, w) ∈ l} ≤
      ((2 * T : ℕ) : ℝ≥0∞) *
        (ProbComp.eval ((eciesToCDH T B (a, pk, u)).run fun d => pure (H d))).map
          (fun w' => decide (w' = w)) true := by
  classical
  cases T with
  | zero =>
    refine ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
      Set.disjoint_left.mpr fun l hl hm => ?_).le.trans zero_le
    have h0 : l.length = 0 := Nat.le_zero.mp (length_twoStageLog_le a pk u H hB hl)
    exact List.not_mem_nil (List.length_eq_zero_iff.mp h0 ▸ hm)
  | succ t =>
    rw [← Probability.PMF.bind_pure_decide_apply_true,
      show eciesToCDH (t + 1) B (a, pk, u) = twoStageLog a pk u B >>= fun log =>
        ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun i =>
          pure ((log.map fun (_, _, _, w') => w').getD i.val 0) from rfl,
      run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun l hl => ?_
    by_cases hm : (a, pk, u, w) ∈ l
    · have htake : w ∈ (l.map fun (_, _, _, w') => w').take (2 * t + 2) := by
        rw [List.take_of_length_le (by
          have hl' := length_twoStageLog_le a pk u H hB hl
          simpa only [List.length_map] using hl'.trans (by omega))]
        exact List.mem_map.mpr ⟨(a, pk, u, w), hm, rfl⟩
      simp only [hm, decide_true, PMF.pure_apply_self, run_bind, run_sample, run_pure,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, pmf_norm]
      have hmap : ((PMF.uniformOfFintype (Fin (2 * t + 2))).bind fun i =>
          PMF.pure (decide ((l.map fun (_, _, _, w') => w').getD i.val 0 = w))) =
        ((PMF.uniformOfFintype (Fin (2 * t + 2))).map
          (fun i : Fin (2 * t + 2) => (l.map fun (_, _, _, w') => w').getD i.val 0)).bind
          fun w' => PMF.pure (decide (w' = w)) := by
        rw [PMF.bind_map]
        rfl
      rw [hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
      exact (ENNReal.mul_inv_cancel (by simp : ((2 * t + 2 : ℕ) : ℝ≥0∞) ≠ 0)
        (ENNReal.natCast_ne_top _)).symm.le.trans <|
          mul_le_mul' (by norm_cast) (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 htake)
    · simp [hm]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem evalAgainstOracle_sample3 {P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G] [NeZero q]
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (loop : Salt → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let x ← ProbOracleComp.sample ($ᵗ ZMod q)
      let r ← ProbOracleComp.sample ($ᵗ ZMod q)
      loop a x r) =
    (PMF.uniformOfFintype (Salt × ZMod q × ZMod q)).bind fun t =>
      evalAgainstOracle O.toPMF (loop t.1 t.2.1 t.2.2) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hprod (H : SaltedECIESDomain Salt G → BitString mLen) :
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval ((loop a x r).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (Salt × ZMod q × ZMod q)).bind fun t =>
        ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d)) := by
    refine (congrArg _ (funext fun a => Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (ZMod q × ZMod q))
      fun p => ProbComp.eval ((loop a p.1 p.2).run fun d => pure (H d)))).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Salt × ZMod q × ZMod q))
      fun t => ProbComp.eval ((loop t.1 t.2.1 t.2.2).run fun d => pure (H d))
  exact (congrArg (O.toPMF.bind ·) (funext hprod)).trans (PMF.bind_comm ..)

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem unif_bind_trace_coreLoop (sel : Req → BitString mLen) (a : Salt) (pk u : G)
    (B : SaltedECIESOnline Salt G State Req mLen)
    (H : SaltedECIESDomain Salt G → BitString mLen) :
    ((PMF.uniformOfFintype (BitString mLen)).bind fun y =>
      (ProbComp.eval (((simulateState (queryTrace Salt G mLen)
        (coreLoop sel a pk u y B)).run []).run fun d => pure (H d))).map Prod.snd) =
    ProbComp.eval ((twoStageLog a pk u B).run fun d => pure (H d)) := by
  simp only [coreLoop, simulateState_bind, StateT.run_bind, twoStageLog, run_bind,
    ProbComp.eval_bind, PMF.map_bind]
  refine (congrArg _ (funext fun _ => congrArg _ (funext fun p => by
    cases p.1 <;> simp [simulateState_pure, StateT.run_pure, run_pure, pmf_norm]))).trans <|
    (unif_bind_match_add _ Prod.fst sel (fun z _ => PMF.pure z.2) fun z st ct =>
      (ProbComp.eval (((simulateState (queryTrace Salt G mLen)
        (B (a, pk, some (st, (u, ct))))).run z.2).run fun d => pure (H d))).map Prod.snd).trans <|
    congrArg _ (funext fun p => by cases p.1 <;> simp [run_sample, run_pure, pmf_norm])

private theorem bfrom_unfixed_sel_rand_le {P T : ℕ} [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] (g : G) (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (x r : ZMod q)
    (hfix : (a, x • g, r • g, (r * x) • g) ∉ O.fixed) :
    (Game.advantage (evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B))
      (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B)) : ℝ) ≤
    2 * (T : ℝ) * Pr[evalAgainstOracle O.toPMF
      ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))] := by
  let qStar : SaltedECIESDomain Salt G := (a, x • g, r • g, (r * x) • g)
  let U := PMF.uniformOfFintype (BitString mLen)
  let loop y := coreLoop sel a (x • g) (r • g) y B
  let post : (Req × State) ⊕ Bool → Bool := Sum.elim (fun _ => false) id
  let o (K : SaltedECIESDomain Salt G → BitString mLen) d := (pure (K d) : ProbComp _)
  have hupd : evalAgainstOracle O.toPMF (saltedECIESRealLoop g sel a x r B) = O.toPMF.bind fun H =>
      U.bind fun y => (ProbComp.eval ((loop y).run (o (Function.update H qStar y)))).map post := by
    conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_update_uniform hfix]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedECIESRealLoop, loop, coreLoop,
      run_bind, ProbComp.eval_bind, PMF.map_bind, U, o]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun
      | Sum.inr _ => by simp [post, run_pure, pmf_norm]
      | Sum.inl _ => by
        simp only [qStar, run_bind, run_query, Function.update_self, pure_bind, ProbComp.eval_bind]
        exact eval_run_bind_sum _ _)))
  have hrand (H) : (U.bind fun y => (ProbComp.eval ((loop y).run (o H))).map post) =
      ProbComp.eval ((saltedECIESRandLoop g a x r B).run fun d => pure (H d)) := by
    simp only [saltedECIESRandLoop, loop, coreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind, o]
    refine (congrArg _ (funext fun _ => congrArg _ (funext fun
      | Sum.inr _ => by simp [post, run_pure, pmf_norm]
      | Sum.inl _ => rfl))).trans <|
      (unif_bind_match_add _ id sel (fun _ => PMF.pure) fun _ st ct =>
        (ProbComp.eval ((B (a, x • g, some (st, (r • g, ct)))).run (o H))).map post).trans <|
      congrArg (PMF.bind _) (funext fun
        | Sum.inr _ => by simp [run_pure]
        | Sum.inl _ => by
          simp only [id, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
          exact congrArg (PMF.bind _) (funext fun _ => (eval_run_bind_sum H _).symm))
  rw [← ENNReal.coe_toReal]
  refine (ENNReal.toReal_mono
    (b := ((2 * T : ℕ) : ℝ≥0∞) * (evalAgainstOracle O.toPMF
      ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))) true)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat])
  rw [hupd, evalAgainstOracle]
  simp_rw [← hrand]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans <|
    (tsum_le_tsum fun H => mul_le_mul_right ?_ _).trans_eq (by
      simp only [evalAgainstOracle, run_map, ProbComp.eval_map, PMF.bind_apply,
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => mul_left_comm _ _ _)
  refine (Game.coe_advantage_bind_le_tsum U _ _).trans <|
    (tsum_le_tsum (g := fun y => U y * (ProbComp.eval (((simulateState (queryTrace Salt G mLen)
      (loop y)).run []).run (o H))).toOuterMeasure {z | qStar ∈ z.2}) fun y =>
        mul_le_mul_right ?_ _).trans ?_
  · have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
      (fun d => PMF.pure (Function.update H qStar y d)) (fun d _ => [d]) (qStar ∈ ·)
      (fun hsub hm => hsub hm) fun d _ hd => by
        simp [Function.update_of_ne (Ne.symm (by simpa using hd))]
      ).probOracleComp.closeTo_run (loop y) []).map Prod.fst
    simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
    exact (Game.coe_advantage_map_le_of_closeTo hc.symm post).trans_eq <| by
      rw [← eval_run_trace H (loop y) []]
  · exact (by simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      Set.preimage_ofPred_eq, qStar, U, loop, o] : _ = _).le.trans
      (unif_bind_trace_coreLoop sel a (x • g) (r • g) B H ▸
        prob_hit_le_eciesToCDH a (x • g) (r • g) ((r * x) • g) H hB)

private theorem bfrom_avg_of_unfixed_le {P T : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [NeZero q] (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (loop₀ loop₁ : Salt → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool)
    (B : SaltedECIESOnline Salt G State Req mLen) {c : ℝ} (hc : 0 ≤ c)
    (hunfixed : ∀ a x r, (a, x • g, r • g, (r * x) • g) ∉ O.fixed →
      (Game.advantage (evalAgainstOracle O.toPMF (loop₀ a x r))
        (evalAgainstOracle O.toPMF (loop₁ a x r)) : ℝ) ≤
      c * (T : ℝ) * Pr[evalAgainstOracle O.toPMF
        ((fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g))]) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x ← ProbOracleComp.sample ($ᵗ ZMod q)
        let r ← ProbOracleComp.sample ($ᵗ ZMod q)
        loop₀ a x r))
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x ← ProbOracleComp.sample ($ᵗ ZMod q)
        let r ← ProbOracleComp.sample ($ᵗ ZMod q)
        loop₁ a x r)) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + c * (T : ℝ) *
      (Game.succProbability
        (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T B)) : ℝ) := by
  let f (t : Salt × ZMod q × ZMod q) := (t.1, t.2.1 • g, t.2.2 • g, (t.2.2 * t.2.1) • g)
  have hcard : (Fintype.card (Salt × ZMod q × ZMod q) : ℝ) =
      (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
  rw [evalAgainstOracle_sample3, evalAgainstOracle_sample3, Game.coe_succProbability, show
      saltedECIESExtractCDHExperiment q g T B = (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
        ProbOracleComp.sample ($ᵗ ZMod q) >>= fun x => ProbOracleComp.sample ($ᵗ ZMod q) >>=
          fun r => (fun w => decide (w = (r * x) • g)) <$> eciesToCDH T B (a, x • g, r • g)) by
      simp only [saltedECIESExtractCDHExperiment, saltedCDHExperiment, map_eq_pure_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        congrArg _ (funext fun _ => congrArg pure (decide_eq_decide.mpr Iff.rfl))))),
    evalAgainstOracle_sample3, Probability.PMF.uniformOfFintype_bind_apply_toReal]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, hcard]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun t =>
      (if f t ∈ O.fixed then (1 : ℝ) else 0) + c * (T : ℝ) * Pr[evalAgainstOracle O.toPMF
        ((fun w => decide (w = (t.2.2 * t.2.1) • g)) <$>
          eciesToCDH T B (t.1, t.2.1 • g, t.2.2 • g))])
    fun t _ => by
      by_cases hfix : f t ∈ O.fixed
      · simp only [hfix, ↓reduceIte]
        exact le_add_of_le_of_nonneg (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _))
          (by positivity)
      · simp only [hfix, ↓reduceIte, zero_add]
        exact hunfixed t.1 t.2.1 t.2.2 hfix)
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  rw [Finset.sum_boole]
  exact_mod_cast (Finset.card_le_card_of_injOn f (s := Finset.univ.filter fun t => f t ∈ O.fixed)
    (t := O.fixed) (fun _ ht => (Finset.mem_filter.mp ht).2) fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (hg h.2.1) (hg h.2.2.1))).trans O.card_le

end CoreReduction

/-! ### Public `BF-ROM` and `AI-ROM` Bounds -/

section Bounds

variable {Salt G State : Type} {q mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- **BF-ROM Salted Hashed-ElGamal `IND$-CPA` Bound.** -/
public theorem bfrom_saltedECIESRealRand_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (B : SaltedECIESOnline Salt G State (BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedECIESRealExp q g id) B)
      (bfromGame O (saltedECIESRandExp q g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) *
        (Game.succProbability
          (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T B)) : ℝ) := by
  rw [bfromGame_eq, bfromGame_eq, saltedECIESRealExp, saltedECIESRandExp]
  exact bfrom_avg_of_unfixed_le g hg O (fun a x r => saltedECIESRealLoop g id a x r B)
    (fun a x r => saltedECIESRandLoop g a x r B) B (c := 2) (by norm_num)
    fun a x r hfix => bfrom_unfixed_sel_rand_le g id O hB a x r hfix

/-- **BF-ROM Salted Hashed-ElGamal Left-vs-Right `IND-CPA` Bound.**
Splits `qStar ∈ O.fixed` before the triangle inequality so fixed challenge coordinates are charged
once (`P / (|Salt| * q ^ 2)`) rather than twice. -/
public theorem bfrom_saltedECIESLR_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
    (B : SaltedECIESOnline Salt G State (BitString mLen × BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedECIESLRExp q g false) B)
      (bfromGame O (saltedECIESLRExp q g true) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (T : ℝ) *
        (Game.succProbability
          (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T B)) : ℝ) := by
  simp only [bfromGame_eq, saltedECIESLRExp, saltedECIESRealExp, Bool.false_eq_true, ↓reduceIte]
  exact bfrom_avg_of_unfixed_le g hg O
    (fun a x r => saltedECIESRealLoop g Prod.fst a x r B)
    (fun a x r => saltedECIESRealLoop g Prod.snd a x r B)
    B (c := 4) (by norm_num) fun a x r hfix => by
      have hL := bfrom_unfixed_sel_rand_le g Prod.fst O hB a x r hfix
      have hR := bfrom_unfixed_sel_rand_le g Prod.snd O hB a x r hfix
      have htri : (Game.advantage
          (evalAgainstOracle O.toPMF (saltedECIESRealLoop g Prod.fst a x r B))
          (evalAgainstOracle O.toPMF (saltedECIESRealLoop g Prod.snd a x r B)) : ℝ) ≤
          (Game.advantage
            (evalAgainstOracle O.toPMF (saltedECIESRealLoop g Prod.fst a x r B))
            (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B)) : ℝ) +
          (Game.advantage
            (evalAgainstOracle O.toPMF (saltedECIESRealLoop g Prod.snd a x r B))
            (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B)) : ℝ) := by
        have h := Game.advantage_triangle
          (evalAgainstOracle O.toPMF (saltedECIESRealLoop g Prod.fst a x r B))
          (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B))
          (evalAgainstOracle O.toPMF (saltedECIESRealLoop g Prod.snd a x r B))
        rw [Game.advantage_comm (evalAgainstOracle O.toPMF (saltedECIESRandLoop g a x r B))] at h
        exact_mod_cast h
      linarith

/-- **AI-ROM Salted Hashed-ElGamal `IND$-CPA` Reduction Step.**
Lifts `bfrom_saltedECIESRealRand_le` through `airom_to_bfrom_distinguish_exp_of_le` for any
`1 ≤ P` and `0 < slack`.

**Scope disclosure:** This is an intermediate reduction step, not a standalone computational
security theorem. The hypothesis `hcdh` directly bounds the proof-built query-extraction game
`saltedECIESExtractCDHExperiment q g T (A.online σ)` against every `P`-bit-fixing oracle `O` and
advice string `σ`, for a computationally unbounded `AIROMAdversary` with no efficiency class or
reduction efficiency certificate. -/
public theorem airom_saltedECIESRealRand_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedECIESAdversary Salt G State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability
        (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T (A.online σ))) : ℝ) ≤
          ε) :
    (Game.advantage (saltedECIESRealGame q g A) (saltedECIESRandGame q g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 2 * (T : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedECIESRealExp q g id) (saltedECIESRandExp q g)
    (fun _ hB => isQueryBounded_saltedECIESRealExp g id hB)
    (fun _ hB => (isQueryBounded_saltedECIESRandExp g hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedECIESRealRand_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
      linarith

/-- **AI-ROM Salted Hashed-ElGamal Left-vs-Right `IND-CPA` Reduction Step.**
Lifts `bfrom_saltedECIESLR_le` through `airom_to_bfrom_distinguish_exp_of_le` for any `1 ≤ P` and
`0 < slack`, charging fixed challenge coordinates once (`P / (|Salt| * q ^ 2)`).

**Scope disclosure:** This is an intermediate reduction step, not a standalone computational
security theorem. The hypothesis `hcdh` directly bounds the proof-built query-extraction game
`saltedECIESExtractCDHExperiment q g T (A.online σ)` against every `P`-bit-fixing oracle `O` and
advice string `σ`, for a computationally unbounded `AIROMAdversary` with no efficiency class or
reduction efficiency certificate. -/
public theorem airom_saltedECIESLR_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedECIESAdversary Salt G State (BitString mLen × BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedECIESDomain Salt G) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability
        (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T (A.online σ))) : ℝ) ≤
          ε) :
    (Game.advantage (saltedECIESLRGame q g false A) (saltedECIESLRGame q g true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 4 * (T : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedECIESLRExp q g false) (saltedECIESLRExp q g true)
    (fun _ hB => isQueryBounded_saltedECIESLRExp g false hB)
    (fun _ hB => isQueryBounded_saltedECIESLRExp g true hB)
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedECIESLR_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ 4 * (T : ℝ))
      linarith

end Bounds

end Cslib.Crypto.AIROM.SaltedECIES
