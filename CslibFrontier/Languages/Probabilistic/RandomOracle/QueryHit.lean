/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic

/-!
# Query-membership equivalence between lazy memoization and eager random-oracle logs

For an adaptive probabilistic client querying a uniform random function `Q → V` on finite `Q` and
nonempty finite `V`, testing whether a target point `s : Q` appears among the keys of the
association-list cache produced by `memoize` has the same distribution as sampling an eager table
`table ← uniformOfFintype (Q → V)` and testing whether `s` appears in the `runLog` transcript.

## Main results

* `Cslib.RandomOracle.runWith_memoize_mem_eq_eager_runLog`: equality of query-membership indicator
  distributions between lazy list memoization and eager-table `runLog`.
* `Cslib.RandomOracle.eager_log_any_eq_memoize_any`: equality of arbitrary predicate-hit indicators
  between eager uniform-table query logs and lazy `memoize` cache keys.
* `Cslib.RandomOracle.eager_log_eq_memoize_log`: equality of full prepended query-log distributions
  between an eager uniform table and a lazy `memoize` cache paired with its query log.
-/

public section

open Cslib Probability
open Cslib.Probability.PMF (uniformOfFintype)

namespace Cslib.RandomOracle

/-- The full prepended query-log distribution of an adaptive probabilistic client against an eager
uniform random oracle `Q → V` equals the query-log distribution produced alongside a lazy
`Cslib.memoize` cache starting from `([], [])`. -/
theorem eager_log_eq_memoize_log {Q V α : Type}
    [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
    (prog : ProbOracleComp (fun _ : Q => V) α) :
    (uniformOfFintype (Q → V)).bind (fun table =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
          Prod.snd) =
      (ProbOracleComp.runWith
        (fun q (st : List (Q × V) × List Q) =>
          (Cslib.memoize (fun _ => uniformOfFintype V) q st.1).map fun (v, c') =>
            (v, (c', q :: st.2)))
        prog ([], [])).map fun ⟨_, _, log⟩ => log := by
  let logged := (ProbOracleComp.simulateState
    (OracleComp.traceHandler ProbOracleComp.query fun q _ => [q]) prog).run []
  have heq := interpret_prob_eq_memoize (fun _ : Q => uniformOfFintype V) (Prod.snd <$> logged)
  rw [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] at heq
  have hL (table : Q → V) :
      OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (table q))
          (Prod.snd <$> logged) =
        (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
          Prod.snd := by
    rw [OracleComp.interpret_map, PMF.monad_map_eq_map,
      ProbOracleComp.interpret_simulateState_traceHandler]
    refine congrArg (fun h => (ProbOracleComp.runWith h prog []).map Prod.snd) ?_
    funext q log
    simp only [OracleComp.traceHandler_apply, ProbOracleComp.interpret_query, PMF.monad_map_eq_map,
      PMF.pure_map, List.singleton_append]
  have hR := congrArg (PMF.map fun (_, _, log) => log)
    (ProbOracleComp.runWith_simulateState_traceHandler
      (Cslib.memoize fun _ : Q => uniformOfFintype V) ProbOracleComp.query (fun q _ => [q])
      prog [] [])
  simp only [hL, ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def] at heq
  simp only [PMF.map_comp, Function.comp_def] at hR
  refine heq.trans (hR.trans ?_)
  refine congrArg (fun h : Q → StateT (List (Q × V) × List Q) PMF V =>
    (ProbOracleComp.runWith h prog ([], [])).map (Prod.snd ∘ Prod.snd)) ?_
  funext q ⟨s, log⟩
  simp only [OracleComp.withTrace_apply, ProbOracleComp.runWith_query, PMF.monad_map_eq_map,
    List.singleton_append]

/-- Testing whether any query issued by an adaptive probabilistic client satisfies `pred : Q → Bool`
has the same distribution under an eager uniform table with prepended query log as over the keys of
a lazy `Cslib.memoize` association-list cache starting from `[]`. -/
theorem eager_log_any_eq_memoize_any {Q V α : Type}
    [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
    (pred : Q → Bool) (prog : ProbOracleComp (fun _ : Q => V) α) :
    (uniformOfFintype (Q → V)).bind (fun table =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (table q, q :: log)) prog []).map
          fun res => res.2.any pred) =
      (ProbOracleComp.runWith (Cslib.memoize fun _ => uniformOfFintype V) prog []).map
        fun res => res.2.any fun e => pred e.1 := by
  have hlog := congrArg (PMF.map fun log : List Q => log.any pred) (eager_log_eq_memoize_log prog)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hlog
  refine hlog.trans ?_
  let dist : Q → PMF V := fun _ => uniformOfFintype V
  have hcongr :
      (ProbOracleComp.runWith (OracleComp.withTrace (Cslib.memoize dist) fun _ q _ _ => [q])
          prog ([], [])).map (fun (_, _, log) => log.any pred) =
        (ProbOracleComp.runWith (OracleComp.withTrace (Cslib.memoize dist) fun _ q _ _ => [q])
          prog ([], [])).map (fun (_, c, _) => c.any fun e => pred e.1) :=
    Probability.PMF.map_congr_on_support _ _ _ fun ⟨_, _, _⟩ hmem =>
      ProbOracleComp.runWith_withTrace_invariant (Cslib.memoize dist) (fun _ q _ _ => [q])
        (fun c log => log.any pred = c.any fun e => pred e.1)
        (fun q c _ hinv v c' hstep => by
          rcases (mem_support_memoize_iff dist q c (v, c')).mp hstep with ⟨hlk, hc'⟩ | ⟨-, -, hc'⟩
          · rw [show c' = c from hc']
            simp only [List.singleton_append, List.any_cons, hinv]
            cases hp : pred q
            · rfl
            · obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlk
              have hany : (c.any fun e => pred e.1) = true :=
                List.any_eq_true.mpr ⟨(q, v), by simp [hlist], hp⟩
              simp [hany]
          · simp [show c' = (q, v) :: c from hc', hinv])
        prog rfl hmem
  have hdrop := congrArg (PMF.map fun res : α × List (Q × V) => res.2.any fun e => pred e.1)
    (ProbOracleComp.runWith_withTrace_map_fst (Cslib.memoize dist) (fun _ q _ _ => [q]) prog [] [])
  simp only [PMF.map_comp, Function.comp_def] at hdrop
  exact hcongr.trans hdrop

/-- Testing whether `s : Q` belongs to the cached keys of a lazy `memoize` run from `[]` against
`uniformOfFintype V` has the same distribution as sampling an eager table
`table ← uniformOfFintype (Q → V)` and testing whether `s` belongs to the `runLog` query log. -/
theorem runWith_memoize_mem_eq_eager_runLog {Q V α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [Nonempty V] (M : ProbOracleComp (fun _ : Q => V) α) (s : Q) :
    ((ProbOracleComp.runWith (memoize fun _ : Q => uniformOfFintype V) M []).map
        fun (_, c) => decide (s ∈ c.map Prod.fst)) =
      (uniformOfFintype (Q → V)).bind fun table =>
        (ProbComp.eval (M.runLog fun q => pure (table q))).map
          fun (_, log) => decide (s ∈ log.map Prod.fst) := by
  have hmem (l : List (Q × V)) :
      decide (s ∈ l.map Prod.fst) = l.any fun e => decide (e.1 = s) := Bool.eq_iff_iff.mpr <|
    by simp only [decide_eq_true_eq, List.mem_map, List.any_eq_true, Prod.exists]
  simp only [hmem]
  rw [← eager_log_any_eq_memoize_any (fun q => decide (q = s)) M]
  refine congrArg ((uniformOfFintype (Q → V)).bind ·) (funext fun table => ?_)
  have hlog := congrArg (PMF.map fun res : α × List Q => res.2.any fun q => decide (q = s))
    (ProbOracleComp.runWith_traceHandler_eq_eval_runLog (fun q => pure (table q))
      (fun q _ => [q]) M)
  have htr : OracleComp.traceHandler (fun q => PMF.pure (table q)) (fun q _ => [q]) =
      fun q log => PMF.pure (table q, q :: log) :=
    funext fun q => funext fun log => by
      simp only [OracleComp.traceHandler_apply, PMF.monad_map_eq_map, PMF.pure_map,
        List.singleton_append]
  simpa only [ProbComp.eval_pure, htr, PMF.map_comp, Function.comp_def, List.any_flatMap,
    List.any_reverse, List.any_cons, List.any_nil, Bool.or_false] using hlog

end Cslib.RandomOracle
