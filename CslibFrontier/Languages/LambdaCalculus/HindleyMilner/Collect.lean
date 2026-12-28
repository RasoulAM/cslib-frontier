/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RetryCost
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PrincipalCost

/-!
# Source order after a successful solve

A successful batch retains all source positions. We can request them
at once even when the caller has supplied no typing. Finiteness of the
depth of the final solve gives a source derivation. This certifies that
the index resolves to valid ports, independently of which interpretation
the caller will choose.

## Main results

* `Batch.Inspection.collect_spec` gives exact agreement with the job windows.
* `Batch.annotate` associates the source index to the run that produced the labels.
* `Batch.Annotations.readback_iff` recovers the joint source typing and local schemes.
* `Batch.Annotations.read_scheme` interprets the transferred root at a let binder.
* `Batch.Annotations.success` and `Batch.Annotations.rejection` include
  every attempt and the charge for the final transfer when applicable.
* `Batch.Annotations.work` relates measured work to measured time on the actual processors.
* `Batch.Annotations.cost` puts both cases in terms of the last table size.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

namespace Batch

variable {rule : WriteRule} {machine : ∀ m, Kernel rule m} {e : Expr} {n b : ℕ}
  {loc : Graph.Index e} {p : Plan} {g : Signature} {out : Inspection}

private theorem readable (eq : plan n e = some p) (ix : Graph.index n e = some loc)
    (ran : inspect machine n b p = some out) (done : out.answer.verdict = .complete g) :
    ∀ a ∈ loc.addresses p.defs.length, (a.read out.views).isSome := by
  have finite := finite_of_complete eq (Inspection.ran ran) done
  obtain ⟨Δ, rfl, a, typed⟩ := (Plan.depth_finite_iff eq).mp finite
  obtain ⟨_, valid, _, _, records⟩ := (inspect_iff (Δ := Δ) (a := a) eq ix ran done).2.mpr typed
  exact records.readable valid

theorem Inspection.collect_spec (eq : plan n e = some p) (ix : Graph.index n e = some loc)
    (ran : inspect machine n b p = some out) (done : out.answer.verdict = .complete g) :
    let req := loc.addresses p.defs.length
    ∃ labels, out.collect req = some labels ∧ labels.Matches g out.views req ∧
      labels.usage ≤ Kernel.gatherLimit req.length (machine (p.rowCount n b)).memory := by
  have all := readable eq ix ran done
  obtain ⟨net, hw, hmap⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨res, hrun, rfl⟩ := Option.map_eq_some_iff.mp hmap
  have invoked : p.invoke n b (machine (p.rowCount n b)) = some res := by
    simp only [Plan.invoke, hw, hrun, Option.bind_some]
  obtain ⟨net', hw', finished⟩ := p.finished (plan_ordered eq) invoked Empty Unit
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  obtain ⟨labels, got, cost, matched⟩ := emit_spec finished done (address_count eq loc b) all
  refine ⟨labels, ?_, matched, cost⟩
  dsimp only at done ⊢
  rw [done]
  exact got

/-- Inference and its source positions, indexed by the expression that
was checked. An in-scope input returns this information even on rejection. -/
structure Annotations (e : Expr) where
  /-- The result of the doubling driver, including every invocation. -/
  inference : Retry
  /-- Positions in the compiled jobs of this expression. -/
  index : Graph.Index e
  /-- On success, all expression and binder roots in source order. -/
  labels : Option Labels

/-- Infer and collect using one source throughout. A type error ends
the computation before the final gather. -/
def annotate (machine : ∀ m, Kernel rule m) (n : ℕ) (e : Expr) : Option (Annotations e) := do
  let loc ← Graph.index n e
  let res ← retry machine n e
  return ⟨res, loc, res.result.collect (loc.addresses e.lets)⟩

theorem annotate_retry (machine : ∀ m, Kernel rule m) (n : ℕ) (e : Expr) :
    (annotate machine n e).map Annotations.inference = retry machine n e := by
  cases ran : retry machine n e with
  | none => simp [annotate, ran]
  | some res =>
    obtain ⟨_, eq⟩ := plan_of_retry ran
    obtain ⟨_, ix⟩ := Graph.index_exists eq
    simp [annotate, ix, ran]

theorem annotate_isSome (machine : ∀ m, Kernel rule m) (n : ℕ) (e : Expr) :
    (annotate machine n e).isSome ↔ e.Scoped n := by
  rw [← retry_isSome machine, ← annotate_retry, Option.isSome_map]

namespace Annotations

/-- The cumulative charge, including the final PRAM transfer on success. -/
@[expose] def usage (r : Annotations e) : Usage :=
  match r.labels with
  | none => r.inference.used
  | some labels => r.inference.used.thenDo labels.usage

variable {r : Annotations e} {time lanes words : ℕ} {bits : ℕ → ℕ}
  (ok : annotate machine n e = some r) (eq : plan n e = some p)
  (est : Estimate machine time lanes words bits)

include ok in
theorem computed :
    retry machine n e = some r.inference ∧ Graph.index n e = some r.index ∧
    r.inference.result.collect (r.index.addresses e.lets) = r.labels := by
  simp only [annotate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_, ix, _, ran, rfl⟩ := ok
  exact ⟨ran, ix, rfl⟩

include ok eq in
theorem history : History machine n p 0 r.inference :=
  history_of_retry eq (computed ok).1

theorem principal_iff {Base X : Type*} {Δ : List (Mono Base X)} {a : Mono Base X}
    (ran : annotate machine Δ.length e = some r) :
    r.inference.result.answer.verdict.Admits (Region.curry Δ a) ↔
      Typing (Δ.map Scheme.mono) e a :=
  retry_iff (computed ran).1

/-- Every specialization of the result and its outer stack is realized
by coherent annotations, with each declaration at its principal scheme
for the chosen captures. -/
theorem readback_iff {Base X : Type*} {Δ : List (Mono Base X)} {a : Mono Base X}
    (eq : plan Δ.length e = some p) (ran : annotate machine Δ.length e = some r)
    (done : r.inference.result.answer.verdict = .complete g) :
    (g.Admits (Region.curry Δ a) ↔ Graph.Readback p r.inference.result.views r.index Δ a) ∧
    (Graph.Readback p r.inference.result.views r.index Δ a ↔ Typing (Δ.map Scheme.mono) e a) :=
  inspect_iff eq (computed ran).2.1 (history ran eq).final.1 done

include ok eq in
theorem accepted (done : r.inference.result.answer.verdict = .complete g) :
    ∃ labels, r.labels = some labels ∧
      labels.Matches g r.inference.result.views (r.index.addresses e.lets) ∧
      labels.usage ≤ Kernel.gatherLimit (r.index.addresses e.lets).length
        (machine (p.rowCount n (capacity r.inference.last))).memory := by
  obtain ⟨_, ix, read⟩ := computed ok
  have collected := Inspection.collect_spec eq ix (history ok eq).final.1 done
  simpa only [(plan_size eq).1, read] using collected

include ok in
theorem failed (done : r.inference.result.answer.verdict = .rejected) : r.labels = none := by
  obtain ⟨_, eq⟩ := plan_of_retry (computed ok).1
  rw [← (computed ok).2.2]
  exact Inspection.no_transfer (history ok eq).final.1 (by simp [done]) _

include ok in
theorem labels_iff :
    r.labels.isSome ↔
      ∃ Δ : List (Mono Empty Unit), Δ.length = n ∧ ∃ a, Typing (Δ.map Scheme.mono) e a := by
  obtain ⟨_, eq⟩ := plan_of_retry (computed ok).1
  have seen := (history ok eq).final
  cases done : r.inference.result.answer.verdict with
  | complete s =>
    obtain ⟨_, read, _⟩ := accepted ok eq done
    exact iff_of_true (by simp [read])
      ((Plan.depth_finite_iff eq).mp (finite_of_complete eq (Inspection.ran seen.1) done))
  | rejected =>
    refine iff_of_false (by simp [failed ok done]) ?_
    rintro ⟨Δ, rfl, t, typed⟩
    have ans := (retry_iff (Δ := Δ) (a := t) (computed ok).1).mpr typed
    rw [done] at ans
    contradiction
  | exhausted => exact (seen.2 done).elim

include ok in
theorem read_binding {labels : Labels} {i j : ℕ}
    (collected : r.labels = some labels) (decl : j < e.lets)
    (pos : (r.index.addresses e.lets)[i]? = some ⟨j, 0⟩) :
    labels.read i = r.inference.result.views.saved j := by
  obtain ⟨_, eq⟩ := plan_of_retry (computed ok).1
  have seen := (history ok eq).final
  cases done : r.inference.result.answer.verdict with
  | exhausted => exact (seen.2 done).elim
  | rejected => rw [failed ok done] at collected; contradiction
  | complete g =>
    obtain ⟨_, got, exactLabels, _⟩ := accepted ok eq done
    obtain rfl := Option.some.inj (collected.symm.trans got)
    rw [exactLabels.read_eq, pos, Option.bind_some]
    obtain ⟨_, _, hmap⟩ := Option.bind_eq_some_iff.mp seen.1
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp hmap
    rw [← same]
    exact Batch.read_binding (by simpa [Plan.jobs, (plan_size eq).1] using decl)

include ok in
/-- At any let binder, the transferred root describes exactly the specializations
of the local principal scheme from `Graph.Records.letE`, with its captures fixed. -/
theorem read_scheme {Base X : Type*} {Δ : List (Mono Base X)} {s : Scheme Base X}
    {labels : Labels} {i j arity : ℕ} (collected : r.labels = some labels)
    (desc : r.inference.result.views.Describes j arity Δ s)
    (pos : (r.index.addresses e.lets)[i]? = some ⟨j, 0⟩) :
    ∃ g, labels.read i = some g ∧
      ∀ t, (Graph.LocalScheme.mk Δ.length g).Admits Δ t ↔ s.MoreGeneral t := by
  obtain ⟨scheme, read, represents⟩ := desc
  obtain ⟨g, saved, rfl⟩ := Option.map_eq_some_iff.mp read
  have captures : arity = Δ.length := ((represents s).mpr (.refl _)).1
  subst arity
  have decl : j < e.lets := by
    obtain ⟨p, eq⟩ := plan_of_retry (computed ok).1
    obtain ⟨_, _, hmap⟩ := Option.bind_eq_some_iff.mp (history ok eq).final.1
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp hmap
    rw [← same] at saved
    by_contra! bad
    have hi : ¬j + 1 < (p.jobs n).length := by simp [Plan.jobs, (plan_size eq).1, bad]
    simp [views, hi] at saved
  exact ⟨g, (read_binding ok collected decl pos).trans saved, represents⟩

include ok eq est in
theorem success (done : r.inference.result.answer.verdict = .complete g) :
    ∃ d : ℕ, p.principalDepth n = d ∧
      r.usage ≤ (retryLimit p n 0 r.inference.last d time lanes words).thenDo
        (Kernel.gatherLimit (r.index.addresses e.lets).length
          (machine (p.rowCount n (capacity r.inference.last))).memory) := by
  obtain ⟨_, read, _, cost⟩ := accepted ok eq done
  have hist := history ok eq
  have finite := finite_of_complete eq (Inspection.ran hist.final.1) done
  obtain ⟨d, depth⟩ := ENat.ne_top_iff_exists.mp finite
  rw [usage, read]
  exact ⟨d, depth.symm,
    Usage.thenDo_mono (hist.principal_cost est (plan_ordered eq) depth.ge) cost⟩

include ok eq est in
theorem rejection (done : r.inference.result.answer.verdict = .rejected) :
    r.usage ≤ retryLimit p n 0 r.inference.last
      (3 * p.rowCount n (capacity r.inference.last)) time lanes words := by
  rw [usage, failed ok done]
  exact (history ok eq).cost_any est (plan_ordered eq)

include ok eq in
/-- Actual work, with the final transfer when present, is bounded by the
largest processor count times the measured number of parallel steps. -/
theorem work : r.usage.work ≤ peakWorkers machine n p r.inference.last * r.usage.time := by
  have hist := history ok eq
  rw [usage]
  cases labels : r.labels with
  | none => exact hist.work
  | some out =>
    have gather := Inspection.collect_work hist.final.1 ((computed ok).2.2.trans labels)
    dsimp only [Usage.thenDo]
    rw [Nat.mul_add]
    exact Nat.add_le_add hist.work (gather.trans (Nat.mul_le_mul_right _
      (workers_le_peak _ _ _ le_rfl)))

include ok eq est in
/-- A single bound in terms of the number of attempts and the final row count.
Use the principal depth on success, or three times the final row count unconditionally.
The final transfer fits the last kernel's processor and storage budgets. -/
theorem cost {d : ℕ} (depth : p.principalDepth n ≤ d ∨
    3 * p.rowCount n (capacity r.inference.last) ≤ d) :
    let N := p.rowCount n (capacity r.inference.last)
    let span := (r.inference.last + 1) * Kernel.batchTime N d (p.levels n) time + 5
    r.usage ≤ ⟨span, lanes * (N + 1) * span, words * (N + 1)⟩ := by
  let last := r.inference.last
  let N := p.rowCount n (capacity last)
  let m := (r.index.addresses e.lets).length
  have hist := history ok eq
  have ord := plan_ordered eq
  have bound : DepthBound machine p n 0 last Empty d := by
    rcases depth with small | large
    · exact fun _ _ _ _ hw => (machine _).bounded_of_plan ord hw small
    · exact fun _ _ hi _ _ _ _ _ _ _ =>
        Or.inl ((Nat.mul_le_mul_left 3 (rows_mono p n hi)).trans large)
  have total := hist.cost est ord bound
  have charged : r.usage ≤ (retryLimit p n 0 last d time lanes words).thenDo
      (Kernel.gatherLimit m (machine N).memory) := by
    cases done : r.inference.result.answer.verdict with
    | exhausted => exact (hist.final.2 done).elim
    | rejected =>
      rw [usage, failed ok done]
      exact total.trans ⟨Nat.le_add_right .., Nat.le_add_right .., le_max_left ..⟩
    | complete g =>
      obtain ⟨_, read, _, transfer⟩ := accepted ok eq done
      rw [usage, read]
      exact Usage.thenDo_mono total transfer
  obtain ⟨net, hw⟩ := Plan.exists_wiring (capacity last) ord
  have final := est.cost ord hw (Inspection.ran hist.final.1)
    (bound last (Nat.zero_le _) le_rfl net hw)
  have count : m ≤ 2 * N := by
    simpa only [(plan_size eq).1] using address_count eq r.index (capacity last)
  refine ⟨charged.1, (work ok eq).trans (Nat.mul_le_mul (est.peak_le ord last) charged.1),
    charged.2.2.trans (max_le le_rfl ?_)⟩
  have room : 32 ≤ (machine N).spaceFactor := (le_max_right _ _).trans (le_max_right _ _)
  exact (Nat.add_le_add_left ((show 2 * m ≤ 32 * (N + 1) by omega).trans
    (Nat.mul_le_mul_right _ room)) _).trans final.allocation

end Annotations

end Batch

end Cslib.LambdaCalculus.HindleyMilner
