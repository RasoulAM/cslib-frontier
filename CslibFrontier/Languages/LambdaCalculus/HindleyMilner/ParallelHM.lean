/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchInference
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Inference
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Reserve

/-!
# Principal HM inference on a single PRAM computation

The compiler supplies the plan, addresses and initial rows. We select a
syntax-derived slot budget that also covers failing inputs. Inference
therefore needs one invocation and no capacity oracle. An ill-scoped
expression fails compilation. An in-scope expression always reaches a
type error or a shared answer with a measured cost.

## Main results

* `Batch.total` proves that the chosen reserve suffices.
* `Batch.infer_eq_some_iff` identifies the exact graph of the measured execution.
* `Batch.infer_iff` identifies every specialization with declarative
  Hindley–Milner typing, jointly in the outer stack and result type.
* `Batch.principal_iff` and `Batch.accepts_iff` give the closed scheme
  and typability specifications.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

universe u v

namespace Batch

variable {rule : WriteRule} (machine : ∀ n, Kernel rule n) (n : ℕ) (e : Expr)

/-- In addition to the graph or type error, retain the measured resources.
On well-scoped input this option is populated. -/
@[expose] def execute : Option Answer := do
  let p ← plan n e
  run machine n (reserve (p.jobs n)) p

/-- The shared graph of the principal type, abstracting any supplied outer stack. -/
def infer : Option Signature := do
  let ans ← execute machine n e
  match ans.verdict with
  | .complete s => some s
  | _ => none

variable {Base : Type u} {X : Type v} {p : Plan} {e n} {a : Mono Base X}
  {Δ : List (Mono Base X)} {ans : Answer} {g : Signature}

/-- The measured execution returns exactly the inferred graph. -/
theorem infer_eq_some_iff :
    infer machine n e = some g ↔
      ∃ ans, execute machine n e = some ans ∧ ans.verdict = .complete g := by
  unfold infer
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact exists_congr fun ans => and_congr_right fun _ => by cases ans.verdict <;> simp

theorem total (eq : plan n e = some p) :
    ∃ ans, execute machine n e = some ans ∧ ans.verdict ≠ .exhausted ∧
      Measured machine n (reserve (p.jobs n)) p
        (3 * p.rowCount n (reserve (p.jobs n))) ans := by
  have ord := plan_ordered eq
  obtain ⟨net, hw⟩ := Plan.exists_wiring (reserve (p.jobs n)) ord
  obtain ⟨ans, done, measured, reason⟩ := measured machine ord hw Unit
    ((machine _).bounded net (input _ (p.jobs n)).get Empty)
  exact ⟨ans, by simpa only [execute, eq, Option.bind_eq_bind, Option.bind_some] using! done,
    reason.not_exhausted (Plan.ordered_jobs ord) le_rfl, measured⟩

theorem execute_iff : (execute machine n e).isSome ↔ e.Scoped n := by
  rw [← plan_iff]
  cases eq : plan n e with
  | none => simp [execute, eq]
  | some p =>
    obtain ⟨ans, ran, _⟩ := total machine eq
    simp [ran]

theorem infer_iff :
    (∃ s, infer machine Δ.length e = some s ∧ s.Admits (Region.curry Δ a)) ↔
      Typing (Δ.map Scheme.mono) e a := by
  cases eq : plan Δ.length e with
  | none =>
    simp only [infer_eq_some_iff, execute, eq, Option.bind_eq_bind, Option.bind_none,
      reduceCtorEq, false_and, exists_false]
    apply iff_of_false id
    intro h
    have scopeOK := h.scoped
    simp [← plan_iff, eq] at scopeOK
  | some p =>
    obtain ⟨ans, ran, enough, _⟩ := total machine eq
    have done := ran
    simp only [execute, eq, Option.bind_eq_bind, Option.bind_some] at done
    rw [← iff eq done enough]
    cases v : ans.verdict <;>
      simp [infer_eq_some_iff, ran, v, Verdict.Admits]

theorem principal_iff [DecidableEq Base] {s : Scheme Base Empty} :
    (∃ g, infer machine 0 e = some g ∧ g.Admits s.body) ↔
      ∃ t, inferClosed Base e = some t ∧ t.MoreGeneral s := by
  rw [inferClosed_iff]
  exact infer_iff machine (Δ := []) (e := e)

theorem generic (Base : Type u) (get : infer machine n e = some g) :
    ∃ τ : Fin g.size → Mono Base (Fin g.size), g.edges.Generic τ := by
  obtain ⟨ans, ran, found⟩ := (infer_eq_some_iff machine).mp get
  obtain ⟨p, eq, done⟩ := Option.bind_eq_some_iff.mp ran
  have reason := concludes (plan_ordered eq) done Base Unit
  rw [found] at reason
  cases reason with
  | complete _ _ exactRep => exact exactRep.generic

theorem accepts_iff (Base : Type u) [DecidableEq Base] :
    (infer machine 0 e).isSome ↔ (inferClosed Base e).isSome := by
  constructor
  · intro h
    obtain ⟨g, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨τ, gen⟩ := generic machine Base found
    let s : Scheme Base Empty := ⟨(τ g.root).subst (fun i => unknown (.inr i.val))⟩
    have adm : g.Admits s.body := (Signature.admits_iff gen).mpr ⟨_, rfl⟩
    obtain ⟨p, ok, _⟩ := (principal_iff machine).mp ⟨g, found, adm⟩
    exact Option.isSome_iff_exists.mpr ⟨p, ok⟩
  · intro h
    obtain ⟨s, ok⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨g, found, _⟩ := (principal_iff machine).mpr ⟨s, ok, .refl _⟩
    exact Option.isSome_iff_exists.mpr ⟨g, found⟩

end Batch

end Cslib.LambdaCalculus.HindleyMilner
