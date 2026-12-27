/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Bind

/-!
# Stopping an oracle program at a reply

A caller can stop after observing a specified query and reply. The stopping query still
counts against the budget. If the oracle records an observation that cannot change after
that point, its final law is the same for the stopped and the original program.

## Main definitions

* `Cslib.OracleComp.untilCall` returns the first stop value or `none` on normal return.

## Main results

* `Cslib.OracleComp.IsCostBounded.untilCall` preserves every pathwise call budget.
* `Cslib.OracleComp.runWith_map_obs_eq_untilCall` preserves a frozen observation.
-/

public section

namespace Cslib.OracleComp

variable {ι : Type} {spec : ι → Type} {α β : Type}

/-- Make calls up to and including the first one for which `stop` returns a value.
Return `none` if the program finishes without such a call. -/
@[expose] def untilCall (stop : (q : ι) → spec q → Option β) :
    OracleComp spec α → OracleComp spec (Option β)
  | .pure _ => pure none
  | .liftBind q cont => PFunctor.FreeM.liftBind q fun r =>
      match stop q r with
      | some b => Pure.pure (some b)
      | none => untilCall stop (cont r)

variable (stop : (q : ι) → spec q → Option β)

/-- Stopping early preserves every pathwise cost bound, including for zero-cost calls. -/
theorem IsCostBounded.untilCall {cost : ι → ℕ} {Z : OracleComp spec α} {n : ℕ}
    (h : IsCostBounded cost Z n) : IsCostBounded cost (OracleComp.untilCall stop Z) n := by
  induction h with
  | pure => exact .pure _ _
  | liftBind q cont n _ ih =>
    refine IsCostBounded.liftBind q _ n fun r => ?_
    change IsCostBounded cost (match stop q r with
      | some b => Pure.pure (some b)
      | none => OracleComp.untilCall stop (cont r)) n
    split
    · exact .pure _ _
    · exact ih r

variable {τ : Type} (h : (q : ι) → τ → PMF (spec q × τ))

/-- Once frozen, the state keeps the same observation throughout every continuation. -/
private theorem runWith_map_obs_of_frozen (frozen : τ → Prop) {X : Type} (obs : τ → X)
    (hfrozen : ∀ q t, frozen t → ∀ x ∈ (h q t).support, frozen x.2 ∧ obs x.2 = obs t)
    (Z : OracleComp spec α) {t : τ} (ht : frozen t) :
    (runWith h Z t).map (fun x => obs x.2) = PMF.pure (obs t) := by
  induction Z using OracleComp.induction generalizing t with
  | pure a => rw [runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rw [runWith_freeMBind, runWith_query, PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_const (h q t) _)
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    rw [ih r.1 (hfrozen q t ht r hr).1, (hfrozen q t ht r hr).2]

/-- If each stopping call freezes an observation and later calls preserve it, the
observation has the same law after the whole program and after the stopped prefix. -/
theorem runWith_map_obs_eq_untilCall (frozen : τ → Prop) {X : Type} (obs : τ → X)
    (hstop : ∀ q t x, x ∈ (h q t).support → (stop q x.1).isSome → frozen x.2)
    (hfrozen : ∀ q t, frozen t → ∀ x ∈ (h q t).support, frozen x.2 ∧ obs x.2 = obs t)
    (Z : OracleComp spec α) (t : τ) :
    (runWith h Z t).map (fun x => obs x.2) =
      (runWith h (untilCall stop Z) t).map (fun x => obs x.2) := by
  induction Z generalizing t with
  | pure a =>
    change (PMF.pure (a, t)).map _ = (PMF.pure (none, t)).map _
    rw [PMF.pure_map, PMF.pure_map]
  | liftBind q cont ih =>
    change ((h q t).bind fun r => runWith h (cont r.1) r.2).map _ =
      ((h q t).bind fun r => runWith h (match stop q r.1 with
        | some b => Pure.pure (some b)
        | none => untilCall stop (cont r.1)) r.2).map _
    rw [PMF.map_bind, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    cases hs : stop q r.1 with
    | none => exact ih r.1 r.2
    | some b =>
      rw [runWith_pure, PMF.pure_map]
      exact runWith_map_obs_of_frozen h frozen obs hfrozen _ (hstop q t r hr (by simp [hs]))

-- A stop at the first query discards the continuation. With no stop both calls remain.
private example :
    let q := query (spec := fun _ : Unit => Bool) ()
    let p := q >>= fun _ => q
    untilCall (fun _ b => some b) p = some <$> q ∧
      untilCall (fun _ _ => (none : Option Bool)) p = (fun _ => none) <$> p :=
  ⟨rfl, rfl⟩

end Cslib.OracleComp
