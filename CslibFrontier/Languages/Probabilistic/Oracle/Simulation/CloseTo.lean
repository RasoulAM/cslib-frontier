/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind

/-!
# Approximate oracle replacement for query-bounded `ProbOracleComp.runWith`

When two stateful PMF oracles stay within statistical distance `ε` on every query and oracle state,
running any `Q`-query-bounded `ProbOracleComp` with `ProbOracleComp.runWith` against them keeps the
joint `(output, finalState)` distributions within `Q * ε`.

## Main results

* `Cslib.ProbOracleComp.closeTo_runWith_map_of_isQueryBounded_of_inv`: invariant-guarded
  `Q * ε` statistical-distance bound for replacing a stateful oracle under a deterministic state
  map `f : S₁ → S₂` across a `Q`-query-bounded `ProbOracleComp`.
* `Cslib.ProbOracleComp.closeTo_runWith_map_of_isQueryBounded`: global version over all states.
* `Cslib.ProbOracleComp.closeTo_runWith_of_isQueryBounded_of_inv`: invariant-guarded `id`-state
  case, retaining both the return value and final oracle state.
* `Cslib.ProbOracleComp.closeTo_runWith_of_isQueryBounded`: global `id`-state case.
* `Cslib.ProbOracleComp.closeTo_runWith_of_queriesSatisfy`: the pointwise version requiring step
  closeness only on queries satisfying `prog.QueriesSatisfy P`.
* `Cslib.ProbOracleComp.runWith_bad_le_win_of_closeTo_growing`: absorbing-win stateful coupling with
  linearly growing per-query drift `δ + (size s₂ + 1) * η` for query-bounded `ProbOracleComp`.
-/

public section

namespace Cslib.ProbOracleComp

open Probability OracleComp
open scoped ENNReal

/-- Adaptive invariant-guarded statistical-distance bound for replacing a stateful PMF oracle `o₁`
by `o₂` under a deterministic state map `f : S₁ → S₂` across a `Q`-query-bounded `ProbOracleComp`
starting from an invariant state, mapping the final oracle state through `f`. -/
theorem closeTo_runWith_map_of_isQueryBounded_of_inv {Query S₁ S₂ β : Type} {spec : Query → Type}
    (o₁ : (q : Query) → StateT S₁ PMF (spec q))
    (o₂ : (q : Query) → StateT S₂ PMF (spec q))
    (f : S₁ → S₂) (inv : S₁ → Prop) (ε : ℝ≥0∞)
    (preserve : ∀ q s, inv s → ∀ a s', (a, s') ∈ (o₁ q s).support → inv s')
    (hstep : ∀ q st, inv st →
      CloseTo ((o₁ q st).map (fun x => (x.1, f x.2))) (o₂ q (f st)) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S₁)
    (hs : inv s) :
    CloseTo ((runWith o₁ comp s).map (fun x => (x.1, f x.2)))
      (runWith o₂ comp (f s)) (Q * ε) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation_of_invariant
    (Sum.elim (fun _ : ℕ => 0) (fun _ : Query => 1))
    (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₁)
    (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o₂)
    (fun st => PMF.pure (f st)) inv ε
    (fun q st hst a s' hx => by
      cases q with
      | inl n =>
        change (a, s') ∈ ((ProbComp.unifOracle n).map (·, st)).support at hx
        rw [PMF.mem_support_map_iff] at hx
        rcases hx with ⟨_, _, h⟩
        exact (Prod.mk.inj h).2 ▸ hst
      | inr q => exact preserve q st hst a s' hx)
    (fun q st hst => by
      cases q with
      | inl n =>
        simp only [Sum.elim_inl, Nat.cast_zero, zero_mul, sumHandler, StateT.lift,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_map,
          PMF.pure_bind]
        exact (CloseTo.refl _).mono zero_le
      | inr q =>
        simp only [Sum.elim_inr, Nat.cast_one, one_mul, sumHandler, PMF.pure_map, PMF.pure_bind]
        simpa only [← PMF.bind_pure_comp, Function.comp_def] using hstep q st hst)
    comp hQ s hs
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  simpa only [PMF.pure_map, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def] using hsim

/-- Adaptive statistical-distance bound for replacing a stateful PMF oracle `o₁` by `o₂` under
a deterministic state map `f : S₁ → S₂` across a `Q`-query-bounded `ProbOracleComp`, mapping the
final oracle state through `f`. -/
theorem closeTo_runWith_map_of_isQueryBounded {Query S₁ S₂ β : Type} {spec : Query → Type}
    (o₁ : (q : Query) → StateT S₁ PMF (spec q))
    (o₂ : (q : Query) → StateT S₂ PMF (spec q))
    (f : S₁ → S₂) (ε : ℝ≥0∞)
    (hstep : ∀ q st, CloseTo ((o₁ q st).map (fun x => (x.1, f x.2))) (o₂ q (f st)) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S₁) :
    CloseTo ((runWith o₁ comp s).map (fun x => (x.1, f x.2)))
      (runWith o₂ comp (f s)) (Q * ε) :=
  closeTo_runWith_map_of_isQueryBounded_of_inv o₁ o₂ f (fun _ => True) ε
    (fun _ _ _ _ _ _ => trivial) (fun q st _ => hstep q st) hQ s trivial

/-- Adaptive invariant-guarded statistical-distance bound for replacing one stateful PMF oracle by
another across a `Q`-query-bounded `ProbOracleComp` starting from an invariant state, retaining
both the return value and final oracle state. -/
theorem closeTo_runWith_of_isQueryBounded_of_inv {Query S β : Type} {spec : Query → Type}
    (o₁ o₂ : (q : Query) → StateT S PMF (spec q))
    (inv : S → Prop) {ε : ℝ≥0∞}
    (preserve : ∀ q s, inv s → ∀ a s', (a, s') ∈ (o₁ q s).support → inv s')
    (hstep : ∀ q s, inv s → CloseTo (o₁ q s) (o₂ q s) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) {s : S}
    (hs : inv s) :
    CloseTo (runWith o₁ comp s) (runWith o₂ comp s) (Q * ε) := by
  have h := closeTo_runWith_map_of_isQueryBounded_of_inv o₁ o₂ id inv ε preserve
    (fun q st hst => by
      rw [show (fun x : spec q × S => (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl,
        PMF.map_id]
      exact hstep q st hst)
    hQ s hs
  rw [show (fun x : β × S => (x.1, id x.2)) = id from funext fun ⟨_, _⟩ => rfl,
    PMF.map_id] at h
  exact h

/-- Adaptive statistical-distance bound for replacing one stateful PMF oracle by another across a
`Q`-query-bounded `ProbOracleComp`, retaining both the return value and final oracle state. -/
theorem closeTo_runWith_of_isQueryBounded {Query S β : Type} {spec : Query → Type}
    {o₁ o₂ : (q : Query) → StateT S PMF (spec q)} {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo (o₁ q s) (o₂ q s) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q) (s : S) :
    CloseTo (runWith o₁ comp s) (runWith o₂ comp s) (Q * ε) :=
  closeTo_runWith_of_isQueryBounded_of_inv o₁ o₂ (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) hQ trivial

/-- Adaptive statistical-distance bound for replacing one stateful PMF oracle by another across a
`Q`-query-bounded `ProbOracleComp` whose queries satisfy `P`, requiring single-step closeness `ε`
only on queries satisfying `P`. -/
theorem closeTo_runWith_of_queriesSatisfy {Query S β : Type} {spec : Query → Type}
    {o₁ o₂ : (q : Query) → StateT S PMF (spec q)} {P : Query → Prop} {ε : ℝ≥0∞}
    (hstep : ∀ q, P q → ∀ st, CloseTo (o₁ q st) (o₂ q st) ε)
    {comp : ProbOracleComp spec β} {Q : ℕ} (hQ : comp.IsQueryBounded Q)
    (hP : comp.QueriesSatisfy P) (st : S) :
    CloseTo (runWith o₁ comp st) (runWith o₂ comp st) (Q * ε) := by
  induction hQ generalizing st with
  | pure a m =>
    simp only [runWith_pure]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont m hm ih =>
    obtain ⟨hp, hq'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hP
    change ∀ a, ProbOracleComp.QueriesSatisfy P (cont a) at hq'
    rcases q with k | q
    · have hstepL (o : (q : Query) → StateT S PMF (spec q)) :
          runWith o (OracleComp.query (Sum.inl k) >>= cont) st =
            (ProbComp.unifOracle k).bind fun a => runWith o (cont a) st := by
        rw [runWith_bind]
        change (((StateT.lift (ProbComp.unifOracle k) : StateT S PMF _) st).bind
            PMF.pure).bind (fun x => runWith o (cont x.1) x.2) = _
        simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_pure, PMF.bind_bind, PMF.pure_bind]
      rw [hstepL o₁, hstepL o₂]
      exact CloseTo.bind_right _ fun a _ => ih a (hq' a) st
    · have hstepR (o : (q : Query) → StateT S PMF (spec q)) :
          runWith o (OracleComp.query (Sum.inr q) >>= cont) st =
            (o q st).bind fun x => runWith o (cont x.1) x.2 := by
        rw [runWith_bind]
        change ((o q st).bind PMF.pure).bind
            (fun x => runWith o (cont x.1) x.2) = _
        rw [PMF.bind_pure]
      rw [hstepR o₁, hstepR o₂]
      simp only [Sum.elim_inr]
      refine ((hstep q hp st).bind fun x _ => ih x.1 (hq' x.1) x.2).mono ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Absorbing-win stateful coupling with linearly growing per-query TV drift: if `size` grows by at
most `1` per query, `win` latches whenever `bad (proj s₂) = true` and stays `true` thereafter, and
each pre-bad step of `h₂` simulates `h₁` through `proj` within `δ + (size s₂ + 1) * η`, then for
every `n`-query-bounded program `P`,
`Pr[bad] ≤ Pr[win] + n * δ + (n * size s₂ + n * (n + 1) / 2) * η`. -/
theorem runWith_bad_le_win_of_closeTo_growing {ι : Type} {Spec : ι → Type} {α S₁ S₂ : Type}
    (h₁ : (q : ι) → StateT S₁ PMF (Spec q)) (h₂ : (q : ι) → StateT S₂ PMF (Spec q))
    (proj : S₂ → S₁) (Inv : S₂ → Prop) (size : S₂ → ℕ)
    (bad : S₁ → Bool) (win : S₂ → Bool) (δ η : ℝ≥0∞)
    (hwin_of_bad : ∀ s₂, Inv s₂ → bad (proj s₂) = true → win s₂ = true)
    (hwin_stay : ∀ q s₂, Inv s₂ → win s₂ = true → ∀ x ∈ (h₂ q s₂).support, win x.2 = true)
    (hstep_inv : ∀ q s₂, Inv s₂ → ∀ x ∈ (h₂ q s₂).support,
      Inv x.2 ∧ size x.2 ≤ size s₂ + 1)
    (hstep_close : ∀ q s₂, Inv s₂ → bad (proj s₂) = false →
      CloseTo (h₁ q (proj s₂)) ((h₂ q s₂).map (Prod.map id proj))
        (δ + ((size s₂ + 1 : ℕ) : ℝ≥0∞) * η))
    {P : ProbOracleComp Spec α} {n : ℕ} (hP : P.IsQueryBounded n)
    {s₂ : S₂} (hs₂ : Inv s₂) :
    ((runWith h₁ P (proj s₂)).map fun x => bad x.2) true ≤
      ((runWith h₂ P s₂).map fun x => win x.2) true +
        (n : ℝ≥0∞) * δ + ((n * size s₂ + n * (n + 1) / 2 : ℕ) : ℝ≥0∞) * η := by
  induction hP generalizing s₂ with
  | pure _ _ =>
    simp only [runWith_pure, PMF.pure_map, PMF.pure_apply, add_assoc]
    cases hb : bad (proj s₂) with
    | false => simp only [Bool.true_eq_false, ↓reduceIte, zero_le]
    | true => simp only [hwin_of_bad s₂ hs₂ hb, ↓reduceIte, le_self_add]
  | liftBind q cont m _ ih =>
    rcases q with k | q
    · change ((runWith h₁ (sample (ProbComp.unifFin k) >>= cont) (proj s₂)).map (bad ·.2)) true ≤
        ((runWith h₂ (sample (ProbComp.unifFin k) >>= cont) s₂).map (win ·.2)) true +
          ((m + 0 : ℕ) : ℝ≥0∞) * δ +
          (((m + 0) * size s₂ + (m + 0) * (m + 0 + 1) / 2 : ℕ) : ℝ≥0∞) * η
      simp only [Nat.add_zero, runWith_bind, runWith_sample, PMF.map_bind, PMF.bind_map,
        Function.comp_def, add_assoc]
      exact Probability.PMF.bind_apply_le_add_const_on_support (ProbComp.unifFin k).eval true
        fun r _ => by simpa only [add_assoc] using ih r hs₂
    · cases hb : bad (proj s₂)
      · change ((runWith h₁ (query q >>= cont) (proj s₂)).map (bad ·.2)) true ≤
          ((runWith h₂ (query q >>= cont) s₂).map (win ·.2)) true + ((m + 1 : ℕ) : ℝ≥0∞) * δ +
            (((m + 1) * size s₂ + (m + 1) * (m + 1 + 1) / 2 : ℕ) : ℝ≥0∞) * η
        rw [runWith_bind, runWith_query, runWith_bind, runWith_query, PMF.map_bind, PMF.map_bind]
        let f : Spec q × S₁ → PMF Bool := fun x => (runWith h₁ (cont x.1) x.2).map fun y => bad y.2
        have h1 := ((hstep_close q s₂ hs₂ hb).bind_left f) {true}
        simp only [PMF.toOuterMeasure_apply_singleton] at h1
        let c : ℝ≥0∞ := (m : ℝ≥0∞) * δ + ((m * (size s₂ + 1) + m * (m + 1) / 2 : ℕ) : ℝ≥0∞) * η
        have h2 := Probability.PMF.bind_apply_le_add_const_on_support (h₂ q s₂)
          (f := f ∘ Prod.map id proj) (g := fun x => (runWith h₂ (cont x.1) x.2).map (win ·.2))
          true (c := c) fun x hx => by
            obtain ⟨hi', hsz'⟩ := hstep_inv q s₂ hs₂ x hx
            refine (ih x.1 hi').trans ?_
            rw [add_assoc]
            exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left m hsz') _)) zero_le))
        rw [← PMF.bind_map] at h2
        have hdiv : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
          rw [show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
            Nat.add_mul_div_left _ _ (by omega)]
        have htri : m * (size s₂ + 1) + m * (m + 1) / 2 + (size s₂ + 1) =
            (m + 1) * size s₂ + (m + 1) * (m + 1 + 1) / 2 := by
          rw [show m + 1 + 1 = m + 2 from rfl, hdiv]
          ring
        refine (h1.trans (add_le_add h2 le_rfl)).trans_eq ?_
        dsimp only [c]
        rw [← htri]
        push_cast
        ring
      · have hw := hwin_of_bad s₂ hs₂ hb
        rw [map_runWith_of_frozen h₂ (fun s => Inv s ∧ win s = true) win
            (fun r s ⟨hi, hws⟩ a s' hx =>
              ⟨⟨(hstep_inv r s hi (a, s') hx).1, hwin_stay r s hi hws (a, s') hx⟩,
                (hwin_stay r s hi hws (a, s') hx).trans hws.symm⟩)
            _ s₂ ⟨hs₂, hw⟩, hw, PMF.pure_apply_self, add_assoc]
        exact (PMF.coe_le_one _ _).trans le_self_add

end Cslib.ProbOracleComp
