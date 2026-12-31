/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.Ring

/-!
# Asymmetric two-channel triangular bad-event union bounds

Extends `CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo` to asymmetric two-channel
stateful oracles tracking two counters `size₁` and `size₂` with independent query-cost budgets
`cost₁` (budget `k₁`) and `cost₂` (budget `k₂`):

* Channel-1 calls (e.g., fresh-seed proving or signing queries) risk colliding with both prior
  channel-1 and channel-2 entries, contributing `(cost₁ q * (size₁ s + size₂ s) +
  (cost₁ q).choose 2) * δ` plus any intra-call cross term `cost₁ q * cost₂ q * δ`, while
  increasing `size₁` by at most `cost₁ q`.
* Channel-2 calls (e.g., random-oracle queries) risk hitting only prior channel-1 entries (never
  each other), contributing `cost₂ q * size₁ s * δ`, while increasing `size₂` by at most
  `cost₂ q`.

Summing over any adaptive execution yields the sharp asymmetric bound
`(k₁ * (size₁ s + size₂ s) + k₂ * size₁ s + k₁.choose 2 + k₁ * k₂) * δ`, specializing to
`(k₁.choose 2 + k₁ * k₂) * δ` from `size₁ s = size₂ s = 0` without paying a `k₂.choose 2` term.

## Main results

* `Cslib.OracleComp.toOuterMeasure_bad_asymmetric_two_cost_le`: asymmetric two-channel triangular
  union bound for `OracleComp.interpret`.
* `Cslib.ProbOracleComp.toOuterMeasure_bad_asymmetric_two_cost_le`: `ProbOracleComp.runWith`
  lifting over private uniform sampling.
-/

public section

namespace Cslib.OracleComp

open scoped ENNReal

private theorem choose_two_add (a c : ℕ) :
    a.choose 2 + a * c + c.choose 2 = (a + c).choose 2 := by
  induction c with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ' (a + d) 1, Nat.choose_succ_succ' d 1,
      Nat.choose_one_right, Nat.choose_one_right, show (1 + 1 : ℕ) = 2 from rfl, Nat.mul_succ]
    omega

/-- **Asymmetric two-channel triangular accumulated bad-state probability.** Suppose from any good
state `s` (`¬bad s`), a call `q` turns bad with probability at most
`(cost₁ q * (size₁ s + size₂ s) + cost₂ q * size₁ s + (cost₁ q).choose 2 +
cost₁ q * cost₂ q) * δ`, and every good supported transition increases `size₁` by at most `cost₁ q`
and `size₂` by at most `cost₂ q`. Then any adaptive program satisfying
`IsCostBounded cost₁ program k₁` and `IsCostBounded cost₂ program k₂` reaches a bad state from `s`
with probability at most
`(k₁ * (size₁ s + size₂ s) + k₂ * size₁ s + k₁.choose 2 + k₁ * k₂) * δ`. -/
theorem toOuterMeasure_bad_asymmetric_two_cost_le {ι σ α : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (cost₁ cost₂ : ι → ℕ) (size₁ size₂ : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤
        (cost₁ q * (size₁ s + size₂ s) + cost₂ q * size₁ s +
          (cost₁ q).choose 2 + cost₁ q * cost₂ q : ℕ) * δ)
    (hgrow₁ : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size₁ x.2 ≤ size₁ s + cost₁ q)
    (hgrow₂ : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size₂ x.2 ≤ size₂ s + cost₂ q)
    {program : OracleComp spec α} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded cost₁ program k₁) (hk₂ : IsCostBounded cost₂ program k₂)
    {s : σ} (hs : ¬bad s) :
    ((interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤
      (k₁ * (size₁ s + size₂ s) + k₂ * size₁ s + k₁.choose 2 + k₁ * k₂ : ℕ) * δ := by
  induction hk₁ generalizing s k₂ with
  | pure a k₁ =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (a, s) ∉ {x : α × σ | bad x.2} from hs)]
    exact zero_le
  | liftBind q cont a _ ih =>
    obtain ⟨hc₂, hcont₂⟩ := IsCostBounded.liftBind_iff.mp hk₂
    obtain ⟨k₂', rfl⟩ := Nat.exists_eq_add_of_le' hc₂
    rw [Nat.add_sub_cancel] at hcont₂
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    set M : ℕ :=
      a * (size₁ s + cost₁ q + (size₂ s + cost₂ q)) + k₂' * (size₁ s + cost₁ q) +
        a.choose 2 + a * k₂'
    have halg :
        cost₁ q * (size₁ s + size₂ s) + cost₂ q * size₁ s +
          (cost₁ q).choose 2 + cost₁ q * cost₂ q + M =
        (a + cost₁ q) * (size₁ s + size₂ s) + (k₂' + cost₂ q) * size₁ s +
          (a + cost₁ q).choose 2 + (a + cost₁ q) * (k₂' + cost₂ q) := by
      rw [← choose_two_add a (cost₁ q)]
      dsimp only [M]
      ring
    calc _ ≤ (handler q s).toOuterMeasure {x | bad x.2} + (M : ℝ≥0∞) * δ :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            (ih y.1 (hcont₂ y.1) hy).trans (by
              simp only [M]
              have h1 := hgrow₁ q s hs y hmem hy
              have h2 := hgrow₂ q s hs y hmem hy
              gcongr)
      _ ≤ (cost₁ q * (size₁ s + size₂ s) + cost₂ q * size₁ s +
            (cost₁ q).choose 2 + cost₁ q * cost₂ q : ℕ) * δ + (M : ℝ≥0∞) * δ :=
          add_le_add (hstep q s hs) le_rfl
      _ = ((a + cost₁ q) * (size₁ s + size₂ s) + (k₂' + cost₂ q) * size₁ s +
            (a + cost₁ q).choose 2 + (a + cost₁ q) * (k₂' + cost₂ q) : ℕ) * δ := by
          rw [← add_mul, ← Nat.cast_add, halg]

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

open OracleComp
open scoped ENNReal

/-- **Asymmetric two-channel triangular bad-state union bound under `ProbOracleComp.runWith`.**
Lifts `Cslib.OracleComp.toOuterMeasure_bad_asymmetric_two_cost_le` across private uniform coin
draws (which carry zero cost on both channels and never alter oracle state). -/
theorem toOuterMeasure_bad_asymmetric_two_cost_le {Query State α : Type}
    {spec : OracleSpec Query} {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (cost₁ cost₂ : Query → ℕ) (size₁ size₂ : State → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤
        (cost₁ q * (size₁ s + size₂ s) + cost₂ q * size₁ s +
          (cost₁ q).choose 2 + cost₁ q * cost₂ q : ℕ) * δ)
    (hgrow₁ : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size₁ x.2 ≤ size₁ s + cost₁ q)
    (hgrow₂ : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size₂ x.2 ≤ size₂ s + cost₂ q)
    {program : ProbOracleComp spec α} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded (Sum.elim (fun _ => 0) cost₁) program k₁)
    (hk₂ : IsCostBounded (Sum.elim (fun _ => 0) cost₂) program k₂)
    {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤
      (k₁ * (size₁ s + size₂ s) + k₂ * size₁ s + k₁.choose 2 + k₁ * k₂ : ℕ) * δ := by
  rw [runWith_eq_run_interpret]
  exact OracleComp.toOuterMeasure_bad_asymmetric_two_cost_le
    (handler := sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) handler)
    (Sum.elim (fun _ => 0) cost₁) (Sum.elim (fun _ => 0) cost₂) size₁ size₂ δ
    (fun
      | .inl _, _, hst => by simp [Cslib.Probability.PMF.toOuterMeasure_lift_eq_zero _ _ hst]
      | .inr q, st, hst => hstep q st hst)
    (fun
      | .inl _, _, _, _, hx, _ => by simp [Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx]
      | .inr q, st, hst, x, hx, hgood => hgrow₁ q st hst x hx hgood)
    (fun
      | .inl _, _, _, _, hx, _ => by simp [Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx]
      | .inr q, st, hst, x, hx, hgood => hgrow₂ q st hst x hx hgood)
    hk₁ hk₂ hs

end Cslib.ProbOracleComp
