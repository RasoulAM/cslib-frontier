/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Statistical distance along an oracle computation

Suppose that the answers of two stateful oracles differ in statistical distance by at
most `δ q t` at query `q` and state `t`. The first oracle pays for this difference by
increasing a potential `G` on every transition. The expected final potential in the
first run then bounds the distance between the runs.

## Main results

* `OracleComp.toOuterMeasure_runWith_add_le_of_potential` retains the initial potential
  on the left of the event bound so that the induction can account for each call.
* `ProbOracleComp.toOuterMeasure_runWith_add_le_of_potential` allows private samples.
  They cost zero because they have the same law and preserve the oracle state.
-/

public section

open Cslib.Probability
open scoped ENNReal

namespace Cslib.OracleComp

variable {ι : Type} {spec : ι → Type} {τ α : Type}

/-- An expectation of a sum is the sum of the expectations. -/
private theorem tsum_mul_add {X : Type} (μ : PMF X) (A B : X → ℝ≥0∞) :
    ∑' x, μ x * (A x + B x) = ∑' x, μ x * A x + ∑' x, μ x * B x := by
  simp only [mul_add]
  exact tsum_add

/-- If the first oracle increases `G` by at least the distance between answer laws,
the second run's probability of an event is at most the first run's probability plus
the expected increase of `G`. This additive form also applies to infinite potentials. -/
theorem toOuterMeasure_runWith_add_le_of_potential {h₁ h₂ : (q : ι) → τ → PMF (spec q × τ)}
    (δ : (q : ι) → τ → ℝ≥0∞) (G : τ → ℝ≥0∞)
    (hclose : ∀ q t, CloseTo (h₁ q t) (h₂ q t) (δ q t))
    (hpot : ∀ q t x, x ∈ (h₁ q t).support → G t + δ q t ≤ G x.2)
    (Z : OracleComp spec α) (t : τ) (S : Set (α × τ)) :
    (runWith h₂ Z t).toOuterMeasure S + G t ≤
      (runWith h₁ Z t).toOuterMeasure S + ∑' x, runWith h₁ Z t x * G x.2 := by
  induction Z using OracleComp.induction generalizing t with
  | pure a =>
    rw [runWith_pure, runWith_pure, Cslib.Probability.PMF.tsum_pure_mul]
  | query_bind q cont ih =>
    rw [runWith_freeMBind, runWith_query, runWith_freeMBind, runWith_query,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
      Cslib.Probability.PMF.tsum_bind_mul]
    set μ₁ := h₁ q t
    set μ₂ := h₂ q t
    set F₁ : spec q × τ → ℝ≥0∞ := fun r => (runWith h₁ (cont r.1) r.2).toOuterMeasure S
    set F₂ : spec q × τ → ℝ≥0∞ := fun r => (runWith h₂ (cont r.1) r.2).toOuterMeasure S
    set Ex : spec q × τ → ℝ≥0∞ := fun r => ∑' x, runWith h₁ (cont r.1) r.2 x * G x.2
    have hbind := (hclose q t).symm.bind_left (fun r => runWith h₂ (cont r.1) r.2) S
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply] at hbind
    have hG : G t + δ q t ≤ ∑' r, μ₁ r * G r.2 :=
      Cslib.Probability.PMF.le_tsum_mul_of_support μ₁ (hpot q t)
    calc ∑' r, μ₂ r * F₂ r + G t ≤ ∑' r, μ₁ r * F₂ r + δ q t + G t :=
          add_le_add hbind le_rfl
      _ = ∑' r, μ₁ r * F₂ r + (G t + δ q t) := by rw [add_assoc, add_comm (δ q t)]
      _ ≤ ∑' r, μ₁ r * F₂ r + ∑' r, μ₁ r * G r.2 := add_le_add le_rfl hG
      _ = ∑' r, μ₁ r * (F₂ r + G r.2) := (tsum_mul_add _ _ _).symm
      _ ≤ ∑' r, μ₁ r * (F₁ r + Ex r) :=
          tsum_le_tsum fun r => mul_le_mul_right (ih r.1 r.2) _
      _ = ∑' r, μ₁ r * F₁ r + ∑' r, μ₁ r * Ex r := tsum_mul_add _ _ _

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

variable {Query : Type} {spec : Query → Type} {τ α : Type}

/-- `OracleComp.toOuterMeasure_runWith_add_le_of_potential` for programs with private samples:
the samples are the same on both sides and keep the state. -/
theorem toOuterMeasure_runWith_add_le_of_potential {o₁ o₂ : (q : Query) → τ → PMF (spec q × τ)}
    (δ : (q : Query) → τ → ℝ≥0∞) (G : τ → ℝ≥0∞)
    (hclose : ∀ q t, CloseTo (o₁ q t) (o₂ q t) (δ q t))
    (hpot : ∀ q t x, x ∈ (o₁ q t).support → G t + δ q t ≤ G x.2)
    (Z : ProbOracleComp spec α) (t : τ) (S : Set (α × τ)) :
    (runWith o₂ Z t).toOuterMeasure S + G t ≤
      (runWith o₁ Z t).toOuterMeasure S + ∑' x, runWith o₁ Z t x * G x.2 := by
  refine OracleComp.toOuterMeasure_runWith_add_le_of_potential
    (Sum.elim (fun _ _ => 0) δ) G ?_ ?_ Z t S
  · rintro (n | q) t
    · exact CloseTo.refl _
    · exact hclose q t
  · rintro (n | q) t x hx
    · change x ∈ ((ProbComp.unifOracle n).map (·, t)).support at hx
      obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      exact (add_zero _).le
    · exact hpot q t x hx

end Cslib.ProbOracleComp
