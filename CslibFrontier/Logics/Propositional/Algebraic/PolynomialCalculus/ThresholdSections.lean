/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.Mobius

/-!
# Reading a threshold as a source of polynomial equations

A low block degree polynomial can be used as an equation when its
nonzero set is contained in the violation set of an additive inequality.
No low-degree polynomial for the full violation indicator is required.

## Main results

* `section_of_threshold` derives every coordinatewise binary section
  from local functions supported on small forcing assignments. The proof
  decomposes the function on arbitrary finite alphabets around a baseline
  that minimizes each score contribution independently.

## References

The argument uses the Boolean subset inversion in
`CslibFrontier.Foundations.BooleanAnalysis.Mobius`.
-/

namespace Cslib.Logic.PL.PC.Rectangle

open Finset Cslib.BitString
noncomputable section

variable {I B K : Type} [Fintype I] [Field K] {d t : ℕ}

omit [Fintype I] in
open scoped Classical in
/-- Anchored decomposition with an arbitrary baseline. The value on each
restricted word is enough, even though its coefficient in the expansion
may vanish in the field. -/
private theorem anchored_span [Finite I] (p : (I → B) → K)
    (low : ∀ v : I → Bool → B, (fun x => p (fun i => v i (x i))) ∈ lowDegree K I t)
    (base : I → B) (A : Submodule K ((I → B) → K))
    (small : ∀ S : Finset I, #S ≤ t → (fun v => p (S.piecewise v base)) ∈ A) :
    p ∈ A := by
  let _ := Fintype.ofFinite I
  let h (S : Finset I) (v : I → B) := p (S.piecewise v base)
  have he : p = ∑ S ∈ (univ : Finset I).powerset, subsetMobius h S := by
    rw [sum_powerset_subsetMobius]
    ext v
    simp [h]
  rw [he]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases hs : #S ≤ t
  · unfold subsetMobius
    refine Submodule.sum_mem _ fun T ht => ?_
    exact A.toAddSubgroup.zsmul_mem (small T ((card_le_card (mem_powerset.mp ht)).trans hs)) _
  · have eq : subsetMobius h S = 0 := by
      funext v
      have van := subsetMobius_eq_zero_of_mem_lowDegree
        (low (fun i b => if b then v i else base i)) (lt_of_not_ge hs)
      simp only [subsetMobius, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, h]
      simp only [subsetMobius, decide_eq_true_eq] at van
      exact van
    rw [eq]
    exact zero_mem _

/-- Arbitrary-score halfspace read. On a section `v`, local axioms need
only cover assignments of at most `t` blocks that force failure regardless
of the values of other blocks. There is no assumption on the range of `p`. -/
public theorem section_of_threshold [Finite B] [Nonempty B]
    (w : I → B → ℤ) (b : ℤ)
    (p : (I → B) → K)
    (low : ∀ v : I → Bool → B, (fun x => p (fun i => v i (x i))) ∈ lowDegree K I t)
    (fault : ∀ u, p u ≠ 0 → b ≤ ∑ i, w i (u i))
    (v : I → Bool → B) {G : Set ((I → Bool) → K)}
    (localInput : ∀ S : Finset I, #S ≤ t → ∀ g : (I → Bool) → K,
      (∀ x y, (∀ i ∈ S, x i = y i) → g x = g y) →
      (∀ x, g x ≠ 0 → ∀ u : I → B, (∀ i ∈ S, u i = v i (x i)) → b ≤ ∑ i, w i (u i)) →
      g ∈ G)
    (room : t ≤ d) :
    (fun x => p (fun i => v i (x i))) ∈ cubeDerivable G d := by
  classical
  let _ := Fintype.ofFinite B
  choose z _ hz using fun i => exists_min_image univ (w i) univ_nonempty
  let φ (x : I → Bool) (i : I) := v i (x i)
  apply (show p ∈ (cubeDerivable G d).comap (LinearMap.funLeft K K φ) → _ from fun h => h)
  refine anchored_span p low z _ fun S hs => ?_
  let g (x) := p (S.piecewise (φ x) z)
  have deg : g ∈ lowDegree K I t := low (fun i a => if i ∈ S then v i a else z i)
  change g ∈ cubeDerivable G d
  refine mem_cubeDerivable_of_mem (localInput S hs g ?_ ?_) (lowDegree_mono room deg)
  · intro x y he
    apply congrArg p
    funext i
    by_cases h : i ∈ S
    · simp [h, φ, he _ h]
    · simp [h]
  · intro x hn u hu
    apply (fault _ hn).trans
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ S
    · simp [φ, h, hu _ h]
    · simpa [h] using hz i _ (mem_univ (u i))

end
end Cslib.Logic.PL.PC.Rectangle
