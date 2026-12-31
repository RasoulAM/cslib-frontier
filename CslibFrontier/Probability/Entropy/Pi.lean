/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.PMF.Expect

/-!
# Entropy of independent products

The entropy of an independent product `Cslib.Probability.PMF.pi p` of finite distributions is the
sum of the entropies of its coordinates (`Cslib.Probability.PMF.entropy_pi`)
[Cover and Thomas, Section 2.6][CoverThomas2006]. For two factors this is
`Cslib.Probability.PMF.entropy_prod`.

## Main results

* `Cslib.Probability.PMF.extendedEntropy_of_factorization` adds the marginal entropies of a
  factorized discrete law on arbitrary alphabets.
* `Cslib.Probability.PMF.entropy_pi`: entropy is additive over independent coordinates.
* `Cslib.Probability.PMF.entropy_pi_restrict`: entropy of any coordinate subset of an independent
  product is the sum of the selected coordinate entropies.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.
-/

public section

namespace Cslib.Probability.PMF

/-- Independence gives the sum of the marginal entropies, even for infinite alphabets. -/
theorem extendedEntropy_of_factorization {ι : Type*} [Fintype ι] {α : ι → Type*}
    (P : PMF (∀ i, α i))
    (h : ∀ x, P x = ∏ i, P.map (· i) (x i)) :
    extendedEntropy P = ∑ i, extendedEntropy (P.map (· i)) := by
  simp only [extendedEntropy_eq_tsum, tsum_map_mul]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun x => ?_
  rw [← Finset.mul_sum]
  by_cases hx : P x = 0
  · rw [hx, zero_mul, zero_mul]
  have hp (i : ι) : (P.map (· i) (x i)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_map_iff ..).mpr
      ⟨x, (PMF.mem_support_iff ..).mpr hx, rfl⟩, PMF.apply_ne_top _ _⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => surprisal_nonneg _ _]
  simp only [surprisal, h x, ENNReal.toReal_prod, Real.logb_prod _ _ (fun i _ => hp i),
    Finset.sum_neg_distrib]

/-- Independent coordinates add their entropies: `H(X₁, …, Xₙ) = ∑ᵢ H(Xᵢ)`. -/
theorem entropy_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) : entropy (pi p) = ∑ i, entropy (p i) := by
  have h := congrArg ENNReal.toReal (extendedEntropy_of_factorization (pi p) (by simp))
  simp only [pi_map_eval, extendedEntropy_eq_ofReal] at h
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top] at h
  simpa only [ENNReal.toReal_ofReal (entropy_nonneg _)] using h

/-- Under an independent product distribution `PMF.pi p`, the coordinate-subset entropy is
additive: `H(X_S) = ∑ i ∈ S, H(X_i)`. -/
theorem entropy_pi_restrict {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    (p : ∀ i, PMF (κ i)) (S : Finset ι) :
    entropy ((PMF.pi p).map S.restrict) = ∑ i ∈ S, entropy (p i) := by
  classical
  have h : (PMF.pi p).map S.restrict = PMF.pi fun i : ↥S => p i.val := by
    have h' := pi_map_restrict (· ∈ S) p
    have hf : Subtype.fintype (· ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
    rw [hf] at h'
    exact h'
  rw [h, entropy_pi]
  exact Finset.sum_coe_sort S fun i => entropy (p i)

end Cslib.Probability.PMF
