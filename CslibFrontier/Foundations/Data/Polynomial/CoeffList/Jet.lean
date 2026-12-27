/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger, SiliconRaven.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger, SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Algebra.Polynomial.MonomialSums
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Fixed-width arithmetic on coefficient lists

Store the coefficients of degrees below `J` in ascending order, retaining all
`J` slots even after cancellation. Missing input entries read as zero. No
decidable equality on coefficients is needed to compute these lists.

## Main definitions

* `Cslib.ForMathlib.Polynomial.CoeffList.truncJet` truncates or pads to the chosen width.
* `Cslib.ForMathlib.Polynomial.CoeffList.mulJet` computes the low Cauchy product.
* `Cslib.ForMathlib.Polynomial.CoeffList.subJet` and
  `Cslib.ForMathlib.Polynomial.CoeffList.sumJet` act coefficient by coefficient.

## Main results

* `Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_mulJet` recovers a product that fits.
* `Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_subJet` and
  `Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_sumJet` require only the result to fit.

## References

The fixed-width sum and difference are adapted from [OCT/Dense.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Dense.lean
-/

public section

namespace Cslib.ForMathlib.Polynomial.CoeffList

open _root_.Polynomial

variable {R α : Type*} {J : ℕ}

/-- Truncate or zero-pad the list to length `J`. -/
@[expose] def truncJet [Zero R] (J : ℕ) (u : List R) : List R :=
  (List.range J).map fun k => u.getD k 0

/-- The coefficient of degree `k` in the Cauchy product of the two lists. -/
@[expose] def cauchyCoeff [AddMonoid R] [Mul R] (u v : List R) (k : ℕ) : R :=
  ((List.range (k + 1)).map fun i => u.getD i 0 * v.getD (k - i) 0).sum

/-- Compute the first `J` coefficients of the product. -/
@[expose] def mulJet [AddMonoid R] [Mul R] (J : ℕ) (u v : List R) : List R :=
  (List.range J).map (cauchyCoeff u v)

/-- Subtract the first `J` coefficients of the zero-extended inputs. -/
@[expose] def subJet [Zero R] [Sub R] (J : ℕ) (u v : List R) : List R :=
  (List.range J).map fun k => u.getD k 0 - v.getD k 0

/-- Sum the first `J` coefficients of each zero-extended input. -/
@[expose] def sumJet [AddCommMonoid R] (J : ℕ) (s : Finset α) (f : α → List R) : List R :=
  (List.range J).map fun k => ∑ i ∈ s, (f i).getD k 0

/-- Truncation or padding gives exactly the requested length. -/
@[simp] theorem length_truncJet [Zero R] (J : ℕ) (u : List R) : (truncJet J u).length = J := by
  simp [truncJet]

/-- The product retains all `J` positions. -/
@[simp] theorem length_mulJet [AddMonoid R] [Mul R] (J : ℕ) (u v : List R) :
    (mulJet J u v).length = J := by
  simp [mulJet]

/-- The difference retains all `J` positions. -/
@[simp] theorem length_subJet [Zero R] [Sub R] (J : ℕ) (u v : List R) :
    (subJet J u v).length = J := by
  simp [subJet]

/-- The sum retains all `J` positions, even for an empty index set. -/
@[simp] theorem length_sumJet [AddCommMonoid R] (J : ℕ) (s : Finset α) (f : α → List R) :
    (sumJet J s f).length = J := by
  simp [sumJet]

private theorem ofCoeffList_range [Semiring R] {f : ℕ → R} {p : R[X]}
    (hf : ∀ k, f k = p.coeff k) (hd : p.natDegree < J) :
    ofCoeffList ((List.range J).map f) = p := by
  rw [funext hf]
  exact ofCoeffList_coeffsBelow hd

/-- The Cauchy product computes each coefficient of the polynomial product. -/
theorem cauchyCoeff_eq [Semiring R] (u v : List R) (k : ℕ) :
    cauchyCoeff u v k = (ofCoeffList u * ofCoeffList v).coeff k := by
  simp only [cauchyCoeff, List.sum_map_range_eq_sum_range, coeff_mul_eq_sum_range,
    coeff_ofCoeffList]

/-- A polynomial of degree below the width survives truncation and padding. -/
theorem ofCoeffList_truncJet [Semiring R] {u : List R} {p : R[X]}
    (hu : ofCoeffList u = p) (hd : p.natDegree < J) : ofCoeffList (truncJet J u) = p :=
  ofCoeffList_range (fun k => by rw [← hu, coeff_ofCoeffList]) hd

/-- The fixed-width product is exact whenever the product fits. -/
theorem ofCoeffList_mulJet [Semiring R] {u v : List R} {p q : R[X]}
    (hu : ofCoeffList u = p) (hv : ofCoeffList v = q) (hd : (p * q).natDegree < J) :
    ofCoeffList (mulJet J u v) = p * q :=
  ofCoeffList_range (fun k => by rw [cauchyCoeff_eq, hu, hv]) hd

/-- The fixed-width difference is exact whenever the difference fits. -/
theorem ofCoeffList_subJet [Ring R] {u v : List R} {p q : R[X]}
    (hu : ofCoeffList u = p) (hv : ofCoeffList v = q) (hd : (p - q).natDegree < J) :
    ofCoeffList (subJet J u v) = p - q :=
  ofCoeffList_range (fun k => by rw [← hu, ← hv, coeff_sub, coeff_ofCoeffList,
    coeff_ofCoeffList]) hd

/-- The fixed-width sum is exact whenever the sum fits, even if some terms do not. -/
theorem ofCoeffList_sumJet [Semiring R] {s : Finset α} {f : α → List R} {P : α → R[X]}
    (hf : ∀ i ∈ s, ofCoeffList (f i) = P i) (hd : (∑ i ∈ s, P i).natDegree < J) :
    ofCoeffList (sumJet J s f) = ∑ i ∈ s, P i := by
  refine ofCoeffList_range (fun k => ?_) hd
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => by rw [← hf i hi, coeff_ofCoeffList]

end Cslib.ForMathlib.Polynomial.CoeffList
