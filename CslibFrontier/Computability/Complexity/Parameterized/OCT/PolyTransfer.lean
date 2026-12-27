/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyBounds
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Shadow
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Transfer

/-!
# Polynomial numerators for the port transfers

For valid labels, Cramer's rule writes each transfer entry as a ratio of integer
polynomials. Within each system the common denominator has valuation one at zero.
The forward determinant is a nonzero constant, and the reverse determinant has
nonzero constant coefficient because the reverse system becomes diagonal at zero.
Thus the subset tests survive clearing both denominators.

## Main definitions

* `Cslib.Complexity.OCT.Transfer.system` marks the internal off-diagonal entries
  of the reverse system with the indeterminate.
* `Cslib.Complexity.OCT.Transfer.numerator` takes the determinant after replacing a
  single interior column by a port column.

## Main results

* `Cslib.Complexity.OCT.atZero_compare_lt` compares nonzero pivots by their first
  nonzero coefficient indices.
* `Cslib.Complexity.OCT.Transfer.numerator_bound` bounds degrees and coefficients.
* `Cslib.Complexity.OCT.Transfer.poly_tests` gives the separation property for
  the two families of numerators.

## References

Adapted from SiliconRaven's [OCT/PolyTransfer.lean][original] and
[OCT/Order.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Order.lean).

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/PolyTransfer.lean
-/

public section

namespace Cslib.Complexity.OCT

/-- Map integer coefficients into the rationals and then take the rational function. -/
noncomputable def toRatFunc : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- A zero test on an integer polynomial suffices for its image. -/
theorem toRatFunc_injective : Function.Injective toRatFunc :=
  (RatFunc.algebraMap_injective ℚ).comp (Polynomial.map_injective _ Int.cast_injective)

open IsDedekindDomain.HeightOneSpectrum in
private theorem atZero_integerPoly {p : Polynomial ℤ} (hp : p ≠ 0) :
    atZero (toRatFunc p) = WithZero.exp (-(p.natTrailingDegree : ℤ)) := by
  let f := p.map (Int.castRingHom ℚ)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have hd : p.natTrailingDegree = f.natTrailingDegree := by
    simpa only [map_zero, Polynomial.rootMultiplicity_eq_natTrailingDegree'] using
      (Polynomial.eq_rootMultiplicity_map (p := p) (f := Int.castRingHom ℚ) Int.cast_injective 0)
  change atZero (algebraMap _ (RatFunc ℚ) f) = _
  rw [hd]
  obtain ⟨g, he, hg⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  simp only [map_zero, sub_zero, Polynomial.rootMultiplicity_eq_natTrailingDegree'] at he hg
  have hunit : atZero (algebraMap _ (RatFunc ℚ) g) = 1 := by
    rw [atZero, valuation_of_algebraMap, intValuation_eq_one_iff, Polynomial.idealX_span,
      Ideal.mem_span_singleton]
    exact hg
  nth_rw 1 [he]
  rw [map_mul, map_pow, map_mul, map_pow, hunit, mul_one, RatFunc.algebraMap_X,
    atZero, Polynomial.valuation_X_eq_neg_one, ← WithZero.exp_nsmul]
  simp

/-- Among nonzero polynomials a smaller valuation means a later first nonzero coefficient. -/
theorem atZero_compare_lt (p q : Polynomial ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    atZero (toRatFunc p) < atZero (toRatFunc q) ↔
      q.natTrailingDegree < p.natTrailingDegree := by
  simp [atZero_integerPoly hp, atZero_integerPoly hq]

namespace Transfer

open Matrix Minors

variable {U P : Type*} [DecidableEq U]

/-- Integer labels on the interior and port columns. -/
abbrev Input (U P : Type*) := Matrix U (U ⊕ P) ℤ

/-- Only off-diagonal interior entries of the reverse system carry a factor of `X`. -/
@[expose] def power (rev : Bool) (i : U) : U ⊕ P → ℕ
  | .inl j => if rev = true ∧ i ≠ j then 1 else 0
  | .inr _ => 0

/-- Degree one suffices in both directions. -/
theorem power_le (rev : Bool) (i : U) (j : U ⊕ P) : power rev i j ≤ 1 := by
  cases j <;> simp only [power]
  · split <;> simp
  · exact Nat.zero_le _

/-- Form the forward or reverse polynomial system before selecting columns. -/
@[expose]
noncomputable def system (rev : Bool) (M : Input U P) : Matrix U (U ⊕ P) (Polynomial ℤ) :=
  fun i j => Polynomial.monomial (power rev i j) (M i j)

/-- Marking an entry with a power of `X` preserves the absolute value of its label
as the coefficient norm, including for a zero label. -/
theorem system_norm (rev : Bool) (M : Input U P) (i : U) (j : U ⊕ P) :
    (system rev M i j).coeffNorm1 = (M i j).natAbs :=
  Polynomial.sum_monomial_index (M i j) (fun _ => Int.natAbs) Int.natAbs_zero

variable [Fintype U]

/-- The Cramer numerator for the transfer from port `p` to row `i`. -/
@[expose]
noncomputable def numerator (rev : Bool) (M : Input U P) (i : U) (p : P) : Polynomial ℤ :=
  ((system rev M).submatrix id (Function.update Sum.inl i (.inr p))).det

/-- Uniform degree and coefficient bounds from the dimension and the labels in the minor. -/
theorem numerator_bound (rev : Bool) (M : Input U P) {b L : ℕ}
    (hn : Fintype.card U ≤ L) (i : U) (p : P)
    (hb : ∀ j k, |M j (Function.update Sum.inl i (.inr p) k)| ≤ 2 ^ b) :
    Small (numerator rev M i p) L (L * (b + L)) := by
  let c := Function.update Sum.inl i (.inr p)
  have hnorm (j k : U) : (system rev M j (c k)).coeffNorm1 ≤ 2 ^ b := by
    rw [system_norm]
    have h := hb j k
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have h := Small.det ((system rev M).submatrix id c)
    (fun j k => (Polynomial.natDegree_monomial_le _).trans (power_le rev j (c k))) hnorm
  simp only [mul_one] at h
  exact h.mono hn (Nat.mul_le_mul hn (Nat.add_le_add_left hn b))

/-- Cramer's rule for the port column p at row i. -/
private theorem replace_eq {K : Type*} [Field K] (M : Matrix U (U ⊕ P) K)
    (h : (M.submatrix id Sum.inl).det ≠ 0) (i : U) (p : P) :
    (M.submatrix id (Function.update Sum.inl i (.inr p))).det =
      (M.submatrix id Sum.inl).det * Paths.transfer M i p := by
  have he : M.submatrix id (Function.update Sum.inl i (.inr p)) =
      (M.submatrix id Sum.inl).updateCol i (fun j => M j (.inr p)) := by
    ext j k
    by_cases h : k = i <;> simp [h]
  rw [he, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr h)]
  rfl

private theorem forward_map (M : Input U P) (c : U → U ⊕ P) :
    toRatFunc ((system false M).submatrix id c).det =
      algebraMap ℚ (RatFunc ℚ) ((M.map (Int.castRingHom ℚ)).submatrix id c).det := by
  rw [RingHom.map_det_submatrix, RingHom.map_det_submatrix]
  congr 2
  ext i j
  cases j <;> simp [system, power, toRatFunc]

private theorem reverse_map (M : Input U P) (c : U → U ⊕ P) :
    toRatFunc ((system true M).submatrix id c).det =
      ((Paths.rationalSystem (M.map (Int.castRingHom ℚ))).submatrix id c).det := by
  rw [RingHom.map_det_submatrix]
  congr 2
  ext i (k | p)
  · by_cases h : i = k <;> simp [system, power, h, toRatFunc,
      ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
  · simp [system, power, toRatFunc]

private theorem reverse_unit (M : Input U P) (hm : ∀ i, M i (.inl i) ≠ 0) :
    atZero (toRatFunc ((system true M).submatrix id Sum.inl).det) = 1 := by
  let f := ((system true M).submatrix id Sum.inl).det
  have he : f.eval 0 ≠ 0 := by
    change Polynomial.evalRingHom (0 : ℤ) ((system true M).submatrix id Sum.inl).det ≠ 0
    rw [RingHom.map_det]
    have hd : ((system true M).submatrix id Sum.inl).map (Polynomial.evalRingHom 0) =
        diagonal (fun i => M i (.inl i)) := by
      ext i j
      by_cases h : i = j <;> simp [system, power, h]
    rw [RingHom.mapMatrix_apply, hd, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hm i)
  have hf : f ≠ 0 := fun h => he (by simp [h])
  have hd : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
  rw [atZero_integerPoly hf, hd]
  simp

-- A singular specialization at one is compatible with valuation one at zero.
-- The constant coefficient need not equal one.
private example :
    let M : Input (Fin 2) Empty := fun _ _ => 2
    let f := ((system true M).submatrix id Sum.inl).det
    f.eval 0 = 4 ∧ f.eval 1 = 0 ∧ atZero (toRatFunc f) = 1 := by
  refine ⟨?_, ?_, reverse_unit _ (by simp)⟩ <;>
    norm_num [Matrix.det_fin_two, system, power, ← Polynomial.C_mul_X_pow_eq_monomial]

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq H]
variable {E : Digraph (PortVertex W H)}
variable {K : Finset W} {c : W → Bool} {D : Finset H}

/-- Cramer numerators distinguish every subset of a canonical separator.
The two matrices depend only on the labels, independently of the active ports. -/
theorem poly_tests {F : Input (H ⊕ H) (W × Bool)} {G : Input H (W × Bool)}
    (hF : Label (OCT.forward E) (F.map (Int.castRingHom ℚ)))
    (hG : Label (OCT.reverse E) (G.map (Int.castRingHom ℚ)))
    (s : PortShape E) (can : Canonical E K c D) :
    Shadow.Separates atZero (fun i => toRatFunc ∘ numerator false F (.inr i))
      (fun i => toRatFunc ∘ numerator true G i) D := by
  let A := F.map (Int.castRingHom ℚ)
  let B := G.map (Int.castRingHom ℚ)
  let a := toRatFunc ((system false F).submatrix id Sum.inl).det
  let b := toRatFunc ((system true G).submatrix id Sum.inl).det
  have hf := hF.invertible (fun _ => .inl rfl)
  have ha : atZero a = 1 := by
    rw [show a = _ from forward_map F Sum.inl]
    exact Valuation.IsTrivialOn.eq_one _ hf
  have hb : atZero b = 1 := reverse_unit G (by
    intro i hi
    have hn := (hG.entry i (.inl i)).mpr (.inl rfl)
    simp [hi] at hn)
  have hg : ((Paths.rationalSystem B).submatrix id Sum.inl).det ≠ 0 := by
    rw [← reverse_map]
    intro h
    change b = 0 at h
    simp [h] at hb
  have hc (i : H) : toRatFunc ∘ numerator false F (.inr i) = a • copies A i := by
    funext j
    change toRatFunc (numerator false F (.inr i) j) =
      a * algebraMap ℚ (RatFunc ℚ) (Paths.transfer A (.inr i) j)
    rw [numerator, forward_map, replace_eq _ hf, map_mul,
      show a = _ from forward_map F Sum.inl]
  have ho (i : H) : toRatFunc ∘ numerator true G i = b • originals B i := by
    funext j
    change toRatFunc (numerator true G i j) =
      b * Paths.transfer (Paths.rationalSystem B) i j
    rw [numerator, reverse_map, replace_eq _ hg, show b = _ from reverse_map G Sum.inl]
  intro Y hY
  obtain ⟨p, q, hpq⟩ := tests hF hG s can Y hY
  refine ⟨p, q, ?_⟩
  simpa only [hc, ho, smul_dotProduct, smul_eq_mul, map_mul, ha, hb, one_mul] using hpq

end Transfer

end Cslib.Complexity.OCT
