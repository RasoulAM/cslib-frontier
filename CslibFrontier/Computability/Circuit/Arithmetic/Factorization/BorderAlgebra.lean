/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Foundations.Data.MvPolynomial.MapLinear

/-!
# Formula Composition and Finite-Extension Coordinate Descent for Border Circuits

This module provides reusable building-block lemmas for border-complexity factorization closure
inside `namespace Cslib.Circuits.Arithmetic`:

1. Evaluating an unbounded-fan-in `SPFormula` on polynomials computed within `S` nodes
   (`computedWithin_aeval_spFormula`).
2. Bilinear basis-coordinate multiplication laws for coefficientwise linear projections on Laurent
   series and multivariate polynomials (`mapLaurentLinear_mul_basis`, `mapMvLinear_mul_laurent`),
   preservation of border approximation (`approximates_mapMvLinear`), and `ComputedWithin` descent
   across a finite free algebra extension (`computedWithin_coord_descent`).

### Scope note

These lemmas are original explicit-bound building blocks supporting the border-complexity
factorization closure milestone tracked in `#14351`; they do not claim to formalize the full
factorization theorem of [Bürgisser][Burgisser2004], and primary-source locators in
[Burgisser2004] are not verified here.

## Main results

* `Cslib.Circuits.Arithmetic.computedWithin_aeval_spFormula`: node bound for evaluating an
  `SPFormula` on polynomials computed within `S` nodes over any commutative semiring and variable
  type.
* `Cslib.Circuits.Arithmetic.mapLaurentLinear_mul_basis`,
  `Cslib.Circuits.Arithmetic.mapMvLinear_mul_laurent`,
  `Cslib.Circuits.Arithmetic.approximates_mapMvLinear`,
  `Cslib.Circuits.Arithmetic.computedWithin_coord_descent`: basis-coordinate multiplication laws,
  coordinate projection of border approximation, and `ComputedWithin` descent across a finite
  free extension.

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits
open Cslib.ForMathlib.MvPolynomial (mapLinear coeff_mapLinear mapLinear_rename)
open scoped LaurentSeries

section FormulaComposition

/-- Evaluating an `SPFormula` on polynomials computed within `S` nodes over `L` (with scalar
constants mapped via `φ : K →+* L`) costs at most `5 * F_sp.nodeCount * (S + 1) - 3` nodes. -/
theorem computedWithin_aeval_spFormula {K L σ : Type*} [CommSemiring K] [CommSemiring L]
    {M S : ℕ} (φ : K →+* L) (F_sp : SPFormula K M) (P : Fin M → MvPolynomial σ L)
    (hP : ∀ i, ComputedWithin (P i) S) :
    ComputedWithin (aeval P (MvPolynomial.map φ F_sp.polynomial))
      (5 * F_sp.nodeCount * (S + 1) - 3) := by
  have h5_ge (G : SPFormula K M) : 5 ≤ 5 * G.nodeCount * (S + 1) :=
    (Nat.le_mul_of_pos_right 5 (Formula.nodeCount_pos G)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos S))
  have hsub {a : ℕ} (h : 5 ≤ a) :
      1 + (a - 3) + 1 ≤ a - 1 ∧ a - 1 + 1 = a ∧ a - 3 + 1 ≤ a := by omega
  have hstep (x : ℕ) : 5 * (x + 1) * (S + 1) = 5 * x * (S + 1) + 5 * S + 5 := by ring
  induction F_sp with
  | input i =>
    simpa [SPFormula.polynomial] using (hP i).mono (by omega)
  | gate op args ih =>
    cases op with
    | const c =>
      simpa [SPFormula.polynomial, Formula.eval_gate, sigmaPiInterpretationWith,
        Formula.nodeCount_gate] using (computedWithin_C (σ := σ) (φ c)).mono (by omega)
    | add r c =>
      simp only [SPFormula.polynomial, Formula.eval_gate, sigmaPiInterpretationWith,
        Formula.nodeCount_gate, map_sum, map_mul, MvPolynomial.map_C, aeval_C]
      refine (ComputedWithin.sum_hetero univ fun j _ =>
        ((computedWithin_C (φ (c j))).mul (ih j)).mono (hsub (h5_ge (args j))).1).mono ?_
      have hsum_eq : ∑ j : Fin r, (5 * (args j).nodeCount * (S + 1) - 1 + 1) =
          5 * (∑ j : Fin r, (args j).nodeCount) * (S + 1) :=
        (sum_congr rfl fun j _ => (hsub (h5_ge (args j))).2.1).trans (by rw [mul_sum, sum_mul])
      rw [hsum_eq, hstep (∑ j : Fin r, (args j).nodeCount)]
      omega
    | mul r =>
      simp only [SPFormula.polynomial, Formula.eval_gate, sigmaPiInterpretationWith,
        Formula.nodeCount_gate, map_prod]
      refine (ComputedWithin.prod_hetero univ fun j _ => ih j).mono ?_
      have hsum_le : ∑ j : Fin r, (5 * (args j).nodeCount * (S + 1) - 3 + 1) ≤
          5 * (∑ j : Fin r, (args j).nodeCount) * (S + 1) :=
        (sum_le_sum fun j _ => (hsub (h5_ge (args j))).2.2).trans_eq (by rw [mul_sum, sum_mul])
      rw [hstep (∑ j : Fin r, (args j).nodeCount)]
      change (∑ j : Fin r, (5 * (args j).nodeCount * (S + 1) - 3 + 1)) + 1 ≤ _
      omega

end FormulaComposition

section ExtensionDescent

/-- Bilinear expansion of `LaurentSeries.mapLinear (B.coord c) (a * b)` along an `F`-basis `B`
of `E`. -/
theorem mapLaurentLinear_mul_basis {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {m : ℕ} (B : Module.Basis (Fin m) F E) (c : Fin m) (a b : E⸨X⸩) :
    Cslib.RingTheory.LaurentSeries.mapLinear (B.coord c) (a * b) =
      ∑ i : Fin m, ∑ j : Fin m,
        HahnSeries.C (B.coord c (B i * B j)) *
          (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord i) a *
            Cslib.RingTheory.LaurentSeries.mapLinear (B.coord j) b) := by
  classical
  ext k
  rw [Cslib.RingTheory.LaurentSeries.coeff_mapLinear, HahnSeries.coeff_mul, map_sum,
    HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_sum]
  have hinner (i j : Fin m) :
      (HahnSeries.C (B.coord c (B i * B j)) *
        (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord i) a *
          Cslib.RingTheory.LaurentSeries.mapLinear (B.coord j) b)).coeff k =
      ∑ pq ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support k,
        B.coord c (B i * B j) * (B.coord i (a.coeff pq.1) * B.coord j (b.coeff pq.2)) := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    change B.coord c (B i * B j) *
      (a.map (B.coord i : ZeroHom E F) * b.map (B.coord j : ZeroHom E F)).coeff k = _
    rw [HahnSeries.coeff_mul_left a.isPWO_support (HahnSeries.support_map_subset a _),
      Finset.mul_sum]
    refine Finset.sum_subset (fun pq hpq => Finset.mem_antidiagonal.mpr
      ⟨(Finset.mem_antidiagonal.mp hpq).1,
        HahnSeries.support_map_subset b _ (Finset.mem_antidiagonal.mp hpq).2.1,
        (Finset.mem_antidiagonal.mp hpq).2.2⟩) fun pq hpq hnot => by
      obtain ⟨h1, _, hsum⟩ := Finset.mem_antidiagonal.mp hpq
      have h0 : B.repr (b.coeff pq.2) j = 0 :=
        not_not.mp fun hne => hnot (Finset.mem_antidiagonal.mpr ⟨h1, hne, hsum⟩)
      simp [h0]
  simp_rw [hinner]
  symm
  rw [sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine sum_congr rfl fun pq _ => ?_
  conv_rhs => rw [← B.sum_repr (a.coeff pq.1), ← B.sum_repr (b.coeff pq.2), Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Bilinear expansion of
`Cslib.ForMathlib.MvPolynomial.mapLinear (LaurentSeries.mapLinear (B.coord c)) (P * Q)` along an
`F`-basis `B` of `E`. -/
theorem mapMvLinear_mul_laurent {F E σ : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {m : ℕ} (B : Module.Basis (Fin m) F E) (c : Fin m) (P Q : MvPolynomial σ E⸨X⸩) :
    mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord c)) (P * Q) =
      ∑ i : Fin m, ∑ j : Fin m,
        MvPolynomial.C (HahnSeries.C (B.coord c (B i * B j))) *
          (mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord i)) P *
            mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord j)) Q) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coeff_mapLinear, MvPolynomial.coeff_mul, map_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul,
    Finset.mul_sum, coeff_mapLinear]
  symm
  rw [sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact sum_congr rfl fun pq _ =>
    (mapLaurentLinear_mul_basis B c (P.coeff pq.1) (Q.coeff pq.2)).symm

/-- Coefficientwise linear projection preserves border approximation (`Approximates`). -/
theorem approximates_mapMvLinear {F E σ : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (f : E →ₗ[F] F) {Q : MvPolynomial σ E⸨X⸩} {P : MvPolynomial σ E} (h : Approximates Q P) :
    Approximates (mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear f) Q)
      (mapLinear f P) := by
  intro d i hi
  rw [coeff_mapLinear, Cslib.RingTheory.LaurentSeries.coeff_mapLinear, h d i hi,
    coeff_mapLinear]
  split_ifs <;> simp

/-- Circuit descent from `E⸨X⸩` to `F⸨X⸩` along an `F`-basis `B` of `E`, over any variable type
`σ` and without ambient variable-count overhead. -/
theorem computedWithin_coord_descent {F E σ : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {m S : ℕ} (B : Module.Basis (Fin m) F E) {Q : MvPolynomial σ E⸨X⸩}
    (hQ : ComputedWithin Q S) (j₀ : Fin m) :
    ComputedWithin
      (mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord j₀)) Q)
      (S * (m * (4 * m ^ 2 + 2) + 1)) := by
  classical
  obtain ⟨n', x, c, hc_le, rfl⟩ := hQ
  obtain ⟨l, hl_steps, k₀, hk₀_lt, hk₀_eq⟩ :=
    ComputedWithin.exists_steps (P := c.polynomial 0) (s := S) ⟨n', id, c, hc_le, by simp⟩
  let U := MvPolynomial (Fin n') F⸨X⸩
  let I : Interpretation (arithSignature F⸨X⸩) U := arithInterpretationWith F⸨X⸩ MvPolynomial.C
  let coordFn (k : ℕ) (j : Fin m) : (Fin n' → U) → U := fun z =>
    aeval z (mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord j)) (l k))
  let targets (t : ℕ) : Set ((Fin n' → U) → U) := { f | ∃ k < t, ∃ j : Fin m, f = coordFn k j }
  let hconst {s : Set ((Fin n' → U) → U)} (a : F⸨X⸩) :=
    Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := s) a
  let hmul {s : Set ((Fin n' → U) → U)} {f g : (Fin n' → U) → U} {a b : ℕ}
      (hf : Synthesis I s {f} a) (hg : Synthesis I s {g} b) :=
    Synthesis.combine hf hg
      (Synthesis.arith_mul (Set.mem_insert_self _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton_self _)))
  have hstep : ∀ t ≤ S, Synthesis I (inputs n') (targets t) (t * (m * (4 * m ^ 2 + 2))) :=
    Nat.rec (fun _ => (show targets 0 = ∅ from Set.eq_empty_of_forall_notMem
        fun _ ⟨k, hk, _⟩ => Nat.not_lt_zero k hk) ▸
      (Nat.zero_mul _).symm ▸ Synthesis.of_subset (Set.empty_subset _))
      fun t ih htS => ((ih (Nat.le_of_succ_le htS)).comp
        ((Synthesis.family (coordFn t) (fun _ => 4 * m ^ 2 + 2) fun j => by
          rcases hl_steps t (Nat.lt_of_succ_le htS) with
            ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i₁, hi₁, i₂, hi₂, hadd⟩ | ⟨i₁, hi₁, i₂, hi₂, hmul'⟩
          · exact (show coordFn t j = fun z => C (HahnSeries.C (B.coord j 1)) * z i from
              funext fun z => by simp [coordFn, U, hi, algebraMap_eq]) ▸
              (hmul (hconst _) (Synthesis.of_mem (Or.inl (Set.mem_range_self i)))).mono
                le_rfl le_rfl (by omega)
          · exact (show coordFn t j = fun _ =>
                C (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord j) a) from
              funext fun z => by simp [coordFn, U, ha, algebraMap_eq]) ▸
              (hconst _).mono le_rfl le_rfl (by omega)
          · exact (show coordFn t j = fun z => coordFn i₁ j z + coordFn i₂ j z from
              funext fun z => by simp [coordFn, hadd]) ▸
              (Synthesis.arith_add (Or.inr ⟨i₁, hi₁, j, rfl⟩) (Or.inr ⟨i₂, hi₂, j, rfl⟩)).mono
                le_rfl le_rfl (by omega)
          · let term (ab : Fin m × Fin m) : (Fin n' → U) → U := fun z =>
              C (HahnSeries.C (B.coord j (B ab.1 * B ab.2))) *
                (coordFn i₁ ab.1 z * coordFn i₂ ab.2 z)
            rw [show coordFn t j = fun z => ∑ ab : Fin m × Fin m, term ab z from funext fun z => by
              simp only [coordFn, hmul', mapMvLinear_mul_laurent B j, map_sum, map_mul, aeval_C,
                Fintype.sum_prod_type, term]
              rfl]
            refine ((by simpa only [map_zero] using hconst (s := inputs n' ∪ targets t) 0 :
              Synthesis I _ {fun _ => (0 : U)} 1).comp
              (Synthesis.arith_sum univ term (fun _ => 3) (Or.inr rfl) fun ab _ =>
                (hmul (hconst _) (hmul (Synthesis.of_mem (Or.inl (Or.inr ⟨i₁, hi₁, ab.1, rfl⟩)))
                  (Synthesis.of_mem (Or.inl (Or.inr ⟨i₂, hi₂, ab.2, rfl⟩))))).mono
                  le_rfl le_rfl (by omega))).mono le_rfl Set.subset_union_right ?_
            simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
            exact (show 1 + m * m * (3 + 1) = 4 * m ^ 2 + 1 by ring) ▸ Nat.le_succ _).mono
          le_rfl le_rfl (by simp))).mono le_rfl
        (fun _ ⟨k, hk, j, h⟩ => h ▸ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
          (fun hlt => .inl ⟨k, hlt, j, rfl⟩) (fun heq => .inr ⟨j, heq ▸ rfl⟩))
        (le_of_eq (Nat.succ_mul t _).symm)
  obtain ⟨c', hc', hsz⟩ := ((hstep S le_rfl).mono le_rfl
    (Set.singleton_subset_iff.mpr ⟨k₀, hk₀_lt, j₀, rfl⟩) le_rfl).exists_circuit
  exact ⟨n', x, c', (Nat.add_le_add ((Nat.le_add_right n' c.size).trans hc_le) hsz).trans_eq
    (by ring), by
      rw [mapLinear_rename, Circuit.polynomial, hc' X]
      exact congrArg (MvPolynomial.rename x)
        (by simpa only [coordFn, hk₀_eq, single] using aeval_X_left_apply (R := F⸨X⸩) _)⟩

end ExtensionDescent

section SanityChecks

private theorem approximates_add_single_one {R σ : Type*} [CommRing R] (P : MvPolynomial σ R)
    (c : R) :
    Approximates (MvPolynomial.map HahnSeries.C P + MvPolynomial.C (HahnSeries.single 1 c)) P := by
  simpa only [add_zero] using (approximates_map_C P).add
    (show Approximates (MvPolynomial.C (HahnSeries.single 1 c) : MvPolynomial σ R⸨X⸩) 0 from
      fun d i hi => by
        classical
        by_cases h0 : d = 0
        · simp [coeff_C, h0, show i ≠ 1 by omega]
        · simp [coeff_C, h0])

private example :
    Approximates
      ((X (0 : Fin 2) + MvPolynomial.C (HahnSeries.single 1 (1 : ℚ))) *
          (X 1 + MvPolynomial.C (HahnSeries.single 1 (2 : ℚ))) +
        MvPolynomial.C (HahnSeries.C (3 : ℚ)))
      (X (0 : Fin 2) * X 1 + MvPolynomial.C 3) := by
  have h1 := approximates_add_single_one (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) 1
  have h2 := approximates_add_single_one (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) 2
  simp only [MvPolynomial.map_X] at h1 h2
  simpa only [MvPolynomial.map_C] using (h1.mul h2).add (approximates_map_C (MvPolynomial.C 3))

private example :
    let B : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
    let Q : MvPolynomial (Fin 1) (Fin 2 → ℚ)⸨X⸩ :=
      X (0 : Fin 1) + MvPolynomial.C (HahnSeries.single 1 (fun _ => (1 : ℚ)))
    ComputedWithin
        (mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord 0)) Q)
        (3 * (2 * (4 * 2 ^ 2 + 2) + 1)) ∧
      Approximates
        (mapLinear (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord 0)) Q)
        (mapLinear (B.coord 0)
          (X (0 : Fin 1) : MvPolynomial (Fin 1) (Fin 2 → ℚ))) := by
  intro B Q
  have hQ : ComputedWithin Q 3 := (computedWithin_X 0).add (computedWithin_C _)
  have hA : Approximates Q (X (0 : Fin 1) : MvPolynomial (Fin 1) (Fin 2 → ℚ)) := by
    simpa only [Q, MvPolynomial.map_X] using
      approximates_add_single_one (X (0 : Fin 1) : MvPolynomial (Fin 1) (Fin 2 → ℚ))
        (fun _ => (1 : ℚ))
  exact ⟨computedWithin_coord_descent B hQ 0, approximates_mapMvLinear (B.coord 0) hA⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
