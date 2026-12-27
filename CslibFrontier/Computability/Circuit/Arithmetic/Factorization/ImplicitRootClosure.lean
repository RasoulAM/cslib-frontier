/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
public import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateImplicitRoot
public import Mathlib.RingTheory.PowerSeries.Substitution

import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure -- shake: keep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Border Interpolation and Constant-Depth Closure for Implicit Power-Series Roots

This module formalizes univariate and bivariate border interpolation and constant-depth
polynomial-size closure for degree-truncated implicit power-series roots over arbitrary fields
with sufficiently many elements (and over infinite positive-characteristic extensions for roots
with multiplicity) inside `namespace Cslib.Circuits.Arithmetic`.

### Scope note

These results are original explicit-bound building blocks supporting the border-complexity and
constant-depth polynomial factorization closure milestones tracked in `#14351`; they do not claim
to formalize the full factorization theorems of [Bürgisser][Burgisser2004] or
[Chou, Kumar, and Solomon][ChouKumarSolomon2019], and primary-source locators in those references
are not verified here.

## Main definitions

* `Cslib.Circuits.Arithmetic.borderInterpWeight`,
  `Cslib.Circuits.Arithmetic.evalLaurentLastTwo`: border interpolation weights and Laurent
  specializations.
* `Cslib.Circuits.Arithmetic.implicitSeriesNodesFormula`,
  `Cslib.Circuits.Arithmetic.implicitSeriesNodesCircuit`: unified constant-depth constructors
  for truncated implicit power-series roots.

## Main results

* `Cslib.Circuits.Arithmetic.exists_powerSeries_borderInterp`,
  `Cslib.Circuits.Arithmetic.approximates_bivarBorderInterp`: univariate and bivariate border
  interpolation.
* `Cslib.Circuits.Arithmetic.exists_spFormula_implicit_root`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_implicit_root`: constant-depth closure of
  truncated simple implicit power-series roots over any field admitting sufficiently many distinct
  evaluation nodes.
* `Cslib.Circuits.Arithmetic.exists_spFormula_implicit_root_charP`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_implicit_root_charP`: positive-characteristic
  constant-depth closure of $\varphi^{p^\ell}$ over any infinite field extension (such as
  $\overline{\mathbb{F}}$).

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits
open scoped _root_.PowerSeries LaurentSeries

/-! ### Border interpolation for formal power series and Laurent approximations -/

section BorderInterpolation

/-- Lagrange interpolation weights extracting the `d`-th coefficient in the border limit from
evaluations at `ε * nodes j` (`j : Fin (d + 1)`). -/
noncomputable def borderInterpWeight {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) (j : Fin (d + 1)) : F :=
  (Lagrange.basis univ nodes j).coeff d

/-- Orthogonality of `borderInterpWeight` against low-degree monomials `nodes j ^ k` (`k ≤ d`). -/
theorem sum_borderInterpWeight_mul_pow {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) {k : ℕ} (hk : k ≤ d) :
    ∑ j : Fin (d + 1), borderInterpWeight nodes j * nodes j ^ k =
      if k = d then 1 else 0 := by
  simpa [borderInterpWeight, Polynomial.coeff_X_pow, eq_comm] using
    (Lagrange.coeff_eq_sum_coeff_basis_smul_eval (K := F) (R := F) (s := univ) (v := nodes)
      nodes.injective.injOn
      ((Polynomial.natDegree_X_pow (R := F) k).trans_lt
        (by simpa using Nat.lt_succ_of_le hk)) d).symm

/-- Low-degree coefficients (`k ≤ d`) of `∑ j, borderInterpWeight nodes j • f(ε * nodes j)` vanish
for `k < d` and equal `coeff d f` at `k = d`. -/
theorem coeff_sum_borderInterp_subst {F R : Type*} [Field F] [CommRing R] [Algebra F R] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) (f : R⟦X⟧) {k : ℕ} (hk : k ≤ d) :
    PowerSeries.coeff k
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
      if k = d then PowerSeries.coeff d f else 0 := by
  rw [map_sum, show ∑ x, PowerSeries.coeff k (borderInterpWeight nodes x •
      f.subst (PowerSeries.C (algebraMap F R (nodes x)) * PowerSeries.X)) =
      (∑ j, borderInterpWeight nodes j * nodes j ^ k) • PowerSeries.coeff k f by
    rw [sum_smul]
    exact sum_congr rfl fun j _ => by
      rw [PowerSeries.coeff_smul,
        _root_.PowerSeries.coeff_subst'
          (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
        finsum_eq_single _ k fun m hm => by
          rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right hm.symm, mul_zero, smul_zero],
        mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one,
        smul_eq_mul, mul_comm, ← map_pow, ← Algebra.smul_def, smul_smul],
    sum_borderInterpWeight_mul_pow nodes hk]
  split_ifs with hkd <;> simp [hkd]

/-- **Univariate border interpolation for formal power series.**
Given `d + 1` distinct scalars `nodes : Fin (d + 1) ↪ F` and any formal power series `f ∈ R⟦X⟧` over
a commutative `F`-algebra `R`, there exists a remainder series `rem ∈ R⟦X⟧` such that
`∑ j, β_j • f(X * α_j) = C (coeff d f) * X ^ d + X ^ (d + 1) * rem`. -/
theorem exists_powerSeries_borderInterp {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {d : ℕ} (nodes : Fin (d + 1) ↪ F) (f : R⟦X⟧) :
    ∃ rem : R⟦X⟧,
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
      PowerSeries.C (PowerSeries.coeff d f) * PowerSeries.X ^ d +
        PowerSeries.X ^ (d + 1) * rem := by
  obtain ⟨rem, hrem⟩ := (PowerSeries.X_pow_dvd_iff (n := d + 1) (φ :=
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) -
        PowerSeries.C (PowerSeries.coeff d f) * PowerSeries.X ^ d)).2 fun k hk => by
    rw [map_sub, coeff_sum_borderInterp_subst nodes f (Nat.le_of_lt_succ hk),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero, sub_self]
  exact ⟨rem, by linear_combination hrem⟩

/-- Specialize the last two variables `(t, y)` of `H : MvPolynomial (Fin (n + 2)) K` to the Laurent
monomials `(ε * α, ε * β)` in `MvPolynomial (Fin n) K⸨X⸩`. -/
@[expose] noncomputable def evalLaurentLastTwo {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    MvPolynomial (Fin (n + 2)) K →+* MvPolynomial (Fin n) K⸨X⸩ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp HahnSeries.C)
    (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β))
      (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 α)) MvPolynomial.X))

@[simp] theorem evalLaurentLastTwo_C {K : Type*} [CommRing K] {n : ℕ} (α β c : K) :
    evalLaurentLastTwo (n := n) α β (C c) = C (HahnSeries.C c) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_last {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    evalLaurentLastTwo (n := n) α β (X (Fin.last (n + 1))) = C (HahnSeries.single 1 β) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_castSucc_last {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    evalLaurentLastTwo (n := n) α β (X (Fin.last n).castSucc) = C (HahnSeries.single 1 α) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_castSucc_castSucc {K : Type*} [CommRing K] {n : ℕ}
    (α β : K) (i : Fin n) :
    evalLaurentLastTwo (n := n) α β (X i.castSucc.castSucc) = X i := by
  simp [evalLaurentLastTwo]

/-- Action of `evalLaurentLastTwo α β` on
`rename (castSucc ∘ castSucc) p * t ^ a * y ^ b`. -/
theorem evalLaurentLastTwo_rename_mul_pow {K : Type*} [CommRing K] {n : ℕ}
    (α β : K) (a b : ℕ) (p : MvPolynomial (Fin n) K) :
    evalLaurentLastTwo α β
      (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p *
        MvPolynomial.X (Fin.last n).castSucc ^ a *
        MvPolynomial.X (Fin.last (n + 1)) ^ b) =
    MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ)) (α ^ a * β ^ b)) *
      MvPolynomial.map HahnSeries.C p := by
  have hren : evalLaurentLastTwo α β (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p) =
      MvPolynomial.map HahnSeries.C p :=
    RingHom.congr_fun (f := (evalLaurentLastTwo (K := K) (n := n) α β).comp
      (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc)).toRingHom)
      (ringHom_ext (fun _ => by simp) (fun _ => by simp [Function.comp_apply])) p
  rw [map_mul, map_mul, hren, map_pow, map_pow, evalLaurentLastTwo_X_castSucc_last,
    evalLaurentLastTwo_X_last, ← C_pow, ← C_pow, HahnSeries.single_pow, HahnSeries.single_pow,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, mul_assoc, ← map_mul,
    HahnSeries.single_mul_single, mul_comm]

/-- Bivariate border interpolation (`Approximates`).
Evaluating `H(x, t, y)` at `(t, y) = (ε * nodes₁ i, ε * nodes₂ j)` and taking the weighted double
sum with `ε ^ (-2 * r) * w₁ i * w₂ j` approximates `[t ^ r y ^ r] H` in
`MvPolynomial (Fin n) K⸨X⸩`. -/
theorem approximates_bivarBorderInterp {K : Type*} [Field K] {n r : ℕ}
    (nodes₁ nodes₂ : Fin (r + 1) ↪ K) (H : MvPolynomial (Fin (n + 2)) K) :
    Approximates
      (∑ ij : Fin (r + 1) × Fin (r + 1),
        MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
          (borderInterpWeight nodes₁ ij.1 * borderInterpWeight nodes₂ ij.2)) *
        evalLaurentLastTwo (nodes₁ ij.1) (nodes₂ ij.2) H)
      (bivarLastCoeff r r H) := by
  let A' := max (H.degreeOf (Fin.last n).castSucc) r
  let B' := max (H.degreeOf (Fin.last (n + 1))) r
  intro d i_ord hi_ord
  let G (b a : ℕ) : K :=
    if i_ord = -(2 * (r : ℤ)) + ((a : ℤ) + (b : ℤ)) then
      (∑ i, borderInterpWeight nodes₁ i * nodes₁ i ^ a) *
        (∑ j, borderInterpWeight nodes₂ j * nodes₂ j ^ b) * (bivarLastCoeff a b H).coeff d
    else 0
  conv_lhs => rw [bivar_decomp_lastTwo H (A := A') (B := B') (le_max_left _ r) (le_max_left _ r)]
  simp_rw [map_sum, Finset.mul_sum, evalLaurentLastTwo_rename_mul_pow]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := univ) (t := range (A' + 1)), MvPolynomial.coeff_sum,
    HahnSeries.coeff_sum]
  trans ∑ b ∈ range (B' + 1), ∑ a ∈ range (A' + 1), G b a
  · refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    simp_rw [G, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero,
      HahnSeries.coeff_single]
    split_ifs
    · rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => (sum_congr rfl fun j _ => by ring).trans (sum_mul ..).symm
    · simp
  · have hzero {b a : ℕ} (hne : b ≠ r ∨ a ≠ r) : G b a = 0 := by
      dsimp only [G]
      split_ifs with h
      · rcases lt_or_ge a r with ha | ha
        · simp [sum_borderInterpWeight_mul_pow nodes₁ ha.le, ha.ne]
        · have hb : b < r := by omega
          simp [sum_borderInterpWeight_mul_pow nodes₂ hb.le, hb.ne]
      · rfl
    rw [sum_eq_single_of_mem r (mem_range_succ_iff.mpr (le_max_right _ r))
          (fun b _ hbr => sum_eq_zero fun a _ => hzero (.inl hbr)),
        sum_eq_single_of_mem r (mem_range_succ_iff.mpr (le_max_right _ r))
          (fun a _ har => hzero (.inr har))]
    simp [G, sum_borderInterpWeight_mul_pow nodes₁ le_rfl,
      sum_borderInterpWeight_mul_pow nodes₂ le_rfl,
      show -(2 * (r : ℤ)) + ((r : ℤ) + (r : ℤ)) = 0 by ring]

end BorderInterpolation

/-! ### Constant-depth formula and circuit closure for truncated implicit roots -/

section ImplicitRootCircuits

private theorem le_nodes_bound (D q e M_max : ℕ) :
    D + 1 ≤ (D + q * e + 1) * (M_max + 1) + 1 :=
  Nat.le_succ_of_le ((by omega : D + 1 ≤ D + q * e + 1).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)))

private theorem totalDegree_implicitTerm_le {K : Type*} [CommRing K] {n D q e M_max m : ℕ}
    (α : K) {p : MvPolynomial (Fin (n + 1)) K} (hD : p.totalDegree ≤ D) (hm : m ≤ M_max) :
    (polyHasseDerivLast q p *
        (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - p) ^ m).totalDegree ≤
      (D + q * e + 1) * (M_max + 1) := by
  have h1 : (polyHasseDerivLast q p).totalDegree ≤ D :=
    ((totalDegree_polyHasseDerivLast_le q p).trans (Nat.sub_le _ _)).trans hD
  have h2 : (C α * X (Fin.last n) ^ (q * e) - p).totalDegree ≤ D + q * e := by total_degree
  calc _ ≤ D + m * (D + q * e) := (totalDegree_mul _ _).trans <|
        Nat.add_le_add h1 ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left m h2))
    _ ≤ (D + q * e + 1) + M_max * (D + q * e + 1) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul hm (by omega))
    _ = _ := by ring

private lemma mul_add_pow_le (k' : ℕ) {a b c d R k W : ℕ} (hk : k + 1 = k')
    (ha : a ≤ R) (hb : b ≤ c * R ^ k * W) (hd : d ≤ R ^ k' * W) :
    a * b + d ≤ (c + 1) * R ^ k' * W := by
  subst hk
  calc a * b + d ≤ R * (c * R ^ k * W) + R ^ (k + 1) * W := by gcongr
    _ = (c + 1) * R ^ (k + 1) * W := by ring

private lemma nodes_le_bounds {D q e M_max R : ℕ}
    (hR : (D + q * e + 1) * (M_max + 1) + 2 ≤ R) :
    D + 2 ≤ R ∧ q * e + 1 ≤ R ∧ M_max + 1 ≤ R ∧
      (D + q * e + 1) * (M_max + 1) + 1 ≤ R ∧ 3 ≤ R :=
  have := Nat.le_mul_of_pos_right (D + q * e + 1) (by omega : 0 < M_max + 1)
  have := Nat.le_mul_of_pos_left (M_max + 1) (by omega : 0 < D + q * e + 1)
  by omega

private theorem subsetDegree_implicitRawSum_le {K : Type*} [CommRing K] {n D q e M_max : ℕ}
    (c : ℕ → K) (α : K) {p : MvPolynomial (Fin (n + 1)) K} (hD : p.totalDegree ≤ D) :
    ∀ s ∈ (∑ m ∈ range (M_max + 1),
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then 0
      else MvPolynomial.C (c m) *
        (lastVariableEquiv K n
          (polyHasseDerivLast q p *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - p) ^ m)).coeff
          z.toNat).support,
      subsetDegree univ s ≤ (D + q * e + 1) * (M_max + 1) := fun s hs =>
  (subsetDegree_univ s).trans_le <| (le_totalDegree hs).trans <|
    totalDegree_finsetSum_le fun m hm => by
      dsimp only
      split_ifs
      · simp
      · exact (MvPolynomial.totalDegree_C_mul_le _ _).trans <|
          (totalDegree_coeff_lastVariableEquiv_le _ _).trans
            (totalDegree_implicitTerm_le α hD (mem_range_succ_iff.mp hm))

/-- Unified `SPFormula` realizing the truncated Hasse implicit-root sum using a supplied
embedding of `(D + q * e + 1) * (M_max + 1) + 1` evaluation nodes in `K`. -/
noncomputable def implicitSeriesNodesFormula {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) : SPFormula K n :=
  let nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy : SPFormula K (n + 1) := SPFormula.hasseDerivLastNodes nodesD q F_in
  let yPow : SPFormula K (n + 1) :=
    SPFormula.prodOn (range (q * e)) fun _ => .input (Fin.last n)
  let A : SPFormula K (n + 1) := SPFormula.add ![α, -1] ![yPow, F_in]
  let rawSum : SPFormula K n :=
    SPFormula.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPFormula.zero
      else
        SPFormula.coeffLastNodes nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])
  SPFormula.subsetLowPartNodes nodes univ d rawSum

/-- Unified `SPCircuit` realizing the truncated Hasse implicit-root sum using a supplied
embedding of `(D + q * e + 1) * (M_max + 1) + 1` evaluation nodes in `K`. -/
noncomputable def implicitSeriesNodesCircuit {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) : SPCircuit K n :=
  let nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy : SPCircuit K (n + 1) := SPCircuit.hasseDerivLastNodes nodesD q C_in
  let yPow : SPCircuit K (n + 1) :=
    SPCircuit.prodOn (range (q * e)) fun _ => SPCircuit.input (Fin.last n)
  let A : SPCircuit K (n + 1) := SPCircuit.add ![α, -1] ![yPow, C_in]
  let rawSum : SPCircuit K n :=
    SPCircuit.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPCircuit.const 0
      else
        SPCircuit.coeffLastNodes nodes z.toNat
          (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A])
  SPCircuit.subsetLowPartNodes nodes univ d rawSum

/-- Correctness of `implicitSeriesNodesFormula`. -/
theorem polynomial_implicitSeriesNodesFormula {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    {F_in : SPFormula K (n + 1)} (hD : F_in.polynomial.totalDegree ≤ D) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).polynomial =
      truncateTotalDegree d (∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q F_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                F_in.polynomial) ^ m)).coeff z.toNat) := by
  unfold implicitSeriesNodesFormula
  extract_lets nodesD Dy yPow A rawSum
  suffices hraw : rawSum.polynomial = _ by
    rw [SPFormula.polynomial_subsetLowPartNodes nodes univ
      (hraw.symm ▸ subsetDegree_implicitRawSum_le c α hD) d, subsetLowPart_univ, hraw]
  have hDy : Dy.polynomial = polyHasseDerivLast q F_in.polynomial :=
    (lastVariableEquiv K n).injective <| (SPFormula.lastVariableEquiv_hasseDerivLastNodes nodesD q
      ((degreeOf_le_totalDegree _ _).trans hD)).trans
      (lastVariableEquiv_polyHasseDerivLast _ _).symm
  refine (SPFormula.polynomial_sumOn ..).trans (sum_congr rfl fun m hm => ?_)
  dsimp only
  split_ifs
  · simp
  · have hprod : (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A]).polynomial =
        polyHasseDerivLast q F_in.polynomial *
          (C α * X (Fin.last n) ^ (q * e) - F_in.polynomial) ^ m := by
      simp [A, yPow, Fin.prod_univ_two, Fin.sum_univ_two, SPFormula.polynomial_prodOn, hDy,
        sub_eq_add_neg]
    rw [SPFormula.polynomial_coeffLastNodes nodes ((degreeOf_le_totalDegree _ _).trans
      (hprod ▸ totalDegree_implicitTerm_le α hD (mem_range_succ_iff.mp hm))), hprod]

/-- Correctness of `implicitSeriesNodesCircuit`. -/
theorem polynomial_implicitSeriesNodesCircuit {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    {C_in : SPCircuit K (n + 1)} (hD : C_in.polynomial.totalDegree ≤ D) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).polynomial =
      truncateTotalDegree d (∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q C_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                C_in.polynomial) ^ m)).coeff z.toNat) := by
  unfold implicitSeriesNodesCircuit
  extract_lets nodesD Dy yPow A rawSum
  suffices hraw : rawSum.polynomial = _ by
    rw [SPCircuit.polynomial_subsetLowPartNodes nodes univ
      (hraw.symm ▸ subsetDegree_implicitRawSum_le c α hD) d, subsetLowPart_univ, hraw]
  have hDy : Dy.polynomial = polyHasseDerivLast q C_in.polynomial :=
    (lastVariableEquiv K n).injective <| (SPCircuit.lastVariableEquiv_hasseDerivLastNodes nodesD q
      ((degreeOf_le_totalDegree _ _).trans hD)).trans
      (lastVariableEquiv_polyHasseDerivLast _ _).symm
  refine (SPCircuit.polynomial_sumOn ..).trans (sum_congr rfl fun m hm => ?_)
  dsimp only
  split_ifs
  · simp
  · have hprod : (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A]).polynomial =
        polyHasseDerivLast q C_in.polynomial *
          (C α * X (Fin.last n) ^ (q * e) - C_in.polynomial) ^ m := by
      simp [A, yPow, Fin.prod_univ_two, Fin.sum_univ_two, SPCircuit.polynomial_prodOn, hDy,
        sub_eq_add_neg]
    rw [SPCircuit.polynomial_coeffLastNodes nodes ((degreeOf_le_totalDegree _ _).trans
      (hprod ▸ totalDegree_implicitTerm_le α hD (mem_range_succ_iff.mp hm))), hprod]

/-- Product-depth bound for `implicitSeriesNodesFormula`. -/
theorem productDepth_implicitSeriesNodesFormula_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).productDepth ≤
      F_in.productDepth + 3 :=
  (SPFormula.productDepth_subsetLowPartNodes_le _ _ _ _).trans <|
    SPFormula.productDepth_sumOn_le _ fun _ _ => by
      dsimp only
      split_ifs
      · simp
      · refine (SPFormula.productDepth_coeffLastNodes_le _ _ _).trans <|
          (SPFormula.productDepth_mul _).le.trans <| Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨(SPFormula.productDepth_hasseDerivLastNodes_le _ _ _).trans (by omega),
          SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 1) fun _ _ =>
            (SPFormula.productDepth_add ..).le.trans ?_⟩
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨(SPFormula.productDepth_prodOn_le (p := 0) fun _ _ => le_rfl).trans (by omega),
          Nat.le_succ _⟩

/-- Node-count bound for `implicitSeriesNodesFormula`. -/
theorem nodeCount_implicitSeriesNodesFormula_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).nodeCount ≤
      24 * ((D + q * e + 1) * (M_max + 1) + 2) ^ 5 * F_in.nodeCount := by
  unfold implicitSeriesNodesFormula
  extract_lets nodesD Dy yPow A rawSum
  have hF1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
  set R := (D + q * e + 1) * (M_max + 1) + 2
  have ⟨hDR, hqeR, hMR, hnodes_le, hR3⟩ := nodes_le_bounds (le_refl R)
  clear_value R
  have h1F (k : ℕ) : 1 ≤ R ^ k * F_in.nodeCount :=
    (Nat.one_le_pow k R (by omega)).trans (Nat.le_mul_of_pos_right _ hF1)
  have hDy : Dy.nodeCount ≤ 3 * R * F_in.nodeCount :=
    (SPFormula.nodeCount_hasseDerivLastNodes_le nodesD q F_in).trans
      (by linarith [Nat.mul_le_mul_right F_in.nodeCount (by omega : 3 * (D + 1) + 1 ≤ 3 * R)])
  have hA : A.nodeCount ≤ 2 * R * F_in.nodeCount := by
    simp only [A, yPow, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.nodeCount_prodOn, sum_const,
      card_range, smul_eq_mul, Formula.nodeCount_input, mul_one]
    linarith [Nat.mul_le_mul_right F_in.nodeCount hR3, Nat.le_mul_of_pos_right R hF1]
  have hraw : rawSum.nodeCount ≤ 7 * R ^ 4 * F_in.nodeCount :=
    (SPFormula.nodeCount_sumOn ..).le.trans <| (Nat.add_le_add_right ((sum_le_card_nsmul _ _
      (6 * R ^ 3 * F_in.nodeCount) fun m hm => by
        dsimp only
        split_ifs
        · exact (show (SPFormula.zero (K := K)).nodeCount = 1 by simp [SPFormula.zero]).le.trans
            ((h1F 3).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))))
        · refine (SPFormula.nodeCount_coeffLastNodes_le _ _ _).trans
            (mul_add_pow_le 3 rfl hnodes_le ?_ (h1F 3))
          simp only [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
          linarith [mul_add_pow_le 2 rfl ((mem_range_succ_iff.mp hm).trans (by omega))
              (show A.nodeCount ≤ 2 * R ^ 1 * F_in.nodeCount by simpa only [pow_one] using hA)
              (h1F 2),
            Nat.mul_le_mul_right F_in.nodeCount ((Nat.mul_le_mul_right R hR3).trans_eq (sq R).symm),
            h1F 2]).trans_eq (by simp)) 1).trans (mul_add_pow_le 4 rfl hMR le_rfl (h1F 4))
  refine (SPFormula.nodeCount_subsetLowPartNodes_le _ _ _ _).trans ?_
  rw [mul_comm 3 _, mul_assoc]
  exact (mul_add_pow_le 5 rfl hnodes_le (c := 21) (by linarith) (h1F 5)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- Product-depth bound for `implicitSeriesNodesCircuit`. -/
theorem productDepth_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).productDepth ≤
      C_in.productDepth + 3 :=
  (SPCircuit.productDepth_subsetLowPartNodes_le _ _ _ _).trans <|
    SPCircuit.productDepth_sumOn_le _ fun _ _ => by
      dsimp only
      split_ifs
      · simp
      · exact (SPCircuit.productDepth_coeffLastNodes_le _ _ _).trans
          (SPCircuit.productDepth_mul_le _ (Fin.forall_fin_two.mpr ⟨
            (SPCircuit.productDepth_hasseDerivLastNodes_le _ _ _).trans (by omega),
            SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 1) fun _ _ =>
              SPCircuit.productDepth_add_le _ _ (Fin.forall_fin_two.mpr ⟨
                (SPCircuit.productDepth_prodOn_le (Δ := 0)
                  fun _ _ => (SPCircuit.productDepth_input _).le).trans (by omega),
                Nat.le_succ _⟩)⟩))

/-- Total-depth bound for `implicitSeriesNodesCircuit`. -/
theorem depth_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).depth ≤
      C_in.depth + 11 :=
  (SPCircuit.depth_subsetLowPartNodes_le _ _ _ _).trans <|
    (Nat.add_le_add_right (SPCircuit.depth_sumOn_le (D := C_in.depth + 7) _ fun _ _ => by
      dsimp only
      split_ifs
      · simp [SPCircuit.depth_const]
      · exact (SPCircuit.depth_coeffLastNodes_le _ _ _).trans
          ((Nat.add_le_add_right (SPCircuit.depth_mul_le (D := C_in.depth + 4) _
            (Fin.forall_fin_two.mpr
              ⟨(SPCircuit.depth_hasseDerivLastNodes_le _ _ _).trans (by omega),
               SPCircuit.depth_prodOn_le (D := C_in.depth + 3) fun _ _ =>
                 SPCircuit.depth_add_le (D := C_in.depth + 2) _ _ (Fin.forall_fin_two.mpr
                   ⟨(SPCircuit.depth_prodOn_le (D := 0) fun _ _ =>
                     (SPCircuit.depth_input _).le).trans (by omega),
                    Nat.le_add_right _ 2⟩)⟩)) 2).trans (by omega))) 3).trans (by omega)

/-- Wire-size bound for `implicitSeriesNodesCircuit`. -/
theorem wireSize_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).wireSize ≤
      24 * ((D + q * e + 1) * (M_max + 1) + n + 3) ^ 6 * C_in.wireSize := by
  unfold implicitSeriesNodesCircuit
  extract_lets nodesD Dy yPow A rawSum
  have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
  set R := (D + q * e + 1) * (M_max + 1) + n + 3
  have hnR : n + 2 ≤ R := by omega
  have ⟨hDR, hqeR, hMR, hnodes_le, hR3⟩ :=
    nodes_le_bounds (by omega : (D + q * e + 1) * (M_max + 1) + 2 ≤ R)
  clear_value R
  have ⟨hn2, hn12, hW2⟩ :
      (n + 2) ^ 2 ≤ R ^ 2 ∧ (n + 1) ^ 2 ≤ R ^ 2 ∧ C_in.wireSize ≤ R ^ 2 * C_in.wireSize :=
    ⟨Nat.pow_le_pow_left hnR 2, Nat.pow_le_pow_left (by omega) 2,
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 R (by omega))⟩
  have hpowW {a b : ℕ} (h : a ≤ b) : R ^ a ≤ R ^ b * C_in.wireSize :=
    (Nat.pow_le_pow_right (by omega) h).trans (Nat.le_mul_of_pos_right _ hW1)
  have hR_pow (k : ℕ) (hk : 2 ≤ k) : 3 * R ≤ R ^ k * C_in.wireSize :=
    ((Nat.mul_le_mul_right R hR3).trans_eq (sq R).symm).trans (hpowW hk)
  have hDy : Dy.wireSize ≤ 8 * R ^ 3 * C_in.wireSize :=
    (SPCircuit.wireSize_hasseDerivLastNodes_le nodesD q C_in).trans <| by
      simp only [add_assoc]
      exact mul_add_pow_le 3 rfl (by omega) (c := 7)
        (by linarith [hpowW (a := 2) (b := 2) le_rfl]) (by linarith [hR_pow 3 (by omega)])
  have hA : A.wireSize ≤ 4 * R ^ 2 * C_in.wireSize :=
    (SPCircuit.wireSize_add_le ![α, -1] ![yPow, C_in]).trans <| by
      have hy : yPow.wireSize ≤ q * e * (n + 1) + q * e + (n + 1) + 1 := by
        simpa [yPow, SPCircuit.wireSize_input] using SPCircuit.wireSize_prodOn_le (range (q * e))
          (fun _ => (SPCircuit.input (Fin.last n) : SPCircuit K (n + 1)))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [((Nat.mul_le_mul (by omega : q * e ≤ R) (by omega : n + 1 ≤ R)).trans_eq
          (sq R).symm).trans (hpowW (a := 2) (b := 2) le_rfl), hR_pow 2 le_rfl]
  have hraw : rawSum.wireSize ≤ 17 * R ^ 5 * C_in.wireSize :=
    (SPCircuit.wireSize_sumOn_le _ _ _).trans <| by
      simp only [add_assoc, card_range]
      refine (Nat.add_le_add_right ((sum_le_card_nsmul _ _ (16 * R ^ 4 * C_in.wireSize)
          fun m hm => ?_).trans_eq (by simp)) _).trans
        (mul_add_pow_le 5 rfl hMR le_rfl (by linarith [hR_pow 5 (by omega)]))
      split_ifs
      · exact (SPCircuit.wireSize_const 0).le.trans (by linarith [hR_pow 4 (by omega)])
      · refine (SPCircuit.wireSize_coeffLastNodes_le _ _ _).trans ?_
        simp only [add_assoc]
        refine mul_add_pow_le 4 rfl hnodes_le (c := 15) ?_ (by linarith [hR_pow 4 (by omega)])
        refine (Nat.add_le_add_right (SPCircuit.wireSize_mul_le _) _).trans ?_
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [show (SPCircuit.prodOn (range m) fun _ => A).wireSize ≤ m * A.wireSize + m +
            (n + 1) + 1 by simpa using SPCircuit.wireSize_prodOn_le (range m) (fun _ => A),
          mul_add_pow_le 3 rfl ((mem_range_succ_iff.mp hm).trans (by omega)) hA
            (by linarith [mem_range_succ_iff.mp hm, hR_pow 3 (by omega)] :
              m + n + 2 ≤ R ^ 3 * C_in.wireSize),
          hpowW (a := 2) (b := 3) (by omega), hR_pow 3 (by omega)]
  exact (SPCircuit.wireSize_subsetLowPartNodes_le _ _ _ _).trans <| by
    simp only [add_assoc]
    exact (mul_add_pow_le 6 rfl hnodes_le (c := 21)
        (by linarith [hpowW (a := 2) (b := 5) (by omega)])
        (by linarith [hR_pow 6 (by omega)])).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem sum_implicit_root_simple_eq {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin (n + 1)) F) (α : F) :
    (∑ m ∈ range (2 * d + 1),
        let z : ℤ := ((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (0 : MvPolynomial (Fin n) F)
        else MvPolynomial.C ((α ^ (m + 1))⁻¹) *
          (lastVariableEquiv F n
            (MvPolynomial.pderiv (Fin.last n) P *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (1 * 1) - P) ^ m)).coeff z.toNat) =
      ∑ m ∈ Icc 1 (2 * d), MvPolynomial.C ((α ^ (m + 1))⁻¹) *
        (lastVariableEquiv F n
          (MvPolynomial.pderiv (Fin.last n) P *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) - P) ^ m)).coeff (m - 1) := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    show Ico (0 + 1) (2 * d).succ = Icc 1 (2 * d) from Ico_succ_right_eq_Icc 1 (2 * d)]
  refine (add_eq_right.mpr (by norm_num)).trans (sum_congr rfl fun m hm => ?_)
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  rw [ite_eq_right (by omega),
    show (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)).toNat = m - 1 by omega,
    mul_one, pow_one]

/-- Constant-depth `SPFormula` closure for simple implicit power-series roots over any field
admitting `(D + 2) * (2 * d + 1) + 1` distinct evaluation nodes. -/
theorem exists_spFormula_implicit_root {F : Type*} [Field F] {n d D : ℕ}
    (nodes : Fin ((D + 2) * (2 * d + 1) + 1) ↪ F)
    (F_in : SPFormula F (n + 1)) (hD : F_in.polynomial.totalDegree ≤ D)
    {φ : MvPowerSeries (Fin n) F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) F_in.polynomial = 0)
    (hα : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) F_in.polynomial) ≠ 0) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) φ ∧
      F_out.productDepth ≤ F_in.productDepth + 3 ∧
      F_out.nodeCount ≤ 24 * ((D + 2) * (2 * d + 1) + 2) ^ 5 * F_in.nodeCount :=
  ⟨implicitSeriesNodesFormula 1 1 (2 * d) d D
      (fun m => (constantCoeff (pderiv (Fin.last n) F_in.polynomial) ^ (m + 1))⁻¹)
      (constantCoeff (pderiv (Fin.last n) F_in.polynomial)) nodes F_in, by
      rw [polynomial_implicitSeriesNodesFormula 1 1 (2 * d) d D _ _ nodes hD,
        truncTotal_implicit_root_eq_sum hφ0 hroot rfl hα (d := d) (N := 2 * d) le_rfl,
        polyHasseDerivLast_one]
      exact congrArg (truncateTotalDegree d) (sum_implicit_root_simple_eq d F_in.polynomial _),
    productDepth_implicitSeriesNodesFormula_le .., nodeCount_implicitSeriesNodesFormula_le ..⟩

/-- Constant-depth `SPCircuit` closure for simple implicit power-series roots over any field
admitting `(D + 2) * (2 * d + 1) + 1` distinct evaluation nodes. -/
theorem exists_spCircuit_implicit_root {F : Type*} [Field F] {n d D : ℕ}
    (nodes : Fin ((D + 2) * (2 * d + 1) + 1) ↪ F)
    (C_in : SPCircuit F (n + 1)) (hD : C_in.polynomial.totalDegree ≤ D)
    {φ : MvPowerSeries (Fin n) F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) C_in.polynomial = 0)
    (hα : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) C_in.polynomial) ≠ 0) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) φ ∧
      C_out.productDepth ≤ C_in.productDepth + 3 ∧
      C_out.depth ≤ C_in.depth + 11 ∧
      C_out.wireSize ≤ 24 * ((D + 2) * (2 * d + 1) + n + 3) ^ 6 * C_in.wireSize :=
  ⟨implicitSeriesNodesCircuit 1 1 (2 * d) d D
      (fun m => (constantCoeff (pderiv (Fin.last n) C_in.polynomial) ^ (m + 1))⁻¹)
      (constantCoeff (pderiv (Fin.last n) C_in.polynomial)) nodes C_in, by
      rw [polynomial_implicitSeriesNodesCircuit 1 1 (2 * d) d D _ _ nodes hD,
        truncTotal_implicit_root_eq_sum hφ0 hroot rfl hα (d := d) (N := 2 * d) le_rfl,
        polyHasseDerivLast_one]
      exact congrArg (truncateTotalDegree d) (sum_implicit_root_simple_eq d C_in.polynomial _),
    productDepth_implicitSeriesNodesCircuit_le .., depth_implicitSeriesNodesCircuit_le ..,
    wireSize_implicitSeriesNodesCircuit_le ..⟩

/-- Positive-characteristic constant-depth `SPFormula` closure for implicit roots with
multiplicity over any infinite extension `L / F` (e.g. `AlgebraicClosure F`). -/
theorem exists_spFormula_implicit_root_charP {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) [Field L] [Infinite L] [Algebra F L] {n d D ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    (F_in : SPFormula F (n + 1)) (hD : F_in.polynomial.totalDegree ≤ D)
    {Q : MvPowerSeries (Fin (n + 1)) L} {φ : MvPowerSeries (Fin n) L}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : ((MvPolynomial.map (algebraMap F L) F_in.polynomial) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) ∧
      F_out.productDepth ≤ F_in.productDepth + 3 ∧
      F_out.nodeCount ≤
        24 * ((D + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2) ^ 5 * F_in.nodeCount :=
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  ⟨implicitSeriesNodesFormula (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D
      (fun m => (e : L)⁻¹ * (MvPowerSeries.constantCoeff Q ^ (m + 1))⁻¹)
      (MvPowerSeries.constantCoeff Q) (Fin.valEmbedding.trans (Infinite.natEmbedding L))
      (F_in.mapScalars (algebraMap F L)),
      (polynomial_implicitSeriesNodesFormula (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D _ _ _
          (SPFormula.polynomial_mapScalars (algebraMap F L) F_in ▸
            (totalDegree_map_le _ _).trans hD)).trans <|
        SPFormula.polynomial_mapScalars (algebraMap F L) F_in ▸
          (truncTotal_implicit_root_charP_eq_sum hp hpe hφ0 rfl hQ0 hfac
            (d := d) (N := 2 * e * (d + p ^ ℓ)) le_rfl).symm,
    (productDepth_implicitSeriesNodesFormula_le ..).trans (by simp),
    (nodeCount_implicitSeriesNodesFormula_le ..).trans (by simp)⟩

/-- Positive-characteristic constant-depth `SPCircuit` closure for implicit roots with
multiplicity over any infinite extension `L / F` (e.g. `AlgebraicClosure F`). -/
theorem exists_spCircuit_implicit_root_charP {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) [Field L] [Infinite L] [Algebra F L] {n d D ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    (C_in : SPCircuit F (n + 1)) (hD : C_in.polynomial.totalDegree ≤ D)
    {Q : MvPowerSeries (Fin (n + 1)) L} {φ : MvPowerSeries (Fin n) L}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : ((MvPolynomial.map (algebraMap F L) C_in.polynomial) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 3 ∧
      C_out.depth ≤ C_in.depth + 11 ∧
      C_out.wireSize ≤
        24 * ((D + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3) ^ 6 * C_in.wireSize :=
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  ⟨implicitSeriesNodesCircuit (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D
      (fun m => (e : L)⁻¹ * (MvPowerSeries.constantCoeff Q ^ (m + 1))⁻¹)
      (MvPowerSeries.constantCoeff Q) (Fin.valEmbedding.trans (Infinite.natEmbedding L))
      (C_in.mapScalars (algebraMap F L)),
      (polynomial_implicitSeriesNodesCircuit (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D _ _ _
          (SPCircuit.polynomial_mapScalars (algebraMap F L) C_in ▸
            (totalDegree_map_le _ _).trans hD)).trans <|
        SPCircuit.polynomial_mapScalars (algebraMap F L) C_in ▸
          (truncTotal_implicit_root_charP_eq_sum hp hpe hφ0 rfl hQ0 hfac
            (d := d) (N := 2 * e * (d + p ^ ℓ)) le_rfl).symm,
    (productDepth_implicitSeriesNodesCircuit_le ..).trans (by simp),
    (depth_implicitSeriesNodesCircuit_le ..).trans (by simp),
    (wireSize_implicitSeriesNodesCircuit_le ..).trans (by simp)⟩

end ImplicitRootCircuits

section SanityChecks

private example :
    let nodes : Fin 3 ↪ ℚ := ⟨fun i => (i : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
    let H : MvPolynomial (Fin 3) ℚ := X 0 * X 1 ^ 2 * X 2 ^ 2
    Approximates
      (∑ ij : Fin 3 × Fin 3,
        MvPolynomial.C (HahnSeries.single (-(2 * 2 : ℤ))
          (borderInterpWeight nodes ij.1 * borderInterpWeight nodes ij.2)) *
        evalLaurentLastTwo (nodes ij.1) (nodes ij.2) H)
      (bivarLastCoeff 2 2 H) :=
  approximates_bivarBorderInterp _ _ _

private example (d : ℕ) :
    let F_in : SPFormula ℚ 2 := SPFormula.add ![1, -1] ![.input 1, .input 0]
    let C_in : SPCircuit ℚ 2 := F_in.toCircuit
    (∃ F_out : SPFormula ℚ 1,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) (MvPowerSeries.X (0 : Fin 1)) ∧
      F_out.productDepth ≤ F_in.productDepth + 3) ∧
    (∃ C_out : SPCircuit ℚ 1,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) (MvPowerSeries.X (0 : Fin 1)) ∧
      C_out.productDepth ≤ C_in.productDepth + 3) := by
  intro F_in C_in
  let nodes : Fin ((1 + 2) * (2 * d + 1) + 1) ↪ ℚ :=
    ⟨fun i => (i : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  have hpoly : F_in.polynomial = X (1 : Fin 2) - X (0 : Fin 2) := by
    simp [F_in, SPFormula.polynomial_add, Fin.sum_univ_two, sub_eq_add_neg]
  have hD : F_in.polynomial.totalDegree ≤ 1 := hpoly ▸ by total_degree
  have hroot : aeval (Fin.lastCases (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ)
      MvPowerSeries.X) F_in.polynomial = 0 := by
    rw [hpoly, map_sub, aeval_X, aeval_X, show (1 : Fin 2) = Fin.last 1 from rfl,
      Fin.lastCases_last, show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.lastCases_castSucc,
      sub_self]
  have hα : constantCoeff (pderiv (Fin.last 1) F_in.polynomial) ≠ 0 := by
    rw [hpoly, map_sub, show (1 : Fin 2) = Fin.last 1 from rfl, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ Fin.last 1)]
    simp
  exact ⟨
    let ⟨F, hp, hd, _⟩ := exists_spFormula_implicit_root nodes F_in hD
      (MvPowerSeries.constantCoeff_X 0) hroot hα
    ⟨F, hp, hd⟩,
    let ⟨C, hp, hd, _, _⟩ := exists_spCircuit_implicit_root nodes C_in (by simpa [C_in] using hD)
      (MvPowerSeries.constantCoeff_X 0) (by simpa [C_in] using hroot) (by simpa [C_in] using hα)
    ⟨C, hp, hd⟩⟩

private example (d : ℕ) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F_in : SPFormula (ZMod 2) 2 :=
      SPFormula.add ![1, 1] ![SPFormula.mul ![.input 1, .input 1],
        SPFormula.mul ![.input 0, .input 0]]
    let C_in : SPCircuit (ZMod 2) 2 := F_in.toCircuit
    (∃ F_out : SPFormula (AlgebraicClosure (ZMod 2)) 1,
      F_out.polynomial =
        MvPowerSeries.truncTotal (d + 1) ((MvPowerSeries.X (0 : Fin 1)) ^ 2) ∧
      F_out.productDepth ≤ F_in.productDepth + 3) ∧
    (∃ C_out : SPCircuit (AlgebraicClosure (ZMod 2)) 1,
      C_out.polynomial =
        MvPowerSeries.truncTotal (d + 1) ((MvPowerSeries.X (0 : Fin 1)) ^ 2) ∧
      C_out.productDepth ≤ C_in.productDepth + 3) := by
  intro F_in C_in
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := AlgebraicClosure (ZMod 2)
  have hpoly : F_in.polynomial = X (1 : Fin 2) ^ 2 + X (0 : Fin 2) ^ 2 := by
    simp [F_in, SPFormula.polynomial_add, SPFormula.polynomial_mul, Fin.sum_univ_two,
      Fin.prod_univ_two, pow_two]
  have hD : F_in.polynomial.totalDegree ≤ 2 := hpoly ▸ by total_degree
  have hfac : ((MvPolynomial.map (algebraMap (ZMod 2) L) F_in.polynomial) :
        MvPowerSeries (Fin 2) L) =
      (MvPowerSeries.X (Fin.last 1) -
        MvPowerSeries.rename Fin.castSucc (MvPowerSeries.X (0 : Fin 1))) ^ (2 ^ 1 * 1) * 1 := by
    have _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
    simp only [hpoly, map_add, map_pow, MvPolynomial.map_X, MvPolynomial.coe_add,
      MvPolynomial.coe_pow, MvPolynomial.coe_X, MvPowerSeries.rename_X, mul_one, pow_one]
    change MvPowerSeries.X (Fin.last 1) ^ 2 + MvPowerSeries.X (0 : Fin 2) ^ 2 =
      (MvPowerSeries.X (Fin.last 1) - MvPowerSeries.X (0 : Fin 2)) ^ 2
    linear_combination MvPowerSeries.X (Fin.last 1) * MvPowerSeries.X (0 : Fin 2) *
      (by simpa only [map_natCast, Nat.cast_ofNat, map_ofNat, map_zero] using
        congrArg (MvPowerSeries.C (σ := Fin 2)) (CharP.cast_eq_zero L 2) :
        (2 : MvPowerSeries (Fin 2) L) = 0)
  exact ⟨
    let ⟨F, hp, hd, _⟩ := exists_spFormula_implicit_root_charP (p := 2) (d := d) (ℓ := 1)
      (e := 1) (by omega) (by decide) F_in hD (MvPowerSeries.constantCoeff_X 0) (by simp) hfac
    ⟨F, by simpa using hp, hd⟩,
    let ⟨C, hp, hd, _, _⟩ := exists_spCircuit_implicit_root_charP (L := L) (p := 2) (d := d)
      (D := 2) (ℓ := 1) (e := 1) (Q := 1) (by omega) (by decide) C_in (by simpa [C_in] using hD)
      (MvPowerSeries.constantCoeff_X 0) (by simp) (by simpa [C_in] using hfac)
    ⟨C, by simpa using hp, hd⟩⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
