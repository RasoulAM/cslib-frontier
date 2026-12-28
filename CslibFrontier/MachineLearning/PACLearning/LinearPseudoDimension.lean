/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.Halfspaces
public import CslibFrontier.MachineLearning.PACLearning.PseudoDimension
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CslibFrontier.Foundations.LinearAlgebra.SignPatterns
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Dimension of Real Vector Spaces of Functions

This module proves that the Pollard pseudo-dimension of a finite-dimensional real vector space
`H : Submodule ℝ (α → ℝ)` of real-valued functions equals its vector-space dimension
`Module.finrank ℝ H` (`pseudoDim_submodule`,
[MohriRostamizadehTalwalkar2018, Chapter 11, Theorem 11.7, p. 272]), and that infinite-dimensional
real function spaces have infinite pseudo-dimension `⊤` (`pseudoDim_submodule_eq_top`), showing
that the `[FiniteDimensional ℝ H]` hypothesis is sharp against Mathlib's `Module.finrank = 0`
default on infinite-dimensional spaces.

The key characterization (`exists_pseudoShatters_iff_surjective_evalMap`) holds for arbitrary
(possibly infinite-dimensional) real function spaces on arbitrary (possibly infinite or empty)
domains `α`: a finite tuple `x : Fin n → α` is pseudo-shattered at some threshold vector `θ` if
and only if the evaluation linear map `evalMap H x : H →ₗ[ℝ] (Fin n → ℝ)` is surjective,
equivalently the point evaluation functionals `i ↦ evalAt H (x i)` are linearly independent in
`Module.Dual ℝ H` (`linearIndependent_evalAt_iff_surjective_evalMap`). In the forward direction,
subtracting complementary threshold witnesses cancels the threshold vector `θ` and converts weak
threshold patterns into strict sign patterns, allowing direct reuse of
`Cslib.linearIndependent_of_forall_exists_pos_iff`.

Specializing to linear parameterizations `Φ : V →ₗ[ℝ] (α → ℝ)` yields exact pseudo-dimension
formulas for redundant and injective parameterizations (`pseudoDim_range_linearMap`,
`pseudoDim_range_linearMap_of_injective`), including affine functions on `ℝ`
(`pseudoDim_range_affineLineForm`, `exists_pseudoShatters_affineLine_iff`), homogeneous linear
functions on `Fin d → ℝ` (`pseudoDim_range_homogeneousForm`,
[MohriRostamizadehTalwalkar2018, Chapter 11, Exercise 11.2, p. 292]), and affine functions on
`Fin d → ℝ` (`pseudoDim_range_affineForm`,
[MohriRostamizadehTalwalkar2018, Chapter 11, Theorem 11.6, p. 272]).

## Main definitions

* `Cslib.MachineLearning.PACLearning.evalAt`: point evaluation at `a : α` as a linear functional
  in `Module.Dual ℝ H`.
* `Cslib.MachineLearning.PACLearning.evalMap`: evaluation of functions in `H` at a finite tuple
  `x : Fin n → α` as a linear map `H →ₗ[ℝ] (Fin n → ℝ)`.
* `Cslib.MachineLearning.PACLearning.affineLineForm`: linear parameterization
  `(a, b) ↦ (x ↦ a * x + b)` of affine functions on `ℝ`.

## Main results

* `Cslib.MachineLearning.PACLearning.linearIndependent_evalAt_iff_surjective_evalMap`: point
  evaluations at `x` are linearly independent in `Module.Dual ℝ H` iff `evalMap H x` is surjective.
* `Cslib.MachineLearning.PACLearning.exists_pseudoShatters_iff_surjective_evalMap`: a finite tuple
  `x` is pseudo-shattered by `H` at some thresholds iff `evalMap H x` is surjective.
* `Cslib.MachineLearning.PACLearning.exists_basis_evalAt`: every finite-dimensional real function
  space `H` admits `Module.finrank ℝ H` points whose evaluations form a basis of `Module.Dual ℝ H`.
* `Cslib.MachineLearning.PACLearning.pseudoDim_submodule`: `pseudoDim (H : Set (α → ℝ)) =
  (Module.finrank ℝ H : ℕ∞)` for every finite-dimensional real function space `H`
  [MohriRostamizadehTalwalkar2018, Chapter 11, Theorem 11.7, p. 272].
* `Cslib.MachineLearning.PACLearning.pseudoDim_submodule_eq_top`: every infinite-dimensional real
  function space has pseudo-dimension `⊤`.
* `Cslib.MachineLearning.PACLearning.pseudoDim_range_linearMap`: exact pseudo-dimension of
  `Set.range Φ` for a finite-dimensional linear parameterization `Φ`.
* `Cslib.MachineLearning.PACLearning.exists_pseudoShatters_affineLine_iff`: a tuple `x : Fin n → ℝ`
  is pseudo-shattered by affine functions on `ℝ` iff `n ≤ 2 ∧ Function.Injective x`.
* `Cslib.MachineLearning.PACLearning.pseudoDim_range_homogeneousForm`: `pseudoDim (Set.range
  (homogeneousForm d)) = d` [MohriRostamizadehTalwalkar2018, Chapter 11, Exercise 11.2, p. 292].
* `Cslib.MachineLearning.PACLearning.pseudoDim_range_affineForm`: `pseudoDim (Set.range
  (affineForm d)) = d + 1` [MohriRostamizadehTalwalkar2018, Chapter 11, Theorem 11.6, p. 272].

## References

* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.]
  [MohriRostamizadehTalwalkar2018], Chapter 11, Theorems 11.6 and 11.7 (p. 272) and
  Exercise 11.2 (p. 292)
-/

public section

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

/-! ### Evaluation maps and affine-line parameterization -/

/-- Point evaluation at `a : α` as a linear functional on a real function subspace
`H : Submodule ℝ (α → ℝ)`. -/
def evalAt (H : Submodule ℝ (α → ℝ)) (a : α) : Module.Dual ℝ H :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a).comp H.subtype

/-- Evaluation of `evalAt` on an element of `H`. -/
@[simp, scoped grind =]
theorem evalAt_apply (H : Submodule ℝ (α → ℝ)) (a : α) (h : H) :
    evalAt H a h = (h : α → ℝ) a := by
  rfl

/-- Evaluation of functions in `H : Submodule ℝ (α → ℝ)` at a finite tuple `x : Fin n → α`. -/
def evalMap (H : Submodule ℝ (α → ℝ)) {n : ℕ} (x : Fin n → α) : H →ₗ[ℝ] (Fin n → ℝ) :=
  (LinearMap.funLeft ℝ ℝ x).comp H.subtype

/-- Coordinate evaluation of `evalMap` on an element of `H`. -/
@[simp, scoped grind =]
theorem evalMap_apply (H : Submodule ℝ (α → ℝ)) {n : ℕ} (x : Fin n → α) (h : H) (i : Fin n) :
    evalMap H x h i = (h : α → ℝ) (x i) := by
  rfl

/-- The linear parameterization `(a, b) ↦ (x ↦ a * x + b)` of affine functions on `ℝ`. -/
def affineLineForm : (ℝ × ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := p.1 * x + p.2
  map_add' p q := funext fun x => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' r p := funext fun x => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]; ring

/-- Pointwise evaluation of `affineLineForm`. -/
@[simp, scoped grind =]
theorem affineLineForm_apply (p : ℝ × ℝ) (x : ℝ) :
    affineLineForm p x = p.1 * x + p.2 := by
  rfl

/-! ### Evaluation surjectivity criterion -/

/-- Pseudo-shattering of `x : Fin n → α` by a real function subspace `H` implies linear
independence of the point evaluations `i ↦ evalAt H (x i)`: subtracting complementary threshold
witnesses at the same threshold vector `θ` turns weak threshold patterns into strict sign
patterns. -/
private theorem linearIndependent_evalAt_of_pseudoShatters {H : Submodule ℝ (α → ℝ)} {n : ℕ}
    {x : Fin n → α} {θ : Fin n → ℝ} (hsh : PseudoShatters (H : Set (α → ℝ)) x θ) :
    LinearIndependent ℝ (fun i => evalAt H (x i)) := by
  classical
  apply linearIndependent_of_forall_exists_pos_iff
  intro s
  let b : Fin n → Bool := fun i => decide (i ∈ s)
  obtain ⟨h₁, hh₁, hb₁⟩ := hsh b
  obtain ⟨h₂, hh₂, hb₂⟩ := hsh (fun i => !(b i))
  let g : H := ⟨h₁ - h₂, H.sub_mem hh₁ hh₂⟩
  refine ⟨Module.Dual.eval ℝ H g, fun i => ?_⟩
  simp only [Module.Dual.eval_apply, evalAt_apply, g, Pi.sub_apply]
  by_cases hi : i ∈ s
  · have h1 : θ i ≤ h₁ (x i) := by simpa [b, hi] using hb₁ i
    have h2 : h₂ (x i) < θ i := by
      have := hb₂ i
      simpa [b, hi] using this
    exact ⟨fun _ => hi, fun _ => by linarith⟩
  · have h1 : h₁ (x i) < θ i := by
      have := hb₁ i
      simpa [b, hi] using this
    have h2 : θ i ≤ h₂ (x i) := by simpa [b, hi] using hb₂ i
    exact ⟨fun hpos => by linarith, fun hmem => absurd hmem hi⟩

/-- Point evaluation functionals `i ↦ evalAt H (x i)` are linearly independent in `Module.Dual ℝ H`
if and only if `evalMap H x : H →ₗ[ℝ] (Fin n → ℝ)` is surjective. Holds without any
finite-dimensionality assumption on `H`. -/
theorem linearIndependent_evalAt_iff_surjective_evalMap (H : Submodule ℝ (α → ℝ)) {n : ℕ}
    (x : Fin n → α) :
    LinearIndependent ℝ (fun i => evalAt H (x i)) ↔ Function.Surjective (evalMap H x) := by
  constructor
  · intro hli
    by_contra hnsurj
    have hlt : LinearMap.range (evalMap H x) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop => hnsurj (LinearMap.range_eq_top.mp htop)
    obtain ⟨ψ, hψne, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hexpand : ∀ v : Fin n → ℝ, v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := fun v => by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∑ i : Fin n, ψ (Pi.single i (1 : ℝ)) • evalAt H (x i) = 0 := by
      ext h
      have hzero : ψ (evalMap H x h) = 0 :=
        LinearMap.mem_ker.mp (hle (LinearMap.mem_range_self (evalMap H x) h))
      have hψ := congrArg ψ (hexpand (evalMap H x h))
      rw [hzero, map_sum] at hψ
      simp only [LinearMap.map_smul, evalMap_apply, smul_eq_mul] at hψ
      simpa [mul_comm] using hψ.symm
    have hcoeff : ∀ i : Fin n, ψ (Pi.single i (1 : ℝ)) = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i => ψ (Pi.single i (1 : ℝ))) hsum
    exact hψne (by ext i; simpa using hcoeff i)
  · intro hsurj
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    obtain ⟨h, hh⟩ := hsurj (Pi.single j (1 : ℝ))
    have hval := congrArg (fun f : Module.Dual ℝ H => f h) hc
    have hpt : ∀ i : Fin n, (h : α → ℝ) (x i) = (Pi.single j (1 : ℝ) : Fin n → ℝ) i :=
      fun i => by simpa only [evalMap_apply] using congrFun hh i
    simpa [hpt, Pi.single_apply] using hval

/-- If `evalMap H x` is surjective, then `H` pseudo-shatters `x` at the zero threshold vector. -/
theorem pseudoShatters_zero_of_surjective_evalMap {H : Submodule ℝ (α → ℝ)} {n : ℕ}
    {x : Fin n → α} (hsurj : Function.Surjective (evalMap H x)) :
    PseudoShatters (H : Set (α → ℝ)) x 0 := by
  intro b
  obtain ⟨h, hh⟩ := hsurj fun i => if b i then 1 else -1
  refine ⟨h.val, h.property, fun i => ?_⟩
  have hi : h.val (x i) = if b i then 1 else -1 := congrFun hh i
  cases hbi : b i <;> simp [hi, hbi]

/-- A finite tuple `x : Fin n → α` is pseudo-shattered by a real function subspace `H` at some
threshold vector `θ` if and only if `evalMap H x : H →ₗ[ℝ] (Fin n → ℝ)` is surjective. Holds
without any finite-dimensionality assumption on `H`. -/
theorem exists_pseudoShatters_iff_surjective_evalMap (H : Submodule ℝ (α → ℝ)) {n : ℕ}
    (x : Fin n → α) :
    (∃ θ : Fin n → ℝ, PseudoShatters (H : Set (α → ℝ)) x θ) ↔
      Function.Surjective (evalMap H x) :=
  ⟨fun ⟨_, hsh⟩ => (linearIndependent_evalAt_iff_surjective_evalMap H x).mp
      (linearIndependent_evalAt_of_pseudoShatters hsh),
   fun hsurj => ⟨0, pseudoShatters_zero_of_surjective_evalMap hsurj⟩⟩

/-! ### Dual basis extraction and exact pseudo-dimension of subspaces -/

/-- Point evaluation functionals separate functions in `H` and therefore span `Module.Dual ℝ H`
for every finite-dimensional real function subspace `H`. -/
theorem span_range_evalAt (H : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ H] :
    Submodule.span ℝ (Set.range (evalAt H)) = ⊤ := by
  refine Submodule.span_eq_top_of_ne_zero fun h hh => ?_
  have hfun : (h : α → ℝ) ≠ 0 := fun h0 => hh (Subtype.ext h0)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hfun
  exact ⟨evalAt H a, Set.mem_range_self a, ha⟩

/-- Every finite-dimensional real function subspace `H` admits `Module.finrank ℝ H` points whose
evaluation functionals form a basis of `Module.Dual ℝ H`. -/
theorem exists_basis_evalAt (H : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ H] :
    ∃ (x : Fin (Module.finrank ℝ H) → α)
      (b : Module.Basis (Fin (Module.finrank ℝ H)) ℝ (Module.Dual ℝ H)),
      ∀ i, b i = evalAt H (x i) := by
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℝ (evalAt H)
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range (evalAt H ∘ a)) := by
    rw [hspan, span_range_evalAt]
  let b₀ : Module.Basis κ ℝ (Module.Dual ℝ H) := Module.Basis.mk hli htop
  let : Fintype κ := FiniteDimensional.fintypeBasisIndex b₀
  have hcard : Fintype.card κ = Module.finrank ℝ H := by
    rw [← Module.finrank_eq_card_basis b₀, Subspace.dual_finrank_eq]
  let e : Fin (Module.finrank ℝ H) ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, b₀.reindex e.symm, fun i => ?_⟩
  simp [b₀]

/-- **Pseudo-dimension of a finite-dimensional real function space**
[MohriRostamizadehTalwalkar2018, Chapter 11, Theorem 11.7, p. 272]: for any finite-dimensional
subspace `H : Submodule ℝ (α → ℝ)`, `pseudoDim (H : Set (α → ℝ)) = (Module.finrank ℝ H : ℕ∞)`. -/
theorem pseudoDim_submodule (H : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ H] :
    pseudoDim (H : Set (α → ℝ)) = (Module.finrank ℝ H : ℕ∞) := by
  apply le_antisymm
  · refine pseudoDim_le_iff.mpr fun d x θ hsh => ?_
    have hsurj := (exists_pseudoShatters_iff_surjective_evalMap H x).mp ⟨θ, hsh⟩
    have hle : d ≤ Module.finrank ℝ H := by
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hsurj
    exact_mod_cast hle
  · obtain ⟨x, b, hb⟩ := exists_basis_evalAt H
    have hli : LinearIndependent ℝ (fun i => evalAt H (x i)) := by
      rw [show (fun i => evalAt H (x i)) = b from (funext hb).symm]
      exact b.linearIndependent
    have hsurj := (linearIndependent_evalAt_iff_surjective_evalMap H x).mp hli
    exact (pseudoShatters_zero_of_surjective_evalMap hsurj).le_pseudoDim

/-- Every infinite-dimensional real function subspace has infinite pseudo-dimension `⊤`.
This complements `pseudoDim_submodule` and shows that `[FiniteDimensional ℝ H]` is necessary
because `Module.finrank ℝ H = 0` on infinite-dimensional spaces. -/
theorem pseudoDim_submodule_eq_top (H : Submodule ℝ (α → ℝ)) (h : ¬ FiniteDimensional ℝ H) :
    pseudoDim (H : Set (α → ℝ)) = ⊤ := by
  rw [pseudoDim_eq_top_iff]
  intro n
  suffices ∃ x : Fin n → α, Function.Surjective (evalMap H x) by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, 0, pseudoShatters_zero_of_surjective_evalMap hx⟩
  induction n with
  | zero => exact ⟨Fin.elim0, fun t => ⟨0, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    have hker : LinearMap.ker (evalMap H x) ≠ ⊥ := fun hbot =>
      h (FiniteDimensional.of_injective (evalMap H x) (LinearMap.ker_eq_bot.mp hbot))
    obtain ⟨g, hgmem, hgne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨a, ha⟩ := Function.ne_iff.mp fun h0 => hgne (Subtype.ext h0)
    have ha' : (g : α → ℝ) a ≠ 0 := ha
    refine ⟨Fin.snoc x a, fun t => ?_⟩
    obtain ⟨h₀, hh₀⟩ := hx (Fin.init t)
    refine ⟨h₀ + ((t (Fin.last n) - (h₀ : α → ℝ) a) / (g : α → ℝ) a) • g, funext fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [evalMap_apply, Fin.snoc_last, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ha']
      ring
    · have hgj : (g : α → ℝ) (x j) = 0 := congrFun (LinearMap.mem_ker.mp hgmem) j
      have hh₀j : (h₀ : α → ℝ) (x j) = t j.castSucc := congrFun hh₀ j
      simp [Fin.snoc_castSucc, hgj, hh₀j]

/-! ### Linear parameterizations and concrete real function classes -/

/-- Exact pseudo-dimension of the image of a linear parameterization `Φ : V →ₗ[ℝ] (α → ℝ)` from a
finite-dimensional parameter space `V`, accounting for any redundancy in `Φ`. -/
theorem pseudoDim_range_linearMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] (α → ℝ)) :
    pseudoDim (Set.range Φ) = (Module.finrank ℝ (LinearMap.range Φ) : ℕ∞) := by
  have : FiniteDimensional ℝ (LinearMap.range Φ) :=
    FiniteDimensional.of_surjective Φ.rangeRestrict fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  rw [← LinearMap.coe_range, pseudoDim_submodule]

/-- Exact pseudo-dimension of an injective linear parameterization `Φ : V →ₗ[ℝ] (α → ℝ)` from a
finite-dimensional parameter space `V`. -/
theorem pseudoDim_range_linearMap_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Φ : V →ₗ[ℝ] (α → ℝ)} (hΦ : Function.Injective Φ) :
    pseudoDim (Set.range Φ) = (Module.finrank ℝ V : ℕ∞) := by
  rw [pseudoDim_range_linearMap, LinearMap.finrank_range_of_inj hΦ]

/-- Affine functions `x ↦ a * x + b` on `ℝ` have pseudo-dimension `2`. -/
theorem pseudoDim_range_affineLineForm :
    pseudoDim (Set.range affineLineForm) = 2 := by
  have hinj : Function.Injective affineLineForm := fun p q h => by
    have h0 : p.2 = q.2 := by simpa using congrFun h 0
    have h1 : p.1 + p.2 = q.1 + q.2 := by simpa using congrFun h 1
    exact Prod.ext (by linarith) h0
  rw [pseudoDim_range_linearMap_of_injective hinj, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- A finite tuple `x : Fin n → ℝ` is pseudo-shattered by affine functions on `ℝ` at some
thresholds if and only if `n ≤ 2` and the points are pairwise distinct. -/
theorem exists_pseudoShatters_affineLine_iff {n : ℕ} (x : Fin n → ℝ) :
    (∃ θ : Fin n → ℝ, PseudoShatters (Set.range affineLineForm) x θ) ↔
      n ≤ 2 ∧ Function.Injective x := by
  constructor
  · rintro ⟨θ, hsh⟩
    refine ⟨?_, hsh.injective⟩
    have hle := hsh.le_pseudoDim
    rw [pseudoDim_range_affineLineForm] at hle
    exact_mod_cast hle
  · rintro ⟨hn, hinj⟩
    rw [← LinearMap.coe_range, exists_pseudoShatters_iff_surjective_evalMap]
    intro t
    match n, x, hn, hinj, t with
    | 0, _, _, _, _ => exact ⟨0, funext fun i => i.elim0⟩
    | 1, _, _, _, t =>
      refine ⟨⟨affineLineForm (0, t 0), Set.mem_range_self _⟩, funext fun i => ?_⟩
      fin_cases i
      simp
    | 2, x, _, hinj, t =>
      have hne : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
      let a : ℝ := (t 1 - t 0) / (x 1 - x 0)
      let b : ℝ := t 0 - a * x 0
      refine ⟨⟨affineLineForm (a, b), Set.mem_range_self _⟩, funext fun i => ?_⟩
      fin_cases i
      · simp [a, b]
      · simp only [Fin.mk_one, evalMap_apply, affineLineForm_apply, a, b]
        field_simp [hne]
        ring
    | _ + 3, _, hn, _, _ => omega

/-- **Pseudo-dimension of homogeneous linear functions on `Fin d → ℝ`**
[MohriRostamizadehTalwalkar2018, Chapter 11, Exercise 11.2, p. 292]:
`pseudoDim (Set.range (homogeneousForm d)) = d` for every `d : ℕ`. -/
theorem pseudoDim_range_homogeneousForm (d : ℕ) :
    pseudoDim (Set.range (homogeneousForm d)) = (d : ℕ∞) := by
  have hinj : Function.Injective (homogeneousForm d) := fun w₁ w₂ h => funext fun i => by
    simpa [dotProduct_single] using congrFun h (Pi.single i (1 : ℝ))
  rw [pseudoDim_range_linearMap_of_injective hinj, Module.finrank_fin_fun]

/-- **Pseudo-dimension of affine functions (hyperplanes) on `Fin d → ℝ`**
[MohriRostamizadehTalwalkar2018, Chapter 11, Theorem 11.6, p. 272]:
`pseudoDim (Set.range (affineForm d)) = d + 1` for every `d : ℕ`. -/
theorem pseudoDim_range_affineForm (d : ℕ) :
    pseudoDim (Set.range (affineForm d)) = (d : ℕ∞) + 1 := by
  have hinj : Function.Injective (affineForm d) := fun p q h => by
    have hb : p.2 = q.2 := by simpa using congrFun h 0
    have hw : p.1 = q.1 := funext fun i => by
      have hi := congrFun h (Pi.single i (1 : ℝ))
      simp only [affineForm_apply, dotProduct_single, mul_one, hb] at hi
      linarith
    exact Prod.ext hw hb
  rw [pseudoDim_range_linearMap_of_injective hinj, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_self]
  push_cast
  rfl

end Cslib.MachineLearning.PACLearning
