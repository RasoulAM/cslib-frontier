/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Data.List.TFAE
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.MaioranaMcFarland
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# Dickson Rank and Equivalence of Quadratic Bent Functions

Packages the rank decomposition and three-way characterization of even-arity quadratic bent
functions from [O'Donnell, Exercise 6.19][ODonnell2014] on top of
`Cslib.BooleanAnalysis.DicksonBent.existsUnique_dicksonNormalForm`,
`Cslib.BooleanAnalysis.DicksonBent.quadratic_boolWalshSum_spectrum`, and
`Cslib.BooleanAnalysis.DicksonBent.isBent_and_dual_maioranaMcFarland`:

* **Dickson rank representation** (`HasDicksonRank`): a polynomial `p : (Fin n → ZMod 2) → ZMod 2`
  has Dickson rank `k` if `p x = x ⬝ᵥ a₀ + c₀ + ∑ j : Fin k, ℓ j x * ℓ' j x` for an affine function
  `x ↦ x ⬝ᵥ a₀ + c₀` and `2 * k` linearly independent linear functionals `ℓ₁, …, ℓ_k, ℓ'₁, …, ℓ'_k`
  (eq. (6.8)).
* **Existence and uniqueness of rank** (`two_mul_add_finrank_polarRadical_of_hasDicksonRank`,
  `existsUnique_hasDicksonRank`): every quadratic polynomial (`boolAlgDeg p ≤ 2`) admits a Dickson
  rank decomposition for a unique `k : ℕ`, determined by `2 * k + finrank (polarRadical p hp) = n`.
* **Three-way bent characterization** (`quadratic_isBent_tfae`): for even dimension `2 * m` and
  `boolAlgDeg p ≤ 2`, `p` is bent (`IsBent p`) if and only if `p` has Dickson rank `m`
  (`HasDicksonRank p m`), if and only if `p` arises from the inner product modulo two
  `innerProdZMod2 m` via an invertible linear change of variables, a linear phase, and a constant
  shift (`∀ x, p x = innerProdZMod2 m (M x) + x ⬝ᵥ γ + c`, as in Proposition 6.28).

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.HasDicksonRank`: Dickson rank-`k` quadratic decomposition
  (eq. (6.8)).
* `Cslib.BooleanAnalysis.DicksonBent.innerProdZMod2`: inner product modulo two `IP_{2m}` on
  `Fin (2 * m) → ZMod 2`.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.two_mul_add_finrank_polarRadical_of_hasDicksonRank`:
  `2 * k + finrank (polarRadical p hp) = n` for any Dickson rank-`k` decomposition of `p`.
* `Cslib.BooleanAnalysis.DicksonBent.existsUnique_hasDicksonRank`: existence and uniqueness of the
  Dickson rank `k` for every quadratic Boolean function (`boolAlgDeg p ≤ 2`).
* `Cslib.BooleanAnalysis.DicksonBent.isBent_innerProdZMod2`: `IP_{2m}` is bent.
* `Cslib.BooleanAnalysis.DicksonBent.quadratic_isBent_tfae`: three-way equivalence between bentness,
  maximal Dickson rank `m`, and arising from `IP_{2m}` as in Proposition 6.28.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.3, Proposition 6.28, p. 152, and
  §6.6, Exercise 6.19, p. 165.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset Module

public section

/-- A Boolean function `p : (Fin n → ZMod 2) → ZMod 2` has a *Dickson rank-`k` decomposition*
[O'Donnell, Exercise 6.19, eq. (6.8)][ODonnell2014] if
`p x = x ⬝ᵥ a₀ + c₀ + ∑ j : Fin k, ℓ j x * ℓ' j x` for an affine function `x ↦ x ⬝ᵥ a₀ + c₀` and
`2 * k` linearly independent linear functionals `ℓ₁, …, ℓ_k, ℓ'₁, …, ℓ'_k`. -/
@[expose] def HasDicksonRank {n : ℕ} (p : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) : Prop :=
  ∃ (a₀ : Fin n → ZMod 2) (c₀ : ZMod 2)
    (ℓ ℓ' : Fin k → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
    LinearIndependent (ZMod 2) (Sum.elim ℓ ℓ') ∧
    ∀ x : Fin n → ZMod 2, p x = dotProduct x a₀ + c₀ + ∑ j : Fin k, ℓ j x * ℓ' j x

/-- Inner product modulo two `IP_{2m}(x, y) = ∑ j : Fin m, x_j * y_j` on
`Fin (2 * m) → ZMod 2`. -/
@[expose] def innerProdZMod2 (m : ℕ) (x : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  ∑ j : Fin m, x ⟨j.val, by omega⟩ * x ⟨m + j.val, by omega⟩

/-- The evaluation map `x ↦ (i ↦ f i x)` of a linearly independent family of linear functionals
is surjective. -/
private theorem surjective_pi_of_linearIndependent {n : ℕ} {ι : Type*} [Finite ι]
    (f : ι → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hli : LinearIndependent (ZMod 2) f) :
    Function.Surjective (LinearMap.pi f) := by
  classical
  let _ := Fintype.ofFinite ι
  have horth : Cslib.BitString.orthogonal (LinearMap.range (LinearMap.pi f)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hsum : ∑ i : ι, y i • f i = 0 := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hdot := (Cslib.BitString.mem_orthogonal.mp hy) (LinearMap.pi f x) ⟨x, rfl⟩
      simpa only [dotProduct, LinearMap.pi_apply, mul_comm] using hdot
    exact funext (Fintype.linearIndependent_iff.mp hli y hsum)
  have hdim := Cslib.BitString.finrank_orthogonal_add_finrank (LinearMap.range (LinearMap.pi f))
  rw [horth, finrank_bot, zero_add] at hdim
  have htop : LinearMap.range (LinearMap.pi f) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [hdim, finrank_pi_fintype, finrank_self, sum_const, card_univ, smul_eq_mul, mul_one])
  exact LinearMap.range_eq_top.mp htop

/-- Polar form of a Dickson rank-`k` decomposition written over `Fin k ⊕ Fin k` via `Sum.swap`. -/
private theorem quadPolarForm_of_dicksonDecomp {n k : ℕ} {p : (Fin n → ZMod 2) → ZMod 2}
    {a₀ : Fin n → ZMod 2} {c₀ : ZMod 2}
    {ℓ ℓ' : Fin k → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hp : ∀ x, p x = dotProduct x a₀ + c₀ + ∑ j : Fin k, ℓ j x * ℓ' j x)
    (u v : Fin n → ZMod 2) :
    quadPolarForm p u v =
      ∑ t : Fin k ⊕ Fin k, LinearMap.pi (Sum.elim ℓ ℓ') u t *
        LinearMap.pi (Sum.elim ℓ ℓ') v t.swap := by
  have hself (z : ZMod 2) : z + z = 0 := CharTwo.add_self_eq_zero z
  have hterm (j : Fin k) :
      ℓ j (u + v) * ℓ' j (u + v) + ℓ j u * ℓ' j u + ℓ j v * ℓ' j v =
        ℓ j u * ℓ' j v + ℓ' j u * ℓ j v := by
    rw [map_add, map_add]
    calc (ℓ j u + ℓ j v) * (ℓ' j u + ℓ' j v) + ℓ j u * ℓ' j u + ℓ j v * ℓ' j v
        = (ℓ j u * ℓ' j u + ℓ j u * ℓ' j u) + (ℓ j v * ℓ' j v + ℓ j v * ℓ' j v) +
            (ℓ j u * ℓ' j v + ℓ' j u * ℓ j v) := by ring
      _ = ℓ j u * ℓ' j v + ℓ' j u * ℓ j v := by rw [hself, hself, zero_add, zero_add]
  have hlin : (dotProduct u a₀ + dotProduct v a₀ + c₀) + (dotProduct u a₀ + c₀) +
      (dotProduct v a₀ + c₀) + c₀ = 0 := by
    calc (dotProduct u a₀ + dotProduct v a₀ + c₀) + (dotProduct u a₀ + c₀) +
          (dotProduct v a₀ + c₀) + c₀
        = (dotProduct u a₀ + dotProduct u a₀) + (dotProduct v a₀ + dotProduct v a₀) +
            (c₀ + c₀) + (c₀ + c₀) := by ring
      _ = 0 := by simp [hself]
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  unfold quadPolarForm
  simp only [hp, add_dotProduct, zero_dotProduct, zero_add, map_zero, mul_zero, sum_const_zero,
    add_zero, LinearMap.pi_apply, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr]
  calc (dotProduct u a₀ + dotProduct v a₀ + c₀ + ∑ j, ℓ j (u + v) * ℓ' j (u + v)) +
        (dotProduct u a₀ + c₀ + ∑ j, ℓ j u * ℓ' j u) +
        (dotProduct v a₀ + c₀ + ∑ j, ℓ j v * ℓ' j v) + c₀
      = ((dotProduct u a₀ + dotProduct v a₀ + c₀) + (dotProduct u a₀ + c₀) +
          (dotProduct v a₀ + c₀) + c₀) +
        ∑ j, (ℓ j (u + v) * ℓ' j (u + v) + ℓ j u * ℓ' j u + ℓ j v * ℓ' j v) := by
          simp only [sum_add_distrib]
          ring
    _ = ∑ j, (ℓ j u * ℓ' j v + ℓ' j u * ℓ j v) := by
          rw [hlin, zero_add]
          exact sum_congr rfl fun j _ => hterm j

/-- **Rank-radical identity for Dickson decompositions** [O'Donnell, Exercise 6.19][ODonnell2014]:
any Dickson rank-`k` decomposition of a quadratic polynomial `p` satisfies
`2 * k + finrank (polarRadical p hp) = n`, so `k` depends only on `p`. -/
theorem two_mul_add_finrank_polarRadical_of_hasDicksonRank {n k : ℕ}
    {p : (Fin n → ZMod 2) → ZMod 2} (hp : boolAlgDeg p ≤ 2) (hk : HasDicksonRank p k) :
    2 * k + finrank (ZMod 2) (polarRadical p hp) = n := by
  obtain ⟨a₀, c₀, ℓ, ℓ', hli, hdecomp⟩ := hk
  let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k ⊕ Fin k → ZMod 2) := LinearMap.pi (Sum.elim ℓ ℓ')
  have hsurj : Function.Surjective T := surjective_pi_of_linearIndependent (Sum.elim ℓ ℓ') hli
  have hker : polarRadical p hp = LinearMap.ker T := by
    ext u
    rw [LinearMap.mem_ker]
    refine ⟨fun hu => funext fun s => ?_, fun hu v => ?_⟩
    · obtain ⟨v, hv⟩ := hsurj (Pi.single s.swap 1)
      have h0 : ∑ t : Fin k ⊕ Fin k, T u t * T v t.swap = 0 :=
        (quadPolarForm_of_dicksonDecomp hdecomp u v).symm.trans (hu v)
      have hval : ∑ t : Fin k ⊕ Fin k, T u t * T v t.swap = T u s := by
        rw [sum_eq_single s]
        · rw [hv, Pi.single_eq_same, mul_one]
        · intro t _ hts
          have hne : t.swap ≠ s.swap := fun h => hts (Sum.swap_injective h)
          rw [hv, Pi.single_eq_of_ne hne, mul_zero]
        · intro h
          exact absurd (mem_univ s) h
      exact hval.symm.trans h0
    · rw [quadPolarForm_of_dicksonDecomp hdecomp]
      refine sum_eq_zero fun t _ => ?_
      change T u t * T v t.swap = 0
      rw [hu, Pi.zero_apply, zero_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hker] at hrn
  simpa [finrank_pi_fintype, two_mul] using hrn

/-- Pulling back the `2 * h` paired coordinates of `L` yields linearly independent functionals. -/
private theorem linearIndependent_dicksonCoords {n h : ℕ} (hh2 : 2 * h ≤ n)
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    LinearIndependent (ZMod 2)
      (Sum.elim
        (fun j : Fin h => (LinearMap.proj ⟨2 * j.val, by omega⟩).comp L.toLinearMap)
        (fun j : Fin h => (LinearMap.proj ⟨2 * j.val + 1, by omega⟩).comp L.toLinearMap)) := by
  let idx : Fin h ⊕ Fin h → Fin n
    | Sum.inl j => ⟨2 * j.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  have hinj : Function.Injective idx := by
    rintro (j₁ | j₁) (j₂ | j₂) ht
    · have hval : 2 * j₁.val = 2 * j₂.val := congrArg Fin.val ht
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hval : 2 * j₁.val = 2 * j₂.val + 1 := congrArg Fin.val ht
      omega
    · have hval : 2 * j₁.val + 1 = 2 * j₂.val := congrArg Fin.val ht
      omega
    · have hval : 2 * j₁.val + 1 = 2 * j₂.val + 1 := congrArg Fin.val ht
      exact congrArg Sum.inr (Fin.ext (by omega))
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  let e_s : Fin n → ZMod 2 := Pi.single (idx s) 1
  have heval := congrArg (fun φ => φ (L.symm e_s)) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at heval
  have hterm (t : Fin h ⊕ Fin h) :
      Sum.elim
        (fun j : Fin h => (LinearMap.proj ⟨2 * j.val, by omega⟩).comp L.toLinearMap)
        (fun j : Fin h => (LinearMap.proj ⟨2 * j.val + 1, by omega⟩).comp L.toLinearMap)
        t (L.symm e_s) = if t = s then 1 else 0 := by
    have hcoord : Sum.elim
        (fun j : Fin h => (LinearMap.proj ⟨2 * j.val, by omega⟩).comp L.toLinearMap)
        (fun j : Fin h => (LinearMap.proj ⟨2 * j.val + 1, by omega⟩).comp L.toLinearMap)
        t (L.symm e_s) = e_s (idx t) := by
      cases t <;> simp [idx]
    rw [hcoord]
    dsimp only [e_s]
    simp only [Pi.single_apply, hinj.eq_iff]
  simp only [hterm, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at heval
  exact heval

/-- Direct affine-plus-quadratic expansion of `dicksonNormalForm n h ε c (L x + b)`. -/
private theorem dicksonNormalForm_affine_decomp {n h : ℕ} {ε : Bool} {c : ZMod 2}
    (hh2 : 2 * h ≤ n) (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    ∃ (a₀ : Fin n → ZMod 2) (c₀ : ZMod 2), ∀ x : Fin n → ZMod 2,
      dicksonNormalForm n h ε c (L x + b) =
        dotProduct x a₀ + c₀ +
          ∑ j : Fin h, L x ⟨2 * j.val, by omega⟩ * L x ⟨2 * j.val + 1, by omega⟩ := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (∑ j : Fin h,
      (b ⟨2 * j.val + 1, by omega⟩ •
        (LinearMap.proj ⟨2 * j.val, by omega⟩).comp L.toLinearMap +
       b ⟨2 * j.val, by omega⟩ •
        (LinearMap.proj ⟨2 * j.val + 1, by omega⟩).comp L.toLinearMap)) +
    (if ε then (if hε : 2 * h < n then (LinearMap.proj ⟨2 * h, hε⟩).comp L.toLinearMap else 0)
      else 0)
  let c₀ : ZMod 2 :=
    (∑ j : Fin h, b ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩) +
    (if ε then (if hε : 2 * h < n then b ⟨2 * h, hε⟩ else 0) else 0) + c
  refine ⟨fun i => φ (Pi.single i 1), c₀, fun x => ?_⟩
  have hdot : dotProduct x (fun i => φ (Pi.single i 1)) = φ x := by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext k
      simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [dotProduct, map_smul, smul_eq_mul]
  rw [hdot]
  unfold dicksonNormalForm
  rw [← Fin.sum_univ_eq_sum_range]
  have hq : (∑ j : Fin h,
      if hi : 2 * j.val + 1 < n then
        (L x + b) ⟨2 * j.val, Nat.lt_trans (Nat.lt_succ_self (2 * j.val)) hi⟩ *
          (L x + b) ⟨2 * j.val + 1, hi⟩
      else 0) =
      (∑ j : Fin h, L x ⟨2 * j.val, by omega⟩ * L x ⟨2 * j.val + 1, by omega⟩) +
      (∑ j : Fin h, (b ⟨2 * j.val + 1, by omega⟩ * L x ⟨2 * j.val, by omega⟩ +
        b ⟨2 * j.val, by omega⟩ * L x ⟨2 * j.val + 1, by omega⟩)) +
      (∑ j : Fin h, b ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hj : 2 * j.val + 1 < n := by omega
    simp only [hj, ↓reduceDIte, Pi.add_apply]
    ring
  have hε : (if ε then (if hε : 2 * h < n then (L x + b) ⟨2 * h, hε⟩ else 0) else 0) =
      (if ε then (if hε : 2 * h < n then L x ⟨2 * h, hε⟩ else 0) else 0) +
      (if ε then (if hε : 2 * h < n then b ⟨2 * h, hε⟩ else 0) else 0) := by
    split_ifs <;> simp
  have hφ : φ x = (∑ j : Fin h, (b ⟨2 * j.val + 1, by omega⟩ * L x ⟨2 * j.val, by omega⟩ +
      b ⟨2 * j.val, by omega⟩ * L x ⟨2 * j.val + 1, by omega⟩)) +
      (if ε then (if hε : 2 * h < n then L x ⟨2 * h, hε⟩ else 0) else 0) := by
    simp only [φ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
    congr 1
    split_ifs <;> simp
  rw [hq, hε, hφ]
  dsimp only [c₀]
  ring

/-- **Existence and uniqueness of the Dickson rank**
[O'Donnell, Exercise 6.19, eq. (6.8)][ODonnell2014]: every polynomial
`p : (Fin n → ZMod 2) → ZMod 2` of degree at most `2` has a Dickson rank-`k` decomposition for a
unique `k : ℕ`. -/
theorem existsUnique_hasDicksonRank {n : ℕ} (p : (Fin n → ZMod 2) → ZMod 2)
    (hp : boolAlgDeg p ≤ 2) :
    ∃! k : ℕ, HasDicksonRank p k := by
  obtain ⟨⟨h, ε, c⟩, ⟨hv, ⟨L, b, hL⟩⟩, _⟩ := existsUnique_dicksonNormalForm p hp
  have hh2 : 2 * h ≤ n := hv.two_mul_le
  obtain ⟨a₀, c₀, hdecomp⟩ := dicksonNormalForm_affine_decomp (ε := ε) (c := c) hh2 L b
  let ℓ : Fin h → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun j => (LinearMap.proj ⟨2 * j.val, by omega⟩).comp L.toLinearMap
  let ℓ' : Fin h → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun j => (LinearMap.proj ⟨2 * j.val + 1, by omega⟩).comp L.toLinearMap
  refine ⟨h, ⟨a₀, c₀, ℓ, ℓ', linearIndependent_dicksonCoords hh2 L, fun x => ?_⟩, ?_⟩
  · rw [hL x, hdecomp x]
    simp only [ℓ, ℓ', LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
  · intro k hk
    have h1 := two_mul_add_finrank_polarRadical_of_hasDicksonRank hp hk
    have h2 := (dickson_invariants_and_weight hp hv ⟨L, b, hL⟩).1
    omega

/-- `innerProdZMod2 m` is bent for every `m : ℕ` (specializing `isBent_and_dual_maioranaMcFarland`
to the identity permutation and zero offset). -/
theorem isBent_innerProdZMod2 (m : ℕ) : IsBent (innerProdZMod2 m) := by
  have h : innerProdZMod2 m = maioranaMcFarland (Equiv.refl (Fin m → ZMod 2)) (fun _ => 0) :=
    funext fun x => by simp [innerProdZMod2, maioranaMcFarland, dotProduct]
  rw [h]
  exact (isBent_and_dual_maioranaMcFarland (Equiv.refl _) (fun _ => 0)).1

/-- **Characterization of quadratic bent functions**
[O'Donnell, Exercise 6.19][ODonnell2014]: for an even-arity quadratic Boolean function
`p : (Fin (2 * m) → ZMod 2) → ZMod 2` (`boolAlgDeg p ≤ 2`), the following are equivalent:
1. `p` is bent (`IsBent p`);
2. `p` has Dickson rank `m = n / 2` (`HasDicksonRank p m`);
3. `p` arises from `IP_{2m}` as in Proposition 6.28: there exist an invertible linear
   transformation `M : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)`,
   a linear phase `γ : Fin (2 * m) → ZMod 2`, and a constant `c : ZMod 2` such that
   `∀ x, p x = innerProdZMod2 m (M x) + x ⬝ᵥ γ + c`. -/
theorem quadratic_isBent_tfae {m : ℕ} {p : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hp : boolAlgDeg p ≤ 2) :
    List.TFAE [
      IsBent p,
      HasDicksonRank p m,
      ∃ (M : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
        (γ : Fin (2 * m) → ZMod 2) (c : ZMod 2),
        ∀ x, p x = innerProdZMod2 m (M x) + dotProduct x γ + c
    ] := by
  tfae_have 1 → 2 := by
    intro hbent
    obtain ⟨k, hk, _⟩ := existsUnique_hasDicksonRank p hp
    have hr := two_mul_add_finrank_polarRadical_of_hasDicksonRank hp hk
    have hrad : polarRadical p hp = ⊥ :=
      (quadratic_boolWalshSum_spectrum hp hr).2.2.2.mp hbent
    rw [hrad, finrank_bot, add_zero] at hr
    have hkm : k = m := by omega
    exact hkm ▸ hk
  tfae_have 2 → 3 := by
    rintro ⟨a₀, c₀, ℓ, ℓ', hli, hdecomp⟩
    let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
    let f : Fin (2 * m) → (Fin (2 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := Sum.elim ℓ ℓ' ∘ e
    have hsurj : Function.Surjective (LinearMap.pi f) :=
      surjective_pi_of_linearIndependent f (hli.comp e e.injective)
    let M : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
      LinearEquiv.ofBijective (LinearMap.pi f)
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    refine ⟨M, a₀, c₀, fun x => ?_⟩
    have hip : innerProdZMod2 m (M x) = ∑ j : Fin m, ℓ j x * ℓ' j x := by
      refine sum_congr rfl fun j _ => ?_
      have he1 : e ⟨j.val, by omega⟩ = Sum.inl j := by
        apply e.symm.injective
        rw [Equiv.symm_apply_apply]
        exact Fin.ext (by simp [e])
      have he2 : e ⟨m + j.val, by omega⟩ = Sum.inr j := by
        apply e.symm.injective
        rw [Equiv.symm_apply_apply]
        exact Fin.ext (by simp [e, Nat.add_comm])
      have h1 : M x ⟨j.val, by omega⟩ = ℓ j x := by
        change Sum.elim ℓ ℓ' (e ⟨j.val, by omega⟩) x = ℓ j x
        rw [he1]
        rfl
      have h2 : M x ⟨m + j.val, by omega⟩ = ℓ' j x := by
        change Sum.elim ℓ ℓ' (e ⟨m + j.val, by omega⟩) x = ℓ' j x
        rw [he2]
        rfl
      rw [h1, h2]
    rw [hdecomp x, hip]
    ring
  tfae_have 3 → 1 := by
    rintro ⟨M, γ, c, hM⟩ α
    have hwalsh : boolWalshSum p α =
        zmod2Sign c * boolWalshSum (fun x => innerProdZMod2 m (M x)) (α + γ) := by
      rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hM x, ← zmod2Sign_add, dotProduct_add]
      congr 1
      ring
    rw [hwalsh, mul_pow, zmod2Sign_sq, one_mul]
    obtain ⟨β, hβ⟩ := (dualLinearEquiv M).surjective (α + γ)
    rw [← hβ, boolWalshSum_affine M 0 (fun x => by rw [add_zero]) β, zero_dotProduct,
      zmod2Sign_zero, one_mul]
    exact isBent_innerProdZMod2 m β
  tfae_finish

end

end Cslib.BooleanAnalysis.DicksonBent
