/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exterior Left Multiplication and Interior-Product Contraction

Coordinate-free left exterior multiplication `wedgeLeft`, vector-valued exterior contraction
`contractVec : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M`, and interior contraction
by a dual functional `contractDual : ⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^k M` over arbitrary commutative
rings `R` (built via `AlternatingMap.alternatizeUncurryFinLM` and
`AlternatingMap.alternatizeUncurryFin`), together with the duality bridge
`dual_contractVec_eq_pairingDual`, cofactor expansion `pairingDual_ιMulti_wedgeLeft`, Laplace
expansion `pairingDual_wedge_two_two` on `⋀[R]^2 M ∧ ⋀[R]^2 M`, the rank-one projection identity
`exteriorPower_map_id_sub_smulRight`, and the kernel-factorization theorem
`mem_range_wedgeLeft_of_exteriorPower_map_eq_zero`.

All proofs are `Real`-free and `Complex`-free (`assert_not_exists Real`,
`assert_not_exists Complex`), supporting Grassmannian Plücker relations tracked in
https://github.com/cslib-community/cslib-frontier/issues/17948 (#17948) and logarithmic
Kähler differential forms.

## Main definitions

* `Cslib.ForMathlib.ExteriorPower.wedgeLeft`: left exterior multiplication `v ↦ (x ↦ v ∧ x)`.
* `Cslib.ForMathlib.ExteriorPower.contractVec`: vector-valued exterior contraction
  `⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M`.
* `Cslib.ForMathlib.ExteriorPower.contractDual`: interior contraction
  `⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^k M` by a linear functional `φ : Module.Dual R M`.

## Main results

* `Cslib.ForMathlib.ExteriorPower.wedgeLeft_ιMulti_eq_zero_of_mem_span`: any vector in
  `Submodule.span R (Set.range v)` annihilates `ιMulti R k v` under `wedgeLeft`.
* `Cslib.ForMathlib.ExteriorPower.dual_contractVec_eq_pairingDual`: adjointness `g (α ⌟ ω) =
  pairingDual (α ∧ g) ω`.
* `Cslib.ForMathlib.ExteriorPower.pairingDual_ιMulti_wedgeLeft`: cofactor expansion of
  `pairingDual` against `wedgeLeft`.
* `Cslib.ForMathlib.ExteriorPower.pairingDual_wedge_two_two`: Laplace expansion for `pairingDual`
  on `⋀[R]^2 M ∧ ⋀[R]^2 M`.
* `Cslib.ForMathlib.ExteriorPower.exteriorPower_map_id_sub_smulRight`: exterior power of
  `id - φ.smulRight v₀` equals `id - wedgeLeft R M k v₀ ∘ contractDual R M k φ`.
* `Cslib.ForMathlib.ExteriorPower.mem_range_wedgeLeft_of_exteriorPower_map_eq_zero`: over a field
  `K`, if `ker π = span K {v₀}` then
  `ker (exteriorPower.map (k + 1) π) ≤ range (wedgeLeft K V k v₀)`.

## Computation rules

* `Cslib.ForMathlib.ExteriorPower.wedgeLeft_coe`, `wedgeLeft_apply_ιMulti`,
  `wedgeLeft_self_wedgeLeft`, `wedgeLeft_wedgeLeft_comm`: computation and anti-commutativity rules
  for left wedge multiplication.
* `Cslib.ForMathlib.ExteriorPower.wedge_ιMulti`: general `(k, l)` wedge rule appending pure
  tuples via `Fin.append`.
* `Cslib.ForMathlib.ExteriorPower.wedge_ιMulti_oneEquiv_symm`: right-wedge rule appending a vector
  via `Fin.snoc`.
* `Cslib.ForMathlib.ExteriorPower.contractVec_ιMulti_ιMulti`: cofactor formula for `contractVec` on
  pure wedges.
* `Cslib.ForMathlib.ExteriorPower.contractDual_ιMulti`, `contractDual_wedgeLeft_zero`,
  `contractDual_wedgeLeft_succ`: evaluation and graded Leibniz rules for `contractDual`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.ExteriorPower

open scoped BigOperators

universe u v

section WedgeLeft

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Left exterior multiplication `v ↦ (x ↦ v ∧ x)` from `M` into `⋀[R]^k M →ₗ[R] ⋀[R]^(k + 1) M`. -/
def wedgeLeft (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    M →ₗ[R] ⋀[R]^k M →ₗ[R] ⋀[R]^(k + 1) M :=
  let e : ⋀[R]^(1 + k) M ≃ₗ[R] ⋀[R]^(k + 1) M :=
    LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d M) (Nat.add_comm 1 k))
  LinearMap.llcomp R (⋀[R]^k M) _ _ e.toLinearMap ∘ₗ
    (exteriorPower.wedge R M 1 k).comp (exteriorPower.oneEquiv R M).symm.toLinearMap

private theorem oneEquiv_symm_coe (v : M) :
    (((exteriorPower.oneEquiv R M).symm v : ⋀[R]^1 M) : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R v := by
  rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

/-- Coercion of `wedgeLeft R M k v ω` to `ExteriorAlgebra R M` is `ExteriorAlgebra.ι R v * ω`. -/
@[simp]
theorem wedgeLeft_coe (k : ℕ) (v : M) (ω : ⋀[R]^k M) :
    (wedgeLeft R M k v ω : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R v * (ω : ExteriorAlgebra R M) := by
  change (exteriorPower.wedge R M 1 k ((exteriorPower.oneEquiv R M).symm v) ω :
    ExteriorAlgebra R M) = _
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, oneEquiv_symm_coe]

/-- Left wedging `v` onto a pure wedge `ιMulti R k w` prepends `v` via `Fin.cons`. -/
@[simp]
theorem wedgeLeft_apply_ιMulti (k : ℕ) (v : M) (w : Fin k → M) :
    wedgeLeft R M k v (exteriorPower.ιMulti R k w) =
      exteriorPower.ιMulti R (k + 1) (Fin.cons v w) := by
  apply Subtype.ext
  rw [wedgeLeft_coe]
  simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
  rfl

/-- Applying `wedgeLeft` twice with the same vector `v` yields `0`. -/
@[simp]
theorem wedgeLeft_self_wedgeLeft (k : ℕ) (v : M) (ω : ⋀[R]^k M) :
    wedgeLeft R M (k + 1) v (wedgeLeft R M k v ω) = 0 := by
  apply Subtype.ext
  rw [wedgeLeft_coe, wedgeLeft_coe, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  rfl

/-- Anti-commutativity of successive `wedgeLeft` multiplications over any commutative ring. -/
theorem wedgeLeft_wedgeLeft_comm (k : ℕ) (x y : M) (ω : ⋀[R]^k M) :
    wedgeLeft R M (k + 1) x (wedgeLeft R M k y ω) =
      -wedgeLeft R M (k + 1) y (wedgeLeft R M k x ω) := Subtype.ext <| by
  rw [Submodule.coe_neg, wedgeLeft_coe, wedgeLeft_coe, wedgeLeft_coe, wedgeLeft_coe,
    ← mul_assoc, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y), neg_mul]

/-- Any vector `u` in `Submodule.span R (Set.range v)` annihilates `ιMulti R k v` under
`wedgeLeft`. -/
theorem wedgeLeft_ιMulti_eq_zero_of_mem_span {k : ℕ} {v : Fin k → M} {u : M}
    (hu : u ∈ Submodule.span R (Set.range v)) :
    wedgeLeft R M k u (exteriorPower.ιMulti R k v) = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [map_add, ha, hb])
    (fun c a _ ha => by simp [map_smul, ha]) hu
  rintro _ ⟨i, rfl⟩
  rw [wedgeLeft_apply_ιMulti]
  exact (exteriorPower.ιMulti R (k + 1)).map_eq_zero_of_eq _
    (by simp : Fin.cons (α := fun _ => M) (v i) v 0 = Fin.cons (α := fun _ => M) (v i) v i.succ)
    (Fin.succ_ne_zero i).symm

/-- Wedging two pure `ιMulti` elements appends their underlying vector tuples via
`Fin.append`. -/
@[scoped grind =]
theorem wedge_ιMulti {k l : ℕ} (u : Fin k → M) (v : Fin l → M) :
    exteriorPower.wedge R M k l (exteriorPower.ιMulti R k u) (exteriorPower.ιMulti R l v) =
      exteriorPower.ιMulti R (k + l) (Fin.append u v) := by
  apply Subtype.ext
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- Wedging `ιMulti R r f` on the right with `(exteriorPower.oneEquiv R M).symm g` appends `g`
via `Fin.snoc`. -/
theorem wedge_ιMulti_oneEquiv_symm {r : ℕ} (f : Fin r → M) (g : M) :
    exteriorPower.wedge R M r 1 (exteriorPower.ιMulti R r f)
        ((exteriorPower.oneEquiv R M).symm g) =
      exteriorPower.ιMulti R (r + 1) (Fin.snoc f g) := by
  apply Subtype.ext
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti, Fin.append_right_eq_snoc]
  rfl

end WedgeLeft

section Contraction

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def smulRightLM (r : ℕ) :
    (M [⋀^Fin r]→ₗ[R] R) →ₗ[R] M →ₗ[R] (M [⋀^Fin r]→ₗ[R] M) where
  toFun g :=
    { toFun := g.smulRight
      map_add' := fun x y => AlternatingMap.ext fun v => smul_add (g v) x y
      map_smul' := fun c x => AlternatingMap.ext fun v => by simp [smul_comm c] }
  map_add' g₁ g₂ := LinearMap.ext fun m => AlternatingMap.ext fun v => add_smul (g₁ v) (g₂ v) m
  map_smul' c g := LinearMap.ext fun m => AlternatingMap.ext fun v => by simp [smul_smul]

/-- Vector-valued exterior contraction `α ⌟ ω ∈ M` for `α : ⋀[R]^r (Module.Dual R M)` and
`ω : ⋀[R]^(r + 1) M`. -/
def contractVec (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (r : ℕ) : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M :=
  ((-1 : R) ^ r • (exteriorPower.alternatingMapLinearEquiv :
      (M [⋀^Fin (r + 1)]→ₗ[R] M) ≃ₗ[R] (⋀[R]^(r + 1) M →ₗ[R] M)).toLinearMap) ∘ₗ
    AlternatingMap.alternatizeUncurryFinLM ∘ₗ
    smulRightLM r ∘ₗ
    (exteriorPower.alternatingMapLinearEquiv
      (R := R) (M := M) (n := r) (N := R)).symm.toLinearMap ∘ₗ
    exteriorPower.pairingDual R M r

/-- Cofactor formula for `contractVec` on pure wedges `ιMulti R r f` and `ιMulti R (r + 1) v`. -/
@[simp]
theorem contractVec_ιMulti_ιMulti {r : ℕ} (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) :
    contractVec R M r (exteriorPower.ιMulti R r f) (exteriorPower.ιMulti R (r + 1) v) =
      ∑ t : Fin (r + 1), ((-1 : R) ^ (r + t.val) *
        (Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).det) • v t := by
  dsimp only [contractVec]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_apply,
    smulRightLM, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.smulRight_apply,
    exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (t : ℕ)), smul_smul, smul_smul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, pow_add]
  rfl

/-- Pairing `contractVec α ω` with `g : Module.Dual R M` equals `exteriorPower.pairingDual` of
`α ∧ g` with `ω`. -/
theorem dual_contractVec_eq_pairingDual {r : ℕ} (g : Module.Dual R M)
    (α : ⋀[R]^r (Module.Dual R M)) (ω : ⋀[R]^(r + 1) M) :
    g (contractVec R M r α ω) =
      exteriorPower.pairingDual R M (r + 1)
        (exteriorPower.wedge R (Module.Dual R M) r 1 α
          ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g)) ω := by
  let L₁ := LinearMap.llcomp R (⋀[R]^(r + 1) M) M R g ∘ₗ contractVec R M r
  let L₂ := (exteriorPower.pairingDual R M (r + 1)).comp
    ((exteriorPower.wedge R (Module.Dual R M) r 1).flip
      ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g))
  change L₁ α ω = L₂ α ω
  refine congrArg (fun φ : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] R => φ α ω) ?_
  ext f v
  dsimp [L₁, L₂]
  rw [contractVec_ιMulti_ιMulti, map_sum, wedge_ιMulti_oneEquiv_symm,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_succ_column
      (Matrix.of fun i j => (Fin.snoc (α := fun _ => Module.Dual R M) f g j) (v i)) (Fin.last r)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (Matrix.of fun i j => (Fin.snoc (α := fun _ => Module.Dual R M) f g j) (v i)).submatrix
      t.succAbove (Fin.last r).succAbove = Matrix.of fun i j => f j (v (t.succAbove i)) from by
    ext i j; simp [Fin.succAbove_last, Fin.snoc_castSucc]]
  simp only [map_smul, smul_eq_mul, Matrix.of_apply, Fin.snoc_last, Fin.val_last]; ring

/-- Cofactor expansion of `pairingDual` against `wedgeLeft R M k v ω`. -/
theorem pairingDual_ιMulti_wedgeLeft {k : ℕ} (g : Fin (k + 1) → Module.Dual R M) (v : M)
    (ω : ⋀[R]^k M) :
    exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)
        (wedgeLeft R M k v ω) =
      ∑ t : Fin (k + 1), (-1 : R) ^ t.val * g t v *
        exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove)) ω := by
  let L₁ := (exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)).comp
    (wedgeLeft R M k v)
  let L₂ : ⋀[R]^k M →ₗ[R] R := ∑ t : Fin (k + 1), ((-1 : R) ^ t.val * g t v) •
    exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove))
  change L₁ ω = _
  have hL₂ : L₂ ω = ∑ t : Fin (k + 1), (-1 : R) ^ t.val * g t v *
      exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove)) ω := by
    simp [L₂, LinearMap.sum_apply, mul_assoc]
  rw [← hL₂]
  refine congrArg (fun φ : ⋀[R]^k M →ₗ[R] R => φ ω) ?_
  ext w
  dsimp [L₁, L₂]
  rw [wedgeLeft_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_succ_row_zero, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [LinearMap.smul_apply, smul_eq_mul, Matrix.of_apply,
      Fin.cons_zero, exteriorPower.pairingDual_ιMulti_ιMulti]; rfl

/-- Laplace expansion along the first two rows for `pairingDual` on `⋀[R]^2 M ∧ ⋀[R]^2 M` over
any commutative ring `R`. -/
theorem pairingDual_wedge_two_two (g : Fin 4 → Module.Dual R M) (ω₁ ω₂ : ⋀[R]^2 M) :
    let P : Fin 4 → Fin 4 → ⋀[R]^2 M → R := fun a b ω =>
      exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g a, g b]) ω
    exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 g)
        (exteriorPower.wedge R M 2 2 ω₁ ω₂) =
      P 0 1 ω₁ * P 2 3 ω₂ - P 0 2 ω₁ * P 1 3 ω₂ + P 0 3 ω₁ * P 1 2 ω₂ +
        P 1 2 ω₁ * P 0 3 ω₂ - P 1 3 ω₁ * P 0 2 ω₂ + P 2 3 ω₁ * P 0 1 ω₂ := by
  intro P
  let L₁ := LinearMap.llcomp R (⋀[R]^2 M) (⋀[R]^4 M) R
    (exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 g)) ∘ₗ exteriorPower.wedge R M 2 2
  let Pm (a b : Fin 4) := exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g a, g b])
  let L₂ := (Pm 0 1).smulRight (Pm 2 3) - (Pm 0 2).smulRight (Pm 1 3) +
    (Pm 0 3).smulRight (Pm 1 2) + (Pm 1 2).smulRight (Pm 0 3) -
    (Pm 1 3).smulRight (Pm 0 2) + (Pm 2 3).smulRight (Pm 0 1)
  change L₁ ω₁ ω₂ = L₂ ω₁ ω₂
  refine congrArg (fun φ : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M →ₗ[R] R => φ ω₁ ω₂)
    (exteriorPower.linearMap_ext <| AlternatingMap.ext fun u =>
      exteriorPower.linearMap_ext <| AlternatingMap.ext fun w => ?_)
  dsimp only [LinearMap.compAlternatingMap_apply, L₁, L₂, Pm, LinearMap.llcomp_apply,
    LinearMap.coe_comp, Function.comp_apply]
  have hw : exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 u)
      (exteriorPower.ιMulti R 2 w) = exteriorPower.ιMulti R 4 ![u 0, u 1, w 0, w 1] := by
    apply Subtype.ext
    rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti,
      exteriorPower.ιMulti_apply_coe]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hw, exteriorPower.pairingDual_ιMulti_ιMulti]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove]; ring

end Contraction

section DualContraction

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def dualSmulιMulti (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (φ : Module.Dual R M) :
    M →ₗ[R] (M [⋀^Fin k]→ₗ[R] ⋀[R]^k M) where
  toFun m := φ m • exteriorPower.ιMulti R k
  map_add' x y := by rw [map_add, add_smul]
  map_smul' a x := by rw [map_smul, RingHom.id_apply, smul_assoc]

/-- Interior contraction `ι_φ : ⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^k M` by a linear functional
`φ : Module.Dual R M`, sending `v₀ ∧ ⋯ ∧ v_k` to
`∑ i, (-1)^i • φ(v_i) • (v₀ ∧ ⋯ ∧ v̂_i ∧ ⋯ ∧ v_k)`. -/
def contractDual (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (φ : Module.Dual R M) : ⋀[R]^(k + 1) M →ₗ[R] ⋀[R]^k M :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.alternatizeUncurryFin (dualSmulιMulti R M k φ))

/-- Evaluation of `contractDual R M k φ` on a pure exterior product `ιMulti R (k + 1) v`. -/
@[simp, scoped grind =]
theorem contractDual_ιMulti (k : ℕ) (φ : Module.Dual R M) (v : Fin (k + 1) → M) :
    contractDual R M k φ (exteriorPower.ιMulti R (k + 1) v) =
      ∑ i : Fin (k + 1),
        ((-1 : ℤ) ^ (i : ℕ)) • (φ (v i) • exteriorPower.ιMulti R k (v ∘ i.succAbove)) := by
  unfold contractDual
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply]
  rfl

/-- Contraction on degree `1`: `contractDual R M 0 φ (v ∧ ω) = φ v • ω`. -/
@[simp, scoped grind =]
theorem contractDual_wedgeLeft_zero (φ : Module.Dual R M) (v : M) (ω : ⋀[R]^0 M) :
    contractDual R M 0 φ (wedgeLeft R M 0 v ω) = φ v • ω := by
  let L₁ := (contractDual R M 0 φ).comp (wedgeLeft R M 0 v)
  have h : L₁ = φ v • LinearMap.id :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun w => by
      change contractDual R M 0 φ (wedgeLeft R M 0 v (exteriorPower.ιMulti R 0 w)) =
        φ v • exteriorPower.ιMulti R 0 w
      rw [wedgeLeft_apply_ιMulti, contractDual_ιMulti, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero]
      congr 2
  exact LinearMap.congr_fun h ω

/-- Graded Leibniz rule for `contractDual` against left exterior multiplication `wedgeLeft`. -/
theorem contractDual_wedgeLeft_succ (k : ℕ) (φ : Module.Dual R M) (v : M) (ω : ⋀[R]^(k + 1) M) :
    contractDual R M (k + 1) φ (wedgeLeft R M (k + 1) v ω) =
      φ v • ω - wedgeLeft R M k v (contractDual R M k φ ω) := by
  let L₁ := (contractDual R M (k + 1) φ).comp (wedgeLeft R M (k + 1) v)
  let L₂ := φ v • LinearMap.id - (wedgeLeft R M k v).comp (contractDual R M k φ)
  have h : L₁ = L₂ :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun w => by
      change contractDual R M (k + 1) φ
          (wedgeLeft R M (k + 1) v (exteriorPower.ιMulti R (k + 1) w)) =
        φ v • exteriorPower.ιMulti R (k + 1) w -
          wedgeLeft R M k v (contractDual R M k φ (exteriorPower.ιMulti R (k + 1) w))
      rw [wedgeLeft_apply_ιMulti, contractDual_ιMulti, contractDual_ιMulti, Fin.sum_univ_succ,
        map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero]
      rw [show Fin.cons (α := fun _ => M) v w ∘ (0 : Fin (k + 2)).succAbove = w from
        funext fun i => by simp]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, map_zsmul, map_smul,
        wedgeLeft_apply_ιMulti, Fin.cons_succ]
      congr 4
      funext i
      cases i using Fin.cases with
      | zero =>
        simp [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (Fin.zero_le j))]
      | succ r => simp [Fin.succ_succAbove_succ]
  exact LinearMap.congr_fun h ω

/-- Exterior power of `id - φ.smulRight v₀` equals `id - wedgeLeft k v₀ ∘ contractDual k φ`. -/
theorem exteriorPower_map_id_sub_smulRight (φ : Module.Dual R M) (v₀ : M) (k : ℕ) :
    exteriorPower.map (k + 1) (LinearMap.id - φ.smulRight v₀) =
      LinearMap.id - (wedgeLeft R M k v₀).comp (contractDual R M k φ) := by
  let p : M →ₗ[R] M := LinearMap.id - φ.smulRight v₀
  induction k with
  | zero =>
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun w => ?_
    have h1 (g : Fin 1 → M) : exteriorPower.ιMulti R 1 g =
        wedgeLeft R M 0 (g 0) (exteriorPower.ιMulti R 0 Fin.elim0) := by
      rw [wedgeLeft_apply_ιMulti]
      exact congrArg (exteriorPower.ιMulti R 1) (funext fun i => by simp [Fin.eq_zero i])
    have hsucc : w ∘ (0 : Fin 1).succAbove = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, contractDual_ιMulti, Fin.sum_univ_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero, one_zsmul,
      hsucc, map_smul]
    rw [h1 (p ∘ w), h1 w, Function.comp_apply]
    simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul, LinearMap.smul_apply]
  | succ r ih =>
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun w => ?_
    let η : ⋀[R]^(r + 1) M := exteriorPower.ιMulti R (r + 1) (w ∘ Fin.succ)
    have hcons : exteriorPower.ιMulti R (r + 2) w = wedgeLeft R M (r + 1) (w 0) η := by
      rw [wedgeLeft_apply_ιMulti]
      exact congrArg _ (funext fun i => by cases i using Fin.cases <;> rfl)
    have hmap_wedge : exteriorPower.map (r + 2) p (wedgeLeft R M (r + 1) (w 0) η) =
        wedgeLeft R M (r + 1) (p (w 0)) (exteriorPower.map (r + 1) p η) := by
      rw [← hcons, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
        wedgeLeft_apply_ιMulti]
      exact congrArg _ (funext fun i => by cases i using Fin.cases <;> rfl)
    simp only [LinearMap.compAlternatingMap_apply]
    rw [hcons, hmap_wedge, ih]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, p,
      LinearMap.smulRight_apply, map_sub, map_smul, LinearMap.smul_apply,
      contractDual_wedgeLeft_succ, wedgeLeft_self_wedgeLeft, smul_zero]
    rw [wedgeLeft_wedgeLeft_comm r (w 0) v₀]
    abel

/-- For a linear map `π : V →ₗ[K] W` over a field `K` whose kernel is spanned by a single vector
`v₀`, any `(k + 1)`-form annihilated by `exteriorPower.map (k + 1) π` lies in the range of
`wedgeLeft K V k v₀`. -/
theorem mem_range_wedgeLeft_of_exteriorPower_map_eq_zero {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (π : V →ₗ[K] W) {v₀ : V} (hker : LinearMap.ker π = Submodule.span K {v₀})
    (k : ℕ) (x : ⋀[K]^(k + 1) V) (hx : exteriorPower.map (k + 1) π x = 0) :
    x ∈ LinearMap.range (wedgeLeft K V k v₀) := by
  by_cases hv₀ : v₀ = 0
  · obtain ⟨s, hs⟩ :=
      π.exists_leftInverse_of_injective (by rw [hker, hv₀, Submodule.span_zero_singleton])
    have hcomp : (exteriorPower.map (k + 1) s).comp (exteriorPower.map (k + 1) π) = LinearMap.id :=
      by rw [← exteriorPower.map_comp, hs, exteriorPower.map_id]
    have hx0 : x = 0 := by simpa [hx] using (LinearMap.congr_fun hcomp x).symm
    exact hx0.symm ▸ zero_mem _
  · obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv₀
    let p : V →ₗ[K] V := LinearMap.id - φ.smulRight v₀
    have hπp : π.comp p = π := LinearMap.ext fun v => by
      have h0 : π (v - p v) = 0 := LinearMap.mem_ker.mp <| hker.symm ▸ by
        simpa [p] using
          Submodule.smul_mem _ (φ v) (Submodule.subset_span (Set.mem_singleton_self v₀))
      exact (sub_eq_zero.mp (map_sub π v (p v) ▸ h0)).symm
    have hπ_inj : LinearMap.ker (π.domRestrict (LinearMap.range p)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, ⟨y, rfl⟩⟩ hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker ▸ hv : p y ∈ Submodule.span K {v₀})
      have hφp : φ (p y) = 0 := by simp [p, hφ]
      rw [← hc, map_smul, hφ, smul_eq_mul, mul_one] at hφp
      exact Subtype.ext (show p y = 0 by rw [← hc, hφp, zero_smul])
    obtain ⟨s, hs⟩ := (π.domRestrict (LinearMap.range p)).exists_leftInverse_of_injective hπ_inj
    have hsp : ((LinearMap.range p).subtype.comp s).comp π = p := LinearMap.ext fun v => by
      have h1 := LinearMap.congr_fun hs ⟨p v, ⟨v, rfl⟩⟩
      have h2 : (π.domRestrict (LinearMap.range p)) ⟨p v, ⟨v, rfl⟩⟩ = π v :=
        LinearMap.congr_fun hπp v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h2, Submodule.coe_subtype]
      exact congrArg Subtype.val h1
    have hpx0 : exteriorPower.map (k + 1) p x = 0 := by
      rw [← hsp, exteriorPower.map_comp, LinearMap.comp_apply, hx, map_zero]
    have hid := LinearMap.congr_fun (exteriorPower_map_id_sub_smulRight φ v₀ k) x
    simp only [p, hpx0, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at hid
    exact ⟨contractDual K V k φ x, (sub_eq_zero.mp hid.symm).symm⟩

end DualContraction

end Cslib.ForMathlib.ExteriorPower
