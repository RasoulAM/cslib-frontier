/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BinaryAlternantCode
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Worked binary alternant code parameters

In the length-64 example, the ninth-power check takes values in the fixed points
of the eighth-power map, so it contributes at most three binary constraints.
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {E ι : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E] [Fintype ι]

private noncomputable def ninthPowerCheck (α : ι → E) : (ι → ZMod 2) →ₗ[ZMod 2] E :=
  ∑ i : ι, (α i ^ 9) • (Algebra.linearMap (ZMod 2) E).comp (LinearMap.proj i)

omit [Fintype E] in
private theorem ninthPowerCheck_apply (α : ι → E) (c : ι → ZMod 2) :
    ninthPowerCheck α c = ∑ i, algebraMap (ZMod 2) E (c i) * α i ^ 9 := by
  simp only [ninthPowerCheck, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Algebra.linearMap_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem finrank_range_ninthPowerCheck_le (α : ι → E) (hCard : Fintype.card E = 64) :
    Module.finrank (ZMod 2) (LinearMap.range (ninthPowerCheck α)) ≤ 3 := by
  classical
  let σ := (FiniteField.frobeniusAlgHom (ZMod 2) E) ^ 3
  have hσ (x : E) : σ x = x ^ 8 := by
    simp only [σ, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  have hPow (x : E) : x ^ 72 = x ^ 9 := by
    by_cases hx : x = 0
    · simp [hx]
    have h63 := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hCard] at h63
    rw [show 72 = 63 + 9 by decide, pow_add, h63, one_mul]
  let p : E[X] := X ^ 8 - X
  have hp : p ≠ 0 := by
    intro h
    have := congrArg (fun f : E[X] => f.coeff 8) h
    simp [p, coeff_X_pow, coeff_X] at this
  have hRoot (y : LinearMap.range (ninthPowerCheck α)) : (y : E) ∈ p.rootSet E := by
    obtain ⟨c, hc⟩ := y.property
    rw [← hc, mem_rootSet_of_ne hp]
    simp only [p, map_sub, map_pow, aeval_X, sub_eq_zero, ← hσ, ninthPowerCheck_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, σ.commutes, hσ, ← pow_mul, show 9 * 8 = 72 by decide, hPow]
  let toRoots : LinearMap.range (ninthPowerCheck α) → p.rootSet E :=
    fun y => ⟨(y : E), hRoot y⟩
  have hSize := Nat.card_le_card_of_injective toRoots
    (fun _ _ h => Subtype.ext (congrArg (fun z : p.rootSet E => (z : E)) h))
  have hDegree : p.natDegree ≤ 8 := by
    apply (natDegree_sub_le _ _).trans
    simp only [natDegree_X_pow, natDegree_X]
    decide
  have hBound : Nat.card (LinearMap.range (ninthPowerCheck α)) ≤ 8 :=
    hSize.trans ((p.ncard_rootSet_le E).trans hDegree)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hBound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hBound

/-- The singly-extended normalized code in [Roth2006], Example 5.7, has dimension at least
36 and distance at least 12. Its locators are all elements of GF(64), including zero. -/
theorem binary_extended_alternant_length_sixty_four :
    ∃ α : Fin 64 ≃ GaloisField 2 6,
      36 ≤ Module.finrank (ZMod 2) (alternantCode (ZMod 2) α 1 12) ∧
      12 ≤ minDist (alternantCode (ZMod 2) α 1 12 : Set (Fin 64 → ZMod 2)) := by
  let E := GaloisField 2 6
  let : Fintype E := Fintype.ofFinite _
  have hCard : Fintype.card E = 64 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 6 (by decide)]
    rfl
  let α := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨α, ?_, le_minDist_alternantCode α.injective (fun _ => one_ne_zero)⟩
  let C := alternantCode (ZMod 2) α 1 10
  let K := LinearMap.ker (ninthPowerCheck α)
  have hCode : alternantCode (ZMod 2) α 1 12 = C ⊓ K := by
    ext c
    rw [Submodule.mem_inf, show C = alternantCode (ZMod 2) α 1 10 from rfl,
      mem_alternantCode_binary_normalized_iff (by decide),
      mem_alternantCode_binary_normalized_iff (by decide),
      mem_alternantCode_binary_narrow_iff, mem_alternantCode_binary_narrow_iff,
      show K = LinearMap.ker (ninthPowerCheck α) from rfl,
      LinearMap.mem_ker, ninthPowerCheck_apply]
    simp only [Nat.reduceSub, Nat.reduceDiv]
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨⟨hz, fun j => h ⟨j.val, by omega⟩⟩, h ⟨4, by decide⟩⟩
    · rintro ⟨⟨hz, h⟩, h9⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hj : j.val < 4
      · exact h ⟨j.val, hj⟩
      · have hVal : j.val = 4 := by omega
        simpa only [hVal] using h9
  have hC := sub_le_finrank_alternantCode_binary_normalized α 10
  rw [Fintype.card_fin, GaloisField.finrank 2 (by decide : (6 : ℕ) ≠ 0)] at hC
  have hRange := finrank_range_ninthPowerCheck_le α hCard
  have hK := LinearMap.finrank_range_add_finrank_ker (ninthPowerCheck α)
  have hInf := Submodule.finrank_sup_add_finrank_inf_eq C K
  have hSup := (C ⊔ K).finrank_le
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hK hSup
  rw [hCode]
  change 39 ≤ Module.finrank (ZMod 2) C at hC
  change _ + Module.finrank (ZMod 2) K = 64 at hK
  change 36 ≤ Module.finrank (ZMod 2) ↥(C ⊓ K)
  omega

end Cslib.Code
