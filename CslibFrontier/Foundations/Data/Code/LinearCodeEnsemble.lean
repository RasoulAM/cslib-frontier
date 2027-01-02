/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The ensemble of linear codes of a given dimension

Over a finite field `F`, the linear `[n, k]` codes are the row spaces of the `k × n` matrices with
linearly independent rows. Every such code has the same number of generator matrices, namely the
number of ordered bases of `F ^ k` [Roth2006], Problem 2.2 (p. 36). Averaging a quantity over
the codes therefore equals averaging it over the full-rank generator matrices, which is how
Roth averages over random linear codes in §4.3 and §4.7.

## Main definitions

* `Cslib.Code.linearCodes F n k`: the linear `[n, k]` codes over `F`.

## Main results

* `Cslib.Code.mem_linearCodes`: membership is exactly dimension `k`.
* `Cslib.Code.card_filter_linearCodes_containing_mul`: the incidence count of a nonzero word
  among all linear codes of a given dimension.
* `Cslib.Code.sum_linearCodes_nsmul_eq_sum`: the sum over codes, weighted by the number of ordered
  bases of `F ^ k`, is the sum over full-rank generator matrices. Its proof shows that every
  linear `[n, k]` code has that many generator matrices [Roth2006], Problem 2.2.
* `Cslib.Code.sum_linearCodes_mul_le_sum_mul`: averages over linear codes are at most averages
  over all generator matrices, for weights at least as large on rank-deficient matrices as
  anywhere else.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 2.2][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Module Matrix

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- The linear `[n, k]` codes over `F`: the row spaces of the `k × n` matrices whose rows are
linearly independent. -/
noncomputable def linearCodes (n k : ℕ) : Finset (Submodule F (Fin n → F)) :=
  (univ.filter fun G : Matrix (Fin k) (Fin n) F => LinearIndependent F G.row).image
    fun G => LinearMap.range G.vecMulLinear

variable {F} {n k : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- For a code of dimension `k`, a `k × n` matrix generates it exactly when its rows lie in the
code and are linearly independent. -/
private theorem range_vecMulLinear_eq_iff {C : Submodule F (Fin n → F)} (hC : finrank F C = k)
    (G : Matrix (Fin k) (Fin n) F) :
    LinearMap.range G.vecMulLinear = C ↔ (∀ i, G i ∈ C) ∧ LinearIndependent F G.row := by
  rw [range_vecMulLinear]
  constructor
  · rintro h
    refine ⟨fun i => h ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h, hC, Fintype.card_fin]
  · rintro ⟨hmem, hind⟩
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact hmem i
    · rw [finrank_span_eq_card hind, Fintype.card_fin, hC]

omit [DecidableEq F] in
theorem mem_linearCodes {C : Submodule F (Fin n → F)} :
    C ∈ linearCodes F n k ↔ finrank F C = k := by
  classical
  simp only [linearCodes, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨G, hG, rfl⟩
    rw [range_vecMulLinear, finrank_span_eq_card hG, Fintype.card_fin]
  · intro hC
    let b := Module.finBasisOfFinrankEq F C hC
    let G : Matrix (Fin k) (Fin n) F := fun i => (b i : Fin n → F)
    have hG := (range_vecMulLinear_eq_iff hC G).2
      ⟨fun i => (b i).property, b.linearIndependent.map' C.subtype C.ker_subtype⟩
    exact ⟨G, ((range_vecMulLinear_eq_iff hC G).1 hG).2, hG⟩

omit [Fintype F] [DecidableEq F] in
private theorem exists_linearEquiv_apply_eq {x y : Fin n → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : (Fin n → F) ≃ₗ[F] (Fin n → F), e x = y := by
  classical
  have hf : ∃ f : (Fin n → F) →ₗ[F] F, f x ≠ 0 ∧ f y ≠ 0 := by
    by_cases h : ∃ i, x i ≠ 0 ∧ y i ≠ 0
    · obtain ⟨i, hxi, hyi⟩ := h
      exact ⟨LinearMap.proj i, hxi, hyi⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      change x i ≠ 0 at hi
      change y j ≠ 0 at hj
      have hyi : y i = 0 := not_ne_iff.mp fun h' => h ⟨i, hi, h'⟩
      have hxj : x j = 0 := not_ne_iff.mp fun h' => h ⟨j, h', hj⟩
      refine ⟨(LinearMap.proj i : (Fin n → F) →ₗ[F] F) + LinearMap.proj j, ?_, ?_⟩
      · simpa only [LinearMap.add_apply, LinearMap.proj_apply, hxj, add_zero] using hi
      · simpa only [LinearMap.add_apply, LinearMap.proj_apply, hyi, zero_add] using hj
  obtain ⟨f, hfx, hfy⟩ := hf
  let g : (Fin n → F) →ₗ[F] F := (f x)⁻¹ • f
  have hg (z : Fin n → F) : g z = (f x)⁻¹ * f z := rfl
  have hunit : IsUnit (1 + g (y - x)) := by
    have heq : 1 + g (y - x) = (f x)⁻¹ * f y := by
      rw [hg, map_sub, mul_sub, inv_mul_cancel₀ hfx, add_sub_cancel]
    rw [heq]
    exact (mul_ne_zero (inv_ne_zero hfx) hfy).isUnit
  refine ⟨LinearEquiv.dilatransvection hunit, ?_⟩
  rw [LinearEquiv.dilatransvection.apply, hg, inv_mul_cancel₀ hfx, one_smul, add_sub_cancel]

omit [DecidableEq F] in
open Classical in
private theorem card_codes_containing_eq {x y : Fin n → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((linearCodes F n k).filter fun C => x ∈ C).card =
      ((linearCodes F n k).filter fun C => y ∈ C).card := by
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq hx hy
  have hmap (f : (Fin n → F) ≃ₗ[F] (Fin n → F)) (C : Submodule F (Fin n → F)) :
      C ∈ linearCodes F n k → C.map f.toLinearMap ∈ linearCodes F n k := by
    simp only [mem_linearCodes]
    rw [← (Submodule.equivMapOfInjective f.toLinearMap f.injective C).finrank_eq]
    exact id
  have hes : e.symm y = x := (e.symm_apply_eq).2 he.symm
  refine card_bij' (fun C _ => C.map e.toLinearMap) (fun C _ => C.map e.symm.toLinearMap)
    (fun C hC => ?_) (fun C hC => ?_) (fun C _ => ?_) (fun C _ => ?_)
  · obtain ⟨hC, hmem⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨hmap e C hC, (C.mem_map_equiv (e := e)).2 (hes ▸ hmem)⟩
  · obtain ⟨hC, hmem⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨hmap e.symm C hC, (C.mem_map_equiv (e := e.symm)).2 (he.symm ▸ hmem)⟩
  · rw [← Submodule.map_comp, e.symm_comp, Submodule.map_id]
  · rw [← Submodule.map_comp, e.comp_symm, Submodule.map_id]

omit [DecidableEq F] in
open Classical in
/-- The number of linear `[n,k]` codes containing a fixed nonzero word, multiplied by the
number of nonzero ambient words, equals the number of codes times the number of nonzero
words in a code. -/
theorem card_filter_linearCodes_containing_mul {x : Fin n → F} (hx : x ≠ 0) :
    (Fintype.card F ^ n - 1) * ((linearCodes F n k).filter fun C => x ∈ C).card =
      (linearCodes F n k).card * (Fintype.card F ^ k - 1) := by
  let W := (univ : Finset (Fin n → F)).erase 0
  have hW : W.card = Fintype.card F ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← hW]
  refine Finset.card_mul_eq_card_mul (fun y C => y ∈ C) (fun y hy => ?_) (fun C hC => ?_)
  · exact card_codes_containing_eq (ne_of_mem_erase hy) hx
  · change (W.filter fun y => y ∈ C).card = _
    rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, C.zero_mem⟩),
      ← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F), mem_linearCodes.mp hC]

omit [Fintype F] [DecidableEq F] in
/-- A `k × n` matrix with linearly dependent rows maps some nonzero message to zero. -/
theorem exists_ne_zero_vecMul_eq_zero {G : Matrix (Fin k) (Fin n) F}
    (hG : ¬LinearIndependent F G.row) : ∃ u ≠ 0, u ᵥ* G = 0 := by
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hG
  exact ⟨u, fun h => hi (congrFun h i), by rw [vecMul_eq_sum]; exact hu⟩

omit [DecidableEq F] in
/-- There are linear `[n, k]` codes for every `k ≤ n`. -/
theorem linearCodes_nonempty (hk : k ≤ n) : (linearCodes F n k).Nonempty := by
  classical
  refine ⟨_, mem_image.2 ⟨fun i => Pi.single (Fin.castLE hk i) 1, mem_filter.2 ⟨mem_univ _, ?_⟩,
    rfl⟩⟩
  convert (Pi.basisFun F (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hk) using 1
  funext i
  simp [Matrix.row]

omit [DecidableEq F] in
/-- There are no linear `[n, k]` codes for `n < k`. -/
theorem linearCodes_eq_empty (hk : n < k) : linearCodes F n k = ∅ :=
  eq_empty_of_forall_notMem fun C hC => by
    have h := C.finrank_le
    rw [mem_linearCodes.mp hC, finrank_fin_fun] at h
    omega

omit [DecidableEq F] in
open Classical in
/-- **Every linear `[n, k]` code has the same number of generator matrices** [Roth2006],
Problem 2.2 (p. 36): the number of ordered bases of `F ^ k`. -/
private theorem card_filter_range_vecMulLinear_eq {C : Submodule F (Fin n → F)}
    (hC : finrank F C = k) :
    #{G : Matrix (Fin k) (Fin n) F | LinearMap.range G.vecMulLinear = C} =
      #{v : Fin k → Fin k → F | LinearIndependent F v} := by
  classical
  let e : C ≃ₗ[F] (Fin k → F) := LinearEquiv.ofFinrankEq _ _ (by rw [hC, finrank_fin_fun])
  have hmem (G : Matrix (Fin k) (Fin n) F) (hG : G ∈ univ.filter
      fun G : Matrix (Fin k) (Fin n) F => LinearMap.range G.vecMulLinear = C) (i : Fin k) :
      G i ∈ C :=
    ((range_vecMulLinear_eq_iff hC G).1 (mem_filter.1 hG).2).1 i
  refine card_bij (fun G hG i => e ⟨G i, hmem G hG i⟩) (fun G hG => ?_) (fun G hG G' hG' h => ?_)
    fun v hv => ?_
  · have hind := ((range_vecMulLinear_eq_iff hC G).1 (mem_filter.1 hG).2).2
    simp only [mem_filter, mem_univ, true_and]
    exact (LinearIndependent.of_comp C.subtype (by
      convert hind using 1; rfl)).map' e.toLinearMap e.ker
  · funext i
    exact congrArg Subtype.val (e.injective (congrFun h i))
  · refine ⟨fun i => (e.symm (v i) : Fin n → F), ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      refine (range_vecMulLinear_eq_iff hC _).2 ⟨fun i => (e.symm (v i)).property, ?_⟩
      exact ((mem_filter.1 hv).2.map' e.symm.toLinearMap e.symm.ker).map' C.subtype C.ker_subtype
    · funext i
      simp

omit [DecidableEq F] in
open Classical in
/-- **Averaging over linear codes.** The sum of `g` over the linear `[n, k]` codes, each counted
once for every one of its generator matrices, is the sum of `g` over the row spaces of the
full-rank `k × n` matrices. -/
theorem sum_linearCodes_nsmul_eq_sum {M : Type*} [AddCommMonoid M]
    (g : Submodule F (Fin n → F) → M) :
    #{v : Fin k → Fin k → F | LinearIndependent F v} • ∑ C ∈ linearCodes F n k, g C =
      ∑ G ∈ univ.filter (fun G : Matrix (Fin k) (Fin n) F => LinearIndependent F G.row),
        g (LinearMap.range G.vecMulLinear) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun G : Matrix (Fin k) (Fin n) F =>
    LinearMap.range G.vecMulLinear) (t := linearCodes F n k) fun G hG => by
      simp only [linearCodes, mem_image]
      exact ⟨G, hG, rfl⟩, smul_sum]
  refine sum_congr rfl fun C hC => ?_
  have hCk := mem_linearCodes.1 hC
  rw [sum_congr rfl fun G hG => by rw [(mem_filter.1 hG).2], sum_const, filter_filter,
    ← card_filter_range_vecMulLinear_eq hCk]
  congr 2
  ext G
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨((range_vecMulLinear_eq_iff hCk G).1 h).2, h⟩, And.right⟩

omit [DecidableEq F] in
/-- **Averages over linear codes are at most averages over matrices.** Let `f` be a weight on
`k × n` matrices with `f ≤ s` on the full-rank ones and `s ≤ f` on the others, and let `g` be a
weight on codes with `g (rowspace G) ≤ f G` for full-rank `G`. Then the average of `g` over the
linear `[n, k]` codes is at most the average of `f` over all `q ^ (k n)` matrices, stated with
denominators cleared. [Roth2006] passes from random matrices to random codes this way in
Theorem 4.5. -/
theorem sum_linearCodes_mul_le_sum_mul {g : Submodule F (Fin n → F) → ℝ}
    {f : Matrix (Fin k) (Fin n) F → ℝ} {s : ℝ}
    (hg : ∀ G : Matrix (Fin k) (Fin n) F, LinearIndependent F G.row →
      g (LinearMap.range G.vecMulLinear) ≤ f G)
    (hfs : ∀ G : Matrix (Fin k) (Fin n) F, LinearIndependent F G.row → f G ≤ s)
    (hdep : ∀ G : Matrix (Fin k) (Fin n) F, ¬LinearIndependent F G.row → s ≤ f G) :
    (∑ C ∈ linearCodes F n k, g C) * (Fintype.card F : ℝ) ^ (k * n) ≤
      (∑ G, f G) * #(linearCodes F n k) := by
  classical
  set FR := univ.filter fun G : Matrix (Fin k) (Fin n) F => LinearIndependent F G.row
  set c : ℝ := (#(univ.filter fun G : Matrix (Fin k) (Fin n) F =>
    ¬LinearIndependent F G.row) : ℝ)
  set A := ∑ G ∈ FR, f G
  set B := #{v : Fin k → Fin k → F | LinearIndependent F v}
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hsplit : A + c * s ≤ ∑ G, f G := by
    rw [← sum_filter_add_sum_filter_not univ fun G : Matrix (Fin k) (Fin n) F =>
      LinearIndependent F G.row]
    have := card_nsmul_le_sum (univ.filter fun G : Matrix (Fin k) (Fin n) F =>
      ¬LinearIndependent F G.row) f s fun G hG => hdep G (mem_filter.1 hG).2
    rw [nsmul_eq_mul] at this
    linarith
  have htot : (#FR : ℝ) + c = (Fintype.card F : ℝ) ^ (k * n) := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ]
    change ((Fintype.card (Fin k → Fin n → F) : ℕ) : ℝ) = _
    simp [← pow_mul, mul_comm]
  have hA : A ≤ #FR * s := by
    simpa [A] using sum_le_card_nsmul FR f s fun G hG => hfs G (mem_filter.1 hG).2
  have hB : (0 : ℝ) < B := by
    exact_mod_cast card_pos.2 ⟨⇑(Pi.basisFun F (Fin k)),
      mem_filter.2 ⟨mem_univ _, (Pi.basisFun F (Fin k)).linearIndependent⟩⟩
  have hmain : (B : ℝ) * ∑ C ∈ linearCodes F n k, g C ≤ A := by
    rw [← nsmul_eq_mul, sum_linearCodes_nsmul_eq_sum]
    exact sum_le_sum fun G hG => hg G (mem_filter.1 hG).2
  have hcount := sum_linearCodes_nsmul_eq_sum (F := F) (n := n) (k := k) fun _ => (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcount
  have hN : (0 : ℝ) ≤ #(linearCodes F n k) := Nat.cast_nonneg _
  rw [← htot]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsplit hN)
  refine le_of_mul_le_mul_left ?_ hB
  calc (B : ℝ) * ((∑ C ∈ linearCodes F n k, g C) * (#FR + c))
      = (B * ∑ C ∈ linearCodes F n k, g C) * (#FR + c) := by ring
    _ ≤ A * (#FR + c) := mul_le_mul_of_nonneg_right hmain (by positivity)
    _ ≤ #FR * (A + c * s) := by nlinarith [mul_le_mul_of_nonneg_right hA hc]
    _ = B * ((A + c * s) * #(linearCodes F n k)) := by rw [← hcount]; ring

end Cslib.Code
