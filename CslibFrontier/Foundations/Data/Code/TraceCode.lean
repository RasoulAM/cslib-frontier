/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
public import Mathlib.RingTheory.Trace.Defs
import CslibFrontier.Foundations.Data.Code.Duality
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import Mathlib.RingTheory.Trace.Basic

/-!
# Trace codes and Delsarte's theorem

For a field extension `E / F` and a code `C` over `E`, the trace code `T(C)` consists of the words
`(Tr z_1, …, Tr z_N)` for `z ∈ C` [Roth2006], Problem 5.27. Delsarte's theorem identifies the dual
of the subfield subcode `C ∩ F^N` with `T(C^⊥)` (Problem 5.27(3)); applied to alternant codes, the
dual of an alternant code is the trace code of a GRS code (Problem 5.27(4)).

## Main definitions

* `Cslib.Code.traceCode`: the trace code `T(C)`.

## Main results

* `Cslib.Code.orthogonal_subfieldSubcode`: Delsarte's theorem, `(C ∩ F^N)^⊥ = T(C^⊥)`.
* `Cslib.Code.orthogonal_alternantCode`: the dual of an alternant code is a trace code of a GRS
  code.
* `Cslib.Code.orthogonal_alternantCode_comp`: deleting coordinates of an alternant code punctures
  its dual.
* `Cslib.Code.orthogonal_alternantCode_narrow_eq_shortenLinear`: the dual of a narrow-sense
  primitive alternant code is a shortened dual of the extended code.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]

variable (F) in
/-- The **trace code** `T(C) = {(Tr z_i)_i : z ∈ C}` over `F` of a code `C` over `E`
[Roth2006], Problem 5.27, pp. 174–175. It is linear over `F` (Problem 5.27(2)) by construction.
For an infinite or inseparable extension the trace is `0` and the trace code is `⊥`. -/
noncomputable def traceCode (C : Submodule E (ι → E)) : Submodule F (ι → F) :=
  (C.restrictScalars F).map (LinearMap.compLeft (Algebra.trace F E) ι)

omit [Fintype ι] in
/-- Membership in the trace code. -/
theorem mem_traceCode {C : Submodule E (ι → E)} {x : ι → F} :
    x ∈ traceCode F C ↔ ∃ z ∈ C, (fun i => Algebra.trace F E (z i)) = x := by
  simp only [traceCode, Submodule.mem_map, Submodule.restrictScalars_mem]
  rfl

/-- The dot product of a trace word with a word over `F` is the trace of the dot product over
`E`. -/
private theorem dotProduct_trace (x : ι → F) (z : ι → E) :
    (fun i => Algebra.trace F E (z i)) ⬝ᵥ x =
      Algebra.trace F E (z ⬝ᵥ fun i => algebraMap F E (x i)) := by
  simp only [dotProduct, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (z i), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- **Delsarte's theorem** [Roth2006], Problem 5.27(3). For a finite separable extension `E / F`,
the dual of the subfield subcode `C ∩ F^N` is the trace code of the dual of `C`. One inclusion is
`c · T(z) = T(c · z) = 0`. For the other, if `y` is orthogonal to `T(C^⊥)` and `z ∈ C^⊥`, then
`Tr(l (y · z)) = T(l z) · y = 0` for every `l ∈ E`, so `y · z = 0` because the trace form is
nondegenerate; hence `y ∈ (C^⊥)^⊥ = C`. -/
theorem orthogonal_subfieldSubcode [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (C : Submodule E (ι → E)) :
    Cslib.BitString.orthogonal (subfieldSubcode F C) =
      traceCode F (Cslib.BitString.orthogonal C) := by
  refine le_antisymm ?_ ?_
  · rw [← Cslib.BitString.orthogonal_orthogonal (traceCode F _)]
    refine fun y hy => Cslib.BitString.mem_orthogonal.2 fun t ht =>
      Cslib.BitString.mem_orthogonal.1 hy t ?_
    rw [mem_subfieldSubcode, ← Cslib.BitString.orthogonal_orthogonal C]
    refine Cslib.BitString.mem_orthogonal.2 fun z hz => ?_
    refine (traceForm_nondegenerate F E).1 _ fun l => ?_
    have hlz : l • z ∈ Cslib.BitString.orthogonal C := Submodule.smul_mem _ l hz
    have h := Cslib.BitString.mem_orthogonal.1 ht _ (mem_traceCode.2 ⟨l • z, hlz, rfl⟩)
    rw [dotProduct_trace, smul_dotProduct, smul_eq_mul] at h
    rw [Algebra.traceForm_apply, mul_comm]
    exact h
  · rintro _ hy
    obtain ⟨z, hz, rfl⟩ := mem_traceCode.1 hy
    refine Cslib.BitString.mem_orthogonal.2 fun x hx => ?_
    rw [dotProduct_comm, dotProduct_trace, dotProduct_comm,
      Cslib.BitString.mem_orthogonal.1 hz _ (mem_subfieldSubcode.1 hx), map_zero]

/-- **Dual of an alternant code** [Roth2006], Problem 5.27(4). The dual of the alternant code with
locators `α`, multipliers `v` and designed distance `D` is the trace code of the GRS code
`{(v_j u(α_j))_j : deg u < D - 1}`. -/
theorem orthogonal_alternantCode [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (α v : ι → E) (D : ℕ) :
    Cslib.BitString.orthogonal (alternantCode F α v D) =
      traceCode F (generalizedReedSolomon α v (D - 1)) := by
  rw [alternantCode, orthogonal_subfieldSubcode, orthogonal_parityCheckCode,
    range_transpose_grsParityCheck]

/-- Restricting the locators and multipliers of an alternant code along `emb` punctures its dual
along `emb`. For all locators but `0` and multipliers `1`, the dual of a normalized primitive
alternant code is the dual of the singly-extended one punctured at the locator `0` [Roth2006],
Notes to Chapter 5, p. 181. -/
theorem orthogonal_alternantCode_comp {κ : Type*} [Fintype κ] (α v : ι → E) (D : ℕ)
    (emb : κ ↪ ι) :
    Cslib.BitString.orthogonal (alternantCode F (α ∘ emb) (v ∘ emb) D) =
      punctureLinear (Cslib.BitString.orthogonal (alternantCode F α v D)) emb := by
  rw [alternantCode_comp, orthogonal_shortenLinear]

/-- The dual of a narrow-sense primitive alternant code is the dual of the singly-extended
normalized code of designed distance `D + 1`, shortened at the locator `0` [Roth2006], Notes to
Chapter 5, p. 181. A dual word `Tr(β u(β))` extends by `0`. Conversely, if `Tr(u(0)) = 0` then
`Tr(u(β)) = Tr(β w(β))` for `u = X w + u(0)`. -/
theorem orthogonal_alternantCode_narrow_eq_shortenLinear [Fintype E]
    [DecidableEq E] (D : ℕ) :
    Cslib.BitString.orthogonal
        (alternantCode F (Subtype.val : {β : E // β ≠ 0} → E) Subtype.val D) =
      shortenLinear (Cslib.BitString.orthogonal (alternantCode F (id : E → E) 1 (D + 1)))
        (Function.Embedding.subtype (· ≠ 0)) := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have := Fintype.ofFinite F
  ext c
  simp only [orthogonal_alternantCode, mem_traceCode, mem_shortenLinear,
    mem_generalizedReedSolomon, mem_reedSolomon, Nat.add_sub_cancel]
  constructor
  · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨X * u, ?_, rfl⟩, rfl⟩, funext fun β => ?_⟩
    · rcases eq_or_ne u 0 with rfl | hu0
      · rw [mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
      rw [← natDegree_lt_iff_degree_lt hu0] at hu
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero X_ne_zero hu0), natDegree_X_mul hu0]
      omega
    · by_cases hβ : β = 0
      · subst hβ
        rw [extend_of_notMem _ _ fun j => j.property]
        simp
      · refine Eq.trans ?_ (extend_emb (Function.Embedding.subtype (· ≠ (0 : E))) _ ⟨β, hβ⟩).symm
        simp
  · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩
    have h0 := congrFun h 0
    rw [extend_of_notMem _ _ fun j => j.property] at h0
    refine ⟨_, ⟨_, ⟨u.divX, ?_, rfl⟩, rfl⟩, funext fun β => ?_⟩
    · rcases eq_or_ne u.divX 0 with h0 | h0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      have hu0 : u ≠ 0 := fun h => h0 (by rw [h, divX_zero])
      rw [← natDegree_lt_iff_degree_lt hu0] at hu
      rw [← natDegree_lt_iff_degree_lt h0, natDegree_divX_eq_natDegree_tsub_one]
      have : u.natDegree ≠ 0 := fun h => h0 (divX_eq_zero_iff.2 (eq_C_of_natDegree_eq_zero h))
      omega
    · have hβ := congrFun h β.val
      rw [show extend (Function.Embedding.subtype (· ≠ (0 : E))) c β.val = c β from
        extend_emb _ _ β] at hβ
      rw [← hβ]
      have he : u.eval β.val = β.val * u.divX.eval β.val + u.eval 0 := by
        conv_lhs => rw [← divX_mul_X_add u]
        simp [mul_comm, coeff_zero_eq_eval_zero]
      simp only [Pi.one_apply, one_mul, id] at h0 ⊢
      rw [he, map_add, h0, add_zero]

/-- If exactly one column multiplier has nonzero trace, the dual alternant
code contains a word of weight one. It is the trace of the GRS word from the
constant polynomial one [Roth2006], Notes to Chapter 5, p. 181. -/
theorem exists_hammingNorm_one_mem_orthogonal_alternantCode
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [DecidableEq F]
    (α v : ι → E) {D : ℕ} (hD : 2 ≤ D) (j : ι) (hj : Algebra.trace F E (v j) ≠ 0)
    (hv : ∀ i, i ≠ j → Algebra.trace F E (v i) = 0) :
    ∃ x ∈ Cslib.BitString.orthogonal (alternantCode F α v D), hammingNorm x = 1 := by
  classical
  refine ⟨fun i => Algebra.trace F E (v i), ?_, ?_⟩
  · rw [orthogonal_alternantCode, mem_traceCode]
    refine ⟨v, mem_generalizedReedSolomon.mpr ⟨1, ?_, ?_⟩, rfl⟩
    · refine mem_reedSolomon.mpr ⟨1, ?_, funext fun _ => Polynomial.eval_one⟩
      rw [Polynomial.degree_one]
      exact_mod_cast (by omega : 0 < D - 1)
    · exact funext fun i => mul_one (v i)
  · rw [hammingNorm, show (Finset.univ.filter fun i => Algebra.trace F E (v i) ≠ 0) =
        {j} from by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by by_contra hi; exact h (hv i hi), fun h => h.symm ▸ hj⟩,
      Finset.card_singleton]

end Cslib.Code
