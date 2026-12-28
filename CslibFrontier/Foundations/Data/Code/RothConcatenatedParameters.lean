/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Foundations.Data.Code.GeneralizedMinimumDistance
import CslibFrontier.Foundations.Data.Code.WeightedChecks
import CslibFrontier.Foundations.Data.Code.ExtendedGeneralizedReedSolomon

/-!
# The quaternary concatenated code of length 45

The normalized outer Reed–Solomon code has length nine and dimension seven.
A field of four elements has a length-five extended GRS inner code of
dimension three and distance three.

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.19, p. 173][Roth2006]
-/

public section

namespace Cslib.Code

variable {F E : Type*} [Field F] [Field E] [Algebra F E]


/-- With a narrow-sense Reed–Solomon outer code of positive dimension and a
full-space inner code, each positive multiple of the outer length through
the full concatenated length occurs as a weight [Roth2006], Problem 5.18. -/
theorem exists_hammingNorm_reedSolomon_concat_eq {n b k t : ℕ} [DecidableEq F]
    (α : Fin n → E) (hk : 0 < k) (enc : E ≃ₗ[F] (Fin b → F)) (ht : t ≤ b) :
    ∃ w ∈ linearConcatCode (fun _ : Fin n => enc.toLinearMap) (reedSolomon α k),
      hammingNorm w = n * t := by
  have hOne : (1 : Fin n → E) ∈ reedSolomon α k := by
    refine mem_reedSolomon.mpr ⟨1, ?_, funext fun _ => Polynomial.eval_one⟩
    rw [Polynomial.degree_one]
    exact_mod_cast hk
  simpa only [Fintype.card_fin] using
    exists_hammingNorm_linearConcatCode_eq enc hOne (by simpa only [Fintype.card_fin] using ht)

/-- A normalized outer Reed–Solomon code of length nine over an extension of
a field of size four requires extension degree at least three. The construction
`exists_orderOf_nine_galoisField` attains that degree over GF(64). -/
theorem three_le_finrank_of_orderOf_eq_nine [Fintype F] [Finite E]
    (hF : Fintype.card F = 4) {α : E} (hα : orderOf α = 9) :
    3 ≤ Module.finrank F E := by
  let := Fintype.ofFinite E
  have hpow : α ^ 9 = 1 := hα ▸ pow_orderOf_eq_one α
  have ha : α ≠ 0 := fun h => zero_ne_one
    (by simpa only [h, zero_pow (by decide : 9 ≠ 0)] using hpow)
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ ha)
  rw [hα, Module.card_eq_pow_finrank (K := F), hF] at hd
  have hp : 0 < Module.finrank F E := Module.finrank_pos
  by_contra! hlt
  have h : Module.finrank F E = 1 ∨ Module.finrank F E = 2 := by omega
  rcases h with h | h <;> rw [h] at hd <;> exact (by decide : ¬ 9 ∣ 4 ^ _ - 1) hd

/-- A length-five distance-three inner code over a field of size four can be
chosen as the extended GRS code with every finite locator and infinity.
The resulting concatenation has dimension 21 and distance at least 9
[Roth2006], Problem 5.19(2–5). -/
theorem exists_roth_quaternary_concatenation [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (hE : Module.finrank F E = 3)
    {α : E} (hα : orderOf α = 9) :
    ∃ enc : E →ₗ[F] (Option (Fin 4) → F), Function.Injective enc ∧
      minDist (LinearMap.range enc : Set (Option (Fin 4) → F)) = 3 ∧
      Module.finrank F (linearConcatCode (fun _ => enc) (bchCode E 9 α 0 3)) = 21 ∧
      9 ≤ minDist (linearConcatCode (fun _ => enc) (bchCode E 9 α 0 3) :
        Set (Fin 9 × Option (Fin 4) → F)) := by
  classical
  let : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by
    rw [hE]
    decide)
  let loc : Fin 4 ≃ F := Fintype.equivOfCardEq ((Fintype.card_fin 4).trans hF.symm)
  let H := grsParityCheckAtInfinity loc (1 : Option (Fin 4) → F) 2
  let inner := parityCheckCode H
  have hInner : Module.finrank F inner = 3 :=
    finrank_parityCheckCode_grsParityCheckAtInfinity loc.injective
      (fun _ => one_ne_zero) (by decide)
  have hdInner : minDist (inner : Set (Option (Fin 4) → F)) = 3 :=
    minDist_parityCheckCode_grsParityCheckAtInfinity loc.injective
      (fun _ => one_ne_zero) (by decide)
  let e : E ≃ₗ[F] inner := LinearEquiv.ofFinrankEq _ _ (hE.trans hInner.symm)
  let enc := inner.subtype.comp e.toLinearMap
  have hinj : Function.Injective enc := inner.subtype_injective.comp e.injective
  have hrange : LinearMap.range enc = inner := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective,
      Submodule.map_top, Submodule.range_subtype]
  have hOuter := finrank_minDist_bchCode_self hα 0 (δ := 3) (by decide) (by decide)
  refine ⟨enc, hinj, hrange ▸ hdInner, ?_, ?_⟩
  · rw [finrank_linearConcatCode (fun _ => hinj), hE, hOuter.1]
  · have hD : (3 : ℕ∞) ≤ minDist (bchCode E 9 α 0 3 : Set (Fin 9 → E)) :=
      hOuter.2.ge
    change ((3 * 3 : ℕ) : ℕ∞) ≤
      minDist (concat enc '' (bchCode E 9 α 0 3 : Set (Fin 9 → E)))
    refine le_minDist_image_concat hD fun a b hab => ?_
    have h := (le_minDist_iff.mp hdInner.ge) (enc a) (e a).property (enc b)
      (e b).property (hinj.ne hab)
    exact_mod_cast h


omit [Field F] [Algebra F E] in
open scoped Classical in
/-- With the normalized outer distance-three checks and a distance-three
inner encoding, nearest inner decoding followed by the two GMD thresholds
corrects every four-symbol error pattern [Roth2006], Problem 5.19. -/
theorem gmdDecode_normalized_roth_concatenation_eq [DecidableEq F] [DecidableEq E]
    {loc : Fin 9 → E} (hloc : Function.Injective loc) (hne : ∀ i, loc i ≠ 0)
    (inner : E → Option (Fin 4) → F) (dec : (Option (Fin 4) → F) → E)
    (hInner : ∀ a b, a ≠ b → 3 ≤ hammingDist (inner a) (inner b))
    (hDec : Cslib.BitString.IsNearestDecoder inner dec) {x : Fin 9 → E}
    (hx : x ∈ parityCheckCode (grsParityCheck loc 1 2)) {y : Fin 9 × Option (Fin 4) → F}
    (hy : hammingDist (concat inner x) y ≤ 4) :
    gmdDecode inner dec (parityCheckCode (grsParityCheck loc 1 2))
        (BerlekampMasseyBCHForney.erasureBMDecode loc 0 2) 3 3 y = some x := by
  refine gmdDecode_eq hInner hDec ?_ hx (by omega)
  intro erased received sent hsent hbudget
  have h := grs_erasureBMDecode_eq hne hloc
    (fun _ => one_ne_zero) hsent (w := received) (E := erased) (by omega)
  change BerlekampMasseyBCHForney.erasureBMDecode loc 0 2 erased
    (received * (1 : Fin 9 → E)) / (1 : Fin 9 → E) = sent at h
  simpa only [mul_one, div_one] using h

end Cslib.Code
