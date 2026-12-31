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
import CslibFrontier.Foundations.Data.Code.ExtendedGeneralizedReedSolomon
import CslibFrontier.Foundations.Data.Code.GRSShortSyndromes
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder

/-!
# The quaternary concatenated code of length 45

The normalized outer Reed–Solomon code has length nine and dimension seven.
A field of four elements has a length-five extended GRS inner code of
dimension three and distance three.

The final section treats decoding by cases. An error pattern of weight at most four leaves every
inner decision correct, or at most one wrong, or puts exactly two errors in each of two
sub-blocks. Each case has its own recovery from the outer syndrome.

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
a field of size four requires extension degree at least three. By
`exists_orderOf_eq_nine_of_finrank_eq_three`, degree three suffices
[Roth2006], Problem 5.19(1). -/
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

/-- Degree three is attained: every cubic extension of a field of size four, which is a field of
size 64, has an element of order nine [Roth2006], Problem 5.19(1). -/
theorem exists_orderOf_eq_nine_of_finrank_eq_three [Fintype F]
    (hF : Fintype.card F = 4) (hE : Module.finrank F E = 3) : ∃ α : E, orderOf α = 9 := by
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite F
  refine exists_orderOf_eq_of_dvd_natCard_sub_one ?_
  rw [Module.natCard_eq_pow_finrank (K := F), hE, Nat.card_eq_fintype_card, hF]
  decide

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

section DecodingCases

open Finset Matrix

variable {ι κ B E : Type*} [Fintype ι] [Fintype κ] [DecidableEq B] [Field E]

/-- If only sub-block `j` may have two or more errors, then the inner decisions `z` differ from the
transmitted outer word at most at `j`. Subtracting the first syndrome there recovers the word, and
when that syndrome is nonzero the syndrome ratio is the locator of `j`
[Roth2006], Problem 5.19(7). -/
theorem outer_eq_sub_single_of_hammingDist_le_one [DecidableEq ι] {loc : ι → E}
    {inner : E → κ → B} {dec : (κ → B) → E}
    (hInner : ∀ a b, a ≠ b → 3 ≤ hammingDist (inner a) (inner b))
    (hDec : Cslib.BitString.IsNearestDecoder inner dec) {x : ι → E}
    (hx : x ∈ parityCheckCode (grsParityCheck loc 1 2)) {y : ι × κ → B} (j : ι)
    (hy : ∀ i, i ≠ j → hammingDist (inner (x i)) (fun k => y (i, k)) ≤ 1) :
    let z := fun i => dec fun k => y (i, k)
    let S := grsParityCheck loc 1 2 *ᵥ z
    x = z - Pi.single j (S 0) ∧ (S 0 ≠ 0 → S 1 / S 0 = loc j) := by
  intro z S
  have hz : z = x + Pi.single j (z j - x j) := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simpa [h] using hDec.eq_of_hammingDist_le (fun b hb => hInner _ b hb.symm) (hy i h)
  by_cases he : z j - x j = 0
  · have hzx : z = x := by simpa [he] using hz
    have hS : S = 0 := by
      change grsParityCheck loc 1 2 *ᵥ z = 0
      rw [hzx, mem_parityCheckCode.mp hx]
    simp [hS, hzx]
  · have h := grsSyndrome_one_error hx j he
    rw [← hz] at h
    refine ⟨?_, fun _ => h.1⟩
    rw [show S 0 = z j - x j from h.2]
    exact eq_sub_of_add_eq hz.symm

/-- If the sub-blocks `i` and `j` have two errors each and the others have none, then these are
exactly the sub-blocks altered by inner decoding. Erasing both decisions and computing the outer
syndrome recovers the two symbols [Roth2006], Problem 5.19(8). -/
theorem outer_eq_of_two_blocks_hammingDist_eq_two [DecidableEq ι] {loc : ι → E}
    {inner : E → κ → B} {dec : (κ → B) → E}
    (hInner : ∀ a b, a ≠ b → 3 ≤ hammingDist (inner a) (inner b))
    (hDec : Cslib.BitString.IsNearestDecoder inner dec) {x : ι → E}
    (hx : x ∈ parityCheckCode (grsParityCheck loc 1 2)) {y : ι × κ → B} {i j : ι}
    (hij : loc i ≠ loc j) (hi : hammingDist (inner (x i)) (fun k => y (i, k)) = 2)
    (hj : hammingDist (inner (x j)) (fun k => y (j, k)) = 2)
    (hy : ∀ l, l ≠ i → l ≠ j → inner (x l) = fun k => y (l, k)) :
    let z := fun l => dec fun k => y (l, k)
    let S := grsParityCheck loc 1 2 *ᵥ Function.update (Function.update z i 0) j 0
    (∀ l, inner (z l) ≠ (fun k => y (l, k)) ↔ l = i ∨ l = j) ∧
      x = Function.update (Function.update z i ((S 1 - loc j * S 0) / (loc j - loc i))) j
        ((S 1 - loc i * S 0) / (loc i - loc j)) := by
  intro z S
  have hz (l : ι) (hli : l ≠ i) (hlj : l ≠ j) : z l = x l :=
    hDec.eq_of_hammingDist_le (t := 1) (fun b hb => hInner _ b hb.symm) (by simp [hy l hli hlj])
  have hbad (l : ι) (h : hammingDist (inner (x l)) (fun k => y (l, k)) = 2) :
      inner (z l) ≠ fun k => y (l, k) := by
    intro h0
    rw [← h0] at h
    by_cases hxz : x l = z l
    · simp [hxz] at h
    · have := hInner _ _ hxz
      omega
  have hu : Function.update (Function.update z i 0) j 0 =
      Function.update (Function.update x i 0) j 0 := by
    funext l
    by_cases hlj : l = j
    · simp [hlj]
    · by_cases hli : l = i
      · subst l
        simp [hlj]
      · simp [hli, hlj, hz]
  have h := grsSyndrome_two_erasures hx hij
  rw [← hu] at h
  refine ⟨fun l => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_contra! hl
    exact h (by rw [hz l hl.1 hl.2, hy l hl.1 hl.2])
  · rintro (rfl | rfl)
    exacts [hbad _ hi, hbad _ hj]
  · funext l
    by_cases hlj : l = j
    · subst l
      simpa using h.2.symm
    · by_cases hli : l = i
      · subst l
        simpa [hlj] using h.1.symm
      · simp [hli, hlj, hz]

omit [Field E] in
/-- With at most four errors, either every sub-block has at most one error, or all but one do, or
two sub-blocks have exactly two errors each and the others have none. These are the cases of
[Roth2006], Problem 5.19(6–8). In the first, inner decoding alone is correct, by
`Cslib.BitString.IsNearestDecoder.eq_of_hammingDist_le`. The second case includes the first
when there is at least one sub-block. -/
theorem blockErrors_cases_of_hammingDist_le_four {inner : E → κ → B} {x : ι → E} {y : ι × κ → B}
    (hy : hammingDist (concat inner x) y ≤ 4) :
    (∀ i, hammingDist (inner (x i)) (fun k => y (i, k)) ≤ 1) ∨
    (∃ j, ∀ i, i ≠ j → hammingDist (inner (x i)) (fun k => y (i, k)) ≤ 1) ∨
    ∃ i j, i ≠ j ∧ hammingDist (inner (x i)) (fun k => y (i, k)) = 2 ∧
      hammingDist (inner (x j)) (fun k => y (j, k)) = 2 ∧
      ∀ l, l ≠ i → l ≠ j → inner (x l) = fun k => y (l, k) := by
  classical
  have hs : ∑ i, hammingDist (inner (x i)) (fun k => y (i, k)) ≤ 4 :=
    (hammingDist_concat id (fun i => inner (x i)) (Function.curry y)).symm.trans_le hy
  by_cases h : ∀ i, hammingDist (inner (x i)) (fun k => y (i, k)) ≤ 1
  · exact .inl h
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine .inr ?_
  by_cases h : ∀ l, l ≠ i → hammingDist (inner (x l)) (fun k => y (l, k)) ≤ 1
  · exact .inl ⟨i, h⟩
  push Not at h
  obtain ⟨j, hji, hj⟩ := h
  have h2 := sum_le_univ_sum_of_nonneg (s := {i, j})
    (f := fun i => hammingDist (inner (x i)) (fun k => y (i, k))) fun _ => Nat.zero_le _
  rw [sum_pair hji.symm] at h2
  refine .inr ⟨i, j, hji.symm, by omega, by omega, fun l hli hlj => ?_⟩
  have h3 := sum_le_univ_sum_of_nonneg (s := {l, i, j})
    (f := fun i => hammingDist (inner (x i)) (fun k => y (i, k))) fun _ => Nat.zero_le _
  rw [sum_insert (by simp [hli, hlj]), sum_pair hji.symm] at h3
  exact hammingDist_eq_zero.mp (by omega)

/-- Decoding any pattern of at most four errors by cases. The inner decisions `z` and their outer
syndrome `S` give the transmitted outer word in one of three ways: unchanged, corrected in the one
sub-block named by the syndrome ratio, or with the only two sub-blocks altered by inner decoding
erased and recomputed. By `outer_eq_of_hammingDist_le_four`, a receiver that forms these candidates
can recognize the right one [Roth2006], Problem 5.19(6–9). -/
theorem outer_eq_or_of_hammingDist_le_four [DecidableEq ι] {loc : ι → E}
    (hloc : Function.Injective loc) {inner : E → κ → B} {dec : (κ → B) → E}
    (hInner : ∀ a b, a ≠ b → 3 ≤ hammingDist (inner a) (inner b))
    (hDec : Cslib.BitString.IsNearestDecoder inner dec) {x : ι → E}
    (hx : x ∈ parityCheckCode (grsParityCheck loc 1 2)) {y : ι × κ → B}
    (hy : hammingDist (concat inner x) y ≤ 4) :
    let z := fun l => dec fun k => y (l, k)
    let S := grsParityCheck loc 1 2 *ᵥ z
    x = z ∨ (∃ j, S 0 ≠ 0 ∧ S 1 / S 0 = loc j ∧ x = z - Pi.single j (S 0)) ∨
      ∃ i j, i ≠ j ∧ (∀ l, inner (z l) ≠ (fun k => y (l, k)) ↔ l = i ∨ l = j) ∧
        let T := grsParityCheck loc 1 2 *ᵥ Function.update (Function.update z i 0) j 0
        x = Function.update (Function.update z i ((T 1 - loc j * T 0) / (loc j - loc i))) j
          ((T 1 - loc i * T 0) / (loc i - loc j)) := by
  intro z S
  rcases blockErrors_cases_of_hammingDist_le_four hy with h | ⟨j, h⟩ | ⟨i, j, hij, hi, hj, h⟩
  · exact .inl (funext fun i =>
      (hDec.eq_of_hammingDist_le (fun b hb => hInner _ b hb.symm) (h i)).symm)
  · have hj := outer_eq_sub_single_of_hammingDist_le_one hInner hDec hx j h
    by_cases hS : S 0 = 0
    · exact .inl (hj.1.trans (by simp [z, S, hS]))
    · exact .inr (.inl ⟨j, hS, hj.2 hS, hj.1⟩)
  · exact .inr (.inr ⟨i, j, hij,
      outer_eq_of_two_blocks_hammingDist_eq_two hInner hDec hx (hloc.ne hij) hi hj h⟩)

omit [Field E] in
/-- A candidate that passes a distance test is the transmitted word. With outer distance at least
three, an outer codeword whose encoding is within distance four of the received word is the
transmitted one, so the receiver can tell which recovery applies. The numbers are those of the
exercise. The general bound on the distance is `le_minDist_image_concat`
[Roth2006], Problem 5.19(9). -/
theorem outer_eq_of_hammingDist_le_four [DecidableEq E] {C : Set (ι → E)} (hC : 3 ≤ minDist C)
    {inner : E → κ → B} (hInner : ∀ a b, a ≠ b → 3 ≤ hammingDist (inner a) (inner b))
    {x c : ι → E} (hx : x ∈ C) (hc : c ∈ C) {y : ι × κ → B}
    (hxy : hammingDist (concat inner x) y ≤ 4) (hcy : hammingDist (concat inner c) y ≤ 4) :
    c = x := by
  by_contra hne
  have hd : 3 ≤ hammingDist c x := by exact_mod_cast le_minDist_iff.mp hC c hc x hx hne
  have h := mul_hammingDist_le_hammingDist_concat hInner c x
  have ht := hammingDist_triangle_right (concat inner c) (concat inner x) y
  omega

end DecodingCases

end Cslib.Code
