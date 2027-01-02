/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Burst correction for concatenated codes

A disagreement between two outer words forces at least the inner distance
many disagreements in that block. Two candidate transmitted words cannot
both explain a received word if the union of their two burst windows
contains enough positions in fewer blocks than the outer distance.

`Cslib.Code.concatenated_burst_code_parameters` treats the three codes of the source: a
`[15, 11]` GRS outer code over the field with sixteen elements and any binary inner code with
parameters `[4, 4, 1]`, `[7, 4, 3]` or `[8, 4, 4]`. `Cslib.Code.exists_burst_inner_encoder` gives
encoders for the inner codes, the last two from Hamming and extended Hamming generator matrices.

* [R. M. Roth, *Introduction to Coding Theory*, Problems 5.20–5.22, pp. 173–174][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {n b width : ℕ}

private def inBurstWindow (b width start block pos : ℕ) : Prop :=
  start ≤ block * b + pos ∧ block * b + pos < start + width

private instance (b width start block pos : ℕ) :
    Decidable (inBurstWindow b width start block pos) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- In flattened block order, the disagreements between `y` and `x` lie in a
single nonwrapping window of width at most `width`. -/
def agreesOutsideBurstWindow (width : ℕ) (y x : Fin n × Fin b → F) : Prop :=
  ∃ s : ℕ, ∀ (i : Fin n) (j : Fin b),
    ¬(s ≤ i.val * b + j.val ∧ i.val * b + j.val < s + width) → y (i, j) = x (i, j)

omit [Field F] in
/-- Equal words agree outside every burst width, including when the coordinate type is empty. -/
theorem agreesOutsideBurstWindow_refl (width : ℕ) (x : Fin n × Fin b → F) :
    agreesOutsideBurstWindow width x x :=
  ⟨0, fun _ _ _ => rfl⟩

private def potentiallyChangedBlocks (n b width d s t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => d ≤ (univ.filter fun j : Fin b =>
    inBurstWindow b width s i j ∨ inBurstWindow b width t i j).card

private theorem exists_decode_burst_of_card [DecidableEq F] [DecidableEq E]
    (enc : E →ₗ[F] (Fin b → F)) (hinj : Function.Injective enc)
    (C : Submodule E (Fin n → E)) {d D : ℕ}
    (hInner : (d : ℕ∞) ≤ minDist (LinearMap.range enc : Set (Fin b → F)))
    (hOuter : (D : ℕ∞) ≤ minDist (C : Set (Fin n → E)))
    (hWindows : ∀ s t : Fin (n * b), (potentiallyChangedBlocks n b width d s t).card < D) :
    ∃ dec : (Fin n × Fin b → F) → (Fin n × Fin b → F),
      ∀ x ∈ linearConcatCode (fun _ : Fin n => enc) C, ∀ y,
        agreesOutsideBurstWindow width y x → dec y = x := by
  classical
  have hunique (x₁ x₂ : Fin n × Fin b → F)
      (h₁ : x₁ ∈ linearConcatCode (fun _ : Fin n => enc) C)
      (h₂ : x₂ ∈ linearConcatCode (fun _ : Fin n => enc) C) (y : Fin n × Fin b → F)
      (hy₁ : agreesOutsideBurstWindow width y x₁)
      (hy₂ : agreesOutsideBurstWindow width y x₂) : x₁ = x₂ := by
    obtain ⟨c₁, hc₁, rfl⟩ := h₁
    obtain ⟨c₂, hc₂, rfl⟩ := h₂
    have hpos (i : Fin n) (j : Fin b) : i.val * b + j.val < n * b := by
      have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h
      omega
    by_cases hn : n * b = 0
    · exact funext fun ⟨i, j⟩ => (Nat.not_lt_zero _ (hn ▸ hpos i j)).elim
    have hn := Nat.pos_of_ne_zero hn
    have hwindow {x : Fin n × Fin b → F} (h : agreesOutsideBurstWindow width y x) :
        ∃ s : Fin (n * b), ∀ (i : Fin n) (j : Fin b),
          ¬inBurstWindow b width s i j → y (i, j) = x (i, j) := by
      obtain ⟨s, hs⟩ := h
      by_cases hlt : s < n * b
      · exact ⟨⟨s, hlt⟩, hs⟩
      · exact ⟨⟨0, hn⟩, fun i j _ => hs i j (fun h => hlt (h.1.trans_lt (hpos i j)))⟩
    obtain ⟨s, hs⟩ := hwindow hy₁
    obtain ⟨t, ht⟩ := hwindow hy₂
    suffices c₁ = c₂ by rw [this]
    by_contra hne
    have hDist := (le_minDist_iff.mp hOuter) c₁ hc₁ c₂ hc₂ hne
    have hcard : hammingDist c₁ c₂ ≤ (potentiallyChangedBlocks n b width d s t).card := by
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      change i ∈ (univ.filter _)
      simp only [mem_filter, mem_univ, true_and]
      have hBlock := (le_minDist_iff.mp hInner) (enc (c₁ i)) ⟨_, rfl⟩
        (enc (c₂ i)) ⟨_, rfl⟩ (hinj.ne hi)
      have hCover : hammingDist (enc (c₁ i)) (enc (c₂ i)) ≤
          (univ.filter fun j : Fin b =>
            inBurstWindow b width s i j ∨ inBurstWindow b width t i j).card := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_contra hab
        have h := not_or.mp hab
        exact hj ((hs i j h.1).symm.trans (ht i j h.2))
      exact (by exact_mod_cast hBlock : d ≤ _).trans hCover
    exact (not_lt_of_ge (by exact_mod_cast hDist : D ≤ _)) (hcard.trans_lt (hWindows s t))
  let P (y x : Fin n × Fin b → F) :=
    x ∈ linearConcatCode (fun _ : Fin n => enc) C ∧ agreesOutsideBurstWindow width y x
  refine ⟨fun y => if h : ∃ x, P y x then h.choose else 0, ?_⟩
  intro x hx y hy
  have he : ∃ w, P y w := ⟨x, hx, hy⟩
  simp only [dite_eq_left he]
  exact hunique _ _ he.choose_spec.1 hx _ he.choose_spec.2 hy


private def windowLengthInBlock (b width s i : ℕ) : ℕ :=
  min (s + width) (i * b + b) - max s (i * b)

private theorem card_filter_inBurstWindow_le (b width s i : ℕ) :
    (univ.filter fun j : Fin b => inBurstWindow b width s i j).card ≤
      windowLengthInBlock b width s i := by
  let S := univ.filter fun j : Fin b => inBurstWindow b width s i j
  have hWindow {j : Fin b} (hj : j ∈ (S : Set (Fin b))) :
      s ≤ i * b + j.val ∧ i * b + j.val < s + width :=
    (Finset.mem_filter.mp (show j ∈ S from hj)).2
  change S.card ≤ _
  rw [← card_range (windowLengthInBlock b width s i)]
  refine card_le_card_of_injOn (fun j : Fin b => i * b + j.val - max s (i * b)) ?_ ?_
  · intro j hj
    have hj' := hWindow hj
    change i * b + j.val - max s (i * b) ∈ range _
    have h := j.isLt
    rw [mem_range, windowLengthInBlock]
    omega
  · intro j hj k hk he
    have hj' := hWindow hj
    have hk' := hWindow hk
    change i * b + j.val - max s (i * b) = i * b + k.val - max s (i * b) at he
    apply Fin.ext
    omega

private def countPotentialBlocks (n b width d s t : ℕ) : ℕ :=
  (List.finRange n).countP fun (i : Fin n) =>
    decide (d ≤ windowLengthInBlock b width s i + windowLengthInBlock b width t i)

private theorem card_potentiallyChangedBlocks_le (n b width d s t : ℕ) :
    (potentiallyChangedBlocks n b width d s t).card ≤ countPotentialBlocks n b width d s t := by
  have hCount := (List.nodup_finRange n).card_eq_countP
    (P := fun i : Fin n => d ≤ windowLengthInBlock b width s i + windowLengthInBlock b width t i)
  rw [List.toFinset_finRange] at hCount
  rw [countPotentialBlocks, ← hCount]
  apply card_le_card
  intro i hi
  simp only [potentiallyChangedBlocks, mem_filter, mem_univ, true_and] at hi
  simp only [mem_filter, mem_univ, true_and]
  have heq : (univ.filter fun j : Fin b =>
      inBurstWindow b width s i j ∨ inBurstWindow b width t i j) =
      (univ.filter fun j : Fin b => inBurstWindow b width s i j) ∪
      (univ.filter fun j : Fin b => inBurstWindow b width t i j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
  exact hi.trans ((heq ▸ card_union_le _ _).trans
    (Nat.add_le_add (card_filter_inBurstWindow_le b width s i)
      (card_filter_inBurstWindow_le b width t i)))

private def checksBurstWidths (b d width : ℕ) : Bool :=
  (List.finRange (15 * b)).all fun (s : Fin (15 * b)) =>
    (List.finRange (15 * b)).all fun (t : Fin (15 * b)) =>
      decide (countPotentialBlocks 15 b width d s t < 5)

private theorem card_potentiallyChangedBlocks_lt_of_check {b d width : ℕ}
    (h : checksBurstWidths b d width = true) (s t : Fin (15 * b)) :
    (potentiallyChangedBlocks 15 b width d s t).card < 5 := by
  have hs := List.all_eq_true.mp h s (List.mem_finRange s)
  have ht := List.all_eq_true.mp hs t (List.mem_finRange t)
  exact (card_potentiallyChangedBlocks_le 15 b width d s t).trans_lt (of_decide_eq_true ht)

/-- A matrix whose nonzero combinations of rows all have weight at least `d` gives an injective
encoder of a space of dimension `k`. -/
private theorem exists_encoder_of_matrix {F E : Type*} [Field F] [DecidableEq F] [Field E]
    [Algebra F E] {k b d : ℕ} [Module.Finite F E] (hE : Module.finrank F E = k) (hd : 0 < d)
    (A : Matrix (Fin k) (Fin b) F)
    (hA : ∀ u, u ≠ 0 → d ≤ hammingNorm (Matrix.vecMul u A)) :
    ∃ enc : E →ₗ[F] (Fin b → F), Function.Injective enc ∧
      (d : ℕ∞) ≤ minDist (LinearMap.range enc : Set (Fin b → F)) := by
  let e : E ≃ₗ[F] (Fin k → F) := (Module.finBasisOfFinrankEq F E hE).equivFun
  let enc := A.vecMulLinear.comp e.toLinearMap
  have h (z : E) (hz : enc z = 0) : z = 0 := by
    by_contra hne
    have := hA (e z) (by simpa using hne)
    rw [show Matrix.vecMul (e z) A = 0 from hz, hammingNorm_zero] at this
    omega
  refine ⟨enc, (injective_iff_map_eq_zero enc).mpr h, (le_minDist_iff_hammingNorm _).mpr ?_⟩
  rintro _ ⟨z, rfl⟩ hne
  exact Nat.cast_le.mpr (hA (e z) fun h0 => hne (by
    change Matrix.vecMul (e z) A = 0
    rw [h0, Matrix.zero_vecMul]))

/-- Every extension of `GF(2)` of degree four has an injective binary encoder of length 4, 7 or 8
and distance at least 1, 3 or 4. The proof uses the identity matrix and generator matrices of the
`[7, 4, 3]` Hamming and `[8, 4, 4]` extended Hamming codes [Roth2006], Problems 5.20–5.22. -/
theorem exists_burst_inner_encoder {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Module.finrank (ZMod 2) E = 4) {b d : ℕ}
    (h : (b = 4 ∧ d = 1) ∨ (b = 7 ∧ d = 3) ∨ (b = 8 ∧ d = 4)) :
    ∃ enc : E →ₗ[ZMod 2] (Fin b → ZMod 2), Function.Injective enc ∧
      (d : ℕ∞) ≤ minDist (LinearMap.range enc : Set (Fin b → ZMod 2)) := by
  have : Module.Finite (ZMod 2) E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact exists_encoder_of_matrix hE (by decide) 1 (by decide +kernel)
  · exact exists_encoder_of_matrix hE (by decide)
      !![1,0,0,0,0,1,1; 0,1,0,0,1,0,1; 0,0,1,0,1,1,0; 0,0,0,1,1,1,1] (by decide +kernel)
  · exact exists_encoder_of_matrix hE (by decide)
      !![1,0,0,0,0,1,1,1; 0,1,0,0,1,0,1,1; 0,0,1,0,1,1,0,1; 0,0,0,1,1,1,1,0] (by decide +kernel)

/-- Fifteen outer blocks of distance at least five correct the stated burst
widths when inner length and distance satisfy one of the three cases
in [Roth2006], Problems 5.20–5.22. -/
theorem exists_decode_concatenated_burst [DecidableEq F] [DecidableEq E]
    (enc : E →ₗ[F] (Fin b → F)) (hinj : Function.Injective enc)
    (C : Submodule E (Fin 15 → E)) (hOuter : 5 ≤ minDist (C : Set (Fin 15 → E)))
    {d : ℕ} (hInner : (d : ℕ∞) ≤ minDist (LinearMap.range enc : Set (Fin b → F)))
    (hParams : (b = 4 ∧ d = 1 ∧ width = 5) ∨ (b = 7 ∧ d = 3 ∧ width = 11) ∨
      (b = 8 ∧ d = 4 ∧ width = 13)) :
    ∃ dec : (Fin 15 × Fin b → F) → (Fin 15 × Fin b → F),
      ∀ x ∈ linearConcatCode (fun _ : Fin 15 => enc) C, ∀ y,
        agreesOutsideBurstWindow width y x → dec y = x := by
  refine exists_decode_burst_of_card enc hinj C hInner hOuter ?_
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hParams
  · exact card_potentiallyChangedBlocks_lt_of_check (by decide +kernel)
  · exact card_potentiallyChangedBlocks_lt_of_check (by decide +kernel)
  · exact card_potentiallyChangedBlocks_lt_of_check (by decide +kernel)

/-- The concatenated codes of [Roth2006], Problems 5.20–5.22. Take a `[15, 11]` GRS outer code over
the field with sixteen elements and any binary inner code with parameters `[4, 4, ≥ 1]`,
`[7, 4, ≥ 3]` or `[8, 4, ≥ 4]`. The concatenated code has length `15 * b`, dimension 44 and minimum
distance at least `5 * d`, and a decoder corrects every burst of length 5, 11 or 13. -/
theorem concatenated_burst_code_parameters [Algebra (ZMod 2) E]
    (hE : Module.finrank (ZMod 2) E = 4)
    {α v : Fin 15 → E} (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    {b d width : ℕ}
    (hParams : (b = 4 ∧ d = 1 ∧ width = 5) ∨ (b = 7 ∧ d = 3 ∧ width = 11) ∨
      (b = 8 ∧ d = 4 ∧ width = 13))
    {enc : E →ₗ[ZMod 2] (Fin b → ZMod 2)} (hinj : Function.Injective enc)
    (hd : (d : ℕ∞) ≤ minDist (LinearMap.range enc : Set (Fin b → ZMod 2))) :
    let C := linearConcatCode (fun _ : Fin 15 => enc) (generalizedReedSolomon α v 11)
    Module.finrank (ZMod 2) C = 44 ∧
      ((5 * d : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin 15 × Fin b → ZMod 2)) ∧
      ∃ dec : (Fin 15 × Fin b → ZMod 2) → (Fin 15 × Fin b → ZMod 2),
        ∀ x ∈ C, ∀ y, agreesOutsideBurstWindow width y x → dec y = x := by
  classical
  have hOuter : (5 : ℕ∞) ≤ minDist (generalizedReedSolomon α v 11 : Set (Fin 15 → E)) := by
    rw [minDist_generalizedReedSolomon hv]
    exact le_minDist_reedSolomon hα 11
  refine ⟨?_, le_minDist_linearConcatCode hinj hOuter hd,
    exists_decode_concatenated_burst enc hinj _ hOuter hd hParams⟩
  rw [finrank_linearConcatCode fun _ => hinj, hE, finrank_generalizedReedSolomon hv,
    finrank_reedSolomon hα (by simp)]

end Cslib.Code
