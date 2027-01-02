/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Erasure
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Event
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Memoryless erasures and linear-code weights
-/

public section

namespace Cslib.Code

open scoped unitInterval
open Finset Cslib.Probability

variable {ι A : Type*} [Fintype ι] [Finite A]

/-- The event that every coordinate in a given set is erased has probability
given by the corresponding power of the erasure probability. -/
theorem erasureChannel_toOuterMeasure_all_erased
    (η : I) (x : ι → A) (S : Finset ι) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | ∀ i ∈ S, y i = none}).toReal = (1 - η.val) ^ S.card := by
  classical
  have hpi := PMF.toOuterMeasure_pi_forall (erasureChannel η ∘ x)
    (fun i => {z | i ∈ S → z = none})
  simp only [Set.mem_ofPred_eq] at hpi
  rw [hpi, ENNReal.toReal_prod]
  have hp (i : ι) :
      (((erasureChannel η ∘ x) i).toOuterMeasure {z | i ∈ S → z = none}).toReal =
        if i ∈ S then 1 - η.val else 1 := by
    by_cases hi : i ∈ S
    · simp only [hi, true_implies, ite_true, Function.comp_apply]
      exact (congrArg ENNReal.toReal (PMF.toOuterMeasure_apply_singleton _ _)).trans
        (erasureChannel_apply_toReal η (x i) none)
    · have hu : (erasureChannel η (x i)).toOuterMeasure Set.univ = 1 :=
        (_root_.PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
      simp only [hi, false_implies, Set.ofPred_true, ite_false, Function.comp_apply, hu,
        ENNReal.toReal_one]
  rw [prod_congr rfl fun i _ => hp i,
    ← prod_filter (s := univ) (fun i => i ∈ S) (fun _ => 1 - η.val),
    prod_const, filter_mem_eq_inter, univ_inter]

/-- A codeword is compatible with an erasure-channel observation when it
agrees at every coordinate that survived. -/
def erasureAgrees (x : ι → A) (y : ι → Option A) : Prop :=
  ∀ i a, y i = some a → x i = a

omit [Fintype ι] [Finite A] in
/-- Compatibility is agreement at all visible positions. -/
theorem erasureAgrees_iff {x : ι → A} {y : ι → Option A} :
    erasureAgrees x y ↔ ∀ i a, y i = some a → x i = a :=
  Iff.rfl

omit [Fintype ι] [Finite A] in
/-- Decode a unique compatible codeword. A missing or ambiguous match returns
an erasure. -/
noncomputable def uniqueErasureDecode (C : Set (ι → A)) (y : ι → Option A) : Option C :=
  open Classical in
  if h : ∃! c : C, erasureAgrees c.val y then some h.exists.choose else none

omit [Fintype ι] [Finite A] in
/-- The erasure decoder fails exactly when there is no unique match. -/
theorem uniqueErasureDecode_eq_none_iff (C : Set (ι → A)) (y : ι → Option A) :
    uniqueErasureDecode C y = none ↔ ¬ ∃! c : C, erasureAgrees c.val y := by
  classical
  unfold uniqueErasureDecode
  by_cases h : ∃! c : C, erasureAgrees c.val y <;> simp [h]

omit [Fintype ι] [Finite A] in
/-- On a compatible observation the decoder either returns the transmitted word or fails. -/
theorem uniqueErasureDecode_ne_some_iff_eq_none_of_agrees
    (C : Set (ι → A)) (c : C) (y : ι → Option A) (hc : erasureAgrees c.val y) :
    uniqueErasureDecode C y ≠ some c ↔ uniqueErasureDecode C y = none := by
  classical
  unfold uniqueErasureDecode
  split_ifs with h
  · have heq : c = h.exists.choose := h.unique hc h.exists.choose_spec
    simp [heq]
  · simp

/-- A supported observation always agrees with its transmitted word. -/
theorem erasureAgrees_of_mem_support (η : I) {x : ι → A} {y : ι → Option A}
    (hy : y ∈ (PMF.pi (erasureChannel η ∘ x)).support) : erasureAgrees x y := by
  intro i a h
  have hi := (PMF.mem_support_pi_iff _ _).mp hy i
  rw [Function.comp_apply, erasureChannel, _root_.PMF.mem_support_map_iff] at hi
  obtain ⟨b, _, hb⟩ := hi
  cases b <;> simp_all

/-- If only zeros and erasures are visible, every nonzero input symbol has
been erased, and conversely. The probability is p to the word's Hamming weight. -/
theorem erasureChannel_toOuterMeasure_zero_or_none [Zero A] [DecidableEq A]
    (η : I) (x : ι → A) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | ∀ i, y i = none ∨ y i = some 0}).toReal = (1 - η.val) ^ hammingNorm x := by
  classical
  rw [hammingNorm, ← erasureChannel_toOuterMeasure_all_erased η x (univ.filter fun i => x i ≠ 0)]
  congr 1
  refine PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
  have ha := erasureAgrees_iff.mp (erasureAgrees_of_mem_support η hy)
  constructor
  · intro h i hi
    rcases h i with hn | h0
    · exact hn
    · exact ((mem_filter.mp hi).2 (ha i 0 h0)).elim
  · intro h i
    cases hi : y i with
    | none => exact Or.inl rfl
    | some a =>
      have hx : x i = 0 := by
        by_contra hne
        exact Option.some_ne_none _ (hi.symm.trans (h i (mem_filter.mpr ⟨mem_univ _, hne⟩)))
      exact Or.inr (congrArg some ((ha i a hi).symm.trans hx))

/-- For a uniformly sampled codeword, the probability of seeing only zeros
and erasures is the ordinary weight enumerator evaluated at the erasure
probability and divided by the code size, [Roth2006], Problem 4.21(2), p. 126. -/
theorem erasureChannel_uniform_codeword_zero_or_none {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (η : I) (C : Submodule F (ι → F)) [Fintype C] :
    (((PMF.uniformOfFintype C).bind fun c : C =>
      PMF.pi (erasureChannel η ∘ (c : ι → F))).toOuterMeasure
      {y | ∀ i, y i = none ∨ y i = some 0}).toReal =
      (∑ c : C, (1 - η.val) ^ hammingNorm (c : ι → F)) /
        (Fintype.card F : ℝ) ^ Module.finrank F C := by
  rw [PMF.toOuterMeasure_bind_toReal]
  simp only [erasureChannel_toOuterMeasure_zero_or_none, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, Module.card_eq_pow_finrank (K := F) (V := C), Nat.cast_pow,
    ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  rw [← mul_sum, div_eq_mul_inv, mul_comm]

variable {F : Type*} [Field F]

omit [Fintype ι] in
/-- If the observation agrees with the transmitted word, the compatible
codeword is ambiguous exactly when a nonzero codeword fits on the erased
coordinates. -/
theorem uniqueErasureDecode_eq_none_iff_exists_supported
    (C : Submodule F (ι → F)) (c : C) (y : ι → Option F) (hc : erasureAgrees c.val y) :
    uniqueErasureDecode (C : Set _) y = none ↔
      ∃ v : C, v ≠ 0 ∧ ∀ i, v.val i ≠ 0 → y i = none := by
  classical
  rw [uniqueErasureDecode_eq_none_iff]
  constructor
  · intro h
    by_contra hno
    apply h
    refine ⟨c, hc, fun w hw => ?_⟩
    by_contra hne
    refine hno ⟨w - c, sub_ne_zero.mpr hne, ?_⟩
    intro i hi
    cases hy : y i with
    | none => rfl
    | some a =>
      exact False.elim (hi (sub_eq_zero.mpr ((hw i a hy).trans (hc i a hy).symm)))
  · rintro ⟨v, hv, hsupport⟩ ⟨w, _, hw⟩
    have hcv : erasureAgrees (c + v : C).val y := by
      intro i a hi
      have hvi : v.val i = 0 := by
        by_contra! hn
        simpa only [hi, Option.some_ne_none] using hsupport i hn
      change c.val i + v.val i = a
      rw [hvi, add_zero, hc i a hi]
    exact hv (add_left_cancel
      (((hw (c + v) hcv).trans (hw c hc).symm).trans (add_zero c).symm))

/-- On the q-ary erasure channel the probability of decoder failure, multiplied
by `q-1`, is at most the ordinary weight enumerator at the erasure probability
minus its constant term. This is Roth's corrected Problem 4.21(1), p. 126.
The bound holds for every transmitted word in the linear code. -/
theorem erasureChannel_uniqueErasureDecode_failure_le [Fintype F] [DecidableEq F]
    (η : I) (C : Submodule F (ι → F)) [Fintype C] (c : C) :
    (Fintype.card F - 1 : ℝ) *
        ((PMF.pi (erasureChannel η ∘ c.val)).toOuterMeasure
          {y | uniqueErasureDecode (C : Set _) y = none}).toReal ≤
      ∑ v ∈ univ.erase (0 : C), (1 - η.val) ^ hammingNorm (v : ι → F) := by
  classical
  let μ := PMF.pi (erasureChannel η ∘ c.val)
  let J := univ.erase (0 : C)
  let E (v : C) : Set (ι → Option F) := {y | ∀ i, v.val i ≠ 0 → y i = none}
  let B : Set (ι → Option F) := {y | ∃ v : C, v ≠ 0 ∧ y ∈ E v}
  have hB : μ.toOuterMeasure {y | uniqueErasureDecode (C : Set _) y = none} =
      μ.toOuterMeasure B := by
    apply PMF.toOuterMeasure_congr_on_support
    intro y hy
    exact uniqueErasureDecode_eq_none_iff_exists_supported C c y
      (erasureAgrees_of_mem_support η hy)
  let q : ℕ := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  have hcount (y : ι → Option F) :
      (if y ∈ B then q - 1 else 0) ≤ (J.filter fun v => y ∈ E v).card := by
    by_cases hy : y ∈ B
    · rw [ite_eq_left hy, ← Fintype.card_units]
      obtain ⟨v, hv, he⟩ := hy
      have hmaps : ∀ t : Fˣ, (t : F) • v ∈ J.filter (fun u => y ∈ E u) := by
        intro t
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨smul_ne_zero t.ne_zero hv, mem_univ _⟩, ?_⟩
        intro i h
        apply he i
        intro hvi
        exact h (by simp [hvi])
      have hinj : Function.Injective (fun t : Fˣ => (t : F) • v) := by
        intro t u h
        have hv' : v.val ≠ 0 := fun h0 => hv (Subtype.ext h0)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
        apply Units.ext
        exact mul_right_cancel₀ hi (congrArg (fun z : C => z.val i) h)
      rw [← card_univ (α := Fˣ)]
      exact card_le_card_of_injOn _ (fun t _ => hmaps t) hinj.injOn
    · simp only [ite_eq_right hy, Nat.zero_le]
  have hreal (y : ι → Option F) :
      (if y ∈ B then (q : ℝ) - 1 else 0) ≤ ∑ v ∈ J, if y ∈ E v then (1 : ℝ) else 0 := by
    have h := Nat.cast_le (α := ℝ).mpr (hcount y)
    rw [Nat.cast_ite, Nat.cast_sub hq, Nat.cast_one, Nat.cast_zero] at h
    rw [← sum_filter]
    simpa only [sum_const, nsmul_eq_mul, mul_one] using h
  have hE (v : C) : (μ.toOuterMeasure (E v)).toReal = (1 - η.val) ^ hammingNorm v.val := by
    simpa only [μ, E, mem_filter, mem_univ, true_and, hammingNorm] using
      erasureChannel_toOuterMeasure_all_erased η c.val (univ.filter fun i => v.val i ≠ 0)
  rw [hB]
  change (q - 1 : ℝ) * (μ.toOuterMeasure B).toReal ≤ _
  calc
    _ = ∑ y, (μ y).toReal * (if y ∈ B then (q : ℝ) - 1 else 0) := by
      rw [PMF.toOuterMeasure_apply_toReal, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ B <;> simp [hy, mul_comm]
    _ ≤ ∑ y, ∑ v ∈ J, (μ y).toReal * (if y ∈ E v then (1 : ℝ) else 0) := by
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hreal y) ENNReal.toReal_nonneg
    _ = ∑ v ∈ J, (1 - η.val) ^ hammingNorm (v : ι → F) := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ =>
        (PMF.toOuterMeasure_toReal_eq_sum_ite μ (E v)).symm.trans (hE v)

end Cslib.Code
