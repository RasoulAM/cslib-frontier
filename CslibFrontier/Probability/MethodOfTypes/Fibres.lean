/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MethodOfTypes
public import CslibFrontier.Probability.IID.Occurrence

/-!
# Fibres of type classes under maps of symbols

Counting facts about the type classes `Cslib.Probability.PMF.typeClass`:

* two sequences of the same type differ by a permutation of the positions
  (`Cslib.Probability.PMF.exists_perm_of_mem_typeClass`);
* the image of a sequence of type `c` under a map `f` of symbols has the pushed-forward type
  `Cslib.Probability.PMF.pushCount f c` (`Cslib.Probability.PMF.comp_mem_typeClass_pushCount`),
  and the empirical distribution of `pushCount f c` is the image of that of `c`
  (`Cslib.Probability.PMF.empiricalPMF_map`);
* every sequence `x` lies in the type class of its own counts
  `Cslib.Probability.PMF.occurrenceCount x`, and only in that one;
* if every sequence of a family has type entropy at most `h` and `α` has type entropy at least
  `h₁`, the members of the family lying over `α` number at most
  `(n + 1)^{|Ω| + |Ω₁|} 2^{n (h - h₁)}` (`Cslib.Probability.PMF.card_filter_comp_eq_le`), because
  all fibres over the type class of `α` have the same size.

These are the counting steps of the laser method in the form of
[Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.3, which counts the sequences of each type
lying over a sequence of a given marginal type (the quantities `Φ'_{ℓ,N}(P, Q)` there).

## Main definitions

* `Cslib.Probability.PMF.pushCount`

## Main results

* `Cslib.Probability.PMF.exists_perm_of_mem_typeClass`
* `Cslib.Probability.PMF.comp_mem_typeClass_pushCount`
* `Cslib.Probability.PMF.empiricalPMF_map`
* `Cslib.Probability.PMF.card_filter_comp_eq_mul_card_le`,
  `Cslib.Probability.PMF.card_filter_comp_eq_le`

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Appendix A.3
-/

public section

namespace Cslib.Probability.PMF

open Finset

variable {Ω Ω₁ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Ω₁] [DecidableEq Ω₁] {n : ℕ}

/-- The pushed-forward counts `ω₁ ↦ ∑_{f ω = ω₁} c ω` of counts `c` along a map of symbols. -/
@[expose] def pushCount (f : Ω → Ω₁) (c : Ω → ℕ) (ω₁ : Ω₁) : ℕ :=
  ∑ ω ∈ univ.filter fun ω => f ω = ω₁, c ω

/-- **Sequences of the same type are permutations of each other.** -/
theorem exists_perm_of_mem_typeClass {count : Ω → ℕ} {x x' : Fin n → Ω}
    (hx : x ∈ typeClass n count) (hx' : x' ∈ typeClass n count) :
    ∃ π : Equiv.Perm (Fin n), x' = x ∘ π := by
  rw [mem_typeClass_iff] at hx hx'
  have hcard : ∀ ω, Fintype.card {t // x' t = ω} = Fintype.card {t // x t = ω} := fun ω => by
    rw [Fintype.card_subtype, Fintype.card_subtype, hx ω, hx' ω]
  let e : ∀ ω, {t // x' t = ω} ≃ {t // x t = ω} := fun ω => Fintype.equivOfCardEq (hcard ω)
  exact ⟨Equiv.ofFiberEquiv e, funext fun t => (Equiv.ofFiberEquiv_map e t).symm⟩

/-- **Type classes are invariant under permutations of the positions.** -/
private theorem comp_perm_mem_typeClass {count : Ω → ℕ} {x : Fin n → Ω}
    (hx : x ∈ typeClass n count) (π : Equiv.Perm (Fin n)) : x ∘ π ∈ typeClass n count := by
  rw [mem_typeClass_iff] at hx ⊢
  intro ω
  rw [← hx ω, ← occurrenceCount_eq_card, ← occurrenceCount_eq_card, occurrenceCount_comp_perm]

/-- **The image of a sequence has the pushed-forward type**: if `x` has type `count`, then
`f ∘ x` has type `pushCount f count`. -/
theorem comp_mem_typeClass_pushCount {count : Ω → ℕ} {x : Fin n → Ω}
    (hx : x ∈ typeClass n count) (f : Ω → Ω₁) : f ∘ x ∈ typeClass n (pushCount f count) := by
  rw [mem_typeClass_iff] at hx ⊢
  intro ω₁
  simp only [pushCount, Function.comp_apply]
  rw [card_eq_sum_card_fiberwise (f := x) (t := univ.filter fun ω => f ω = ω₁)
    fun t ht => by simpa using ht]
  refine sum_congr rfl fun ω hω => ?_
  rw [← hx ω]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hω, h⟩⟩

/-- **Fibres over a type class**: if `α` has type `count₁`, then the number of sequences of type
`count` lying over `α` along `f`, times `|T(count₁)|`, is at most `|T(count)|`. All fibres over
`T(count₁)` have the same size, since a permutation carrying `α` to `α'` carries one fibre onto
the other. -/
private theorem card_fibre_mul_card_le {count : Ω → ℕ} {count₁ : Ω₁ → ℕ} (f : Ω → Ω₁)
    {α : Fin n → Ω₁} (hα : α ∈ typeClass n count₁) :
    ((typeClass n count).filter fun σ => f ∘ σ = α).card * (typeClass n count₁).card ≤
      (typeClass n count).card := by
  have hle : ∀ α' ∈ typeClass n count₁, ((typeClass n count).filter fun σ => f ∘ σ = α).card ≤
      ((typeClass n count).filter fun σ => f ∘ σ = α').card := by
    intro α' hα'
    obtain ⟨π, rfl⟩ := exists_perm_of_mem_typeClass hα hα'
    refine card_le_card_of_injOn (fun σ => σ ∘ π) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at hσ ⊢
      exact ⟨comp_perm_mem_typeClass hσ.1 π, hσ.2 ▸ rfl⟩
    · funext t
      simpa using congrFun h (π.symm t)
  calc ((typeClass n count).filter fun σ => f ∘ σ = α).card * (typeClass n count₁).card
      = ∑ _α' ∈ typeClass n count₁, ((typeClass n count).filter fun σ => f ∘ σ = α).card := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ α' ∈ typeClass n count₁, ((typeClass n count).filter fun σ => f ∘ σ = α').card :=
        sum_le_sum hle
    _ = ((typeClass n count).filter fun σ => f ∘ σ ∈ typeClass n count₁).card :=
        sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (typeClass n count).card := card_filter_le _ _

/-- A sequence lies in the type class of `c` exactly when `c` is its occurrence count. -/
theorem mem_typeClass_iff_occurrenceCount {c : Ω → ℕ} {x : Fin n → Ω} :
    x ∈ typeClass n c ↔ occurrenceCount x = c := by
  simp [mem_typeClass_iff, occurrenceCount_eq_card, funext_iff, eq_comm]

omit [DecidableEq Ω] in
/-- Pushing counts forward along a map of symbols keeps their total. -/
theorem sum_pushCount (f : Ω → Ω₁) (count : Ω → ℕ) :
    ∑ ω₁, pushCount f count ω₁ = ∑ ω, count ω :=
  sum_fiberwise _ _ _

omit [DecidableEq Ω] in
/-- The marginal of an empirical distribution is the empirical distribution of the pushed-forward
counts. -/
theorem empiricalPMF_map (hn : 0 < n) {count : Ω → ℕ} (hsum : ∑ ω, count ω = n) (f : Ω → Ω₁) :
    (empiricalPMF n hn count hsum).map f =
      empiricalPMF n hn (pushCount f count) ((sum_pushCount f count).trans hsum) := by
  ext ω₁
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ ω₁), map_apply_toReal, empiricalPMF_apply,
    pushCount, Nat.cast_sum, sum_div, sum_filter]
  simp only [empiricalPMF_toReal, eq_comm]

/-- **Fibres of a family of sequences of bounded empirical entropy**: if every member of `C` has
empirical entropy at most `h`, then the members of `C` over a fixed `α` of type `count₁`, times
`|T(count₁)|`, number at most `(n + 1)^{|Ω|} 2^{n h}`. -/
theorem card_filter_comp_eq_mul_card_le (hn : 0 < n) (C : Finset (Fin n → Ω)) {h : ℝ}
    (hC : ∀ x ∈ C, entropy (empiricalPMF n hn (occurrenceCount x) (sum_occurrenceCount x)) ≤ h)
    (f : Ω → Ω₁) {count₁ : Ω₁ → ℕ} {α : Fin n → Ω₁} (hα : α ∈ typeClass n count₁) :
    ((C.filter fun x => f ∘ x = α).card : ℝ) * (typeClass n count₁).card ≤
      ((n + 1 : ℝ) ^ Fintype.card Ω) * (2 : ℝ) ^ ((n : ℝ) * h) := by
  set Cs := C.image occurrenceCount
  have hsub : C.filter (fun x => f ∘ x = α) ⊆
      Cs.biUnion fun c => (typeClass n c).filter fun x => f ∘ x = α := fun x hx => by
    obtain ⟨hxC, hxα⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hxC,
      mem_filter.mpr ⟨mem_typeClass_iff_occurrenceCount.2 rfl, hxα⟩⟩
  have hfib : ∀ c ∈ Cs, (((typeClass n c).filter fun x => f ∘ x = α).card : ℝ) *
      (typeClass n count₁).card ≤ (2 : ℝ) ^ ((n : ℝ) * h) := by
    intro c hc
    obtain ⟨y, hyC, rfl⟩ := mem_image.mp hc
    have hT := (typeClass_entropy_sandwich n hn (occurrenceCount y) (sum_occurrenceCount y)).2
    have hle := card_fibre_mul_card_le (count := occurrenceCount y) f hα
    calc _ ≤ ((typeClass n (occurrenceCount y)).card : ℝ) := by exact_mod_cast hle
      _ ≤ _ := hT.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (hC y hyC) (Nat.cast_nonneg n)))
  have hCs : (Cs.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card Ω := by
    have : Cs ⊆ Fintype.piFinset fun _ => range (n + 1) := fun c hc => by
      obtain ⟨y, -, rfl⟩ := mem_image.mp hc
      exact Fintype.mem_piFinset.mpr fun ω => mem_range.mpr (Nat.lt_succ_of_le
        ((occurrenceCount_eq_card y ω).trans_le ((card_filter_le _ _).trans (by simp))))
    have := card_le_card this
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ] at this
    exact_mod_cast this
  calc ((C.filter fun x => f ∘ x = α).card : ℝ) * (typeClass n count₁).card
      ≤ (∑ c ∈ Cs, (((typeClass n c).filter fun x => f ∘ x = α).card : ℝ)) *
          (typeClass n count₁).card := by
        gcongr
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _c ∈ Cs, (2 : ℝ) ^ ((n : ℝ) * h) := (sum_mul _ _ _).trans_le (sum_le_sum hfib)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCs (by positivity)

/-- **Counting a family over a sequence**: if every sequence of `C` has a type of entropy at most
`h`, and `α` has a type `count₁` of entropy at least `h₁`, then at most
`(n + 1)^{|Ω| + |Ω₁|} 2^{n (h - h₁)}` members of `C` lie over `α` along `f`. -/
theorem card_filter_comp_eq_le (hn : 0 < n) (C : Finset (Fin n → Ω)) {h h₁ : ℝ}
    (hC : ∀ x ∈ C, entropy (empiricalPMF n hn (occurrenceCount x) (sum_occurrenceCount x)) ≤ h)
    (f : Ω → Ω₁) {count₁ : Ω₁ → ℕ} (hsum₁ : ∑ ω₁, count₁ ω₁ = n)
    (hh₁ : h₁ ≤ entropy (empiricalPMF n hn count₁ hsum₁)) {α : Fin n → Ω₁}
    (hα : α ∈ typeClass n count₁) :
    ((C.filter fun x => f ∘ x = α).card : ℝ) ≤
      (n + 1 : ℝ) ^ Fintype.card Ω * (n + 1 : ℝ) ^ Fintype.card Ω₁ *
        (2 : ℝ) ^ ((n : ℝ) * (h - h₁)) := by
  have hmul := card_filter_comp_eq_mul_card_le hn C hC f hα
  have hT := (typeClass_entropy_sandwich n hn count₁ hsum₁).1
  have hY : 0 < ((n + 1 : ℝ) ^ Fintype.card Ω₁)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * h₁) := by positivity
  have hT' : ((n + 1 : ℝ) ^ Fintype.card Ω₁)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * h₁) ≤
      (typeClass n count₁).card :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hh₁ (Nat.cast_nonneg n))) (by positivity)) hT
  have hle : ((C.filter fun x => f ∘ x = α).card : ℝ) *
      (((n + 1 : ℝ) ^ Fintype.card Ω₁)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * h₁)) ≤
      (n + 1 : ℝ) ^ Fintype.card Ω * (2 : ℝ) ^ ((n : ℝ) * h) :=
    (mul_le_mul_of_nonneg_left hT' (Nat.cast_nonneg _)).trans hmul
  rw [← le_div_iff₀ hY] at hle
  refine hle.trans_eq ?_
  rw [mul_sub, Real.rpow_sub (by norm_num)]
  field_simp

end Cslib.Probability.PMF
