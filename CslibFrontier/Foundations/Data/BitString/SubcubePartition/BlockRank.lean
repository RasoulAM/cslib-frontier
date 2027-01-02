/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Higher-order rank bounds for disjoint blocks of coordinates

In a projection of a subcube partition, each block of retained coordinates gives a space
of functions on the patterns. It is spanned by the nonempty square-free products of
signed columns from that block. Spaces from disjoint blocks are orthogonal, even after
including all degrees. Therefore the sum of their dimensions, plus one for the constant
function, is at most the number of patterns.

A block of size `k` with `r` distinct fully fixed assignments contributes at least
`min r (2 ^ k - 1)` dimensions. A family of centered indicator functions witnesses this
bound. The witnesses work even when other patterns leave some bits of the block free.

## Main results

* `IsPartition.sum_finrank_blockMoments_le` bounds the sum of the block dimensions.
* `min_card_le_finrank_blockMoments` gives the lower bound from fully fixed assignments.
* `IsPartition.sum_min_card_fixed_le` combines these bounds for disjoint blocks.
* `IsPartition.sum_min_card_fixed_sub_card_le` also counts every remaining retained
  coordinate in a tight partition.
-/

namespace Cslib.BitString.SubcubePartition

open Finset Module

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {U : Set ι}

/-- Span of the nonempty square-free products of signed columns in a block. -/
@[expose] public noncomputable def blockMoments (P : Finset (PartialAssignment ι))
    (B : Finset U) : Submodule ℝ (patterns P U → ℝ) :=
  Submodule.span ℝ {f | ∃ s : Finset U, s ⊆ B ∧ s.Nonempty ∧ f = ∏ i ∈ s, column P i}

section Orthogonality

variable [Fintype ι] {B C : Finset U} {f g : patterns P U → ℝ}

/-- Every function in the block space has weighted sum zero. -/
private theorem mass_eq_zero_of_mem_blockMoments (h : IsPartition P)
    (hf : f ∈ blockMoments P B) : mass P U f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, _, hs, rfl⟩ := hf
    exact mass_prod_column h s hs
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

/-- Products of functions from disjoint blocks have weighted sum zero. -/
private theorem mass_mul_eq_zero_of_disjoint (h : IsPartition P)
    (hd : Disjoint B C) (hf : f ∈ blockMoments P B) (hg : g ∈ blockMoments P C) :
    mass P U (f * g) = 0 := by
  refine Submodule.span_induction₂ (motive := fun x y _ _ => mass P U (x * y) = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨s, hs, hn, rfl⟩ ⟨t, ht, _, rfl⟩
    classical
    rw [← prod_union (hd.mono hs ht)]
    exact mass_prod_column h _ (hn.mono subset_union_left)
  · intro y _
    rw [zero_mul, map_zero]
  · intro x _
    rw [mul_zero, map_zero]
  · intro x y z _ _ _ hx hy
    rw [add_mul, map_add, hx, hy, zero_add]
  · intro x y z _ _ _ hy hz
    rw [mul_add, map_add, hy, hz, zero_add]
  · intro a x y _ _ hx
    rw [smul_mul_assoc, map_smul, hx, smul_zero]
  · intro a x y _ _ hy
    rw [mul_smul_comm, map_smul, hy, smul_zero]

/-- The span accumulated from earlier blocks is orthogonal to every unused block. -/
private theorem exists_span_blocks (h : IsPartition P) (blocks : Finset (Finset U))
    (hd : (blocks : Set (Finset U)).PairwiseDisjoint id) :
    ∃ V : Submodule ℝ (patterns P U → ℝ),
      finrank ℝ V = 1 + ∑ B ∈ blocks, finrank ℝ (blockMoments P B) ∧
      ∀ B : Finset U, (∀ C ∈ blocks, Disjoint B C) →
        ∀ f ∈ blockMoments P B, ∀ g ∈ V, mass P U (f * g) = 0 := by
  classical
  induction blocks using Finset.induction_on with
  | empty =>
    obtain ⟨ρ, ⟨hρ, _⟩, _⟩ := h (fun _ => false)
    have : Nonempty (patterns P U) :=
      ⟨⟨fun i => ρ i, @mem_image_of_mem _ _ (Classical.decEq _) P (fun τ (i : U) => τ i) ρ hρ⟩⟩
    refine ⟨Submodule.span ℝ {(1 : patterns P U → ℝ)}, ?_, ?_⟩
    · rw [finrank_span_singleton one_ne_zero, sum_empty, add_zero]
    · intro B _ f hf g hg
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hg
      rw [mul_smul_comm, mul_one, map_smul, mass_eq_zero_of_mem_blockMoments h hf, smul_zero]
  | @insert B blocks hB ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by exact hB)] at hd
    obtain ⟨V, hV, ho⟩ := ih hd.1
    refine ⟨blockMoments P B ⊔ V, ?_, ?_⟩
    · have disj : Disjoint (blockMoments P B) V := by
        refine Submodule.disjoint_def.mpr fun f hf hVf => ?_
        by_contra hf'
        exact mass_mul_self_ne_zero f hf' (ho B hd.2 f hf f hVf)
      have he := Submodule.finrank_sup_add_finrank_inf_eq (blockMoments P B) V
      rw [disj.eq_bot, finrank_bot, add_zero] at he
      rw [he, hV, sum_insert hB, add_left_comm]
    · intro C hC f hf g hg
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hg
      rw [mul_add, map_add, mass_mul_eq_zero_of_disjoint h (hC B (mem_insert_self ..)) hf hx,
        ho C (fun D hD => hC D (mem_insert_of_mem hD)) f hf y hy, zero_add]

end Orthogonality

/-- Disjoint blocks together with the constant column consume at most as many dimensions
as there are distinct patterns, even if some coordinates are always free. -/
public theorem IsPartition.sum_finrank_blockMoments_le [Finite ι] (h : IsPartition P)
    (blocks : Finset (Finset U)) (hd : (blocks : Set (Finset U)).PairwiseDisjoint id) :
    1 + ∑ B ∈ blocks, finrank ℝ (blockMoments P B) ≤ (patterns P U).card := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨V, hV, _⟩ := exists_span_blocks h blocks hd
  rw [← hV, ← Fintype.card_coe, ← finrank_pi (R := ℝ)]
  exact V.finrank_le

section Fixed

variable {B : Finset U}

/-- There is just one generator for each nonempty subset of the block. -/
public theorem finrank_blockMoments_le (P : Finset (PartialAssignment ι)) (B : Finset U) :
    finrank ℝ (blockMoments P B) ≤ 2 ^ B.card - 1 := by
  classical
  let S := (B.powerset.erase ∅).image fun s => ∏ i ∈ s, column P i
  have hs : blockMoments P B ≤ Submodule.span ℝ (S : Set (patterns P U → ℝ)) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨s, hsub, hn, rfl⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hn.ne_empty, mem_powerset.mpr hsub⟩)
  calc
    _ ≤ finrank ℝ (Submodule.span ℝ (S : Set (patterns P U → ℝ))) := Submodule.finrank_mono hs
    _ ≤ S.card := finrank_span_finset_le_card S
    _ ≤ (B.powerset.erase ∅).card := card_image_le
    _ = _ := by rw [card_erase_of_mem (mem_powerset.mpr (empty_subset B)), card_powerset]

/-- On rows fully fixed on the block, this is the indicator of `y` scaled by `2 ^ B.card`. -/
private noncomputable def scaledIndicator (P : Finset (PartialAssignment ι)) (y : B → Bool) :
    patterns P U → ℝ :=
  ∏ i : B, (1 + signVal (y i) • column P i.val)

private theorem scaledIndicator_sub_one_mem (P : Finset (PartialAssignment ι)) (y : B → Bool) :
    scaledIndicator P y - 1 ∈ blockMoments P B := by
  classical
  rw [scaledIndicator, prod_one_add, ← sum_erase_add _ _ (mem_powerset.mpr (empty_subset univ)),
    prod_empty, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun s hs => ?_
  obtain ⟨hn, _⟩ := mem_erase.mp hs
  rw [prod_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨s.map (Function.Embedding.subtype (· ∈ B)), ?_, (ne_empty_iff_nonempty.mp hn).map, ?_⟩)
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.property
  · rw [prod_map]
    rfl

private theorem scaledIndicator_apply (p : patterns P U) (y z : B → Bool)
    (hz : ∀ i : B, p.val i.val = some (z i)) :
    scaledIndicator P y p = if y = z then (2 : ℝ) ^ B.card else 0 := by
  simp only [scaledIndicator, Finset.prod_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply,
    smul_eq_mul]
  split
  · subst y
    rw [← Fintype.card_coe, ← card_univ, ← prod_const]
    refine prod_congr rfl fun i _ => ?_
    simp [column, hz i, signVal_mul_self, one_add_one_eq_two]
  · rename_i hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine prod_eq_zero (mem_univ i) ?_
    simp [column, hz i, signVal_mul_signVal, hi]

/-- On `r` fixed rows the centered indicators give a scalar diagonal matrix minus the
all-ones matrix. Its kernel is zero as long as `r` is strictly less than the diagonal
scalar. Summing the equations forces the sum of the coefficients to vanish. -/
private theorem card_le_finrank_of_lt (F : Finset (B → Bool)) (hF : F.card < 2 ^ B.card)
    (hfix : ∀ y ∈ F, ∃ ρ ∈ P, ∀ i : B, ρ i.val = some (y i)) :
    F.card ≤ finrank ℝ (blockMoments P B) := by
  classical
  let v : F → blockMoments P B := fun y =>
    ⟨scaledIndicator P y.val - 1, scaledIndicator_sub_one_mem P y.val⟩
  suffices LinearIndependent ℝ v by
    simpa using this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he : ∑ y, c y • (v y).val = 0 := by
    simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply] using
      congrArg (blockMoments P B).subtype hc
  have eqn (z : F) : c z * (2 : ℝ) ^ B.card = ∑ y, c y := by
    obtain ⟨ρ, hρ, hz⟩ := hfix z.val z.property
    let p : patterns P U := ⟨fun j => ρ j, mem_image_of_mem _ hρ⟩
    have eval (y : F) : (v y).val p = (if y = z then (2 : ℝ) ^ B.card else 0) - 1 := by
      change scaledIndicator P y.val p - 1 = _
      simp only [scaledIndicator_apply p y.val z.val hz, Subtype.ext_iff]
    have he' := congrFun he p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval, mul_sub, mul_one, mul_ite,
      mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at he'
    exact sub_eq_zero.mp he'
  have hsum : ∑ z, c z * (2 : ℝ) ^ B.card = ∑ _z : F, ∑ y, c y :=
    sum_congr rfl fun z _ => eqn z
  rw [← sum_mul, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_comm (F.card : ℝ)] at hsum
  have hlt : (F.card : ℝ) < (2 : ℝ) ^ B.card := by exact_mod_cast hF
  have hzero : (∑ y, c y) * ((2 : ℝ) ^ B.card - F.card) = 0 := by
    rw [mul_sub, hsum, sub_self]
  have ht := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hlt.ne')
  exact (mul_eq_zero.mp ((eqn i).trans ht)).resolve_right (pow_ne_zero _ two_ne_zero)

/-- If every assignment in `F` occurs on a row fixing the whole block, the block
contributes at least `F.card` dimensions, up to the maximum of `2 ^ B.card - 1`. -/
public theorem min_card_le_finrank_blockMoments (F : Finset (B → Bool))
    (hfix : ∀ y ∈ F, ∃ ρ ∈ P, ∀ i : B, ρ i.val = some (y i)) :
    min F.card (2 ^ B.card - 1) ≤ finrank ℝ (blockMoments P B) := by
  obtain ⟨G, hG, hcard⟩ := exists_subset_card_eq (min_le_left F.card (2 ^ B.card - 1))
  rw [← hcard]
  refine card_le_finrank_of_lt G ?_ fun y hy => hfix y (hG hy)
  rw [hcard]
  exact lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt (pow_pos (by decide) _) (by decide))

/-- A block fully fixed to every assignment has the largest possible dimension. -/
public theorem finrank_blockMoments_eq_of_fixed
    (hfix : ∀ y : B → Bool, ∃ ρ ∈ P, ∀ i : B, ρ i.val = some (y i)) :
    finrank ℝ (blockMoments P B) = 2 ^ B.card - 1 := by
  classical
  refine le_antisymm (finrank_blockMoments_le P B) ?_
  have he := min_card_le_finrank_blockMoments (P := P) (B := B) univ fun y _ => hfix y
  rwa [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    min_eq_right (Nat.sub_le ..)] at he

end Fixed

/-- Count fully fixed assignments independently in each disjoint block, dropping one
assignment whenever a block realizes all of them. This bounds the number of distinct
projected patterns from below. -/
public theorem IsPartition.sum_min_card_fixed_le [Finite ι] (h : IsPartition P)
    (blocks : Finset (Finset U)) (hd : (blocks : Set (Finset U)).PairwiseDisjoint id)
    (F : ∀ B : Finset U, Finset (B → Bool))
    (hfix : ∀ B ∈ blocks, ∀ y ∈ F B, ∃ ρ ∈ P, ∀ i : B, ρ i.val = some (y i)) :
    1 + ∑ B ∈ blocks, min (F B).card (2 ^ B.card - 1) ≤ (patterns P U).card := by
  refine le_trans (Nat.add_le_add_left ?_ 1) (h.sum_finrank_blockMoments_le blocks hd)
  exact sum_le_sum fun B hB => min_card_le_finrank_blockMoments (F B) (hfix B hB)

section Tight

private theorem one_le_finrank_singleton (ht : Tight P) (i : U) :
    1 ≤ finrank ℝ (blockMoments P ({i} : Finset U)) := by
  classical
  obtain ⟨ρ, hρ, hi⟩ := ht i
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
  let B : Finset U := {i}
  let y : B → Bool := fun _ => b
  have hfix (z : B → Bool) (hz : z ∈ ({y} : Finset (B → Bool))) :
      ∃ τ ∈ P, ∀ j : B, τ j.val = some (z j) := by
    obtain rfl := mem_singleton.mp hz
    refine ⟨ρ, hρ, fun j => ?_⟩
    change ρ j.val = some b
    rw [mem_singleton.mp j.property]
    exact hb
  simpa [B] using min_card_le_finrank_blockMoments (P := P) (B := B) {y} hfix

variable [Finite ι]

/-- Each retained coordinate outside the blocks can be included as another singleton. -/
private theorem sum_finrank_add_card_le (h : IsPartition P) (ht : Tight P)
    (blocks : Finset (Finset U)) (hd : (blocks : Set (Finset U)).PairwiseDisjoint id)
    (S : Finset U) (hs : ∀ i ∈ S, ∀ B ∈ blocks, i ∉ B) :
    1 + (∑ B ∈ blocks, finrank ℝ (blockMoments P B)) + S.card ≤ (patterns P U).card := by
  classical
  induction S using Finset.induction_on generalizing blocks with
  | empty => simpa using h.sum_finrank_blockMoments_le blocks hd
  | @insert i S hi ih =>
    have ho (B) (hB : B ∈ blocks) : i ∉ B := hs i (mem_insert_self ..) B hB
    have hn : ({i} : Finset U) ∉ blocks := fun hi => ho _ hi (mem_singleton_self _)
    have hd' : (↑(insert {i} blocks) : Set (Finset U)).PairwiseDisjoint id := by
      rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by exact hn)]
      exact ⟨hd, fun B hB => disjoint_singleton_left.mpr (ho B hB)⟩
    have hr := ih (insert {i} blocks) hd' (by
      intro j hj B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact fun hj' => hi ((mem_singleton.mp hj') ▸ hj)
      · exact hs j (mem_insert_of_mem hj) B hB)
    rw [sum_insert hn] at hr
    rw [card_insert_of_notMem hi]
    have := one_le_finrank_singleton ht i
    omega

/-- In a tight partition each retained coordinate contributes one dimension. Any local
dimension in excess of the block size can be added to this baseline. -/
private theorem sum_finrank_sub_card_le (h : IsPartition P) (ht : Tight P)
    (blocks : Finset (Finset U)) (hd : (blocks : Set (Finset U)).PairwiseDisjoint id) :
    1 + U.ncard + ∑ B ∈ blocks, (finrank ℝ (blockMoments P B) - B.card) ≤
      (patterns P U).card := by
  classical
  let := Fintype.ofFinite ι
  let G := blocks.filter fun B => B.card ≤ finrank ℝ (blockMoments P B)
  have hG : G ⊆ blocks := filter_subset _ _
  have hdG : (G : Set (Finset U)).PairwiseDisjoint id := hd.subset hG
  have hsum : ∑ B ∈ G, (finrank ℝ (blockMoments P B) - B.card) =
      ∑ B ∈ blocks, (finrank ℝ (blockMoments P B) - B.card) := by
    refine sum_subset hG fun B hB hn => Nat.sub_eq_zero_of_le ?_
    exact le_of_not_ge fun hb => hn (mem_filter.mpr ⟨hB, hb⟩)
  have hadd : (∑ B ∈ G, (finrank ℝ (blockMoments P B) - B.card)) +
      (∑ B ∈ G, B.card) = ∑ B ∈ G, finrank ℝ (blockMoments P B) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun B hB => Nat.sub_add_cancel (mem_filter.mp hB).2
  have hbound := sum_finrank_add_card_le h ht G hdG (univ \ G.biUnion id) (by
    intro i hi B hB hmem
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨B, hB, hmem⟩))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Set.fintypeCard_eq_ncard,
    card_biUnion hdG] at hbound
  simp only [id_eq] at hbound
  omega

/-- For a tight partition, each block contributes its guaranteed dimension in excess
of the block size, in addition to one dimension per coordinate and one for the constant. -/
public theorem IsPartition.sum_min_card_fixed_sub_card_le (h : IsPartition P) (ht : Tight P)
    (blocks : Finset (Finset U)) (hd : (blocks : Set (Finset U)).PairwiseDisjoint id)
    (F : ∀ B : Finset U, Finset (B → Bool))
    (hfix : ∀ B ∈ blocks, ∀ y ∈ F B, ∃ ρ ∈ P, ∀ i : B, ρ i.val = some (y i)) :
    1 + U.ncard + ∑ B ∈ blocks, (min (F B).card (2 ^ B.card - 1) - B.card) ≤
      (patterns P U).card := by
  refine le_trans (Nat.add_le_add_left ?_ _) (sum_finrank_sub_card_le h ht blocks hd)
  exact sum_le_sum fun B hB =>
    Nat.sub_le_sub_right (min_card_le_finrank_blockMoments (F B) (hfix B hB)) _

end Tight

end Cslib.BitString.SubcubePartition
