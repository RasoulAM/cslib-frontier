/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.LevelBlock
public import CslibFrontier.Probability.MethodOfTypes.Fibres
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Laser.Hash
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ZeroOut

/-!
# From hashing to a restriction of the tensor power

The zeroing-out step of the laser method ([Coppersmith and Winograd][CoppersmithWinograd1990],
§6, p. 259; [Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.3) for a tensor `S` with a tight
block decomposition along the labels `lx`, `ly`, `lz`. The blocks of `S^{⊗ n}` are indexed by
sequences `σ : Fin n → I × J × L` of label triples. For an `n`-type `c` of label triples:

* the *good* sequences are the type class `T(c)`;
* the *compatible* sequences
  (`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.compatSeqs`) are those all of whose
  positions are nonzero blocks and whose three marginal sequences have the marginal types of `c`.

Every nonzero coefficient of `S^{⊗ n}` whose three label sequences have the marginal types of `c`
lies in a compatible block. The hashing step
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.exists_matching`) selects a matching
family of good sequences, which zeroes out to the direct sum of their blocks
(`Cslib.Tensor.isRestriction_dsum_levelBlock`). All good blocks are permutations of one another,
so the direct sum is `E` copies of one block `⊗_t S_{σ₀ t}`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.exists_isRestriction_unit_tprodPi`).

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.mem_compatSeqs_iff`: membership in the
  compatible sequences.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.exists_isRestriction_unit_tprodPi`: many
  copies of one block product are a restriction of `S^{⊗ n}`.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §6
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Appendix A.3
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser

open Finset Cslib.Tensor Cslib.Probability.PMF

variable {K X Y Z I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq I]
  [DecidableEq J] [DecidableEq L]

section Zero

variable [Zero K]

open scoped Classical in
/-- The **compatible** sequences of label triples for the `n`-type `c`: every position is a
nonzero block of `S`, and the three marginal sequences have the marginal types of `c`. -/
noncomputable def compatSeqs (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J) (lz : Z → L)
    (n : ℕ) (c : I × J × L → ℕ) : Finset (Fin n → I × J × L) :=
  univ.filter fun σ => (∀ t, levelBlock lx ly lz (σ t) S ≠ 0) ∧
    Prod.fst ∘ σ ∈ typeClass n (pushCount Prod.fst c) ∧
    (Prod.fst ∘ Prod.snd) ∘ σ ∈ typeClass n (pushCount (Prod.fst ∘ Prod.snd) c) ∧
    (Prod.snd ∘ Prod.snd) ∘ σ ∈ typeClass n (pushCount (Prod.snd ∘ Prod.snd) c)

theorem mem_compatSeqs_iff {S : Tensor K X Y Z} {lx : X → I} {ly : Y → J} {lz : Z → L} {n : ℕ}
    {c : I × J × L → ℕ} {σ : Fin n → I × J × L} :
    σ ∈ compatSeqs S lx ly lz n c ↔ (∀ t, levelBlock lx ly lz (σ t) S ≠ 0) ∧
      Prod.fst ∘ σ ∈ typeClass n (pushCount Prod.fst c) ∧
      (Prod.fst ∘ Prod.snd) ∘ σ ∈ typeClass n (pushCount (Prod.fst ∘ Prod.snd) c) ∧
      (Prod.snd ∘ Prod.snd) ∘ σ ∈ typeClass n (pushCount (Prod.snd ∘ Prod.snd) c) := by
  classical
  simp only [compatSeqs, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype I] [Fintype J] [Fintype L] in
/-- A nonzero block has a nonzero coefficient with the block's labels. -/
private theorem exists_of_levelBlock_ne_zero {S : Tensor K X Y Z} {lx : X → I} {ly : Y → J}
    {lz : Z → L} {s : I × J × L} (h : levelBlock lx ly lz s S ≠ 0) :
    ∃ x y z, (lx x, ly y, lz z) = s ∧ S x y z ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h (funext fun x => funext fun y => funext fun z => ?_)
  rw [levelBlock_apply]
  split_ifs with hs
  · exact hne x y z hs
  · rfl

/-- The positions of a sequence of type `c` have positive counts. -/
private theorem count_ne_zero_of_mem_typeClass {n : ℕ} {c : I × J × L → ℕ}
    {σ : Fin n → I × J × L} (hσ : σ ∈ typeClass n c) (t : Fin n) : c (σ t) ≠ 0 := by
  rw [mem_typeClass_iff] at hσ
  rw [← hσ (σ t)]
  exact (Finset.card_pos.mpr ⟨t, by simp⟩).ne'

/-- Good sequences are compatible. -/
theorem typeClass_subset_compatSeqs (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J)
    (lz : Z → L) {n : ℕ} {c : I × J × L → ℕ}
    (hcS : ∀ s, c s ≠ 0 → levelBlock lx ly lz s S ≠ 0) :
    typeClass n c ⊆ compatSeqs S lx ly lz n c := by
  intro σ hσ
  rw [mem_compatSeqs_iff]
  refine ⟨fun t => hcS _ (count_ne_zero_of_mem_typeClass hσ t),
    comp_mem_typeClass_pushCount hσ _, ?_, ?_⟩
  · simpa only [Function.comp_assoc] using comp_mem_typeClass_pushCount hσ (Prod.fst ∘ Prod.snd)
  · simpa only [Function.comp_assoc] using comp_mem_typeClass_pushCount hσ (Prod.snd ∘ Prod.snd)

/-- Compatible sequences are tight at every position. -/
private theorem tight_of_mem_compatSeqs {S : Tensor K X Y Z} {lx : X → I} {ly : Y → J}
    {lz : Z → L} {a : I → ℤ} {b : J → ℤ} {c' : L → ℤ}
    (htight : ∀ x y z, S x y z ≠ 0 → a (lx x) + b (ly y) + c' (lz z) = 0) {n : ℕ}
    {c : I × J × L → ℕ} {σ : Fin n → I × J × L} (hσ : σ ∈ compatSeqs S lx ly lz n c)
    (t : Fin n) :
    a ((Prod.fst ∘ σ) t) + b (((Prod.fst ∘ Prod.snd) ∘ σ) t) +
      c' (((Prod.snd ∘ Prod.snd) ∘ σ) t) = 0 := by
  obtain ⟨x, y, z, hs, hS⟩ := exists_of_levelBlock_ne_zero ((mem_compatSeqs_iff.mp hσ).1 t)
  change a (σ t).1 + b (σ t).2.1 + c' (σ t).2.2 = 0
  rw [← hs]
  exact htight x y z hS

/-- A compatible sequence is determined by its first two marginal sequences. -/
private theorem eq_of_mem_compatSeqs {S : Tensor K X Y Z} {lx : X → I} {ly : Y → J}
    {lz : Z → L} {a : I → ℤ} {b : J → ℤ} {c' : L → ℤ}
    (htight : ∀ x y z, S x y z ≠ 0 → a (lx x) + b (ly y) + c' (lz z) = 0)
    (hc' : Function.Injective c') {n : ℕ} {c : I × J × L → ℕ} {σ σ' : Fin n → I × J × L}
    (hσ : σ ∈ compatSeqs S lx ly lz n c) (hσ' : σ' ∈ compatSeqs S lx ly lz n c)
    (h₁ : Prod.fst ∘ σ = Prod.fst ∘ σ')
    (h₂ : (Prod.fst ∘ Prod.snd) ∘ σ = (Prod.fst ∘ Prod.snd) ∘ σ') : σ = σ' := by
  funext t
  have e₁ := congrFun h₁ t
  have e₂ := congrFun h₂ t
  have k := tight_of_mem_compatSeqs htight hσ t
  have k' := tight_of_mem_compatSeqs htight hσ' t
  simp only [Function.comp_apply] at e₁ e₂ k k'
  rw [e₁, e₂] at k
  exact Prod.ext e₁ (Prod.ext e₂ (hc' (by omega)))

end Zero

variable [CommSemiring K] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- The label sequence of a nonzero coefficient of `S^{⊗ n}` whose three label sequences are
marginal sequences of compatible sequences is compatible. -/
private theorem labels_mem_compatSeqs {S : Tensor K X Y Z}
    {lx : X → I} {ly : Y → J} {lz : Z → L} {n : ℕ} {c : I × J × L → ℕ} {x : Fin n → X}
    {y : Fin n → Y} {z : Fin n → Z}
    (hS : tpow n S x y z ≠ 0) {σ₁ σ₂ σ₃ : Fin n → I × J × L}
    (h₁ : σ₁ ∈ compatSeqs S lx ly lz n c) (h₂ : σ₂ ∈ compatSeqs S lx ly lz n c)
    (h₃ : σ₃ ∈ compatSeqs S lx ly lz n c) (e₁ : lx ∘ x = Prod.fst ∘ σ₁)
    (e₂ : ly ∘ y = (Prod.fst ∘ Prod.snd) ∘ σ₂) (e₃ : lz ∘ z = (Prod.snd ∘ Prod.snd) ∘ σ₃) :
    (fun t => (lx (x t), ly (y t), lz (z t))) ∈ compatSeqs S lx ly lz n c := by
  rw [mem_compatSeqs_iff] at h₁ h₂ h₃ ⊢
  rw [tpow_apply] at hS
  refine ⟨fun t h0 => hS (Finset.prod_eq_zero (Finset.mem_univ t) ?_),
    (congrArg _ e₁).mpr h₁.2.1, (congrArg _ e₂).mpr h₂.2.2.1, (congrArg _ e₃).mpr h₃.2.2.2⟩
  by_contra hxyz
  exact levelBlock_ne_zero_of_apply_ne_zero hxyz h0

/-- The blocks of two sequences of the same type are reindexings of each other. -/
private theorem isRestriction_tprodPi_of_mem_typeClass (S : Tensor K X Y Z) (lx : X → I)
    (ly : Y → J) (lz : Z → L) {n : ℕ}
    {c : I × J × L → ℕ} {σ σ' : Fin n → I × J × L} (hσ : σ ∈ typeClass n c)
    (hσ' : σ' ∈ typeClass n c) :
    IsRestriction (tprodPi fun t => levelBlock lx ly lz (σ t) S)
      (tprodPi fun t => levelBlock lx ly lz (σ' t) S) := by
  obtain ⟨π, rfl⟩ := exists_perm_of_mem_typeClass hσ hσ'
  rw [show (fun t => levelBlock lx ly lz ((σ ∘ ⇑π) t) S) =
    (fun t => levelBlock lx ly lz (σ t) S) ∘ ⇑π from rfl, tprodPi_comp_equiv]
  exact isRestriction_of_reindex _ _ _ _

/-- If the type `c` charges a zero block, every product of blocks along a sequence of type `c` is
zero, so any number of copies of it is a restriction of anything. -/
private theorem isRestriction_of_levelBlock_eq_zero (S : Tensor K X Y Z) (lx : X → I)
    (ly : Y → J) (lz : Z → L) {n : ℕ} {c : I × J × L → ℕ} {s : I × J × L} (hs : c s ≠ 0)
    (hs0 : levelBlock lx ly lz s S = 0) {σ₀ : Fin n → I × J × L} (hσ₀ : σ₀ ∈ typeClass n c)
    (E : ℕ) :
    IsRestriction (tprod (unit E) (tprodPi fun t => levelBlock lx ly lz (σ₀ t) S)) (tpow n S) := by
  obtain ⟨t, ht⟩ : ∃ t, σ₀ t = s := by
    by_contra h
    push Not at h
    refine hs ?_
    rw [← mem_typeClass_iff_occurrenceCount.mp hσ₀, occurrenceCount_eq_card]
    simp [h]
  refine ⟨0, 0, 0, ?_⟩
  funext x y z
  have h0 : levelBlock lx ly lz (σ₀ t) S (x.2 t) (y.2 t) (z.2 t) = 0 := by
    rw [ht, hs0]
    rfl
  simp only [Tensor.restrict, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    Tensor.tprod_apply, tprodPi_apply]
  rw [Finset.prod_eq_zero (f := fun i => levelBlock lx ly lz (σ₀ i) S (x.2 i) (y.2 i) (z.2 i))
    (Finset.mem_univ t) h0, mul_zero]

/-- **Zeroing out the hashed blocks** ([Coppersmith and Winograd][CoppersmithWinograd1990],
§6, p. 259; [Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.3). Let `S` be tight for `a`, `b`,
`c'`, with `c'` injective and `a`, `b` injective modulo the prime `p`, let `B ⊆ ZMod p` be
3-AP-free, and let `c` be an `n`-type such that for every good sequence at most `D` compatible
sequences share its first, second or third marginal sequence. Then for some `E` with
`p |T(c)| |B| ≤ p³ E + 3 D |T(c)| |B|`, if `E ≥ 1` there is a good sequence `σ₀` such that `E`
copies of `⊗_t S_{σ₀ t}` are a restriction of `S^{⊗ n}`. If `c` charges a zero block, every
`⊗_t S_{σ₀ t}` is zero and the statement is immediate. -/
theorem exists_isRestriction_unit_tprodPi (S : Tensor K X Y Z)
    (lx : X → I) (ly : Y → J) (lz : Z → L) {a : I → ℤ} {b : J → ℤ} {c' : L → ℤ}
    (htight : ∀ x y z, S x y z ≠ 0 → a (lx x) + b (ly y) + c' (lz z) = 0)
    (hc' : Function.Injective c') {n : ℕ} {c : I × J × L → ℕ}
    {p : ℕ} [Fact p.Prime]
    (ha : Function.Injective fun i => (a i : ZMod p))
    (hb : Function.Injective fun j => (b j : ZMod p)) {B : Finset (ZMod p)}
    (hB : ThreeAPFree (B : Set (ZMod p))) {D : ℕ}
    (hD₁ : ∀ τ ∈ typeClass n c, ((compatSeqs S lx ly lz n c).filter fun σ =>
      Prod.fst ∘ σ = Prod.fst ∘ τ).card ≤ D)
    (hD₂ : ∀ τ ∈ typeClass n c, ((compatSeqs S lx ly lz n c).filter fun σ =>
      (Prod.fst ∘ Prod.snd) ∘ σ = (Prod.fst ∘ Prod.snd) ∘ τ).card ≤ D)
    (hD₃ : ∀ τ ∈ typeClass n c, ((compatSeqs S lx ly lz n c).filter fun σ =>
      (Prod.snd ∘ Prod.snd) ∘ σ = (Prod.snd ∘ Prod.snd) ∘ τ).card ≤ D) :
    ∃ E : ℕ, p * ((typeClass n c).card * B.card) ≤
        p ^ 3 * E + 3 * D * ((typeClass n c).card * B.card) ∧
      (0 < E → ∃ σ₀ ∈ typeClass n c, IsRestriction
        (tprod (unit E) (tprodPi fun t => levelBlock lx ly lz (σ₀ t) S)) (tpow n S)) := by
  classical
  by_cases hcS : ∀ s, c s ≠ 0 → levelBlock lx ly lz s S ≠ 0
  swap
  · push Not at hcS
    obtain ⟨s, hs, hs0⟩ := hcS
    refine ⟨(typeClass n c).card * B.card, (Nat.mul_le_mul_right _
      (Nat.le_self_pow (n := 3) (by norm_num) p)).trans (Nat.le_add_right _ _), fun hE => ?_⟩
    obtain ⟨⟨σ₀, hσ₀⟩, -⟩ : (typeClass n c).Nonempty ∧ B.Nonempty := by simpa using hE
    exact ⟨σ₀, hσ₀, isRestriction_of_levelBlock_eq_zero S lx ly lz hs hs0 hσ₀ _⟩
  set C := compatSeqs S lx ly lz n c
  have hGC : typeClass n c ⊆ C := typeClass_subset_compatSeqs S lx ly lz hcS
  obtain ⟨G', hG'G, hmatch, hbound⟩ := exists_matching (n := n) (p := p) ha hb
    (fun σ => Prod.fst ∘ σ) (fun σ => (Prod.fst ∘ Prod.snd) ∘ σ)
    (fun σ => (Prod.snd ∘ Prod.snd) ∘ σ) hGC (fun σ hσ => tight_of_mem_compatSeqs htight hσ)
    (fun σ hσ σ' hσ' => eq_of_mem_compatSeqs htight hc' hσ hσ') hB hD₁ hD₂ hD₃
  refine ⟨G'.card, hbound, fun hE => ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp hE
  refine ⟨σ₀, hG'G hσ₀, ?_⟩
  -- The matching zeroes out to the direct sum of its blocks.
  have hsum := isRestriction_dsum_levelBlock (tpow n S) (fun x : Fin n → X => lx ∘ x)
    (fun y : Fin n → Y => ly ∘ y) (fun z : Fin n → Z => lz ∘ z)
    (fun i : {σ // σ ∈ G'} => Prod.fst ∘ i.val) (fun i => (Prod.fst ∘ Prod.snd) ∘ i.val)
    (fun i => (Prod.snd ∘ Prod.snd) ∘ i.val) fun x y z i j k hi hj hk hS => by
      obtain ⟨h₁, h₂⟩ := hmatch i.val i.property j.val j.property k.val k.property _
        (labels_mem_compatSeqs hS (hGC (hG'G i.property)) (hGC (hG'G j.property))
          (hGC (hG'G k.property)) hi hj hk)
        hi hj hk
      exact ⟨Subtype.ext h₁, Subtype.ext h₂⟩
  -- Every block is a reindexing of the block of `σ₀`.
  have hblk : ∀ i : {σ // σ ∈ G'}, IsRestriction (tprodPi fun t => levelBlock lx ly lz (σ₀ t) S)
      (levelBlock (fun x : Fin n → X => lx ∘ x) (fun y : Fin n → Y => ly ∘ y)
        (fun z : Fin n → Z => lz ∘ z)
        (Prod.fst ∘ i.val, (Prod.fst ∘ Prod.snd) ∘ i.val, (Prod.snd ∘ Prod.snd) ∘ i.val)
        (tpow n S)) :=
    fun i => by
      rw [levelBlock_tpow]
      exact isRestriction_tprodPi_of_mem_typeClass S lx ly lz (hG'G hσ₀) (hG'G i.property)
  have hcard : Fintype.card (Fin G'.card) ≤ Fintype.card {σ // σ ∈ G'} := by simp
  rw [← dsum_const]
  exact ((isRestriction_dsum_const_of_card_le hcard _).trans (IsRestriction.dsum hblk)).trans hsum

end Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser
