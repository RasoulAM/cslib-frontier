/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.Spillover
public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Exact prefix-sum spillover encoding and mixed-radix spillover packing

This module formalizes an exact, pure-`ℕ` prefix-sum spillover encoding for variable-length
`(label, spill, rem)` payloads together with mixed-radix packing of child spillovers, serving
Steps 3–4 of the adapter-tree construction in Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei
Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Section 4.3, Lemma 4.4 and Claim 4.5];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 19–21 / printed pp. 18–20),
building on Pătrașcu's power-of-two spillover representation ([Patrascu2008]) in
`CslibFrontier/DataStructure/Dictionary/Spillover.lean`.

Given `m` labels `x : Fin m` with memory lengths `mC x` and spillover universes `kC x` (where
inactive labels may carry `mC x = 0` and `kC x = 0`) and a cut-window width `s : ℕ`:

* `mMax mC := Finset.univ.sup mC` fixes the shared prefix cut `mMax mC - s`, and each label
  keeps `mRem s mC x := mC x - (mMax mC - s)` remainder bits (saturating to `0` when
  `mC x < mMax mC - s`, and always at most `s`).
* Block `x` has width `blockSize s mC kC x := kC x * 2 ^ mRem s mC x` and starts at
  `off s mC kC x := Cslib.Packing.offset (blockSize s mC kC) id x`. Composing Mathlib's computable
  `finSigmaFinEquiv` and `finProdFinEquiv` gives `packEquiv : Entry s mC kC ≃ Fin Z` with
  `Z := totalSize s mC kC`, mapping `(x, k, rem)` to `off x + k * 2 ^ mRem x + rem`.
* Composing `packEquiv` with `Spillover.encode r` splits `z : Fin Z` into `(k*, m*)` with
  `r ^ 2 * (K* * 2 ^ (mMax mC - s + M*)) ≤ (r + 1) ^ 2 * ∑ x, kC x * 2 ^ mC x` (`mul_spill_le`).
* For combining `B` child spillovers with varying radices `rad : Fin B → ℕ`, `kPref`, `spillDigit`,
  and `replaceSpill` give explicit prefix-product arithmetic matching Mathlib's `finPiFinEquiv`,
  including simultaneous replacement of one child's digit and radix.

## Relation to the source and scope

This is an independent exact-packing formulation replacing the probability-perturbation interface
of [LiLiangYuZhou2024, Lemma 4.4 and Claim 4.5] (which are stated without proof there): it needs
no auxiliary distribution `p`, at the cost of a direct-lookup decode table `decTab` of domain size
`Z` rather than `O(|X| * r * max K)`. Unlike Step 3 of the paper, which fixes the cut width to the
word size `w` (PDF p. 19), `s : ℕ` is left free: setting `s = w` forces `Z ≥ 2 ^ w` by
`two_pow_le_totalSize`, so callers keeping a small direct-lookup table choose a smaller `s`
satisfying the short-block hypothesis `hshort`. Also, `le_spillUniv_of_le` gives non-strict
`r ≤ K*` (matching `Spillover.le_spillUniv_of_le`, with equality when `Z = r * 2 ^ M`), whereas
Statement 1 (PDF p. 17) writes strict `r < K ≤ 2r` (Lemma 4.4 itself states only `K* ≤ 2r`). Note
that `mul_totalSize_le` and `mul_spill_le` omit `s ≤ mMax mC` because when `mMax mC < s` the cut is
`0` and no short-block padding occurs; `s ≤ mMax mC` is kept on `two_pow_le_totalSize`,
`le_spillUniv_of_le`, and `s_le_memBits`, where it is required. All statements here are pure `ℕ`
(though `Spillover` transitively imports `Mathlib.Analysis.SpecialFunctions.Log.Base`); Word-RAM
table layout and machine-step bounds are not proved here.

## Main definitions

* `PrefixSpillover.mMax`, `PrefixSpillover.mRem`, `PrefixSpillover.blockSize`,
  `PrefixSpillover.totalSize`, `PrefixSpillover.off`: maximum length, saturating remainder width,
  block size, total packed universe `Z`, and prefix-sum block offset.
* `PrefixSpillover.Entry`, `PrefixSpillover.packEquiv`, `PrefixSpillover.decTab`: valid payload
  record, computable bijection to `Fin (totalSize s mC kC)`, and label-decoding table function.
* `PrefixSpillover.encode`, `PrefixSpillover.decode?`: spillover encoding and checked partial
  inverse built on `Spillover.encode` and `Spillover.decode?`.
* `PrefixSpillover.kPref`, `PrefixSpillover.spillDigit`, `PrefixSpillover.replaceSpill`:
  mixed-radix prefix products, digit extraction, and single-coordinate digit-and-radix replacement
  aligned with `finPiFinEquiv`.

## Main results

* `PrefixSpillover.mRem_le`, `PrefixSpillover.off_succ`: remainder-width cap and prefix-sum offset
  step recurrence.
* `PrefixSpillover.packEquiv_apply_val`, `PrefixSpillover.decTab_eq_iff`,
  `PrefixSpillover.packEquiv_symm_fields`: arithmetic formulas for packing, block-interval lookup,
  and unpacking.
* `PrefixSpillover.decode?_encode`, `PrefixSpillover.decode?_eq_some_iff`,
  `PrefixSpillover.encode_injective`: round-trip and injectivity laws for `encode` and `decode?`.
* `PrefixSpillover.sum_le_totalSize_mul_two_pow`, `PrefixSpillover.totalSize_le_mul_two_pow`,
  `PrefixSpillover.two_pow_le_totalSize`, `PrefixSpillover.s_le_memBits`: lower and upper bounds on
  `totalSize` and `memBits`.
* `PrefixSpillover.mul_totalSize_le`, `PrefixSpillover.mul_spill_le`: multiplicative `ℕ`
  redundancy bounds for short-block padding and the full prefix-spillover encoding.
* `PrefixSpillover.kPref_succ`, `PrefixSpillover.kPref_mul_le_prod`,
  `PrefixSpillover.spillDigit_finPiFinEquiv`, `PrefixSpillover.replaceSpill_finPiFinEquiv`,
  `PrefixSpillover.replaceSpill_lt`, `PrefixSpillover.spillDigit_replaceSpill`: mixed-radix
  prefix-product, extraction, and single-coordinate update laws.

## Implementation notes

* `PrefixSpillover.le_mMax`, `PrefixSpillover.off_zero`,
  `PrefixSpillover.off_add_blockSize_le`, `PrefixSpillover.le_spillUniv_of_le`,
  `PrefixSpillover.kPref_zero`, `PrefixSpillover.spillDigit_lt`: direct base-case and wrapper
  interface lemmas over `Finset.le_sup`, `Cslib.Packing.offset`, `Spillover.le_spillUniv_of_le`,
  and `Nat.mod_lt`.

## References

* [M. Pătrașcu, *Succincter*][Patrascu2008]
* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.PrefixSpillover

open Cslib.DataStructure.Dictionary
open scoped BigOperators

/-! ## Prefix-sum block layout -/

/-- Maximum memory bit length across all labels in `Fin m` (`0` when `m = 0`). -/
@[expose] def mMax {m : ℕ} (mC : Fin m → ℕ) : ℕ :=
  Finset.univ.sup mC

/-- Saturating remainder bit width `mC x - (mMax mC - s)` of label `x` past the shared prefix cut
`mMax mC - s`. -/
@[expose] def mRem {m : ℕ} (s : ℕ) (mC : Fin m → ℕ) (x : Fin m) : ℕ :=
  mC x - (mMax mC - s)

/-- Number of `(spill, rem)` pairs assigned to label `x`. -/
@[expose] def blockSize {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) (x : Fin m) : ℕ :=
  kC x * 2 ^ mRem s mC x

/-- Total packed universe size `Z = ∑ x, kC x * 2 ^ mRem s mC x`. -/
@[expose] def totalSize {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) : ℕ :=
  ∑ x : Fin m, blockSize s mC kC x

/-- Starting offset of label `x`'s block in `[0, totalSize s mC kC]` (equal to `totalSize` for a
trailing empty block), reusing `Cslib.Packing.offset` in label order. -/
@[expose] def off {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) (x : Fin m) : ℕ :=
  Cslib.Packing.offset (blockSize s mC kC) id x

/-- Every label's memory length is at most `mMax mC`. -/
theorem le_mMax {m : ℕ} (mC : Fin m → ℕ) (x : Fin m) : mC x ≤ mMax mC :=
  Finset.le_sup (f := mC) (Finset.mem_univ x)

/-- Every label's remainder width is at most `s`, including when `mMax mC < s`. -/
theorem mRem_le {m : ℕ} (s : ℕ) (mC : Fin m → ℕ) (x : Fin m) : mRem s mC x ≤ s := by
  have h := le_mMax mC x
  dsimp only [mRem]
  omega

/-- Label `0` starts at offset `0`. -/
theorem off_zero {m : ℕ} (hm : 0 < m) (s : ℕ) (mC kC : Fin m → ℕ) :
    off s mC kC ⟨0, hm⟩ = 0 := by
  dsimp only [off]
  rw [Cslib.Packing.offset_id_eq_sum]
  exact Finset.sum_eq_zero fun j _ => j.elim0

/-- Consecutive block offsets advance by `blockSize`. -/
theorem off_succ {m i : ℕ} (hi : i + 1 < m) (s : ℕ) (mC kC : Fin m → ℕ) :
    off s mC kC ⟨i + 1, hi⟩ =
      off s mC kC ⟨i, Nat.lt_of_succ_lt hi⟩ +
        blockSize s mC kC ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  dsimp only [off]
  rw [Cslib.Packing.offset_id_eq_sum, Cslib.Packing.offset_id_eq_sum, Fin.sum_univ_castSucc]
  rfl

/-- Every block ends at or below `totalSize s mC kC`. -/
theorem off_add_blockSize_le {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) (x : Fin m) :
    off s mC kC x + blockSize s mC kC x ≤ totalSize s mC kC :=
  Cslib.Packing.offset_add_le_sum (blockSize s mC kC) id x

/-! ## Packing bijection and spillover encoding -/

/-- Valid `(label, spill, rem)` payload for a prefix-spillover layout. Storing `spill` and `rem` as
`ℕ` with side-condition proofs keeps extensionality free of heterogeneous equality. -/
@[ext]
structure Entry {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) where
  /-- Block label index in `Fin m`. -/
  label : Fin m
  /-- Spillover index for `label`. -/
  spill : ℕ
  /-- Remainder value representing the `mRem s mC label` bits past `mMax mC - s`. -/
  rem : ℕ
  /-- The spillover index lies strictly below `kC label`. -/
  spill_lt : spill < kC label
  /-- The remainder value fits in `mRem s mC label` bits. -/
  rem_lt : rem < 2 ^ mRem s mC label

/-- Computable bijection between valid `Entry` records and `Fin (totalSize s mC kC)`, built from
`finSigmaFinEquiv` and `finProdFinEquiv`. -/
@[expose] def packEquiv {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) :
    Entry s mC kC ≃ Fin (totalSize s mC kC) where
  toFun e :=
    finSigmaFinEquiv (n := blockSize s mC kC)
      ⟨e.label,
        finProdFinEquiv (m := kC e.label) (n := 2 ^ mRem s mC e.label)
          (⟨e.spill, e.spill_lt⟩, ⟨e.rem, e.rem_lt⟩)⟩
  invFun z :=
    let p := (finSigmaFinEquiv (n := blockSize s mC kC)).symm z
    let q := (finProdFinEquiv (m := kC p.1) (n := 2 ^ mRem s mC p.1)).symm p.2
    ⟨p.1, q.1.val, q.2.val, q.1.isLt, q.2.isLt⟩
  left_inv e := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    dsimp only
    let p := (finSigmaFinEquiv (n := blockSize s mC kC)).symm z
    have hp : finSigmaFinEquiv p = (z : Fin (∑ i, blockSize s mC kC i)) :=
      finSigmaFinEquiv.apply_symm_apply z
    refine Fin.ext (Eq.trans ?_ (congrArg Fin.val hp))
    have hq : finProdFinEquiv (m := kC p.1) (n := 2 ^ mRem s mC p.1)
        ((finProdFinEquiv (m := kC p.1) (n := 2 ^ mRem s mC p.1)).symm p.2) = p.2 :=
      finProdFinEquiv.apply_symm_apply p.2
    exact congrArg Fin.val (congrArg (fun x => finSigmaFinEquiv ⟨p.1, x⟩) hq)

/-- Direct-lookup label assigned to packed index `z : Fin (totalSize s mC kC)`. -/
@[expose] def decTab {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ)
    (z : Fin (totalSize s mC kC)) : Fin m :=
  ((packEquiv s mC kC).symm z).label

/-- Arithmetic formula for `packEquiv`: `off x + spill * 2 ^ mRem x + rem`. -/
theorem packEquiv_apply_val {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) (e : Entry s mC kC) :
    (packEquiv s mC kC e).val =
      off s mC kC e.label + e.spill * 2 ^ mRem s mC e.label + e.rem := by
  dsimp only [off]
  change (finSigmaFinEquiv (n := blockSize s mC kC)
    ⟨e.label, finProdFinEquiv (m := kC e.label) (n := 2 ^ mRem s mC e.label)
      (⟨e.spill, e.spill_lt⟩, ⟨e.rem, e.rem_lt⟩)⟩).val = _
  rw [finSigmaFinEquiv_apply, Cslib.Packing.offset_id_eq_sum]
  change (∑ i : Fin e.label.val, blockSize s mC kC (Fin.castLE e.label.isLt.le i)) +
      (e.rem + 2 ^ mRem s mC e.label * e.spill) = _
  rw [Nat.mul_comm (2 ^ mRem s mC e.label) e.spill]
  omega

/-- `decTab` returns `x` if and only if `z.val` falls in `x`'s half-open block interval. -/
theorem decTab_eq_iff {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ)
    (z : Fin (totalSize s mC kC)) (x : Fin m) :
    decTab s mC kC z = x ↔
      off s mC kC x ≤ z.val ∧ z.val < off s mC kC x + blockSize s mC kC x := by
  set e := (packEquiv s mC kC).symm z
  have hz : z.val = off s mC kC e.label + e.spill * 2 ^ mRem s mC e.label + e.rem := by
    have he := congrArg Fin.val ((packEquiv s mC kC).apply_symm_apply z)
    rw [← he, packEquiv_apply_val]
  have hlt_block : e.spill * 2 ^ mRem s mC e.label + e.rem < blockSize s mC kC e.label := by
    have h1 : (e.spill + 1) * 2 ^ mRem s mC e.label ≤ kC e.label * 2 ^ mRem s mC e.label :=
      Nat.mul_le_mul_right _ e.spill_lt
    have hrem := e.rem_lt
    rw [Nat.add_one_mul] at h1
    dsimp only [blockSize]
    omega
  constructor
  · intro h
    change e.label = x at h
    subst h
    omega
  · rintro ⟨hlo, hhi⟩
    change e.label = x
    rcases lt_trichotomy e.label x with hlt | heq | hgt
    · have hsep := Cslib.Packing.offset_add_le_offset (blockSize s mC kC) id hlt
      change off s mC kC e.label + blockSize s mC kC e.label ≤ off s mC kC x at hsep
      omega
    · exact heq
    · have hsep := Cslib.Packing.offset_add_le_offset (blockSize s mC kC) id hgt
      change off s mC kC x + blockSize s mC kC x ≤ off s mC kC e.label at hsep
      omega

/-- Arithmetic unpacking of `spill` and `rem` from `z.val - off (decTab z)`. -/
theorem packEquiv_symm_fields {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ)
    (z : Fin (totalSize s mC kC)) :
    let e := (packEquiv s mC kC).symm z
    let x := decTab s mC kC z
    let rel := z.val - off s mC kC x
    e.spill = rel / 2 ^ mRem s mC x ∧ e.rem = rel % 2 ^ mRem s mC x := by
  intro e x rel
  have hx : e.label = x := rfl
  have hz : z.val = off s mC kC x + e.spill * 2 ^ mRem s mC x + e.rem := by
    have he := congrArg Fin.val ((packEquiv s mC kC).apply_symm_apply z)
    rw [← he, packEquiv_apply_val, hx]
  have hrel : rel = e.spill * 2 ^ mRem s mC x + e.rem := by
    dsimp only [rel]
    omega
  have hpos : 0 < 2 ^ mRem s mC x := Nat.two_pow_pos _
  have hrem : e.rem < 2 ^ mRem s mC x := hx ▸ e.rem_lt
  rw [hrel, Nat.mul_comm e.spill, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  exact ⟨rfl, rfl⟩

/-- Encode an `Entry` into a `(k*, m*)` spillover pair with parameter `r` via `packEquiv` and
`Spillover.encode`. -/
@[expose] def encode {m : ℕ} (r s : ℕ) (mC kC : Fin m → ℕ) (e : Entry s mC kC) :
    Fin (Spillover.spillUniv (totalSize s mC kC) r) ×
      Fin (2 ^ Spillover.memBits (totalSize s mC kC) r) :=
  Spillover.encode r (packEquiv s mC kC e)

/-- Checked partial inverse of `encode`, returning `none` when `Spillover.decodeVal km` lies at or
above `totalSize s mC kC`. -/
@[expose] def decode? {m : ℕ} (r s : ℕ) (mC kC : Fin m → ℕ)
    (km : Fin (Spillover.spillUniv (totalSize s mC kC) r) ×
      Fin (2 ^ Spillover.memBits (totalSize s mC kC) r)) :
    Option (Entry s mC kC) :=
  (Spillover.decode? r km).map (packEquiv s mC kC).symm

/-- `decode?` recovers every encoded `Entry`. -/
@[simp] theorem decode?_encode {m : ℕ} (r s : ℕ) (mC kC : Fin m → ℕ) (e : Entry s mC kC) :
    decode? r s mC kC (encode r s mC kC e) = some e := by
  dsimp only [decode?, encode]
  rw [Spillover.decode?_encode, Option.map_some, Equiv.symm_apply_apply]

/-- `decode?` returns `some e` if and only if `encode` sends `e` to `km`. -/
theorem decode?_eq_some_iff {m : ℕ} (r s : ℕ) (mC kC : Fin m → ℕ)
    (km : Fin (Spillover.spillUniv (totalSize s mC kC) r) ×
      Fin (2 ^ Spillover.memBits (totalSize s mC kC) r))
    (e : Entry s mC kC) :
    decode? r s mC kC km = some e ↔ encode r s mC kC e = km := by
  dsimp only [decode?, encode]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact (Spillover.decode?_eq_some_iff r km a).mp ha
  · intro h
    refine ⟨packEquiv s mC kC e, (Spillover.decode?_eq_some_iff r km _).mpr h, ?_⟩
    exact Equiv.symm_apply_apply _ e

/-- `encode` is injective on `Entry s mC kC`. -/
theorem encode_injective {m : ℕ} (r s : ℕ) (mC kC : Fin m → ℕ) :
    Function.Injective (encode r s mC kC) :=
  (Spillover.encode_injective (X := totalSize s mC kC) r).comp (packEquiv s mC kC).injective

/-! ## Universe-size and redundancy bounds -/

/-- The padded universe `totalSize * 2 ^ (mMax mC - s)` covers `∑ x, kC x * 2 ^ mC x`. -/
theorem sum_le_totalSize_mul_two_pow {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) :
    (∑ x, kC x * 2 ^ mC x) ≤ totalSize s mC kC * 2 ^ (mMax mC - s) := by
  dsimp only [totalSize, blockSize]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Nat.mul_assoc, ← Nat.pow_add]
  refine Nat.mul_le_mul_left (kC x) (Nat.pow_le_pow_right Nat.two_pos ?_)
  dsimp only [mRem]
  omega

/-- `totalSize` is at most `(∑ x, kC x) * 2 ^ s`. -/
theorem totalSize_le_mul_two_pow {m : ℕ} (s : ℕ) (mC kC : Fin m → ℕ) :
    totalSize s mC kC ≤ (∑ x, kC x) * 2 ^ s := by
  dsimp only [totalSize, blockSize]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  exact Nat.mul_le_mul_left (kC x) (Nat.pow_le_pow_right Nat.two_pos (mRem_le s mC x))

/-- When `s ≤ mMax mC` and some active label attains `mMax mC`, `2 ^ s ≤ totalSize s mC kC`. -/
theorem two_pow_le_totalSize {m s : ℕ} (mC kC : Fin m → ℕ)
    (hs : s ≤ mMax mC) (hmax : ∃ x, mC x = mMax mC ∧ 1 ≤ kC x) :
    2 ^ s ≤ totalSize s mC kC := by
  obtain ⟨x, hxm, hxk⟩ := hmax
  have hrem : mRem s mC x = s := by
    dsimp only [mRem]
    omega
  calc 2 ^ s = 1 * 2 ^ mRem s mC x := by rw [hrem, Nat.one_mul]
    _ ≤ kC x * 2 ^ mRem s mC x := Nat.mul_le_mul_right _ hxk
    _ ≤ totalSize s mC kC :=
      Finset.single_le_sum (f := fun y => blockSize s mC kC y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

/-- When `r ≤ 2 ^ s`, `s ≤ mMax mC`, and some active label attains `mMax mC`, the resulting
spillover universe is at least `r`. -/
theorem le_spillUniv_of_le {m r s : ℕ} (mC kC : Fin m → ℕ)
    (hr : r ≤ 2 ^ s) (hs : s ≤ mMax mC) (hmax : ∃ x, mC x = mMax mC ∧ 1 ≤ kC x) :
    r ≤ Spillover.spillUniv (totalSize s mC kC) r :=
  Spillover.le_spillUniv_of_le (hr.trans (two_pow_le_totalSize mC kC hs hmax))

/-- When `1 ≤ r`, `s ≤ mMax mC`, and some label attaining `mMax mC` has `r ≤ kC x`, the spillover
memory width `M*` is at least `s`. -/
theorem s_le_memBits {m r s : ℕ} (mC kC : Fin m → ℕ)
    (hr : 1 ≤ r) (hs : s ≤ mMax mC) (hmax : ∃ x, mC x = mMax mC ∧ r ≤ kC x) :
    s ≤ Spillover.memBits (totalSize s mC kC) r := by
  obtain ⟨x, hxm, hxk⟩ := hmax
  have hrem : mRem s mC x = s := by
    dsimp only [mRem]
    omega
  have hle : 2 ^ s * r ≤ totalSize s mC kC := calc
    2 ^ s * r = r * 2 ^ mRem s mC x := by rw [hrem, Nat.mul_comm]
    _ ≤ kC x * 2 ^ mRem s mC x := Nat.mul_le_mul_right _ hxk
    _ ≤ totalSize s mC kC :=
      Finset.single_le_sum (f := fun y => blockSize s mC kC y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  exact Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.le_div_iff_mul_le hr).mpr hle)

/-- Multiplicative `ℕ` bound on short-block padding:
`r * (Z * 2 ^ (mMax mC - s)) ≤ (r + 1) * ∑ x, kC x * 2 ^ mC x`. Holds even when `mMax mC < s`
(where `mMax mC - s = 0` and no label is padded). -/
theorem mul_totalSize_le {m r s : ℕ} (mC kC : Fin m → ℕ)
    (hmax : ∃ x, mC x = mMax mC ∧ 1 ≤ kC x)
    (hshort : r * (∑ x with mC x < mMax mC - s, kC x) ≤ 2 ^ s) :
    r * (totalSize s mC kC * 2 ^ (mMax mC - s)) ≤ (r + 1) * ∑ x, kC x * 2 ^ mC x := by
  obtain ⟨x₀, hxm, hxk⟩ := hmax
  have hmax_le : 2 ^ mMax mC ≤ ∑ x, kC x * 2 ^ mC x := calc
    2 ^ mMax mC = 1 * 2 ^ mC x₀ := by rw [hxm, Nat.one_mul]
    _ ≤ kC x₀ * 2 ^ mC x₀ := Nat.mul_le_mul_right _ hxk
    _ ≤ ∑ x, kC x * 2 ^ mC x :=
      Finset.single_le_sum (f := fun x => kC x * 2 ^ mC x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₀)
  have hsplit : totalSize s mC kC * 2 ^ (mMax mC - s) =
      (∑ x with mC x < mMax mC - s, kC x) * 2 ^ (mMax mC - s) +
        ∑ x with ¬ mC x < mMax mC - s, kC x * 2 ^ mC x := by
    dsimp only [totalSize, blockSize]
    rw [Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => mC x < mMax mC - s), Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
      (Finset.sum_congr rfl fun x hx => ?_)
    · have hrem : mRem s mC x = 0 := by
        have hlt := (Finset.mem_filter.mp hx).2
        dsimp only [mRem]
        omega
      rw [hrem, Nat.pow_zero, Nat.mul_one]
    · have hge : mMax mC - s ≤ mC x := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
      have hrem : mRem s mC x + (mMax mC - s) = mC x := by
        dsimp only [mRem]
        omega
      rw [Nat.mul_assoc, ← Nat.pow_add, hrem]
  have hshort_mul : r * ((∑ x with mC x < mMax mC - s, kC x) * 2 ^ (mMax mC - s)) ≤
      2 ^ mMax mC := by
    rcases le_or_gt s (mMax mC) with hs | hs
    · calc r * ((∑ x with mC x < mMax mC - s, kC x) * 2 ^ (mMax mC - s))
          = (r * ∑ x with mC x < mMax mC - s, kC x) * 2 ^ (mMax mC - s) := by
            rw [Nat.mul_assoc]
        _ ≤ 2 ^ s * 2 ^ (mMax mC - s) := Nat.mul_le_mul_right _ hshort
        _ = 2 ^ mMax mC := by rw [← Nat.pow_add, Nat.add_sub_cancel' hs]
    · have hempty : (Finset.univ.filter fun x => mC x < mMax mC - s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        omega
      rw [hempty, Finset.sum_empty, Nat.zero_mul, Nat.mul_zero]
      exact Nat.zero_le _
  have hlong_le : ∑ x with ¬ mC x < mMax mC - s, kC x * 2 ^ mC x ≤ ∑ x, kC x * 2 ^ mC x :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [hsplit, Nat.mul_add]
  have := Nat.mul_le_mul_left r hlong_le
  rw [Nat.add_one_mul]
  omega

/-- Multiplicative `ℕ` redundancy bound for prefix-spillover encoding (combining short-block
padding with `Spillover.mul_spillUniv_mul_two_pow_le`). Holds for all `s` (including `mMax mC < s`)
and all `r` (including `r = 0`). -/
theorem mul_spill_le {m r s : ℕ} (mC kC : Fin m → ℕ)
    (hmax : ∃ x, mC x = mMax mC ∧ 1 ≤ kC x)
    (hshort : r * (∑ x with mC x < mMax mC - s, kC x) ≤ 2 ^ s) :
    let Z := totalSize s mC kC
    r ^ 2 * (Spillover.spillUniv Z r * 2 ^ (mMax mC - s + Spillover.memBits Z r)) ≤
      (r + 1) ^ 2 * ∑ x, kC x * 2 ^ mC x := by
  intro Z
  have h1 := Spillover.mul_spillUniv_mul_two_pow_le Z r
  have h2 := mul_totalSize_le mC kC hmax hshort
  calc r ^ 2 * (Spillover.spillUniv Z r * 2 ^ (mMax mC - s + Spillover.memBits Z r))
      = r * (r * (Spillover.spillUniv Z r * 2 ^ Spillover.memBits Z r) *
          2 ^ (mMax mC - s)) := by
        rw [Nat.add_comm (mMax mC - s) (Spillover.memBits Z r), Nat.pow_add, Nat.pow_two,
          ← Nat.mul_assoc (Spillover.spillUniv Z r) (2 ^ Spillover.memBits Z r),
          Nat.mul_assoc r r,
          ← Nat.mul_assoc r (Spillover.spillUniv Z r * 2 ^ Spillover.memBits Z r)]
    _ ≤ r * ((r + 1) * Z * 2 ^ (mMax mC - s)) :=
        Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ h1)
    _ = (r + 1) * (r * (Z * 2 ^ (mMax mC - s))) := by
        rw [Nat.mul_assoc (r + 1) Z, Nat.mul_left_comm r (r + 1)]
    _ ≤ (r + 1) * ((r + 1) * ∑ x, kC x * 2 ^ mC x) := Nat.mul_le_mul_left (r + 1) h2
    _ = (r + 1) ^ 2 * ∑ x, kC x * 2 ^ mC x := by
        rw [← Nat.mul_assoc, Nat.pow_two]

/-! ## Mixed-radix spillover packing via prefix products -/

/-- Prefix product `∏ j < i, rad j` of mixed-radix bases, matching the little-endian weights of
Mathlib's `finPiFinEquiv`. -/
@[expose] def kPref {B : ℕ} (rad : Fin B → ℕ) (i : Fin B) : ℕ :=
  ∏ j : Fin i.val, rad (Fin.castLE i.isLt.le j)

/-- Extract the `i`-th mixed-radix digit of `code` from `kPref rad i` and `rad i`. At zero radix
or zero prefix product, follows Lean's totalized `x / 0 = 0` and `x % 0 = x`. -/
@[expose] def spillDigit {B : ℕ} (rad : Fin B → ℕ) (code : ℕ) (i : Fin B) : ℕ :=
  (code / kPref rad i) % rad i

/-- Replace coordinate `i`'s radix `rad i` with `newRad` and its digit with `newVal` in a
little-endian mixed-radix code, keeping all digits at `j ≠ i` unchanged when `newVal < newRad` and
`code < ∏ j, rad j`. At zero radix or zero prefix product, follows Lean's totalized `x / 0 = 0`
and `x % 0 = x`. -/
@[expose] def replaceSpill {B : ℕ} (rad : Fin B → ℕ) (code : ℕ) (i : Fin B)
    (newRad newVal : ℕ) : ℕ :=
  let p := kPref rad i
  let lo := code % p
  let hi := (code / p) / rad i
  lo + p * (newVal + newRad * hi)

/-- The prefix product at index `0` is `1`. -/
theorem kPref_zero {B : ℕ} (hB : 0 < B) (rad : Fin B → ℕ) :
    kPref rad ⟨0, hB⟩ = 1 :=
  Finset.prod_eq_one fun j _ => j.elim0

/-- Consecutive prefix products multiply by `rad ⟨i, _⟩`. -/
theorem kPref_succ {B i : ℕ} (hi : i + 1 < B) (rad : Fin B → ℕ) :
    kPref rad ⟨i + 1, hi⟩ =
      kPref rad ⟨i, Nat.lt_of_succ_lt hi⟩ * rad ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  dsimp only [kPref]
  rw [Fin.prod_univ_castSucc]
  rfl

/-- When every radix is positive, `kPref rad i * rad i` does not exceed the full product. -/
theorem kPref_mul_le_prod {B : ℕ} {rad : Fin B → ℕ} (hpos : ∀ j, 1 ≤ rad j) (i : Fin B) :
    kPref rad i * rad i ≤ ∏ j, rad j := by
  have hmap : kPref rad i = ∏ j ∈ Finset.univ.filter (· < i), rad j := by
    dsimp only [kPref]
    rw [show (∏ j : Fin i.val, rad (Fin.castLE i.isLt.le j)) =
        ∏ j ∈ Finset.univ.map (Fin.castLEEmb i.isLt.le), rad j from by
      rw [Finset.prod_map]
      rfl]
    congr 1
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ k.isLt, fun h => ⟨⟨j.val, h⟩, Fin.ext rfl⟩⟩
  have hnot : i ∉ Finset.univ.filter (· < i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hmap, Nat.mul_comm, ← Finset.prod_insert hnot, ← Finset.prod_sdiff (Finset.subset_univ _)]
  exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun j _ => hpos j)

/-- For a positive radix `rad i`, `spillDigit` lies strictly below `rad i`. -/
theorem spillDigit_lt {B : ℕ} {rad : Fin B → ℕ} (code : ℕ) {i : Fin B} (hpos : 0 < rad i) :
    spillDigit rad code i < rad i :=
  Nat.mod_lt _ hpos

/-- `spillDigit` recovers coordinate `i` of a tuple packed by `finPiFinEquiv`. -/
theorem spillDigit_finPiFinEquiv {B : ℕ} {rad : Fin B → ℕ}
    (ks : ∀ j : Fin B, Fin (rad j)) (i : Fin B) :
    spillDigit rad (finPiFinEquiv ks).val i = (ks i).val :=
  congrArg (fun f => (f i).val) (finPiFinEquiv.symm_apply_apply ks)

private theorem kPref_succ_cons {B : ℕ} (rad : Fin (B + 1) → ℕ) (i : Fin B) :
    kPref rad i.succ = rad 0 * kPref (rad ∘ Fin.succ) i := by
  dsimp only [kPref, Fin.val_succ]
  rw [Fin.prod_univ_succ]
  rfl

private theorem finPiFinEquiv_succ {B : ℕ} {rad : Fin (B + 1) → ℕ}
    (ks : ∀ j : Fin (B + 1), Fin (rad j)) :
    (finPiFinEquiv ks).val =
      (ks 0).val + rad 0 * (finPiFinEquiv (fun j : Fin B => ks j.succ)).val := by
  rw [finPiFinEquiv_apply, Fin.sum_univ_succ, finPiFinEquiv_apply, Finset.mul_sum]
  have h0 : ∏ j : Fin (0 : Fin (B + 1)).val, rad (Fin.castLE (Fin.is_lt _).le j) = 1 :=
    Finset.prod_eq_one fun j _ => j.elim0
  rw [h0, Nat.mul_one]
  refine congrArg ((ks 0).val + ·) (Finset.sum_congr rfl fun j _ => ?_)
  change (ks j.succ).val * kPref rad j.succ = rad 0 * ((ks j.succ).val * kPref (rad ∘ Fin.succ) j)
  rw [kPref_succ_cons, Nat.mul_left_comm]

private theorem mod_mul_add {a r c p : ℕ} (ha : a < r) :
    (a + r * c) % (r * p) = a + r * (c % p) := by
  rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- `replaceSpill` updates both the radix and the digit at coordinate `i` of a `finPiFinEquiv`
code while preserving all other coordinates. -/
theorem replaceSpill_finPiFinEquiv {B : ℕ} {rad rad' : Fin B → ℕ}
    (ks : ∀ j : Fin B, Fin (rad j)) (ks' : ∀ j : Fin B, Fin (rad' j)) (i : Fin B)
    (hrad : ∀ j, j ≠ i → rad' j = rad j)
    (hks : ∀ j, j ≠ i → (ks' j).val = (ks j).val) :
    replaceSpill rad (finPiFinEquiv ks).val i (rad' i) (ks' i).val =
      (finPiFinEquiv ks').val := by
  induction B with
  | zero => exact i.elim0
  | succ B ih =>
    rw [finPiFinEquiv_succ ks, finPiFinEquiv_succ ks']
    refine Fin.cases (motive := fun i =>
      (∀ j, j ≠ i → rad' j = rad j) → (∀ j, j ≠ i → (ks' j).val = (ks j).val) →
      replaceSpill rad ((ks 0).val + rad 0 * (finPiFinEquiv fun j => ks j.succ).val)
        i (rad' i) (ks' i).val =
      (ks' 0).val + rad' 0 * (finPiFinEquiv fun j => ks' j.succ).val) ?_ ?_ i hrad hks
    · intro hrad0 hks0
      have htail : (finPiFinEquiv fun j : Fin B => ks' j.succ).val =
          (finPiFinEquiv fun j : Fin B => ks j.succ).val := by
        rw [finPiFinEquiv_apply, finPiFinEquiv_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hks0 j.succ (Fin.succ_ne_zero j)]
        congr 1
        exact Finset.prod_congr rfl fun _ _ => hrad0 _ (Fin.succ_ne_zero _)
      have hr0 : 0 < rad 0 := Nat.zero_lt_of_lt (ks 0).isLt
      have hk0 : kPref rad 0 = 1 := kPref_zero (Nat.zero_lt_succ B) rad
      dsimp only [replaceSpill]
      rw [hk0, Nat.mod_one, Nat.div_one,
        Nat.mul_comm (rad 0), Nat.add_mul_div_right _ _ hr0,
        Nat.div_eq_of_lt (ks 0).isLt, Nat.zero_add, Nat.zero_add, Nat.one_mul, htail]
    · intro i' hrad_s hks_s
      have h0ne : (0 : Fin (B + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      rw [hks_s 0 h0ne, hrad_s 0 h0ne]
      have hih := ih (rad := rad ∘ Fin.succ) (rad' := rad' ∘ Fin.succ)
        (fun j => ks j.succ) (fun j => ks' j.succ) i'
        (fun j hj => hrad_s j.succ (fun h => hj (Fin.succ_injective _ h)))
        (fun j hj => hks_s j.succ (fun h => hj (Fin.succ_injective _ h)))
      have hr0 : 0 < rad 0 := Nat.zero_lt_of_lt (ks 0).isLt
      have hdiv : ((ks 0).val + rad 0 * (finPiFinEquiv fun j => ks j.succ).val) /
          (rad 0 * kPref (rad ∘ Fin.succ) i') =
          (finPiFinEquiv fun j => ks j.succ).val / kPref (rad ∘ Fin.succ) i' := by
        rw [← Nat.div_div_eq_div_mul, Nat.mul_comm (rad 0),
          Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt (ks 0).isLt, Nat.zero_add]
      dsimp only [replaceSpill] at hih ⊢
      rw [kPref_succ_cons, mod_mul_add (ks 0).isLt, hdiv]
      change (ks 0).val + rad 0 * ((finPiFinEquiv fun j => ks j.succ).val %
          kPref (rad ∘ Fin.succ) i') +
          (rad 0 * kPref (rad ∘ Fin.succ) i') * ((ks' i'.succ).val + (rad' ∘ Fin.succ) i' *
            ((finPiFinEquiv fun j => ks j.succ).val / kPref (rad ∘ Fin.succ) i' /
              (rad ∘ Fin.succ) i')) = _
      rw [Nat.mul_assoc (rad 0) (kPref (rad ∘ Fin.succ) i'), Nat.add_assoc ((ks 0).val),
        ← Nat.mul_add, hih]

private theorem replaceSpill_eq_finPiFinEquiv_update {B : ℕ} {rad : Fin B → ℕ} {code : ℕ}
    (i : Fin B) {newRad newVal : ℕ} (hcode : code < ∏ j, rad j) (hval : newVal < newRad) :
    let ks := finPiFinEquiv.symm ⟨code, hcode⟩
    let rad' := Function.update rad i newRad
    let ks' : ∀ j : Fin B, Fin (rad' j) := fun j =>
      if h : j = i then
        Fin.cast (by
          dsimp only [rad']
          rw [h, Function.update_self]) ⟨newVal, hval⟩
      else
        Fin.cast (by
          dsimp only [rad']
          rw [Function.update_of_ne h]) (ks j)
    replaceSpill rad code i newRad newVal = (finPiFinEquiv ks').val := by
  intro ks rad' ks'
  have hcode_eq : (finPiFinEquiv ks).val = code :=
    congrArg Fin.val (finPiFinEquiv.apply_symm_apply ⟨code, hcode⟩)
  have hrad_i : rad' i = newRad := Function.update_self i newRad rad
  have hval_i : (ks' i).val = newVal := by
    dsimp only [ks']
    rw [dite_eq_left rfl]
    rfl
  rw [← hcode_eq, ← hrad_i, ← hval_i]
  refine replaceSpill_finPiFinEquiv ks ks' i (fun j hj => Function.update_of_ne hj newRad rad)
    (fun j hj => ?_)
  dsimp only [ks']
  rw [dite_eq_right hj]
  rfl

/-- `replaceSpill` keeps a valid mixed-radix code strictly below the updated radix product. -/
theorem replaceSpill_lt {B : ℕ} {rad : Fin B → ℕ} {code : ℕ} (i : Fin B)
    {newRad newVal : ℕ} (hcode : code < ∏ j, rad j) (hval : newVal < newRad) :
    replaceSpill rad code i newRad newVal < ∏ j, Function.update rad i newRad j := by
  rw [replaceSpill_eq_finPiFinEquiv_update i hcode hval]
  exact (finPiFinEquiv _).isLt

/-- Reading any coordinate after `replaceSpill` returns `newVal` at `i` and the prior digit
elsewhere. -/
theorem spillDigit_replaceSpill {B : ℕ} {rad : Fin B → ℕ} {code : ℕ} (i j : Fin B)
    {newRad newVal : ℕ} (hcode : code < ∏ k, rad k) (hval : newVal < newRad) :
    spillDigit (Function.update rad i newRad) (replaceSpill rad code i newRad newVal) j =
      if j = i then newVal else spillDigit rad code j := by
  rw [replaceSpill_eq_finPiFinEquiv_update i hcode hval, spillDigit_finPiFinEquiv]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, dite_eq_left rfl]
    rfl
  · rw [ite_eq_right hji, dite_eq_right hji]
    have hcode_eq : (finPiFinEquiv (finPiFinEquiv.symm ⟨code, hcode⟩)).val = code :=
      congrArg Fin.val (finPiFinEquiv.apply_symm_apply ⟨code, hcode⟩)
    change (finPiFinEquiv.symm ⟨code, hcode⟩ j).val = spillDigit rad code j
    rw [← spillDigit_finPiFinEquiv (finPiFinEquiv.symm ⟨code, hcode⟩) j, hcode_eq]

/-! ## Boundary witnesses -/

/-- Boundary witness: `m = 0` yields `mMax = 0` and `totalSize = 0`, and `replaceSpill` updates
both digit and radix on a concrete 3-tuple `(1, 2, 1)` under radices `(2, 3, 4) → (2, 5, 4)`. -/
private example :
    let rad : Fin 3 → ℕ := fun i => if i.val = 0 then 2 else if i.val = 1 then 3 else 4
    mMax (Fin.elim0 : Fin 0 → ℕ) = 0 ∧
      totalSize 3 (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 = 0 ∧
      replaceSpill rad (1 + 2 * 2 + 6 * 1) 1 5 4 = 1 + 2 * 4 + 10 * 1 := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Non-vacuity witness on a 4-label layout with leading and trailing inactive labels, a short
padded block (`mC 1 = 1 < 4 - 2`), and a maximum block (`mC 2 = 4`, `kC 2 = 2`), exercising
`encode`/`decode?` (including an out-of-range `none`), `off = totalSize` on the trailing empty
block, `mMax < s`, `s_le_memBits`, and `mul_spill_le`. -/
private example :
    let mC : Fin 4 → ℕ := fun i => if i.val = 1 then 1 else if i.val = 2 then 4 else 0
    let kC : Fin 4 → ℕ := fun i => if i.val = 1 then 1 else if i.val = 2 then 2 else 0
    let Z := totalSize 2 mC kC
    let e : Entry 2 mC kC := ⟨2, 1, 3, by decide, by decide⟩
    Z = 9 ∧ off 2 mC kC 3 = Z ∧ totalSize 5 mC kC = 34 ∧
      decode? 2 2 mC kC (encode 2 2 mC kC e) = some e ∧
      (decode? 2 2 mC kC (⟨2, by decide⟩, ⟨1, by decide⟩)).isNone = true ∧
      2 ≤ Spillover.memBits Z 2 ∧
      2 ^ 2 * (Spillover.spillUniv Z 2 * 2 ^ (mMax mC - 2 + Spillover.memBits Z 2)) ≤
        (2 + 1) ^ 2 * ∑ x, kC x * 2 ^ mC x := by
  intro mC kC Z e
  exact ⟨by decide, by decide, by decide, decode?_encode 2 2 mC kC e, by decide,
    s_le_memBits mC kC (by decide) (by decide) ⟨2, by decide, by decide⟩,
    mul_spill_le mC kC ⟨2, by decide, by decide⟩ (by decide)⟩

end Cslib.DataStructure.Succinct.PrefixSpillover

end
