/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.TreeExtract
public import CslibFrontier.Crypto.Protocols.BulletproofRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Word-Level Bulletproofs Range Proof: Base Types and Vector-Relation Embeddings

Core word-level data types, `enc_structure` bit-string encodings, and unified `IsVectorRelation`
embeddings for the Bulletproofs range proof (`CslibFrontier/Crypto/Protocols/BulletproofRange.lean`)
over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.rangeParamsOfVec`: constructs algebraic range-proof
  `Params` from `F.generator d` and a flat vector of `2 * 2 ^ k + 2` generators
  `(gVec, hVec, h, u)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.RangeIPALeafWord`, `RangeIPAZNodeWord`, `RangeIPAYNodeWord`,
  `RangeIPATreeWord`, `encRangeIPALeafWord`, `encRangeIPAZNodeWord`, `encRangeIPAYNodeWord`,
  `encRangeIPATreeWord`, `Protocols.BulletproofRange.Tree.toWord`: word-level encodings of a
  range-proof transcript tree with `4 ^ k`-leaf IPA subtrees at every leaf.
* `Cslib.Crypto.PrimeOrderGroupFamily.RangeExtractResultWord`, `encRangeExtractResultWord`,
  `RangeExtractResultWord.opening?`, `RangeExtractResultWord.relation?`: word-level extraction
  output returning either an in-range opening `(v, γ)` or a unified `VectorRelWord`, with
  polynomial-time constructors and projections.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isVectorRelation_of_blindOrBase`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isVectorRelation_of_collision`: unified `IsVectorRelation`
  embeddings for all three failure branches (`.blindRelation`, `.baseRelation`, `.collision`) of
  `Protocols.BulletproofRange.ExtractResult`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA Protocols.BulletproofRange

variable (F : PrimeOrderGroupFamily)

/-! ### Flat generator vector to range-proof parameters -/

/-- Build typed `Params` from `F.generator d` and a flat vector of `2 * 2 ^ k + 2` generators
`(gVec, hVec, h, u)`. -/
@[expose] def rangeParamsOfVec (d : F.Desc) (k : ℕ)
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) : Params (F.Carrier d) k where
  g := F.generator d
  h := gens ⟨2 * 2 ^ k, by omega⟩
  gVec i := gens ⟨i.val, by omega⟩
  hVec i := gens ⟨2 ^ k + i.val, by omega⟩
  u := gens ⟨2 * 2 ^ k + 1, by omega⟩

/-! ### Word-level IPA leaf -/

/-- Word-level leaf of a Bulletproofs range-proof IPA tree: scalar responses `(τx, μ, tHat)`,
two scaling challenges `(w0, w1)`, and their corresponding `4 ^ k`-leaf `IPATreeWord`s. -/
@[ext] structure RangeIPALeafWord where
  /-- Aggregate polynomial blinding opening `τ_x`. -/
  τx : ℕ
  /-- Vector commitment blinding opening `μ`. -/
  μ : ℕ
  /-- Claimed inner product `t̂`. -/
  tHat : ℕ
  /-- First inner-product scaling challenge `w₀`. -/
  w0 : ℕ
  /-- Second inner-product scaling challenge `w₁`. -/
  w1 : ℕ
  /-- First `4 ^ k`-leaf IPA transcript tree. -/
  tree0 : IPATreeWord
  /-- Second `4 ^ k`-leaf IPA transcript tree. -/
  tree1 : IPATreeWord
  deriving DecidableEq

/-- Bit-string encoding of `RangeIPALeafWord`. -/
enc_structure encRangeIPALeafWord : RangeIPALeafWord where
  τx : encNat,
  μ : encNat,
  tHat : encNat,
  w0 : encNat,
  w1 : encNat,
  tree0 : encIPATreeWord,
  tree1 : encIPATreeWord

/-- Word-level `(y, z)`-node of a Bulletproofs range-proof transcript tree: commitments `(T₁, T₂)`,
three `x`-challenges, and three leaves. -/
@[ext] structure RangeIPAZNodeWord where
  /-- Encoded commitment `T₁`. -/
  T₁ : List Bool
  /-- Encoded commitment `T₂`. -/
  T₂ : List Bool
  /-- Three `x`-challenges. -/
  xs : List ℕ
  /-- Three leaves answering the three `x`-challenges. -/
  leaves : List RangeIPALeafWord
  deriving DecidableEq

/-- Word-level `y`-node of a Bulletproofs range-proof transcript tree: three `z`-challenges and
three `(y, z)`-nodes. -/
@[ext] structure RangeIPAYNodeWord where
  /-- Three `z`-challenges. -/
  zs : List ℕ
  /-- Three `(y, z)`-nodes answering the three `z`-challenges. -/
  zNodes : List RangeIPAZNodeWord
  deriving DecidableEq

/-- Word-level Bulletproofs range-proof transcript tree: root commitments `(A, S)`, `2 ^ k`
challenges `y`, and `2 ^ k` `y`-nodes. -/
@[ext] structure RangeIPATreeWord where
  /-- Encoded commitment `A`. -/
  A : List Bool
  /-- Encoded commitment `S`. -/
  S : List Bool
  /-- Challenges `y`. -/
  ys : List ℕ
  /-- Subtrees below each `y`. -/
  yNodes : List RangeIPAYNodeWord
  deriving DecidableEq

/-- Bit-string encoding of `RangeIPAZNodeWord`. -/
enc_structure encRangeIPAZNodeWord : RangeIPAZNodeWord where
  T₁ : encBits,
  T₂ : encBits,
  xs : (encList encNat),
  leaves : (encList encRangeIPALeafWord)

/-- Bit-string encoding of `RangeIPAYNodeWord`. -/
enc_structure encRangeIPAYNodeWord : RangeIPAYNodeWord where
  zs : (encList encNat),
  zNodes : (encList encRangeIPAZNodeWord)

/-- Bit-string encoding of `RangeIPATreeWord`. -/
enc_structure encRangeIPATreeWord : RangeIPATreeWord where
  A : encBits,
  S : encBits,
  ys : (encList encNat),
  yNodes : (encList encRangeIPAYNodeWord)

/-- Encode a typed `Tree` with `IPALeaf` leaves into `RangeIPATreeWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofRange.Tree.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k)) : RangeIPATreeWord where
  A := F.encode d t.A
  S := F.encode d t.S
  ys := List.ofFn fun j => (t.y j).val.val
  yNodes := List.ofFn fun j =>
    { zs := List.ofFn fun m => (t.z j m).val.val
      zNodes := List.ofFn fun m =>
        { T₁ := F.encode d (t.T₁ j m)
          T₂ := F.encode d (t.T₂ j m)
          xs := List.ofFn fun s => (t.x j m s).val
          leaves := List.ofFn fun s =>
            let lf := t.leaf j m s
            { τx := lf.τx.val
              μ := lf.μ.val
              tHat := lf.tHat.val
              w0 := (lf.vec.w 0).val.val
              w1 := (lf.vec.w 1).val.val
              tree0 := (lf.vec.tree 0).toWord F d
              tree1 := (lf.vec.tree 1).toWord F d } } }

/-- Output of the word-level range-proof tree extractor: either an opening `(v, γ)` of `V` or a
vector discrete-log relation `VectorRelWord` on `(F.generator d; gVec, hVec, h, u)`. -/
inductive RangeExtractResultWord where
  /-- Opening `(v, γ)` of `V` with `v < 2 ^ 2 ^ k`. -/
  | opening (v γ : ℕ)
  /-- Non-trivial linear relation on `(F.generator d; gVec, hVec, h, u)`. -/
  | relation (rel : VectorRelWord)
  deriving DecidableEq

private def RangeExtractResultWord.toSum :
    RangeExtractResultWord → (ℕ × ℕ) ⊕ VectorRelWord
  | .opening v γ => .inl (v, γ)
  | .relation rel => .inr rel

/-- Bit-string encoding of `RangeExtractResultWord`. -/
def encRangeExtractResultWord : RangeExtractResultWord ↪ List Bool where
  toFun r := encSum (encProd encNat encNat) encVectorRelWord r.toSum
  inj' a b h := by
    have hab := (encSum (encProd encNat encNat) encVectorRelWord).injective h
    cases a <;> cases b <;> simp_all [RangeExtractResultWord.toSum]

/-- `RangeExtractResultWord.opening` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_rangeExtractOpening :
    ComputableInPolyTime (fun p : ℕ × ℕ => RangeExtractResultWord.opening p.1 p.2)
      (encProd encNat encNat) encRangeExtractResultWord :=
  (ComputableInPolyTime.sumInl (encProd encNat encNat) encVectorRelWord).of_enc_eq fun _ => rfl

/-- `RangeExtractResultWord.relation` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_rangeExtractRelation :
    ComputableInPolyTime RangeExtractResultWord.relation
      encVectorRelWord encRangeExtractResultWord :=
  (ComputableInPolyTime.sumInr (encProd encNat encNat) encVectorRelWord).of_enc_eq fun _ => rfl

/-- Extract `some (v, γ)` when the extractor returned `.opening v γ`, else `none`. -/
@[expose] def RangeExtractResultWord.opening? : RangeExtractResultWord → Option (ℕ × ℕ)
  | .opening v γ => some (v, γ)
  | .relation _ => none

/-- Extract `some rel` when the extractor returned `.relation rel`, else `none`. -/
@[expose] def RangeExtractResultWord.relation? : RangeExtractResultWord → Option VectorRelWord
  | .opening _ _ => none
  | .relation rel => some rel

/-- `RangeExtractResultWord.opening?` preserves polynomial-time computability. -/
@[fun_prop] theorem computableInPolyTime_rangeExtractOpening? {α : Type} {enc : α ↪ List Bool}
    {r : α → RangeExtractResultWord}
    (hr : ComputableInPolyTime r enc encRangeExtractResultWord) :
    ComputableInPolyTime (fun a => (r a).opening?) enc
      (encSilentOption (encProd encNat encNat)) :=
  let hsum : ComputableInPolyTime (fun a => (r a).toSum) enc
      (encSum (encProd encNat encNat) encVectorRelWord) := hr.of_enc_eq fun _ => rfl
  (ComputableInPolyTime.sumGetLeft? hsum).of_enc_eq fun a => by cases r a <;> rfl

/-- `RangeExtractResultWord.relation?` preserves polynomial-time computability. -/
@[fun_prop] theorem computableInPolyTime_rangeExtractRelation? {α : Type} {enc : α ↪ List Bool}
    {r : α → RangeExtractResultWord}
    (hr : ComputableInPolyTime r enc encRangeExtractResultWord) :
    ComputableInPolyTime (fun a => (r a).relation?) enc (encSilentOption encVectorRelWord) :=
  let hsum : ComputableInPolyTime (fun a => (r a).toSum) enc
      (encSum (encProd encNat encNat) encVectorRelWord) := hr.of_enc_eq fun _ => rfl
  (ComputableInPolyTime.sumGetRight? hsum).of_enc_eq fun a => by cases r a <;> rfl

/-! ### Unified `IsVectorRelation` embedding for `(gVec, hVec, h)` and `(gVec, hVec, u)` -/

/-- Embed a non-trivial relation on `(gVec, hVec, h)` (`isBase = false`, `.blindRelation`) or
`(gVec, hVec, u)` (`isBase = true`, `.baseRelation`) into `IsVectorRelation` over
`(F.generator d; gVec, hVec, h, u)`. -/
theorem isVectorRelation_of_blindOrBase (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (isBase : Bool)
    {dec : IPABasisDecomp (ZMod (F.order d)) (2 ^ k)}
    (hne : dec ≠ ⟨0, 0, 0⟩)
    (hsum : ipaBasisCommit
      ⟨(F.rangeParamsOfVec d k gens).gVec, (F.rangeParamsOfVec d k gens).hVec,
        if isBase then (F.rangeParamsOfVec d k gens).u else (F.rangeParamsOfVec d k gens).h⟩
      dec = 0) :
    F.IsVectorRelation d gens
      ⟨0, dec.toWord.a ++ dec.toWord.b ++
        if isBase then [0, dec.toWord.z] else [dec.toWord.z, 0]⟩ := by
  set ab : List ℕ := dec.toWord.a ++ dec.toWord.b
  set tail : List ℕ := if isBase then [0, dec.toWord.z] else [dec.toWord.z, 0]
  set w : List ℕ := ab ++ tail
  have hlenab : ab.length = 2 * 2 ^ k := by simp [ab, IPABasisDecomp.toWord, two_mul]
  have hlen : w.length = 2 * 2 ^ k + 2 := by
    rw [List.length_append, hlenab, show tail.length = 2 by cases isBase <;> rfl]
  have hget1 (i : Fin (2 ^ k)) : w.getD i.val 0 = (dec.a i).val := by
    simp [w, ab, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left, IPABasisDecomp.toWord, i.isLt]
  have hget2 (i : Fin (2 ^ k)) : w.getD (2 ^ k + i.val) 0 = (dec.b i).val := by
    simp [w, ab, List.getD_eq_getElem?_getD, List.getElem?_append_left,
      List.getElem?_append_right, IPABasisDecomp.toWord, i.isLt]
  have h0 : w.getD (2 * 2 ^ k) 0 = tail.getD 0 0 := by
    simp [w, List.getD_eq_getElem?_getD, List.getElem?_append_right hlenab.le, hlenab]
  have h1 : w.getD (2 * 2 ^ k + 1) 0 = tail.getD 1 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenab,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have hnontriv : ∃ j : Fin (2 * 2 ^ k + 2), ((w.getD j.val 0 : ℕ) : ZMod (F.order d)) ≠ 0 := by
    have hne' : dec.a ≠ 0 ∨ dec.b ≠ 0 ∨ dec.z ≠ 0 := by
      cases dec
      simpa only [ne_eq, IPABasisDecomp.mk.injEq, not_and_or] using hne
    rcases hne' with ha | hb | hz
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      exact ⟨⟨i.val, by omega⟩, (hget1 i).symm ▸ ZMod.natCast_zmod_val (dec.a i) ▸ hi⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      exact ⟨⟨2 ^ k + i.val, by omega⟩, (hget2 i).symm ▸ ZMod.natCast_zmod_val (dec.b i) ▸ hi⟩
    · cases isBase
      · exact ⟨⟨2 * 2 ^ k, by omega⟩, by simpa only [h0, tail, Bool.false_eq_true, ↓reduceIte,
          List.getD_cons_zero, IPABasisDecomp.toWord, ZMod.natCast_zmod_val] using hz⟩
      · exact ⟨⟨2 * 2 ^ k + 1, by omega⟩, by simpa only [h1, tail, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero, IPABasisDecomp.toWord, ZMod.natCast_zmod_val] using hz⟩
  have hbound : ∀ c ∈ w, c < F.order d := fun c hc => by
    simp only [w, ab, List.mem_append] at hc
    rcases hc with (ha | hb) | ht
    · exact (List.mem_ofFn.mp ha).choose_spec ▸ ZMod.val_lt _
    · exact (List.mem_ofFn.mp hb).choose_spec ▸ ZMod.val_lt _
    · cases isBase <;> simp only [tail, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at ht <;>
        rcases ht with rfl | rfl <;> first | exact ZMod.val_lt _ | exact (F.prime_order d).pos
  refine ⟨hlen, (F.prime_order d).pos, hbound, Or.inr hnontriv, ?_⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Nat.cast_zero, zero_smul, zero_add, Fin.val_castSucc, Fin.val_last]
  have hsplit : ∑ i : Fin (2 * 2 ^ k),
      ((w.getD i.val 0 : ℕ) : ZMod (F.order d)) • gens i.castSucc.castSucc =
      (∑ i : Fin (2 ^ k), dec.a i • (F.rangeParamsOfVec d k gens).gVec i) +
        ∑ i : Fin (2 ^ k), dec.b i • (F.rangeParamsOfVec d k gens).hVec i := by
    refine (Fintype.sum_equiv (finCongr (two_mul (2 ^ k))) _ (fun i : Fin (2 ^ k + 2 ^ k) =>
        ((w.getD i.val 0 : ℕ) : ZMod (F.order d)) • gens ⟨i.val, by omega⟩) (fun _ => rfl)).trans ?_
    rw [Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_castAdd, Fin.val_natAdd, hget1, hget2, ZMod.natCast_zmod_val,
        rangeParamsOfVec]
  rw [hsplit, h0, h1, show (Fin.last (2 * 2 ^ k)).castSucc = ⟨2 * 2 ^ k, by omega⟩ from Fin.ext rfl,
    show Fin.last (2 * 2 ^ k + 1) = ⟨2 * 2 ^ k + 1, by omega⟩ from Fin.ext rfl]
  cases isBase <;>
    simpa only [tail, ipaBasisCommit, rangeParamsOfVec, IPABasisDecomp.toWord,
      Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero,
      zero_smul, add_zero, zero_add, ZMod.natCast_zmod_val, add_assoc] using hsum

/-- Embed a Pedersen commitment collision `v₀ • g + γ₀ • h = V = v₁ • g + γ₁ • h` with
`(v₀, γ₀) ≠ (v₁, γ₁)` (`.collision` branch) into `IsVectorRelation` over
`(F.generator d; gVec, hVec, h, u)`. -/
theorem isVectorRelation_of_collision (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) {V : F.Carrier d}
    {v₀ γ₀ v₁ γ₁ : ZMod (F.order d)} (hne : (v₀, γ₀) ≠ (v₁, γ₁))
    (h₀ : V = v₀ • (F.rangeParamsOfVec d k gens).g + γ₀ • (F.rangeParamsOfVec d k gens).h)
    (h₁ : V = v₁ • (F.rangeParamsOfVec d k gens).g + γ₁ • (F.rangeParamsOfVec d k gens).h) :
    F.IsVectorRelation d gens
      ⟨(v₀ - v₁).val, List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0]⟩ := by
  have hlen : (List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0]).length = 2 * 2 ^ k + 2 := by
    simp
  have hg1 : (List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0]).getD (2 * 2 ^ k) 0 =
      (γ₀ - γ₁).val := by
    simp [List.getD_eq_getElem?_getD]
  have hg2 : (List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0]).getD (2 * 2 ^ k + 1) 0 = 0 := by
    simp [List.getD_eq_getElem?_getD]
  have hnz : (((v₀ - v₁).val : ℕ) : ZMod (F.order d)) ≠ 0 ∨ ∃ j : Fin (2 * 2 ^ k + 2),
      (((List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0]).getD j.val 0 : ℕ) :
        ZMod (F.order d)) ≠ 0 := by
    by_cases hv : v₀ = v₁
    · have hγ : γ₀ - γ₁ ≠ 0 := sub_ne_zero.mpr fun h => hne (Prod.ext hv h)
      exact Or.inr ⟨⟨2 * 2 ^ k, by omega⟩, by simpa only [hg1, ZMod.natCast_zmod_val] using hγ⟩
    · exact Or.inl (by simpa only [ZMod.natCast_zmod_val] using sub_ne_zero.mpr hv)
  have hbound : ∀ c ∈ List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0], c < F.order d := by
    intro c hc
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with ⟨_, rfl⟩ | rfl | rfl
    · exact (F.prime_order d).pos
    · exact ZMod.val_lt _
    · exact (F.prime_order d).pos
  refine ⟨hlen, ZMod.val_lt _, hbound, hnz, ?_⟩
  rw [ZMod.natCast_zmod_val, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hzero : ∑ i : Fin (2 * 2 ^ k),
      (((List.replicate (2 * 2 ^ k) 0 ++ [(γ₀ - γ₁).val, 0]).getD i.val 0 : ℕ) :
        ZMod (F.order d)) • gens i.castSucc.castSucc = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hi : i.val < (List.replicate (2 * 2 ^ k) 0).length := by simp [i.isLt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, i.isLt]
  rw [hzero, zero_add, hg1, hg2, ZMod.natCast_zmod_val, Nat.cast_zero, zero_smul, add_zero,
    show (Fin.last (2 * 2 ^ k)).castSucc =
      (⟨2 * 2 ^ k, by omega⟩ : Fin (2 * 2 ^ k + 2)) from Fin.ext rfl]
  simp only [rangeParamsOfVec] at h₀ h₁
  rw [sub_smul, sub_smul, sub_add_sub_comm, ← h₀, ← h₁, sub_self]

/-! ### Inline non-vacuity witnesses -/

/-- Non-vacuity of `isVectorRelation_of_blindOrBase` and `isVectorRelation_of_collision` at `k = 0`
when all generators coincide with `F.generator d`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc) (isBase : Bool) :
    let gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d := fun _ => F.generator d
    let dec : IPABasisDecomp (ZMod (F.order d)) (2 ^ 0) := ⟨fun _ => 1, fun _ => 0, -1⟩
    F.IsVectorRelation d gens
      ⟨0, dec.toWord.a ++ dec.toWord.b ++
        if isBase then [0, dec.toWord.z] else [dec.toWord.z, 0]⟩ ∧
    F.IsVectorRelation d gens
      ⟨((1 : ZMod (F.order d)) - 0).val,
        List.replicate (2 * 2 ^ 0) 0 ++ [((0 : ZMod (F.order d)) - 1).val, 0]⟩ := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hne : (⟨fun _ => 1, fun _ => 0, -1⟩ : IPABasisDecomp (ZMod (F.order d)) (2 ^ 0)) ≠
      ⟨0, 0, 0⟩ := fun h =>
    neg_ne_zero.mpr (one_ne_zero (α := ZMod (F.order d)))
      (by simpa using congrArg IPABasisDecomp.z h)
  refine ⟨F.isVectorRelation_of_blindOrBase d (k := 0) (fun _ => F.generator d) isBase hne ?_,
    F.isVectorRelation_of_collision d (k := 0) (fun _ => F.generator d)
      (V := F.generator d) (v₀ := 1) (γ₀ := 0) (v₁ := 0) (γ₁ := 1)
      (fun h => one_ne_zero (Prod.mk.inj h).1)
      (by simp [rangeParamsOfVec]) (by simp [rangeParamsOfVec])⟩
  cases isBase <;>
    simp [ipaBasisCommit, rangeParamsOfVec]

end Cslib.Crypto.PrimeOrderGroupFamily
