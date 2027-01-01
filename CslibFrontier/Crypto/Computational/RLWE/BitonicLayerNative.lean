/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Bitonic Layer Schedule, Traversal, and Polynomial-Time Lemmas

Scheme-independent executable Batcher bitonic sorting schedule and chunked compare-exchange layer
traversal shared by native RLWE sorting realizations (`TFHE.BitonicSortNative` and
`CKKS.MaxSortNative`), tied directly to `Cslib.BitonicSort.schedule` and
`Cslib.BitonicSort.numBitonicLayers` from
`CslibFrontier/Algorithms/Lean/Sort/Bitonic/Layered.lean` (background: [Batcher1968]).

## Main definitions

* `Cslib.Crypto.RLWE.bitonicSortSchedule`: zero-based `(stage, exponent)` layer schedule matching
  `Cslib.BitonicSort.schedule` shifted down by one in the stage index.
* `Cslib.Crypto.RLWE.bitonicLayerStep`: single compare-exchange layer pass partitioning a list into
  blocks of size `2 * min (2 ^ min kj.2 cts.length.size) cts.length` via repeated drops and applying
  a caller-supplied compare-layer callback to each block, retaining any trailing partial block.

## Main results

* `Cslib.Crypto.RLWE.bitonicSortSchedule_succ`,
  `Cslib.Crypto.RLWE.bitonicSortSchedule_eq_map_schedule`,
  `Cslib.Crypto.RLWE.bitonicSortSchedule_length`,
  `Cslib.Crypto.RLWE.mem_bitonicSortSchedule`: schedule recurrence, equivalence to
  `Cslib.BitonicSort.schedule`, length `Cslib.BitonicSort.numBitonicLayers`, and index bounds.
* `Cslib.Crypto.RLWE.bitonicLayerStep_half_eq`,
  `Cslib.Crypto.RLWE.bitonicLayerStep_length`,
  `Cslib.Crypto.RLWE.bitonicLayerStep_mem`,
  `Cslib.Crypto.RLWE.bitonicLayerStep_mem_of_dvd`,
  `Cslib.Crypto.RLWE.bitonicLayerStep_eq_cmpLayer`,
  `Cslib.Crypto.RLWE.bitonicLayerStep_append_pow`,
  `Cslib.Crypto.RLWE.bitonicSortStep_split_dirs`: structural, invariant-preservation, single-block,
  and power-of-two halving laws for `bitonicLayerStep`.
* `Cslib.Crypto.RLWE.computableInPolyTime_bitonicSortSchedule`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bitonicLayerStep`: uniform polynomial-time Turing machine
  certificates for generating `bitonicSortSchedule` from a framed input list and executing
  `bitonicLayerStep` from polynomial-time ascending and descending compare-layer callbacks.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Conference
  Proceedings, vol. 32, pp. 307–314, 1968.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.BitonicSort Turing.MultiTapeTM

/-! ### 1. Zero-Based Layer Schedule and Chunked Layer Traversal -/

/-- Zero-based `(stage, exponent)` schedule for a `depth`-stage Batcher bitonic sorter: stages
`0, …, depth - 1`, each running exponents `k, …, 0`. -/
@[expose] def bitonicSortSchedule (depth : ℕ) : List (ℕ × ℕ) :=
  (List.range depth).flatMap fun k => (List.range (k + 1)).reverse.map (k, ·)

/-- One compare-exchange layer pass at stage `kj.1` and exponent `kj.2`. Partitions `cts` into
blocks of size `chunk := 2 * min (2 ^ min kj.2 cts.length.size) cts.length` via repeated drops,
applies `cmpLayer dir` to each full block with `dir` determined by `kj` and `depth`, and appends
any trailing partial block unchanged. -/
@[expose] def bitonicLayerStep {α : Type*} (cmpLayer : Bool → List α → List α) (depth : ℕ)
    (ascending : Bool) (cts : List α) (kj : ℕ × ℕ) : List α :=
  let half := min (2 ^ min kj.2 cts.length.size) cts.length
  let chunk := 2 * half
  let nChunks := if chunk = 0 then 0 else cts.length / chunk
  ((List.range nChunks).flatMap fun b =>
    let dir := if kj.1 + 1 = depth then ascending else !(b.testBit (kj.1 - kj.2))
    cmpLayer dir ((cts.drop (min (b * chunk) cts.length)).take chunk)) ++
    cts.drop (min (nChunks * chunk) cts.length)

/-! ### 2. Schedule Laws -/

/-- Appending one stage to `bitonicSortSchedule` appends exponents `depth, …, 0`. -/
theorem bitonicSortSchedule_succ (depth : ℕ) :
    bitonicSortSchedule (depth + 1) =
      bitonicSortSchedule depth ++ (List.range (depth + 1)).reverse.map (depth, ·) := by
  simp [bitonicSortSchedule, List.range_succ]

/-- `bitonicSortSchedule depth` equals `Cslib.BitonicSort.schedule depth` with its one-based stage
index shifted down by one. -/
theorem bitonicSortSchedule_eq_map_schedule :
    ∀ depth, bitonicSortSchedule depth = (BitonicSort.schedule depth).map fun p => (p.1 - 1, p.2)
  | 0 => rfl
  | depth + 1 => by
    rw [bitonicSortSchedule_succ, BitonicSort.schedule_succ, List.map_append,
      bitonicSortSchedule_eq_map_schedule depth]
    simp [BitonicSort.mergeLayers]

/-- `bitonicSortSchedule depth` contains exactly `Cslib.BitonicSort.numBitonicLayers depth` layers.
-/
theorem bitonicSortSchedule_length :
    ∀ depth, (bitonicSortSchedule depth).length = BitonicSort.numBitonicLayers depth
  | 0 => rfl
  | depth + 1 => by
    rw [bitonicSortSchedule_succ, List.length_append, bitonicSortSchedule_length depth,
      BitonicSort.numBitonicLayers_succ]
    simp

/-- Every pair `(k, j)` in `bitonicSortSchedule depth` satisfies `k < depth` and `j ≤ k`. -/
theorem mem_bitonicSortSchedule {depth : ℕ} {p : ℕ × ℕ} (hp : p ∈ bitonicSortSchedule depth) :
    p.1 < depth ∧ p.2 ≤ p.1 := by
  simp only [bitonicSortSchedule, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_reverse] at hp
  obtain ⟨_, hk, _, hj, rfl⟩ := hp
  exact ⟨hk, Nat.lt_succ_iff.mp hj⟩

/-! ### 3. Structural and Halving Laws for `bitonicLayerStep` -/

/-- On a list of length `2 ^ s`, the clamped block half-size for exponent `j ≤ s` equals `2 ^ j`. -/
theorem bitonicLayerStep_half_eq {α : Type*} {l : List α} {j s : ℕ}
    (h : l.length = 2 ^ s) (hj : j ≤ s) : min (2 ^ min j l.length.size) l.length = 2 ^ j := by
  have hsz : j ≤ (2 ^ s).size := by
    rw [Nat.size_pow]
    omega
  rw [h, Nat.min_eq_left hsz, Nat.min_eq_left (Nat.pow_le_pow_right (by omega) hj)]

/-- `bitonicLayerStep` preserves list length whenever `cmpLayer` preserves even block lengths. -/
theorem bitonicLayerStep_length {α : Type*} (cmpLayer : Bool → List α → List α)
    (hcmp : ∀ dir u, Even u.length → (cmpLayer dir u).length = u.length)
    (depth : ℕ) (ascending : Bool) (cts : List α) (kj : ℕ × ℕ) :
    (bitonicLayerStep cmpLayer depth ascending cts kj).length = cts.length := by
  dsimp only [bitonicLayerStep]
  set half := min (2 ^ min kj.2 cts.length.size) cts.length
  set chunk := 2 * half
  set nChunks := if chunk = 0 then 0 else cts.length / chunk
  have hmul : nChunks * chunk ≤ cts.length := by
    by_cases h0 : chunk = 0
    · simp [nChunks, h0]
    · simpa [nChunks, h0] using Nat.div_mul_le_self cts.length chunk
  have hbl : ∀ b ∈ List.range nChunks,
      (cmpLayer (if kj.1 + 1 = depth then ascending else !(b.testBit (kj.1 - kj.2)))
        ((cts.drop (min (b * chunk) cts.length)).take chunk)).length = chunk := by
    intro b hb
    have hlt : b < nChunks := List.mem_range.mp hb
    have hbc : b * chunk + chunk ≤ cts.length :=
      (show b * chunk + chunk = (b + 1) * chunk by ring) ▸
        (Nat.mul_le_mul_right chunk hlt).trans hmul
    have htake : ((cts.drop (min (b * chunk) cts.length)).take chunk).length = chunk := by
      rw [List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : b * chunk ≤ cts.length),
        Nat.min_eq_left (by omega : chunk ≤ cts.length - b * chunk)]
    exact (hcmp _ _ (htake.symm ▸ ⟨half, by omega⟩)).trans htake
  rw [List.length_append, List.length_flatMap, List.map_congr_left hbl, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range, List.length_drop, Nat.min_eq_left hmul]
  omega

/-- `bitonicLayerStep` preserves any elementwise predicate preserved by `cmpLayer`. -/
theorem bitonicLayerStep_mem {α : Type*} (cmpLayer : Bool → List α → List α)
    (depth : ℕ) (ascending : Bool) (cts : List α) (kj : ℕ × ℕ) {P : α → Prop}
    (hcmp : ∀ dir u, (∀ x ∈ u, P x) → ∀ x ∈ cmpLayer dir u, P x)
    (hcts : ∀ x ∈ cts, P x) :
    ∀ x ∈ bitonicLayerStep cmpLayer depth ascending cts kj, P x := fun x hx =>
  (List.mem_append.mp hx).elim
    (fun h =>
      let ⟨_, _, hb⟩ := List.mem_flatMap.mp h
      hcmp _ _ (fun y hy => hcts y (List.mem_of_mem_drop (List.mem_of_mem_take hy))) x hb)
    (fun h => hcts x (List.mem_of_mem_drop h))

/-- When the block size divides `cts.length`, there is no trailing remainder, so every output
element of `bitonicLayerStep` satisfies any postcondition `Q` established by `cmpLayer` on blocks
satisfying `P`. -/
theorem bitonicLayerStep_mem_of_dvd {α : Type*} (cmpLayer : Bool → List α → List α)
    (depth : ℕ) (ascending : Bool) (cts : List α) (kj : ℕ × ℕ) {P Q : α → Prop}
    (hdvd : (2 * min (2 ^ min kj.2 cts.length.size) cts.length) ∣ cts.length)
    (hcmp : ∀ dir u, (∀ x ∈ u, P x) → ∀ x ∈ cmpLayer dir u, Q x)
    (hcts : ∀ x ∈ cts, P x) :
    ∀ x ∈ bitonicLayerStep cmpLayer depth ascending cts kj, Q x := by
  intro x hx
  dsimp only [bitonicLayerStep] at hx
  set chunk := 2 * min (2 ^ min kj.2 cts.length.size) cts.length
  rw [show (if chunk = 0 then 0 else cts.length / chunk) * chunk = cts.length by
        split_ifs with h0
        · simpa [h0] using (zero_dvd_iff.mp (h0 ▸ hdvd)).symm
        · exact Nat.div_mul_cancel hdvd,
    Nat.min_self, List.drop_eq_nil_of_le le_rfl, List.append_nil] at hx
  obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp hx
  exact hcmp _ _ (fun y hy => hcts y (List.mem_of_mem_drop (List.mem_of_mem_take hy))) x hb

/-- On a list of length `2 ^ (r + 1)`, the top-exponent pass `(k, r)` of stage `k + 1` reduces to
a single call to `cmpLayer`. -/
theorem bitonicLayerStep_eq_cmpLayer {α : Type*} (cmpLayer : Bool → List α → List α)
    (k : ℕ) (asc : Bool) (cts : List α) (r : ℕ) (hl : cts.length = 2 ^ (r + 1)) :
    bitonicLayerStep cmpLayer (k + 1) asc cts (k, r) = cmpLayer asc cts := by
  have hpos : cts.length ≠ 0 := hl.symm ▸ (Nat.two_pow_pos _).ne'
  simp [bitonicLayerStep, bitonicLayerStep_half_eq hl (Nat.le_succ r),
    show 2 * 2 ^ r = cts.length by rw [hl, pow_succ'], hpos,
    Nat.div_self (Nat.pos_of_ne_zero hpos)]

private theorem range_two_mul (n : ℕ) :
    List.range (2 * n) = List.range n ++ (List.range n).map (· + n) := by
  rw [two_mul, List.range_add]
  simp [add_comm]

/-- Power-of-two halving law for `bitonicLayerStep`: on two equal `2 ^ r`-element halves, any
layer with exponent `j' < r` splits cleanly across the halves whenever the block directions match
`hdirL` and `hdirR`. -/
theorem bitonicLayerStep_append_pow {α : Type*} (cmpLayer : Bool → List α → List α)
    (depth depth' : ℕ) (asc ascL ascR : Bool) (l₁ l₂ : List α) (r k' j' : ℕ)
    (hl1 : l₁.length = 2 ^ r) (hl2 : l₂.length = 2 ^ r) (hj : j' < r)
    (hdirL : ∀ b < 2 ^ (r - 1 - j'),
      (if k' + 1 = depth then asc else !(b.testBit (k' - j'))) =
      (if k' + 1 = depth' then ascL else !(b.testBit (k' - j'))))
    (hdirR : ∀ b < 2 ^ (r - 1 - j'),
      (if k' + 1 = depth then asc else !((b + 2 ^ (r - 1 - j')).testBit (k' - j'))) =
      (if k' + 1 = depth' then ascR else !(b.testBit (k' - j')))) :
    bitonicLayerStep cmpLayer depth asc (l₁ ++ l₂) (k', j') =
      bitonicLayerStep cmpLayer depth' ascL l₁ (k', j') ++
      bitonicLayerStep cmpLayer depth' ascR l₂ (k', j') := by
  have hl12 : (l₁ ++ l₂).length = 2 ^ (r + 1) := by
    rw [List.length_append, hl1, hl2, pow_succ, mul_two]
  set ch := 2 * 2 ^ j'
  set m := 2 ^ (r - 1 - j')
  have hmch : m * ch = 2 ^ r := by
    dsimp only [m, ch]
    rw [mul_left_comm, ← pow_add, ← pow_succ']
    congr 1
    omega
  have hcp : 0 < ch := by positivity
  have hd1 : l₁.length / ch = m := by rw [hl1, ← hmch, Nat.mul_div_cancel _ hcp]
  have hd2 : l₂.length / ch = m := by rw [hl2, ← hmch, Nat.mul_div_cancel _ hcp]
  have hd12 : (l₁ ++ l₂).length / ch = 2 * m := by
    rw [hl12, pow_succ', ← hmch, show 2 * (m * ch) = 2 * m * ch by ring, Nat.mul_div_cancel _ hcp]
  dsimp only [bitonicLayerStep]
  rw [bitonicLayerStep_half_eq hl12 (by omega), bitonicLayerStep_half_eq hl1 hj.le,
    bitonicLayerStep_half_eq hl2 hj.le, ite_eq_right hcp.ne', hd12, hd1, hd2,
    ite_eq_right hcp.ne',
    show min (2 * m * (2 * 2 ^ j')) (l₁ ++ l₂).length = (l₁ ++ l₂).length by
      rw [show 2 * m * (2 * 2 ^ j') = (l₁ ++ l₂).length by rw [mul_assoc, hmch, hl12, pow_succ'],
        min_self],
    show min (m * (2 * 2 ^ j')) l₁.length = l₁.length by rw [hmch, hl1, min_self],
    show min (m * (2 * 2 ^ j')) l₂.length = l₂.length by rw [hmch, hl2, min_self],
    List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le le_rfl,
    List.append_nil, List.append_nil, List.append_nil, range_two_mul, List.flatMap_append,
    List.flatMap_map]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun b hb => ?_) (List.flatMap_congr fun b hb => ?_)
  · have hlt := List.mem_range.mp hb
    have hbc : b * ch + ch ≤ l₁.length :=
      (show b * ch + ch = (b + 1) * ch by ring) ▸ (hl1 ▸ hmch ▸ Nat.mul_le_mul_right ch hlt)
    rw [hdirL b hlt, Nat.min_eq_left (by omega : b * ch ≤ (l₁ ++ l₂).length),
      Nat.min_eq_left (by omega : b * ch ≤ l₁.length), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by exact (List.length_drop ..).symm ▸ by omega)]
  · have hlt := List.mem_range.mp hb
    have hbc : b * (2 * 2 ^ j') ≤ l₂.length := hl2 ▸ hmch ▸ Nat.mul_le_mul_right ch hlt.le
    rw [hdirR b hlt,
      Nat.min_eq_left (by
        rw [add_mul, hmch, List.length_append, hl1]
        omega),
      Nat.min_eq_left hbc,
      show (b + m) * ch = l₁.length + b * ch by rw [add_mul, hmch, hl1, add_comm],
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]

/-- Direction-matching facts for splitting stage `k < r` of an `(r + 1)`-stage bitonic sort into
an ascending left `r`-stage sort and a descending right `r`-stage sort. -/
theorem bitonicSortStep_split_dirs (r : ℕ) (asc : Bool) {k j : ℕ} (hk : k < r) (hj : j ≤ k) :
    j < r ∧
      (∀ b < 2 ^ (r - 1 - j),
        (if k + 1 = r + 1 then asc else !(b.testBit (k - j))) =
        (if k + 1 = r then true else !(b.testBit (k - j)))) ∧
      (∀ b < 2 ^ (r - 1 - j),
        (if k + 1 = r + 1 then asc else !((b + 2 ^ (r - 1 - j)).testBit (k - j))) =
        (if k + 1 = r then false else !(b.testBit (k - j)))) := by
  refine ⟨by omega, fun b hb => ?_, fun b hb => ?_⟩
  · rw [ite_eq_right (by omega : k + 1 ≠ r + 1)]
    split_ifs with he
    · rw [show k - j = r - 1 - j by omega, Nat.testBit_lt_two_pow hb]
      rfl
    · rfl
  · have ht := Nat.testBit_two_pow_mul_add 1 hb (k - j)
    rw [mul_one, Nat.add_comm] at ht
    rw [ite_eq_right (by omega : k + 1 ≠ r + 1), ht]
    by_cases hlt : k - j < r - 1 - j
    · rw [ite_eq_left hlt, ite_eq_right (by omega)]
    · rw [ite_eq_right hlt, ite_eq_left (by omega),
        show k - j = r - 1 - j by omega, Nat.sub_self]
      rfl

/-! ### 4. Uniform Polynomial-Time Certificates -/

private theorem computableInPolyTime_lenSizeSubOne {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {xs : α → List β}
    (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun x => (xs x).length.size - 1) enc encUnary := by
  have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encB).comp hxs))
  realize_ppt

/-- Generating `bitonicSortSchedule ((xs x).length.size - 1)` with binary `(stage, exponent)`
pairs from a framed list encoding runs in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitonicSortSchedule {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {xs : α → List β}
    (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun x => bitonicSortSchedule ((xs x).length.size - 1))
      enc (encList (encProd encNat encNat)) := by
  have hd := computableInPolyTime_lenSizeSubOne hxs
  have hschedU : ComputableInPolyTime (fun x => bitonicSortSchedule ((xs x).length.size - 1))
      enc (encList (encProd encUnary encUnary)) := by
    unfold bitonicSortSchedule
    realize_ppt
  exact (ComputableInPolyTime.mapWith (encP := encBool) (encA := encProd encUnary encUnary)
    (encB := encProd encNat encNat)
    ((ComputableInPolyTime.unary_to_binary.comp (by realize_ppt :
        ComputableInPolyTime (fun p : Bool × (ℕ × ℕ) => p.2.1) _ encUnary)).prod
     (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt :
        ComputableInPolyTime (fun p : Bool × (ℕ × ℕ) => p.2.2) _ encUnary)))
    (ComputableInPolyTime.const false) hschedU).of_enc_eq fun _ => congrArg _ (by simp)

/-- `bitonicLayerStep` is computable in uniform polynomial time given polynomial-time ascending and
descending compare-layer callbacks and binary `depth` and `kj`. -/
@[fun_prop]
theorem computableInPolyTime_bitonicLayerStep {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {cmpLayer : α → Bool → List β → List β}
    {depth : α → ℕ} {asc : α → Bool} {cts : α → List β} {kj : α → ℕ × ℕ}
    (hcmpT : ComputableInPolyTime (fun q : α × List β => cmpLayer q.1 true q.2)
      (encProd enc (encList encB)) (encList encB))
    (hcmpF : ComputableInPolyTime (fun q : α × List β => cmpLayer q.1 false q.2)
      (encProd enc (encList encB)) (encList encB))
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encB))
    (hkj : ComputableInPolyTime kj enc (encProd encNat encNat)) :
    ComputableInPolyTime
      (fun x => bitonicLayerStep (cmpLayer x) (depth x) (asc x) (cts x) (kj x))
      enc (encList encB) := by
  have hL : ComputableInPolyTime (fun x => (cts x).length) enc encUnary := by realize_ppt
  let chunk (x : α) : ℕ := 2 * min (2 ^ min (kj x).2 (cts x).length.size) (cts x).length
  have hch : ComputableInPolyTime chunk enc encUnary := by
    have hsz := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hL)
    have hexp := (ComputableInPolyTime.binary_min_unary' hsz
      (by realize_ppt : ComputableInPolyTime (fun x => (kj x).2) enc encNat)).of_enc_eq
      fun _ => congrArg encUnary (Nat.min_comm _ _)
    have hh := ComputableInPolyTime.binary_min_unary' hL
      (ComputableInPolyTime.binary_two_pow.comp hexp)
    exact (ComputableInPolyTime.unary_add.comp (hh.pair hh)).of_enc_eq fun x => congrArg encUnary
      (by dsimp only [chunk, Function.comp_def]
          rw [Nat.min_comm]
          omega)
  have hnC : ComputableInPolyTime
      (fun x => if chunk x = 0 then 0 else (cts x).length / chunk x) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hL (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.unary_to_binary.comp hL)
      (ComputableInPolyTime.unary_to_binary.comp hch))).of_enc_eq fun x => congrArg encUnary
      (by split_ifs with h0
          · simp [h0]
          · exact (Nat.min_eq_right (Nat.div_le_self _ _)).symm)
  have hflat : ComputableInPolyTime (fun x => (List.range
      (if chunk x = 0 then 0 else (cts x).length / chunk x)).flatMap fun b =>
      cmpLayer x (if (kj x).1 + 1 = depth x then asc x else !(b.testBit ((kj x).1 - (kj x).2)))
        (((cts x).drop (min (b * chunk x) (cts x).length)).take (chunk x)))
      enc (encList encB) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encB)
      (by realize_ppt) ?_
    have hfs := ComputableInPolyTime.fst enc encUnary
    have hb := ComputableInPolyTime.snd enc encUnary
    have hoff := (ComputableInPolyTime.binary_min_unary' (hL.comp hfs)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hb)
        (ComputableInPolyTime.unary_to_binary.comp (hch.comp hfs)))).of_enc_eq
      fun _ => congrArg encUnary (Nat.min_comm _ _)
    have ht := ComputableInPolyTime.binary_testBit_binary
      (ComputableInPolyTime.unary_to_binary.comp hb)
      (ComputableInPolyTime.binary_sub'
        (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (kj p.1).1) _ encNat)
        (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (kj p.1).2) _ encNat))
    have hdir : ComputableInPolyTime (fun p : α × ℕ =>
        if (kj p.1).1 + 1 = depth p.1 then asc p.1 else !(p.2.testBit ((kj p.1).1 - (kj p.1).2)))
        (encProd enc encUnary) encBool := by realize_ppt
    have hblk := ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput (hcts.comp hfs) hoff) (hch.comp hfs)
    exact (ComputableInPolyTime.ite hdir (hcmpT.comp (hfs.prod hblk))
      (hcmpF.comp (hfs.prod hblk))).of_enc_eq fun p => congrArg (encList encB) (by
        dsimp only [Function.comp_def]
        cases (if (kj p.1).1 + 1 = depth p.1 then asc p.1
          else !(p.2.testBit ((kj p.1).1 - (kj p.1).2))) <;> rfl)
  have htail := (ComputableInPolyTime.binary_min_unary' hL (ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.unary_to_binary.comp hnC)
    (ComputableInPolyTime.unary_to_binary.comp hch))).of_enc_eq
    fun _ => congrArg encUnary (Nat.min_comm _ _)
  exact (ComputableInPolyTime.listAppend encB).comp
    (hflat.prod (ComputableInPolyTime.listDropWithInput hcts htail))

end Cslib.Crypto.RLWE
