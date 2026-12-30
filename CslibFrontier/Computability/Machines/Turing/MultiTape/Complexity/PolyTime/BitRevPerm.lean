/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Runtime of parity-splitting bit-reversal permutation

Computes the radix-2 bit-reversal permutation on a framed list `xs : List α` by repeatedly
splitting each block into its `streamEvens` and `streamEvens ∘ List.tail` halves for
`xs.length.size - 1` rounds, reusing `Turing.MultiTapeTM.streamEvens` and
`ComputableInPolyTime.streamEvensList`.

## Main definitions

* `Turing.MultiTapeTM.bitRevPermStep`: single parity-splitting round over a list of blocks.
* `Turing.MultiTapeTM.bitRevPerm`: `xs.length.size - 1` parity-splitting rounds flattened.

## Main results

* `Turing.MultiTapeTM.bitRevPerm_ofFn`: length-`2 ^ k` inputs are ordered by `Cslib.Radix.bitRev`.
* `Turing.MultiTapeTM.bitRevPerm_length`: `bitRevPerm` preserves list length.
* `Turing.MultiTapeTM.bitRevPerm_mem`: every output element belongs to the input list.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitRevPerm`: `@[fun_prop]` polynomial-time witness
  for any framed list encoding `encList encA`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib Cslib.Encoding Cslib.Radix

/-- One parity-splitting round: replaces each block of length `≥ 2` by its even-indexed and
odd-indexed sublists via `streamEvens`, leaving blocks of length `≤ 1` unchanged. -/
@[expose] def bitRevPermStep {α : Type*} (blks : List (List α)) : List (List α) :=
  blks.flatMap fun blk =>
    if blk.length ≤ 1 then [blk] else [streamEvens blk, streamEvens blk.tail]

/-- Parity-splitting bit-reversal permutation over a list `xs`: runs `xs.length.size - 1` rounds
of `bitRevPermStep` starting from `[xs]`, placing length-`2 ^ k` inputs into
`Cslib.Radix.bitRev k` order. -/
@[expose] def bitRevPerm {α : Type*} (xs : List α) : List α :=
  ((List.range (xs.length.size - 1)).foldl (fun blks _ => bitRevPermStep blks) [xs]).flatten

private theorem bitRevPermStep_append {α : Type*} :
    ∀ (k : ℕ) (a b : List (List α)),
      (List.range k).foldl (fun blks _ => bitRevPermStep blks) (a ++ b) =
        (List.range k).foldl (fun blks _ => bitRevPermStep blks) a ++
          (List.range k).foldl (fun blks _ => bitRevPermStep blks) b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_map, List.foldl_map, List.foldl_map]
    simpa [bitRevPermStep, List.flatMap_append] using
      bitRevPermStep_append k (bitRevPermStep a) (bitRevPermStep b)

private theorem bitRevPerm_flatten_ofFn {α : Type*} :
    ∀ (k : ℕ) (f : Fin (2 ^ k) → α),
      ((List.range k).foldl (fun blks _ => bitRevPermStep blks) [List.ofFn f]).flatten =
        List.ofFn fun i : Fin (2 ^ k) => f ⟨bitRev k i.val, bitRev_lt k i.val⟩
  | 0, f => by simp [bitRev]
  | k + 1, f => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hge2 : ¬ (2 ^ (k + 1)) ≤ 1 := by
      have := Nat.two_pow_pos k
      omega
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [bitRevPermStep, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_ofFn, ite_eq_right hge2, streamEvens_ofFn hpow, streamEvens_tail_ofFn hpow]
    change ((List.range k).foldl (fun blks _ => bitRevPermStep blks)
        ([List.ofFn fun i : Fin (2 ^ k) => f ⟨2 * i.val, by omega⟩] ++
         [List.ofFn fun i : Fin (2 ^ k) => f ⟨2 * i.val + 1, by omega⟩])).flatten = _
    rw [bitRevPermStep_append, List.flatten_append,
      bitRevPerm_flatten_ofFn k (fun i => f ⟨2 * i.val, by omega⟩),
      bitRevPerm_flatten_ofFn k (fun i => f ⟨2 * i.val + 1, by omega⟩)]
    refine List.ext_getElem (by
      simp [hpow]
      omega) fun i hi _ => ?_
    by_cases hlt : i < 2 ^ k
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_ofFn]
      apply congrArg f
      ext
      simpa [bitRev_succ, Nat.mul_comm] using (bitRev_add_mul_pow 1 k 0 i hlt).symm
    · have hsub : i - 2 ^ k < 2 ^ k := by
        simp only [List.length_append, List.length_ofFn] at hi
        omega
      rw [List.getElem_append_right (by simp [Nat.le_of_not_lt hlt])]
      simp only [List.length_ofFn, List.getElem_ofFn]
      apply congrArg f
      ext
      have heq : bitRev (k + 1) (2 ^ k + (i - 2 ^ k)) = 2 * bitRev k (i - 2 ^ k) + 1 := by
        simpa [bitRev_succ, Nat.mul_comm] using bitRev_add_mul_pow 1 k 1 (i - 2 ^ k) hsub
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] at heq
      exact heq.symm

/-- Unconditionally, `bitRevPerm` reorders a length-`2 ^ k` list `List.ofFn f` according to
`Cslib.Radix.bitRev k`. -/
theorem bitRevPerm_ofFn {α : Type*} {k : ℕ} (f : Fin (2 ^ k) → α) :
    bitRevPerm (List.ofFn f) =
      List.ofFn fun i : Fin (2 ^ k) => f ⟨bitRev k i.val, bitRev_lt k i.val⟩ := by
  rw [bitRevPerm, List.length_ofFn, Nat.size_pow, Nat.add_sub_cancel]
  exact bitRevPerm_flatten_ofFn k f

private theorem bitRevPermStep_inv {α : Type*} {xs : List α}
    (blks : List (List α))
    (h : (xs = [] ∧ blks = [[]]) ∨
      (blks.length ≤ xs.length ∧ (blks.map List.length).sum = xs.length ∧
        ∀ blk ∈ blks, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs)) :
    let out := bitRevPermStep blks
    (xs = [] ∧ out = [[]]) ∨
      (out.length ≤ xs.length ∧ (out.map List.length).sum = xs.length ∧
        ∀ blk ∈ out, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs) := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, by simp [bitRevPermStep]⟩
  right
  have hsum : ∀ ls : List (List α),
      (∀ blk ∈ ls, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs) →
      ((bitRevPermStep ls).map List.length).sum = (ls.map List.length).sum ∧
      ∀ blk ∈ bitRevPermStep ls, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs := by
    intro ls hls
    induction ls with
    | nil => simp [bitRevPermStep]
    | cons b bs ih =>
      obtain ⟨hb1, hbm⟩ := hls b List.mem_cons_self
      obtain ⟨ihs, ihm⟩ := ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
      by_cases hle : b.length ≤ 1
      · refine ⟨?_, fun x hx => ?_⟩
        · simp only [bitRevPermStep, List.flatMap_cons, hle, ↓reduceIte, List.singleton_append,
            List.map_cons, List.sum_cons]
          rw [show (bs.flatMap _).map List.length = (bitRevPermStep bs).map List.length from rfl,
            ihs]
        · simp only [bitRevPermStep, List.flatMap_cons, hle, ↓reduceIte, List.singleton_append,
            List.mem_cons] at hx
          exact hx.elim (fun heq => heq ▸ ⟨hb1, hbm⟩) (ihm x)
      · have hl1 := streamEvens_length b
        have hl2 : (streamEvens b.tail).length = b.length / 2 := by
          rw [streamEvens_length, List.length_tail]
          omega
        refine ⟨by
          simp only [bitRevPermStep, List.flatMap_cons, ite_eq_right hle, List.cons_append,
            List.nil_append, List.map_cons, List.sum_cons, hl1, hl2]
          rw [show (bs.flatMap _).map List.length = (bitRevPermStep bs).map List.length from rfl,
            ihs]
          omega, fun x hx => ?_⟩
        simp only [bitRevPermStep, List.flatMap_cons, hle, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨by omega, fun a ha => hbm a (streamEvens_mem ha)⟩
        · exact ⟨by omega, fun a ha => hbm a (List.mem_of_mem_tail (streamEvens_mem ha))⟩
        · exact ihm x hx
  obtain ⟨hs, hm⟩ := hsum blks h.2.2
  have hs_eq : ((bitRevPermStep blks).map List.length).sum = xs.length := hs.trans h.2.1
  have hle : (bitRevPermStep blks).length ≤ ((bitRevPermStep blks).map List.length).sum := by
    simpa using List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun b hb => (hm b hb).1)
  exact ⟨hle.trans hs_eq.le, hs_eq, hm⟩

private theorem bitRevPerm_fold_inv {α : Type*} (xs : List α) :
    let out := (List.range (xs.length.size - 1)).foldl (fun acc _ => bitRevPermStep acc) [xs]
    (xs = [] ∧ out = [[]]) ∨
      (out.length ≤ xs.length ∧ (out.map List.length).sum = xs.length ∧
        ∀ blk ∈ out, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs) := by
  let P (bs : List (List α)) := (xs = [] ∧ bs = [[]]) ∨
    (bs.length ≤ xs.length ∧ (bs.map List.length).sum = xs.length ∧
      ∀ blk ∈ bs, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs)
  have hinit : P [xs] := by cases xs <;> simp [P]
  have hfold : ∀ (ts : List ℕ) bs, P bs → P (ts.foldl (fun acc _ => bitRevPermStep acc) bs) := by
    intro ts
    induction ts with
    | nil => exact fun _ h => h
    | cons _ _ ih => exact fun _ h => ih _ (bitRevPermStep_inv _ h)
  exact hfold (List.range (xs.length.size - 1)) _ hinit

/-- `bitRevPerm` preserves list length. -/
theorem bitRevPerm_length {α : Type*} (xs : List α) : (bitRevPerm xs).length = xs.length := by
  rcases bitRevPerm_fold_inv xs with ⟨hxs, _⟩ | h
  · simp [bitRevPerm, hxs]
  · simpa [bitRevPerm, List.length_flatten] using h.2.1

/-- Every element of `bitRevPerm xs` belongs to `xs`. -/
theorem bitRevPerm_mem {α : Type*} {xs : List α} {a : α} (h : a ∈ bitRevPerm xs) : a ∈ xs := by
  rcases bitRevPerm_fold_inv xs with ⟨hxs, _⟩ | hinv
  · simp [bitRevPerm, hxs] at h
  · exact (List.mem_flatten.mp h).elim fun blk hmem => (hinv.2.2 blk hmem.1).2 a hmem.2

/-- `bitRevPerm` is computable in uniform polynomial time for any framed list encoding
`encList encA`. -/
@[fun_prop]
theorem ComputableInPolyTime.bitRevPerm {α β : Type} {enc : α ↪ List Bool}
    (encA : β ↪ List Bool) {xs : α → List β}
    (hxs : ComputableInPolyTime xs enc (encList encA)) :
    ComputableInPolyTime (fun x => Turing.MultiTapeTM.bitRevPerm (xs x)) enc (encList encA) := by
  have hev := ComputableInPolyTime.streamEvensList encA
  have hbody : ComputableInPolyTime (fun p : Unit × List β =>
      if p.2.length ≤ 1 then [p.2] else [streamEvens p.2, streamEvens p.2.tail])
      (encProd encUnit (encList encA)) (encList (encList encA)) := by realize_ppt
  have hstep := ComputableInPolyTime.flatMapWith (encP := encUnit) hbody
    (ComputableInPolyTime.const ()) ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst (encProd encUnit (encList (encList encA))) encUnary))
  have hkU : ComputableInPolyTime (fun x => (xs x).length.size - 1) enc encUnary := by
    have hs : ComputableInPolyTime (fun x => (xs x).length.size) enc encUnary :=
      ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length encA).comp hxs))
    realize_ppt
  have hlenB := hxs.polyBounded_length
  have hxsB := hlenB.mono fun _ => length_le_length_encList encA _
  exact (ComputableInPolyTime.flatten encA).comp (ComputableInPolyTime.foldlWith_inv
    (encP := encUnit) (encB := encList (encList encA)) (encA := encUnary)
    (step := fun _ blks _ => bitRevPermStep blks) (ComputableInPolyTime.const ())
    (ComputableInPolyTime.range.comp hkU) (by realize_ppt) hstep
    (fun x blks => (xs x = [] ∧ blks = [[]]) ∨
      (blks.length ≤ (xs x).length ∧ (blks.map List.length).sum = (xs x).length ∧
        ∀ blk ∈ blks, 1 ≤ blk.length ∧ ∀ a ∈ blk, a ∈ xs x))
    (fun x => by cases xs x <;> simp)
    (fun _ _ _ _ h => bitRevPermStep_inv _ h)
    (size := fun x => (encList (encList encA) [[]]).length + (xs x).length *
      (2 * ((xs x).length * (2 * (encList encA (xs x)).length + 1)) + 1))
    (by growth_poly [hxsB, hlenB])
    (fun x blks h => h.elim (fun ⟨_, heq⟩ => by
        rw [heq]
        omega)
      fun ⟨hl, hs, hm⟩ => (length_encList_le_mul (encList encA) hl fun blk hb =>
        length_encList_le_mul encA
          ((List.single_le_sum (fun _ _ => Nat.zero_le _) blk.length
            (List.mem_map_of_mem hb)).trans hs.le)
          fun a ha => by
            have := length_two_encElem_le_encList encA ((hm blk hb).2 a ha)
            omega).trans (Nat.le_add_left _ _)))

private example : bitRevPerm [0, 1, 2, 3, 4, 5, 6, 7] = [0, 4, 2, 6, 1, 5, 3, 7] := by
  decide

end Turing.MultiTapeTM
