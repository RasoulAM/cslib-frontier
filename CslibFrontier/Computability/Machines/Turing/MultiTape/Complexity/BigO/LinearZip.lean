/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Zero-Log Fixed-Width List Zipping and Empty-Word Replication/Padding

Provides zero-logarithmic-overhead `ComputableInOWithOutput` streaming primitives on `MultiTapeTM`
for fixed-width list zipping (`zipFixedBits`, `zipFixed`) running in time and charged workspace
`O(|in| + (|xs| + |ys| + 1) * (W + maxLen xs + maxLen ys + 1) ^ d)` (linear in list length,
zero-log, polynomial in width `W` and maximum encoded element length), avoiding the logarithmic
radix-sort factor in `computableInO_listZipWith`.

Also provides unconditional degree-1/1 linear-time and linear-space certificates for unary
replication and right-padding with any empty-encoded element `a` satisfying `encA a = []`
(such as `0 : ℕ` under `encNat` or `[] : List Bool` under `encBits`).

## Main definitions

* `Turing.MultiTapeTM.zipFixedBits`: fixed-width bit-interleaving list zip on bit-word lists.
* `Turing.MultiTapeTM.zipFixed`: typed fixed-width list zip via `zipFixedBits` and total decoders.

## Main results

* `Turing.MultiTapeTM.length_zipFixedBits`, `Turing.MultiTapeTM.mem_zipFixedBits_length_le`,
  `Turing.MultiTapeTM.zipFixedBits_eq_zip`, `Turing.MultiTapeTM.zipFixed_eq_zip`: exact length,
  component width bounds, and functional agreement with `List.zip`.
* `Turing.MultiTapeTM.computableInOWithOutput_zipFixedBits`,
  `Turing.MultiTapeTM.computableInOWithOutput_zipFixed`: zero-log `ComputableInOWithOutput`
  certificates linear in list length and polynomial in `(W, maxElemLen)`.
* `Turing.MultiTapeTM.ComputableInDegree.replicate_of_enc_nil`,
  `Turing.MultiTapeTM.ComputableInDegree.padRight_of_enc_nil`,
  `Turing.MultiTapeTM.computableInOWithOutput_padRight_of_enc_nil`: unconditional degree-1/1
  linear-time and linear-space certificates for unary replication and right-padding with an
  empty-encoded element.

## References

* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `8b755031fb6c092f1aca190f0e1644b2e5198d9f`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/ZipTransducer.lean`, and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/FunPropLists.lean`
  (Christian Reitwiessner), `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel
  Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/BitString.lean`
  (Karn Seth, Samuel Schlesinger), and `RadixSort.Complexity`, `StreamFoldFinal.lean`,
  `Degree.BitString`, `Frame.lean`, and `CslibFrontier/Tactic/PolyTime.lean` (Samuel Schlesinger).
-/

public section

namespace Turing.MultiTapeTM

/-! ### Fixed-width word packing, bit interleaving, and stream unpacking -/

private def packFixedList (W : ℕ) (xs : List (List Bool)) : List Bool :=
  (xs.map fun w => Cslib.BitString.padWord W (w.take W)).flatten

private theorem length_packFixedList (W : ℕ) (xs : List (List Bool)) :
    (packFixedList W xs).length = xs.length * (2 * W + 1) := by
  have hmap : xs.map (fun w => Cslib.BitString.padWord W (w.take W)) =
      (xs.map (·.take W)).map (Cslib.BitString.padWord W) := by
    rw [List.map_map]
    rfl
  rw [packFixedList, hmap, Cslib.BitString.length_flatten_padWord W (xs.map (·.take W))
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
      exact List.length_take_le W u),
    List.length_map]

private def interleaveBitsT : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some x, some y) => ((), [x, y])
    | _ => ((), [])
  final _ := []
  length_step_le _ p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem interleaveBitsT_run_nil_left (v : List Bool) :
    interleaveBitsT.run () [] v = [] := by
  induction v with
  | nil => simp [interleaveBitsT]
  | cons b v ih => simpa [interleaveBitsT] using ih

private theorem interleaveBitsT_run_nil_right (u : List Bool) :
    interleaveBitsT.run () u [] = [] := by
  induction u with
  | nil => simp [interleaveBitsT]
  | cons a u ih => simpa [interleaveBitsT] using ih

private theorem interleaveBitsT_run_append {u₁ u₂ v₁ v₂ : List Bool} (h : u₁.length = v₁.length) :
    interleaveBitsT.run () (u₁ ++ u₂) (v₁ ++ v₂) =
      interleaveBitsT.run () u₁ v₁ ++ interleaveBitsT.run () u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [interleaveBitsT]
    | cons _ _ => simp at h
  | cons a u₁ ih =>
    cases v₁ with
    | nil => simp at h
    | cons b v₁ =>
      simp only [List.cons_append, ZipTransducer.run_cons_cons]
      change [a, b] ++ interleaveBitsT.run () (u₁ ++ u₂) (v₁ ++ v₂) =
        ([a, b] ++ interleaveBitsT.run () u₁ v₁) ++ interleaveBitsT.run () u₂ v₂
      rw [List.append_assoc, ih (by simpa using h)]

private theorem length_interleaveBitsT_run (u v : List Bool) :
    (interleaveBitsT.run () u v).length = 2 * min u.length v.length := by
  induction u generalizing v with
  | nil => simp [interleaveBitsT_run_nil_left]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [interleaveBitsT_run_nil_right]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change ([a, b] ++ interleaveBitsT.run () u v).length =
        2 * min (u.length + 1) (v.length + 1)
      rw [List.length_append, ih v]
      simp only [List.length_cons, List.length_nil]
      omega

private def deinterleaveT (emitEven : Bool) : Transducer Bool Bool where
  q₀ := emitEven
  step q b := (!q, if q then [b] else [])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

private theorem deinterleaveT_run_cons_cons (e x y : Bool) (r : List Bool) :
    (deinterleaveT e).run true (x :: y :: r) = x :: (deinterleaveT e).run true r ∧
      (deinterleaveT e).run false (x :: y :: r) = y :: (deinterleaveT e).run false r := by
  simp [deinterleaveT]

private theorem deinterleave_interleaveBitsT {u v : List Bool} (h : u.length = v.length) :
    (deinterleaveT true).run true (interleaveBitsT.run () u v) = u ∧
      (deinterleaveT false).run false (interleaveBitsT.run () u v) = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleaveBitsT, deinterleaveT]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      obtain ⟨h1, h2⟩ := ih (by simpa using h)
      rw [ZipTransducer.run_cons_cons]
      change (deinterleaveT true).run true (a :: b :: interleaveBitsT.run () u v) = a :: u ∧
        (deinterleaveT false).run false (a :: b :: interleaveBitsT.run () u v) = b :: v
      rw [(deinterleaveT_run_cons_cons true a b _).1, (deinterleaveT_run_cons_cons false a b _).2,
        h1, h2]
      exact ⟨rfl, rfl⟩

private theorem length_deinterleaveT_le (e : Bool) :
    ∀ (w : List Bool) (q : Bool),
      ((deinterleaveT e).run q w).length ≤ (w.length + if q then 1 else 0) / 2
  | [], q => by simp [deinterleaveT]
  | [x], q => by cases q <;> simp [deinterleaveT]
  | x :: y :: r, q => by
    have ih := length_deinterleaveT_le e r q
    cases q
    · rw [(deinterleaveT_run_cons_cons e x y r).2]
      simp at ih ⊢
      omega
    · rw [(deinterleaveT_run_cons_cons e x y r).1]
      simp at ih ⊢
      omega

private def unpackStep (p : (ℕ × List Bool) × Bool) : ℕ × List Bool :=
  let (st, b) := p
  let (W, buf) := st
  if buf.length + 1 < 4 * W + 2 then (W, buf ++ [b]) else (W, [])

private def unpackEmit (p : (ℕ × List Bool) × Bool) : List (List Bool × List Bool) :=
  let (st, b) := p
  let (W, buf) := st
  if buf.length + 1 < 4 * W + 2 then []
  else
    let blk := buf ++ [b]
    [(undelimit ((deinterleaveT true).run true blk),
      undelimit ((deinterleaveT false).run false blk))]

private def unpackInterleaved (W : ℕ) (bits : List Bool) : List (List Bool × List Bool) :=
  streamRun unpackStep unpackEmit (W, []) bits

/-- Fixed-width bit-interleaving list zip on encoded bit-word lists. -/
def zipFixedBits (W : ℕ) (xs ys : List (List Bool)) : List (List Bool × List Bool) :=
  unpackInterleaved W (interleaveBitsT.run () (packFixedList W xs) (packFixedList W ys))

private theorem unpackInterleaved_append (W : ℕ) (blk rest : List Bool)
    (hlen : blk.length = 4 * W + 2) :
    unpackInterleaved W (blk ++ rest) =
      (undelimit ((deinterleaveT true).run true blk),
        undelimit ((deinterleaveT false).run false blk)) :: unpackInterleaved W rest := by
  have hpre : ∀ (pre : List Bool) (b : Bool) (buf : List Bool),
      buf.length + pre.length + 1 = 4 * W + 2 →
      streamRun unpackStep unpackEmit (W, buf) (pre ++ b :: rest) =
        (undelimit ((deinterleaveT true).run true (buf ++ pre ++ [b])),
          undelimit ((deinterleaveT false).run false (buf ++ pre ++ [b]))) ::
          streamRun unpackStep unpackEmit (W, []) rest := by
    intro pre
    induction pre with
    | nil =>
      intro b buf hbuf
      simp only [List.nil_append, List.length_nil, add_zero] at hbuf ⊢
      rw [streamRun]
      have hge : ¬ buf.length + 1 < 4 * W + 2 := by omega
      simp [unpackStep, unpackEmit, hge]
    | cons x pre ih =>
      intro b buf hbuf
      simp only [List.cons_append, List.length_cons] at hbuf ⊢
      rw [streamRun]
      have hlt : buf.length + 1 < 4 * W + 2 := by omega
      have hst : unpackStep ((W, buf), x) = (W, buf ++ [x]) := ite_eq_left hlt
      have hem : unpackEmit ((W, buf), x) = [] := ite_eq_left hlt
      rw [hst, hem, List.nil_append]
      simpa only [List.append_assoc, List.singleton_append] using ih b (buf ++ [x]) (by
        simp
        omega)
  have hne : blk ≠ [] := by
    intro h
    simp [h] at hlen
  have hblk : blk.dropLast ++ [blk.getLast hne] = blk := List.dropLast_append_getLast hne
  have hlenPre : ([] : List Bool).length + blk.dropLast.length + 1 = 4 * W + 2 := by
    have := congrArg List.length hblk
    simp only [List.length_append, List.length_singleton] at this
    simp only [List.length_nil, zero_add]
    omega
  unfold unpackInterleaved
  rw [← hblk, List.append_assoc, List.singleton_append,
    hpre blk.dropLast (blk.getLast hne) [] hlenPre, List.nil_append, hblk]

private theorem length_streamRun_unpack_le (W : ℕ) :
    ∀ (l buf : List Bool), (streamRun unpackStep unpackEmit (W, buf) l).length ≤ l.length
  | [], _ => by simp [streamRun]
  | b :: l, buf => by
    rw [streamRun, List.length_append, List.length_cons]
    have hem : (unpackEmit ((W, buf), b)).length ≤ 1 := by
      dsimp only [unpackEmit]
      split_ifs <;> simp
    have hfst : (unpackStep ((W, buf), b)).1 = W := by
      dsimp only [unpackStep]
      split_ifs <;> rfl
    have hrec := length_streamRun_unpack_le W l (unpackStep ((W, buf), b)).2
    rw [show unpackStep ((W, buf), b) = (W, (unpackStep ((W, buf), b)).2) from Prod.ext hfst rfl]
    omega

private theorem mem_unpackInterleaved_length_le (W : ℕ) (bits : List Bool)
    {q : List Bool × List Bool} (hq : q ∈ unpackInterleaved W bits) :
    q.1.length ≤ 2 * W + 1 ∧ q.2.length ≤ 2 * W + 1 := by
  have hgen : ∀ (l buf : List Bool), buf.length ≤ 4 * W + 1 →
      ∀ r ∈ streamRun unpackStep unpackEmit (W, buf) l,
        r.1.length ≤ 2 * W + 1 ∧ r.2.length ≤ 2 * W + 1 := by
    intro l
    induction l with
    | nil =>
      intro _ _ r hr
      simp [streamRun] at hr
    | cons b l ih =>
      intro buf hbuf r hr
      rw [streamRun, List.mem_append] at hr
      by_cases hlt : buf.length + 1 < 4 * W + 2
      · have hst : unpackStep ((W, buf), b) = (W, buf ++ [b]) := ite_eq_left hlt
        have hem : unpackEmit ((W, buf), b) = [] := ite_eq_left hlt
        rw [hst, hem] at hr
        rcases hr with hr | hr
        · cases hr
        · exact ih (buf ++ [b]) (by
            simp
            omega) r hr
      · have hst : unpackStep ((W, buf), b) = (W, []) := ite_eq_right hlt
        have hem : unpackEmit ((W, buf), b) =
            [(undelimit ((deinterleaveT true).run true (buf ++ [b])),
              undelimit ((deinterleaveT false).run false (buf ++ [b])))] := ite_eq_right hlt
        rw [hst, hem] at hr
        rcases hr with hr | hr
        · rcases List.mem_singleton.mp hr with rfl
          have hc : (buf ++ [b]).length ≤ 4 * W + 2 := by
            simp
            omega
          have h1 := (length_undelimit_le _).trans (length_deinterleaveT_le true (buf ++ [b]) true)
          have h2 := (length_undelimit_le _).trans
            (length_deinterleaveT_le false (buf ++ [b]) false)
          simp only [↓reduceIte, Bool.false_eq_true, add_zero] at h1 h2
          dsimp only
          exact ⟨by omega, by omega⟩
        · exact ih [] (by simp) r hr
  exact hgen bits [] (by simp) q hq

/-- Exact length of `zipFixedBits W xs ys` is `min xs.length ys.length`. -/
@[simp, scoped grind =]
theorem length_zipFixedBits (W : ℕ) (xs ys : List (List Bool)) :
    (zipFixedBits W xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_left, unpackInterleaved,
      streamRun]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_right, unpackInterleaved,
        streamRun]
    | cons y ys =>
      have hxlen : (Cslib.BitString.padWord W (x.take W)).length = 2 * W + 1 :=
        Cslib.BitString.length_padWord (List.length_take_le W x)
      have hylen : (Cslib.BitString.padWord W (y.take W)).length = 2 * W + 1 :=
        Cslib.BitString.length_padWord (List.length_take_le W y)
      have hlenEq : (Cslib.BitString.padWord W (x.take W)).length =
          (Cslib.BitString.padWord W (y.take W)).length := hxlen.trans hylen.symm
      have hblkLen : (interleaveBitsT.run () (Cslib.BitString.padWord W (x.take W))
          (Cslib.BitString.padWord W (y.take W))).length = 4 * W + 2 := by
        rw [length_interleaveBitsT_run, hxlen, hylen, min_self]
        omega
      change (unpackInterleaved W (interleaveBitsT.run ()
        (Cslib.BitString.padWord W (x.take W) ++ packFixedList W xs)
        (Cslib.BitString.padWord W (y.take W) ++ packFixedList W ys))).length =
        min (x :: xs).length (y :: ys).length
      rw [interleaveBitsT_run_append hlenEq, unpackInterleaved_append W _ _ hblkLen,
        List.length_cons]
      have hih : (unpackInterleaved W (interleaveBitsT.run () (packFixedList W xs)
          (packFixedList W ys))).length = min xs.length ys.length := ih ys
      rw [hih]
      simp only [List.length_cons]
      omega

/-- Every bit pair produced by `zipFixedBits W xs ys` has both components of length
`≤ 2 * W + 1`. -/
theorem mem_zipFixedBits_length_le (W : ℕ) (xs ys : List (List Bool))
    {q : List Bool × List Bool} (hq : q ∈ zipFixedBits W xs ys) :
    q.1.length ≤ 2 * W + 1 ∧ q.2.length ≤ 2 * W + 1 :=
  mem_unpackInterleaved_length_le W _ hq

/-- When every word in `xs` and `ys` has length `≤ W`, `zipFixedBits W xs ys` equals `xs.zip ys`
identically. -/
theorem zipFixedBits_eq_zip {W : ℕ} {xs ys : List (List Bool)}
    (hx : ∀ x ∈ xs, x.length ≤ W) (hy : ∀ y ∈ ys, y.length ≤ W) :
    zipFixedBits W xs ys = xs.zip ys := by
  induction xs generalizing ys with
  | nil =>
    simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_left, unpackInterleaved, streamRun]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_right, unpackInterleaved,
        streamRun]
    | cons y ys =>
      have hx0 : x.length ≤ W := hx x (List.mem_cons_self ..)
      have hy0 : y.length ≤ W := hy y (List.mem_cons_self ..)
      have hxlen : (Cslib.BitString.padWord W (x.take W)).length = 2 * W + 1 :=
        Cslib.BitString.length_padWord (List.length_take_le W x)
      have hylen : (Cslib.BitString.padWord W (y.take W)).length = 2 * W + 1 :=
        Cslib.BitString.length_padWord (List.length_take_le W y)
      have hlenEq := hxlen.trans hylen.symm
      have hblkLen : (interleaveBitsT.run () (Cslib.BitString.padWord W (x.take W))
          (Cslib.BitString.padWord W (y.take W))).length = 4 * W + 2 := by
        rw [length_interleaveBitsT_run, hxlen, hylen, min_self]
        omega
      obtain ⟨hde, hdo⟩ := deinterleave_interleaveBitsT hlenEq
      unfold zipFixedBits
      simp only [packFixedList, List.map_cons, List.flatten_cons]
      rw [interleaveBitsT_run_append hlenEq, unpackInterleaved_append W _ _ hblkLen,
        hde, hdo, Cslib.BitString.padWord, Cslib.BitString.padWord,
        undelimit_delimit_append, undelimit_delimit_append,
        List.take_of_length_le hx0, List.take_of_length_le hy0, List.zip_cons_cons]
      congr 1
      exact ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))

/-! ### Streaming `ComputableInOWithOutput` certificates -/

private theorem computableInPolyTime_deinterleaveT (e : Bool) :
    ComputableInPolyTime (fun w : List Bool => (deinterleaveT e).run e w) encBits encBits :=
  (ComputableInDegree.of_transducer (deinterleaveT e) (encIn := encBits) (encMid := encBits)
    fun _ => rfl).computableInPolyTime

private theorem computableInPolyTime_unpackStep :
    ComputableInPolyTime unpackStep (encProd (encProd encUnary encBits) encBool)
      (encProd encUnary encBits) := by
  unfold unpackStep
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => decide (p.1.2.length + 1 < 4 * p.1.1 + 2))
      (encProd (encProd encUnary encBits) encBool) encBool := by polytime
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond (by polytime) (by polytime)

private theorem computableInPolyTime_unpackEmit :
    ComputableInPolyTime unpackEmit (encProd (encProd encUnary encBits) encBool)
      (encList (encProd encBits encBits)) := by
  unfold unpackEmit
  have hblk : ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => p.1.2 ++ [p.2])
      (encProd (encProd encUnary encBits) encBool) encBits := by polytime
  have hde (b : Bool) : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => undelimit ((deinterleaveT b).run b (p.1.2 ++ [p.2])))
      (encProd (encProd encUnary encBits) encBool) encBits :=
    (by polytime : ComputableInPolyTime undelimit encBits encBits).comp
      ((computableInPolyTime_deinterleaveT b).comp hblk)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => decide (p.1.2.length + 1 < 4 * p.1.1 + 2))
      (encProd (encProd encUnary encBits) encBool) encBool := by polytime
  simpa only [decide_eq_true_eq] using
    ComputableInPolyTime.ite hcond (.const []) (((hde true).prod (hde false)).cons' (.const []))

private theorem computableInOWithOutput_packFixedList :
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List (List Bool) => packFixedList q.1 q.2)
      (encProd encUnary (encList encBits)) encBits
      (fun q => (encProd encUnary (encList encBits) q).length +
        (q.2.length + 1) * (q.1 + listMax List.length q.2 + 1) ^ d)
      (fun q => (encProd encUnary (encList encBits) q).length +
        (q.2.length + 1) * (q.1 + listMax List.length q.2 + 1) ^ d) := by
  obtain ⟨d, hd⟩ := computableInO_streamFlatMapWith (encP := encUnary) (encA := encBits)
    (encB := encBool) (fun p : ℕ × List Bool => Cslib.BitString.padWord p.1 (p.2.take p.1))
    (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.bitsPadWord (by polytime)
      (ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime))))
  refine ⟨d, ((ComputableInDegree.listToBits.inO_one.comp_linear hd).of_enc_eq fun _ => by
    simp only [encBits_apply, packFixedList, List.flatten_eq_flatMap, List.flatMap_map]
    rfl).mono 1 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals
    simp only [encStateStream, encUnary_apply, List.length_replicate, encBits_apply, one_mul]
    exact Nat.le_succ _

private theorem computableInOWithOutput_unpackInterleaved :
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List Bool => unpackInterleaved q.1 q.2)
      (encProd encUnary encBits) (encList (encProd encBits encBits))
      (fun q => (encProd encUnary encBits q).length + (q.2.length + 1) * (q.1 + 1) ^ d)
      (fun q => (encProd encUnary encBits q).length + (q.2.length + 1) * (q.1 + 1) ^ d) := by
  let encS := encProd encUnary encBits
  let encWrap : ℕ × List Bool ↪ List Bool :=
    ⟨fun q => encStreamInput encS encBool ((q.1, []), q.2), fun _ _ h => by
      have h := (encStreamInput encS encBool).injective h
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2⟩
  have hwrap : ComputableInOWithOutput id (encProd encUnary encBits) encWrap
      (fun q => (encProd encUnary encBits q).length)
      (fun q => (encProd encUnary encBits q).length) :=
    ((((ComputableInOWithOutput.fst encUnary encBits).prod
      (ComputableInOWithOutput.const (encMid := encBits) ([] : List Bool))).prod
      (ComputableInDegree.bitsToList.inO_one.comp_linear
        (ComputableInOWithOutput.snd encUnary encBits))).mono 3
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun _ => rfl
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold
    (encA := encBool) (encS := encS) (encB := encProd encBits encBits) (encIn := encWrap)
    (fun q => (q.1, ([] : List Bool))) Prod.snd (fun _ => rfl)
    computableInPolyTime_unpackStep computableInPolyTime_unpackEmit
    (g := fun q : ℕ × List Bool => unpackInterleaved q.1 q.2)
    (fun q => streamRun_streamEmit (encProd encBits encBits) unpackStep unpackEmit (q.1, []) q.2)
    (lMax := Prod.fst) (B := fun q => (q.2.length + 1) * (q.1 + 1)) 6
    (fun q j _ => by
      have hinv := streamState_inv_exact (P := fun (st : ℕ × List Bool) (_ : ℕ) =>
          st.1 = q.1 ∧ st.2.length ≤ 4 * q.1 + 1) (Q := fun _ => True)
        (next := unpackStep) (s := (q.1, [])) (xs := q.2) ⟨rfl, Nat.zero_le _⟩
        (fun _ _ => trivial) (fun st b _ hst _ => by
          dsimp only [unpackStep]
          rw [hst.1]
          split_ifs with h
          · exact ⟨rfl, by
              simpa only [List.length_append, List.length_singleton] using Nat.le_of_lt_succ h⟩
          · exact ⟨rfl, by simp⟩) j
      have := hinv.1
      have := hinv.2
      enc_len [encS])
    (fun _ _ _ => show 1 ≤ 6 * (_ + 1) by omega)
    ⟨13, fun q => by
      have hlist := length_encList_le (encProd encBits encBits) (unpackInterleaved q.1 q.2)
        (b := 6 * q.1 + 4) fun r hr => by
          obtain ⟨h1, h2⟩ := mem_unpackInterleaved_length_le q.1 q.2 hr
          enc_len
      have hlen : (unpackInterleaved q.1 q.2).length ≤ q.2.length :=
        length_streamRun_unpack_le q.1 q.2 []
      nlinarith⟩
  refine ⟨max d 1, (hsf.comp hwrap).mono 8 (fun q => ?_) (fun q => ?_)⟩
  · have hlen : (encWrap q).length ≤ 6 * (encProd encUnary encBits q).length + 4 := by
      change (encProd (encProd encUnary encBits) (encList encBool) ((q.1, []), q.2)).length ≤ _
      have hb : (encList encBool q.2).length ≤ 3 * q.2.length :=
        (length_encList_le encBool q.2 (b := 1) fun _ _ => by simp [encBool_apply]).trans_eq
          (by ring)
      enc_len
    have hp := Nat.mul_le_mul_left (q.2.length + 1)
      (Nat.pow_le_pow_right (by omega : 0 < q.1 + 1) (le_max_left d 1))
    dsimp only [Function.comp_def, id_eq]
    omega
  · have hp1 := (Nat.pow_le_pow_right (by omega : 0 < q.1 + 1) (le_max_left d 1)).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
    have hp2 := Nat.mul_le_mul_left (q.2.length + 1)
      (Nat.le_self_pow (by omega : max d 1 ≠ 0) (q.1 + 1))
    dsimp only [Function.comp_def, id_eq]
    omega

private theorem zipFixedBits_cost_bound (d1 d2 : ℕ)
    (p : ℕ × (List (List Bool) × List (List Bool))) :
    let encIn := encProd encUnary (encProd (encList encBits) (encList encBits))
    let d := max d1 (d2 + 1)
    (encIn p).length + ((encIn p).length + (encIn p).length +
      ((encProd encUnary (encList encBits) (p.1, p.2.1)).length +
        (p.2.1.length + 1) * (p.1 + listMax List.length p.2.1 + 1) ^ d1) +
      ((encIn p).length + (encIn p).length +
        ((encProd encUnary (encList encBits) (p.1, p.2.2)).length +
          (p.2.2.length + 1) * (p.1 + listMax List.length p.2.2 + 1) ^ d1))) +
      ((encProd encUnary encBits (p.1, interleaveBitsT.run ()
        (packFixedList p.1 p.2.1) (packFixedList p.1 p.2.2))).length +
        ((interleaveBitsT.run () (packFixedList p.1 p.2.1) (packFixedList p.1 p.2.2)).length +
          1) * (p.1 + 1) ^ d2) ≤
    24 * ((encIn p).length + (p.2.1.length + p.2.2.length + 1) *
      (p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1) ^ d + 1) := by
  intro encIn d
  set M := p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1
  have hM1 : (p.1 + listMax List.length p.2.1 + 1) ^ d1 ≤ M ^ d :=
    (Nat.pow_le_pow_left (by omega) d1).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hM2 : (p.1 + listMax List.length p.2.2 + 1) ^ d1 ≤ M ^ d :=
    (Nat.pow_le_pow_left (by omega) d1).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hM3 : (p.1 + 1) ^ (d2 + 1) ≤ M ^ d :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hp1 : 2 * p.1 + 1 ≤ (encIn p).length := by enc_len [encIn]
  have hpack (l : List (List Bool)) (hl : (encList encBits l).length ≤ (encIn p).length) :
      (encProd encUnary (encList encBits) (p.1, l)).length ≤ 2 * (encIn p).length := by enc_len
  have hpack1 := hpack p.2.1
    ((length_le_encProd_left (encList encBits) (encList encBits) p.2).trans
      (length_le_encProd_right encUnary _ p))
  have hpack2 := hpack p.2.2
    ((length_le_encProd_right (encList encBits) (encList encBits) p.2).trans
      (length_le_encProd_right encUnary _ p))
  have hilen : (interleaveBitsT.run () (packFixedList p.1 p.2.1)
      (packFixedList p.1 p.2.2)).length ≤ 4 * (p.2.1.length + p.2.2.length + 1) * (p.1 + 1) := by
    rw [length_interleaveBitsT_run, length_packFixedList, length_packFixedList]
    have hmin : min (p.2.1.length * (2 * p.1 + 1)) (p.2.2.length * (2 * p.1 + 1)) ≤
        (p.2.1.length + p.2.2.length) * (2 * p.1 + 1) :=
      (Nat.min_le_left _ _).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    nlinarith
  have hiterm : ((interleaveBitsT.run () (packFixedList p.1 p.2.1)
      (packFixedList p.1 p.2.2)).length + 1) * (p.1 + 1) ^ d2 ≤
      5 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by
    calc ((interleaveBitsT.run () _ _).length + 1) * (p.1 + 1) ^ d2
        ≤ (5 * (p.2.1.length + p.2.2.length + 1) * (p.1 + 1)) * (p.1 + 1) ^ d2 :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = 5 * ((p.2.1.length + p.2.2.length + 1) * (p.1 + 1) ^ (d2 + 1)) := by
          rw [pow_succ]
          ring
      _ ≤ 5 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hM3)
  have hM1p : p.1 + 1 ≤ M ^ d :=
    (show p.1 + 1 ≤ M by omega).trans (Nat.le_self_pow (by
      dsimp only [d]
      omega) M)
  have hpair : (encProd encUnary encBits (p.1, interleaveBitsT.run ()
      (packFixedList p.1 p.2.1) (packFixedList p.1 p.2.2))).length ≤
      2 * (encIn p).length + 5 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by
    rw [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    nlinarith
  have hm1 : (p.2.1.length + 1) * (p.1 + listMax List.length p.2.1 + 1) ^ d1 ≤
      (p.2.1.length + p.2.2.length + 1) * M ^ d := Nat.mul_le_mul (by omega) hM1
  have hm2 : (p.2.2.length + 1) * (p.1 + listMax List.length p.2.2 + 1) ^ d1 ≤
      (p.2.1.length + p.2.2.length + 1) * M ^ d := Nat.mul_le_mul (by omega) hM2
  linarith

/-- Zero-log `ComputableInOWithOutput` certificate for `zipFixedBits`: time and charged workspace
are `O(|in| + (|xs| + |ys| + 1) * (W + maxLen xs + maxLen ys + 1) ^ d)` (linear in list length,
polynomial in `W` and max element length). -/
theorem computableInOWithOutput_zipFixedBits :
    ∃ d, ComputableInOWithOutput
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => zipFixedBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encBits) (encList encBits)))
      (encList (encProd encBits encBits))
      (fun p => (encProd encUnary (encProd (encList encBits) (encList encBits)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1) ^ d)
      (fun p => (encProd encUnary (encProd (encList encBits) (encList encBits)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1) ^ d) := by
  let encIn := encProd encUnary (encProd (encList encBits) (encList encBits))
  obtain ⟨d1, hpack⟩ := computableInOWithOutput_packFixedList
  obtain ⟨d2, hunpack⟩ := computableInOWithOutput_unpackInterleaved
  have hfst : ComputableInOWithOutput (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.1)
      encIn encUnary (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.fst encUnary _
  have hxs : ComputableInOWithOutput (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.1)
      encIn (encList encBits) (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.fst' (ComputableInOWithOutput.snd encUnary _)
  have hys : ComputableInOWithOutput (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.2)
      encIn (encList encBits) (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.snd' (ComputableInOWithOutput.snd encUnary _)
  have hp1 := hpack.comp (hfst.prod hxs)
  have hp2 := hpack.comp (hfst.prod hys)
  have hinter :=
    (ComputableInOWithOutput.of_linear (interleaveBitsT.computableInDegree (enc₁ := encBits)
      (enc₂ := encBits) (encOut := encBits) (f := fun q => interleaveBitsT.run () q.1 q.2)
      fun _ => rfl)).comp_linear (hp1.prod hp2)
  have hfull := hunpack.comp (hfst.prod hinter)
  exact ⟨max d1 (d2 + 1), hfull.mono 24 (zipFixedBits_cost_bound d1 d2)
    (zipFixedBits_cost_bound d1 d2)⟩

/-- Typed fixed-width list zipping via `zipFixedBits` and total decoders. -/
@[expose] def zipFixed {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (decA : List Bool → α) (decB : List Bool → β) (W : ℕ) (xs : List α) (ys : List β) :
    List (α × β) :=
  (zipFixedBits W (xs.map encA) (ys.map encB)).map fun p => (decA p.1, decB p.2)

/-- When `decA, decB` invert `encA, encB` and every encoded element has length `≤ W`,
`zipFixed` equals `xs.zip ys` identically. -/
theorem zipFixed_eq_zip {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {decA : List Bool → α} {decB : List Bool → β}
    (hdecA : ∀ a, decA (encA a) = a) (hdecB : ∀ b, decB (encB b) = b)
    {W : ℕ} {xs : List α} {ys : List β}
    (hx : ∀ x ∈ xs, (encA x).length ≤ W) (hy : ∀ y ∈ ys, (encB y).length ≤ W) :
    zipFixed encA encB decA decB W xs ys = xs.zip ys := by
  unfold zipFixed
  rw [zipFixedBits_eq_zip
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨x, hxm, rfl⟩
      exact hx x hxm)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨y, hym, rfl⟩
      exact hy y hym)]
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp [hdecA, hdecB, ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))]

private theorem zipFixed_cost_bound {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (dz dm : ℕ) (p : ℕ × (List α × List β)) :
    let encIn := encProd encUnary (encProd (encList encA) (encList encB))
    let encRaw := encProd encUnary (encProd (encList encBits) (encList encBits))
    let zs := zipFixedBits p.1 (p.2.1.map encA) (p.2.2.map encB)
    let M := p.1 + listMax (fun x => (encA x).length) p.2.1 +
      listMax (fun y => (encB y).length) p.2.2 + 1
    let d := max dz (max dm 1)
    let B := (encRaw (p.1, (p.2.1.map encA, p.2.2.map encB))).length +
      ((p.2.1.map encA).length + (p.2.2.map encB).length + 1) *
        (p.1 + listMax List.length (p.2.1.map encA) +
          listMax List.length (p.2.2.map encB) + 1) ^ dz
    B + ((encList (encProd encBits encBits) zs).length +
      (zs.length + 1) * (listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^ dm) ≤
      (15 + 7 ^ dm) * ((encIn p).length + (p.2.1.length + p.2.2.length + 1) * M ^ d + 1) := by
  intro encIn encRaw zs M d B
  have hml1 : listMax List.length (p.2.1.map encA) =
      listMax (fun x => (encA x).length) p.2.1 := by
    simp [listMax, List.map_map, Function.comp_def]
  have hml2 : listMax List.length (p.2.2.map encB) =
      listMax (fun y => (encB y).length) p.2.2 := by
    simp [listMax, List.map_map, Function.comp_def]
  have hencEq : (encRaw (p.1, (p.2.1.map encA, p.2.2.map encB))).length = (encIn p).length := by
    dsimp only [encIn, encRaw]
    rw [encProd_apply, encProd_apply, encProd_apply, encProd_apply,
      ← encList_eq_encList_bits_map, ← encList_eq_encList_bits_map]
  have hB : B ≤ (encIn p).length + (p.2.1.length + p.2.2.length + 1) * M ^ d := by
    dsimp only [B, M]
    rw [hencEq, hml1, hml2, List.length_map, List.length_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))) _
  have hMpos : 1 ≤ M := by omega
  have hMd : M ≤ M ^ d := Nat.le_self_pow (by omega) M
  have hzsCard : zs.length ≤ p.2.1.length + p.2.2.length := by
    dsimp only [zs]
    rw [length_zipFixedBits, List.length_map, List.length_map]
    exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have hzsElem : ∀ q ∈ zs, (encProd encBits encBits q).length ≤ 6 * p.1 + 4 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_zipFixedBits_length_le p.1 (p.2.1.map encA) (p.2.2.map encB) hq
    enc_len
  have hzsEnc : (encList (encProd encBits encBits) zs).length ≤
      13 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by
    have hl := length_encList_le (encProd encBits encBits) zs hzsElem
    have hM : 2 * (6 * p.1 + 4) + 1 ≤ 13 * M ^ d :=
      (by omega : 2 * (6 * p.1 + 4) + 1 ≤ 13 * M).trans (Nat.mul_le_mul_left 13 hMd)
    calc (encList (encProd encBits encBits) zs).length
        ≤ (p.2.1.length + p.2.2.length + 1) * (2 * (6 * p.1 + 4) + 1) :=
          hl.trans (Nat.mul_le_mul_right _ (by omega))
      _ ≤ (p.2.1.length + p.2.2.length + 1) * (13 * M ^ d) := Nat.mul_le_mul_left _ hM
      _ = 13 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by ring
  have hpow : (listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^ dm ≤
      7 ^ dm * M ^ d := by
    have h1 : listMax (fun q => (encProd encBits encBits q).length) zs + 1 ≤ 7 * M := by
      have := listMax_le hzsElem
      omega
    calc _ ≤ (7 * M) ^ dm := Nat.pow_le_pow_left h1 dm
      _ = 7 ^ dm * M ^ dm := Nat.mul_pow 7 M dm
      _ ≤ 7 ^ dm * M ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMpos (by omega))
  have hmap : (zs.length + 1) *
      (listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^ dm ≤
      7 ^ dm * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by
    rw [show 7 ^ dm * ((p.2.1.length + p.2.2.length + 1) * M ^ d) =
      (p.2.1.length + p.2.2.length + 1) * (7 ^ dm * M ^ d) by ring]
    exact Nat.mul_le_mul (by omega) hpow
  have h7 : 1 ≤ 7 ^ dm := Nat.one_le_pow dm 7 (by omega)
  nlinarith

/-- Zero-log `ComputableInOWithOutput` certificate for typed `zipFixed`: time and charged
workspace are `O(|in| + (|xs| + |ys| + 1) * (W + maxLen xs + maxLen ys + 1) ^ d)` (linear in list
length, polynomial in `W` and max element length). -/
theorem computableInOWithOutput_zipFixed {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {decA : List Bool → α} {decB : List Bool → β}
    (hdecA : ComputableInPolyTime decA encBits encA)
    (hdecB : ComputableInPolyTime decB encBits encB) :
    ∃ d, ComputableInOWithOutput
      (fun p : ℕ × (List α × List β) => zipFixed encA encB decA decB p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encA) (encList encB)))
      (encList (encProd encA encB))
      (fun p => (encProd encUnary (encProd (encList encA) (encList encB)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax (fun x => (encA x).length) p.2.1 +
            listMax (fun y => (encB y).length) p.2.2 + 1) ^ d)
      (fun p => (encProd encUnary (encProd (encList encA) (encList encB)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax (fun x => (encA x).length) p.2.1 +
            listMax (fun y => (encB y).length) p.2.2 + 1) ^ d) := by
  let encIn := encProd encUnary (encProd (encList encA) (encList encB))
  let encRaw := encProd encUnary (encProd (encList encBits) (encList encBits))
  obtain ⟨dz, hz⟩ := computableInOWithOutput_zipFixedBits
  have hraw : ComputableInOWithOutput
      (fun p : ℕ × (List α × List β) => zipFixedBits p.1 (p.2.1.map encA) (p.2.2.map encB))
      encIn (encList (encProd encBits encBits)) _ _ :=
    hz.of_encIn_eq (fun p : ℕ × (List α × List β) => (p.1, (p.2.1.map encA, p.2.2.map encB)))
      fun p => by
        dsimp only [encIn, encRaw]
        rw [encProd_apply, encProd_apply, encProd_apply, encProd_apply,
          ← encList_eq_encList_bits_map, ← encList_eq_encList_bits_map]
  obtain ⟨dm, hm⟩ := ComputableInOWithOutput.streamMap
    (encA := encProd encBits encBits) (encB := encProd encA encB)
    (f := fun q : List Bool × List Bool => (decA q.1, decB q.2))
    ((hdecA.comp (by polytime)).prod (hdecB.comp (by polytime)))
  have hcomp := hm.comp hraw
  refine ⟨max dz (max dm 1),
    (hcomp.mono (15 + 7 ^ dm) (fun p => ?_) (fun p => ?_)).of_enc_eq fun _ => rfl⟩
  · simpa only [Function.comp_def] using zipFixed_cost_bound encA encB dz dm p
  · have h := zipFixed_cost_bound encA encB dz dm p
    dsimp only [Function.comp_def, encIn, encRaw] at h ⊢
    omega

/-! ### Unconditional degree-1/1 replication and right-padding for empty-encoded elements -/

/-- Unary replication `n ↦ List.replicate n a` has unconditional degree-1/1 linear time and space
whenever `encA a = []` (since `encList encA (List.replicate n a) = List.replicate n false`). -/
theorem ComputableInDegree.replicate_of_enc_nil {α : Type} {encA : α ↪ List Bool} {a : α}
    (ha : encA a = []) :
    ComputableInDegree (fun n : ℕ => List.replicate n a) encUnary (encList encA) 1 1 :=
  (ComputableInDegree.bitsReplicate false).of_enc_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, encList_cons, ha, delimit, ih]

/-- Truncating or right-padding `v : List α` to exact unary length `ℓ` with an empty-encoded
element `a` (`encA a = []`) has unconditional degree-1/1 linear time and space. -/
theorem ComputableInDegree.padRight_of_enc_nil {α : Type} {encA : α ↪ List Bool} {a : α}
    (ha : encA a = []) :
    ComputableInDegree (fun p : ℕ × List α => (p.2 ++ List.replicate p.1 a).take p.1)
      (encProd encUnary (encList encA)) (encList encA) 1 1 := by
  let encIn := encProd encUnary (encList encA)
  have hℓ : ComputableInOWithOutput (fun p : ℕ × List α => p.1) encIn encUnary
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.fst encUnary (encList encA)
  have hv : ComputableInOWithOutput (fun p : ℕ × List α => p.2) encIn (encList encA)
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.snd encUnary (encList encA)
  have hrep := (replicate_of_enc_nil ha).inO_one.comp_linear hℓ
  have htake := (takeUnary encA).inO_one.comp_linear ((hv.listAppend' hrep).prod hℓ)
  exact htake.computableInDegree
    ⟨3, fun _ => by
      simp only [pow_one]
      omega⟩
    ⟨3, fun _ => by
      simp only [pow_one]
      omega⟩ le_rfl

/-- Unconditional `O(|encList encA v| + ℓ)` time and charged-workspace certificate for
right-padding/truncating `v` to length `ℓ` with any empty-encoded element `a` (`encA a = []`). -/
theorem computableInOWithOutput_padRight_of_enc_nil {α : Type} {encA : α ↪ List Bool} {a : α}
    (ha : encA a = []) :
    ComputableInOWithOutput (fun p : ℕ × List α => (p.2 ++ List.replicate p.1 a).take p.1)
      (encProd encUnary (encList encA)) (encList encA)
      (fun p => (encList encA p.2).length + p.1)
      (fun p => (encList encA p.2).length + p.1) :=
  (ComputableInDegree.padRight_of_enc_nil ha).inO_one.mono 3 (fun p => by enc_len)
    (fun p => by enc_len)

end Turing.MultiTapeTM
