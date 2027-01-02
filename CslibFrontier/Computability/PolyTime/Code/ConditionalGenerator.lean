/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Code.LinearWords
public import CslibFrontier.Foundations.Data.Code.ConditionalGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose

/-!
# Machine complexity of generator construction by conditional expectation

For [GuruswamiRudraSudan2025, Exercise 4.8(v)], enumerate all k-symbol messages
once and use binary integers for scores. Recompute the prefix weights from
the chosen columns. This is polynomial in n and q^k for every fixed field.
-/

public section

namespace Cslib.Code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Matrix

variable {F X : Type} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ} {e : X ↪ List Bool}

private def score (xs rows : List (List F)) (d n : ℕ) : ℕ :=
  (xs.map fun x => if decide (0 < wordWeight x) then
    ((List.range (d - imageWeight rows x)).map fun i =>
      n.choose i * (Fintype.card F - 1) ^ i).sum else 0).sum

private theorem score_eq (rows : List (List F)) (d n k : ℕ) :
    score (wordTable F k) rows d n =
      completionScore n (fun x : Fin k → F => d - imageWeight rows (List.ofFn x)) := by
  rw [score, ← map_ofFn_wordEnumeration, List.map_map,
    ← List.sum_toFinset _ (nodup_wordEnumeration F k)]
  have he : (wordEnumeration F k).toFinset = univ := by ext; simp [mem_wordEnumeration]
  rw [he, completionScore, ← filter_ne']
  simp only [Function.comp_apply, wordWeight_ofFn, hammingNorm_pos_iff, decide_eq_true_eq,
    sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  · rfl

private theorem score_poly {xs rows : X → List (List F)} {d n : X → ℕ}
    (hx : ComputableInPolyTime xs e (encCodeRows F))
    (hr : ComputableInPolyTime rows e (encCodeRows F))
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => score (xs a) (rows a) (d a) (n a)) e encNat := by
  have hp := fst e (encList (encFinite F))
  have hw := snd e (encList (encFinite F))
  have hm := imageWeight_polyTime (hr.comp hp) hw
  have hl := unary_range' (unary_sub.comp ((hd.comp hp).prod hm))
  refine binary_sum.comp (mapWithInput hx (ComputableInPolyTime.ite
    (unary_lt' (const 0) (wordWeight_polyTime hw)) ?_ (const 0)))
  exact binary_sum.comp (mapWithInput hl (binary_mul'
    (binary_choose' (hn.comp (hp.comp (fst _ _))) (snd _ _))
    (binary_pow' (const (Fintype.card F - 1)) (snd _ _))))

private def best (xs rows : List (List F)) (d n : ℕ) : List F :=
  xs.tail.foldl (fun u v => if decide (score xs (v :: rows) d n < score xs (u :: rows) d n)
    then v else u) (xs.headD [])

private theorem best_eq (rows : List (List F)) (d n k : ℕ) :
    best (wordTable F k) rows d n =
      List.ofFn (minimizingColumn (wordEnumeration F k) n
        (fun x => d - imageWeight rows (List.ofFn x))) := by
  let g := fun x : Fin k → F => d - imageWeight rows (List.ofFn x)
  let f := fun u => completionScore n (residualWeight g u)
  let step := fun u v => if decide (score (wordTable F k) (v :: rows) d n <
    score (wordTable F k) (u :: rows) d n) then v else u
  have he (u : Fin k → F) : score (wordTable F k) (List.ofFn u :: rows) d n = f u := by
    rw [score_eq]
    unfold f
    congr 1
    funext x
    rw [imageWeight_cons, residualWeight, Nat.sub_add_eq]
  have haux (l : List (Fin k → F)) (u : Fin k → F) :
      (l.map List.ofFn).foldl step (List.ofFn u) =
        List.ofFn ((l.foldl (List.argAux fun b c => f b < f c) (some u)).getD 0) := by
    induction l generalizing u with
    | nil => rfl
    | cons v l ih =>
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      simp only [step, decide_eq_true_eq] at ih
      simp only [step, List.argAux, he, decide_eq_true_eq]
      split <;> exact ih _
  have hm := mem_wordEnumeration (0 : Fin k → F)
  unfold best minimizingColumn
  rw [show (wordTable F k).tail = ((wordEnumeration F k).map List.ofFn).tail by
        rw [map_ofFn_wordEnumeration],
      show (wordTable F k).headD [] = ((wordEnumeration F k).map List.ofFn).headD [] by
        rw [map_ofFn_wordEnumeration]]
  cases h : wordEnumeration F k with
  | nil => simp [h] at hm
  | cons u l => exact haux l u

private theorem best_bound (xs rows : List (List F)) (d n : ℕ) :
    (encList (encFinite F) (best xs rows d n)).length ≤ (encCodeRows F xs).length := by
  have aux (ys : List (List F)) (u : List F) (h : u ∈ xs) (hy : ys ⊆ xs) :
      ys.foldl (fun a b => if decide (score xs (b :: rows) d n < score xs (a :: rows) d n)
        then b else a) u ∈ xs := by
    induction ys generalizing u with
    | nil => exact h
    | cons b ys ih =>
      apply ih
      · dsimp only
        split
        · exact hy (by simp)
        · exact h
      · exact fun _ hmem => hy (List.mem_cons_of_mem _ hmem)
  cases xs with
  | nil => simp [best, encCodeRows]
  | cons a l =>
    exact SizedListEncoding.length_elem_le (encA := encList (encFinite F))
      (encL := encCodeRows F) _ _ (aux l a (by simp) (List.subset_cons_of_subset _ (by simp)))

private theorem best_poly {xs rows : X → List (List F)} {d n : X → ℕ}
    (hx : ComputableInPolyTime xs e (encCodeRows F))
    (hr : ComputableInPolyTime rows e (encCodeRows F))
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => best (xs a) (rows a) (d a) (n a)) e
      (encList (encFinite F)) := by
  let E := encList (encFinite F)
  let step := fun a u v => if decide (score (xs a) (v :: rows a) (d a) (n a) <
    score (xs a) (u :: rows a) (d a) (n a)) then v else u
  have hp := fst (encProd e E) E
  have hv := snd (encProd e E) E
  have hs := fun {u} (hu : ComputableInPolyTime u (encProd (encProd e E) E) E) =>
    score_poly (hx.comp hp.fst') (cons' hu (hr.comp hp.fst')) (hd.comp hp.fst')
      (hn.comp hp.fst')
  have h0 := (headD (encA := E) []).comp hx
  refine foldlWith_inv (step := step) id' ((tail (encA := E)).comp hx) h0
    (ComputableInPolyTime.ite (binary_lt' (hs hv) (hs hp.snd')) hv hp.snd')
    (fun a u => (E u).length ≤ (encCodeRows F (xs a)).length) ?_ ?_
    hx.polyBounded_length (fun _ _ h => h)
  · intro a
    cases xs a with
    | nil => simp [E, encCodeRows]
    | cons b l =>
      exact SizedListEncoding.length_elem_le (encA := E) (encL := encCodeRows F)
        (b :: l) b (by simp)
  · intro a u v hv' hu
    unfold step
    split
    · exact SizedListEncoding.length_elem_le (encA := E) (encL := encCodeRows F)
        _ _ (List.mem_of_mem_tail hv')
    · exact hu

private def generate (xs : List (List F)) (d n : ℕ) (rows : List (List F)) : List (List F) :=
  (List.range n).reverse.foldl (fun M i => best xs M d i :: M) rows

private theorem generate_eq (k n d : ℕ) (rows : List (List F)) :
    generate (wordTable F k) d n rows =
      (matrixWords (conditionalGenerator (wordEnumeration F k) n
        (fun x => d - imageWeight rows (List.ofFn x)))).reverse ++ rows := by
  induction n generalizing rows with
  | zero => simp [generate, matrixWords]
  | succ n ih =>
    let vs := wordEnumeration F k
    let g := fun x : Fin k → F => d - imageWeight rows (List.ofFn x)
    let v := minimizingColumn vs n g
    have he : (fun x : Fin k → F => d - imageWeight (List.ofFn v :: rows) (List.ofFn x)) =
        residualWeight g v := by
      funext x
      rw [imageWeight_cons, residualWeight, Nat.sub_add_eq]
    rw [generate, List.range_succ, List.reverse_append, List.reverse_singleton, List.cons_append,
      List.nil_append, List.foldl_cons, best_eq]
    change generate (wordTable F k) d n (List.ofFn v :: rows) = _
    rw [ih, he, conditionalGenerator_succ, matrixWords, matrixWords, List.ofFn_succ]
    simp only [List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl

private theorem generate_poly {xs : X → List (List F)} {d n : X → ℕ}
    (hx : ComputableInPolyTime xs e (encCodeRows F))
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => generate (xs a) (d a) (n a) []) e (encCodeRows F) := by
  have hp := fst (encProd e (encCodeRows F)) encUnary
  refine foldlWith_of_bounded_growth (step := fun a M i => best (xs a) M (d a) i :: M)
    id' (listReverseWithInput (unary_range' hn)) (const [])
    (cons' (best_poly (hx.comp hp.fst') hp.snd' (hd.comp hp.fst') (snd _ _)) hp.snd')
    (((PolyBounded.const 2).mul hx.polyBounded_length).add (.const 1)) ?_
  intro a M i _
  have hb := best_bound (xs a) M (d a) i
  rw [encCodeRows, encList_cons, List.length_append, length_delimit]
  unfold encCodeRows at hb
  omega

/-- Full machine bound for Algorithm 4.5.1. Inputs are unary block length,
dimension and requested distance. The transposed generator is output as rows.
The time and space bounds are polynomial in n and q^k when k,d ≤ n. -/
theorem conditionalGenerator_computableInO (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun p => matrixWords (conditionalGenerator (wordEnumeration F p.width) p.height
        (fun _ => p.threshold))) encCodeSearch (encCodeRows F)
      (fun p => C * 2 ^ (D * p.width) *
        ((encCodeSearch p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * p.width) *
        ((encCodeSearch p).length + 1) ^ D) := by
  have hp := fst encCodeSearch (encCodeRows F)
  have ht := listReverseWithInput (generate_poly (snd encCodeSearch (encCodeRows F))
    (encCodeSearch_threshold_polyTime hp) (encCodeSearch_height_polyTime hp))
  have hk := encCodeSearch_width_polyTime id'
  have h := computableInO_of_wordTable (F := F)
    (f := fun p xs => (generate xs p.threshold p.height []).reverse) hk ht
  simpa only [generate_eq, imageWeight_nil, Nat.sub_zero, List.append_nil,
    List.reverse_reverse] using h

end Cslib.Code
