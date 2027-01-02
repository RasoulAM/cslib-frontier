/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Code.WordEnumeration
public import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Gilbert packing on a multi-tape Turing machine

The machine takes unary length and radius and outputs a framed list of words.
The list implementation refines `gilbertGreedy` on the reverse enumeration.
-/

public section

namespace Cslib.Code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {F X : Type} [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] in
private theorem distance_list (z : F) (u v : Fin n → F) :
    ((List.range n).map fun i =>
      if (List.ofFn u).getD i z = (List.ofFn v).getD i z then 0 else 1).sum =
        hammingDist u v := by
  rw [List.sum_map_range, hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.getD_ofFn]
  split <;> simp_all

private def acceptWord (z : F) (r : ℕ) (acc : List (List F)) (x : List F) : List (List F) :=
  if acc.all (fun y => decide (r < ((List.range x.length).map fun i =>
      if y.getD i z = x.getD i z then 0 else 1).sum))
    then x :: acc else acc

omit [Fintype F] in
private theorem acceptWord_spec (z : F) (r : ℕ) (xs : List (Fin n → F)) :
    (((xs.map List.ofFn).reverse.foldl (acceptWord z r) []).toFinset) =
      (gilbertGreedy r xs).image List.ofFn := by
  induction xs with
  | nil => simp [gilbertGreedy]
  | cons x xs ih =>
    rw [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      acceptWord, gilbertGreedy, List.length_ofFn]
    have he : ∀ (C : List (List F)), C.toFinset = (gilbertGreedy r xs).image List.ofFn →
        (C.all (fun y => decide (r < ((List.range n).map fun i =>
          if y.getD i z = (List.ofFn x).getD i z then 0 else 1).sum)) = true ↔
          ∀ y ∈ gilbertGreedy r xs, r < hammingDist y x) := by
      intro C hc
      simp only [List.all_eq_true, decide_eq_true_eq, ← List.mem_toFinset, hc,
        Finset.mem_image, forall_exists_index, and_imp]
      constructor
      · intro hf y hy
        rw [← distance_list z y x]
        exact hf _ y hy rfl
      · rintro hf _ y hy rfl
        rw [distance_list]
        exact hf y hy
    rw [if_congr (he _ ih) rfl rfl]
    dsimp only
    split <;> simp only [*, List.toFinset_cons, Finset.image_insert]

variable {e : X ↪ List Bool}

private theorem acceptWord_polyTime (z : F) :
    ComputableInPolyTime (fun p : (ℕ × List (List F)) × List F =>
      acceptWord z p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encCodeRows F)) (encList (encFinite F)))
      (encCodeRows F) := by
  let E := encList (encFinite F)
  let I := encProd (encProd encUnary (encList E)) E
  have hp := id' (encIn := I)
  refine ComputableInPolyTime.ite (allWithInput hp.fst'.snd' ?_)
    (cons' hp.snd' hp.fst'.snd') hp.fst'.snd'
  have hx := (fst I E).snd'
  refine unary_lt.comp ((fst I E).fst'.fst'.prod (unary_sum.comp
    (mapWithInput (unary_range' ((ComputableInPolyTime.length (encFinite F)).comp hx)) ?_)))
  have hi := snd (encProd I E) encUnary
  have hw := fst (encProd I E) encUnary
  have hpair := (listGetDWithInput hw.snd' hi z).prod (listGetDWithInput hw.fst'.snd' hi z)
  exact finite_cases (branch := fun p _ => if p.1 = p.2 then 0 else 1)
    hpair (fun _ => const _)

/-- Algorithm 4.2.1 in time and space 2^O(n) times a polynomial in the unary
parameters, hence q^O(n) for a fixed nontrivial alphabet and radius at most n.
The output order is immaterial, and its set is exactly the greedy code. -/
theorem gilbertGreedy_computableInO (F : Type) [Fintype F] [DecidableEq F] :
    ∃ (f : ℕ × ℕ → List (List F)) (C D : ℕ),
      (∀ n r, (f (n,r)).toFinset =
        (gilbertGreedy r (wordEnumeration F n).reverse).image List.ofFn) ∧
      ComputableInOWithOutput f (encProd encUnary encUnary) (encCodeRows F)
        (fun a => C * 2 ^ (D * a.1) * ((encProd encUnary encUnary a).length + 1) ^ D)
        (fun a => C * 2 ^ (D * a.1) * ((encProd encUnary encUnary a).length + 1) ^ D) := by
  -- For an empty alphabet there is at most one word at each length.
  rcases isEmpty_or_nonempty F with hF | hF
  · obtain ⟨C, D, hc⟩ := computableInO_of_wordTable (F := F)
      (f := fun _ l => l) (fst encUnary encUnary)
      (snd (encProd encUnary encUnary) (encCodeRows F))
    refine ⟨_, C, D, ?_, hc⟩
    intro n r
    change (wordTable F n).toFinset = _
    rw [← map_ofFn_wordEnumeration, List.toFinset_map]
    have he : gilbertGreedy r (wordEnumeration F n).reverse =
        (wordEnumeration F n).toFinset := by
      obtain ⟨hs, _, hcover⟩ := gilbertGreedy_spec r (wordEnumeration F n).reverse
      refine Finset.Subset.antisymm (by simpa using hs) ?_
      intro x hx
      obtain ⟨y, hy, _⟩ := hcover x (by simpa using hx)
      rwa [Subsingleton.elim x y]
    rw [he]
  obtain ⟨z⟩ := hF
  let E := encList (encFinite F)
  let I := encProd encUnary encUnary
  have hl := snd I (encList E)
  have hr := (fst I (encList E)).snd'
  have ht := foldlWith_of_bounded_growth (step := acceptWord z) hr hl
    (const [] (encOut := encList E)) (acceptWord_polyTime z)
    (((PolyBounded.const 2).mul hl.polyBounded_length).add (.const 1))
    (by
      intro p s w hw
      have h := SizedListEncoding.length_elem_le (encA := E) (encL := encList E) p.2 w hw
      unfold acceptWord
      split
      · rw [encList_cons, List.length_append, length_delimit]
        omega
      · omega)
  obtain ⟨C, D, hc⟩ := computableInO_of_wordTable (F := F)
    (f := fun p l => l.foldl (acceptWord z p.2) []) (fst encUnary encUnary) ht
  refine ⟨_, C, D, ?_, hc⟩
  intro n r
  simpa only [List.map_reverse, map_ofFn_wordEnumeration, List.reverse_reverse] using
    acceptWord_spec z r (wordEnumeration F n).reverse

end Cslib.Code
