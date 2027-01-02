/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Selective
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# Selector winner and loser folds

Repeatedly keeping the word chosen by a selector preserves whether some input belongs to the
selected language. Keeping the other word preserves whether every input belongs. Both folds
take a head and a tail so that their output is always one of the inputs.

## Main results

* `Cslib.Complexity.selectorWinner_mem_iff`, `Cslib.Complexity.selectorLoser_mem_iff`: the winner
  belongs to the selected language exactly when some input belongs, and the loser exactly when
  all inputs belong.
* `Cslib.Complexity.computableInPolyTime_selectorWinner`,
  `Cslib.Complexity.computableInPolyTime_selectorLoser`: both folds are polynomial-time.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Left-fold tournament using a Boolean selector `g`: returns an element of `a :: l` that lies in
`A` whenever any element of `a :: l` lies in `A`. -/
@[expose] def selectorWinner {α : Type*} (g : α × α → Bool) (a : α) (l : List α) : α :=
  l.foldl (fun acc x => if g (acc, x) then acc else x) a

/-- Complement-selector tournament fold: returns an element of `a :: l` that lies outside `A`
whenever any element of `a :: l` lies outside `A`. -/
@[expose] def selectorLoser {α : Type*} (g : α × α → Bool) (a : α) (l : List α) : α :=
  selectorWinner (fun p => !g p) a l

/-- `selectorWinner` always outputs one of its input elements. -/
theorem selectorWinner_mem_cons {α : Type*} (g : α × α → Bool) (a : α) (l : List α) :
    selectorWinner g a l ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons b bs ih =>
    unfold selectorWinner at ih ⊢
    rw [List.foldl_cons]
    have hmem := ih (if g (a, b) then a else b)
    rcases List.mem_cons.mp hmem with h | h
    · rw [h]
      by_cases hgb : g (a, b) = true <;> simp [hgb]
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b h)

/-- The selector winner belongs to `A` exactly when some input belongs to `A`. -/
theorem selectorWinner_mem_iff {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    (a : α) (l : List α) : selectorWinner g a l ∈ A ↔ ∃ x ∈ a :: l, x ∈ A := by
  refine ⟨fun h => ⟨_, selectorWinner_mem_cons g a l, h⟩, ?_⟩
  induction l generalizing a with
  | nil =>
    rintro ⟨x, hx, hxA⟩
    simpa only [selectorWinner, List.foldl_nil, List.mem_singleton.mp hx] using hxA
  | cons b bs ih =>
    rintro ⟨x, hx, hxA⟩
    change selectorWinner g (if g (a, b) then a else b) bs ∈ A
    apply ih
    rcases List.mem_cons.mp hx with hxa | hxb
    · exact ⟨_, List.mem_cons_self, hsel a b (.inl (hxa ▸ hxA))⟩
    · rcases List.mem_cons.mp hxb with hxb' | hxbs
      · exact ⟨_, List.mem_cons_self, hsel a b (.inr (hxb' ▸ hxA))⟩
      · exact ⟨x, List.mem_cons_of_mem _ hxbs, hxA⟩

/-- The selector loser belongs to `A` exactly when every input belongs to `A`. -/
theorem selectorLoser_mem_iff {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    (a : α) (l : List α) : selectorLoser g a l ∈ A ↔ ∀ x ∈ a :: l, x ∈ A := by
  classical
  simpa only [selectorLoser, Set.mem_compl_iff, not_exists, not_and, not_not]
    using not_congr (selectorWinner_mem_iff (A := Aᶜ) (g := fun p => !g p)
      (boolSelector_compl hsel) a l)

/-- `selectorWinner` is computable in polynomial time. -/
theorem computableInPolyTime_selectorWinner {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {g : α × α → Bool} {init : γ → α} {list : γ → List α}
    (hg : ComputableInPolyTime g (encProd encA encA) encBool)
    (hinit : ComputableInPolyTime init encIn encA)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => selectorWinner g (init x) (list x)) encIn encA := by
  have hstep : ComputableInPolyTime
      (fun p : α × α => if g (p.1, p.2) then p.1 else p.2) (encProd encA encA) encA := by
    polytime
  have hcons : ComputableInPolyTime (fun x => init x :: list x) encIn (encList encA) := by
    polytime
  refine ComputableInPolyTime.foldl' hlist hinit hstep hcons.polyBounded_length fun x i _ => ?_
  have hmem : ((list x).take i).foldl (fun acc y => if g (acc, y) then acc else y) (init x) ∈
      init x :: list x := by
    have hsub := selectorWinner_mem_cons g (init x) ((list x).take i)
    unfold selectorWinner at hsub
    rcases List.mem_cons.mp hsub with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_take h)
  exact SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) _ _ hmem

/-- `selectorLoser` is computable in polynomial time. -/
theorem computableInPolyTime_selectorLoser {α γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {g : α × α → Bool} {init : γ → α} {list : γ → List α}
    (hg : ComputableInPolyTime g (encProd encA encA) encBool)
    (hinit : ComputableInPolyTime init encIn encA)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => selectorLoser g (init x) (list x)) encIn encA :=
  computableInPolyTime_selectorWinner (ComputableInPolyTime.bool_not.comp hg) hinit hlist

end Cslib.Complexity
