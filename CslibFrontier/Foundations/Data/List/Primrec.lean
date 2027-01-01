/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/Primrec/List.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursiveness of list functions and relations

## Main results

* `Primrec.list_isPrefix`: the list prefix relation `<+:` is primitive recursive.
* `Primrec.list_sublists`: listing the sublists of a list is primitive recursive.
* `Cslib.ForMathlib.Primrec.list_replicate`: `List.replicate` is primitive recursive.
* `Cslib.ForMathlib.Primrec.list_sections`: listing the sections (choice lists) of a list of
  lists is primitive recursive.
* `Cslib.ForMathlib.Primrec.list_countP`: counting the entries of a list that satisfy a primitive
  recursive predicate is primitive recursive.
* `Cslib.ForMathlib.Computable.list_map`: mapping a computable function over a computable list is
  computable.
-/

public section

namespace Primrec

/-- The list prefix relation `<+:` is primitive recursive. -/
theorem list_isPrefix {α : Type*} [Primcodable α] :
    PrimrecRel (fun l₁ l₂ : List α => l₁ <+: l₂) := by
  have H : PrimrecRel (fun l₁ l₂ : List α => l₂.take l₁.length = l₁) :=
    Primrec.eq.comp (list_take.comp (list_length.comp fst) snd) fst
  exact H.of_eq fun _ => by simp [List.prefix_iff_eq_take, eq_comm]

/-- Listing the sublists of a list is primitive recursive. -/
theorem list_sublists {α : Type*} [Primcodable α] :
    Primrec (List.sublists : List α → List (List α)) :=
  list_foldr .id (.const [[]]) <| .to₂ <| list_flatMap (snd.comp snd) <| .to₂ <|
    list_cons.comp snd <| list_cons.comp (list_cons.comp (fst.comp (snd.comp fst)) snd) (.const [])

end Primrec

open Primrec

namespace Cslib.ForMathlib.Primrec

/-- `List.replicate` is primitive recursive. -/
theorem list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (List.replicate : ℕ → α → List α) :=
  (list_map (list_range.comp fst) (snd.comp fst).to₂).of_eq fun _ ↦ by
    simp [List.map_const']

/-- Listing the sections of a list of lists, the lists choosing one entry from each, is
primitive recursive. -/
theorem list_sections {α : Type*} [Primcodable α] :
    Primrec (List.sections : List (List α) → List (List α)) :=
  (list_foldr .id (.const [[]]) <| .to₂ <| list_flatMap (snd.comp snd) <| .to₂ <|
    list_map (fst.comp (snd.comp fst)) <| .to₂ <| list_cons.comp snd (snd.comp fst)).of_eq
    fun L ↦ by induction L <;> simp_all [List.sections]

/-- Counting the entries of a list that satisfy a primitive recursive predicate is primitive
recursive. -/
theorem list_countP {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Bool} (hf : _root_.Primrec f) (hp : Primrec₂ p) :
    _root_.Primrec fun a => (f a).countP (p a) :=
  (list_length.comp (listFilterMap hf (cond hp (option_some.comp snd) (.const none)).to₂)).of_eq
    fun a => by
      rw [List.countP_eq_length_filter, ← List.filterMap_eq_filter]
      congr 2
      funext b
      rw [Option.guard_apply]
      cases p a b <;> rfl

end Cslib.ForMathlib.Primrec

namespace Cslib.ForMathlib.Computable

/-- Mapping a computable function over a computable list is computable. -/
theorem list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : _root_.Computable f) (hg : Computable₂ g) :
    _root_.Computable fun a => (f a).map (g a) := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b⟩⟩
  · exact (_root_.Computable.const []).of_eq fun a => by
      rw [(List.eq_nil_iff_forall_not_mem (l := f a)).2 fun x _ => isEmptyElim x, List.map_nil]
  have key : ∀ (l : List β) (G : β → σ) (k : ℕ), k ≤ l.length →
      Nat.rec (motive := fun _ => List σ) [] (fun m L => L ++ [G (l.getD m b)]) k =
        (l.take k).map G := by
    intro l G k hk
    induction k with
    | zero => simp
    | succ k ih =>
      change Nat.rec (motive := fun _ => List σ) [] (fun m L => L ++ [G (l.getD m b)]) k ++
        [G (l.getD k b)] = _
      rw [ih (by omega), List.take_add_one, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, Option.getD_some, List.map_append, List.map_cons,
        List.map_nil]
  refine (_root_.Computable.nat_rec (f := fun a => (f a).length) (g := fun _ => ([] : List σ))
    (h := fun a p => p.2 ++ [g a ((f a).getD p.1 b)])
    (_root_.Computable.list_length.comp hf) (_root_.Computable.const [])
    (_root_.Computable.list_concat.comp (_root_.Computable.snd.comp _root_.Computable.snd)
      (hg.comp _root_.Computable.fst ((Primrec.list_getD b).to_comp.comp
        (hf.comp _root_.Computable.fst) (_root_.Computable.fst.comp _root_.Computable.snd)))).to₂
    ).of_eq fun a => ?_
  exact (key _ _ _ le_rfl).trans (by rw [List.take_length])

end Cslib.ForMathlib.Computable
