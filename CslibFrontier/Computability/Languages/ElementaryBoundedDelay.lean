/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Morphism
public import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# Unbounded delay forces a defect, and elementary morphisms have bounded delay

Corollary 4.4 of [ChoffrutKarhumaki1997] (Section 4.2, p. 359) says that a finite set of words
without bounded delay (from left to right) has prefix rank `‖X(p)‖ < ‖X‖`. We prove it for the
letter images of a word morphism `h` on a finite alphabet `Σ`: if `h` has no bounded delay, then
`p(h(Σ)) < ‖Σ‖`. Theorem 4.6 (p. 368), that every elementary morphism has bounded delay, follows,
because `d(h(Σ)) ≤ p(h(Σ))` and `h` is elementary iff `d(h(Σ)) = ‖Σ‖`.

Bounded delay is `HasBoundedDelay`, the chapter's definition in Section 2.4 (p. 339): it requires
`|u| ≥ p` where the source requires `u ∈ Σ^p`, which is equivalent.

The source proves Corollary 4.4 through its Procedure P (p. 357). Our proof runs one step of it
on morphisms, by induction on `∑ₐ |h(a)|`. If `h(a)` is a proper prefix of `h(b)` with `a ≠ b`,
replace `h(b) = h(a)t` by `t`. This gives a morphism `h'` with `h = h' ∘ e`, where `e` is the
basic morphism `b ↦ ab`. The prefix hulls of `h(Σ)` and `h'(Σ)` coincide, and `h'` again has no
bounded delay.

## Main results

* `Cslib.ForMathlib.Language.Hom.prefixRank_lt_card_of_forall_not_hasBoundedDelay`:
  Corollary 4.4, for the letter images of a morphism.
* `Cslib.Combinatorics.Words.IsElementary.exists_hasBoundedDelay`: Theorem 4.6.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Chapter 6][ChoffrutKarhumaki1997]
-/

public section

open _root_.Language (Hom)
open _root_.Language.Hom
open Cslib.Combinatorics.Words

namespace Cslib.ForMathlib.Language.Hom

universe u v

variable {α : Type u} {β : Type v}

/-- The basic morphism `b ↦ ab`, fixing every other letter. -/
private def expandLetter [DecidableEq α] (a b : α) : Hom α α :=
  lift (Function.update (fun c => [c]) b [a, b])

private theorem expandLetter_cons [DecidableEq α] (a b c : α) (w : List α) :
    expandLetter a b (c :: w) =
      if c = b then a :: b :: expandLetter a b w else c :: expandLetter a b w := by
  rw [map_cons]
  split_ifs with hc
  · subst hc
    simp [expandLetter, lift_eq_flatMap]
  · simp [expandLetter, lift_eq_flatMap, Function.update_of_ne hc]

private theorem length_le_expandLetter [DecidableEq α] (a b : α) (w : List α) :
    w.length ≤ (expandLetter a b w).length :=
  IsPropagating.length_le (fun c => by
    rw [expandLetter_cons]
    split_ifs <;> exact List.cons_ne_nil _ _) w

/-- The image of a nonempty word under `b ↦ ab` starts with a letter other than `b`. -/
private theorem exists_cons_expandLetter [DecidableEq α] {a b : α} (hab : a ≠ b) (y : α)
    (w : List α) : ∃ x w', expandLetter a b (y :: w) = x :: w' ∧ x ≠ b ∧ w.length ≤ w'.length := by
  rw [expandLetter_cons]
  split_ifs with hy
  · exact ⟨a, _, rfl, hab, (length_le_expandLetter a b w).trans (by simp)⟩
  · exact ⟨y, _, rfl, hy, length_le_expandLetter a b w⟩

/-- If `h(b) = h(a)t` and `g` agrees with `h` except that `g(b) = t`, then `h = g ∘ e` for the
basic morphism `e : b ↦ ab`. -/
private theorem apply_eq_apply_expandLetter [DecidableEq α] {h g : Hom α β} {a b : α}
    (hab : a ≠ b) {t : List β} (ht : h [b] = h [a] ++ t) (hgb : g [b] = t)
    (hgc : ∀ c, c ≠ b → g [c] = h [c]) (w : List α) : h w = g (expandLetter a b w) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [map_cons h, ih, expandLetter_cons]
    split_ifs with hc
    · rw [hc, map_cons g a, map_cons g b, ← List.append_assoc, ht, hgb, hgc a hab]
    · rw [map_cons g c, hgc c hc]

/-- If `h(b) = h(a)t` with `t ≠ []` and `g` agrees with `h` except that `g(b) = t`, then unbounded
delay of `h` implies unbounded delay of `g`. -/
private theorem not_hasBoundedDelay_of_expandLetter {h g : Hom α β} {a b : α}
    (hab : a ≠ b) {t : List β} (ht : h [b] = h [a] ++ t) (htne : t ≠ []) (hgb : g [b] = t)
    (hgc : ∀ c, c ≠ b → g [c] = h [c]) (hd : ∀ p, ¬HasBoundedDelay h p) (p : ℕ) :
    ¬HasBoundedDelay g p := by
  classical
  intro H
  have hd' := hd (p + 1)
  simp only [HasBoundedDelay, not_forall] at hd'
  obtain ⟨c, d, u, v, hlen, hpre, hcd⟩ := hd'
  rw [apply_eq_apply_expandLetter hab ht hgb hgc, apply_eq_apply_expandLetter hab ht hgb hgc,
    expandLetter_cons, expandLetter_cons] at hpre
  have hu := length_le_expandLetter a b u
  by_cases hc : c = b <;> by_cases hd : d = b <;> simp only [hc, hd, ite_true, ite_false] at hpre
  · exact hcd (hc.trans hd.symm)
  · by_cases hda : d = a
    · rw [hda, map_cons g a (b :: expandLetter a b u), map_cons g a (expandLetter a b v)] at hpre
      replace hpre := (List.prefix_append_right_inj _).mp hpre
      cases v with
      | nil =>
        rw [map_cons g b, hgb, map_nil, map_nil, List.prefix_nil, List.append_eq_nil_iff] at hpre
        exact htne hpre.1
      | cons y v =>
        obtain ⟨x, w', hx, hxb, _⟩ := exists_cons_expandLetter hab y v
        rw [hx] at hpre
        exact hxb (H b x _ _ (by omega) hpre).symm
    · exact hda (H a d _ _ (by simp; omega) hpre).symm
  · by_cases hca : c = a
    · rw [hca, map_cons g a (expandLetter a b u), map_cons g a (b :: expandLetter a b v)] at hpre
      replace hpre := (List.prefix_append_right_inj _).mp hpre
      cases u with
      | nil => simp at hlen
      | cons y u =>
        obtain ⟨x, w', hx, hxb, hw'⟩ := exists_cons_expandLetter hab y u
        rw [hx] at hpre
        exact hxb (H x b _ _ (by simp at hlen; omega) hpre)
    · exact hca (H c a _ _ (by omega) hpre)
  · exact hcd (H c d _ _ (by omega) hpre)

/-- **Corollary 4.4 for morphisms** ([ChoffrutKarhumaki1997], Section 4.2, p. 359): if a word
morphism `h` on a finite alphabet `α` has no bounded delay (from left to right), then the prefix
rank of its letter images is `p(h(α)) < ‖α‖`. -/
theorem prefixRank_lt_card_of_forall_not_hasBoundedDelay [Fintype α] [DecidableEq β]
    (h : Hom α β) (hd : ∀ p, ¬HasBoundedDelay h p) :
    prefixRank (Finset.univ.image fun a => h [a]) < Fintype.card α := by
  classical
  induction hn : ∑ c, (h [c]).length using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  set X : Finset (List β) := Finset.univ.image fun a => h [a]
  have hX : X.card ≤ Fintype.card α := Finset.card_image_le.trans_eq Finset.card_univ
  have hpX : prefixRank X ≤ X.card := (prefixRank_le_freeRank X).trans (freeRank_le_card X)
  by_cases hε : ∃ c, h [c] = []
  · obtain ⟨c, hc⟩ := hε
    refine (prefixRank_le_freeRank X).trans_lt (((freeRank_lt_card_iff_not_isUniquelyDecodable
      X).mpr fun hcode => ?_).trans_le hX)
    have hmem : ([] : List β) ∈ (X : Set (List β)) := by simp [X, ← hc]
    exact absurd (hcode [[]] [] (by simpa using hmem) (by simp) rfl) (by simp)
  push Not at hε
  obtain ⟨a, b, hpre, hab⟩ : ∃ a b, h [a] <+: h [b] ∧ a ≠ b := by
    have h0 := hd 0
    rw [hasBoundedDelay_zero_iff] at h0
    push Not at h0
    exact h0
  obtain ⟨t, ht⟩ := hpre
  by_cases htne : t = []
  · subst htne
    refine hpX.trans_lt (lt_of_le_of_ne hX fun hcard => hab ?_)
    exact Finset.injOn_of_card_image_eq (hcard.trans Finset.card_univ.symm)
      (Finset.mem_univ a) (Finset.mem_univ b) (by simpa using ht)
  set h' : Hom α β := lift (Function.update (fun c => h [c]) b t)
  have h'c (c : α) : h' [c] = Function.update (fun c => h [c]) b t c := by simp [h']
  have hgb : h' [b] = t := by rw [h'c, Function.update_self]
  have hgc (c : α) (hc : c ≠ b) : h' [c] = h [c] := by rw [h'c, Function.update_of_ne hc]
  have hrank : prefixRank X = prefixRank (Finset.univ.image fun a => h' [a]) := by
    obtain ⟨B, hB, hcard⟩ := exists_finset_eq_submonoidBase_prefixHull X
    rw [← hcard]
    refine (prefixRank_eq_card ?_).symm
    rw [hB]
    simp only [X, Finset.coe_image, Finset.coe_univ, Set.image_univ, h'c]
    refine congrArg submonoidBase (prefixHull_eq_of_append_eq (X := Set.range fun c => h [c])
      (Y := Set.range (Function.update (fun c => h [c]) b t)) (Set.mem_range_self b)
      (Set.mem_range_self a) ⟨a, Function.update_of_ne hab _ _⟩ ⟨b, Function.update_self ..⟩
      ht ?_ ?_).symm
    · rintro _ ⟨c, rfl⟩ hne
      have hcb : c ≠ b := by rintro rfl; exact hne rfl
      exact ⟨c, Function.update_of_ne hcb t (fun c => h [c])⟩
    · rintro _ ⟨c, rfl⟩ hne
      have hcb : c ≠ b := fun hcb => hne (hcb ▸ Function.update_self ..)
      exact ⟨c, (Function.update_of_ne hcb t (fun c => h [c])).symm⟩
  rw [hrank]
  refine ih _ ?_ h' (not_hasBoundedDelay_of_expandLetter hab ht.symm htne hgb hgc hd) rfl
  rw [← hn]
  refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩
  · rw [h'c]
    by_cases hc : c = b
    · subst hc
      simp [← ht]
    · simp [Function.update_of_ne hc]
  · rw [h'c, Function.update_self, ← ht, List.length_append]
    have := List.length_pos_iff.mpr (hε a)
    omega

/-- Non-vacuity witness: `x ↦ a`, `y ↦ aa` has no bounded delay, since `h(x xᵖ) = aᵖ⁺¹` is a
prefix of `h(y xᵖ) = aᵖ⁺²`. -/
private example (p : ℕ) :
    ¬HasBoundedDelay (lift fun b : Bool => if b then [()] else [(), ()]) p := fun H => by
  refine absurd (H true false (List.replicate p true) (List.replicate p true) (by simp)
    ⟨[()], ?_⟩) (by decide)
  rw [map_cons _ true, map_cons _ false, lift_apply_singleton, lift_apply_singleton]
  exact List.ext_getElem (by simp) fun _ _ _ => Subsingleton.elim _ _

end Cslib.ForMathlib.Language.Hom

namespace Cslib.Combinatorics.Words

/-- **Theorem 4.6** ([ChoffrutKarhumaki1997], Section 4.6, p. 368): an elementary morphism has
bounded delay. -/
theorem IsElementary.exists_hasBoundedDelay {α : Type*} {β : Type*} [Fintype α]
    {h : Language.Hom α β} (helm : IsElementary h) :
    ∃ p, Cslib.ForMathlib.Language.Hom.HasBoundedDelay h p := by
  classical
  by_contra hd
  push Not at hd
  have hlt := Cslib.ForMathlib.Language.Hom.prefixRank_lt_card_of_forall_not_hasBoundedDelay h hd
  have := combinatorialRank_le_prefixRank (Finset.univ.image fun a => h [a])
  rw [(isElementary_iff_combinatorialRank_eq_card h).mp helm] at this
  omega

end Cslib.Combinatorics.Words
