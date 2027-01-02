/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.TFAE

/-!
# Unavoidable sets of words and their simplification

A set `X ⊆ Σ*` is *unavoidable* (`Cslib.Combinatorics.Words.IsUnavoidableSet`) if there is a
constant `k` such that every word of length `k` has a factor in `X`
[ChoffrutKarhumaki1997, Section 7.4, p. 395]. For example `{aa, ba, bb}` is unavoidable over
`{a, b}`. This notion concerns sets of words; the avoidability of *patterns* (Zimin words) is
`Cslib.Word.IsUnavoidable` in `Avoidability.lean`.

Rosaz's simplification procedure tests unavoidability [ChoffrutKarhumaki1997, p. 396]. A set `X`
*immediately left-simplifies* to `Y` (`LeftSimpStep X Y`) if either `Y = X - {x}` for some
`x ∈ X` with a proper factor in `X`, or `Y = X - {wa} ∪ {w}` for some `wa ∈ X` (`a` a letter)
such that every `wb` with `b ≠ a` has a suffix in `X - {wa}`. Right-simplification
(`RightSimpStep`) is the mirror image, and `SimpStep` allows both. Each step preserves
unavoidability in both directions (`LeftSimpStep.isUnavoidableSet_iff`,
`RightSimpStep.isUnavoidableSet_iff`).

## Main definitions

* `Cslib.Combinatorics.Words.IsUnavoidableSet`: every word of some fixed length `k` has a factor
  in `X`.
* `Cslib.Combinatorics.Words.InsertionStep`: one step `u₁u₂ ↦ u₁xu₂` (`x ∈ X`) of the insertion
  order `≺_X`, which is `Relation.ReflTransGen (InsertionStep X)`.
* `Cslib.Combinatorics.Words.LeftSimpStep`, `Cslib.Combinatorics.Words.RightSimpStep`,
  `Cslib.Combinatorics.Words.SimpStep`: immediate (left-, right-) simplification.

## Main results

* `Cslib.Combinatorics.Words.isUnavoidableSet_tfae` (Proposition 7.2, for finite `X`): a finite
  set is unavoidable iff it simplifies, iff it left-simplifies, iff it right-simplifies to `{1}`.
* `Cslib.Combinatorics.Words.IsUnavoidableSet.eq_singleton_nil_of_reflTransGen` (the
  unavoidable case of Proposition 7.3): every simplification chain from an unavoidable set that
  ends in a left- or right-simple set ends in `{1}`.
* `Cslib.Combinatorics.Words.isUnavoidableSet_diff_nil_of_wellQuasiOrdered` (one direction of
  Proposition 7.1, strengthened): if `≺_X` is a well-quasi-order then `X - {1}` is unavoidable.
* `Cslib.Combinatorics.Words.IsUnavoidableSet.exists_finite_subset`: over a finite alphabet every
  unavoidable set has a finite unavoidable subset (p. 396).

## Restrictions

Proposition 7.2 is stated in the source's setting: `X` finite (Section 7 works over `Σ*` and
its finite subsets, p. 390, and p. 396 reduces the study to finite unavoidable sets) and a
nonempty alphabet.
Both are needed: each step changes one word, so an infinite set such as the unavoidable
`Set.univ` never reaches `{1}`, and over the empty alphabet `∅` is unavoidable but admits no step.
Private examples below check both boundaries. A finite alphabet is not needed.

## Corrections to the printed statements

* The printed equivalence of Proposition 7.1 can fail when `1 ∈ X`: for `X = {1}` the order
  `≺_X` is equality, which is not a well-quasi-order on `Σ*`, while `{1}` is unavoidable (a
  private example below). Only the converse direction fails there; the proved direction holds
  as printed and is strengthened to conclude that `X - {1}` is unavoidable.

## References

* [C. Choffrut, J. Karhumäki, *Combinatorics of Words*][ChoffrutKarhumaki1997], Section 7.4,
  pp. 395–397.
* [L. Rosaz, *Unavoidable languages, cuts and innocent sets of words*][Rosaz1995],
  Proposition 5.9 and Theorem 5.10.
-/

public section

namespace Cslib.Combinatorics.Words

variable {α : Type*}

/-! ### Unavoidable sets -/

/-- A set `X` of words is *unavoidable* if there is a constant `k` such that every word of length
`k` has a factor in `X` [ChoffrutKarhumaki1997, Section 7.4, p. 395]. -/
def IsUnavoidableSet (X : Set (List α)) : Prop :=
  ∃ k, ∀ w : List α, w.length = k → ∃ x ∈ X, x <:+: w

/-- Every word of length at least the constant of an unavoidable set has a factor in the set. -/
theorem IsUnavoidableSet.exists_infix {X : Set (List α)} (h : IsUnavoidableSet X) :
    ∃ k, ∀ w : List α, k ≤ w.length → ∃ x ∈ X, x <:+: w := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun w hw => ?_⟩
  obtain ⟨x, hx, hxw⟩ := hk (w.take k) (by simp [hw])
  exact ⟨x, hx, hxw.trans (List.take_prefix k w).isInfix⟩

/-- If every word of `X` has a factor in `Y`, then `Y` is unavoidable whenever `X` is. -/
theorem IsUnavoidableSet.of_forall_infix {X Y : Set (List α)} (h : IsUnavoidableSet X)
    (hXY : ∀ x ∈ X, ∃ y ∈ Y, y <:+: x) : IsUnavoidableSet Y := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun w hw => ?_⟩
  obtain ⟨x, hx, hxw⟩ := hk w hw
  obtain ⟨y, hy, hyx⟩ := hXY x hx
  exact ⟨y, hy, hyx.trans hxw⟩

/-- Supersets of unavoidable sets are unavoidable. -/
theorem IsUnavoidableSet.mono {X Y : Set (List α)} (h : IsUnavoidableSet X) (hXY : X ⊆ Y) :
    IsUnavoidableSet Y :=
  h.of_forall_infix fun x hx => ⟨x, hXY hx, List.infix_refl x⟩

/-- Over a finite alphabet every unavoidable set has a finite unavoidable subset
[ChoffrutKarhumaki1997, Section 7.4, p. 396]. -/
theorem IsUnavoidableSet.exists_finite_subset [Finite α] {X : Set (List α)}
    (h : IsUnavoidableSet X) : ∃ Y ⊆ X, Y.Finite ∧ IsUnavoidableSet Y := by
  obtain ⟨k, hk⟩ := h
  refine ⟨{x ∈ X | x.length ≤ k}, fun x hx => hx.1,
    (List.finite_length_le α k).subset fun x hx => hx.2, k, fun w hw => ?_⟩
  obtain ⟨x, hx, hxw⟩ := hk w hw
  exact ⟨x, ⟨hx, hw ▸ hxw.length_le⟩, hxw⟩

/-- Unavoidability is invariant under reversing all words. -/
theorem isUnavoidableSet_preimage_reverse {X : Set (List α)} :
    IsUnavoidableSet (List.reverse ⁻¹' X) ↔ IsUnavoidableSet X := by
  suffices h : ∀ X : Set (List α), IsUnavoidableSet X → IsUnavoidableSet (List.reverse ⁻¹' X) by
    refine ⟨fun hX => ?_, h X⟩
    simpa [Set.preimage_preimage] using h _ hX
  rintro X ⟨k, hk⟩
  refine ⟨k, fun w hw => ?_⟩
  obtain ⟨x, hx, hxw⟩ := hk w.reverse (by simp [hw])
  exact ⟨x.reverse, by simpa using hx, by simpa using List.reverse_infix.2 hxw⟩

/-! ### The insertion order `≺_X` -/

/-- One step `u₁u₂ ↦ u₁xu₂` with `x ∈ X` of the insertion order `≺_X`; the order itself is the
reflexive-transitive closure `Relation.ReflTransGen (InsertionStep X)`
[ChoffrutKarhumaki1997, Section 7.4, p. 396]. -/
def InsertionStep (X : Set (List α)) (u v : List α) : Prop :=
  ∃ u₁ u₂, ∃ x ∈ X, u = u₁ ++ u₂ ∧ v = u₁ ++ x ++ u₂

/-- A strictly larger word in `≺_X` has a nonempty factor in `X`. -/
private lemma eq_or_exists_infix_of_reflTransGen {X : Set (List α)} {u v : List α}
    (h : Relation.ReflTransGen (InsertionStep X) u v) : u = v ∨ ∃ x ∈ X \ {[]}, x <:+: v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    obtain ⟨u₁, u₂, x, hx, rfl, rfl⟩ := hst
    by_cases hx0 : x = []
    · subst hx0
      simpa using ih
    · exact Or.inr ⟨x, ⟨hx, hx0⟩, List.infix_append _ _ _⟩

/-- **One direction of Proposition 7.1 (Ehrenfeucht–Haussler–Rozenberg), strengthened.** If the
insertion order `≺_X` is a well-quasi-order, then `X - {1}` is unavoidable
[ChoffrutKarhumaki1997, Section 7.4, p. 396]. This direction holds as printed (which concludes
that `X` is unavoidable) and is strengthened here. The converse is not proved here; as printed it
fails, for example for `X = {1}`, which is unavoidable while `≺_{1}` is equality. -/
theorem isUnavoidableSet_diff_nil_of_wellQuasiOrdered {X : Set (List α)}
    (h : WellQuasiOrdered (Relation.ReflTransGen (InsertionStep X))) :
    IsUnavoidableSet (X \ {[]}) := by
  by_contra hX
  simp only [IsUnavoidableSet, not_exists, not_forall, not_and, exists_prop] at hX
  choose f hf hfX using hX
  obtain ⟨m, n, hmn, hr⟩ := h f
  rcases eq_or_exists_infix_of_reflTransGen hr with he | ⟨x, hx, hxv⟩
  · have := congrArg List.length he
    rw [hf, hf] at this
    omega
  · exact hfX n x hx hxv

/-- With `1 ∈ X` the printed Proposition 7.1 fails: `{1}` is unavoidable, but `≺_{1}` is equality,
which is not a well-quasi-order on `Bool*`. -/
private example : IsUnavoidableSet ({[]} : Set (List Bool)) ∧
    ¬ WellQuasiOrdered (Relation.ReflTransGen (InsertionStep ({[]} : Set (List Bool)))) := by
  refine ⟨⟨0, fun _ _ => ⟨[], rfl, List.nil_infix⟩⟩, fun h => ?_⟩
  obtain ⟨m, n, hmn, hr⟩ := h fun n => List.replicate n true
  rcases eq_or_exists_infix_of_reflTransGen hr with he | ⟨x, hx, -⟩
  · have := congrArg List.length he
    simp only [List.length_replicate] at this
    omega
  · exact hx.2 hx.1

/-! ### Simplification -/

/-- `X` *immediately left-simplifies* to `Y` [ChoffrutKarhumaki1997, Section 7.4, p. 396]. -/
inductive LeftSimpStep (X : Set (List α)) : Set (List α) → Prop
  /-- Delete a word `x ∈ X` that has a proper factor `y ∈ X`. -/
  | erase {x y : List α} : x ∈ X → y ∈ X → y <:+: x → y ≠ x → LeftSimpStep X (X \ {x})
  /-- Replace `wa ∈ X` by `w` when every `wb` with `b ≠ a` has a suffix in `X - {wa}`. -/
  | shorten {w : List α} {a : α} : w ++ [a] ∈ X →
      (∀ b, b ≠ a → ∃ y ∈ X \ {w ++ [a]}, y <:+ w ++ [b]) →
      LeftSimpStep X (insert w (X \ {w ++ [a]}))

/-- `X` *immediately right-simplifies* to `Y` [ChoffrutKarhumaki1997, Section 7.4, p. 396]. -/
inductive RightSimpStep (X : Set (List α)) : Set (List α) → Prop
  /-- Delete a word `x ∈ X` that has a proper factor `y ∈ X`. -/
  | erase {x y : List α} : x ∈ X → y ∈ X → y <:+: x → y ≠ x → RightSimpStep X (X \ {x})
  /-- Replace `aw ∈ X` by `w` when every `bw` with `b ≠ a` has a prefix in `X - {aw}`. -/
  | shorten {w : List α} {a : α} : a :: w ∈ X →
      (∀ b, b ≠ a → ∃ y ∈ X \ {a :: w}, y <+: b :: w) →
      RightSimpStep X (insert w (X \ {a :: w}))

/-- `X` *immediately simplifies* to `Y`: it immediately left- or right-simplifies to `Y`
[ChoffrutKarhumaki1997, Section 7.4, p. 396]. -/
def SimpStep (X Y : Set (List α)) : Prop :=
  LeftSimpStep X Y ∨ RightSimpStep X Y

/-- Backward half of `LeftSimpStep.isUnavoidableSet_iff` for a shortening step. -/
private lemma isUnavoidableSet_of_shorten {X : Set (List α)} {w : List α} {a : α}
    (hwa : w ++ [a] ∈ X) (hb : ∀ b, b ≠ a → ∃ y ∈ X \ {w ++ [a]}, y <:+ w ++ [b])
    (h : IsUnavoidableSet (insert w (X \ {w ++ [a]}))) : IsUnavoidableSet X := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, fun v hv => ?_⟩
  rcases List.eq_nil_or_concat v with rfl | ⟨v', c, rfl⟩
  · simp at hv
  obtain ⟨z, hz, p, s, rfl⟩ := hk v' (by simpa using hv)
  rcases hz with rfl | ⟨hzX, -⟩
  · obtain ⟨d, t, hdt⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil c s)
    have hv : (p ++ z ++ s).concat c = p ++ (z ++ [d]) ++ t := by
      simp only [List.concat_eq_append, List.append_assoc] at hdt ⊢
      simp [hdt]
    by_cases hd : d = a
    · exact ⟨z ++ [a], hwa, ⟨p, t, by rw [hv, hd]⟩⟩
    · obtain ⟨y, hy, hyw⟩ := hb d hd
      exact ⟨y, hy.1, hyw.isInfix.trans ⟨p, t, hv.symm⟩⟩
  · exact ⟨z, hzX, (List.infix_append p z s).trans (List.prefix_concat _ _).isInfix⟩

/-- An immediate left-simplification preserves unavoidability in both directions. -/
theorem LeftSimpStep.isUnavoidableSet_iff {X Y : Set (List α)} (h : LeftSimpStep X Y) :
    IsUnavoidableSet X ↔ IsUnavoidableSet Y := by
  cases h with
  | @erase x y hx hy hyx hne =>
    refine ⟨fun hX => hX.of_forall_infix fun z hz => ?_, fun hY => hY.mono Set.sdiff_subset⟩
    by_cases hzx : z = x
    · exact ⟨y, ⟨hy, hne⟩, hzx ▸ hyx⟩
    · exact ⟨z, ⟨hz, hzx⟩, List.infix_refl z⟩
  | @shorten w a hwa hb =>
    refine ⟨fun hX => hX.of_forall_infix fun z hz => ?_, isUnavoidableSet_of_shorten hwa hb⟩
    by_cases hzw : z = w ++ [a]
    · exact ⟨w, Set.mem_insert_self w _, hzw ▸ (List.prefix_append w [a]).isInfix⟩
    · exact ⟨z, Set.mem_insert_of_mem w ⟨hz, hzw⟩, List.infix_refl z⟩

/-- Reversing all words turns a right-simplification step into a left-simplification step. -/
private lemma RightSimpStep.leftSimpStep_preimage_reverse {X Y : Set (List α)}
    (h : RightSimpStep X Y) : LeftSimpStep (List.reverse ⁻¹' X) (List.reverse ⁻¹' Y) := by
  cases h with
  | @erase x y hx hy hyx hne =>
    have he : List.reverse ⁻¹' (X \ {x}) = List.reverse ⁻¹' X \ {x.reverse} := by
      ext z
      simp [List.reverse_eq_iff]
    rw [he]
    exact .erase (y := y.reverse) (by simpa using hx) (by simpa using hy)
      (List.reverse_infix.2 hyx) (by simpa using hne)
  | @shorten w a hwa hb =>
    have he : List.reverse ⁻¹' (insert w (X \ {a :: w})) =
        insert w.reverse (List.reverse ⁻¹' X \ {w.reverse ++ [a]}) := by
      ext z
      simp [List.reverse_eq_iff]
    rw [he]
    refine .shorten (by simpa using hwa) fun b hba => ?_
    obtain ⟨y, ⟨hyX, hya⟩, hyb⟩ := hb b hba
    exact ⟨y.reverse, ⟨by simpa using hyX, by simpa [List.reverse_eq_iff] using hya⟩,
      by simpa using List.reverse_suffix.2 hyb⟩

/-- Reversing all words turns a left-simplification step into a right-simplification step. -/
private lemma LeftSimpStep.rightSimpStep_preimage_reverse {X Y : Set (List α)}
    (h : LeftSimpStep X Y) : RightSimpStep (List.reverse ⁻¹' X) (List.reverse ⁻¹' Y) := by
  cases h with
  | @erase x y hx hy hyx hne =>
    have he : List.reverse ⁻¹' (X \ {x}) = List.reverse ⁻¹' X \ {x.reverse} := by
      ext z
      simp [List.reverse_eq_iff]
    rw [he]
    exact .erase (y := y.reverse) (by simpa using hx) (by simpa using hy)
      (List.reverse_infix.2 hyx) (by simpa using hne)
  | @shorten w a hwa hb =>
    have he : List.reverse ⁻¹' (insert w (X \ {w ++ [a]})) =
        insert w.reverse (List.reverse ⁻¹' X \ {a :: w.reverse}) := by
      ext z
      simp [List.reverse_eq_iff]
    rw [he]
    refine .shorten (by simpa using hwa) fun b hba => ?_
    obtain ⟨y, ⟨hyX, hya⟩, hyb⟩ := hb b hba
    exact ⟨y.reverse, ⟨by simpa using hyX, by simpa [List.reverse_eq_iff] using hya⟩,
      by simpa using List.reverse_prefix.2 hyb⟩

private lemma preimage_reverse_preimage_reverse (X : Set (List α)) :
    List.reverse ⁻¹' (List.reverse ⁻¹' X) = X := by
  ext z
  simp

private lemma preimage_reverse_singleton_nil :
    List.reverse ⁻¹' ({[]} : Set (List α)) = {[]} := by
  ext z
  simp

/-- An immediate right-simplification preserves unavoidability in both directions. -/
theorem RightSimpStep.isUnavoidableSet_iff {X Y : Set (List α)} (h : RightSimpStep X Y) :
    IsUnavoidableSet X ↔ IsUnavoidableSet Y := by
  simpa only [isUnavoidableSet_preimage_reverse] using
    h.leftSimpStep_preimage_reverse.isUnavoidableSet_iff

/-- An immediate simplification preserves unavoidability in both directions. -/
theorem SimpStep.isUnavoidableSet_iff {X Y : Set (List α)} (h : SimpStep X Y) :
    IsUnavoidableSet X ↔ IsUnavoidableSet Y :=
  h.elim LeftSimpStep.isUnavoidableSet_iff RightSimpStep.isUnavoidableSet_iff

/-- A chain of unavoidability-preserving steps preserves unavoidability. -/
private lemma isUnavoidableSet_iff_of_reflTransGen {r : Set (List α) → Set (List α) → Prop}
    (hr : ∀ X Y, r X Y → (IsUnavoidableSet X ↔ IsUnavoidableSet Y)) {X Y : Set (List α)}
    (h : Relation.ReflTransGen r X Y) : IsUnavoidableSet X ↔ IsUnavoidableSet Y := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hst ih => exact ih.trans (hr _ _ hst)

private lemma isUnavoidableSet_singleton_nil : IsUnavoidableSet ({[]} : Set (List α)) :=
  ⟨0, fun _ _ => ⟨[], rfl, List.nil_infix⟩⟩

/-- The combinatorial core of Proposition 7.2: if `X` is unavoidable and `1 ∉ X`, a shortening
left-simplification applies. A longest word `u` avoiding `X` exists; for each letter `c` the word
`uc` has a suffix `t_c c ∈ X`; a letter `a` with `t_a` longest works, since every `t_b` is then a
suffix of `t_a`. This is Rosaz's argument [Rosaz1995, Proposition 5.9]; choosing `a` among
arbitrarily many letters works since every `t_c` is a suffix of `u`. -/
private lemma exists_shorten [Nonempty α] {X : Set (List α)} (hX : IsUnavoidableSet X)
    (h0 : [] ∉ X) :
    ∃ (w : List α) (a : α), w ++ [a] ∈ X ∧ ∀ b, b ≠ a → ∃ y ∈ X \ {w ++ [a]}, y <:+ w ++ [b] := by
  classical
  obtain ⟨k, hk⟩ := hX.exists_infix
  let P : ℕ → Prop := fun n => ∃ u : List α, u.length = n ∧ ∀ x ∈ X, ¬ x <:+: u
  have hP0 : P 0 := ⟨[], rfl, fun x hx hxu => h0 (List.eq_nil_of_infix_nil hxu ▸ hx)⟩
  have hPk : ∀ n, P n → n < k := fun n ⟨u, hu, hfree⟩ => by
    by_contra hnk
    obtain ⟨x, hx, hxu⟩ := hk u (by omega)
    exact hfree x hx hxu
  obtain ⟨u, hu, hfree⟩ := Nat.findGreatest_spec (Nat.zero_le k) hP0
  have hlt := hPk _ ⟨u, hu, hfree⟩
  have hext : ∀ c : α, ∃ t : List α, t ++ [c] ∈ X ∧ t <:+ u := by
    intro c
    have hnot : ¬ P (u.length + 1) := Nat.findGreatest_is_greatest (n := k) (by omega) (by omega)
    have : ∃ x ∈ X, x <:+: u ++ [c] := by
      by_contra hno
      exact hnot ⟨u ++ [c], by simp, fun x hx hxu => hno ⟨x, hx, hxu⟩⟩
    obtain ⟨x, hx, hxu⟩ := this
    rcases List.infix_concat_iff.1 hxu with hsuf | hinf
    · rcases List.suffix_concat_iff.1 hsuf with rfl | ⟨t, rfl, ht⟩
      · exact absurd hx h0
      · exact ⟨t, hx, ht⟩
    · exact absurd hinf (hfree x hx)
  choose t htX htu using hext
  let Q : ℕ → Prop := fun n => ∃ c, (t c).length = n
  obtain ⟨a, ha⟩ : Q (Nat.findGreatest Q u.length) :=
    Nat.findGreatest_spec (htu (Classical.arbitrary α)).length_le ⟨_, rfl⟩
  refine ⟨t a, a, htX a, fun b hba => ⟨t b ++ [b], ⟨htX b, ?_⟩, ?_⟩⟩
  · intro he
    exact hba (by simpa using congrArg List.getLast? he)
  · have hlen : (t b).length ≤ (t a).length :=
      ha ▸ Nat.le_findGreatest (htu b).length_le ⟨b, rfl⟩
    obtain ⟨s, hs⟩ := List.suffix_of_suffix_length_le (htu b) (htu a) hlen
    exact ⟨s, by rw [← hs, List.append_assoc]⟩

/-- An unavoidable set other than `{1}` admits an immediate left-simplification. -/
private lemma exists_leftSimpStep [Nonempty α] {X : Set (List α)} (hX : IsUnavoidableSet X)
    (hne : X ≠ {[]}) : ∃ Y, LeftSimpStep X Y := by
  by_cases h0 : [] ∈ X
  · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ X, x ≠ [] := by
      by_contra hno
      push Not at hno
      exact hne (Set.eq_singleton_iff_unique_mem.2 ⟨h0, hno⟩)
    exact ⟨_, .erase hx h0 List.nil_infix hx0.symm⟩
  · obtain ⟨w, a, hwa, hb⟩ := exists_shorten hX h0
    exact ⟨_, .shorten hwa hb⟩

/-- An unavoidable set other than `{1}` admits an immediate right-simplification. -/
private lemma exists_rightSimpStep [Nonempty α] {X : Set (List α)} (hX : IsUnavoidableSet X)
    (hne : X ≠ {[]}) : ∃ Y, RightSimpStep X Y := by
  have hne' : List.reverse ⁻¹' X ≠ {[]} := fun h => hne (by
    rw [← preimage_reverse_preimage_reverse X, h, preimage_reverse_singleton_nil])
  obtain ⟨Z, hZ⟩ := exists_leftSimpStep (isUnavoidableSet_preimage_reverse.2 hX) hne'
  have hR := hZ.rightSimpStep_preimage_reverse
  rw [preimage_reverse_preimage_reverse] at hR
  exact ⟨_, hR⟩

/-- A left-simplification step changes the set. -/
private lemma LeftSimpStep.ne {X Y : Set (List α)} (h : LeftSimpStep X Y) : Y ≠ X := by
  intro he
  cases h with
  | @erase x _ hx _ _ _ =>
    rw [← he] at hx
    exact hx.2 rfl
  | @shorten w a hwa _ =>
    rw [← he] at hwa
    rcases hwa with h | ⟨-, h⟩
    · simpa using congrArg List.length h
    · exact h rfl

/-- A right-simplification step changes the set. -/
private lemma RightSimpStep.ne {X Y : Set (List α)} (h : RightSimpStep X Y) : Y ≠ X := by
  intro he
  cases h with
  | @erase x _ hx _ _ _ =>
    rw [← he] at hx
    exact hx.2 rfl
  | @shorten w a hwa _ =>
    rw [← he] at hwa
    rcases hwa with h | ⟨-, h⟩
    · simpa using congrArg List.length h
    · exact h rfl

/-- Each left-simplification step of a finite set lowers `∑ x ∈ X, (|x| + 1)`. -/
private lemma LeftSimpStep.exists_finset_sum_lt {S : Finset (List α)}
    {Y : Set (List α)} (h : LeftSimpStep (S : Set (List α)) Y) :
    ∃ T : Finset (List α), (T : Set (List α)) = Y ∧
      ∑ x ∈ T, (x.length + 1) < ∑ x ∈ S, (x.length + 1) := by
  classical
  cases h with
  | @erase x y hx _ _ _ =>
    refine ⟨S.erase x, by simp, ?_⟩
    rw [← Finset.sum_erase_add S _ (Finset.mem_coe.1 hx)]
    omega
  | @shorten w a hwa _ =>
    refine ⟨insert w (S.erase (w ++ [a])), by simp, ?_⟩
    rw [← Finset.sum_erase_add S _ (Finset.mem_coe.1 hwa)]
    by_cases hw : w ∈ S.erase (w ++ [a])
    · rw [Finset.insert_eq_of_mem hw]
      omega
    · rw [Finset.sum_insert hw]
      simp only [List.length_append, List.length_singleton]
      omega

/-- Finite unavoidable sets left-simplify to `{1}`. -/
private lemma reflTransGen_leftSimpStep_of_finite [Nonempty α] {X : Set (List α)}
    (hX : X.Finite) (hU : IsUnavoidableSet X) :
    Relation.ReflTransGen LeftSimpStep X {[]} := by
  classical
  obtain ⟨S, rfl⟩ := hX.exists_finset_coe
  induction hS : ∑ x ∈ S, (x.length + 1) using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : (S : Set (List α)) = {[]}
    · rw [hne]
    obtain ⟨Y, hY⟩ := exists_leftSimpStep hU hne
    obtain ⟨T, rfl, hT⟩ := hY.exists_finset_sum_lt
    exact .head hY (ih _ (hS ▸ hT) T T.finite_toSet (hY.isUnavoidableSet_iff.1 hU) rfl)

/-- **Proposition 7.2 (Rosaz), for finite sets.** Over a nonempty alphabet a finite set `X` of
words is unavoidable iff it simplifies, iff it left-simplifies, iff it right-simplifies to the set
`{1}` consisting of the empty word only [ChoffrutKarhumaki1997, Section 7.4, p. 397]. Finite `X`
is the source's setting (pp. 390, 396), and both finiteness and a nonempty alphabet are needed
(see the module docstring); the alphabet need not be finite. The proof follows Rosaz
[Rosaz1995, Proposition 5.9 and Theorem 5.10], who works over a finite alphabet. -/
theorem isUnavoidableSet_tfae [Nonempty α] {X : Set (List α)} (hX : X.Finite) :
    List.TFAE [IsUnavoidableSet X, Relation.ReflTransGen SimpStep X {[]},
      Relation.ReflTransGen LeftSimpStep X {[]}, Relation.ReflTransGen RightSimpStep X {[]}] := by
  tfae_have 1 → 3 := reflTransGen_leftSimpStep_of_finite hX
  tfae_have 3 → 2 := Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _
  tfae_have 2 → 1 := fun h =>
    (isUnavoidableSet_iff_of_reflTransGen (fun _ _ => SimpStep.isUnavoidableSet_iff) h).2
      isUnavoidableSet_singleton_nil
  tfae_have 1 → 4 := fun h => by
    have hL := reflTransGen_leftSimpStep_of_finite (hX.preimage List.reverse_injective.injOn)
      (isUnavoidableSet_preimage_reverse.2 h)
    have hR : Relation.ReflTransGen RightSimpStep (List.reverse ⁻¹' (List.reverse ⁻¹' X))
        (List.reverse ⁻¹' {[]}) :=
      Relation.ReflTransGen.lift (List.reverse ⁻¹' ·)
        (fun _ _ => LeftSimpStep.rightSimpStep_preimage_reverse) _ _ hL
    rwa [preimage_reverse_preimage_reverse, preimage_reverse_singleton_nil] at hR
  tfae_have 4 → 2 := Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _
  tfae_finish

/-- **Proposition 7.3, the unavoidable case.** A simplification chain from an unavoidable set
that ends in a left-simple or a right-simple set ends in `{1}`. Hence for unavoidable `X` the
simple sets `X̄`, `X̄^{rl}` and `X̄^{lr}` of [ChoffrutKarhumaki1997, Section 7.4, p. 397] all equal
`{1}`. Avoidable sets, where the proposition asserts confluence of simplification up to
equivalence on infinite words, are not covered. -/
theorem IsUnavoidableSet.eq_singleton_nil_of_reflTransGen [Nonempty α] {X Y : Set (List α)}
    (hX : IsUnavoidableSet X) (hXY : Relation.ReflTransGen SimpStep X Y)
    (hY : (∀ Z, Relation.ReflTransGen LeftSimpStep Y Z → Z = Y) ∨
      ∀ Z, Relation.ReflTransGen RightSimpStep Y Z → Z = Y) : Y = {[]} := by
  have hYU := (isUnavoidableSet_iff_of_reflTransGen (fun _ _ => SimpStep.isUnavoidableSet_iff)
    hXY).1 hX
  by_contra hne
  rcases hY with hY | hY
  · obtain ⟨Z, hZ⟩ := exists_leftSimpStep hYU hne
    exact hZ.ne (hY Z (.single hZ))
  · obtain ⟨Z, hZ⟩ := exists_rightSimpStep hYU hne
    exact hZ.ne (hY Z (.single hZ))

/-! ### Examples and boundary witnesses -/

/-- The example of p. 395: `{aa, ba, bb}` is unavoidable over `{a, b}` (here `a = false`,
`b = true`). -/
private example :
    IsUnavoidableSet ({[false, false], [true, false], [true, true]} : Set (List Bool)) := by
  refine ⟨3, fun w hw => ?_⟩
  match w, hw with
  | [x, y, z], _ =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    revert x y z
    decide

/-- A failing instance: `{b}` is avoided by every power of `a`. -/
private example : ¬ IsUnavoidableSet ({[true]} : Set (List Bool)) := by
  rintro ⟨k, hk⟩
  obtain ⟨x, rfl, hx⟩ := hk (List.replicate k false) (by simp)
  simpa [List.mem_replicate] using hx.subset (List.mem_singleton_self true)

/-- Example 7.4 (p. 397): `{aaa, aba, bb}` left-simplifies to `{1}`, obtained here from its
unavoidability (every word of length `5` has a factor in it) and Proposition 7.2. -/
private example : Relation.ReflTransGen LeftSimpStep
    ({[false, false, false], [false, true, false], [true, true]} : Set (List Bool)) {[]} := by
  have hX : IsUnavoidableSet
      ({[false, false, false], [false, true, false], [true, true]} : Set (List Bool)) := by
    refine ⟨5, fun w hw => ?_⟩
    match w, hw with
    | [x₁, x₂, x₃, x₄, x₅], _ =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
      revert x₁ x₂ x₃ x₄ x₅
      decide
  exact ((isUnavoidableSet_tfae (Set.toFinite _)).out 1 3).1 hX

/-- Finiteness is needed in Proposition 7.2: `Set.univ` is unavoidable, but every set reachable
from an infinite set by simplification is infinite, so `{1}` is not reachable. -/
private example : IsUnavoidableSet (Set.univ : Set (List Bool)) ∧
    ¬ Relation.ReflTransGen SimpStep (Set.univ : Set (List Bool)) {[]} := by
  refine ⟨⟨0, fun _ _ => ⟨[], trivial, List.nil_infix⟩⟩, fun h => ?_⟩
  have key : ∀ Y, Relation.ReflTransGen SimpStep (Set.univ : Set (List Bool)) Y → Y.Infinite := by
    intro Y hY
    induction hY with
    | refl => exact Set.infinite_univ
    | tail _ hst ih =>
      rcases hst with hst | hst <;> cases hst with
      | erase => exact ih.sdiff (Set.finite_singleton _)
      | shorten => exact (ih.sdiff (Set.finite_singleton _)).mono (Set.subset_insert _ _)
  exact key _ h (Set.finite_singleton _)

/-- A nonempty alphabet is needed in Proposition 7.2: over the empty alphabet `∅` is unavoidable
(there are no words of length `1`) but admits no simplification step. -/
private example : IsUnavoidableSet (∅ : Set (List Empty)) ∧
    ¬ Relation.ReflTransGen SimpStep (∅ : Set (List Empty)) {[]} := by
  refine ⟨⟨1, fun w hw => ?_⟩, fun h => ?_⟩
  · match w, hw with
    | [e], _ => exact e.elim
  · rcases h.cases_head with he | ⟨Z, hZ, -⟩
    · exact (he.symm ▸ Set.mem_singleton_self ([] : List Empty) : ([] : List Empty) ∈ ∅)
    · rcases hZ with hZ | hZ <;> cases hZ with
      | erase hx => exact hx
      | shorten hwa => exact hwa

end Cslib.Combinatorics.Words
