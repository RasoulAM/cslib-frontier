/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Primitive
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort

import CslibFrontier.Foundations.Data.List.Lex

/-!
# Lyndon words and the Lyndon factorization

Over a linearly ordered alphabet, a *Lyndon word* is a primitive word that is lexicographically
least among its conjugates ([Choffrut and Karhumäki, p. 336][ChoffrutKarhumaki1997]). Every word
factors uniquely as a nonincreasing product of Lyndon words (Proposition 2.1 there, the
Chen–Fox–Lyndon theorem).

The order on words is the lexicographic order `<` of core Lean on `List α`: `u < v` iff `u` is a
proper prefix of `v` or the first letter after the longest common prefix is smaller in `u`. This
is the order `≺_l` of [ChoffrutKarhumaki1997, p. 334]. Conjugacy is Mathlib's rotation relation
`List.IsRotated` and primitivity is `Cslib.Combinatorics.Words.IsPrimitive`.

## Main definitions

* `Cslib.Combinatorics.Words.IsLyndon`: primitive and least among its conjugates.
* `Cslib.Combinatorics.Words.IsLyndonFactorization`: a nonincreasing list of Lyndon words whose
  concatenation is the given word.

## Main results

* `Cslib.Combinatorics.Words.existsUnique_isLyndonFactorization`: Proposition 2.1, every word has
  exactly one Lyndon factorization.
* `Cslib.Combinatorics.Words.isLyndon_iff_lt_of_append_eq`: a word is Lyndon iff it is nonempty
  and strictly smaller than each of its nonempty proper suffixes.
* `Cslib.Combinatorics.Words.IsLyndon.append`: if `l < m` are Lyndon words, so is `lm`.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Ch. 6][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib.Combinatorics.Words

variable {α : Type*} [LinearOrder α]

/-- A word is a *Lyndon word* if it is primitive and lexicographically least among its
conjugates [ChoffrutKarhumaki1997, p. 336]. Primitive words are nonempty. -/
def IsLyndon (w : List α) : Prop :=
  IsPrimitive w ∧ ∀ v, w ~r v → w ≤ v

/-- Unfolding `IsLyndon`. -/
theorem isLyndon_iff {w : List α} : IsLyndon w ↔ IsPrimitive w ∧ ∀ v, w ~r v → w ≤ v := Iff.rfl

theorem IsLyndon.ne_nil {w : List α} (hw : IsLyndon w) : w ≠ [] :=
  List.ne_nil_of_length_pos hw.1.1

theorem not_isLyndon_nil : ¬ IsLyndon ([] : List α) := fun h => h.ne_nil rfl

/-- A Lyndon word is strictly smaller than each of its nonempty proper suffixes. -/
theorem IsLyndon.lt_of_append_eq {w u v : List α} (hw : IsLyndon w) (hu : u ≠ []) (hv : v ≠ [])
    (h : u ++ v = w) : w < v := by
  subst h
  by_contra hle
  rw [not_lt] at hle
  have hne : v ++ u ≠ u ++ v := by
    rw [← List.rotate_append_length_eq]
    exact hw.1.2 _ (List.length_pos_iff.mpr hu)
      (by simpa using List.length_pos_iff.mpr hv)
  have hlt : u ++ v < v ++ u := lt_of_le_of_ne (hw.2 _ List.isRotated_append) hne.symm
  by_cases hp : v <+: u ++ v
  · obtain ⟨t, ht⟩ := hp
    have hlen : t.length = u.length := by
      have := congrArg List.length ht
      simp only [List.length_append] at this
      omega
    rw [← ht, List.append_left_lt_iff] at hlt
    have hle' : u ++ v ≤ t ++ v := hw.2 _ (ht ▸ List.isRotated_append)
    rw [← not_lt, List.append_right_lt_iff_of_length_eq v hlen] at hle'
    exact hle' hlt
  · have hvlt : v < u ++ v := lt_of_le_of_ne hle fun e => hp (e ▸ List.prefix_refl _)
    have := List.append_lt_append_of_lt_of_not_prefix (l₃ := u) (l₄ := []) hvlt hp
    rw [List.append_nil] at this
    exact absurd (hw.2 _ List.isRotated_append) (not_le.mpr this)

/-- A nonempty word that is strictly smaller than each of its nonempty proper suffixes is a
Lyndon word. -/
theorem isLyndon_of_lt_of_append_eq {w : List α} (hne : w ≠ [])
    (h : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = w → w < v) : IsLyndon w := by
  have hsplit (k : ℕ) (hk0 : 0 < k) (hkl : k < w.length) : w < w.rotate k := by
    have hu : w.take k ≠ [] := List.ne_nil_of_length_pos (by simp only [List.length_take]; omega)
    have hv : w.drop k ≠ [] := List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega)
    have hlt := h _ _ hu hv (List.take_append_drop k w)
    have hnp : ¬ w <+: w.drop k := fun hp => by
      have := hp.length_le
      simp only [List.length_drop] at this
      omega
    rw [List.rotate_eq_drop_append_take hkl.le]
    simpa using List.append_lt_append_of_lt_of_not_prefix (l₃ := []) (l₄ := w.take k) hlt hnp
  refine ⟨⟨List.length_pos_iff.mpr hne, fun k hk0 hkl hrot => ?_⟩, fun v ⟨n, hn⟩ => ?_⟩
  · exact lt_irrefl _ (hrot ▸ hsplit k hk0 hkl)
  · have hpos := List.length_pos_iff.mpr hne
    rw [← hn, ← List.rotate_mod]
    rcases Nat.eq_zero_or_pos (n % w.length) with h0 | h0
    · rw [h0, List.rotate_zero]
    · exact (hsplit _ h0 (Nat.mod_lt _ hpos)).le

/-- A word is a Lyndon word iff it is nonempty and strictly smaller than each of its nonempty
proper suffixes. This standard characterization is not stated in [ChoffrutKarhumaki1997]; the
proof here is original. -/
theorem isLyndon_iff_lt_of_append_eq {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → u ++ v = w → w < v :=
  ⟨fun hw => ⟨hw.ne_nil, fun _ _ hu hv h => hw.lt_of_append_eq hu hv h⟩,
    fun ⟨hne, h⟩ => isLyndon_of_lt_of_append_eq hne h⟩

/-- Every one-letter word is a Lyndon word. -/
theorem isLyndon_singleton (a : α) : IsLyndon [a] := by
  refine isLyndon_of_lt_of_append_eq (List.cons_ne_nil _ _) fun u v hu hv h => ?_
  have := congrArg List.length h
  simp only [List.length_append, List.length_singleton] at this
  have := List.length_pos_iff.mpr hu
  have := List.length_pos_iff.mpr hv
  omega

/-- If `l` is nonempty, `m` is a Lyndon word and `l < m`, then `lm < m`. -/
theorem append_lt_of_lt_of_isLyndon {l m : List α} (hl : l ≠ []) (hm : IsLyndon m)
    (h : l < m) : l ++ m < m := by
  by_cases hp : l <+: m
  · obtain ⟨t, rfl⟩ := hp
    have ht : t ≠ [] := by
      rintro rfl
      rw [List.append_nil] at h
      exact lt_irrefl _ h
    rw [List.append_left_lt_iff]
    exact hm.lt_of_append_eq hl ht rfl
  · simpa using List.append_lt_append_of_lt_of_not_prefix (l₃ := m) (l₄ := []) h hp

/-- If `l < m` are Lyndon words, then `lm` is a Lyndon word. -/
theorem IsLyndon.append {l m : List α} (hl : IsLyndon l) (hm : IsLyndon m) (h : l < m) :
    IsLyndon (l ++ m) := by
  have hlm := append_lt_of_lt_of_isLyndon hl.ne_nil hm h
  refine isLyndon_of_lt_of_append_eq (by simp [hl.ne_nil]) fun u v hu hv huv => ?_
  rcases List.append_eq_append_iff.mp huv with ⟨a, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · rcases eq_or_ne a [] with rfl | ha
    · simpa using hlm
    have hnp : ¬ u ++ a <+: a := fun hp => by
      have := hp.length_le
      simp only [List.length_append] at this
      have := List.length_pos_iff.mpr hu
      omega
    exact List.append_lt_append_of_lt_of_not_prefix (hl.lt_of_append_eq hu ha rfl) hnp
  · rcases eq_or_ne c [] with rfl | hc
    · simpa using hlm
    exact hlm.trans (hm.lt_of_append_eq hc hv rfl)

/-- A *Lyndon factorization* of `w` is a list `l₁, …, lₙ` of Lyndon words with
`l₁ ≥ l₂ ≥ ⋯ ≥ lₙ` and `w = l₁ ⋯ lₙ` [ChoffrutKarhumaki1997, p. 336]. -/
structure IsLyndonFactorization (w : List α) (ls : List (List α)) : Prop where
  /-- Every factor is a Lyndon word. -/
  isLyndon : ∀ l ∈ ls, IsLyndon l
  /-- The factors are nonincreasing. -/
  sortedGE : ls.SortedGE
  /-- The factors concatenate to `w`. -/
  flatten_eq : ls.flatten = w

private theorem IsLyndonFactorization.tail {w l : List α} {ls : List (List α)}
    (h : IsLyndonFactorization w (l :: ls)) : IsLyndonFactorization ls.flatten ls :=
  ⟨fun x hx => h.isLyndon x (List.mem_cons_of_mem _ hx), (List.sortedGE_cons.mp h.sortedGE).2,
    rfl⟩

/-- Prepending a Lyndon word `m` to a word with a Lyndon factorization yields a word with a
Lyndon factorization (merge `m` with the leading factors while it is smaller). -/
private theorem exists_isLyndonFactorization_append {m w : List α} {ls : List (List α)}
    (hm : IsLyndon m) (h : IsLyndonFactorization w ls) :
    ∃ ls', IsLyndonFactorization (m ++ w) ls' := by
  induction ls generalizing m w with
  | nil =>
    exact ⟨[m], by simpa [← h.flatten_eq] using hm,
      List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩, by simp [← h.flatten_eq]⟩
  | cons l ls ih =>
    rw [← h.flatten_eq, List.flatten_cons]
    by_cases hml : m < l
    · simpa using ih (hm.append (h.isLyndon l (by simp)) hml) h.tail
    · refine ⟨m :: l :: ls, ?_, ?_, rfl⟩
      · rintro x (_ | ⟨_, hx⟩)
        exacts [hm, h.isLyndon x hx]
      · have hs := List.sortedGE_cons.mp h.sortedGE
        refine List.sortedGE_cons.mpr ⟨?_, h.sortedGE⟩
        rintro x (_ | ⟨_, hx⟩)
        exacts [not_lt.mp hml, (hs.1 x hx).trans (not_lt.mp hml)]

omit [LinearOrder α] in
/-- A nonempty prefix of a concatenation `ls.flatten` ends with a nonempty prefix of some
`l ∈ ls`. -/
private theorem exists_of_prefix_flatten {q : List α} :
    ∀ {ls : List (List α)}, q ≠ [] → q <+: ls.flatten →
      ∃ r s, ∃ l ∈ ls, s ≠ [] ∧ s <+: l ∧ q = r ++ s
  | [], hq, hp => absurd (List.prefix_nil.mp hp) hq
  | x :: xs, hq, ⟨t, ht⟩ => by
    rcases List.append_eq_append_iff.mp ht with ⟨a, rfl, -⟩ | ⟨c, rfl, hc⟩
    · exact ⟨[], q, q ++ a, by simp, hq, List.prefix_append _ _, rfl⟩
    rcases eq_or_ne c [] with rfl | hc'
    · exact ⟨[], x, x, by simp, by simpa using hq, List.prefix_refl _, by simp⟩
    obtain ⟨r, s, l, hl, hs, hsl, rfl⟩ := exists_of_prefix_flatten hc' ⟨t, hc.symm⟩
    exact ⟨x ++ r, s, l, List.mem_cons_of_mem _ hl, hs, hsl, by simp⟩

/-- In a Lyndon factorization `l :: ls` of `w`, every Lyndon prefix of `w` is at most as long
as `l`. -/
private theorem IsLyndonFactorization.length_le {w l p : List α} {ls : List (List α)}
    (h : IsLyndonFactorization w (l :: ls)) (hp : IsLyndon p) (hpw : p <+: w) :
    p.length ≤ l.length := by
  by_contra hlen
  rw [not_le] at hlen
  have hlw : l <+: w := ⟨ls.flatten, h.flatten_eq⟩
  obtain ⟨q, rfl⟩ := List.prefix_of_prefix_length_le hlw hpw hlen.le
  have hq : q ≠ [] := by rintro rfl; simp at hlen
  rw [← h.flatten_eq, List.flatten_cons, List.prefix_append_right_inj] at hpw
  obtain ⟨r, s, l', hl', hs, hsl, rfl⟩ := exists_of_prefix_flatten hq hpw
  have h1 : l ++ (r ++ s) < s :=
    hp.lt_of_append_eq (u := l ++ r) (by simp [(h.isLyndon l (by simp)).ne_nil]) hs (by simp)
  have h2 : l' ≤ l := (List.sortedGE_cons.mp h.sortedGE).1 l' hl'
  exact lt_irrefl _ ((h1.trans_le ((Cslib.ForMathlib.List.isPrefix_le hsl).trans h2)).trans_le
    (Cslib.ForMathlib.List.isPrefix_le (List.prefix_append _ _)))

/-- Lyndon factorizations are unique. -/
theorem IsLyndonFactorization.unique {w : List α} {ls₁ ls₂ : List (List α)}
    (h₁ : IsLyndonFactorization w ls₁) (h₂ : IsLyndonFactorization w ls₂) : ls₁ = ls₂ := by
  induction ls₁ generalizing w ls₂ with
  | nil =>
    rcases ls₂ with _ | ⟨m, ms⟩
    · rfl
    have := h₂.flatten_eq.trans h₁.flatten_eq.symm
    simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at this
    exact absurd this.1 (h₂.isLyndon m (by simp)).ne_nil
  | cons l ls ih =>
    rcases ls₂ with _ | ⟨m, ms⟩
    · have := h₁.flatten_eq.trans h₂.flatten_eq.symm
      simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at this
      exact absurd this.1 (h₁.isLyndon l (by simp)).ne_nil
    have hl : l <+: w := ⟨ls.flatten, h₁.flatten_eq⟩
    have hm : m <+: w := ⟨ms.flatten, h₂.flatten_eq⟩
    have hlm := h₂.length_le (h₁.isLyndon l (by simp)) hl
    have hml := h₁.length_le (h₂.isLyndon m (by simp)) hm
    obtain rfl : l = m := (List.prefix_of_prefix_length_le hl hm hlm).eq_of_length (by omega)
    have htail : ls.flatten = ms.flatten :=
      List.append_cancel_left (h₁.flatten_eq.trans h₂.flatten_eq.symm)
    rw [ih h₁.tail (htail ▸ h₂.tail)]

/-- **Proposition 2.1** (Lyndon factorization) [ChoffrutKarhumaki1997, p. 336]: every word has
exactly one factorization `w = l₁ ⋯ lₙ` into Lyndon words with `lₙ ≤ ⋯ ≤ l₁`. The source states
this for nonempty words; for `w = []` the unique factorization is the empty list. -/
theorem existsUnique_isLyndonFactorization (w : List α) :
    ∃! ls, IsLyndonFactorization w ls := by
  refine (existsUnique_of_exists_of_unique ?_ fun _ _ h₁ h₂ => h₁.unique h₂)
  induction w with
  | nil => exact ⟨[], by simp, List.sortedGE_nil, rfl⟩
  | cons a w ih =>
    obtain ⟨ls, hls⟩ := ih
    simpa using exists_isLyndonFactorization_append (isLyndon_singleton a) hls

end Cslib.Combinatorics.Words
