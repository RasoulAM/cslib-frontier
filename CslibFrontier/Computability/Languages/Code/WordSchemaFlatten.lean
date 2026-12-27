/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Channels

/-!
# Concatenating ω-sequences of possibly empty words

`WordSchema.flatten (.inf f)` concatenates an ω-sequence `f` of words, some of which may be
empty; the result is finite when `f` is empty from some index on. This file describes the
result through the concatenations `(f.take N).flatten` of the prefixes of `f`.

## Main results

* `ωSequence.cumLen_add`: the cumulative lengths of a suffix.
* `WordSchema.flatten_inf_of_forall_nil`: if `f k = []` for all `k ≥ N`, the concatenation is
  the finite word `(f.take N).flatten`.
* `WordSchema.exists_flatten_inf_eq_inf`: otherwise it is a right-infinite word of which every
  `(f.take N).flatten` is a prefix.
* `WordSchema.flatten_inf_eq_inf`: a right-infinite word with arbitrarily long prefixes of the
  form `(f.take N).flatten` is the concatenation.
* `WordSchema.flatten_inf_congr`: regrouping the words does not change the concatenation.
* `WordSchema.flatten_inf_append`: concatenation after prepending a list of words.
-/

public section

namespace Cslib.ωSequence

/-- The cumulative lengths of `ls` beyond index `s` are those of `ls.drop s`, shifted by
`ls.cumLen s`. -/
theorem cumLen_add {α : Type*} (ls : ωSequence (List α)) (s : ℕ) :
    ∀ k, ls.cumLen (s + k) = (ls.drop s).cumLen k + ls.cumLen s
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, cumLen_succ, cumLen_succ, cumLen_add ls s k, get_drop]
    omega

end Cslib.ωSequence

namespace Cslib.Language.WordSchema

open Cslib.ωSequence

variable {α : Type*}

open Classical in
/-- Dropping the empty factors from a sequence of factors does not change the concatenation of
its prefixes. -/
theorem flatten_take_nth (f : ωSequence (List α)) :
    ∀ K, (f.take K).flatten = ((⟨fun k => f (Nat.nth (fun k => f k ≠ []) k)⟩ :
      ωSequence (List α)).take (Nat.count (fun k => f k ≠ []) K)).flatten
  | 0 => rfl
  | K + 1 => by
    rw [take_succ', List.flatten_append, flatten_take_nth f K, Nat.count_succ]
    by_cases hK : f K = []
    · simp [hK]
    · have hn := Nat.nth_count (p := fun k => f k ≠ []) hK
      rw [show (if f K ≠ [] then 1 else 0) = 1 by simp [hK], take_succ', List.flatten_append]
      exact congrArg (_ ++ List.flatten [·]) (congrArg f hn).symm

/-- Longer prefixes concatenate to longer words. -/
theorem flatten_take_prefix (f : ωSequence (List α)) {N M : ℕ} (h : N ≤ M) :
    (f.take N).flatten <+: (f.take M).flatten := by
  rw [show M = N + (M - N) by omega, take_add, List.flatten_append]
  exact List.prefix_append _ _

/-- If all words from index `N` on are empty, longer prefixes concatenate to the same word. -/
theorem flatten_take_eq_of_forall_nil {f : ωSequence (List α)} {N M : ℕ}
    (hf : ∀ k, N ≤ k → f k = []) (h : N ≤ M) : (f.take M).flatten = (f.take N).flatten := by
  rw [show M = N + (M - N) by omega, take_add, List.flatten_append]
  refine (congrArg (_ ++ ·) (List.flatten_eq_nil_iff.mpr fun l hl => ?_)).trans
    (List.append_nil _)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  simp only [length_take] at hi
  rw [take_get, get_drop]
  exact hf _ (by omega)

/-- If the words of `f` are not all empty from some index on, their concatenations of prefixes
are arbitrarily long. -/
theorem exists_le_length_flatten_take {f : ωSequence (List α)}
    (hf : ¬∃ N, ∀ k, N ≤ k → f k = []) (n : ℕ) : ∃ N, n ≤ (f.take N).flatten.length := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hk, hfk⟩ : ∃ k, N ≤ k ∧ f k ≠ [] := by
      by_contra h
      exact hf ⟨N, fun k hk => by_contra fun hk' => h ⟨k, hk, hk'⟩⟩
    refine ⟨k + 1, ?_⟩
    have h₁ := (flatten_take_prefix f hk).length_le
    rw [take_succ', List.flatten_append, List.length_append]
    have : 0 < (List.flatten [f k]).length := by simpa using List.length_pos_iff.mpr hfk
    omega

/-- If all words from index `N` on are empty, the concatenation is finite. -/
theorem flatten_inf_of_forall_nil [Inhabited α] {f : ωSequence (List α)} {N : ℕ}
    (hf : ∀ k, N ≤ k → f k = []) : flatten (.inf f) = .fin (f.take N).flatten := by
  have hex : ∃ N, ∀ k, N ≤ k → f k = [] := ⟨N, hf⟩
  rw [flatten, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  rcases le_total N hex.choose with h | h
  · exact flatten_take_eq_of_forall_nil hf h
  · exact (flatten_take_eq_of_forall_nil hex.choose_spec h).symm

/-- The concatenation is finite exactly when the words are empty from some index on. -/
theorem isFin_flatten_inf_iff [Inhabited α] {f : ωSequence (List α)} :
    (flatten (.inf f)).IsFin ↔ ∃ N, ∀ k, N ≤ k → f k = [] := by
  by_cases h : ∃ N, ∀ k, N ≤ k → f k = []
  · simp [flatten, h, IsFin]
  · simp [flatten, h, IsFin]

/-- If the words are not empty from some index on, the concatenation is a right-infinite word
of which every concatenation of a prefix is a prefix. -/
theorem exists_flatten_inf_eq_inf [Inhabited α] {f : ωSequence (List α)}
    (hf : ¬∃ N, ∀ k, N ≤ k → f k = []) :
    ∃ t, flatten (.inf f) = .inf t ∧
      ∀ N, t.take (f.take N).flatten.length = (f.take N).flatten := by
  classical
  have hq : (Set.ofPred fun k => f k ≠ []).Infinite := fun hfin => hf (by
    obtain ⟨B, hB⟩ := hfin.bddAbove
    exact ⟨B + 1, fun k hk => by_contra fun hk' => absurd (hB hk') (by omega)⟩)
  have hg : ∀ k, 0 < (f (Nat.nth (fun k => f k ≠ []) k)).length :=
    fun k => List.length_pos_iff.mpr (Nat.nth_mem_of_infinite hq k)
  refine ⟨_, by rw [flatten, dite_eq_right_of_eq_false (eq_false hf)], fun N => ?_⟩
  rw [flatten_take_nth, flatten_take hg, length_take]

/-- A right-infinite word `t` with arbitrarily long prefixes of the form `(f.take N).flatten` is
the concatenation of `f`. -/
theorem flatten_inf_eq_inf [Inhabited α] {f : ωSequence (List α)} {t : ωSequence α}
    (h : ∀ n, ∃ N, n ≤ (f.take N).flatten.length ∧
      t.take (f.take N).flatten.length = (f.take N).flatten) :
    flatten (.inf f) = .inf t := by
  have hf : ¬∃ N, ∀ k, N ≤ k → f k = [] := by
    rintro ⟨N, hN⟩
    obtain ⟨M, hM, -⟩ := h ((f.take N).flatten.length + 1)
    rcases le_total N M with hle | hle
    · rw [flatten_take_eq_of_forall_nil hN hle] at hM
      omega
    · have := (flatten_take_prefix f hle).length_le
      omega
  obtain ⟨t', ht', hpre⟩ := exists_flatten_inf_eq_inf hf
  rw [ht']
  refine congrArg inf (take_theorem _ _ fun n => ?_)
  obtain ⟨N, hN, htN⟩ := h n
  have := congrArg (List.take n) ((hpre N).trans htN.symm)
  rwa [take_take, take_take, min_eq_right hN] at this

/-- Regrouping: if the concatenations of the prefixes of `g` are concatenations of longer
prefixes of `f`, then `f` and `g` have the same concatenation. -/
theorem flatten_inf_congr [Inhabited α] {f g : ωSequence (List α)} {c : ℕ → ℕ}
    (hc : ∀ j, j ≤ c j) (h : ∀ j, (g.take j).flatten = (f.take (c j)).flatten) :
    flatten (.inf g) = flatten (.inf f) := by
  by_cases hf : ∃ N, ∀ k, N ≤ k → f k = []
  · obtain ⟨N, hN⟩ := hf
    have hg : ∀ k, N ≤ k → g k = [] := fun k hk => by
      have h₁ := h (k + 1)
      rw [take_succ', List.flatten_append, flatten_take_eq_of_forall_nil hN
        ((hk.trans (Nat.le_succ k)).trans (hc (k + 1))),
        h k, flatten_take_eq_of_forall_nil hN (hk.trans (hc k))] at h₁
      simpa using h₁
    rw [flatten_inf_of_forall_nil hg, flatten_inf_of_forall_nil hN, h,
      flatten_take_eq_of_forall_nil hN (hc N)]
  · obtain ⟨t, ht, hpre⟩ := exists_flatten_inf_eq_inf hf
    rw [ht]
    refine flatten_inf_eq_inf fun n => ?_
    obtain ⟨N, hN⟩ := exists_le_length_flatten_take hf n
    refine ⟨N, ?_, by rw [h, hpre]⟩
    rw [h]
    exact hN.trans (flatten_take_prefix f (hc N)).length_le

/-- Concatenation after prepending a finite list of words. -/
theorem flatten_inf_append [Inhabited α] (L : List (List α)) (f : ωSequence (List α)) :
    flatten (.inf (L ++ω f)) = .fin L.flatten ++ flatten (.inf f) := by
  have htake : ∀ N, ((L ++ω f).take (L.length + N)).flatten = L.flatten ++ (f.take N).flatten :=
    fun N => by rw [← append_take, List.flatten_append]
  by_cases hf : ∃ N, ∀ k, N ≤ k → f k = []
  · obtain ⟨N, hN⟩ := hf
    have hLf : ∀ k, L.length + N ≤ k → (L ++ω f) k = [] := fun k hk => by
      rw [get_append_right' (by omega)]
      exact hN _ (by omega)
    rw [flatten_inf_of_forall_nil hLf, flatten_inf_of_forall_nil hN, htake, fin_append_fin]
  · obtain ⟨t, ht, hpre⟩ := exists_flatten_inf_eq_inf hf
    rw [ht, fin_append_inf]
    refine flatten_inf_eq_inf fun n => ?_
    obtain ⟨N, hN⟩ := exists_le_length_flatten_take hf n
    refine ⟨L.length + N, by rw [htake, List.length_append]; omega, ?_⟩
    rw [htake, List.length_append, ← append_take, hpre]

end Cslib.Language.WordSchema
