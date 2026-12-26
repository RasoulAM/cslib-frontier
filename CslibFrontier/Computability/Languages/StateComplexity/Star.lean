/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StateComplexity
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# State Complexity of the Kleene Star

Yu [Yu1997, §5.1.2] shows that the star of a language accepted by an `n`-state complete DFA
with `k` accepting states other than the start state is accepted by a DFA with
`2^(n-1) + 2^(n-k-1)` states (Theorem 5.4), hence for `n ≥ 2` by one with `2^(n-1) + 2^(n-2)`
states (Corollary 5.1), and that this bound is attained (Theorem 5.5).

Yu's proof builds a subset automaton. Here the same subsets appear as the sets
`DFA.starStates M x` of states that `M` can be in after reading `x`, given that the word read
so far splits into a prefix in `L∗` and a nonempty started factor; the start state is included
when `x ∈ L∗`. For `x ≠ []`, the left quotient of `L∗` at `x` is determined by this set
(`DFA.leftQuotient_kstar_eq`), and the sets that occur are nonempty and contain the start state
whenever they contain an accepting state. Counting such sets gives the upper bound.

For tightness, Yu's witness `A_n` (`n ≥ 3`) realizes every admissible set as the star states of
some word (part (I) of the proof of Theorem 5.5, by induction on the size of the set), and powers
of `a` separate the corresponding quotients (part (II)). For `n = 2` the chapter uses the words
with an odd number of `a`s.

## Main definitions

* `DFA.starStates`: the star states of a word, the states of Yu's subset automaton for `L∗`.

## Main results

* `DFA.leftQuotient_kstar_eq`, `DFA.mem_starStates_append_singleton`: the left quotients of
  `L∗` in terms of star states, and the one-letter step of the subset automaton.
* `Cslib.ForMathlib.DFA.stateComplexity_accepts_kstar_le_ncard`: if a language is accepted by a
  complete DFA with `n` states, `k` of them accepting and different from the start state, its
  star has state complexity at most `2^(n-1) + 2^(n-k-1)` [Yu1997, §5.1.2, Theorem 5.4].
* `DFA.stateComplexity_accepts_kstar_le`: if a language is accepted by a complete DFA with
  `n ≥ 2` states, its star has state complexity at most `2^(n-1) + 2^(n-2)`
  [Yu1997, §5.1.2, Corollary 5.1].
* `Language.stateComplexity_kstar_le`: the same bound in terms of the state complexity of the
  language.
* `Language.exists_stateComplexity_kstar_eq`: over any alphabet with two distinct letters and for
  every `n ≥ 2`, some language of state complexity `n` has a star of state complexity exactly
  `2^(n-1) + 2^(n-2)` [Yu1997, §5.1.2, Theorem 5.5].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §5.1][Yu1997]
-/

public section

open scoped Computability

universe u v

namespace Language

variable {α : Type u} {L : Language α}

private theorem append_mem_kstar {x y : List α} (hx : x ∈ L∗) (hy : y ∈ L∗) : x ++ y ∈ L∗ :=
  kstar_mul_kstar L ▸ mem_mul.mpr ⟨x, hx, y, hy, rfl⟩

private theorem mem_kstar_of_mem {x : List α} (hx : x ∈ L) : x ∈ L∗ :=
  (le_kstar : L ≤ L∗) hx

/-- A word `x ++ y ∈ L∗` with `x ≠ []` splits as `u ++ v ++ z ++ y'`, where `u ∈ L∗`, the factor
`v ++ z ∈ L` starts inside `x` with `v ≠ []`, and `y = z ++ y'` with `y' ∈ L∗`. -/
private theorem exists_split_of_append_mem_kstar {x y : List α} (hx : x ≠ []) (h : x ++ y ∈ L∗) :
    ∃ u v z y', u ++ v = x ∧ u ∈ L∗ ∧ v ≠ [] ∧ v ++ z ∈ L ∧ z ++ y' = y ∧ y' ∈ L∗ := by
  obtain ⟨S, hS, hSL⟩ := mem_kstar_iff_exists_nonempty.mp h
  clear h
  induction S generalizing x with
  | nil => exact absurd (List.append_eq_nil_iff.mp hS).1 hx
  | cons w S ih =>
    have hw := hSL w List.mem_cons_self
    have hS' : S.flatten ∈ L∗ := join_mem_kstar fun y hy => (hSL y (List.mem_cons_of_mem _ hy)).1
    rw [List.flatten_cons] at hS
    rcases List.append_eq_append_iff.mp hS with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc⟩
    · exact ⟨[], x, c, S.flatten, rfl, nil_mem_kstar _, hx, hw.1, rfl, hS'⟩
    · rcases eq_or_ne c [] with rfl | hc0
      · simp only [List.append_nil, List.nil_append] at hc ⊢
        exact ⟨[], w, [], y, rfl, nil_mem_kstar _, hw.2, by simpa using hw.1, by simp, hc ▸ hS'⟩
      · obtain ⟨u, v, z, y', rfl, hu, hv, hvz, rfl, hy'⟩ :=
          ih hc0 hc.symm fun y hy => hSL y (List.mem_cons_of_mem _ hy)
        exact ⟨w ++ u, v, z, y', by simp, append_mem_kstar (mem_kstar_of_mem hw.1) hu, hv, hvz,
          rfl, hy'⟩

end Language

namespace DFA

open Language

variable {α : Type u} {σ : Type v} (M : DFA α σ)

/-- The states that `M` can be in after reading `x`, given that `x` splits into a prefix in
`M.accepts∗` and a nonempty started factor, together with the start state when
`x ∈ M.accepts∗`. These are the states of Yu's subset automaton for the star
[Yu1997, §5.1.2, proof of Theorem 5.4]. -/
def starStates (x : List α) : Set σ :=
  {q | ∃ u v, u ++ v = x ∧ u ∈ M.accepts∗ ∧ v ≠ [] ∧ M.eval v = q} ∪
    {q | q = M.start ∧ x ∈ M.accepts∗}

variable {M}

theorem eval_mem_starStates (x : List α) : M.eval x ∈ M.starStates x := by
  rcases eq_or_ne x [] with rfl | hx
  · exact Or.inr ⟨rfl, nil_mem_kstar _⟩
  · exact Or.inl ⟨[], x, rfl, nil_mem_kstar _, hx, rfl⟩

/-- A set of star states that contains an accepting state contains the start state. -/
theorem start_mem_starStates {x : List α} {q : σ} (hq : q ∈ M.starStates x)
    (hacc : q ∈ M.accept) : M.start ∈ M.starStates x := by
  rcases hq with ⟨u, v, rfl, hu, -, rfl⟩ | ⟨rfl, hx⟩
  · exact Or.inr ⟨rfl, append_mem_kstar hu (mem_kstar_of_mem hacc)⟩
  · exact Or.inr ⟨rfl, hx⟩

/-- For `x ≠ []`, the left quotient of `L∗` at `x` is determined by the star states of `x`. -/
theorem leftQuotient_kstar_eq {x : List α} (hx : x ≠ []) :
    (M.accepts∗).leftQuotient x = ⨆ q ∈ M.starStates x, M.acceptsFrom q * M.accepts∗ := by
  ext y
  simp only [mem_leftQuotient, mem_iSup, exists_prop]
  constructor
  · intro h
    obtain ⟨u, v, z, y', rfl, hu, hv, hvz, rfl, hy'⟩ := exists_split_of_append_mem_kstar hx h
    refine ⟨M.eval v, Or.inl ⟨u, v, rfl, hu, hv, rfl⟩, mem_mul.mpr ⟨z, ?_, y', hy', rfl⟩⟩
    change M.evalFrom (M.evalFrom M.start v) z ∈ M.accept
    rw [← evalFrom_of_append]
    exact hvz
  · rintro ⟨q, hq, hy⟩
    obtain ⟨z, hz, y', hy', rfl⟩ := mem_mul.mp hy
    rcases hq with ⟨u, v, rfl, hu, -, rfl⟩ | ⟨rfl, hx'⟩
    · have hvz : v ++ z ∈ M.accepts := by
        rw [mem_accepts, eval, evalFrom_of_append]
        exact hz
      simpa using append_mem_kstar (append_mem_kstar hu (mem_kstar_of_mem hvz)) hy'
    · simpa using append_mem_kstar (append_mem_kstar hx' (mem_kstar_of_mem hz)) hy'

/-- If every accepting state of `M` is its start state and the start state is accepting, then
`M.accepts` is closed under concatenation, so it equals its star. -/
private theorem kstar_accepts_eq_of_accept_subset (hstart : M.start ∈ M.accept)
    (hacc : ∀ q ∈ M.accept, q = M.start) : M.accepts∗ = M.accepts := by
  refine le_antisymm (fun x hx => ?_) le_kstar
  obtain ⟨S, rfl, hS⟩ := mem_kstar.mp hx
  clear hx
  suffices M.eval S.flatten = M.start by
    change M.eval S.flatten ∈ M.accept
    rw [this]
    exact hstart
  induction S with
  | nil => rfl
  | cons w S ih =>
    rw [List.flatten_cons, eval, evalFrom_of_append]
    change M.evalFrom (M.eval w) _ = _
    rw [show M.eval w = M.start from hacc _ (hS w List.mem_cons_self)]
    exact ih fun y hy => hS y (List.mem_cons_of_mem _ hy)

end DFA

namespace Language

variable {α : Type u}

/-- The language `{[]}` has state complexity at most `2`. -/
private theorem stateComplexity_one_le : (1 : Language α).stateComplexity ≤ 2 := by
  have := stateComplexity_le_of_forall_exists (L := 1)
    (fun b : Bool => if b then (1 : Language α) else 0) fun x => by
      rcases eq_or_ne x [] with rfl | hx
      · exact ⟨true, by simp⟩
      · refine ⟨false, ?_⟩
        ext y
        exact ⟨fun h => absurd (List.append_eq_nil_iff.mp ((mem_one _).mp h)).1 hx,
          fun h => absurd h (Set.notMem_empty y)⟩
  simpa using this

end Language

namespace DFA

open Language

variable {α : Type u} {σ : Type v} {M : DFA α σ}

private theorem two_le_pow_add_pow {n : ℕ} (hn : 2 ≤ n) : 2 ≤ 2 ^ (n - 1) + 2 ^ (n - 2) := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := Nat.le_add_right _ _

private theorem le_pow_add_pow {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) + 2 ^ (n - 2) := by
  have := Nat.lt_two_pow_self (n := n - 1)
  exact (show n ≤ 2 ^ (n - 1) by omega).trans (Nat.le_add_right _ _)

/-- The index type of the star bound: subsets containing a fixed state `s`, and subsets avoiding
`s` and a set `F` of states. -/
private theorem card_set_sum [Fintype σ] (s : σ) (F : Set σ) :
    ENat.card (Set {q // q ≠ s} ⊕ Set {q // q ≠ s ∧ q ∉ F}) =
      2 ^ (Fintype.card σ - 1) + 2 ^ (Fintype.card σ - (F \ {s}).ncard - 1) := by
  classical
  have hB : Fintype.card {q // q ≠ s ∧ q ∉ F} = Fintype.card σ - (F \ {s}).ncard - 1 := by
    have h : ({q | q ≠ s ∧ q ∉ F} : Set σ) = (insert s (F \ {s}))ᶜ := by
      ext q
      by_cases hq : q = s <;> simp [hq]
    rw [Fintype.card_eq_nat_card, show Nat.card {q // q ≠ s ∧ q ∉ F} =
      ({q | q ≠ s ∧ q ∉ F} : Set σ).ncard from rfl, h, Set.ncard_compl,
      Set.ncard_insert_of_notMem (by simp), Nat.card_eq_fintype_card, Nat.sub_sub, add_comm]
  simp [ENat.card_eq_coe_fintype_card, Fintype.card_set, Fintype.card_subtype_compl, hB]

end DFA

namespace Cslib.ForMathlib.DFA

open _root_.DFA _root_.Language

variable {α : Type u} {σ : Type v} {M : _root_.DFA α σ}

/-- **State complexity of the star, by accepting states** [Yu1997, §5.1.2, Theorem 5.4]: if `L`
is accepted by a complete DFA with `n` states, `k` of which are accepting and different from the
start state, then `L∗` is accepted by a DFA with at most `2^(n-1) + 2^(n-k-1)` states.

Yu assumes `k ≥ 1` and `n > 1`; the bound holds without these hypotheses (for `k = 0` it reads
`2^n`). -/
theorem stateComplexity_accepts_kstar_le_ncard [Fintype σ] :
    (M.accepts∗).stateComplexity ≤
      2 ^ (Fintype.card σ - 1) + 2 ^ (Fintype.card σ - (M.accept \ {M.start}).ncard - 1) := by
  classical
  let F : Set σ → Language α := fun S => ⨆ q ∈ S, M.acceptsFrom q * M.accepts∗
  let g : Set {q // q ≠ M.start} ⊕ Set {q // q ≠ M.start ∧ q ∉ M.accept} → Language α
    | .inl T => F (insert M.start (Subtype.val '' T))
    | .inr T => if T = ∅ then M.accepts∗ else F (Subtype.val '' T)
  refine (stateComplexity_le_of_forall_exists g fun x => ?_).trans (le_of_eq (DFA.card_set_sum _ _))
  rcases eq_or_ne x [] with rfl | hx
  · exact ⟨.inr ∅, by simp [g]⟩
  by_cases hs : M.start ∈ M.starStates x
  · refine ⟨.inl (Subtype.val ⁻¹' M.starStates x), ?_⟩
    rw [leftQuotient_kstar_eq hx]
    simp only [g, F]
    congr 1
    ext q
    by_cases hq : q = M.start
    · subst hq
      simp [hs]
    · simp [hq]
  · have hS : ∀ q ∈ M.starStates x, q ≠ M.start ∧ q ∉ M.accept := fun q hq =>
      ⟨fun h => hs (h ▸ hq), fun h => hs (start_mem_starStates hq h)⟩
    have hne : (Subtype.val ⁻¹' M.starStates x : Set {q // q ≠ M.start ∧ q ∉ M.accept}) ≠ ∅ :=
      Set.ne_empty_iff_nonempty.mpr
        ⟨⟨M.eval x, hS _ (eval_mem_starStates x)⟩, eval_mem_starStates x⟩
    have himg : Subtype.val '' (Subtype.val ⁻¹' M.starStates x :
        Set {q // q ≠ M.start ∧ q ∉ M.accept}) = M.starStates x := by
      ext q
      exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hq => ⟨⟨q, hS q hq⟩, hq, rfl⟩⟩
    refine ⟨.inr (Subtype.val ⁻¹' M.starStates x), ?_⟩
    rw [leftQuotient_kstar_eq hx]
    simp only [g, F, hne, ↓reduceIte, himg]

end Cslib.ForMathlib.DFA

namespace DFA

open Language

variable {α : Type u} {σ : Type v} {M : DFA α σ}

/-- **State complexity of the star** [Yu1997, §5.1.2, Corollary 5.1]: if `L` is accepted by a
complete DFA with `n ≥ 2` states, then `L∗` is accepted by a DFA with at most
`2^(n-1) + 2^(n-2)` states. -/
theorem stateComplexity_accepts_kstar_le [Fintype σ] (hn : 2 ≤ Fintype.card σ) :
    (M.accepts∗).stateComplexity ≤ 2 ^ (Fintype.card σ - 1) + 2 ^ (Fintype.card σ - 2) := by
  by_cases hf : ∃ f ∈ M.accept, f ≠ M.start
  · obtain ⟨f, hfacc, hfs⟩ := hf
    have hk : 0 < (M.accept \ {M.start}).ncard := (Set.ncard_pos).mpr ⟨f, hfacc, hfs⟩
    refine Cslib.ForMathlib.DFA.stateComplexity_accepts_kstar_le_ncard.trans (add_le_add le_rfl ?_)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · push Not at hf
    by_cases hst : M.start ∈ M.accept
    · rw [kstar_accepts_eq_of_accept_subset hst hf]
      refine (stateComplexity_accepts_le_card M).trans ?_
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast le_pow_add_pow (by omega)
    · have h0 : M.accepts = 0 := by
        ext x
        exact ⟨fun hx => hst (hf _ hx ▸ hx), fun hx => absurd hx (Set.notMem_empty x)⟩
      rw [h0, kstar_zero]
      exact stateComplexity_one_le.trans (by exact_mod_cast two_le_pow_add_pow hn)

end DFA

namespace Language

variable {α : Type u} {L : Language α}

/-- **State complexity of the star** [Yu1997, §5.1.2, Corollary 5.1]: a language of state
complexity `n ≥ 2` has a star of state complexity at most `2^(n-1) + 2^(n-2)`. -/
theorem stateComplexity_kstar_le {n : ℕ} (hL : L.stateComplexity ≤ n) (hn : 2 ≤ n) :
    (L∗).stateComplexity ≤ 2 ^ (n - 1) + 2 ^ (n - 2) := by
  classical
  rw [stateComplexity_eq_encard] at hL
  have hfin : (Set.range L.leftQuotient).Finite := Set.finite_of_encard_le_coe hL
  let := hfin.fintype
  have hcard : Fintype.card (Set.range L.leftQuotient) ≤ n := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hL
    exact_mod_cast hL
  -- Pad `L.toDFA` with unreachable states up to exactly `n` states.
  let M : DFA α (Set.range L.leftQuotient ⊕ Fin (n - Fintype.card (Set.range L.leftQuotient))) :=
    ⟨fun s c => s.elim (fun q => .inl (L.toDFA.step q c)) .inr, .inl L.toDFA.start,
      Sum.inl '' L.toDFA.accept⟩
  have heval : ∀ x, M.eval x = .inl (L.toDFA.eval x) := fun x => by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x c ih => simp [DFA.eval_append_singleton, ih, M]
  have hM : M.accepts = L := by
    ext x
    rw [DFA.mem_accepts, heval]
    simp only [M, Set.mem_image, Sum.inl.injEq, exists_eq_right]
    exact Set.ext_iff.mp L.accepts_toDFA x
  have hMcard : Fintype.card (Set.range L.leftQuotient ⊕
      Fin (n - Fintype.card (Set.range L.leftQuotient))) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have := DFA.stateComplexity_accepts_kstar_le (M := M) (by rw [hMcard]; exact hn)
  simpa only [hM, hMcard] using this

end Language

namespace DFA

open Language

variable {α : Type u} {σ : Type v} {M : DFA α σ}

theorem starStates_nil : M.starStates [] = {M.start} := by
  ext q
  simp only [starStates, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨u, v, h, -, hv, -⟩ | ⟨rfl, -⟩)
    · exact absurd (List.append_eq_nil_iff.mp h).2 hv
    · rfl
  · rintro rfl
    exact Or.inr ⟨rfl, nil_mem_kstar _⟩

/-- One step of Yu's subset automaton for the star [Yu1997, §5.1.2, proof of Theorem 5.4]:
move every state, and add the start state when an accepting state is reached. -/
theorem mem_starStates_append_singleton {x : List α} {c : α} {q : σ} :
    q ∈ M.starStates (x ++ [c]) ↔
      (∃ p ∈ M.starStates x, M.step p c = q) ∨
        (q = M.start ∧ ∃ p ∈ M.starStates x, M.step p c ∈ M.accept) := by
  have hsplit : ∀ {u v : List α}, u ++ v = x ++ [c] → v ≠ [] → u ∈ M.accepts∗ →
      ∃ p ∈ M.starStates x, M.step p c = M.eval v := by
    intro u v h hv hu
    obtain ⟨v', c', rfl⟩ := (List.eq_nil_or_concat' v).resolve_left hv
    rw [← List.append_assoc] at h
    obtain ⟨rfl, hc⟩ := List.append_inj' h rfl
    obtain rfl : c' = c := by simpa using hc
    rw [eval_append_singleton]
    rcases eq_or_ne v' [] with rfl | hv'
    · exact ⟨M.start, Or.inr ⟨rfl, by simpa using hu⟩, rfl⟩
    · exact ⟨M.eval v', Or.inl ⟨u, v', rfl, hu, hv', rfl⟩, rfl⟩
  have hback : ∀ p ∈ M.starStates x, ∃ u v, u ++ v = x ++ [c] ∧ u ∈ M.accepts∗ ∧ v ≠ [] ∧
      M.eval v = M.step p c := by
    rintro p (⟨u, v, rfl, hu, hv, rfl⟩ | ⟨rfl, hx⟩)
    · exact ⟨u, v ++ [c], by simp, hu, by simp, eval_append_singleton _ _ _⟩
    · exact ⟨x, [c], rfl, hx, by simp, rfl⟩
  constructor
  · rintro (⟨u, v, h, hu, hv, rfl⟩ | ⟨rfl, hx⟩)
    · exact Or.inl (hsplit h hv hu)
    · refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨u, v, z, y', huv, hu, hv, hvz, hzy, -⟩ :=
        exists_split_of_append_mem_kstar (x := x ++ [c]) (y := []) (by simp) (by simpa using hx)
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hzy
      rw [List.append_nil] at hvz
      obtain ⟨p, hp, hpv⟩ := hsplit huv hv hu
      exact ⟨p, hp, hpv ▸ hvz⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨rfl, p, hp, hacc⟩)
    · obtain ⟨u, v, h, hu, hv, he⟩ := hback p hp
      exact Or.inl ⟨u, v, h, hu, hv, he⟩
    · obtain ⟨u, v, h, hu, hv, he⟩ := hback p hp
      refine Or.inr ⟨rfl, h ▸ append_mem_kstar hu (mem_kstar_of_mem ?_)⟩
      change M.eval v ∈ M.accept
      rw [he]
      exact hacc

end DFA

/-! ### Tightness of the star bound -/

namespace DFA.StarWitness

open Language

variable {α : Type u} [DecidableEq α] {n : ℕ}

/-- The cyclic successor on `Fin n`. -/
private def cyc (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

private theorem val_cyc (i : Fin n) : (cyc i).val = (i.val + 1) % n := by
  unfold cyc
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have : i.val + 1 = n := by omega
    simp [this]

/-- Yu's witness `A_n` [Yu1997, §5.1.2, proof of Theorem 5.5, Fig. 17]: states `0, …, n-1`,
start state `0`, only accepting state `n-1`; the letter `a` advances every state cyclically, and
every other letter (Yu's `b`) does so too except that it fixes `0`. -/
private def dfa (n : ℕ) (hn : 0 < n) (a : α) : DFA α (Fin n) where
  step i c := if c = a ∨ i.val ≠ 0 then cyc i else i
  start := ⟨0, hn⟩
  accept := {i | i.val = n - 1}

variable {hn : 0 < n} {a : α}

private theorem val_evalFrom_replicate (i : Fin n) (r : ℕ) :
    ((dfa n hn a).evalFrom i (List.replicate r a)).val = (i.val + r) % n := by
  induction r with
  | zero => simp [evalFrom_nil, Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [List.replicate_succ', evalFrom_append_singleton]
    have hstep : ∀ j : Fin n, (dfa n hn a).step j a = cyc j := fun j => by simp [dfa]
    rw [hstep, val_cyc, ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem replicate_mem_accepts_iff (r : ℕ) :
    List.replicate r a ∈ (dfa n hn a).accepts ↔ r % n = n - 1 := by
  change ((dfa n hn a).evalFrom _ _).val = n - 1 ↔ _
  rw [val_evalFrom_replicate]
  simp [dfa]

private theorem le_of_mod_eq_pred {r : ℕ} (h : r % n = n - 1) : n - 1 ≤ r := by
  have := Nat.mod_le r n
  omega

/-- A nonempty power `a^r` in the star of the witness language starts with a factor `a^s` in the
language. -/
private theorem exists_replicate_of_mem_kstar {r : ℕ} (hr : 0 < r)
    (h : List.replicate r a ∈ (dfa n hn a).accepts∗) :
    ∃ s, 0 < s ∧ s ≤ r ∧ s % n = n - 1 ∧ List.replicate (r - s) a ∈ (dfa n hn a).accepts∗ := by
  obtain ⟨S, hS, hSL⟩ := mem_kstar_iff_exists_nonempty.mp h
  rcases S with _ | ⟨w, S⟩
  · simp at hS
    omega
  · rw [List.flatten_cons, eq_comm, List.append_eq_replicate_iff] at hS
    obtain ⟨hlen, hw, hrest⟩ := hS
    have hwL := hSL w List.mem_cons_self
    refine ⟨w.length, List.length_pos_iff.mpr hwL.2, by omega, ?_, ?_⟩
    · rw [← replicate_mem_accepts_iff (hn := hn) (a := a), ← hw]
      exact hwL.1
    · rw [show r - w.length = S.flatten.length by omega, ← hrest]
      exact join_mem_kstar fun y hy => (hSL y (List.mem_cons_of_mem _ hy)).1

private theorem le_of_replicate_mem_kstar {r : ℕ} (hr : 0 < r)
    (h : List.replicate r a ∈ (dfa n hn a).accepts∗) : n - 1 ≤ r := by
  obtain ⟨s, -, hsr, hs, -⟩ := exists_replicate_of_mem_kstar hr h
  exact (le_of_mod_eq_pred hs).trans hsr

private theorem replicate_self_notMem_kstar (h3 : 3 ≤ n) :
    List.replicate n a ∉ (dfa n hn a).accepts∗ := by
  intro h
  obtain ⟨s, hs0, hsn, hs, hrest⟩ := exists_replicate_of_mem_kstar (by omega) h
  have hs' : s = n - 1 := by
    rcases Nat.lt_or_ge s n with hlt | hge
    · rwa [Nat.mod_eq_of_lt hlt] at hs
    · have : s = n := by omega
      subst this
      simp at hs
      omega
  have := le_of_replicate_mem_kstar (by omega) hrest
  omega

private theorem val_cyc_eq_ite (i : Fin n) :
    (cyc i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold cyc
  split_ifs <;> rfl

variable (hn a) in
/-- The star states of `x` for the witness are the states whose values lie in `A`. -/
private def Realizes (x : List α) (A : Set ℕ) : Prop :=
  ∀ q : Fin n, q ∈ (dfa n hn a).starStates x ↔ q.val ∈ A

private theorem realizes_nil : Realizes hn a [] {0} := by
  intro q
  rw [starStates_nil, Set.mem_singleton_iff, Fin.ext_iff]
  rfl

private theorem start_eq_iff (q : Fin n) : q = (dfa n hn a).start ↔ q.val = 0 := Fin.ext_iff

private theorem mem_accept_iff (q : Fin n) : q ∈ (dfa n hn a).accept ↔ q.val = n - 1 := Iff.rfl

/-- Reading `a` advances every star state and adds `0` when `n - 1` is reached. -/
private theorem Realizes.append_a (h2 : 2 ≤ n) {x : List α} {A : Set ℕ} (h : Realizes hn a x A) :
    Realizes hn a (x ++ [a])
      {v | (v ≠ 0 ∧ ∃ w ∈ A, w < n ∧ w + 1 = v) ∨ (v = 0 ∧ ∃ w ∈ A, w = n - 1 ∨ w = n - 2)} := by
  have hstep : ∀ j : Fin n, (dfa n hn a).step j a = cyc j := fun j => by simp [dfa]
  intro q
  simp only [mem_starStates_append_singleton, hstep, mem_accept_iff, Set.mem_ofPred_eq,
    Fin.ext_iff, val_cyc_eq_ite]
  constructor
  · rintro (⟨p, hp, hpq⟩ | ⟨hq, p, hp, hpa⟩)
    · have := (h p).mp hp
      split_ifs at hpq with hlt
      · exact Or.inl ⟨by omega, p.val, this, p.isLt, hpq⟩
      · exact Or.inr ⟨hpq.symm, p.val, this, Or.inl (by omega)⟩
    · have := (h p).mp hp
      split_ifs at hpa with hlt
      · exact Or.inr ⟨hq, p.val, this, Or.inr (by omega)⟩
      · omega
  · rintro (⟨hq, w, hw, hwn, hwq⟩ | ⟨hq, w, hw, hw'⟩)
    · refine Or.inl ⟨⟨w, hwn⟩, (h _).mpr hw, ?_⟩
      simp only
      split_ifs <;> omega
    · rcases hw' with rfl | rfl
      · refine Or.inl ⟨⟨n - 1, by omega⟩, (h _).mpr hw, ?_⟩
        simp only
        split_ifs <;> omega
      · refine Or.inr ⟨hq, ⟨n - 2, by omega⟩, (h _).mpr hw, ?_⟩
        simp only
        split_ifs <;> omega

/-- Reading a letter `b ≠ a` fixes `0`, advances every other star state, and adds `0` when `n - 1`
is reached. -/
private theorem Realizes.append_b (h3 : 3 ≤ n) {b : α} (hab : b ≠ a) {x : List α} {A : Set ℕ}
    (h : Realizes hn a x A) :
    Realizes hn a (x ++ [b])
      {v | (2 ≤ v ∧ ∃ w ∈ A, w < n ∧ w + 1 = v) ∨
        (v = 0 ∧ ∃ w ∈ A, w = 0 ∨ w = n - 1 ∨ w = n - 2)} := by
  have hstep : ∀ j : Fin n, (dfa n hn a).step j b = if j.val ≠ 0 then cyc j else j :=
    fun j => by simp [dfa, hab]
  intro q
  simp only [mem_starStates_append_singleton, hstep, start_eq_iff, mem_accept_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨p, hp, hpq⟩ | ⟨hq, p, hp, hpa⟩)
    · have := (h p).mp hp
      split_ifs at hpq with h0
      · rw [Fin.ext_iff, val_cyc_eq_ite] at hpq
        split_ifs at hpq with hlt
        · exact Or.inl ⟨by omega, p.val, this, p.isLt, hpq⟩
        · exact Or.inr ⟨hpq.symm, p.val, this, Or.inr (Or.inl (by omega))⟩
      · subst hpq
        exact Or.inr ⟨by omega, p.val, this, Or.inl (by omega)⟩
    · have := (h p).mp hp
      split_ifs at hpa with h0
      · rw [val_cyc_eq_ite] at hpa
        split_ifs at hpa with hlt
        · exact Or.inr ⟨hq, p.val, this, Or.inr (Or.inr (by omega))⟩
        · omega
      · exact Or.inr ⟨hq, p.val, this, Or.inl (by omega)⟩
  · rintro (⟨hq, w, hw, hwn, hwq⟩ | ⟨hq, w, hw, hw'⟩)
    · refine Or.inl ⟨⟨w, hwn⟩, (h _).mpr hw, ?_⟩
      split_ifs with h0 <;> simp only [Fin.ext_iff, val_cyc_eq_ite, ne_eq, not_not] at * <;>
        (try split_ifs) <;> omega
    · rcases hw' with rfl | rfl | rfl
      · refine Or.inl ⟨⟨0, hn⟩, (h _).mpr hw, ?_⟩
        split_ifs with h0 <;> simp only [Fin.ext_iff, ne_eq, not_true_eq_false] at *
        omega
      · refine Or.inl ⟨⟨n - 1, by omega⟩, (h _).mpr hw, ?_⟩
        split_ifs with h0 <;> simp only [Fin.ext_iff, val_cyc_eq_ite, ne_eq, not_not] at * <;>
          (try split_ifs) <;> omega
      · refine Or.inr ⟨hq, ⟨n - 2, by omega⟩, (h _).mpr hw, ?_⟩
        split_ifs with h0 <;> simp only [val_cyc_eq_ite, ne_eq, not_not] at * <;>
          (try split_ifs) <;> omega

private theorem Realizes.congr {x : List α} {A B : Set ℕ} (h : Realizes hn a x A)
    (hAB : ∀ v < n, v ∈ A ↔ v ∈ B) : Realizes hn a x B :=
  fun q => (h q).trans (hAB q.val q.isLt)

/-- Reading `a^t` shifts every star state by `t` when no state reaches `n - 2` before the end. -/
private theorem Realizes.append_replicate_a (h2 : 2 ≤ n) {x : List α} {A : Set ℕ}
    (h : Realizes hn a x A) (t : ℕ) (hA : ∀ w ∈ A, w + t ≤ n - 2) :
    Realizes hn a (x ++ List.replicate t a) {v | ∃ w ∈ A, w + t = v} := by
  induction t with
  | zero =>
    rw [List.replicate_zero, List.append_nil]
    refine h.congr fun v _ => ?_
    simp
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    refine ((ih fun w hw => by have := hA w hw; omega).append_a h2).congr fun v hv => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (⟨-, _, ⟨w, hw, rfl⟩, -, rfl⟩ | ⟨-, _, ⟨w, hw, rfl⟩, hw'⟩)
      · exact ⟨w, hw, by omega⟩
      · have := hA w hw
        omega
    · rintro ⟨w, hw, rfl⟩
      have := hA w hw
      exact Or.inl ⟨by omega, w + t, ⟨w, hw, rfl⟩, by omega, by omega⟩

/-- Reading `b^j` for `b ≠ a` keeps `0` and shifts every other star state by `j`. -/
private theorem Realizes.append_replicate_b (h3 : 3 ≤ n) {b : α} (hab : b ≠ a) {x : List α}
    {A : Set ℕ} (h : Realizes hn a x A) (h0 : 0 ∈ A) (j : ℕ) :
    Realizes hn a (x ++ List.replicate j b) {v | v = 0 ∨ ∃ w ∈ A, w ≠ 0 ∧ w + j = v} := by
  induction j with
  | zero =>
    rw [List.replicate_zero, List.append_nil]
    refine h.congr fun v _ => ?_
    simp only [Set.mem_ofPred_eq, add_zero]
    exact ⟨fun hv => (eq_or_ne v 0).elim Or.inl fun h' => Or.inr ⟨v, hv, h', rfl⟩,
      by rintro (rfl | ⟨w, hw, -, rfl⟩) <;> assumption⟩
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    refine (ih.append_b h3 hab).congr fun v hv => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hv2, _, rfl | ⟨w, hw, hw0, rfl⟩, -, rfl⟩ | ⟨rfl, -⟩)
      · omega
      · exact Or.inr ⟨w, hw, hw0, by omega⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨w, hw, hw0, rfl⟩)
      · exact Or.inr ⟨rfl, 0, Or.inl rfl, Or.inl rfl⟩
      · exact Or.inl ⟨by omega, w + j, Or.inr ⟨w, hw, hw0, rfl⟩, by omega, by omega⟩

/-- The values of a set of states. -/
private def vals (P : Set (Fin n)) : Set ℕ := {v | ∃ q ∈ P, q.val = v}

private theorem mem_vals {P : Set (Fin n)} {v : ℕ} : v ∈ vals P ↔ ∃ h : v < n, ⟨v, h⟩ ∈ P :=
  ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.isLt, hq⟩, fun ⟨h, hv⟩ => ⟨_, hv, rfl⟩⟩

private theorem lt_of_mem_vals {P : Set (Fin n)} {v : ℕ} (h : v ∈ vals P) : v < n :=
  (mem_vals.mp h).1

private theorem starStates_eq_of_realizes {x : List α} {P : Set (Fin n)}
    (h : Realizes hn a x (vals P)) : (dfa n hn a).starStates x = P := by
  ext q
  rw [h q, mem_vals]
  exact ⟨fun ⟨_, hq⟩ => hq, fun hq => ⟨q.isLt, hq⟩⟩

/-- A set that shifts by `c` into `B` is no larger than `B`. -/
private theorem ncard_le_of_add_mem {Q B : Set ℕ} {c : ℕ} (hB : B.Finite)
    (h : ∀ w ∈ Q, w + c ∈ B) : Q.ncard ≤ B.ncard := by
  rw [← Set.ncard_image_of_injective Q (add_left_injective c)]
  exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact h w hw) hB

/-- Case (i) of [Yu1997, §5.1.2, proof of Theorem 5.5, part (I)]: if `0, n - 1 ∈ A`, read `a`
after a word realizing `{w | w + 1 ∈ A}`. -/
private theorem exists_realizes_case1 (h3 : 3 ≤ n) {k : ℕ}
    (ih : ∀ A : Set ℕ, A.ncard ≤ k → (∀ v ∈ A, v < n) → A.Nonempty → (n - 1 ∈ A → 0 ∈ A) →
        ∃ x ≠ [], Realizes hn a x A)
    (A : Set ℕ) (hk : A.ncard ≤ k + 1) (hA : ∀ v ∈ A, v < n) (h0 : 0 ∈ A) (hl : n - 1 ∈ A) :
    ∃ x ≠ [], Realizes hn a x A := by
  classical
  have hfin : A.Finite := (Set.finite_lt_nat n).subset hA
  have hcard : {w | w + 1 ∈ A}.ncard ≤ k := by
    have := ncard_le_of_add_mem (Q := {w | w + 1 ∈ A}) (hfin.subset Set.sdiff_subset)
      fun w hw => (⟨hw, by simp⟩ : w + 1 ∈ A \ {0})
    have := Set.ncard_sdiff_singleton_lt_of_mem h0 hfin
    omega
  obtain ⟨x, hx, hxQ⟩ := ih _ hcard (fun w hw => by have := hA _ hw; omega)
    ⟨n - 2, show n - 2 + 1 ∈ A by rwa [show n - 2 + 1 = n - 1 by omega]⟩
    fun h => by have := hA _ h; omega
  refine ⟨x ++ [a], by simp, (hxQ.append_a (by omega)).congr fun v _ => ?_⟩
  constructor
  · rintro (⟨-, w, hw, -, rfl⟩ | ⟨rfl, -⟩)
    · exact hw
    · exact h0
  · intro hvA
    rcases eq_or_ne v 0 with rfl | hv0
    · exact Or.inr ⟨rfl, n - 2, show n - 2 + 1 ∈ A by rwa [show n - 2 + 1 = n - 1 by omega],
        Or.inr rfl⟩
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      exact Or.inl ⟨hv0, w, hvA, by omega, rfl⟩

/-- Cases (i)–(iii) of [Yu1997, §5.1.2, proof of Theorem 5.5, part (I)]: sets containing `0`. -/
private theorem exists_realizes_of_zero_mem (h3 : 3 ≤ n) {b : α} (hab : b ≠ a) {k : ℕ}
    (ih : ∀ A : Set ℕ, A.ncard ≤ k → (∀ v ∈ A, v < n) → A.Nonempty → (n - 1 ∈ A → 0 ∈ A) →
        ∃ x ≠ [], Realizes hn a x A)
    (A : Set ℕ) (hk : A.ncard ≤ k + 1) (hA : ∀ v ∈ A, v < n) (h0 : 0 ∈ A) :
    ∃ x ≠ [], Realizes hn a x A := by
  classical
  have hfin : A.Finite := (Set.finite_lt_nat n).subset hA
  by_cases hl : n - 1 ∈ A
  · exact exists_realizes_case1 h3 ih A hk hA h0 hl
  by_cases hsingle : ∀ v ∈ A, v = 0
  · -- `A = {0}`: read `b` from the start.
    refine ⟨[b], by simp, (realizes_nil.append_b h3 hab).congr fun v _ => ?_⟩
    constructor
    · rintro (⟨hv2, w, rfl, -, rfl⟩ | ⟨rfl, -⟩)
      · omega
      · exact h0
    · intro hvA
      obtain rfl := hsingle v hvA
      exact Or.inr ⟨rfl, 0, rfl, Or.inl rfl⟩
  -- Cases (ii) and (iii): `n - 1 ∉ A`, and `d` is the least nonzero element of `A`.
  push Not at hsingle
  obtain ⟨hdA, hd0⟩ := Nat.find_spec hsingle
  set d := Nat.find hsingle
  have hdmin : ∀ v ∈ A, v ≠ 0 → d ≤ v := fun v hv hv0 => Nat.find_min' hsingle ⟨hv, hv0⟩
  have hdn : d < n - 1 := by
    have := hA d hdA
    have : d ≠ n - 1 := fun h => hl (h ▸ hdA)
    omega
  -- First realize `{0, n - 1} ∪ {v ≥ 1 | v + d ∈ A}` by case (i).
  set S : Set ℕ := {v | 1 ≤ v ∧ v + d ∈ A}
  have hBcard : (insert 0 (insert (n - 1) S)).ncard ≤ k + 1 := by
    have h1 : S.ncard ≤ (A \ {0, d}).ncard :=
      ncard_le_of_add_mem (hfin.subset Set.sdiff_subset) fun v ⟨hv1, hv2⟩ =>
        ⟨hv2, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega⟩
    have hsub : ({0, d} : Set ℕ) ⊆ A := Set.insert_subset h0 (Set.singleton_subset_iff.mpr hdA)
    have h2 : (A \ {0, d}).ncard = A.ncard - 2 := by
      rw [Set.ncard_sdiff hsub, Set.ncard_pair (Ne.symm hd0)]
    have h3 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (Ne.symm hd0)] at h3
    have h4 := Set.ncard_insert_le 0 (insert (n - 1) S)
    have h5 := Set.ncard_insert_le (n - 1) S
    omega
  obtain ⟨x, hx, h1⟩ := exists_realizes_case1 h3 ih _ hBcard
    (by
      rintro v (rfl | rfl | ⟨-, hv⟩)
      · omega
      · omega
      · have := hA _ hv
        omega)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  -- After `a`: `{0, 1} ∪ {v ≥ 2 | v + d - 1 ∈ A}`.
  have h2 := (h1.append_a (by omega)).congr (B := {v | v = 0 ∨ v = 1 ∨
      (2 ≤ v ∧ ∃ p ∈ A, p + 1 = v + d)}) fun v hv => by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro (⟨-, w, rfl | rfl | ⟨hw1, hwA⟩, -, rfl⟩ | ⟨rfl, -⟩)
      · exact Or.inr (Or.inl rfl)
      · omega
      · exact Or.inr (Or.inr ⟨by omega, w + d, hwA, by omega⟩)
      · exact Or.inl rfl
    · rintro (rfl | rfl | ⟨hv2, p, hp, hpv⟩)
      · exact Or.inr ⟨rfl, n - 1, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact Or.inl ⟨by omega, 0, Or.inl rfl, by omega, rfl⟩
      · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
        exact Or.inl ⟨by omega, w, Or.inr (Or.inr ⟨by omega, by
          rwa [show w + d = p by omega]⟩), by omega, rfl⟩
  -- After `a b^(d-1)`: `A`.
  refine ⟨x ++ [a] ++ List.replicate (d - 1) b, by simp,
    (h2.append_replicate_b h3 hab (Or.inl rfl) (d - 1)).congr fun v _ => ?_⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨w, rfl | rfl | ⟨hw2, p, hp, hpw⟩, hw0, rfl⟩)
    · exact h0
    · exact absurd rfl hw0
    · rwa [show 1 + (d - 1) = d by omega]
    · rwa [show w + (d - 1) = p by omega]
  · intro hvA
    rcases eq_or_ne v 0 with rfl | hv0
    · exact Or.inl rfl
    · have := hdmin v hvA hv0
      rcases eq_or_ne v d with rfl | hvd
      · exact Or.inr ⟨1, Or.inr (Or.inl rfl), one_ne_zero, by omega⟩
      · exact Or.inr ⟨v - d + 1, Or.inr (Or.inr ⟨by omega, v, hvA, by omega⟩), by omega,
          by omega⟩

/-- Every nonempty set of states that contains `0` whenever it contains `n - 1` is the set of
star states of some nonempty word [Yu1997, §5.1.2, proof of Theorem 5.5, part (I)]. -/
private theorem exists_realizes (h3 : 3 ≤ n) {b : α} (hab : b ≠ a) (k : ℕ) :
    ∀ A : Set ℕ, A.ncard ≤ k → (∀ v ∈ A, v < n) → A.Nonempty → (n - 1 ∈ A → 0 ∈ A) →
      ∃ x ≠ [], Realizes hn a x A := by
  classical
  induction k with
  | zero =>
    intro A hk hA hne _
    exact absurd ((Set.ncard_pos ((Set.finite_lt_nat n).subset hA)).mpr hne) (by omega)
  | succ k ih =>
    intro A hk hA hne hgood
    by_cases h0 : 0 ∈ A
    · exact exists_realizes_of_zero_mem h3 hab ih A hk hA h0
    -- Case (iv): `0 ∉ A`; shift `{w | w + t ∈ A}` by the least element `t` of `A`.
    have hlast : n - 1 ∉ A := fun h => h0 (hgood h)
    obtain htA := Nat.find_spec hne
    set t := Nat.find hne
    have htmin : ∀ v ∈ A, t ≤ v := fun v hv => Nat.find_min' hne hv
    have ht0 : t ≠ 0 := fun h => h0 (h ▸ htA)
    have hfin : A.Finite := (Set.finite_lt_nat n).subset hA
    obtain ⟨x, hx, hx₀⟩ := exists_realizes_of_zero_mem h3 hab ih {w | w + t ∈ A}
      ((ncard_le_of_add_mem hfin fun w hw => hw).trans hk)
      (fun w hw => by have := hA _ hw; omega) (by simpa using htA)
    refine ⟨x ++ List.replicate t a, by simp [hx], (hx₀.append_replicate_a (by omega) t
      fun w hw => ?_).congr fun v _ => ?_⟩
    · have := hA _ hw
      have : w + t ≠ n - 1 := fun h => hlast (h ▸ hw)
      omega
    · constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hvA
        have := htmin v hvA
        exact ⟨v - t, show v - t + t ∈ A by rwa [Nat.sub_add_cancel this], by omega⟩

/-- The language `⋃ q ∈ P, L_q L∗`, the left quotient of `L∗` at a nonempty word with star
states `P`. -/
private def starQuot (P : Set (Fin n)) : Language α :=
  ⨆ q ∈ P, (dfa n hn a).acceptsFrom q * (dfa n hn a).accepts∗

variable (hn) in
private theorem replicate_mem_starQuot_iff {P : Set (Fin n)} {j : ℕ} :
    List.replicate j a ∈ starQuot (hn := hn) (a := a) P ↔
      ∃ q ∈ P, ∃ s ≤ j, (q.val + s) % n = n - 1 ∧
        List.replicate (j - s) a ∈ (dfa n hn a).accepts∗ := by
  simp only [starQuot, mem_iSup, exists_prop, mem_mul]
  constructor
  · rintro ⟨q, hq, z, hz, y, hy, hzy⟩
    rw [List.append_eq_replicate_iff] at hzy
    obtain ⟨hlen, hz', hy'⟩ := hzy
    refine ⟨q, hq, z.length, by omega, ?_, by
      rwa [show j - z.length = y.length by omega, ← hy']⟩
    rw [← val_evalFrom_replicate (hn := hn) (a := a), ← hz']
    exact hz
  · rintro ⟨q, hq, s, hsj, hs, hy⟩
    refine ⟨q, hq, List.replicate s a, ?_, _, hy, by
      rw [← List.replicate_add, Nat.add_sub_cancel' hsj]⟩
    change ((dfa n hn a).evalFrom q _).val = n - 1
    rw [val_evalFrom_replicate]
    exact hs

private theorem leftQuotient_kstar_eq_starQuot {x : List α} (hx : x ≠ []) :
    ((dfa n hn a).accepts∗).leftQuotient x = starQuot (hn := hn) (a := a)
      ((dfa n hn a).starStates x) :=
  leftQuotient_kstar_eq hx

/-- Distinct star-state sets give distinct quotients [Yu1997, §5.1.2, proof of Theorem 5.5,
part (II)]: if `i ∈ P \ P'`, then `a^(n-1-i)` separates them. -/
private theorem replicate_separates {P P' : Set (Fin n)} (hP' : ∀ q ∈ P', q.val = n - 1 →
    ∃ q' ∈ P', q'.val = 0) {i : Fin n} (hi : i ∈ P) (hi' : i ∉ P') :
    List.replicate (n - 1 - i.val) a ∈ starQuot (hn := hn) (a := a) P ∧
      List.replicate (n - 1 - i.val) a ∉ starQuot (hn := hn) (a := a) P' := by
  have hin := i.isLt
  refine ⟨(replicate_mem_starQuot_iff hn).mpr ⟨i, hi, n - 1 - i.val, le_rfl, ?_, by
    simpa using nil_mem_kstar _⟩, fun h => ?_⟩
  · rw [Nat.add_sub_cancel' (by omega), Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨q, hq, s, hs, hqs, hy⟩ := (replicate_mem_starQuot_iff hn).mp h
    have hqn := q.isLt
    rcases Nat.eq_zero_or_pos (n - 1 - i.val - s) with h0 | hpos
    · have : s = n - 1 - i.val := by omega
      subst this
      exact hi' (Fin.ext ((Nat.add_sub_one_sub_mod_eq_sub_one_iff hin hqn).mp hqs) ▸ hq)
    · have := le_of_replicate_mem_kstar hpos hy
      have hi0 : i.val = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hs0
      rw [add_zero, Nat.mod_eq_of_lt hqn] at hqs
      obtain ⟨q', hq', hq'0⟩ := hP' q hq hqs
      exact hi' (Fin.ext (hq'0.trans hi0.symm) ▸ hq')

/-- The quotient at `[]`, which is `L∗` itself, differs from every `starQuot P` of a valid star
state set `P` (for `n ≥ 3`). -/
private theorem kstar_ne_starQuot (h3 : 3 ≤ n) {P : Set (Fin n)} :
    (dfa n hn a).accepts∗ ≠ starQuot (hn := hn) (a := a) P := by
  intro h
  by_cases hlast : ∃ q ∈ P, q.val = n - 1
  · obtain ⟨q, hq, hqv⟩ := hlast
    have : List.replicate n a ∈ starQuot (hn := hn) (a := a) P :=
      (replicate_mem_starQuot_iff hn).mpr ⟨q, hq, n, le_rfl, by
        rw [hqv, Nat.add_comm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)], by
        simpa using nil_mem_kstar _⟩
    exact replicate_self_notMem_kstar h3 (h ▸ this)
  · push Not at hlast
    have : List.replicate 0 a ∈ (dfa n hn a).accepts∗ := nil_mem_kstar _
    rw [h, replicate_mem_starQuot_iff hn] at this
    obtain ⟨q, hq, s, hs, hqs, -⟩ := this
    have := q.isLt
    rw [show s = 0 by omega, add_zero, Nat.mod_eq_of_lt this] at hqs
    exact hlast q hq hqs

private theorem stateComplexity_dfa : (dfa n hn a).accepts.stateComplexity = n := by
  refine le_antisymm (by simpa using stateComplexity_accepts_le_card (dfa n hn a)) ?_
  have := le_stateComplexity_of_injective (L := (dfa n hn a).accepts)
    (fun i : Fin n => List.replicate i a) fun i i' h => by
      have h := congrArg (fun L : Language α => List.replicate (n - 1 - i.val) a ∈ L) h
      simp only [Function.comp_apply, eq_iff_iff, mem_leftQuotient, ← List.replicate_add,
        replicate_mem_accepts_iff] at h
      have hi := i.isLt
      have := h.mp (by rw [Nat.add_sub_cancel' (by omega), Nat.mod_eq_of_lt (by omega)])
      exact Fin.ext ((Nat.add_sub_one_sub_mod_eq_sub_one_iff hi i'.isLt).mp this).symm
  simpa using this

/-- Valid star state sets with equal quotients are equal. -/
private theorem eq_of_starQuot_eq {P P' : Set (Fin n)}
    (hP : ∀ q ∈ P, q.val = n - 1 → ∃ q' ∈ P, q'.val = 0)
    (hP' : ∀ q ∈ P', q.val = n - 1 → ∃ q' ∈ P', q'.val = 0)
    (h : starQuot (hn := hn) (a := a) P = starQuot (hn := hn) (a := a) P') : P = P' := by
  ext i
  by_contra hne
  by_cases hi : i ∈ P
  · have hi' : i ∉ P' := fun h' => hne (iff_of_true hi h')
    obtain ⟨h1, h2⟩ := replicate_separates (hn := hn) (a := a) hP' hi hi'
    rw [h] at h1
    exact h2 h1
  · have hi' : i ∈ P' := by
      by_contra h'
      exact hne (iff_of_false hi h')
    obtain ⟨h1, h2⟩ := replicate_separates (hn := hn) (a := a) hP hi' hi
    rw [← h] at h1
    exact h2 h1

/-- Yu's witness attains the star bound for `n ≥ 3` [Yu1997, §5.1.2, Theorem 5.5]. -/
private theorem stateComplexity_kstar_dfa (h3 : 3 ≤ n) {b : α} (hab : b ≠ a) :
    ((dfa n hn a).accepts∗).stateComplexity = 2 ^ (n - 1) + 2 ^ (n - 2) := by
  classical
  have hup := stateComplexity_accepts_kstar_le (M := dfa n hn a)
    (by simp only [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hup
  refine le_antisymm hup ?_
  let z : Fin n := ⟨0, hn⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hzl : z ≠ l := by simp only [z, l, ne_eq, Fin.mk.injEq]; omega
  -- A valid star state set: nonempty, and containing `0` whenever it contains `n - 1`.
  let Good : Set (Fin n) → Prop := fun P => P.Nonempty ∧ (l ∈ P → z ∈ P)
  have hgood : ∀ {P}, Good P → ∀ q ∈ P, q.val = n - 1 → ∃ q' ∈ P, q'.val = 0 :=
    fun {P} hP q hq hqv => ⟨z, hP.2 ((Fin.ext hqv : q = l) ▸ hq), rfl⟩
  have reach : ∀ {P}, Good P → ∃ x ≠ [], (dfa n hn a).starStates x = P := by
    intro P hP
    obtain ⟨x, hx, hr⟩ := exists_realizes h3 hab _ (vals P) le_rfl (fun v hv => lt_of_mem_vals hv)
      (let ⟨q, hq⟩ := hP.1; ⟨q.val, q, hq, rfl⟩) fun h => by
        obtain ⟨hlt, hl⟩ := mem_vals.mp h
        exact ⟨z, hP.2 hl, rfl⟩
    exact ⟨x, hx, starStates_eq_of_realizes hr⟩
  let Ψ : Set {q // q ≠ z} ⊕ Set {q // q ≠ z ∧ q ≠ l} → Language α
    | .inl T => starQuot (hn := hn) (a := a) (insert z (Subtype.val '' T))
    | .inr T => if T = ∅ then (dfa n hn a).accepts∗
        else starQuot (hn := hn) (a := a) (Subtype.val '' T)
  have hgoodl : ∀ T : Set {q // q ≠ z}, Good (insert z (Subtype.val '' T)) :=
    fun T => ⟨⟨z, Set.mem_insert _ _⟩, fun _ => Set.mem_insert _ _⟩
  have hgoodr : ∀ T : Set {q // q ≠ z ∧ q ≠ l}, T ≠ ∅ → Good (Subtype.val '' T) := by
    intro T hT
    obtain ⟨q, hq⟩ := Set.ne_empty_iff_nonempty.mp hT
    exact ⟨⟨q.val, q, hq, rfl⟩, by rintro ⟨q, -, hq⟩; exact absurd hq q.property.2⟩
  have hex : ∀ i, ∃ x, ((dfa n hn a).accepts∗).leftQuotient x = Ψ i := by
    rintro (T | T)
    · obtain ⟨x, hx, hxP⟩ := reach (hgoodl T)
      exact ⟨x, by rw [leftQuotient_kstar_eq_starQuot hx, hxP]⟩
    · by_cases hT : T = ∅
      · exact ⟨[], by simp [Ψ, hT]⟩
      · obtain ⟨x, hx, hxP⟩ := reach (hgoodr T hT)
        exact ⟨x, by simp only [Ψ, hT, ↓reduceIte]; rw [leftQuotient_kstar_eq_starQuot hx, hxP]⟩
  have hinj : Function.Injective Ψ := by
    have hval : ∀ {p : Fin n → Prop} {T T' : Set {q // p q}},
        Subtype.val '' T = Subtype.val '' T' → T = T' :=
      fun h => Set.image_injective.mpr Subtype.val_injective h
    have hzT : ∀ T : Set {q // q ≠ z}, z ∉ Subtype.val '' T := by
      rintro T ⟨q, -, hq⟩
      exact q.property hq
    have hzT' : ∀ T : Set {q // q ≠ z ∧ q ≠ l}, z ∉ Subtype.val '' T := by
      rintro T ⟨q, -, hq⟩
      exact q.property.1 hq
    rintro (T | T) (T' | T') h
    · have := eq_of_starQuot_eq (hgood (hgoodl T)) (hgood (hgoodl T')) h
      have hTT : Subtype.val '' T = Subtype.val '' T' := by
        ext q
        by_cases hq : q = z
        · subst hq
          exact iff_of_false (hzT T) (hzT T')
        · simpa only [Set.mem_insert_iff, hq, false_or] using Set.ext_iff.mp this q
      rw [hval hTT]
    · by_cases hT' : T' = ∅
      · simp only [Ψ, hT', ↓reduceIte] at h
        exact absurd h.symm (kstar_ne_starQuot h3)
      · simp only [Ψ, hT', ↓reduceIte] at h
        have := eq_of_starQuot_eq (hgood (hgoodl T)) (hgood (hgoodr T' hT')) h
        exact absurd (this ▸ Set.mem_insert z _) (hzT' T')
    · by_cases hT : T = ∅
      · simp only [Ψ, hT, ↓reduceIte] at h
        exact absurd h (kstar_ne_starQuot h3)
      · simp only [Ψ, hT, ↓reduceIte] at h
        have := eq_of_starQuot_eq (hgood (hgoodr T hT)) (hgood (hgoodl T')) h
        exact absurd (this.symm ▸ Set.mem_insert z _) (hzT' T)
    · by_cases hT : T = ∅ <;> by_cases hT' : T' = ∅
      · rw [hT, hT']
      · simp only [Ψ, hT, hT', ↓reduceIte] at h
        exact absurd h (kstar_ne_starQuot h3)
      · simp only [Ψ, hT, hT', ↓reduceIte] at h
        exact absurd h.symm (kstar_ne_starQuot h3)
      · simp only [Ψ, hT, hT', ↓reduceIte] at h
        rw [hval (eq_of_starQuot_eq (hgood (hgoodr T hT)) (hgood (hgoodr T' hT')) h)]
  have := le_stateComplexity_of_injective (L := (dfa n hn a).accepts∗)
    (fun i => Classical.choose (hex i)) fun i j h => hinj (by
      simpa only [Function.comp_apply, Classical.choose_spec (hex i),
        Classical.choose_spec (hex j)] using h)
  have hcard : ENat.card (Set {q // q ≠ z} ⊕ Set {q // q ≠ z ∧ q ≠ l}) =
      2 ^ (n - 1) + 2 ^ (n - 2) := by
    have h := card_set_sum z ({l} : Set (Fin n))
    rwa [Set.sdiff_singleton_eq_self hzl, Set.ncard_singleton, Fintype.card_fin, Nat.sub_sub] at h
  rwa [hcard] at this

end DFA.StarWitness

namespace Language

variable {α : Type u}

section TwoStates

variable [DecidableEq α]

/-- Yu's witness for `n = 2` [Yu1997, §5.1.2, proof of Theorem 5.5]: the words with an odd number
of `a`s. -/
private def oddCount (a : α) : Language α :=
  {w | w.count a % 2 = 1}

private theorem mem_leftQuotient_oddCount {a : α} {x y : List α} :
    y ∈ (oddCount a).leftQuotient x ↔ (x.count a + y.count a) % 2 = 1 := by
  change (x ++ y).count a % 2 = 1 ↔ _
  rw [List.count_append]

private theorem singleton_notMem_kstar_oddCount {a b : α} (hab : a ≠ b) :
    [b] ∉ (oddCount a)∗ := by
  intro h
  obtain ⟨S, hS, hSL⟩ := mem_kstar_iff_exists_nonempty.mp h
  rcases S with _ | ⟨w, S⟩
  · simp at hS
  · rw [List.flatten_cons, eq_comm, List.append_eq_singleton_iff] at hS
    have hw := hSL w List.mem_cons_self
    rcases hS with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hw.2 rfl
    · have : ([b] : List α).count a % 2 = 1 := hw.1
      simp [hab.symm] at this

private theorem stateComplexity_oddCount (a : α) : (oddCount a).stateComplexity = 2 := by
  have hmem : ∀ (k : ℕ) (y : List α), y ∈ (oddCount a).leftQuotient (List.replicate k a) ↔
      (k + y.count a) % 2 = 1 := fun k y => by
    rw [mem_leftQuotient_oddCount, List.count_replicate_self]
  refine le_antisymm ?_ ?_
  · have := stateComplexity_le_of_forall_exists (L := oddCount a)
      (fun i : Fin 2 => (oddCount a).leftQuotient (List.replicate i a)) fun x =>
        ⟨⟨x.count a % 2, Nat.mod_lt _ two_pos⟩, by
          ext y
          rw [mem_leftQuotient_oddCount, hmem, Fin.val_mk]
          omega⟩
    simpa using this
  · have := le_stateComplexity_of_injective (L := oddCount a)
      (fun i : Fin 2 => List.replicate i a) fun i j h => by
        have h := congrArg (fun L : Language α => [] ∈ L) h
        simp only [Function.comp_apply, eq_iff_iff, hmem, List.count_nil, add_zero] at h
        have := i.isLt
        have := j.isLt
        ext
        omega
    simpa using this

private theorem stateComplexity_kstar_oddCount {a b : α} (hab : a ≠ b) :
    ((oddCount a)∗).stateComplexity = 3 := by
  have hup := stateComplexity_kstar_le (stateComplexity_oddCount a).le le_rfl
  refine le_antisymm (hup.trans (by norm_num)) ?_
  have hb := singleton_notMem_kstar_oddCount hab
  have ha : [a] ∈ (oddCount a)∗ := mem_kstar_of_mem (by
    change List.count a [a] % 2 = 1
    simp)
  have hab' : [a, b] ∈ (oddCount a)∗ := mem_kstar_of_mem (by
    change List.count a [a, b] % 2 = 1
    simp [hab.symm])
  have hnil := nil_mem_kstar (oddCount a)
  let f : Fin 3 → List α := fun i => if i.val = 0 then [] else if i.val = 1 then [b] else [a]
  have := le_stateComplexity_of_injective (L := (oddCount a)∗) f fun i j h => by
    have h0 := congrArg (fun L : Language α => [] ∈ L) h
    have h1 := congrArg (fun L : Language α => [b] ∈ L) h
    simp only [Function.comp_apply, eq_iff_iff, mem_leftQuotient, List.append_nil] at h0 h1
    clear h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  simpa using this

end TwoStates

/-- **Tightness of the star bound** [Yu1997, §5.1.2, Theorem 5.5]: over any alphabet with two
distinct letters, for every `n ≥ 2` there is a language of state complexity `n` whose star has
state complexity exactly `2^(n-1) + 2^(n-2)`. -/
theorem exists_stateComplexity_kstar_eq {a b : α} (hab : a ≠ b) {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : Language α, L.stateComplexity = n ∧
      (L∗).stateComplexity = 2 ^ (n - 1) + 2 ^ (n - 2) := by
  classical
  rcases Nat.lt_or_ge n 3 with h | h3
  · obtain rfl : n = 2 := by omega
    exact ⟨oddCount a, stateComplexity_oddCount a, by
      rw [stateComplexity_kstar_oddCount hab]; rfl⟩
  · exact ⟨(DFA.StarWitness.dfa n (by omega) a).accepts, DFA.StarWitness.stateComplexity_dfa,
      DFA.StarWitness.stateComplexity_kstar_dfa h3 hab.symm⟩

end Language
