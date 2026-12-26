/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions

public import Mathlib.SetTheory.Cardinal.Finite

import Cslib.Computability.Languages.RegularExpressions
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Extended finite automata and state elimination

Yu [Yu1997, §3.3] converts a finite automaton into a regular expression with *extended finite
automata* (EFA), whose transitions are labelled by regular expressions (Definition 3.1, p. 75).
A word is accepted if it splits as `w₁ ⋯ wₙ` along a state sequence `s = q₀, …, qₙ ∈ F` with
`wᵢ ∈ L(δ(qᵢ₋₁, qᵢ))`. The pivotal step eliminates a state `q` that is neither the starting state
nor final, relabelling `δ'(p, r) = e_pr + e_pq e_qq* e_qr` on `Q - {q}`. The complete algorithm
(pp. 75–77) first adds a new starting state `s'` and a new final state `f'` (step (1)), then
eliminates states until only `s'` and `f'` remain (step (3)) and returns `e_s'f' e_f'f'*`
(step (2)). Every DFA is an EFA (p. 77), so this re-proves the automaton-to-expression direction
of Kleene's theorem.

## Main definitions

* `Cslib.Automata.ExtendedFA`: an EFA, with `ExtendedFA.Run` and `ExtendedFA.language`.
* `Cslib.Automata.ExtendedFA.eliminate`: the elimination of one state.
* `Cslib.Automata.ExtendedFA.normalize`: step (1), adding a new starting and a new final state.
* `Cslib.Automata.ExtendedFA.toRegex`: the regular expression produced by state elimination.
* `Cslib.Automata.ExtendedFA.ofDFA`: a DFA as an EFA.

## Main results

* `Cslib.Automata.ExtendedFA.language_eliminate`: eliminating a non-starting, non-final state
  preserves the language [Yu1997, p. 75].
* `Cslib.Automata.ExtendedFA.matches'_toRegex`: the state-elimination algorithm returns a regular
  expression for the language of a finite EFA [Yu1997, pp. 75–77].
* `Cslib.Automata.ExtendedFA.matches'_toRegex_ofDFA`: applied to a DFA, it returns a regular
  expression for the language of the DFA [Yu1997, p. 77].

## Implementation notes

Step (1) adds `s'` and `f'` unconditionally; the source adds `s'` only if `s` is final or has an
incoming transition, and `f'` only if `|F| > 1`. The unconditional version also covers `F = ∅`,
where the printed step (1)(b) adds no final state. The order in which states are eliminated is
chosen noncomputably; the chapter leaves it arbitrary.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §3.3][Yu1997]
-/

public section

universe u v

namespace Cslib.Automata

/-- An extended finite automaton (EFA) [Yu1997, Definition 3.1]: the transition from `p` to `q`
is labelled by the regular expression `label p q`. The chapter's state set is finite; theorems
that need this assume `[Finite State]`. -/
structure ExtendedFA (State : Type u) (Symbol : Type v) where
  /-- The labelling function `δ : Q × Q → R_Σ`; a transition that is not explicitly defined is
  labelled `0`, the expression denoting `∅`. -/
  label : State → State → RegularExpression Symbol
  /-- The starting state `s`. -/
  start : State
  /-- The set `F` of final states. -/
  accept : Set State

namespace ExtendedFA

open RegularExpression
open scoped Computability

variable {State : Type u} {Symbol : Type v} (A : ExtendedFA State Symbol)

/-- `A.Run p w r`: `w = w₁ ⋯ wₙ` and there are states `p = q₀, q₁, …, qₙ = r` with
`wᵢ ∈ L(δ(qᵢ₋₁, qᵢ))` [Yu1997, p. 75]. -/
inductive Run : State → List Symbol → State → Prop
  /-- The empty state sequence reads the empty word. -/
  | nil (p : State) : Run p [] p
  /-- A transition from `p` to `q` reading `u ∈ L(δ(p, q))`, followed by a run from `q`. -/
  | cons {p q r : State} {u v : List Symbol} :
      u ∈ (A.label p q).matches' → Run q v r → Run p (u ++ v) r

/-- The language accepted by an EFA [Yu1997, p. 75]. -/
@[expose] def language : Language Symbol := {w | ∃ f ∈ A.accept, A.Run A.start w f}

variable {A}

/-- Runs compose. -/
theorem Run.trans {p q r : State} {u v : List Symbol} (h₁ : A.Run p u q) (h₂ : A.Run q v r) :
    A.Run p (u ++ v) r := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hu _ ih => simpa only [List.append_assoc] using Run.cons hu (ih h₂)

/-- A word of `L(δ(q, q))*` loops at `q` before a run from `q`. -/
theorem Run.kstar {q r : State} {u v : List Symbol} (hu : u ∈ (A.label q q).matches'∗)
    (hv : A.Run q v r) : A.Run q (u ++ v) r := by
  obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.mp hu
  clear hu
  induction l with
  | nil => simpa using hv
  | cons x l ih =>
    simpa only [List.flatten_cons, List.append_assoc] using
      Run.cons (hl x (by simp)) (ih fun y hy ↦ hl y (by simp [hy]))

variable (A)

/-- The elimination of a state `q ≠ s` [Yu1997, p. 75]: the EFA on `Q - {q}` with labels
`δ'(p, r) = e_pr + e_pq e_qq* e_qr` and the same starting and final states. -/
@[expose] def eliminate (q : State) (hq : q ≠ A.start) : ExtendedFA {p // p ≠ q} Symbol where
  label p r := A.label p r + A.label p q * (A.label q q).star * A.label q r
  start := ⟨A.start, hq.symm⟩
  accept := {p | p.val ∈ A.accept}

theorem mem_label_eliminate {q : State} {hq : q ≠ A.start} {p r : {p // p ≠ q}}
    {u : List Symbol} :
    u ∈ ((A.eliminate q hq).label p r).matches' ↔ u ∈ (A.label p r).matches' ∨
      ∃ a ∈ (A.label p q).matches', ∃ b ∈ (A.label q q).matches'∗,
        ∃ c ∈ (A.label q r).matches', a ++ b ++ c = u := by
  simp only [eliminate, matches'_add, matches'_mul, matches'_star, Language.mem_add,
    Language.mem_mul]
  constructor
  · rintro (h | ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩)
    · exact .inl h
    · exact .inr ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro (h | ⟨a, ha, b, hb, c, hc, rfl⟩)
    · exact .inl h
    · exact .inr ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩

variable {A}

theorem Run.of_eliminate {q : State} {hq : q ≠ A.start} {p r : {p // p ≠ q}} {w : List Symbol}
    (h : (A.eliminate q hq).Run p w r) : A.Run p w r := by
  induction h with
  | nil => exact .nil _
  | cons hu _ ih =>
    rcases A.mem_label_eliminate.mp hu with hu | ⟨a, ha, b, hb, c, hc, rfl⟩
    · exact .cons hu ih
    · simpa only [List.append_assoc] using Run.cons ha (Run.kstar hb (.cons hc ih))

/-- A run of `A` ending outside `q` gives a run of the eliminated EFA if it starts outside `q`,
and otherwise splits as a loop at `q`, one transition out of `q`, and such a run. -/
theorem Run.eliminate {q : State} (hq : q ≠ A.start) {x r : State} {w : List Symbol}
    (h : A.Run x w r) (hr : r ≠ q) :
    (∀ hx : x ≠ q, (A.eliminate q hq).Run ⟨x, hx⟩ w ⟨r, hr⟩) ∧
      (x = q → ∃ b ∈ (A.label q q).matches'∗, ∃ t : {p // p ≠ q}, ∃ c ∈ (A.label q t).matches',
        ∃ v, (A.eliminate q hq).Run t v ⟨r, hr⟩ ∧ w = b ++ c ++ v) := by
  induction h with
  | nil p => exact ⟨fun _ ↦ .nil _, fun hp ↦ absurd hp hr⟩
  | @cons p t r u v hu _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih hr
    by_cases ht : t = q
    · subst ht
      obtain ⟨b, hb, t', c, hc, v', hv', rfl⟩ := ih₂ rfl
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · have hl : u ++ b ++ c ∈ ((A.eliminate t hq).label ⟨p, hp⟩ t').matches' :=
          A.mem_label_eliminate.mpr (.inr ⟨u, hu, b, hb, c, hc, rfl⟩)
        simpa only [List.append_assoc] using Run.cons hl hv'
      · subst hp
        have hub : u ++ b ∈ (A.label p p).matches'∗ := by
          rw [← Language.one_add_self_mul_kstar_eq_kstar]
          exact (Language.mem_add _ _ _).mpr (.inr (Language.mem_mul.mpr ⟨u, hu, b, hb, rfl⟩))
        exact ⟨u ++ b, hub, t', c, hc, v', hv', by simp⟩
    · refine ⟨fun hp ↦ .cons (A.mem_label_eliminate.mpr (.inl hu)) (ih₁ ht), fun hp ↦ ?_⟩
      subst hp
      exact ⟨[], Language.nil_mem_kstar _, ⟨t, ht⟩, u, hu, v, ih₁ ht, by simp⟩

variable (A)

/-- The pivotal step of state elimination [Yu1997, p. 75]: eliminating a state that is neither
the starting state nor final preserves the language. -/
theorem language_eliminate (q : State) (hq : q ≠ A.start) (hF : q ∉ A.accept) :
    (A.eliminate q hq).language = A.language := by
  ext w
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, h.of_eliminate⟩
  · rintro ⟨f, hf, h⟩
    have hfq : f ≠ q := fun e ↦ hF (e ▸ hf)
    exact ⟨⟨f, hfq⟩, hf, (h.eliminate hq hfq).1 hq.symm⟩

/-- Step (2) [Yu1997, p. 75]: if every state is the starting state `s` or the unique final state
`f ≠ s`, and `s` has no incoming transitions, then the language is denoted by `e_sf e_ff*`. -/
theorem language_eq_of_forall_eq_start_or {f : State} (hf : f ≠ A.start)
    (hacc : ∀ p, p ∈ A.accept ↔ p = f) (hin : ∀ p, (A.label p A.start).matches' = 0)
    (htwo : ∀ p, p = A.start ∨ p = f) :
    A.language = (A.label A.start f * (A.label f f).star).matches' := by
  have key : ∀ {x w y}, A.Run x w y → y = f → (x = f → w ∈ (A.label f f).matches'∗) ∧
      (x = A.start → w ∈ (A.label A.start f).matches' * (A.label f f).matches'∗) := by
    intro x w y h
    induction h with
    | nil p =>
      exact fun hp ↦ ⟨fun _ ↦ Language.nil_mem_kstar _, fun hs ↦ absurd (hp.symm.trans hs) hf⟩
    | @cons p t r u v hu _ ih =>
      intro hr
      rcases htwo t with rfl | rfl
      · exact absurd (hin p ▸ hu) (Language.notMem_zero u)
      · have hv := (ih hr).1 rfl
        refine ⟨fun hp ↦ ?_, fun hp ↦ Language.mem_mul.mpr ⟨u, hp ▸ hu, v, hv, rfl⟩⟩
        subst hp
        exact by
          rw [← Language.one_add_self_mul_kstar_eq_kstar]
          exact (Language.mem_add _ _ _).mpr (.inr (Language.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩))
  ext w
  simp only [language, hacc, exists_eq_left, matches'_mul, matches'_star]
  refine ⟨fun h ↦ (key h rfl).2 rfl, fun h ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp h
  exact .cons ha (by simpa using Run.kstar hb (.nil f))

open Classical in
/-- Steps (2)–(3) of state elimination [Yu1997, pp. 75–77] with fuel `n`, for the final state
`f`: while some state other than the starting state and `f` remains, eliminate one; otherwise
return `e_sf e_ff*`. -/
noncomputable def stateElim {Symbol : Type v} :
    ℕ → {T : Type u} → ExtendedFA T Symbol → T → RegularExpression Symbol
  | 0, _, B, f => B.label B.start f * (B.label f f).star
  | n + 1, _, B, f =>
    if h : ∃ q, q ≠ B.start ∧ q ≠ f then
      stateElim n (B.eliminate h.choose h.choose_spec.1) ⟨f, h.choose_spec.2.symm⟩
    else B.label B.start f * (B.label f f).star

/-- With at most `n + 2` states, a unique final state `f ≠ s` and no transitions into `s`,
`stateElim n` returns a regular expression for the language. -/
theorem matches'_stateElim : ∀ (n : ℕ) {T : Type u} [Finite T] (B : ExtendedFA T Symbol)
    (f : T), Nat.card T ≤ n + 2 → f ≠ B.start → (∀ p, p ∈ B.accept ↔ p = f) →
    (∀ p, (B.label p B.start).matches' = 0) → (B.stateElim n f).matches' = B.language
  | 0, T, _, B, f, hc, hf, hacc, hin => by
    refine (B.language_eq_of_forall_eq_start_or hf hacc hin fun p ↦ ?_).symm
    by_contra hp
    push Not at hp
    have hsub : Subsingleton {x // x ≠ B.start} := Finite.card_le_one_iff_subsingleton.mp
      (by have := Finite.card_subtype_lt (p := (· ≠ B.start)) (not_not.mpr rfl); omega)
    exact hp.2 (congrArg Subtype.val (hsub.elim ⟨p, hp.1⟩ ⟨f, hf⟩))
  | n + 1, T, _, B, f, hc, hf, hacc, hin => by
    rw [stateElim]
    split_ifs with h
    · obtain ⟨hqs, hqf⟩ := h.choose_spec
      rw [matches'_stateElim n _ _ ?_ ?_ ?_ ?_,
        B.language_eliminate _ _ fun hq ↦ hqf ((hacc _).mp hq)]
      · have := Finite.card_subtype_lt (p := (· ≠ h.choose)) (not_not.mpr rfl)
        omega
      · exact fun e ↦ hf (congrArg Subtype.val e)
      · exact fun p ↦ (hacc p.val).trans (by rw [Subtype.ext_iff])
      · intro p
        simp [eliminate, hin]
    · push Not at h
      refine (B.language_eq_of_forall_eq_start_or hf hacc hin fun p ↦ ?_).symm
      by_cases hp : p = B.start
      · exact .inl hp
      · exact .inr (h p hp)

/-- The states of the EFA built in step (1) [Yu1997, p. 75]: a new starting state `s'`, a new
final state `f'`, and the old states. -/
inductive NormState (State : Type u) : Type u
  /-- The new starting state `s'`. -/
  | start
  /-- The new final state `f'`. -/
  | final
  /-- An old state. -/
  | old (q : State)

open Classical in
/-- Step (1) of state elimination [Yu1997, p. 75]: a new starting state `s'` with
`δ(s', s) = λ` and a new final state `f'` with `δ(q, f') = λ` for each `q ∈ F`. -/
@[expose] noncomputable def normalize : ExtendedFA (NormState State) Symbol where
  label p r := match p, r with
    | .start, .old q => if q = A.start then 1 else 0
    | .old p, .old r => A.label p r
    | .old p, .final => if p ∈ A.accept then 1 else 0
    | _, _ => 0
  start := .start
  accept := {.final}

private theorem run_normalize_final {y : NormState State} {w : List Symbol}
    (h : A.normalize.Run .final w y) : w = [] ∧ y = .final := by
  generalize hx : NormState.final = x at h
  induction h with
  | nil => cases hx; exact ⟨rfl, rfl⟩
  | @cons p t r u v hu _ _ =>
    subst hx
    cases t <;> simp [normalize] at hu

private theorem run_normalize_old {p : State} {y : NormState State} {w : List Symbol}
    (h : A.normalize.Run (.old p) w y) :
    (∀ r, y = .old r → A.Run p w r) ∧ (y = .final → ∃ f ∈ A.accept, A.Run p w f) := by
  generalize hx : NormState.old p = x at h
  induction h generalizing p with
  | nil => subst hx; exact ⟨fun r hr ↦ by cases hr; exact .nil _, nofun⟩
  | @cons x t y u v hu hv ih =>
    subst hx
    cases t with
    | start => simp [normalize] at hu
    | final =>
      obtain ⟨rfl, rfl⟩ := run_normalize_final A hv
      by_cases hp : p ∈ A.accept
      · simp only [normalize, hp, ↓reduceIte, matches'_epsilon, Language.mem_one] at hu
        subst hu
        exact ⟨nofun, fun _ ↦ ⟨p, hp, .nil p⟩⟩
      · simp [normalize, hp] at hu
    | old q =>
      obtain ⟨ih₁, ih₂⟩ := ih rfl
      refine ⟨fun r hr ↦ .cons hu (ih₁ r hr), fun hy ↦ ?_⟩
      obtain ⟨f, hf, hrun⟩ := ih₂ hy
      exact ⟨f, hf, .cons hu hrun⟩

private theorem Run.normalize {p r : State} {w : List Symbol} (h : A.Run p w r) :
    A.normalize.Run (.old p) w (.old r) := by
  induction h with
  | nil => exact .nil _
  | @cons p q r u v hu _ ih => exact Run.cons (q := NormState.old q) hu ih

/-- Step (1) preserves the language [Yu1997, p. 75]. -/
theorem language_normalize : A.normalize.language = A.language := by
  ext w
  constructor
  · rintro ⟨_, rfl, h⟩
    cases h with
    | @cons _ t _ u v hu hv =>
      cases t with
      | old q =>
        by_cases hq : q = A.start
        · subst hq
          simp only [normalize, ↓reduceIte, matches'_epsilon, Language.mem_one] at hu
          subst hu
          exact (run_normalize_old A hv).2 rfl
        · simp [normalize, hq] at hu
      | _ => simp [normalize] at hu
  · rintro ⟨f, hf, h⟩
    have hs : ([] : List Symbol) ∈ (A.normalize.label .start (.old A.start)).matches' := by
      simp [normalize]
    have hfin : ([] : List Symbol) ∈ (A.normalize.label (.old f) .final).matches' := by
      simp [normalize, hf]
    refine ⟨.final, rfl, ?_⟩
    change A.normalize.Run .start w .final
    simpa using Run.cons hs ((Run.normalize A h).trans (Run.cons hfin (.nil _)))

/-- The regular expression produced by the state-elimination algorithm [Yu1997, pp. 75–77]:
step (1), then steps (2)–(3) eliminating all old states. -/
noncomputable def toRegex : RegularExpression Symbol :=
  A.normalize.stateElim (Nat.card State) .final

/-- `NormState State` is `Option (Option State)`. -/
private def normStateEquiv : NormState State ≃ Option (Option State) where
  toFun
    | .start => none
    | .final => some none
    | .old q => some (some q)
  invFun
    | none => .start
    | some none => .final
    | some (some q) => .old q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- The state-elimination algorithm is correct [Yu1997, pp. 75–77]: for a finite EFA, `toRegex`
denotes its language. -/
theorem matches'_toRegex [Finite State] : A.toRegex.matches' = A.language := by
  have : Finite (NormState State) := Finite.of_equiv _ normStateEquiv.symm
  rw [toRegex, matches'_stateElim, language_normalize]
  · rw [Nat.card_congr normStateEquiv, Finite.card_option, Finite.card_option]
  · exact nofun
  · exact fun _ ↦ Iff.rfl
  · intro p
    cases p <;> simp [normalize]

open Classical in
/-- Every DFA is an EFA [Yu1997, p. 77]: the label from `p` to `q` is the sum of the letters `a`
with `δ(p, a) = q`. -/
@[expose] noncomputable def ofDFA [Finite Symbol] {σ : Type u} (M : DFA Symbol σ) :
    ExtendedFA σ Symbol where
  label p q :=
    haveI := Fintype.ofFinite Symbol
    ((Finset.univ.filter fun a ↦ M.step p a = q).toList.map char).sum
  start := M.start
  accept := M.accept

theorem mem_label_ofDFA [Finite Symbol] {σ : Type u} (M : DFA Symbol σ) {p q : σ}
    {u : List Symbol} : u ∈ ((ofDFA M).label p q).matches' ↔ ∃ a, M.step p a = q ∧ u = [a] := by
  simp only [ofDFA, eq_comm, mem_sum_matches', List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and, ↓existsAndEq, and_true, matches']
  rfl

/-- The EFA of a DFA accepts the language of the DFA. -/
theorem language_ofDFA [Finite Symbol] {σ : Type u} (M : DFA Symbol σ) :
    (ofDFA M).language = M.accepts := by
  have key : ∀ {p r : σ} {w : List Symbol}, (ofDFA M).Run p w r ↔ M.evalFrom p w = r := by
    intro p r w
    constructor
    · intro h
      induction h with
      | nil => rfl
      | cons hu _ ih =>
        obtain ⟨a, rfl, rfl⟩ := (mem_label_ofDFA M).mp hu
        exact ih
    · induction w generalizing p with
      | nil => rintro rfl; exact .nil _
      | cons a w ih =>
        intro h
        exact Run.cons (u := [a]) ((mem_label_ofDFA M).mpr ⟨a, rfl, rfl⟩) (ih h)
  ext w
  simp only [language, key, DFA.mem_accepts, DFA.eval]
  exact ⟨fun ⟨_, hf, h⟩ ↦ h ▸ hf, fun h ↦ ⟨_, h, rfl⟩⟩

/-- State elimination applied to a finite DFA returns a regular expression for its language
[Yu1997, p. 77]: a state-elimination proof of the automaton-to-expression direction of
Kleene's theorem. -/
theorem matches'_toRegex_ofDFA [Finite Symbol] {σ : Type u} [Finite σ] (M : DFA Symbol σ) :
    (ofDFA M).toRegex.matches' = M.accepts := by
  rw [matches'_toRegex, language_ofDFA]

end ExtendedFA

end Cslib.Automata
