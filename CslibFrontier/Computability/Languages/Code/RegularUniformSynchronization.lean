/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularDecision
public import CslibFrontier.Computability.Languages.Code.Synchronization
public import CslibFrontier.Foundations.Computability.DFAStar
public import CslibFrontier.Foundations.Computability.DFAMarkedCycle
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset

/-!
# Deciding uniformly synchronous codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
class `L_unif-synch` of uniformly synchronous codes as decidable for regular languages, citing
[73]. A code `K` is uniformly synchronous (Definition 4.2, p. 535, for the noiseless channel and
η = *) if for some `n`, whenever a product `w` of `n` codewords occurs in a message `u w v ∈ K*`,
also `u w ∈ K*` and `w v ∈ K*` (`IsUniformlySynchronous`). For finite codes this is the circular
code property (Corollary 6.1); this module decides it for every finite DFA
(`decidableUniformlySynchronousCodeAccepts`).

A failure of delay `n` is guessed as the word `u w v` with each letter labelled by its region
(`0` for `u`, `1` for `w`, `2` for `v`) and the letters of `w` carrying the marks of a
factorization of `w` into codewords. The automaton `syncFailDFA M left` checks that the labelled
word is in `M.accepts∗` (with `Cslib.ForMathlib.DFA.starDFA`), that the regions are in order,
that the marks of region `1` give a factorization over `M.accepts`, and that `u w ∉ M.accepts∗`
(if `left`) or `w v ∉ M.accepts∗` (otherwise). So delay `n` fails iff one of the two automata
accepts a word with `n` marks in region `1` (`not_isUniformlySynchronous_accepts_iff`). Since a
delay `n` is also a delay for every `n' ≥ n`, some delay exists iff the numbers of marks in
these automata are bounded, that is iff neither has a marked cycle
(`exists_isUniformlySynchronous_accepts_iff`, via
`Cslib.ForMathlib.DFA.exists_forall_countP_le_iff`).

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet. The table cites [73] and gives no procedure; the procedure
here is original.

## Main definitions

* `Cslib.Language.syncFailDFA`: the automaton of failures of uniform synchronization.
* `Cslib.Language.syncMark`: the marks counted in its words.
* `Cslib.Language.decidableUniformlySynchronousCodeAccepts`: the decision procedure for
  `L_unif-synch`.

## Main results

* `Cslib.Language.not_isUniformlySynchronous_accepts_iff`: the automaton characterization of a
  fixed delay.
* `Cslib.Language.exists_isUniformlySynchronous_accepts_iff`: the marked-cycle criterion.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Cslib.ForMathlib.DFA
open scoped Computability

universe u v

variable {α : Type u} {σ : Type v}

/-! ### Auxiliary automata -/

/-- The automaton checking that a word over `Fin 3` is ascending; `none` is dead. -/
private def regionDFA : DFA (Fin 3) (ULift.{v} (Option (Fin 3))) where
  step o r := ⟨o.down.bind fun i => if i ≤ r then some r else none⟩
  start := ⟨some 0⟩
  accept := {o | o.down.isSome}

private theorem regionDFA_evalFrom_none (l : List (Fin 3)) :
    regionDFA.{v}.evalFrom ⟨none⟩ l = ⟨none⟩ := by
  induction l with
  | nil => rfl
  | cons r l ih => exact ih

private theorem isSome_regionDFA_of_pairwise {i : Fin 3} {l : List (Fin 3)}
    (hi : ∀ r ∈ l, i ≤ r) (hl : l.Pairwise (· ≤ ·)) :
    (regionDFA.{v}.evalFrom ⟨some i⟩ l).down.isSome := by
  induction l generalizing i with
  | nil => rfl
  | cons r l ih =>
    rw [List.pairwise_cons] at hl
    rw [DFA.evalFrom_cons]
    change (regionDFA.evalFrom ⟨if i ≤ r then some r else none⟩ l).down.isSome
    rw [ite_eq_left (hi r (by simp))]
    exact ih hl.1 hl.2

/-- A word whose regions are ascending is the concatenation of its three regions. -/
private theorem eq_filter_of_regionDFA {β : Type*} (g : β → Fin 3) {i : Fin 3} {z : List β}
    (h : (regionDFA.{v}.evalFrom ⟨some i⟩ (z.map g)).down.isSome) :
    (∀ x ∈ z, i ≤ g x) ∧ z = z.filter (fun x => g x = 0) ++ z.filter (fun x => g x = 1) ++
      z.filter (fun x => g x = 2) := by
  induction z generalizing i with
  | nil => simp
  | cons x z ih =>
    rw [List.map_cons, DFA.evalFrom_cons] at h
    change (regionDFA.evalFrom ⟨if i ≤ g x then some (g x) else none⟩ _).down.isSome at h
    by_cases hix : i ≤ g x
    · rw [ite_eq_left hix] at h
      obtain ⟨hz, hdec⟩ := ih h
      refine ⟨fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hix
        · exact hix.trans (hz y hy)
      · have h0 : ∀ y ∈ z, g x ≠ 0 → g y ≠ 0 := fun y hy hx h0 =>
          hx (le_antisymm (h0 ▸ hz y hy) (Fin.zero_le _))
        have h1 : ∀ y ∈ z, g x = 2 → g y ≠ 1 := fun y hy hx h1 => by
          have := hz y hy
          rw [hx, h1] at this
          exact absurd this (by decide)
        have e0 : g x ≠ 0 → z.filter (fun y => g y = 0) = [] := fun hx =>
          List.filter_eq_nil_iff.mpr fun y hy => by simpa using h0 y hy hx
        conv_lhs => rw [hdec]
        match hgx : g x with
        | 0 => simp [hgx]
        | 1 => simp [hgx, e0 (by simp [hgx])]
        | 2 =>
          have e1 : z.filter (fun y => g y = 1) = [] :=
            List.filter_eq_nil_iff.mpr fun y hy => by simpa using h1 y hy hgx
          simp [hgx, e0 (by simp [hgx]), e1]
    · rw [ite_eq_right hix, regionDFA_evalFrom_none] at h
      exact absurd h (by simp)

/-- The automaton running `D` only on the letters satisfying `p`, mapped by `g`. -/
private def onlyDFA {β γ : Type*} {Q : Type*} (D : DFA γ Q) (p : β → Bool) (g : β → γ) :
    DFA β Q where
  step s x := if p x then D.step s (g x) else s
  start := D.start
  accept := D.accept

private theorem mem_accepts_onlyDFA {β γ : Type*} {Q : Type*} (D : DFA γ Q) (p : β → Bool)
    (g : β → γ) {z : List β} : z ∈ (onlyDFA D p g).accepts ↔ (z.filter p).map g ∈ D.accepts := by
  suffices h : ∀ s, (onlyDFA D p g).evalFrom s z = D.evalFrom s ((z.filter p).map g) from
    by rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval, h]; rfl
  induction z with
  | nil => intro s; rfl
  | cons x z ih =>
    intro s
    rw [DFA.evalFrom_cons, ih, List.filter_cons]
    by_cases hx : p x
    · simp [onlyDFA, hx]
    · simp [onlyDFA, hx]

/-! ### The automaton of failures -/

/-- The letter of a labelled letter. -/
private def letterOf : α × Fin 3 × Bool → α := fun (a, _, _) => a

/-- The region of a labelled letter. -/
private def regionOf : α × Fin 3 × Bool → Fin 3 := fun (_, r, _) => r

/-- The letter and the mark of a labelled letter. -/
private def markedOf : α × Fin 3 × Bool → α × Bool := fun (a, _, m) => (a, m)

/-- The letters checked against `M.accepts∗` on the given side: regions `0` and `1` if `left`,
regions `1` and `2` otherwise. -/
private def onSide (left : Bool) : α × Fin 3 × Bool → Bool :=
  fun (_, r, _) => decide (if left then r ≠ 2 else r ≠ 0)

/-- A mark of a labelled letter counts if the letter is in region `1`. -/
@[expose] def syncMark : α × Fin 3 × Bool → Bool := fun (_, r, m) => decide (r = 1) && m

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)] [DecidableEq σ]

/-- The automaton of failures of uniform synchronization: a labelled word `u w v` in
`M.accepts∗` with ascending regions, whose region-`1` marks factorize `w` over `M.accepts`, and
with `u w ∉ M.accepts∗` (if `left`) or `w v ∉ M.accepts∗` (otherwise). -/
def syncFailDFA (left : Bool) : DFA (α × Fin 3 × Bool)
    (Option (Finset σ) × ULift.{v} (Option (Fin 3)) × Option (Option σ) × Option (Finset σ)) :=
  ((starDFA M).comap letterOf).inter ((regionDFA.comap regionOf).inter
    ((onlyDFA (pairDFA.cutDFA M) (fun x => regionOf x = 1) markedOf).inter
      (onlyDFA (starDFA M) (onSide left) letterOf)ᶜ))

/-- Acceptance in `syncFailDFA M left` is decidable. -/
instance instDecidableMemAcceptSyncFailDFA (left : Bool) :
    DecidablePred (· ∈ (syncFailDFA M left).accept) := fun (a, b, c, d) =>
  haveI : DecidablePred (· ∈ (starDFA M).accept) := instDecidableMemAcceptStarDFA M
  inferInstanceAs (Decidable (a ∈ (starDFA M).accept ∧ b.down.isSome ∧ c = some none ∧
    d ∉ (starDFA M).accept))

private theorem mem_accepts_syncFailDFA (left : Bool) {z : List (α × Fin 3 × Bool)} :
    z ∈ (syncFailDFA M left).accepts ↔ z.map letterOf ∈ M.accepts∗ ∧
      (regionDFA.{v}.evalFrom ⟨some 0⟩ (z.map regionOf)).down.isSome ∧
      (z.filter fun x => regionOf x = 1).map markedOf ∈ (pairDFA.cutDFA M).accepts ∧
      (z.filter (onSide left)).map letterOf ∉ M.accepts∗ := by
  rw [syncFailDFA, DFA.accepts_inter, Language.mem_inf, DFA.accepts_inter, Language.mem_inf,
    DFA.accepts_inter, Language.mem_inf, DFA.accepts_compl, DFA.accepts_comap,
    DFA.accepts_comap, mem_accepts_onlyDFA]
  exact and_congr (mem_accepts_starDFA M (x := z.map letterOf)) (and_congr Iff.rfl
    (and_congr Iff.rfl (not_congr ((mem_accepts_onlyDFA _ _ _).trans (mem_accepts_starDFA M)))))

/-- The labelled word of `u`, a factorization `L` and `v`. -/
private def labelled (u : List α) (L : List (List α)) (v : List α) : List (α × Fin 3 × Bool) :=
  u.map (fun a => (a, 0, false)) ++ (encodeCuts L).map (fun x => (x.1, 1, x.2)) ++
    v.map (fun a => (a, 2, false))

private theorem labelled_facts (u v : List α) (L : List (List α)) :
    (labelled u L v).map letterOf = u ++ L.flatten ++ v ∧
    ((labelled u L v).filter fun x => regionOf x = 1).map markedOf = encodeCuts L ∧
    ((labelled u L v).filter (onSide true)).map letterOf = u ++ L.flatten ∧
    ((labelled u L v).filter (onSide false)).map letterOf = L.flatten ++ v ∧
    (labelled u L v).countP syncMark = (encodeCuts L).countP (·.2) := by
  simp [labelled, letterOf, regionOf, markedOf, onSide, syncMark, List.filter_append,
    List.filter_map, Function.comp_def, List.countP_append, List.countP_map,
    ← map_fst_encodeCuts]

private theorem regionDFA_labelled (u v : List α) (L : List (List α)) :
    (regionDFA.{v}.evalFrom ⟨some 0⟩ ((labelled u L v).map regionOf)).down.isSome := by
  refine isSome_regionDFA_of_pairwise (fun r _ => Fin.zero_le r) ?_
  simp only [labelled, regionOf, List.map_append, List.map_map, Function.comp_def,
    List.pairwise_append, List.pairwise_map, List.mem_map]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact List.pairwise_of_forall fun _ _ => le_rfl
    | (intro a ha b hb; aesop)

/-- **Failures of a fixed delay, recognized by automata.** For `M.accepts` without the empty
word, delay `n` fails exactly when one of the automata `syncFailDFA M left` accepts a word with
`n` marks in region `1`. -/
theorem not_isUniformlySynchronous_accepts_iff (hst : M.start ∉ M.accept) (n : ℕ) :
    ¬IsUniformlySynchronous M.accepts n ↔
      ∃ left, ∃ z ∈ (syncFailDFA M left).accepts, z.countP syncMark = n := by
  have hnil : ∀ x ∈ M.accepts, x ≠ [] := fun x hx h0 => hst (by subst h0; exact hx)
  constructor
  · intro h
    simp only [IsUniformlySynchronous, not_forall, not_and_or] at h
    obtain ⟨L, hlen, hLK, u, v, huwv, hfail⟩ := h
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := labelled_facts u v L
    have hL : ∀ y ∈ L, y ∈ M.accepts ∧ y ≠ [] := fun y hy => ⟨hLK y hy, hnil y (hLK y hy)⟩
    obtain ⟨left, hleft⟩ : ∃ left,
        ((labelled u L v).filter (onSide left)).map letterOf ∉ M.accepts∗ := by
      rcases hfail with hf | hf
      · exact ⟨true, by rwa [h₃]⟩
      · exact ⟨false, by rwa [h₄]⟩
    refine ⟨left, labelled u L v, (mem_accepts_syncFailDFA M _).mpr ⟨h₁ ▸ huwv,
      regionDFA_labelled u v L, h₂ ▸ (mem_accepts_cutDFA M).mpr ⟨L, hL, rfl⟩, hleft⟩, ?_⟩
    rw [h₅, countP_snd_encodeCuts fun y hy => (hL y hy).2, hlen]
  · rintro ⟨left, z, hz, hcount⟩ hsync
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_accepts_syncFailDFA M left).mp hz
    obtain ⟨-, hdec⟩ := eq_filter_of_regionDFA regionOf h₂
    obtain ⟨L, hL, hE⟩ := (mem_accepts_cutDFA M).mp h₃
    have hw : L.flatten = (z.filter fun x => regionOf x = 1).map letterOf := by
      rw [← map_fst_encodeCuts, hE, List.map_map]
      exact List.map_congr_left fun x _ => by obtain ⟨a, r, m⟩ := x; rfl
    have hlen : L.length = n := by
      rw [← hcount, ← countP_snd_encodeCuts fun y hy => (hL y hy).2, hE, List.countP_map,
        List.countP_filter]
      exact List.countP_congr fun x _ => by
        obtain ⟨a, r, m⟩ := x
        cases m
        · simp [markedOf, regionOf, syncMark]
        · simp only [markedOf, regionOf, syncMark, Function.comp_apply, Bool.and_true,
            Bool.true_and]
          exact Iff.rfl
    have hfi : ∀ i : Fin 3, (z.filter fun x => regionOf x = i).filter (onSide left) =
        if (if left then i ≠ 2 else i ≠ 0) then z.filter fun x => regionOf x = i else [] := by
      intro i
      by_cases hc : (if left then i ≠ 2 else i ≠ 0 : Prop)
      · rw [ite_eq_left hc]
        refine List.filter_eq_self.mpr fun x hx => ?_
        obtain ⟨a, r, m⟩ := x
        obtain rfl : r = i := of_decide_eq_true (List.mem_filter.mp hx).2
        exact decide_eq_true hc
      · rw [ite_eq_right hc]
        refine List.filter_eq_nil_iff.mpr fun x hx h => ?_
        obtain ⟨a, r, m⟩ := x
        obtain rfl : r = i := of_decide_eq_true (List.mem_filter.mp hx).2
        exact hc (of_decide_eq_true h)
    have hz : z.map letterOf = (z.filter fun x => regionOf x = 0).map letterOf ++ L.flatten ++
        (z.filter fun x => regionOf x = 2).map letterOf := by
      conv_lhs => rw [hdec]
      rw [hw, List.map_append, List.map_append]
    obtain ⟨hl, hr⟩ := hsync L hlen (fun y hy => (hL y hy).1) _ _ (hz ▸ h₁)
    refine h₄ ?_
    rw [hdec, List.filter_append, List.filter_append, hfi 0, hfi 1, hfi 2]
    rw [hw] at hl hr
    cases left
    · simpa using hr
    · simpa using hl

/-- **The marked-cycle criterion.** For `M.accepts` without the empty word, `M.accepts` is
uniformly synchronous for some delay iff neither automaton `syncFailDFA M left` has a reachable,
co-accessible state on a cycle reading a mark in region `1`. -/
theorem exists_isUniformlySynchronous_accepts_iff [Finite σ] (hst : M.start ∉ M.accept) :
    (∃ n, IsUniformlySynchronous M.accepts n) ↔
      ∀ left, ¬HasMarkedCycle (syncFailDFA M left) syncMark := by
  have := Fintype.ofFinite σ
  constructor
  · rintro ⟨n, hn⟩ left
    refine (exists_forall_countP_le_iff _ _).mp ⟨n, fun z hz => ?_⟩
    by_contra hlt
    exact (not_isUniformlySynchronous_accepts_iff M hst _).mpr ⟨left, z, hz, rfl⟩
      (hn.mono (by omega))
  · intro h
    obtain ⟨N₁, h₁⟩ := (exists_forall_countP_le_iff _ _).mpr (h true)
    obtain ⟨N₂, h₂⟩ := (exists_forall_countP_le_iff _ _).mpr (h false)
    refine ⟨N₁ + N₂ + 1, ?_⟩
    by_contra hn
    obtain ⟨left, z, hz, hc⟩ := (not_isUniformlySynchronous_accepts_iff M hst _).mp hn
    cases left
    · have := h₂ z hz
      omega
    · have := h₁ z hz
      omega

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_unif-synch`.** Whether the language of a
finite DFA over a finite alphabet is a uniformly synchronous code (Definition 4.2 for the
noiseless channel and η = *) is decidable. The procedure is original; the table cites [73] and
gives no procedure. -/
def decidableUniformlySynchronousCodeAccepts [Fintype α] [Fintype σ] :
    Decidable (IsUniquelyDecodable (M.accepts : Set (List α)) ∧
      ∃ n, IsUniformlySynchronous M.accepts n) :=
  if hK : IsUniquelyDecodable (M.accepts : Set (List α)) then
    haveI (left : Bool) : Decidable (HasMarkedCycle (syncFailDFA M left) syncMark) :=
      instDecidableHasMarkedCycle _ _
    decidable_of_iff (∀ left, ¬HasMarkedCycle (syncFailDFA M left) syncMark) (by
      rw [and_iff_right hK, exists_isUniformlySynchronous_accepts_iff M hK.epsilon_notMem])
  else isFalse fun h => hK h.1

end Cslib.Language
