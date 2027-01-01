/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularDecision
public import CslibFrontier.Computability.Languages.Code.OmegaCodes
public import CslibFrontier.Foundations.Computability.DFAMarkedCycle
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Foundations.Data.OmegaSequence.Cycle
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten
import CslibFrontier.Foundations.Data.OmegaSequence.TakeExtract
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Deciding whether a regular language is an ω-code

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 3.2, p. 527] state that for
`η ∈ {*, −ω, ω, ζ}`, given a deterministic finite automaton accepting `K ⊆ X⁺`, it is decidable
whether `K` is an `η`-code; they attribute the procedures for `ω` and `ζ` to other papers and give
only a proof sketch (p. 528). The case `η = *` is
`Cslib.Language.instDecidableIsUniquelyDecodableAccepts`. This module proves the cases `η = ω` and
`η = −ω` with an original procedure.

The procedure reuses the product automaton `pairDFA M` of the `*` case, which reads a word over
`α × Bool × Bool` carrying two marking tracks (each mark ends a factor) and records whether the
tracks ever differ. An ω-word with two distinct factorizations over `M.accepts` yields, by
pigeonhole on the states of `pairDFA M` at the factor ends of the first factorization, a *lasso*:
a state `s` of `pairDFA M`, reached after the tracks have differed, at a factor end of the first
track and not dead on the second, together with a nonempty loop from `s` back to `s` that marks
both tracks (`HasOmegaLasso`). Conversely, a lasso `z₁ z₂` gives the ω-word `z₁ z₂ z₂ ⋯`, whose
two tracks decode into two distinct factorizations of the same ω-word
(`exists_factorization_of_marked`). Both the reachability of `s` and the loop are reachability
questions in finite automata, hence decidable.

For `η = −ω`, a language is a `(−ω)`-code iff its reversal is an ω-code, and the reversal of a
regular language is accepted by the subset construction on the reversed transitions.

## Not formalized: `η = ζ`

For ζ-codes the procedure would have to detect two bi-infinite factorizations of the same
bi-infinite word that are not shifts of each other. A cycle in `pairDFA M` only gives two
factorizations of a periodic bi-infinite word, and on a periodic word two factorizations can be
shifts of each other even when the tracks differ, so cycles alone do not give a witness. An exact
procedure is not formalized here. The source's procedure for `ζ` is in a paper not consulted
here.

## Main definitions

* `Cslib.Language.lassoDFA`: `pairDFA M` with the mark trackers `markSeenDFA` of both tracks.
* `Cslib.Language.HasOmegaLasso`: a decidable lasso in `pairDFA M`.

## Main results

* `Cslib.Language.exists_factorization_of_marked`: an ω-word over `α × Bool` whose prefixes are
  never rejected by the cut automaton and which has infinitely many marks decodes into a
  factorization over `M.accepts`.
* `Cslib.Language.isOmegaCode_accepts_iff`: `M.accepts` is an ω-code iff `M.start` is not
  accepting and there is no lasso.
* `Cslib.Language.instDecidableIsOmegaCodeAccepts`: Theorem 3.2 for ω-codes.
* `Cslib.Language.isNegOmegaCode_accepts_iff`: the `(−ω)` case reduces to the ω case for the
  reversal automaton `reverseDFA M` (from `RegularDecision`).
* `Cslib.Language.instDecidableIsNegOmegaCodeAccepts`: Theorem 3.2 for `(−ω)`-codes.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Cslib.ForMathlib.DFA

universe u v

variable {α : Type u} {σ : Type v}

/-! ### Marked words -/

/-- Marking keeps the length. -/
private theorem length_markLast (u : List α) : (markLast u).length = u.length := by
  simpa using congrArg List.length (map_fst_markLast u)

/-- In `markLast u`, exactly the last letter is marked. -/
private theorem snd_getElem_markLast (u : List α) (i : ℕ) (hi : i < (markLast u).length) :
    ((markLast u)[i]).2 = decide (i + 1 = u.length) := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => cases t <;> simp [markLast_cons]
    | succ i =>
      simp only [markLast_cons, List.getElem_cons_succ, List.length_cons]
      rw [ih i]
      simp

/-- A nonempty marked word in which exactly the last letter is marked is `markLast` of its
letters. -/
private theorem eq_markLast_map_fst {l : List (α × Bool)} (hl : l ≠ [])
    (h : ∀ i (hi : i < l.length), (l[i]).2 = decide (i + 1 = l.length)) :
    l = markLast (l.map Prod.fst) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x t ih =>
    obtain ⟨a, b⟩ := x
    have h0 := h 0 (by simp)
    cases t with
    | nil => simp_all [markLast_cons]
    | cons y t =>
      have hb : b = false := by simpa using h0
      have ht := ih (List.cons_ne_nil _ _) fun i hi => by
        have := h (i + 1) (by simpa using hi)
        rw [List.getElem_cons_succ] at this
        simpa using this
      rw [List.map_cons, markLast_cons, ← ht, hb]
      simp

private theorem forall₂_markLast (u : List α) :
    List.Forall₂ (fun x a => x.1 = a) (markLast u) u := by
  induction u with
  | nil => rw [markLast_nil]; exact .nil
  | cons a t ih => rw [markLast_cons]; exact .cons rfl ih

/-- Erasing the marks of a marked ω-factorization gives its concatenation. -/
theorem map_fst_flatten_map_markLast [Inhabited α] {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ≠ []) : (ls.map markLast).flatten.map Prod.fst = ls.flatten :=
  ωSequence.ext fun i => by
    rw [ωSequence.get_map]
    refine ωSequence.forall₂_flatten (R := fun (x : α × Bool) (a : α) => x.1 = a)
      (fun k => ?_) (fun k => ?_) i
    · rw [ωSequence.get_map]
      exact markLast_ne_nil (hls k)
    · rw [ωSequence.get_map]
      exact forall₂_markLast (ls k)

private theorem cumLen_map_markLast (ls : ωSequence (List α)) :
    (ls.map markLast).cumLen = ls.cumLen := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ωSequence.cumLen_succ, ωSequence.cumLen_succ, ih, ωSequence.get_map,
      length_markLast]

private theorem length_pos_map_markLast {ls : ωSequence (List α)} (hls : ∀ k, ls k ≠ []) (k : ℕ) :
    0 < ((ls.map markLast) k).length := by
  rw [ωSequence.get_map, List.length_pos_iff]
  exact markLast_ne_nil (hls k)

/-- The prefix of a marked ω-factorization up to the end of the `k`-th factor is the cut-marked
encoding of the first `k` factors. -/
theorem take_cumLen_flatten_map_markLast [Inhabited α] {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ≠ []) (k : ℕ) :
    (ls.map markLast).flatten.take (ls.cumLen k) = encodeCuts (ls.take k) := by
  rw [← cumLen_map_markLast, ← ωSequence.flatten_take (length_pos_map_markLast hls),
    ← ωSequence.map_take, encodeCuts_def]

/-- In a marked ω-factorization, a letter of the `k`-th factor is marked iff it is the last. -/
theorem snd_flatten_map_markLast [Inhabited α] {ls : ωSequence (List α)} (hls : ∀ k, ls k ≠ [])
    {k i : ℕ} (hi : i < (ls k).length) :
    ((ls.map markLast).flatten (ls.cumLen k + i)).2 = decide (i + 1 = (ls k).length) := by
  rw [← cumLen_map_markLast, ωSequence.flatten_get_add _ (by
    rw [ωSequence.get_map, length_markLast]; exact hi) (length_pos_map_markLast hls)]
  simp [ωSequence.get_map, snd_getElem_markLast]

/-! ### Decoding marked ω-words -/

/-- The factor ends: `0`, then one past each marked position. -/
private noncomputable def cuts (p : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.nth p k + 1

private theorem cuts_strictMono {p : ℕ → Prop} (hp : {m | p m}.Infinite) :
    StrictMono (cuts p) :=
  strictMono_nat_of_lt_succ fun k => by
    cases k with
    | zero => exact Nat.succ_pos _
    | succ k => exact Nat.succ_lt_succ (Nat.nth_strictMono hp (Nat.lt_succ_self k))

private theorem iff_cuts {p : ℕ → Prop} (hp : {m | p m}.Infinite) {k i : ℕ}
    (h₁ : cuts p k ≤ i) (h₂ : i < cuts p (k + 1)) : p i ↔ i + 1 = cuts p (k + 1) := by
  classical
  have hmono : StrictMono (Nat.nth p) := Nat.nth_strictMono hp
  simp only [cuts] at h₂ ⊢
  constructor
  · intro hi
    have hc := Nat.nth_count hi
    have hle : Nat.count p i ≤ k := by
      rw [← hmono.le_iff_le, hc]
      omega
    have hge : k ≤ Nat.count p i := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ j =>
        simp only [cuts] at h₁
        have : j < Nat.count p i := by
          rw [← hmono.lt_iff_lt, hc]
          omega
        omega
    rw [← le_antisymm hle hge, hc]
  · intro hi
    rw [show i = Nat.nth p k by omega]
    exact Nat.nth_mem_of_infinite hp k

/-- An ω-word with infinitely many marks splits into marked factors at its marks. -/
private theorem exists_cuts {e : ωSequence (α × Bool)}
    (hinf : ∀ n, ∃ m, n ≤ m ∧ (e m).2 = true) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ b 0 = 0 ∧ ∀ k,
      e.extract (b k) (b (k + 1)) = markLast ((e.extract (b k) (b (k + 1))).map Prod.fst) := by
  have hp : {m | (e m).2 = true}.Infinite :=
    Set.infinite_of_forall_exists_gt fun n => by
      obtain ⟨m, hm, hm'⟩ := hinf (n + 1)
      exact ⟨m, hm', by omega⟩
  have hmono := cuts_strictMono hp
  refine ⟨cuts _, hmono, rfl, fun k => eq_markLast_map_fst ?_ fun i hi => ?_⟩
  · rw [← List.length_pos_iff, ωSequence.length_extract]
    have := hmono (Nat.lt_add_one k)
    omega
  · rw [ωSequence.length_extract] at hi ⊢
    rw [ωSequence.get_extract hi]
    have := iff_cuts hp (k := k) (i := cuts (fun m => (e m).2 = true) k + i) (by omega) (by omega)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, this]
    constructor <;> intro <;> omega

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- A prefix that the cut automaton rejects stays rejected. -/
private theorem cutDFA_take_ne_none_of_le {e : ωSequence (α × Bool)} {n N : ℕ} (hn : n ≤ N)
    (h : (pairDFA.cutDFA M).evalFrom (some none) (e.take N) ≠ none) :
    (pairDFA.cutDFA M).evalFrom (some none) (e.take n) ≠ none := by
  intro h'
  apply h
  rw [← List.take_append_drop n (e.take N), ωSequence.take_take, min_eq_right hn,
    DFA.evalFrom_of_append, h', cutDFA_evalFrom_none]

/-- **Decoding.** An ω-word over `α × Bool` whose prefixes are never rejected by the cut
automaton and which has infinitely many marks is the marked encoding of a factorization into
nonempty words of `M.accepts`. -/
theorem exists_factorization_of_marked [Inhabited α] {e : ωSequence (α × Bool)}
    (hlive : ∀ n, (pairDFA.cutDFA M).evalFrom (some none) (e.take n) ≠ none)
    (hinf : ∀ n, ∃ m, n ≤ m ∧ (e m).2 = true) :
    ∃ ls : ωSequence (List α), (∀ k, ls k ∈ M.accepts ∧ ls k ≠ []) ∧
      (ls.map markLast).flatten = e := by
  obtain ⟨b, hmono, hb0, hseg⟩ := exists_cuts hinf
  obtain ⟨ls, hls⟩ : ∃ ls : ωSequence (List α),
      ∀ k, ls k = (e.extract (b k) (b (k + 1))).map Prod.fst :=
    ⟨⟨fun k => (e.extract (b k) (b (k + 1))).map Prod.fst⟩, fun _ => rfl⟩
  have hne : ∀ k, ls k ≠ [] := fun k => by
    rw [← List.length_pos_iff, hls, List.length_map, ωSequence.length_extract]
    have := hmono (Nat.lt_add_one k)
    omega
  have htake : ∀ k, e.take (b (k + 1)) = e.take (b k) ++ markLast (ls k) := fun k => by
    rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take, hls, ← hseg,
      ωSequence.append_extract_extract (Nat.zero_le _) (hmono (Nat.lt_add_one k)).le]
  have hrun : ∀ k, (pairDFA.cutDFA M).evalFrom (some none) (e.take (b k)) = some none := by
    intro k
    induction k with
    | zero => rw [hb0]; rfl
    | succ k ih =>
      have h := hlive (b (k + 1))
      rw [htake, DFA.evalFrom_of_append, ih, cutDFA_evalFrom_markLast M none (hne k)] at h ⊢
      split_ifs at h ⊢
      · rfl
      · exact absurd rfl h
  refine ⟨ls, fun k => ⟨?_, hne k⟩, ?_⟩
  · have h := hlive (b (k + 1))
    rw [htake, DFA.evalFrom_of_append, hrun, cutDFA_evalFrom_markLast M none (hne k)] at h
    split_ifs at h with hk
    · exact hk
    · exact absurd rfl h
  · have : ls.map markLast = e.toSegs b :=
      ωSequence.ext fun k => by rw [ωSequence.get_map, ωSequence.toSegs_def, hls, ← hseg]
    rw [this, ωSequence.strictMono_flatten hmono hb0]

/-- Every prefix of the marked encoding of a factorization over `M.accepts` is read by the cut
automaton without rejection. -/
theorem cutDFA_evalFrom_take_ne_none [Inhabited α] {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ M.accepts ∧ ls k ≠ []) (n : ℕ) :
    (pairDFA.cutDFA M).evalFrom (some none) ((ls.map markLast).flatten.take n) ≠ none := by
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (hls k).2
  refine cutDFA_take_ne_none_of_le M ((ωSequence.cumLen_strictMono hpos).id_le n) ?_
  rw [take_cumLen_flatten_map_markLast (fun k => (hls k).2),
    cutDFA_evalFrom_encodeCuts M fun u hu => ?_]
  · simp
  · obtain ⟨i, -, rfl⟩ := ωSequence.mem_take_iff.mp hu
    exact hls i

/-! ### The lasso automaton -/

/-- The first marking track of a word over `α × Bool × Bool`. -/
abbrev track₁ (x : α × Bool × Bool) : α × Bool := (x.1, trackMark₁ x)

/-- The second marking track of a word over `α × Bool × Bool`. -/
abbrev track₂ (x : α × Bool × Bool) : α × Bool := (x.1, trackMark₂ x)

/-- The state of the cut automaton of the first track in a state of `pairDFA M`. -/
abbrev pairCut₁ (s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) :
    Option (Option σ) := s.1.1

/-- The state of the cut automaton of the second track in a state of `pairDFA M`. -/
abbrev pairCut₂ (s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) :
    Option (Option σ) := s.1.2

/-- `pairDFA M` runs the cut automaton on both tracks and the divergence automaton on the
word. -/
theorem pairDFA_evalFrom (s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool)
    (z : List (α × Bool × Bool)) :
    (pairDFA M).evalFrom s z =
      (((pairDFA.cutDFA M).evalFrom (pairCut₁ s) (z.map track₁),
        (pairDFA.cutDFA M).evalFrom (pairCut₂ s) (z.map track₂)),
        pairDFA.divergeDFA.evalFrom s.2 z) := by
  obtain ⟨⟨a, b⟩, d⟩ := s
  unfold pairDFA
  rw [evalFrom_inter, evalFrom_inter, DFA.evalFrom_comap, DFA.evalFrom_comap]

/-- `pairDFA M` together with a record of whether each track has been marked: the product with
the mark trackers `markSeenDFA` of both tracks. -/
@[expose] def lassoDFA :
    DFA (α × Bool × Bool)
      ((((Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) × ULift.{v} Bool) ×
        ULift.{v} Bool) :=
  ((pairDFA M).inter (markSeenDFA.{u, v} trackMark₁)).inter (markSeenDFA.{u, v} trackMark₂)

/-- `lassoDFA M` runs `pairDFA M` and records whether some letter is marked on each track. -/
theorem lassoDFA_evalFrom (s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool)
    (f₁ f₂ : Bool) (z : List (α × Bool × Bool)) :
    (lassoDFA M).evalFrom ((s, ⟨f₁⟩), ⟨f₂⟩) z =
      (((pairDFA M).evalFrom s z, ⟨f₁ || z.any trackMark₁⟩), ⟨f₂ || z.any trackMark₂⟩) := by
  have key : ∀ g : α × Bool × Bool → Bool, decide (0 < z.countP g) = z.any g := fun g => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.countP_pos_iff, List.any_eq_true]
  unfold lassoDFA
  rw [evalFrom_inter, evalFrom_inter, markSeenDFA_evalFrom, markSeenDFA_evalFrom, key, key]

/-- A *lasso* in `pairDFA M`: a state `s`, reachable from the start, in which the tracks have
differed, the first track is at a factor end and the second is not dead, together with a loop
from `s` back to `s` that marks both tracks. -/
@[expose] def HasOmegaLasso : Prop :=
  ∃ s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool,
    pairCut₁ s = some none ∧ pairCut₂ s ≠ none ∧ s.2 = ⟨true⟩ ∧
      ReachesFrom (pairDFA M) (pairDFA M).start (· = s) ∧
      ReachesFrom (lassoDFA M) ((s, ⟨false⟩), ⟨false⟩) (· = ((s, ⟨true⟩), ⟨true⟩))

instance instDecidableHasOmegaLasso [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (HasOmegaLasso M) :=
  haveI : DecidableEq ((((Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) ×
      ULift.{v} Bool) × ULift.{v} Bool) := instDecidableEqProd
  haveI : DecidablePred fun s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool =>
      pairCut₁ s = some none ∧ pairCut₂ s ≠ none ∧ s.2 = ⟨true⟩ ∧
        ReachesFrom (pairDFA M) (pairDFA M).start (· = s) ∧
        ReachesFrom (lassoDFA M) ((s, ⟨false⟩), ⟨false⟩) (· = ((s, ⟨true⟩), ⟨true⟩)) := fun s =>
    haveI := instDecidableReachesFrom (pairDFA M) (pairDFA M).start (· = s)
    haveI := instDecidableReachesFrom (lassoDFA M) ((s, ⟨false⟩), ⟨false⟩)
      (· = ((s, ⟨true⟩), ⟨true⟩))
    instDecidableAnd
  Fintype.decidableExistsFintype

/-! ### From a lasso to two factorizations -/

private theorem divergeDFA_of_mem {z : List (α × Bool × Bool)} {x : α × Bool × Bool}
    (hx : x ∈ z) (hne : x.2.1 ≠ x.2.2) :
    pairDFA.divergeDFA.{u, v}.evalFrom ⟨false⟩ z = ⟨true⟩ := by
  rw [show pairDFA.divergeDFA.{u, v}.evalFrom ⟨false⟩ z = _ from markSeenDFA_evalFrom _ false z,
    Bool.false_or]
  exact congrArg ULift.up (decide_eq_true (List.countP_pos_iff.mpr
    ⟨x, hx, show trackMark₁ x != trackMark₂ x from bne_iff_ne.mpr hne⟩))

/-- A lasso gives an ω-word whose two tracks are never rejected by the cut automaton, are both
marked infinitely often, and differ somewhere. -/
private theorem exists_word_of_hasOmegaLasso (h : HasOmegaLasso M) :
    ∃ W : ωSequence (α × Bool × Bool),
      (∀ n, (pairDFA.cutDFA M).evalFrom (some none) ((W.map track₁).take n) ≠ none) ∧
      (∀ n, (pairDFA.cutDFA M).evalFrom (some none) ((W.map track₂).take n) ≠ none) ∧
      (∀ n, ∃ m, n ≤ m ∧ (W m).2.1 = true) ∧ (∀ n, ∃ m, n ≤ m ∧ (W m).2.2 = true) ∧
      ∃ i, (W i).2.1 ≠ (W i).2.2 := by
  obtain ⟨s, h₁, h₂, hd, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := h
  dsimp only [pairCut₁, pairCut₂] at h₁ h₂
  rw [lassoDFA_evalFrom] at hz₂
  simp only [Prod.mk.injEq, ULift.up.injEq, Bool.false_or] at hz₂
  obtain ⟨⟨hs, hm₁⟩, hm₂⟩ := hz₂
  have hz₂ne : z₂ ≠ [] := by
    rintro rfl
    simp at hm₁
  set W := z₁ ++ω ωSequence.cycle z₂ hz₂ne
  have hW : ∀ k i (hi : i < z₂.length), W (z₁.length + (k * z₂.length + i)) = z₂[i] := by
    intro k i hi
    simp only [W, ωSequence.get_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      ωSequence.get_cycle, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  have hrun : ∀ k, (pairDFA M).evalFrom (pairDFA M).start
      (W.take (z₁.length + k * z₂.length)) = s := by
    intro k
    induction k with
    | zero => simpa [W, ωSequence.take_append_of_le_length (h := le_rfl)] using hz₁
    | succ k ih =>
      have hseg : W.extract (z₁.length + k * z₂.length)
          (z₁.length + k * z₂.length + z₂.length) = z₂ :=
        List.ext_getElem (by simp [ωSequence.length_extract]) fun i h₁ h₂ => by
          rw [ωSequence.get_extract (by omega), add_assoc]
          exact hW k i h₂
      rw [Nat.succ_mul, ← add_assoc, ← ωSequence.extract_eq_take,
        ← ωSequence.append_extract_extract (Nat.zero_le _) (Nat.le_add_right _ _),
        ωSequence.extract_eq_take, hseg, DFA.evalFrom_of_append, ih, hs]
  have hlen : ∀ n, n ≤ z₁.length + n * z₂.length := fun n => by
    have := Nat.le_mul_of_pos_right n (List.length_pos_iff.mpr hz₂ne)
    omega
  have hmark : ∀ (p : α × Bool × Bool → Bool), z₂.any p = true → ∀ n, ∃ m, n ≤ m ∧ p (W m) := by
    intro p hp n
    obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨_, (hlen n).trans (by omega), (hW n i hi).symm ▸ hpx⟩
  refine ⟨W, fun n => ?_, fun n => ?_, hmark _ hm₁, hmark _ hm₂, ?_⟩
  · refine cutDFA_take_ne_none_of_le M (hlen n) ?_
    have := congrArg (·.1.1) (hrun n)
    simp only [pairDFA_evalFrom, ωSequence.map_take] at this
    change (pairDFA.cutDFA M).evalFrom (some none) _ = _ at this
    rw [this, h₁]
    simp
  · refine cutDFA_take_ne_none_of_le M (hlen n) ?_
    have := congrArg (·.1.2) (hrun n)
    simp only [pairDFA_evalFrom, ωSequence.map_take] at this
    change (pairDFA.cutDFA M).evalFrom (some none) _ = _ at this
    rwa [this]
  · have := congrArg (·.2) hz₁
    simp only [pairDFA_evalFrom, hd] at this
    rw [show (pairDFA M).start.2 = ⟨false⟩ from rfl,
      show pairDFA.divergeDFA.{u, v}.evalFrom ⟨false⟩ z₁ = _ from markSeenDFA_evalFrom _ false z₁,
      ULift.up.injEq, Bool.false_or, decide_eq_true_eq, List.countP_pos_iff] at this
    obtain ⟨x, hx, hne⟩ := this
    replace hne := bne_iff_ne.mp hne
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
    refine ⟨i, ?_⟩
    rw [show W i = z₁[i] from ωSequence.get_append_left i z₁ _ hi, hxi]
    exact hne

/-- A lasso refutes the ω-code property. -/
theorem not_isOmegaCode_of_hasOmegaLasso [Inhabited α] (h : HasOmegaLasso M) :
    ¬IsOmegaCode (M.accepts : Set (List α)) := by
  intro hK
  obtain ⟨W, hl₁, hl₂, hi₁, hi₂, i, hi⟩ := exists_word_of_hasOmegaLasso M h
  obtain ⟨ls₁, h₁, he₁⟩ := exists_factorization_of_marked M hl₁ hi₁
  obtain ⟨ls₂, h₂, he₂⟩ := exists_factorization_of_marked M hl₂ hi₂
  have hf : ls₁.flatten = ls₂.flatten := by
    rw [← map_fst_flatten_map_markLast (fun k => (h₁ k).2),
      ← map_fst_flatten_map_markLast (fun k => (h₂ k).2), he₁, he₂, ωSequence.map_map,
      ωSequence.map_map]
    rfl
  obtain rfl := hK.2 ls₁ ls₂ (fun k => (h₁ k).1) (fun k => (h₂ k).1) hf
  exact hi (congrArg (fun e => (e i).2) (he₁.symm.trans he₂))

/-! ### From two factorizations to a lasso -/

private theorem cumLen_eq_of_forall_lt {ls ls' : ωSequence (List α)} {j : ℕ}
    (h : ∀ i < j, ls i = ls' i) : ls.cumLen j = ls'.cumLen j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ωSequence.cumLen_succ, ωSequence.cumLen_succ, ih fun i hi => h i (by omega),
      h j (by omega)]

private theorem mark_ne_of_lt [Inhabited α] {ls ls' : ωSequence (List α)} (hls : ∀ k, ls k ≠ [])
    (hls' : ∀ k, ls' k ≠ []) {j : ℕ} (hlt : ∀ i < j, ls i = ls' i)
    (h : (ls j).length < (ls' j).length) :
    ∃ n, ((ls.map markLast).flatten n).2 ≠ ((ls'.map markLast).flatten n).2 := by
  have hp : 0 < (ls j).length := List.length_pos_iff.mpr (hls j)
  refine ⟨ls.cumLen j + ((ls j).length - 1), ?_⟩
  rw [snd_flatten_map_markLast hls (by omega), cumLen_eq_of_forall_lt hlt,
    snd_flatten_map_markLast hls' (by omega)]
  have h₁ : (ls j).length - 1 + 1 = (ls j).length := by omega
  have h₂ : (ls j).length - 1 + 1 ≠ (ls' j).length := by omega
  simp [h₁]
  omega

/-- Two distinct factorizations of the same ω-word into nonempty words have marked encodings
that differ in some mark. -/
private theorem exists_mark_ne [Inhabited α] {ls ls' : ωSequence (List α)} (hls : ∀ k, ls k ≠ [])
    (hls' : ∀ k, ls' k ≠ []) (hf : ls.flatten = ls'.flatten) (hne : ls ≠ ls') :
    ∃ n, ((ls.map markLast).flatten n).2 ≠ ((ls'.map markLast).flatten n).2 := by
  classical
  have hex : ∃ j, ls j ≠ ls' j := by
    by_contra h
    push Not at h
    exact hne (ωSequence.ext h)
  have hj : ls (Nat.find hex) ≠ ls' (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, ls i = ls' i := fun i hi => by
    simpa using Nat.find_min hex hi
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (hls k)
  have hpos' : ∀ k, 0 < (ls' k).length := fun k => List.length_pos_iff.mpr (hls' k)
  rcases lt_trichotomy (ls (Nat.find hex)).length (ls' (Nat.find hex)).length with h | h | h
  · exact mark_ne_of_lt hls hls' hlt h
  · refine absurd ?_ hj
    calc ls (Nat.find hex)
        = ls.flatten.extract (ls.cumLen (Nat.find hex)) (ls.cumLen (Nat.find hex + 1)) :=
          (ωSequence.extract_flatten hpos _).symm
      _ = ls'.flatten.extract (ls'.cumLen (Nat.find hex)) (ls'.cumLen (Nat.find hex + 1)) := by
          rw [hf, ωSequence.cumLen_succ, ωSequence.cumLen_succ, cumLen_eq_of_forall_lt hlt, h]
      _ = ls' (Nat.find hex) := ωSequence.extract_flatten hpos' _
  · obtain ⟨n, hn⟩ := mark_ne_of_lt hls' hls (fun i hi => (hlt i hi).symm) h
    exact ⟨n, Ne.symm hn⟩

/-- A lasso from two positions with the same state of `pairDFA M` and marks on both tracks in
between. -/
private theorem hasOmegaLasso_of_take {W : ωSequence (α × Bool × Bool)} {T₁ T₂ p₁ p₂ : ℕ}
    (hp₁ : T₁ ≤ p₁ ∧ p₁ < T₂) (hp₂ : T₁ ≤ p₂ ∧ p₂ < T₂) (hw₁ : (W p₁).2.1 = true)
    (hw₂ : (W p₂).2.2 = true)
    (heq : (pairDFA M).evalFrom (pairDFA M).start (W.take T₂) =
      (pairDFA M).evalFrom (pairDFA M).start (W.take T₁))
    (hs₁ : ((pairDFA M).evalFrom (pairDFA M).start (W.take T₁)).1.1 = some none)
    (hs₂ : ((pairDFA M).evalFrom (pairDFA M).start (W.take T₁)).1.2 ≠ none)
    (hd : ((pairDFA M).evalFrom (pairDFA M).start (W.take T₁)).2 = ⟨true⟩) :
    HasOmegaLasso M := by
  refine ⟨_, hs₁, hs₂, hd, ⟨W.take T₁, rfl⟩, ⟨W.extract T₁ T₂, ?_⟩⟩
  have hT : W.take T₂ = W.take T₁ ++ W.extract T₁ T₂ := by
    rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take,
      ωSequence.append_extract_extract (Nat.zero_le _) (by omega)]
  have hmem : ∀ p, T₁ ≤ p → p < T₂ → W p ∈ W.extract T₁ T₂ := fun p h₁ h₂ =>
    ωSequence.mem_extract_iff.mpr ⟨p, h₁, h₂, rfl⟩
  have ha₁ : (W.extract T₁ T₂).any (·.2.1) = true :=
    List.any_eq_true.mpr ⟨_, hmem p₁ hp₁.1 hp₁.2, hw₁⟩
  have ha₂ : (W.extract T₁ T₂).any (·.2.2) = true :=
    List.any_eq_true.mpr ⟨_, hmem p₂ hp₂.1 hp₂.2, hw₂⟩
  rw [lassoDFA_evalFrom, ← DFA.evalFrom_of_append, ← hT, heq, ha₁, ha₂]
  rfl

/-- At the factor ends of the first track, `pairDFA M` is at a factor end on the first track and
not dead on the second. -/
private theorem pairDFA_take_cumLen [Inhabited α] {ls ls' : ωSequence (List α)}
    (h : ∀ k, ls k ∈ M.accepts ∧ ls k ≠ []) (h' : ∀ k, ls' k ∈ M.accepts ∧ ls' k ≠ [])
    {W : ωSequence (α × Bool × Bool)} (hW₁ : W.map track₁ = (ls.map markLast).flatten)
    (hW₂ : W.map track₂ = (ls'.map markLast).flatten) (k : ℕ) :
    ((pairDFA M).evalFrom (pairDFA M).start (W.take (ls.cumLen k))).1.1 = some none ∧
      ((pairDFA M).evalFrom (pairDFA M).start (W.take (ls.cumLen k))).1.2 ≠ none := by
  simp only [pairDFA_evalFrom, ωSequence.map_take, hW₁, hW₂]
  refine ⟨?_, cutDFA_evalFrom_take_ne_none M h' _⟩
  rw [take_cumLen_flatten_map_markLast (fun k => (h k).2)]
  refine cutDFA_evalFrom_encodeCuts M fun u hu => ?_
  obtain ⟨i, -, rfl⟩ := ωSequence.mem_take_iff.mp hu
  exact h i

/-- Two distinct factorizations of the same ω-word over `M.accepts` give a lasso. -/
theorem hasOmegaLasso_of_ne [Inhabited α] [Finite σ] {ls ls' : ωSequence (List α)}
    (h : ∀ k, ls k ∈ M.accepts ∧ ls k ≠ []) (h' : ∀ k, ls' k ∈ M.accepts ∧ ls' k ≠ [])
    (hf : ls.flatten = ls'.flatten) (hne : ls ≠ ls') : HasOmegaLasso M := by
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (h k).2
  have hpos' : ∀ k, 0 < (ls' k).length := fun k => List.length_pos_iff.mpr (h' k).2
  have hfst : ∀ n, ((ls.map markLast).flatten n).1 = ((ls'.map markLast).flatten n).1 :=
    fun n => by
      have := congrArg (· n) ((map_fst_flatten_map_markLast fun k => (h k).2).trans
        (hf.trans (map_fst_flatten_map_markLast fun k => (h' k).2).symm))
      simpa [ωSequence.get_map] using this
  let W : ωSequence (α × Bool × Bool) := ⟨fun n => (((ls.map markLast).flatten n).1,
    ((ls.map markLast).flatten n).2, ((ls'.map markLast).flatten n).2)⟩
  have hW₁ : W.map track₁ = (ls.map markLast).flatten := ωSequence.ext fun n => rfl
  have hW₂ : W.map track₂ = (ls'.map markLast).flatten :=
    ωSequence.ext fun n => Prod.ext (hfst n) rfl
  obtain ⟨N₀, hN₀⟩ := exists_mark_ne (fun k => (h k).2) (fun k => (h' k).2) hf hne
  have hid := (ωSequence.cumLen_strictMono hpos).id_le
  have := Fintype.ofFinite σ
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber fun k =>
    (pairDFA M).evalFrom (pairDFA M).start (W.take (ls.cumLen (k + N₀ + 1)))
  have hs' := Set.infinite_coe_iff.mp hs
  obtain ⟨k₁, hk₁⟩ := hs'.nonempty
  set m := ls'.cumLen (ls.cumLen (k₁ + N₀ + 1)) + ((ls' (ls.cumLen (k₁ + N₀ + 1))).length - 1)
  have hTm : ls.cumLen (k₁ + N₀ + 1) ≤ m :=
    ((ωSequence.cumLen_strictMono hpos').id_le _).trans (Nat.le_add_right _ _)
  obtain ⟨k₂, hk₂, hmk⟩ := hs'.exists_gt m
  have hT₁ : k₁ + N₀ + 1 ≤ ls.cumLen (k₁ + N₀ + 1) := hid _
  have hT₂ : k₂ + N₀ + 1 ≤ ls.cumLen (k₂ + N₀ + 1) := hid _
  have hcum := (ωSequence.cumLen_strictMono hpos).monotone (show k₁ + N₀ + 1 + 1 ≤ k₂ + N₀ + 1 by
    omega)
  have hl₁ := hpos (k₁ + N₀ + 1)
  have hl₂ := hpos' (ls.cumLen (k₁ + N₀ + 1))
  rw [ωSequence.cumLen_succ] at hcum
  obtain ⟨hs₁, hs₂⟩ := pairDFA_take_cumLen M h h' hW₁ hW₂ (k₁ + N₀ + 1)
  refine hasOmegaLasso_of_take M (p₁ := ls.cumLen (k₁ + N₀ + 1) + ((ls (k₁ + N₀ + 1)).length - 1))
    (p₂ := m) ⟨by omega, by omega⟩ ⟨hTm, by omega⟩ ?_ ?_ (hk₂.trans hk₁.symm) hs₁ hs₂ ?_
  · change ((ls.map markLast).flatten _).2 = true
    rw [snd_flatten_map_markLast (fun k => (h k).2) (by omega)]
    simp [Nat.sub_add_cancel hl₁]
  · change ((ls'.map markLast).flatten _).2 = true
    rw [snd_flatten_map_markLast (fun k => (h' k).2) (by omega)]
    simp [Nat.sub_add_cancel hl₂]
  · simp only [pairDFA_evalFrom]
    exact divergeDFA_of_mem (List.mem_of_getElem? (ωSequence.getElem?_take (n := ls.cumLen
      (k₁ + N₀ + 1)) (k := N₀) (by omega))) hN₀

/-! ### Theorem 3.2 for `ω` and `−ω` -/

/-- **ω-codes recognized by automata** (original). `M.accepts` is an ω-code exactly when it does
not contain the empty word and `pairDFA M` has no lasso. -/
theorem isOmegaCode_accepts_iff [Inhabited α] [Finite σ] :
    IsOmegaCode (M.accepts : Set (List α)) ↔ M.start ∉ M.accept ∧ ¬HasOmegaLasso M := by
  constructor
  · intro hK
    exact ⟨fun hs => hK.1 hs, fun hl => not_isOmegaCode_of_hasOmegaLasso M hl hK⟩
  · rintro ⟨hs, hl⟩
    refine ⟨fun h0 => hs h0, fun ls ls' h h' hf => ?_⟩
    by_contra hne
    have hne0 : ∀ u ∈ (M.accepts : Set (List α)), u ≠ [] := by
      rintro u hu rfl
      exact hs hu
    exact hl (hasOmegaLasso_of_ne M (fun k => ⟨h k, hne0 _ (h k)⟩)
      (fun k => ⟨h' k, hne0 _ (h' k)⟩) hf hne)

/-- **Jürgensen–Konstantinidis, Theorem 3.2 (ω-codes).** Whether the language of a finite DFA
over a finite alphabet is an ω-code is decidable. The procedure is original; the source cites
another paper for it. -/
instance instDecidableIsOmegaCodeAccepts [Inhabited α] [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (IsOmegaCode (M.accepts : Set (List α))) :=
  decidable_of_iff _ (isOmegaCode_accepts_iff M).symm

/-- A language is a `(−ω)`-code iff the language of the reversal automaton is an ω-code. -/
theorem isNegOmegaCode_accepts_iff [Inhabited α] [Fintype σ] [DecidableEq σ] :
    IsNegOmegaCode (M.accepts : Set (List α)) ↔
      IsOmegaCode ((reverseDFA M).accepts : Set (List α)) := by
  rw [accepts_reverseDFA]
  rfl

/-- **Jürgensen–Konstantinidis, Theorem 3.2 (`(−ω)`-codes).** Whether the language of a finite
DFA over a finite alphabet is a `(−ω)`-code is decidable: it is the ω-code property of the
reversal. The procedure is original. -/
instance instDecidableIsNegOmegaCodeAccepts [Inhabited α] [Fintype α] [Fintype σ]
    [DecidableEq σ] : Decidable (IsNegOmegaCode (M.accepts : Set (List α))) :=
  @decidable_of_iff _ _ (isNegOmegaCode_accepts_iff M).symm
    (instDecidableIsOmegaCodeAccepts (reverseDFA M))

/-- The empty language is an ω-code. -/
private example : IsOmegaCode
    (({ step := fun _ _ => (), start := (), accept := ∅ } : DFA Unit Unit).accepts :
      Set (List Unit)) := by
  decide

/-- `{a}` over a one-letter alphabet is an ω-code. -/
private example : IsOmegaCode
    (({ step := fun p _ => if p = 0 then 1 else 2, start := 0, accept := {p | p = 1} } :
      DFA Unit (Fin 3)).accepts : Set (List Unit)) := by
  decide +kernel

/-- `{a, aa}` over a one-letter alphabet is not an ω-code: `aaa⋯` factors as `a a a ⋯` and as
`aa a a ⋯`, so the lasso check rejects it. -/
private example : ¬IsOmegaCode
    (({ step := fun p _ => if p = 0 then 1 else if p = 1 then 2 else 3, start := 0,
        accept := {p | p = 1 ∨ p = 2} } : DFA Unit (Fin 4)).accepts : Set (List Unit)) := by
  decide +kernel

end Cslib.Language
