/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularOmegaDecision
import Mathlib.Data.Fintype.Pigeonhole
import CslibFrontier.Foundations.Data.OmegaSequence.TakeExtract
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten

/-!
# A decidable sufficient condition for regular ζ-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 3.2, p. 527] state that for
`η ∈ {*, −ω, ω, ζ}`, given a deterministic finite automaton accepting `K ⊆ X⁺`, it is decidable
whether `K` is an `η`-code, and give only a proof sketch (p. 528). The cases `η = ω` and `η = −ω`
are `Cslib.Language.instDecidableIsOmegaCodeAccepts` and
`Cslib.Language.instDecidableIsNegOmegaCodeAccepts`. This module gives an original, decidable
*sufficient* condition for `η = ζ`; the full decision procedure is not formalized.

Every ζ-code is an ω-code and a `(−ω)`-code (`Cslib.Language.IsZetaCode.isOmegaCode`,
`Cslib.Language.IsZetaCode.isNegOmegaCode`), but the converse fails: `{01, 10}` is both and is not
a ζ-code (Example 3.1(2), p. 525; `Cslib.Language.exists_isBiprefix_not_isZetaCode`), because
`⋯(01)(01)⋯` and `⋯0)(10)(10)⋯` are the same bi-infinite word.

For an ω-code and `(−ω)`-code, two ζ-factorizations with a common cut point are equivalent
(`Cslib.Language.exists_shift_eq_of_zetaFlatten_eq`). So two non-equivalent ζ-factorizations of
the same word never cut at the same position. Reading both factorizations from a factor start of
the first one, the cut-marking product automaton `pairDFA M` sees two marking tracks that are
never marked on the same letter, and pigeonhole on the states at the factor ends of the first
track gives a *disjoint cycle* (`HasDisjointCycle`): a state at a factor end of the first track,
with the second track alive, and a loop back to it that marks both tracks but no letter on both.
This is a reachability question in a finite automaton, hence decidable.

The ω-code and `(−ω)`-code properties need not be assumed: for a code they follow from the
absence of a disjoint cycle. Two distinct ω-factorizations over a code, after dropping their common
first words, share no factor end, and the same pigeonhole gives a disjoint cycle. For two distinct
ω-factorizations over the reversal, read backwards, every factor end of the first lies strictly
inside a word of the second, and pigeonhole on the state of `M` on the reversed rest of that word
gives a disjoint cycle.

## Main definitions

* `Cslib.Language.zetaDFA`: `pairDFA M` with a record of the marks seen.
* `Cslib.Language.HasDisjointCycle`: a decidable disjoint cycle in `pairDFA M`.

## Main results

* `Cslib.Language.isZetaCode_accepts_of_not_hasDisjointCycle`: a code accepted by `M` without a
  disjoint cycle is a ζ-code.
* `Cslib.Language.exists_isUniquelyDecodable_not_hasDisjointCycle`: the condition applies to the
  automaton of the code `{101, 01}` over `Bool` (checked by `decide +kernel`).
* `Cslib.Language.exists_isZetaCode_hasDisjointCycle`: the condition is not necessary; `{00}` is
  a ζ-code whose automaton has a disjoint cycle.

## Not formalized: the full decision procedure for `η = ζ`

A disjoint cycle reading `u` gives two factorizations of the periodic bi-infinite word `u^ζ` with
disjoint cuts. They can be shifts of each other: for `{00}` these are `⋯(00)(00)⋯` cut at even
and at odd positions, so `{00}` is still a ζ-code.

**Obstruction to a criterion that uses only cycles.** No refinement that only inspects cycles,
that is, periodic witnesses `u^ζ` with `|u|`-periodic cuts, can be exact. `K₃ = {00, 11, 10}` is
uniform, hence an ω-code and a `(−ω)`-code (Example 3.1(2), p. 525), and it is not a ζ-code. The
word `⋯111000⋯` (with `1` before position `0` and `0` from position `0` on) has the factorization
cut at the even positions and the one cut at the odd positions, which uses `10` in the middle.
The word is not periodic, so the two factorizations are not shifts of each other. But every
factorization over `K₃` cuts at one parity class. So two factorizations of the same word with
disjoint cuts make every factor of length two lie in `K₃`, which excludes `01`. A periodic word
without the factor `01` is constant, and on a constant word the two parities are shifts of each
other. Hence every periodic bi-infinite word, in particular every disjoint cycle, has only
equivalent factorizations over `K₃`. So non-ζ-ness is not always witnessed by a periodic word,
and a route that bounds and enumerates cycles cannot decide `ζ`.

A plausible exact witness shape is two-sided: a disjoint loop `u_L` at a state `s_L`, a path `w`
from `s_L` to a state `s_R`, and a disjoint loop `u_R` at `s_R`. These give the bi-infinite word
`⋯u_L u_L w u_R u_R⋯`, with two factorizations whose cuts are disjoint. Such factorizations are
non-equivalent whenever that word is not periodic. On `K₃`, `u_L = 11`, `w = 10` and `u_R = 00`.
Showing that some such witness always exists, bounding it, and building the bi-infinite
factorizations from it are not done here. The source's procedure for `ζ` is in a paper not
consulted here.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Cslib.ForMathlib.DFA

universe u v

variable {α : Type u} {σ : Type v}

/-- In a marked ω-factorization, a marked letter ends a factor. -/
private theorem exists_cumLen_of_snd_flatten [Inhabited α] {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ≠ []) {n : ℕ} (h : ((ls.map markLast).flatten n).2 = true) :
    ∃ a, n + 1 = ls.cumLen (a + 1) := by
  obtain ⟨a, i, hi, rfl⟩ :=
    ωSequence.exists_cumLen_add_eq (fun k => List.length_pos_iff.mpr (hls k)) n
  rw [snd_flatten_map_markLast hls hi, decide_eq_true_eq] at h
  exact ⟨a, by rw [ωSequence.cumLen_succ]; omega⟩

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-! ### Disjoint cycles -/

/-- `pairDFA M` together with a record of whether each track has been marked and whether some
letter has been marked on both tracks. -/
@[expose] def zetaDFA :
    DFA (α × Bool × Bool)
      (((Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) ×
        ULift.{v} (Bool × Bool × Bool)) where
  step := fun (s, ⟨(f₁, f₂, f₃)⟩) x => ((pairDFA M).step s x,
    ⟨(f₁ || trackMark₁ x, f₂ || trackMark₂ x, f₃ || (trackMark₁ x && trackMark₂ x))⟩)
  start := ((pairDFA M).start, ⟨(false, false, false)⟩)
  accept := ∅

/-- `zetaDFA M` runs `pairDFA M` and records whether some letter is marked on the first track,
on the second track, and on both. -/
theorem zetaDFA_evalFrom (s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool)
    (f₁ f₂ f₃ : Bool) (z : List (α × Bool × Bool)) :
    (zetaDFA M).evalFrom (s, ⟨(f₁, f₂, f₃)⟩) z =
      ((pairDFA M).evalFrom s z, ⟨(f₁ || z.any trackMark₁, f₂ || z.any trackMark₂,
        f₃ || z.any fun x => trackMark₁ x && trackMark₂ x)⟩) := by
  induction z generalizing s f₁ f₂ f₃ with
  | nil => simp
  | cons x z ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    exact (ih _ _ _ _).trans (by simp [Bool.or_assoc])

/-- A *disjoint cycle* in `pairDFA M`: a state `s` at a factor end of the first track, with the
second track not dead, together with a loop from `s` back to `s` that marks both tracks but
marks no letter on both tracks. -/
@[expose] def HasDisjointCycle : Prop :=
  ∃ s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool,
    pairCut₁ s = some none ∧ pairCut₂ s ≠ none ∧
      ReachesFrom (zetaDFA M) (s, ⟨(false, false, false)⟩) (· = (s, ⟨(true, true, false)⟩))

instance instDecidableHasDisjointCycle [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (HasDisjointCycle M) :=
  haveI : DecidableEq (ULift.{v} (Bool × Bool × Bool)) := inferInstance
  haveI : DecidablePred fun s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool =>
      pairCut₁ s = some none ∧ pairCut₂ s ≠ none ∧
        ReachesFrom (zetaDFA M) (s, ⟨(false, false, false)⟩)
          (· = (s, ⟨(true, true, false)⟩)) := fun s =>
    haveI := instDecidableReachesFrom (zetaDFA M) (s, ⟨(false, false, false)⟩)
      (· = (s, ⟨(true, true, false)⟩))
    instDecidableAnd
  Fintype.decidableExistsFintype

/-! ### From two factorizations with disjoint cuts to a disjoint cycle -/

/-- A disjoint cycle from two positions with the same state of `pairDFA M`, marks on both tracks
in between, and no letter marked on both tracks. -/
private theorem hasDisjointCycle_of_take {W : ωSequence (α × Bool × Bool)}
    (s₀ : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) {T₁ T₂ p₁ p₂ : ℕ}
    (hp₁ : T₁ ≤ p₁ ∧ p₁ < T₂) (hp₂ : T₁ ≤ p₂ ∧ p₂ < T₂) (hw₁ : (W p₁).2.1 = true)
    (hw₂ : (W p₂).2.2 = true) (hno : ∀ i, ((W i).2.1 && (W i).2.2) = false)
    (heq : (pairDFA M).evalFrom s₀ (W.take T₂) = (pairDFA M).evalFrom s₀ (W.take T₁))
    (hs₁ : ((pairDFA M).evalFrom s₀ (W.take T₁)).1.1 = some none)
    (hs₂ : ((pairDFA M).evalFrom s₀ (W.take T₁)).1.2 ≠ none) :
    HasDisjointCycle M := by
  refine ⟨_, hs₁, hs₂, ⟨W.extract T₁ T₂, ?_⟩⟩
  have hT : W.take T₂ = W.take T₁ ++ W.extract T₁ T₂ := by
    rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take,
      ωSequence.append_extract_extract (Nat.zero_le _) (by omega)]
  have ha₁ : (W.extract T₁ T₂).any (·.2.1) = true :=
    List.any_eq_true.mpr ⟨_, ωSequence.mem_extract_iff.mpr ⟨_, hp₁.1, hp₁.2, rfl⟩, hw₁⟩
  have ha₂ : (W.extract T₁ T₂).any (·.2.2) = true :=
    List.any_eq_true.mpr ⟨_, ωSequence.mem_extract_iff.mpr ⟨_, hp₂.1, hp₂.2, rfl⟩, hw₂⟩
  have ha₃ : ((W.extract T₁ T₂).any fun x => x.2.1 && x.2.2) = false := by
    refine List.any_eq_false.mpr fun x hx => ?_
    obtain ⟨i, -, -, rfl⟩ := ωSequence.mem_extract_iff.mp hx
    simp [hno i]
  rw [zetaDFA_evalFrom, ← DFA.evalFrom_of_append, ← hT, heq, ha₁, ha₂, ha₃]
  rfl

/-- Disjoint cycles from disjoint cuts. Let `ls` and `ls'` be factorizations into
nonempty words of `M.accepts` such that the concatenation of `ls'` from position `r` on is the
concatenation of `ls`, and such that no factor end of `ls` is a factor end of `ls'` in this
alignment. Then `pairDFA M` has a disjoint cycle. -/
private theorem hasDisjointCycle_of_offset [Inhabited α] [Finite σ] {ls ls' : ωSequence (List α)}
    (h : ∀ k, ls k ∈ M.accepts ∧ ls k ≠ []) (h' : ∀ k, ls' k ∈ M.accepts ∧ ls' k ≠ []) {r : ℕ}
    (hf : ∀ n, ls'.flatten (r + n) = ls.flatten n)
    (hno : ∀ n, ((ls.map markLast).flatten n).2 = true →
      ((ls'.map markLast).flatten (r + n)).2 = false) : HasDisjointCycle M := by
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (h k).2
  have hpos' : ∀ k, 0 < (ls' k).length := fun k => List.length_pos_iff.mpr (h' k).2
  set e := (ls.map markLast).flatten
  set e' := (ls'.map markLast).flatten
  have hfst : ∀ n, (e' (r + n)).1 = (e n).1 := fun n => by
    have h₁ := congrArg (· (r + n)) (map_fst_flatten_map_markLast fun k => (h' k).2)
    have h₂ := congrArg (· n) (map_fst_flatten_map_markLast fun k => (h k).2)
    simp only [ωSequence.get_map] at h₁ h₂
    rw [h₁, h₂, hf]
  let W : ωSequence (α × Bool × Bool) := ⟨fun n => ((e n).1, (e n).2, (e' (r + n)).2)⟩
  have hW₁ : W.map track₁ = e := ωSequence.ext fun n => rfl
  have hW₂ : W.map track₂ = e'.drop r :=
    ωSequence.ext fun n => by rw [ωSequence.get_drop]; exact Prod.ext (hfst n).symm rfl
  let s₀ : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool :=
    ((some none, (pairDFA.cutDFA M).evalFrom (some none) (e'.take r)), ⟨false⟩)
  have hrun : ∀ T, ((pairDFA M).evalFrom s₀ (W.take T)).1 =
      ((pairDFA.cutDFA M).evalFrom (some none) (e.take T),
        (pairDFA.cutDFA M).evalFrom (some none) (e'.take (r + T))) := fun T => by
    simp only [pairDFA_evalFrom, ωSequence.map_take, hW₁, hW₂, s₀]
    rw [ωSequence.take_add, DFA.evalFrom_of_append]
  have hid := (ωSequence.cumLen_strictMono hpos).id_le
  have := Fintype.ofFinite σ
  obtain ⟨st, hs⟩ := Finite.exists_infinite_fiber fun k =>
    (pairDFA M).evalFrom s₀ (W.take (ls.cumLen (k + 1)))
  have hs' := Set.infinite_coe_iff.mp hs
  obtain ⟨k₁, hk₁⟩ := hs'.nonempty
  set T₁ := ls.cumLen (k₁ + 1)
  set m := ls'.cumLen (r + T₁) + ((ls' (r + T₁)).length - 1)
  have hTm : r + T₁ ≤ m :=
    ((ωSequence.cumLen_strictMono hpos').id_le _).trans (Nat.le_add_right _ _)
  obtain ⟨k₂, hk₂, hmk⟩ := hs'.exists_gt m
  have hT₁ : k₁ + 1 ≤ T₁ := hid _
  have hT₂ : k₂ + 1 ≤ ls.cumLen (k₂ + 1) := hid _
  have hcum := (ωSequence.cumLen_strictMono hpos).monotone (show k₁ + 1 + 1 ≤ k₂ + 1 by omega)
  have hl₁ := hpos (k₁ + 1)
  have hl₂ := hpos' (r + T₁)
  rw [ωSequence.cumLen_succ] at hcum
  refine hasDisjointCycle_of_take M s₀ (p₁ := T₁ + ((ls (k₁ + 1)).length - 1)) (p₂ := m - r)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ?_ ?_ (fun i => ?_) (hk₂.trans hk₁.symm) ?_ ?_
  · change (e _).2 = true
    rw [snd_flatten_map_markLast (fun k => (h k).2) (by omega)]
    simp [Nat.sub_add_cancel hl₁]
  · change (e' (r + (m - r))).2 = true
    rw [show r + (m - r) = m by omega, snd_flatten_map_markLast (fun k => (h' k).2) (by omega)]
    simp [Nat.sub_add_cancel hl₂]
  · change ((e i).2 && (e' (r + i)).2) = false
    cases he : (e i).2
    · rfl
    · simp [hno i he]
  · rw [hrun, take_cumLen_flatten_map_markLast (fun k => (h k).2)]
    refine cutDFA_evalFrom_encodeCuts M fun u hu => ?_
    obtain ⟨i, -, rfl⟩ := ωSequence.mem_take_iff.mp hu
    exact h i
  · rw [hrun]
    exact cutDFA_evalFrom_take_ne_none M h' _

/-! ### The ω- and `(−ω)`-code properties follow from unique decodability -/

private theorem length_markFirst (u : List α) : (markFirst u).length = u.length := by
  cases u <;> simp

private theorem getElem_markFirst (u : List α) (i : ℕ) (hi : i < (markFirst u).length) :
    (markFirst u)[i] = (u[i]'(by simpa [length_markFirst] using hi), decide (i = 0)) := by
  cases u with
  | nil => simp at hi
  | cons a t => cases i <;> simp

private theorem markLast_append_singleton (l : List α) (a : α) :
    markLast (l ++ [a]) = l.map (·, false) ++ [(a, true)] := by
  induction l with
  | nil => simp [markLast_cons]
  | cons b l ih => simp [markLast_cons, ih]

/-- Reading a word backwards turns its first letter into its last. -/
private theorem reverse_markFirst (u : List α) : (markFirst u).reverse = markLast u.reverse := by
  cases u with
  | nil => simp
  | cons a t => simp [markLast_append_singleton, List.map_reverse]

private theorem take_markFirst (u : List α) {t : ℕ} (ht : 0 < t) :
    (markFirst u).take t = markFirst (u.take t) := by
  cases u with
  | nil => simp
  | cons a l =>
    cases t with
    | zero => omega
    | succ t => simp [List.map_take]

private theorem drop_markFirst (u : List α) {d : ℕ} (hd : 0 < d) :
    (markFirst u).drop d = (u.drop d).map (·, false) := by
  cases u with
  | nil => simp
  | cons a l =>
    cases d with
    | zero => omega
    | succ d => simp [List.map_drop]

private theorem cumLen_map_markFirst (ls : ωSequence (List α)) :
    (ls.map markFirst).cumLen = ls.cumLen := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ωSequence.cumLen_succ, ωSequence.cumLen_succ, ih, ωSequence.get_map, length_markFirst]

/-- Read backwards, a concatenation of head-marked words is the cut-marked encoding of the
reversed words in reverse order. -/
private theorem reverse_flatten_map_markFirst (L : List (List α)) :
    ((L.map markFirst).flatten).reverse = encodeCuts (L.map List.reverse).reverse := by
  rw [List.reverse_flatten, encodeCuts_def, List.map_map, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun u _ => reverse_markFirst u

/-- Two factorizations over a uniquely decodable language of the same ω-word with different
first words have no common factor end. -/
private theorem false_of_cumLen_eq [Inhabited α] {S : Set (List α)} (hud : IsUniquelyDecodable S)
    {ls ls' : ωSequence (List α)} (h : ∀ k, ls k ∈ S) (h' : ∀ k, ls' k ∈ S)
    (hf : ls.flatten = ls'.flatten) (h0 : ls 0 ≠ ls' 0) {a b : ℕ} (ha : 0 < a)
    (hab : ls.cumLen a = ls'.cumLen b) : False := by
  have hpos : ∀ k, 0 < (ls k).length := fun k =>
    List.length_pos_iff.mpr fun h₀ => hud.epsilon_notMem (h₀ ▸ h k)
  have hpos' : ∀ k, 0 < (ls' k).length := fun k =>
    List.length_pos_iff.mpr fun h₀ => hud.epsilon_notMem (h₀ ▸ h' k)
  have heq := hud (ls.take a) (ls'.take b)
    (fun w hw => by obtain ⟨i, -, rfl⟩ := ωSequence.mem_take_iff.mp hw; exact h i)
    (fun w hw => by obtain ⟨i, -, rfl⟩ := ωSequence.mem_take_iff.mp hw; exact h' i)
    (by rw [ωSequence.flatten_take hpos, ωSequence.flatten_take hpos', hf, hab])
  have hb : a = b := by simpa [ωSequence.length_take] using congrArg List.length heq
  subst hb
  have := congrArg (·[0]?) heq
  simp only [ωSequence.getElem?_take ha] at this
  exact h0 (Option.some_injective _ this)

/-- Two distinct factorizations of the same ω-word have a first differing word; dropping the
common words before it leaves factorizations of the same ω-word. -/
private theorem exists_drop_ne [Inhabited α] {S : Set (List α)} (hS : [] ∉ S)
    {ls ls' : ωSequence (List α)} (h : ∀ k, ls k ∈ S) (h' : ∀ k, ls' k ∈ S)
    (hf : ls.flatten = ls'.flatten) (hne : ls ≠ ls') :
    ∃ j, (ls.drop j).flatten = (ls'.drop j).flatten ∧ ls j ≠ ls' j := by
  classical
  have hex : ∃ j, ls j ≠ ls' j := by
    by_contra hc
    push Not at hc
    exact hne (ωSequence.ext hc)
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr fun h₀ => hS (h₀ ▸ h k)
  have hpos' : ∀ k, 0 < (ls' k).length := fun k =>
    List.length_pos_iff.mpr fun h₀ => hS (h₀ ▸ h' k)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  have htake : ls.take (Nat.find hex) = ls'.take (Nat.find hex) := by
    refine List.ext_getElem? fun i => ?_
    rcases lt_or_ge i (Nat.find hex) with hi | hi
    · rw [ωSequence.getElem?_take hi, ωSequence.getElem?_take hi]
      exact congrArg some (not_not.mp (Nat.find_min hex hi))
    · rw [List.getElem?_eq_none (by rw [ωSequence.length_take]; exact hi),
        List.getElem?_eq_none (by rw [ωSequence.length_take]; exact hi)]
  rw [ωSequence.flatten_drop hpos, ωSequence.flatten_drop hpos', hf,
    ← ωSequence.map_length_take_sum, ← ωSequence.map_length_take_sum, htake]

/-- Unique decodability and no disjoint cycle give the ω-code property. -/
private theorem isOmegaCode_of_not_hasDisjointCycle [Inhabited α] [Finite σ]
    (hud : IsUniquelyDecodable (M.accepts : Set (List α))) (hc : ¬HasDisjointCycle M) :
    IsOmegaCode (M.accepts : Set (List α)) := by
  refine ⟨hud.epsilon_notMem, fun ls₀ ls₀' h₀ h₀' hf₀ => ?_⟩
  by_contra hne
  obtain ⟨j, hf, h0⟩ := exists_drop_ne hud.epsilon_notMem h₀ h₀' hf₀ hne
  have h : ∀ k, (ls₀.drop j) k ∈ (M.accepts : Set (List α)) := fun k => h₀ _
  have h' : ∀ k, (ls₀'.drop j) k ∈ (M.accepts : Set (List α)) := fun k => h₀' _
  have hn : ∀ k, (ls₀.drop j) k ≠ [] := fun k h₁ => hud.epsilon_notMem (h₁ ▸ h k)
  have hn' : ∀ k, (ls₀'.drop j) k ≠ [] := fun k h₁ => hud.epsilon_notMem (h₁ ▸ h' k)
  have h0' : (ls₀.drop j) 0 ≠ (ls₀'.drop j) 0 := by simpa [ωSequence.get_drop] using h0
  refine hc (hasDisjointCycle_of_offset M (r := 0) (fun k => ⟨h k, hn k⟩)
    (fun k => ⟨h' k, hn' k⟩) (fun n => by rw [zero_add, hf]) fun n hn₁ => ?_)
  by_contra hn₂
  rw [Bool.not_eq_false, zero_add] at hn₂
  obtain ⟨a, ha⟩ := exists_cumLen_of_snd_flatten hn hn₁
  obtain ⟨b, hb⟩ := exists_cumLen_of_snd_flatten hn' hn₂
  exact false_of_cumLen_eq hud h h' hf h0' (a := a + 1) (b := b + 1) (by omega) (by omega)

/-- In a concatenation of head-marked words, the letter at offset `i` of word `k` is the `i`-th
letter of that word, marked exactly when `i = 0`. -/
private theorem flatten_map_markFirst_cumLen_add [Inhabited α] {s : ωSequence (List α)}
    (hs : ∀ k, 0 < (s k).length) (k : ℕ) {i : ℕ} (hi : i < (s k).length) :
    (s.map markFirst).flatten (s.cumLen k + i) = ((s k)[i], decide (i = 0)) := by
  have hs' : ∀ k, 0 < ((s.map markFirst) k).length := fun k => by
    rw [ωSequence.get_map, length_markFirst]; exact hs k
  have := ωSequence.flatten_get_add (s.map markFirst) (n := k) (k := i)
    (by rw [ωSequence.get_map, length_markFirst]; exact hi) hs'
  rw [cumLen_map_markFirst] at this
  rw [this]
  simp only [ωSequence.get_map, getElem_markFirst]

private theorem fst_flatten_map_markFirst [Inhabited α] {s : ωSequence (List α)}
    (hs : ∀ k, 0 < (s k).length) (n : ℕ) : ((s.map markFirst).flatten n).1 = s.flatten n := by
  obtain ⟨k, i, hi, rfl⟩ := ωSequence.exists_cumLen_add_eq hs n
  rw [flatten_map_markFirst_cumLen_add hs k hi, ωSequence.flatten_get_add s hi hs]

/-- In a concatenation of head-marked words, a marked letter starts a word. -/
private theorem exists_cumLen_of_snd_flatten_markFirst [Inhabited α] {s : ωSequence (List α)}
    (hs : ∀ k, 0 < (s k).length) {n : ℕ} (hn : ((s.map markFirst).flatten n).2 = true) :
    ∃ k, n = s.cumLen k := by
  obtain ⟨k, i, hi, rfl⟩ := ωSequence.exists_cumLen_add_eq hs n
  rw [flatten_map_markFirst_cumLen_add hs k hi] at hn
  simp only [decide_eq_true_eq] at hn
  exact ⟨k, by omega⟩

omit [DecidablePred (· ∈ M.accept)] in
/-- Reversed, the words of a segment of a factorization over the reversal of `M.accepts`, in
reverse order, are nonempty words of `M.accepts`. -/
private theorem mem_reverse_map_reverse_extract {s : ωSequence (List α)}
    (h : ∀ k, s k ∈ Language.reverse (M.accepts : Set (List α)) ∧ s k ≠ []) (a b : ℕ) :
    ∀ u ∈ ((s.extract a b).map List.reverse).reverse, u ∈ M.accepts ∧ u ≠ [] := by
  intro u hu
  simp only [List.mem_reverse, List.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨i, -, -, rfl⟩ := ωSequence.mem_extract_iff.mp hv
  refine ⟨Language.mem_reverse.mp (h _).1, ?_⟩
  rw [ne_eq, List.reverse_eq_nil_iff]
  exact (h _).2

/-- Read backwards, the head-marked segment of a factorization over the reversal of `M.accepts`
from inside word `j₁` to inside a later word `j₂`, taken at offsets where `M` reaches the same
state `q` on the reversed remainders of these words, runs the cut automaton from `q` to `q`. -/
private theorem cutDFA_evalFrom_reverse_extract [Inhabited α] {s : ωSequence (List α)}
    (h : ∀ k, s k ∈ Language.reverse (M.accepts : Set (List α)) ∧ s k ≠ [])
    {j₁ j₂ d₁ d₂ : ℕ} (hj : j₁ < j₂) (hd₁ : 0 < d₁) (hd₁' : d₁ < (s j₁).length) (hd₂ : 0 < d₂)
    (hd₂' : d₂ < (s j₂).length) {q : σ}
    (hq₁ : M.evalFrom M.start ((s j₁).drop d₁).reverse = q)
    (hq₂ : M.evalFrom M.start ((s j₂).drop d₂).reverse = q) :
    (pairDFA.cutDFA M).evalFrom (some (some q))
      ((s.map markFirst).flatten.extract (s.cumLen j₁ + d₁) (s.cumLen j₂ + d₂)).reverse =
        some (some q) := by
  have hs : ∀ k, 0 < (s k).length := fun k => List.length_pos_iff.mpr (h k).2
  have hs' : ∀ k, 0 < ((s.map markFirst) k).length := fun k => by
    rw [ωSequence.get_map, length_markFirst]; exact hs k
  have hm := (ωSequence.cumLen_strictMono hs).monotone (show j₁ + 1 ≤ j₂ from hj)
  have hA := ωSequence.extract_flatten_cumLen_add hs' j₁ (x := d₁) (y := (s j₁).length) hd₁'.le
    (by rw [ωSequence.get_map, length_markFirst])
  rw [cumLen_map_markFirst, ← ωSequence.cumLen_succ, ωSequence.get_map,
    List.take_of_length_le (by rw [length_markFirst]), drop_markFirst _ hd₁] at hA
  have hB := ωSequence.extract_flatten_cumLen hs' (show j₁ + 1 ≤ j₂ from hj)
  rw [cumLen_map_markFirst, ← ωSequence.map_extract] at hB
  have hC := ωSequence.extract_flatten_cumLen_add hs' j₂ (Nat.zero_le d₂)
    (by rw [ωSequence.get_map, length_markFirst]; exact hd₂'.le)
  rw [cumLen_map_markFirst, add_zero, ωSequence.get_map, List.drop_zero,
    take_markFirst _ hd₂] at hC
  have h₁ : s.cumLen j₁ + d₁ ≤ s.cumLen (j₁ + 1) := by rw [ωSequence.cumLen_succ]; omega
  have hrev : (((s j₁).drop d₁).map (·, false)).reverse = ((s j₁).drop d₁).reverse.map (·, false) :=
    List.map_reverse.symm
  have hne₁ : ((s j₁).drop d₁).reverse ≠ [] := by
    rw [ne_eq, List.reverse_eq_nil_iff, ← ne_eq, ← List.length_pos_iff, List.length_drop]
    omega
  have hne₂ : ((s j₂).take d₂).reverse ≠ [] := by
    rw [ne_eq, List.reverse_eq_nil_iff, ← ne_eq, ← List.length_pos_iff, List.length_take]
    omega
  rw [← ωSequence.append_extract_extract h₁ (hm.trans (Nat.le_add_right _ _)),
    ← ωSequence.append_extract_extract hm (Nat.le_add_right _ d₂), hA, hB, hC,
    List.reverse_append, List.reverse_append, reverse_markFirst, reverse_flatten_map_markFirst,
    DFA.evalFrom_of_append, cutDFA_evalFrom_markLast_append_encodeCuts M (some q) hne₂ ?_
      (mem_reverse_map_reverse_extract M h _ _), hrev, cutDFA_evalFrom_map_false M none hne₁,
    Option.getD_none, hq₁]
  rw [Option.getD_some, ← hq₂, ← DFA.evalFrom_of_append, ← List.reverse_append,
    List.take_append_drop]
  exact Language.mem_reverse.mp (h _).1

/-- Read backwards, the head-marked words `a, …, b - 1` of a factorization over the reversal of
`M.accepts` run the cut automaton from a factor end to a factor end. -/
private theorem cutDFA_evalFrom_reverse_extract_cumLen [Inhabited α] {s : ωSequence (List α)}
    (h : ∀ k, s k ∈ Language.reverse (M.accepts : Set (List α)) ∧ s k ≠ []) {a b : ℕ}
    (hab : a ≤ b) : (pairDFA.cutDFA M).evalFrom (some none)
      ((s.map markFirst).flatten.extract (s.cumLen a) (s.cumLen b)).reverse = some none := by
  have hs' : ∀ k, 0 < ((s.map markFirst) k).length := fun k => by
    rw [ωSequence.get_map, length_markFirst]; exact List.length_pos_iff.mpr (h k).2
  have hE := ωSequence.extract_flatten_cumLen hs' hab
  rw [cumLen_map_markFirst, ← ωSequence.map_extract] at hE
  rw [hE, reverse_flatten_map_markFirst]
  exact cutDFA_evalFrom_encodeCuts M (mem_reverse_map_reverse_extract M h _ _)

/-- A disjoint cycle from a word that marks both tracks, marks no letter on both tracks, runs the
cut automaton on the first track from a factor end to a factor end, and runs it on the second
track from some state `q` back to `q`. -/
private theorem hasDisjointCycle_of_run {z : List (α × Bool × Bool)} (q : σ)
    (h₁ : z.any trackMark₁ = true) (h₂ : z.any trackMark₂ = true)
    (h₃ : (z.any fun x => trackMark₁ x && trackMark₂ x) = false)
    (hr₁ : (pairDFA.cutDFA M).evalFrom (some none) (z.map track₁) = some none)
    (hr₂ : (pairDFA.cutDFA M).evalFrom (some (some q)) (z.map track₂) = some (some q)) :
    HasDisjointCycle M := by
  refine ⟨((some none, some (some q)), ⟨true⟩), rfl, by simp [pairCut₂], z, ?_⟩
  rw [zetaDFA_evalFrom, pairDFA_evalFrom, h₁, h₂, h₃]
  simp only [pairCut₁, pairCut₂]
  rw [hr₁, hr₂, show pairDFA.divergeDFA.evalFrom (⟨true⟩ : ULift.{v} Bool) z = ⟨true⟩ from
      markSeenDFA_evalFrom _ true z]
  rfl

/-- Two factorizations of the same ω-word over a uniquely decodable language with different
first words: every factor end of the first lies strictly inside a word of the second. -/
private theorem exists_cumLen_add_pos [Inhabited α] {S : Set (List α)}
    (hud : IsUniquelyDecodable S) {ls ls' : ωSequence (List α)} (h : ∀ k, ls k ∈ S)
    (h' : ∀ k, ls' k ∈ S) (hf : ls.flatten = ls'.flatten) (h0 : ls 0 ≠ ls' 0) (k : ℕ) :
    ∃ j d, 0 < d ∧ d < (ls' j).length ∧ ls.cumLen (k + 1) = ls'.cumLen j + d := by
  have hpos' : ∀ k, 0 < (ls' k).length := fun k =>
    List.length_pos_iff.mpr fun h₀ => hud.epsilon_notMem (h₀ ▸ h' k)
  obtain ⟨j, d, hd, hjd⟩ := ωSequence.exists_cumLen_add_eq hpos' (ls.cumLen (k + 1))
  refine ⟨j, d, Nat.pos_of_ne_zero fun hd0 => ?_, hd, hjd.symm⟩
  subst hd0
  exact false_of_cumLen_eq hud h h' hf h0 (Nat.succ_pos k) hjd.symm

/-- Two factorizations over the reversal of `M.accepts` of the same ω-word with different first
words give a disjoint cycle. Read backwards, they are two factorizations over `M.accepts` of a
left-infinite word without a common factor end. Each factor end of the first lies inside a word
of the second; pigeonhole on the state of `M` on the reversed remainder of that word gives two
such factor ends with the same state, far enough apart, and the segment between them, read
backwards, is the cycle. -/
private theorem hasDisjointCycle_of_reverse [Inhabited α] [Finite σ]
    (hud : IsUniquelyDecodable (Language.reverse (M.accepts : Set (List α))))
    {ls ls' : ωSequence (List α)} (h : ∀ k, ls k ∈ Language.reverse (M.accepts : Set (List α)))
    (h' : ∀ k, ls' k ∈ Language.reverse (M.accepts : Set (List α)))
    (hf : ls.flatten = ls'.flatten) (h0 : ls 0 ≠ ls' 0) : HasDisjointCycle M := by
  have hh : ∀ k, ls k ∈ Language.reverse (M.accepts : Set (List α)) ∧ ls k ≠ [] := fun k =>
    ⟨h k, fun h₀ => hud.epsilon_notMem (h₀ ▸ h k)⟩
  have hh' : ∀ k, ls' k ∈ Language.reverse (M.accepts : Set (List α)) ∧ ls' k ≠ [] := fun k =>
    ⟨h' k, fun h₀ => hud.epsilon_notMem (h₀ ▸ h' k)⟩
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (hh k).2
  have hpos' : ∀ k, 0 < (ls' k).length := fun k => List.length_pos_iff.mpr (hh' k).2
  choose J D hD0 hDl hJD using exists_cumLen_add_pos hud h h' hf h0
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber fun k =>
    M.evalFrom M.start ((ls' (J k)).drop (D k)).reverse
  have hs := Set.infinite_coe_iff.mp hq
  obtain ⟨k₁, hk₁⟩ := hs.nonempty
  obtain ⟨k₂, hk₂, hgt⟩ := hs.exists_gt (k₁ + ls'.cumLen (J k₁ + 1))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk₁ hk₂
  have hm := ωSequence.cumLen_strictMono hpos
  have hid₁ : k₁ + 1 ≤ ls.cumLen (k₁ + 1) := hm.id_le _
  have hid₂ : k₂ + 1 ≤ ls.cumLen (k₂ + 1) := hm.id_le _
  have hlt : ∀ k, ls.cumLen (k + 1) < ls'.cumLen (J k + 1) := fun k => by
    rw [hJD k, ωSequence.cumLen_succ]; have := hDl k; omega
  have hJ₁₂ : J k₁ < J k₂ := by
    by_contra hle
    have := (ωSequence.cumLen_strictMono hpos').monotone (show J k₂ + 1 ≤ J k₁ + 1 by omega)
    have := hlt k₂
    omega
  have hC₁₂ : ls.cumLen (k₁ + 1) < ls.cumLen (k₂ + 1) := hm (by omega)
  let X : ωSequence (α × Bool × Bool) := ⟨fun n => (((ls.map markFirst).flatten n).1,
    ((ls.map markFirst).flatten n).2, ((ls'.map markFirst).flatten n).2)⟩
  have hmem : ∀ x, x ∈ (X.extract (ls.cumLen (k₁ + 1)) (ls.cumLen (k₂ + 1))).reverse ↔
      ∃ n, ls.cumLen (k₁ + 1) ≤ n ∧ n < ls.cumLen (k₂ + 1) ∧ X n = x := fun x => by
    rw [List.mem_reverse, ωSequence.mem_extract_iff]
  have hmark : ∀ (s : ωSequence (List α)) (hs : ∀ k, 0 < (s k).length) k,
      ((s.map markFirst).flatten (s.cumLen k)).2 = true := fun s hs k => by
    have := flatten_map_markFirst_cumLen_add hs k (hs k)
    rw [add_zero] at this
    rw [this]
    rfl
  refine hasDisjointCycle_of_run M q (List.any_eq_true.mpr ⟨_, (hmem _).mpr
    ⟨_, le_rfl, hC₁₂, rfl⟩, hmark ls hpos _⟩) (List.any_eq_true.mpr ⟨_, (hmem _).mpr
    ⟨_, (hlt k₁).le, by omega, rfl⟩, hmark ls' hpos' (J k₁ + 1)⟩)
    (List.any_eq_false.mpr fun x hx hx' => ?_) ?_ ?_
  · obtain ⟨n, hn₁, hn₂, rfl⟩ := (hmem x).mp hx
    simp only [Bool.and_eq_true] at hx'
    obtain ⟨a, rfl⟩ := exists_cumLen_of_snd_flatten_markFirst hpos hx'.1
    obtain ⟨b, hb⟩ := exists_cumLen_of_snd_flatten_markFirst hpos' hx'.2
    exact false_of_cumLen_eq hud h h' hf h0 (Nat.pos_of_ne_zero fun ha => by
      subst ha; rw [ωSequence.cumLen_zero] at hn₁; omega) hb
  · rw [List.map_reverse, ωSequence.map_extract,
      show X.map track₁ = (ls.map markFirst).flatten from ωSequence.ext fun n => rfl]
    exact cutDFA_evalFrom_reverse_extract_cumLen M hh (by omega)
  · rw [List.map_reverse, ωSequence.map_extract,
      show X.map track₂ = (ls'.map markFirst).flatten from ωSequence.ext fun n => Prod.ext (by
        change ((ls.map markFirst).flatten _).1 = ((ls'.map markFirst).flatten _).1
        rw [fst_flatten_map_markFirst hpos, fst_flatten_map_markFirst hpos', hf]) rfl,
      hJD k₁, hJD k₂]
    exact cutDFA_evalFrom_reverse_extract M hh' hJ₁₂ (hD0 k₁) (hDl k₁) (hD0 k₂) (hDl k₂) hk₁ hk₂

/-- Unique decodability and no disjoint cycle give the `(−ω)`-code property. -/
private theorem isNegOmegaCode_of_not_hasDisjointCycle [Inhabited α] [Finite σ]
    (hud : IsUniquelyDecodable (M.accepts : Set (List α))) (hc : ¬HasDisjointCycle M) :
    IsNegOmegaCode (M.accepts : Set (List α)) := by
  have hudR : IsUniquelyDecodable (Language.reverse (M.accepts : Set (List α))) :=
    (isUniquelyDecodable_reverse_iff _).mpr hud
  unfold IsNegOmegaCode
  refine ⟨hudR.epsilon_notMem, fun ls₀ ls₀' h₀ h₀' hf₀ => ?_⟩
  by_contra hne
  obtain ⟨j, hf, h0⟩ := exists_drop_ne hudR.epsilon_notMem h₀ h₀' hf₀ hne
  exact hc (hasDisjointCycle_of_reverse M hudR (ls := ls₀.drop j) (ls' := ls₀'.drop j)
    (fun k => h₀ _) (fun k => h₀' _) hf
    (by simpa [ωSequence.get_drop] using h0))

/-! ### A sufficient condition for ζ-codes -/

/-- **ζ-codes recognized by automata, a sufficient condition** (original). If `M.accepts` is a
code and `pairDFA M` has no disjoint cycle, then `M.accepts` is a ζ-code. Both hypotheses are
decidable (`instDecidableIsUniquelyDecodableAccepts`, `instDecidableHasDisjointCycle`). -/
theorem isZetaCode_accepts_of_not_hasDisjointCycle [Inhabited α] [Finite σ]
    (hud : IsUniquelyDecodable (M.accepts : Set (List α))) (hc : ¬HasDisjointCycle M) :
    IsZetaCode (M.accepts : Set (List α)) := by
  have hω := isOmegaCode_of_not_hasDisjointCycle M hud hc
  have hnω := isNegOmegaCode_of_not_hasDisjointCycle M hud hc
  refine ⟨hω.1, fun y φ hφ φ' hφ' => ?_⟩
  by_contra hne
  have hK : ∀ u ∈ (M.accepts : Set (List α)), u ≠ [] := fun u hu h0 => hω.1 (h0 ▸ hu)
  have hφne : ∀ i, φ i ≠ [] := fun i => hK _ (hφ.1 i)
  have hφne' : ∀ i, φ' i ≠ [] := fun i => hK _ (hφ'.1 i)
  obtain ⟨j, hj⟩ := hφ.2
  obtain ⟨j', hj'⟩ := hφ'.2
  obtain ⟨p, r, -, hr⟩ := exists_shift_of_position hφne' (j - j')
  have hal : ∀ i : ℤ, zetaFlatten (fun i => φ' (p + i)) (r + i) = zetaFlatten φ i := fun i => by
    rw [hr, hj', hj]
    congr 1
    omega
  refine hc (hasDisjointCycle_of_offset M (ls := ⟨fun k => φ k⟩) (ls' := ⟨fun k => φ' (p + k)⟩)
    (r := r) (fun k => ⟨hφ.1 k, hφne k⟩) (fun k => ⟨hφ'.1 _, hφne' _⟩) (fun n => ?_)
    (fun n hn => ?_))
  · have := hal n
    exact this
  · by_contra hn'
    rw [Bool.not_eq_false] at hn'
    obtain ⟨a, ha⟩ := exists_cumLen_of_snd_flatten (fun k => hφne k) hn
    obtain ⟨b, hb⟩ := exists_cumLen_of_snd_flatten (ls := ⟨fun k => φ' (p + k)⟩)
      (fun k => hφne' _) hn'
    refine hne (exists_shift_eq_of_zetaFlatten_eq hω hnω hφ.1 hφ'.1 (p := (a + 1 : ℕ))
      (p' := p + (b + 1 : ℕ)) (funext fun i => ?_))
    have hb' := zetaFlatten_natCast_add (φ := fun i => φ' (p + i)) (fun i => hφne' _) (b + 1) i
    simp only [add_assoc] at hb' ⊢
    rw [zetaFlatten_natCast_add hφne, hb', ← ha, ← hb, ← hal]
    congr 1
    push_cast
    omega

/-! ### The condition applies -/

/-- An automaton for `{101, 01}` over `Bool`. -/
private def oneZeroOneDFA : DFA Bool (Fin 5) where
  step p a := if p = 0 then (if a then 1 else 2) else if p = 1 ∧ a = false then 2
    else if p = 2 ∧ a = true then 3 else 4
  start := 0
  accept := {p | p = 3}

private instance : DecidablePred (· ∈ oneZeroOneDFA.accept) :=
  fun p => inferInstanceAs (Decidable (p = 3))

private theorem mem_accepts_oneZeroOneDFA (w : List Bool) :
    w ∈ oneZeroOneDFA.accepts ↔ w = [true, false, true] ∨ w = [false, true] := by
  have h4 : ∀ w, oneZeroOneDFA.evalFrom 4 w = 4 := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, show oneZeroOneDFA.step 4 a = 4 by cases a <;> rfl, ih]
  change oneZeroOneDFA.evalFrom 0 w = 3 ↔ _
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, w⟩⟩⟩⟩
  · decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> cases c <;> decide
  · have hs : oneZeroOneDFA.evalFrom 0 [a, b, c, d] = 4 := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [show a :: b :: c :: d :: w = [a, b, c, d] ++ w from rfl, DFA.evalFrom_of_append, hs, h4]
    simp

/-- **The condition applies** (original). The automaton of the code `{101, 01}` over `Bool`
(Example 3.1(3), p. 526) has no disjoint cycle (checked by `decide +kernel`), so
`isZetaCode_accepts_of_not_hasDisjointCycle` applies to it. -/
theorem exists_isUniquelyDecodable_not_hasDisjointCycle :
    ∃ (M : DFA Bool (Fin 5)) (_ : DecidablePred (· ∈ M.accept)),
      (M.accepts : Set (List Bool)) = {[true, false, true], [false, true]} ∧
        IsUniquelyDecodable (M.accepts : Set (List Bool)) ∧ ¬HasDisjointCycle M := by
  have hK : (oneZeroOneDFA.accepts : Set (List Bool)) = {[true, false, true], [false, true]} :=
    Set.ext fun w => (mem_accepts_oneZeroOneDFA w).trans Iff.rfl
  refine ⟨oneZeroOneDFA, inferInstance, hK, ?_, by decide +kernel⟩
  rw [hK]
  exact isOmegaCode_oneZeroOne_zeroOne.isUniquelyDecodable

/-! ### The condition is not necessary -/

/-- An automaton for `{00}` over `Bool`. -/
private def zeroZeroDFA : DFA Bool (Fin 4) where
  step p a := if a = false ∧ p < 2 then p + 1 else 3
  start := 0
  accept := {p | p = 2}

private instance : DecidablePred (· ∈ zeroZeroDFA.accept) :=
  fun p => inferInstanceAs (Decidable (p = 2))

private theorem mem_accepts_zeroZeroDFA (w : List Bool) :
    w ∈ zeroZeroDFA.accepts ↔ w = [false, false] := by
  have h3 : ∀ w, zeroZeroDFA.evalFrom 3 w = 3 := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, show zeroZeroDFA.step 3 a = 3 by cases a <;> rfl, ih]
  change zeroZeroDFA.evalFrom 0 w = 2 ↔ _
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide
  · have hs : zeroZeroDFA.evalFrom 0 [a, b, c] = 3 := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [show a :: b :: c :: w = [a, b, c] ++ w from rfl, DFA.evalFrom_of_append, hs, h3]
    simp

/-- **The condition is not necessary** (original). `{00}` is a ζ-code, but its automaton has a
disjoint cycle: on `⋯000⋯` the factorizations cut at the even and at the odd positions, which are
shifts of each other. -/
theorem exists_isZetaCode_hasDisjointCycle :
    ∃ (M : DFA Bool (Fin 4)) (_ : DecidablePred (· ∈ M.accept)),
      IsZetaCode (M.accepts : Set (List Bool)) ∧ HasDisjointCycle M := by
  refine ⟨zeroZeroDFA, inferInstance, ⟨fun h => by simpa using (mem_accepts_zeroZeroDFA []).mp h,
    fun y φ hφ φ' hφ' => ⟨0, fun i => ?_⟩⟩, ((some none, some (some 1)), ⟨true⟩), rfl, by simp,
    [(false, false, true), (false, true, false)], by decide +kernel⟩
  rw [(mem_accepts_zeroZeroDFA _).mp (hφ.1 i), (mem_accepts_zeroZeroDFA _).mp (hφ'.1 (0 + i))]

end Cslib.Language
