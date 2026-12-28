/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsSID
public import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationLeOmega
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten

/-!
# Remark 4.1 over P-channels of the `𝓘(X^{≤ω})` model

[JurgensenKonstantinidis1997, Remark 4.1, p. 538] states, without proof, that under the
hypotheses of Definition 4.4 (`η ∈ {*, ≤ω}`), if `K` is right `(γ, η)`-decodable then the
factorization `(x)(w')` is `γ`-admissible for `(u)(w)`; the source assumes P-channels throughout
§4 (Definition 3.3, p. 524). Admissibility (Definition 3.2, p. 523) asks the relation for every
block of factors at all times `(n, n')` at which `x w'` is received for `u w`, not only at some
times. This file refutes the remark for the P-channels of the channel model `Channel`, which acts
on finite and right-infinite word schemata (`𝓘(X^{≤ω})`, `Channel.IsPChannel`), and proves what
does hold. Remark 4.1 for P-channels in the sense of Definition 3.3, which act on `𝓘(X^♦)`,
remains open here (see the limitation below).

The P-channel of the counterexample, `Channel.onesLateEven`, transmits every input unchanged at
any time, may insert words of `1`s into a nonempty input at the time of sending, and may insert
words of `1`s of even length into a nonempty input one time unit late. For the code `{0}`, with
`u = u' = 0`, `x = 01`, `v = 0^d`, `y = 1 0^d 1`, `w = 0^d` and `w' = 1 0^d 1 1`, all hypotheses of
Definition 4.4 hold, but `x w' = 0 11 0^d 11` is received one time unit late (two insertions of
`11`), while `01` is never received one time unit late for `0`. That the channel is a P-channel
holds, on `𝓘(X^{≤ω})`, for a family of such channels, `Channel.timedInsertion Q₀ Q₁`: `𝒫₁`
holds because a late insertion is also an insertion at the time of sending (`Q₁ ⊆ Q₀`), so the
output factorization of a late insertion can be chosen to split it into late insertions. The
channels are built on the error patterns of the SID channels (`SIDPattern`).

Limitation: Definition 3.3 lets P-channels act on instances of all word types, including left-
and bi-infinite ones (`𝓘(X^♦)`), while the channel model here (`Channel`) covers finite and
right-infinite word schemata only. Since the P-channel appears existentially in the
counterexample, restricting Definition 3.3 to `𝓘(X^{≤ω})` weakens the hypothesis on `γ`, so the
counterexample refutes Remark 4.1 only for `Channel.IsPChannel`, not for Definition 3.3
P-channels. Moreover `onesLateEven` has no extension to a Definition 3.3 P-channel on
`𝓘(X^♦)` (argument not formalized here): `([01, 0] | [0, 0])` holds, so `𝒫₂` with left context
`0^{-ω}` and right context `0^ω` gives `([0^{-ω} 0 1 0^ω, 0] | [0^ζ, 0])`; as `[0^ζ, m] = [0^ζ, 0]`
for every `m`, this holds at every input time. `𝒫₁` for the factorization `⋯(0)(0)(0)⋯` of `0^ζ`
over `{0}` gives an admissible factorization of the output whose factors are finite outputs of
`0`, one of which contains the single `1`; admissibility on that factor at input time one less
gives, by stationarity, `([φ'(j₀), 1] | [0, 0])` with an odd number of `1`s in `φ'(j₀)`,
while one time unit late the channel keeps the parity of the number of `1`s. The source notes
(p. 524) that time "should not be interpreted as physical time" and that insertion and deletion
channels do not depend on the output time; channels that ignore times are likely the intended
setting of the remark, but Definition 3.3 does not require it.

What holds over every channel is the reading in the paragraph after the remark: `u = u'`, and
`x`, `w'` and `x w'` are outputs on `u`, `w` and `u w` at some times
(`Channel.IsRightDecodable.mem_outputs`, `Channel.IsRightDecodableLeOmega.mem_outputs`). Over
channels that ignore times, the remark holds as stated (`Channel.IsRightDecodable.isAdmissibleFor`
in ChannelSynchronization for `η = *`, `Channel.IsRightDecodableLeOmega.isAdmissibleForTail` here
for `η = ≤ω`). All proofs and counterexamples here are original.

## Main definitions

* `Channel.timedInsertion Q₀ Q₁`: insertions of words satisfying `Q₀` at the time of sending
  and of words satisfying `Q₁` one time unit late.
* `Channel.onesLateEven`: `timedInsertion` with words of `1`s, of even length when late.

## Main results

* `Channel.isPChannel_timedInsertion`: `timedInsertion Q₀ Q₁` is a P-channel when `Q₀ λ`, `Q₁ λ`
  and `Q₁ ⊆ Q₀`.
* `Channel.exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable`: Remark 4.1 fails for
  `η = *` over `Channel.IsPChannel` (`𝓘(X^{≤ω})`): for every delay `d ≥ 1`, a P-channel of that
  model, a `(γ, *)`-correcting code that is right
  `(γ, *)`-decodable with every positive delay, and data with delay `d` for which `(x)(w')` is
  not `γ`-admissible for `(u)(w)`.
* `Channel.exists_isPChannel_not_isAdmissibleForTail_of_isRightDecodableLeOmega`: the same for
  `η = ≤ω`.
* `Channel.IsRightDecodable.mem_outputs`, `Channel.IsRightDecodableLeOmega.mem_outputs`: Remark
  4.1 up to the times, over every channel.
* `Channel.IsRightDecodableLeOmega.isAdmissibleForTail`: Remark 4.1 for `η = ≤ω` over channels
  that ignore times.

The source's Definition 4.4 takes `d ∈ ℕ`, the positive integers (p. 516). The code `{0}` is not
right `(γ, *)`-decodable with delay `0` over `onesLateEven` (for `w = λ`, the outputs `01` and
`011` of `0` differ by a trailing `1`), so the counterexample is stated for `d ≥ 1`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§3–4.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

/-! ### Insertion patterns -/

namespace SIDEdit

/-- The edit inserts a word satisfying `Q` before its symbol, and neither deletes nor
substitutes it. -/
def IsInsertion (Q : List α → Prop) (x : SIDEdit α) : Prop :=
  x.del = false ∧ x.sub = none ∧ Q x.ins

theorem isInsertion_default {Q : List α → Prop} (hQ : Q []) :
    (default : SIDEdit α).IsInsertion Q :=
  ⟨rfl, rfl, hQ⟩

theorem IsInsertion.apply_eq {Q : List α → Prop} {x : SIDEdit α} (h : x.IsInsertion Q) (a : α) :
    x.apply a = x.ins ++ [a] := by
  simp [apply, h.1, h.2.1]

end SIDEdit

namespace SIDPattern

/-- Every edit of the pattern inserts a word satisfying `Q` and neither deletes nor
substitutes. -/
def IsInsertion (Q : List α → Prop) (e : SIDPattern α) : Prop :=
  ∀ k, (e k).IsInsertion Q

variable {Q : List α → Prop} {e : SIDPattern α}

theorem IsInsertion.mono {Q' : List α → Prop} (h : e.IsInsertion Q) (hQ : ∀ s, Q s → Q' s) :
    e.IsInsertion Q' :=
  fun k => ⟨(h k).1, (h k).2.1, hQ _ (h k).2.2⟩

theorem IsInsertion.comp_add (h : e.IsInsertion Q) (o : ℕ) :
    IsInsertion Q fun k => e (k + o) :=
  fun k => h (k + o)

theorem IsInsertion.cut (hQ : Q []) (h : e.IsInsertion Q) (n : ℕ) : (e.cut n).IsInsertion Q :=
  fun k => by
    unfold SIDPattern.cut
    split_ifs
    · exact h k
    · exact SIDEdit.isInsertion_default hQ

theorem IsInsertion.truncate (hQ : Q []) (h : e.IsInsertion Q) (n : ℕ) :
    (e.truncate n).IsInsertion Q :=
  fun k => by
    unfold SIDPattern.truncate
    split_ifs
    · exact h k
    · exact ⟨rfl, rfl, (h n).2.2⟩
    · exact SIDEdit.isInsertion_default hQ

theorem IsInsertion.shiftRight (hQ : Q []) (h : e.IsInsertion Q) (o : ℕ) :
    (e.shiftRight o).IsInsertion Q :=
  fun k => by
    unfold SIDPattern.shiftRight
    split_ifs
    · exact SIDEdit.isInsertion_default hQ
    · exact h _

theorem IsInsertion.edit_inf [Inhabited α] (h : e.IsInsertion Q) (s : ωSequence α) :
    e.edit (.inf s) = .inf (ωSequence.flatten ⟨fun k => (e k).ins ++ [s k]⟩) := by
  have hs : (⟨fun k => (e k).apply (s k)⟩ : ωSequence (List α)) =
      ⟨fun k => (e k).ins ++ [s k]⟩ :=
    ωSequence.ext fun k => (h k).apply_eq (s k)
  simp only [edit, hs]
  exact WordSchema.flatten_inf_of_forall_ne_nil fun k => by simp

end SIDPattern

/-! ### Insertion into nonempty words -/

namespace WordSchema

private theorem pos_atTime_of_ne_nil {y : WordSchema α} (hy : y ≠ .fin []) (n : ℤ) :
    (y.atTime n).pos = n := by
  rcases y with ((_ | ⟨a, w⟩) | s)
  · exact absurd rfl hy
  · rfl
  · rfl

private theorem fin_append_append_ne_nil (u : List α) {v : WordSchema α} (hv : v ≠ .fin [])
    (w : WordSchema α) : WordSchema.fin u ++ v ++ w ≠ .fin [] := by
  rcases v with (x | s) <;> rcases w with (z | t)
  · simp only [fin_append_fin, ne_eq, fin.injEq, List.append_eq_nil_iff, not_and]
    exact fun h _ => hv (by rw [h.2])
  · simp [fin_append_fin, fin_append_inf]
  · exact fun h => by cases h
  · exact fun h => by cases h

end WordSchema

/-- `y'` arises from the nonempty word schema `y` by inserting, before each symbol and after the
end of a finite `y`, a word satisfying `Q`. -/
def IsInsertionOutput [Inhabited α] (Q : List α → Prop) (y y' : WordSchema α) : Prop :=
  y ≠ .fin [] ∧ ∃ e : SIDPattern α, e.IsInsertion Q ∧ y' = e.edit y

namespace IsInsertionOutput

variable [Inhabited α] {Q : List α → Prop} {y y' : WordSchema α}

theorem mono {Q' : List α → Prop} (h : IsInsertionOutput Q y y') (hQ : ∀ s, Q s → Q' s) :
    IsInsertionOutput Q' y y' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1.mono hQ, h.2.choose_spec.2⟩

theorem ne_nil (h : IsInsertionOutput Q y y') : y' ≠ .fin [] := by
  obtain ⟨hy, e, he, rfl⟩ := h
  rcases y with ((_ | ⟨a, w⟩) | s)
  · exact absurd rfl hy
  · simp [SIDPattern.edit, SIDPattern.editList, (he 0).apply_eq]
  · simp [he.edit_inf]

theorem isFin_iff (h : IsInsertionOutput Q y y') : y'.IsFin ↔ y.IsFin := by
  obtain ⟨-, e, he, rfl⟩ := h
  rcases y with (w | s)
  · simp [SIDPattern.edit, WordSchema.IsFin]
  · simp [he.edit_inf, WordSchema.IsFin]

/-- Insertions inside a context are insertions into the whole word. -/
theorem context (hQ : Q []) (u : List α) {v v' w : WordSchema α} (hv : v.IsFin ∨ w = .fin [])
    (h : IsInsertionOutput Q v v') :
    IsInsertionOutput Q (.fin u ++ v ++ w) (.fin u ++ v' ++ w) := by
  obtain ⟨hne, e, he, rfl⟩ := h
  refine ⟨WordSchema.fin_append_append_ne_nil u hne w, ?_⟩
  cases v with
  | fin x =>
    refine ⟨(e.truncate x.length).shiftRight u.length, (he.truncate hQ _).shiftRight hQ _, ?_⟩
    rw [WordSchema.fin_append_assoc, WordSchema.fin_append_assoc, SIDPattern.edit_shiftRight,
      SIDPattern.edit_truncate]
  | inf s =>
    obtain rfl : w = .fin [] := hv.resolve_left id
    exact ⟨e.shiftRight u.length, he.shiftRight hQ _, by
      simp only [WordSchema.append_nil, SIDPattern.edit_shiftRight]⟩

end IsInsertionOutput

/-- A block of a factorization into nonempty words has a nonempty concatenation. -/
private theorem flatten_segment_ne_nil [Inhabited α] {φ : WordSchema (List α)}
    (hφ : φ.Forall (· ≠ [])) {s : ℕ} {p : Option ℕ} (hb : φ.IsBlock s p) :
    (φ.segment s p).flatten ≠ .fin [] := by
  rcases φ with (L | f)
  · cases p with
    | none => exact hb.elim
    | some p =>
      obtain ⟨hp, hsp⟩ := hb
      have hs : s < L.length := by omega
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have hne : L[s] ≠ [] := hφ _ (List.getElem_mem hs)
      simp only [WordSchema.segment, WordSchema.flatten, ne_eq, WordSchema.fin.injEq,
        List.flatten_eq_nil_iff, not_forall]
      refine ⟨L[s], ?_, hne⟩
      have h0 := List.getElem_mem (l := List.take (p + 1) (List.drop s L)) (n := 0)
        (by simp; omega)
      rw [List.getElem_take, List.getElem_drop] at h0
      simpa using h0
  · have hne : ∀ k, f k ≠ [] := hφ
    cases p with
    | some p =>
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have : 0 < p := hb; omega⟩
      simp only [WordSchema.segment, WordSchema.flatten, ne_eq, WordSchema.fin.injEq, take_succ,
        List.flatten_cons, List.append_eq_nil_iff, not_and]
      intro h
      exact absurd h (by simpa [ωSequence.head, get_drop] using hne s)
    | none =>
      have hd : ∀ k, (f.drop s) k ≠ [] := fun k => by rw [get_drop]; exact hne _
      simp [WordSchema.segment, WordSchema.flatten_inf_of_forall_ne_nil hd]

/-- Splitting an insertion along a factorization with nonempty factors: the output
factorization of `SIDPattern.exists_split`, every block of which arises from the corresponding
block of input factors by insertion. -/
theorem SIDPattern.IsInsertion.exists_split [Inhabited α] {Q : List α → Prop} (hQ : Q [])
    {e : SIDPattern α} (he : e.IsInsertion Q) {φ : WordSchema (List α)}
    (hφ : φ.Forall (· ≠ [])) (hφne : φ ≠ .fin []) :
    ∃ φ' : WordSchema (List α), φ'.flatten = e.edit φ.flatten ∧ φ.SameIndex φ' ∧
      ∀ s p, φ.IsBlock s p →
        IsInsertionOutput Q (φ.segment s p).flatten (φ'.segment s p).flatten := by
  obtain ⟨φ', hflat, hidx, hseg⟩ := SIDPattern.exists_split (fun _ o h => h.comp_add o)
    (fun _ n h => h.cut hQ n) he hφ hφne
  exact ⟨φ', hflat, hidx, fun s p hb => ⟨flatten_segment_ne_nil hφ hb, hseg s p hb⟩⟩

/-! ### Channels whose insertions depend on the delay -/

namespace Channel

/-- The channel that outputs every input unchanged at any time, the input with words
satisfying `Q₀` inserted at the time it was sent, and the input with words satisfying `Q₁`
inserted one time unit later. Nothing is inserted into the empty word. -/
def timedInsertion [Inhabited α] (Q₀ Q₁ : List α → Prop) : Channel α := fun i' i =>
  i'.schema = i.schema ∨ (i'.pos = i.pos ∧ IsInsertionOutput Q₀ i.schema i'.schema) ∨
    (i'.pos = i.pos + 1 ∧ IsInsertionOutput Q₁ i.schema i'.schema)

variable [Inhabited α] {Q₀ Q₁ : List α → Prop}

theorem timedInsertion_atTime_iff {y y' : WordSchema α} (hy : y ≠ .fin []) {n n' : ℤ} :
    timedInsertion Q₀ Q₁ (y'.atTime n') (y.atTime n) ↔
      y' = y ∨ (n' = n ∧ IsInsertionOutput Q₀ y y') ∨ (n' = n + 1 ∧ IsInsertionOutput Q₁ y y') := by
  simp only [timedInsertion, WordSchema.schema_atTime]
  by_cases hy' : y' = .fin []
  · have h : ∀ Q, ¬IsInsertionOutput Q y y' := fun Q h => h.ne_nil hy'
    simp [h]
  · rw [WordSchema.pos_atTime_of_ne_nil hy, WordSchema.pos_atTime_of_ne_nil hy']

theorem timedInsertion_of_isInsertionOutput₀ {y y' : WordSchema α} (h : IsInsertionOutput Q₀ y y')
    (n : ℤ) :
    timedInsertion Q₀ Q₁ (y'.atTime n) (y.atTime n) :=
  (timedInsertion_atTime_iff h.1).mpr (.inr (.inl ⟨rfl, h⟩))

theorem timedInsertion_of_isInsertionOutput₁ {y y' : WordSchema α} (h : IsInsertionOutput Q₁ y y')
    (n : ℤ) :
    timedInsertion Q₀ Q₁ (y'.atTime (n + 1)) (y.atTime n) :=
  (timedInsertion_atTime_iff h.1).mpr (.inr (.inr ⟨rfl, h⟩))

theorem isStationary_timedInsertion : (timedInsertion Q₀ Q₁ : Channel α).IsStationary := by
  intro y y' n n'
  by_cases hy : y = .fin []
  · have h : ∀ Q, ¬IsInsertionOutput Q y y' := fun Q h => h.1 hy
    simp [timedInsertion, h]
  rw [timedInsertion_atTime_iff hy, timedInsertion_atTime_iff hy]
  constructor <;> rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
  all_goals first
    | exact .inl h
    | exact .inr (.inl ⟨by omega, h'⟩)
    | exact .inr (.inr ⟨by omega, h'⟩)

theorem preservesFiniteness_timedInsertion :
    (timedInsertion Q₀ Q₁ : Channel α).PreservesFiniteness := by
  rintro y y' ⟨n, n', h | ⟨-, h⟩ | ⟨-, h⟩⟩
  · simp only [WordSchema.schema_atTime] at h
    rw [h]
  · simpa using h.isFin_iff
  · simpa using h.isFin_iff

theorem emptyToEmpty_timedInsertion : (timedInsertion Q₀ Q₁ : Channel α).EmptyToEmpty :=
  fun _ _ => .inl rfl

/-- `𝒫₂`: insertions inside a context are insertions into the whole word, at the same times. -/
theorem isContextIndependent_timedInsertion (h₀ : Q₀ []) (h₁ : Q₁ []) :
    (timedInsertion Q₀ Q₁ : Channel α).IsContextIndependent := by
  intro u v v' w n n' hv h
  by_cases hv0 : v = .fin []
  · have hR : ∀ Q, ¬IsInsertionOutput Q v v' := fun Q h => h.1 hv0
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    · simp only [WordSchema.schema_atTime] at h
      exact .inl (by simp [h])
    · exact absurd (by simpa using h) (hR Q₀)
    · exact absurd (by simpa using h) (hR Q₁)
  rw [timedInsertion_atTime_iff hv0] at h
  rw [timedInsertion_atTime_iff (WordSchema.fin_append_append_ne_nil u hv0 w)]
  rcases h with rfl | ⟨rfl, hR⟩ | ⟨rfl, hR⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, hR.context h₀ u hv⟩)
  · exact .inr (.inr ⟨rfl, hR.context h₁ u hv⟩)

/-- `𝒫₁` when insertions one time unit late are also insertions at the same time: the output
factorization splits the insertion, choosing the late kind of insertion whenever the whole
output arises that way. -/
theorem hasAdmissibleFactorizations_timedInsertion (h₀ : Q₀ []) (h₁ : Q₁ [])
    (h₁₀ : ∀ s, Q₁ s → Q₀ s) :
    (timedInsertion Q₀ Q₁ : Channel α).HasAdmissibleFactorizations := by
  intro y y' hy Y hY φ hφY hφne hφy
  have hφ : φ.Forall (· ≠ []) := by
    rcases φ with (L | f)
    · exact fun x hx h => hY (h ▸ hφY x hx)
    · exact fun k h => hY (h ▸ hφY k)
  by_cases heq : y' = y
  · subst heq
    refine ⟨φ, ?_, hφy, ?_, fun n n' _ s p _ => .inl (by simp)⟩
    · have := WordSchema.forall_of_segment_one (R := fun a b => b = a) (P := (· ∈ Y))
        (by rcases φ with (L | f) <;> simp [WordSchema.SameIndex]) hφY fun _ _ => rfl
      rcases φ with (L | f)
      · exact fun x hx => by
          obtain ⟨x₀, hx₀, h⟩ := this x hx
          exact Set.mem_biUnion hx₀ ⟨0, 0, .inl (by simp [h])⟩
      · exact fun k => by
          obtain ⟨x₀, hx₀, h⟩ := this k
          exact Set.mem_biUnion hx₀ ⟨0, 0, .inl (by simp [h])⟩
    · rcases φ with (L | f) <;> simp [WordSchema.SameIndex]
  obtain ⟨Q, hQ, hQ₀, hQ₁, hR⟩ : ∃ Q : List α → Prop, Q [] ∧ (∀ s, Q s → Q₀ s) ∧
      (IsInsertionOutput Q₁ y y' → ∀ s, Q s → Q₁ s) ∧ IsInsertionOutput Q y y' := by
    by_cases h1 : IsInsertionOutput Q₁ y y'
    · exact ⟨Q₁, h₁, h₁₀, fun _ _ => id, h1⟩
    · obtain ⟨n, n', h⟩ := hy
      rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd (by simpa using h) heq
      · exact ⟨Q₀, h₀, fun _ => id, fun h' => absurd h' h1, by simpa using h⟩
      · exact absurd (by simpa using h) h1
  have hy0 := hR.1
  obtain ⟨-, e, he, rfl⟩ := hR
  subst hφy
  obtain ⟨φ', hflat, hidx, hseg⟩ := he.exists_split hQ hφ hφne
  refine ⟨φ', ?_, hflat, ⟨hidx, fun n n' hnn s p hb => ?_⟩⟩
  · have := WordSchema.forall_of_segment_one hidx hφY fun j hb => hseg j (some 1) hb
    have hout : ∀ x x', x ∈ Y → IsInsertionOutput Q (.fin x) (.fin x') →
        WordSchema.fin x' ∈ (timedInsertion Q₀ Q₁).outputsOf Y := fun x x' hx h =>
      Set.mem_biUnion hx ⟨0, 0, timedInsertion_of_isInsertionOutput₀ (h.mono hQ₀) 0⟩
    rcases φ' with (L' | f')
    · exact fun x' hx' => by
        obtain ⟨x, hx, h⟩ := this x' hx'
        exact hout x x' hx h
    · exact fun k => by
        obtain ⟨x, hx, h⟩ := this k
        exact hout x _ hx h
  have hR' := hseg s p hb
  rw [timedInsertion_atTime_iff hy0] at hnn
  rw [timedInsertion_atTime_iff hR'.1]
  rcases hnn with h | ⟨rfl, -⟩ | ⟨rfl, h⟩
  · exact absurd h heq
  · exact .inr (.inl ⟨rfl, hR'.mono hQ₀⟩)
  · exact .inr (.inr ⟨rfl, hR'.mono (hQ₁ h)⟩)

/-- The channel `timedInsertion Q₀ Q₁` is a P-channel when `λ` satisfies `Q₀` and `Q₁` and every
word satisfying `Q₁` satisfies `Q₀`. -/
theorem isPChannel_timedInsertion (h₀ : Q₀ []) (h₁ : Q₁ []) (h₁₀ : ∀ s, Q₁ s → Q₀ s) :
    (timedInsertion Q₀ Q₁ : Channel α).IsPChannel where
  isStationary := isStationary_timedInsertion
  forall_exists_output y := ⟨y, .inl rfl⟩
  preservesFiniteness := preservesFiniteness_timedInsertion
  hasAdmissibleFactorizations := hasAdmissibleFactorizations_timedInsertion h₀ h₁ h₁₀
  isContextIndependent := isContextIndependent_timedInsertion h₀ h₁
  emptyToEmpty := emptyToEmpty_timedInsertion

/-! ### The counterexample to Remark 4.1 -/

/-- The words consisting of `1`s (`true`). -/
def IsOnes (s : List Bool) : Prop := ∀ c ∈ s, c = true

/-- The P-channel of the counterexample: besides transmitting every input unchanged at any time,
it inserts words of `1`s at the time of sending and words of `1`s of even length one time unit
late. -/
def onesLateEven : Channel Bool := timedInsertion IsOnes fun s => IsOnes s ∧ Even s.length

theorem isPChannel_onesLateEven : onesLateEven.IsPChannel :=
  isPChannel_timedInsertion (fun _ h => by simp at h) ⟨fun _ h => by simp at h, by simp⟩
    fun _ h => h.1

private theorem count_false_ins {x : SIDEdit Bool} {Q : List Bool → Prop}
    (hQ : ∀ s, Q s → IsOnes s) (h : x.IsInsertion Q) : x.ins.count false = 0 :=
  List.count_eq_zero.mpr fun hf => by simpa using hQ _ h.2.2 false hf

private theorem count_false_editList {Q : List Bool → Prop} (hQ : ∀ s, Q s → IsOnes s) :
    ∀ (w : List Bool) {e : SIDPattern Bool}, e.IsInsertion Q →
      (e.editList w).count false = w.count false
  | [], _, _ => rfl
  | a :: w, e, he => by
    simp only [SIDPattern.editList, (he 0).apply_eq, List.count_append,
      count_false_ins hQ (he 0), count_false_editList hQ w (he.comp_add 1), List.count_cons]
    cases a <;> simp
    omega

private theorem count_true_editList :
    ∀ (w : List Bool) {e : SIDPattern Bool}, e.IsInsertion (fun s => IsOnes s ∧ Even s.length) →
      (e.editList w).count true % 2 = w.count true % 2
  | [], _, _ => rfl
  | a :: w, e, he => by
    have hins : (e 0).ins.count true = (e 0).ins.length :=
      List.count_eq_length.mpr fun c hc => ((he 0).2.2.1 c hc).symm
    obtain ⟨m, hm⟩ := (he 0).2.2.2
    have ih := count_true_editList w (he.comp_add 1)
    simp only [SIDPattern.editList, (he 0).apply_eq, List.count_append, hins, hm,
      List.count_cons] at ih ⊢
    cases a <;> simp at ih ⊢ <;> omega

private theorem count_false_of_isInsertionOutput {w z : List Bool}
    (h : IsInsertionOutput IsOnes (.fin w) (.fin z)) :
    z.count false = w.count false := by
  obtain ⟨-, e, he, hz⟩ := h
  simp only [SIDPattern.edit, WordSchema.fin.injEq] at hz
  rw [hz, List.count_append, count_false_editList (fun _ => id) w he,
    count_false_ins (fun _ => id) (he _), Nat.add_zero]

private theorem count_true_mod_of_isInsertionOutput {w z : List Bool}
    (h : IsInsertionOutput (fun s => IsOnes s ∧ Even s.length) (.fin w) (.fin z)) :
    z.count true % 2 = w.count true % 2 := by
  obtain ⟨-, e, he, hz⟩ := h
  simp only [SIDPattern.edit, WordSchema.fin.injEq] at hz
  have hins : (e w.length).ins.count true = (e w.length).ins.length :=
    List.count_eq_length.mpr fun c hc => ((he _).2.2.1 c hc).symm
  obtain ⟨m, hm⟩ := (he w.length).2.2.2
  have := count_true_editList w he
  rw [hz, List.count_append, hins, hm]
  omega

private theorem mem_outputs_onesLateEven_fin {w : List Bool} {y : WordSchema Bool}
    (h : y ∈ onesLateEven.outputs (.fin w)) : ∃ z, y = .fin z := by
  have := preservesFiniteness_timedInsertion _ _ h
  rcases y with (z | t)
  · exact ⟨z, rfl⟩
  · simp [WordSchema.IsFin] at this

/-- The channel keeps the number of `0`s. -/
private theorem count_false_of_mem_outputs_onesLateEven {w z : List Bool}
    (h : .fin z ∈ onesLateEven.outputs (.fin w)) : z.count false = w.count false := by
  obtain ⟨n, n', h | ⟨-, h⟩ | ⟨-, h⟩⟩ := h
  · simp only [WordSchema.schema_atTime, WordSchema.fin.injEq] at h
    rw [h]
  · exact count_false_of_isInsertionOutput (by simpa using h)
  · exact count_false_of_isInsertionOutput
      ((show IsInsertionOutput (fun s => IsOnes s ∧ Even s.length) (.fin w) (.fin z)
        by simpa using h).mono fun _ h => h.1)

/-- One time unit late, the channel keeps the parity of the number of `1`s. -/
private theorem count_true_mod_of_onesLateEven {w z : List Bool} (hw : w ≠ []) {n : ℤ}
    (h : onesLateEven ((WordSchema.fin z).atTime (n + 1)) ((WordSchema.fin w).atTime n)) :
    z.count true % 2 = w.count true % 2 := by
  rw [onesLateEven, timedInsertion_atTime_iff (by simpa using hw)] at h
  rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
  · simp only [WordSchema.fin.injEq] at h
    rw [h]
  · omega
  · exact count_true_mod_of_isInsertionOutput h

private theorem exists_edit_replicate :
    ∀ (z : List Bool) {k : ℕ}, 0 < k → z.count false = k →
      ∃ e : SIDPattern Bool, e.IsInsertion IsOnes ∧
        WordSchema.fin z = e.edit (.fin (List.replicate k false))
  | [], k, hk, hz => by simp at hz; omega
  | true :: z, k, hk, hz => by
    obtain ⟨e, he, hze⟩ := exists_edit_replicate z hk (by simpa using hz)
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun j => if j = 0 then { ins := true :: (e 0).ins } else e j, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨rfl, rfl, by simpa [IsOnes] using (he 0).2.2⟩
      · exact he j
    · simp only [SIDPattern.edit, List.replicate_succ, SIDPattern.editList, List.length_cons,
        List.length_replicate, WordSchema.fin.injEq] at hze ⊢
      simp [SIDEdit.apply, (he 0).1, (he 0).2.1, hze]
  | false :: z, k, hk, hz => by
    by_cases hz0 : z.count false = 0
    · obtain rfl : k = 1 := by simp [hz0] at hz; omega
      have hones : IsOnes z := fun c hc => by
        cases c
        · exact absurd hc (List.count_eq_zero.mp hz0)
        · rfl
      refine ⟨fun j => if j = 1 then { ins := z } else default, fun j => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact ⟨rfl, rfl, hones⟩
        · exact SIDEdit.isInsertion_default fun _ h => by simp at h
      · simp [SIDPattern.edit, SIDPattern.editList, SIDEdit.apply,
          show (default : SIDEdit Bool).sub = none from rfl]
    · have hzk : z.count false + 1 = k := by rw [List.count_cons_self] at hz; exact hz
      obtain ⟨e, he, hze⟩ := exists_edit_replicate z (k := k - 1) (by omega) (by omega)
      refine ⟨e.shiftRight 1, he.shiftRight (fun _ h => by simp at h) 1, ?_⟩
      have := SIDPattern.edit_shiftRight e [false] (.fin (List.replicate (k - 1) false))
      rw [WordSchema.fin_append_fin, List.singleton_append, ← List.replicate_succ,
        Nat.sub_add_cancel hk] at this
      rw [show (1 : ℕ) = [false].length from rfl, this, ← hze]
      rfl

/-- Every word with `k ≥ 1` zeros arises from `0^k` by inserting `1`s. -/
private theorem isInsertionOutput_of_count {w z : List Bool} (hw : ∀ c ∈ w, c = false)
    (hw0 : w ≠ []) (hz : z.count false = w.length) :
    IsInsertionOutput IsOnes (.fin w) (.fin z) := by
  have hrep : w = List.replicate w.length false := List.eq_replicate_iff.mpr ⟨rfl, hw⟩
  refine ⟨by simpa using hw0, ?_⟩
  rw [hrep]
  exact exists_edit_replicate z (List.length_pos_iff.mpr hw0) hz

private theorem flatten_eq_replicate {W : List (List Bool)}
    (hW : ∀ L ∈ W, L ∈ ({[false]} : Set _)) :
    W.flatten = List.replicate W.length false := by
  rw [List.eq_replicate_iff.mpr ⟨rfl, hW⟩, List.flatten_replicate_singleton, List.length_replicate]

/-- The code `{0}` is `(γ, *)`-correcting for `γ = onesLateEven`. -/
theorem isCorrecting_onesLateEven : onesLateEven.IsCorrecting {[false]} := by
  refine ⟨InformationTheory.IsUniquelyDecodable.singleton (by decide), ?_⟩
  rintro _ ⟨W, hW, rfl⟩ _ ⟨W', hW', rfl⟩ hne
  refine Set.disjoint_left.mpr fun y h h' => hne ?_
  obtain ⟨z, rfl⟩ := mem_outputs_onesLateEven_fin h
  have h₁ := count_false_of_mem_outputs_onesLateEven h
  have h₂ := count_false_of_mem_outputs_onesLateEven h'
  rw [flatten_eq_replicate hW, List.count_replicate_self] at h₁
  rw [flatten_eq_replicate hW', List.count_replicate_self] at h₂
  rw [flatten_eq_replicate hW, flatten_eq_replicate hW', ← h₁, ← h₂]

/-- The code `{0}` is right `(γ, *)`-decodable with every positive delay for
`γ = onesLateEven`: the output of `d ≥ 1` codewords contains a `0`, so `w ≠ λ`, and every word
with as many `0`s as `w` is an output on `w`. -/
theorem isRightDecodable_onesLateEven {d : ℕ} (hd : 0 < d) :
    onesLateEven.IsRightDecodable {[false]} d := by
  rintro _ ⟨W, hW, hwW⟩ w' x y u rfl u' rfl v hv hvK hxw hy hA
  obtain rfl := WordSchema.fin.inj hwW
  refine ⟨rfl, ?_⟩
  have hxw' := count_false_of_mem_outputs_onesLateEven hxw
  have hx := count_false_of_mem_outputs_onesLateEven (by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp))
  have hyv := count_false_of_mem_outputs_onesLateEven (by
    simpa using hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp))
  rw [flatten_eq_replicate hvK, hv, List.count_replicate_self] at hyv
  rw [flatten_eq_replicate hW] at hxw' ⊢
  have hyw := hy.sublist.count_le false
  simp only [List.count_append, List.count_singleton, List.count_replicate_self] at hxw' hx
  have hW0 : W.length ≠ 0 := by omega
  exact ⟨0, 0, timedInsertion_of_isInsertionOutput₀ (isInsertionOutput_of_count
    (fun c hc => List.eq_of_mem_replicate hc)
    (by simpa using hW0) (by simp; omega)) 0⟩

/-- One time unit late, `0 0^{c+1}` can become `0 11 0^{c+1} 11`. -/
private theorem isInsertionOutput_late_witness (c : ℕ) :
    IsInsertionOutput (fun s => IsOnes s ∧ Even s.length) (.fin (List.replicate (c + 2) false))
      (.fin (false :: true :: true :: (List.replicate (c + 1) false ++ [true, true]))) := by
  refine ⟨by simp, fun j => if j = 1 ∨ j = c + 2 then { ins := [true, true] } else default,
    fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨rfl, rfl, by simp [IsOnes], by simp⟩
    · exact SIDEdit.isInsertion_default ⟨fun _ h => by simp at h, by simp⟩
  · have hmid : SIDPattern.editList
        (fun k => if k + 1 + 1 = 1 ∨ k + 1 + 1 = c + 2 then
          ({ ins := [true, true] } : SIDEdit Bool) else default) (List.replicate c false) =
        List.replicate c false := by
      rw [SIDPattern.editList_congr (e' := fun _ => default) fun k hk => by
        simp only [List.length_replicate] at hk
        split_ifs <;> first | omega | rfl, SIDPattern.editList_default]
    simp only [SIDPattern.edit, List.replicate_succ, SIDPattern.editList, List.length_cons,
      List.length_replicate, hmid]
    simp [SIDEdit.apply, show (default : SIDEdit Bool).sub = none from rfl,
      show (default : SIDEdit Bool).del = false from rfl]

private theorem witness_late (c : ℕ) :
    onesLateEven
      ((WordSchema.fin ([false, true] ++
        true :: (List.replicate (c + 1) false ++ [true, true]))).atTime 1)
      ((WordSchema.fin ([false] ++ List.replicate (c + 1) false)).atTime 0) := by
  simpa [onesLateEven, List.replicate_succ] using
    timedInsertion_of_isInsertionOutput₁ (isInsertionOutput_late_witness c) 0

private theorem witness_admissible (c : ℕ) :
    onesLateEven.IsAdmissibleFor [[false, true], true :: (List.replicate (c + 1) false ++ [true])]
      [[false], (List.replicate (c + 1) [false]).flatten] := by
  refine ⟨⟨0, 0, timedInsertion_of_isInsertionOutput₀ (isInsertionOutput_of_count (by simp)
    (by simp)
    (by simp [List.replicate_succ'])) 0⟩, rfl, fun n n' hnn s p hb => ?_⟩
  have hn : n' = n := by
    simp only [List.flatten_replicate_singleton, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hnn
    rw [onesLateEven, timedInsertion_atTime_iff (by simp)] at hnn
    rcases hnn with h | ⟨h, -⟩ | ⟨rfl, h⟩
    · simp [List.replicate_succ] at h
    · exact h
    · have := count_true_mod_of_isInsertionOutput h
      simp [List.replicate_succ'] at this
      omega
  subst hn
  cases p with
  | none => exact hb.elim
  | some p =>
    obtain ⟨hp, hsp⟩ := hb
    simp only [List.length_cons, List.length_nil] at hsp
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ p = 1) ∨ (s = 1 ∧ p = 1) ∨
        (s = 0 ∧ p = 2) := by omega
    all_goals
      refine timedInsertion_of_isInsertionOutput₀ (isInsertionOutput_of_count ?_ ?_ ?_) _
      all_goals simp [List.replicate_succ']

/-- `01` never arises from `0` one time unit late. -/
private theorem not_late_zeroOne :
    ¬onesLateEven ((WordSchema.fin [false, true]).atTime 1) ((WordSchema.fin [false]).atTime 0) :=
  fun h => by
    have := count_true_mod_of_onesLateEven (n := 0) (by simp) h
    simp at this

/-- **[JurgensenKonstantinidis1997, Remark 4.1] fails for the P-channels of the `𝓘(X^{≤ω})`
model** (original counterexample). For every delay `d ≥ 1` there are a P-channel `γ` over `Bool`
in the sense of `Channel.IsPChannel` (finite and right-infinite word schemata), a
`(γ, *)`-correcting code `K` that is right `(γ, *)`-decodable with every positive delay, and
data satisfying all hypotheses of Definition 4.4 with delay `d` for which `(x)(w')` is not
`γ`-admissible for `(u)(w)`.

The channel is `onesLateEven`, the code is `{0}`, and the data are `u = u' = 0`, `x = 01`,
`v = 0^d` (as `d` codewords), `y = 1 0^d 1`, `w = 0^d` and `w' = 1 0^d 1 1`. The output
`x w' = 0 11 0^d 11` arises from `u w = 0^{d+1}` one time unit late, by inserting `11` twice, but
`x = 01` never arises from `0` one time unit late, since the late insertions have even length.
The hypothesis that `(x)(y)` is admissible for `(u)(v)` holds, as `x y = 0 11 0^d 1` has an odd
number of `1`s and is therefore only received at the time of sending.

This does not refute the remark for P-channels in the sense of Definition 3.3, which act on
`𝓘(X^♦)`: `onesLateEven` has no such extension (see the module documentation). -/
theorem exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable {d : ℕ} (hd : 0 < d) :
    ∃ γ : Channel Bool, γ.IsPChannel ∧ ∃ K : Set (List Bool), γ.IsCorrecting K ∧
      (∀ d', 0 < d' → γ.IsRightDecodable K d') ∧
        ∃ (w w' x y u u' : List Bool) (v : List (List Bool)), .fin w ∈ finMessages K ∧
          u ∈ K ∧ u' ∈ K ∧ u = u' ∧ v.length = d ∧ (∀ z ∈ v, z ∈ K) ∧
            .fin (x ++ w') ∈ γ.outputs (.fin (u' ++ w)) ∧ y <+: w' ∧
              γ.IsAdmissibleFor [x, y] [u, v.flatten] ∧ ¬γ.IsAdmissibleFor [x, w'] [u, w] := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  refine ⟨onesLateEven, isPChannel_onesLateEven, {[false]}, isCorrecting_onesLateEven,
    fun d' hd' => isRightDecodable_onesLateEven hd', List.replicate (c + 1) false,
    true :: (List.replicate (c + 1) false ++ [true, true]), [false, true],
    true :: (List.replicate (c + 1) false ++ [true]), [false], [false],
    List.replicate (c + 1) [false], ⟨List.replicate (c + 1) [false], by simp, by simp⟩, rfl, rfl,
    rfl, by simp, fun z hz => List.eq_of_mem_replicate hz, ⟨0, 1, witness_late c⟩,
    ⟨[true], by simp⟩, witness_admissible c, fun hA => not_late_zeroOne ?_⟩
  simpa [WordSchema.segment, WordSchema.flatten] using
    hA.2.2 0 1 (by simpa using witness_late c) 0 (some 1) ⟨Nat.one_pos, by simp⟩

/-! ### Remark 4.1 for `η = ≤ω` -/

/-- The output of `0^ω` with the insertion pattern `e` is the output of the first `0` followed
by the output of the remaining `0`s. -/
private theorem edit_const_false {Q : List Bool → Prop} {e : SIDPattern Bool}
    (he : e.IsInsertion Q) :
    e.edit (.inf (const false)) =
      .fin ((e 0).ins ++ [false]) ++ SIDPattern.edit (fun k => e (k + 1)) (.inf (const false)) := by
  rw [he.edit_inf, (he.comp_add 1).edit_inf, WordSchema.fin_append_inf]
  congr 1
  rw [← cons_flatten fun k => by simp]
  rfl

private theorem flatten_const_singleton (a : Bool) : (const [a]).flatten = const a := by
  simpa [map_const] using flatten_map_singleton (const a)

/-- The outputs on `0^ω` are the insertions of `1`s into `0^ω`. -/
private theorem mem_outputs_const_false_iff {z : WordSchema Bool} :
    z ∈ onesLateEven.outputs (.inf (const false)) ↔
      ∃ e : SIDPattern Bool, e.IsInsertion IsOnes ∧ z = e.edit (.inf (const false)) := by
  constructor
  · rintro ⟨n, n', h | ⟨-, h⟩ | ⟨-, h⟩⟩
    · simp only [WordSchema.schema_atTime] at h
      exact ⟨fun _ => default, fun _ => SIDEdit.isInsertion_default fun _ h => by simp at h,
        by rw [h, SIDPattern.edit_default]⟩
    · obtain ⟨-, e, he, hz⟩ := h
      exact ⟨e, he, by simpa using hz⟩
    · obtain ⟨-, e, he, hz⟩ := h
      exact ⟨e, he.mono fun _ h => h.1, by simpa using hz⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨0, 0, timedInsertion_of_isInsertionOutput₀ ⟨by simp, e, he, rfl⟩ 0⟩

private theorem mem_outputs_const_false_cons {z : WordSchema Bool}
    (h : z ∈ onesLateEven.outputs (.inf (const false))) :
    ∃ g z', IsOnes g ∧ z' ∈ onesLateEven.outputs (.inf (const false)) ∧
      z = .fin (g ++ [false]) ++ z' := by
  obtain ⟨e, he, rfl⟩ := mem_outputs_const_false_iff.mp h
  exact ⟨(e 0).ins, _, (he 0).2.2, mem_outputs_const_false_iff.mpr ⟨_, he.comp_add 1, rfl⟩,
    edit_const_false he⟩

private theorem cons_mem_outputs_const_false {g : List Bool} (hg : IsOnes g)
    {z : WordSchema Bool} (h : z ∈ onesLateEven.outputs (.inf (const false))) :
    .fin (g ++ [false]) ++ z ∈ onesLateEven.outputs (.inf (const false)) := by
  obtain ⟨e, he, rfl⟩ := mem_outputs_const_false_iff.mp h
  set e' : SIDPattern Bool := fun k => if k = 0 then { ins := g } else e (k - 1)
  have he' : e'.IsInsertion IsOnes := fun k => by
    simp only [e']
    split_ifs
    · exact ⟨rfl, rfl, hg⟩
    · exact he _
  refine mem_outputs_const_false_iff.mpr ⟨e', he', ?_⟩
  rw [edit_const_false he']
  rfl

private theorem fin_cons_append_inj {a b : Bool} {l m : List Bool} {z z' : WordSchema Bool}
    (h : WordSchema.fin (a :: l) ++ z = .fin (b :: m) ++ z') :
    a = b ∧ .fin l ++ z = .fin m ++ z' := by
  rcases z with (t | t) <;> rcases z' with (t' | t')
  · simp only [WordSchema.fin_append_fin, WordSchema.fin.injEq, List.cons_append,
      List.cons.injEq] at h ⊢
    exact h
  · simp [WordSchema.fin_append_fin, WordSchema.fin_append_inf] at h
  · simp [WordSchema.fin_append_fin, WordSchema.fin_append_inf] at h
  · simp only [WordSchema.fin_append_inf, WordSchema.inf.injEq, cons_append_ωSequence] at h ⊢
    exact cons_injective2 h

/-- Removing leading `1`s from an output on `0^ω` gives an output on `0^ω`. -/
private theorem mem_outputs_const_false_of_ones :
    ∀ {t : List Bool}, IsOnes t → ∀ {z : WordSchema Bool},
      .fin t ++ z ∈ onesLateEven.outputs (.inf (const false)) →
        z ∈ onesLateEven.outputs (.inf (const false))
  | [], _, z, h => by simpa using h
  | c :: t, ht, z, h => by
    obtain rfl : c = true := ht c (by simp)
    obtain ⟨g, z', hg, hz', heq⟩ := mem_outputs_const_false_cons h
    rcases g with _ | ⟨b, g⟩
    · have heq2 : WordSchema.fin (true :: t) ++ z = .fin [false] ++ z' := by simpa using heq
      exact absurd (fin_cons_append_inj heq2).1 (by decide)
    · have heq2 : WordSchema.fin (true :: t) ++ z = .fin (b :: (g ++ [false])) ++ z' := by
        simpa using heq
      obtain ⟨-, heq'⟩ := fin_cons_append_inj heq2
      exact mem_outputs_const_false_of_ones (fun c hc => ht c (by simp [hc]))
        (heq' ▸ cons_mem_outputs_const_false (fun c hc => hg c (by simp [hc])) hz')

/-- If `x w'` is an output on `0^ω` and `x` has exactly one `0`, then `w'` is an output on
`0^ω`. -/
private theorem mem_outputs_const_false_of_count :
    ∀ {x : List Bool}, x.count false = 1 → ∀ {w' : WordSchema Bool},
      .fin x ++ w' ∈ onesLateEven.outputs (.inf (const false)) →
        w' ∈ onesLateEven.outputs (.inf (const false))
  | [], hx, _, _ => by simp at hx
  | true :: x, hx, w', h => mem_outputs_const_false_of_count (by simpa using hx)
      (mem_outputs_const_false_of_ones (t := [true]) (by simp [IsOnes])
        (by rw [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin]; simpa using h))
  | false :: x, hx, w', h => by
    have hx0 : IsOnes x := fun c hc => by
      cases c
      · exact absurd hc (List.count_eq_zero.mp (by simpa using hx))
      · rfl
    obtain ⟨g, z', hg, hz', heq⟩ := mem_outputs_const_false_cons h
    rcases g with _ | ⟨b, g⟩
    · have heq2 : WordSchema.fin (false :: x) ++ w' = .fin [false] ++ z' := by simpa using heq
      obtain ⟨-, heq'⟩ := fin_cons_append_inj heq2
      exact mem_outputs_const_false_of_ones hx0 (by simpa [heq'] using hz')
    · have heq2 : WordSchema.fin (false :: x) ++ w' = .fin (b :: (g ++ [false])) ++ z' := by
        simpa using heq
      exact absurd ((fin_cons_append_inj heq2).1.trans (hg b (by simp))) (by decide)

private theorem mem_omegaMessages_singleton {w : WordSchema Bool}
    (hw : w ∈ omegaMessages ({[false]} : Set (List Bool))) : w = .inf (const false) := by
  obtain ⟨ls, hls, rfl⟩ := hw
  obtain rfl : ls = const [false] := ωSequence.ext fun k => hls k
  rw [flatten_const_singleton]

private theorem isInf_of_mem_outputs_inf {s : ωSequence Bool} {z : WordSchema Bool}
    (h : z ∈ onesLateEven.outputs (.inf s)) : ¬z.IsFin := by
  simpa [WordSchema.IsFin] using preservesFiniteness_timedInsertion _ _ h

/-- The code `{0}` is `(γ, ≤ω)`-correcting for `γ = onesLateEven`. -/
theorem isCorrectingLeOmega_onesLateEven : onesLateEven.IsCorrectingLeOmega {[false]} := by
  refine ⟨isOmegaCode_of_forall_length_eq Nat.one_pos fun w hw => by simp_all, ?_⟩
  rintro u (hu | hu) w (hw | hw) hne
  · exact isCorrecting_onesLateEven.2 u hu w hw hne
  · obtain ⟨L, -, rfl⟩ := hu
    refine Set.disjoint_left.mpr fun y h h' => ?_
    obtain ⟨z, rfl⟩ := mem_outputs_onesLateEven_fin h
    rw [mem_omegaMessages_singleton hw] at h'
    exact isInf_of_mem_outputs_inf h' trivial
  · obtain ⟨L, -, rfl⟩ := hw
    refine Set.disjoint_left.mpr fun y h h' => ?_
    obtain ⟨z, rfl⟩ := mem_outputs_onesLateEven_fin h'
    rw [mem_omegaMessages_singleton hu] at h
    exact isInf_of_mem_outputs_inf h trivial
  · exact absurd ((mem_omegaMessages_singleton hu).trans (mem_omegaMessages_singleton hw).symm)
      hne

/-- The code `{0}` is right `(γ, ≤ω)`-decodable with every positive delay for
`γ = onesLateEven`. -/
theorem isRightDecodableLeOmega_onesLateEven {d : ℕ} (hd : 0 < d) :
    onesLateEven.IsRightDecodableLeOmega {[false]} d := by
  rintro w (hw | hw) w' x y u rfl u' rfl v hv hvK hxw hy hA
  · obtain ⟨W, hW, rfl⟩ := hw
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨z, hz⟩ := mem_outputs_onesLateEven_fin hxw
    obtain ⟨t, rfl⟩ : ∃ t', t = .fin t' := by
      rcases t with (t | t)
      · exact ⟨t, rfl⟩
      · simp [WordSchema.fin_append_inf] at hz
    obtain ⟨-, h⟩ := isRightDecodable_onesLateEven hd W.flatten ⟨W, hW, rfl⟩ (y ++ t) x y
      [false] rfl [false] rfl v hv hvK (by simpa using hxw) (List.prefix_append _ _) hA
    exact ⟨rfl, by simpa using h⟩
  · rw [mem_omegaMessages_singleton hw] at hxw ⊢
    refine ⟨rfl, mem_outputs_const_false_of_count (x := x) ?_ (w' := w') ?_⟩
    · exact (count_false_of_mem_outputs_onesLateEven (w := [false])
        (by simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp))).trans rfl
    · have : WordSchema.fin [false] ++ .inf (const false) = .inf (const false) := by
        rw [WordSchema.fin_append_inf, singleton_append_ωSequence, ← const_eq]
      rwa [this] at hxw

/-- **[JurgensenKonstantinidis1997, Remark 4.1] fails for the P-channels of the `𝓘(X^{≤ω})`
model, `η = ≤ω`** (original counterexample): the data of
`exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable` also refute the remark for
`η = ≤ω`, as `{0}` is `(γ, ≤ω)`-correcting and right `(γ, ≤ω)`-decodable with every positive
delay. -/
theorem exists_isPChannel_not_isAdmissibleForTail_of_isRightDecodableLeOmega {d : ℕ}
    (hd : 0 < d) :
    ∃ γ : Channel Bool, γ.IsPChannel ∧ ∃ K : Set (List Bool), γ.IsCorrectingLeOmega K ∧
      (∀ d', 0 < d' → γ.IsRightDecodableLeOmega K d') ∧
        ∃ (w w' : WordSchema Bool) (x y u u' : List Bool) (v : List (List Bool)),
          w ∈ finMessages K ∪ omegaMessages K ∧ u ∈ K ∧ u' ∈ K ∧ v.length = d ∧
            u = u' ∧ (∀ z ∈ v, z ∈ K) ∧ .fin x ++ w' ∈ γ.outputs (.fin u' ++ w) ∧
              (∃ t, w' = .fin y ++ t) ∧ γ.IsAdmissibleFor [x, y] [u, v.flatten] ∧
                ¬γ.IsAdmissibleForTail [x] w' [u] w := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  refine ⟨onesLateEven, isPChannel_onesLateEven, {[false]}, isCorrectingLeOmega_onesLateEven,
    fun d' hd' => isRightDecodableLeOmega_onesLateEven hd', .fin (List.replicate (c + 1) false),
    .fin (true :: (List.replicate (c + 1) false ++ [true, true])), [false, true],
    true :: (List.replicate (c + 1) false ++ [true]), [false], [false],
    List.replicate (c + 1) [false], .inl ⟨List.replicate (c + 1) [false], by simp, by simp⟩,
    rfl, rfl, by simp, rfl, fun z hz => List.eq_of_mem_replicate hz, ⟨0, 1, witness_late c⟩,
    ⟨.fin [true], by simp⟩, witness_admissible c, fun hA => not_late_zeroOne ?_⟩
  simpa using (hA.2.2 0 1 (by simpa using witness_late c)).1 0 1 Nat.one_pos (by simp)

/-! ### What holds over every channel -/

/-- **[JurgensenKonstantinidis1997, Remark 4.1]**, `η = *`, up to the times (original
weakening): over every channel, under the hypotheses of Definition 4.4, right
`(γ, *)`-decodability gives `u = u'`, and each factor of `(x)(w')`, as well as `x w'`, is an
output on the corresponding factor of `(u)(w)` at some times. This is the reading of the
paragraph after the remark; that all three hold at the times at which `x w'` is received, as
`γ`-admissibility asks, fails for some P-channels of the `𝓘(X^{≤ω})` model
(`Channel.IsPChannel`; `exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable`). -/
theorem IsRightDecodable.mem_outputs {γ : Channel α} {K : Set (List α)} {d : ℕ}
    (h : γ.IsRightDecodable K d) {w w' x y u u' : List α} {v : List (List α)}
    (hw : WordSchema.fin w ∈ finMessages K) (hu : u ∈ K) (hu' : u' ∈ K) (hv : v.length = d)
    (hvK : ∀ z ∈ v, z ∈ K) (hxw : WordSchema.fin (x ++ w') ∈ γ.outputs (.fin (u' ++ w)))
    (hy : y <+: w') (hA : γ.IsAdmissibleFor [x, y] [u, v.flatten]) :
    u = u' ∧ .fin x ∈ γ.outputs (.fin u) ∧ .fin w' ∈ γ.outputs (.fin w) ∧
      .fin (x ++ w') ∈ γ.outputs (.fin (u ++ w)) := by
  obtain ⟨rfl, hw'⟩ := h w hw w' x y u hu u' hu' v hv hvK hxw hy hA
  exact ⟨rfl, by simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp), hw', hxw⟩

/-- **[JurgensenKonstantinidis1997, Remark 4.1]**, `η = ≤ω`, up to the times (original
weakening): the analogue of `IsRightDecodable.mem_outputs` for finite or right-infinite `w`
and `w'`. -/
theorem IsRightDecodableLeOmega.mem_outputs {γ : Channel α} {K : Set (List α)} {d : ℕ}
    (h : γ.IsRightDecodableLeOmega K d) {w w' : WordSchema α} {x y u u' : List α}
    {v : List (List α)} (hw : w ∈ finMessages K ∪ omegaMessages K) (hu : u ∈ K) (hu' : u' ∈ K)
    (hv : v.length = d) (hvK : ∀ z ∈ v, z ∈ K) (hxw : .fin x ++ w' ∈ γ.outputs (.fin u' ++ w))
    (hy : ∃ t, w' = .fin y ++ t) (hA : γ.IsAdmissibleFor [x, y] [u, v.flatten]) :
    u = u' ∧ .fin x ∈ γ.outputs (.fin u) ∧ w' ∈ γ.outputs w ∧
      .fin x ++ w' ∈ γ.outputs (.fin u ++ w) := by
  obtain ⟨rfl, hw'⟩ := h w hw w' x y u hu u' hu' v hv hvK hxw hy hA
  exact ⟨rfl, by simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp), hw', hxw⟩

/-- **[JurgensenKonstantinidis1997, Remark 4.1]**, `η = ≤ω`, for channels that ignore times
(cf. `IsRightDecodable.isAdmissibleFor` for `η = *`): under the hypotheses of Definition 4.4,
if `K` is right `(γ, ≤ω)`-decodable then `(x)(w')` is `γ`-admissible for `(u)(w)`. Original
proof; the source gives none. -/
theorem IsRightDecodableLeOmega.isAdmissibleForTail {γ : Channel α} (hγ : γ.IgnoresTime)
    {K : Set (List α)} {d : ℕ} (h : γ.IsRightDecodableLeOmega K d) {w w' : WordSchema α}
    {x y u u' : List α} {v : List (List α)} (hw : w ∈ finMessages K ∪ omegaMessages K)
    (hu : u ∈ K) (hu' : u' ∈ K) (hv : v.length = d) (hvK : ∀ z ∈ v, z ∈ K)
    (hxw : .fin x ++ w' ∈ γ.outputs (.fin u' ++ w)) (hy : ∃ t, w' = .fin y ++ t)
    (hA : γ.IsAdmissibleFor [x, y] [u, v.flatten]) : γ.IsAdmissibleForTail [x] w' [u] w := by
  obtain ⟨rfl, ⟨m₁, m₁', hx⟩, ⟨m₂, m₂', hw'⟩, hxw'⟩ :=
    h.mem_outputs hw hu hu' hv hvK hxw hy hA
  obtain ⟨m₃, m₃', hxw''⟩ := hxw'
  refine ⟨by simpa using hxw, rfl, fun n n' _ => ⟨fun s p hp hsp => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ p = 1 := by simp at hsp; omega
    simpa using hγ _ _ _ _ n n' hx
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by simp at hs; omega
    · simpa using hγ _ _ _ _ n n' hxw''
    · simpa using hγ _ _ _ _ n n' hw'

end Channel

end Cslib.Language
