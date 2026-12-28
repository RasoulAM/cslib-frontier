/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelDecodingOmega
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizingPairs
import CslibFrontier.Foundations.Data.OmegaSequence.Flatten

/-!
# Correction, synchronization and decoding for finite or right-infinite messages

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4, pp. 531–539] define correcting
codes, uniform synchronization and synchronizing pairs for several kinds of messages `η`, among
them `η = ≤ω`, the finite and right-infinite messages. The module ChannelSynchronization covers
`η = *` and the module ChannelDecodingOmega defines right decodability for `η = ≤ω`
(`Channel.IsRightDecodableLeOmega`). This file adds the `η = ≤ω` cases of Definitions 4.1(b),
4.2 and 4.3 and proves Theorems 4.3 and 4.4 for them. Proposition 4.1 is stated only for
`η ∈ {ω, −ω, ζ}`; its `≤ω` analogue here is original.

A message over `K` is here a word schema in `finMessages K ∪ omegaMessages K`. In the
definitions, the words to the left of a right-infinite factor are finite words: the source
requires the concatenations `u w' v` and `z₁ w` to be defined (p. 518). The outputs `w'`, `x`,
`y` of `γ` on finite messages are finite words, as they are for channels with property `𝒫₀`.

## Main definitions

* `Channel.IsAdmissibleForTail γ xs x ws w`: the factorization `(xs₀)⋯(xs_{k-1})(x)` of an
  output is `γ`-admissible for the factorization `(ws₀)⋯(ws_{k-1})(w)` of an input
  (Definition 3.2), where the last factors `x`, `w` may be right-infinite.
* `Channel.IsCorrectingLeOmega γ K`: Definition 4.1(b), `η = ≤ω`.
* `Channel.IsUniformlySynchronousLeOmega γ K n`: Definition 4.2, `η = ≤ω`, with delay `n`.
* `Channel.IsSynchronizingPairLeOmega γ K x y`: Definition 4.3, `η = ≤ω`.
* `Channel.HasSynchronizingPairsLeOmega γ K n`: statement (b) of Theorem 4.3, `η = ≤ω`.

## Main results

* `Channel.IsCorrectingLeOmega.isCorrecting`: an original and immediate `≤ω` analogue of the
  first statement of Proposition 4.1 (stated there for `η ∈ {ω, −ω}`), without `|K| > 1`. Also
  `Channel.IsCorrectingLeOmega.isOmegaCorrecting`, and the original companion results
  `Channel.isCorrectingLeOmega_iff` (under `𝒫₀`, `(γ, ≤ω)`-correcting means `(γ, *)`- and
  `(γ, ω)`-correcting) and `Channel.isCorrectingLeOmega_iff_isOmegaCorrecting` (under `𝒫₀` and
  `𝒫₂`, for `|K| > 1`, it means `(γ, ω)`-correcting).
* `Channel.IsUniformlySynchronousLeOmega.isRightDecodableLeOmega`: Theorem 4.4, `η = ≤ω`.
* `Channel.IsUniformlySynchronousLeOmega.hasSynchronizingPairsLeOmega`,
  `Channel.HasSynchronizingPairsLeOmega.isUniformlySynchronousLeOmega`,
  `Channel.exists_isUniformlySynchronousLeOmega_iff`: Theorem 4.3, `η = ≤ω`.
* `Channel.isAdmissibleForTail_fin_iff`: with a finite last factor, `IsAdmissibleForTail` is the
  admissibility `IsAdmissibleFor` used for `η = *`.
* `Channel.IsUniformlySynchronousLeOmega.isUniformlySynchronous` (original): under `𝒫₀`, uniform
  `(γ, ≤ω)`-synchronization implies uniform `(γ, *)`-synchronization with the same delay; for
  the noiseless channel it gives the usual notion
  (`Channel.isUniformlySynchronous_of_isUniformlySynchronousLeOmega_noiseless`).

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

namespace Channel

variable (γ : Channel α)

/-! ### Definitions -/

/-- [JurgensenKonstantinidis1997, Definition 3.2] for a finite factorization whose last factor
may be right-infinite: `(xs₀)⋯(xs_{k-1})(x)` is a factorization of an output of `γ` on
`ws₀⋯ws_{k-1}w`, both factorizations have the same index set, and at all times at which the
whole output is received for the whole input, every block of consecutive output factors is
received for the corresponding block of input factors. The blocks are those inside the first
`k` factors and those reaching to the last factor. -/
def IsAdmissibleForTail (xs : List (List α)) (x : WordSchema α) (ws : List (List α))
    (w : WordSchema α) : Prop :=
  .fin xs.flatten ++ x ∈ γ.outputs (.fin ws.flatten ++ w) ∧ xs.length = ws.length ∧
    ∀ n n' : ℤ, γ ((.fin xs.flatten ++ x).atTime n') ((.fin ws.flatten ++ w).atTime n) →
      (∀ s p : ℕ, 0 < p → s + p ≤ ws.length →
        γ ((WordSchema.fin ((xs.drop s).take p).flatten).atTime n')
          ((WordSchema.fin ((ws.drop s).take p).flatten).atTime n)) ∧
      ∀ s ≤ ws.length, γ ((.fin (xs.drop s).flatten ++ x).atTime n')
        ((.fin (ws.drop s).flatten ++ w).atTime n)

/-- **[JurgensenKonstantinidis1997, Definition 4.1(b)]**, `η = ≤ω`: `K` is
`(γ, ≤ω)`-correcting: a `≤ω`-code such that different finite or right-infinite messages over
`K` have disjoint sets of outputs. A `≤ω`-code is an ω-code: finite and right-infinite messages
only have factorizations of their own kind, and every ω-code is a code (Proposition 3.1,
`IsOmegaCode.isUniquelyDecodable`). -/
def IsCorrectingLeOmega [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧ ∀ u ∈ finMessages K ∪ omegaMessages K, ∀ w ∈ finMessages K ∪ omegaMessages K,
    u ≠ w → Disjoint (γ.outputs u) (γ.outputs w)

/-- **[JurgensenKonstantinidis1997, Definition 4.2]**, `η = ≤ω`: `K` is *uniformly
`(γ, ≤ω)`-synchronous with delay `n`*: for every product `w` of `n` codewords, every output `w'`
of `γ` on `w`, every word `u` and every finite or right-infinite word `v` such that `u w' v` is
an output of `γ` on a finite or right-infinite message over `K`, there are a word `z₁` and a
finite or right-infinite word `z₂` with `z₁ w`, `w z₂` and `z₁ w z₂` messages over `K` and
`(u)(w')(v)` `γ`-admissible for `(z₁)(w)(z₂)`. The source assumes that `γ` is a P-channel and
`K` is `(γ, ≤ω)`-correcting; neither is part of this definition. -/
def IsUniformlySynchronousLeOmega [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  ∀ L : List (List α), L.length = n → (∀ w ∈ L, w ∈ K) → ∀ (w' u : List α) (v : WordSchema α),
    .fin w' ∈ γ.outputs (.fin L.flatten) →
      (∃ m ∈ finMessages K ∪ omegaMessages K, .fin (u ++ w') ++ v ∈ γ.outputs m) →
        ∃ (z₁ : List α) (z₂ : WordSchema α), .fin (z₁ ++ L.flatten) ∈ finMessages K ∧
          .fin L.flatten ++ z₂ ∈ finMessages K ∪ omegaMessages K ∧
            .fin (z₁ ++ L.flatten) ++ z₂ ∈ finMessages K ∪ omegaMessages K ∧
              γ.IsAdmissibleForTail [u, w'] v [z₁, L.flatten] z₂

/-- **[JurgensenKonstantinidis1997, Definition 4.3]**, `η = ≤ω`: the pair `(x, y)` is
*`(γ, ≤ω)`-synchronizing* for `K` if (1) `(x)(y)` is `γ`-admissible for `(w₁)(w₂)` for some
messages `w₁`, `w₂` over `K`, and (2) for all such `w₁`, `w₂`, every word `u` and every finite or
right-infinite word `v` such that `u x y v` is an output of `γ` on a finite or right-infinite
message over `K`, there are a word `z₁` and a finite or right-infinite word `z₂` with `z₁ w₁`,
`w₂ z₂` and `z₁ w₁ w₂ z₂` messages over `K` and `(u)(x y)(v)` `γ`-admissible for
`(z₁)(w₁ w₂)(z₂)`. -/
def IsSynchronizingPairLeOmega [Inhabited α] (K : Set (List α)) (x y : List α) : Prop :=
  (∃ w₁ w₂ : List α, .fin w₁ ∈ finMessages K ∧ .fin w₂ ∈ finMessages K ∧
      γ.IsAdmissibleFor [x, y] [w₁, w₂]) ∧
    ∀ w₁ w₂ : List α, .fin w₁ ∈ finMessages K → .fin w₂ ∈ finMessages K →
      γ.IsAdmissibleFor [x, y] [w₁, w₂] → ∀ (u : List α) (v : WordSchema α),
        (∃ m ∈ finMessages K ∪ omegaMessages K, .fin (u ++ x ++ y) ++ v ∈ γ.outputs m) →
          ∃ (z₁ : List α) (z₂ : WordSchema α), .fin (z₁ ++ w₁) ∈ finMessages K ∧
            .fin w₂ ++ z₂ ∈ finMessages K ∪ omegaMessages K ∧
              .fin (z₁ ++ w₁ ++ w₂) ++ z₂ ∈ finMessages K ∪ omegaMessages K ∧
                γ.IsAdmissibleForTail [u, x ++ y] v [z₁, w₁ ++ w₂] z₂

/-- Statement (b) of **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤ω`, for the delay
`n`: every pair `(x, y)` such that `(x)(y)` is `γ`-admissible for `(w₁)(w₂)` with
`w₁, w₂ ∈ S(Kⁿ)` is `(γ, ≤ω)`-synchronizing. -/
def HasSynchronizingPairsLeOmega [Inhabited α] (K : Set (List α)) (n : ℕ) : Prop :=
  ∀ L₁ L₂ : List (List α), L₁.length = n → L₂.length = n → (∀ w ∈ L₁, w ∈ K) →
    (∀ w ∈ L₂, w ∈ K) → ∀ x y : List α, γ.IsAdmissibleFor [x, y] [L₁.flatten, L₂.flatten] →
      γ.IsSynchronizingPairLeOmega K x y

variable {γ}

/-! ### Word schemata and messages -/

private theorem fin_append_cancel {a : List α} {x y : WordSchema α}
    (h : WordSchema.fin a ++ x = WordSchema.fin a ++ y) : x = y := by
  cases x <;> cases y <;> simp_all

/-- Prepending a finite message to a finite or right-infinite message gives a message. -/
private theorem fin_append_mem [Inhabited α] {K : Set (List α)} (hK : [] ∉ K) {a : List α}
    (ha : WordSchema.fin a ∈ finMessages K) {b : WordSchema α}
    (hb : b ∈ finMessages K ∪ omegaMessages K) :
    WordSchema.fin a ++ b ∈ finMessages K ∪ omegaMessages K := by
  obtain ⟨A, hA, hA'⟩ := ha
  obtain rfl := WordSchema.fin.inj hA'
  rcases hb with ⟨B, hB, rfl⟩ | ⟨ls, hls, rfl⟩
  · exact .inl ⟨A ++ B, fun w hw => (List.mem_append.mp hw).elim (hA w) (hB w), by simp⟩
  · have hmem : ∀ k, (A ++ω ls) k ∈ K := fun k => by
      rcases lt_or_ge k A.length with hk | hk
      · rw [get_append_left _ _ _ hk]; exact hA _ (List.getElem_mem hk)
      · rw [get_append_right' hk]; exact hls _
    refine .inr ⟨A ++ω ls, hmem, ?_⟩
    rw [flatten_appendωSequence (fun w hw h0 => hK (h0 ▸ hA w hw))
      (fun k h0 => hK (h0 ▸ hls k))]
    rfl

/-- Over an ω-code, a codeword followed by a finite or right-infinite message determines both. -/
private theorem eq_of_fin_append_eq [Inhabited α] {K : Set (List α)} (hK : IsOmegaCode K)
    {u u' : List α} (hu : u ∈ K) (hu' : u' ∈ K) {w₁ w₂ : WordSchema α}
    (h₁ : w₁ ∈ finMessages K ∪ omegaMessages K) (h₂ : w₂ ∈ finMessages K ∪ omegaMessages K)
    (h : WordSchema.fin u ++ w₁ = WordSchema.fin u' ++ w₂) : u = u' ∧ w₁ = w₂ := by
  rcases h₁ with ⟨A, hA, rfl⟩ | ⟨ls, hls, rfl⟩ <;>
    rcases h₂ with ⟨B, hB, rfl⟩ | ⟨ls', hls', rfl⟩ <;> simp only [WordSchema.fin_append_fin,
      WordSchema.fin_append_inf, reduceCtorEq, WordSchema.fin.injEq, WordSchema.inf.injEq] at h
  · have := hK.isUniquelyDecodable (u :: A) (u' :: B)
      (fun c hc => (List.mem_cons.mp hc).elim (· ▸ hu) (hA c))
      (fun c hc => (List.mem_cons.mp hc).elim (· ▸ hu') (hB c)) (by simpa using h)
    obtain ⟨rfl, rfl⟩ := List.cons.inj this
    exact ⟨rfl, rfl⟩
  · have hne : ∀ {s : ωSequence (List α)}, (∀ k, s k ∈ K) → ∀ k, s k ≠ [] :=
      fun hs k h0 => hK.1 (h0 ▸ hs k)
    have hflat : ∀ (c : List α) (s : ωSequence (List α)), c ∈ K → (∀ k, s k ∈ K) →
        (c ::ω s).flatten = c ++ω s.flatten := fun c s hc hs => by
      rw [← singleton_append_ωSequence, flatten_appendωSequence
        (by simpa using fun (h0 : c = []) => hK.1 (h0 ▸ hc)) (hne hs)]
      simp
    have hmem : ∀ (c : List α) (s : ωSequence (List α)), c ∈ K → (∀ k, s k ∈ K) →
        ∀ k, (c ::ω s) k ∈ K := fun c s hc hs k => by
      cases k
      · exact hc
      · exact hs _
    have := hK.2 _ _ (hmem u ls hu hls) (hmem u' ls' hu' hls')
      (by rw [hflat u ls hu hls, hflat u' ls' hu' hls', h])
    refine ⟨by simpa using congrArg (· 0) this, ?_⟩
    have := congrArg ωSequence.tail this
    simp only [tail_cons] at this
    rw [this]

/-- If different messages over `K` have disjoint sets of outputs, two messages with a common
output coincide. -/
private theorem eq_of_mem_outputs_leOmega
    {M : Set (WordSchema α)} (hK : ∀ u ∈ M, ∀ w ∈ M, u ≠ w → Disjoint (γ.outputs u) (γ.outputs w))
    {a b o : WordSchema α} (ha : a ∈ M) (hb : b ∈ M) (hoa : o ∈ γ.outputs a)
    (hob : o ∈ γ.outputs b) : a = b := by
  by_contra hne
  exact Set.disjoint_left.mp (hK _ ha _ hb hne) hoa hob

/-! ### Admissible factorizations with three factors -/

/-- The blocks of an admissible factorization with three factors, the last one finite or
right-infinite, at the times of the whole word. -/
theorem IsAdmissibleForTail.three_at {a b p q : List α} {c r : WordSchema α}
    (h : γ.IsAdmissibleForTail [a, b] c [p, q] r) {m m' : ℤ}
    (hm : γ ((WordSchema.fin (a ++ b) ++ c).atTime m') ((WordSchema.fin (p ++ q) ++ r).atTime m)) :
    γ ((WordSchema.fin a).atTime m') ((WordSchema.fin p).atTime m) ∧
      γ ((WordSchema.fin b).atTime m') ((WordSchema.fin q).atTime m) ∧
      γ (c.atTime m') (r.atTime m) ∧
      γ ((WordSchema.fin (a ++ b)).atTime m') ((WordSchema.fin (p ++ q)).atTime m) ∧
      γ ((WordSchema.fin b ++ c).atTime m') ((WordSchema.fin q ++ r).atTime m) := by
  obtain ⟨hin, hsuf⟩ := h.2.2 m m' (by simpa using hm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hin 0 1 (by simp) (by simp)
  · simpa using hin 1 1 (by simp) (by simp)
  · simpa using hsuf 2 (by simp)
  · simpa using hin 0 2 (by simp) (by simp)
  · simpa using hsuf 1 (by simp)

/-- The blocks of an admissible factorization with three factors, the last one finite or
right-infinite. -/
theorem IsAdmissibleForTail.mem_outputs_three {a b p q : List α} {c r : WordSchema α}
    (h : γ.IsAdmissibleForTail [a, b] c [p, q] r) :
    WordSchema.fin a ∈ γ.outputs (.fin p) ∧ WordSchema.fin b ∈ γ.outputs (.fin q) ∧
      c ∈ γ.outputs r ∧ WordSchema.fin (a ++ b) ∈ γ.outputs (.fin (p ++ q)) ∧
      WordSchema.fin b ++ c ∈ γ.outputs (.fin q ++ r) ∧
      WordSchema.fin (a ++ b) ++ c ∈ γ.outputs (.fin (p ++ q) ++ r) := by
  obtain ⟨n, n', hn⟩ := h.1
  have hn' : γ ((WordSchema.fin (a ++ b) ++ c).atTime n')
      ((WordSchema.fin (p ++ q) ++ r).atTime n) := by simpa using hn
  obtain ⟨ha, hb, hc, hab, hbc⟩ := h.three_at hn'
  exact ⟨⟨n, n', ha⟩, ⟨n, n', hb⟩, ⟨n, n', hc⟩, ⟨n, n', hab⟩, ⟨n, n', hbc⟩, ⟨n, n', hn'⟩⟩

/-- A factorization with three factors, the last one finite or right-infinite, is admissible
when, at all times at which the whole word is received, each block is received for the
corresponding input block. -/
theorem isAdmissibleForTail_three_of {a b p q : List α} {c r : WordSchema α}
    (hout : WordSchema.fin (a ++ b) ++ c ∈ γ.outputs (.fin (p ++ q) ++ r))
    (h : ∀ m m' : ℤ,
      γ ((WordSchema.fin (a ++ b) ++ c).atTime m') ((WordSchema.fin (p ++ q) ++ r).atTime m) →
      γ ((WordSchema.fin a).atTime m') ((WordSchema.fin p).atTime m) ∧
        γ ((WordSchema.fin b).atTime m') ((WordSchema.fin q).atTime m) ∧
        γ (c.atTime m') (r.atTime m) ∧
        γ ((WordSchema.fin (a ++ b)).atTime m') ((WordSchema.fin (p ++ q)).atTime m) ∧
        γ ((WordSchema.fin b ++ c).atTime m') ((WordSchema.fin q ++ r).atTime m)) :
    γ.IsAdmissibleForTail [a, b] c [p, q] r := by
  refine ⟨by simpa using hout, rfl, fun m m' hm => ?_⟩
  have hm' : γ ((WordSchema.fin (a ++ b) ++ c).atTime m')
      ((WordSchema.fin (p ++ q) ++ r).atTime m) := by simpa using hm
  obtain ⟨ha, hb, hc, hab, hbc⟩ := h m m' hm'
  refine ⟨fun s k hk hsk => ?_, fun s hs => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hsk
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ k = 1) ∨ (s = 1 ∧ k = 1) ∨
        (s = 0 ∧ k = 2) := by omega
    · simpa using ha
    · simpa using hb
    · simpa using hab
  · simp only [List.length_cons, List.length_nil] at hs
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · simpa using hm'
    · simpa using hbc
    · simpa using hc

/-! ### Finite last factors and the `η = *` notions -/

private theorem take_drop_append_singleton_of_le {β : Type*} {L : List β} {a : β} {s p : ℕ}
    (h : s + p ≤ L.length) : ((L ++ [a]).drop s).take p = (L.drop s).take p := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem take_drop_append_singleton_eq {β : Type*} {L : List β} {a : β} {s p : ℕ}
    (hp : 0 < p) (h : s + p = L.length + 1) :
    ((L ++ [a]).drop s).take p = L.drop s ++ [a] := by
  rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]

/-- With a finite last factor, `IsAdmissibleForTail` is the admissibility `IsAdmissibleFor` of
finite factorizations used for `η = *`. -/
theorem isAdmissibleForTail_fin_iff [Inhabited α] {xs ws : List (List α)} {v z : List α} :
    γ.IsAdmissibleForTail xs (.fin v) ws (.fin z) ↔
      γ.IsAdmissibleFor (xs ++ [v]) (ws ++ [z]) := by
  simp only [IsAdmissibleForTail, IsAdmissibleFor, IsAdmissible, WordSchema.fin_append_fin,
    List.flatten_append, List.flatten_singleton, WordSchema.SameIndex, List.length_append,
    List.length_singleton]
  constructor
  · rintro ⟨hout, hlen, hb⟩
    refine ⟨hout, by omega, fun n n' hn s p hp => ?_⟩
    rcases p with _ | p
    · exact hp.elim
    obtain ⟨hp, hsp⟩ := hp
    simp only [List.length_append, List.length_singleton] at hsp
    obtain ⟨hin, hsuf⟩ := hb n n' hn
    simp only [WordSchema.segment, WordSchema.flatten]
    rcases Nat.lt_or_ge (s + p) (ws.length + 1) with h | h
    · rw [take_drop_append_singleton_of_le (by omega), take_drop_append_singleton_of_le (by omega)]
      exact hin s p hp (by omega)
    · rw [take_drop_append_singleton_eq (by omega) (by omega),
        take_drop_append_singleton_eq (by omega) (by omega)]
      simpa using hsuf s (by omega)
  · rintro ⟨hout, hlen, hb⟩
    refine ⟨hout, by omega, fun n n' hn => ⟨fun s p hp hsp => ?_, fun s hs => ?_⟩⟩
    · have := hb n n' hn s (some p) ⟨hp, by simp; omega⟩
      simp only [WordSchema.segment, WordSchema.flatten] at this
      rwa [take_drop_append_singleton_of_le (by omega),
        take_drop_append_singleton_of_le (by omega)] at this
    · have := hb n n' hn s (some (ws.length + 1 - s)) ⟨by omega, by simp; omega⟩
      simp only [WordSchema.segment, WordSchema.flatten] at this
      rw [take_drop_append_singleton_eq (by omega) (by omega),
        take_drop_append_singleton_eq (by omega) (by omega)] at this
      simpa using this

private theorem fin_mem_finMessages_of_mem_union [Inhabited α] {K : Set (List α)} {x : List α}
    (h : WordSchema.fin x ∈ finMessages K ∪ omegaMessages K) :
    WordSchema.fin x ∈ finMessages K := by
  rcases h with h | ⟨ls, -, h⟩
  · exact h
  · cases h

/-- For a channel with property `𝒫₀`, uniform `(γ, ≤ω)`-synchronization with delay `n` implies
uniform `(γ, *)`-synchronization with delay `n`: on finite outputs, `𝒫₀` makes `z₂` finite.
Original; the source does not state it. -/
theorem IsUniformlySynchronousLeOmega.isUniformlySynchronous [Inhabited α]
    (h₀ : γ.PreservesFiniteness) {K : Set (List α)} {n : ℕ}
    (h : γ.IsUniformlySynchronousLeOmega K n) : γ.IsUniformlySynchronous K n := by
  intro L hL hLK w' u v hw' ⟨m, hm, hmo⟩
  obtain ⟨z₁, z₂, h₁, h₂, h₃, hA⟩ := h L hL hLK w' u (.fin v) hw' ⟨m, .inl hm, by simpa using hmo⟩
  cases z₂ with
  | inf s =>
    have := h₀ _ _ hA.1
    simp [WordSchema.IsFin] at this
  | fin z =>
    exact ⟨z₁, z, h₁, fin_mem_finMessages_of_mem_union (by simpa using h₂),
      fin_mem_finMessages_of_mem_union (by simpa using h₃), isAdmissibleForTail_fin_iff.mp hA⟩

/-- Original: a sanity check of Definition 4.2 for `η = ≤ω`: for the noiseless channel, uniform
`(γ, ≤ω)`-synchronization with delay `n` implies the usual uniform synchronization with delay `n`
(`Language.IsUniformlySynchronous`). -/
theorem isUniformlySynchronous_of_isUniformlySynchronousLeOmega_noiseless [Inhabited α]
    {K : Set (List α)} {n : ℕ} (h : (noiseless α).IsUniformlySynchronousLeOmega K n) :
    Language.IsUniformlySynchronous K n :=
  isUniformlySynchronous_noiseless_iff.mp
    (h.isUniformlySynchronous isPChannel_noiseless.preservesFiniteness)

/-! ### Correcting codes for `η = ≤ω` and `η ∈ {*, ω}` -/

/-- A `(γ, ≤ω)`-correcting code is `(γ, *)`-correcting. This is an original and immediate
`≤ω` analogue of the first statement of [JurgensenKonstantinidis1997, Proposition 4.1], which is
stated for `η ∈ {ω, −ω}` and assumes a P-channel and `|K| > 1`; neither is needed here, as
finite messages are `≤ω`-messages. -/
theorem IsCorrectingLeOmega.isCorrecting [Inhabited α] {K : Set (List α)}
    (h : γ.IsCorrectingLeOmega K) : γ.IsCorrecting K :=
  ⟨h.1.isUniquelyDecodable, fun u hu w hw => h.2 u (.inl hu) w (.inl hw)⟩

/-- A `(γ, ≤ω)`-correcting code is `(γ, ω)`-correcting. -/
theorem IsCorrectingLeOmega.isOmegaCorrecting [Inhabited α] {K : Set (List α)}
    (h : γ.IsCorrectingLeOmega K) : γ.IsOmegaCorrecting K :=
  ⟨h.1, fun u hu w hw => h.2 u (.inr hu) w (.inr hw)⟩

/-- For a channel with property `𝒫₀`, a code is `(γ, ≤ω)`-correcting if and only if it is
`(γ, *)`-correcting and `(γ, ω)`-correcting: outputs on finite and on right-infinite inputs
differ. Original; the source does not state it. -/
theorem isCorrectingLeOmega_iff [Inhabited α] (h₀ : γ.PreservesFiniteness) {K : Set (List α)} :
    γ.IsCorrectingLeOmega K ↔ γ.IsCorrecting K ∧ γ.IsOmegaCorrecting K := by
  refine ⟨fun h => ⟨h.isCorrecting, h.isOmegaCorrecting⟩, fun ⟨hc, hω⟩ => ⟨hω.1, ?_⟩⟩
  have hmix : ∀ u ∈ finMessages K, ∀ w ∈ omegaMessages K,
      Disjoint (γ.outputs u) (γ.outputs w) := by
    rintro _ ⟨L, -, rfl⟩ _ ⟨ls, -, rfl⟩
    refine Set.disjoint_left.mpr fun o ho₁ ho₂ => ?_
    have h₁ := h₀ _ _ ho₁
    have h₂ := h₀ _ _ ho₂
    simp only [WordSchema.IsFin, iff_true, iff_false] at h₁ h₂
    exact h₂ h₁
  rintro u (hu | hu) w (hw | hw) hne
  · exact hc.2 u hu w hw hne
  · exact hmix u hu w hw
  · exact (hmix w hw u hu).symm
  · exact hω.2 u hu w hw hne

/-- For a channel with properties `𝒫₀` and `𝒫₂` and a code with more than one word,
`(γ, ≤ω)`-correcting and `(γ, ω)`-correcting coincide, by Proposition 4.1 for `η = ω`
(`Channel.IsOmegaCorrecting.isCorrecting`). Original; the source does not state it. -/
theorem isCorrectingLeOmega_iff_isOmegaCorrecting [Inhabited α] (h₀ : γ.PreservesFiniteness)
    (h₂ : γ.IsContextIndependent) {K : Set (List α)} (hK : K.Nontrivial) :
    γ.IsCorrectingLeOmega K ↔ γ.IsOmegaCorrecting K :=
  ⟨fun h => h.isOmegaCorrecting,
    fun h => (isCorrectingLeOmega_iff h₀).mpr ⟨h.isCorrecting h₂ hK, h⟩⟩

/-! ### Theorem 4.4 -/

/-- **[JurgensenKonstantinidis1997, Theorem 4.4]**, `η = ≤ω`: a `(γ, ≤ω)`-correcting code that
is uniformly `(γ, ≤ω)`-synchronous with delay `n` is right `(γ, ≤ω)`-decodable with delay `n`.
The source assumes a P-channel; the proof, which follows the source's, only uses that `K` is
`(γ, ≤ω)`-correcting. -/
theorem IsUniformlySynchronousLeOmega.isRightDecodableLeOmega [Inhabited α] {K : Set (List α)}
    {n : ℕ} (hK : γ.IsCorrectingLeOmega K) (h : γ.IsUniformlySynchronousLeOmega K n) :
    γ.IsRightDecodableLeOmega K n := by
  rintro w hw w' x y u hu u' hu' v hv hvK hxw ⟨t, rfl⟩ hA
  have hy : WordSchema.fin y ∈ γ.outputs (.fin v.flatten) := by
    simpa using hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp)
  have hm : WordSchema.fin u' ++ w ∈ finMessages K ∪ omegaMessages K :=
    fin_append_mem hK.1.1 ⟨[u'], by simpa using hu', by simp⟩ hw
  have hxw' : WordSchema.fin (x ++ y) ++ t ∈ γ.outputs (.fin u' ++ w) := by
    rwa [← WordSchema.fin_append_fin, WordSchema.fin_append_assoc]
  obtain ⟨z₁, z₂, h₁, h₂, h₃, hA₂⟩ := h v hv hvK y x t hy ⟨_, hm, hxw'⟩
  obtain ⟨-, -, -, hxy, hyt, hall⟩ := hA₂.mem_outputs_three
  have hwhole := eq_of_mem_outputs_leOmega hK.2 hm h₃ hxw' hall
  have huv : WordSchema.fin (u ++ v.flatten) ∈ finMessages K := ⟨u :: v, fun c hc =>
    (List.mem_cons.mp hc).elim (· ▸ hu) (hvK c), by simp⟩
  have hz₁ := eq_of_mem_outputs_leOmega hK.2 (.inl huv) (.inl h₁) (by simpa using hA.1) hxy
  obtain rfl := List.append_cancel_right (WordSchema.fin.inj hz₁)
  rw [← WordSchema.fin_append_fin, WordSchema.fin_append_assoc] at hwhole
  obtain ⟨rfl, rfl⟩ := eq_of_fin_append_eq hK.1 hu' hu hw h₂ hwhole
  exact ⟨rfl, hyt⟩

/-! ### Theorem 4.3 -/

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤ω`, (a) ⇒ (b): if `K` is uniformly
`(γ, ≤ω)`-synchronous with delay `n`, then every pair `(x, y)` with `(x)(y)` `γ`-admissible for
`(w₁)(w₂)`, `w₁, w₂ ∈ S(Kⁿ)`, is `(γ, ≤ω)`-synchronizing. The source assumes a P-channel and a
`(γ, ≤ω)`-correcting code; the proof, which follows the source's, works over any channel and
uses only that different finite or right-infinite messages over `K` have disjoint sets of
outputs, which `Channel.IsCorrectingLeOmega` implies. -/
theorem IsUniformlySynchronousLeOmega.hasSynchronizingPairsLeOmega [Inhabited α]
    {K : Set (List α)} {n : ℕ}
    (hK : ∀ u ∈ finMessages K ∪ omegaMessages K, ∀ w ∈ finMessages K ∪ omegaMessages K,
      u ≠ w → Disjoint (γ.outputs u) (γ.outputs w))
    (h : γ.IsUniformlySynchronousLeOmega K n) : γ.HasSynchronizingPairsLeOmega K n := by
  intro L₁ L₂ h₁ h₂ hK₁ hK₂ x y hA
  have m₁ : WordSchema.fin L₁.flatten ∈ finMessages K := ⟨L₁, hK₁, rfl⟩
  have m₂ : WordSchema.fin L₂.flatten ∈ finMessages K := ⟨L₂, hK₂, rfl⟩
  have m₁₂ : WordSchema.fin (L₁.flatten ++ L₂.flatten) ∈ finMessages K :=
    ⟨L₁ ++ L₂, fun w hw => (List.mem_append.mp hw).elim (hK₁ w) (hK₂ w), by simp⟩
  have hx : WordSchema.fin x ∈ γ.outputs (.fin L₁.flatten) := by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp)
  have hy : WordSchema.fin y ∈ γ.outputs (.fin L₂.flatten) := by
    simpa using hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp)
  have hxy : WordSchema.fin (x ++ y) ∈ γ.outputs (.fin (L₁.flatten ++ L₂.flatten)) := by
    simpa using hA.1
  have E := fun {a b o : WordSchema α} => @eq_of_mem_outputs_leOmega α γ _ hK a b o
  refine ⟨⟨_, _, m₁, m₂, hA⟩, fun w₁ w₂ m₁' m₂' hA' u v huv => ?_⟩
  obtain rfl : w₁ = L₁.flatten := WordSchema.fin.inj (E (.inl m₁') (.inl m₁)
    (by simpa using hA'.mem_outputs_segment (s := 0) Nat.one_pos (by simp)) hx)
  obtain rfl : w₂ = L₂.flatten := WordSchema.fin.inj (E (.inl m₂') (.inl m₂)
    (by simpa using hA'.mem_outputs_segment (s := 1) Nat.one_pos (by simp)) hy)
  -- Steps (1) and (2) of the source: synchronize at `x` and at `y`.
  obtain ⟨z₁, z₂, hz₁, hz₂, hz, hA₁⟩ := h L₁ h₁ hK₁ x u (.fin y ++ v) hx
    (by simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin] using huv)
  obtain ⟨s₁, s₂, hs₁, hs₂, -, hA₂⟩ := h L₂ h₂ hK₂ y (u ++ x) v hy huv
  obtain ⟨-, -, -, hux, hxyv, hall⟩ := hA₁.mem_outputs_three
  obtain ⟨-, -, -, huxy, hyv, -⟩ := hA₂.mem_outputs_three
  -- Synchronizing at `x` inside `u x y` shows `s₁ = z₁ w₁`.
  obtain ⟨t₁, t₂, ht₁, ht₂, ht, hA₃⟩ := h L₁ h₁ hK₁ x u (.fin y) hx
    ⟨_, .inl hs₁, by simpa using huxy⟩
  obtain ⟨-, -, -, hux', hxy', huxy'⟩ := hA₃.mem_outputs_three
  obtain rfl : t₁ = z₁ :=
    List.append_cancel_right (WordSchema.fin.inj (E (.inl ht₁) (.inl hz₁) hux' hux))
  obtain rfl : t₂ = .fin L₂.flatten := fin_append_cancel (a := L₁.flatten)
    (E ht₂ (.inl m₁₂) hxy' (by simpa using hxy))
  obtain rfl : s₁ = t₁ ++ L₁.flatten := List.append_cancel_right (WordSchema.fin.inj
    (E (.inl hs₁) ht huxy (by simpa using huxy')))
  -- Synchronizing at `y` inside `x y v` shows `z₂ = w₂ s₂`.
  obtain ⟨r₁, r₂, hr₁, hr₂, hr, hA₄⟩ := h L₂ h₂ hK₂ y x v hy
    ⟨_, hz₂, by simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin] using hxyv⟩
  obtain ⟨-, -, -, hxy'', hyv', hxyv'⟩ := hA₄.mem_outputs_three
  obtain rfl : r₁ = L₁.flatten :=
    List.append_cancel_right (WordSchema.fin.inj (E (.inl hr₁) (.inl m₁₂) hxy'' hxy))
  obtain rfl : r₂ = s₂ := fin_append_cancel (E hr₂ hs₂ hyv' hyv)
  obtain rfl : z₂ = .fin L₂.flatten ++ r₂ := fin_append_cancel (a := L₁.flatten) (by
    rw [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin]
    exact E hz₂ hr (by
      simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin] using hxyv) hxyv')
  refine ⟨t₁, r₂, hz₁, hs₂, by
    simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin, List.append_assoc]
      using hz, ?_⟩
  refine isAdmissibleForTail_three_of
    (by simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin, List.append_assoc]
      using hall) fun m m' hm => ?_
  obtain ⟨hu, -, -, -, hxyv⟩ := hA₁.three_at
    (by simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin, List.append_assoc]
      using hm)
  obtain ⟨-, -, hv, huxy, -⟩ := hA₂.three_at (by simpa only [List.append_assoc] using hm)
  obtain ⟨-, -, -, -, hxy⟩ := hA₃.three_at (by simpa using huxy)
  exact ⟨hu, by simpa using hxy, hv, by simpa only [List.append_assoc] using huxy,
    by simpa only [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin] using hxyv⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤ω`, (b) ⇒ (a): if every pair `(x, y)`
that is `γ`-admissible for a pair of products of `n` codewords is `(γ, ≤ω)`-synchronizing, then
`K` is uniformly `(γ, ≤ω)`-synchronous with delay `n + n`. The source assumes a P-channel and a
`(γ, ≤ω)`-correcting code `K ⊆ X⁺`; the proof uses only properties `𝒫₁` and `𝒫₃` and that `K`
does not contain the empty word. -/
theorem HasSynchronizingPairsLeOmega.isUniformlySynchronousLeOmega [Inhabited α]
    (h₁ : γ.HasAdmissibleFactorizations) (h₃ : γ.EmptyToEmpty) {K : Set (List α)}
    (hK : [] ∉ K) {n : ℕ} (h : γ.HasSynchronizingPairsLeOmega K n) :
    γ.IsUniformlySynchronousLeOmega K (n + n) := by
  intro L hL hLK w' u v hw' huv
  have hK₁ : ∀ w ∈ L.take n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_take hw)
  have hK₂ : ∀ w ∈ L.drop n, w ∈ K := fun w hw => hLK w (List.mem_of_mem_drop hw)
  have hl₁ : (L.take n).length = n := by simp [hL]
  have hl₂ : (L.drop n).length = n := by simp [hL]
  rw [← List.take_append_drop n L, List.flatten_append] at hw' ⊢
  obtain ⟨x, y, rfl, hA⟩ := exists_isAdmissibleFor_pair h₁ h₃ hw'
  obtain ⟨z₁, z₂, hz₁, hz₂, hz, hA'⟩ := (h _ _ hl₁ hl₂ hK₁ hK₂ x y hA).2 _ _ ⟨_, hK₁, rfl⟩
    ⟨_, hK₂, rfl⟩ hA u v (by simpa only [List.append_assoc] using huv)
  have hz₁' : WordSchema.fin (z₁ ++ ((L.take n).flatten ++ (L.drop n).flatten)) ∈
      finMessages K := by
    obtain ⟨A, hA, hA'⟩ := hz₁
    refine ⟨A ++ L.drop n, fun w hw => (List.mem_append.mp hw).elim (hA w) (hK₂ w), ?_⟩
    rw [List.flatten_append, ← WordSchema.fin.inj hA', List.append_assoc]
  have hz₂' := fin_append_mem hK ⟨_, hK₁, rfl⟩ hz₂
  rw [← WordSchema.fin_append_assoc, WordSchema.fin_append_fin] at hz₂'
  simp only [List.append_assoc] at hz hz₁' hz₂' ⊢
  exact ⟨z₁, z₂, hz₁', hz₂', hz, hA'⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.3]**, `η = ≤ω`: if `K` does not contain the empty
word and different finite or right-infinite messages over `K` have disjoint sets of outputs, as
for every `(γ, ≤ω)`-correcting code (`Channel.IsCorrectingLeOmega`), then `K` is uniformly
`(γ, ≤ω)`-synchronous if and only if, for some `n`, every pair `(x, y)` with `(x)(y)`
`γ`-admissible for `(w₁)(w₂)`, `w₁, w₂ ∈ S(Kⁿ)`, is `(γ, ≤ω)`-synchronizing. The source assumes
that `γ` is a P-channel; the proof uses only properties `𝒫₁` and `𝒫₃`. -/
theorem exists_isUniformlySynchronousLeOmega_iff [Inhabited α]
    (h₁ : γ.HasAdmissibleFactorizations) (h₃ : γ.EmptyToEmpty) {K : Set (List α)}
    (hK₀ : [] ∉ K)
    (hK : ∀ u ∈ finMessages K ∪ omegaMessages K, ∀ w ∈ finMessages K ∪ omegaMessages K,
      u ≠ w → Disjoint (γ.outputs u) (γ.outputs w)) :
    (∃ n, γ.IsUniformlySynchronousLeOmega K n) ↔ ∃ n, γ.HasSynchronizingPairsLeOmega K n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.hasSynchronizingPairsLeOmega hK⟩,
    fun ⟨n, h⟩ => ⟨n + n, h.isUniformlySynchronousLeOmega h₁ h₃ hK₀⟩⟩

end Channel

end Cslib.Language
