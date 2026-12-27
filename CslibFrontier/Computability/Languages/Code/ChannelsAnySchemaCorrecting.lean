/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchema

/-!
# Error-detecting and error-correcting codes for all kinds of messages

This file states Definition 4.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997,
p. 531] for channels on all word schemata (`FullChannel`) and for the messages
`η ∈ {*, ω, -ω, ζ}`, and proves Proposition 4.1 (p. 533).

* `negOmegaMessages K`: the left-infinite messages `⋯ u₂ u₁ u₀` over `K`, the word schemata in
  `S(K^{-ω})`, with the last symbol of `u₀` at position `0` (p. 519).
* `FullChannel.IsDetectingOn`, `FullChannel.IsCorrectingOn`: the conditions of Definition 4.1 on
  a set of messages. The source takes one fixed word schema `S(w)` per word (p. 517); here every
  word schema of a message word is a message, and messages are compared up to equivalence. As
  output sets are closed under equivalence and do not change when the input is replaced by an
  equivalent one (`FullChannel.mem_outputs_of_equiv`, `FullChannel.outputs_eq_of_equiv`), the
  readings agree. Only bi-infinite schemata have equivalent schemata other than themselves.
* `FullChannel.IsDetecting`, `FullChannel.IsCorrecting` and their versions for `ω`, `-ω` and
  `ζ`: Definition 4.1 for `η ∈ {*, ω, -ω, ζ}`. Definition 4.1 as printed lists
  `η ∈ {*, ω, -ω, ≤ω, ≤-ω, ≤ζ}`; `η = ζ` is the evident extension, which the source uses in
  Proposition 4.1 and Example 4.1(3). Definition 4.1 assumes a P-channel; like
  `Channel.IsCorrecting`, the predicates are stated for any channel, and results list the
  conditions they use.

## Main results

* Duality: `FullChannel.isOmegaCorrecting_mirror_iff`: `K` is `(γ, -ω)`-correcting if and only
  if its reversal is `(γ̃, ω)`-correcting for the dual channel `γ̃ = γ.mirror`, and similarly
  for `*` and `ζ`.
* Agreement with the parts of a channel under `𝒫₀`: `FullChannel.isCorrecting_iff`,
  `FullChannel.isOmegaCorrecting_iff` (for `Channel`) and `FullChannel.isZetaCorrecting_iff`
  (for `ZetaChannel`, the model of module ChannelsZeta).
* **Proposition 4.1** for channels with `𝒫₀` and `𝒫₂` (in particular P-channels):
  `FullChannel.IsOmegaCorrecting.isCorrecting` and
  `FullChannel.IsNegOmegaCorrecting.isCorrecting` (if `|K| > 1`, `(γ, ω)`- or
  `(γ, -ω)`-correcting codes are `(γ, *)`-correcting), and
  `FullChannel.IsZetaCorrecting.isOmegaCorrecting` and
  `FullChannel.IsZetaCorrecting.isNegOmegaCorrecting` (if `|K| > 2`, `(γ, ζ)`-correcting codes
  are `(γ, ω)`- and `(γ, -ω)`-correcting). Only the consequence
  `FullChannel.HasContextIndependentOutputs` of `𝒫₂` is used, as in the source.
* `FullChannel.noiseless`: the noiseless channel; for it, the correcting and the detecting codes
  are exactly the codes, ω-, (−ω)- and ζ-codes, so the notions are not vacuous. It is stationary
  and satisfies `𝒫₀`, `𝒫₂` (`FullChannel.isContextIndependent_noiseless`) and `𝒫₃`, so the
  hypotheses of Proposition 4.1 hold together.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§2–4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence AnySchema

variable {α : Type*}

/-- The left-infinite messages over `K` [JurgensenKonstantinidis1997, p. 525], the word
schemata in `S(K^{-ω})`: `⋯ u₂ u₁ u₀` with `uₖ ∈ K`, where the last symbol of `u₀` is at
position `0` (p. 519). -/
def negOmegaMessages [Inhabited α] (K : Set (List α)) : Set (AnySchema α) :=
  {y | ∃ ls : ωSequence (List α), (∀ k, ls k ∈ K) ∧
    y = .neg (ωSequence.flatten ⟨fun k => (ls k).reverse⟩)}

theorem image_reverse_finMessages (K : Language α) :
    reverse '' (ofSchema '' finMessages K) = ofSchema '' finMessages (Language.reverse K) := by
  ext y
  simp only [Set.mem_image, finMessages, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨(L.map List.reverse).reverse, fun w hw => ?_, rfl⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
      change v.reverse.reverse ∈ K
      rw [List.reverse_reverse]
      exact hL v hv
    · simp [reverse, List.reverse_flatten]
  · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨(L.map List.reverse).reverse, fun w hw => ?_, rfl⟩, rfl⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
      exact hL v hv
    · simp [reverse, List.reverse_flatten]

theorem image_reverse_negOmegaMessages [Inhabited α] (K : Language α) :
    reverse '' negOmegaMessages K = ofSchema '' omegaMessages (Language.reverse K) := by
  ext y
  simp only [Set.mem_image, negOmegaMessages, omegaMessages, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨ls, hls, rfl⟩, rfl⟩
    refine ⟨_, ⟨⟨fun k => (ls k).reverse⟩, fun k => ?_, rfl⟩, rfl⟩
    change (ls k).reverse.reverse ∈ K
    rw [List.reverse_reverse]
    exact hls k
  · rintro ⟨_, ⟨ls, hls, rfl⟩, rfl⟩
    refine ⟨_, ⟨⟨fun k => (ls k).reverse⟩, fun k => hls k, rfl⟩, ?_⟩
    exact congrArg (fun s => ofSchema (.inf (ωSequence.flatten s)))
      (ωSequence.ext fun k => List.reverse_reverse _)

theorem image_reverse_bi_zetaMessages [Inhabited α] (K : Language α) :
    reverse '' (bi '' zetaMessages K) = bi '' zetaMessages (Language.reverse K) := by
  have key : ∀ (K : Language α) y, y ∈ zetaMessages (Language.reverse K) →
      (fun i => y (-i)) ∈ zetaMessages K :=
    fun K y ⟨ψ, hψ⟩ => ⟨_, mem_zetaFactorizations_reverse hψ⟩
  ext y
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, key (Language.reverse K) _ (by rwa [Language.reverse_reverse]), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨_, key _ _ hy, rfl⟩, by simp [reverse]⟩

namespace FullChannel

variable (γ : FullChannel α)

/-- The condition of [JurgensenKonstantinidis1997, Definition 4.1(a)] on the set `M` of
messages: `⟨w⟩_γ ∩ M` consists of `w`, up to equivalence. -/
def IsDetectingOn (M : Set (AnySchema α)) : Prop :=
  ∀ w ∈ M, w ∈ γ.outputs w ∧ ∀ u ∈ γ.outputs w, u ∈ M → u.Equiv w

/-- The condition of [JurgensenKonstantinidis1997, Definition 4.1(b)] on the set `M` of
messages: messages that are not equivalent have disjoint sets of outputs. -/
def IsCorrectingOn (M : Set (AnySchema α)) : Prop :=
  ∀ u ∈ M, ∀ w ∈ M, ¬u.Equiv w → Disjoint (γ.outputs u) (γ.outputs w)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = *`] -/
def IsDetecting (K : Set (List α)) : Prop :=
  IsUniquelyDecodable K ∧ γ.IsDetectingOn (ofSchema '' finMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = *`] -/
def IsCorrecting (K : Set (List α)) : Prop :=
  IsUniquelyDecodable K ∧ γ.IsCorrectingOn (ofSchema '' finMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = ω`] -/
def IsOmegaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧ γ.IsDetectingOn (ofSchema '' omegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ω`] -/
def IsOmegaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧ γ.IsCorrectingOn (ofSchema '' omegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = -ω`] -/
def IsNegOmegaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsNegOmegaCode K ∧ γ.IsDetectingOn (negOmegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = -ω`] -/
def IsNegOmegaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsNegOmegaCode K ∧ γ.IsCorrectingOn (negOmegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = ζ`] -/
def IsZetaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsZetaCode K ∧ γ.IsDetectingOn (bi '' zetaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ζ`] -/
def IsZetaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsZetaCode K ∧ γ.IsCorrectingOn (bi '' zetaMessages K)

/-! ### Duality -/

variable {γ}

theorem isCorrectingOn_mirror_iff {M : Set (AnySchema α)} :
    γ.mirror.IsCorrectingOn M ↔ γ.IsCorrectingOn (reverse '' M) := by
  have hE : ∀ u w : AnySchema α, u.reverse.Equiv w.reverse ↔ u.Equiv w := fun u w =>
    ⟨fun h => by simpa using h.reverse, Equiv.reverse⟩
  have hD : ∀ u w : AnySchema α, Disjoint (γ.mirror.outputs u) (γ.mirror.outputs w) ↔
      Disjoint (γ.outputs u.reverse) (γ.outputs w.reverse) := fun u w => by
    simp only [outputs_mirror]
    exact ⟨fun h => Set.disjoint_left.mpr fun z hu hw =>
        Set.disjoint_left.mp h (by rwa [Set.mem_preimage, reverse_reverse])
          (by rwa [Set.mem_preimage, reverse_reverse]),
      fun h => Set.disjoint_left.mpr fun z hu hw => Set.disjoint_left.mp h hu hw⟩
  constructor
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ huw
    exact (hD u w).mp (h u hu w hw fun h' => huw ((hE u w).mpr h'))
  · intro h u hu w hw huw
    exact (hD u w).mpr (h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ fun h' => huw ((hE u w).mp h'))

/-- Duality for `η = *`: `K` is `(γ, *)`-correcting if and only if its reversal is
`(γ̃, *)`-correcting for the dual channel `γ̃`. -/
theorem isCorrecting_mirror_iff {K : Language α} :
    γ.mirror.IsCorrecting (Language.reverse K) ↔ γ.IsCorrecting K := by
  unfold IsCorrecting
  rw [isCorrectingOn_mirror_iff, image_reverse_finMessages, isUniquelyDecodable_reverse_iff,
    Language.reverse_reverse]

/-- Duality for `η = -ω`: `K` is `(γ, -ω)`-correcting if and only if its reversal is
`(γ̃, ω)`-correcting for the dual channel `γ̃`. -/
theorem isOmegaCorrecting_mirror_iff [Inhabited α] {K : Language α} :
    γ.mirror.IsOmegaCorrecting (Language.reverse K) ↔ γ.IsNegOmegaCorrecting K := by
  unfold IsOmegaCorrecting IsNegOmegaCorrecting IsNegOmegaCode
  rw [isCorrectingOn_mirror_iff, ← image_reverse_negOmegaMessages, Set.image_image]
  simp only [reverse_reverse, Set.image_id']

/-- Duality for `η = ζ`. -/
theorem isZetaCorrecting_mirror_iff [Inhabited α] {K : Language α} :
    γ.mirror.IsZetaCorrecting (Language.reverse K) ↔ γ.IsZetaCorrecting K := by
  unfold IsZetaCorrecting
  rw [isCorrectingOn_mirror_iff, image_reverse_bi_zetaMessages]
  rw [Language.reverse_reverse]
  exact and_congr_left' ⟨fun h => by simpa using h.reverse, IsZetaCode.reverse⟩

/-! ### Agreement with `Channel` and `ZetaChannel` -/

private theorem eq_ofSchema_of_sameIndex {y' : AnySchema α} {y : WordSchema α}
    (h : SameIndex y' (ofSchema y)) : ∃ z, y' = ofSchema z := by
  rcases y' with z | s | z
  · exact ⟨z, rfl⟩
  all_goals rcases y with _ | _ <;> exact absurd h id

private theorem eq_bi_of_sameIndex {y' : AnySchema α} {y : ℤ → α} (h : SameIndex y' (bi y)) :
    ∃ z, y' = bi z := by
  rcases y' with (_ | _) | s | z
  · exact absurd h id
  · exact absurd h id
  · exact absurd h id
  · exact ⟨z, rfl⟩

private theorem isCorrectingOn_ofSchema_iff (h₀ : γ.PreservesFiniteness)
    {M : Set (WordSchema α)} : γ.IsCorrectingOn (ofSchema '' M) ↔
      ∀ u ∈ M, ∀ w ∈ M, u ≠ w → Disjoint (γ.toChannel.outputs u) (γ.toChannel.outputs w) := by
  have hE : ∀ u w : WordSchema α, (ofSchema u).Equiv (ofSchema w) ↔ u = w := fun u w =>
    (equiv_iff_eq fun _ => by simp).trans ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩
  simp only [outputs_toChannel]
  constructor
  · rintro h u hu w hw huw
    exact (h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ ((hE u w).not.mpr huw)).preimage _
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ huw
    refine Set.disjoint_left.mpr fun z hzu hzw => ?_
    obtain ⟨z, rfl⟩ := eq_ofSchema_of_sameIndex (h₀ _ _ hzu)
    exact Set.disjoint_left.mp (h u hu w hw ((hE u w).not.mp huw)) hzu hzw

/-- Under `𝒫₀`, `(γ, *)`-correcting codes are those of the part of `γ` on `𝓘(X^{≤ω})`. -/
theorem isCorrecting_iff (h₀ : γ.PreservesFiniteness) {K : Set (List α)} :
    γ.IsCorrecting K ↔ γ.toChannel.IsCorrecting K := by
  rw [IsCorrecting, Channel.IsCorrecting, isCorrectingOn_ofSchema_iff h₀]

/-- Under `𝒫₀`, `(γ, ω)`-correcting codes are those of the part of `γ` on `𝓘(X^{≤ω})`. -/
theorem isOmegaCorrecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness) {K : Set (List α)} :
    γ.IsOmegaCorrecting K ↔ γ.toChannel.IsOmegaCorrecting K := by
  rw [IsOmegaCorrecting, Channel.IsOmegaCorrecting, isCorrectingOn_ofSchema_iff h₀]

/-- Under `𝒫₀`, `(γ, ζ)`-correcting codes are those of the part of `γ` on bi-infinite instances,
as defined in module ChannelsZeta. -/
theorem isZetaCorrecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness) {K : Set (List α)} :
    γ.IsZetaCorrecting K ↔ γ.toZetaChannel.IsZetaCorrecting K := by
  refine and_congr_right fun _ => ?_
  simp only [outputs_toZetaChannel]
  constructor
  · intro h u hu w hw huw
    exact (h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ huw).preimage _
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ huw
    refine Set.disjoint_left.mpr fun z hzu hzw => ?_
    obtain ⟨z, rfl⟩ := eq_bi_of_sameIndex (h₀ _ _ hzu)
    exact Set.disjoint_left.mp (h u hu w hw huw) hzu hzw

/-! ### Proposition 4.1 -/

private theorem nontrivial_reverse {K : Language α} (hK : K.Nontrivial) :
    (Language.reverse K).Nontrivial := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hK
  refine ⟨x.reverse, ?_, y.reverse, ?_, fun h => hxy (List.reverse_injective h)⟩
  · change x.reverse.reverse ∈ K
    rwa [List.reverse_reverse]
  · change y.reverse.reverse ∈ K
    rwa [List.reverse_reverse]

/-- **[JurgensenKonstantinidis1997, Proposition 4.1]**, first statement, for `η = ω`: for a
channel with `𝒫₀` and `𝒫₂` (in particular, a P-channel), if `|K| > 1` and `K` is
`(γ, ω)`-correcting, then `K` is `(γ, *)`-correcting. -/
theorem IsOmegaCorrecting.isCorrecting [Inhabited α] (h₀ : γ.PreservesFiniteness)
    (h₂ : γ.HasContextIndependentOutputs) {K : Set (List α)} (hK : K.Nontrivial)
    (h : γ.IsOmegaCorrecting K) : γ.IsCorrecting K := by
  rw [isOmegaCorrecting_iff h₀] at h
  rw [isCorrecting_iff h₀]
  refine h.isCorrecting_of_mem_outputs_append (fun v s z hz => ?_) hK
  rw [outputs_toChannel] at hz ⊢
  rcases z with z | z
  · exact h₂ nil (ofSchema (.fin v)) (ofSchema (.fin z)) (ofSchema (.inf s)) _ _ rfl rfl hz
  · exact absurd (h₀ _ _ hz) id

/-- **[JurgensenKonstantinidis1997, Proposition 4.1]**, first statement, for `η = -ω`, by
duality: for a channel with `𝒫₀` and `𝒫₂`, if `|K| > 1` and `K` is `(γ, -ω)`-correcting, then
`K` is `(γ, *)`-correcting. -/
theorem IsNegOmegaCorrecting.isCorrecting [Inhabited α] (h₀ : γ.PreservesFiniteness)
    (h₂ : γ.HasContextIndependentOutputs) {K : Language α} (hK : K.Nontrivial)
    (h : γ.IsNegOmegaCorrecting K) : γ.IsCorrecting K := by
  rw [← isOmegaCorrecting_mirror_iff] at h
  rw [← isCorrecting_mirror_iff]
  exact h.isCorrecting h₀.mirror h₂.mirror (nontrivial_reverse hK)

private theorem exists_mem_ne_ne {K : Set (List α)} (hK : 2 < K.encard) (a b : List α) :
    ∃ c ∈ K, c ≠ a ∧ c ≠ b := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have hsub : K ⊆ {a, b} := fun c hc' => by
    by_cases hca : c = a
    · exact .inl hca
    · exact .inr (hc c hc' hca)
  have := (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)
  rw [Set.encard_singleton] at this
  exact absurd (hK.trans_le this) (by decide)

/-- The bi-infinite word `c^{-ω} [ψ]`, with `[ψ]` starting at position `0`, concatenated from the
factorization `⋯ c c ψ(0) ψ(1) ⋯`. -/
private theorem zetaFlatten_const_append [Inhabited α] (ψ : ωSequence (List α)) (c : List α)
    (i : ℤ) : zetaFlatten (fun i => if 0 ≤ i then ψ i.toNat else c) i =
      if 0 ≤ i then ψ.flatten i.toNat else (ωSequence.const c.reverse).flatten (-i - 1).toNat := by
  cases i with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    exact congrArg (fun s : ωSequence (List α) => s.flatten n) (ωSequence.ext fun k => by simp)
  | negSucc n =>
    simp only [show ¬(0 ≤ Int.negSucc n) by omega, ite_false,
      show (-Int.negSucc n - 1).toNat = n by omega]
    exact congrArg (fun s : ωSequence (List α) => s.flatten n) (ωSequence.ext fun k => by simp)

/-- **[JurgensenKonstantinidis1997, Proposition 4.1]**, second statement, `ω` part: for a channel
with `𝒫₀` and `𝒫₂`, if `|K| > 2` and `K` is `(γ, ζ)`-correcting, then `K` is
`(γ, ω)`-correcting. The proof follows the source: prefixing `c^{-ω}` for a word `c ∈ K`
different from the first factors of the two messages turns a common output into a common output
of two ζ-messages, which must be equivalent; as `K` is a ζ-code, the messages agree. -/
theorem IsZetaCorrecting.isOmegaCorrecting [Inhabited α] (h₀ : γ.PreservesFiniteness)
    (h₂ : γ.HasContextIndependentOutputs) {K : Set (List α)} (hK : 2 < K.encard)
    (h : γ.IsZetaCorrecting K) : γ.IsOmegaCorrecting K := by
  refine ⟨h.1.isOmegaCode, ?_⟩
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩ _ ⟨_, ⟨υ, hυ, rfl⟩, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨c, hc, hc₁, hc₂⟩ := exists_mem_ne_ne hK (φ 0) (υ 0)
  obtain ⟨z, rfl⟩ : ∃ z', z = ofSchema (.inf z') := by
    rcases z with (z | z) | z | z
    exacts [absurd (h₀ _ _ hz₁) id, ⟨z, rfl⟩, absurd (h₀ _ _ hz₁) id, absurd (h₀ _ _ hz₁) id]
  -- The factorization `⋯ c c ψ(0) ψ(1) ⋯` and its concatenation `c^{-ω} [ψ]`.
  let χ (ψ : ωSequence (List α)) : ℤ → List α := fun i => if 0 ≤ i then ψ i.toNat else c
  have hmsg : ∀ ψ : ωSequence (List α), (∀ k, ψ k ∈ K) →
      χ ψ ∈ zetaFactorizations K (zetaFlatten (χ ψ)) := fun ψ hψ =>
    ⟨fun i => by dsimp only [χ]; split_ifs; exacts [hψ _, hc], 0, fun i => by rw [zero_add]⟩
  have hout : ∀ ψ : ωSequence (List α), ofSchema (.inf z) ∈ γ.outputs (ofSchema (.inf ψ.flatten)) →
      bi (fun i => if 0 ≤ i then z i.toNat else (ωSequence.const c.reverse).flatten (-i - 1).toNat)
        ∈ γ.outputs (bi (zetaFlatten (χ ψ))) := fun ψ hψ => by
    have := h₂ (neg (ωSequence.const c.reverse).flatten) _ _ nil _ _ rfl rfl hψ
    convert this using 3
    exact funext (zetaFlatten_const_append ψ c)
  -- The two ζ-messages have a common output, so they are equivalent.
  obtain ⟨j, hj⟩ : (bi (zetaFlatten (χ φ))).Equiv (bi (zetaFlatten (χ υ))) := by
    by_contra hne'
    exact Set.disjoint_left.mp (h.2 _ ⟨_, ⟨_, hmsg φ hφ⟩, rfl⟩ _ ⟨_, ⟨_, hmsg υ hυ⟩, rfl⟩ hne')
      (hout φ hz₁) (hout υ hz₂)
  obtain ⟨n, hn⟩ := h.1.2 _ _ (hmsg φ hφ) (χ υ) ⟨(hmsg υ hυ).1, -j, fun i => by
    rw [hj (-j + i), ← add_assoc, add_neg_cancel, zero_add]⟩
  have h0 := hn 0
  have h1 := hn (-n)
  simp only [χ, le_refl, ite_true, Int.toNat_zero, add_zero, add_neg_cancel] at h0 h1
  obtain rfl : n = 0 := by
    rcases lt_trichotomy n 0 with hn' | rfl | hn'
    · exact absurd (by simpa [show ¬(0 ≤ n) by omega] using h0) (Ne.symm hc₁)
    · rfl
    · exact absurd (by simpa [show ¬(n ≤ 0) by omega] using h1) hc₂
  have hφυ : φ = υ := ωSequence.ext fun k => by simpa [χ] using hn k
  rw [hφυ]
  exact AnySchema.Equiv.refl _

/-- **[JurgensenKonstantinidis1997, Proposition 4.1]**, second statement, `-ω` part, by
duality: for a channel with `𝒫₀` and `𝒫₂`, if `|K| > 2` and `K` is `(γ, ζ)`-correcting, then
`K` is `(γ, -ω)`-correcting. -/
theorem IsZetaCorrecting.isNegOmegaCorrecting [Inhabited α] (h₀ : γ.PreservesFiniteness)
    (h₂ : γ.HasContextIndependentOutputs) {K : Language α} (hK : 2 < K.encard)
    (h : γ.IsZetaCorrecting K) : γ.IsNegOmegaCorrecting K := by
  rw [← isZetaCorrecting_mirror_iff] at h
  rw [← isOmegaCorrecting_mirror_iff]
  refine h.isOmegaCorrecting h₀.mirror h₂.mirror (hK.trans_le ?_)
  refine Set.encard_le_encard_of_injOn (f := List.reverse) (fun w hw => ?_)
    List.reverse_injective.injOn
  change w.reverse.reverse ∈ K
  rwa [List.reverse_reverse]

/-! ### The noiseless channel -/

variable (α) in
/-- The noiseless channel [JurgensenKonstantinidis1997, p. 524]: it outputs the input schema at
any time. As for `Channel.noiseless`, it ignores the times, so that it satisfies `𝒫₂` even for
the empty word schema, all of whose instances coincide. -/
def noiseless : FullChannel α := fun y' y => ∃ w : AnySchema α, ∃ n n' : ℤ,
  y' = w.atTime n' ∧ y = w.atTime n

theorem noiseless_atTime {y y' : AnySchema α} {n n' : ℤ} :
    noiseless α (y'.atTime n') (y.atTime n) ↔ y'.Equiv y := by
  constructor
  · rintro ⟨w, m, m', h', h⟩
    exact (Equiv.of_atTime_eq h').trans (Equiv.of_atTime_eq h).symm
  · intro h
    obtain ⟨j, hj⟩ := h.atTime
    exact ⟨y, n, n' - j, hj n', rfl⟩

@[simp]
theorem outputs_noiseless (y : AnySchema α) : (noiseless α).outputs y = {y' | y'.Equiv y} := by
  ext y'
  exact ⟨fun ⟨_, _, h⟩ => noiseless_atTime.mp h, fun h => ⟨0, 0, noiseless_atTime.mpr h⟩⟩

theorem isStationary_noiseless : (noiseless α).IsStationary := fun _ _ _ _ => by
  simp only [noiseless_atTime]

theorem preservesFiniteness_noiseless : (noiseless α).PreservesFiniteness := by
  intro y y' h
  rcases (show y'.Equiv y by simpa using h).eq_or with rfl | ⟨_, _, _, rfl, rfl, _⟩
  · rcases y' with (_ | _) | _ | _ <;> trivial
  · trivial

theorem emptyToEmpty_noiseless : (noiseless α).EmptyToEmpty := fun _ _ =>
  noiseless_atTime.mpr (AnySchema.Equiv.refl _)

/-- The noiseless channel satisfies `𝒫₂`: equivalent middle factors give equivalent
concatenations (`AnySchema.append₃_equiv`). -/
theorem isContextIndependent_noiseless : (noiseless α).IsContextIndependent :=
  fun _ _ _ _ _ _ _ _ hx hx' hv =>
    noiseless_atTime.mpr (append₃_equiv hx hx' (noiseless_atTime.mp hv))

/-- The noiseless channel satisfies the consequence of `𝒫₂` used in Proposition 4.1. -/
theorem hasContextIndependentOutputs_noiseless : (noiseless α).HasContextIndependentOutputs :=
  isContextIndependent_noiseless.hasContextIndependentOutputs

theorem isCorrectingOn_noiseless (M : Set (AnySchema α)) : (noiseless α).IsCorrectingOn M :=
  fun _ _ _ _ huw => Set.disjoint_left.mpr fun z hu hw => by
    simp only [outputs_noiseless, Set.mem_ofPred_eq] at hu hw
    exact huw (hu.symm.trans hw)

theorem isDetectingOn_noiseless (M : Set (AnySchema α)) : (noiseless α).IsDetectingOn M :=
  fun _ _ => ⟨by simpa using AnySchema.Equiv.refl _, fun _ hu _ => by simpa using hu⟩

/-- For the noiseless channel, the `(γ, *)`-correcting codes are the codes. -/
theorem isCorrecting_noiseless_iff {K : Set (List α)} :
    (noiseless α).IsCorrecting K ↔ IsUniquelyDecodable K :=
  and_iff_left (isCorrectingOn_noiseless _)

theorem isDetecting_noiseless_iff {K : Set (List α)} :
    (noiseless α).IsDetecting K ↔ IsUniquelyDecodable K :=
  and_iff_left (isDetectingOn_noiseless _)

theorem isOmegaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsOmegaCorrecting K ↔ IsOmegaCode K :=
  and_iff_left (isCorrectingOn_noiseless _)

theorem isOmegaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsOmegaDetecting K ↔ IsOmegaCode K :=
  and_iff_left (isDetectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, -ω)`-correcting codes are the (−ω)-codes. -/
theorem isNegOmegaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsNegOmegaCorrecting K ↔ IsNegOmegaCode K :=
  and_iff_left (isCorrectingOn_noiseless _)

theorem isNegOmegaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsNegOmegaDetecting K ↔ IsNegOmegaCode K :=
  and_iff_left (isDetectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, ζ)`-correcting codes are the ζ-codes. -/
theorem isZetaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsZetaCorrecting K ↔ IsZetaCode K :=
  and_iff_left (isCorrectingOn_noiseless _)

theorem isZetaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsZetaDetecting K ↔ IsZetaCode K :=
  and_iff_left (isDetectingOn_noiseless _)

end FullChannel

end Cslib.Language
