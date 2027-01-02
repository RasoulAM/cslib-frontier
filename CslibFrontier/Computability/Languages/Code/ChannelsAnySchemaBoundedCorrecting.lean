/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaCorrecting
public import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationLeOmega

/-!
# Error-detecting and error-correcting codes for the bounded index sets

Definition 4.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, p. 531] is stated
for `η ∈ {*, ω, -ω, ≤ω, ≤-ω, ζ, ≤ζ}`. The module ChannelsAnySchemaCorrecting covers
`η ∈ {*, ω, -ω, ζ}` for channels on all word schemata (`FullChannel`). This file adds the bounded
index sets `η ∈ {≤ω, ≤-ω, ≤ζ}`.

An `η`-message for `η = ≤θ` is a word schema in `S(K^{≤θ})` (p. 525): `S(K^{≤ω})` holds the
finite and the right-infinite messages, `S(K^{≤-ω})` the finite and the left-infinite ones, and
`S(K^{≤ζ})` all four kinds. A `≤θ`-code (Definitions 3.4 and 3.5) is a language over which every
`≤θ`-message has a single factorization up to equivalence. As factorizations of a message have
its kind of index set, this means being a `θ'`-code for every `θ' ≤ θ`; and since ω-codes and
(−ω)-codes are codes (`IsOmegaCode.isUniquelyDecodable`, `IsNegOmegaCode.isUniquelyDecodable`) and
ζ-codes are ω-codes and (−ω)-codes (`IsZetaCode.isOmegaCode`, `IsZetaCode.isNegOmegaCode`), the
`≤ω`-, `≤-ω`- and `≤ζ`-codes are the ω-, (−ω)- and ζ-codes. The definitions below use these.

## Main definitions

* `leOmegaMessages K`, `leNegOmegaMessages K`, `leZetaMessages K`: the messages in `S(K^{≤ω})`,
  `S(K^{≤-ω})` and `S(K^{≤ζ})` as word schemata of `AnySchema α`.
* `FullChannel.IsLeOmegaDetecting`, `FullChannel.IsLeOmegaCorrecting` and their versions for
  `≤-ω` and `≤ζ`: Definition 4.1(a) and (b).

## Main results

* Duality: `FullChannel.isLeOmegaCorrecting_mirror_iff`: `K` is `(γ, ≤-ω)`-correcting if and only
  if its reversal is `(γ̃, ≤ω)`-correcting for the dual channel `γ̃`, and
  `FullChannel.isLeZetaCorrecting_mirror_iff`; the same for detecting codes.
* Under `𝒫₀`, outputs on messages of different kinds differ, so the bounded notions split into
  the unbounded ones: `FullChannel.isLeOmegaCorrecting_iff`,
  `FullChannel.isLeNegOmegaCorrecting_iff`, `FullChannel.isLeZetaCorrecting_iff` and their
  detecting versions; and `FullChannel.isLeOmegaCorrecting_iff_toChannel`: `(γ, ≤ω)`-correcting
  codes are the `Channel.IsCorrectingLeOmega` codes of the part of `γ` on `𝓘(X^{≤ω})`.
* Restriction: a `(γ, ≤ζ)`-correcting code is `(γ, ≤ω)`-, `(γ, ≤-ω)`- and `(γ, ζ)`-correcting.
* For the noiseless channel, the `(γ, ≤θ)`-correcting and -detecting codes are exactly the
  `θ`-codes, so the notions are not vacuous.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§3–4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory AnySchema

variable {α : Type*}

/-- The messages in `S(K^{≤ω})` [JurgensenKonstantinidis1997, p. 525]: finite or right-infinite
messages over `K`. -/
def leOmegaMessages [Inhabited α] (K : Set (List α)) : Set (AnySchema α) :=
  ofSchema '' (finMessages K ∪ omegaMessages K)

/-- The messages in `S(K^{≤-ω})` [JurgensenKonstantinidis1997, p. 525]: finite or left-infinite
messages over `K`. -/
def leNegOmegaMessages [Inhabited α] (K : Set (List α)) : Set (AnySchema α) :=
  ofSchema '' finMessages K ∪ negOmegaMessages K

/-- The messages in `S(K^{≤ζ})` [JurgensenKonstantinidis1997, p. 525]: finite, right-infinite,
left-infinite or bi-infinite messages over `K`. -/
def leZetaMessages [Inhabited α] (K : Set (List α)) : Set (AnySchema α) :=
  leOmegaMessages K ∪ negOmegaMessages K ∪ bi '' zetaMessages K

theorem image_reverse_leNegOmegaMessages [Inhabited α] (K : Language α) :
    reverse '' leNegOmegaMessages K = leOmegaMessages (Language.reverse K) := by
  simp only [leNegOmegaMessages, leOmegaMessages, Set.image_union]
  rw [image_reverse_finMessages, image_reverse_negOmegaMessages]

theorem image_reverse_leOmegaMessages [Inhabited α] (K : Language α) :
    reverse '' leOmegaMessages K = leNegOmegaMessages (Language.reverse K) := by
  rw [← Language.reverse_reverse K, ← image_reverse_leNegOmegaMessages, Set.image_image]
  simp only [reverse_reverse, Set.image_id', Language.reverse_reverse]

theorem image_reverse_leZetaMessages [Inhabited α] (K : Language α) :
    reverse '' leZetaMessages K = leZetaMessages (Language.reverse K) := by
  have h : reverse '' negOmegaMessages K = ofSchema '' omegaMessages (Language.reverse K) :=
    image_reverse_negOmegaMessages K
  have h' : reverse '' ofSchema '' omegaMessages K = negOmegaMessages (Language.reverse K) := by
    rw [← Language.reverse_reverse K, ← image_reverse_negOmegaMessages, Set.image_image]
    simp only [reverse_reverse, Set.image_id', Language.reverse_reverse]
  simp only [leZetaMessages, leOmegaMessages, Set.image_union, image_reverse_finMessages, h, h',
    image_reverse_bi_zetaMessages]
  ext y
  simp only [Set.mem_union]
  tauto

namespace FullChannel

variable (γ : FullChannel α)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = ≤ω`] -/
def IsLeOmegaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧ γ.IsDetectingOn (leOmegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ≤ω`] -/
def IsLeOmegaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsOmegaCode K ∧ γ.IsCorrectingOn (leOmegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = ≤-ω`] -/
def IsLeNegOmegaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsNegOmegaCode K ∧ γ.IsDetectingOn (leNegOmegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ≤-ω`] -/
def IsLeNegOmegaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsNegOmegaCode K ∧ γ.IsCorrectingOn (leNegOmegaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(a), `η = ≤ζ`] -/
def IsLeZetaDetecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsZetaCode K ∧ γ.IsDetectingOn (leZetaMessages K)

/-- [JurgensenKonstantinidis1997, Definition 4.1(b), `η = ≤ζ`] -/
def IsLeZetaCorrecting [Inhabited α] (K : Set (List α)) : Prop :=
  IsZetaCode K ∧ γ.IsCorrectingOn (leZetaMessages K)

variable {γ}

/-! ### Duality -/

theorem isDetectingOn_mirror_iff {M : Set (AnySchema α)} :
    γ.mirror.IsDetectingOn M ↔ γ.IsDetectingOn (reverse '' M) := by
  have hE : ∀ u w : AnySchema α, u.reverse.Equiv w.reverse ↔ u.Equiv w := fun u w =>
    ⟨fun h => by simpa using h.reverse, Equiv.reverse⟩
  have hM : ∀ u : AnySchema α, u.reverse ∈ reverse '' M ↔ u ∈ M := fun u =>
    ⟨fun ⟨v, hv, h⟩ => reverse_injective h ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  simp only [IsDetectingOn, outputs_mirror, Set.mem_preimage]
  constructor
  · rintro h _ ⟨w, hw, rfl⟩
    refine ⟨(h w hw).1, fun u hu huM => ?_⟩
    have := (h w hw).2 u.reverse (by rwa [reverse_reverse]) (by rwa [← hM, reverse_reverse])
    simpa using (hE _ _).mpr this
  · intro h w hw
    refine ⟨(h _ ⟨w, hw, rfl⟩).1, fun u hu huM => (hE u w).mp ?_⟩
    exact (h _ ⟨w, hw, rfl⟩).2 _ hu ((hM u).mpr huM)

/-- Duality for `η = ≤-ω`: `K` is `(γ, ≤-ω)`-correcting if and only if its reversal is
`(γ̃, ≤ω)`-correcting for the dual channel `γ̃`. -/
theorem isLeOmegaCorrecting_mirror_iff [Inhabited α] {K : Language α} :
    γ.mirror.IsLeOmegaCorrecting (Language.reverse K) ↔ γ.IsLeNegOmegaCorrecting K := by
  unfold IsLeOmegaCorrecting IsLeNegOmegaCorrecting IsNegOmegaCode
  rw [isCorrectingOn_mirror_iff, ← image_reverse_leNegOmegaMessages, Set.image_image]
  simp only [reverse_reverse, Set.image_id']

/-- Duality for `η = ≤-ω`, detecting codes. -/
theorem isLeOmegaDetecting_mirror_iff [Inhabited α] {K : Language α} :
    γ.mirror.IsLeOmegaDetecting (Language.reverse K) ↔ γ.IsLeNegOmegaDetecting K := by
  unfold IsLeOmegaDetecting IsLeNegOmegaDetecting IsNegOmegaCode
  rw [isDetectingOn_mirror_iff, ← image_reverse_leNegOmegaMessages, Set.image_image]
  simp only [reverse_reverse, Set.image_id']

private theorem isZetaCode_reverse_iff [Inhabited α] {K : Language α} :
    IsZetaCode (Language.reverse K) ↔ IsZetaCode K :=
  ⟨fun h => by simpa using h.reverse, IsZetaCode.reverse⟩

/-- Duality for `η = ≤ζ`. -/
theorem isLeZetaCorrecting_mirror_iff [Inhabited α] {K : Language α} :
    γ.mirror.IsLeZetaCorrecting (Language.reverse K) ↔ γ.IsLeZetaCorrecting K := by
  unfold IsLeZetaCorrecting
  rw [isCorrectingOn_mirror_iff, image_reverse_leZetaMessages, Language.reverse_reverse,
    isZetaCode_reverse_iff]

/-- Duality for `η = ≤ζ`, detecting codes. -/
theorem isLeZetaDetecting_mirror_iff [Inhabited α] {K : Language α} :
    γ.mirror.IsLeZetaDetecting (Language.reverse K) ↔ γ.IsLeZetaDetecting K := by
  unfold IsLeZetaDetecting
  rw [isDetectingOn_mirror_iff, image_reverse_leZetaMessages, Language.reverse_reverse,
    isZetaCode_reverse_iff]

/-! ### Splitting by the kind of index set under `𝒫₀` -/

private theorem SameIndex.symm {u w : AnySchema α} (h : SameIndex u w) : SameIndex w u := by
  rcases u with (_ | _) | _ | _ <;> rcases w with (_ | _) | _ | _ <;> exact h

private theorem SameIndex.trans {u v w : AnySchema α} (h : SameIndex u v) (h' : SameIndex v w) :
    SameIndex u w := by
  rcases u with (_ | _) | _ | _ <;> rcases v with (_ | _) | _ | _ <;>
    rcases w with (_ | _) | _ | _ <;> trivial

/-- Under `𝒫₀`, the correcting condition on two sets of messages of different kinds splits. -/
theorem isCorrectingOn_union_iff (h₀ : γ.PreservesFiniteness) {A B : Set (AnySchema α)}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬SameIndex a b) :
    γ.IsCorrectingOn (A ∪ B) ↔ γ.IsCorrectingOn A ∧ γ.IsCorrectingOn B := by
  refine ⟨fun h => ⟨fun u hu w hw => h u (.inl hu) w (.inl hw),
    fun u hu w hw => h u (.inr hu) w (.inr hw)⟩, fun ⟨hA, hB⟩ u hu w hw huw => ?_⟩
  have cross : ∀ a ∈ A, ∀ b ∈ B, Disjoint (γ.outputs a) (γ.outputs b) := fun a ha b hb =>
    Set.disjoint_left.mpr fun o hoa hob =>
      hAB a ha b hb ((h₀ _ _ hoa).symm.trans (h₀ _ _ hob))
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact hA u hu w hw huw
  · exact cross u hu w hw
  · exact (cross w hw u hu).symm
  · exact hB u hu w hw huw

/-- Under `𝒫₀`, the detecting condition on two sets of messages of different kinds splits. -/
theorem isDetectingOn_union_iff (h₀ : γ.PreservesFiniteness) {A B : Set (AnySchema α)}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬SameIndex a b) :
    γ.IsDetectingOn (A ∪ B) ↔ γ.IsDetectingOn A ∧ γ.IsDetectingOn B := by
  constructor
  · intro h
    refine ⟨fun w hw => ⟨(h w (.inl hw)).1, fun u hu huA => (h w (.inl hw)).2 u hu (.inl huA)⟩,
      fun w hw => ⟨(h w (.inr hw)).1, fun u hu huB => (h w (.inr hw)).2 u hu (.inr huB)⟩⟩
  · rintro ⟨hA, hB⟩ w (hw | hw)
    · refine ⟨(hA w hw).1, fun u hu huM => huM.elim ((hA w hw).2 u hu) fun huB => ?_⟩
      exact absurd (h₀ _ _ hu).symm (hAB w hw u huB)
    · refine ⟨(hB w hw).1, fun u hu huM => huM.elim (fun huA => ?_) ((hB w hw).2 u hu)⟩
      exact absurd (h₀ _ _ hu) (hAB u huA w hw)

private theorem not_sameIndex_fin_inf [Inhabited α] {K : Set (List α)} :
    ∀ a ∈ ofSchema '' finMessages K, ∀ b ∈ ofSchema '' omegaMessages K, ¬SameIndex a b := by
  rintro _ ⟨_, ⟨L, -, rfl⟩, rfl⟩ _ ⟨_, ⟨ls, -, rfl⟩, rfl⟩
  exact id

private theorem not_sameIndex_fin_neg [Inhabited α] {K : Set (List α)} :
    ∀ a ∈ ofSchema '' finMessages K, ∀ b ∈ negOmegaMessages K, ¬SameIndex a b := by
  rintro _ ⟨_, ⟨L, -, rfl⟩, rfl⟩ _ ⟨ls, -, rfl⟩
  exact id

private theorem not_sameIndex_leOmega_neg [Inhabited α] {K : Set (List α)} :
    ∀ a ∈ leOmegaMessages K, ∀ b ∈ negOmegaMessages K, ¬SameIndex a b := by
  rintro _ ⟨_, ⟨L, -, rfl⟩ | ⟨ls, -, rfl⟩, rfl⟩ _ ⟨ls', -, rfl⟩ <;> exact id

private theorem not_sameIndex_bi [Inhabited α] {K : Set (List α)} :
    ∀ a ∈ leOmegaMessages K ∪ negOmegaMessages K, ∀ b ∈ bi '' zetaMessages K,
      ¬SameIndex a b := by
  rintro _ (⟨_, ⟨L, -, rfl⟩ | ⟨ls, -, rfl⟩, rfl⟩ | ⟨ls, -, rfl⟩) _ ⟨y, -, rfl⟩ <;> exact id

private theorem leOmegaMessages_eq [Inhabited α] (K : Set (List α)) :
    leOmegaMessages K = ofSchema '' finMessages K ∪ ofSchema '' omegaMessages K :=
  Set.image_union _ _ _

/-- Under `𝒫₀`, `(γ, ≤ω)`-correcting means `(γ, *)`- and `(γ, ω)`-correcting. -/
theorem isLeOmegaCorrecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness)
    {K : Set (List α)} :
    γ.IsLeOmegaCorrecting K ↔ γ.IsCorrecting K ∧ γ.IsOmegaCorrecting K := by
  rw [IsLeOmegaCorrecting, IsCorrecting, IsOmegaCorrecting, leOmegaMessages_eq,
    isCorrectingOn_union_iff h₀ not_sameIndex_fin_inf]
  exact ⟨fun ⟨hK, h₁, h₂⟩ => ⟨⟨hK.isUniquelyDecodable, h₁⟩, hK, h₂⟩,
    fun ⟨⟨_, h₁⟩, hK, h₂⟩ => ⟨hK, h₁, h₂⟩⟩

/-- Under `𝒫₀`, `(γ, ≤ω)`-detecting means `(γ, *)`- and `(γ, ω)`-detecting. -/
theorem isLeOmegaDetecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness)
    {K : Set (List α)} :
    γ.IsLeOmegaDetecting K ↔ γ.IsDetecting K ∧ γ.IsOmegaDetecting K := by
  rw [IsLeOmegaDetecting, IsDetecting, IsOmegaDetecting, leOmegaMessages_eq,
    isDetectingOn_union_iff h₀ not_sameIndex_fin_inf]
  exact ⟨fun ⟨hK, h₁, h₂⟩ => ⟨⟨hK.isUniquelyDecodable, h₁⟩, hK, h₂⟩,
    fun ⟨⟨_, h₁⟩, hK, h₂⟩ => ⟨hK, h₁, h₂⟩⟩

/-- Under `𝒫₀`, `(γ, ≤-ω)`-correcting means `(γ, *)`- and `(γ, -ω)`-correcting. -/
theorem isLeNegOmegaCorrecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness)
    {K : Set (List α)} :
    γ.IsLeNegOmegaCorrecting K ↔ γ.IsCorrecting K ∧ γ.IsNegOmegaCorrecting K := by
  rw [IsLeNegOmegaCorrecting, IsCorrecting, IsNegOmegaCorrecting, leNegOmegaMessages,
    isCorrectingOn_union_iff h₀ not_sameIndex_fin_neg]
  exact ⟨fun ⟨hK, h₁, h₂⟩ => ⟨⟨hK.isUniquelyDecodable, h₁⟩, hK, h₂⟩,
    fun ⟨⟨_, h₁⟩, hK, h₂⟩ => ⟨hK, h₁, h₂⟩⟩

/-- Under `𝒫₀`, `(γ, ≤-ω)`-detecting means `(γ, *)`- and `(γ, -ω)`-detecting. -/
theorem isLeNegOmegaDetecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness)
    {K : Set (List α)} :
    γ.IsLeNegOmegaDetecting K ↔ γ.IsDetecting K ∧ γ.IsNegOmegaDetecting K := by
  rw [IsLeNegOmegaDetecting, IsDetecting, IsNegOmegaDetecting, leNegOmegaMessages,
    isDetectingOn_union_iff h₀ not_sameIndex_fin_neg]
  exact ⟨fun ⟨hK, h₁, h₂⟩ => ⟨⟨hK.isUniquelyDecodable, h₁⟩, hK, h₂⟩,
    fun ⟨⟨_, h₁⟩, hK, h₂⟩ => ⟨hK, h₁, h₂⟩⟩

/-- Under `𝒫₀`, `(γ, ≤ζ)`-correcting means `(γ, *)`-, `(γ, ω)`-, `(γ, -ω)`- and
`(γ, ζ)`-correcting. -/
theorem isLeZetaCorrecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness) {K : Set (List α)} :
    γ.IsLeZetaCorrecting K ↔ γ.IsCorrecting K ∧ γ.IsOmegaCorrecting K ∧
      γ.IsNegOmegaCorrecting K ∧ γ.IsZetaCorrecting K := by
  rw [IsLeZetaCorrecting, IsCorrecting, IsOmegaCorrecting, IsNegOmegaCorrecting,
    IsZetaCorrecting, leZetaMessages, isCorrectingOn_union_iff h₀ not_sameIndex_bi,
    isCorrectingOn_union_iff h₀ not_sameIndex_leOmega_neg, leOmegaMessages_eq,
    isCorrectingOn_union_iff h₀ not_sameIndex_fin_inf]
  exact ⟨fun ⟨hK, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ => ⟨⟨hK.isOmegaCode.isUniquelyDecodable, h₁⟩,
      ⟨hK.isOmegaCode, h₂⟩, ⟨hK.isNegOmegaCode, h₃⟩, hK, h₄⟩,
    fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, hK, h₄⟩ => ⟨hK, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩⟩

/-- Under `𝒫₀`, `(γ, ≤ζ)`-detecting means `(γ, *)`-, `(γ, ω)`-, `(γ, -ω)`- and
`(γ, ζ)`-detecting. -/
theorem isLeZetaDetecting_iff [Inhabited α] (h₀ : γ.PreservesFiniteness) {K : Set (List α)} :
    γ.IsLeZetaDetecting K ↔ γ.IsDetecting K ∧ γ.IsOmegaDetecting K ∧
      γ.IsNegOmegaDetecting K ∧ γ.IsZetaDetecting K := by
  rw [IsLeZetaDetecting, IsDetecting, IsOmegaDetecting, IsNegOmegaDetecting,
    IsZetaDetecting, leZetaMessages, isDetectingOn_union_iff h₀ not_sameIndex_bi,
    isDetectingOn_union_iff h₀ not_sameIndex_leOmega_neg, leOmegaMessages_eq,
    isDetectingOn_union_iff h₀ not_sameIndex_fin_inf]
  exact ⟨fun ⟨hK, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ => ⟨⟨hK.isOmegaCode.isUniquelyDecodable, h₁⟩,
      ⟨hK.isOmegaCode, h₂⟩, ⟨hK.isNegOmegaCode, h₃⟩, hK, h₄⟩,
    fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, hK, h₄⟩ => ⟨hK, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩⟩

/-- Under `𝒫₀`, `(γ, ≤ω)`-correcting codes are the `(γ, ≤ω)`-correcting codes of the part of `γ`
on `𝓘(X^{≤ω})` (`Channel.IsCorrectingLeOmega`). -/
theorem isLeOmegaCorrecting_iff_toChannel [Inhabited α] (h₀ : γ.PreservesFiniteness)
    {K : Set (List α)} : γ.IsLeOmegaCorrecting K ↔ γ.toChannel.IsCorrectingLeOmega K := by
  rw [isLeOmegaCorrecting_iff h₀, isCorrecting_iff h₀, isOmegaCorrecting_iff h₀,
    Channel.isCorrectingLeOmega_iff h₀.toChannel]

/-! ### Restriction -/

/-- A `(γ, ≤ζ)`-correcting code is `(γ, ≤ω)`-correcting. -/
theorem IsLeZetaCorrecting.isLeOmegaCorrecting [Inhabited α] {K : Set (List α)}
    (h : γ.IsLeZetaCorrecting K) : γ.IsLeOmegaCorrecting K :=
  ⟨h.1.isOmegaCode, fun u hu w hw => h.2 u (.inl (.inl hu)) w (.inl (.inl hw))⟩

/-- A `(γ, ≤ζ)`-correcting code is `(γ, ≤-ω)`-correcting. -/
theorem IsLeZetaCorrecting.isLeNegOmegaCorrecting [Inhabited α] {K : Set (List α)}
    (h : γ.IsLeZetaCorrecting K) : γ.IsLeNegOmegaCorrecting K := by
  have hM : leNegOmegaMessages K ⊆ leZetaMessages K := by
    rintro y (⟨z, hz, rfl⟩ | hy)
    · exact .inl (.inl ⟨z, .inl hz, rfl⟩)
    · exact .inl (.inr hy)
  exact ⟨h.1.isNegOmegaCode, fun u hu w hw => h.2 u (hM hu) w (hM hw)⟩

/-- A `(γ, ≤ζ)`-correcting code is `(γ, ζ)`-correcting. -/
theorem IsLeZetaCorrecting.isZetaCorrecting [Inhabited α] {K : Set (List α)}
    (h : γ.IsLeZetaCorrecting K) : γ.IsZetaCorrecting K :=
  ⟨h.1, fun u hu w hw => h.2 u (.inr hu) w (.inr hw)⟩

/-! ### The noiseless channel -/

/-- For the noiseless channel, the `(γ, ≤ω)`-correcting codes are the ω-codes. -/
theorem isLeOmegaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsLeOmegaCorrecting K ↔ IsOmegaCode K :=
  and_iff_left (isCorrectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, ≤ω)`-detecting codes are the ω-codes. -/
theorem isLeOmegaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsLeOmegaDetecting K ↔ IsOmegaCode K :=
  and_iff_left (isDetectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, ≤-ω)`-correcting codes are the (−ω)-codes. -/
theorem isLeNegOmegaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsLeNegOmegaCorrecting K ↔ IsNegOmegaCode K :=
  and_iff_left (isCorrectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, ≤-ω)`-detecting codes are the (−ω)-codes. -/
theorem isLeNegOmegaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsLeNegOmegaDetecting K ↔ IsNegOmegaCode K :=
  and_iff_left (isDetectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, ≤ζ)`-correcting codes are the ζ-codes. -/
theorem isLeZetaCorrecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsLeZetaCorrecting K ↔ IsZetaCode K :=
  and_iff_left (isCorrectingOn_noiseless _)

/-- For the noiseless channel, the `(γ, ≤ζ)`-detecting codes are the ζ-codes. -/
theorem isLeZetaDetecting_noiseless_iff [Inhabited α] {K : Set (List α)} :
    (noiseless α).IsLeZetaDetecting K ↔ IsZetaCode K :=
  and_iff_left (isDetectingOn_noiseless _)

end FullChannel

end Cslib.Language
