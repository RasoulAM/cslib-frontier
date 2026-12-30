/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaCorrecting

/-!
# P-channels on word schemata of all index sets

This file states Definition 3.2 (admissible factorizations), condition `𝒫₁` and Definition 3.3
(P-channels) of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, pp. 523–524] for
channels on all word schemata (`FullChannel`), so also for left-infinite and bi-infinite
schemata.

* `AnySchema.flatten`: the concatenation `[φ]` of a factorization `φ`, a word schema over the
  alphabet of words, of any index set (p. 519). Factors may be empty; then a one-sided or
  two-sided factorization may concatenate to a shorter word schema. With nonempty factors, a
  bi-infinite factorization concatenates to `zetaFlatten` (`AnySchema.flatten_bi`).
* `AnySchema.Block`, `AnySchema.IsBlock`, `AnySchema.segment`: the index mappings `ψ` of a
  nonempty index set into `I_φ` (p. 517) are the translations onto convex subsets of `I_φ`; a
  block describes one of them, and `φ.segment b` is the factorization `φψ`.
* `FullChannel.IsAdmissible`: Definition 3.2, with the times of `w` and `w'` used for `[φψ]` and
  `[φ'ψ]`, as printed.
* `FullChannel.HasAdmissibleFactorizations`: condition `𝒫₁` (p. 523), unguarded like the other
  conditions of module ChannelsAnySchema. Factorizations of bi-infinite word schemata are taken
  up to equivalence, as in Definition 2.1 (p. 519; `∼` of p. 517), since the origin of a
  bi-infinite word schema need not be the start of a factor.
* `FullChannel.IsPChannel`: Definition 3.3 (p. 524).
* `FullChannel.IsTimeInvariant`: a channel whose relation does not depend on the times at all,
  as the channels with insertions and deletions of p. 524. For such channels Definition 3.2
  only depends on output sets (`FullChannel.IsTimeInvariant.isAdmissible_iff`).

## Main results

* `FullChannel.isPChannel_noiseless`: the noiseless channel is a P-channel, so Definition 3.3 is
  not vacuous.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §3.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

namespace AnySchema

/-- All letters of a word schema (for a factorization: all factors) satisfy `p`. -/
def Forall {β : Type*} (p : β → Prop) : AnySchema β → Prop
  | ofSchema w => w.Forall p
  | neg s => ∀ k, p (s k)
  | bi y => ∀ i, p (y i)

/-- The concatenation `[φ]` of a factorization `φ` with any index set
[JurgensenKonstantinidis1997, p. 519]. A left-infinite factorization is concatenated as the
reversal of the right-infinite concatenation of its reversed factors; a bi-infinite one as the
concatenation of its parts on the negative and on the nonnegative indices, so that `φ(0)` starts
at the origin when it is nonempty and the result is bi-infinite. The concatenation is always
defined; `getD` is never used. -/
noncomputable def flatten [Inhabited α] : AnySchema (List α) → AnySchema α
  | ofSchema φ => ofSchema φ.flatten
  | neg f => (ofSchema (WordSchema.inf ⟨fun k => (f k).reverse⟩).flatten).reverse
  | bi φ => ((ofSchema (WordSchema.inf ⟨fun k => (φ (-1 - k)).reverse⟩).flatten).reverse.append
      (ofSchema (WordSchema.inf ⟨fun k => φ k⟩).flatten)).getD nil

/-- A left-infinite factorization with nonempty factors concatenates to `⋯ φ(-1) φ(0)`. -/
theorem flatten_neg [Inhabited α] {f : ωSequence (List α)} (hf : ∀ k, f k ≠ []) :
    (neg f).flatten = neg (ωSequence.flatten ⟨fun k => (f k).reverse⟩) := by
  rw [flatten, WordSchema.flatten_inf_of_forall_ne_nil fun k => by simpa using hf k]
  rfl

/-- A bi-infinite factorization with nonempty factors concatenates to `zetaFlatten φ`. -/
theorem flatten_bi [Inhabited α] {φ : ℤ → List α} (hφ : ∀ i, φ i ≠ []) :
    (bi φ).flatten = bi (zetaFlatten φ) := by
  rw [flatten, WordSchema.flatten_inf_of_forall_ne_nil fun k => by simpa using hφ _,
    WordSchema.flatten_inf_of_forall_ne_nil fun k => hφ _]
  simp only [reverse, append, Option.getD_some, bi.injEq]
  funext i
  rcases i with i | i
  · simp only [Int.ofNat_eq_natCast, show (0 : ℤ) ≤ i by omega, ite_true, Int.toNat_natCast,
      zetaFlatten]
  · have hi : ¬(0 ≤ Int.negSucc i) := by omega
    simp only [hi, ite_false, zetaFlatten, show (-Int.negSucc i - 1).toNat = i by omega]
    congr 3
    funext k
    congr 2
    omega

/-- The factor of `φ` at index `i` (a default value outside the index set). -/
def get {β : Type*} [Inhabited β] (φ : AnySchema β) (i : ℤ) : β := (φ.toInst 0 i).getD default

/-- The image of an index mapping `ψ` of a nonempty index set `I` into an index set
[JurgensenKonstantinidis1997, p. 517]: an index mapping is a translation onto a convex set.
`fin s p` is `{s, …, s + p - 1}` (`I = 𝔭`), `right s` is `{s, s + 1, …}` (`I = ω`), `left s` is
`{…, s - 1, s}` (`I = -ω`), and `all c` is `ℤ`, reached by `ψ(i) = c + i` (`I = ζ`). -/
inductive Block where
  /-- The translation `i ↦ s + i` of the finite index set `{0, …, p - 1}`. -/
  | fin (s : ℤ) (p : ℕ)
  /-- The translation `i ↦ s + i` of `ω`. -/
  | right (s : ℤ)
  /-- The translation `i ↦ s + i` of `-ω`. -/
  | left (s : ℤ)
  /-- The translation `i ↦ c + i` of `ζ`. -/
  | all (c : ℤ)

/-- `φ.IsBlock b`: the index mapping described by `b` maps a nonempty index set into `I_φ`. -/
def IsBlock {β : Type*} (φ : AnySchema β) : Block → Prop
  | .fin s p => 0 < p ∧ ∀ k < p, φ.InDom 0 (s + k)
  | .right s => ∀ k : ℕ, φ.InDom 0 (s + k)
  | .left s => ∀ k : ℕ, φ.InDom 0 (s - k)
  | .all _ => ∀ i, φ.InDom 0 i

/-- The restriction `φψ` of `φ` along the index mapping `ψ` described by `b`: the word schema
`i ↦ φ(ψ(i))` on the domain of `ψ`. -/
def segment {β : Type*} [Inhabited β] (φ : AnySchema β) : Block → AnySchema β
  | .fin s p => ofSchema (.fin ((List.range p).map fun k => φ.get (s + k)))
  | .right s => ofSchema (.inf ⟨fun k => φ.get (s + k)⟩)
  | .left s => neg ⟨fun k => φ.get (s - k)⟩
  | .all c => bi fun i => φ.get (c + i)

end AnySchema

namespace FullChannel

open AnySchema

variable (γ : FullChannel α)

/-- [JurgensenKonstantinidis1997, Definition 3.2] The factorization `φ'` of `w'` is
*`γ`-admissible* for the factorization `φ` of `w`: `I_φ = I_φ'` and, whenever
`([w', n'] | [w, n]) ∈ γ`, for every index mapping `ψ` of a nonempty index set into `I_φ` one has
`([[φ'ψ], n'] | [[φψ], n]) ∈ γ`. That `φ` and `φ'` are factorizations of `w` over `Y` and of
`w' ∈ ⟨w⟩_γ` over `⟨Y⟩_γ` is stated where the notion is used (`HasAdmissibleFactorizations`). -/
def IsAdmissible [Inhabited α] (w : AnySchema α) (φ : AnySchema (List α)) (w' : AnySchema α)
    (φ' : AnySchema (List α)) : Prop :=
  (∀ i, φ.InDom 0 i ↔ φ'.InDom 0 i) ∧ ∀ n n' : ℤ, γ (w'.atTime n') (w.atTime n) →
    ∀ b, φ.IsBlock b → γ ((φ'.segment b).flatten.atTime n') ((φ.segment b).flatten.atTime n)

/-- Unguarded condition `𝒫₁` [JurgensenKonstantinidis1997, p. 523]: if `y' ∈ ⟨y⟩_γ` and `φ` is
a factorization of `y` with nonempty index set over a set `Y` of nonempty words, then `y'` has a
factorization over `⟨Y⟩_γ` that is `γ`-admissible for `φ`. As for
`Channel.HasAdmissibleFactorizations`, the input-domain guard of p. 523 is omitted and the
factors of the output factorization are finite words. Factorizations are taken up to the
equivalence `∼` of p. 517, as Definition 2.1 (p. 519) does; this matters only for bi-infinite
word schemata. -/
def HasAdmissibleFactorizations [Inhabited α] : Prop :=
  ∀ y y' : AnySchema α, y' ∈ γ.outputs y → ∀ Y : Set (List α), [] ∉ Y →
    ∀ φ : AnySchema (List α), φ.Forall (· ∈ Y) → φ ≠ nil → φ.flatten.Equiv y →
      ∃ φ' : AnySchema (List α),
        φ'.Forall (fun x => ofSchema (.fin x) ∈ ⋃ z ∈ Y, γ.outputs (ofSchema (.fin z))) ∧
        φ'.flatten.Equiv y' ∧ γ.IsAdmissible y φ y' φ'

/-- A *P-channel* [JurgensenKonstantinidis1997, Definition 3.3]: a stationary channel that
accepts every input and satisfies `𝒫₀`–`𝒫₃`. -/
structure IsPChannel [Inhabited α] : Prop where
  isStationary : γ.IsStationary
  forall_exists_output : ∀ y : AnyInstance α, ∃ y', γ y' y
  preservesFiniteness : γ.PreservesFiniteness
  hasAdmissibleFactorizations : γ.HasAdmissibleFactorizations
  isContextIndependent : γ.IsContextIndependent
  emptyToEmpty : γ.EmptyToEmpty

/-- The channel does not depend on the times of input and output at all, as the channels with
insertions and deletions [JurgensenKonstantinidis1997, p. 524]. -/
def IsTimeInvariant : Prop :=
  ∀ (y y' : AnySchema α) (n n' : ℤ), γ (y'.atTime n') (y.atTime n) ↔ γ (y'.atTime 0) (y.atTime 0)

variable {γ}

theorem IsTimeInvariant.isStationary (h : γ.IsTimeInvariant) : γ.IsStationary := fun y y' n n' =>
  (h y y' n n').trans (h y y' 0 (n' - n)).symm

theorem IsTimeInvariant.iff_mem_outputs (h : γ.IsTimeInvariant) {y y' : AnySchema α}
    (n n' : ℤ) : γ (y'.atTime n') (y.atTime n) ↔ y' ∈ γ.outputs y :=
  ⟨fun hy => ⟨n, n', hy⟩, fun ⟨m, m', hy⟩ => (h y y' n n').mpr ((h y y' m m').mp hy)⟩

/-- For a time-invariant channel, Definition 3.2 is a condition on output sets. -/
theorem IsTimeInvariant.isAdmissible_iff [Inhabited α] (h : γ.IsTimeInvariant)
    {w w' : AnySchema α} {φ φ' : AnySchema (List α)} :
    γ.IsAdmissible w φ w' φ' ↔ (∀ i, φ.InDom 0 i ↔ φ'.InDom 0 i) ∧
      (w' ∈ γ.outputs w → ∀ b, φ.IsBlock b →
        (φ'.segment b).flatten ∈ γ.outputs (φ.segment b).flatten) := by
  simp only [IsAdmissible, h.iff_mem_outputs]
  exact and_congr_right fun _ => ⟨fun hb hw => hb 0 0 hw, fun hb _ _ hw => hb hw⟩

/-! ### The noiseless channel -/

theorem isTimeInvariant_noiseless : (noiseless α).IsTimeInvariant := fun _ _ _ _ => by
  simp only [noiseless_atTime]

/-- The noiseless channel satisfies `𝒫₁`: the factorization of the input is admissible for
itself. -/
theorem hasAdmissibleFactorizations_noiseless [Inhabited α] :
    (noiseless α).HasAdmissibleFactorizations := by
  intro y y' hy Y _ φ hφ _ hφy
  refine ⟨φ, ?_, hφy.trans (show y'.Equiv y by simpa using hy).symm,
    isTimeInvariant_noiseless.isAdmissible_iff.mpr ⟨fun _ => Iff.rfl, fun _ _ _ => ?_⟩⟩
  · have key : ∀ x ∈ Y, ofSchema (.fin x) ∈ ⋃ z ∈ Y, (noiseless α).outputs (ofSchema (.fin z)) :=
      fun x hx => Set.mem_biUnion hx (by simpa using AnySchema.Equiv.refl _)
    rcases φ with (L | f) | f | f
    exacts [fun x hx => key x (hφ x hx), fun k => key _ (hφ k), fun k => key _ (hφ k),
      fun i => key _ (hφ i)]
  · simpa using AnySchema.Equiv.refl _

/-- The noiseless channel is a P-channel. -/
theorem isPChannel_noiseless [Inhabited α] : (noiseless α).IsPChannel where
  isStationary := isTimeInvariant_noiseless.isStationary
  forall_exists_output y := by
    obtain ⟨w, n, hw⟩ := y.property
    obtain rfl : w.atTime n = y := Subtype.ext hw
    exact ⟨w.atTime n, noiseless_atTime.mpr (AnySchema.Equiv.refl w)⟩
  preservesFiniteness := preservesFiniteness_noiseless
  hasAdmissibleFactorizations := hasAdmissibleFactorizations_noiseless
  isContextIndependent := isContextIndependent_noiseless
  emptyToEmpty := emptyToEmpty_noiseless

end FullChannel

end Cslib.Language
