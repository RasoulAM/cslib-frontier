/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import CslibFrontier.Probability.IID
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.Linarith

/-!
# Sample-access interactive proofs for distribution properties

A sample-access interactive proof system for a property `P` of discrete distributions over a
finite type `α` pairs an untrusted prover with a verifier `DistVerifier α s` that draws `samples`
independent samples from the unknown distribution `p` together with private coins, executes a
finite-round protocol specified by `s : RoundSpec`, and outputs a Boolean decision
[Chiesa and Gur][ChiesaGur2018], [Herman and Rothblum][HermanRothblum2022],
[Herman and Rothblum][HermanRothblum2024].

Proximity is expressed with the total variation metric `dist` on `PMF α`: `FarFrom p P ε` asserts
that `p` lies at distance at least `ε` from every member of `P`, while `NearTo p P ε` asserts that
some member of `P` lies within distance `ε` of `p` (`∃ q ∈ P, dist p q ≤ ε`, coinciding with `inf`
on closed properties) [Herman and Rothblum][HermanRothblum2024].
Every verifier records its explicit view `DistView` (samples, private coins, and transcript),
matching explicit-coin views in proofs of proximity
[Berman, Rothblum, and Vaikuntanathan][BermanRothblumVaikuntanathan2018].

This module also defines Merlin-Arthur (`MADistVerifier`, `IsMADistTester`) and deterministic
verifier (`IsNPDistTester`) distribution testers, the shared majority-amplification rule
`majorityRule`, and core foundational theorems:

* Exact equivalence `isDistIP_nil_iff_isTester` between zero-round distribution interactive proofs
  and `Cslib.DistributionTesting.IsTester`.
* Exact equivalence `isMADistTester_iff_isDistIP` (and `isDistIP_prover_iff_isMADistTester`)
  between one-message distribution interactive proofs and deterministic-proof MA testers via
  averaging randomized provers.
* Exact specialization `IsTolerantDistIP.toIsDistIP` and `isTolerantDistIP_zero_iff` from tolerant
  to standard distribution interactive proofs.
* Domain relabeling `DistVerifier.mapEquiv` and `IsDistIP.mapEquiv`.
* Data-processing sensitivity `DistVerifier.abs_acceptProb_sub_le` bounding acceptance-probability
  drift by `V.samples * dist p q`.

## Main definitions

* `Cslib.DistributionTesting.Interactive.FarFrom`, `NearTo`: distance predicates from a property.
* `Cslib.DistributionTesting.Interactive.Turn`, `RoundSpec`, `Transcript`, `roundCount`,
  `msgCount`, `HasCommBound`: round specifications, transcripts, and bit-length bounds.
* `Cslib.DistributionTesting.Interactive.ProverStrategy`, `DetVerifierStrategy`, `runInteraction`,
  `runPrefix`: adaptive randomized prover strategies, deterministic verifier strategies, and
  execution semantics.
* `Cslib.DistributionTesting.Interactive.DistVerifier`, `DistView`, `DistVerifier.view`,
  `DistVerifier.acceptProb`, `IsDistIP`, `IsTolerantDistIP`: sample-access interactive verifiers.
* `Cslib.DistributionTesting.Interactive.MADistVerifier`, `IsMADistTester`, `IsNPDistTester`:
  Merlin-Arthur and deterministic-verifier distribution testers.
* `Cslib.DistributionTesting.Interactive.majorityRule`: independent-block majority amplification
  for sample decision rules.

## Main results

* `Cslib.DistributionTesting.Interactive.runInteraction_append`: prefix-suffix factorization of
  concatenated interactions.
* `Cslib.DistributionTesting.Interactive.IsTolerantDistIP.toIsDistIP`: zero-tolerance recovery.
* `Cslib.DistributionTesting.Interactive.isDistIP_nil_iff_isTester`: equivalence with
  `Cslib.DistributionTesting.IsTester`.
* `Cslib.DistributionTesting.Interactive.isMADistTester_iff_isDistIP`: averaging randomized MA
  provers to deterministic proof strings.
* `Cslib.DistributionTesting.Interactive.IsDistIP.mapEquiv`: transport along domain bijections.
* `Cslib.DistributionTesting.Interactive.DistVerifier.abs_acceptProb_sub_le`: sample-linear
  data-processing bound on acceptance probability.
* `Cslib.DistributionTesting.Interactive.acceptProb_majorityRule_le`,
  `le_acceptProb_majorityRule`: exponential majority tail bounds via `PMF.iid_card_ge_le`.

## References

* [I. Berman, R. D. Rothblum, V. Vaikuntanathan, *Zero-Knowledge Proofs of Proximity*, ITCS 2018,
  LIPIcs Vol. 94, Art. 19, pp. 19:1-19:20][BermanRothblumVaikuntanathan2018].
* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].
* [T. Herman, G. N. Rothblum, *Verifying the Unseen: Interactive Proofs for Label-Invariant
  Distribution Properties*, STOC 2022, pp. 1208-1219][HermanRothblum2022].
* [T. Herman, G. N. Rothblum, *How to Verify Any (Reasonable) Distribution Property:
  Computationally Sound Argument Systems for Distributions*, arXiv:2409.06594][HermanRothblum2024].

Reuses `CslibFrontier.Probability.IID.Block`, `CslibFrontier.Probability.PMF`,
`CslibFrontier.Probability.PMF.Bind`, and `CslibFrontier.Probability.PMF.Event` (authors:
Christian Reitwiessner, Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Renfei Zhou,
Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF

universe u v w

variable {α : Type u} {β : Type w}

/-! ### Proximity predicates -/

/-- `p` is `ε`-far from a distribution property `P` when every `q ∈ P` lies at statistical
distance at least `ε` from `p`. -/
@[expose] def FarFrom [Fintype α] (p : PMF α) (P : Set (PMF α)) (ε : ℝ) : Prop :=
  ∀ q ∈ P, ε ≤ dist p q

/-- `p` is `ε`-near to a distribution property `P` when some `q ∈ P` lies within statistical
distance `ε` of `p`. -/
@[expose] def NearTo [Fintype α] (p : PMF α) (P : Set (PMF α)) (ε : ℝ) : Prop :=
  ∃ q ∈ P, dist p q ≤ ε

/-- Every member of `P` is `ε`-near to `P` for any `ε ≥ 0`. -/
theorem nearTo_of_mem [Fintype α] {p : PMF α} {P : Set (PMF α)} {ε : ℝ}
    (hp : p ∈ P) (hε : 0 ≤ ε) : NearTo p P ε :=
  ⟨p, hp, by simpa using hε⟩

/-- Being `0`-near to `P` is membership in `P`. -/
@[simp] theorem nearTo_zero_iff [Fintype α] (p : PMF α) (P : Set (PMF α)) :
    NearTo p P 0 ↔ p ∈ P :=
  ⟨fun ⟨_, hq, hle⟩ => (dist_eq_zero.mp (le_antisymm hle dist_nonneg)) ▸ hq,
    fun hp => nearTo_of_mem hp le_rfl⟩

/-- `FarFrom` is antitone in the distance parameter `ε`. -/
theorem FarFrom.mono [Fintype α] {p : PMF α} {P : Set (PMF α)} {ε₁ ε₂ : ℝ}
    (h : FarFrom p P ε₁) (hle : ε₂ ≤ ε₁) : FarFrom p P ε₂ :=
  fun q hq => hle.trans (h q hq)

/-- `NearTo` is monotone in the distance parameter `ε`. -/
theorem NearTo.mono [Fintype α] {p : PMF α} {P : Set (PMF α)} {ε₁ ε₂ : ℝ}
    (h : NearTo p P ε₁) (hle : ε₁ ≤ ε₂) : NearTo p P ε₂ :=
  let ⟨q, hq, hdist⟩ := h
  ⟨q, hq, hdist.trans hle⟩

/-- A distribution that is `ε₂`-far from `P` cannot be `ε₁`-near to `P` when `ε₁ < ε₂`. -/
theorem FarFrom.not_nearTo [Fintype α] {p : PMF α} {P : Set (PMF α)} {ε₁ ε₂ : ℝ}
    (hfar : FarFrom p P ε₂) (hlt : ε₁ < ε₂) : ¬ NearTo p P ε₁ := by
  rintro ⟨q, hq, hnear⟩
  exact hlt.not_ge ((hfar q hq).trans hnear)

/-- Relabeling by a domain bijection preserves `FarFrom`. -/
theorem farFrom_map_equiv_iff [Fintype α] [Fintype β] (e : α ≃ β) (p : PMF α)
    (P : Set (PMF α)) (ε : ℝ) :
    FarFrom (p.map e) ((PMF.map e) '' P) ε ↔ FarFrom p P ε := by
  constructor
  · intro h q hq
    simpa only [dist_map_of_injective _ _ e.injective] using h (q.map e) ⟨q, hq, rfl⟩
  · rintro h _ ⟨q, hq, rfl⟩
    simpa only [dist_map_of_injective _ _ e.injective] using h q hq

/-- Relabeling by a domain bijection preserves `NearTo`. -/
theorem nearTo_map_equiv_iff [Fintype α] [Fintype β] (e : α ≃ β) (p : PMF α)
    (P : Set (PMF α)) (ε : ℝ) :
    NearTo (p.map e) ((PMF.map e) '' P) ε ↔ NearTo p P ε := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hle⟩
    exact ⟨q, hq, by rwa [dist_map_of_injective _ _ e.injective] at hle⟩
  · rintro ⟨q, hq, hle⟩
    exact ⟨q.map e, ⟨q, hq, rfl⟩, by rwa [dist_map_of_injective _ _ e.injective]⟩

/-! ### Turns, round specifications, and transcripts -/

/-- A single turn in a distribution interactive protocol. -/
inductive Turn : Type 1 where
  /-- The prover sends a message of type `M`. -/
  | prover (M : Type)
  /-- The verifier sends a message (query or challenge) of type `Q`. -/
  | verifier (Q : Type)

/-- The message type transmitted in a single turn. -/
@[expose, reducible] def Turn.Message : Turn → Type
  | .prover M => M
  | .verifier Q => Q

/-- A protocol round specification: the ordered list of prover and verifier turns. -/
abbrev RoundSpec := List Turn

/-- A complete interaction transcript along a round specification. -/
@[expose, reducible] def Transcript : RoundSpec → Type
  | [] => Unit
  | t :: s => t.Message × Transcript s

/-- The number of prover turns (interaction rounds in which the prover speaks) in `s`. -/
def roundCount : RoundSpec → ℕ
  | [] => 0
  | .prover _ :: s => roundCount s + 1
  | .verifier _ :: s => roundCount s

/-- The total number of messages (prover and verifier turns) in `s`. -/
abbrev msgCount (s : RoundSpec) : ℕ := s.length

/-- `roundCount [] = 0`. -/
@[simp, scoped grind =] theorem roundCount_nil : roundCount [] = 0 := by rw [roundCount]

/-- `roundCount` increments on a prover turn. -/
@[simp, scoped grind =] theorem roundCount_cons_prover (M : Type) (s : RoundSpec) :
    roundCount (.prover M :: s) = roundCount s + 1 := by rw [roundCount]

/-- `roundCount` is unchanged by a verifier turn. -/
@[simp, scoped grind =] theorem roundCount_cons_verifier (Q : Type) (s : RoundSpec) :
    roundCount (.verifier Q :: s) = roundCount s := by rw [roundCount]

/-- `roundCount` adds across concatenated round specifications. -/
@[simp, scoped grind =] theorem roundCount_append (s₁ s₂ : RoundSpec) :
    roundCount (s₁ ++ s₂) = roundCount s₁ + roundCount s₂ := by
  induction s₁ with
  | nil => simp
  | cons t _ ih => cases t <;> simp [ih, Nat.add_right_comm]

/-- The number of prover rounds never exceeds the total message count. -/
theorem roundCount_le_msgCount (s : RoundSpec) : roundCount s ≤ msgCount s := by
  induction s with
  | nil => simp
  | cons t _ ih => cases t <;> simp [ih, Nat.le_succ_of_le ih]

scoped grind_pattern roundCount_le_msgCount => roundCount s

/-- Concatenate transcripts for `s₁` and `s₂` into a transcript for `s₁ ++ s₂`. -/
def transcriptAppend : (s₁ s₂ : RoundSpec) → Transcript s₁ → Transcript s₂ → Transcript (s₁ ++ s₂)
  | [], _, _, τ₂ => τ₂
  | _ :: s₁, s₂, (m, τ₁), τ₂ => (m, transcriptAppend s₁ s₂ τ₁ τ₂)

/-- Split a transcript for `s₁ ++ s₂` into transcripts for `s₁` and `s₂`. -/
def transcriptSplit : (s₁ s₂ : RoundSpec) → Transcript (s₁ ++ s₂) → Transcript s₁ × Transcript s₂
  | [], _, τ => ((), τ)
  | _ :: s₁, s₂, (m, τ) =>
      let p := transcriptSplit s₁ s₂ τ
      ((m, p.1), p.2)

/-- Appending an empty prefix transcript is the identity. -/
@[simp, scoped grind =] theorem transcriptAppend_nil_left (s₂ : RoundSpec) (τ₁ : Transcript [])
    (τ₂ : Transcript s₂) : transcriptAppend [] s₂ τ₁ τ₂ = τ₂ := by rw [transcriptAppend]

/-- Appending a `cons` transcript prepends its head message. -/
@[simp, scoped grind =] theorem transcriptAppend_cons (t : Turn) (s₁ s₂ : RoundSpec)
    (m : t.Message) (τ₁ : Transcript s₁) (τ₂ : Transcript s₂) :
    transcriptAppend (t :: s₁) s₂ (m, τ₁) τ₂ = (m, transcriptAppend s₁ s₂ τ₁ τ₂) := by
  rw [transcriptAppend]

/-- Splitting a transcript with empty prefix returns `((), τ)`. -/
@[simp, scoped grind =] theorem transcriptSplit_nil_left (s₂ : RoundSpec) (τ : Transcript s₂) :
    transcriptSplit [] s₂ τ = ((), τ) := by rw [transcriptSplit]

/-- Splitting a `cons` transcript peels off its head message. -/
@[simp, scoped grind =] theorem transcriptSplit_cons (t : Turn) (s₁ s₂ : RoundSpec)
    (m : t.Message) (τ : Transcript (s₁ ++ s₂)) :
    transcriptSplit (t :: s₁) s₂ (m, τ) =
      ((m, (transcriptSplit s₁ s₂ τ).1), (transcriptSplit s₁ s₂ τ).2) := by rw [transcriptSplit]

/-- Splitting a concatenated transcript recovers both halves. -/
@[simp, scoped grind =] theorem transcriptSplit_append (s₁ s₂ : RoundSpec)
    (τ₁ : Transcript s₁) (τ₂ : Transcript s₂) :
    transcriptSplit s₁ s₂ (transcriptAppend s₁ s₂ τ₁ τ₂) = (τ₁, τ₂) := by
  induction s₁ with
  | nil => simp
  | cons t s₁ ih =>
    rcases τ₁ with ⟨m, τ₁'⟩
    rw [transcriptAppend_cons, transcriptSplit_cons, ih]

/-- Concatenating the two halves of a split transcript recovers the original transcript. -/
@[simp, scoped grind =] theorem transcriptAppend_split (s₁ s₂ : RoundSpec)
    (τ : Transcript (s₁ ++ s₂)) :
    transcriptAppend s₁ s₂ (transcriptSplit s₁ s₂ τ).1 (transcriptSplit s₁ s₂ τ).2 = τ := by
  induction s₁ with
  | nil => simp
  | cons t s₁ ih =>
    rcases τ with ⟨m, τ'⟩
    rw [transcriptSplit_cons, transcriptAppend_cons, ih]

/-- Equivalence between pairs of prefix/suffix transcripts and concatenated transcripts. -/
def transcriptAppendEquiv (s₁ s₂ : RoundSpec) :
    Transcript s₁ × Transcript s₂ ≃ Transcript (s₁ ++ s₂) where
  toFun p := transcriptAppend s₁ s₂ p.1 p.2
  invFun τ := transcriptSplit s₁ s₂ τ
  left_inv p := transcriptSplit_append s₁ s₂ p.1 p.2
  right_inv τ := transcriptAppend_split s₁ s₂ τ

/-- Applying `transcriptAppendEquiv` concatenates the prefix and suffix transcripts. -/
@[simp, scoped grind =] theorem transcriptAppendEquiv_apply (s₁ s₂ : RoundSpec)
    (p : Transcript s₁ × Transcript s₂) :
    transcriptAppendEquiv s₁ s₂ p = transcriptAppend s₁ s₂ p.1 p.2 := by
  rw [transcriptAppendEquiv]
  rfl

/-- The inverse of `transcriptAppendEquiv` splits a concatenated transcript. -/
@[simp, scoped grind =] theorem transcriptAppendEquiv_symm_apply (s₁ s₂ : RoundSpec)
    (τ : Transcript (s₁ ++ s₂)) :
    (transcriptAppendEquiv s₁ s₂).symm τ = transcriptSplit s₁ s₂ τ := by
  rw [transcriptAppendEquiv]
  rfl

/-- A round specification `s` has communication complexity at most `c` bits when its transcript
space is finite and has cardinality at most `2 ^ c`. Requiring `Finite (Transcript s)` prevents
infinite transcript spaces from vacuously satisfying `Nat.card = 0 ≤ 2 ^ c`. -/
structure HasCommBound (s : RoundSpec) (c : ℕ) : Prop where
  /-- The transcript space is finite. -/
  finite : Finite (Transcript s)
  /-- The transcript space has at most `2 ^ c` elements. -/
  card_le : Nat.card (Transcript s) ≤ 2 ^ c

/-- The empty protocol has communication bound `0` bits. -/
theorem hasCommBound_nil : HasCommBound [] 0 where
  finite := inferInstance
  card_le := by simp

/-- Monotonicity of communication bit bounds. -/
theorem HasCommBound.mono {s : RoundSpec} {c₁ c₂ : ℕ} (h : HasCommBound s c₁) (hle : c₁ ≤ c₂) :
    HasCommBound s c₂ where
  finite := h.finite
  card_le := h.card_le.trans (Nat.pow_le_pow_right (by omega) hle)

/-- Prepending a turn with message space of size at most `2 ^ c₁` adds `c₁` bits to the
communication bound. -/
theorem HasCommBound.cons {t : Turn} {s : RoundSpec} {c₁ c₂ : ℕ}
    (hf : Finite t.Message) (hcard : Nat.card t.Message ≤ 2 ^ c₁) (hs : HasCommBound s c₂) :
    HasCommBound (t :: s) (c₁ + c₂) where
  finite := by
    have := hf
    have := hs.finite
    infer_instance
  card_le := by
    change Nat.card (t.Message × Transcript s) ≤ 2 ^ (c₁ + c₂)
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul hcard hs.card_le

/-- Concatenating two round specifications adds their communication bounds. -/
theorem HasCommBound.append {s₁ s₂ : RoundSpec} {c₁ c₂ : ℕ}
    (h₁ : HasCommBound s₁ c₁) (h₂ : HasCommBound s₂ c₂) :
    HasCommBound (s₁ ++ s₂) (c₁ + c₂) where
  finite := by
    have := h₁.finite
    have := h₂.finite
    exact Finite.of_equiv _ (transcriptAppendEquiv s₁ s₂)
  card_le := by
    rw [← Nat.card_congr (transcriptAppendEquiv s₁ s₂), Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h₁.card_le h₂.card_le

/-- A communication bound gives the corresponding `Fintype.card` bound on `Transcript s`. -/
theorem HasCommBound.fintypeCard_le {s : RoundSpec} {c : ℕ} [Fintype (Transcript s)]
    (h : HasCommBound s c) : Fintype.card (Transcript s) ≤ 2 ^ c := by
  simpa only [Nat.card_eq_fintype_card] using h.card_le

/-! ### Strategies and interaction execution -/

/-- A randomized adaptive prover strategy for a round specification `s`. At each prover turn it
samples a message together with its continuation strategy; at each verifier turn it receives the
verifier's message and samples a continuation strategy. -/
@[expose, reducible] def ProverStrategy : RoundSpec → Type
  | [] => Unit
  | .prover M :: s => PMF (M × ProverStrategy s)
  | .verifier Q :: s => Q → PMF (ProverStrategy s)

/-- A deterministic verifier strategy for a round specification `s` (obtained after fixing the
verifier's samples and private coins). -/
@[expose, reducible] def DetVerifierStrategy : RoundSpec → Type
  | [] => Unit
  | .prover M :: s => M → DetVerifierStrategy s
  | .verifier Q :: s => Q × DetVerifierStrategy s

/-- Execute a prover strategy against a deterministic verifier strategy, returning the transcript
distribution. -/
noncomputable def runInteraction :
    (s : RoundSpec) → ProverStrategy s → DetVerifierStrategy s → PMF (Transcript s)
  | [], _, _ => PMF.pure ()
  | .prover _ :: s, P, V =>
      P.bind fun ⟨m, P'⟩ => (runInteraction s P' (V m)).map (m, ·)
  | .verifier _ :: s, P, (q, V') =>
      (P q).bind fun P' => (runInteraction s P' V').map (q, ·)

/-- `runInteraction` on an empty protocol returns `PMF.pure ()`. -/
@[simp, scoped grind =] theorem runInteraction_nil (P : ProverStrategy [])
    (V : DetVerifierStrategy []) : runInteraction [] P V = PMF.pure () := by rw [runInteraction]

/-- `runInteraction` unfolding on a prover turn. -/
@[simp, scoped grind =] theorem runInteraction_cons_prover (M : Type) (s : RoundSpec)
    (P : ProverStrategy (.prover M :: s)) (V : DetVerifierStrategy (.prover M :: s)) :
    runInteraction (.prover M :: s) P V =
      P.bind fun ⟨m, P'⟩ => (runInteraction s P' (V m)).map (m, ·) := by rw [runInteraction]

/-- `runInteraction` unfolding on a verifier turn. -/
@[simp, scoped grind =] theorem runInteraction_cons_verifier (Q : Type) (s : RoundSpec)
    (P : ProverStrategy (.verifier Q :: s)) (q : Q) (V' : DetVerifierStrategy s) :
    runInteraction (.verifier Q :: s) P (q, V') =
      (P q).bind fun P' => (runInteraction s P' V').map (q, ·) := by rw [runInteraction]

/-- Restrict a prover strategy for `s₁ ++ s₂` to the prefix `s₁` by marginalizing out its suffix
continuation. -/
@[expose] noncomputable def ProverStrategy.prefix :
    (s₁ s₂ : RoundSpec) → ProverStrategy (s₁ ++ s₂) → ProverStrategy s₁
  | [], _, _ => ()
  | .prover _ :: s₁, s₂, P => P.map fun ⟨m, P'⟩ => (m, ProverStrategy.prefix s₁ s₂ P')
  | .verifier _ :: s₁, s₂, P => fun q => (P q).map (ProverStrategy.prefix s₁ s₂)

/-- Run a prover strategy `P₁` on `s₁` followed independently by `P₂` on `s₂`. -/
@[expose] noncomputable def ProverStrategy.append :
    (s₁ s₂ : RoundSpec) → ProverStrategy s₁ → ProverStrategy s₂ → ProverStrategy (s₁ ++ s₂)
  | [], _, _, P₂ => P₂
  | .prover _ :: s₁, s₂, P₁, P₂ => P₁.map fun ⟨m, P₁'⟩ => (m, ProverStrategy.append s₁ s₂ P₁' P₂)
  | .verifier _ :: s₁, s₂, P₁, P₂ => fun q => (P₁ q).map fun P₁' =>
      ProverStrategy.append s₁ s₂ P₁' P₂

/-- Compose a prefix deterministic verifier strategy `V₁` with a suffix strategy `V₂` that may
depend on the prefix transcript. -/
@[expose] def DetVerifierStrategy.append :
    (s₁ s₂ : RoundSpec) → DetVerifierStrategy s₁ → (Transcript s₁ → DetVerifierStrategy s₂) →
      DetVerifierStrategy (s₁ ++ s₂)
  | [], _, _, V₂ => V₂ ()
  | .prover _ :: s₁, s₂, V₁, V₂ => fun m =>
      DetVerifierStrategy.append s₁ s₂ (V₁ m) (fun τ₁ => V₂ (m, τ₁))
  | .verifier _ :: s₁, s₂, (q, V₁'), V₂ =>
      (q, DetVerifierStrategy.append s₁ s₂ V₁' (fun τ₁ => V₂ (q, τ₁)))

/-- Execute the prefix `s₁` of an interaction `s₁ ++ s₂`, returning the prefix transcript together
with the prover's continuation strategy for `s₂`. -/
@[expose] noncomputable def runPrefix :
    (s₁ s₂ : RoundSpec) → ProverStrategy (s₁ ++ s₂) → DetVerifierStrategy s₁ →
      PMF (Transcript s₁ × ProverStrategy s₂)
  | [], _, P, _ => PMF.pure ((), P)
  | .prover _ :: s₁, s₂, P, V₁ =>
      P.bind fun ⟨m, P'⟩ => (runPrefix s₁ s₂ P' (V₁ m)).map fun ⟨τ, P₂⟩ => ((m, τ), P₂)
  | .verifier _ :: s₁, s₂, P, (q, V₁') =>
      (P q).bind fun P' => (runPrefix s₁ s₂ P' V₁').map fun ⟨τ, P₂⟩ => ((q, τ), P₂)

/-- The transcript marginal of `runPrefix` equals `runInteraction` against `P.prefix`. -/
theorem runPrefix_map_fst (s₁ s₂ : RoundSpec) (P : ProverStrategy (s₁ ++ s₂))
    (V₁ : DetVerifierStrategy s₁) :
    (runPrefix s₁ s₂ P V₁).map Prod.fst = runInteraction s₁ (P.prefix s₁ s₂) V₁ := by
  induction s₁ with
  | nil => simp [runPrefix, ProverStrategy.prefix]
  | cons t s₁ ih =>
    cases t with
    | prover M =>
      simp only [runPrefix, ProverStrategy.prefix, runInteraction, PMF.map_bind, PMF.bind_map,
        PMF.map_comp, Function.comp_def]
      refine congrArg P.bind (funext fun ⟨m, P'⟩ => ?_)
      rw [← ih P' (V₁ m), PMF.map_comp]
      rfl
    | verifier Q =>
      rcases V₁ with ⟨q, V₁'⟩
      simp only [runPrefix, ProverStrategy.prefix, runInteraction, PMF.map_bind, PMF.bind_map,
        PMF.map_comp, Function.comp_def]
      refine congrArg (P q).bind (funext fun P' => ?_)
      rw [← ih P' V₁', PMF.map_comp]
      rfl

/-- Executing an independent sequential prover `P₁.append s₁ s₂ P₂` on the prefix produces the
prefix transcript paired deterministically with `P₂`. -/
theorem runPrefix_append_prover (s₁ s₂ : RoundSpec) (P₁ : ProverStrategy s₁)
    (P₂ : ProverStrategy s₂) (V₁ : DetVerifierStrategy s₁) :
    runPrefix s₁ s₂ (P₁.append s₁ s₂ P₂) V₁ = (runInteraction s₁ P₁ V₁).map (·, P₂) := by
  induction s₁ with
  | nil => simp [runPrefix, ProverStrategy.append]
  | cons t s₁ ih =>
    cases t with
    | prover M =>
      simp only [runPrefix, ProverStrategy.append, runInteraction, PMF.bind_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def]
      refine congrArg P₁.bind (funext fun ⟨m, P₁'⟩ => ?_)
      rw [ih P₁' (V₁ m), PMF.map_comp]
      rfl
    | verifier Q =>
      rcases V₁ with ⟨q, V₁'⟩
      simp only [runPrefix, ProverStrategy.append, runInteraction, PMF.bind_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def]
      refine congrArg (P₁ q).bind (funext fun P₁' => ?_)
      rw [ih P₁' V₁', PMF.map_comp]
      rfl

/-- **Sequential interaction factorization**: running `s₁ ++ s₂` executes the prefix `s₁` to get
`(τ₁, P₂)` and then executes `s₂` with the continuation prover `P₂` and verifier `V₂ τ₁`. -/
theorem runInteraction_append (s₁ s₂ : RoundSpec) (P : ProverStrategy (s₁ ++ s₂))
    (V₁ : DetVerifierStrategy s₁) (V₂ : Transcript s₁ → DetVerifierStrategy s₂) :
    runInteraction (s₁ ++ s₂) P (V₁.append s₁ s₂ V₂) =
      (runPrefix s₁ s₂ P V₁).bind fun ⟨τ₁, P₂⟩ =>
        (runInteraction s₂ P₂ (V₂ τ₁)).map (transcriptAppend s₁ s₂ τ₁) := by
  induction s₁ with
  | nil =>
    simp only [List.nil_append, DetVerifierStrategy.append, runPrefix, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | cons t s₁ ih =>
    cases t with
    | prover M =>
      simp only [List.cons_append, runInteraction_cons_prover, DetVerifierStrategy.append,
        runPrefix, pmf_norm]
      refine congrArg P.bind (funext fun ⟨m, P'⟩ => ?_)
      rw [ih P' (V₁ m) (fun τ₁ => V₂ (m, τ₁))]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg (runPrefix s₁ s₂ P' (V₁ m)).bind (funext fun ⟨τ₁, P₂⟩ => ?_)
      exact congrArg (PMF.map · _)
        (funext fun τ₂ => (transcriptAppend_cons (.prover M) s₁ s₂ m τ₁ τ₂).symm)
    | verifier Q =>
      rcases V₁ with ⟨q, V₁'⟩
      simp only [List.cons_append, runInteraction_cons_verifier, DetVerifierStrategy.append,
        runPrefix, pmf_norm]
      refine congrArg (P q).bind (funext fun P' => ?_)
      rw [ih P' V₁' (fun τ₁ => V₂ (q, τ₁))]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg (runPrefix s₁ s₂ P' V₁').bind (funext fun ⟨τ₁, P₂⟩ => ?_)
      exact congrArg (PMF.map · _)
        (funext fun τ₂ => (transcriptAppend_cons (.verifier Q) s₁ s₂ q τ₁ τ₂).symm)

/-! ### Distribution verifiers, views, and interactive proof predicates -/

/-- Explicit verifier view in a sample-access distribution interactive proof: the i.i.d. samples
drawn from the unknown distribution, the verifier's private coins, and the interaction
transcript. -/
@[ext]
structure DistView (α : Type u) (s : RoundSpec) (Coins : Type v) (k : ℕ) where
  /-- The `k` i.i.d. samples drawn from the unknown distribution. -/
  samples : Fin k → α
  /-- The verifier's private random coins. -/
  coins : Coins
  /-- The complete interaction transcript. -/
  transcript : Transcript s

/-- A sample-access interactive verifier for distributions over `α` with round specification `s`.
It draws `samples` i.i.d. samples from the unknown distribution `p` and private coins from `coins`,
executes the deterministic strategy `strategy`, and outputs a Boolean verdict via `decide`. -/
structure DistVerifier (α : Type u) (s : RoundSpec) where
  /-- Number of i.i.d. samples drawn from the unknown distribution `p`. -/
  samples : ℕ
  /-- Type of the verifier's private coins. -/
  Coins : Type v
  /-- Distribution of the verifier's private coins. -/
  coins : PMF Coins
  /-- Deterministic interaction strategy given samples and private coins. -/
  strategy : (Fin samples → α) → Coins → DetVerifierStrategy s
  /-- Final Boolean acceptance decision given samples, private coins, and transcript. -/
  decide : (Fin samples → α) → Coins → Transcript s → Bool

/-- Distribution of the verifier's explicit view `(samples, coins, transcript)` when interacting
with prover strategy `P` on unknown distribution `p`. -/
@[expose] noncomputable def DistVerifier.view {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) : PMF (DistView α s V.Coins V.samples) :=
  (iid p V.samples).bind fun x =>
    V.coins.bind fun r =>
      (runInteraction s P (V.strategy x r)).map fun τ => ⟨x, r, τ⟩

/-- Acceptance probability of verifier `V` interacting with prover strategy `P` on distribution
`p`. -/
noncomputable def DistVerifier.acceptProb {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) : ℝ :=
  ((V.view p P).map (fun view => V.decide view.samples view.coins view.transcript) true).toReal

/-- Express `DistVerifier.acceptProb` directly as a predicate on the explicit verifier view
`V.view p P`. -/
theorem DistVerifier.acceptProb_eq_view {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) :
    V.acceptProb p P =
      ((V.view p P).map
        (fun view => V.decide view.samples view.coins view.transcript) true).toReal := by
  rw [DistVerifier.acceptProb]

/-- Unfolding `DistVerifier.acceptProb` as a `PMF.bind` over `iid p V.samples`. -/
theorem DistVerifier.acceptProb_eq_bind {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) :
    V.acceptProb p P =
      ((iid p V.samples).bind (fun x =>
        V.coins.bind fun r =>
          (runInteraction s P (V.strategy x r)).map fun τ => V.decide x r τ) true).toReal := by
  simp only [DistVerifier.acceptProb_eq_view, DistVerifier.view, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

/-- Acceptance probabilities are nonnegative. -/
theorem DistVerifier.acceptProb_nonneg {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) : 0 ≤ V.acceptProb p P :=
  ENNReal.toReal_nonneg

/-- Acceptance probabilities are at most one. -/
theorem DistVerifier.acceptProb_le_one {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) : V.acceptProb p P ≤ 1 :=
  toReal_apply_le_one _ true

scoped grind_pattern DistVerifier.acceptProb_nonneg => V.acceptProb p P
scoped grind_pattern DistVerifier.acceptProb_le_one => V.acceptProb p P

/-- `IsDistIP V P ε c s_prob` states that `V` is a distribution interactive proof for property `P`
with proximity `ε`, completeness `c`, and soundness `s_prob` [ChiesaGur2018]. -/
structure IsDistIP [Fintype α] {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (P : Set (PMF α)) (ε c s_prob : ℝ) : Prop where
  /-- Every distribution in `P` has an honest prover accepted with probability at least `c`. -/
  complete : ∀ p ∈ P, ∃ P_hon : ProverStrategy s, c ≤ V.acceptProb p P_hon
  /-- Every distribution `ε`-far from `P` is accepted with probability at most `s_prob` against
  every prover strategy. -/
  sound : ∀ p, FarFrom p P ε → ∀ P_adv : ProverStrategy s, V.acceptProb p P_adv ≤ s_prob

/-- `IsTolerantDistIP V P ε₁ ε₂ c s_prob` states that `V` is an unconditionally sound
(information-theoretic) tolerant distribution interactive proof for property `P` with nearness
`ε₁`, farness `ε₂`, completeness `c`, and soundness `s_prob`.

This is the information-theoretic interactive-proof analogue of the computationally sound tolerant
interactive argument system in [HermanRothblum2024, Definition 3.13, pp. 14-15]: soundness holds
against all unbounded `ProverStrategy s` (rather than `poly`-size non-uniform cheating provers
with security parameter `1^κ`), and completeness uses existential `NearTo p P ε₁`
(`∃ q ∈ P, dist p q ≤ ε₁`, matching `inf` on closed properties) rather than `inf`. -/
structure IsTolerantDistIP [Fintype α] {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (P : Set (PMF α)) (ε₁ ε₂ c s_prob : ℝ) : Prop where
  /-- Every distribution `ε₁`-near to `P` has an honest prover accepted with probability at least
  `c`. -/
  complete : ∀ p, NearTo p P ε₁ → ∃ P_hon : ProverStrategy s, c ≤ V.acceptProb p P_hon
  /-- Every distribution `ε₂`-far from `P` is accepted with probability at most `s_prob` against
  every prover strategy. -/
  sound : ∀ p, FarFrom p P ε₂ → ∀ P_adv : ProverStrategy s, V.acceptProb p P_adv ≤ s_prob

/-- Any tolerant distribution IP with `0 ≤ ε₁` is in particular a standard distribution IP. -/
theorem IsTolerantDistIP.toIsDistIP [Fintype α] {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P : Set (PMF α)} {ε₁ ε₂ c s_prob : ℝ} (h : IsTolerantDistIP V P ε₁ ε₂ c s_prob)
    (hε₁ : 0 ≤ ε₁) : IsDistIP V P ε₂ c s_prob where
  complete p hp := h.complete p (nearTo_of_mem hp hε₁)
  sound := h.sound

/-- A tolerant distribution IP at nearness `0` is equivalent to a standard distribution IP. -/
@[simp] theorem isTolerantDistIP_zero_iff [Fintype α] {s : RoundSpec}
    (V : DistVerifier.{u, v} α s) (P : Set (PMF α)) (ε c s_prob : ℝ) :
    IsTolerantDistIP V P 0 ε c s_prob ↔ IsDistIP V P ε c s_prob :=
  ⟨fun h => h.toIsDistIP le_rfl,
    fun h => ⟨fun p hp => h.complete p ((nearTo_zero_iff p P).mp hp), h.sound⟩⟩

/-- Relaxing proximity, completeness, or soundness parameters preserves `IsDistIP`. -/
theorem IsDistIP.mono [Fintype α] {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P : Set (PMF α)} {ε ε' c c' s_prob s_prob' : ℝ}
    (h : IsDistIP V P ε c s_prob) (hε : ε ≤ ε') (hc : c' ≤ c) (hs : s_prob ≤ s_prob') :
    IsDistIP V P ε' c' s_prob' where
  complete p hp := by
    obtain ⟨P_hon, hP⟩ := h.complete p hp
    exact ⟨P_hon, hc.trans hP⟩
  sound p hfar P_adv := (h.sound p (hfar.mono hε) P_adv).trans hs

/-! ### Domain transport and data-processing sensitivity -/

/-- Transport a distribution verifier along a domain bijection `e : α ≃ β`. -/
@[expose] def DistVerifier.mapEquiv {s : RoundSpec} (V : DistVerifier.{u, v} α s) (e : α ≃ β) :
    DistVerifier.{w, v} β s where
  samples := V.samples
  Coins := V.Coins
  coins := V.coins
  strategy x r := V.strategy (fun i => e.symm (x i)) r
  decide x r τ := V.decide (fun i => e.symm (x i)) r τ

/-- Transporting a verifier along `e : α ≃ β` evaluates it on the pushed-back distribution
`p.map e.symm`. -/
@[simp, scoped grind =] theorem DistVerifier.acceptProb_mapEquiv {s : RoundSpec}
    (V : DistVerifier.{u, v} α s) (e : α ≃ β) (p : PMF β) (P : ProverStrategy s) :
    (V.mapEquiv e).acceptProb p P = V.acceptProb (p.map e.symm) P := by
  simp only [DistVerifier.acceptProb_eq_bind, DistVerifier.mapEquiv, iid_map, PMF.bind_map]
  rfl

/-- Distribution interactive proofs transport along any domain bijection `e : α ≃ β`. -/
theorem IsDistIP.mapEquiv [Fintype α] [Fintype β] {s : RoundSpec}
    {V : DistVerifier.{u, v} α s} {P : Set (PMF α)} {ε c s_prob : ℝ}
    (h : IsDistIP V P ε c s_prob) (e : α ≃ β) :
    IsDistIP (V.mapEquiv e) ((PMF.map e) '' P) ε c s_prob where
  complete p hp := by
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨P_hon, hP⟩ := h.complete q hq
    refine ⟨P_hon, ?_⟩
    simpa only [DistVerifier.acceptProb_mapEquiv, PMF.map_comp, e.symm_comp_self, PMF.map_id]
      using hP
  sound p hfar P_adv := by
    rw [DistVerifier.acceptProb_mapEquiv]
    refine h.sound (p.map e.symm) ?_ P_adv
    have hback : (p.map e.symm).map e = p := by
      rw [PMF.map_comp, e.self_comp_symm, PMF.map_id]
    exact (farFrom_map_equiv_iff e (p.map e.symm) P ε).mp (by rwa [hback])

/-- **Data-processing bound (sample law)**: acceptance probabilities on `p` and `q` differ by at
most the statistical distance of their `V.samples`-fold i.i.d. laws. -/
theorem DistVerifier.abs_acceptProb_sub_le_iid [Fintype α] {s : RoundSpec}
    (V : DistVerifier.{u, v} α s) (p q : PMF α) (P : ProverStrategy s) :
    |V.acceptProb p P - V.acceptProb q P| ≤ dist (iid p V.samples) (iid q V.samples) := by
  rw [V.acceptProb_eq_bind p P, V.acceptProb_eq_bind q P]
  exact abs_bind_apply_toReal_sub_le_dist _ _ _ true

/-- **Sample-linear data-processing bound**: acceptance probabilities on `p` and `q` differ by at
most `V.samples * dist p q`. -/
theorem DistVerifier.abs_acceptProb_sub_le [Fintype α] {s : RoundSpec}
    (V : DistVerifier.{u, v} α s) (p q : PMF α) (P : ProverStrategy s) :
    |V.acceptProb p P - V.acceptProb q P| ≤ V.samples * dist p q :=
  (V.abs_acceptProb_sub_le_iid p q P).trans (dist_iid_le p q V.samples)

/-! ### Equivalence with proof-free distribution testers -/

/-- Forget the empty interaction of a zero-round `DistVerifier α []`, yielding a standard
sample-based decision rule `(Fin V.samples → α) → PMF Bool`. -/
@[expose] noncomputable def DistVerifier.toTester (V : DistVerifier.{u, v} α []) :
    (Fin V.samples → α) → PMF Bool :=
  fun x => V.coins.map fun r => V.decide x r ()

/-- The acceptance probability of a zero-round verifier equals the acceptance probability of its
induced tester `V.toTester`. -/
@[simp, scoped grind =] theorem DistVerifier.acceptProb_nil_eq_toTester
    (V : DistVerifier.{u, v} α []) (p : PMF α) (P : ProverStrategy []) :
    V.acceptProb p P = Cslib.DistributionTesting.acceptProb V.toTester p := by
  simp only [DistVerifier.acceptProb_eq_bind, runInteraction_nil, PMF.pure_map,
    Cslib.DistributionTesting.acceptProb_eq]
  rfl

/-- Embed any `k`-sample decision rule `T` on a finite domain `α` as a zero-round distribution
interactive verifier `DistVerifier α []`. -/
@[expose] noncomputable def DistVerifier.ofTester [Fintype α] {k : ℕ}
    (T : (Fin k → α) → PMF Bool) : DistVerifier.{u, u} α [] where
  samples := k
  Coins := (Fin k → α) → Bool
  coins := pi T
  strategy _ _ := ()
  decide x r _ := r x

/-- Recovering the tester from `DistVerifier.ofTester T` yields `T` identically. -/
@[simp, scoped grind =] theorem DistVerifier.toTester_ofTester [Fintype α] {k : ℕ}
    (T : (Fin k → α) → PMF Bool) : (DistVerifier.ofTester T).toTester = T := by
  funext x
  simpa [DistVerifier.toTester, DistVerifier.ofTester] using pi_map_eval T x

/-- A zero-round distribution IP with thresholds `(2 / 3, 1 / 3)` is equivalent to `IsTester` for
its induced decision rule `V.toTester`. -/
theorem isDistIP_nil_iff_isTester [Fintype α] (V : DistVerifier.{u, v} α []) (P : Set (PMF α))
    (ε : ℝ) :
    IsDistIP V P ε (2 / 3) (1 / 3) ↔ Cslib.DistributionTesting.IsTester V.toTester P ε :=
  ⟨fun h =>
      ⟨fun p hp => by
        obtain ⟨_, hP⟩ := h.complete p hp
        rwa [V.acceptProb_nil_eq_toTester] at hP,
      fun p hfar => by simpa only [V.acceptProb_nil_eq_toTester] using h.sound p hfar ()⟩,
    fun h =>
      ⟨fun p hp => ⟨(), by simpa only [V.acceptProb_nil_eq_toTester] using h.accept p hp⟩,
      fun p hfar _ => by simpa only [V.acceptProb_nil_eq_toTester] using h.reject p hfar⟩⟩

/-- A decision rule `T` is a distribution tester iff its zero-round verifier `ofTester T` is a
distribution interactive proof with completeness `2 / 3` and soundness `1 / 3`. -/
theorem isDistIP_ofTester_iff_isTester [Fintype α] {k : ℕ} (T : (Fin k → α) → PMF Bool)
    (P : Set (PMF α)) (ε : ℝ) :
    IsDistIP (DistVerifier.ofTester T) P ε (2 / 3) (1 / 3) ↔
      Cslib.DistributionTesting.IsTester T P ε := by
  rw [isDistIP_nil_iff_isTester, DistVerifier.toTester_ofTester]
  rfl

/-! ### Merlin-Arthur (MA) and NP distribution testers -/

/-- A Merlin-Arthur (MA) distribution verifier receives a static proof `π : Proof` and runs a
randomized `samples`-sample decision rule `verify π` on i.i.d. samples from `p`
[ChiesaGur2018, Section 2]. -/
structure MADistVerifier (α : Type u) (Proof : Type) where
  /-- Number of i.i.d. samples drawn from the unknown distribution `p`. -/
  samples : ℕ
  /-- Randomized `samples`-sample decision rule indexed by the proof string. -/
  verify : Proof → (Fin samples → α) → PMF Bool

/-- Acceptance probability of an MA distribution verifier `M` on distribution `p` with static proof
string `π`. -/
noncomputable def MADistVerifier.acceptProb {Proof : Type} (M : MADistVerifier α Proof)
    (p : PMF α) (π : Proof) : ℝ :=
  Cslib.DistributionTesting.acceptProb (M.verify π) p

/-- Unfolding lemma for `MADistVerifier.acceptProb`. -/
theorem MADistVerifier.acceptProb_eq {Proof : Type} (M : MADistVerifier α Proof)
    (p : PMF α) (π : Proof) :
    M.acceptProb p π = Cslib.DistributionTesting.acceptProb (M.verify π) p := by
  rw [MADistVerifier.acceptProb]

/-- `IsMADistTester M P ε c s_prob` states that `M` is an MA distribution tester for property `P`
with proximity `ε`, completeness `c`, and soundness `s_prob` [ChiesaGur2018, Section 2]. -/
structure IsMADistTester [Fintype α] {Proof : Type} (M : MADistVerifier α Proof)
    (P : Set (PMF α)) (ε c s_prob : ℝ) : Prop where
  /-- Every distribution in `P` has a deterministic proof accepted with probability at least `c`. -/
  complete : ∀ p ∈ P, ∃ π : Proof, c ≤ M.acceptProb p π
  /-- Every distribution `ε`-far from `P` is accepted with probability at most `s_prob` for every
  proof string. -/
  sound : ∀ p, FarFrom p P ε → ∀ π : Proof, M.acceptProb p π ≤ s_prob

/-- Construct an MA verifier from a deterministic verification predicate `d`. -/
@[expose] noncomputable def MADistVerifier.ofDet {k : ℕ} {Proof : Type}
    (d : Proof → (Fin k → α) → Bool) : MADistVerifier α Proof where
  samples := k
  verify π x := PMF.pure (d π x)

/-- `IsNPDistTester d P ε c s_prob` states that the deterministic verifier `d` is an NP
(deterministic-verifier MA) distribution tester for `P` [ChiesaGur2018, Section 2]. -/
structure IsNPDistTester [Fintype α] {k : ℕ} {Proof : Type}
    (d : Proof → (Fin k → α) → Bool) (P : Set (PMF α)) (ε c s_prob : ℝ) : Prop where
  /-- Every `p ∈ P` has a proof accepted with probability at least `c` over the random samples. -/
  complete : ∀ p ∈ P, ∃ π : Proof,
    c ≤ Cslib.DistributionTesting.acceptProb (fun x => PMF.pure (d π x)) p
  /-- Every `p` that is `ε`-far from `P` is accepted with probability at most `s_prob` for every
  proof string. -/
  sound : ∀ p, FarFrom p P ε → ∀ π : Proof,
    Cslib.DistributionTesting.acceptProb (fun x => PMF.pure (d π x)) p ≤ s_prob

/-- An NP distribution tester is an MA distribution tester with a deterministic verifier. -/
theorem isNPDistTester_iff_isMADistTester [Fintype α] {k : ℕ} {Proof : Type}
    (d : Proof → (Fin k → α) → Bool) (P : Set (PMF α)) (ε c s_prob : ℝ) :
    IsNPDistTester d P ε c s_prob ↔
      IsMADistTester (MADistVerifier.ofDet d) P ε c s_prob :=
  ⟨fun h => ⟨h.complete, h.sound⟩, fun h => ⟨h.complete, h.sound⟩⟩

/-- Extract the underlying MA distribution verifier from any one-message prover-only
`DistVerifier α [.prover Proof]`. -/
@[expose] noncomputable def DistVerifier.toMADistVerifier {Proof : Type}
    (V : DistVerifier.{u, v} α [.prover Proof]) : MADistVerifier α Proof where
  samples := V.samples
  verify π x := V.coins.map fun r => V.decide x r (π, ())

/-- On a one-message verifier, the acceptance probability against any randomized prover `P`
averages the static-proof MA acceptance probabilities over `P`. -/
theorem DistVerifier.acceptProb_prover_eq_bind {Proof : Type}
    (V : DistVerifier.{u, v} α [.prover Proof]) (p : PMF α)
    (P : ProverStrategy [.prover Proof]) :
    V.acceptProb p P =
      ((P.bind fun ⟨π, _⟩ =>
        (iid p V.samples).bind (V.toMADistVerifier.verify π)) true).toReal := by
  rw [V.acceptProb_eq_bind]
  congr 2
  calc
    (iid p V.samples).bind (fun x => V.coins.bind fun r =>
        (runInteraction [.prover Proof] P (V.strategy x r)).map fun τ => V.decide x r τ)
      = (iid p V.samples).bind (fun x => P.bind fun ⟨π, _⟩ =>
          V.coins.map fun r => V.decide x r (π, ())) := by
        refine congrArg (iid p V.samples).bind (funext fun x => ?_)
        have hstep (r : V.Coins) :
            (runInteraction [.prover Proof] P (V.strategy x r)).map (fun τ => V.decide x r τ) =
              P.bind fun ⟨π, _⟩ => PMF.pure (V.decide x r (π, ())) := by
          simp only [runInteraction_cons_prover, runInteraction_nil, PMF.pure_map, PMF.map_bind]
        simp_rw [hstep]
        rw [PMF.bind_comm]
        rfl
    _ = P.bind fun ⟨π, _⟩ => (iid p V.samples).bind (V.toMADistVerifier.verify π) := by
        rw [PMF.bind_comm]
        rfl

/-- A deterministic prover sending proof string `π` achieves `V.toMADistVerifier.acceptProb p π`. -/
@[scoped grind =] theorem DistVerifier.acceptProb_prover_pure {Proof : Type}
    (V : DistVerifier.{u, v} α [.prover Proof]) (p : PMF α) (π : Proof) :
    V.acceptProb p (PMF.pure (π, ())) = V.toMADistVerifier.acceptProb p π := by
  simp only [V.acceptProb_prover_eq_bind, PMF.pure_bind, MADistVerifier.acceptProb_eq,
    Cslib.DistributionTesting.acceptProb_eq]
  rfl

/-- **Averaging MA provers**: for any proof type `Proof`, a one-message distribution IP is
equivalent to a static-proof MA distribution tester. -/
theorem isDistIP_prover_iff_isMADistTester [Fintype α] {Proof : Type}
    (V : DistVerifier.{u, v} α [.prover Proof]) (P : Set (PMF α)) (ε c s_prob : ℝ) :
    IsDistIP V P ε c s_prob ↔ IsMADistTester V.toMADistVerifier P ε c s_prob := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hfar π => ?_⟩
    · obtain ⟨P_hon, hP⟩ := h.complete p hp
      rw [V.acceptProb_prover_eq_bind] at hP
      by_cases hc : c ≤ 0
      · obtain ⟨⟨π, _⟩, _⟩ := P_hon.support_nonempty
        refine ⟨π, hc.trans ?_⟩
        rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
        exact ENNReal.toReal_nonneg
      · by_contra hno
        have hlt : ∀ π : Proof, V.toMADistVerifier.acceptProb p π < c :=
          fun π => lt_of_not_ge fun hge => hno ⟨π, hge⟩
        let f : Proof × Unit → PMF Bool :=
          fun q => (iid p V.samples).bind (V.toMADistVerifier.verify q.1)
        have hlt' : ∀ q, f q true < ENNReal.ofReal c := fun q => by
          have hq := hlt q.1
          rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq] at hq
          exact (ENNReal.lt_ofReal_iff_toReal_lt (PMF.apply_ne_top _ _)).mpr hq
        obtain ⟨q₀, hq₀⟩ := P_hon.support_nonempty
        have hsum_c : (∑' q, P_hon q * ENNReal.ofReal c) = ENNReal.ofReal c := by
          rw [ENNReal.tsum_mul_right, P_hon.tsum_coe, one_mul]
        have hstrict : (P_hon.bind f) true < ENNReal.ofReal c := by
          rw [PMF.bind_apply, ← hsum_c,
            tsum_eq_add_tsum_ite (f := fun q => P_hon q * f q true) q₀,
            tsum_eq_add_tsum_ite (f := fun q => P_hon q * ENNReal.ofReal c) q₀]
          refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ (tsum_le_tsum fun q => ?_)
          · refine ne_top_of_le_ne_top (PMF.apply_ne_top (P_hon.bind f) true) ?_
            rw [PMF.bind_apply, tsum_eq_add_tsum_ite (f := fun q => P_hon q * f q true) q₀]
            exact le_add_self
          · rw [mul_comm (P_hon q₀), mul_comm (P_hon q₀)]
            exact ENNReal.mul_lt_mul_left ((PMF.mem_support_iff _ _).mp hq₀)
              (PMF.apply_ne_top _ _) (hlt' q₀)
          · split_ifs
            · exact le_rfl
            · exact mul_le_mul_right (hlt' q).le _
        exact hstrict.not_ge ((ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mpr hP)
    · rw [← V.acceptProb_prover_pure]
      exact h.sound p hfar (PMF.pure (π, ()))
  · intro h
    refine ⟨fun p hp => ?_, fun p hfar P_adv => ?_⟩
    · obtain ⟨π, hπ⟩ := h.complete p hp
      exact ⟨PMF.pure (π, ()), by rwa [V.acceptProb_prover_pure]⟩
    · rw [V.acceptProb_prover_eq_bind]
      have hbound (π : Proof) :
          (((iid p V.samples).bind (V.toMADistVerifier.verify π)) true).toReal ≤ s_prob := by
        have hπ := h.sound p hfar π
        rwa [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq] at hπ
      have hs0 : 0 ≤ s_prob := by
        obtain ⟨⟨π, _⟩, _⟩ := P_adv.support_nonempty
        exact ENNReal.toReal_nonneg.trans (hbound π)
      refine ENNReal.toReal_le_of_le_ofReal hs0 (bind_apply_le_on_support P_adv fun ⟨π, _⟩ _ =>
        (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hs0).mpr (hbound π))

/-- Embed an MA distribution verifier `M` on finite `α` and `Proof` as a one-message
distribution interactive verifier `DistVerifier α [.prover Proof]`. -/
@[expose] noncomputable def MADistVerifier.toDistVerifier [Fintype α] {Proof : Type} [Fintype Proof]
    (M : MADistVerifier α Proof) : DistVerifier.{u, u} α [.prover Proof] where
  samples := M.samples
  Coins := Proof → (Fin M.samples → α) → Bool
  coins := pi fun π => pi (M.verify π)
  strategy _ _ _ := ()
  decide x r τ := r τ.1 x

/-- Recovering the MA verifier from `M.toDistVerifier` recovers `M` identically. -/
@[simp, scoped grind =] theorem MADistVerifier.toMADistVerifier_toDistVerifier [Fintype α]
    {Proof : Type} [Fintype Proof] (M : MADistVerifier α Proof) :
    M.toDistVerifier.toMADistVerifier = M := by
  cases M with
  | mk samples verify =>
    simp only [MADistVerifier.toDistVerifier, DistVerifier.toMADistVerifier,
      MADistVerifier.mk.injEq, heq_eq_eq, true_and]
    funext π x
    have hcomp : ((pi fun π' => pi (verify π')).map (fun r => r π)).map (fun f => f x) =
        (pi fun π' => pi (verify π')).map (fun r => r π x) := by
      rw [PMF.map_comp]
      rfl
    rw [← hcomp, pi_map_eval, pi_map_eval]

/-- An MA distribution verifier `M` on finite `α` and `Proof` is an MA distribution tester iff
its embedded one-message verifier `M.toDistVerifier` is a distribution interactive proof. -/
theorem isMADistTester_iff_isDistIP [Fintype α] {Proof : Type} [Fintype Proof]
    (M : MADistVerifier α Proof) (P : Set (PMF α)) (ε c s_prob : ℝ) :
    IsMADistTester M P ε c s_prob ↔ IsDistIP M.toDistVerifier P ε c s_prob := by
  rw [isDistIP_prover_iff_isMADistTester, M.toMADistVerifier_toDistVerifier]

/-! ### Independent-block majority amplification primitive -/

/-- Run a `k`-sample decision rule `T` independently on `2 * r` fresh blocks of `k` samples and
accept when at least `r` runs accept. -/
@[expose] noncomputable def majorityRule {k : ℕ} (T : (Fin k → α) → PMF Bool) (r : ℕ) :
    (Fin (2 * r * k) → α) → PMF Bool :=
  fun x =>
    (piFin fun i : Fin (2 * r) => T fun j : Fin k => x (finProdFinEquiv (i, j))).map
      fun v => decide (r ≤ (Finset.univ.filter fun i => v i = true).card)

/-- The output law of `majorityRule T r` on `2 * r * k` i.i.d. samples from `p` is the majority
vote over `2 * r` independent draws from `(iid p k).bind T`. -/
theorem iid_bind_majorityRule {k : ℕ} (T : (Fin k → α) → PMF Bool) (r : ℕ) (p : PMF α) :
    (iid p (2 * r * k)).bind (majorityRule T r) =
      (iid ((iid p k).bind T) (2 * r)).map
        fun v => decide (r ≤ (Finset.univ.filter fun i => v i = true).card) := by
  have h1 : (iid p (2 * r * k)).bind (majorityRule T r) =
      ((iid p (2 * r * k)).map
        (Cslib.BitString.block (α := α) (m := 2 * r) (k := k))).bind
        (fun M => (piFin fun i => T (M i)).map
          fun v => decide (r ≤ (Finset.univ.filter fun i => v i = true).card)) := by
    rw [PMF.bind_map]
    rfl
  rw [h1, iid_map_block, ← PMF.map_bind, ← piFin_const, piFin_bind, piFin_const]

/-- **Soundness majority bound**: if `T` accepts `p` with probability at most `δ ≤ 1 / 2`, then
`majorityRule T r` accepts `p` with probability at most `(4 * δ * (1 - δ)) ^ r`. -/
theorem acceptProb_majorityRule_le {k : ℕ} (T : (Fin k → α) → PMF Bool) (r : ℕ) (p : PMF α)
    {δ : ℝ} (hT : Cslib.DistributionTesting.acceptProb T p ≤ δ) (hδ : δ ≤ 1 / 2) :
    Cslib.DistributionTesting.acceptProb (majorityRule T r) p ≤ (4 * δ * (1 - δ)) ^ r := by
  rw [Cslib.DistributionTesting.acceptProb_eq] at hT
  rw [Cslib.DistributionTesting.acceptProb_eq, iid_bind_majorityRule,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre : (fun v : Fin (2 * r) → Bool =>
      decide (r ≤ (Finset.univ.filter fun i => v i = true).card)) ⁻¹' {true} =
      {v | r ≤ (Finset.univ.filter fun i => v i = true).card} := by
    ext v
    simp
  rw [hpre]
  exact iid_card_ge_le hT hδ r

/-- **Completeness majority bound**: if `T` accepts `p` with probability at least `1 - δ`
(`δ ≤ 1 / 2`), then `majorityRule T r` accepts `p` with probability at least
`1 - (4 * δ * (1 - δ)) ^ r`. -/
theorem le_acceptProb_majorityRule {k : ℕ} (T : (Fin k → α) → PMF Bool) (r : ℕ) (p : PMF α)
    {δ : ℝ} (hT : 1 - δ ≤ Cslib.DistributionTesting.acceptProb T p) (hδ : δ ≤ 1 / 2) :
    1 - (4 * δ * (1 - δ)) ^ r ≤ Cslib.DistributionTesting.acceptProb (majorityRule T r) p := by
  rw [Cslib.DistributionTesting.acceptProb_eq] at hT
  set q : PMF Bool := (iid p k).bind T
  set E : Set (Fin (2 * r) → Bool) := {v | r ≤ (Finset.univ.filter fun i => v i = true).card}
  have hqnot : ((q.map Bool.not) true).toReal ≤ δ := by
    have h1 : (q.map Bool.not) true = q false := by
      rw [PMF.map_apply, tsum_bool]
      simp
    rw [h1, toReal_false_eq_one_sub]
    linarith [hT]
  have hsub : Eᶜ ⊆
      {v : Fin (2 * r) → Bool | r ≤ (Finset.univ.filter fun i => !v i = true).card} := by
    intro v hv
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hv ⊢
    have hpart : (Finset.univ.filter fun i => v i = true).card +
        (Finset.univ.filter fun i => ¬ v i = true).card = 2 * r := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (v · = true)
    have hfilt : (Finset.univ.filter fun i => !v i = true) =
        Finset.univ.filter fun i => ¬ v i = true := by
      ext i
      cases v i <;> simp
    rw [hfilt]
    omega
  have hfail : ((iid q (2 * r)).toOuterMeasure Eᶜ).toReal ≤ (4 * δ * (1 - δ)) ^ r := by
    refine (toOuterMeasure_toReal_mono _ hsub).trans ?_
    have hmap := iid_card_ge_le hqnot hδ r
    rwa [iid_map, PMF.toOuterMeasure_map_apply] at hmap
  have hacc : Cslib.DistributionTesting.acceptProb (majorityRule T r) p =
      ((iid q (2 * r)).toOuterMeasure E).toReal := by
    rw [Cslib.DistributionTesting.acceptProb_eq, iid_bind_majorityRule,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2
    ext v
    simp [E]
  linarith [toOuterMeasure_toReal_add_compl (iid q (2 * r)) E]

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: a 1-sample zero-round verifier testing `{PMF.pure false}` on `Bool`. -/
private example :
    ∃ V : DistVerifier.{0, 0} Bool [],
      V.samples = 1 ∧ IsDistIP V {PMF.pure false} (1 / 2) 1 (1 / 2) := by
  let V : DistVerifier.{0, 0} Bool [] :=
    ⟨1, Unit, PMF.pure (), fun _ _ => (), fun x _ _ => !(x 0)⟩
  have hacc (p : PMF Bool) : V.acceptProb p () = (p false).toReal := by
    rw [V.acceptProb_eq_bind]
    simp [V, iid, PMF.bind_apply]
  refine ⟨V, rfl, fun p hp => ⟨(), ?_⟩, fun p hfar _ => ?_⟩
  · rcases Set.mem_singleton_iff.mp hp with rfl
    rw [hacc]
    simp
  · have hdist : 1 / 2 ≤ dist p (PMF.pure false) := hfar (PMF.pure false) rfl
    have hd : dist p (PMF.pure false) = 1 - (p false).toReal := by
      simp only [dist_eq, Fintype.sum_bool, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, sub_zero, ENNReal.toReal_one, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonpos (sub_nonpos.mpr (toReal_apply_le_one p false))]
      linarith [toReal_true_add_toReal_false p]
    linarith [hacc p]

/-- Boundary witness: `HasCommBound` holds for `[.verifier Bool, .prover Bool]` at `2` bits and
fails for the infinite message space `[.prover ℕ]` at every bit bound (no `Nat.card ℕ = 0` junk). -/
private example :
    HasCommBound [.verifier Bool, .prover Bool] 2 ∧
      ∀ c : ℕ, ¬ HasCommBound [.prover ℕ] c := by
  refine ⟨?_, fun c h => ?_⟩
  · exact ((hasCommBound_nil.cons (c₁ := 1) inferInstance (by simp)).cons
      (c₁ := 1) inferInstance (by simp)).mono (by omega)
  · have hfin : Finite (ℕ × Unit) := h.finite
    have : Finite ℕ := Finite.of_injective (·, ()) (fun _ _ heq => (Prod.mk.inj heq).1)
    exact not_finite ℕ

/-- Boundary witness for `FarFrom` and `NearTo`: on `Bool`, `PMF.pure true` is `1`-far from and
not `(1 / 2)`-near to `{PMF.pure false}`, whereas a fair coin is `(1 / 2)`-near. -/
private example :
    ∃ fair : PMF Bool,
      FarFrom (PMF.pure true) {PMF.pure false} 1 ∧
        ¬ NearTo (PMF.pure true) {PMF.pure false} (1 / 2) ∧
        NearTo fair {PMF.pure false} (1 / 2) := by
  let fair : PMF Bool :=
    PMF.ofFintype (fun _ => (1 / 2 : ENNReal)) <| by
      rw [Fintype.sum_bool]
      exact ENNReal.add_halves 1
  have hfar : FarFrom (PMF.pure true) {PMF.pure false} 1 := fun q hq => by
    rcases Set.mem_singleton_iff.mp hq with rfl
    simp [dist_eq]
  refine ⟨fair, hfar, hfar.not_nearTo (by norm_num), ⟨PMF.pure false, rfl, ?_⟩⟩
  simp [fair, dist_eq]
  norm_num

end Cslib.DistributionTesting.Interactive
