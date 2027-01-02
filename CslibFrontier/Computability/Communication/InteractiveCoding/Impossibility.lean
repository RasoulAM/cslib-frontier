/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.InteractiveCoding.Model
import CslibFrontier.Foundations.Data.Fin.Prefix
import Mathlib.Algebra.BigOperators.Fin

/-!
# Robustness forces fixed schedules and the sharp 1/4 nonadaptive impossibility bound

This module formalizes Section 6 of Braverman and Rao [BravermanRao2014, Claims 9 and 10] directly
and the deterministic zero-error specialization of Section 2.3 of Gelles [Gelles2017,
Definition 2.3, Lemma 2.11, Theorem 2.12] (the randomized plain-model `> 1/2` bound of
[Gelles2017, Theorem 2.12] remains open).

First, we model adaptive interactive protocols (`AdaptiveProtocol`) where each party locally chooses
`TurnAction` (`speak`, `listen`, or `halt`) from their private input and received symbols. A
protocol is *robust* (`IsRobust`) if the parties' actions remain compatible under every input pair
and causal `StreamChannel`. Mixing received histories proves turn-action invariance
(`robust_actions_invariant`), fixed termination length (`robust_haltsAt_of_exists`), and lossless
compilation into a fixed-schedule `NoisyProtocol` (`toNoisyProtocol_run_eq`).

Second, we prove the sharp nonadaptive impossibility bound: if `f` depends on both inputs, no
`R`-round `NoisyProtocol` over any alphabet `σ` tolerates `(R + 2) / 4` corruptions
(`not_resilientTo_of_depends_both`), giving tight `1/4` impossibility for Boolean XOR
(`not_resilientTo_quarter_xor`) and input exchange (`not_resilientTo_quarter_id`).

## Main definitions

* `Cslib.Communication.InteractiveCoding.TurnAction`, `.dual`, `.Compatible`: round actions.
* `Cslib.Communication.InteractiveCoding.StreamChannel`, `.id`, `.ofCausal`: unbounded channels.
* `Cslib.Communication.InteractiveCoding.AdaptiveState`, `AdaptiveProtocol`, `.runPrefix`,
  `.IsRobust`, `.HaltsAtOn`, `.toNoisyProtocol`: adaptive protocols and fixed-schedule reduction.

## Main results

* `Cslib.Communication.InteractiveCoding.AdaptiveProtocol.robust_actions_invariant`,
  `.robust_haltsAt_of_exists`, `.toNoisyProtocol_run_eq`: robust deterministic adaptive protocols
  have fixed length and speaker schedules ([BravermanRao2014, Claim 9]; deterministic
  specialization of [Gelles2017, Lemma 2.11]).
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.not_resilientTo_of_card_alice_le`,
  `.not_resilientTo_of_depends_both`: sharp `(R + 2) / 4` nonadaptive impossibility.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.not_resilientTo_quarter_xor`,
  `.not_resilientTo_quarter_id`: tight `1/4` deterministic impossibility for XOR
  [BravermanRao2014, Claim 10] and input exchange (deterministic zero-error specialization of
  [Gelles2017, Theorem 2.12]; randomized plain-model `> 1/2` bound remains open).
* `Cslib.Communication.InteractiveCoding.AdaptiveProtocol.exists_withinBudget_ne_of_isRobust`:
  tight `1/4` impossibility for robust deterministic adaptive protocols
  ([BravermanRao2014, Claims 9-10]; deterministic zero-error specialization of
  [Gelles2017, Lemma 2.11 and Theorem 2.12]).

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 6, Claims 9 and 10 (pp. 9-10).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.3
  (*Upper bounds on the maximal noise*, v1.3, p. 20: Definition 2.3, Lemma 2.11, Theorem 2.12;
  formalized here in the deterministic zero-error specialization).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset

/-! ### Adaptive protocols and Braverman-Rao Claim 9 -/

/-- Local turn action in an adaptive protocol [BravermanRao2014, Sec. 6; Gelles2017, Def. 2.3]. -/
inductive TurnAction where
  /-- Transmit a symbol over the channel in this round. -/
  | speak
  /-- Listen for a symbol from the other party in this round. -/
  | listen
  /-- Terminate the protocol and output a local value. -/
  | halt
  deriving DecidableEq, Repr

namespace TurnAction

/-- The unique compatible partner action: `speak ↔ listen` and `halt ↔ halt`. -/
def dual : TurnAction → TurnAction
  | .speak => .listen
  | .listen => .speak
  | .halt => .halt

/-- The dual of `speak` is `listen`. -/
@[simp, scoped grind =]
theorem dual_speak : dual .speak = .listen := by rfl

/-- The dual of `listen` is `speak`. -/
@[simp, scoped grind =]
theorem dual_listen : dual .listen = .speak := by rfl

/-- The dual of `halt` is `halt`. -/
@[simp, scoped grind =]
theorem dual_halt : dual .halt = .halt := by rfl

/-- `dual` is an involution. -/
@[simp, scoped grind =]
theorem dual_dual (a : TurnAction) : a.dual.dual = a := by
  cases a <;> rfl

/-- Two local turn actions are compatible when one speaks and the other listens, or both halt. -/
@[expose] def Compatible (a b : TurnAction) : Prop :=
  b = a.dual

/-- Compatibility is symmetric. -/
theorem Compatible.symm {a b : TurnAction} (h : Compatible a b) : Compatible b a := by
  rw [Compatible, h, dual_dual]

/-- Two actions compatible with the same partner action must be equal. -/
theorem eq_of_compatible_right {a₁ a₂ b : TurnAction}
    (h₁ : Compatible a₁ b) (h₂ : Compatible a₂ b) : a₁ = a₂ := by
  rw [← dual_dual a₁, ← dual_dual a₂, ← h₁, ← h₂]

end TurnAction

/-- An unbounded causal channel mapping previously sent symbols and current symbol to output. -/
@[ext]
structure StreamChannel (σ : Type*) where
  /-- Symbol delivered given previously sent symbols and the current symbol. -/
  corrupt : List σ → σ → σ

namespace StreamChannel

/-- The noiseless identity stream channel. -/
def id {σ : Type*} : StreamChannel σ where
  corrupt _ s := s

/-- Lift a finite-horizon `CausalChannel σ R` to a `StreamChannel σ` (identity after round `R`). -/
def ofCausal {σ : Type*} {R : ℕ} (ch : CausalChannel σ R) : StreamChannel σ where
  corrupt prev s :=
    if h : prev.length < R then
      ch.corrupt ⟨prev.length, h⟩ fun i => if hi : i.val < prev.length then prev[i.val] else s
    else s

/-- The identity stream channel leaves every symbol unchanged. -/
@[simp, scoped grind =]
theorem id_corrupt {σ : Type*} (prev : List σ) (s : σ) :
    (id : StreamChannel σ).corrupt prev s = s := by rfl

/-- Explicit formula for `(ofCausal ch).corrupt`. -/
@[scoped grind =]
theorem ofCausal_corrupt {σ : Type*} {R : ℕ} (ch : CausalChannel σ R) (prev : List σ) (s : σ) :
    (ofCausal ch).corrupt prev s =
      if h : prev.length < R then
        ch.corrupt ⟨prev.length, h⟩ fun i =>
          if hi : i.val < prev.length then prev[i.val] else s
      else s := by rfl

/-- From round `R` onward, `ofCausal ch` passes symbols through unchanged. -/
@[simp, scoped grind =]
theorem ofCausal_corrupt_of_ge {σ : Type*} {R : ℕ} (ch : CausalChannel σ R)
    {prev : List σ} (h : R ≤ prev.length) (s : σ) :
    (ofCausal ch).corrupt prev s = s := by
  rw [ofCausal_corrupt, dite_eq_right (Nat.not_lt.mpr h)]

/-- Lifting `CausalChannel.id` yields the identity stream channel. -/
@[simp, scoped grind =]
theorem ofCausal_id {σ : Type*} {R : ℕ} :
    ofCausal (CausalChannel.id : CausalChannel σ R) = id := by
  ext prev s
  rw [ofCausal_corrupt, id_corrupt]
  split_ifs with h
  · simp
  · rfl

/-- On a prefix `List.ofFn f` of length `k < R`, `ofCausal ch` evaluates `ch.corrupt` on
`Fin.snoc f s`. -/
@[simp, scoped grind =]
theorem ofCausal_corrupt_ofFn {σ : Type*} {R : ℕ} (ch : CausalChannel σ R)
    {k : ℕ} (hk : k < R) (f : Fin k → σ) (s : σ) :
    (ofCausal ch).corrupt (List.ofFn f) s = ch.corrupt ⟨k, hk⟩ (Fin.snoc f s) := by
  have haux : ∀ (l : List σ) (hl : l.length = k),
      (∀ i : Fin k, l[i.val]'(hl.symm ▸ i.isLt) = f i) →
      (ofCausal ch).corrupt l s = ch.corrupt ⟨k, hk⟩ (Fin.snoc f s) := by
    rintro l rfl hf
    rw [ofCausal_corrupt, dite_eq_left hk]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc, j.isLt, hf j]
  exact haux (List.ofFn f) List.length_ofFn fun _ => by simp

end StreamChannel

/-- Execution state of an adaptive interactive protocol after `t` rounds. -/
@[ext]
structure AdaptiveState (σ : Type*) where
  /-- Sequence of symbols transmitted so far. -/
  sent : List σ
  /-- Sequence of symbols received by Alice so far. -/
  aliceRecv : List σ
  /-- Sequence of symbols received by Bob so far. -/
  bobRecv : List σ

/-- A general deterministic adaptive interactive protocol choosing `TurnAction` locally at each
round [BravermanRao2014, Section 6; Gelles2017, Definition 2.3]. -/
structure AdaptiveProtocol (X Y σ Z : Type*) where
  /-- Alice's local turn action at round `t` given `x` and symbols received so far. -/
  aliceAction : ℕ → X → List σ → TurnAction
  /-- Bob's local turn action at round `t` given `y` and symbols received so far. -/
  bobAction : ℕ → Y → List σ → TurnAction
  /-- Symbol transmitted by Alice when speaking at round `t`. -/
  aliceSend : ℕ → X → List σ → σ
  /-- Symbol transmitted by Bob when speaking at round `t`. -/
  bobSend : ℕ → Y → List σ → σ
  /-- Alice's local output upon halting. -/
  aliceOutput : X → List σ → Z
  /-- Bob's local output upon halting. -/
  bobOutput : Y → List σ → Z

namespace AdaptiveProtocol

variable {X Y σ Z : Type*}

/-- Execute an adaptive protocol for `t` rounds over stream channel `ch` on inputs `(x, y)`. -/
def runPrefix (G : AdaptiveProtocol X Y σ Z) (ch : StreamChannel σ) (x : X) (y : Y) :
    ℕ → AdaptiveState σ
  | 0 => ⟨[], [], []⟩
  | t + 1 =>
    let st := G.runPrefix ch x y t
    match G.aliceAction t x st.aliceRecv, G.bobAction t y st.bobRecv with
    | .speak, .listen =>
      let s := G.aliceSend t x st.aliceRecv
      let r := ch.corrupt st.sent s
      ⟨st.sent ++ [s], st.aliceRecv, st.bobRecv ++ [r]⟩
    | .listen, .speak =>
      let s := G.bobSend t y st.bobRecv
      let r := ch.corrupt st.sent s
      ⟨st.sent ++ [s], st.aliceRecv ++ [r], st.bobRecv⟩
    | _, _ => st

/-- At round `0`, all transcripts and received histories are empty. -/
@[simp, scoped grind =]
theorem runPrefix_zero (G : AdaptiveProtocol X Y σ Z) (ch : StreamChannel σ) (x : X) (y : Y) :
    G.runPrefix ch x y 0 = ⟨[], [], []⟩ := by rfl

/-- One-step recurrence for `AdaptiveProtocol.runPrefix`. -/
@[scoped grind =]
theorem runPrefix_succ (G : AdaptiveProtocol X Y σ Z) (ch : StreamChannel σ) (x : X) (y : Y)
    (t : ℕ) :
    G.runPrefix ch x y (t + 1) =
      let st := G.runPrefix ch x y t
      match G.aliceAction t x st.aliceRecv, G.bobAction t y st.bobRecv with
      | .speak, .listen =>
        let s := G.aliceSend t x st.aliceRecv
        ⟨st.sent ++ [s], st.aliceRecv, st.bobRecv ++ [ch.corrupt st.sent s]⟩
      | .listen, .speak =>
        let s := G.bobSend t y st.bobRecv
        ⟨st.sent ++ [s], st.aliceRecv ++ [ch.corrupt st.sent s], st.bobRecv⟩
      | _, _ => st := by rfl

/-- `G` is *robust* if Alice's and Bob's local actions stay compatible prior to halting under every
input pair and causal channel [BravermanRao2014, Section 6; Gelles2017, Definition 2.3]. -/
@[expose] def IsRobust (G : AdaptiveProtocol X Y σ Z) : Prop :=
  ∀ (x : X) (y : Y) (ch : StreamChannel σ) (t : ℕ),
    (∀ s < t, G.aliceAction s x (G.runPrefix ch x y s).aliceRecv ≠ .halt) →
      TurnAction.Compatible
        (G.aliceAction t x (G.runPrefix ch x y t).aliceRecv)
        (G.bobAction t y (G.runPrefix ch x y t).bobRecv)

/-- Execution `(ch, x, y)` of `G` halts at exact round `R`. -/
@[expose] def HaltsAtOn (G : AdaptiveProtocol X Y σ Z) (ch : StreamChannel σ)
    (x : X) (y : Y) (R : ℕ) : Prop :=
  (∀ s < R, G.aliceAction s x (G.runPrefix ch x y s).aliceRecv ≠ .halt) ∧
    G.aliceAction R x (G.runPrefix ch x y R).aliceRecv = .halt

private def countAct (act : ℕ → TurnAction) (a : TurnAction) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countAct act a k + if act k = a then 1 else 0

private theorem runPrefix_lengths_of_schedule (G : AdaptiveProtocol X Y σ Z) (ch : StreamChannel σ)
    (x : X) (y : Y) (act : ℕ → TurnAction) (k : ℕ)
    (hact : ∀ s < k,
      G.aliceAction s x (G.runPrefix ch x y s).aliceRecv = act s ∧
      G.bobAction s y (G.runPrefix ch x y s).bobRecv = (act s).dual ∧
      act s ≠ .halt) :
    (G.runPrefix ch x y k).sent.length = k ∧
      (G.runPrefix ch x y k).aliceRecv.length = countAct act .listen k ∧
      (G.runPrefix ch x y k).bobRecv.length = countAct act .speak k := by
  induction k with
  | zero => simp [countAct]
  | succ k ih =>
    obtain ⟨hs, ha, hb⟩ := ih fun s hsk => hact s (Nat.lt_succ_of_lt hsk)
    obtain ⟨hA, hB, hne⟩ := hact k (Nat.lt_succ_self k)
    simp only [runPrefix_succ, hA, hB, countAct]
    cases h : act k with
    | halt => exact (hne h).elim
    | speak | listen => simp [TurnAction.dual, hs, ha, hb]

private theorem mix_runPrefix_eq (G : AdaptiveProtocol X Y σ Z) (act : ℕ → TurnAction)
    (x₁ : X) (y₂ : Y) (u₁ v₂ : List σ) (t : ℕ)
    (hu₁ : u₁.length = countAct act .listen t) (hv₂ : v₂.length = countAct act .speak t)
    (hinv : ∀ (ch : StreamChannel σ) (s : ℕ), s < t →
      G.aliceAction s x₁ (G.runPrefix ch x₁ y₂ s).aliceRecv = act s ∧
      G.bobAction s y₂ (G.runPrefix ch x₁ y₂ s).bobRecv = (act s).dual ∧
      act s ≠ .halt) :
    ∃ chMix : StreamChannel σ,
      (G.runPrefix chMix x₁ y₂ t).aliceRecv = u₁ ∧ (G.runPrefix chMix x₁ y₂ t).bobRecv = v₂ := by
  let chMix : StreamChannel σ :=
    { corrupt := fun sent s =>
        let k := sent.length
        if k < t then
          if act k = .listen then
            if hidx : countAct act .listen k < u₁.length then u₁[countAct act .listen k] else s
          else if hidx : countAct act .speak k < v₂.length then v₂[countAct act .speak k] else s
        else s }
  refine ⟨chMix, ?_⟩
  have hmono (a : TurnAction) : Monotone (countAct act a) :=
    monotone_nat_of_le_succ fun k => Nat.le_add_right _ _
  suffices h : ∀ k ≤ t,
      (G.runPrefix chMix x₁ y₂ k).sent.length = k ∧
        (G.runPrefix chMix x₁ y₂ k).aliceRecv = u₁.take (countAct act .listen k) ∧
        (G.runPrefix chMix x₁ y₂ k).bobRecv = v₂.take (countAct act .speak k) by
    obtain ⟨_, hA, hB⟩ := h t le_rfl
    exact ⟨by rwa [← hu₁, List.take_length] at hA, by rwa [← hv₂, List.take_length] at hB⟩
  intro k hk
  induction k with
  | zero => simp [countAct]
  | succ k ih =>
    have hkt : k < t := hk
    obtain ⟨hs, hA, hB⟩ := ih (Nat.le_of_lt hk)
    obtain ⟨hActA, hActB, hne⟩ := hinv chMix k hk
    simp only [runPrefix_succ, hActA, hActB]
    cases h : act k with
    | halt => exact (hne h).elim
    | speak =>
      have hlt : countAct act .speak k < v₂.length :=
        Nat.lt_of_lt_of_le (by simp [countAct, h]) (hv₂ ▸ hmono .speak hk)
      simp only [TurnAction.dual, chMix, hs, hkt, h, hlt, reduceCtorEq, ↓reduceIte, ↓reduceDIte,
        countAct, add_zero, List.length_append, List.length_singleton, hA, hB,
        List.take_succ_eq_append_getElem hlt, and_self]
    | listen =>
      have hlt : countAct act .listen k < u₁.length :=
        Nat.lt_of_lt_of_le (by simp [countAct, h]) (hu₁ ▸ hmono .listen hk)
      simp only [TurnAction.dual, chMix, hs, hkt, h, hlt, reduceCtorEq, ↓reduceIte, ↓reduceDIte,
        countAct, add_zero, List.length_append, List.length_singleton, hA, hB,
        List.take_succ_eq_append_getElem hlt, and_self]

/-- **Turn-action invariance for robust protocols** ([BravermanRao2014, Claim 9]; deterministic
specialization of [Gelles2017, Lemma 2.11]): prior to halting, every execution takes the same
Alice and Bob actions at round `t`. -/
theorem robust_actions_invariant {G : AdaptiveProtocol X Y σ Z} (hRob : G.IsRobust) :
    ∀ (t : ℕ) (x₁ x₂ : X) (y₁ y₂ : Y) (ch₁ ch₂ : StreamChannel σ),
      (∀ s < t, G.aliceAction s x₁ (G.runPrefix ch₁ x₁ y₁ s).aliceRecv ≠ .halt) →
        G.aliceAction t x₁ (G.runPrefix ch₁ x₁ y₁ t).aliceRecv =
            G.aliceAction t x₂ (G.runPrefix ch₂ x₂ y₂ t).aliceRecv ∧
          G.bobAction t y₁ (G.runPrefix ch₁ x₁ y₁ t).bobRecv =
            G.bobAction t y₂ (G.runPrefix ch₂ x₂ y₂ t).bobRecv := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro x₁ x₂ y₁ y₂ ch₁ ch₂ hnohalt
    let act : ℕ → TurnAction := fun s => G.aliceAction s x₁ (G.runPrefix ch₁ x₁ y₁ s).aliceRecv
    have hinv : ∀ (x : X) (y : Y) (ch : StreamChannel σ) (s : ℕ), s < t →
        G.aliceAction s x (G.runPrefix ch x y s).aliceRecv = act s ∧
        G.bobAction s y (G.runPrefix ch x y s).bobRecv = (act s).dual ∧
        act s ≠ .halt := fun x y ch s hs => by
      have hsub := fun s' hs' => hnohalt s' (lt_trans hs' hs)
      obtain ⟨hA, hB⟩ := ih s hs x₁ x y₁ y ch₁ ch hsub
      exact ⟨hA.symm, hB.symm.trans (hRob x₁ y₁ ch₁ s hsub), hnohalt s hs⟩
    have hlen₁ := runPrefix_lengths_of_schedule G ch₁ x₁ y₁ act t (hinv x₁ y₁ ch₁)
    have hlen₂ := runPrefix_lengths_of_schedule G ch₂ x₂ y₂ act t (hinv x₂ y₂ ch₂)
    obtain ⟨chMix, hmixA, hmixB⟩ := mix_runPrefix_eq G act x₁ y₂
      (G.runPrefix ch₁ x₁ y₁ t).aliceRecv (G.runPrefix ch₂ x₂ y₂ t).bobRecv t
      hlen₁.2.1 hlen₂.2.2 (hinv x₁ y₂)
    have hcompMix : TurnAction.Compatible
        (G.aliceAction t x₁ (G.runPrefix ch₁ x₁ y₁ t).aliceRecv)
        (G.bobAction t y₂ (G.runPrefix ch₂ x₂ y₂ t).bobRecv) := by
      have hc := hRob x₁ y₂ chMix t fun s hs =>
        (hinv x₁ y₂ chMix s hs).1.symm ▸ (hinv x₁ y₂ chMix s hs).2.2
      rwa [hmixA, hmixB] at hc
    have hcomp₂ := hRob x₂ y₂ ch₂ t fun s hs =>
      (hinv x₂ y₂ ch₂ s hs).1.symm ▸ (hinv x₂ y₂ ch₂ s hs).2.2
    have hcomp₁ := hRob x₁ y₁ ch₁ t hnohalt
    have hAeq := TurnAction.eq_of_compatible_right hcompMix hcomp₂
    exact ⟨hAeq, hcomp₁.trans (hAeq ▸ Eq.symm hcomp₂)⟩

/-- **Fixed termination length** [BravermanRao2014, Claim 9]: a robust adaptive protocol halting at
round `R` on some execution halts at round `R` on every execution. -/
theorem robust_haltsAt_of_exists {G : AdaptiveProtocol X Y σ Z} (hRob : G.IsRobust)
    {ch₀ : StreamChannel σ} {x₀ : X} {y₀ : Y} {R : ℕ}
    (hHalt : G.HaltsAtOn ch₀ x₀ y₀ R) (ch : StreamChannel σ) (x : X) (y : Y) :
    G.HaltsAtOn ch x y R :=
  ⟨fun s hs => (robust_actions_invariant hRob s x₀ x y₀ y ch₀ ch
      (fun s' hs' => hHalt.1 s' (lt_trans hs' hs))).1 ▸ hHalt.1 s hs,
    (robust_actions_invariant hRob R x₀ x y₀ y ch₀ ch hHalt.1).1 ▸ hHalt.2⟩

private def viewToList {R : ℕ} (speaker : Fin R → Bool) (fromSpeaker : Bool) (k : ℕ) (hk : k ≤ R)
    (view : {j : Fin R // j.val < k ∧ speaker j = fromSpeaker} → σ) : List σ :=
  (List.finRange k).filterMap fun j =>
    let jf : Fin R := Fin.castLE hk j
    if hsp : speaker jf = fromSpeaker then some (view ⟨jf, j.isLt, hsp⟩) else none

private theorem viewToList_zero {R : ℕ} (speaker : Fin R → Bool) (fromSpeaker : Bool)
    (view : {j : Fin R // j.val < 0 ∧ speaker j = fromSpeaker} → σ) :
    viewToList speaker fromSpeaker 0 (Nat.zero_le R) view = [] := by
  rfl

private theorem viewToList_succ {R : ℕ} (speaker : Fin R → Bool) (fromSpeaker : Bool)
    {k : ℕ} (hk : k + 1 ≤ R)
    (view : {j : Fin R // j.val < k + 1 ∧ speaker j = fromSpeaker} → σ) :
    viewToList speaker fromSpeaker (k + 1) hk view =
      viewToList speaker fromSpeaker k (Nat.le_of_succ_le hk)
          (fun j => view ⟨j.val, Nat.lt_succ_of_lt j.property.1, j.property.2⟩) ++
        if hsp : speaker ⟨k, hk⟩ = fromSpeaker then
          [view ⟨⟨k, hk⟩, Nat.lt_succ_self k, hsp⟩]
        else [] := by
  have hrange : List.finRange (k + 1) =
      (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
      List.getElem_map]
    split_ifs with hik
    · exact Fin.ext rfl
    · have hi' : i = k := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hik) (by simpa using hi₁)
      subst hi'
      exact Fin.ext (by simp)
  simp only [viewToList, hrange, List.filterMap_append, List.filterMap_map]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil]
  by_cases hsp : speaker ⟨k, hk⟩ = fromSpeaker
  · rw [dite_eq_left (by exact hsp), dite_eq_left hsp]
    rfl
  · rw [dite_eq_right (by exact hsp), dite_eq_right hsp]

/-- Compile a robust adaptive protocol into a fixed-schedule `NoisyProtocol`
[BravermanRao2014, Claim 9]. -/
def toNoisyProtocol (G : AdaptiveProtocol X Y σ Z) (ch₀ : StreamChannel σ) (x₀ : X) (y₀ : Y)
    (R : ℕ) : NoisyProtocol X Y σ Z R :=
  let speaker : Fin R → Bool := fun t =>
    decide (G.aliceAction t.val x₀ (G.runPrefix ch₀ x₀ y₀ t.val).aliceRecv = .speak)
  { speaker := speaker
    aliceSend := fun t x view =>
      G.aliceSend t.val x
        (viewToList speaker false t.val t.isLt.le fun j => view ⟨j.val, j.property⟩)
    bobSend := fun t y view =>
      G.bobSend t.val y (viewToList speaker true t.val t.isLt.le fun j => view ⟨j.val, j.property⟩)
    aliceOutput := fun x view =>
      G.aliceOutput x (viewToList speaker false R le_rfl fun j => view ⟨j.val, j.property.2⟩)
    bobOutput := fun y view =>
      G.bobOutput y (viewToList speaker true R le_rfl fun j => view ⟨j.val, j.property.2⟩) }

/-- The fixed speaker schedule of `G.toNoisyProtocol ch₀ x₀ y₀ R` matches Alice's `.speak`
rounds along the reference execution `(ch₀, x₀, y₀)`. -/
@[simp, scoped grind =]
theorem toNoisyProtocol_speaker (G : AdaptiveProtocol X Y σ Z) (ch₀ : StreamChannel σ)
    (x₀ : X) (y₀ : Y) (R : ℕ) (t : Fin R) :
    (G.toNoisyProtocol ch₀ x₀ y₀ R).speaker t =
      decide (G.aliceAction t.val x₀ (G.runPrefix ch₀ x₀ y₀ t.val).aliceRecv = .speak) := by rfl

/-- **Equivalence with fixed-schedule `NoisyProtocol`** [BravermanRao2014, Claim 9]: running
`G.toNoisyProtocol ch₀ x₀ y₀ R` over `ch` matches running `G` for `R` rounds over
`StreamChannel.ofCausal ch`. -/
theorem toNoisyProtocol_run_eq {G : AdaptiveProtocol X Y σ Z} (hRob : G.IsRobust)
    {ch₀ : StreamChannel σ} {x₀ : X} {y₀ : Y} {R : ℕ} (hHalt : G.HaltsAtOn ch₀ x₀ y₀ R)
    (ch : CausalChannel σ R) (x : X) (y : Y) :
    let P := G.toNoisyProtocol ch₀ x₀ y₀ R
    let st := G.runPrefix (StreamChannel.ofCausal ch) x y R
    st.sent = List.ofFn (P.run ch x y).sent ∧
      (P.run ch x y).aliceOut = G.aliceOutput x st.aliceRecv ∧
      (P.run ch x y).bobOut = G.bobOutput y st.bobRecv := by
  intro P st
  let sch := StreamChannel.ofCausal ch
  suffices h : ∀ (k : ℕ) (hk : k ≤ R),
      (G.runPrefix sch x y k).sent = List.ofFn ((P.run ch x y).sent ∘ Fin.castLE hk) ∧
        (G.runPrefix sch x y k).aliceRecv =
          viewToList P.speaker false k hk (fun j => (P.run ch x y).received j.val) ∧
        (G.runPrefix sch x y k).bobRecv =
          viewToList P.speaker true k hk (fun j => (P.run ch x y).received j.val) by
    obtain ⟨hs, hA, hB⟩ := h R le_rfl
    exact ⟨by simpa [Function.comp_def] using hs,
      (NoisyProtocol.run_aliceOut P ch x y).trans (congrArg (G.aliceOutput x) hA.symm),
      (NoisyProtocol.run_bobOut P ch x y).trans (congrArg (G.bobOutput y) hB.symm)⟩
  intro k hk
  induction k with
  | zero => simp [viewToList_zero]
  | succ k ih =>
    obtain ⟨hs, hA, hB⟩ := ih (Nat.le_of_succ_le hk)
    let t : Fin R := ⟨k, hk⟩
    have hnohalt := fun s hs' => hHalt.1 s (lt_trans hs' hk)
    obtain ⟨hAeq, hBeq⟩ := robust_actions_invariant hRob k x₀ x y₀ y ch₀ sch hnohalt
    have hsent_eq : (P.run ch x y).sent t =
        if P.speaker t then G.aliceSend k x (G.runPrefix sch x y k).aliceRecv
        else G.bobSend k y (G.runPrefix sch x y k).bobRecv := by
      rw [NoisyProtocol.run_sent_apply, hA, hB]
      split_ifs <;> rfl
    have hcor_eq : sch.corrupt (G.runPrefix sch x y k).sent ((P.run ch x y).sent t) =
        (P.run ch x y).received t := by
      rw [hs, StreamChannel.ofCausal_corrupt_ofFn ch hk, NoisyProtocol.run_received_apply]
      congr 1
      funext i
      induction i using Fin.lastCases with
      | last => exact (Fin.snoc_last _ _).trans (congrArg (P.run ch x y).sent (Fin.ext rfl))
      | cast j => simp [Fin.snoc_castSucc]
    have hlist_snoc : List.ofFn ((P.run ch x y).sent ∘ Fin.castLE (Nat.le_of_succ_le hk)) ++
        [(P.run ch x y).sent t] = List.ofFn ((P.run ch x y).sent ∘ Fin.castLE hk) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
      split_ifs with hik
      · rfl
      · have hi' : i = k := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hik) (by simpa using hi₂)
        simp [hi', t]
    simp only [runPrefix_succ, ← hAeq, ← hBeq]
    rw [hRob x₀ y₀ ch₀ k hnohalt]
    cases hact : G.aliceAction k x₀ (G.runPrefix ch₀ x₀ y₀ k).aliceRecv with
    | halt => exact (hHalt.1 k hk hact).elim
    | speak =>
      have hsp : P.speaker t = true := by simp [P, toNoisyProtocol_speaker, hact, t]
      rw [hsp, ite_eq_left rfl] at hsent_eq
      simp only [TurnAction.dual]
      rw [← hsent_eq, hcor_eq, hs, hlist_snoc, viewToList_succ, viewToList_succ, hA, hB]
      simp [hsp, t]
    | listen =>
      have hsp : P.speaker t = false := by simp [P, toNoisyProtocol_speaker, hact, t]
      rw [hsp, ite_eq_right Bool.false_ne_true] at hsent_eq
      simp only [TurnAction.dual]
      rw [← hsent_eq, hcor_eq, hs, hlist_snoc, viewToList_succ, viewToList_succ, hA, hB]
      simp [hsp, t]

end AdaptiveProtocol

/-! ### Sharp 1/4 deterministic impossibility (Braverman-Rao Claim 10; Gelles Thm. 2.12 det.) -/

namespace NoisyProtocol

private theorem hammingDist_snoc {σ : Type*} [DecidableEq σ] {k : ℕ}
    (u v : Fin k → σ) (a b : σ) :
    hammingDist (Fin.snoc u a : Fin (k + 1) → σ) (Fin.snoc v b : Fin (k + 1) → σ) =
      hammingDist u v + if a ≠ b then 1 else 0 := by
  simp only [hammingDist, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private structure HybridState (σ : Type*) (k : ℕ) where
  sent₀ : Fin k → σ
  sent₁ : Fin k → σ
  recv : Fin k → σ
  err₀ : ℕ
  err₁ : ℕ

private def hybridPrefix {X Y σ Z : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol X Y σ Z R) (x₀ x₁ : X) (y : Y) :
    (k : ℕ) → k ≤ R → HybridState σ k
  | 0, _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0, 0, 0⟩
  | k + 1, hk =>
    let st := hybridPrefix P x₀ x₁ y k (Nat.le_of_succ_le hk)
    let t : Fin R := ⟨k, hk⟩
    let s₀ : σ :=
      if P.speaker t then P.aliceSend t x₀ fun j => st.recv ⟨j.val.val, j.property.1⟩
      else P.bobSend t y fun j => st.recv ⟨j.val.val, j.property.1⟩
    let s₁ : σ :=
      if P.speaker t then P.aliceSend t x₁ fun j => st.recv ⟨j.val.val, j.property.1⟩
      else P.bobSend t y fun j => st.recv ⟨j.val.val, j.property.1⟩
    let r : σ :=
      if P.speaker t then
        if s₀ = s₁ then s₀ else if st.err₀ ≤ st.err₁ then s₁ else s₀
      else s₀
    { sent₀ := Fin.snoc st.sent₀ s₀
      sent₁ := Fin.snoc st.sent₁ s₁
      recv := Fin.snoc st.recv r
      err₀ := st.err₀ + if s₀ ≠ r then 1 else 0
      err₁ := st.err₁ + if s₁ ≠ r then 1 else 0 }

private theorem hybridPrefix_invariants {X Y σ Z : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol X Y σ Z R) (x₀ x₁ : X) (y : Y) (k : ℕ) (hk : k ≤ R) :
    let st := hybridPrefix P x₀ x₁ y k hk
    hammingDist st.sent₀ st.recv = st.err₀ ∧
      hammingDist st.sent₁ st.recv = st.err₁ ∧
      st.err₀ + st.err₁ ≤ #{t : Fin R | t.val < k ∧ P.speaker t = true} ∧
      st.err₀ ≤ st.err₁ + 1 ∧ st.err₁ ≤ st.err₀ + 1 := by
  induction k with
  | zero => simp [hybridPrefix]
  | succ k ih =>
    obtain ⟨hd₀, hd₁, hsum, hbal₀, hbal₁⟩ := ih (Nat.le_of_succ_le hk)
    let t : Fin R := ⟨k, hk⟩
    have hcard : #{j : Fin R | j.val < k + 1 ∧ P.speaker j = true} =
        #{j : Fin R | j.val < k ∧ P.speaker j = true} + if P.speaker t = true then 1 else 0 := by
      have hfilt (m : ℕ) : (univ.filter fun j : Fin R => j.val < m ∧ P.speaker j = true) =
          (univ.filter fun j : Fin R => P.speaker j = true).filter fun j => j.val < m := by
        ext j
        simp [and_comm]
      rw [hfilt (k + 1), hfilt k, Fin.card_filter_val_lt_succ hk]
      simp [t]
    simp only [hybridPrefix, hammingDist_snoc, hcard]
    refine ⟨by rw [hd₀], by rw [hd₁], ?_⟩
    cases hsp : P.speaker t
    · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
      exact ⟨hsum, hbal₀, hbal₁⟩
    · simp only [↓reduceIte]
      split_ifs <;> simp_all <;> omega

private theorem hybridPrefix_castLE {X Y σ Z : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol X Y σ Z R) (x₀ x₁ : X) (y : Y) {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ R) :
    (hybridPrefix P x₀ x₁ y k₂ h₂).sent₀ ∘ Fin.castLE h₁₂ =
        (hybridPrefix P x₀ x₁ y k₁ (le_trans h₁₂ h₂)).sent₀ ∧
      (hybridPrefix P x₀ x₁ y k₂ h₂).sent₁ ∘ Fin.castLE h₁₂ =
        (hybridPrefix P x₀ x₁ y k₁ (le_trans h₁₂ h₂)).sent₁ ∧
      (hybridPrefix P x₀ x₁ y k₂ h₂).recv ∘ Fin.castLE h₁₂ =
        (hybridPrefix P x₀ x₁ y k₁ (le_trans h₁₂ h₂)).recv := by
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst hk₁
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
    · exact ⟨rfl, rfl, rfl⟩
    · have hle : k₁ ≤ k := Nat.le_of_lt_succ hlt
      obtain ⟨ih₀, ih₁, ihr⟩ := ih hle (Nat.le_of_succ_le h₂)
      have hstep (i : Fin k₁) : Fin.castLE h₁₂ i = (Fin.castLE hle i).castSucc := rfl
      exact ⟨funext fun i => by
          simpa only [Function.comp_apply, hstep i, hybridPrefix, Fin.snoc_castSucc] using
            congrFun ih₀ i,
        funext fun i => by
          simpa only [Function.comp_apply, hstep i, hybridPrefix, Fin.snoc_castSucc] using
            congrFun ih₁ i,
        funext fun i => by
          simpa only [Function.comp_apply, hstep i, hybridPrefix, Fin.snoc_castSucc] using
            congrFun ihr i⟩

private theorem hybridPrefix_step_eq {X Y σ Z : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol X Y σ Z R) (x₀ x₁ : X) (y : Y) (t : Fin R) :
    let st := hybridPrefix P x₀ x₁ y R le_rfl
    st.sent₀ t = (if P.speaker t then P.aliceSend t x₀ fun j => st.recv j.val
        else P.bobSend t y fun j => st.recv j.val) ∧
      st.sent₁ t = (if P.speaker t then P.aliceSend t x₁ fun j => st.recv j.val
        else P.bobSend t y fun j => st.recv j.val) ∧
      (P.speaker t = false → st.recv t = st.sent₀ t ∧ st.recv t = st.sent₁ t) := by
  intro st
  have hpref := hybridPrefix_castLE P x₀ x₁ y (Nat.succ_le_of_lt t.isLt) le_rfl
  have hprev := hybridPrefix_castLE P x₀ x₁ y (Nat.le_of_lt t.isLt) le_rfl
  have hs₀ := congrFun hpref.1 (Fin.last t.val)
  have hs₁ := congrFun hpref.2.1 (Fin.last t.val)
  have hr := congrFun hpref.2.2 (Fin.last t.val)
  have hrprev : ∀ k : Fin t.val,
      (hybridPrefix P x₀ x₁ y t.val (Nat.le_of_lt t.isLt)).recv k =
        st.recv ⟨k.val, Nat.lt_trans k.isLt t.isLt⟩ := fun k => (congrFun hprev.2.2 k).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [show st.sent₀ t = _ from hs₀]
    simp only [hybridPrefix, Fin.snoc_last]
    split_ifs <;> exact congrArg _ (funext fun j => hrprev ⟨j.val.val, j.property.1⟩)
  · rw [show st.sent₁ t = _ from hs₁]
    simp only [hybridPrefix, Fin.snoc_last]
    split_ifs <;> exact congrArg _ (funext fun j => hrprev ⟨j.val.val, j.property.1⟩)
  · intro hsp
    rw [show st.recv t = _ from hr, show st.sent₀ t = _ from hs₀, show st.sent₁ t = _ from hs₁]
    simp [hybridPrefix, hsp]

/-- **One-sided impossibility bound**: if `f` depends on Alice's input (`f x₀ y ≠ f x₁ y`) and
Alice speaks `a = #{t | P.speaker t = true}` times, then no `NoisyProtocol` over any alphabet `σ`
computes `f` while tolerating `(a + 1) / 2` adversarial corruptions. -/
theorem not_resilientTo_of_card_alice_le {X Y σ Z : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol X Y σ Z R) {f : X → Y → Z} (hX : ∃ x₀ x₁ y, f x₀ y ≠ f x₁ y) :
    ¬P.ResilientTo f ((#{t : Fin R | P.speaker t = true} + 1) / 2) := by
  rintro hres
  obtain ⟨x₀, x₁, y, hne⟩ := hX
  set st := hybridPrefix P x₀ x₁ y R le_rfl
  let ch : CausalChannel σ R :=
    CausalChannel.ofOblivious fun t s => if P.speaker t then st.recv t else s
  have hrun : ∀ (x : X) (s : Fin R → σ),
      (∀ t, s t = if P.speaker t then P.aliceSend t x fun j => st.recv j.val
        else P.bobSend t y fun j => st.recv j.val) →
      (∀ t, P.speaker t = false → st.recv t = s t) →
      (P.run ch x y).sent = s ∧ (P.run ch x y).received = st.recv := by
    intro x s hs hbob
    refine run_eq_of_eq P ch x y hs fun t => ?_
    simp only [ch, CausalChannel.ofOblivious_corrupt, Function.comp_apply]
    cases hsp : P.speaker t
    · simpa [Fin.castLE] using hbob t hsp
    · rfl
  have hrun₀ := hrun x₀ st.sent₀ (fun t => (hybridPrefix_step_eq P x₀ x₁ y t).1)
    (fun t hsp => ((hybridPrefix_step_eq P x₀ x₁ y t).2.2 hsp).1)
  have hrun₁ := hrun x₁ st.sent₁ (fun t => (hybridPrefix_step_eq P x₀ x₁ y t).2.1)
    (fun t hsp => ((hybridPrefix_step_eq P x₀ x₁ y t).2.2 hsp).2)
  obtain ⟨hd₀, hd₁, hsum, hbal₀, hbal₁⟩ := hybridPrefix_invariants P x₀ x₁ y R le_rfl
  simp only [Fin.is_lt, true_and] at hsum
  have hcor₀ : (P.run ch x₀ y).corruptions ≤ (#{t : Fin R | P.speaker t = true} + 1) / 2 := by
    rw [Execution.corruptions_eq, hrun₀.1, hrun₀.2, hd₀]
    omega
  have hcor₁ : (P.run ch x₁ y).corruptions ≤ (#{t : Fin R | P.speaker t = true} + 1) / 2 := by
    rw [Execution.corruptions_eq, hrun₁.1, hrun₁.2, hd₁]
    omega
  have hbob₀ := (hres x₀ y ch hcor₀).2
  have hbob₁ := (hres x₁ y ch hcor₁).2
  rw [run_bobOut, hrun₀.2] at hbob₀
  rw [run_bobOut, hrun₁.2] at hbob₁
  exact hne (hbob₀.symm.trans hbob₁)

/-- **General sharp 1/4 nonadaptive impossibility**: if `f` depends on both inputs, no `R`-round
`NoisyProtocol` over any alphabet `σ` tolerates `(R + 2) / 4` corruptions (note
`(R + 2) / 4 ≤ (R + 3) / 4 = ⌈R / 4⌉`). -/
theorem not_resilientTo_of_depends_both {X Y σ Z : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol X Y σ Z R) {f : X → Y → Z}
    (hX : ∃ x₀ x₁ y, f x₀ y ≠ f x₁ y) (hY : ∃ x y₀ y₁, f x y₀ ≠ f x y₁) :
    ¬P.ResilientTo f ((R + 2) / 4) := by
  set a := #{t : Fin R | P.speaker t = true}
  set b := #{t : Fin R | P.speaker t = false}
  have hsum : a + b = R := by
    simpa [a, b] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin R))) fun t => P.speaker t = true
  rcases le_or_gt a b with hab | hba
  · exact fun hres => not_resilientTo_of_card_alice_le P hX (hres.mono (by omega))
  · intro hres
    have hcard_sw : #{t : Fin R | P.swap.speaker t = true} = b := by simp [b]
    obtain ⟨x, y₀, y₁, hne⟩ := hY
    have himp := not_resilientTo_of_card_alice_le P.swap (f := fun y x => f x y) ⟨y₀, y₁, x, hne⟩
    rw [hcard_sw] at himp
    exact himp ((resilientTo_swap_iff.mpr hres).mono (by omega))

/-- **Tight 1/4 impossibility for Boolean XOR** [BravermanRao2014, Claim 10]: no `R`-round
`NoisyProtocol` computes `xor` with `(R + 2) / 4` corruptions. -/
theorem not_resilientTo_quarter_xor {σ : Type*} [DecidableEq σ] {R : ℕ}
    (P : NoisyProtocol Bool Bool σ Bool R) :
    ¬P.ResilientTo xor ((R + 2) / 4) :=
  not_resilientTo_of_depends_both P
    ⟨false, true, false, by decide⟩ ⟨false, false, true, by decide⟩

/-- **Tight 1/4 deterministic impossibility for input exchange** (deterministic zero-error
specialization of [Gelles2017, Theorem 2.12]; the randomized plain-model `> 1/2` bound remains
open): for nontrivial `X`, `Y`, no `R`-round `NoisyProtocol` exchanges `(x, y)` with
`(R + 2) / 4` corruptions. -/
theorem not_resilientTo_quarter_id {X Y σ : Type*} [Nontrivial X] [Nontrivial Y] [DecidableEq σ]
    {R : ℕ} (P : NoisyProtocol X Y σ (X × Y) R) :
    ¬P.ResilientTo Prod.mk ((R + 2) / 4) := by
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  exact not_resilientTo_of_depends_both P
    ⟨x₀, x₁, y₀, fun h => hx (congrArg Prod.fst h)⟩
    ⟨x₀, y₀, y₁, fun h => hy (congrArg Prod.snd h)⟩

end NoisyProtocol

/-- **Tight `1/4` impossibility for robust deterministic adaptive protocols**
([BravermanRao2014, Claims 9-10]; deterministic zero-error specialization of
[Gelles2017, Lemma 2.11 and Theorem 2.12], while the randomized plain-model `> 1/2` bound
remains open): if `f` depends on both inputs, then for every robust adaptive protocol halting at
round `R`, some `((R + 2) / 4)`-bounded causal channel causes at least one party to output a
value different from `f x y`. -/
theorem AdaptiveProtocol.exists_withinBudget_ne_of_isRobust {X Y σ Z : Type*} [DecidableEq σ]
    {G : AdaptiveProtocol X Y σ Z} (hRob : G.IsRobust)
    {ch₀ : StreamChannel σ} {x₀ : X} {y₀ : Y} {R : ℕ} (hHalt : G.HaltsAtOn ch₀ x₀ y₀ R)
    {f : X → Y → Z} (hX : ∃ x₀ x₁ y, f x₀ y ≠ f x₁ y) (hY : ∃ x y₀ y₁, f x y₀ ≠ f x y₁) :
    ∃ (ch : CausalChannel σ R) (x : X) (y : Y),
      ch.WithinBudget ((R + 2) / 4) ∧
      (G.aliceOutput x (G.runPrefix (StreamChannel.ofCausal ch) x y R).aliceRecv ≠ f x y ∨
        G.bobOutput y (G.runPrefix (StreamChannel.ofCausal ch) x y R).bobRecv ≠ f x y) := by
  have hnot := NoisyProtocol.not_resilientTo_of_depends_both (G.toNoisyProtocol ch₀ x₀ y₀ R) hX hY
  rw [NoisyProtocol.resilientTo_iff_forall_withinBudget] at hnot
  push Not at hnot
  obtain ⟨ch, hbud, x, y, hfail⟩ := hnot
  refine ⟨ch, x, y, hbud, ?_⟩
  obtain ⟨_, hA, hB⟩ := G.toNoisyProtocol_run_eq hRob hHalt ch x y
  rw [hA, hB] at hfail
  by_cases h1 : G.aliceOutput x (G.runPrefix (StreamChannel.ofCausal ch) x y R).aliceRecv = f x y
  · exact Or.inr (hfail h1)
  · exact Or.inl h1

/-! ### Inline positive and negative boundary witnesses -/

-- Witness 1 (negative boundaries at `R = 0, 1, 2, 4`): rules out `budget = 0` (`R = 0, 1`) and
-- `budget = 1` (`R = 2, 4`).
private example {σ : Type*} [DecidableEq σ]
    (P₀ : NoisyProtocol Bool Bool σ Bool 0) (P₁ : NoisyProtocol Bool Bool σ Bool 1)
    (P₂ : NoisyProtocol Bool Bool σ Bool 2) (P₄ : NoisyProtocol Bool Bool σ Bool 4) :
    ¬P₀.ResilientTo xor 0 ∧ ¬P₁.ResilientTo xor 0 ∧
      ¬P₂.ResilientTo xor 1 ∧ ¬P₄.ResilientTo xor 1 :=
  ⟨NoisyProtocol.not_resilientTo_quarter_xor P₀, NoisyProtocol.not_resilientTo_quarter_xor P₁,
    NoisyProtocol.not_resilientTo_quarter_xor P₂, NoisyProtocol.not_resilientTo_quarter_xor P₄⟩

-- Witness 2 (sharpness at `R = 6`): 3-fold majority computes `xor` with 1 corruption, not 2.
private example :
    let maj3 (b₀ b₁ b₂ : Bool) : Bool := (b₀ && b₁) || (b₀ && b₂) || (b₁ && b₂)
    let A : AlternatingNoisyProtocol Bool Bool Bool Bool 3 :=
      { aliceSend := fun _ x _ => x
        bobSend := fun _ y _ => y
        aliceOutput := fun x b => xor x (maj3 (b 0) (b 1) (b 2))
        bobOutput := fun y a => xor (maj3 (a 0) (a 1) (a 2)) y }
    A.toNoisyProtocol.ResilientTo xor 1 ∧ ¬A.toNoisyProtocol.ResilientTo xor 2 := by
  intro maj3 A
  refine ⟨fun x y ch hcor => ?_, NoisyProtocol.not_resilientTo_quarter_xor A.toNoisyProtocol⟩
  set exec := A.toNoisyProtocol.run ch x y
  rw [Execution.corruptions_eq, hammingDist] at hcor
  have hone : ∀ i j : Fin 6, i ≠ j → exec.sent i ≠ exec.received i →
      exec.sent j = exec.received j := fun i j hij hi =>
    Classical.byContradiction fun hj => hij (card_le_one.mp hcor i
      (mem_filter.mpr ⟨mem_univ _, hi⟩) j (mem_filter.mpr ⟨mem_univ _, hj⟩))
  have hmaj : ∀ (b : Bool) (i₀ i₁ i₂ : Fin 6), i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      exec.sent i₀ = b → exec.sent i₁ = b → exec.sent i₂ = b →
      maj3 (exec.received i₀) (exec.received i₁) (exec.received i₂) = b := by
    intro b i₀ i₁ i₂ h₀₁ h₀₂ h₁₂ h0 h1 h2
    have hcases : ∀ r : Bool, maj3 b b r = b ∧ maj3 b r b = b ∧ maj3 r b b = b := fun r => by
      cases b <;> cases r <;> decide
    by_cases e0 : exec.sent i₀ = exec.received i₀
    · by_cases e1 : exec.sent i₁ = exec.received i₁
      · rw [← e0, ← e1, h0, h1]
        exact (hcases _).1
      · rw [← e0, ← hone i₁ i₂ h₁₂ e1, h0, h2]
        exact (hcases _).2.1
    · rw [← hone i₀ i₁ h₀₁ e0, ← hone i₀ i₂ h₀₂ e0, h1, h2]
      exact (hcases _).2.2
  refine ⟨?_, ?_⟩
  · rw [AlternatingNoisyProtocol.toNoisyProtocol_run_aliceOut]
    exact congrArg (xor x) (hmaj y ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
      (by decide) (by decide) (A.toNoisyProtocol_run_sent_odd ch x y 0)
      (A.toNoisyProtocol_run_sent_odd ch x y 1) (A.toNoisyProtocol_run_sent_odd ch x y 2))
  · rw [AlternatingNoisyProtocol.toNoisyProtocol_run_bobOut]
    exact congrArg (xor · y) (hmaj x ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
      (by decide) (by decide) (A.toNoisyProtocol_run_sent_even ch x y 0)
      (A.toNoisyProtocol_run_sent_even ch x y 1) (A.toNoisyProtocol_run_sent_even ch x y 2))

-- Witness 3 (negative witness for `AdaptiveProtocol.IsRobust`).
private example :
    let G : AdaptiveProtocol Bool Bool Bool Bool :=
      ⟨fun _ x _ => if x then .speak else .listen, fun _ _ _ => .listen,
        fun _ x _ => x, fun _ y _ => y, fun x _ => x, fun y _ => y⟩
    ¬G.IsRobust := by
  intro G hRob
  have hcomp := hRob false false StreamChannel.id 0 (fun _ h => absurd h (Nat.not_lt_zero _))
  simp [G, TurnAction.Compatible, TurnAction.dual] at hcomp

-- Witness 4 (positive witness for `AdaptiveProtocol.IsRobust ∧ HaltsAtOn` at `R = 2`).
private example :
    let G : AdaptiveProtocol Bool Bool Bool Bool :=
      ⟨fun t _ _ => match t with | 0 => .speak | 1 => .listen | _ => .halt,
        fun t _ _ => match t with | 0 => .listen | 1 => .speak | _ => .halt,
        fun _ x _ => x, fun _ y _ => y, fun x _ => x, fun y _ => y⟩
    G.IsRobust ∧ G.HaltsAtOn StreamChannel.id false true 2 := by
  intro G
  refine ⟨fun _ _ _ t _ => ?_, fun s hs => ?_, rfl⟩
  · match t with
    | 0 | 1 | _ + 2 => rfl
  · match s with
    | 0 | 1 => decide
    | _ + 2 => omega

end Cslib.Communication.InteractiveCoding
