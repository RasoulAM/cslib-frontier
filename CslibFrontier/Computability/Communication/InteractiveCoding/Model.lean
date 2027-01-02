/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Communication.Protocol.Alternating

/-!
# Noisy interactive communication protocols and causal channels

This module defines the nonadaptive interactive coding model over adversarial causal channels
[Schulman1996; BravermanRao2014, Section 2; Gelles2017, Section 2].

An `R`-round causal adversary (`CausalChannel`) maps each round `t : Fin R` and the transmitted
prefix `Fin (t.val + 1) → σ` to the received symbol at round `t`. A fixed-schedule protocol
(`NoisyProtocol`) fixes `speaker : Fin R → Bool` (`true` for Alice, `false` for Bob), where each
party observes only symbols from strictly earlier rounds in which the *other* party spoke (ruling
out noiseless feedback by construction). Executing `P` over `ch` yields an `Execution` with
corruption count `hammingDist sent received`. Via `CausalChannel.clamp`, per-execution resilience
(`NoisyProtocol.ResilientTo`) is equivalent to quantifying over channels satisfying
`CausalChannel.WithinBudget` (`NoisyProtocol.resilientTo_iff_forall_withinBudget`).

## Main definitions

* `Cslib.Communication.InteractiveCoding.CausalChannel`, `.id`, `.ofOblivious`, `.apply`,
  `.WithinBudget`, `.clamp`: causal adversaries and budget clamping.
* `Cslib.Communication.InteractiveCoding.Execution`, `.corruptions`: transcripts and error count.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol`, `.run`, `.ResilientTo`, `.swap`:
  fixed-schedule noisy protocols, execution, resilience, and player exchange.
* `Cslib.Communication.InteractiveCoding.AlternatingNoisyProtocol`, `.toNoisyProtocol`:
  simultaneous-round alternating protocols.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.ofProtocol`: noiseless embedding of
  `Cslib.Communication.Protocol`.

## Main results

* `Cslib.Communication.InteractiveCoding.CausalChannel.clamp_withinBudget`,
  `Cslib.Communication.InteractiveCoding.CausalChannel.clamp_apply_eq_of_le`: budget clamping
  enforces `WithinBudget` while preserving runs within budget.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.run_eq_of_eq`: uniqueness of causal runs.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.resilientTo_iff_forall_withinBudget`:
  equivalence of per-execution and uniform channel corruption budgets.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.resilientTo_swap_iff`: swap invariance.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.ofProtocol_resilientTo_zero`: every
  deterministic bit protocol `p` compiles to a `2 * p.depth`-round `NoisyProtocol` with `0`-error
  resilience for `p.run`.

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 2.
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2 (v1.3,
  pp. 6-8).
* [L. J. Schulman, *Coding for Interactive Communication*][Schulman1996].
* In-repo alternating bit-protocol normalization from
  `CslibFrontier.Computability.Communication.Protocol.Alternating` (Sam).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset

/-! ### Causal adversarial channels -/

/-- A causal (online) adversarial channel over `R` rounds on `σ` [Gelles2017, Section 2]. -/
@[ext]
structure CausalChannel (σ : Type*) (R : ℕ) where
  /-- Symbol delivered at round `t` given the transmitted prefix through round `t`. -/
  corrupt : (t : Fin R) → (Fin (t.val + 1) → σ) → σ

namespace CausalChannel

variable {σ : Type*} {R : ℕ}

/-- The noiseless identity channel delivering every transmitted symbol unchanged. -/
def id : CausalChannel σ R where
  corrupt t pref := pref (Fin.last t.val)

/-- An oblivious (memoryless) channel transforming round `t`'s symbol via `f t`. -/
def ofOblivious (f : Fin R → σ → σ) : CausalChannel σ R where
  corrupt t pref := f t (pref (Fin.last t.val))

/-- Apply a causal channel to a complete transmitted transcript `sent : Fin R → σ`. -/
def apply (ch : CausalChannel σ R) (sent : Fin R → σ) : Fin R → σ :=
  fun t => ch.corrupt t (sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt))

/-- Explicit coordinate formula for `CausalChannel.apply`. -/
@[scoped grind =]
theorem apply_apply (ch : CausalChannel σ R) (sent : Fin R → σ) (t : Fin R) :
    ch.apply sent t = ch.corrupt t (sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt)) := by rfl

/-- Applying the identity channel leaves every transcript unchanged. -/
@[simp, scoped grind =]
theorem apply_id (sent : Fin R → σ) : (id : CausalChannel σ R).apply sent = sent := by
  funext t
  rfl

/-- Applying an oblivious channel acts coordinatewise via `f`. -/
@[simp, scoped grind =]
theorem apply_ofOblivious (f : Fin R → σ → σ) (sent : Fin R → σ) (t : Fin R) :
    (ofOblivious f).apply sent t = f t (sent t) := by rfl

/-- Reading the identity channel at a prefix returns the last symbol. -/
@[simp, scoped grind =]
theorem id_corrupt (t : Fin R) (pref : Fin (t.val + 1) → σ) :
    (id : CausalChannel σ R).corrupt t pref = pref (Fin.last t.val) := by rfl

/-- Reading an oblivious channel at a prefix applies `f t` to the last symbol. -/
@[simp, scoped grind =]
theorem ofOblivious_corrupt (f : Fin R → σ → σ) (t : Fin R) (pref : Fin (t.val + 1) → σ) :
    (ofOblivious f).corrupt t pref = f t (pref (Fin.last t.val)) := by rfl

/-- A causal channel uniformly introduces at most `budget` corruptions on every transcript. -/
@[expose] def WithinBudget [DecidableEq σ] (ch : CausalChannel σ R) (budget : ℕ) : Prop :=
  ∀ sent : Fin R → σ, hammingDist sent (ch.apply sent) ≤ budget

/-- The identity channel is within every corruption budget. -/
theorem withinBudget_id [DecidableEq σ] (budget : ℕ) :
    (id : CausalChannel σ R).WithinBudget budget := fun sent => by simp

/-- A channel within `b₁` corruptions is also within any larger budget `b₂ ≥ b₁`. -/
theorem WithinBudget.mono [DecidableEq σ] {ch : CausalChannel σ R} {b₁ b₂ : ℕ}
    (h : ch.WithinBudget b₁) (hle : b₁ ≤ b₂) : ch.WithinBudget b₂ := fun sent => (h sent).trans hle

private def priorCorruptionCount [DecidableEq σ] (ch : CausalChannel σ R) (t : Fin R)
    (pref : Fin (t.val + 1) → σ) : ℕ :=
  #(univ.filter fun j : Fin t.val =>
    pref j.castSucc ≠
      ch.corrupt ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
        (pref ∘ Fin.castLE (Nat.succ_le_succ j.isLt.le)))

/-- Clamp `ch` to at most `budget` corruptions, passing symbols through once `budget` are used. -/
def clamp [DecidableEq σ] (ch : CausalChannel σ R) (budget : ℕ) : CausalChannel σ R where
  corrupt t pref :=
    if priorCorruptionCount ch t pref < budget then ch.corrupt t pref else pref (Fin.last t.val)

/-- Clamping a channel guarantees `WithinBudget budget` on all transcripts. -/
theorem clamp_withinBudget [DecidableEq σ] (ch : CausalChannel σ R) (budget : ℕ) :
    (ch.clamp budget).WithinBudget budget := by
  intro sent
  by_contra hlt
  push Not at hlt
  set E := univ.filter fun t : Fin R => sent t ≠ (ch.clamp budget).apply sent t
  have hEne : E.Nonempty := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  set m := E.max' hEne
  have hm_mem : m ∈ E := max'_mem E hEne
  have hm_ne : sent m ≠ (ch.clamp budget).apply sent m := (mem_filter.mp hm_mem).right
  set P := univ.filter fun j : Fin m.val =>
    sent ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩ ≠ ch.apply sent ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩
  have hsub : (E.erase m).image Fin.val ⊆ P.image Fin.val := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    have hjE : j ∈ E := mem_of_mem_erase hj
    have hjlt : j.val < m.val :=
      lt_of_le_of_ne (le_max' E j hjE) (Fin.val_ne_of_ne (ne_of_mem_erase hj))
    refine mem_image.mpr ⟨⟨j.val, hjlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hj_ne : sent j ≠ (ch.clamp budget).apply sent j := (mem_filter.mp hjE).right
    simp only [apply_apply, clamp] at hj_ne ⊢
    split_ifs at hj_ne with hlt'
    · exact hj_ne
    · exact (hj_ne rfl).elim
  have hPge : budget ≤ #P := (Nat.le_sub_one_of_lt hlt).trans (card_erase_of_mem hm_mem ▸
    (by simpa [card_image_of_injective _ Fin.val_injective] using card_le_card hsub))
  rw [apply_apply, clamp] at hm_ne
  dsimp only at hm_ne
  rw [show priorCorruptionCount ch m (sent ∘ Fin.castLE (Nat.succ_le_of_lt m.isLt)) = #P from rfl,
    ite_eq_right (not_lt_of_ge hPge)] at hm_ne
  exact hm_ne rfl

/-- If `ch` introduces at most `budget` corruptions on `sent`, clamping leaves `ch.apply sent`. -/
theorem clamp_apply_eq_of_le [DecidableEq σ] {ch : CausalChannel σ R} {budget : ℕ}
    {sent : Fin R → σ} (h : hammingDist sent (ch.apply sent) ≤ budget) :
    (ch.clamp budget).apply sent = ch.apply sent := by
  funext t
  set P := univ.filter fun j : Fin t.val =>
    sent ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ ≠ ch.apply sent ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
  rw [apply_apply, clamp]
  dsimp only
  rw [show priorCorruptionCount ch t (sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt)) = #P from rfl]
  by_cases hcor : sent t = ch.apply sent t
  · split_ifs
    · rfl
    · exact hcor
  · set E := univ.filter fun j : Fin R => sent j ≠ ch.apply sent j
    have hsub : P.image Fin.val ⊆ (E.erase t).image Fin.val := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact mem_image.mpr ⟨⟨j.val, Nat.lt_trans j.isLt t.isLt⟩,
        mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_lt j.isLt),
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).right⟩⟩, rfl⟩
    have hcard : #P ≤ #(E.erase t) := by
      simpa [card_image_of_injective _ Fin.val_injective] using card_le_card hsub
    have hPlt : #P < budget := Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt hcard (card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, hcor⟩))) h
    rw [ite_eq_left hPlt]
    rfl

end CausalChannel

/-! ### Executions and nonadaptive noisy protocols -/

/-- Outcome of an `R`-round noisy protocol: transcripts and both parties' local outputs. -/
@[ext]
structure Execution (σ Z : Type*) (R : ℕ) where
  /-- Sequence of symbols transmitted by the active speakers. -/
  sent : Fin R → σ
  /-- Sequence of symbols delivered by the channel to the listening parties. -/
  received : Fin R → σ
  /-- Alice's final output. -/
  aliceOut : Z
  /-- Bob's final output. -/
  bobOut : Z

namespace Execution

variable {σ Z : Type*} {R : ℕ}

/-- Total number of adversarial symbol corruptions in an execution. -/
def corruptions [DecidableEq σ] (exec : Execution σ Z R) : ℕ :=
  hammingDist exec.sent exec.received

/-- Explicit formula for `Execution.corruptions`. -/
@[scoped grind =]
theorem corruptions_eq [DecidableEq σ] (exec : Execution σ Z R) :
    exec.corruptions = hammingDist exec.sent exec.received := by rfl

/-- An `R`-round execution has at most `R` corruptions. -/
theorem corruptions_le [DecidableEq σ] (exec : Execution σ Z R) : exec.corruptions ≤ R := by
  simpa [corruptions] using hammingDist_le_card_fintype (x := exec.sent) (y := exec.received)

scoped grind_pattern corruptions_le => Execution.corruptions exec

end Execution

/-- A deterministic nonadaptive `R`-round two-party interactive protocol over alphabet `σ` with
fixed speaker schedule `speaker` (`true` for Alice, `false` for Bob) and no noiseless feedback
[BravermanRao2014, Section 2; Gelles2017, Section 2]. -/
structure NoisyProtocol (X Y σ Z : Type*) (R : ℕ) where
  /-- Fixed speaker schedule (`true`: Alice speaks; `false`: Bob speaks). -/
  speaker : Fin R → Bool
  /-- Alice's sent symbol at round `t` from `x` and prior symbols received from Bob. -/
  aliceSend : (t : Fin R) → X → ({j : Fin R // j < t ∧ speaker j = false} → σ) → σ
  /-- Bob's sent symbol at round `t` from `y` and prior symbols received from Alice. -/
  bobSend : (t : Fin R) → Y → ({j : Fin R // j < t ∧ speaker j = true} → σ) → σ
  /-- Alice's final output given `x` and all symbols received from Bob. -/
  aliceOutput : X → ({j : Fin R // speaker j = false} → σ) → Z
  /-- Bob's final output given `y` and all symbols received from Alice. -/
  bobOutput : Y → ({j : Fin R // speaker j = true} → σ) → Z

namespace NoisyProtocol

variable {X Y σ Z : Type*} {R : ℕ}

private def runPrefix (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R) (x : X) (y : Y) :
    (k : ℕ) → k ≤ R → (Fin k → σ) × (Fin k → σ)
  | 0, _ => (Fin.elim0, Fin.elim0)
  | k + 1, hk =>
    let prev := runPrefix P ch x y k (Nat.le_of_succ_le hk)
    let t : Fin R := ⟨k, hk⟩
    let s : σ :=
      if P.speaker t then P.aliceSend t x fun j => prev.2 ⟨j.val.val, j.property.1⟩
      else P.bobSend t y fun j => prev.2 ⟨j.val.val, j.property.1⟩
    let sNext : Fin (k + 1) → σ := Fin.snoc prev.1 s
    let r : σ := ch.corrupt t sNext
    (sNext, Fin.snoc prev.2 r)

private theorem runPrefix_castLE (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R)
    (x : X) (y : Y) {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ R) :
    (runPrefix P ch x y k₂ h₂).1 ∘ Fin.castLE h₁₂ =
        (runPrefix P ch x y k₁ (le_trans h₁₂ h₂)).1 ∧
      (runPrefix P ch x y k₂ h₂).2 ∘ Fin.castLE h₁₂ =
        (runPrefix P ch x y k₁ (le_trans h₁₂ h₂)).2 := by
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst hk₁
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hle : k₁ ≤ k := Nat.le_of_lt_succ hlt
      obtain ⟨ihs, ihr⟩ := ih hle (Nat.le_of_succ_le h₂)
      have hstep (i : Fin k₁) : Fin.castLE h₁₂ i = (Fin.castLE hle i).castSucc := rfl
      exact ⟨funext fun i => by
          simpa only [Function.comp_apply, hstep i, runPrefix, Fin.snoc_castSucc] using
            congrFun ihs i,
        funext fun i => by
          simpa only [Function.comp_apply, hstep i, runPrefix, Fin.snoc_castSucc] using
            congrFun ihr i⟩

/-- Execute the noisy protocol `P` over causal channel `ch` on private inputs `x` and `y`. -/
def run (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R) (x : X) (y : Y) :
    Execution σ Z R :=
  let tr := runPrefix P ch x y R le_rfl
  ⟨tr.1, tr.2, P.aliceOutput x fun j => tr.2 j.val, P.bobOutput y fun j => tr.2 j.val⟩

/-- At round `t`, the active speaker computes `sent t` from their private input and the symbols
received from the other party in strictly earlier rounds. -/
@[scoped grind =]
theorem run_sent_apply (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R)
    (x : X) (y : Y) (t : Fin R) :
    (P.run ch x y).sent t =
      if P.speaker t then P.aliceSend t x fun j => (P.run ch x y).received j.val
      else P.bobSend t y fun j => (P.run ch x y).received j.val := by
  have hprev := (runPrefix_castLE P ch x y (Nat.le_of_lt t.isLt) le_rfl).2
  change ((runPrefix P ch x y R le_rfl).1 ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt))
    (Fin.last t.val) = _
  rw [congrFun (runPrefix_castLE P ch x y (Nat.succ_le_of_lt t.isLt) le_rfl).1 (Fin.last t.val)]
  simp only [runPrefix, Fin.snoc_last]
  split_ifs
  · exact congrArg (P.aliceSend t x)
      (funext fun j => (congrFun hprev ⟨j.val.val, j.property.1⟩).symm)
  · exact congrArg (P.bobSend t y)
      (funext fun j => (congrFun hprev ⟨j.val.val, j.property.1⟩).symm)

/-- At round `t`, the channel produces `received t` from the transmitted prefix through `t`. -/
@[scoped grind =]
theorem run_received_apply (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R)
    (x : X) (y : Y) (t : Fin R) :
    (P.run ch x y).received t =
      ch.corrupt t ((P.run ch x y).sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt)) := by
  have hpref := runPrefix_castLE P ch x y (Nat.succ_le_of_lt t.isLt) le_rfl
  calc
    (P.run ch x y).received t =
        (runPrefix P ch x y (t.val + 1) (Nat.succ_le_of_lt t.isLt)).2 (Fin.last t.val) :=
      congrFun hpref.2 (Fin.last t.val)
    _ = ch.corrupt t (runPrefix P ch x y (t.val + 1) (Nat.succ_le_of_lt t.isLt)).1 := by
      simp only [runPrefix, Fin.snoc_last]
    _ = ch.corrupt t ((P.run ch x y).sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt)) :=
      congrArg (ch.corrupt t) hpref.1.symm

/-- The received transcript of `P.run ch x y` equals `ch.apply` applied to the sent transcript. -/
@[simp, scoped grind =]
theorem run_received_eq_apply (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R)
    (x : X) (y : Y) :
    (P.run ch x y).received = ch.apply (P.run ch x y).sent := by
  funext t
  exact run_received_apply P ch x y t

/-- Alice's final output in `P.run ch x y`. -/
@[scoped grind =]
theorem run_aliceOut (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R) (x : X) (y : Y) :
    (P.run ch x y).aliceOut = P.aliceOutput x fun j => (P.run ch x y).received j.val := by rfl

/-- Bob's final output in `P.run ch x y`. -/
@[scoped grind =]
theorem run_bobOut (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R) (x : X) (y : Y) :
    (P.run ch x y).bobOut = P.bobOutput y fun j => (P.run ch x y).received j.val := by rfl

/-- Under the identity channel, an execution incurs zero corruptions. -/
@[simp, scoped grind =]
theorem corruptions_run_id [DecidableEq σ] (P : NoisyProtocol X Y σ Z R) (x : X) (y : Y) :
    (P.run CausalChannel.id x y).corruptions = 0 := by
  simp [Execution.corruptions]

/-- **Uniqueness of causal execution**: any pair `(sent, received)` satisfying the round-by-round
speaker and channel equations must coincide with `(P.run ch x y).sent` and
`(P.run ch x y).received`. -/
theorem run_eq_of_eq (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R) (x : X) (y : Y)
    {sent received : Fin R → σ}
    (hsent : ∀ t : Fin R, sent t =
      if P.speaker t then P.aliceSend t x fun j => received j.val
      else P.bobSend t y fun j => received j.val)
    (hrecv : ∀ t : Fin R,
      received t = ch.corrupt t (sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt))) :
    (P.run ch x y).sent = sent ∧ (P.run ch x y).received = received := by
  suffices h : ∀ (k : ℕ) (hk : k < R),
      (P.run ch x y).sent ⟨k, hk⟩ = sent ⟨k, hk⟩ ∧
        (P.run ch x y).received ⟨k, hk⟩ = received ⟨k, hk⟩ by
    exact ⟨funext fun t => (h t.val t.isLt).1, funext fun t => (h t.val t.isLt).2⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let t : Fin R := ⟨k, hk⟩
    have hs : (P.run ch x y).sent t = sent t := by
      rw [run_sent_apply, hsent t]
      split_ifs
      · exact congrArg (P.aliceSend t x) (funext fun j => (ih j.val.val j.property.1 j.val.isLt).2)
      · exact congrArg (P.bobSend t y) (funext fun j => (ih j.val.val j.property.1 j.val.isLt).2)
    refine ⟨hs, ?_⟩
    rw [run_received_apply, hrecv t]
    congr 1
    funext i
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
    · have ht : Fin.castLE (Nat.succ_le_of_lt hk) i = t := Fin.ext hi
      rw [Function.comp_apply, Function.comp_apply, ht, hs]
    · exact (ih i.val hi (Nat.lt_trans hi hk)).1

/-- An execution with zero corruptions equals the noiseless execution under `CausalChannel.id`. -/
theorem run_eq_run_id_of_corruptions_eq_zero [DecidableEq σ] (P : NoisyProtocol X Y σ Z R)
    (ch : CausalChannel σ R) (x : X) (y : Y) (h0 : (P.run ch x y).corruptions = 0) :
    P.run ch x y = P.run CausalChannel.id x y := by
  have heq : (P.run ch x y).sent = (P.run ch x y).received := hammingDist_eq_zero.mp h0
  obtain ⟨hs, hr⟩ := run_eq_of_eq P CausalChannel.id x y (fun t => run_sent_apply P ch x y t)
    (fun t => (congrFun heq t).symm)
  exact Execution.ext hs.symm hr.symm
    (by rw [run_aliceOut, run_aliceOut, hr]) (by rw [run_bobOut, run_bobOut, hr])

/-- Clamping `ch` to `budget` preserves any execution incurring at most `budget` corruptions. -/
theorem run_clamp_eq_of_corruptions_le [DecidableEq σ] (P : NoisyProtocol X Y σ Z R)
    {ch : CausalChannel σ R} {budget : ℕ} {x : X} {y : Y}
    (h : (P.run ch x y).corruptions ≤ budget) :
    P.run (ch.clamp budget) x y = P.run ch x y := by
  have hclamp : (ch.clamp budget).apply (P.run ch x y).sent = (P.run ch x y).received := by
    rw [run_received_eq_apply]
    exact CausalChannel.clamp_apply_eq_of_le (by simpa [Execution.corruptions] using h)
  obtain ⟨hs, hr⟩ := run_eq_of_eq P (ch.clamp budget) x y (fun t => run_sent_apply P ch x y t)
    (fun t => (congrFun hclamp t).symm)
  exact Execution.ext hs hr
    (by rw [run_aliceOut, run_aliceOut, hr]) (by rw [run_bobOut, run_bobOut, hr])

/-- `P` is `budget`-resilient for `f` when both parties output `f x y` on every causal run with at
most `budget` corruptions [BravermanRao2014, Section 2; Gelles2017, Section 2]. -/
@[expose] def ResilientTo [DecidableEq σ] (P : NoisyProtocol X Y σ Z R)
    (f : X → Y → Z) (budget : ℕ) : Prop :=
  ∀ (x : X) (y : Y) (ch : CausalChannel σ R),
    (P.run ch x y).corruptions ≤ budget →
      (P.run ch x y).aliceOut = f x y ∧ (P.run ch x y).bobOut = f x y

/-- Resilience is antitone in the corruption budget. -/
theorem ResilientTo.mono [DecidableEq σ] {P : NoisyProtocol X Y σ Z R} {f : X → Y → Z}
    {b₁ b₂ : ℕ} (h : P.ResilientTo f b₂) (hle : b₁ ≤ b₂) : P.ResilientTo f b₁ :=
  fun x y ch hc => h x y ch (hc.trans hle)

/-- Per-execution `budget`-resilience is equivalent to resilience over all channels satisfying
`CausalChannel.WithinBudget budget`. -/
theorem resilientTo_iff_forall_withinBudget [DecidableEq σ] {P : NoisyProtocol X Y σ Z R}
    {f : X → Y → Z} {budget : ℕ} :
    P.ResilientTo f budget ↔
      ∀ ch : CausalChannel σ R, ch.WithinBudget budget →
        ∀ x y, (P.run ch x y).aliceOut = f x y ∧ (P.run ch x y).bobOut = f x y := by
  constructor
  · intro h ch hch x y
    exact h x y ch (by simpa [Execution.corruptions] using hch (P.run ch x y).sent)
  · intro h x y ch hcor
    rw [← P.run_clamp_eq_of_corruptions_le hcor]
    exact h (ch.clamp budget) (ch.clamp_withinBudget budget) x y

/-! ### Exchanging Alice and Bob -/

/-- Exchange the roles of Alice and Bob in a noisy protocol. -/
def swap (P : NoisyProtocol X Y σ Z R) : NoisyProtocol Y X σ Z R where
  speaker t := !P.speaker t
  aliceSend t y view :=
    P.bobSend t y fun j => view ⟨j.val, j.property.1, by simp [j.property.2]⟩
  bobSend t x view :=
    P.aliceSend t x fun j => view ⟨j.val, j.property.1, by simp [j.property.2]⟩
  aliceOutput y view := P.bobOutput y fun j => view ⟨j.val, by simp [j.property]⟩
  bobOutput x view := P.aliceOutput x fun j => view ⟨j.val, by simp [j.property]⟩

/-- Exchanging players negates the speaker schedule. -/
@[simp, scoped grind =]
theorem swap_speaker (P : NoisyProtocol X Y σ Z R) (t : Fin R) :
    P.swap.speaker t = !P.speaker t := by rfl

/-- Running `P.swap` on `(y, x)` matches `P` on `(x, y)` with Alice's and Bob's outputs swapped. -/
theorem run_swap (P : NoisyProtocol X Y σ Z R) (ch : CausalChannel σ R) (x : X) (y : Y) :
    P.swap.run ch y x =
      ⟨(P.run ch x y).sent, (P.run ch x y).received,
        (P.run ch x y).bobOut, (P.run ch x y).aliceOut⟩ := by
  obtain ⟨hs, hr⟩ := run_eq_of_eq P.swap ch y x
    (fun t => by
      rw [run_sent_apply]
      cases hsp : P.speaker t <;> simp [swap, hsp])
    (fun t => run_received_apply P ch x y t)
  exact Execution.ext hs hr
    (congrArg (P.bobOutput y) (funext fun j => congrFun hr j.val))
    (congrArg (P.aliceOutput x) (funext fun j => congrFun hr j.val))

/-- Resilience is invariant under exchanging Alice and Bob. -/
theorem resilientTo_swap_iff [DecidableEq σ] {P : NoisyProtocol X Y σ Z R}
    {f : X → Y → Z} {budget : ℕ} :
    P.swap.ResilientTo (fun y x => f x y) budget ↔ P.ResilientTo f budget := by
  constructor
  · intro h x y ch hc
    simpa [run_swap, and_comm] using h y x ch (by simpa [Execution.corruptions, run_swap] using hc)
  · intro h y x ch hc
    simpa [run_swap, and_comm] using h x y ch (by simpa [Execution.corruptions, run_swap] using hc)

end NoisyProtocol

/-! ### Simultaneous-round alternating protocols -/

/-- An `R`-macro-round simultaneous alternating protocol [BravermanRao2014, Sections 4-5]. -/
structure AlternatingNoisyProtocol (X Y σ Z : Type*) (R : ℕ) where
  /-- Symbol sent by Alice in macro-round `k` given `x` and Bob's `k` previous symbols. -/
  aliceSend : (k : Fin R) → X → (Fin k.val → σ) → σ
  /-- Symbol sent by Bob in macro-round `k` given `y` and Alice's `k` previous symbols. -/
  bobSend : (k : Fin R) → Y → (Fin k.val → σ) → σ
  /-- Alice's output given `x` and all `R` symbols received from Bob. -/
  aliceOutput : X → (Fin R → σ) → Z
  /-- Bob's output given `y` and all `R` symbols received from Alice. -/
  bobOutput : Y → (Fin R → σ) → Z

namespace AlternatingNoisyProtocol

variable {X Y σ Z : Type*} {R : ℕ}

/-- Embed an `R`-macro-round alternating protocol into a `2 * R`-round `NoisyProtocol` (Alice on
even rounds `2 * k`, Bob on odd rounds `2 * k + 1`). -/
def toNoisyProtocol (A : AlternatingNoisyProtocol X Y σ Z R) :
    NoisyProtocol X Y σ Z (2 * R) where
  speaker t := decide (t.val % 2 = 0)
  aliceSend t x view :=
    A.aliceSend ⟨t.val / 2, by omega⟩ x fun m =>
      view ⟨⟨2 * m.val + 1, by omega⟩, by
        have hm : m.val < t.val / 2 := m.isLt
        exact show 2 * m.val + 1 < t.val by omega, by simp⟩
  bobSend t y view :=
    A.bobSend ⟨t.val / 2, by omega⟩ y fun m =>
      view ⟨⟨2 * m.val, by omega⟩, by
        have hm : m.val < t.val / 2 := m.isLt
        exact show 2 * m.val < t.val by omega, by simp⟩
  aliceOutput x view :=
    A.aliceOutput x fun m => view ⟨⟨2 * m.val + 1, by omega⟩, by simp⟩
  bobOutput y view :=
    A.bobOutput y fun m => view ⟨⟨2 * m.val, by omega⟩, by simp⟩

/-- In `A.toNoisyProtocol`, Alice speaks on even rounds and Bob speaks on odd rounds. -/
@[simp, scoped grind =]
theorem toNoisyProtocol_speaker (A : AlternatingNoisyProtocol X Y σ Z R) (t : Fin (2 * R)) :
    A.toNoisyProtocol.speaker t = decide (t.val % 2 = 0) := by rfl

private theorem fin_dep_apply (f : (k : Fin R) → (Fin k.val → σ) → σ) (g : Fin R → σ)
    {k₁ k₂ : Fin R} (h : k₁ = k₂) :
    f k₁ (fun m => g ⟨m.val, Nat.lt_trans m.isLt k₁.isLt⟩) =
      f k₂ (fun m => g ⟨m.val, Nat.lt_trans m.isLt k₂.isLt⟩) := by
  subst h
  rfl

/-- At round `2 * k`, `A.toNoisyProtocol` sends Alice's macro-round `k` symbol. -/
theorem toNoisyProtocol_run_sent_even (A : AlternatingNoisyProtocol X Y σ Z R)
    (ch : CausalChannel σ (2 * R)) (x : X) (y : Y) (k : Fin R) :
    (A.toNoisyProtocol.run ch x y).sent ⟨2 * k.val, by omega⟩ =
      A.aliceSend k x fun m =>
        (A.toNoisyProtocol.run ch x y).received ⟨2 * m.val + 1, by omega⟩ := by
  rw [NoisyProtocol.run_sent_apply]
  have hsp : A.toNoisyProtocol.speaker ⟨2 * k.val, by omega⟩ = true := by simp
  rw [hsp, ite_eq_left rfl]
  exact fin_dep_apply (fun j => A.aliceSend j x)
    (fun m => (A.toNoisyProtocol.run ch x y).received ⟨2 * m.val + 1, by omega⟩)
    (Fin.ext (Nat.mul_div_right k.val Nat.two_pos))

/-- At round `2 * k + 1`, `A.toNoisyProtocol` sends Bob's macro-round `k` symbol. -/
theorem toNoisyProtocol_run_sent_odd (A : AlternatingNoisyProtocol X Y σ Z R)
    (ch : CausalChannel σ (2 * R)) (x : X) (y : Y) (k : Fin R) :
    (A.toNoisyProtocol.run ch x y).sent ⟨2 * k.val + 1, by omega⟩ =
      A.bobSend k y fun m => (A.toNoisyProtocol.run ch x y).received ⟨2 * m.val, by omega⟩ := by
  rw [NoisyProtocol.run_sent_apply]
  have hsp : A.toNoisyProtocol.speaker ⟨2 * k.val + 1, by omega⟩ = false := by simp
  rw [hsp, ite_eq_right Bool.false_ne_true]
  exact fin_dep_apply (fun j => A.bobSend j y)
    (fun m => (A.toNoisyProtocol.run ch x y).received ⟨2 * m.val, by omega⟩)
    (Fin.ext (show (2 * k.val + 1) / 2 = k.val by omega))

/-- Alice's final output in `A.toNoisyProtocol.run ch x y`. -/
@[simp, scoped grind =]
theorem toNoisyProtocol_run_aliceOut (A : AlternatingNoisyProtocol X Y σ Z R)
    (ch : CausalChannel σ (2 * R)) (x : X) (y : Y) :
    (A.toNoisyProtocol.run ch x y).aliceOut =
      A.aliceOutput x fun m =>
        (A.toNoisyProtocol.run ch x y).received ⟨2 * m.val + 1, by omega⟩ := by rfl

/-- Bob's final output in `A.toNoisyProtocol.run ch x y`. -/
@[simp, scoped grind =]
theorem toNoisyProtocol_run_bobOut (A : AlternatingNoisyProtocol X Y σ Z R)
    (ch : CausalChannel σ (2 * R)) (x : X) (y : Y) :
    (A.toNoisyProtocol.run ch x y).bobOut =
      A.bobOutput y fun m => (A.toNoisyProtocol.run ch x y).received ⟨2 * m.val, by omega⟩ := by rfl

end AlternatingNoisyProtocol

/-! ### Noiseless bridge from `Cslib.Communication.Protocol` -/

namespace NoisyProtocol

variable {X Y Z : Type*}

private def defaultOutput : Protocol X Y Z → Z
  | .output z => z
  | .alice _ p₀ _ => defaultOutput p₀
  | .bob _ p₀ _ => defaultOutput p₀

private def followProtocol (aBit : (X → Bool) → ℕ → Bool) (bBit : (Y → Bool) → ℕ → Bool) :
    Protocol X Y Z → ℕ → ℕ → Protocol X Y Z
  | q, _, 0 => q
  | .output z, _, _ + 1 => .output z
  | .alice s p₀ p₁, r, k + 1 => followProtocol aBit bBit (cond (aBit s r) p₁ p₀) (r + 1) k
  | .bob s p₀ p₁, r, k + 1 => followProtocol aBit bBit (cond (bBit s r) p₁ p₀) (r + 1) k

private theorem followProtocol_eq_output (q : Protocol X Y Z) (x : X) (y : Y) {r k : ℕ}
    (hk : q.depth ≤ k) :
    followProtocol (fun s _ => s x) (fun s _ => s y) q r k = .output (q.run x y) := by
  induction k generalizing q r with
  | zero =>
    cases q with
    | output _ => rfl
    | alice _ _ _ | bob _ _ _ => simp at hk
  | succ k ih =>
    cases q with
    | output _ => rfl
    | alice s p₀ p₁ =>
      simp only [Protocol.depth_alice] at hk
      cases hs : s x <;> simpa [followProtocol, hs] using ih _ (by omega)
    | bob s p₀ p₁ =>
      simp only [Protocol.depth_bob] at hk
      cases hs : s y <;> simpa [followProtocol, hs] using ih _ (by omega)

private theorem followProtocol_alternates (q : Protocol X Y Z) (x : X) (y : Y) {turn : Bool}
    (hq : q.Alternates turn) (r k : ℕ) :
    (followProtocol (fun s _ => s x) (fun s _ => s y) q r k).Alternates
      (xor turn (decide (k % 2 = 1))) := by
  induction k generalizing q turn r with
  | zero => simpa [followProtocol] using hq
  | succ k ih =>
    have hxor (t : Bool) :
        xor (!t) (decide (k % 2 = 1)) = xor t (decide ((k + 1) % 2 = 1)) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> cases t <;> simp [Nat.add_mod, h]
    cases q with
    | output _ => exact trivial
    | alice s p₀ p₁ =>
      obtain ⟨rfl, h₀, h₁⟩ := hq
      simp only [followProtocol, ← hxor true]
      cases s x
      · exact ih p₀ h₀ (r + 1)
      · exact ih p₁ h₁ (r + 1)
    | bob s p₀ p₁ =>
      obtain ⟨rfl, h₀, h₁⟩ := hq
      simp only [followProtocol, ← hxor false]
      cases s y
      · exact ih p₀ h₀ (r + 1)
      · exact ih p₁ h₁ (r + 1)

private theorem followProtocol_congr (a₁ a₂ : (X → Bool) → ℕ → Bool)
    (b₁ b₂ : (Y → Bool) → ℕ → Bool) (q : Protocol X Y Z) (r k : ℕ)
    (ha : ∀ i < k, ∀ s p₀ p₁,
      followProtocol a₂ b₂ q r i = .alice s p₀ p₁ → a₁ s (r + i) = a₂ s (r + i))
    (hb : ∀ i < k, ∀ s p₀ p₁,
      followProtocol a₂ b₂ q r i = .bob s p₀ p₁ → b₁ s (r + i) = b₂ s (r + i)) :
    followProtocol a₁ b₁ q r k = followProtocol a₂ b₂ q r k := by
  induction k generalizing q r with
  | zero => rfl
  | succ k ih =>
    cases q with
    | output _ => rfl
    | alice s p₀ p₁ =>
      have h0 : a₁ s r = a₂ s r := by simpa using ha 0 (Nat.zero_lt_succ k) s p₀ p₁ rfl
      simp only [followProtocol, h0]
      refine ih _ (r + 1) (fun i hi s' q₀ q₁ hq => ?_) (fun i hi s' q₀ q₁ hq => ?_)
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using ha (i + 1) (Nat.succ_lt_succ hi) s' q₀ q₁ hq
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb (i + 1) (Nat.succ_lt_succ hi) s' q₀ q₁ hq
    | bob s p₀ p₁ =>
      have h0 : b₁ s r = b₂ s r := by simpa using hb 0 (Nat.zero_lt_succ k) s p₀ p₁ rfl
      simp only [followProtocol, h0]
      refine ih _ (r + 1) (fun i hi s' q₀ q₁ hq => ?_) (fun i hi s' q₀ q₁ hq => ?_)
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using ha (i + 1) (Nat.succ_lt_succ hi) s' q₀ q₁ hq
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb (i + 1) (Nat.succ_lt_succ hi) s' q₀ q₁ hq

/-- Compile `p : Protocol X Y Z` into a `2 * p.depth`-round alternating `NoisyProtocol`. -/
def ofProtocol (p : Protocol X Y Z) : NoisyProtocol X Y Bool Z (2 * p.depth) where
  speaker t := decide (t.val % 2 = 0)
  aliceSend t x view :=
    match followProtocol (fun s _ => s x)
        (fun _ r => if hr : r < t.val ∧ decide (r % 2 = 0) = false then
          view ⟨⟨r, Nat.lt_trans hr.1 t.isLt⟩, hr.1, hr.2⟩ else false)
        (p.alternate true) 0 t.val with
    | .alice send _ _ => send x
    | _ => false
  bobSend t y view :=
    match followProtocol
        (fun _ r => if hr : r < t.val ∧ decide (r % 2 = 0) = true then
          view ⟨⟨r, Nat.lt_trans hr.1 t.isLt⟩, hr.1, hr.2⟩ else false)
        (fun s _ => s y) (p.alternate true) 0 t.val with
    | .bob send _ _ => send y
    | _ => false
  aliceOutput x view :=
    defaultOutput (followProtocol (fun s _ => s x)
      (fun _ r => if hr : r < 2 * p.depth ∧ decide (r % 2 = 0) = false then
        view ⟨⟨r, hr.1⟩, hr.2⟩ else false)
      (p.alternate true) 0 (2 * p.depth))
  bobOutput y view :=
    defaultOutput (followProtocol
      (fun _ r => if hr : r < 2 * p.depth ∧ decide (r % 2 = 0) = true then
        view ⟨⟨r, hr.1⟩, hr.2⟩ else false)
      (fun s _ => s y) (p.alternate true) 0 (2 * p.depth))

/-- `ofProtocol p` alternates speakers starting with Alice at round `0`. -/
@[simp, scoped grind =]
theorem ofProtocol_speaker (p : Protocol X Y Z) (t : Fin (2 * p.depth)) :
    (ofProtocol p).speaker t = decide (t.val % 2 = 0) := by rfl

private theorem ofProtocol_follow_eq (p : Protocol X Y Z) (x : X) (y : Y) {k : ℕ}
    (hk : k ≤ 2 * p.depth)
    (hprev : ∀ (i : ℕ) (hi : i < k),
      ((ofProtocol p).run CausalChannel.id x y).sent ⟨i, Nat.lt_of_lt_of_le hi hk⟩ =
        match followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 i with
        | .alice send _ _ => send x
        | .bob send _ _ => send y
        | .output _ => false) :
    followProtocol (fun s _ => s x)
        (fun _ r =>
          if hr : r < k ∧ decide (r % 2 = 0) = false then
            ((ofProtocol p).run CausalChannel.id x y).sent ⟨r, Nat.lt_of_lt_of_le hr.1 hk⟩
          else false) (p.alternate true) 0 k =
      followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 k ∧
    followProtocol
        (fun _ r =>
          if hr : r < k ∧ decide (r % 2 = 0) = true then
            ((ofProtocol p).run CausalChannel.id x y).sent ⟨r, Nat.lt_of_lt_of_le hr.1 hk⟩
          else false) (fun s _ => s y) (p.alternate true) 0 k =
      followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 k := by
  have hq : (p.alternate true).Alternates true := Protocol.alternates_alternate p true
  have hpar : ∀ i b, xor true (decide (i % 2 = 1)) = b → decide (i % 2 = 0) = b := fun i b h => by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp_all
  constructor
  · refine followProtocol_congr _ _ _ _ _ 0 k (fun _ _ _ _ _ _ => rfl) fun i hi s p₀ p₁ hnd => ?_
    have hodd := hpar i false (hnd ▸ followProtocol_alternates (p.alternate true) x y hq 0 i).1
    rw [Nat.zero_add, dite_eq_left ⟨hi, hodd⟩, hprev i hi, hnd]
  · refine followProtocol_congr _ _ _ _ _ 0 k (fun i hi s p₀ p₁ hnd => ?_) (fun _ _ _ _ _ _ => rfl)
    have hev := hpar i true (hnd ▸ followProtocol_alternates (p.alternate true) x y hq 0 i).1
    rw [Nat.zero_add, dite_eq_left ⟨hi, hev⟩, hprev i hi, hnd]

private theorem ofProtocol_run_id_sent (p : Protocol X Y Z) (x : X) (y : Y)
    (t : Fin (2 * p.depth)) :
    ((ofProtocol p).run CausalChannel.id x y).sent t =
      match followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 t.val with
      | .alice send _ _ => send x
      | .bob send _ _ => send y
      | .output _ => false := by
  have hq : (p.alternate true).Alternates true := Protocol.alternates_alternate p true
  suffices h : ∀ (k : ℕ) (hk : k < 2 * p.depth),
      ((ofProtocol p).run CausalChannel.id x y).sent ⟨k, hk⟩ =
        match followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 k with
        | .alice send _ _ => send x
        | .bob send _ _ => send y
        | .output _ => false from h t.val t.isLt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rw [run_sent_apply]
    have halt := followProtocol_alternates (p.alternate true) x y hq 0 k
    have hEq := ofProtocol_follow_eq p x y hk.le fun i hi => ih i hi (Nat.lt_trans hi hk)
    rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
    · rw [ofProtocol_speaker, heven, decide_eq_true rfl, ite_eq_left rfl,
        run_received_eq_apply, CausalChannel.apply_id]
      refine (congrArg (fun q => match q with | .alice s _ _ => s x | _ => false) hEq.1).trans ?_
      cases hnd : followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 k with
      | output _ | alice _ _ _ => rfl
      | bob _ _ _ => exact absurd (hnd ▸ halt).1 (by simp [heven])
    · rw [ofProtocol_speaker, hodd, decide_eq_false Nat.one_ne_zero,
        ite_eq_right Bool.false_ne_true, run_received_eq_apply, CausalChannel.apply_id]
      refine (congrArg (fun q => match q with | .bob s _ _ => s y | _ => false) hEq.2).trans ?_
      cases hnd : followProtocol (fun s _ => s x) (fun s _ => s y) (p.alternate true) 0 k with
      | output _ | bob _ _ _ => rfl
      | alice _ _ _ => exact absurd (hnd ▸ halt).1 (by simp [hodd])

private theorem ofProtocol_run_id_outs (p : Protocol X Y Z) (x : X) (y : Y) :
    ((ofProtocol p).run CausalChannel.id x y).aliceOut = p.run x y ∧
      ((ofProtocol p).run CausalChannel.id x y).bobOut = p.run x y := by
  have hEq := ofProtocol_follow_eq p x y le_rfl fun i hi => ofProtocol_run_id_sent p x y ⟨i, hi⟩
  have hout := followProtocol_eq_output (p.alternate true) x y (r := 0)
    (Protocol.depth_alternate_le p true)
  refine ⟨?_, ?_⟩
  · rw [run_aliceOut, run_received_eq_apply, CausalChannel.apply_id]
    exact (congrArg defaultOutput hEq.1).trans (by rw [hout, defaultOutput, Protocol.run_alternate])
  · rw [run_bobOut, run_received_eq_apply, CausalChannel.apply_id]
    exact (congrArg defaultOutput hEq.2).trans (by rw [hout, defaultOutput, Protocol.run_alternate])

/-- Under the identity channel, Alice recovers `p.run x y` in `ofProtocol p`. -/
@[simp, scoped grind =]
theorem ofProtocol_run_id_aliceOut (p : Protocol X Y Z) (x : X) (y : Y) :
    ((ofProtocol p).run CausalChannel.id x y).aliceOut = p.run x y :=
  (ofProtocol_run_id_outs p x y).1

/-- Under the identity channel, Bob recovers `p.run x y` in `ofProtocol p`. -/
@[simp, scoped grind =]
theorem ofProtocol_run_id_bobOut (p : Protocol X Y Z) (x : X) (y : Y) :
    ((ofProtocol p).run CausalChannel.id x y).bobOut = p.run x y :=
  (ofProtocol_run_id_outs p x y).2

/-- Every deterministic protocol `p` compiles to a `0`-resilient `2 * p.depth`-round protocol. -/
theorem ofProtocol_resilientTo_zero (p : Protocol X Y Z) : (ofProtocol p).ResilientTo p.run 0 := by
  intro x y ch hcor
  rw [run_eq_run_id_of_corruptions_eq_zero (ofProtocol p) ch x y (Nat.le_zero.mp hcor)]
  exact ofProtocol_run_id_outs p x y

end NoisyProtocol

/-! ### Inline positive and negative boundary witnesses -/

-- Witness 1 (boundary `R = 0`): a zero-round protocol computes any constant function with budget 0.
private example :
    let P : NoisyProtocol Bool Bool Bool Bool 0 :=
      ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ _ => true, fun _ _ => true⟩
    P.ResilientTo (fun _ _ => true) 0 := fun _ _ _ _ => ⟨rfl, rfl⟩

-- Witness 2 (positive and negative witness for `AlternatingNoisyProtocol` at `R = 1`):
-- a 2-round alternating XOR protocol succeeds under 0 corruptions and fails under 1 corruption.
private example :
    let A : AlternatingNoisyProtocol Bool Bool Bool Bool 1 :=
      { aliceSend := fun _ x _ => x
        bobSend := fun _ y _ => y
        aliceOutput := fun x b => xor x (b 0)
        bobOutput := fun y a => xor (a 0) y }
    A.toNoisyProtocol.ResilientTo xor 0 ∧ ¬A.toNoisyProtocol.ResilientTo xor 1 := by
  intro A
  constructor
  · intro x y ch hcor
    rw [NoisyProtocol.run_eq_run_id_of_corruptions_eq_zero A.toNoisyProtocol ch x y
      (Nat.le_zero.mp hcor)]
    have hs0 := A.toNoisyProtocol_run_sent_even CausalChannel.id x y 0
    have hs1 := A.toNoisyProtocol_run_sent_odd CausalChannel.id x y 0
    simp only [AlternatingNoisyProtocol.toNoisyProtocol_run_aliceOut,
      AlternatingNoisyProtocol.toNoisyProtocol_run_bobOut, NoisyProtocol.run_received_eq_apply,
      CausalChannel.apply_id]
    exact ⟨by simpa [A] using congrArg (xor x) hs1, by simpa [A] using congrArg (xor · y) hs0⟩
  · intro hres
    let flip0 : CausalChannel Bool 2 :=
      CausalChannel.ofOblivious fun t s => if t.val = 0 then !s else s
    have hcor : (A.toNoisyProtocol.run flip0 false false).corruptions ≤ 1 := by
      rw [Execution.corruptions_eq, NoisyProtocol.run_received_eq_apply]
      refine (card_le_card (t := {(0 : Fin 2)}) fun t ht => ?_).trans (by simp)
      by_cases h0 : t = 0
      · exact mem_singleton.mpr h0
      · have hne := (mem_filter.mp ht).2
        simp [flip0, Fin.val_eq_zero_iff, h0] at hne
    have hbob := (hres false false flip0 hcor).2
    have hs0 := A.toNoisyProtocol_run_sent_even flip0 false false 0
    simp only [AlternatingNoisyProtocol.toNoisyProtocol_run_bobOut,
      NoisyProtocol.run_received_eq_apply, flip0, CausalChannel.apply_ofOblivious] at hbob
    dsimp only [A, flip0] at hbob hs0
    rw [hs0] at hbob
    simp at hbob

end Cslib.Communication.InteractiveCoding
