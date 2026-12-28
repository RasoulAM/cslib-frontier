/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Composition
public import CslibFrontier.Privacy.DifferentialPrivacy.Renyi
public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive privacy filters and cap-bounded budget-tracking odometers

In standard sequential composition (`adaptiveComposition`, [DworkRoth2014]), the privacy parameters
of round `i` are fixed in advance as a deterministic function of `i`. In pay-as-you-go adaptive
composition (studied in the privacy-filter and privacy-odometer literature of
Rogers–Roth–Ullman–Vadhan, Feldman–Zrnic, and Whitehouse–Ramdas–Rogers–Wu), an analyst inspects
the past transcript `tr` and chooses **both** the next mechanism `M tr : D → PMF R` **and** its
declared per-round privacy cost `cost tr : B`.

This module formalizes a discrete-`PMF` fixed-horizon (`k`-round) pay-as-you-go privacy filter and
its companion **cap-bounded (budget-tracking) odometer** over an arbitrary additive ordered budget
type `B`:

* `PrivacyOdometerState R B` pairs the transcript `transcript : List (Option R)` (most recent round
  first, with `some y` for executed rounds and `none` for skipped over-budget rounds) with the
  cumulative spent budget `spent : B`.
* `runPrivacyOdometerFrom M cost cap k st x` runs `k` further interactive rounds starting from
  state `st` against a pre-specified budget cap `cap`: at each round, if
  `st.spent + cost st.transcript ≤ cap` it runs `y ← M st.transcript x`, records `some y`, and
  charges `cost st.transcript`; otherwise it skips the dataset query, records `none`, and leaves
  `st.spent` unchanged so subsequent smaller queries can still fit within `cap` (a skip-and-continue
  semantics, in contrast to the permanent `HALT` rule of Rogers–Roth–Ullman–Vadhan).
* `runPrivacyOdometer` starts from the empty state `⟨[], 0⟩`, and `runPrivacyFilter` projects out
  the transcript.

Because `spent` equals the deterministic transcript-level accumulator `transcriptBudget cost tr`
everywhere in the support (`spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer`), the
cap-bounded odometer output is an exact deterministic post-processing of the filter transcript
(`runPrivacyOdometer_eq_map_runPrivacyFilter`) and, whenever `0 ≤ cap`, satisfies the hard budget
invariant `out.spent ≤ cap` everywhere in the support
(`spent_le_of_mem_support_runPrivacyOdometer`). When every nonempty prefix sum
`∑ i < j + 1, cost i` (`j < k`) of round-indexed costs fits within `cap`, `runPrivacyFilter`
recovers `adaptiveComposition` (`runPrivacyFilter_eq_map_adaptiveComposition`).

Privacy is proved at the pre-specified cap by backwards induction on the remaining number of rounds,
where the remaining budget `cap - spent` after an accepted round is deterministic given the
transcript prior to that round, allowing one-step reuse of `DifferentiallyPrivate.bind_pair`
[DworkRoth2014], `RenyiDifferentiallyPrivate.bind_pair` [Mironov2017], and
`ZeroConcentratedDP.bind_pair` [BunSteinke2016]:

* Adaptive `(ε, δ)`-DP filter & cap-bounded odometer (`differentiallyPrivate_runPrivacyOdometer`,
  `differentiallyPrivate_runPrivacyFilter`) and scalar pure `(ε, 0)`-DP specialization
  (`differentiallyPrivate_pure_runPrivacyOdometer`, `differentiallyPrivate_pure_runPrivacyFilter`).
* Adaptive `(α, γ)`-RDP filter & cap-bounded odometer
  (`renyiDifferentiallyPrivate_runPrivacyOdometer`, `renyiDifferentiallyPrivate_runPrivacyFilter`)
  for every finite order `1 < α`.
* Adaptive `ρ`-zCDP filter & cap-bounded odometer (`zeroConcentratedDP_runPrivacyOdometer`,
  `zeroConcentratedDP_runPrivacyFilter`), together with approximate `(ε, δ)`-DP adaptive filtering
  corollaries via `ZeroConcentratedDP.differentiallyPrivate` [BunSteinke2016] and
  `ZeroConcentratedDP.differentiallyPrivate_sharp` [CanonneKamathSteinke2020], as well as quadratic
  budget accounting `(ε tr) ^ 2 / 2` for adaptive pure-DP mechanisms giving `√k`-style scaling in
  the number of rounds `k` (`zeroConcentratedDP_runPrivacyOdometer_of_pure`,
  `differentiallyPrivate_runPrivacyFilter_of_pure_quadratic`).

**Scope and deviations from prior literature:** All results are library-original discrete-`PMF`
formulations over a fixed horizon of `k` rounds. In particular, `runPrivacyOdometer` is a
**cap-bounded (budget-tracking) odometer** (equivalently, the privacy filter with its cumulative
spend released) whose privacy guarantees hold at the pre-specified cap `cap`; it is **not** an
uncapped Rogers–Roth–Ullman–Vadhan valid privacy odometer (no pre-specified global budget, with a
high-probability ex-post bound on realized privacy loss), which is not formalized here. Likewise,
the filter uses skip-and-continue on over-budget rounds rather than permanent `HALT`, and no
continuous `Measure` model, unbounded stopping times, or martingale-based approximate-DP
advanced-composition filter for nonzero per-round `δ tr` is formalized.

## Main definitions

* `Cslib.Privacy.PrivacyOdometerState`: transcript and cumulative spent budget state.
* `Cslib.Privacy.transcriptBudget`: deterministic sum of declared costs of executed (`some`) rounds.
* `Cslib.Privacy.runPrivacyOdometerFrom`: `k`-round interactive cap-bounded privacy odometer from a
  given state.
* `Cslib.Privacy.runPrivacyOdometer`: `k`-round interactive cap-bounded privacy odometer from the
  empty state.
* `Cslib.Privacy.runPrivacyFilter`: `k`-round interactive privacy filter returning the transcript.

## Main results

* `Cslib.Privacy.runPrivacyOdometerFrom_add`: semigroup law for composing consecutive sessions.
* `Cslib.Privacy.spent_le_of_mem_support_runPrivacyOdometer`,
  `Cslib.Privacy.transcriptBudget_le_of_mem_support_runPrivacyFilter`: deterministic budget cap
  invariant everywhere in the support (for `0 ≤ cap`).
* `Cslib.Privacy.spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer`,
  `Cslib.Privacy.runPrivacyOdometer_eq_map_runPrivacyFilter`: exact odometer accounting and
  post-processing equivalence with `runPrivacyFilter`.
* `Cslib.Privacy.runPrivacyFilter_eq_map_adaptiveComposition`: recovery of `adaptiveComposition`
  when all nonempty prefix sums of round-indexed budgets fit within `cap`.
* `Cslib.Privacy.differentiallyPrivate_runPrivacyOdometer`,
  `Cslib.Privacy.differentiallyPrivate_runPrivacyFilter`,
  `Cslib.Privacy.differentiallyPrivate_pure_runPrivacyOdometer`,
  `Cslib.Privacy.differentiallyPrivate_pure_runPrivacyFilter`: adaptive `(ε, δ)`-DP and pure-DP
  privacy filters and cap-bounded odometers.
* `Cslib.Privacy.renyiDifferentiallyPrivate_runPrivacyOdometer`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_runPrivacyFilter`: adaptive `(α, γ)`-RDP privacy
  filters and cap-bounded odometers.
* `Cslib.Privacy.zeroConcentratedDP_runPrivacyOdometer`,
  `Cslib.Privacy.zeroConcentratedDP_runPrivacyFilter`,
  `Cslib.Privacy.differentiallyPrivate_runPrivacyFilter_of_zcdp`,
  `Cslib.Privacy.differentiallyPrivate_sharp_runPrivacyFilter_of_zcdp`,
  `Cslib.Privacy.zeroConcentratedDP_runPrivacyOdometer_of_pure`,
  `Cslib.Privacy.differentiallyPrivate_runPrivacyFilter_of_pure_quadratic`: adaptive zCDP privacy
  filters, cap-bounded odometers, and approximate `(ε, δ)`-DP pay-as-you-go conversions (including
  quadratic pure-DP budget accounting).

## References

* [BunSteinke2016]
* [CanonneKamathSteinke2020]
* [DworkRoth2014]
* [Mironov2017]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u v w

/-- State and output record of a cap-bounded (budget-tracking) privacy odometer: the transcript of
round outcomes (`some y` when executed, `none` when skipped over budget, most recent first) paired
with the cumulative spent privacy budget. -/
structure PrivacyOdometerState (R : Type v) (B : Type w) where
  /-- Transcript of round outcomes, most recent round first. -/
  transcript : List (Option R)
  /-- Cumulative privacy budget spent across executed rounds. -/
  spent : B

section Combinator

variable {D : Type u} {R : Type v} {B : Type w}

/-- Deterministic cumulative privacy budget charged to the executed (`some`) rounds of a transcript
`tr` (most recent round first) under per-round cost function `cost`. -/
def transcriptBudget [Zero B] [Add B] (cost : List (Option R) → B) : List (Option R) → B
  | [] => 0
  | some _ :: rest => transcriptBudget cost rest + cost rest
  | none :: rest => transcriptBudget cost rest

@[simp] theorem transcriptBudget_nil [Zero B] [Add B] (cost : List (Option R) → B) :
    transcriptBudget cost [] = 0 := by
  rfl

@[simp] theorem transcriptBudget_cons_some [Zero B] [Add B] (cost : List (Option R) → B)
    (y : R) (rest : List (Option R)) :
    transcriptBudget cost (some y :: rest) = transcriptBudget cost rest + cost rest := by
  rfl

@[simp] theorem transcriptBudget_cons_none [Zero B] [Add B] (cost : List (Option R) → B)
    (rest : List (Option R)) :
    transcriptBudget cost (none :: rest) = transcriptBudget cost rest := by
  rfl

/-- `transcriptBudget` is nonnegative whenever every prefix cost is nonnegative. -/
theorem transcriptBudget_nonneg [AddMonoid B] [Preorder B] [AddLeftMono B]
    {cost : List (Option R) → B} (hcost : ∀ tr, 0 ≤ cost tr) :
    ∀ tr : List (Option R), 0 ≤ transcriptBudget cost tr
  | [] => le_rfl
  | some _ :: rest => by
    rw [transcriptBudget_cons_some]
    exact (transcriptBudget_nonneg hcost rest).trans
      (by simpa only [add_zero] using add_le_add_right (hcost rest) (transcriptBudget cost rest))
  | none :: rest => transcriptBudget_nonneg hcost rest

/-- Run `k` further pay-as-you-go interactive rounds of a cap-bounded (budget-tracking) adaptive
privacy odometer from state `st` against a pre-specified budget cap `cap`. When
`st.spent + cost st.transcript ≤ cap`, the round executes `M st.transcript x`, prepends `some y`,
and adds `cost st.transcript` to `st.spent`; otherwise it skips the query, prepends `none`, and
preserves `st.spent` (skip-and-continue semantics, unlike permanent `HALT`). This is a cap-bounded
filter releasing its cumulative spend, not an uncapped valid privacy odometer. -/
noncomputable def runPrivacyOdometerFrom [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B) :
    ℕ → PrivacyOdometerState R B → D → PMF (PrivacyOdometerState R B)
  | 0, st, _ => PMF.pure st
  | k + 1, st, x =>
    open Classical in
    if st.spent + cost st.transcript ≤ cap then
      (M st.transcript x).bind fun y =>
        runPrivacyOdometerFrom M cost cap k
          ⟨some y :: st.transcript, st.spent + cost st.transcript⟩ x
    else
      runPrivacyOdometerFrom M cost cap k ⟨none :: st.transcript, st.spent⟩ x

theorem runPrivacyOdometerFrom_zero [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (st : PrivacyOdometerState R B) (x : D) :
    runPrivacyOdometerFrom M cost cap 0 st x = PMF.pure st := by
  rfl

theorem runPrivacyOdometerFrom_succ_of_le [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (st : PrivacyOdometerState R B) (x : D)
    (hfit : st.spent + cost st.transcript ≤ cap) :
    runPrivacyOdometerFrom M cost cap (k + 1) st x =
      (M st.transcript x).bind fun y =>
        runPrivacyOdometerFrom M cost cap k
          ⟨some y :: st.transcript, st.spent + cost st.transcript⟩ x := by
  classical
  simp only [runPrivacyOdometerFrom, hfit, ↓reduceIte]

theorem runPrivacyOdometerFrom_succ_of_not_le [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (st : PrivacyOdometerState R B) (x : D)
    (hfit : ¬ st.spent + cost st.transcript ≤ cap) :
    runPrivacyOdometerFrom M cost cap (k + 1) st x =
      runPrivacyOdometerFrom M cost cap k ⟨none :: st.transcript, st.spent⟩ x := by
  classical
  simp only [runPrivacyOdometerFrom, hfit, ↓reduceIte]

/-- Semigroup law for `runPrivacyOdometerFrom`: running `k₁ + k₂` rounds from `st` equals running
`k₁` rounds and then continuing for `k₂` rounds from the resulting odometer state. -/
theorem runPrivacyOdometerFrom_add [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k₁ k₂ : ℕ) (st : PrivacyOdometerState R B) (x : D) :
    runPrivacyOdometerFrom M cost cap (k₁ + k₂) st x =
      (runPrivacyOdometerFrom M cost cap k₁ st x).bind fun st' =>
        runPrivacyOdometerFrom M cost cap k₂ st' x := by
  induction k₁ generalizing st with
  | zero =>
    rw [zero_add, runPrivacyOdometerFrom_zero, PMF.pure_bind]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    by_cases hfit : st.spent + cost st.transcript ≤ cap
    · rw [runPrivacyOdometerFrom_succ_of_le M cost cap (k₁ + k₂) st x hfit,
        runPrivacyOdometerFrom_succ_of_le M cost cap k₁ st x hfit, PMF.bind_bind]
      exact congrArg (PMF.bind (M st.transcript x)) (funext fun y => ih _)
    · rw [runPrivacyOdometerFrom_succ_of_not_le M cost cap (k₁ + k₂) st x hfit,
        runPrivacyOdometerFrom_succ_of_not_le M cost cap k₁ st x hfit]
      exact ih _

/-- `k`-round adaptive cap-bounded (budget-tracking) privacy odometer starting from the empty
transcript and zero spent budget. Releases the filtered transcript paired with its cumulative spent
budget up to the pre-specified `cap` (not an uncapped ex-post privacy odometer). -/
noncomputable def runPrivacyOdometer [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) : PMF (PrivacyOdometerState R B) :=
  runPrivacyOdometerFrom M cost cap k ⟨[], 0⟩ x

theorem runPrivacyOdometer_def [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) :
    runPrivacyOdometer M cost cap k x =
      runPrivacyOdometerFrom M cost cap k ⟨[], 0⟩ x := by
  rfl

theorem runPrivacyOdometer_zero [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B) (x : D) :
    runPrivacyOdometer M cost cap 0 x = PMF.pure ⟨[], 0⟩ := by
  rfl

/-- Forward step law for `runPrivacyOdometer`: `k + 1` rounds equals `k` rounds followed by one
further budgeted step from the resulting odometer state. -/
theorem runPrivacyOdometer_succ [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) :
    runPrivacyOdometer M cost cap (k + 1) x =
      (runPrivacyOdometer M cost cap k x).bind fun st =>
        runPrivacyOdometerFrom M cost cap 1 st x := by
  exact runPrivacyOdometerFrom_add M cost cap k 1 ⟨[], 0⟩ x

/-- `k`-round adaptive privacy filter returning only the transcript of `Option R` round outcomes. -/
noncomputable def runPrivacyFilter [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) : PMF (List (Option R)) :=
  (runPrivacyOdometer M cost cap k x).map PrivacyOdometerState.transcript

theorem runPrivacyFilter_def [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) :
    runPrivacyFilter M cost cap k x =
      (runPrivacyOdometer M cost cap k x).map PrivacyOdometerState.transcript := by
  rfl

theorem runPrivacyFilter_zero [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B) (x : D) :
    runPrivacyFilter M cost cap 0 x = PMF.pure [] := by
  rw [runPrivacyFilter_def, runPrivacyOdometer_zero, PMF.pure_map]

end Combinator

section Invariants

variable {D : Type u} {R : Type v} {B : Type w}

/-- Deterministic budget-cap invariant from any initial state `st` with `st.spent ≤ cap`: every
state in the support of `runPrivacyOdometerFrom` satisfies `out.spent ≤ cap`. -/
theorem spent_le_of_mem_support_runPrivacyOdometerFrom [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (st : PrivacyOdometerState R B) (x : D) (hst : st.spent ≤ cap)
    {out : PrivacyOdometerState R B}
    (hout : out ∈ (runPrivacyOdometerFrom M cost cap k st x).support) :
    out.spent ≤ cap := by
  induction k generalizing st with
  | zero =>
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff] at hout
    exact hout ▸ hst
  | succ k ih =>
    by_cases hfit : st.spent + cost st.transcript ≤ cap
    · rw [runPrivacyOdometerFrom_succ_of_le M cost cap k st x hfit, PMF.support_bind,
        Set.mem_iUnion] at hout
      obtain ⟨y, hy⟩ := hout
      rw [Set.mem_iUnion] at hy
      obtain ⟨_, hout'⟩ := hy
      exact ih _ hfit hout'
    · rw [runPrivacyOdometerFrom_succ_of_not_le M cost cap k st x hfit] at hout
      exact ih ⟨none :: st.transcript, st.spent⟩ hst hout

/-- Deterministic budget-cap invariant: whenever `0 ≤ cap`, every outcome in the support of
`runPrivacyOdometer` satisfies `out.spent ≤ cap`. -/
theorem spent_le_of_mem_support_runPrivacyOdometer [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) {cap : B}
    (hcap : 0 ≤ cap) (k : ℕ) (x : D) {out : PrivacyOdometerState R B}
    (hout : out ∈ (runPrivacyOdometer M cost cap k x).support) :
    out.spent ≤ cap :=
  spent_le_of_mem_support_runPrivacyOdometerFrom M cost cap k ⟨[], 0⟩ x hcap hout

/-- Exact odometer accounting from any consistent initial state: if
`st.spent = transcriptBudget cost st.transcript`, the same identity holds everywhere in the
support of `runPrivacyOdometerFrom`. -/
theorem spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometerFrom [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (st : PrivacyOdometerState R B) (x : D)
    (hst : st.spent = transcriptBudget cost st.transcript)
    {out : PrivacyOdometerState R B}
    (hout : out ∈ (runPrivacyOdometerFrom M cost cap k st x).support) :
    out.spent = transcriptBudget cost out.transcript := by
  induction k generalizing st with
  | zero =>
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff] at hout
    exact hout ▸ hst
  | succ k ih =>
    by_cases hfit : st.spent + cost st.transcript ≤ cap
    · rw [runPrivacyOdometerFrom_succ_of_le M cost cap k st x hfit, PMF.support_bind,
        Set.mem_iUnion] at hout
      obtain ⟨y, hy⟩ := hout
      rw [Set.mem_iUnion] at hy
      obtain ⟨_, hout'⟩ := hy
      exact ih ⟨some y :: st.transcript, st.spent + cost st.transcript⟩
        (by rw [transcriptBudget_cons_some, hst]) hout'
    · rw [runPrivacyOdometerFrom_succ_of_not_le M cost cap k st x hfit] at hout
      exact ih ⟨none :: st.transcript, st.spent⟩ (by rw [transcriptBudget_cons_none, hst]) hout

/-- Exact odometer accounting: everywhere in the support of `runPrivacyOdometer`, `out.spent`
equals `transcriptBudget cost out.transcript`. -/
theorem spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) {out : PrivacyOdometerState R B}
    (hout : out ∈ (runPrivacyOdometer M cost cap k x).support) :
    out.spent = transcriptBudget cost out.transcript :=
  spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometerFrom M cost cap k ⟨[], 0⟩ x rfl hout

/-- Every transcript in the support of `runPrivacyFilter` has cumulative executed budget at most
`cap`. -/
theorem transcriptBudget_le_of_mem_support_runPrivacyFilter [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) {cap : B}
    (hcap : 0 ≤ cap) (k : ℕ) (x : D) {tr : List (Option R)}
    (htr : tr ∈ (runPrivacyFilter M cost cap k x).support) :
    transcriptBudget cost tr ≤ cap := by
  rw [runPrivacyFilter_def, PMF.support_map] at htr
  obtain ⟨out, hout, rfl⟩ := htr
  rw [← spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer M cost cap k x hout]
  exact spent_le_of_mem_support_runPrivacyOdometer M cost hcap k x hout

/-- Every output state of `runPrivacyOdometerFrom` extends the transcript length by exactly `k`. -/
theorem length_transcript_of_mem_support_runPrivacyOdometerFrom [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (st : PrivacyOdometerState R B) (x : D) {out : PrivacyOdometerState R B}
    (hout : out ∈ (runPrivacyOdometerFrom M cost cap k st x).support) :
    out.transcript.length = st.transcript.length + k := by
  induction k generalizing st with
  | zero =>
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff] at hout
    rw [hout, add_zero]
  | succ k ih =>
    by_cases hfit : st.spent + cost st.transcript ≤ cap
    · rw [runPrivacyOdometerFrom_succ_of_le M cost cap k st x hfit, PMF.support_bind,
        Set.mem_iUnion] at hout
      obtain ⟨y, hy⟩ := hout
      rw [Set.mem_iUnion] at hy
      obtain ⟨_, hout'⟩ := hy
      have hlen := ih ⟨some y :: st.transcript, st.spent + cost st.transcript⟩ hout'
      simp only [List.length_cons] at hlen
      omega
    · rw [runPrivacyOdometerFrom_succ_of_not_le M cost cap k st x hfit] at hout
      have hlen := ih ⟨none :: st.transcript, st.spent⟩ hout
      simp only [List.length_cons] at hlen
      omega

/-- Every outcome in the support of `runPrivacyOdometer` has transcript length `k`. -/
theorem length_transcript_of_mem_support_runPrivacyOdometer [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) {out : PrivacyOdometerState R B}
    (hout : out ∈ (runPrivacyOdometer M cost cap k x).support) :
    out.transcript.length = k := by
  simpa only [List.length_nil, zero_add] using
    length_transcript_of_mem_support_runPrivacyOdometerFrom M cost cap k ⟨[], 0⟩ x hout

/-- Every transcript in the support of `runPrivacyFilter` has length `k`. -/
theorem length_of_mem_support_runPrivacyFilter [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) {tr : List (Option R)}
    (htr : tr ∈ (runPrivacyFilter M cost cap k x).support) :
    tr.length = k := by
  rw [runPrivacyFilter_def, PMF.support_map] at htr
  obtain ⟨out, hout, rfl⟩ := htr
  exact length_transcript_of_mem_support_runPrivacyOdometer M cost cap k x hout

/-- Exact equivalence between the privacy odometer and the privacy filter: releasing the cumulative
spent budget is a deterministic post-processing of the transcript via `transcriptBudget`. -/
theorem runPrivacyOdometer_eq_map_runPrivacyFilter [Zero B] [Add B] [LE B]
    (M : List (Option R) → D → PMF R) (cost : List (Option R) → B) (cap : B)
    (k : ℕ) (x : D) :
    runPrivacyOdometer M cost cap k x =
      (runPrivacyFilter M cost cap k x).map fun tr => ⟨tr, transcriptBudget cost tr⟩ := by
  rw [runPrivacyFilter_def, PMF.map_comp]
  symm
  rw [PMF.map]
  conv_rhs => rw [← PMF.bind_pure (runPrivacyOdometer M cost cap k x)]
  refine Probability.PMF.bind_congr_on_support (runPrivacyOdometer M cost cap k x) _ _
    fun out hout => ?_
  have hsp := spent_eq_transcriptBudget_of_mem_support_runPrivacyOdometer M cost cap k x hout
  cases out with
  | mk tr sp =>
    dsimp only [Function.comp_apply] at hsp ⊢
    rw [hsp]

/-- Recovery of `adaptiveComposition`: when every nonempty prefix sum `∑ i < j + 1, cost i`
(`j < k`) of round-indexed budgets fits within `cap`, every round is accepted and
`runPrivacyFilter` equals `(adaptiveComposition M k x).map (List.map some)`. -/
theorem runPrivacyFilter_eq_map_adaptiveComposition
    [AddCommMonoid B] [LE B]
    (M : List R → D → PMF R) (cost : ℕ → B) {cap : B}
    (k : ℕ) (hsum : ∀ j < k, ∑ i ∈ Finset.range (j + 1), cost i ≤ cap) (x : D) :
    runPrivacyFilter (fun tr => M (tr.filterMap id)) (fun tr => cost tr.length) cap k x =
      (adaptiveComposition M k x).map (List.map some) := by
  suffices hodo :
      runPrivacyOdometer (fun tr => M (tr.filterMap id)) (fun tr => cost tr.length) cap k x =
        (adaptiveComposition M k x).map fun l =>
          ⟨l.map some, ∑ i ∈ Finset.range k, cost i⟩ by
    rw [runPrivacyFilter_def, hodo, PMF.map_comp]
    rfl
  induction k with
  | zero =>
    rw [runPrivacyOdometer_zero, adaptiveComposition_zero, PMF.pure_map]
    simp only [List.map_nil, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    have hsum_k : ∀ j < k, ∑ i ∈ Finset.range (j + 1), cost i ≤ cap :=
      fun j hj => hsum j (Nat.lt_succ_of_lt hj)
    rw [runPrivacyOdometer_succ, ih hsum_k, adaptiveComposition_succ, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support (adaptiveComposition M k x) _ _ fun l hl => ?_
    have hlen : l.length = k := length_of_mem_support_adaptiveComposition M k x hl
    have hfit :
        (∑ i ∈ Finset.range k, cost i) + cost (l.map some).length ≤ cap := by
      simpa only [List.length_map, hlen, ← Finset.sum_range_succ] using hsum k k.lt_succ_self
    dsimp only [Function.comp_apply]
    rw [runPrivacyOdometerFrom_succ_of_le _ _ _ 0 _ x hfit]
    have hfm : (l.map some).filterMap id = l := by
      simp only [List.filterMap_map, Function.comp_def, id_eq, List.filterMap_some]
    rw [hfm, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support (M l x) _ _ fun y _ => ?_
    rw [runPrivacyOdometerFrom_zero, PMF.pure_map]
    simp only [List.map_cons, List.length_map, hlen, Finset.sum_range_succ]

end Invariants

section Privacy

variable {D : Type u} {R : Type v}

/-- Shared backwards-induction engine for privacy of `runPrivacyOdometerFrom`: any property `P`
indexed by the current spent budget that holds on constant mechanisms at `st.spent ≤ cap` and is
preserved by one accepted adaptive round (in paired `bind` + `map Prod.snd` form) holds for
`runPrivacyOdometerFrom`. -/
private theorem runPrivacyOdometerFrom_ind {B : Type} [Add B] [LE B]
    {M : List (Option R) → D → PMF R} {cost : List (Option R) → B} {cap : B} {n : ℕ}
    (P : (D → PMF (PrivacyOdometerState R B)) → B → Prop)
    (hconst : ∀ st : PrivacyOdometerState R B, st.spent ≤ cap →
      P (fun _ => PMF.pure st) st.spent)
    (hstep : ∀ (st : PrivacyOdometerState R B) (K : R → D → PMF (PrivacyOdometerState R B)),
      st.spent ≤ cap →
      st.spent + cost st.transcript ≤ cap →
      st.transcript.length < n →
      (∀ y, P (K y) (st.spent + cost st.transcript)) →
      P (fun x => (do
        let y ← M st.transcript x
        let out ← K y x
        return (y, out)).map Prod.snd) st.spent) :
    ∀ (k : ℕ) (st : PrivacyOdometerState R B),
      st.spent ≤ cap → st.transcript.length + k ≤ n →
      P (runPrivacyOdometerFrom M cost cap k st) st.spent := by
  intro k
  induction k with
  | zero =>
    intro st hspent _
    exact hconst st hspent
  | succ k ih =>
    intro st hspent hlen
    by_cases hfit : st.spent + cost st.transcript ≤ cap
    · have heq :
          runPrivacyOdometerFrom M cost cap (k + 1) st =
            fun x => (do
              let y ← M st.transcript x
              let out ← runPrivacyOdometerFrom M cost cap k
                ⟨some y :: st.transcript, st.spent + cost st.transcript⟩ x
              return (y, out)).map Prod.snd := funext fun x => by
        rw [runPrivacyOdometerFrom_succ_of_le M cost cap k st x hfit]
        exact (Probability.PMF.map_snd_bind_pair (M st.transcript x) _).symm
      rw [heq]
      refine hstep st _ hspent hfit (by omega) fun y => ih _ hfit ?_
      simp only [List.length_cons]
      omega
    · have heq :
          runPrivacyOdometerFrom M cost cap (k + 1) st =
            runPrivacyOdometerFrom M cost cap k ⟨none :: st.transcript, st.spent⟩ :=
        funext fun x => runPrivacyOdometerFrom_succ_of_not_le M cost cap k st x hfit
      rw [heq]
      refine ih _ hspent ?_
      simp only [List.length_cons]
      omega

private theorem differentiallyPrivate_const {Adj : D → D → Prop} {α : Type*}
    (a : α) {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ≥0∞) :
    DifferentiallyPrivate Adj (fun _ => PMF.pure a) ε δ := by
  intro _ _ _ S
  have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  calc (PMF.pure a).toOuterMeasure S
      = 1 * (PMF.pure a).toOuterMeasure S := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * (PMF.pure a).toOuterMeasure S :=
        mul_le_mul_left hexp _
    _ ≤ ENNReal.ofReal (Real.exp ε) * (PMF.pure a).toOuterMeasure S + δ := le_self_add

/-- **Adaptive `(ε, δ)`-DP cap-bounded privacy odometer**: if `0 ≤ εCap` and every round mechanism
`M tr` (`tr.length < k`) is `(ε tr, δ tr)`-differentially private (with parameters chosen
adaptively from the transcript `tr`), then the `k`-round cap-bounded budget-tracking odometer
capped at `(εCap, δCap)` is `(εCap, δCap)`-differentially private at that fixed cap (not an
uncapped ex-post valid privacy odometer). -/
theorem differentiallyPrivate_runPrivacyOdometer
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ε : List (Option R) → ℝ} {δ : List (Option R) → ℝ≥0∞}
    {εCap : ℝ} {δCap : ℝ≥0∞}
    (hεCap : 0 ≤ εCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      DifferentiallyPrivate Adj (M tr) (ε tr) (δ tr)) :
    DifferentiallyPrivate Adj
      (runPrivacyOdometer M (fun tr => (ε tr, δ tr)) (εCap, δCap) k)
      εCap δCap := by
  rcases eq_or_ne δCap ⊤ with rfl | hδCap
  · intro _ _ _ _
    simp only [add_top, le_top]
  have h := runPrivacyOdometerFrom_ind (B := ℝ × ℝ≥0∞) (M := M) (cost := fun tr => (ε tr, δ tr))
    (cap := (εCap, δCap)) (n := k)
    (P := fun F sp => DifferentiallyPrivate Adj F (εCap - sp.1) (δCap - sp.2))
    (fun st (hspent : st.spent.1 ≤ εCap ∧ st.spent.2 ≤ δCap) =>
      differentiallyPrivate_const st (sub_nonneg.mpr hspent.1) _)
    (fun st K _ (hfit : st.spent.1 + ε st.transcript ≤ εCap ∧ st.spent.2 + δ st.transcript ≤ δCap)
        hlen hK => by
      convert ((hM st.transcript hlen).bind_pair hK).map Prod.snd using 1
      · simp only [Prod.fst_add]
        ring
      · have hsp_top : st.spent.2 ≠ ⊤ :=
          ne_top_of_le_ne_top hδCap (le_self_add.trans hfit.2)
        symm
        rw [Prod.snd_add, tsub_add_eq_tsub_tsub,
          add_tsub_cancel_of_le (ENNReal.le_sub_of_add_le_left hsp_top hfit.2)])
    k ⟨[], 0⟩ ⟨hεCap, zero_le⟩ (by simp only [List.length_nil, zero_add, le_rfl])
  change DifferentiallyPrivate Adj
    (runPrivacyOdometerFrom M (fun tr => (ε tr, δ tr)) (εCap, δCap) k ⟨[], 0⟩) εCap δCap
  simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero, tsub_zero] using h

/-- **Adaptive `(ε, δ)`-DP privacy filter**: if `0 ≤ εCap` and every round mechanism `M tr`
(`tr.length < k`) is `(ε tr, δ tr)`-differentially private, then the `k`-round filtered transcript
capped at `(εCap, δCap)` is `(εCap, δCap)`-differentially private. -/
theorem differentiallyPrivate_runPrivacyFilter
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ε : List (Option R) → ℝ} {δ : List (Option R) → ℝ≥0∞}
    {εCap : ℝ} {δCap : ℝ≥0∞}
    (hεCap : 0 ≤ εCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      DifferentiallyPrivate Adj (M tr) (ε tr) (δ tr)) :
    DifferentiallyPrivate Adj
      (runPrivacyFilter M (fun tr => (ε tr, δ tr)) (εCap, δCap) k)
      εCap δCap :=
  (differentiallyPrivate_runPrivacyOdometer hεCap k hM).map PrivacyOdometerState.transcript

/-- **Adaptive pure `(ε, 0)`-DP cap-bounded privacy odometer** (scalar real budget `B = ℝ`): if
`0 ≤ εCap` and every round mechanism `M tr` (`tr.length < k`) is `(ε tr, 0)`-differentially
private, then the `k`-round scalar cap-bounded odometer capped at `εCap` is
`(εCap, 0)`-differentially private at that fixed cap. -/
theorem differentiallyPrivate_pure_runPrivacyOdometer
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ε : List (Option R) → ℝ} {εCap : ℝ}
    (hεCap : 0 ≤ εCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      DifferentiallyPrivate Adj (M tr) (ε tr) 0) :
    DifferentiallyPrivate Adj (runPrivacyOdometer M ε εCap k) εCap 0 := by
  have h := runPrivacyOdometerFrom_ind (M := M) (cost := ε) (cap := εCap) (n := k)
    (P := fun F sp => DifferentiallyPrivate Adj F (εCap - sp) 0)
    (fun st hspent => differentiallyPrivate_const st (sub_nonneg.mpr hspent) 0)
    (fun st K _ _ hlen hK => by
      convert ((hM st.transcript hlen).bind_pair hK).map Prod.snd using 1
      · ring
      · rw [add_zero])
    k ⟨[], 0⟩ hεCap (by simp only [List.length_nil, zero_add, le_rfl])
  change DifferentiallyPrivate Adj (runPrivacyOdometerFrom M ε εCap k ⟨[], 0⟩) εCap 0
  simpa only [sub_zero] using h

/-- **Adaptive pure `(ε, 0)`-DP privacy filter** (scalar real budget `B = ℝ`). -/
theorem differentiallyPrivate_pure_runPrivacyFilter
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ε : List (Option R) → ℝ} {εCap : ℝ}
    (hεCap : 0 ≤ εCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      DifferentiallyPrivate Adj (M tr) (ε tr) 0) :
    DifferentiallyPrivate Adj (runPrivacyFilter M ε εCap k) εCap 0 :=
  (differentiallyPrivate_pure_runPrivacyOdometer hεCap k hM).map PrivacyOdometerState.transcript

/-- **Adaptive `(α, γ)`-Rényi DP cap-bounded privacy odometer**: for any finite order `1 < α` and
budget cap `0 ≤ γCap`, if every round mechanism `M tr` (`tr.length < k`) is `(α, γ tr)`-Rényi
differentially private (with `γ tr` chosen adaptively from `tr`), then the `k`-round cap-bounded
odometer capped at `γCap` is `(α, γCap)`-Rényi differentially private at that fixed cap. -/
theorem renyiDifferentiallyPrivate_runPrivacyOdometer
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {γ : List (Option R) → ℝ} {α γCap : ℝ}
    (hα : 1 < α) (hγCap : 0 ≤ γCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      RenyiDifferentiallyPrivate Adj (M tr) α (γ tr)) :
    RenyiDifferentiallyPrivate Adj (runPrivacyOdometer M γ γCap k) α γCap := by
  have h := runPrivacyOdometerFrom_ind (M := M) (cost := γ) (cap := γCap) (n := k)
    (P := fun F sp => RenyiDifferentiallyPrivate Adj F α (γCap - sp))
    (fun st hspent => ⟨hα, sub_nonneg.mpr hspent, fun _ _ _ => by
      simp only [Probability.PMF.renyiDiv_self, zero_le]⟩)
    (fun st K _ hfit hlen hK => by
      convert ((hM st.transcript hlen).bind_pair (sub_nonneg.mpr hfit) hK).map Prod.snd using 1
      ring)
    k ⟨[], 0⟩ hγCap (by simp only [List.length_nil, zero_add, le_rfl])
  change RenyiDifferentiallyPrivate Adj (runPrivacyOdometerFrom M γ γCap k ⟨[], 0⟩) α γCap
  simpa only [sub_zero] using h

/-- **Adaptive `(α, γ)`-Rényi DP privacy filter**: for `1 < α` and `0 ≤ γCap`, the `k`-round
filtered transcript capped at `γCap` is `(α, γCap)`-Rényi differentially private. -/
theorem renyiDifferentiallyPrivate_runPrivacyFilter
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {γ : List (Option R) → ℝ} {α γCap : ℝ}
    (hα : 1 < α) (hγCap : 0 ≤ γCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      RenyiDifferentiallyPrivate Adj (M tr) α (γ tr)) :
    RenyiDifferentiallyPrivate Adj (runPrivacyFilter M γ γCap k) α γCap :=
  (renyiDifferentiallyPrivate_runPrivacyOdometer hα hγCap k hM).map PrivacyOdometerState.transcript

/-- **Adaptive `ρ`-zCDP cap-bounded privacy odometer**: for any budget cap `0 ≤ ρCap`, if every
round mechanism `M tr` (`tr.length < k`) satisfies `ρ tr`-zCDP (with `ρ tr` chosen adaptively from
`tr`), then the `k`-round cap-bounded odometer capped at `ρCap` satisfies `ρCap`-zCDP at that fixed
cap. -/
theorem zeroConcentratedDP_runPrivacyOdometer
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ρ : List (Option R) → ℝ} {ρCap : ℝ}
    (hρCap : 0 ≤ ρCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      ZeroConcentratedDP Adj (M tr) (ρ tr)) :
    ZeroConcentratedDP Adj (runPrivacyOdometer M ρ ρCap k) ρCap := by
  have h := runPrivacyOdometerFrom_ind (M := M) (cost := ρ) (cap := ρCap) (n := k)
    (P := fun F sp => ZeroConcentratedDP Adj F (ρCap - sp))
    (fun st hspent => (ZeroConcentratedDP.const (PMF.pure st)).mono (sub_nonneg.mpr hspent))
    (fun st K _ hfit hlen hK => by
      convert ((hM st.transcript hlen).bind_pair (sub_nonneg.mpr hfit) hK).map Prod.snd using 1
      ring)
    k ⟨[], 0⟩ hρCap (by simp only [List.length_nil, zero_add, le_rfl])
  change ZeroConcentratedDP Adj (runPrivacyOdometerFrom M ρ ρCap k ⟨[], 0⟩) ρCap
  simpa only [sub_zero] using h

/-- **Adaptive `ρ`-zCDP privacy filter**: for `0 ≤ ρCap`, the `k`-round filtered transcript capped
at `ρCap` satisfies `ρCap`-zCDP. -/
theorem zeroConcentratedDP_runPrivacyFilter
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ρ : List (Option R) → ℝ} {ρCap : ℝ}
    (hρCap : 0 ≤ ρCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      ZeroConcentratedDP Adj (M tr) (ρ tr)) :
    ZeroConcentratedDP Adj (runPrivacyFilter M ρ ρCap k) ρCap :=
  (zeroConcentratedDP_runPrivacyOdometer hρCap k hM).map PrivacyOdometerState.transcript

/-- **Approximate `(ε, δ)`-DP adaptive privacy filter from zCDP**: composing the adaptive zCDP
privacy filter with `ZeroConcentratedDP.differentiallyPrivate` [BunSteinke2016] gives an adaptive
pay-as-you-go `(ρCap + 2 * √(ρCap * log (1 / δ)), ofReal δ)`-differentially private filter for
every `0 < δ`. -/
theorem differentiallyPrivate_runPrivacyFilter_of_zcdp
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ρ : List (Option R) → ℝ} {ρCap δ : ℝ}
    (hρCap : 0 ≤ ρCap) (hδ : 0 < δ) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      ZeroConcentratedDP Adj (M tr) (ρ tr)) :
    DifferentiallyPrivate Adj (runPrivacyFilter M ρ ρCap k)
      (ρCap + 2 * Real.sqrt (ρCap * Real.log (1 / δ))) (ENNReal.ofReal δ) :=
  (zeroConcentratedDP_runPrivacyFilter hρCap k hM).differentiallyPrivate hδ

/-- **Sharp `(ε, zcdpDelta ρCap ε)`-DP adaptive privacy filter from zCDP**: composing the adaptive
zCDP privacy filter with `ZeroConcentratedDP.differentiallyPrivate_sharp`
[CanonneKamathSteinke2020] yields `(ε, zcdpDelta ρCap ε)`-differential privacy for every
`ε : ℝ`. -/
theorem differentiallyPrivate_sharp_runPrivacyFilter_of_zcdp
    {Adj : D → D → Prop} {M : List (Option R) → D → PMF R}
    {ρ : List (Option R) → ℝ} {ρCap : ℝ}
    (hρCap : 0 ≤ ρCap) (ε : ℝ) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      ZeroConcentratedDP Adj (M tr) (ρ tr)) :
    DifferentiallyPrivate Adj (runPrivacyFilter M ρ ρCap k) ε (zcdpDelta ρCap ε) :=
  (zeroConcentratedDP_runPrivacyFilter hρCap k hM).differentiallyPrivate_sharp ε

/-- **Quadratic-budget zCDP cap-bounded odometer for adaptive pure-DP mechanisms**: for a symmetric
adjacency relation `Adj`, if every round mechanism `M tr` (`tr.length < k`) is pure `(ε tr, 0)`-DP,
then tracking quadratic per-round costs `(ε tr) ^ 2 / 2` up to `ρCap` yields a `ρCap`-zCDP
cap-bounded odometer at that fixed cap. -/
theorem zeroConcentratedDP_runPrivacyOdometer_of_pure
    {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : List (Option R) → D → PMF R} {ε : List (Option R) → ℝ} {ρCap : ℝ}
    (hρCap : 0 ≤ ρCap) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      DifferentiallyPrivate Adj (M tr) (ε tr) 0) :
    ZeroConcentratedDP Adj (runPrivacyOdometer M (fun tr => (ε tr) ^ 2 / 2) ρCap k) ρCap :=
  zeroConcentratedDP_runPrivacyOdometer hρCap k fun tr hlen =>
    (hM tr hlen).zeroConcentratedDP_of_pure hAdj

/-- **Advanced-composition-style `(ε, δ)`-DP pay-as-you-go filter for adaptive pure-DP mechanisms**:
for a symmetric adjacency relation `Adj`, target `0 ≤ εTarget`, and `0 < δ`, filtering adaptive
pure `(ε tr, 0)`-DP mechanisms by quadratic cost `(ε tr) ^ 2 / 2` against
`zcdpBudgetOfApproxDP εTarget δ` guarantees `(εTarget, ofReal δ)`-differential privacy (yielding
`√k`-style scaling in the number of rounds `k` for small per-round `ε`). -/
theorem differentiallyPrivate_runPrivacyFilter_of_pure_quadratic
    {Adj : D → D → Prop} (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : List (Option R) → D → PMF R} {ε : List (Option R) → ℝ} {εTarget δ : ℝ}
    (hεTarget : 0 ≤ εTarget) (hδ : 0 < δ) (k : ℕ)
    (hM : ∀ tr : List (Option R), tr.length < k →
      DifferentiallyPrivate Adj (M tr) (ε tr) 0) :
    DifferentiallyPrivate Adj
      (runPrivacyFilter M (fun tr => (ε tr) ^ 2 / 2) (zcdpBudgetOfApproxDP εTarget δ) k)
      εTarget (ENNReal.ofReal δ) :=
  ((zeroConcentratedDP_runPrivacyOdometer_of_pure hAdj
    (zcdpBudgetOfApproxDP_nonneg εTarget δ) k hM).map
    PrivacyOdometerState.transcript).differentiallyPrivate_of_zcdpBudgetOfApproxDP hεTarget hδ

end Privacy

/-! ### Non-vacuous adaptive witnesses -/

section Witnesses

private noncomputable def rrHalf : Bool → PMF Bool :=
  randomizedResponseLaw ⟨3 / 5, by norm_num, by norm_num⟩

private noncomputable def rrOne : Bool → PMF Bool :=
  randomizedResponseLaw ⟨7 / 10, by norm_num, by norm_num⟩

private theorem dp_rrHalf :
    DifferentiallyPrivate (fun _ _ : Bool => True) rrHalf (1 / 2) 0 := by
  have hbase := differentiallyPrivate_randomizedResponseLaw (p := ⟨3 / 5, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num)
  refine hbase.mono ?_ le_rfl
  have hratio : (3 / 5 : ℝ) / (1 - 3 / 5) = 3 / 2 := by norm_num
  rw [hratio, abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

private theorem dp_rrOne :
    DifferentiallyPrivate (fun _ _ : Bool => True) rrOne 1 0 := by
  have hbase := differentiallyPrivate_randomizedResponseLaw
    (p := ⟨7 / 10, by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  refine hbase.mono ?_ le_rfl
  have hratio : (7 / 10 : ℝ) / (1 - 7 / 10) = 7 / 3 := by norm_num
  rw [hratio, abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have hexp : (7 / 3 : ℝ) ≤ Real.exp 1 := by
    have hstep : (1 + 1 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
      linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
    have hpow : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h3 : (1 + 1 / 3 : ℝ) ^ 3 ≤ Real.exp 1 :=
      (pow_le_pow_left₀ (by norm_num) hstep 3).trans_eq hpow
    nlinarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

private theorem mem_support_rrHalf (x y : Bool) : y ∈ (rrHalf x).support := by
  rw [PMF.mem_support_iff, rrHalf, randomizedResponseLaw_apply]
  split_ifs
  · norm_num
  · norm_num

private theorem mem_support_rrOne (x y : Bool) : y ∈ (rrOne x).support := by
  rw [PMF.mem_support_iff, rrOne, randomizedResponseLaw_apply]
  split_ifs
  · norm_num
  · norm_num

private theorem dp_rrHalf_approx :
    DifferentiallyPrivate (fun _ _ : Bool => True) rrHalf 0 (ENNReal.ofReal (1 / 5)) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y _
  rw [Real.exp_zero, ENNReal.ofReal_one, Probability.PMF.hockeyStick_eq_sum]
  cases x <;> cases y <;> simp only [Fintype.sum_bool, rrHalf, randomizedResponseLaw_apply,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, one_mul]
  · simp only [tsub_self, add_zero, zero_le]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (by norm_num)), zero_add,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [add_comm, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (by norm_num)), zero_add,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simp only [tsub_self, add_zero, zero_le]

/-- Transcript-dependent adaptive budget witness:
* Round 1 (`tr = []`) runs `rrHalf` (`ε = 1/2`).
* Round 2 inspects Round 1's output: after `[some true]` it spends `ε = 1` (`rrOne`), exhausting
  cap `3/2` so Round 3 (`ε = 1/2`) is skipped (`none`); after `[some false]` it spends `ε = 1/2`
  (`rrHalf`), so Round 3 (`ε = 1/2`) also executes (`some`).
Both branches occur with positive probability in the support, and the full odometer is
`(3/2, 0)`-DP with hard budget bound `out.spent ≤ 3/2`. -/
private example :
    let M : List (Option Bool) → Bool → PMF Bool := fun tr =>
      if tr = [some true] then rrOne else rrHalf
    let ε : List (Option Bool) → ℝ := fun tr =>
      if tr = [some true] then 1 else 1 / 2
    DifferentiallyPrivate (fun _ _ : Bool => True)
        (runPrivacyOdometer M ε (3 / 2) 3) (3 / 2) 0 ∧
      ⟨[none, some true, some true], (3 / 2 : ℝ)⟩ ∈
        (runPrivacyOdometer M ε (3 / 2) 3 true).support ∧
      ⟨[some true, some false, some false], (3 / 2 : ℝ)⟩ ∈
        (runPrivacyOdometer M ε (3 / 2) 3 true).support := by
  intro M ε
  refine ⟨differentiallyPrivate_pure_runPrivacyOdometer (by norm_num) 3 fun tr _ => ?_, ?_, ?_⟩
  · dsimp only [M, ε]
    split_ifs
    · exact dp_rrOne
    · exact dp_rrHalf
  · rw [runPrivacyOdometer_def, runPrivacyOdometerFrom_succ_of_le M ε (3 / 2) 2 ⟨[], 0⟩ true (by
      dsimp only [ε]
      norm_num), PMF.support_bind]
    refine Set.mem_iUnion.mpr ⟨true, Set.mem_iUnion.mpr ⟨mem_support_rrHalf true true, ?_⟩⟩
    rw [runPrivacyOdometerFrom_succ_of_le M ε (3 / 2) 1 _ true (by
      dsimp only [ε]
      norm_num), PMF.support_bind]
    refine Set.mem_iUnion.mpr
      ⟨true, Set.mem_iUnion.mpr
        ⟨by simpa only [M, ↓reduceIte] using mem_support_rrOne true true, ?_⟩⟩
    rw [runPrivacyOdometerFrom_succ_of_not_le M ε (3 / 2) 0 _ true (by
      dsimp only [ε]
      norm_num)]
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff]
    congr 1
    dsimp only [ε]
    norm_num
  · rw [runPrivacyOdometer_def, runPrivacyOdometerFrom_succ_of_le M ε (3 / 2) 2 ⟨[], 0⟩ true (by
      dsimp only [ε]
      norm_num), PMF.support_bind]
    refine Set.mem_iUnion.mpr ⟨false, Set.mem_iUnion.mpr ⟨mem_support_rrHalf true false, ?_⟩⟩
    rw [runPrivacyOdometerFrom_succ_of_le M ε (3 / 2) 1 _ true (by
      dsimp only [ε]
      norm_num), PMF.support_bind]
    have hne1 : ([some false] : List (Option Bool)) ≠ [some true] := by decide
    refine Set.mem_iUnion.mpr
      ⟨false, Set.mem_iUnion.mpr
        ⟨by simpa only [M, hne1, ↓reduceIte] using mem_support_rrHalf true false, ?_⟩⟩
    rw [runPrivacyOdometerFrom_succ_of_le M ε (3 / 2) 0 _ true (by
      dsimp only [ε]
      norm_num), PMF.support_bind]
    have hne2 : ([some false, some false] : List (Option Bool)) ≠ [some true] := by decide
    refine Set.mem_iUnion.mpr
      ⟨true, Set.mem_iUnion.mpr
        ⟨by simpa only [M, hne2, ↓reduceIte] using mem_support_rrHalf true true, ?_⟩⟩
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff]
    congr 1
    dsimp only [ε]
    norm_num

/-- Reject-then-accept witness: Round 1 asks for `ε = 2` (exceeding cap `1`, so it is skipped with
`none` and `spent = 0`), and Round 2 then asks for `ε = 1/2` (which fits and executes with
`some true`, `spent = 1/2`). -/
private example :
    let M : List (Option Bool) → Bool → PMF Bool := fun _ => rrHalf
    let ε : List (Option Bool) → ℝ := fun tr => if tr = [] then 2 else 1 / 2
    DifferentiallyPrivate (fun _ _ : Bool => True) (runPrivacyFilter M ε 1 2) 1 0 ∧
      [some true, none] ∈ (runPrivacyFilter M ε 1 2 true).support := by
  intro M ε
  refine ⟨differentiallyPrivate_pure_runPrivacyFilter (by norm_num) 2 fun tr _ => ?_, ?_⟩
  · dsimp only [M, ε]
    split_ifs
    · exact dp_rrHalf.mono (by norm_num) le_rfl
    · exact dp_rrHalf
  · rw [runPrivacyFilter_def, PMF.support_map]
    refine ⟨⟨[some true, none], (1 / 2 : ℝ)⟩, ?_, rfl⟩
    have h1 : ¬ (0 : ℝ) + ε [] ≤ 1 := by
      simp only [ε]
      norm_num
    rw [runPrivacyOdometer_def, runPrivacyOdometerFrom_succ_of_not_le M ε 1 1 ⟨[], 0⟩ true h1]
    have h2 : (0 : ℝ) + ε [none] ≤ 1 := by
      simp only [ε]
      norm_num
    rw [runPrivacyOdometerFrom_succ_of_le M ε 1 0 _ true h2]
    rw [PMF.support_bind, Set.mem_iUnion]
    refine ⟨true, Set.mem_iUnion.mpr ⟨mem_support_rrHalf true true, ?_⟩⟩
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff]
    congr 1
    simp only [ε]
    norm_num

/-- Approximate `(ε, δ)`-DP adaptive filter witness with non-vacuous `0 < δCap = 1/4 < 1`:
Round 1 runs `(0, 1/5)`-DP `rrHalf` (accepted since `1/5 ≤ 1/4`), and Round 2 requests `(0, 1/5)`
again (fits in `ε` since `0 ≤ 1`, but exceeds `δCap = 1/4` since `1/5 + 1/5 > 1/4`, so it is
rejected with `none`). -/
private example :
    let M : List (Option Bool) → Bool → PMF Bool := fun _ => rrHalf
    let ε : List (Option Bool) → ℝ := fun _ => 0
    let δ : List (Option Bool) → ℝ≥0∞ := fun _ => ENNReal.ofReal (1 / 5)
    DifferentiallyPrivate (fun _ _ : Bool => True)
        (runPrivacyFilter M (fun tr => (ε tr, δ tr)) (1, ENNReal.ofReal (1 / 4)) 2)
        1 (ENNReal.ofReal (1 / 4)) ∧
      ENNReal.ofReal (1 / 4) < 1 ∧
      [none, some true] ∈
        (runPrivacyFilter M (fun tr => (ε tr, δ tr)) (1, ENNReal.ofReal (1 / 4)) 2 true).support :=
  by
  intro M ε δ
  refine ⟨differentiallyPrivate_runPrivacyFilter (by norm_num) 2 fun _ _ => dp_rrHalf_approx,
    ?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  · rw [runPrivacyFilter_def, PMF.support_map]
    refine ⟨⟨[none, some true], (0, ENNReal.ofReal (1 / 5))⟩, ?_, rfl⟩
    have h1 : (0 : ℝ × ℝ≥0∞) + (ε [], δ []) ≤ (1, ENNReal.ofReal (1 / 4)) := by
      refine ⟨by norm_num [ε], ?_⟩
      simp only [zero_add, δ]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [runPrivacyOdometer_def, runPrivacyOdometerFrom_succ_of_le M (fun tr => (ε tr, δ tr))
      (1, ENNReal.ofReal (1 / 4)) 1 ⟨[], 0⟩ true h1]
    rw [PMF.support_bind, Set.mem_iUnion]
    refine ⟨true, Set.mem_iUnion.mpr ⟨mem_support_rrHalf true true, ?_⟩⟩
    have h2 : ¬ ((0 : ℝ × ℝ≥0∞) + (ε [], δ []) + (ε [some true], δ [some true]) ≤
        (1, ENNReal.ofReal (1 / 4))) := by
      intro hle
      have hδ := hle.2
      simp only [Prod.snd_add, zero_add, δ] at hδ
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hδ
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hδ
      norm_num at hreal
    rw [runPrivacyOdometerFrom_succ_of_not_le M (fun tr => (ε tr, δ tr))
      (1, ENNReal.ofReal (1 / 4)) 0 _ true h2]
    rw [runPrivacyOdometerFrom_zero, PMF.support_pure, Set.mem_singleton_iff]
    congr 1
    ext
    · simp only [zero_add, ε]
    · simp only [zero_add, δ]

/-- Adaptive RDP, zCDP, zCDP-to-`(ε, δ)`, and quadratic pure-DP filter witnesses with
non-vacuous `δ = 1 / 10 < 1`, plus `k = 0` and `cap = 0` boundary checks. -/
private example :
    let M : List (Option Bool) → Bool → PMF Bool := fun tr =>
      if tr = [some true] then rrOne else rrHalf
    let ε : List (Option Bool) → ℝ := fun tr =>
      if tr = [some true] then 1 else 1 / 2
    let ρ : List (Option Bool) → ℝ := fun tr => (ε tr) ^ 2 / 2
    RenyiDifferentiallyPrivate (fun _ _ : Bool => True)
        (runPrivacyFilter M (fun tr => ρ tr * 2) 2 3) 2 2 ∧
      ZeroConcentratedDP (fun _ _ : Bool => True) (runPrivacyOdometer M ρ 1 3) 1 ∧
      DifferentiallyPrivate (fun _ _ : Bool => True) (runPrivacyFilter M ρ 1 3)
        (1 + 2 * Real.sqrt (1 * Real.log (1 / (1 / 10 : ℝ)))) (ENNReal.ofReal (1 / 10)) ∧
      DifferentiallyPrivate (fun _ _ : Bool => True) (runPrivacyFilter M ρ 1 3) 2 (zcdpDelta 1 2) ∧
      DifferentiallyPrivate (fun _ _ : Bool => True)
        (runPrivacyFilter M ρ (zcdpBudgetOfApproxDP 1 (1 / 10)) 3) 1 (ENNReal.ofReal (1 / 10)) ∧
      runPrivacyOdometer M ρ 0 0 true = PMF.pure ⟨[], 0⟩ ∧
      runPrivacyFilter M ρ 0 2 true = PMF.pure [none, none] := by
  intro M ε ρ
  have hdp : ∀ tr : List (Option Bool), tr.length < 3 →
      DifferentiallyPrivate (fun _ _ : Bool => True) (M tr) (ε tr) 0 := fun tr _ => by
    dsimp only [M, ε]
    split_ifs
    · exact dp_rrOne
    · exact dp_rrHalf
  have hz : ∀ tr : List (Option Bool), tr.length < 3 →
      ZeroConcentratedDP (fun _ _ : Bool => True) (M tr) (ρ tr) := fun tr hlen =>
    (hdp tr hlen).zeroConcentratedDP_of_pure fun _ _ _ => trivial
  refine ⟨renyiDifferentiallyPrivate_runPrivacyFilter one_lt_two (by norm_num) 3
      (fun tr hlen => (hz tr hlen).toRenyi one_lt_two),
    zeroConcentratedDP_runPrivacyOdometer (by norm_num) 3 hz,
    differentiallyPrivate_runPrivacyFilter_of_zcdp (by norm_num) (by norm_num) 3 hz,
    differentiallyPrivate_sharp_runPrivacyFilter_of_zcdp (by norm_num) 2 3 hz,
    differentiallyPrivate_runPrivacyFilter_of_pure_quadratic (fun _ _ _ => trivial)
      (by norm_num) (by norm_num) 3 hdp,
    runPrivacyOdometer_zero M ρ 0 true, ?_⟩
  have h01 : ¬ (0 : ℝ) + ρ [] ≤ 0 := by
    simp only [ρ, ε]
    norm_num
  have h02 : ¬ (0 : ℝ) + ρ [none] ≤ 0 := by
    simp only [ρ, ε]
    norm_num
  rw [runPrivacyFilter_def, runPrivacyOdometer_def]
  rw [runPrivacyOdometerFrom_succ_of_not_le M ρ 0 1 ⟨[], 0⟩ true h01]
  rw [runPrivacyOdometerFrom_succ_of_not_le M ρ 0 0 _ true h02]
  rw [runPrivacyOdometerFrom_zero, PMF.pure_map]

/-- Constant-budget recovery witness: `runPrivacyFilter` matches `adaptiveComposition` mapped by
`List.map some` when all nonempty prefix sums of round costs fit within `cap`. -/
private example :
    runPrivacyFilter (fun _ : List (Option Bool) => rrHalf)
        (fun _ : List (Option Bool) => (1 / 2 : ℝ)) 1 2 true =
      (adaptiveComposition (fun _ : List Bool => rrHalf) 2 true).map (List.map some) := by
  refine runPrivacyFilter_eq_map_adaptiveComposition (fun _ : List Bool => rrHalf)
    (fun _ => (1 / 2 : ℝ)) 2 (fun j hj => ?_) true
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hj
  linarith

end Witnesses

end Cslib.Privacy
