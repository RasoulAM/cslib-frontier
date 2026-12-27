/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.Data.List.ArgMin
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pitch tracking in the IMBE vocoder

The encoder of the Project 25 IMBE vocoder first finds the pitch period of a frame to half a sample.
Every frame has an error function `E`, which is small at periods that fit the speech. Its minimum is
sometimes at a multiple of the true period, and may jump from frame to frame. The encoder therefore
compares two estimates. The backward estimate minimizes `E` near the period of the frame before. The
forward estimate minimizes the sum of the errors over this frame and the next two, where the period
may change by at most a fifth from one frame to the next, and then prefers a fraction of the best
period if its error is small enough.

This file defines these steps for any error functions. It proves that the search over the periods of
the two future frames can be done one frame at a time, that the result always is one of the 203
periods of the standard, and a bound on its cumulative error.

Periods are natural numbers that count half samples: `p` is the period `p / 2` of the standard. If
several periods have the same error, the shortest one is taken, as in the standard's flow charts.
The conditions (18) and (19) compare products, as the flow charts do; the text has quotients, which
is the same for positive errors. The errors are real numbers. How `E` is computed is not included,
and neither is the refinement of the pitch to a quarter of a sample.

## Main definitions

* `Cslib.IMBE.periods`, `Cslib.IMBE.nearPeriods`: all periods, and those near a given one.
* `Cslib.IMBE.bestNear`: the best period near a given one, which gives the backward estimate.
* `Cslib.IMBE.forwardError`: the forward cumulative error.
* `Cslib.IMBE.forwardPitch`: the forward estimate.
* `Cslib.IMBE.initialPitch`: the initial pitch estimate with its cumulative error.

## Main results

* `Cslib.IMBE.isLeast_forwardError`: the forward cumulative error is the joint minimum over the
  periods of the two future frames.
* `Cslib.IMBE.bestNear_le`: of the periods with the least error, the shortest one is taken.
* `Cslib.IMBE.initialPitch_mem`: the estimate is one of the periods.
* `Cslib.IMBE.apply_forwardPitch_le`: what the preference for shorter periods can cost.
* `Cslib.IMBE.initialPitch_error_le`: the bound on the cumulative error of the estimate.
* `Cslib.IMBE.initialPitch_error_eq`: what this error is.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], §§5.1.2 to 5.1.4,
  pp. 12–16, and Annex K, Flow Charts 2 to 4, pp. 99–103
-/

public section

namespace Cslib.IMBE

/-! ### The periods -/

/-- The periods 21, 21.5, …, 122 of the standard, in half samples. -/
@[expose] def periods : List ℕ := List.range' 42 203

/-- The periods count from 42 to 244 half samples. -/
theorem mem_periods {p : ℕ} : p ∈ periods ↔ 42 ≤ p ∧ p ≤ 244 := by
  simp only [periods, List.mem_range'_1]
  omega

/-- The periods from 0.8 to 1.2 times the period `q`, as in (10), (14) and (16). -/
@[expose] def nearPeriods (q : ℕ) : List ℕ :=
  periods.filter fun p => 8 * q ≤ 10 * p ∧ 10 * p ≤ 12 * q

/-- A near period is one of the periods and differs from `q` by at most a fifth. -/
theorem mem_nearPeriods {p q : ℕ} :
    p ∈ nearPeriods q ↔ p ∈ periods ∧ 8 * q ≤ 10 * p ∧ 10 * p ≤ 12 * q := by
  simp [nearPeriods]

/-- A period is near itself, so no search is over an empty list. -/
private theorem self_mem_nearPeriods {q : ℕ} (hq : q ∈ periods) : q ∈ nearPeriods q :=
  mem_nearPeriods.2 ⟨hq, by omega, by omega⟩

/-- The shortest period near `q` with the least value of `f`. If `q` is the estimate for the frame
before and `f` the error function, it is the backward estimate of Section 5.1.3. -/
@[expose] noncomputable def bestNear (f : ℕ → ℝ) (q : ℕ) : ℕ := ((nearPeriods q).argmin f).getD q

private theorem bestNear_mem (f : ℕ → ℝ) {q : ℕ} (hq : q ∈ periods) :
    bestNear f q ∈ nearPeriods q :=
  List.getD_argmin_mem (List.ne_nil_of_mem (self_mem_nearPeriods hq)) q

private theorem apply_bestNear_le (f : ℕ → ℝ) {p q : ℕ} (hp : p ∈ nearPeriods q) :
    f (bestNear f q) ≤ f p :=
  List.getD_argmin_le hp q

private theorem getD_argmin_le_of_apply_le {l : List ℕ} (hl : l.SortedLT) {f : ℕ → ℝ} {p : ℕ}
    (hp : p ∈ l) (d : ℕ) (h : f p ≤ f ((l.argmin f).getD d)) : (l.argmin f).getD d ≤ p := by
  rcases hm : l.argmin f with - | m
  · exact absurd (List.argmin_eq_none.1 hm) (List.ne_nil_of_mem hp)
  rw [hm, Option.getD_some] at h
  have hi := List.index_of_argmin hm h
  have hml := List.argmin_mem hm
  rw [Option.getD_some]
  simpa using hl.strictMono_get.monotone
    (show (⟨l.idxOf m, List.idxOf_lt_length_iff.2 hml⟩ : Fin l.length) ≤
      ⟨l.idxOf p, List.idxOf_lt_length_iff.2 hp⟩ from hi)

private theorem sortedLT_periods : periods.SortedLT := List.sortedLT_range' _ _ (by norm_num)

/-- **Ties**: no shorter period near `q` has the same error as the chosen one. -/
theorem bestNear_le {f : ℕ → ℝ} {p q : ℕ} (hp : p ∈ nearPeriods q) (h : f p ≤ f (bestNear f q)) :
    bestNear f q ≤ p :=
  getD_argmin_le_of_apply_le (sortedLT_periods.pairwise.filter _).sortedLT hp q h

/-! ### The forward estimate -/

/-- The forward cumulative error, equation (17), from the error functions of this frame and the next
two. The best period of the last frame is found for each period of the frame before it. -/
@[expose] noncomputable def forwardError (E E₁ E₂ : ℕ → ℝ) (p : ℕ) : ℝ :=
  let f := fun p₁ => E₁ p₁ + E₂ (bestNear E₂ p₁)
  E p + f (bestNear f p)

/-- **The search can be done one frame at a time**: the forward cumulative error is the least sum of
the errors over all periods of the next two frames that satisfy the constraints (13) to (16). -/
theorem isLeast_forwardError (E E₁ E₂ : ℕ → ℝ) {p : ℕ} (hp : p ∈ periods) :
    IsLeast {c | ∃ p₁ ∈ nearPeriods p, ∃ p₂ ∈ nearPeriods p₁, E p + (E₁ p₁ + E₂ p₂) = c}
      (forwardError E E₁ E₂ p) := by
  constructor
  · have h := bestNear_mem (fun p₁ => E₁ p₁ + E₂ (bestNear E₂ p₁)) hp
    exact ⟨_, h, _, bestNear_mem E₂ (mem_nearPeriods.1 h).1, rfl⟩
  · rintro _ ⟨p₁, h₁, p₂, h₂, rfl⟩
    have h3 := apply_bestNear_le (fun p₁ => E₁ p₁ + E₂ (bestNear E₂ p₁)) h₁
    have h4 := apply_bestNear_le E₂ h₂
    simp only [forwardError]
    linarith

/-- The shortest period with the least value of `C`. -/
@[expose] noncomputable def bestPeriod (C : ℕ → ℝ) : ℕ := (periods.argmin C).getD 42

private theorem bestPeriod_mem (C : ℕ → ℝ) : bestPeriod C ∈ periods :=
  List.getD_argmin_mem (List.ne_nil_of_mem (mem_periods.2 ⟨le_rfl, by omega⟩)) _

private theorem apply_bestPeriod_le (C : ℕ → ℝ) {p : ℕ} (hp : p ∈ periods) :
    C (bestPeriod C) ≤ C p :=
  List.getD_argmin_le hp _

/-- **Ties**: no shorter period has the same value as the chosen one. -/
theorem bestPeriod_le {C : ℕ → ℝ} {p : ℕ} (hp : p ∈ periods) (h : C p ≤ C (bestPeriod C)) :
    bestPeriod C ≤ p :=
  getD_argmin_le_of_apply_le sortedLT_periods hp _ h

/-- The fractions `p / n` of the period `p` that are at least 21 samples, the smallest one first,
each rounded to the nearest half sample, and up if there are two. No period of the standard has such
a fraction for a divisor above five. -/
@[expose] def subPeriods (p : ℕ) : List ℕ :=
  ([5, 4, 3, 2].filter fun n => 42 * n ≤ p).map fun n => (2 * p + n) / (2 * n)

private theorem mem_periods_of_mem_subPeriods {p q : ℕ} (hp : p ∈ periods) (hq : q ∈ subPeriods p) :
    q ∈ periods := by
  rw [mem_periods] at hp ⊢
  simp only [subPeriods, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨n, ⟨hn, h⟩, rfl⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> omega

/-- The conditions (18), (19) and (20) for a fraction with the error `c` of a period with the error
`m`. -/
@[expose] def Preferred (m c : ℝ) : Prop :=
  c ≤ 0.85 ∧ c ≤ 1.7 * m ∨ c ≤ 0.4 ∧ c ≤ 3.5 * m ∨ c ≤ 0.05

open Classical in
/-- The forward estimate for the cumulative errors `C`: the smallest preferred fraction of the best
period, or this period if there is none. -/
@[expose] noncomputable def forwardPitch (C : ℕ → ℝ) : ℕ :=
  let p := bestPeriod C
  ((subPeriods p).find? fun q => Preferred (C p) (C q)).getD p

private theorem forwardPitch_eq_or (C : ℕ → ℝ) : forwardPitch C = bestPeriod C ∨
    forwardPitch C ∈ subPeriods (bestPeriod C) ∧
      Preferred (C (bestPeriod C)) (C (forwardPitch C)) := by
  simp only [forwardPitch]
  generalize bestPeriod C = p
  cases h : (subPeriods p).find? _ with
  | none => exact .inl rfl
  | some q => exact .inr ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The forward estimate is one of the periods of the standard. -/
theorem forwardPitch_mem (C : ℕ → ℝ) : forwardPitch C ∈ periods := by
  rcases forwardPitch_eq_or C with h | h
  · exact h ▸ bestPeriod_mem C
  · exact mem_periods_of_mem_subPeriods (bestPeriod_mem C) h.1

/-- **What the preference for shorter periods can cost**: the error of the forward estimate is at
most 3.5 times the error of any period, or at most 0.05. -/
theorem apply_forwardPitch_le (C : ℕ → ℝ) {p : ℕ} (hp : p ∈ periods) :
    C (forwardPitch C) ≤ max (3.5 * C p) 0.05 := by
  have h0 := apply_bestPeriod_le C hp
  have h1 := apply_bestPeriod_le C (forwardPitch_mem C)
  rw [le_max_iff]
  by_contra! h
  norm_num at h
  rcases forwardPitch_eq_or C with h2 | ⟨-, h2 | h2 | h2⟩
  · rw [h2] at h
    linarith
  all_goals
    norm_num at h2
    linarith

/-! ### The initial estimate -/

open Classical in
/-- The initial pitch estimate with its cumulative error, (12) and (21) to (23). Here `E`, `E₁` and
`E₂` are the error functions of this frame and the next two, `q` is the estimate for the frame
before, and `e` the sum of the errors of the estimates for the two frames before. It is the backward
estimate if its cumulative error is at most 0.48 or at most that of the forward estimate, and
otherwise the forward estimate. The standard starts with `e = 0` and the period 100, which is
`q = 200`. -/
@[expose] noncomputable def initialPitch (E E₁ E₂ : ℕ → ℝ) (q : ℕ) (e : ℝ) : ℕ × ℝ :=
  let b := bestNear E q
  let C := forwardError E E₁ E₂
  if E b + e ≤ 0.48 ∨ E b + e ≤ C (forwardPitch C) then (b, E b + e)
  else (forwardPitch C, C (forwardPitch C))

variable (E E₁ E₂ : ℕ → ℝ) {q : ℕ} (e : ℝ)

private theorem initialPitch_eq_or :
    let b := bestNear E q
    let C := forwardError E E₁ E₂
    initialPitch E E₁ E₂ q e = (b, E b + e) ∧ (E b + e ≤ 0.48 ∨ E b + e ≤ C (forwardPitch C)) ∨
      initialPitch E E₁ E₂ q e = (forwardPitch C, C (forwardPitch C)) := by
  intro b C
  by_cases h : E b + e ≤ 0.48 ∨ E b + e ≤ C (forwardPitch C)
  · exact .inl ⟨ite_eq_left h, h⟩
  · exact .inr (ite_eq_right h)

/-- The estimate is one of the periods of the standard. -/
theorem initialPitch_mem (hq : q ∈ periods) : (initialPitch E E₁ E₂ q e).1 ∈ periods := by
  rcases initialPitch_eq_or E E₁ E₂ e (q := q) with ⟨h, -⟩ | h <;> simp only [h]
  exacts [(mem_nearPeriods.1 (bestNear_mem E hq)).1, forwardPitch_mem (forwardError E E₁ E₂)]

/-- The error of the estimate is its backward cumulative error, and then it is near the estimate for
the frame before, or its forward cumulative error. -/
theorem initialPitch_error_eq (hq : q ∈ periods) :
    let P := initialPitch E E₁ E₂ q e
    P.1 ∈ nearPeriods q ∧ P.2 = E P.1 + e ∨ P.2 = forwardError E E₁ E₂ P.1 := by
  intro P
  rcases initialPitch_eq_or E E₁ E₂ e (q := q) with ⟨h, -⟩ | h <;> simp only [P, h]
  exacts [.inl ⟨bestNear_mem E hq, trivial⟩, .inr trivial]

/-- **The cumulative error of the estimate** is at most 0.48, or at most 3.5 times the forward
cumulative error of any period. -/
theorem initialPitch_error_le {p : ℕ} (hp : p ∈ periods) :
    (initialPitch E E₁ E₂ q e).2 ≤ max 0.48 (3.5 * forwardError E E₁ E₂ p) := by
  have h := (apply_forwardPitch_le (forwardError E E₁ E₂) hp).trans
    (max_le (le_max_right (0.48 : ℝ) _) (le_max_of_le_left (by norm_num)))
  rcases initialPitch_eq_or E E₁ E₂ e (q := q) with ⟨h', hc⟩ | h' <;> rw [h']
  · exact hc.elim (fun hc => hc.trans (le_max_left _ _)) fun hc => hc.trans h
  · exact h

/-- The fractions of the longest period. A third of it is 81.33 half samples, and a fifth 48.8. -/
private example : subPeriods 244 = [49, 61, 81, 122] := by decide

end Cslib.IMBE
