/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-adaptive local tests

A **local test** (`Cslib.PCP.LocalTest P R Q Γ`) reads a word or proof `π : P → Γ` over alphabet
`Γ` indexed by positions `P` at positions `query r i` (`i : Q`) chosen by random coins `r : R`, and
decides whether to accept via `Accepts r` applied to the queried symbols `fun i => π (query r i)`
[AroraBarak09, Chapter 11; GoldreichSudan2006, Section 2.1].

Over a finite coin type `R`, `acceptProb π` and `rejectProb π` are uniform expectations via
Mathlib's `𝔼` (`BigOperators.Expect`), keeping this canonical tester core inside `Foundations/`
for reuse across PCPs, property testing, and locally testable codes.

Local tests combine via `LocalTest.map` (renaming positions), `LocalTest.comapRand` (pulling back
random coins), `LocalTest.reindexQueries` / `LocalTest.padQueries` (adapting query layouts),
`LocalTest.and` (conjunction on independent coins), `LocalTest.mix` (uniform choice over a family),
and `LocalTest.repeatAll` (`k`-fold independent repetition with conjunction of outcomes).

## Main definitions

* `Cslib.PCP.LocalTest`: non-adaptive local test (`query`, `Accepts`).
* `Cslib.PCP.LocalTest.Passes`: per-coin acceptance predicate.
* `Cslib.PCP.LocalTest.map`, `Cslib.PCP.LocalTest.comapRand`,
  `Cslib.PCP.LocalTest.reindexQueries`, `Cslib.PCP.LocalTest.padQueries`: position, coin, and query
  layout combinators.
* `Cslib.PCP.LocalTest.and`, `Cslib.PCP.LocalTest.mix`, `Cslib.PCP.LocalTest.repeatAll`:
  conjunction, uniform mixture, and `k`-fold independent repetition combinators.
* `Cslib.PCP.LocalTest.acceptProb`, `Cslib.PCP.LocalTest.rejectProb`: uniform acceptance and
  rejection probabilities.

## Main results

* `Cslib.PCP.LocalTest.acceptProb_eq_one_iff`, `Cslib.PCP.LocalTest.rejectProb_eq_zero_iff`:
  acceptance with probability `1` (or rejection with probability `0`) iff every coin string passes.
* `Cslib.PCP.LocalTest.acceptProb_and_le_left`, `Cslib.PCP.LocalTest.acceptProb_and_le_right`,
  `Cslib.PCP.LocalTest.acceptProb_mix`, `Cslib.PCP.LocalTest.rejectProb_mix`,
  `Cslib.PCP.LocalTest.acceptProb_repeatAll`, `Cslib.PCP.LocalTest.rejectProb_repeatAll`:
  acceptance and rejection probabilities of combined and repeated tests.
* `Cslib.PCP.LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix`: union-bound
  comparison between a conjunction and a uniform mixture of checks.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 11
* [O. Goldreich, M. Sudan, *Locally Testable Codes and PCPs of Almost-Linear
  Length*][GoldreichSudan2006], ECCC TR02-050, Section 2.1 (pp. 3-4)
* Hoisted from `CslibFrontier/Computability/PCP/LocalTest.lean` (Bolton Bailey, Samuel Schlesinger)
  and the former `LocalTest.Repetition` module (Samuel Schlesinger) into `Foundations/`, preserving
  original authorship and extending the API with `rejectProb` and `scoped grind` lemmas. Directly
  imports `CslibFrontier/Foundations/Data/Finset/Expect.lean` (Samuel Schlesinger) and
  `CslibFrontier/Init.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.PCP

open Finset
open scoped BigOperators

/-- A **local test** on proofs or words `π : P → Γ` over the alphabet `Γ` indexed by the positions
`P`: on a random string `r : R`, it reads the proof at the positions `query r i` for `i : Q`, and
accepts when `Accepts r` holds of the symbols read
[AroraBarak09, Chapter 11; GoldreichSudan2006, Section 2.1]. -/
structure LocalTest (P R Q Γ : Type*) where
  /-- The position read by the query `i` on the random string `r`. -/
  query : R → Q → P
  /-- Whether the test accepts on the random string `r`, given the symbols read by its queries. -/
  Accepts : R → (Q → Γ) → Prop

namespace LocalTest

variable {P P' R R' Q Q' Γ E : Type*} (T : LocalTest P R Q Γ)

/-- The test **passes** the proof `π` on the random string `r` when it accepts the symbols of `π`
at the positions it queries. -/
@[expose]
def Passes (π : P → Γ) (r : R) : Prop :=
  T.Accepts r fun i ↦ π (T.query r i)

/-- Unfolding `Passes` into the underlying acceptance predicate. -/
@[scoped grind =]
theorem passes_iff (π : P → Γ) (r : R) :
    T.Passes π r ↔ T.Accepts r (fun i => π (T.query r i)) :=
  Iff.rfl

/-! ### Combining tests -/

/-- The test `T` run through the renaming `f : P → P'` of its positions: it reads `f (query r i)`.
On a proof indexed by `P'` it is `T` run on the part of the proof that `f` selects. -/
@[expose]
def map (f : P → P') : LocalTest P' R Q Γ where
  query r i := f (T.query r i)
  Accepts := T.Accepts

/-- Run a test using the random string extracted by `f`. This does not assert that `f`
preserves the uniform distribution. -/
@[expose]
def comapRand (f : R' → R) : LocalTest P R' Q Γ where
  query r := T.query (f r)
  Accepts r := T.Accepts (f r)

/-- Replace the query layout by `Q'`: `read` chooses the old query at each new position,
and `use` selects the answers consumed by the original predicate. A left inverse makes this
an exact padding or rearrangement, as expressed by `passes_reindexQueries`. -/
@[expose]
def reindexQueries (read : Q' → Q) (use : Q → Q') : LocalTest P R Q' Γ where
  query r i := T.query r (read i)
  Accepts r a := T.Accepts r (a ∘ use)

/-- Pad a nonempty query layout to length `m`, repeating the first query at unused positions.
The acceptance predicate ignores those additional answers. -/
@[expose]
def padQueries {n m : ℕ} (T : LocalTest P R (Fin (n + 1)) Γ) (h : n + 1 ≤ m) :
    LocalTest P R (Fin m) Γ :=
  T.reindexQueries (fun i ↦ if hi : i.val < n + 1 then ⟨i.val, hi⟩ else 0) (Fin.castLE h)

/-- The **conjunction** of two tests: on independent random strings `r` and `r'`, run both tests,
making the queries of both, and accept when both accept. -/
@[expose]
def and (T' : LocalTest P R' Q' Γ) : LocalTest P (R × R') (Q ⊕ Q') Γ where
  query r := Sum.elim (T.query r.1) (T'.query r.2)
  Accepts r a := T.Accepts r.1 (a ∘ Sum.inl) ∧ T'.Accepts r.2 (a ∘ Sum.inr)

/-- The test that runs a uniformly random test of the family `T`: on the random string `(e, r)`, it
runs `T e` on `r`. -/
@[expose]
def mix (T : E → LocalTest P R Q Γ) : LocalTest P (E × R) Q Γ where
  query r := (T r.1).query r.2
  Accepts r := (T r.1).Accepts r.2

/-- Run `k` independent copies of `T` and accept exactly when every copy accepts. Uniform
sampling on `Fin k → R` supplies independent uniform strings to the trials. -/
@[expose]
def repeatAll (k : ℕ) : LocalTest P (Fin k → R) (Fin k × Q) Γ where
  query r iq := T.query (r iq.1) iq.2
  Accepts r a := ∀ i, T.Accepts (r i) fun q => a (i, q)

instance [∀ r a, Decidable (T.Accepts r a)] (k : ℕ) (r : Fin k → R)
    (a : Fin k × Q → Γ) : Decidable ((T.repeatAll k).Accepts r a) :=
  inferInstanceAs (Decidable (∀ i, T.Accepts (r i) fun q => a (i, q)))

/-- Query coordinates of `T.map f`. -/
@[simp, scoped grind =]
theorem map_query (f : P → P') (r : R) (q : Q) :
    (T.map f).query r q = f (T.query r q) :=
  rfl

/-- Acceptance predicate of `T.map f`. -/
@[simp, scoped grind =]
theorem map_accepts (f : P → P') (r : R) (a : Q → Γ) :
    (T.map f).Accepts r a ↔ T.Accepts r a :=
  Iff.rfl

/-- Query coordinates of `mix T`. -/
@[simp, scoped grind =]
theorem mix_query (T : E → LocalTest P R Q Γ) (r : E × R) (q : Q) :
    (mix T).query r q = (T r.1).query r.2 q :=
  rfl

/-- Acceptance predicate of `mix T`. -/
@[simp, scoped grind =]
theorem mix_accepts (T : E → LocalTest P R Q Γ) (r : E × R) (a : Q → Γ) :
    (mix T).Accepts r a ↔ (T r.1).Accepts r.2 a :=
  Iff.rfl

/-- Query coordinates of `T.repeatAll k`. -/
@[simp, scoped grind =]
theorem repeatAll_query (k : ℕ) (r : Fin k → R) (iq : Fin k × Q) :
    (T.repeatAll k).query r iq = T.query (r iq.1) iq.2 :=
  rfl

/-- Acceptance predicate of `T.repeatAll k`. -/
@[simp, scoped grind =]
theorem repeatAll_accepts (k : ℕ) (r : Fin k → R) (a : Fin k × Q → Γ) :
    (T.repeatAll k).Accepts r a ↔ ∀ i, T.Accepts (r i) fun q => a (i, q) :=
  Iff.rfl

/-- Repetition accepts a proof precisely when each of its trials accepts that proof. -/
@[simp, scoped grind =]
theorem passes_repeatAll (k : ℕ) (π : P → Γ) (r : Fin k → R) :
    (T.repeatAll k).Passes π r ↔ ∀ i, T.Passes π (r i) :=
  Iff.rfl

variable {T}

/-- `T.map f` passes `π` on `r` iff `T` passes `π ∘ f` on `r`. -/
@[simp, scoped grind =]
theorem passes_map {f : P → P'} {π : P' → Γ} {r : R} : (T.map f).Passes π r ↔ T.Passes (π ∘ f) r :=
  Iff.rfl

/-- `T.comapRand f` passes `π` on `r` iff `T` passes `π` on `f r`. -/
@[simp, scoped grind =]
theorem passes_comapRand (f : R' → R) (π : P → Γ) (r : R') :
    (T.comapRand f).Passes π r ↔ T.Passes π (f r) :=
  Iff.rfl

/-- Reindexing queries along a left-inverse pair preserves `Passes`. -/
@[simp, scoped grind =]
theorem passes_reindexQueries {read : Q' → Q} {use : Q → Q'}
    (h : Function.LeftInverse read use) (π : P → Γ) (r : R) :
    (T.reindexQueries read use).Passes π r ↔ T.Passes π r := by
  simp only [Passes, reindexQueries, Function.comp_def, h.eq]

/-- Padding queries preserves `Passes`. -/
@[simp, scoped grind =]
theorem passes_padQueries {n m : ℕ} (T : LocalTest P R (Fin (n + 1)) Γ)
    (h : n + 1 ≤ m) (π : P → Γ) (r : R) :
    (T.padQueries h).Passes π r ↔ T.Passes π r :=
  passes_reindexQueries (fun i => dite_eq_left i.isLt) π r

/-- `T.and T'` passes `π` on `(r, r')` iff both `T` on `r` and `T'` on `r'` pass `π`. -/
@[simp, scoped grind =]
theorem passes_and {T' : LocalTest P R' Q' Γ} {π : P → Γ} {r : R × R'} :
    (T.and T').Passes π r ↔ T.Passes π r.1 ∧ T'.Passes π r.2 :=
  Iff.rfl

/-- `mix T` passes `π` on `(e, r)` iff `T e` passes `π` on `r`. -/
@[simp, scoped grind =]
theorem passes_mix {T : E → LocalTest P R Q Γ} {π : P → Γ} {r : E × R} :
    (mix T).Passes π r ↔ (T r.1).Passes π r.2 :=
  Iff.rfl

/-! ### Acceptance and rejection probabilities -/

section Prob

variable (T) [Fintype R]

open Classical in
/-- The **acceptance probability** of the test on the proof `π`: the probability that it passes `π`
on a uniformly random string. -/
@[expose]
noncomputable def acceptProb (π : P → Γ) : ℝ :=
  𝔼 r, if T.Passes π r then 1 else 0

/-- The **rejection probability** of the test on the proof `π`: the fraction of random strings on
which the test does not pass `π`. Defined directly as an indicator expectation so both `acceptProb`
and `rejectProb` lie in `[0, 1]` unconditionally (even if `R` is empty), and sum to `1` whenever
`R` is nonempty. -/
noncomputable def rejectProb (π : P → Γ) : ℝ :=
  open scoped Classical in
  𝔼 r, if T.Passes π r then (0 : ℝ) else 1

/-- Formula for `rejectProb` as a uniform expectation of an indicator. -/
theorem rejectProb_eq (π : P → Γ) :
    T.rejectProb π = open scoped Classical in 𝔼 r, if T.Passes π r then (0 : ℝ) else 1 := by
  rfl

open Classical in
/-- The acceptance probability is the proportion of the random strings on which the test passes. -/
theorem acceptProb_eq_card_div (π : P → Γ) :
    T.acceptProb π = (#{r | T.Passes π r} : ℝ) / Fintype.card R := by
  classical
  rw [acceptProb, Fintype.expect_eq_sum_div_card, sum_boole]

/-- The rejection probability is the proportion of the random strings on which the test does not
pass. -/
theorem rejectProb_eq_card_div (π : P → Γ) :
    T.rejectProb π = open scoped Classical in (#{r | ¬ T.Passes π r} : ℝ) / Fintype.card R := by
  classical
  rw [rejectProb_eq, Fintype.expect_eq_sum_div_card]
  have hsum :
      (∑ r : R, if T.Passes π r then (0 : ℝ) else 1) =
        ∑ r : R, if ¬ T.Passes π r then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp_all
  rw [hsum, sum_boole]

open Classical in
/-- On a nonempty coin space, `1 - T.acceptProb π` is the proportion of rejecting random strings. -/
theorem one_sub_acceptProb [Nonempty R] (π : P → Γ) :
    1 - T.acceptProb π = (#{r | ¬ T.Passes π r} : ℝ) / Fintype.card R := by
  classical
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := card_filter_add_card_filter_not (s := univ) fun r ↦ T.Passes π r
  rw [acceptProb_eq_card_div, eq_div_iff hR, sub_mul, div_mul_cancel₀ _ hR, one_mul,
    sub_eq_iff_eq_add', ← Nat.cast_add, h, card_univ]

/-- Acceptance probability is nonnegative. -/
theorem acceptProb_nonneg (π : P → Γ) : 0 ≤ T.acceptProb π := by
  rw [acceptProb_eq_card_div]
  positivity

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one (π : P → Γ) : T.acceptProb π ≤ 1 :=
  acceptProb_eq_card_div T π ▸
    div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)

/-- Rejection probability is nonnegative. -/
theorem rejectProb_nonneg (π : P → Γ) : 0 ≤ T.rejectProb π := by
  rw [rejectProb_eq_card_div]
  positivity

/-- Rejection probability is at most `1`. -/
theorem rejectProb_le_one (π : P → Γ) : T.rejectProb π ≤ 1 := by
  classical
  rw [rejectProb_eq_card_div]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)

scoped grind_pattern acceptProb_nonneg => T.acceptProb π
scoped grind_pattern acceptProb_le_one => T.acceptProb π
scoped grind_pattern rejectProb_nonneg => T.rejectProb π
scoped grind_pattern rejectProb_le_one => T.rejectProb π

/-- On a nonempty coin space, acceptance and rejection probabilities sum to `1`. -/
@[scoped grind =]
theorem acceptProb_add_rejectProb [Nonempty R] (π : P → Γ) :
    T.acceptProb π + T.rejectProb π = 1 := by
  classical
  rw [acceptProb, rejectProb_eq, ← expect_add_distrib]
  have h1 : ∀ r : R,
      (if T.Passes π r then (1 : ℝ) else 0) + (if T.Passes π r then (0 : ℝ) else 1) = 1 := by
    intro r
    split_ifs <;> norm_num
  simp only [h1, Fintype.expect_const]

/-- On a nonempty coin space, rejection probability equals `1 - acceptProb`. -/
@[scoped grind =]
theorem rejectProb_eq_one_sub_acceptProb [Nonempty R] (π : P → Γ) :
    T.rejectProb π = 1 - T.acceptProb π := by
  linarith [T.acceptProb_add_rejectProb π]

/-- On a nonempty coin space, acceptance probability equals `1 - rejectProb`. -/
@[scoped grind =]
theorem acceptProb_eq_one_sub_rejectProb [Nonempty R] (π : P → Γ) :
    T.acceptProb π = 1 - T.rejectProb π := by
  linarith [T.acceptProb_add_rejectProb π]

/-- A finite type with a positive ratio `(k : ℝ) / Fintype.card R` is nonempty. -/
private theorem nonempty_of_div_card_pos {k : ℕ} (h : 0 < (k : ℝ) / Fintype.card R) :
    Nonempty R := by
  by_contra hemp
  have : IsEmpty R := not_nonempty_iff.mp hemp
  rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero] at h
  exact lt_irrefl 0 h

/-- A test accepting some proof with positive probability must have a nonempty coin space. -/
theorem nonempty_of_acceptProb_pos {π : P → Γ} (h : 0 < T.acceptProb π) : Nonempty R := by
  classical
  rw [acceptProb_eq_card_div] at h
  exact nonempty_of_div_card_pos h

/-- A test rejecting some proof with positive probability must have a nonempty coin space. -/
theorem nonempty_of_rejectProb_pos {π : P → Γ} (h : 0 < T.rejectProb π) : Nonempty R := by
  classical
  rw [rejectProb_eq_card_div] at h
  exact nonempty_of_div_card_pos h

/-- **A test accepts with probability one exactly when it passes on every random string.** -/
theorem acceptProb_eq_one_iff [Nonempty R] {π : P → Γ} :
    T.acceptProb π = 1 ↔ ∀ r, T.Passes π r := by
  classical
  rw [acceptProb_eq_card_div, div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero),
    Nat.cast_inj, ← card_univ, card_filter_eq_iff]
  simp only [mem_univ, forall_const]

/-- A test rejects with probability zero exactly when it passes on every random string. -/
theorem rejectProb_eq_zero_iff {π : P → Γ} :
    T.rejectProb π = 0 ↔ ∀ r, T.Passes π r := by
  rcases isEmpty_or_nonempty R with hemp | hne
  · simp only [rejectProb_eq, Finset.univ_eq_empty, Finset.expect_empty, true_iff]
    exact fun r => hemp.elim r
  · rw [rejectProb_eq_one_sub_acceptProb, sub_eq_zero, eq_comm, acceptProb_eq_one_iff]

/-- Independent repetition raises the acceptance probability to the number of trials. -/
@[simp, scoped grind =]
theorem acceptProb_repeatAll (k : ℕ) (π : P → Γ) :
    (T.repeatAll k).acceptProb π = T.acceptProb π ^ k := by
  classical
  simp only [acceptProb, passes_repeatAll]
  rw [Finset.expect_pow, Fintype.piFinset_univ]
  refine expect_congr rfl fun r _ => ?_
  rw [Fintype.prod_boole]
  split_ifs <;> rfl

/-- Independent `k`-fold repetition yields rejection probability
`1 - (1 - T.rejectProb π) ^ k`. -/
@[scoped grind =]
theorem rejectProb_repeatAll (k : ℕ) (π : P → Γ) :
    (T.repeatAll k).rejectProb π = 1 - (1 - T.rejectProb π) ^ k := by
  rcases isEmpty_or_nonempty R with hemp | hne
  · have h0 : T.rejectProb π = 0 := by
      simp only [rejectProb_eq, Finset.univ_eq_empty, Finset.expect_empty]
    rw [h0, sub_zero, one_pow, sub_self, rejectProb_eq_zero_iff]
    intro r
    rw [passes_repeatAll]
    exact fun i => hemp.elim (r i)
  · rw [rejectProb_eq_one_sub_acceptProb, acceptProb_repeatAll, acceptProb_eq_one_sub_rejectProb]

variable {T}

/-- Acceptance probability of `T.map f` on `π` equals that of `T` on `π ∘ f`. -/
@[simp, scoped grind =]
theorem acceptProb_map (f : P → P') (π : P' → Γ) : (T.map f).acceptProb π = T.acceptProb (π ∘ f) :=
  rfl

/-- Rejection probability of `T.map f` on `π` equals that of `T` on `π ∘ f`. -/
@[simp, scoped grind =]
theorem rejectProb_map (f : P → P') (π : P' → Γ) :
    (T.map f).rejectProb π = T.rejectProb (π ∘ f) := by
  rfl

/-- The conjunction of two tests accepts at most as often as the first one. -/
theorem acceptProb_and_le_left [Fintype R'] [Nonempty R'] (T' : LocalTest P R' Q' Γ)
    (π : P → Γ) : (T.and T').acceptProb π ≤ T.acceptProb π := by
  classical
  simp only [acceptProb, Fintype.expect_prod_type, passes_and]
  calc 𝔼 r, 𝔼 r', (if T.Passes π r ∧ T'.Passes π r' then (1 : ℝ) else 0)
      ≤ 𝔼 r, 𝔼 _r' : R', (if T.Passes π r then (1 : ℝ) else 0) := by
        gcongr with r _ r' _
        split_ifs with h h' <;> first | exact absurd h.1 h' | norm_num
    _ = _ := by simp only [Fintype.expect_const]

/-- The conjunction of two tests accepts at most as often as the second one. -/
theorem acceptProb_and_le_right [Fintype R'] [Nonempty R] (T' : LocalTest P R' Q' Γ)
    (π : P → Γ) : (T.and T').acceptProb π ≤ T'.acceptProb π := by
  classical
  simp only [acceptProb, Fintype.expect_prod_type, passes_and]
  calc 𝔼 r, 𝔼 r', (if T.Passes π r ∧ T'.Passes π r' then (1 : ℝ) else 0)
      ≤ 𝔼 _r : R, 𝔼 r', (if T'.Passes π r' then (1 : ℝ) else 0) := by
        gcongr with r _ r' _
        split_ifs with h h' <;> first | exact absurd h.2 h' | norm_num
    _ = _ := by simp only [Fintype.expect_const]

/-- The acceptance probability of a random test of a family is the average of the acceptance
probabilities of its members. -/
@[simp, scoped grind =]
theorem acceptProb_mix [Fintype E] (T : E → LocalTest P R Q Γ) (π : P → Γ) :
    (mix T).acceptProb π = 𝔼 e, (T e).acceptProb π := by
  classical
  simp only [acceptProb, Fintype.expect_prod_type, passes_mix]

/-- The rejection probability of a random test of a family is the average of the rejection
probabilities of its members. -/
@[simp, scoped grind =]
theorem rejectProb_mix [Fintype E] (T : E → LocalTest P R Q Γ) (π : P → Γ) :
    (mix T).rejectProb π = 𝔼 e, (T e).rejectProb π := by
  classical
  simp only [rejectProb_eq, Fintype.expect_prod_type, passes_mix]

/-- Selecting one of `|E|` checks loses at most a factor `|E|` in rejection compared with any
test implied by passing all the checks on the same random string. The checks may share coins;
independence is unnecessary. -/
theorem one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix
    [Nonempty R] [Fintype E] [Nonempty E] (S : LocalTest P R Q' Γ)
    (T : E → LocalTest P R Q Γ) (π : P → Γ)
    (h : ∀ r, (∀ e, (T e).Passes π r) → S.Passes π r) :
    1 - S.acceptProb π ≤ Fintype.card E * (1 - (mix T).acceptProb π) := by
  classical
  calc
    1 - S.acceptProb π ≤ ∑ e, (1 - (T e).acceptProb π) := by
      simpa only [acceptProb, expect_sum_comm, expect_sub_distrib, Fintype.expect_const] using
        expect_le_expect fun r (_ : r ∈ (univ : Finset R)) ↦ show
            (1 - if S.Passes π r then (1 : ℝ) else 0) ≤
              ∑ e, (1 - if (T e).Passes π r then (1 : ℝ) else 0) by
          by_cases hs : S.Passes π r
          · simpa only [ite_eq_left hs, sub_self] using
              sum_nonneg fun e _ ↦ show (0 : ℝ) ≤ _ by split_ifs <;> norm_num
          · obtain ⟨e, he⟩ := not_forall.1 (mt (h r) hs)
            simpa only [ite_eq_right hs, ite_eq_right he, sub_zero] using
              single_le_sum (f := fun e ↦ (1 - if (T e).Passes π r then (1 : ℝ) else 0))
                (fun e _ ↦ by split_ifs <;> norm_num) (mem_univ e)
    _ = Fintype.card E * (1 - (mix T).acceptProb π) := by
      rw [acceptProb_mix, Fintype.expect_eq_sum_div_card, mul_sub,
        mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero), sum_sub_distrib]
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]

end Prob

end LocalTest

end Cslib.PCP
