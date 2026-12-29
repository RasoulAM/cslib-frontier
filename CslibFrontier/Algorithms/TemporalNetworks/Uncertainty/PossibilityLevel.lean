/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Checker
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.StrategyExtension
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.IntervalCases

/-!
# The least possibility of failure

Let the possibility profiles of the contingent links take their values in a sequence
`α 0 ≤ α 1 ≤ ⋯` of a complete lattice, with `α 0 = ⊥`. For each of the levels `i < L`, the
durations of a link with possibility above `α i` are those between `lo i` and `hi i`. A higher level
leaves fewer durations, so if the network with the bounds of one level is dynamically controllable,
it is so for every higher level below `L`.

`STNU.failureLevel` finds the first such level by bisection, or returns `L` if there is none. It
calls the program `STNU.isControllable` at most `Nat.log 2 L + 1` times
(`STNU.failureLevel_eq_eval_and_countQueries_le`). The agent reacts strictly after what it observes,
as `STNU.isControllable` assumes. The bounds for each level are an input, and `STNU.IsLevelled`
states that they are the cuts of the profiles.

## Main definitions

* `STNU.withBounds`: the network with other bounds on the durations.
* `STNU.failureLevel`: the search.
* `STNU.IsLevelled`: the bounds of the levels are the cuts of the possibility profiles.

## Main results

* `STNU.IsLevelled.failureLevel_spec`: the levels that can be controlled are those from the level
  found on.
* `STNU.failureLevel_le_possibility`: no strategy has a smaller possibility of failure than that of
  the level found.
* `STNU.exists_possibility_eq_failureLevel`: if the level found is below `L`, some strategy attains
  its possibility.

## References

* [Klir, *Uncertainty and Information: Foundations of Generalized Information Theory*][Klir2006],
  Section 5.2, on graded possibilities. The theorems about networks are not in the source.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Order Cslib.Algorithms.Lean Cslib.Query

namespace STNU

variable {V K G : Type*}

/-- The network with other bounds on the durations. -/
@[expose] def withBounds (N : STNU V K G) (lo hi : K → G) : STNU V K G :=
  { N with lower := lo, upper := hi }

variable [AddCommGroup G] [LinearOrder G]

/-- Whether a strategy is total does not depend on the bounds. -/
theorem isTotalStrategy_withBounds {N : STNU V K G} {lo hi : K → G} {σ : (K → G) → V → G}
    {r : Reaction} : (N.withBounds lo hi).IsTotalStrategy σ r ↔ N.IsTotalStrategy σ r :=
  ⟨fun h => ⟨h.follows, h.dynamic⟩, fun h => ⟨h.follows, h.dynamic⟩⟩

/-- The result of bisection for the first of the levels `0, …, L - 1` whose bounds make the network
dynamically controllable, or `L`. Under `IsLevelled` it is this level, or `L` if there is none. -/
def failureLevel {n m : ℕ} (N : STNU (Fin n) (Fin m) G) (lo hi : ℕ → Fin m → G) (L : ℕ) : ℕ :=
  lowerBound (fun i => !(N.withBounds (lo i) (hi i)).isControllable) 0 L

/-- The search checks at most `Nat.log 2 L + 1` networks: it is the bisection `lowerBoundQ`, whose
queries are answered by `isControllable`. -/
theorem failureLevel_eq_eval_and_countQueries_le {n m : ℕ} (N : STNU (Fin n) (Fin m) G)
    (lo hi : ℕ → Fin m → G) (L : ℕ) :
    let oracle {ι : Type} : ProbeQuery ι → ι :=
      ProbeQuery.oracleOf fun i => !(N.withBounds (lo i) (hi i)).isControllable
    N.failureLevel lo hi L = (lowerBoundQ 0 L).eval oracle ∧
      (lowerBoundQ 0 L).countQueries oracle ≤ Nat.log 2 L + 1 :=
  ⟨by simp [failureLevel], countQueries_lowerBoundQ_le _ 0 L⟩

/-- Possibility profiles `π` with values in the sequence `α`, whose cut above `α i` is given by the
bounds `lo i` and `hi i` for each level `i < L`. The sequence is nondecreasing and starts at the
least element, and the bounds of each level below `L` make a well-formed network. The bounds of `N`
itself play no role. -/
structure IsLevelled {A : Type*} [CompleteLattice A] (N : STNU V K G) (π : K → G → A)
    (α : ℕ → A) (lo hi : ℕ → K → G) (L : ℕ) : Prop where
  monotone : Monotone α
  bot : α 0 = ⊥
  mem : ∀ k d, ∃ i, π k d = α i
  cut : ∀ i < L, ∀ k d, α i < π k d ↔ lo i k ≤ d ∧ d ≤ hi i k
  wellFormed : ∀ i < L, (N.withBounds (lo i) (hi i)).WellFormed

variable [IsOrderedAddMonoid G] {A : Type*} [CompleteLattice A] {n m L : ℕ}
  {N : STNU (Fin n) (Fin m) G} {π : Fin m → G → A} {α : ℕ → A} {lo hi : ℕ → Fin m → G}

/-- A level can be controlled if and only if some strategy for all positive durations succeeds on
the cut of the profiles. -/
private theorem IsLevelled.isDynamicallyControllable_iff (h : N.IsLevelled π α lo hi L) {i : ℕ}
    (hi' : i < L) : (N.withBounds (lo i) (hi i)).IsDynamicallyControllable ↔
      ∃ σ, N.IsTotalStrategy σ ∧ {ω | ∀ k, α i < π k (ω k)} ⊆ N.successes σ := by
  rw [isDynamicallyControllable_iff_exists_isTotalStrategy (h.wellFormed i hi')]
  simp only [h.cut i hi', isTotalStrategy_withBounds]
  rfl

/-- **The search finds the first controllable level**: the levels below `L` that can be controlled
are those from the result on. The result is at most `L`, and it is `L` if no level can be
controlled. -/
theorem IsLevelled.failureLevel_spec (h : N.IsLevelled π α lo hi L) :
    N.failureLevel lo hi L ≤ L ∧ ∀ i < L,
      ((N.withBounds (lo i) (hi i)).IsDynamicallyControllable ↔ N.failureLevel lo hi L ≤ i) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := lowerBound_spec
    (fun i => !(N.withBounds (lo i) (hi i)).isControllable) (lo := 0) (hi := L)
    fun i j _ hij hj => by
      have hi' := hij.trans_lt hj
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        isControllable_iff (h.wellFormed j hj), isControllable_iff (h.wellFormed i hi'),
        h.isDynamicallyControllable_iff hj, h.isDynamicallyControllable_iff hi']
      exact mt fun ⟨σ, hσ, hs⟩ =>
        ⟨σ, hσ, fun ω hω => hs fun k => (h.monotone hij).trans_lt (hω k)⟩
  refine ⟨by simpa [failureLevel] using h₁, fun i hi' => ?_⟩
  rw [← isControllable_iff (h.wellFormed i hi')]
  refine ⟨fun hc => le_of_not_gt fun hlt => ?_, fun hle => by simpa using h₃ i hle hi'⟩
  simpa [hc] using h₂ i i.zero_le hlt

/-- **No strategy does better than the level found**: every strategy for all positive durations
fails with at least this possibility. -/
theorem failureLevel_le_possibility (h : N.IsLevelled π α lo hi L) {σ : (Fin m → G) → Fin n → G}
    (hσ : N.IsTotalStrategy σ) :
    α (N.failureLevel lo hi L) ≤ possibility π (N.successes σ)ᶜ := by
  obtain ⟨hL, hspec⟩ := h.failureLevel_spec
  generalize N.failureLevel lo hi L = l at hL hspec
  cases l with
  | zero => exact h.bot ▸ bot_le
  | succ l =>
    have hl : l < L := by omega
    have hn : ¬ {ω | ∀ k, α l < π k (ω k)} ⊆ N.successes σ := fun hs => absurd
      ((hspec l hl).mp ((h.isDynamicallyControllable_iff hl).mpr ⟨σ, hσ, hs⟩)) (by omega)
    obtain ⟨ω, hω, hf⟩ := Set.not_subset.mp hn
    refine le_trans (le_iInf fun k => ?_) (possibility_le_iff.mp le_rfl ω hf)
    obtain ⟨j, hj⟩ := h.mem k (ω k)
    exact hj ▸ h.monotone (h.monotone.reflect_lt (hj ▸ hω k))

/-- **The level found is attained**: if it is below `L`, some strategy for all positive durations
fails with exactly this possibility. By `IsLevelled.failureLevel_spec` it is below `L` if and only
if some level can be controlled. -/
theorem exists_possibility_eq_failureLevel (h : N.IsLevelled π α lo hi L)
    (hl : N.failureLevel lo hi L < L) :
    ∃ σ, N.IsTotalStrategy σ ∧
      possibility π (N.successes σ)ᶜ = α (N.failureLevel lo hi L) := by
  obtain ⟨σ, hσ, hs⟩ :=
    (h.isDynamicallyControllable_iff hl).mp ((h.failureLevel_spec.2 _ hl).mpr le_rfl)
  refine ⟨σ, hσ, le_antisymm (possibility_le_iff.mpr fun ω hω => ?_)
    (failureLevel_le_possibility h hσ)⟩
  obtain ⟨k, hk⟩ := not_forall.mp fun h' => hω (hs h')
  refine (iInf_le _ k).trans ?_
  obtain ⟨j, hj⟩ := h.mem k (ω k)
  rw [hj] at hk ⊢
  rcases le_total j (N.failureLevel lo hi L) with h' | h'
  · exact h.monotone h'
  · exact ((h.monotone h').eq_of_not_lt hk).ge

/-! ### Example

A link that must end within `5` units takes `3` units, possibly `2` to `5`, and less possibly
`1` to `7`. -/

private def deadline : STNU (Fin 2) (Fin 1) ℤ where
  req i j := if i = 0 ∧ j = 1 then (5 : ℤ) else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 7

private def least (i : ℕ) (_ : Fin 1) : ℤ := if i = 0 then 1 else if i = 1 then 2 else 3

private def greatest (i : ℕ) (_ : Fin 1) : ℤ := if i = 0 then 7 else if i = 1 then 5 else 3

private def profile (_ : Fin 1) (d : ℤ) : Fin 4 :=
  if d = 3 then 3 else if 2 ≤ d ∧ d ≤ 5 then 2 else if 1 ≤ d ∧ d ≤ 7 then 1 else 0

private def level (i : ℕ) : Fin 4 :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else 3

private theorem isLevelled_deadline :
    deadline.IsLevelled profile level least greatest 3 where
  monotone i j h := by
    simp only [level]
    split_ifs <;> omega
  bot := rfl
  mem k d := by
    simp only [profile]
    split_ifs
    exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  cut i hi k d := by
    interval_cases i <;> simp only [profile, level, least, greatest] <;> split_ifs <;>
      simp_all <;> omega
  wellFormed i hi := by
    refine ⟨fun k => ?_, fun k => ?_, fun _ _ _ => Subsingleton.elim _ _⟩ <;>
      interval_cases i <;> simp [withBounds, least, greatest]

/-- The outer durations cannot be controlled: a duration of `7` misses the deadline. -/
private theorem not_isDynamicallyControllable_zero :
    ¬ (deadline.withBounds (least 0) (greatest 0)).IsDynamicallyControllable := by
  rintro ⟨σ, hv, -⟩
  have hs : (deadline.withBounds (least 0) (greatest 0)).IsSituation fun _ => 7 :=
    fun _ => by simp [withBounds, least, greatest]
  have h₁ : σ (fun _ => 7) 1 = σ (fun _ => 7) 0 + 7 := hv.follows _ hs 0
  have h₂ : (σ (fun _ => 7) 1 : WithTop ℤ) ≤ σ (fun _ => 7) 0 + (5 : ℤ) := by
    simpa [withBounds, deadline] using hv.meets _ hs 0 1
  have h₃ : σ (fun _ => 7) 1 ≤ σ (fun _ => 7) 0 + 5 := by exact_mod_cast h₂
  omega

/-- The durations from `2` to `5` can: they meet the deadline. -/
private theorem isDynamicallyControllable_one :
    (deadline.withBounds (least 1) (greatest 1)).IsDynamicallyControllable := by
  refine
    ⟨fun ω i => if i = 0 then 0 else ω 0, ⟨fun ω _ k => ?_, fun ω hω => ?_⟩, ?_⟩
  · simp [withBounds, deadline, Subsingleton.elim k 0]
  · have h : (ω 0 : WithTop ℤ) ≤ (5 : ℤ) := by exact_mod_cast (hω 0).2
    simp only [Fin.forall_fin_two]
    simpa [withBounds, deadline] using h
  · intro ω₁ ω₂ _ _ x hx _
    have : x = 0 := by
      by_contra h
      exact hx ⟨0, by simp only [withBounds, deadline]; omega⟩
    simp [this]

/-- The first level that can be controlled is `1`. Its value is the possibility of the durations
outside `2` to `5`. -/
private theorem failureLevel_deadline : deadline.failureLevel least greatest 3 = 1 := by
  have hs := isLevelled_deadline.failureLevel_spec.2
  have h₀ := (hs 0 (by decide)).not.mp not_isDynamicallyControllable_zero
  have h₁ := (hs 1 (by decide)).mp isDynamicallyControllable_one
  omega

/-- So the best strategy misses the deadline with the possibility of the outer durations. -/
private example : ∃ σ, deadline.IsTotalStrategy σ ∧
    possibility profile (deadline.successes σ)ᶜ = 1 := by
  have := exists_possibility_eq_failureLevel isLevelled_deadline
    (by simp [failureLevel_deadline])
  rwa [failureLevel_deadline] at this

/-- For the cut above `1` alone (`exists_possibility_failure_le_iff`), some strategy fails with
possibility at most `1`. -/
private example : ∃ σ, (deadline.withBounds (least 1) (greatest 1)).IsTotalStrategy σ ∧
    possibility profile ((deadline.withBounds (least 1) (greatest 1)).successes σ)ᶜ ≤ 1 :=
  (exists_possibility_failure_le_iff (by decide) (isLevelled_deadline.wellFormed 1 (by decide))
    (isLevelled_deadline.cut 1 (by decide))).mpr isDynamicallyControllable_one

/-- For the cut above `0`, no strategy excludes failure. -/
private example : ¬ ∃ σ, (deadline.withBounds (least 0) (greatest 0)).IsTotalStrategy σ ∧
    possibility profile ((deadline.withBounds (least 0) (greatest 0)).successes σ)ᶜ ≤ 0 :=
  (exists_possibility_failure_le_iff (by decide) (isLevelled_deadline.wellFormed 0 (by decide))
    (isLevelled_deadline.cut 0 (by decide))).not.mpr not_isDynamicallyControllable_zero

end STNU

end Cslib.Algorithms.TemporalNetworks
