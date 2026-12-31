/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Hopfield networks: asynchronous convergence and synchronous 2-cycles

Formalizes the finite-state Lyapunov dynamics of classical binary Hopfield networks on any finite
neuron index type `ι`, with arbitrary symmetric coupling matrix `J : Matrix ι ι ℝ` and arbitrary
threshold vector `θ : ι → ℝ`:

* **Hopfield (1982) asynchronous convergence:** under single-neuron updates with tie-breaking
  `0 ↦ +1` (or the tie-keeping variant), for any symmetric `J` with nonnegative diagonal
  `∀ i, 0 ≤ J i i`, the energy `energy J θ σ = -(1 / 2) ∑_{i, j} J_{ij} σ_i σ_j + ∑_i θ_i σ_i`
  never increases and decreases strictly on every non-tie flip. Any asynchronous trajectory makes
  strictly fewer than `2 ^ |ι|` flips and, under any fair schedule, reaches a fixed point of
  `syncStep J θ` in finite time ([Hopfield1982]).
* **Goles–Fogelman–Pellegrin (1985) synchronous 2-cycle theorem:** for any symmetric `J` (with no
  diagonal sign restriction) and any threshold vector `θ`, every synchronous orbit
  `t ↦ (syncStep J θ)^[t] σ₀` eventually enters a fixed point or a 2-cycle
  ([Goles1985]).

Binary spins are represented as `σ : ι → Bool` and read as `±1` via `Cslib.BitString.signVal`
(`false ↦ +1`, `true ↦ -1`). Two inline `private example` witnesses at the end of the file show
that (1) period 2 is sharp for synchronous updates (`J = !![0, -1; -1, 0]`, `θ = 0`) and (2) the
nonnegative-diagonal guard `0 ≤ J i i` is necessary for asynchronous convergence (`J = !![-1]`).

## Main definitions

* `Cslib.MachineLearning.Hopfield.Classical.hebbianCoupling`,
  `Cslib.MachineLearning.Hopfield.Classical.hebbianZeroDiag`: with-diagonal and zero-diagonal
  Hebbian coupling matrices.
* `Cslib.MachineLearning.Hopfield.Classical.energy`: classical Hopfield energy
  `-(1 / 2) ∑_{i, j} J_{ij} σ_i σ_j + ∑_i θ_i σ_i`.
* `Cslib.MachineLearning.Hopfield.Classical.localField`,
  `Cslib.MachineLearning.Hopfield.Classical.updateAt`,
  `Cslib.MachineLearning.Hopfield.Classical.asyncStep`,
  `Cslib.MachineLearning.Hopfield.Classical.asyncStepKeepTie`,
  `Cslib.MachineLearning.Hopfield.Classical.syncStep`,
  `Cslib.MachineLearning.Hopfield.Classical.asyncOrbit`,
  `Cslib.MachineLearning.Hopfield.Classical.IsFairSchedule`: update operators and schedules.
* `Cslib.MachineLearning.Hopfield.Classical.countPos`: number of `+1` (`false`) spins, used as a
  tie-breaking potential in lexicographic descent.

## Main results

* `Cslib.MachineLearning.Hopfield.Classical.card_filter_lt_of_lex_descent`,
  `Cslib.MachineLearning.Hopfield.Classical.le_step_of_ne_descent`,
  `Cslib.MachineLearning.Hopfield.Classical.eventually_const_of_lex_descent`,
  `Cslib.MachineLearning.Hopfield.Classical.countPos_lt_update_false`: finite-state lexicographic
  descent and tie-breaking helpers.

* `Cslib.MachineLearning.Hopfield.Classical.energy_flip_sub`: exact single-spin flip energy-change
  identity `energy J θ (Function.update σ i (!σ i)) - energy J θ σ =
  2 * signVal (σ i) * (localField J σ i - θ i) - 2 * J i i`.
* `Cslib.MachineLearning.Hopfield.Classical.energy_asyncStep_lt_of_ne`,
  `Cslib.MachineLearning.Hopfield.Classical.energy_asyncStep_le`,
  `Cslib.MachineLearning.Hopfield.Classical.energy_asyncStepKeepTie_lt`: Lyapunov descent.
* `Cslib.MachineLearning.Hopfield.Classical.asyncOrbit_flips_lt`,
  `Cslib.MachineLearning.Hopfield.Classical.asyncOrbit_terminates`,
  `Cslib.MachineLearning.Hopfield.Classical.asyncOrbitKeepTie_terminates`: `< 2 ^ |ι|` flip bound
  and finite-time convergence to a fixed point ([Hopfield1982]).
* `Cslib.MachineLearning.Hopfield.Classical.syncStep_eventually_period_two`: eventual period-2
  convergence of synchronous updates ([Goles1985]).

## References

* [E. Goles-Chacc, F. Fogelman-Soulie, and D. Pellegrin, *Decreasing energy functions as a tool for
  studying threshold networks*][Goles1985], Discrete Applied Mathematics 12(3), 261–277.
* [J. J. Hopfield, *Neural networks and physical systems with emergent collective computational
  abilities*][Hopfield1982], PNAS 79(8), 2554–2558.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Classical

open Cslib.BitString
open scoped BigOperators

section LexDescent

/-- Lexicographic descent flip bound on any finite state space: if `t ↦ (E (x t), -c (x t))`
never increases and decreases strictly whenever `P t` holds, then `P` holds strictly fewer than
`Fintype.card α` times before any `T`. -/
theorem card_filter_lt_of_lex_descent {α : Type*} [Fintype α]
    (E : α → ℝ) (c : α → ℕ) (x : ℕ → α) (P : ℕ → Prop) [DecidablePred P]
    (hle : ∀ t, E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) ≤ c (x (t + 1))))
    (hlt : ∀ t, P t →
      E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) < c (x (t + 1))))
    (T : ℕ) :
    ((Finset.range T).filter P).card < Fintype.card α := by
  classical
  let leR : α → α → Prop := fun a b => E a < E b ∨ (E a = E b ∧ c b ≤ c a)
  let ltR : α → α → Prop := fun a b => E a < E b ∨ (E a = E b ∧ c b < c a)
  have hle_trans {a b d : α} (h1 : leR a b) (h2 : leR b d) : leR a d := by
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (lt_of_lt_of_eq h1 h2)
    · exact Or.inl (lt_of_eq_of_lt h1 h2)
    · exact Or.inr ⟨h1.trans h2, h2'.trans h1'⟩
  have hle_of_le {s t : ℕ} (hst : s ≤ t) : leR (x t) (x s) := by
    induction hst with
    | refl => exact Or.inr ⟨rfl, le_rfl⟩
    | step _ ih => exact hle_trans (hle _) ih
  have hlt_of_P {s t : ℕ} (hst : s < t) (hs : P s) : ltR (x t) (x s) := by
    rcases hle_of_le hst with h1 | ⟨h1, h1'⟩ <;> rcases hlt s hs with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (lt_of_lt_of_eq h1 h2)
    · exact Or.inl (lt_of_eq_of_lt h1 h2)
    · exact Or.inr ⟨h1.trans h2, lt_of_lt_of_le h2' h1'⟩
  have hne_of_lt {a b : α} (h : ltR a b) : a ≠ b := by
    rintro rfl; rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  let F := (Finset.range T).filter P
  have hT_notMem : T ∉ F := by simp [F]
  have hinj : Set.InjOn x (insert T F : Finset ℕ) := by
    intro s hs t ht hEq
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, F,
      Finset.mem_filter, Finset.mem_range] at hs ht
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hs' : P s := by
        rcases hs with rfl | ⟨_, h⟩
        · rcases ht with rfl | ⟨ht', _⟩ <;> omega
        · exact h
      exact (hne_of_lt (hlt_of_P hlt hs') hEq.symm).elim
    · rfl
    · have ht' : P t := by
        rcases ht with rfl | ⟨_, h⟩
        · rcases hs with rfl | ⟨hs', _⟩ <;> omega
        · exact h
      exact (hne_of_lt (hlt_of_P hgt ht') hEq).elim
  have hcard : (insert T F).card ≤ Fintype.card α := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  rwa [Finset.card_insert_of_notMem hT_notMem] at hcard

private theorem finite_of_lex_descent {α : Type*} [Finite α]
    (E : α → ℝ) (c : α → ℕ) (x : ℕ → α) (P : ℕ → Prop)
    (hle : ∀ t, E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) ≤ c (x (t + 1))))
    (hlt : ∀ t, P t →
      E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) < c (x (t + 1)))) :
    {t : ℕ | P t}.Finite := by
  classical
  have : Fintype α := Fintype.ofFinite α
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card α)
  let T := S.sup id + 1
  have hSF : S ⊆ (Finset.range T).filter P := fun t ht =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)), hSsub ht⟩
  have hlt_card := card_filter_lt_of_lex_descent E c x P hle hlt T
  have hle_card := Finset.card_le_card hSF
  omega

/-- Converting strict lexicographic descent on state changes into weak descent at every step. -/
theorem le_step_of_ne_descent {α : Type*} (E : α → ℝ) (c : α → ℕ) (x : ℕ → α)
    (hstep : ∀ t, x (t + 1) ≠ x t →
      E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) < c (x (t + 1)))) (t : ℕ) :
    E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) ≤ c (x (t + 1))) := by
  by_cases h : x (t + 1) = x t
  · exact Or.inr ⟨h ▸ rfl, h ▸ le_rfl⟩
  · rcases hstep t h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2.le⟩

/-- Lexicographic descent termination on any finite state space: if every state change strictly
decreases `(E (x t), -c (x t))`, then `x` is eventually constant. -/
theorem eventually_const_of_lex_descent {α : Type*} [Finite α]
    (E : α → ℝ) (c : α → ℕ) (x : ℕ → α)
    (hstep : ∀ t, x (t + 1) ≠ x t →
      E (x (t + 1)) < E (x t) ∨ (E (x (t + 1)) = E (x t) ∧ c (x t) < c (x (t + 1)))) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, x t = x T₀ := by
  have hfin := finite_of_lex_descent E c x (fun t => x (t + 1) ≠ x t)
    (le_step_of_ne_descent E c x hstep) hstep
  let T₀ := hfin.toFinset.sup id + 1
  refine ⟨T₀, fun t ht => ?_⟩
  induction ht with
  | refl => rfl
  | @step m hm ih =>
    have hnot : m ∉ hfin.toFinset := fun hmem => by
      have h1 : m ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      have h2 : hfin.toFinset.sup id + 1 ≤ m := hm
      omega
    have heq : x (m + 1) = x m := by
      by_contra hne
      exact hnot (hfin.mem_toFinset.mpr hne)
    exact heq.trans ih

end LexDescent

section Dynamics

variable {ι μ : Type*}

/-- With-diagonal Hebbian coupling matrix `J_{ij} = ∑_k σ^k_i σ^k_j`. -/
def hebbianCoupling [Fintype μ] (ξ : μ → ι → Bool) : Matrix ι ι ℝ :=
  fun i j => ∑ k : μ, signVal (ξ k i) * signVal (ξ k j)

/-- Zero-diagonal Hebbian coupling matrix `J_{ij} = ∑_k σ^k_i σ^k_j` for `i ≠ j` and `J_{ii} = 0`
([Hopfield1982]). -/
def hebbianZeroDiag [Fintype μ] [DecidableEq ι] (ξ : μ → ι → Bool) : Matrix ι ι ℝ :=
  fun i j => if i = j then 0 else ∑ k : μ, signVal (ξ k i) * signVal (ξ k j)

/-- Entry formula for `hebbianCoupling`. -/
theorem hebbianCoupling_apply [Fintype μ] (ξ : μ → ι → Bool) (i j : ι) :
    hebbianCoupling ξ i j = ∑ k : μ, signVal (ξ k i) * signVal (ξ k j) := by
  rw [hebbianCoupling]

/-- Entry formula for `hebbianZeroDiag`. -/
theorem hebbianZeroDiag_apply [Fintype μ] [DecidableEq ι] (ξ : μ → ι → Bool) (i j : ι) :
    hebbianZeroDiag ξ i j = if i = j then 0 else ∑ k : μ, signVal (ξ k i) * signVal (ξ k j) := by
  rw [hebbianZeroDiag]

/-- `hebbianCoupling` is symmetric. -/
theorem hebbianCoupling_isSymm [Fintype μ] (ξ : μ → ι → Bool) :
    (hebbianCoupling ξ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hebbianCoupling_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Diagonal entries of `hebbianCoupling` equal `Fintype.card μ`. -/
@[simp]
theorem hebbianCoupling_diag [Fintype μ] (ξ : μ → ι → Bool) (i : ι) :
    hebbianCoupling ξ i i = (Fintype.card μ : ℝ) := by
  simp [hebbianCoupling_apply, signVal_mul_self]

/-- `hebbianZeroDiag` is symmetric. -/
theorem hebbianZeroDiag_isSymm [Fintype μ] [DecidableEq ι] (ξ : μ → ι → Bool) :
    (hebbianZeroDiag ξ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hebbianZeroDiag_apply]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Diagonal entries of `hebbianZeroDiag` vanish. -/
@[simp]
theorem hebbianZeroDiag_diag [Fintype μ] [DecidableEq ι] (ξ : μ → ι → Bool) (i : ι) :
    hebbianZeroDiag ξ i i = 0 := by
  simp [hebbianZeroDiag_apply]

/-- Asynchronous trajectory starting from `σ₀` following schedule `sched : ℕ → ι` and single-site
update operator `step`. -/
def asyncOrbit (step : (ι → Bool) → ι → (ι → Bool)) (sched : ℕ → ι) (σ₀ : ι → Bool) :
    ℕ → (ι → Bool)
  | 0 => σ₀
  | t + 1 => step (asyncOrbit step sched σ₀ t) (sched t)

/-- Initial state of `asyncOrbit`. -/
@[simp]
theorem asyncOrbit_zero (step : (ι → Bool) → ι → (ι → Bool)) (sched : ℕ → ι) (σ₀ : ι → Bool) :
    asyncOrbit step sched σ₀ 0 = σ₀ := by
  rw [asyncOrbit]

/-- Recurrence step of `asyncOrbit`. -/
@[simp]
theorem asyncOrbit_succ (step : (ι → Bool) → ι → (ι → Bool)) (sched : ℕ → ι) (σ₀ : ι → Bool)
    (t : ℕ) :
    asyncOrbit step sched σ₀ (t + 1) = step (asyncOrbit step sched σ₀ t) (sched t) := by
  rw [asyncOrbit]

/-- A schedule `sched : ℕ → ι` is fair if every neuron `i : ι` is visited infinitely often. -/
@[expose] def IsFairSchedule (sched : ℕ → ι) : Prop :=
  ∀ (i : ι) (T : ℕ), ∃ t ≥ T, sched t = i

/-- For every nonempty finite `ι`, a fair schedule exists (round-robin). -/
theorem exists_isFairSchedule [Finite ι] [Nonempty ι] : ∃ sched : ℕ → ι, IsFairSchedule sched := by
  have : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨fun t => e.symm ⟨t % Fintype.card ι, Nat.mod_lt t hN⟩, fun i T => ?_⟩
  refine ⟨T * Fintype.card ι + (e i).val,
    le_trans (Nat.le_mul_of_pos_right T hN) (Nat.le_add_right _ _), ?_⟩
  have hmod : (T * Fintype.card ι + (e i).val) % Fintype.card ι = (e i).val := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (e i).isLt]
  have hfin : (⟨(T * Fintype.card ι + (e i).val) % Fintype.card ι,
      Nat.mod_lt _ hN⟩ : Fin (Fintype.card ι)) = e i := Fin.ext hmod
  exact (congrArg e.symm hfin).trans (e.symm_apply_apply i)

variable [Fintype ι]

/-- Classical Hopfield quadratic energy ([Hopfield1982, Eq. (7)]):
`E(σ) = -(1 / 2) ∑_{i, j} J_{ij} σ_i σ_j + ∑_i θ_i σ_i`, where `σ_i = signVal (σ i)`. -/
def energy (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, J i j * signVal (σ i) * signVal (σ j) +
    ∑ i : ι, θ i * signVal (σ i)

/-- Defining formula for `energy`. -/
theorem energy_def (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) :
    energy J θ σ = -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, J i j * signVal (σ i) * signVal (σ j) +
      ∑ i : ι, θ i * signVal (σ i) := by
  rw [energy]

/-- Local field `h_i(σ) = ∑_j J_{ij} σ_j` acting on neuron `i`. -/
def localField (J : Matrix ι ι ℝ) (σ : ι → Bool) (i : ι) : ℝ :=
  ∑ j : ι, J i j * signVal (σ j)

/-- Defining formula for `localField`. -/
theorem localField_def (J : Matrix ι ι ℝ) (σ : ι → Bool) (i : ι) :
    localField J σ i = ∑ j : ι, J i j * signVal (σ j) := by
  rw [localField]

/-- Single-neuron threshold update value `T_i(σ) = signRound (fun k => h_k(σ) - θ_k) i`
(with `0 ↦ +1`). -/
def updateAt (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) : Bool :=
  signRound (fun k => localField J σ k - θ k) i

/-- Defining formula for `updateAt`. -/
theorem updateAt_def (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) :
    updateAt J θ σ i = signRound (fun k => localField J σ k - θ k) i := by
  rw [updateAt]

/-- Synchronous (parallel) Hopfield update `σ ↦ signRound (fun k => localField J σ k - θ k)`. -/
def syncStep (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) : ι → Bool :=
  signRound (fun k => localField J σ k - θ k)

/-- Coordinate evaluation of `syncStep`. -/
theorem syncStep_apply (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) :
    syncStep J θ σ i = updateAt J θ σ i := by
  rw [syncStep, updateAt]

/-- Number of `+1` (`false`, under `signVal`) spins in configuration `σ`, used as a tie-breaking
potential for `0 ↦ +1` asynchronous updates. -/
def countPos (σ : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i : ι => σ i = false).card

/-- Defining formula for `countPos`. -/
theorem countPos_def (σ : ι → Bool) :
    countPos σ = (Finset.univ.filter fun i : ι => σ i = false).card := by
  rw [countPos]

variable [DecidableEq ι]

/-- Asynchronous single-spin update of configuration `σ` at neuron `i` with `0 ↦ +1`. -/
def asyncStep (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) : ι → Bool :=
  Function.update σ i (updateAt J θ σ i)

/-- Defining formula for `asyncStep`. -/
theorem asyncStep_def (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) :
    asyncStep J θ σ i = Function.update σ i (updateAt J θ σ i) := by
  rw [asyncStep]

/-- Asynchronous single-spin update at neuron `i` that leaves `σ` unchanged on a tie
`localField J σ i = θ i`. -/
def asyncStepKeepTie (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) : ι → Bool :=
  if localField J σ i = θ i then σ else asyncStep J θ σ i

/-- Defining formula for `asyncStepKeepTie`. -/
theorem asyncStepKeepTie_def (J : Matrix ι ι ℝ) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) :
    asyncStepKeepTie J θ σ i = if localField J σ i = θ i then σ else asyncStep J θ σ i := by
  rw [asyncStepKeepTie]

/-- Flipping a `-1` (`true`) spin to `+1` (`false`) strictly increases `countPos`. -/
theorem countPos_lt_update_false {σ : ι → Bool} {i : ι} (hi : σ i = true) :
    countPos σ < countPos (Function.update σ i false) := by
  rw [countPos_def, countPos_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji, hj]
  · intro heq
    have hmem : i ∈ Finset.univ.filter (fun j => Function.update σ i false j = false) := by simp
    rw [← heq] at hmem
    simp [hi] at hmem

omit [Fintype ι] in
/-- **Single-spin Lyapunov non-increase for any `signRound`-threshold update:** if flipping neuron
`i` whenever `signVal (σ i) * field σ i ≤ 0` does not increase `E`, then updating `σ i` to
`signRound (field σ) i` does not increase `E`. -/
theorem signRound_asyncStep_le (E : (ι → Bool) → ℝ) (field : (ι → Bool) → ι → ℝ)
    (σ : ι → Bool) (i : ι)
    (hflip_le : signVal (σ i) * field σ i ≤ 0 → E (Function.update σ i (!σ i)) ≤ E σ) :
    E (Function.update σ i (signRound (field σ) i)) ≤ E σ := by
  by_cases hb : signRound (field σ) i = σ i
  · rw [hb, Function.update_eq_self]
  · rw [Bool.eq_not_iff.mpr hb]
    refine hflip_le ?_
    by_contra hpos
    push Not at hpos
    exact hb (signRound_eq_of_mul_pos hpos)

omit [Fintype ι] in
/-- **Strict single-spin Lyapunov decrease on any non-tie `signRound` flip:** if flipping neuron `i`
whenever `signVal (σ i) * field σ i < 0` strictly decreases `E`, then any non-tie flip strictly
decreases `E`. -/
theorem signRound_asyncStep_lt_of_ne_zero (E : (ι → Bool) → ℝ) (field : (ι → Bool) → ι → ℝ)
    (σ : ι → Bool) (i : ι)
    (hflip_lt : signVal (σ i) * field σ i < 0 → E (Function.update σ i (!σ i)) < E σ)
    (hflip : Function.update σ i (signRound (field σ) i) ≠ σ) (hne : field σ i ≠ 0) :
    E (Function.update σ i (signRound (field σ) i)) < E σ := by
  have hb : signRound (field σ) i ≠ σ i := fun h => hflip (by rw [h, Function.update_eq_self])
  rw [Bool.eq_not_iff.mpr hb]
  refine hflip_lt ?_
  by_contra hge
  push Not at hge
  rcases hge.eq_or_lt with h0 | hpos
  · have hs : signVal (σ i) ≠ 0 := by cases σ i <;> simp
    exact hne ((mul_eq_zero.mp h0.symm).resolve_left hs)
  · exact hb (signRound_eq_of_mul_pos hpos)

private theorem signRound_asyncStep_lex_descent (E : (ι → Bool) → ℝ) (field : (ι → Bool) → ι → ℝ)
    (hflip_le : ∀ σ i, signVal (σ i) * field σ i ≤ 0 → E (Function.update σ i (!σ i)) ≤ E σ)
    (hflip_lt : ∀ σ i, signVal (σ i) * field σ i < 0 → E (Function.update σ i (!σ i)) < E σ)
    (σ : ι → Bool) (i : ι) (hflip : Function.update σ i (signRound (field σ) i) ≠ σ) :
    E (Function.update σ i (signRound (field σ) i)) < E σ ∨
      (E (Function.update σ i (signRound (field σ) i)) = E σ ∧
        countPos σ < countPos (Function.update σ i (signRound (field σ) i))) := by
  by_cases h0 : field σ i = 0
  · rcases (signRound_asyncStep_le E field σ i (hflip_le σ i)).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hupd : signRound (field σ) i = false := by simp [signRound_apply, h0]
      have hsi : σ i = true := by
        cases hs : σ i
        · exact (hflip (by rw [hupd, ← hs, Function.update_eq_self])).elim
        · rfl
      rw [hupd]
      exact countPos_lt_update_false hsi
  · exact Or.inl (signRound_asyncStep_lt_of_ne_zero E field σ i (hflip_lt σ i) hflip h0)

private theorem signRound_asyncOrbit_flips_lt (E : (ι → Bool) → ℝ) (field : (ι → Bool) → ι → ℝ)
    (hflip_le : ∀ σ i, signVal (σ i) * field σ i ≤ 0 → E (Function.update σ i (!σ i)) ≤ E σ)
    (hflip_lt : ∀ σ i, signVal (σ i) * field σ i < 0 → E (Function.update σ i (!σ i)) < E σ)
    (sched : ℕ → ι) (σ₀ : ι → Bool) (T : ℕ) :
    let step := fun σ i => Function.update σ i (signRound (field σ) i)
    ((Finset.range T).filter fun t =>
      asyncOrbit step sched σ₀ (t + 1) ≠ asyncOrbit step sched σ₀ t).card < 2 ^ Fintype.card ι := by
  intro step
  have hstep : ∀ t, asyncOrbit step sched σ₀ (t + 1) ≠ asyncOrbit step sched σ₀ t → _ :=
    fun t hflip => signRound_asyncStep_lex_descent E field hflip_le hflip_lt
      (asyncOrbit step sched σ₀ t) (sched t) hflip
  have hcard : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by simp
  rw [← hcard]
  exact card_filter_lt_of_lex_descent E countPos (asyncOrbit step sched σ₀) _
    (le_step_of_ne_descent _ _ _ hstep) hstep T

/-- **Flip-count bound and finite-time termination for any `signRound`-threshold asynchronous
Lyapunov system:** under any fair schedule, the orbit makes strictly fewer than `2 ^ |ι|` flips in
any prefix `[0, T)`, reaches a fixed point `∀ i, signRound (field σ*) i = σ* i` in finite time,
and remains constant thereafter. -/
theorem signRound_asyncOrbit_terminates (E : (ι → Bool) → ℝ) (field : (ι → Bool) → ι → ℝ)
    (hflip_le : ∀ σ i, signVal (σ i) * field σ i ≤ 0 → E (Function.update σ i (!σ i)) ≤ E σ)
    (hflip_lt : ∀ σ i, signVal (σ i) * field σ i < 0 → E (Function.update σ i (!σ i)) < E σ)
    {sched : ℕ → ι} (hfair : IsFairSchedule sched) (σ₀ : ι → Bool) :
    let step := fun σ i => Function.update σ i (signRound (field σ) i)
    (∀ T, ((Finset.range T).filter fun t =>
        asyncOrbit step sched σ₀ (t + 1) ≠ asyncOrbit step sched σ₀ t).card < 2 ^ Fintype.card ι) ∧
    ∃ T₀ : ℕ, (∀ i : ι, signRound (field (asyncOrbit step sched σ₀ T₀)) i =
        asyncOrbit step sched σ₀ T₀ i) ∧
      ∀ t ≥ T₀, asyncOrbit step sched σ₀ t = asyncOrbit step sched σ₀ T₀ := by
  intro step
  refine ⟨signRound_asyncOrbit_flips_lt E field hflip_le hflip_lt sched σ₀, ?_⟩
  have hstep : ∀ t, asyncOrbit step sched σ₀ (t + 1) ≠ asyncOrbit step sched σ₀ t → _ :=
    fun t hflip => signRound_asyncStep_lex_descent E field hflip_le hflip_lt
      (asyncOrbit step sched σ₀ t) (sched t) hflip
  obtain ⟨T₀, hconst⟩ :=
    eventually_const_of_lex_descent E countPos (asyncOrbit step sched σ₀) hstep
  refine ⟨T₀, fun i => ?_, hconst⟩
  obtain ⟨t, ht, hst⟩ := hfair i T₀
  have h1 := congrFun (hconst (t + 1) (by omega)) i
  have h2 := hconst t ht
  simpa only [asyncOrbit_succ, step, h2, hst, Function.update_self] using h1

/-- **Exact single-spin flip energy-change identity** ([Hopfield1982]): for symmetric `J`, flipping
neuron `i` from `σ i` to `!(σ i)` changes the energy by
`energy J θ (Function.update σ i (!σ i)) - energy J θ σ =
  2 * signVal (σ i) * (localField J σ i - θ i) - 2 * J i i`. -/
theorem energy_flip_sub {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ) (σ : ι → Bool) (i : ι) :
    energy J θ (Function.update σ i (!σ i)) - energy J θ σ =
      2 * signVal (σ i) * (localField J σ i - θ i) - 2 * J i i := by
  set σ' := Function.update σ i (!σ i)
  have hsym (a b : ι) : J a b = J b a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hJ b) a
  have hval_i : signVal (σ' i) = -signVal (σ i) := by simp [σ']
  have hval_ne {j : ι} (hj : j ≠ i) : signVal (σ' j) = signVal (σ j) := by simp [σ', hj]
  have hq (τ : ι → Bool) :
      (∑ a : ι, ∑ b : ι, J a b * signVal (τ a) * signVal (τ b)) =
        J i i + 2 * signVal (τ i) * (∑ j ∈ Finset.univ.erase i, J i j * signVal (τ j)) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          J a b * signVal (τ a) * signVal (τ b) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsplit :
        (∑ a ∈ Finset.univ.erase i, ∑ b : ι, J a b * signVal (τ a) * signVal (τ b)) =
        (∑ a ∈ Finset.univ.erase i, J a i * signVal (τ a) * signVal (τ i)) +
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          J a b * signVal (τ a) * signVal (τ b)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit]
    have hcol : (∑ a ∈ Finset.univ.erase i, J a i * signVal (τ a) * signVal (τ i)) =
        signVal (τ i) * ∑ j ∈ Finset.univ.erase i, J i j * signVal (τ j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hsym a i]; ring
    have hrow : (∑ j ∈ Finset.univ.erase i, J i j * signVal (τ i) * signVal (τ j)) =
        signVal (τ i) * ∑ j ∈ Finset.univ.erase i, J i j * signVal (τ j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hdiag : J i i * signVal (τ i) * signVal (τ i) = J i i := by
      rw [mul_assoc, signVal_mul_self, mul_one]
    rw [hcol, hrow, hdiag]; ring
  have hrest1 : (∑ j ∈ Finset.univ.erase i, J i j * signVal (σ' j)) =
      ∑ j ∈ Finset.univ.erase i, J i j * signVal (σ j) :=
    Finset.sum_congr rfl fun j hj => by rw [hval_ne (Finset.ne_of_mem_erase hj)]
  have hrest2 :
      (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        J a b * signVal (σ' a) * signVal (σ' b)) =
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        J a b * signVal (σ a) * signVal (σ b) :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [hval_ne (Finset.ne_of_mem_erase ha), hval_ne (Finset.ne_of_mem_erase hb)]
  have hθ : (∑ a : ι, θ a * signVal (σ' a)) - (∑ a : ι, θ a * signVal (σ a)) =
      -2 * (θ i * signVal (σ i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hval_i]
    have hrestθ : (∑ a ∈ Finset.univ.erase i, θ a * signVal (σ' a)) =
        ∑ a ∈ Finset.univ.erase i, θ a * signVal (σ a) :=
      Finset.sum_congr rfl fun a ha => by rw [hval_ne (Finset.ne_of_mem_erase ha)]
    rw [hrestθ]; ring
  have hfield : signVal (σ i) * (∑ j ∈ Finset.univ.erase i, J i j * signVal (σ j)) =
      signVal (σ i) * localField J σ i - J i i := by
    rw [localField_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add]
    have hself : signVal (σ i) * (J i i * signVal (σ i)) = J i i := by
      calc signVal (σ i) * (J i i * signVal (σ i))
          = J i i * (signVal (σ i) * signVal (σ i)) := by ring
        _ = J i i := by rw [signVal_mul_self, mul_one]
    linarith
  rw [energy_def, energy_def, hq σ', hq σ, hval_i, hrest1, hrest2]
  linarith [hθ, hfield]

/-- Exact energy-change identity for any single-spin update `Function.update σ i b`. -/
theorem energy_update_sub {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ) (σ : ι → Bool) (i : ι)
    (b : Bool) :
    energy J θ (Function.update σ i b) - energy J θ σ =
      if b = σ i then 0
      else 2 * signVal (σ i) * (localField J σ i - θ i) - 2 * J i i := by
  by_cases hb : b = σ i
  · subst hb; simp
  · have hb' : b = !σ i := by cases b <;> cases h : σ i <;> simp_all
    rw [ite_eq_right hb, hb']
    exact energy_flip_sub hJ θ σ i

/-- **Strict energy decrease on every non-tie flip** ([Hopfield1982]): for symmetric `J` with
`0 ≤ J i i`, if `asyncStep J θ σ i ≠ σ` and `localField J σ i ≠ θ i`, then
`energy J θ (asyncStep J θ σ i) < energy J θ σ`. -/
theorem energy_asyncStep_lt_of_ne {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ) (σ : ι → Bool)
    (i : ι) (hdiag : 0 ≤ J i i) (hflip : asyncStep J θ σ i ≠ σ)
    (hne : localField J σ i ≠ θ i) :
    energy J θ (asyncStep J θ σ i) < energy J θ σ := by
  rw [asyncStep_def, updateAt_def] at hflip ⊢
  exact signRound_asyncStep_lt_of_ne_zero (energy J θ) (fun τ k => localField J τ k - θ k) σ i
    (fun h => by linarith [energy_flip_sub hJ θ σ i]) hflip (sub_ne_zero.mpr hne)

/-- **Energy non-increase under asynchronous update** ([Hopfield1982]): for symmetric `J` with
`0 ≤ J i i`, `energy J θ (asyncStep J θ σ i) ≤ energy J θ σ` (including on ties). -/
theorem energy_asyncStep_le {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ) (σ : ι → Bool) (i : ι)
    (hdiag : 0 ≤ J i i) :
    energy J θ (asyncStep J θ σ i) ≤ energy J θ σ := by
  rw [asyncStep_def, updateAt_def]
  exact signRound_asyncStep_le (energy J θ) (fun τ k => localField J τ k - θ k) σ i
    (fun h => by linarith [energy_flip_sub hJ θ σ i])

/-- **Strict energy decrease on every flip under the tie-keeping rule:** for symmetric `J` with
`0 ≤ J i i`, every flip of `asyncStepKeepTie J θ` strictly lowers `energy J θ`. -/
theorem energy_asyncStepKeepTie_lt {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ) (σ : ι → Bool)
    (i : ι) (hdiag : 0 ≤ J i i) (hflip : asyncStepKeepTie J θ σ i ≠ σ) :
    energy J θ (asyncStepKeepTie J θ σ i) < energy J θ σ := by
  rw [asyncStepKeepTie_def] at hflip ⊢
  by_cases h0 : localField J σ i = θ i
  · simp [h0] at hflip
  · simp only [h0, ↓reduceIte] at hflip ⊢
    exact energy_asyncStep_lt_of_ne hJ θ σ i hdiag hflip h0

private theorem asyncStep_eq_signRound (J : Matrix ι ι ℝ) (θ : ι → ℝ) :
    asyncStep J θ = fun σ i =>
      Function.update σ i (signRound (fun k => localField J σ k - θ k) i) := by
  funext σ i
  rw [asyncStep_def, updateAt_def]

/-- **At most `2 ^ |ι| - 1` flips** occur in any asynchronous Hopfield trajectory for symmetric `J`
with nonnegative diagonal ([Hopfield1982]). -/
theorem asyncOrbit_flips_lt {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (hdiag : ∀ i, 0 ≤ J i i)
    (θ : ι → ℝ) (sched : ℕ → ι) (σ₀ : ι → Bool) (T : ℕ) :
    ((Finset.range T).filter fun t =>
      asyncOrbit (asyncStep J θ) sched σ₀ (t + 1) ≠
        asyncOrbit (asyncStep J θ) sched σ₀ t).card < 2 ^ Fintype.card ι := by
  rw [asyncStep_eq_signRound]
  exact signRound_asyncOrbit_flips_lt (energy J θ) (fun τ k => localField J τ k - θ k)
    (fun σ i h => by linarith [energy_flip_sub hJ θ σ i, hdiag i])
    (fun σ i h => by linarith [energy_flip_sub hJ θ σ i, hdiag i]) sched σ₀ T

/-- **Finite-time convergence to a fixed point** ([Hopfield1982]): for symmetric `J` with
`∀ i, 0 ≤ J i i`, any threshold vector `θ`, and any fair asynchronous schedule, the orbit reaches a
fixed point of `syncStep J θ` in finite time and stays constant thereafter. -/
theorem asyncOrbit_terminates {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (hdiag : ∀ i, 0 ≤ J i i)
    (θ : ι → ℝ) {sched : ℕ → ι} (hfair : IsFairSchedule sched) (σ₀ : ι → Bool) :
    ∃ T₀ : ℕ, asyncOrbit (asyncStep J θ) sched σ₀ T₀ ∈ Function.fixedPoints (syncStep J θ) ∧
      ∀ t ≥ T₀, asyncOrbit (asyncStep J θ) sched σ₀ t =
        asyncOrbit (asyncStep J θ) sched σ₀ T₀ := by
  rw [asyncStep_eq_signRound]
  obtain ⟨_, T₀, hfix, hconst⟩ := signRound_asyncOrbit_terminates (energy J θ)
    (fun τ k => localField J τ k - θ k)
    (fun σ i h => by linarith [energy_flip_sub hJ θ σ i, hdiag i])
    (fun σ i h => by linarith [energy_flip_sub hJ θ σ i, hdiag i]) hfair σ₀
  refine ⟨T₀, ?_, hconst⟩
  ext i
  simpa only [syncStep_apply, updateAt_def] using hfix i

/-- **Finite-time convergence under the tie-keeping rule:** for symmetric `J` with `∀ i, 0 ≤ J i i`
and any fair schedule, the tie-keeping orbit makes `< 2 ^ |ι|` flips and reaches a configuration
invariant under `asyncStepKeepTie J θ · i` for every `i`. -/
theorem asyncOrbitKeepTie_terminates {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (hdiag : ∀ i, 0 ≤ J i i)
    (θ : ι → ℝ) {sched : ℕ → ι} (hfair : IsFairSchedule sched) (σ₀ : ι → Bool) :
    (∀ T, ((Finset.range T).filter fun t =>
        asyncOrbit (asyncStepKeepTie J θ) sched σ₀ (t + 1) ≠
          asyncOrbit (asyncStepKeepTie J θ) sched σ₀ t).card < 2 ^ Fintype.card ι) ∧
    ∃ T₀ : ℕ, (∀ i : ι,
        asyncStepKeepTie J θ (asyncOrbit (asyncStepKeepTie J θ) sched σ₀ T₀) i =
          asyncOrbit (asyncStepKeepTie J θ) sched σ₀ T₀) ∧
      ∀ t ≥ T₀, asyncOrbit (asyncStepKeepTie J θ) sched σ₀ t =
        asyncOrbit (asyncStepKeepTie J θ) sched σ₀ T₀ := by
  have hdesc (t : ℕ)
      (hflip : asyncOrbit (asyncStepKeepTie J θ) sched σ₀ (t + 1) ≠
        asyncOrbit (asyncStepKeepTie J θ) sched σ₀ t) :
      energy J θ (asyncOrbit (asyncStepKeepTie J θ) sched σ₀ (t + 1)) <
        energy J θ (asyncOrbit (asyncStepKeepTie J θ) sched σ₀ t) ∨
      (energy J θ (asyncOrbit (asyncStepKeepTie J θ) sched σ₀ (t + 1)) =
        energy J θ (asyncOrbit (asyncStepKeepTie J θ) sched σ₀ t) ∧ (0 : ℕ) < 0) :=
    Or.inl (energy_asyncStepKeepTie_lt hJ θ _ _ (hdiag _) hflip)
  refine ⟨fun T => ?_, ?_⟩
  · have hcard : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by simp
    rw [← hcard]
    exact card_filter_lt_of_lex_descent (energy J θ) (fun _ => 0)
      (asyncOrbit (asyncStepKeepTie J θ) sched σ₀) _
      (le_step_of_ne_descent (energy J θ) (fun _ => 0)
        (asyncOrbit (asyncStepKeepTie J θ) sched σ₀) hdesc) hdesc T
  · obtain ⟨T₀, hconst⟩ := eventually_const_of_lex_descent (energy J θ) (fun _ => 0) _ hdesc
    refine ⟨T₀, fun i => ?_, hconst⟩
    obtain ⟨t, ht, hst⟩ := hfair i T₀
    have h1 := hconst (t + 1) (by omega)
    have h2 := hconst t ht
    simpa [asyncOrbit_succ, h2, hst] using h1

omit [DecidableEq ι] in
private theorem syncStep_pair_descent {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ)
    (σ₀ : ι → Bool) :
    let σ : ℕ → (ι → Bool) := fun t => (syncStep J θ)^[t] σ₀
    let L : (ι → Bool) × (ι → Bool) → ℝ := fun p =>
      -∑ i : ι, signVal (p.1 i) * localField J p.2 i +
        ∑ i : ι, θ i * (signVal (p.1 i) + signVal (p.2 i))
    let c : (ι → Bool) × (ι → Bool) → ℕ := fun p => countPos p.1 + countPos p.2
    let p : ℕ → (ι → Bool) × (ι → Bool) := fun t => (σ (t + 1), σ t)
    ∀ t,
      (L (p (t + 1)) < L (p t) ∨ (L (p (t + 1)) = L (p t) ∧ c (p t) ≤ c (p (t + 1)))) ∧
      (σ (t + 2) ≠ σ t →
        L (p (t + 1)) < L (p t) ∨ (L (p (t + 1)) = L (p t) ∧ c (p t) < c (p (t + 1)))) := by
  intro σ L c p t
  have hsucc (k : ℕ) : σ (k + 1) = syncStep J θ (σ k) :=
    Function.iterate_succ_apply' (syncStep J θ) k σ₀
  have hL_symm (a b : ι → Bool) : L (a, b) = L (b, a) := by
    dsimp only [L, localField]
    congr 1
    · congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        have hji : J j i = J i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hJ i) j
        rw [hji]
        ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hdiff : L (p t) - L (p (t + 1)) =
      ∑ i : ι, (signVal (σ (t + 2) i) - signVal (σ t i)) *
        (localField J (σ (t + 1)) i - θ i) := by
    dsimp only [p]
    rw [hL_symm (σ (t + 1)) (σ t)]
    dsimp only [L]
    rw [show ∀ a b d e : ℝ, (-a + b) - (-d + e) = (d - a) + (b - e) by intros; ring,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm_nn (i : ι) :
      0 ≤ (signVal (σ (t + 2) i) - signVal (σ t i)) * (localField J (σ (t + 1)) i - θ i) := by
    rw [sub_mul, hsucc (t + 1), syncStep_apply, updateAt_def,
      signVal_signRound_mul (fun k => localField J (σ (t + 1)) k - θ k) i]
    linarith [signVal_mul_le_abs (σ t i) (localField J (σ (t + 1)) i - θ i)]
  have hsum_nn : 0 ≤ L (p t) - L (p (t + 1)) := by
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ => hterm_nn i
  rcases hsum_nn.lt_or_eq with hpos | hzero
  · exact ⟨Or.inl (by linarith), fun _ => Or.inl (by linarith)⟩
  · have hLeq : L (p (t + 1)) = L (p t) := by linarith
    have hall0 (i : ι) :
        (signVal (σ (t + 2) i) - signVal (σ t i)) * (localField J (σ (t + 1)) i - θ i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp
        (by linarith [hdiff]) i (Finset.mem_univ i)
    have hsub_pos : (Finset.univ.filter fun i : ι => σ t i = false) ⊆
        (Finset.univ.filter fun i : ι => σ (t + 2) i = false) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hne
      have h2t : σ (t + 2) i = true := Bool.eq_true_of_not_eq_false hne
      have h0 := hall0 i
      rw [hi, h2t] at h0
      have hf0 : localField J (σ (t + 1)) i - θ i = 0 := by
        simp only [signVal_true, signVal_false] at h0
        linarith
      have : σ (t + 2) i = false := by
        rw [hsucc (t + 1), syncStep_apply, updateAt_def, signRound_apply, hf0]
        simp
      simp [h2t] at this
    have hc_le : countPos (σ t) ≤ countPos (σ (t + 2)) := Finset.card_le_card hsub_pos
    refine ⟨Or.inr ⟨hLeq, ?_⟩, fun hne => Or.inr ⟨hLeq, ?_⟩⟩
    · change countPos (σ (t + 1)) + countPos (σ t) ≤
        countPos (σ (t + 2)) + countPos (σ (t + 1))
      omega
    · have hss : (Finset.univ.filter fun i : ι => σ t i = false) ⊂
          (Finset.univ.filter fun i : ι => σ (t + 2) i = false) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_pos, fun heq => hne ?_⟩
        ext i
        have hi := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : σ (t + 2) i <;> cases h2 : σ t i <;> simp [h1, h2] at hi ⊢
      have hlt : countPos (σ t) < countPos (σ (t + 2)) := Finset.card_lt_card hss
      change countPos (σ (t + 1)) + countPos (σ t) <
        countPos (σ (t + 2)) + countPos (σ (t + 1))
      omega

omit [DecidableEq ι] in
/-- **Goles–Fogelman–Pellegrin (1985) synchronous 2-cycle theorem** ([Goles1985]): for any
symmetric coupling matrix `J` (with no diagonal sign restriction) and any threshold vector `θ`,
every synchronous Hopfield trajectory `t ↦ (syncStep J θ)^[t] σ₀` eventually enters a fixed point
or a 2-cycle: `∃ T₀, ∀ t ≥ T₀, (syncStep J θ)^[t + 2] σ₀ = (syncStep J θ)^[t] σ₀`. -/
theorem syncStep_eventually_period_two {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (θ : ι → ℝ)
    (σ₀ : ι → Bool) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, (syncStep J θ)^[t + 2] σ₀ = (syncStep J θ)^[t] σ₀ := by
  let σ : ℕ → (ι → Bool) := fun t => (syncStep J θ)^[t] σ₀
  let L : (ι → Bool) × (ι → Bool) → ℝ := fun p =>
    -∑ i : ι, signVal (p.1 i) * localField J p.2 i +
      ∑ i : ι, θ i * (signVal (p.1 i) + signVal (p.2 i))
  let c : (ι → Bool) × (ι → Bool) → ℕ := fun p => countPos p.1 + countPos p.2
  let p : ℕ → (ι → Bool) × (ι → Bool) := fun t => (σ (t + 1), σ t)
  have hpair := syncStep_pair_descent hJ θ σ₀
  have hfin := finite_of_lex_descent L c p (fun t => σ (t + 2) ≠ σ t)
    (fun t => (hpair t).1) (fun t => (hpair t).2)
  refine ⟨hfin.toFinset.sup id + 1, fun t ht => ?_⟩
  by_contra hne
  have h1 : t ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)
  omega

end Dynamics

/-! ### Sharpness and boundary witnesses -/

/-- Period-2 sharpness witness: for `J i j = if i = j then 0 else -1` on `Fin 2` and `θ = 0`,
the synchronous orbit from `fun _ => false` alternates in a genuine 2-cycle. -/
private example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else -1
    let σ₀ : Fin 2 → Bool := fun _ => false
    J.IsSymm ∧ syncStep J 0 σ₀ ≠ σ₀ ∧ syncStep J 0 (syncStep J 0 σ₀) = σ₀ := by
  intro J σ₀
  have hstep1 : syncStep J 0 σ₀ = fun _ => true := by
    ext i
    rw [syncStep_apply, updateAt_def, signRound_apply, localField_def]
    fin_cases i <;> simp [J, σ₀, Fin.sum_univ_two]
  refine ⟨by ext i j; change J j i = J i j; simp [J, eq_comm], ?_, ?_⟩
  · intro h
    have h0 := congrFun (hstep1.symm.trans h) 0
    simp [σ₀] at h0
  · rw [hstep1]
    ext i
    rw [syncStep_apply, updateAt_def, signRound_apply, localField_def]
    fin_cases i <;> simp [J, σ₀, Fin.sum_univ_two]

/-- Nonnegative-diagonal sharpness witness: for the 1-neuron negative-diagonal matrix `J _ _ = -1`
and `θ = 0`, asynchronous updates flip at every step (`false ↔ true`) and never terminate. -/
private example :
    let J : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -1
    J.IsSymm ∧ ∀ σ : Fin 1 → Bool, asyncStep J 0 σ 0 ≠ σ := by
  intro J
  refine ⟨by ext i j; rfl, fun σ h => ?_⟩
  have h0 := congrFun h 0
  rw [asyncStep_def, Function.update_self, updateAt_def, signRound_apply, localField_def] at h0
  cases hs : σ 0
  · simp [J, hs] at h0
  · simp [J, hs] at h0; norm_num at h0

end Cslib.MachineLearning.Hopfield.Classical
