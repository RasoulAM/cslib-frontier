/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.Classical.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense associative memory (Krotov–Hopfield): energy and asynchronous convergence

Formalizes the generalized Krotov–Hopfield (dense associative memory) energy and asynchronous
update dynamics for an arbitrary scalar interaction function `F : ℝ → ℝ` on any finite neuron type
`ι` and pattern index type `μ` (Krotov–Hopfield 2016; Demircigil, Heusel, Löwe, Upgang, and
Vermet 2017):

* **Generalized energy and field (`denseEnergy`, `denseField`):**
  `denseEnergy F ξ σ = -∑ k, F (∑ j, signVal (ξ k j) * signVal (σ j))` and exact single-spin
  flip-difference field `denseField F ξ σ i`, which satisfies
  `denseEnergy F ξ (Function.update σ i (!σ i)) - denseEnergy F ξ σ =
  signVal (σ i) * denseField F ξ σ i` for every `F : ℝ → ℝ` (`denseEnergy_flip_sub`).
* **Exact reduction to classical Hopfield (`F(x) = x²`):** `denseField (fun x => x ^ 2)` equals
  `4 * localField (hebbianZeroDiag ξ)`, and `denseUpdate (fun x => x ^ 2)` coincides identically
  with `updateAt (hebbianZeroDiag ξ) 0` (`denseUpdate_sq_eq_updateAt`).
* **Lyapunov descent and finite-time convergence:** for *any* `F : ℝ → ℝ`, asynchronous single-spin
  updates never increase `denseEnergy`, decrease it strictly on every non-tie flip, make strictly
  fewer than `2 ^ |ι|` flips, and reach a fixed point in finite time under any fair schedule
  (`denseAsyncOrbit_terminates`).

## Main definitions

* `Cslib.MachineLearning.Hopfield.DenseAM.denseEnergy`: generalized Krotov–Hopfield energy.
* `Cslib.MachineLearning.Hopfield.DenseAM.denseField`: flip-difference local field.
* `Cslib.MachineLearning.Hopfield.DenseAM.denseUpdate`: single-neuron threshold update (`0 ↦ +1`).
* `Cslib.MachineLearning.Hopfield.DenseAM.denseAsyncStep`: asynchronous single-neuron step.

## Main results

* `Cslib.MachineLearning.Hopfield.DenseAM.denseField_sq_eq`,
  `Cslib.MachineLearning.Hopfield.DenseAM.denseUpdate_sq_eq_updateAt`: exact reduction of
  `F(x) = x²` to zero-diagonal classical Hopfield dynamics.
* `Cslib.MachineLearning.Hopfield.DenseAM.denseField_eq_energy_sub`,
  `Cslib.MachineLearning.Hopfield.DenseAM.denseEnergy_flip_sub`: exact flip-difference field and
  single-spin flip energy-change identities for arbitrary `F : ℝ → ℝ`.
* `Cslib.MachineLearning.Hopfield.DenseAM.denseEnergy_asyncStep_le`,
  `Cslib.MachineLearning.Hopfield.DenseAM.denseEnergy_asyncStep_lt_of_ne_zero`: Lyapunov descent.
* `Cslib.MachineLearning.Hopfield.DenseAM.denseAsyncOrbit_terminates`: `< 2 ^ |ι|` flip bound
  and finite-time convergence to a fixed point under any fair schedule.

## References

* D. Krotov and J. J. Hopfield, *Dense associative memory for pattern recognition*, NeurIPS 2016.
* M. Demircigil, J. Heusel, M. Löwe, S. Upgang, and F. Vermet, *On a model of associative memory
  with huge storage capacity*, J. Stat. Phys. 168 (2017), 288–299.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.DenseAM

open Cslib.BitString Cslib.MachineLearning.Hopfield.Classical
open scoped BigOperators

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

/-- Generalized Krotov–Hopfield energy `H_F(σ) = -∑ k, F (∑ j, signVal (ξ k j) * signVal (σ j))`
for an arbitrary interaction function `F : ℝ → ℝ`. -/
def denseEnergy (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) : ℝ :=
  -∑ k : μ, F (∑ j : ι, signVal (ξ k j) * signVal (σ j))

/-- Defining formula for `denseEnergy`. -/
theorem denseEnergy_def (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) :
    denseEnergy F ξ σ = -∑ k : μ, F (∑ j : ι, signVal (ξ k j) * signVal (σ j)) := by
  rw [denseEnergy]

variable [DecidableEq ι]

/-- Generalized Krotov–Hopfield flip-difference field at neuron `i`:
`∑ k, (F (ξ^k_i + ∑_{j ≠ i} ξ^k_j σ_j) - F (-ξ^k_i + ∑_{j ≠ i} ξ^k_j σ_j))`. -/
def denseField (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) : ℝ :=
  ∑ k : μ,
    (F (signVal (ξ k i) + ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j)) -
     F (-signVal (ξ k i) + ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j)))

/-- Defining formula for `denseField`. -/
theorem denseField_def (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseField F ξ σ i = ∑ k : μ,
      (F (signVal (ξ k i) + ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j)) -
       F (-signVal (ξ k i) + ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j))) := by
  rw [denseField]

/-- Generalized Krotov–Hopfield single-neuron update `signRound (denseField F ξ σ) i`
(with `0 ↦ +1`, i.e. `false`). -/
def denseUpdate (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) : Bool :=
  signRound (denseField F ξ σ) i

/-- Defining formula for `denseUpdate`. -/
theorem denseUpdate_def (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseUpdate F ξ σ i = signRound (denseField F ξ σ) i := by
  rw [denseUpdate]

/-- Asynchronous single-spin Krotov–Hopfield step updating neuron `i` (with `0 ↦ +1`). -/
def denseAsyncStep (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) : ι → Bool :=
  Function.update σ i (denseUpdate F ξ σ i)

/-- Defining formula for `denseAsyncStep`. -/
theorem denseAsyncStep_def (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseAsyncStep F ξ σ i = Function.update σ i (denseUpdate F ξ σ i) := by
  rw [denseAsyncStep]

/-- Quadratic interaction `F(x) = x²` yields four times the zero-diagonal classical Hopfield local
field. -/
theorem denseField_sq_eq (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseField (fun x => x ^ 2) ξ σ i = 4 * localField (hebbianZeroDiag ξ) σ i := by
  rw [denseField_def, localField_def]
  have hterm (k : μ) :
      (signVal (ξ k i) + ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j)) ^ 2 -
      (-signVal (ξ k i) + ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j)) ^ 2 =
      4 * ∑ j ∈ Finset.univ.erase i, signVal (ξ k i) * signVal (ξ k j) * signVal (σ j) := by
    set S := ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j)
    have hmul : ∑ j ∈ Finset.univ.erase i, signVal (ξ k i) * signVal (ξ k j) * signVal (σ j) =
        signVal (ξ k i) * S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    hebbianZeroDiag_diag, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [hebbianZeroDiag_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte, Finset.sum_mul]

/-- For `F(x) = x²`, `denseUpdate` coincides identically with the zero-diagonal classical Hopfield
update `updateAt (hebbianZeroDiag ξ) 0`. -/
theorem denseUpdate_sq_eq_updateAt (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseUpdate (fun x => x ^ 2) ξ σ i = updateAt (hebbianZeroDiag ξ) 0 σ i := by
  rw [denseUpdate_def, updateAt_def, signRound, signRound, denseField_sq_eq]
  simp only [Pi.zero_apply, sub_zero, decide_eq_decide]
  constructor <;> intro h <;> linarith

/-- Exact relation between `denseField` and the energy difference between `σ_i = true` (`-1`) and
`σ_i = false` (`+1`): `denseField F ξ σ i = H_F(update σ i true) - H_F(update σ i false)`. -/
theorem denseField_eq_energy_sub (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseField F ξ σ i =
      denseEnergy F ξ (Function.update σ i true) - denseEnergy F ξ (Function.update σ i false) := by
  have hov (k : μ) (b : Bool) :
      ∑ j : ι, signVal (ξ k j) * signVal (Function.update σ i b j) =
        signVal b * signVal (ξ k i) +
          ∑ j ∈ Finset.univ.erase i, signVal (ξ k j) * signVal (σ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [denseEnergy_def, denseEnergy_def, denseField_def]
  simp_rw [hov]
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [signVal_false, signVal_true, one_mul, neg_one_mul]

/-- Exact single-spin energy change under flipping neuron `i` for arbitrary `F : ℝ → ℝ`:
`H_F(flip_i σ) - H_F(σ) = signVal (σ i) * denseField F ξ σ i`. -/
theorem denseEnergy_flip_sub (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseEnergy F ξ (Function.update σ i (!σ i)) - denseEnergy F ξ σ =
      signVal (σ i) * denseField F ξ σ i := by
  rw [denseField_eq_energy_sub]
  cases h : σ i
  · have hσ : Function.update σ i false = σ := by rw [← h, Function.update_eq_self]
    simp [hσ]
  · have hσ : Function.update σ i true = σ := by rw [← h, Function.update_eq_self]
    simp [hσ]

/-- Asynchronous Krotov–Hopfield update never increases `denseEnergy` (for any `F : ℝ → ℝ`). -/
theorem denseEnergy_asyncStep_le (F : ℝ → ℝ) (ξ : μ → ι → Bool) (σ : ι → Bool) (i : ι) :
    denseEnergy F ξ (denseAsyncStep F ξ σ i) ≤ denseEnergy F ξ σ := by
  by_cases hb : denseUpdate F ξ σ i = σ i
  · simp [denseAsyncStep_def, hb]
  · have hb' : denseUpdate F ξ σ i = !σ i := by
      cases h1 : denseUpdate F ξ σ i <;> cases h2 : σ i <;> simp_all
    have hmul : signVal (σ i) * denseField F ξ σ i ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hb (by rw [denseUpdate_def]; exact signRound_eq_of_mul_pos hpos)
    have hsub := denseEnergy_flip_sub F ξ σ i
    rw [denseAsyncStep_def, hb']
    linarith

/-- Asynchronous Krotov–Hopfield update strictly decreases `denseEnergy` on every non-tie flip. -/
theorem denseEnergy_asyncStep_lt_of_ne_zero (F : ℝ → ℝ) (ξ : μ → ι → Bool)
    (σ : ι → Bool) (i : ι) (hflip : denseAsyncStep F ξ σ i ≠ σ) (hne : denseField F ξ σ i ≠ 0) :
    denseEnergy F ξ (denseAsyncStep F ξ σ i) < denseEnergy F ξ σ := by
  have hb : denseUpdate F ξ σ i ≠ σ i := fun h => hflip (by simp [denseAsyncStep_def, h])
  have hb' : denseUpdate F ξ σ i = !σ i := by
    cases h1 : denseUpdate F ξ σ i <;> cases h2 : σ i <;> simp_all
  have hmul : signVal (σ i) * denseField F ξ σ i < 0 := by
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with h0 | hpos
    · have hs : signVal (σ i) ≠ 0 := by cases σ i <;> simp
      exact hne ((mul_eq_zero.mp h0.symm).resolve_left hs)
    · exact hb (by rw [denseUpdate_def]; exact signRound_eq_of_mul_pos hpos)
  have hsub := denseEnergy_flip_sub F ξ σ i
  rw [denseAsyncStep_def, hb']
  linarith

/-- Under any fair asynchronous schedule, the Krotov–Hopfield orbit makes strictly fewer than
`2 ^ |ι|` flips and terminates at a fixed point `∀ i, denseUpdate F ξ σ* i = σ* i` (for any
`F : ℝ → ℝ`). -/
theorem denseAsyncOrbit_terminates (F : ℝ → ℝ) (ξ : μ → ι → Bool)
    {sched : ℕ → ι} (hfair : IsFairSchedule sched) (σ₀ : ι → Bool) :
    (∀ T, ((Finset.range T).filter fun t =>
        asyncOrbit (denseAsyncStep F ξ) sched σ₀ (t + 1) ≠
          asyncOrbit (denseAsyncStep F ξ) sched σ₀ t).card < 2 ^ Fintype.card ι) ∧
    ∃ T₀ : ℕ, (∀ i : ι,
        denseUpdate F ξ (asyncOrbit (denseAsyncStep F ξ) sched σ₀ T₀) i =
          asyncOrbit (denseAsyncStep F ξ) sched σ₀ T₀ i) ∧
      ∀ t ≥ T₀, asyncOrbit (denseAsyncStep F ξ) sched σ₀ t =
        asyncOrbit (denseAsyncStep F ξ) sched σ₀ T₀ := by
  have hdesc (t : ℕ)
      (hflip : asyncOrbit (denseAsyncStep F ξ) sched σ₀ (t + 1) ≠
        asyncOrbit (denseAsyncStep F ξ) sched σ₀ t) :
      denseEnergy F ξ (asyncOrbit (denseAsyncStep F ξ) sched σ₀ (t + 1)) <
        denseEnergy F ξ (asyncOrbit (denseAsyncStep F ξ) sched σ₀ t) ∨
      (denseEnergy F ξ (asyncOrbit (denseAsyncStep F ξ) sched σ₀ (t + 1)) =
        denseEnergy F ξ (asyncOrbit (denseAsyncStep F ξ) sched σ₀ t) ∧
        countPos (asyncOrbit (denseAsyncStep F ξ) sched σ₀ t) <
          countPos (asyncOrbit (denseAsyncStep F ξ) sched σ₀ (t + 1))) := by
    set σ := asyncOrbit (denseAsyncStep F ξ) sched σ₀ t
    set i := sched t
    rw [asyncOrbit_succ] at hflip ⊢
    change denseAsyncStep F ξ σ i ≠ σ at hflip
    change denseEnergy F ξ (denseAsyncStep F ξ σ i) < denseEnergy F ξ σ ∨
      (denseEnergy F ξ (denseAsyncStep F ξ σ i) = denseEnergy F ξ σ ∧
        countPos σ < countPos (denseAsyncStep F ξ σ i))
    by_cases h0 : denseField F ξ σ i = 0
    · rcases (denseEnergy_asyncStep_le F ξ σ i).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · right
        refine ⟨heq, ?_⟩
        have hupd : denseUpdate F ξ σ i = false := by
          simp [denseUpdate_def, signRound, h0]
        have hsi : σ i = true := by
          cases hs : σ i
          · exact (hflip (by simp [denseAsyncStep_def, hupd, hs])).elim
          · rfl
        rw [denseAsyncStep_def, hupd]
        exact countPos_lt_update_false hsi
    · exact Or.inl (denseEnergy_asyncStep_lt_of_ne_zero F ξ σ i hflip h0)
  refine ⟨fun T => ?_, ?_⟩
  · have hcard : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by simp
    rw [← hcard]
    exact card_filter_lt_of_lex_descent (denseEnergy F ξ) countPos _ _
      (le_step_of_ne_descent _ _ _ hdesc) hdesc T
  · obtain ⟨T₀, hconst⟩ := eventually_const_of_lex_descent (denseEnergy F ξ) countPos _ hdesc
    refine ⟨T₀, fun i => ?_, hconst⟩
    obtain ⟨t, ht, hst⟩ := hfair i T₀
    have h1 := congrFun (hconst (t + 1) (by omega)) i
    have h2 := hconst t ht
    simpa [asyncOrbit_succ, h2, hst, denseAsyncStep_def] using h1

/-! ### Non-vacuity witness -/

/-- Witness: for `F(x) = x²` on 2 neurons, `denseUpdate` agrees with zero-diagonal classical
Hopfield `updateAt`. -/
private example (ξ : Fin 1 → Fin 2 → Bool) (σ : Fin 2 → Bool) (i : Fin 2) :
    denseUpdate (fun x => x ^ 2) ξ σ i = updateAt (hebbianZeroDiag ξ) 0 σ i :=
  denseUpdate_sq_eq_updateAt ξ σ i

end Cslib.MachineLearning.Hopfield.DenseAM
