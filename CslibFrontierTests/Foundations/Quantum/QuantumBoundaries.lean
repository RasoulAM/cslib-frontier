/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.DensityMatrix.QRACApplications
import CslibFrontier.Foundations.Quantum.DetectabilityLemma
import CslibFrontier.Foundations.Quantum.LiebRobinson
import CslibFrontier.Foundations.Quantum.QuantumLLL
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Instances for Bundled Quantum Structures

Minimal concrete witnesses for bundled-bounds quantum structures that have no concrete instance
inside `CslibFrontier/`:
* `Cslib.Quantum.LocalInteraction` (`chain3Interaction` on 3-site path graph `0 - 1 - 2`).
* `Cslib.Quantum.LayeredProjectorHamiltonian` (`twoNonCommHam`, non-commuting projectors on `ℂ³`).
* `Cslib.Quantum.QuantumSATInstance` (`qutritChainInst`, overlapping 3-qutrit 2-SAT instance).
* `Cslib.Quantum.OneWayQFA` (`indexQFA2`, 4-state unitary QFA for `n = 2` indexing).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.QuantumBoundaries

section LocalInteractionWitness

open Matrix Finset SimpleGraph Cslib.Quantum Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator

private def path3 : SimpleGraph (Fin 3) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private local instance : DecidableRel path3.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

private noncomputable def siteZ (s : Fin 3) : QuditOp 3 2 :=
  Matrix.diagonal fun x => if x s = 0 then (1 : ℂ) else -1

private theorem siteZ_isHermitian (s : Fin 3) : (siteZ s).IsHermitian := by
  rw [Matrix.IsHermitian, siteZ, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : x s = 0 <;> simp [h]

private theorem siteZ_isSupportedOn (s : Fin 3) : IsSupportedOn {s} (siteZ s) := by
  refine ⟨Matrix.diagonal fun u =>
    if u ⟨s, Finset.mem_singleton_self s⟩ = 0 then (1 : ℂ) else -1, ?_⟩
  ext x y
  simp only [siteZ, liftOp, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · by_cases h1 : ∀ i, i ∉ ({s} : Finset (Fin 3)) → x i = y i
    · by_cases h2 : (fun i : ({s} : Finset (Fin 3)) => x i.val) = fun i => y i.val
      · refine absurd (funext fun i => ?_) hxy
        by_cases hi : i = s
        · subst hi
          exact congrFun h2 ⟨i, Finset.mem_singleton_self i⟩
        · exact h1 i (by simpa using hi)
      · simp only [hxy, h2, ↓reduceIte, ite_self]
    · simp only [hxy, h1, ↓reduceIte]

private theorem siteZ_norm_le (s : Fin 3) : ‖siteZ s‖ ≤ 1 := by
  have hsq : star (siteZ s) * siteZ s = 1 := by
    ext x y
    simp only [Matrix.star_eq_conjTranspose, siteZ, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases h : x s = 0 <;> simp [h]
    · simp [hxy]
  have hnorm : ‖siteZ s‖ * ‖siteZ s‖ = ‖(1 : QuditOp 3 2)‖ := by
    rw [← CStarRing.norm_star_mul_self, hsq]
  have h1 : ‖(1 : QuditOp 3 2)‖ = 1 := norm_one
  nlinarith [norm_nonneg (siteZ s)]

private theorem path3_edist_self (u : Fin 3) : path3.edist u u ≤ 1 := by
  rw [SimpleGraph.edist_self]
  exact zero_le

private theorem path3_edist_le_one {u v : Fin 3} (h : path3.Adj u v) : path3.edist u v ≤ 1 := by
  simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

/-- Concrete 2-bond nearest-neighbor interaction on `path3` (`r = 1`, `J = 1`, `N_site = 2`). -/
private noncomputable def chain3Interaction : LocalInteraction path3 2 1 1 2 where
  ι := Fin 2
  fintype := inferInstance
  decEq := inferInstance
  supp := ![{0, 1}, {1, 2}]
  term := ![siteZ 0, siteZ 2]
  J_nonneg := zero_le_one
  isHermitian k := by fin_cases k <;> exact siteZ_isHermitian _
  supported k := by
    fin_cases k
    · exact isSupportedOn_mono (by decide) (siteZ_isSupportedOn 0)
    · exact isSupportedOn_mono (by decide) (siteZ_isSupportedOn 2)
  diam_le k u hu v hv := by
    fin_cases k <;> fin_cases u <;> fin_cases v <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hu hv ⊢
    all_goals first
      | exact path3_edist_self _
      | exact absurd hu (by decide)
      | exact absurd hv (by decide)
      | exact path3_edist_le_one (by decide)
  norm_le k := by fin_cases k <;> exact siteZ_norm_le _
  site_card_le v := by
    fin_cases v <;> exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)

example : Nonempty (LocalInteraction path3 2 1 1 2) := ⟨chain3Interaction⟩

private theorem path3_degree_le_two (v : Fin 3) : path3.degree v ≤ 2 := by
  fin_cases v <;> decide

private theorem path3_edist_zero_two : (2 : ℕ∞) ≤ setEdist path3 {0} {2} := by
  rw [le_setEdist_iff]
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hu
  subst hv
  rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨w, rfl⟩
  cases w with
  | cons h1 w1 =>
    cases w1 with
    | nil =>
      simp only [path3, Fin.val_zero, Fin.val_two] at h1
      omega
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      exact_mod_cast (by omega : 2 ≤ _ + 1 + 1)

-- Positive and negative rate-vs-velocity witness on `chain3Interaction` (`Δ = 2, r = 1, J = 1,
-- N_site = 2`): exercises `lieb_robinson_commutator_bound_velocity` and
-- `bhv_local_evolution_truncation_velocity` at `μ = 1 / 100`, verifies that `L = 100` exceeds
-- `lrRate * 1` yet still has `exp(lrRate * 1 - μ * 100) > 1` whereas `L = 1300 > lrVelocity * 1`
-- decays below `1`, confirms rate and velocity coincide at `μ = 1`, and checks `μ = 0` yields no
-- spatial `L`-decay.
example :
    0 ≤ lrRate 2 1 1 2 (1 / 100) ∧
    0 ≤ bhvRate 2 1 1 2 (1 / 100) ∧
    ‖commutator (heisenbergEvol chain3Interaction.hamiltonian 1 (siteZ 0)) (siteZ 2)‖ ≤
      2 * ‖siteZ 0‖ * ‖siteZ 2‖ * (({0} : Finset (Fin 3)).card : ℝ) *
        Real.exp ((1 / 100) * (lrVelocity 2 1 1 2 (1 / 100) * |(1 : ℝ)| - (2 : ℕ))) ∧
    ‖heisenbergEvol chain3Interaction.hamiltonian 1 (siteZ 0) -
        heisenbergEvol (chain3Interaction.restrict (graphBall path3 {0} 2)).hamiltonian 1
          (siteZ 0)‖ ≤
      ‖siteZ 0‖ * (({0} : Finset (Fin 3)).card : ℝ) *
        Real.exp ((1 / 100) * (bhvVelocity 2 1 1 2 (1 / 100) * |(1 : ℝ)| - (2 : ℕ))) ∧
    lrRate 2 1 1 2 (1 / 100) * |(1 : ℝ)| < (100 : ℝ) ∧
    1 < Real.exp (lrRate 2 1 1 2 (1 / 100) * |(1 : ℝ)| - (1 / 100) * (100 : ℝ)) ∧
    Real.exp ((1 / 100) * (lrVelocity 2 1 1 2 (1 / 100) * |(1 : ℝ)| - (100 : ℝ))) =
      Real.exp (lrRate 2 1 1 2 (1 / 100) * |(1 : ℝ)| - (1 / 100) * (100 : ℝ)) ∧
    Real.exp ((1 / 100) * (lrVelocity 2 1 1 2 (1 / 100) * |(1 : ℝ)| - (1300 : ℝ))) < 1 ∧
    lrVelocity 2 1 1 2 1 = lrRate 2 1 1 2 1 ∧
    bhvVelocity 2 1 1 2 1 = bhvRate 2 1 1 2 1 ∧
    (∀ (L : ℕ) (t : ℝ),
      Real.exp (lrRate 2 1 1 2 0 * |t| - 0 * (L : ℝ)) = Real.exp (12 * |t|) ∧
      Real.exp (bhvRate 2 1 1 2 0 * |t| - 0 * (L : ℝ)) = Real.exp (36 * |t|)) := by
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hrate : lrRate 2 1 1 2 (1 / 100) = 12 * Real.exp (1 / 100) := by
    unfold lrRate
    norm_num
  have hvel : lrVelocity 2 1 1 2 (1 / 100) = 1200 * Real.exp (1 / 100) := by
    rw [lrVelocity, hrate]
    ring
  have hexp_lo : (101 / 100 : ℝ) ≤ Real.exp (1 / 100) := by
    linarith [Real.add_one_le_exp (1 / 100 : ℝ)]
  have hexp_hi : Real.exp (1 / 100) ≤ 100 / 99 := by
    have hneg : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hpos : (0 : ℝ) < Real.exp (1 / 100) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at hneg
    linarith
  refine ⟨lrRate_nonneg 2 1 zero_le_one 2 (1 / 100), bhvRate_nonneg 2 1 zero_le_one 2 (1 / 100),
    lieb_robinson_commutator_bound_velocity path3_degree_le_two chain3Interaction
      (siteZ_isSupportedOn 0) (siteZ_isSupportedOn 2) path3_edist_zero_two hμ 1,
    bhv_local_evolution_truncation_velocity path3_degree_le_two chain3Interaction
      (siteZ_isSupportedOn 0) 2 hμ 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrate]
    norm_num
    linarith
  · rw [hrate]
    norm_num
    linarith
  · rw [hvel, hrate]
    ring_nf
  · rw [hvel]
    norm_num
    linarith
  · simp [lrVelocity]
  · simp [bhvVelocity]
  · intro L t
    constructor
    · unfold lrRate
      norm_num
    · unfold bhvRate lrRate
      norm_num
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_num

end LocalInteractionWitness

section LayeredProjectorWitness

open Cslib.Quantum

private abbrev H3 := EuclideanSpace ℂ (Fin 3)

private noncomputable def proj0 : H3 →L[ℂ] H3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 => if i = 0 then v.ofLp 0 else 0
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }

private noncomputable def projPlus : H3 →L[ℂ] H3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 =>
        if i = 2 then 0 else (1 / 2 : ℂ) * (v.ofLp 0 + v.ofLp 1)
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def twoNonCommHam : LayeredProjectorHamiltonian H3 2 2 where
  Q := fun i => if i = 0 then proj0 else projPlus
  isIdemp := fun i => by
    fin_cases i
    · ext v k
      fin_cases k <;> simp [proj0]
    · ext v k
      fin_cases k <;> simp [projPlus] <;> ring
  isSelfAdjoint := fun i => by
    fin_cases i
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      simp [PiLp.inner_apply, Fin.sum_univ_three, proj0]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      simp [PiLp.inner_apply, Fin.sum_univ_three, projPlus, map_ofNat]
      ring
  layer := id
  comm_same_layer := fun i j hij => by
    have : i = j := hij
    subst this
    rfl

example : twoNonCommHam.Q 0 * twoNonCommHam.Q 1 ≠ twoNonCommHam.Q 1 * twoNonCommHam.Q 0 := by
  intro h
  let e1 : H3 := WithLp.toLp 2 ![0, 1, 0]
  have h0 := congrArg (fun f : H3 →L[ℂ] H3 => (f e1).ofLp 0) h
  simp [twoNonCommHam, proj0, projPlus, e1] at h0

end LayeredProjectorWitness

section QuantumSATWitness

open Matrix Finset Cslib.Quantum Cslib.Quantum.ErrorCorrection

private def rankOneZeroProj (S : Finset (Fin 3)) :
    Matrix (S → Fin 3) (S → Fin 3) ℂ :=
  Matrix.single (fun _ => 0) (fun _ => 0) 1

private theorem rankOneZeroProj_isCodeProjector (S : Finset (Fin 3)) :
    IsCodeProjector (rankOneZeroProj S) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, rankOneZeroProj, Matrix.conjTranspose_single, star_one]
  · rw [rankOneZeroProj, Matrix.single_mul_single_same, one_mul]

private def qutritChainInst : QuantumSATInstance 3 3 2 where
  supp := ![{0, 1}, {1, 2}]
  badLocal i := rankOneZeroProj (![{0, 1}, {1, 2}] i)
  isProj _ := rankOneZeroProj_isCodeProjector _

example : (qutritChainInst.conflictNeighbors 0).card = 1 := by
  have h : qutritChainInst.conflictNeighbors 0 = {1} := by
    ext j
    rw [qutritChainInst.mem_conflictNeighbors_iff, Finset.mem_singleton]
    change (j ≠ 0 ∧ ¬ Disjoint ({0, 1} : Finset (Fin 3)) (![{0, 1}, {1, 2}] j)) ↔ j = 1
    fin_cases j <;> decide
  simpa using congrArg Finset.card h

end QuantumSATWitness

section OneWayQFAWitness

open Matrix Cslib.Quantum
open scoped ComplexOrder

private def indexPerm2 : (Bool ⊕ Option (Fin 2)) → Equiv.Perm (Bool × Bool)
  | Sum.inl b =>
      { toFun := fun p => (p.2, xor p.1 b)
        invFun := fun p => (xor p.2 b, p.1)
        left_inv := fun ⟨a, c⟩ => by cases a <;> cases b <;> rfl
        right_inv := fun ⟨x, y⟩ => by cases y <;> cases b <;> rfl }
  | Sum.inr none => Equiv.refl _
  | Sum.inr (some 0) => Equiv.refl _
  | Sum.inr (some 1) => Equiv.prodComm Bool Bool

private def indexUnitaries2 (a : Bool ⊕ Option (Fin 2)) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun i j => if i = indexPerm2 a j then 1 else 0

private theorem indexUnitaries2_mem_unitaryGroup (a : Bool ⊕ Option (Fin 2)) :
    indexUnitaries2 a ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ((indexPerm2 a).symm i)]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, indexUnitaries2,
      Matrix.of_apply, ← Equiv.symm_apply_eq, ↓reduceIte, one_mul]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro j _ hj
    simp only [indexUnitaries2, Matrix.of_apply, ← Equiv.symm_apply_eq, Ne.symm hj,
      ↓reduceIte, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private def firstCoordPOVM : POVM Bool (Bool × Bool) where
  effect b := Matrix.diagonal fun p : Bool × Bool => if p.1 = b then (1 : ℂ) else 0
  posSemidef b := Matrix.PosSemidef.diagonal fun p => by split_ifs <;> norm_num
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      cases p.1 <;> simp
    · simp [hpq]

private noncomputable def indexQFA2 : OneWayQFA (Bool ⊕ Option (Fin 2)) Unit (Bool × Bool) :=
  OneWayQFA.ofUnitary (by simp : ‖EuclideanSpace.single (false, false) (1 : ℂ)‖ = 1)
    indexUnitaries2 indexUnitaries2_mem_unitaryGroup firstCoordPOVM

example : Nonempty (OneWayQFA (Bool ⊕ Option (Fin 2)) Unit (Bool × Bool)) := ⟨indexQFA2⟩

end OneWayQFAWitness

end CslibFrontierTests.Foundations.Quantum.QuantumBoundaries
