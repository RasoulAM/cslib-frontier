/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, electrical networks on simple graphs)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective resistance of a unit-resistor network

Replace each edge of a finite connected simple graph by a one-ohm resistor. The graph Laplacian
maps voltages to net currents: `(L *ᵥ φ) x` is the sum of the currents `φ x - φ y` over the
neighbors `y` of `x`. Effective resistance is the voltage drop from the source to the sink when
one ampere enters the source and leaves the sink. If the terminals coincide, the currents cancel.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.effectiveResistance`: the voltage drop for unit current.

## Main results

* `Cslib.ForMathlib.SimpleGraph.effectiveResistance_eq_voltage`: any unit-current solution gives
  the same voltage drop.
* `Cslib.ForMathlib.SimpleGraph.effectiveResistance_le_one_of_adj`: the resistance across an edge
  is at most one ohm.

## References

* [A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky, P. Tiwari,
  *The Electrical Resistance of a Graph Captures its Commute and Cover Times*][ChandraEtAl1996],
  §2.
-/

public section

open Finset Matrix

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem exists_voltage (hG : G.Connected) (ground : V) (b : V → ℝ)
    (hb : ∑ x, b x = 0) : ∃ φ : V → ℝ, G.lapMatrix ℝ *ᵥ φ = b := by
  let L := G.lapMatrix ℝ
  have hsum (φ : V → ℝ) : ∑ x, (L *ᵥ φ) x = 0 := by
    have h := (G.isSymm_lapMatrix (R := ℝ)).dotProduct_mulVec_comm (x := 1) (y := φ)
    rw [G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_zero] at h
    simpa only [L, dotProduct, Pi.one_apply, one_mul] using h
  -- Adding the ground voltage to each coordinate removes the constant kernel.
  let A : (V → ℝ) →ₗ[ℝ] (V → ℝ) := L.mulVecLin + LinearMap.const.comp (LinearMap.proj ground)
  have happly (φ : V → ℝ) (x : V) : A φ x = (L *ᵥ φ) x + φ ground := rfl
  have hAsum (φ : V → ℝ) : ∑ x, A φ x = (Fintype.card V : ℝ) * φ ground := by
    simp only [happly, sum_add_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, zero_add]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    let : Nonempty V := ⟨ground⟩
    exact_mod_cast Fintype.card_ne_zero
  have hground (φ : V → ℝ) (hφ : ∑ x, A φ x = 0) : φ ground = 0 :=
    (mul_eq_zero.mp ((hAsum φ).symm.trans hφ)).resolve_left hcard
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    have hg := hground φ (by simp only [hφ, Pi.zero_apply, sum_const_zero])
    have hL : L *ᵥ φ = 0 := by
      ext x
      simpa only [happly, hg, add_zero] using congrFun hφ x
    exact funext fun x =>
      ((G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hL) x ground (hG x ground)).trans hg
  obtain ⟨φ, hφ⟩ := LinearMap.injective_iff_surjective.mp hinj b
  have hg := hground φ (by rwa [hφ])
  exact ⟨φ, funext fun x => by simpa only [happly, hg, add_zero] using congrFun hφ x⟩

private theorem exists_unitCurrent_voltage (hG : G.Connected) (u v : V) :
    ∃ φ : V → ℝ, G.lapMatrix ℝ *ᵥ φ = Pi.single u 1 - Pi.single v 1 :=
  exists_voltage hG v _ (by simp [Pi.sub_apply, sum_sub_distrib, Pi.single_apply])

/-- Effective resistance (in ohms) of a finite connected simple graph with unit resistors.
It is the voltage at `u` minus the voltage at `v` for a solution with net current `+1` at `u`
and `-1` at `v`. The choice of solution does not affect the difference. -/
noncomputable def effectiveResistance (hG : G.Connected) (u v : V) : ℝ :=
  let φ := (exists_unitCurrent_voltage hG u v).choose
  φ u - φ v

/-- Any solution of the unit-current Laplacian equation computes the effective resistance. -/
theorem effectiveResistance_eq_voltage (hG : G.Connected) {u v : V} {φ : V → ℝ}
    (hφ : G.lapMatrix ℝ *ᵥ φ = Pi.single u 1 - Pi.single v 1) :
    effectiveResistance hG u v = φ u - φ v := by
  let ψ := (exists_unitCurrent_voltage hG u v).choose
  have hψ : G.lapMatrix ℝ *ᵥ ψ = Pi.single u 1 - Pi.single v 1 :=
    (exists_unitCurrent_voltage hG u v).choose_spec
  have hker : G.lapMatrix ℝ *ᵥ (ψ - φ) = 0 := by rw [mulVec_sub, hψ, hφ, sub_self]
  have hconst := G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker u v (hG u v)
  change ψ u - φ u = ψ v - φ v at hconst
  change ψ u - ψ v = φ u - φ v
  linarith

/-- The resistance between a vertex and itself vanishes. -/
@[simp] theorem effectiveResistance_self (hG : G.Connected) (u : V) :
    effectiveResistance hG u u = 0 := by
  simp only [effectiveResistance, sub_self]

private theorem effectiveResistance_eq_dirichlet (hG : G.Connected) {u v : V} {φ : V → ℝ}
    (hφ : G.lapMatrix ℝ *ᵥ φ = Pi.single u 1 - Pi.single v 1) :
    effectiveResistance hG u v =
      (∑ x : V, ∑ y : V, if G.Adj x y then (φ x - φ y) ^ 2 else 0) / 2 := by
  rw [← G.lapMatrix_toLinearMap₂' ℝ, toLinearMap₂'_apply', hφ, dotProduct_sub,
    dotProduct_single, dotProduct_single, mul_one, mul_one]
  exact effectiveResistance_eq_voltage hG hφ

/-- Effective resistance is nonnegative, since it is the dissipated power at unit current. -/
theorem effectiveResistance_nonneg (hG : G.Connected) (u v : V) :
    0 ≤ effectiveResistance hG u v := by
  obtain ⟨φ, hφ⟩ := exists_unitCurrent_voltage hG u v
  rw [effectiveResistance_eq_dirichlet hG hφ]
  positivity

/-- The direct unit resistor bounds the effective resistance between adjacent vertices. -/
theorem effectiveResistance_le_one_of_adj (hG : G.Connected) {u v : V} (huv : G.Adj u v) :
    effectiveResistance hG u v ≤ 1 := by
  obtain ⟨φ, hφ⟩ := exists_unitCurrent_voltage hG u v
  let E (x : V) := ∑ y : V, if G.Adj x y then (φ x - φ y) ^ 2 else 0
  have hnonneg (x y : V) : 0 ≤ if G.Adj x y then (φ x - φ y) ^ 2 else 0 := by
    split_ifs <;> positivity
  have hterm {x y : V} (hxy : G.Adj x y) : (φ x - φ y) ^ 2 ≤ E x := by
    simpa only [ite_eq_left hxy] using
      (single_le_sum (f := fun y => if G.Adj x y then (φ x - φ y) ^ 2 else 0)
        (fun y _ => hnonneg x y) (mem_univ y))
  have hsum : E u + E v ≤ ∑ x, E x := by
    rw [← sum_pair huv.ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      sum_nonneg fun y _ => hnonneg x y
  have henergy : (∑ x, E x) / 2 = φ u - φ v :=
    (effectiveResistance_eq_dirichlet hG hφ).symm.trans (effectiveResistance_eq_voltage hG hφ)
  have hsq : (φ u - φ v) ^ 2 ≤ φ u - φ v := by
    nlinarith only [hterm huv, hterm huv.symm, hsum, henergy]
  rw [effectiveResistance_eq_voltage hG hφ]
  nlinarith only [hsq]

end Cslib.ForMathlib.SimpleGraph
