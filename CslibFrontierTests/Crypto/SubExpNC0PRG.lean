/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.NC0
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity and boundary tests for `SubExpNC0PRG`

Exercises `Cslib.Crypto.PRG.HasLocality`, `Cslib.Crypto.PRG.HasZDegree`,
`Cslib.Crypto.PRG.NC0PRGFamily`, and `Cslib.Crypto.PRG.SubExpNC0PRG`:

1. **Constant-false refutation (`not_subExpNC0PRG_constFalse`)**: `constFalseFamily` outputs
   `n ^ 2` `false` bits with locality `0` and stretch `τ = 2`, refuted by a zero-gate coordinate
   projection achieving advantage `1 / 2 > 1 / 4`.
2. **Copy-seed refutation (`not_subExpNC0PRG_copySeed`)**: `copySeedFamily` copies the `n`-bit
   seed into its first `n` outputs and repeats seed bit `0` in the remaining `n ^ 2 - n` positions
   (locality `1`, stretch `τ = 2`, unbiased single-bit marginals), refuted by a `5`-gate XOR
   (`diff`) test comparing positions `0` and `n` with advantage `1 / 2 > 1 / 8`.
3. **Sharp locality boundary (`not_hasLocality_zero_copySeed`)**: `copySeedFamily.eval` satisfies
   `HasLocality 1` and `HasZDegree 1` (by construction) but not `HasLocality 0`.
-/

public section

namespace CslibFrontierTests.Crypto.SubExpNC0PRG

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.PRG
open Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Shared helpers -/

private theorem eventually_floor_sq :
    ∀ᶠ (n : ℕ) in atTop, ⌊(n : ℝ) ^ (2 : ℝ)⌋₊ ≤ n ^ 2 :=
  Eventually.of_forall fun n => by
    have h : (n : ℝ) ^ (2 : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by
      rw [Real.rpow_two]
      push_cast
      ring
    rw [h, Nat.floor_natCast]

private theorem idealExperiment_eq_half_of_surj {m : ℕ} (φ : BitString m →+ Bool)
    (hφ : Function.Surjective φ) :
    (PRG.Generator.idealExperiment (fun y : BitString m => PMF.pure (φ y)) true).toReal =
      1 / 2 := by
  have hmap : PRG.Generator.idealExperiment (fun y : BitString m => PMF.pure (φ y)) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
    rw [PRG.Generator.idealExperiment,
      ← Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hφ]
    rfl
  rw [hmap]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

/-! ### 1. Constant-false `NC⁰` PRG family and refutation -/

/-- Constant-false `NC⁰` family with quadratic stretch `n ↦ n ^ 2` and locality `0`. -/
def constFalseFamily : NC0PRGFamily :=
  NC0PRGFamily.ofLocality (fun n => n ^ 2) (fun _ _ _ => false) 0 2 (by norm_num)
    eventually_floor_sq
    (fun _ _ => by simp [BitString.essVars_const_false])
    (by
      have heq : (fun p : ℕ × List Bool =>
          List.ofFn (fun _ : Fin (p.1 ^ 2) => false)) =
          fun p : ℕ × List Bool => List.replicate (p.1 ^ 2) false := by
        funext p
        simp [List.ofFn_const]
      rw [heq]
      realize_ppt)

/-- **Non-vacuity of `SubExpNC0PRG` (constant-false)**: `constFalseFamily` is not a
sub-exponentially secure `NC⁰` PRG. -/
theorem not_subExpNC0PRG_constFalse : ¬ SubExpNC0PRG constFalseFamily := by
  rintro ⟨d, _, hsec⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsec
  let n := max N (max 1 (2 ^ d))
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn2 : 2 ^ d ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hpos : 0 < n ^ 2 := by positivity
  let idx0 : Fin (n ^ 2) := ⟨0, hpos⟩
  let φ : BitString (n ^ 2) →+ Bool :=
    { toFun := fun y => y idx0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun b => ⟨fun _ => b, rfl⟩
  have htest : IsCircuitTest (2 ^ 2) (fun y : BitString (n ^ 2) => PMF.pure (φ y)) :=
    ⟨φ, by simp [φ, complexity_single_proj], rfl⟩
  have hadv : (Generator.mk (fun (_ : BitString n) (_ : Fin (n ^ 2)) => false)).advantage
      (fun y => PMF.pure (φ y)) ≤ ((2 : ℝ≥0) ^ 2)⁻¹ := hN n hnN 2 hn2 _ htest
  dsimp only [Generator.advantage] at hadv
  have hreal : ((Generator.mk (fun (_ : BitString n) (_ : Fin (n ^ 2)) => false)).realExperiment
      (fun y => PMF.pure (φ y)) true).toReal = 0 := by
    simp [Generator.realExperiment, Generator.outputDist, φ]
  rw [hreal, idealExperiment_eq_half_of_surj φ hφ] at hadv
  norm_num at hadv

/-! ### 2. Copy-seed `NC⁰` PRG family, refutation, and sharp locality boundary -/

/-- Copy-seed evaluation: copies the `n`-bit seed into positions `0 .. n - 1` and repeats seed bit
`0` into the remaining `n ^ 2 - n` positions (every single output bit is unbiased for `n ≥ 1`). -/
def copySeedEval (n : ℕ) (x : BitString n) : BitString (n ^ 2) :=
  fun j => if hj : j.val < n then x ⟨j.val, hj⟩ else if h0 : 0 < n then x ⟨0, h0⟩ else false

private theorem ofFn_copySeedEval (n : ℕ) (bs : List Bool) :
    List.ofFn (copySeedEval n (BitString.ofList n bs)) =
      (bs ++ List.replicate n false).take n ++
        List.replicate (n ^ 2 - n) (bs.getD 0 false) := by
  have hle : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_replicate]
    omega
  · simp only [List.length_ofFn] at h₁
    simp only [List.getElem_ofFn, copySeedEval]
    by_cases hi : i < n
    · have htakeLen : ((bs ++ List.replicate n false).take n).length = n := by
        simp only [List.length_take, List.length_append, List.length_replicate]
        omega
      rw [dite_eq_left hi, List.getElem_append_left (by omega), List.getElem_take]
      by_cases hbs : i < bs.length
      · rw [List.getElem_append_left hbs]
        simp [BitString.ofList, List.getD_eq_getElem?_getD, hbs]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        simp only [BitString.ofList, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega)]
        rfl
    · have htakeLen : ((bs ++ List.replicate n false).take n).length = n := by
        simp only [List.length_take, List.length_append, List.length_replicate]
        omega
      have h0 : 0 < n := by
        by_contra hc
        have hn0 : n = 0 := by omega
        subst hn0
        simp at h₁
      rw [dite_eq_right hi, dite_eq_left h0, List.getElem_append_right (by omega),
        List.getElem_replicate]
      rfl

/-- Copy-seed `NC⁰` family with quadratic stretch `n ↦ n ^ 2` and exact locality `1`. -/
def copySeedFamily : NC0PRGFamily :=
  NC0PRGFamily.ofLocality (fun n => n ^ 2) copySeedEval 1 2 (by norm_num)
    eventually_floor_sq
    (fun n j => by
      by_cases hj : j.val < n
      · have heq : (fun x => copySeedEval n x j) = fun x => x ⟨j.val, hj⟩ :=
          funext fun x => by simp only [copySeedEval, dite_eq_left hj]
        simp [heq, BitString.essVars_coord]
      · by_cases h0 : 0 < n
        · have heq : (fun x => copySeedEval n x j) = fun x => x ⟨0, h0⟩ :=
            funext fun x => by simp only [copySeedEval, dite_eq_right hj, dite_eq_left h0]
          simp [heq, BitString.essVars_coord]
        · have heq : (fun x => copySeedEval n x j) = fun _ => false :=
            funext fun x => by simp only [copySeedEval, dite_eq_right hj, dite_eq_right h0]
          simp [heq, BitString.essVars_const_false])
    (by
      have heq : (fun p : ℕ × List Bool =>
          List.ofFn (copySeedEval p.1 (BitString.ofList p.1 p.2))) =
          fun p : ℕ × List Bool =>
            (p.2 ++ List.replicate p.1 false).take p.1 ++
              List.replicate (p.1 ^ 2 - p.1) (p.2.getD 0 false) := by
        funext p
        exact ofFn_copySeedEval p.1 p.2
      rw [heq]
      realize_ppt)

/-- **Sharp locality boundary**: `copySeedFamily.eval` does not have locality `0`. -/
theorem not_hasLocality_zero_copySeed : ¬ HasLocality 0 copySeedFamily.eval := by
  intro h
  have h0 := h 1 ⟨0, by simp [copySeedFamily, NC0PRGFamily.ofLocality]⟩
  have heq : (fun x => copySeedFamily.eval 1 x
      ⟨0, by simp [copySeedFamily, NC0PRGFamily.ofLocality]⟩) = fun x : BitString 1 => x 0 :=
    funext fun x => by simp [copySeedFamily, NC0PRGFamily.ofLocality, copySeedEval]
  rw [heq, BitString.essVars_coord] at h0
  simp at h0

/-- **Non-vacuity of `SubExpNC0PRG` (copy-seed)**: `copySeedFamily` is not a sub-exponentially
secure `NC⁰` PRG, refuted by a `5`-gate XOR (`diff`) circuit testing `y 0 ≠ y n`. -/
theorem not_subExpNC0PRG_copySeed : ¬ SubExpNC0PRG copySeedFamily := by
  rintro ⟨d, _, hsec⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsec
  let n := max N (max 2 (3 ^ d))
  have hnN : N ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn3 : 3 ^ d ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hlt0 : 0 < n ^ 2 := Nat.pow_pos (by omega)
  have hltn : n < n ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  let i0 : Fin (n ^ 2) := ⟨0, hlt0⟩
  let i1 : Fin (n ^ 2) := ⟨n, hltn⟩
  let diff : BitString (n ^ 2) →+ Bool :=
    { toFun := fun y => y i0 + y i1
      map_zero' := rfl
      map_add' := fun _ _ => by
        simp only [Pi.add_apply]
        abel }
  have hdiffSurj : Function.Surjective diff := fun b =>
    ⟨fun j => if j = i0 then b else 0, by
      have hne : i1 ≠ i0 := fun h => by
        have := congrArg Fin.val h
        simp [i0, i1] at this
        omega
      simp [diff, hne]⟩
  have hcomp : complexity interpretation (single fun y : BitString (n ^ 2) => diff y) ≤ 2 ^ 3 := by
    have h0 : Synthesis interpretation (inputs (n ^ 2)) {fun y => y i0} 0 :=
      Synthesis.of_mem ⟨i0, rfl⟩
    have h1 : Synthesis interpretation (inputs (n ^ 2)) {fun y => y i1} 0 :=
      Synthesis.of_mem ⟨i1, rfl⟩
    have hsyn := (h0.and h1.not).or (h0.not.and h1)
    have heq : (fun y : BitString (n ^ 2) => (y i0 && !y i1) || (!y i0 && y i1)) =
        fun y => diff y := by
      funext y
      simp only [diff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Bool.add_eq_xor]
      cases y i0 <;> cases y i1 <;> rfl
    rw [heq] at hsyn
    exact hsyn.complexity_le.trans (by decide)
  have htest : IsCircuitTest (2 ^ 3) (fun y : BitString (n ^ 2) => PMF.pure (diff y)) :=
    ⟨diff, hcomp, rfl⟩
  have hadv : (Generator.mk (copySeedEval n)).advantage
      (fun y => PMF.pure (diff y)) ≤ ((2 : ℝ≥0) ^ 3)⁻¹ := hN n hnN 3 hn3 _ htest
  dsimp only [Generator.advantage] at hadv
  have hreal : ((Generator.mk (copySeedEval n)).realExperiment
      (fun y => PMF.pure (diff y)) true).toReal = 0 := by
    have hzero : ∀ s : BitString n, diff (copySeedEval n s) = false := fun s => by
      simp only [diff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, copySeedEval, i0, i1,
        show (0 : ℕ) < n by omega, show ¬ n < n by omega, ↓reduceDIte, Bool.add_eq_xor,
        Bool.xor_self]
    simp [Generator.realExperiment, Generator.outputDist, hzero]
  rw [hreal, idealExperiment_eq_half_of_surj diff hdiffSurj] at hadv
  norm_num at hadv

end CslibFrontierTests.Crypto.SubExpNC0PRG
