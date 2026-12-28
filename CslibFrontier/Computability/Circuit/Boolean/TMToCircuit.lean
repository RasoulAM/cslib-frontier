/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime

/-!
# Explicit De Morgan circuits simulating time-bounded Boolean tests

Builds directly on `CslibFrontier/Computability/Circuit/Boolean/MachineSimulation.lean` (via
`Cslib.Circuits.Boolean.exists_complexity_slice_le_of_computableInTime`) and prefix hard-wiring
(`Cslib.Circuits.Boolean.complexity_le_of_append_take`) to compile any deterministic time-bounded
or polynomial-time two-input Boolean test `V : α × List Bool → Bool` into an explicit single-output
De Morgan circuit `Circuit signature w 1` for each fixed auxiliary input `aux : α` (such as advice
and a fixed random tape) and fixed word width `w : ℕ`.

## Main results

* `Cslib.Circuits.Boolean.exists_circuit_of_computableInTime_aux`: concrete `O((|pre| + w + t)^2)`
  De Morgan circuit synthesis for a deterministic time-`t` Boolean test with fixed auxiliary input.
* `Cslib.Circuits.Boolean.exists_circuit_of_computableInPolyTime_aux`: monotone polynomial-size
  De Morgan circuit family for a deterministic `ComputableInPolyTime` Boolean test with fixed
  auxiliary input.
* `Cslib.Circuits.Boolean.exists_multiOutput_circuit_of_computableInPolyTime_aux`: monotone
  polynomial-size multi-output De Morgan circuit family for a deterministic `ComputableInPolyTime`
  word-valued function with fixed auxiliary input.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 9.3][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- **Concrete TM-to-circuit bridge with fixed auxiliary input**: for any Boolean test
`V : α × List Bool → Bool` computable in time `t` on `encProd encAux encBits`, there is a constant
`C` (depending only on the machine) such that for every fixed `aux : α` and fixed width `w : ℕ`,
an explicit single-output De Morgan circuit of size at most
`C * (2 * |(encAux aux)| + 1 + w + t (2 * |(encAux aux)| + 1 + w) + 1) ^ 2 + 2`
evaluates `fun x => V (aux, List.ofFn x)`. -/
theorem exists_circuit_of_computableInTime_aux
    {α : Type*} {encAux : α ↪ List Bool} {V : α × List Bool → Bool} {t s : ℕ → ℕ}
    (hV : ComputableInTimeAndSpaceOfLength V (encProd encAux encBits) encBool t s) :
    ∃ C : ℕ, ∀ (aux : α) (w : ℕ),
      ∃ D : Circuit signature w 1,
        D.size ≤ C * (2 * (encAux aux).length + 1 + w +
          t (2 * (encAux aux).length + 1 + w) + 1) ^ 2 + 2 ∧
        ∀ x : BitString w, D.eval interpretation x 0 = V (aux, List.ofFn x) := by
  obtain ⟨L, C, hL, hC⟩ := exists_complexity_slice_le_of_computableInTime hV
  refine ⟨C, fun aux w => ?_⟩
  let pre : List Bool := delimit (encAux aux)
  have hpre : pre.length = 2 * (encAux aux).length + 1 := length_delimit (encAux aux)
  have hcomp :
      complexity interpretation (single fun x : BitString w => V (aux, List.ofFn x)) ≤
        complexity interpretation (single (L.slice (pre.length + w))) + 2 :=
    complexity_le_of_append_take L pre le_rfl fun r => by
      rw [List.take_of_length_le (by simp), hL, encProd_apply, encBits_apply]
  have hbound :
      complexity interpretation (single fun x : BitString w => V (aux, List.ofFn x)) ≤
        C * (2 * (encAux aux).length + 1 + w +
          t (2 * (encAux aux).length + 1 + w) + 1) ^ 2 + 2 := by
    have h1 := hcomp.trans (Nat.add_le_add_right (hC (pre.length + w)) 2)
    rwa [hpre] at h1
  obtain ⟨D, hD, hDsize⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single fun x : BitString w => V (aux, List.ofFn x))
  exact ⟨D, hDsize.le.trans hbound, Circuit.computes_single_iff.mp hD⟩

/-- **Polynomial-time TM-to-circuit bridge with fixed auxiliary input**: any deterministic
`ComputableInPolyTime` Boolean test `V : α × List Bool → Bool` on `encProd encAux encBits` admits
a monotone polynomially bounded size schedule `p` such that, for every `aux : α` and width `w`,
some De Morgan circuit `D : Circuit signature w 1` of size at most `p ((encAux aux).length + w)`
evaluates `fun x => V (aux, List.ofFn x)`. -/
theorem exists_circuit_of_computableInPolyTime_aux
    {α : Type*} {encAux : α ↪ List Bool} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encAux encBits) encBool) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (aux : α) (w : ℕ),
        ∃ D : Circuit signature w 1,
          D.size ≤ p ((encAux aux).length + w) ∧
          ∀ x : BitString w, D.eval interpretation x 0 = V (aux, List.ofFn x) := by
  obtain ⟨t, s, ht, -, htm⟩ := hV
  obtain ⟨a, b, hab⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨C, hC⟩ := exists_circuit_of_computableInTime_aux htm
  refine ⟨fun n => C * (2 * n + 1 + a * (2 * n + 2) ^ b + 1) ^ 2 + 2, by fun_prop, ?_, ?_⟩
  · intro m n hmn
    dsimp only
    gcongr
  · intro aux w
    obtain ⟨D, hDsize, hDeval⟩ := hC aux w
    refine ⟨D, hDsize.trans ?_, hDeval⟩
    set n := (encAux aux).length + w
    set u := 2 * (encAux aux).length + 1 + w
    have hu : u ≤ 2 * n + 1 := by omega
    have htu : t u ≤ a * (2 * n + 2) ^ b :=
      (hab u).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) b))
    have hinner : u + t u + 1 ≤ 2 * n + 1 + a * (2 * n + 2) ^ b + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hinner 2)) 2

/-- **Multi-output polynomial-time TM-to-circuit bridge with fixed auxiliary input**: any
deterministic `ComputableInPolyTime` word-valued function `F : α × List Bool → List Bool` on
`encProd encAux encBits` admits a monotone polynomially bounded size schedule `p` such that, for
every `aux : α`, input width `wIn`, and output width `wOut`, some De Morgan circuit
`D : Circuit signature wIn wOut` of size at most `p ((encAux aux).length + wIn + wOut)` evaluates
`fun x => BitString.ofList wOut (F (aux, List.ofFn x))`. -/
theorem exists_multiOutput_circuit_of_computableInPolyTime_aux
    {α : Type*} {encAux : α ↪ List Bool} {F : α × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encAux encBits) encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (aux : α) (wIn wOut : ℕ),
        ∃ D : Circuit signature wIn wOut,
          D.size ≤ p ((encAux aux).length + wIn + wOut) ∧
          ∀ x : BitString wIn,
            D.eval interpretation x = BitString.ofList wOut (F (aux, List.ofFn x)) := by
  have hV : ComputableInPolyTime
      (fun ((aux, j), bs) => (F (aux, bs)).getD j false)
      (encProd (encProd encAux encUnary) encBits) encBool :=
    (ComputableInPolyTime.bitsGetD false).comp
      ((hF.comp (((ComputableInPolyTime.fst _ _).fst').prod (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.fst _ _).snd')
  obtain ⟨p, hpPoly, hpMono, hp⟩ := exists_circuit_of_computableInPolyTime_aux hV
  refine ⟨fun n => n * p (2 * n + 1), by fun_prop,
    fun m n hmn => Nat.mul_le_mul hmn (hpMono (by omega)), fun aux wIn wOut => ?_⟩
  choose c hcSize hcEval using fun j : Fin wOut => hp (aux, j.val) wIn
  refine ⟨Circuit.pi c, ?_, fun x => funext fun j => ?_⟩
  · rw [Circuit.size_pi]
    have hle (j : Fin wOut) : (c j).size ≤ p (2 * ((encAux aux).length + wIn + wOut) + 1) := by
      refine (hcSize j).trans (hpMono ?_)
      simp only [encProd_apply, encUnary_apply, List.length_append, length_delimit,
        List.length_replicate]
      omega
    calc ∑ j : Fin wOut, (c j).size
        ≤ ∑ _ : Fin wOut, p (2 * ((encAux aux).length + wIn + wOut) + 1) :=
          Finset.sum_le_sum fun j _ => hle j
      _ = wOut * p (2 * ((encAux aux).length + wIn + wOut) + 1) := by simp
      _ ≤ ((encAux aux).length + wIn + wOut) *
          p (2 * ((encAux aux).length + wIn + wOut) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  · simp only [Circuit.eval_pi, hcEval, BitString.ofList]

end Cslib.Circuits.Boolean
