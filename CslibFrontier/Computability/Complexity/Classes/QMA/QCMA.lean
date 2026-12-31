/-
Copyright (c) 2026 Christian Reitwiessner, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Circuit.Quantum.BasisCopy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Quantum verification of classical witnesses

`QCMA` uses the ordinary uniform circuit verifiers of `QMA`, but restricts both witness
quantifiers to computational basis states. As in [Aharonov, Naveh][AharonovNaveh2002],
Definition 4, the verifier has completeness `2 / 3` and soundness `1 / 3` on decision problems.

Claim 1 of the same source measures the witness before running the verifier to show
`QCMA ⊆ QMA`. In the library's Hadamard–Toffoli model, which measures at the end, we instead
copy the basis label onto fresh wires and leave them untouched. The different labels prevent
interference between different proofs, without copying an arbitrary quantum state.

## Main definitions

* `Cslib.Complexity.QCMA`: quantum classical Merlin–Arthur.

## Main results

* `Cslib.Complexity.QCMA_subset_QMA`: quantum witnesses can implement classical-witness
  verification without affecting the error bounds.

## References

* [D. Aharonov, T. Naveh, *Quantum NP – A Survey*][AharonovNaveh2002], §2, Definition 4
  and Claim 1, p. 3.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

/-- Record the basis label of the witness outside the original verifier's register. -/
private abbrev recordBasisWitness (V : UniformVerifierFamily) : UniformVerifierFamily where
  witnessLength := V.witnessLength
  width n := V.width n + V.witnessLength n
  gates n := copyBlockCodes n (V.width n) (V.witnessLength n) ++ V.gates n
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    have := V.computableInPolyTime_gates
    fun_prop
  le_width n := (V.le_width n).trans (Nat.le_add_right ..)
  width_pos n := (V.width_pos n).trans_le (Nat.le_add_right ..)
  add_witnessLength_le n := (V.add_witnessLength_le n).trans (Nat.le_add_right ..)
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_copyBlockCodes
        ((V.add_witnessLength_le n).trans (Nat.le_add_right ..)) le_rfl
        (Or.inr (V.add_witnessLength_le n)) g hg).2
    · exact (V.wellFormed n g hg).mono (Nat.le_add_right ..)

/-- The retained labels turn acceptance into a weighted sum of the basis-witness probabilities. -/
private theorem acceptProb_recordBasisWitness (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    (recordBasisWitness V).acceptProb x ψ =
      ∑ z, ‖ψ.ofLp z‖ ^ 2 * V.acceptProb x (ket z) := by
  classical
  let n := x.length
  let w := V.witnessLength n
  let W := V.width n
  have hw : n + w ≤ W := V.add_witnessLength_le n
  let N := W + w
  have hW : W ≤ N := Nat.le_add_right W w
  have hmap : Circuit.ofCodes N (V.gates n) =
      (Circuit.ofCodes W (V.gates n)).mapWires (Fin.castLEEmb hW) := by
    have h := Circuit.ofCodes_map_shift (o := 0) (m := W) (N := N) (by omega) (V.wellFormed n)
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  change measureProb (Circuit.eval (Circuit.ofCodes N (copyBlockCodes n W w ++ V.gates n))
    (embedState (blockEmb n (hw.trans hW)) (inputState N x) ψ)) (accepting N) = _
  rw [Circuit.ofCodes_append, hmap]
  exact Circuit.measureProb_copyBasisWitness _ x hw (V.width_pos n) ψ

private example (F : UniformCircuitFamily) (x : List Bool)
    (ψ : Qubits ((UniformVerifierFamily.ofCircuitFamily F).witnessLength x.length)) (hψ : ‖ψ‖ = 1) :
    (recordBasisWitness (.ofCircuitFamily F)).acceptProb x ψ = F.acceptProb x := by
  rw [acceptProb_recordBasisWitness]
  simp only [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul,
    ← sum_mul, ← EuclideanSpace.norm_sq_eq, hψ]

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Finset

variable {α : Type} {enc : α ↪ List Bool}

/-- Quantum verification with a classical witness, completeness `2 / 3` and soundness `1 / 3`. -/
@[expose] def QCMA (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ V : UniformVerifierFamily, ∀ a,
    (a ∈ A → ∃ w : Fin (V.witnessLength (enc a).length) → Bool,
      2 / 3 ≤ V.acceptProb (enc a) (ket w)) ∧
    (a ∉ A → ∀ w : Fin (V.witnessLength (enc a).length) → Bool,
      V.acceptProb (enc a) (ket w) ≤ 1 / 3)}

/-- `QCMA ⊆ QMA` (Aharonov–Naveh, Claim 1): retain the witness basis label on an untouched
register so the acceptance probability is an average over classical proofs. -/
theorem QCMA_subset_QMA : QCMA enc ⊆ QMA enc := by
  rintro A ⟨V, hV⟩
  exact mem_QMA.mpr ⟨recordBasisWitness V, fun a =>
    basisMixture_bounds rfl (acceptProb_recordBasisWitness V (enc a)) (hV a)⟩

end Cslib.Complexity
