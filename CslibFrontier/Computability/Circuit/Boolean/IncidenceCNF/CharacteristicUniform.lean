/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Dichotomy
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.MultilinearSpecialization
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.AllCharacteristics
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts

/-!
# One exponent for all fields of a characteristic

[Anonymous, Theorem 1][Anonymous2026MonotoneCNF] takes one exponent `δ` and one threshold for each
characteristic `p`. `Cslib.Circuits.IncidenceCNF.UniformSMLBound p δ` states the incidence-CNF
gate bound in that form: for every large `n`, over every field of characteristic `p`, every
syntactically multilinear circuit computing the multilinear representative of the 2-CNF on
`N = n + n (n - 1) / 2` bits has at least `2 ^ (N ^ δ)` gates.

A circuit over a field of characteristic `p` computing that representative specializes to any
algebraically closed field `K` of characteristic `p` by relabeling its constants
(`Cslib.Circuits.Circuit.exists_specialization_of_computesMultilinear`), which keeps its gates.
So a bound `Cslib.Circuits.IncidenceCNF.SMLBound K δ` over `K` holds with the same exponent and
threshold over every field of characteristic `p`
(`Cslib.Circuits.IncidenceCNF.SMLBound.uniform`).

Over `K`, the bound follows from either case of ports
(`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_bounds`). If `K` has no library field ports
(`¬Cslib.PartyTensor.HasPorts K`), the no-ports dictionary bound holds over `K`
(`Cslib.Circuits.noPortsDictionaryBound_of_not_hasPorts`). So the uniform bound in characteristic
`p` needs only the Hamiltonian cycle bound `Cslib.Circuits.IncidenceCNF.PortsHCBound K` when `K`
has library field ports (`Cslib.Circuits.IncidenceCNF.exists_uniform_rpow_le_size_of_portsHCBound`).

This is not Theorem 1: the ports case is a hypothesis. As in
`Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_not_hasPorts`, the explicit exponent of
Theorem 1 is not reached, the circuits use the basis `Cslib.Circuits.arithSignature`, and size is
counted in gates.

## Main definitions

* `Cslib.Circuits.IncidenceCNF.UniformSMLBound`: the incidence-CNF gate bound with one exponent and
  one threshold for all fields of a characteristic.

## Main results

* `Cslib.Circuits.IncidenceCNF.SMLBound.uniform`: a bound over an algebraically closed field holds
  uniformly over the fields of its characteristic.
* `Cslib.Circuits.IncidenceCNF.UniformSMLBound.specialize`: the uniform bound restricted to one
  field.
* `Cslib.Circuits.IncidenceCNF.exists_uniform_rpow_le_size_of_portsHCBound`: the uniform bound
  from the ports case over one algebraically closed field of the characteristic.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 1][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter

universe u

/-- **The incidence-CNF gate bound, uniform in a characteristic.** For every large `n` and every
field `F` of characteristic `p`, every syntactically multilinear arithmetic circuit over `F`
computing the multilinear representative of the incidence-graph 2-CNF on
`N = n + n (n - 1) / 2` bits has at least `2 ^ (N ^ δ)` gates. The threshold on `n` does not depend
on `F`. -/
@[expose] def UniformSMLBound (p : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : Type u) [Field F] [CharP F p],
    ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size

/-- **A bound over an algebraically closed field is uniform in its characteristic.** If the
incidence-CNF gate bound with exponent `δ` holds over an algebraically closed field `K` of
characteristic `p`, it holds with the same exponent and threshold over every field of
characteristic `p`: specializing the constants of a circuit to `K` keeps its gates. -/
theorem SMLBound.uniform {K : Type} [Field K] [IsAlgClosed K] {δ : ℝ}
    (h : SMLBound K δ) (p : ℕ) [CharP K p] : UniformSMLBound.{u} p δ := by
  refine h.mono fun n hn F _ _ A hA hf => ?_
  obtain ⟨φ, hcompute⟩ := A.exists_specialization_of_computesMultilinear K p hf
  exact hn (A.mapOp (ArithOp.map φ)) (hA.map_constants φ) hcompute

/-- The uniform bound in characteristic `p` gives the bound `Cslib.Circuits.IncidenceCNF.SMLBound`
over each field of characteristic `p`, with the same exponent. -/
theorem UniformSMLBound.specialize {p : ℕ} {δ : ℝ} (h : UniformSMLBound.{u} p δ)
    (F : Type u) [Field F] [CharP F p] : SMLBound F δ :=
  h.mono fun _ hn => hn F

/-- **The uniform bound from the ports case over one algebraically closed field.** Let `K` be an
algebraically closed field of characteristic `p` such that, if `K` has library field ports, the
Hamiltonian cycle bound `Cslib.Circuits.IncidenceCNF.PortsHCBound K` holds. Then some `δ > 0`
gives the incidence-CNF gate bound with one threshold over every field of characteristic `p`.
Without library field ports, `Cslib.Circuits.noPortsDictionaryBound_of_not_hasPorts` supplies the
no-ports case. -/
theorem exists_uniform_rpow_le_size_of_portsHCBound (K : Type) [Field K] [IsAlgClosed K] (p : ℕ)
    [CharP K p] (hports : PartyTensor.HasPorts K → PortsHCBound K) :
    ∃ δ > 0, UniformSMLBound.{u} p δ := by
  obtain ⟨δ, hδ, hK⟩ := exists_rpow_le_size_of_bounds K K
    ((em (PartyTensor.HasPorts K)).imp hports (noPortsDictionaryBound_of_not_hasPorts K))
  exact ⟨δ, hδ, SMLBound.uniform hK p⟩

end Cslib.Circuits.IncidenceCNF
