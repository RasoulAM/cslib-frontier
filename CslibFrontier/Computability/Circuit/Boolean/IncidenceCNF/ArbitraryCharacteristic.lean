/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.CharacteristicUniform
public import CslibFrontier.Computability.BranchingProgram.Algebraic
public import CslibFrontier.Computability.Circuit.Probabilistic
import CslibFrontier.Computability.BranchingProgram.AlgebraicArithmetic
import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.LowerBound
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalPorts
import CslibFrontier.Computability.Circuit.Arithmetic.SignedHamiltonianTransfer
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SignedCountingPolynomial

/-!
# The unconditional incidence-CNF lower bound over arbitrary fields

This module proves the unconditional `2 ^ (N ^ δ)` lower bound for syntactically multilinear
arithmetic circuits computing the multilinear representative `P_n` of the incidence-graph monotone
2-CNF `H_n` on `N = n + n (n - 1) / 2` bits over every field
([Anonymous, Theorem 1][Anonymous2026MonotoneCNF]), together with its corollaries for
deterministic decomposable Boolean circuits (d-Ds), syntactic read-once parity branching programs,
syntactic read-once algebraic branching programs, decomposable probabilistic circuits with signed
weights, and the single-cycle predicate ([Anonymous, Corollaries 2–6][Anonymous2026MonotoneCNF]).

For each characteristic `p` (zero or prime), `exists_uniform_rpow_le_size` works over one
algebraically closed field `K` of characteristic `p` (`AlgebraicClosure (ZMod p)` or
`AlgebraicClosure ℚ`):
* if `K` admits library field ports (`PartyTensor.HasPorts K`), the signed diagonal theorems
  `signed_diagonal_of_prime_ports` and `signed_diagonal_of_charZero_ports` rule out degree-`n`
  approximations of `Signed.polynomial n` of size `⌊2 ^ (n ^ σ)⌋₊`, which via the Hamiltonian
  cycle projection `Signed.exists_eventual_hc_projection` supplies `PortsHCBound K`;
* otherwise, `noPortsDictionaryBound_of_not_hasPorts` supplies the no-ports dictionary bound.

`CharacteristicUniform.exists_uniform_rpow_le_size_of_portsHCBound` combines both cases and
transfers the bound uniformly to every field of characteristic `p`, with a single exponent `δ > 0`
and threshold depending only on `p`.

Scope compared with [Anonymous][Anonymous2026MonotoneCNF]: the theorems prove an existential
`δ > 0` per characteristic rather than the manuscript's explicit no-ports exponents
`α / (6 + 3α)` and `1/4` (and use the complete-graph projection on the ports side rather than the
sparse degree-3 projection); circuit sizes count gates (and units for probabilistic circuits)
rather than wires or edges, differing by at most a constant factor for fan-in two.

## Main results

* `Cslib.Circuits.IncidenceCNF.exists_uniform_rpow_le_size`: Theorem 1, uniform in each
  characteristic `p` (zero or prime).
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size`: Theorem 1 over any field `F`.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_isDeterministicDecomposable`: Corollary 2
  for deterministic decomposable Boolean circuits (d-Ds).
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_wireCount_of_isReadOnce`: Corollary 3 for syntactic
  read-once parity branching programs.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_edgeCount`: Corollary 4 for syntactic read-once
  algebraic branching programs over any field.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_of_probabilistic`: Corollary 5 for decomposable
  probabilistic circuits with signed weights over any field.
* `Cslib.Circuits.IncidenceCNF.exists_rpow_le_size_cycleFn`: Corollary 6 for syntactically
  multilinear circuits computing the single-cycle predicate over any field.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 1 and Corollaries 2–6][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits.IncidenceCNF

open Filter Arithmetic Turing.MultiTapeTM.Universal

universe u

/-- Excluding approximation of `Signed.polynomial` at the diagonal size over one algebraically
closed field of characteristic `p` suffices for the uniform incidence-CNF lower bound. -/
private theorem exists_uniform_rpow_le_size_of_diagonal (K : Type) [Field K] [IsAlgClosed K]
    (p : ℕ) [CharP K p]
    (diag : PartyTensor.HasPorts K → ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom K) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊) :
    ∃ δ > 0, UniformSMLBound.{u} p δ := by
  refine exists_uniform_rpow_le_size_of_portsHCBound K p fun hp => ?_
  obtain ⟨σ, hσ, hard⟩ := diag hp
  obtain ⟨q, hq, project⟩ := Signed.exists_eventual_hc_projection
  refine exists_exact_hc_bound_of_projected_family
    (fun n => MvPolynomial.map (Int.castRingHom K) (Signed.polynomial n))
    hq (fun n m h => project n m h K) hσ ?_
  refine hard.mono fun n hn s hs => le_of_not_gt fun hlt => ?_
  exact hn ((hs.mono (Nat.le_floor hlt.le)).approximatedWithin.atDegree n)

/-- **Theorem 1 (uniform in characteristic).** For every characteristic `p` (zero or prime), there
is `δ > 0` such that for all sufficiently large `n` and every field `F` of characteristic `p`,
every syntactically multilinear arithmetic circuit over `F` computing the multilinear
representative of the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has at least
`2 ^ (N ^ δ)` gates. -/
theorem exists_uniform_rpow_le_size (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ δ > 0, UniformSMLBound.{u} p δ := by
  rcases hp with rfl | hp
  · exact exists_uniform_rpow_le_size_of_diagonal (AlgebraicClosure ℚ) 0
      ParseTable.NativeLocalJob.signed_diagonal_of_charZero_ports
  · let : Fact p.Prime := ⟨hp⟩
    exact exists_uniform_rpow_le_size_of_diagonal (AlgebraicClosure (ZMod p)) p
      ParseTable.NativeLocalJob.signed_diagonal_of_prime_ports

/-- **Theorem 1.** Over any field `F`, computing the multilinear representative of the
incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits by a syntactically multilinear arithmetic
circuit requires at least `2 ^ (N ^ δ)` gates for some `δ > 0` and all sufficiently large `n`. -/
theorem exists_rpow_le_size (F : Type*) [Field F] : ∃ δ > 0, SMLBound F δ := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_uniform_rpow_le_size (ringChar F) (CharP.char_is_prime_or_zero F (ringChar F)).symm
  exact ⟨δ, hδ, h.specialize F⟩

/-- **Corollary 2 (d-Ds).** Every deterministic decomposable Boolean circuit computing the
incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits has `2 ^ (N ^ δ) ≤ 4 * c.size` for some
`δ > 0` and all sufficiently large `n`. -/
theorem exists_rpow_le_size_of_isDeterministicDecomposable :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Circuit Boolean.signature (n + n.choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 4 * c.size := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size ℚ
  exact ⟨δ, hδ, rpow_le_size_of_isDeterministicDecomposable_of_rpow_le ℚ h⟩

/-- **Corollary 3 (syntactic read-once parity branching programs).** Every syntactic read-once
parity branching program computing the incidence-graph 2-CNF on `N = n + n (n - 1) / 2` bits with
`w` wires satisfies `2 ^ (N ^ δ) ≤ 2 + 5 w` for some `δ > 0` and all sufficiently large `n`. -/
theorem exists_rpow_le_wireCount_of_isReadOnce :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}
      (B : BranchingPrograms.NBP (Fin (n + n.choose 2)) Bool k), B.IsReadOnce →
        (∀ z, B.AcceptsParity z ↔ fn n z = true) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 5 * B.wireCount := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size (ZMod 2)
  refine ⟨δ, hδ, h.mono fun n hn k B hB hf => ?_⟩
  obtain ⟨A, hA, hAf, hs⟩ := B.exists_syntacticallyMultilinear (R := ZMod 2) hB
  rw [show (fun z => decide (B.AcceptsParity z)) = fn n from
    funext fun z => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hf z)] at hAf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

/-- **Corollary 4 (syntactic read-once algebraic branching programs).** Over any field `F`, every
syntactic read-once algebraic branching program agreeing on the cube with the incidence-graph 2-CNF
on `N = n + n (n - 1) / 2` bits with `s` edges satisfies `2 ^ (N ^ δ) ≤ 2 + 6 s` for some `δ > 0`
and all sufficiently large `n`. -/
theorem exists_rpow_le_edgeCount (F : Type*) [Field F] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}
      (P : BranchingPrograms.ABP F (n + n.choose 2) k), P.IsReadOnce → P.AgreesWith (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 6 * P.edgeCount := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size F
  refine ⟨δ, hδ, h.mono fun n hn k P hP hf => ?_⟩
  obtain ⟨A, hA, hAf, hs⟩ := P.exists_syntacticallyMultilinear hP hf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

/-- **Corollary 5 (decomposable probabilistic circuits).** Over any field `F`, every decomposable
probabilistic circuit with `s` units computing a nonzero multiple of the incidence-graph 2-CNF on
`N = n + n (n - 1) / 2` bits satisfies `2 ^ (N ^ δ) ≤ 5 s + 2` for some `δ > 0` and all
sufficiently large `n`. -/
theorem exists_rpow_le_size_of_probabilistic (F : Type*) [Field F] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ c : Circuit (Probabilistic.signature F) (n + n.choose 2) 1,
        c.program.IsDecomposableAt (· = .mul) → ∀ k : F, k ≠ 0 →
          (∀ x, c.eval (Probabilistic.interpretation F) (BitString.bitPoint x) 0 =
            k * BitString.bitVal F (fn n x)) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 5 * c.size + 2 := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size F
  refine ⟨δ, hδ, h.mono fun n hn c hc k hk hf => ?_⟩
  obtain ⟨A, hA, hAf, hs⟩ := Probabilistic.exists_syntacticallyMultilinear hc hk hf
  exact (hn A hA hAf).trans (by exact_mod_cast hs)

/-- **Corollary 6 (single-cycle predicate).** Over any field `F`, every syntactically multilinear
arithmetic circuit computing the multilinear representative of the single-cycle predicate on
`m²` bits has at least `2 ^ ((m²) ^ γ)` gates for some `γ > 0` and all sufficiently large `m`. -/
theorem exists_rpow_le_size_cycleFn (F : Type*) [Field F] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∀ A : Circuit (arithSignature F) (m * m) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleFn m) →
        (2 : ℝ) ^ (((m * m : ℕ) : ℝ) ^ γ) ≤ A.size := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_size F
  exact ⟨δ / 4, by linarith, rpow_le_size_cycleFn_of_smlBound h (by linarith) (by linarith)⟩

end Cslib.Circuits.IncidenceCNF
