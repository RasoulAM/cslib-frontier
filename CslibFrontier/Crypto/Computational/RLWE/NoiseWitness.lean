/-
Copyright (c) 2026 Christian Reitwiessner, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Dave Golland
-/

module
-- upstream: local-only (non-vacuity witness scaffolding)

public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product

/-!
# Fair-sign fixtures for RLWE noise witnesses

The concrete witnesses share the same fair integer sign and form polynomials by drawing one
independent sign per coefficient. The examples still choose their own degrees and moduli.
These fixtures are not samplers used by any cryptographic implementation.
-/

public section

namespace Cslib.Crypto.RLWE.NoiseWitness

open Cslib.Negacyclic

/-- Interpret a Boolean coin as `+1` for `true` and `-1` for `false`. -/
@[expose] def coinSign (b : Bool) : ℤ := if b then 1 else -1

/-- The sign of either coin outcome has absolute value at most one. -/
theorem abs_coinSign_le (b : Bool) : |coinSign b| ≤ 1 := by
  cases b <;> decide

/-- A fair sign drawn from one uniform Boolean coin. -/
@[expose] noncomputable def coinLaw : PMF ℤ :=
  (Probability.PMF.uniformOfFintype Bool).map coinSign

/-- The law of an integer polynomial of length `d` with independent fair-sign coefficients. -/
@[expose] noncomputable def coinPolyLaw (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => coinSign (ω i)

/-- The polynomial fixture reduced coefficientwise modulo `q`. -/
noncomputable def coinSecretLaw (q d : ℕ) : PMF (Negacyclic (ZMod q) d) :=
  (coinPolyLaw d).map (castPoly (q := q))

/-- Each value in the fair-sign support has absolute value at most one. -/
theorem abs_le_of_mem_coinLaw {e : ℤ} (he : e ∈ coinLaw.support) : |e| ≤ 1 := by
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact abs_coinSign_le b

/-- Each supported polynomial has all coefficients of absolute value at most one. -/
theorem abs_coeffs_le_of_mem_coinPolyLaw {d : ℕ} {e : Negacyclic ℤ d}
    (he : e ∈ (coinPolyLaw d).support) (i : Fin d) : |e.coeffs i| ≤ 1 := by
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact abs_coinSign_le (ω i)

end Cslib.Crypto.RLWE.NoiseWitness
