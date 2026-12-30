/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.HybridQPT
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.SIS.MR07Asymptotic

import CslibFrontier.Tactic.PolyTime

/-!
# Worst-case quantum hardness of `SIVP` and `GapSVP`

Worst-case hardness predicates for `SIVP_γ` and `GapSVP_γ` on full-rank integer lattice bases
against uniform strict hybrid quantum-classical polynomial-time algorithms
(`Cslib.Quantum.IsHybridQPTOn`), providing the quantum counterparts of
`Cslib.Crypto.SIS.MR07.WorstCaseSIVPHard` and `Cslib.Crypto.GapSVP.WorstCaseHard` for the
asymptotic quantum worst-case to average-case LWE reductions (background: [Regev2009]).

## Scope and differences from the sources

* **Hybrid quantum-classical model (`IsHybridQPTOn`):** Quantifies over `PMF`-valued algorithms
  certified by `Cslib.Quantum.IsHybridQPTOn`, i.e., a uniform strict oracle-PPT multi-tape Turing
  machine querying a stateless fresh-register, full computational-basis measurement oracle over
  `GateCode = {H, NOT, CNOT, Toffoli}`, rather than single-circuit `BQP` or stateful quantum
  memory across calls.
* **Integer lattice bases and unary `κ`:** Instances are full-rank integer bases
  `B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ` with `B.det ≠ 0` presented as `RowTable.ofMatrix B`
  alongside a unary security parameter `κ` (`GIVPInput.enc` and `GapSVPInput.enc`), matching
  `WorstCaseSIVPHard` and `GapSVP.WorstCaseHard`. For `GapSVP`, thresholds are exact positive
  rational squares `distSq : ℚ` representing `d = √distSq`.
* **Infinitely-often hardness and `2 / 3` threshold:** Both predicates rule out any `IsHybridQPTOn`
  algorithm that succeeds with probability at least `2 / 3` on every valid full-rank rank-`n κ`
  instance for infinitely many `κ`, matching the exact contrapositive of asymptotic `Negligible`
  average-case security games (`PrimeLWE.PrimeDecisionLWE`, `PrimeLWE.PrimeSearchLWE`). Both
  include the eventual guard `∀ᶠ κ in atTop, 1 ≤ γ κ`, excluding impossible subunit factors.
* **Non-vacuity:** Falsification witnesses for both predicates (subunit factors, rank `0`,
  dimension `1`, and LLL-solvable exponential `GapSVP` factors) live in
  `CslibFrontierTests.Crypto.QuantumLatticeHardness`.

## Main definitions

* `Cslib.Crypto.WorstCaseQuantumSIVPHard`: worst-case hybrid-QPT hardness of `SIVP_γ` on
  full-rank integer lattice bases.
* `Cslib.Crypto.GapSVP.WorstCaseQuantumHard`: worst-case hybrid-QPT hardness of `GapSVP_γ` on
  full-rank integer lattice bases.

## Main results

* `Cslib.Crypto.WorstCaseQuantumSIVPHard.anti`: monotonicity to eventually valid smaller factors.
* `Cslib.Crypto.WorstCaseQuantumSIVPHard.worstCaseSIVPHard`: quantum worst-case `SIVP_γ` hardness
  implies classical `Cslib.Crypto.SIS.MR07.WorstCaseSIVPHard`.
* `Cslib.Crypto.GapSVP.WorstCaseQuantumHard.eventually_disjoint`: eventual disjointness of YES
  and NO instances under `GapSVP.WorstCaseQuantumHard`.
* `Cslib.Crypto.GapSVP.WorstCaseQuantumHard.anti`: monotonicity to eventually valid smaller
  factors.
* `Cslib.Crypto.GapSVP.WorstCaseQuantumHard.worstCaseHard`: quantum worst-case `GapSVP_γ`
  hardness implies classical `Cslib.Crypto.GapSVP.WorstCaseHard`.
* `Cslib.Crypto.eventually_sivp_factor_of_omega`: absorbs adversary-dependent unary polynomial-time
  schedules into a super-logarithmic `SIVP_{ω((n / α) √(log κ))}` approximation factor.

## References

Cited only as general background (internal section, definition, theorem, and page locators were not
separately audited against the primary PDFs and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007].
* [Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction
  to decision LWE in dimension kn with exponential modulus*][AnthropicLattices2026P04].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum Filter
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Real

/-- **Worst-case hybrid-QPT hardness of `SIVP_γ`** (background: [Regev2009],
[MicciancioRegev2007]; quantum counterpart of `Cslib.Crypto.SIS.MR07.WorstCaseSIVPHard`): no
uniform strict hybrid quantum-classical polynomial-time algorithm
(`IsHybridQPTOn GIVPInput.enc IntTable.enc`) outputs an `SIVP_{γ κ}` solution on every full-rank
integer basis `B ∈ ℤ^{n(κ) × n(κ)}` with probability at least `2 / 3` for infinitely many `κ`. The
eventual guard `∀ᶠ κ in atTop, 1 ≤ γ κ` excludes impossible subunit approximation factors. Integer
bases, unary `κ`, and the fresh-register `GateCode` hybrid-QPT model follow the differences
documented in this module. -/
@[expose] def WorstCaseQuantumSIVPHard (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  (∀ᶠ κ in atTop, 1 ≤ γ κ) ∧
  ∀ A : GIVPInput → PMF IntTable,
    IsHybridQPTOn GIVPInput.enc IntTable.enc A →
    ¬ (∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
      (2 / 3 : ℝ) ≤
        ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
          {T | ∃ S : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix S ∧
            SIVP.IsSolution (γ κ) (intLattice B) (intColCast B S hB)}).toReal)

/-- Worst-case quantum `SIVP` hardness descends to smaller approximation factors as long as the
smaller factor is eventually at least `1`. -/
theorem WorstCaseQuantumSIVPHard.anti {n : ℕ → ℕ} {γ γ' : ℕ → ℝ}
    (h : WorstCaseQuantumSIVPHard n γ') (hvalid : ∀ᶠ κ in atTop, 1 ≤ γ κ)
    (hγ : ∀ᶠ κ in atTop, γ κ ≤ γ' κ) : WorstCaseQuantumSIVPHard n γ := by
  refine ⟨hvalid, fun A hA hfreq => h.2 A hA ((hfreq.and_eventually hγ).mono ?_)⟩
  rintro κ ⟨hκ, hγκ⟩ B hB
  exact (hκ B hB).trans <|
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ ⟨S, hS, hsol⟩ =>
      ⟨S, hS, hsol.mono hγκ⟩

/-- Worst-case quantum `SIVP_γ` hardness implies classical `WorstCaseSIVPHard`, since every uniform
strict-PPT algorithm embeds into `IsHybridQPTOn` via `IsPPTOn.isHybridQPTOn`. -/
theorem WorstCaseQuantumSIVPHard.worstCaseSIVPHard {n : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : WorstCaseQuantumSIVPHard n γ) : WorstCaseSIVPHard n γ :=
  ⟨h.1, fun A hA => h.2 (fun inp => ProbComp.eval (A inp)) hA.isHybridQPTOn⟩

/-- **Worst-case hybrid-QPT hardness of `GapSVP_γ`** (background: [Regev2009],
[MicciancioRegev2007], [AnthropicLattices2026P04]; quantum counterpart of
`Cslib.Crypto.GapSVP.WorstCaseHard`): no uniform strict hybrid quantum-classical polynomial-time
algorithm (`IsHybridQPTOn GapSVPInput.enc encBool`) decides `GapSVP_{γ κ}` with probability at
least `2 / 3` on every full-rank integer basis of rank `n κ` and every rational squared threshold
`distSq > 0` for infinitely many `κ`. Outside the promise every Boolean answer is correct; the
eventual guard `∀ᶠ κ in atTop, 1 ≤ γ κ` makes the YES and NO promises disjoint at all sufficiently
large parameters. -/
@[expose] def GapSVP.WorstCaseQuantumHard (n : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  (∀ᶠ κ in atTop, 1 ≤ γ κ) ∧
  ∀ A : GapSVPInput → PMF Bool,
    IsHybridQPTOn GapSVPInput.enc encBool A →
    ¬ (∃ᶠ κ in atTop, ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ distSq : ℚ,
      0 < distSq → (2 / 3 : ℝ) ≤
        ((A ⟨κ, RowTable.ofMatrix B, distSq⟩).toOuterMeasure
          {b | GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (distSq : ℝ)) b}).toReal)

/-- The `GapSVP` YES and NO promises are eventually disjoint under
`GapSVP.WorstCaseQuantumHard`. -/
theorem GapSVP.WorstCaseQuantumHard.eventually_disjoint {n : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : GapSVP.WorstCaseQuantumHard n γ) {E : Type*} [NormedAddCommGroup E] :
    ∀ᶠ κ in atTop, ∀ (L : Submodule ℤ E) (d : ℝ), ¬ (GapSVP.IsYes L d ∧ GapSVP.IsNo (γ κ) L d) :=
  h.1.mono fun _ hγ => GapSVP.not_isYes_and_isNo hγ

/-- Worst-case quantum `GapSVP` hardness descends to smaller approximation factors as long as the
smaller factor is eventually at least `1`. -/
theorem GapSVP.WorstCaseQuantumHard.anti {n : ℕ → ℕ} {γ γ' : ℕ → ℝ}
    (h : GapSVP.WorstCaseQuantumHard n γ') (hvalid : ∀ᶠ κ in atTop, 1 ≤ γ κ)
    (hγ : ∀ᶠ κ in atTop, γ κ ≤ γ' κ) : GapSVP.WorstCaseQuantumHard n γ := by
  refine ⟨hvalid, fun A hA hfreq => h.2 A hA ((hfreq.and_eventually hγ).mono ?_)⟩
  rintro κ ⟨hκ, hγκ⟩ B hB distSq hd
  exact (hκ B hB distSq hd).trans <|
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ hb =>
      hb.mono hγκ (Real.sqrt_nonneg _)

/-- Worst-case quantum `GapSVP_γ` hardness implies classical `GapSVP.WorstCaseHard`, since every
uniform strict-PPT algorithm embeds into `IsHybridQPTOn` via `IsPPTOn.isHybridQPTOn`. -/
theorem GapSVP.WorstCaseQuantumHard.worstCaseHard {n : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : GapSVP.WorstCaseQuantumHard n γ) : GapSVP.WorstCaseHard n γ :=
  ⟨h.1, fun A hA => h.2 (fun inp => ProbComp.eval (A inp)) hA.isHybridQPTOn⟩

/-- Absorbs adversary-dependent unary polynomial-time schedules `m` and `p` into a
super-logarithmic `SIVP_{ω((n / α) √(log κ))}` approximation factor, yielding the eventual
`16 * n * √(log (n * (m + 1) * (p + 1) + 2))` bound needed by the Regev `SIVP` reductions. -/
theorem eventually_sivp_factor_of_omega {n m p : ℕ → ℕ} {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary)
    (hγ : ∀ C : ℝ, ∀ᶠ κ in atTop,
      C * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) ≤ √(alphaSq κ : ℝ) * γ κ) :
    ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ := by
  let V : ℕ → ℕ := fun κ => n κ * (m κ + 1) * (p κ + 1) + 2
  have hV_pt : ComputableInPolyTime V encUnary encUnary := by polytime [V]
  obtain ⟨c, d, hcd⟩ := hV_pt.polyBounded_length.exists_le
  filter_upwards [hγ (16 * √((d + 1 : ℕ) : ℝ)), eventually_ge_atTop c] with κ hγκ hκc
  have hV_nat : V κ ≤ (κ + 2) ^ (d + 1) := calc
    V κ ≤ c * (κ + 1) ^ d := by simpa only [encUnary_apply, List.length_replicate] using hcd κ
    _ ≤ (κ + 2) * (κ + 2) ^ d :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d)
    _ = (κ + 2) ^ (d + 1) := by rw [pow_succ']
  have hV_le : (V κ : ℝ) ≤ ((κ : ℝ) + 2) ^ (d + 1) := by exact_mod_cast hV_nat
  have hlog : Real.log (V κ : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * Real.log ((κ : ℝ) + 2) := by
    have h := Real.log_le_log (by dsimp [V]; positivity) hV_le
    rwa [Real.log_pow] at h
  have hsqrt : √(Real.log (V κ : ℝ)) ≤ √((d + 1 : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2)) := by
    calc √(Real.log (V κ : ℝ))
        ≤ √(((d + 1 : ℕ) : ℝ) * Real.log ((κ : ℝ) + 2)) := Real.sqrt_le_sqrt hlog
      _ = √((d + 1 : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2)) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
  calc 16 * (n κ : ℝ) * √(Real.log (V κ : ℝ))
      ≤ 16 * (n κ : ℝ) * (√((d + 1 : ℕ) : ℝ) * √(Real.log ((κ : ℝ) + 2))) := by gcongr
    _ = 16 * √((d + 1 : ℕ) : ℝ) * (n κ : ℝ) * √(Real.log ((κ : ℝ) + 2)) := by ring
    _ ≤ √(alphaSq κ : ℝ) * γ κ := hγκ

end Cslib.Crypto
