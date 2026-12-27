/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.SelfReduction.Family
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Finite-Control Concrete Bounds and Refutations for DL and CDH Self-Reductions

Provides **original** finite-control (`ControlTime.ControlProfile`) certificates, quantitative
worst-case-to-average-case `Game.SuccWithin` transfers, asymptotic recovery, small-order
refutations, and a one-sided masking separation for the word-level discrete-logarithm and typed
CDH self-reductions of
`CslibFrontier/Crypto/Computational/DiffieHellman/SelfReduction/Family.lean`:

1. **Finite-control `ControlProfile` lifts (original):**
   * `exists_withinDiscreteLogControl_dlSelfReduceAdversary` and
     `exists_withinCDHControl_cdhSelfReduceAdversary` compose
     `ControlTime.exists_withinControlProfile_prepare`, `exists_withinControlProfile_wrap`, and
     `exists_withinControlProfile_samplePrepare` to lift `WithinDiscreteLogControl` across
     `F.dlSelfReduceAdversary` and `WithinCDHControl` across `F.cdhSelfReduceAdversary` with
     adversary-independent finite-control overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃,
     d₃)`.
2. **Concrete worst-case-to-average-case transfers and asymptotic recovery (original):**
   * `discreteLog_succWithin_of_dlWorstCase` and `discreteLog_of_dlWorstCase_controlWithin`
     transfer pointwise finite-control worst-case hardness on `F.dlWorstCaseGame` (where the
     hard instance family `α` may depend on `n`, `B`, and the adversary) to `Game.SuccWithin` on
     `F.discreteLogGame` with `1 / 2 ^ n` sampling loss (`< 1` whenever the lifted worst-case error
     is `< 1 - 1 / 2 ^ n`), and recover `PrimeOrderGroupFamily.DiscreteLog`.
   * `cdh_succWithin_of_cdhWorstCase` and `cdh_of_cdhWorstCase_controlWithin` transfer pointwise
     finite-control worst-case hardness on `F.cdhWorstCaseGame` (where `(α, β)` may depend on `n`,
     `B`, and the adversary) to `Game.SuccWithin` on `F.cdhGame` with `2 / 2 ^ n` sampling loss
     (`< 1` whenever the lifted worst-case error is `< 1 - 2 / 2 ^ n`), and recover
     `PrimeOrderGroupFamily.CDH`.
3. **Small-order worst-case refutations (original):**
   * `not_dlWorstCaseControlWithin_of_order_le` and `not_cdhWorstCaseControlWithin_of_order_le`
     exhibit single setup-independent polynomially bounded profiles `B₀` refuting finite-control
     `Game.SuccWithin` on `F.dlWorstCaseGame` below `(M : ℝ≥0)⁻¹ - 1 / 2 ^ n` and on
     `F.cdhWorstCaseGame` below `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` whenever `(setup n).support` has group
     orders at most `M`, for every choice of `(α, β)`.
   * `not_dlWorstCase_of_order_le` and `not_cdhWorstCase_of_order_le` exhibit single uniform
     strict PPT adversaries refuting asymptotic worst-case hardness on every setup whose supported
     group orders are frequently bounded by a polynomially bounded `M : ℕ → ℕ`.
4. **One-sided vs. two-sided CDH masking separation (original negative witness):**
   * `cdhLeftMaskAdversary`, `isPPT_cdhLeftMaskAdversary`, `cdhGenSpikeAdversary`,
     `isPPT_cdhGenSpikeAdversary`, `inv_le_succProbability_cdhGame_cdhGenSpikeAdversary`, and
     `succProbability_cdhWorstCase_cdhLeftMask_zeroRight` adapt the one-sided masking map of
     [BonehShoup2023], Exercise 10.5 (`sampleExp` on the left input only) into an original negative
     witness: `cdhLeftMaskAdversary cdhGenSpikeAdversary` succeeds with probability `0` on
     worst-case instances with `v = 0`, whereas `cdhGenSpikeAdversary` wins `cdhGame` with
     probability at least `(M : ℝ≥0)⁻¹` and two-sided `cdhSelfReduceAdversary` lifts it to
     `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` on every worst-case `(α, β)`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.cdhLeftMaskAdversary`: original `sampleExp`-based
  one-sided CDH masking reduction (masking only the left input).
* `Cslib.Crypto.PrimeOrderGroupFamily.cdhGenSpikeAdversary`: original explicit PPT CDH solver
  outputting `u` when `v = g` and `g` otherwise, separating one-sided from two-sided masking.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinDiscreteLogControl_dlSelfReduceAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinCDHControl_cdhSelfReduceAdversary`:
  adversary-independent finite-control `ControlProfile` certificates for `dlSelfReduceAdversary`
  and `cdhSelfReduceAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_succWithin_of_dlWorstCase`,
  `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_of_dlWorstCase_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_succWithin_of_cdhWorstCase`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_cdhWorstCase_controlWithin`: concrete `SuccWithin`
  transfers and asymptotic recovery from finite-control worst-case hardness.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_dlWorstCaseControlWithin_of_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_dlWorstCase_of_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_cdhWorstCaseControlWithin_of_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_cdhWorstCase_of_order_le`: small-order finite-control
  and asymptotic worst-case refutations.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_le_succProbability_cdhGame_cdhGenSpikeAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_cdhWorstCase_cdhLeftMask_zeroRight`:
  quantitative average-case lower bound for `cdhGenSpikeAdversary` and `v = 0` failure separation
  for one-sided CDH masking.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5.1 (Theorem 10.2, pp. 411–412) and
  Section 10.11 (Exercises 10.5–10.6, pp. 424–425), for the underlying games and self-reductions.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Finite-control `ControlTime` lifts for DL and CDH self-reductions -/

/-- **Adversary-independent finite-control lift for `dlSelfReduceAdversary` (original):** fixed
constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` lift any `WithinDiscreteLogControl`
bound on `adversary` across `samplePrepareControlProfile` / `wrapControlProfile` /
`prepareControlProfile` for `F.dlSelfReduceAdversary adversary`. -/
theorem exists_withinDiscreteLogControl_dlSelfReduceAdversary (F : PrimeOrderGroupFamily) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
        F.WithinDiscreteLogControl n B adversary →
        F.WithinDiscreteLogControl n
          (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B)))
          (F.dlSelfReduceAdversary adversary) := by
  let samp (x : ℕ × F.Desc × List Bool) : ProbComp ℕ := F.sampleExp x.1 x.2.1
  let prep (z : (ℕ × F.Desc × List Bool) × ℕ) : ℕ × F.Desc × List Bool :=
    (z.1.1, z.1.2.1,
      F.add (z.1.2.1, z.1.2.2, F.smul (z.1.2.1, z.2, F.encode z.1.2.1 (F.generator z.1.2.1))))
  let post (w : ((ℕ × F.Desc × List Bool) × ℕ) × List Bool) : List Bool :=
    Nat.bits (ofBits w.2 + (F.order w.1.1.2.1 - w.1.2 % F.order w.1.1.2.1))
  have hsamp : IsPPTOn F.encDiscreteLogInput encNat samp :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hprep : ComputableInPolyTime prep (encProd F.encDiscreteLogInput encNat)
      F.encDiscreteLogInput := by
    polytime [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd F.encDiscreteLogInput encNat) encBits) encBits := by
    have _ : ComputableInPolyTime Nat.bits encNat encBits := .of_eq fun _ => rfl
    polytime [post]
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, hp⟩ := exists_withinControlProfile_prepare hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hw⟩ :=
    exists_withinControlProfile_wrap (ComputableInPolyTime.id'
      (encIn := encProd F.encDiscreteLogInput encNat)) hpost
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hs⟩ :=
    exists_withinControlProfile_samplePrepare hsamp (ComputableInPolyTime.id'
      (encIn := encProd F.encDiscreteLogInput encNat))
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n B adversary hA => ?_⟩
  have h1 := hp n B (fun p => adversary p.1 p.2) hA
  have h2 := hw n _ _ h1
  refine (hs n _ _ h2).congr fun x => ?_
  simp only [dlSelfReduceAdversary, samp, prep, post, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  rfl

/-- **Adversary-independent finite-control lift for `cdhSelfReduceAdversary` (original):** fixed
constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` lift any `WithinCDHControl` bound on
`adversary` across `samplePrepareControlProfile` / `wrapControlProfile` / `prepareControlProfile`
for `F.cdhSelfReduceAdversary adversary`. -/
theorem exists_withinCDHControl_cdhSelfReduceAdversary (F : PrimeOrderGroupFamily) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : F.CDHAdversary),
        F.WithinCDHControl n B adversary →
        F.WithinCDHControl n
          (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B)))
          (F.cdhSelfReduceAdversary adversary) := by
  let samp (x : F.CDHInput) : ProbComp (ℕ × ℕ) := do
    let ρ ← F.sampleExp x.secParam x.groupParameters
    let τ ← F.sampleExp x.secParam x.groupParameters
    return (ρ, τ)
  let prep (z : F.CDHInput × (ℕ × ℕ)) : F.CDHInput :=
    ⟨z.1.secParam, z.1.groupParameters,
      z.1.leftPublic + (z.2.1 : ZMod (F.order z.1.groupParameters)) •
        F.generator z.1.groupParameters,
      z.1.rightPublic + (z.2.2 : ZMod (F.order z.1.groupParameters)) •
        F.generator z.1.groupParameters⟩
  let post (w : (F.CDHInput × (ℕ × ℕ)) × List Bool) : List Bool :=
    F.add (w.1.1.groupParameters, w.2,
      F.encode w.1.1.groupParameters
        (-((w.1.2.2 : ZMod (F.order w.1.1.groupParameters)) • w.1.1.leftPublic) -
          (w.1.2.1 : ZMod (F.order w.1.1.groupParameters)) • w.1.1.rightPublic -
          ((w.1.2.1 * w.1.2.2 : ℕ) : ZMod (F.order w.1.1.groupParameters)) •
            F.generator w.1.1.groupParameters))
  have hsamp : IsPPTOn F.encCDHInput (encProd encNat encNat) samp := by
    realize_ppt [samp]
  have hprep : ComputableInPolyTime prep (encProd F.encCDHInput (encProd encNat encNat))
      F.encCDHInput := by
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post
      (encProd (encProd F.encCDHInput (encProd encNat encNat)) encBits) encBits := by
    have _ := F.computableInPolyTime_add
    realize_ppt [post]
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, hp⟩ := exists_withinControlProfile_prepare hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hw⟩ :=
    exists_withinControlProfile_wrap (ComputableInPolyTime.id'
      (encIn := encProd F.encCDHInput (encProd encNat encNat))) hpost
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hs⟩ :=
    exists_withinControlProfile_samplePrepare hsamp (ComputableInPolyTime.id'
      (encIn := encProd F.encCDHInput (encProd encNat encNat)))
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n B adversary hA => ?_⟩
  have h1 := hp n B (fun x => F.encode x.groupParameters <$>
    adversary x.secParam x.groupParameters x.leftPublic x.rightPublic) hA
  have h2 := hw n _ _ h1
  refine (hs n _ _ h2).congr fun x => ?_
  simp only [cdhSelfReduceAdversary, samp, prep, post, pmf_norm, F.add_encode]
  refine congrArg (PMF.bind _) (funext fun ρ => congrArg (PMF.bind _) (funext fun τ =>
    congrArg (PMF.bind _) (funext fun w => congrArg PMF.pure (congrArg (F.encode _) ?_))))
  push_cast
  abel

/-! ### 2. Concrete worst-case-to-average-case `SuccWithin` transfers -/

/-- **Concrete finite-control worst-case-to-average-case DL transfer (original):** fixed
setup-independent overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` transfer any
pointwise finite-control worst-case bound `ε` on `F.dlWorstCaseGame` (where the hard instance
family `α` may depend on `n`, `B`, and the adversary) to a concrete `Game.SuccWithin` bound on
`F.discreteLogGame setup` with `1 / 2 ^ n` sampling loss (`< 1` whenever the lifted worst-case
bound is strictly below `1 - 1 / 2 ^ n`). -/
theorem discreteLog_succWithin_of_dlWorstCase (F : PrimeOrderGroupFamily) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε : ℕ → ControlProfile → ℝ≥0},
        (∀ (n : ℕ) (B : ControlProfile)
            (adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
          F.WithinDiscreteLogControl n B adv →
          ∃ α : ∀ d : F.Desc, ZMod (F.order d),
            Game.succProbability (F.dlWorstCaseGame setup α adv n) ≤ ε n B) →
        Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F)
          fun n B =>
            ε n (samplePrepareControlProfile k₁ s₁ c₁ d₁
              (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B))) +
              1 / 2 ^ n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hmap⟩ :=
    F.exists_withinDiscreteLogControl_dlSelfReduceAdversary
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun setup ε hWC n B adv hA => ?_⟩
  obtain ⟨α, hα⟩ := hWC n _ (F.dlSelfReduceAdversary adv) (hmap n B adv hA)
  exact (F.succProbability_discreteLogGame_le_dlWorstCaseGame setup α adv n).trans
    (add_le_add hα le_rfl)

/-- Recover asymptotic `PrimeOrderGroupFamily.DiscreteLog` from a pointwise finite-control
`WithinDiscreteLogControl` bound on `F.dlWorstCaseGame` that is negligible along every polynomially
bounded step profile (original). -/
theorem discreteLog_of_dlWorstCase_controlWithin (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hWC : ∀ (n : ℕ) (B : ControlProfile)
        (adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)),
      F.WithinDiscreteLogControl n B adv →
      ∃ α : ∀ d : F.Desc, ZMod (F.order d),
        Game.succProbability (F.dlWorstCaseGame setup α adv n) ≤ ε n B)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.DiscreteLog setup := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, _, _, _, _, _, _, hsucc⟩ :=
    F.discreteLog_succWithin_of_dlWorstCase
  refine F.discreteLog_of_controlWithin (hsucc setup hWC) fun B hB => ?_
  have h1 : Negligible fun n =>
      ε n (samplePrepareControlProfile k₁ s₁ c₁ d₁
        (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B))) :=
    hneg _ (polynomiallyBounded_samplePrepareSteps
      (polynomiallyBounded_wrapSteps (polynomiallyBounded_prepareSteps hB)))
  exact h1.add (by negligible)

/-- **Concrete finite-control worst-case-to-average-case CDH transfer (original):** fixed
setup-independent overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` transfer any
pointwise finite-control worst-case bound `ε` on `F.cdhWorstCaseGame` (where the hard instance
pairs `(α, β)` may depend on `n`, `B`, and the adversary) to a concrete `Game.SuccWithin` bound on
`F.cdhGame setup` with `2 / 2 ^ n` sampling loss (`< 1` whenever the lifted worst-case bound is
strictly below `1 - 2 / 2 ^ n`). -/
theorem cdh_succWithin_of_cdhWorstCase (F : PrimeOrderGroupFamily) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε : ℕ → ControlProfile → ℝ≥0},
        (∀ (n : ℕ) (B : ControlProfile) (adv : F.CDHAdversary),
          F.WithinCDHControl n B adv →
          ∃ α β : ∀ d : F.Desc, ZMod (F.order d),
            Game.succProbability (F.cdhWorstCaseGame setup α β adv n) ≤ ε n B) →
        Game.SuccWithin (F.cdhGame setup) (WithinCDHControl F)
          fun n B =>
            ε n (samplePrepareControlProfile k₁ s₁ c₁ d₁
              (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B))) +
              2 / 2 ^ n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hmap⟩ :=
    F.exists_withinCDHControl_cdhSelfReduceAdversary
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun setup ε hWC n B adv hA => ?_⟩
  obtain ⟨α, β, hαβ⟩ := hWC n _ (F.cdhSelfReduceAdversary adv) (hmap n B adv hA)
  exact (F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β adv n).trans
    (add_le_add hαβ le_rfl)

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from a pointwise finite-control
`WithinCDHControl` bound on `F.cdhWorstCaseGame` that is negligible along every polynomially
bounded step profile (original). -/
theorem cdh_of_cdhWorstCase_controlWithin (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} {ε : ℕ → ControlProfile → ℝ≥0}
    (hWC : ∀ (n : ℕ) (B : ControlProfile) (adv : F.CDHAdversary),
      F.WithinCDHControl n B adv →
      ∃ α β : ∀ d : F.Desc, ZMod (F.order d),
        Game.succProbability (F.cdhWorstCaseGame setup α β adv n) ≤ ε n B)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.CDH setup := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, _, _, _, _, _, _, hsucc⟩ :=
    F.cdh_succWithin_of_cdhWorstCase
  refine cdh_of_controlWithin (hsucc setup hWC) fun B hB => ?_
  have h1 : Negligible fun n =>
      ε n (samplePrepareControlProfile k₁ s₁ c₁ d₁
        (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B))) :=
    hneg _ (polynomiallyBounded_samplePrepareSteps
      (polynomiallyBounded_wrapSteps (polynomiallyBounded_prepareSteps hB)))
  exact h1.add (by negligible)

/-! ### 3. Small-order concrete and asymptotic worst-case refutations -/

/-- **Concrete small-order finite-control refutation for `dlWorstCaseGame` (original):** there
exists a single setup-independent polynomially bounded `ControlProfile` `B₀` such that whenever
every group in `(setup n).support` has order at most `M`, no `Game.SuccWithin
(F.dlWorstCaseGame setup α) (WithinDiscreteLogControl F) ε` bound with
`ε n B₀ < (M : ℝ≥0)⁻¹ - 1 / 2 ^ n` can hold — for any choice of worst-case instance family `α`. -/
theorem not_dlWorstCaseControlWithin_of_order_le (F : PrimeOrderGroupFamily) :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ (setup : ℕ → PMF F.Desc) (α : ∀ d : F.Desc, ZMod (F.order d))
        {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ d ∈ (setup n).support, F.order d ≤ M) →
        ε n B₀ < (M : ℝ≥0)⁻¹ - 1 / 2 ^ n →
        ¬ Game.SuccWithin (F.dlWorstCaseGame setup α) (WithinDiscreteLogControl F) ε := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn F.isPPTOn_dlogZeroGuesser
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, _, _, _, _, _, _, hmap⟩ :=
    F.exists_withinDiscreteLogControl_dlSelfReduceAdversary
  refine ⟨samplePrepareControlProfile k₁ s₁ c₁ d₁
      (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B)),
    polynomiallyBounded_samplePrepareSteps
      (polynomiallyBounded_wrapSteps (polynomiallyBounded_prepareSteps hB)),
    fun setup α ε n M hM hlt => ?_⟩
  have hlb : (M : ℝ≥0)⁻¹ - 1 / 2 ^ n ≤
      Game.succProbability (F.dlWorstCaseGame setup α
        (F.dlSelfReduceAdversary F.dlogZeroGuesser) n) :=
    tsub_le_iff_right.mpr
      ((F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hM).trans
        (F.succProbability_discreteLogGame_le_dlWorstCaseGame setup α F.dlogZeroGuesser n))
  exact Game.SuccWithin.not_of_lt n _ (F.dlSelfReduceAdversary F.dlogZeroGuesser)
    (hmap n B F.dlogZeroGuesser (hwB n)) (hlt.trans_le hlb)

/-- **Asymptotic small-order refutation for `dlWorstCaseGame` (original):** a single uniform strict
PPT word-level solver achieves non-negligible success against `F.dlWorstCaseGame setup α` for every
setup whose supported group orders are frequently bounded by a polynomially bounded `M : ℕ → ℕ` and
every worst-case instance choice `α`. -/
theorem not_dlWorstCase_of_order_le (F : PrimeOrderGroupFamily) :
    ∃ adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool),
      IsPPTOn F.encDiscreteLogInput encBits (fun input => adversary input.1 input.2) ∧
      ∀ (setup : ℕ → PMF F.Desc) {M : ℕ → ℕ}, PolynomiallyBounded M →
        (∃ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, F.order d ≤ M n) →
        ∀ α : ∀ d : F.Desc, ZMod (F.order d),
          ¬ Negligible fun n => Game.succProbability (F.dlWorstCaseGame setup α adversary n) := by
  refine ⟨F.dlSelfReduceAdversary F.dlogZeroGuesser,
    F.isPPTOn_dlSelfReduceAdversary F.isPPTOn_dlogZeroGuesser,
    fun setup M hM hfreq α hneg => ?_⟩
  refine Cslib.Crypto.not_negligible_of_frequently_inv_le ⟨M, hM, fun _ => le_rfl⟩ ?_
    (hneg.add (by simpa only [one_div, inv_pow] using
      negligible_geometric (ratio := 2⁻¹) (by norm_num) : Negligible fun n => (1 / 2 ^ n : ℝ≥0)))
  refine hfreq.mono fun n hnM => ?_
  obtain ⟨d₀, hd₀⟩ := (setup n).support_nonempty
  have hpos : 0 < M n := lt_of_lt_of_le (F.prime_order d₀).pos (hnM d₀ hd₀)
  exact ⟨by positivity,
    (F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hnM).trans
      (F.succProbability_discreteLogGame_le_dlWorstCaseGame setup α F.dlogZeroGuesser n)⟩

/-- **Concrete small-order finite-control refutation for `cdhWorstCaseGame` (original):** there
exists a single setup-independent polynomially bounded `ControlProfile` `B₀` such that whenever
every group in `(setup n).support` has order at most `M`, no `Game.SuccWithin
(F.cdhWorstCaseGame setup α β) (WithinCDHControl F) ε` bound with
`ε n B₀ < (M : ℝ≥0)⁻¹ - 2 / 2 ^ n` can hold — for any choice of worst-case instance families
`α, β`. -/
theorem not_cdhWorstCaseControlWithin_of_order_le (F : PrimeOrderGroupFamily) :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      ∀ (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d))
        {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ d ∈ (setup n).support, F.order d ≤ M) →
        ε n B₀ < (M : ℝ≥0)⁻¹ - 2 / 2 ^ n →
        ¬ Game.SuccWithin (F.cdhWorstCaseGame setup α β) (WithinCDHControl F) ε := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn
    (F.isPPT_dlToCDHAdversary F.isPPTOn_dlogZeroGuesser)
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, _, _, _, _, _, _, hmap⟩ :=
    F.exists_withinCDHControl_cdhSelfReduceAdversary
  refine ⟨samplePrepareControlProfile k₁ s₁ c₁ d₁
      (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B)),
    polynomiallyBounded_samplePrepareSteps
      (polynomiallyBounded_wrapSteps (polynomiallyBounded_prepareSteps hB)),
    fun setup α β ε n M hM hlt => ?_⟩
  have hlb : (M : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Game.succProbability (F.cdhWorstCaseGame setup α β
        (F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser)) n) :=
    tsub_le_iff_right.mpr
      ((F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hM).trans
        ((F.succProbability_discreteLogGame_le_cdhGame setup F.dlogZeroGuesser n).trans
          (F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β _ n)))
  exact Game.SuccWithin.not_of_lt n _
    (F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser))
    (hmap n B _ (hwB n)) (hlt.trans_le hlb)

/-- **Asymptotic small-order refutation for `cdhWorstCaseGame` (original):** a single uniform strict
PPT CDH adversary achieves non-negligible success against `F.cdhWorstCaseGame setup α β` for every
setup whose supported group orders are frequently bounded by a polynomially bounded `M : ℕ → ℕ` and
every worst-case instance choice `(α, β)`. -/
theorem not_cdhWorstCase_of_order_le (F : PrimeOrderGroupFamily) :
    ∃ adversary : F.CDHAdversary, adversary.IsPPT ∧
      ∀ (setup : ℕ → PMF F.Desc) {M : ℕ → ℕ}, PolynomiallyBounded M →
        (∃ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, F.order d ≤ M n) →
        ∀ α β : ∀ d : F.Desc, ZMod (F.order d),
          ¬ Negligible fun n =>
            Game.succProbability (F.cdhWorstCaseGame setup α β adversary n) := by
  refine ⟨F.cdhSelfReduceAdversary (F.dlToCDHAdversary F.dlogZeroGuesser),
    F.isPPT_cdhSelfReduceAdversary (F.isPPT_dlToCDHAdversary F.isPPTOn_dlogZeroGuesser),
    fun setup M hM hfreq α β hneg => ?_⟩
  refine Cslib.Crypto.not_negligible_of_frequently_inv_le ⟨M, hM, fun _ => le_rfl⟩ ?_
    (hneg.add (by negligible : Negligible fun n => (2 / 2 ^ n : ℝ≥0)))
  refine hfreq.mono fun n hnM => ?_
  obtain ⟨d₀, hd₀⟩ := (setup n).support_nonempty
  have hpos : 0 < M n := lt_of_lt_of_le (F.prime_order d₀).pos (hnM d₀ hd₀)
  exact ⟨by positivity,
    (F.inv_le_succProbability_discreteLogGame_zeroGuesser setup hnM).trans
      ((F.succProbability_discreteLogGame_le_cdhGame setup F.dlogZeroGuesser n).trans
        (F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β _ n))⟩

/-! ### 4. One-sided vs. two-sided CDH masking separation -/

/-- Original `sampleExp`-based negative witness adapted from the one-sided CDH masking map
([BonehShoup2023], Section 10.11, Exercise 10.5, p. 424): masks only the first coordinate `u` with
`σ • g` (`F.sampleExp`), calls `adversary` on `(u + σ • g, v)`, and subtracts `σ • v`. Unlike
two-sided `cdhSelfReduceAdversary`, leaving `v` unmasked fails on worst-case instances with `v = 0`
(`succProbability_cdhWorstCase_cdhLeftMask_zeroRight`); this file does not formalize Exercise 10.5's
positive fixed-`v` rerandomization property. -/
noncomputable def cdhLeftMaskAdversary (F : PrimeOrderGroupFamily)
    (adversary : F.CDHAdversary) : F.CDHAdversary :=
  fun n d u v => do
    let σ ← F.sampleExp n d
    let w ← adversary n d (u + (σ : ZMod (F.order d)) • F.generator d) v
    return w - (σ : ZMod (F.order d)) • v

/-- Unfolding lemma for `cdhLeftMaskAdversary`. -/
@[simp] theorem cdhLeftMaskAdversary_apply (F : PrimeOrderGroupFamily)
    (adversary : F.CDHAdversary) (n : ℕ) (d : F.Desc) (u v : F.Carrier d) :
    F.cdhLeftMaskAdversary adversary n d u v = do
      let σ ← F.sampleExp n d
      let w ← adversary n d (u + (σ : ZMod (F.order d)) • F.generator d) v
      return w - (σ : ZMod (F.order d)) • v := by
  rfl

/-- `F.cdhLeftMaskAdversary adversary` is uniform strict PPT whenever `adversary` is. -/
theorem isPPT_cdhLeftMaskAdversary (F : PrimeOrderGroupFamily) {adversary : F.CDHAdversary}
    (hA : adversary.IsPPT) : (F.cdhLeftMaskAdversary adversary).IsPPT := by
  have hcall : IsPPTOn (encProd F.encCDHInput encNat) encBits
      (fun p : F.CDHInput × ℕ => F.encode p.1.groupParameters <$>
        adversary p.1.secParam p.1.groupParameters
          (p.1.leftPublic + (p.2 : ZMod (F.order p.1.groupParameters)) •
            F.generator p.1.groupParameters)
          p.1.rightPublic) :=
    hA.preprocess (prepare := fun p : F.CDHInput × ℕ =>
      ⟨p.1.secParam, p.1.groupParameters,
        p.1.leftPublic + (p.2 : ZMod (F.order p.1.groupParameters)) •
          F.generator p.1.groupParameters,
        p.1.rightPublic⟩) (by realize_ppt)
  have key : IsPPTOn F.encCDHInput encBits fun x : F.CDHInput => do
      let σ ← F.sampleExp x.secParam x.groupParameters
      let z ← F.encode x.groupParameters <$> adversary x.secParam x.groupParameters
        (x.leftPublic + (σ : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters)
        x.rightPublic
      return F.add (x.groupParameters, z, F.encode x.groupParameters
        (-((σ : ZMod (F.order x.groupParameters)) • x.rightPublic))) := by
    have _ := F.computableInPolyTime_add
    realize_ppt
  refine key.congr fun x => ?_
  simp [cdhLeftMaskAdversary, F.add_encode, sub_eq_add_neg]

/-- Original explicit PPT CDH adversary separating one-sided from two-sided masking: on `(u, v)`,
it returns `u` when `v = g` (solving `(a • g, g)` with probability `1`), and returns `g` otherwise
(wrong on every instance with `v = 0`). -/
noncomputable def cdhGenSpikeAdversary (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ d u v =>
    pure (if F.encode d v = F.encode d (F.generator d) then u else F.generator d)

/-- Unfolding lemma for `cdhGenSpikeAdversary`. -/
@[simp] theorem cdhGenSpikeAdversary_apply (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u v : F.Carrier d) :
    F.cdhGenSpikeAdversary n d u v =
      pure (if F.encode d v = F.encode d (F.generator d) then u else F.generator d) := by
  rfl

/-- `F.cdhGenSpikeAdversary` is uniform strict PPT. -/
theorem isPPT_cdhGenSpikeAdversary (F : PrimeOrderGroupFamily) : F.cdhGenSpikeAdversary.IsPPT := by
  have key : IsPPTOn F.encCDHInput encBits fun x : F.CDHInput =>
      pure (F.encode x.groupParameters
        (cond (decide (F.encode x.groupParameters x.rightPublic =
            F.encode x.groupParameters (F.generator x.groupParameters)))
          x.leftPublic (F.generator x.groupParameters))) :=
    ComputableInPolyTime.isPPTOn (by polytime)
  refine key.congr fun x => ?_
  simp only [cdhGenSpikeAdversary, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  congr 1
  by_cases h : F.encode x.groupParameters x.rightPublic =
      F.encode x.groupParameters (F.generator x.groupParameters) <;> simp [h]

/-- On any setup producing groups of order at most `M`, `F.cdhGenSpikeAdversary` wins `F.cdhGame
setup` with probability at least `(M : ℝ≥0)⁻¹` (indeed it solves every pair with `b = 1` with
probability `1`; original). -/
theorem inv_le_succProbability_cdhGame_cdhGenSpikeAdversary (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.cdhGame setup F.cdhGenSpikeAdversary n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [cdhGame, cdhExperiment, cdhGenSpikeAdversary, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  refine (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))).trans ?_
  refine Probability.PMF.le_bind_apply_on_support _ fun _ _ => ?_
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (1 : ZMod (F.order d)))
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Failure of one-sided CDH masking (original separation):** leaving the second coordinate
`v = 0` unmasked, `F.cdhLeftMaskAdversary F.cdhGenSpikeAdversary` succeeds with probability `0` on
`F.cdhWorstCaseGame setup α (fun _ => 0)` for every `setup`, `α`, and `n` — whereas two-sided
`F.cdhSelfReduceAdversary F.cdhGenSpikeAdversary` succeeds with probability at least
`(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` whenever `F.order d ≤ M` on `(setup n).support` (which is strictly
positive when `2 * M < 2 ^ n`, and `0` when `2 ^ n ≤ 2 * M`). -/
theorem succProbability_cdhWorstCase_cdhLeftMask_zeroRight
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (α : ∀ d : F.Desc, ZMod (F.order d)) (n : ℕ) :
    Game.succProbability (F.cdhWorstCaseGame setup α (fun _ => 0)
      (F.cdhLeftMaskAdversary F.cdhGenSpikeAdversary) n) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [cdhWorstCaseGame, cdhLeftMaskAdversary, cdhGenSpikeAdversary, Game.withSetup,
    zero_smul, smul_zero, sub_zero, mul_zero, (F.encode_injective _).eq_iff,
    (F.generator_ne_zero _).symm]
  simp [F.generator_ne_zero]

end Cslib.Crypto.PrimeOrderGroupFamily
