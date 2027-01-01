/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CMAC
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete black-box reductions for CMAC with independent masks

This module packages explicit `family`-independent black-box PRF reductions, standalone query
bounds, asymptotic uniform strict `IsOraclePPT` certificates, and a concrete advantage inequality
for independent-mask CMAC, a step toward the analysis of CMAC in [BonehShoup2023], Section 6.10,
tracked in #5801 (using independent keys for CBC-MAC and the two masks, and the full CBC output).
It composes `CslibFrontier/Crypto/Computational/CBCMAC.lean`'s `cbcMacToPrfDistinguisher` and
`advantage_cbcMac_le` with `PRF.guardedReduction`, `PRF.guardedConflictDistinguisher`, and
`PRF.advantage_randomizedPrecomposition_le` from
`CslibFrontier/Crypto/Computational/PseudorandomFunction/RandomizedPrefixFree.lean` directly,
without any post-adversary existential wrapper.

**Scope disclosure (`#4088`, `#5285`):** The concrete bounds
`isQueryBounded_cmacToPrfDistinguisher`, `isQueryBounded_cmacToPrfConflictDistinguisher`, and
`advantage_cmacIndependentMasks_le` track oracle query counts only (holding for arbitrary, possibly
non-uniform distinguishers `A` without `IsOraclePPT` or `ComputableInPolyTime ℓ` hypotheses),
while the efficiency certificates `isOraclePPT_cmacToPrfDistinguisher` and
`isOraclePPT_cmacToPrfConflictDistinguisher` are asymptotic uniform strict `IsOraclePPT` witnesses
carrying no concrete finite-`n` running-time or description-size bound. For uniform `IsOraclePPT`
asymptotic security of `cmacRpfWord` composed with `cbcMacFamily`, see
`Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable` in
`CslibFrontier/Crypto/Computational/CMAC.lean`.

## Main definitions

* `Cslib.Crypto.cmacToPrfDistinguisher`: explicit `family`-independent black-box reduction
  composing `cbcMacToPrfDistinguisher (fun i => ℓ i + 1)` with `PRF.guardedReduction`.
* `Cslib.Crypto.cmacToPrfConflictDistinguisher`: explicit `family`-independent black-box conflict
  reduction composing `cbcMacToPrfDistinguisher (fun i => ℓ i + 1)` with
  `PRF.guardedConflictDistinguisher`.

## Main results

* `Cslib.Crypto.isQueryBounded_cmacToPrfDistinguisher`,
  `Cslib.Crypto.isQueryBounded_cmacToPrfConflictDistinguisher`: standalone black-box
  `q * (ℓ n + 1)` query-budget bounds (without `IsOraclePPT` or `ComputableInPolyTime ℓ`).
* `Cslib.Crypto.isOraclePPT_cmacToPrfDistinguisher`,
  `Cslib.Crypto.isOraclePPT_cmacToPrfConflictDistinguisher`: standalone asymptotic uniform strict
  `IsOraclePPT encBool` witnesses.
* `Cslib.Crypto.advantage_cmacIndependentMasks_le`: explicit black-box concrete PRF advantage
  bound `Adv(B) + Adv(C) + q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + q.choose 2 / 2 ^ n` charged directly
  to `cmacToPrfDistinguisher ℓ A` and `cmacToPrfConflictDistinguisher ℓ A` (without `IsOraclePPT`
  or `ComputableInPolyTime ℓ`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Version 0.6,
  Section 6.7 (Definition 6.6 and Theorem 6.9, pp. 236-238) and Section 6.10 (pp. 241-243).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF
open scoped NNReal

private theorem two_mul_cbcCollision_eq (n q l : ℕ) :
    (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) +
      (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) =
      (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / 2 ^ n := by
  apply NNReal.eq
  push_cast
  field_simp
  ring

/-! ### Explicit black-box CMAC-to-PRF reductions -/

/-- Explicit `family`-independent black-box PRF reduction for independent-mask CMAC, composing
`cbcMacToPrfDistinguisher (fun i => ℓ i + 1)` with `PRF.guardedReduction`. -/
@[expose] noncomputable def cmacToPrfDistinguisher (ℓ : ℕ → ℕ) (A : OracleDistinguisher) :
    OracleDistinguisher :=
  cbcMacToPrfDistinguisher (fun i => ℓ i + 1)
    (guardedReduction (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ)
      cmacRpfWord id A)

/-- Explicit `family`-independent black-box PRF conflict reduction for independent-mask CMAC,
composing `cbcMacToPrfDistinguisher (fun i => ℓ i + 1)` with
`PRF.guardedConflictDistinguisher`. -/
@[expose] noncomputable def cmacToPrfConflictDistinguisher (ℓ : ℕ → ℕ) (A : OracleDistinguisher) :
    OracleDistinguisher :=
  cbcMacToPrfDistinguisher (fun i => ℓ i + 1)
    (guardedConflictDistinguisher (fun n => BitString.sampleList (n + n))
      (boundedBitWordValid id ℓ) cmacRpfWord id A)

/-- Standalone black-box query bound: `cmacToPrfDistinguisher ℓ A` makes at most `q * (ℓ n + 1)`
external PRF queries whenever `A n aux` makes at most `q` queries (no `IsOraclePPT` or
`ComputableInPolyTime ℓ` hypothesis required). -/
theorem isQueryBounded_cmacToPrfDistinguisher (ℓ : ℕ → ℕ) (A : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hq : (A n aux).IsQueryBounded q) :
    (cmacToPrfDistinguisher ℓ A n aux).IsQueryBounded (q * (ℓ n + 1)) :=
  isQueryBounded_cbcMacToPrfDistinguisher (fun i => ℓ i + 1) _
    (isQueryBounded_guardedReduction _ _ _ _ A hq)

/-- Standalone black-box query bound: `cmacToPrfConflictDistinguisher ℓ A` makes at most
`q * (ℓ n + 1)` external PRF queries whenever `A n aux` makes at most `q` queries (no
`IsOraclePPT` or `ComputableInPolyTime ℓ` hypothesis required). -/
theorem isQueryBounded_cmacToPrfConflictDistinguisher (ℓ : ℕ → ℕ) (A : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hq : (A n aux).IsQueryBounded q) :
    (cmacToPrfConflictDistinguisher ℓ A n aux).IsQueryBounded (q * (ℓ n + 1)) :=
  isQueryBounded_cbcMacToPrfDistinguisher (fun i => ℓ i + 1) _
    (isQueryBounded_guardedConflictDistinguisher _ _ _ _ A hq)

/-- Asymptotic uniform strict `IsOraclePPT encBool` certificate for `cmacToPrfDistinguisher ℓ A`
when `ℓ` is unary polynomial-time and `A` is uniform strict oracle-PPT. This is an asymptotic
witness only and carries no concrete finite-`n` running-time or description-size bound
(`#4088`, `#5285`). -/
theorem isOraclePPT_cmacToPrfDistinguisher {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    IsOraclePPT encBool (cmacToPrfDistinguisher ℓ A) :=
  isOraclePPT_cbcMacToPrfDistinguisher (by realize_ppt)
    (isOraclePPT_guardedReduction (by realize_ppt) (by realize_ppt [boundedBitWordValid])
      computableInPolyTime_cmacRpfWord (by realize_ppt) hA)

/-- Asymptotic uniform strict `IsOraclePPT encBool` certificate for
`cmacToPrfConflictDistinguisher ℓ A` when `ℓ` is unary polynomial-time and `A` is uniform strict
oracle-PPT. This is an asymptotic witness only and carries no concrete finite-`n` running-time or
description-size bound (`#4088`, `#5285`). -/
theorem isOraclePPT_cmacToPrfConflictDistinguisher {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    IsOraclePPT encBool (cmacToPrfConflictDistinguisher ℓ A) :=
  isOraclePPT_cbcMacToPrfDistinguisher (by realize_ppt)
    (isOraclePPT_guardedConflictDistinguisher (by realize_ppt)
      (by realize_ppt [boundedBitWordValid]) computableInPolyTime_cmacRpfWord (by realize_ppt) hA)

/-- Explicit black-box concrete PRF advantage inequality for independent-mask CMAC, a step toward
the analysis of CMAC in [BonehShoup2023], Section 6.10, tracked in #5801. Charges the bound
directly to `cmacToPrfDistinguisher ℓ A` and `cmacToPrfConflictDistinguisher ℓ A` with finite
birthday plus mask-collision loss `q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + q.choose 2 / 2 ^ n` for every
`q`-query distinguisher `A` (including non-uniform distinguishers, with no `IsOraclePPT` or
`ComputableInPolyTime ℓ` hypotheses). Query-count bounds are given separately by
`isQueryBounded_cmacToPrfDistinguisher` and `isQueryBounded_cmacToPrfConflictDistinguisher`, and
asymptotic uniform strict `IsOraclePPT` certificates by `isOraclePPT_cmacToPrfDistinguisher` and
`isOraclePPT_cmacToPrfConflictDistinguisher` (no concrete finite-`n` time or description-size
certificate; `#4088`, `#5285`). -/
theorem advantage_cmacIndependentMasks_le
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (A : OracleDistinguisher) {n q : ℕ}
    (hq : (A n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
          (cbcMacFamily family) A n))
        (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
      Game.advantage (ProbComp.eval (prfRealGame id family (cmacToPrfDistinguisher ℓ A) n))
          (ProbComp.eval (prfIdealGame id id (cmacToPrfDistinguisher ℓ A) n)) +
        Game.advantage
          (ProbComp.eval (prfRealGame id family (cmacToPrfConflictDistinguisher ℓ A) n))
          (ProbComp.eval (prfIdealGame id id (cmacToPrfConflictDistinguisher ℓ A) n)) +
        (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n := by
  let B₀ := guardedReduction (fun m => BitString.sampleList (m + m)) (boundedBitWordValid id ℓ)
    cmacRpfWord id A
  let C₀ := guardedConflictDistinguisher (fun m => BitString.sampleList (m + m))
    (boundedBitWordValid id ℓ) cmacRpfWord id A
  have hadv := advantage_randomizedPrecomposition_le
    (seed := fun m => BitString.sampleList (m + m)) (valid := boundedBitWordValid id ℓ)
    (targetValid := nonemptyBlockWordValid id (fun i => ℓ i + 1)) (encode := cmacRpfWord)
    (outLen := id) (F := cbcMacFamily family) (((2 : ℝ≥0) ^ n)⁻¹)
    (isRandPrefixFreeEncoding_cmacRpfWord (blockWidth := id) ℓ n)
    (fun key _ msg hmsg => nonemptyBlockWordValid_cmacRpfWord key msg hmsg)
    (fun k msg hk hv => by
      simpa only [hk, id_eq] using
        (length_cbcMacFamily hlen k msg (nonemptyBlockWordValid_spec.mp (hk ▸ hv)).2.1).le)
    hq
  rw [← div_eq_mul_inv] at hadv
  have hB := advantage_cbcMac_le hlen (fun i => ℓ i + 1) B₀
    (isQueryBounded_guardedReduction _ _ _ _ A hq)
    (isPrefixFreeOn_guardedReduction _ _ _ _ A
      (nonemptyBlockWordValid id (fun i => ℓ i + 1)) id n)
  have hC := advantage_cbcMac_le hlen (fun i => ℓ i + 1) C₀
    (isQueryBounded_guardedConflictDistinguisher _ _ _ _ A hq)
    (isPrefixFreeOn_guardedConflictDistinguisher _ _ _ _ A
      (nonemptyBlockWordValid id (fun i => ℓ i + 1)) id n)
  simp only [Nat.cast_add, Nat.cast_one] at hB hC
  refine hadv.trans ((add_le_add (add_le_add hB hC) le_rfl).trans_eq ?_)
  rw [add_add_add_comm, two_mul_cbcCollision_eq]
  rfl

end Cslib.Crypto
