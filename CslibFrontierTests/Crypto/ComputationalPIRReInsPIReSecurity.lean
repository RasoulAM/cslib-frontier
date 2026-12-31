/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime

/-!
# Non-Vacuity Witnesses for ReInsPIRe (`t = 1`) and vReinsPIRe Security

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security` and
`ReInsPIRe.VerifiableSecurity`:

1. **Growing-dimension `ReInsPIReFamily` witnesses**
   (`witness_growingFamily_isPolyTime_and_validMargin`,
   `witness_growingUnifFamily_isPolyTime_and_validMargin`): instantiates `ReInsPIReFamily` with
   growing ring dimension `d κ = 2 ^ Nat.clog 2 (κ + 4) = Θ(κ)`, odd prime modulus
   `q κ = bertrandPrime (d κ ^ 8) ∈ (d κ ^ 8, 2 * d κ ^ 8]`, `p = 2`, `bDec = 1`,
   `ℓ κ = Nat.clog 2 (q κ)`, and growing CBD parameters `ηKsk = ηE = d` for both short CBD secrets
   (`ηS = some d`, lossy `qA = d ^ 6`, `qB = d ^ 5`) and uniform secrets (`ηS = none`, lossless
   `qA = q`, lossy `qB = d ^ 5`), proving `IsPolyTime` and `ValidMargin 3 2`.
2. **Finite-parameter correctness/margin/API witnesses and negative boundary checks**:
   - `witnessFamily` (`d = 4, q = 65537, p = 2, bDec = 6, ℓ = 3, qA = 4096, qB = 1024,
     ηS = some 1, ηKsk = 1, ηE = 1`) and `unifWitnessFamily` (`ηS = none, qA = 65537, qB = 1024`,
     concrete noise budget `36430 < 65537`) check finite-parameter `IsPolyTime`, `ValidMargin 3 2`,
     and external defining equations only; they do not instantiate asymptotic hardness.
   - `not_validMargin_unif_lossy_qA`: flipping `witnessFamily` to `ηS = none` with lossy
     `qA = 4096 < 65537` violates `ValidMargin 3 2` (budget `4230734 > 65537`).
   - `not_isPolyTime_and_not_validMargin_doubleExp_qA`: setting `qA κ = 2 * q κ + 2 ^ (2 ^ κ)`
     violates both `ValidMargin 3 2` (`qA ≤ q`) and `IsPolyTime` (`qA_poly`), and degenerate
     `qA = 1` / `qB = 1` violate `ValidMargin 3 2`.
   - `not_decisionModuleLWEWith_witnessFamily`: proves that `DecisionModuleLWEWith` fails
     unconditionally on constant-dimension `witnessFamily` (advantage at least `1 - 243 / 65537`).
3. **External defining-equation & typed headline-specialization checks**: exercises
   `reinspirePartitionedCPIR_proto`, `reinspireSingleServerCPIR_answer_encode`,
   `reinspireSingleServerCPIR_reconstruct_encode`, and specializes all three
   `_of_automorphCircularSecure` security theorems on `growingFamily` and `growingUnifFamily`
   without `import all`.
4. **Non-degenerate `vReinsPIReCheatGame` witness (`witness_vReinsPIRe_cheatGame_p2_tight`)**:
   evaluates `vReinsPIReVerify` inside `vReinsPIReCheatGame` (`p = 2, κ = 1`, `yBad2 ≠ D2 0`)
   across all `(M, γ)` and attains exact cheating probability `1 / 2 < 1`.
5. **Fail-closed canonical wire regression checks**
   (`witness_reinspireSingleServerCPIR_failClosed`): verifies that
   `reinspireSingleServerCPIR.answer` rejects empty query words (`[]`) to `[]` and that
   `reinspireSingleServerCPIR.reconstruct` rejects empty/non-canonical state words and
   empty/trailing-bit download words to `0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRReInsPIReSecurity

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Probability Turing.MultiTapeTM Encoding
open scoped NNReal ENNReal

/-! ### Growing-Dimension `ReInsPIReFamily` Witnesses -/

private def growingDim (κ : ℕ) : ℕ := 2 ^ Nat.clog 2 (κ + 4)

private def growingMod (κ : ℕ) : ℕ := bertrandPrime (growingDim κ ^ 8)

/-- Growing-dimension `ReInsPIReFamily` with CBD secrets (`d κ = Θ(κ)`, prime
`q κ ∈ (d κ ^ 8, 2 * d κ ^ 8]`, `bDec = 1`, `ℓ κ = Nat.clog 2 (q κ)`, lossy `qA = d ^ 6` and
`qB = d ^ 5`, and growing CBD noise `ηS = ηKsk = ηE = d`). -/
private def growingFamily : ReInsPIReFamily where
  m := fun κ => Nat.clog 2 (κ + 4)
  q := growingMod
  p := 2
  bDec := fun _ => 1
  ℓ := fun κ => Nat.clog 2 (growingMod κ)
  qA := fun κ => growingDim κ ^ 6
  qB := fun κ => growingDim κ ^ 5
  ηS := some growingDim
  ηKsk := growingDim
  ηE := growingDim

/-- Growing-dimension uniform-secret `ReInsPIReFamily` (`ηS = none`, lossless `qA = q`, lossy
`qB = d ^ 5`, sharing `m, q, p, bDec, ℓ, ηKsk, ηE` with `growingFamily`). -/
private def growingUnifFamily : ReInsPIReFamily where
  m := fun κ => Nat.clog 2 (κ + 4)
  q := growingMod
  p := 2
  bDec := fun _ => 1
  ℓ := fun κ => Nat.clog 2 (growingMod κ)
  qA := growingMod
  qB := fun κ => growingDim κ ^ 5
  ηS := none
  ηKsk := growingDim
  ηE := growingDim

private theorem growingDim_bounds (κ : ℕ) :
    2 ≤ Nat.clog 2 (κ + 4) ∧ κ + 4 ≤ growingDim κ ∧ growingDim κ < 2 * (κ + 4) ∧
      4 ≤ growingDim κ := by
  have hm : 2 ≤ Nat.clog 2 (κ + 4) := by
    calc 2 = Nat.clog 2 (2 ^ 2) := (Nat.clog_pow 2 2 (by decide)).symm
      _ ≤ Nat.clog 2 (κ + 4) := Nat.clog_mono_right 2 (by omega)
  have hlo : κ + 4 ≤ growingDim κ := Nat.le_pow_clog (by decide) (κ + 4)
  have hlt_prev : 2 ^ (Nat.clog 2 (κ + 4) - 1) < κ + 4 :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have hhi : growingDim κ < 2 * (κ + 4) := by
    dsimp only [growingDim]
    rw [show Nat.clog 2 (κ + 4) = (Nat.clog 2 (κ + 4) - 1) + 1 by omega, pow_succ']
    omega
  exact ⟨hm, hlo, hhi, by omega⟩

private theorem growing_common_polyTime :
    ComputableInPolyTime growingDim encUnary encUnary ∧
      ComputableInPolyTime growingMod encUnary encNat ∧
      ComputableInPolyTime (fun κ => Nat.clog 2 (growingMod κ)) encUnary encUnary ∧
      ComputableInPolyTime (fun κ => growingDim κ ^ 6) encUnary encNat ∧
      ComputableInPolyTime (fun κ => growingDim κ ^ 5) encUnary encNat := by
  have hd : ComputableInPolyTime growingDim encUnary encUnary :=
    ComputableInPolyTime.unary_pow_clog_const
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 4)) 2 2
  have hq_u : ComputableInPolyTime growingMod encUnary encUnary :=
    ComputableInPolyTime.unary_bertrandPrime ((ComputableInPolyTime.unary_pow 8).comp hd)
  exact ⟨hd, ComputableInPolyTime.unary_to_binary.comp hq_u,
    (ComputableInPolyTime.unary_clog_const 2).comp hq_u,
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.unary_pow 6).comp hd),
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.unary_pow 5).comp hd)⟩

private theorem growing_margin_core (κ : ℕ) :
    1 ≤ Nat.clog 2 (κ + 4) ∧ Odd (growingMod κ) ∧
      growingMod κ ≤ 2 ^ (Nat.clog 2 (growingMod κ) * 1) ∧ 0 < growingMod κ ∧
      InspiRING.packNoiseBound (Nat.clog 2 (κ + 4)) 1
          (Nat.clog 2 (growingMod κ)) (growingDim κ) ≤ 4 * growingDim κ ^ 5 ∧
      asymModSwitchCoordErr (growingMod κ) (growingDim κ ^ 5) ≤ growingDim κ ^ 3 ∧
      asymModSwitchCoordErr (growingMod κ) (growingDim κ ^ 6) ≤ growingDim κ ^ 2 ∧
      2 * 2 * (3 * (2 - 1) * growingDim κ + 4 * growingDim κ ^ 5 +
        (growingDim κ ^ 3 + growingDim κ ^ 4)) + 2 * (2 - 1) * (growingMod κ % 2) <
        growingMod κ := by
  set m := Nat.clog 2 (κ + 4)
  set d := growingDim κ
  set q := growingMod κ
  obtain ⟨hm2, _, _, hd4⟩ := growingDim_bounds κ
  obtain ⟨hq_pr, hq_gt, hq_le⟩ := bertrandPrime_spec (B := d ^ 8) (by positivity)
  have hq_pr' : q.Prime := hq_pr
  have hq_gt' : d ^ 8 < q := hq_gt
  have hq_le' : q ≤ 2 * d ^ 8 := hq_le
  have hq_odd : Odd q := hq_pr'.odd_of_ne_two <| by
    have : 4 ^ 8 ≤ d ^ 8 := Nat.pow_le_pow_left hd4 8
    omega
  have hq_decomp : q ≤ 2 ^ (Nat.clog 2 q * 1) := by
    simpa only [mul_one] using Nat.le_pow_clog (by decide) q
  have hℓ_le : Nat.clog 2 q ≤ 4 * d + 1 := by
    have hpow : 2 * d ^ 8 = 2 ^ (8 * m + 1) := by
      dsimp only [d, growingDim]
      rw [← pow_mul, mul_comm m 8, pow_succ']
    have hclog : Nat.clog 2 q ≤ 8 * m + 1 := Nat.clog_le_of_le_pow (hq_le'.trans_eq hpow)
    have h2m : ∀ n, 2 ≤ n → 2 * n ≤ 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        rw [pow_succ]
        omega
    have hmd : 2 * m ≤ d := h2m m hm2
    omega
  have hpk : InspiRING.packNoiseBound m 1 (Nat.clog 2 q) d ≤ 4 * d ^ 5 := by
    dsimp only [InspiRING.packNoiseBound]
    have hdm : 2 ^ m = d := rfl
    rw [hdm, show 2 ^ 1 - 1 = 1 by decide, mul_one]
    have hsub : (d - 1) * Nat.clog 2 q ≤ 4 * d ^ 2 := by
      calc (d - 1) * Nat.clog 2 q ≤ (d - 1) * (4 * d + 1) := Nat.mul_le_mul_left _ hℓ_le
        _ ≤ 4 * d ^ 2 := by zify [show 1 ≤ d by omega]; nlinarith
    calc d * (d - 1) * Nat.clog 2 q * d * d = (d - 1) * Nat.clog 2 q * d ^ 3 := by ring
      _ ≤ 4 * d ^ 2 * d ^ 3 := Nat.mul_le_mul_right _ hsub
      _ = 4 * d ^ 5 := by ring
  have herr (k c : ℕ) (hk : d ^ 8 = d ^ c * d ^ k) :
      asymModSwitchCoordErr q (d ^ k) ≤ d ^ c := by
    unfold asymModSwitchCoordErr
    split_ifs
    · exact Nat.zero_le _
    · refine Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_)
      have hpos : 0 < d ^ k := by positivity
      calc q + d ^ k ≤ 2 * d ^ 8 + d ^ k := Nat.add_le_add_right hq_le' _
        _ < 2 * d ^ k * (d ^ c + 1) := by nlinarith [hk]
  have hmargin : 2 * 2 * (3 * (2 - 1) * d + 4 * d ^ 5 + (d ^ 3 + d ^ 4)) +
      2 * (2 - 1) * (q % 2) < q := by
    have hd1 : d ≤ d ^ 5 := Nat.le_self_pow (by decide) d
    have hd3 : d ^ 3 ≤ d ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hd4' : d ^ 4 ≤ d ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hd5_pos : 1 ≤ d ^ 5 := Nat.one_le_pow 5 d (by omega)
    have h64 : 64 * d ^ 5 ≤ d ^ 8 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd4 3)).trans_eq (by ring)
    omega
  exact ⟨by omega, hq_odd, hq_decomp, hq_pr'.pos, hpk,
    herr 5 3 (by ring), herr 6 2 (by ring), hmargin⟩

private instance instNeZeroGrowingMod (κ : ℕ) : NeZero (growingMod κ) :=
  ⟨(growing_margin_core κ).2.2.2.1.ne'⟩

private instance instNeZeroGrowingFamily (κ : ℕ) : NeZero (growingFamily.q κ) :=
  instNeZeroGrowingMod κ

private instance instNeZeroGrowingUnifFamily (κ : ℕ) : NeZero (growingUnifFamily.q κ) :=
  instNeZeroGrowingMod κ

/-- Non-vacuity witness for growing-dimension `growingFamily`: proves `IsPolyTime`,
`ValidMargin 3 2`, and `κ + 4 ≤ d κ < 2 * (κ + 4)` for every `κ : ℕ`. -/
theorem witness_growingFamily_isPolyTime_and_validMargin :
    growingFamily.IsPolyTime ∧ growingFamily.ValidMargin 3 2 ∧
      ∀ κ, κ + 4 ≤ growingFamily.d κ ∧ growingFamily.d κ < 2 * (κ + 4) := by
  obtain ⟨hd, hq, hℓ, hqA, hqB⟩ := growing_common_polyTime
  refine ⟨⟨hd, hq, .const 1, hℓ, hqA, hqB, hd, hd, fun _ hη => Option.some.inj hη ▸ hd⟩,
    fun κ => ?_, fun κ => ⟨(growingDim_bounds κ).2.1, (growingDim_bounds κ).2.2.1⟩⟩
  obtain ⟨hm1, hq_odd, hq_decomp, hq_pos, hpk, herr5, herr6, hmargin⟩ := growing_margin_core κ
  have hd4 : 4 ≤ growingDim κ := (growingDim_bounds κ).2.2.2
  have hq_gt : growingDim κ ^ 8 < growingMod κ :=
    (bertrandPrime_spec (B := growingDim κ ^ 8) (by positivity)).2.1
  have hd6_gt1 : 1 < growingDim κ ^ 6 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hd4 6)
  have hd5_gt1 : 1 < growingDim κ ^ 5 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hd4 5)
  have hd6_le : growingDim κ ^ 6 ≤ growingMod κ :=
    (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 8)).trans hq_gt.le
  have hd5_le : growingDim κ ^ 5 ≤ growingMod κ :=
    (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 8)).trans hq_gt.le
  refine ⟨⟨hm1, hq_odd, by dsimp [growingFamily]; decide, hq_decomp,
    hd6_gt1, hd6_le, hd5_gt1, hd5_le, lt_of_lt_of_le hd6_gt1 hd6_le, le_rfl⟩, ?_⟩
  dsimp only [growingFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d]
  change 2 * 2 * (3 * (2 - 1) * growingDim κ +
    InspiRING.packNoiseBound (Nat.clog 2 (κ + 4)) 1 (Nat.clog 2 (growingMod κ)) (growingDim κ) +
    asymModSwitchNoiseBound (growingMod κ) (growingDim κ ^ 6) (growingDim κ ^ 5)
      (growingDim κ) (growingDim κ)) + 2 * (2 - 1) * (growingMod κ % 2) < growingMod κ
  have hms : asymModSwitchNoiseBound (growingMod κ) (growingDim κ ^ 6) (growingDim κ ^ 5)
      (growingDim κ) (growingDim κ) ≤ growingDim κ ^ 3 + growingDim κ ^ 4 := by
    unfold asymModSwitchNoiseBound
    have hmul : growingDim κ * asymModSwitchCoordErr (growingMod κ) (growingDim κ ^ 6) *
        growingDim κ ≤ growingDim κ ^ 4 := by
      calc growingDim κ * asymModSwitchCoordErr (growingMod κ) (growingDim κ ^ 6) * growingDim κ
          ≤ growingDim κ * growingDim κ ^ 2 * growingDim κ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ herr6)
        _ = growingDim κ ^ 4 := by ring
    exact Nat.add_le_add herr5 hmul
  omega

/-- Non-vacuity witness for growing-dimension uniform-secret `growingUnifFamily`: proves
`ηS = none`, `IsPolyTime`, `ValidMargin 3 2`, and `κ + 4 ≤ d κ < 2 * (κ + 4)` for all `κ : ℕ`. -/
theorem witness_growingUnifFamily_isPolyTime_and_validMargin :
    growingUnifFamily.ηS = none ∧ growingUnifFamily.IsPolyTime ∧
      growingUnifFamily.ValidMargin 3 2 ∧
      ∀ κ, κ + 4 ≤ growingUnifFamily.d κ ∧ growingUnifFamily.d κ < 2 * (κ + 4) := by
  obtain ⟨hd, hq, hℓ, _, hqB⟩ := growing_common_polyTime
  refine ⟨rfl, ⟨hd, hq, .const 1, hℓ, hq, hqB, hd, hd, fun _ h => by cases h⟩, fun κ => ?_,
    fun κ => ⟨(growingDim_bounds κ).2.1, (growingDim_bounds κ).2.2.1⟩⟩
  obtain ⟨hm1, hq_odd, hq_decomp, hq_pos, hpk, herr5, _, hmargin⟩ := growing_margin_core κ
  have hd4 : 4 ≤ growingDim κ := (growingDim_bounds κ).2.2.2
  have hq_gt : growingDim κ ^ 8 < growingMod κ :=
    (bertrandPrime_spec (B := growingDim κ ^ 8) (by positivity)).2.1
  have hd5_gt1 : 1 < growingDim κ ^ 5 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hd4 5)
  have hd5_le : growingDim κ ^ 5 ≤ growingMod κ :=
    (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 8)).trans hq_gt.le
  have hq_gt1 : 1 < growingMod κ := lt_of_lt_of_le hd5_gt1 hd5_le
  refine ⟨⟨hm1, hq_odd, by dsimp [growingUnifFamily]; decide, hq_decomp,
    hq_gt1, le_rfl, hd5_gt1, hd5_le, hq_gt1, le_rfl⟩, ?_⟩
  dsimp only [growingUnifFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d]
  change 2 * 2 * (3 * (2 - 1) * growingDim κ +
    InspiRING.packNoiseBound (Nat.clog 2 (κ + 4)) 1 (Nat.clog 2 (growingMod κ)) (growingDim κ) +
    asymModSwitchNoiseBound (growingMod κ) (growingMod κ) (growingDim κ ^ 5)
      (growingDim κ) (growingMod κ / 2)) + 2 * (2 - 1) * (growingMod κ % 2) < growingMod κ
  have hms : asymModSwitchNoiseBound (growingMod κ) (growingMod κ) (growingDim κ ^ 5)
      (growingDim κ) (growingMod κ / 2) ≤ growingDim κ ^ 3 := by
    simp only [asymModSwitchNoiseBound, asymModSwitchCoordErr, ↓reduceIte, mul_zero, zero_mul,
      add_zero]
    exact herr5
  omega

/-! ### Finite-Parameter Correctness/Margin Witnesses & Negative Boundary Checks -/

/-- Finite-parameter `ReInsPIReFamily` (`d = 4, q = 65537, p = 2, B_s = B_ksk = B_e = 1`) used
strictly for concrete correctness/margin/module-API checks. Because every parameter is constant
in `κ`, `DecisionModuleLWEWith` fails on this family (`not_decisionModuleLWEWith_witnessFamily`). -/
private def witnessFamily : ReInsPIReFamily where
  m := fun _ => 2
  q := fun _ => 65537
  p := 2
  bDec := fun _ => 6
  ℓ := fun _ => 3
  qA := fun _ => 4096
  qB := fun _ => 1024
  ηS := some (fun _ => 1)
  ηKsk := fun _ => 1
  ηE := fun _ => 1

/-- Finite-parameter margin and `IsPolyTime` witness for `witnessFamily` (concrete budget
`36558 < 65537`). This checks only the non-cryptographic premises; `DecisionModuleLWEWith` does
not hold on constant-parameter `witnessFamily`. -/
theorem witness_reinspireFamily_isPolyTime_and_validMargin :
    witnessFamily.IsPolyTime ∧ witnessFamily.ValidMargin 3 2 := by
  have hms : asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  refine ⟨⟨?_, .const 65537, .const 6, .const 3, .const 4096, .const 1024, .const 1, .const 1, ?_⟩,
    fun _ => ?_⟩
  · change ComputableInPolyTime (fun _ : ℕ => 4) encUnary encUnary
    exact .const 4
  · rintro η hη
    injection hη with hη_eq
    subst hη_eq
    exact .const 1
  · refine ⟨⟨by norm_num [witnessFamily], ⟨32768, rfl⟩, by norm_num [witnessFamily],
      by norm_num [witnessFamily], by norm_num [witnessFamily], by norm_num [witnessFamily],
      by norm_num [witnessFamily], by norm_num [witnessFamily], by norm_num [witnessFamily],
      by norm_num [witnessFamily]⟩, ?_⟩
    dsimp only [witnessFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d]
    norm_num [hms, hpk]

/-- Finite-parameter uniform-secret `ReInsPIReFamily` (`ηS = none`, lossless `qA = q = 65537`,
lossy `qB = 1024`, concrete budget `36430 < 65537`). Checks only the non-cryptographic premises;
`DecisionModuleLWE` does not hold on a constant-dimension family. -/
private def unifWitnessFamily : ReInsPIReFamily :=
  { witnessFamily with qA := fun _ => 65537, ηS := none }

/-- Finite-parameter witness that `unifWitnessFamily` satisfies `ηS = none`, `IsPolyTime`, and
`ValidMargin 3 2` jointly for all `κ : ℕ` (concrete noise budget `36430 < 65537`). -/
theorem witness_unifWitnessFamily_isPolyTime_and_validMargin :
    unifWitnessFamily.ηS = none ∧ unifWitnessFamily.IsPolyTime ∧
      unifWitnessFamily.ValidMargin 3 2 := by
  have hms : asymModSwitchNoiseBound 65537 65537 1024 4 32768 = 32 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  refine ⟨rfl, ⟨?_, .const 65537, .const 6, .const 3, .const 65537, .const 1024, .const 1, .const 1,
    fun _ h => by cases h⟩, fun _ => ?_⟩
  · change ComputableInPolyTime (fun _ : ℕ => 4) encUnary encUnary
    exact .const 4
  · refine ⟨⟨by norm_num [unifWitnessFamily, witnessFamily], ⟨32768, rfl⟩,
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily],
      by norm_num [unifWitnessFamily, witnessFamily]⟩, ?_⟩
    dsimp only [unifWitnessFamily, witnessFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d]
    norm_num [hms, hpk]

/-- Negative boundary check: flipping `witnessFamily` to uniform secrets (`ηS = none`) while
retaining lossy mask compression `qA = 4096 < 65537` violates `ValidMargin 3 2` (noise budget
`4230734 > 65537`), showing that `qA = q` is required when `ηS = none`. -/
theorem not_validMargin_unif_lossy_qA :
    ¬ ({ witnessFamily with ηS := none } : ReInsPIReFamily).ValidMargin 3 2 := by
  intro hval
  have h0 := (hval 0).2
  have hms : asymModSwitchNoiseBound 65537 4096 1024 4 32768 = 1048608 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  dsimp only [witnessFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d] at h0
  norm_num [hms, hpk] at h0

private theorem lt_two_pow_bits_length (n : ℕ) : n < 2 ^ n.bits.length := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩
      decide
    · have hne : n = 0 → b = true := fun hn => by cases b <;> simp_all
      rw [Nat.bits_append_bit _ _ hne, List.length_cons, pow_succ', Nat.bit_val]
      cases b <;> simp <;> omega

private theorem not_doubleExp_isPolyTime (f : ℕ → ℕ) (hge : ∀ κ, 2 ^ (2 ^ κ) ≤ f κ) :
    ¬ ComputableInPolyTime f encUnary encNat := by
  intro hpoly
  obtain ⟨c, d, hbd⟩ := hpoly.polyBounded_length.exists_le
  have hle_exp : ∀ κ, 2 ^ κ ≤ c * (κ + 1) ^ d := fun κ => by
    have h1 := hbd κ
    have h2 : 2 ^ (2 ^ κ) < 2 ^ (f κ).bits.length :=
      lt_of_le_of_lt (hge κ) (lt_two_pow_bits_length (f κ))
    have h3 : 2 ^ κ < (f κ).bits.length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    have hlen : (encNat (f κ)).length = (f κ).bits.length := rfl
    have hun : (encUnary κ).length = κ := List.length_replicate
    rw [hlen, hun] at h1
    omega
  have hgeom : Negligible (fun κ => ((1 / 2 : ℝ≥0) ^ κ)) := negligible_geometric (by norm_num)
  have hpb : PolynomiallyBounded (fun κ => c * (κ + 1) ^ d + 1) :=
    polynomiallyBounded_iff_le.mpr ⟨c + 1, d, fun κ => by
      have : 1 ≤ (κ + 1) ^ d := Nat.one_le_pow d (κ + 1) (Nat.succ_pos κ)
      nlinarith⟩
  obtain ⟨κ, hκ⟩ := (hgeom.eventually_le_inv_polynomial hpb fun _ => Nat.succ_pos _).exists
  have hpos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hpos2 : (0 : ℝ) < ((c * (κ + 1) ^ d + 1 : ℕ) : ℝ) := by positivity
  rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div_pow,
    one_div_le_one_div hpos hpos2] at hκ
  have hlt : c * (κ + 1) ^ d < 2 ^ κ := by
    have hreal : ((c * (κ + 1) ^ d : ℕ) : ℝ) < (2 : ℝ) ^ κ := by
      push_cast at hκ ⊢
      linarith
    exact_mod_cast hreal
  exact absurd (hle_exp κ) (not_le.mpr hlt)

private theorem validMargin_qALeQ {F : ReInsPIReFamily} {N W : ℕ}
    (hv : F.ValidMargin N W) (κ : ℕ) : F.qA κ ≤ F.q κ :=
  (hv κ).1.qALeQ

/-- Pathological family with double-exponential `qA κ = 2 * q κ + 2 ^ (2 ^ κ)` exceeding `q κ`. -/
private def doubleExpQAFamily : ReInsPIReFamily :=
  { growingUnifFamily with qA := fun κ => growingMod κ * 2 + 2 ^ (2 ^ κ) }

/-- Negative boundary checks for response moduli `qA, qB`:
1. Double-exponential `qA κ = 2 * q κ + 2 ^ (2 ^ κ)` violates both `ValidMargin 3 2` (`qA ≤ q`)
   and `IsPolyTime` (`qA_poly`, whose encoded binary output length must be polynomially bounded).
2. Degenerate `qA = 1` and `qB = 1` violate `ValidMargin 3 2`. -/
theorem not_isPolyTime_and_not_validMargin_doubleExp_qA :
    ¬ doubleExpQAFamily.ValidMargin 3 2 ∧ ¬ doubleExpQAFamily.IsPolyTime ∧
    ¬ ({ witnessFamily with qA := fun _ => 1 } : ReInsPIReFamily).ValidMargin 3 2 ∧
    ¬ ({ witnessFamily with qB := fun _ => 1 } : ReInsPIReFamily).ValidMargin 3 2 := by
  refine ⟨fun hv => ?_, fun hp => ?_, fun hv => ?_, fun hv => ?_⟩
  · have hle : ∀ κ : ℕ, ¬ doubleExpQAFamily.qA κ ≤ doubleExpQAFamily.q κ := fun κ => by
      dsimp only [doubleExpQAFamily, growingUnifFamily]
      have : 0 < 2 ^ (2 ^ κ) := Nat.pos_of_ne_zero (by positivity)
      omega
    exact hle 0 (validMargin_qALeQ hv 0)
  · exact not_doubleExp_isPolyTime doubleExpQAFamily.qA
      (fun κ => Nat.le_add_left _ _) hp.qA_poly
  · have hq := (hv 0).1.qAGtOne
    dsimp [witnessFamily] at hq
    omega
  · have hq := (hv 0).1.qBGtOne
    dsimp [witnessFamily] at hq
    omega

private instance instNeZeroWitnessFamily (κ : ℕ) : NeZero (witnessFamily.q κ) :=
  ⟨by simp [witnessFamily]⟩

private abbrev WitnessPair :=
  Matrix (Fin 3) (Fin 1) (Fin 4 → ZMod 65537) × (Fin 3 → Fin 4 → ZMod 65537)

private def witnessEncPair : WitnessPair ↪ List Bool :=
  ⟨ModuleLWE.encodeSample, ModuleLWE.encodeSample_injective⟩

private def witnessSmallS (s : Fin 4 → Fin 3) : Fin 1 → Fin 4 → ZMod 65537 :=
  fun _ j => ((s j).val : ZMod 65537) - 1

private def witnessAccept (A : Matrix (Fin 3) (Fin 1) (Fin 4 → ZMod 65537))
    (z : ZMod 65537) : Prop :=
  ∃ (s : Fin 4 → Fin 3) (e : Fin 3),
    z = moduleSISMap A (witnessSmallS s) 0 0 + ((e.val : ZMod 65537) - 1)

private def witnessGoodSet (A : Matrix (Fin 3) (Fin 1) (Fin 4 → ZMod 65537)) :
    Finset (ZMod 65537) :=
  Finset.univ.image fun p : (Fin 4 → Fin 3) × Fin 3 =>
    moduleSISMap A (witnessSmallS p.1) 0 0 + (((p.2).val : ZMod 65537) - 1)

open Classical in
private noncomputable def witnessDist :
    ModuleLWE.Distinguisher (fun _ => 3) (fun _ => 1) (fun _ => 4) (fun _ => 65537) :=
  fun _ A b => pure (decide (witnessAccept A (b 0 0)))

private theorem isPPT_witnessDist : witnessDist.IsPPT := by
  classical
  have hsplit : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 3) (fun _ => 1) (fun _ => 4) (fun _ => 65537) =>
        (x.secParam, (x.matrix, x.target)))
      (ModuleLWE.encInput _ _ _ _) (encProd encUnary witnessEncPair) :=
    .of_eq fun x => by simp only [ModuleLWE.encInput_apply, encProd, witnessEncPair]; rfl
  exact (((ComputableInPolyTime.of_finite (encIn := witnessEncPair) (encOut := encBool) fun p :
      WitnessPair => decide (witnessAccept p.1 (p.2 0 0))).comp
      (ComputableInPolyTime.snd encUnary witnessEncPair)).comp hsplit).isPPTOn

private theorem mem_support_cbd1 {z : ZMod 65537}
    (hz : z ∈ (ReInsPIReFamily.cbdZModLaw 65537 1).support) :
    ∃ t : Fin 3, z = (t.val : ZMod 65537) - 1 := by
  simp only [ReInsPIReFamily.cbdZModLaw, PMF.support_map, Set.mem_image,
    ProbComp.mem_support_sampleCenteredBinomial_iff] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by norm_num⟩

private theorem realGame_witnessDist (κ : ℕ) :
    ModuleLWE.realGame (witnessFamily.secretLaw κ) (witnessFamily.queryErrorLaw 3 κ)
      (witnessDist κ) = PMF.pure true := by
  classical
  simp only [ModuleLWE.realGame, PMF.monad_bind_eq_bind]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      congrArg PMF.pure (decide_eq_true ?_)
  have hpi := @Cslib.Probability.PMF.mem_support_pi_iff
  choose sFin hsFin using fun j : Fin 4 => mem_support_cbd1 ((hpi _ _).mp ((hpi _ _).mp hs 0) j)
  obtain ⟨eFin, heFin⟩ := mem_support_cbd1 ((hpi _ _).mp ((hpi _ _).mp he 0) 0)
  have hs_eq : s = witnessSmallS sFin := funext₂ fun i j => by rw [Fin.eq_zero i]; exact hsFin j
  exact ⟨sFin, eFin, show moduleSISMap _ s 0 0 + e 0 0 = _ by rw [hs_eq, heFin]; rfl⟩

/-- Negative cryptographic witness: `DecisionModuleLWEWith` fails unconditionally on the
constant-dimension `witnessFamily` (`N = 3, d = 4, q = 65537, ηS = some 1, ηE = 1`). Checking the
single coordinate `b 0 0` against the `3^4 = 81` ternary secrets and `3` ternary errors accepts
with probability `1` in `realGame` and at most `243 / 65537` in `randomGame`. -/
theorem not_decisionModuleLWEWith_witnessFamily :
    ¬ DecisionModuleLWEWith (fun _ => 3) (fun _ => 1) (fun κ => 2 ^ witnessFamily.m κ)
      witnessFamily.q (fun κ => witnessFamily.secretLaw κ)
      (fun κ => witnessFamily.queryErrorLaw 3 κ) := by
  classical
  intro hlwe
  have hmap : (PMF.uniformOfFintype (Fin 3 → Fin 4 → ZMod 65537)).map (fun b => b 0 0) =
      PMF.uniformOfFintype (ZMod 65537) := by
    rw [show (fun b : Fin 3 → Fin 4 → ZMod 65537 => b 0 0) = (fun r => r 0) ∘ (fun b => b 0)
      from rfl, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_pi_map_eval,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_eval]
  have hinner (A : Matrix (Fin 3) (Fin 1) (Fin 4 → ZMod 65537)) :
      ((PMF.uniformOfFintype (Fin 3 → Fin 4 → ZMod 65537)).bind fun b =>
        PMF.pure (decide (witnessAccept A (b 0 0)))) true ≤ ((243 : ℝ≥0) / 65537 : ℝ≥0) := by
    have hgood : (witnessGoodSet A).card ≤ 243 := Finset.card_image_le.trans (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      norm_num)
    have hbind : ((PMF.uniformOfFintype (Fin 3 → Fin 4 → ZMod 65537)).bind fun b =>
          PMF.pure (decide (witnessAccept A (b 0 0)))) true =
        ((PMF.uniformOfFintype (ZMod 65537)).bind fun z =>
          PMF.pure (decide (z ∈ witnessGoodSet A))) true := by
      rw [← hmap, PMF.bind_map]
      refine congrFun (congrArg DFunLike.coe (congrArg (PMF.bind _) (funext fun b =>
        congrArg PMF.pure (decide_eq_decide.mpr ?_)))) true
      simp only [witnessAccept, witnessGoodSet, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.exists, eq_comm]
    rw [hbind, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card, mul_ite, mul_one, mul_zero,
      eq_comm (a := true), decide_eq_true_eq, Finset.sum_ite, add_zero, Finset.sum_const,
      nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← div_eq_mul_inv, Nat.cast_ofNat, ← ENNReal.coe_natCast,
      ← ENNReal.coe_ofNat (n := 65537), ← ENNReal.coe_div (by norm_num : (65537 : ℝ≥0) ≠ 0)]
    exact ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hgood) (by positivity))
  refine not_negligible_const (c := (1 - (243 : ℝ≥0) / 65537))
    (tsub_pos_iff_lt.mpr (by norm_num : (243 : ℝ≥0) / 65537 < 1)).ne'
    (negligible_of_le (hlwe witnessDist isPPT_witnessDist) fun κ => ?_)
  have h1 : Game.succProbability (ModuleLWE.realGame (witnessFamily.secretLaw κ)
      (witnessFamily.queryErrorLaw 3 κ) (witnessDist κ)) = 1 := by
    rw [realGame_witnessDist κ, Game.succProbability]
    simp
  have hrand : Game.succProbability (ModuleLWE.randomGame (witnessDist κ)) ≤
      (243 : ℝ≥0) / 65537 := by
    rw [Game.succProbability]
    refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
    simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, witnessDist,
      ProbComp.eval_pure, PMF.bind_apply]
    calc ∑' A, PMF.uniformOfFintype _ A * _
        ≤ ∑' A, PMF.uniformOfFintype (Matrix (Fin 3) (Fin 1) (Fin 4 → ZMod 65537)) A *
            ((243 : ℝ≥0) / 65537 : ℝ≥0) :=
          tsum_le_tsum fun A => mul_le_mul_of_nonneg_left (hinner A) (by positivity)
      _ = ((243 : ℝ≥0) / 65537 : ℝ≥0) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.advantage, h1, NNReal.nnDist_eq]
  exact le_trans (tsub_le_tsub_left hrand 1) (le_max_left _ _)

/-! ### External Defining-Equation & Typed Security-Theorem Specialization Checks -/

/-- External defining-equation check for `reinspirePartitionedCPIR` and
`reinspireSingleServerCPIR` at `witnessFamily` without `import all`. -/
example {P : ℕ} (N : Fin P → ℕ) (W κ : ℕ) (c : Fin P)
    [NeZero (witnessFamily.q κ)]
    (D : Fin (N c) → Fin W → ZMod witnessFamily.p) (idx : Fin (N c))
    (s : Negacyclic (ZMod (witnessFamily.q κ)) (witnessFamily.d κ))
    (kb : InspiRING.KeyBundle (witnessFamily.d κ) (witnessFamily.q κ) (witnessFamily.ℓ κ))
    (qs : InspiRING.LWEQueries (N c) (witnessFamily.d κ) (witnessFamily.q κ))
    (aWord : List Bool) :
    (reinspirePartitionedCPIR witnessFamily N W).proto c =
        reinspireSingleServerCPIR witnessFamily (N c) W ∧
      (reinspireSingleServerCPIR witnessFamily (N c) W).answer κ D
          (InspiRING.encodeClientView (kb, qs)) =
        encodeReInsPIReDownload (witnessFamily.singleParams (N c) W κ)
          (reinspireAnswer (witnessFamily.singleParams (N c) W κ) (fun _ => D)
            (fun _ => qs.masks) ⟨kb, fun _ => qs.bodies⟩) ∧
      (reinspireSingleServerCPIR witnessFamily (N c) W).reconstruct κ idx
          (encList encNat (polyResidues s.coeffs)) aWord =
        (decodeReInsPIReDownload (witnessFamily.singleParams (N c) W κ) aWord).elim 0 fun ans =>
          reinspireDecode (witnessFamily.singleParams (N c) W κ) s ans
            ⟨0, Nat.zero_lt_one⟩ := by
  exact ⟨reinspirePartitionedCPIR_proto witnessFamily N W c,
    reinspireSingleServerCPIR_answer_encode witnessFamily (N c) W κ D kb qs,
    reinspireSingleServerCPIR_reconstruct_encode witnessFamily (N c) W κ idx s aWord⟩

/-- External typed specialization of `reinspire_isPartitionedCPIR_of_automorphCircularSecure` at
growing-dimension `growingFamily` without `import all`. -/
example {P : ℕ} (N : Fin P → ℕ) (hN : ∀ c, N c = 3)
    (hcirc : ∀ c : Fin P, InspiRING.AutomorphCircularSecure growingFamily.m (fun _ => N c)
      growingFamily.q growingFamily.bDec growingFamily.ℓ
      (fun κ => growingFamily.secretLaw κ) (fun κ => growingFamily.kskErrorLaw κ)
      (fun κ => growingFamily.queryErrorLaw (N c) κ))
    (hlwe : ∀ c : Fin P, DecisionModuleLWEWith (fun _ => N c) (fun _ => 1)
      (fun κ => 2 ^ growingFamily.m κ) growingFamily.q
      (fun κ => growingFamily.secretLaw κ) (fun κ => growingFamily.queryErrorLaw (N c) κ)) :
    let S := reinspirePartitionedCPIR growingFamily N 2
    (∀ κ (D : PartitionedDB P (fun c => Fin (N c)) (Fin 2 → ZMod 2)) idx,
      ProbComp.eval (batchRun S κ D idx) = PMF.pure (fun c => D c (idx c))) ∧
    (∀ c : Fin P, (S.proto c).IsCompPrivate) ∧
    (∀ c i, IsPPTOn encUnary (encProd encBits encBits) (fun κ => (S.proto c).query κ i)) :=
  reinspire_isPartitionedCPIR_of_automorphCircularSecure growingFamily N 2
    witness_growingFamily_isPolyTime_and_validMargin.1
    (fun c => hN c ▸ witness_growingFamily_isPolyTime_and_validMargin.2.1) hcirc hlwe

/-- External typed specialization of
`reinspire_palette_and_palette2_private_with_of_automorphCircularSecure` at growing-dimension
`growingFamily` without `import all`. -/
example {P₁ P₂ : ℕ} (nextIdx : (Fin P₁ → Fin 2 → ZMod 2) → Fin P₂ → Fin 3)
    (hcirc₁ : ∀ _ : Fin P₁, InspiRING.AutomorphCircularSecure growingFamily.m (fun _ => 3)
      growingFamily.q growingFamily.bDec growingFamily.ℓ
      (fun κ => growingFamily.secretLaw κ) (fun κ => growingFamily.kskErrorLaw κ)
      (fun κ => growingFamily.queryErrorLaw 3 κ))
    (hcirc₂ : ∀ _ : Fin P₂, InspiRING.AutomorphCircularSecure growingFamily.m (fun _ => 3)
      growingFamily.q growingFamily.bDec growingFamily.ℓ
      (fun κ => growingFamily.secretLaw κ) (fun κ => growingFamily.kskErrorLaw κ)
      (fun κ => growingFamily.queryErrorLaw 3 κ))
    (hlwe₁ : ∀ _ : Fin P₁, DecisionModuleLWEWith (fun _ => 3) (fun _ => 1)
      (fun κ => 2 ^ growingFamily.m κ) growingFamily.q
      (fun κ => growingFamily.secretLaw κ) (fun κ => growingFamily.queryErrorLaw 3 κ))
    (hlwe₂ : ∀ _ : Fin P₂, DecisionModuleLWEWith (fun _ => 3) (fun _ => 1)
      (fun κ => 2 ^ growingFamily.m κ) growingFamily.q
      (fun κ => growingFamily.secretLaw κ) (fun κ => growingFamily.queryErrorLaw 3 κ)) :
    let S₁ := reinspirePartitionedCPIR growingFamily (fun _ : Fin P₁ => 3) 2
    let S₂ := reinspirePartitionedCPIR growingFamily (fun _ : Fin P₂ => 3) 2
    S₁.toSingleServerCPIR.IsCompPrivate ∧
    (∀ κ (D₁ : PartitionedDB P₁ (fun _ => Fin 3) (Fin 2 → ZMod 2))
      (D₂ : PartitionedDB P₂ (fun _ => Fin 3) (Fin 2 → ZMod 2)) i₁,
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun _ => Fin 3) (Fin 2 → ZMod 2)) i₁ i₁',
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encProd encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encProd encBits encBits))) :=
  reinspire_palette_and_palette2_private_with_of_automorphCircularSecure growingFamily
    (fun _ : Fin P₁ => 3) (fun _ : Fin P₂ => 3) 2 2 nextIdx
    witness_growingFamily_isPolyTime_and_validMargin.1
    (fun _ => witness_growingFamily_isPolyTime_and_validMargin.2.1)
    (fun _ => witness_growingFamily_isPolyTime_and_validMargin.2.1) hcirc₁ hcirc₂ hlwe₁ hlwe₂

/-- External typed specialization of
`reinspire_palette_and_palette2_private_of_automorphCircularSecure` (uniform secret, standard
`DecisionModuleLWE`) at growing-dimension `growingUnifFamily` without `import all`. -/
example {P₁ P₂ : ℕ} (nextIdx : (Fin P₁ → Fin 2 → ZMod 2) → Fin P₂ → Fin 3)
    (hcirc₁ : ∀ _ : Fin P₁, InspiRING.AutomorphCircularSecure growingUnifFamily.m (fun _ => 3)
      growingUnifFamily.q growingUnifFamily.bDec growingUnifFamily.ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ growingUnifFamily.m κ) →
        ZMod (growingUnifFamily.q κ)))
      (fun κ => growingUnifFamily.kskErrorLaw κ)
      (fun κ => growingUnifFamily.queryErrorLaw 3 κ))
    (hcirc₂ : ∀ _ : Fin P₂, InspiRING.AutomorphCircularSecure growingUnifFamily.m (fun _ => 3)
      growingUnifFamily.q growingUnifFamily.bDec growingUnifFamily.ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ growingUnifFamily.m κ) →
        ZMod (growingUnifFamily.q κ)))
      (fun κ => growingUnifFamily.kskErrorLaw κ)
      (fun κ => growingUnifFamily.queryErrorLaw 3 κ))
    (hlwe₁ : ∀ _ : Fin P₁, DecisionModuleLWE (fun _ => 3) (fun _ => 1)
      (fun κ => 2 ^ growingUnifFamily.m κ) growingUnifFamily.q
      (fun κ => growingUnifFamily.queryNoiseLaw κ))
    (hlwe₂ : ∀ _ : Fin P₂, DecisionModuleLWE (fun _ => 3) (fun _ => 1)
      (fun κ => 2 ^ growingUnifFamily.m κ) growingUnifFamily.q
      (fun κ => growingUnifFamily.queryNoiseLaw κ)) :
    let S₁ := reinspirePartitionedCPIR growingUnifFamily (fun _ : Fin P₁ => 3) 2
    let S₂ := reinspirePartitionedCPIR growingUnifFamily (fun _ : Fin P₂ => 3) 2
    S₁.toSingleServerCPIR.IsCompPrivate ∧
    (∀ κ (D₁ : PartitionedDB P₁ (fun _ => Fin 3) (Fin 2 → ZMod 2))
      (D₂ : PartitionedDB P₂ (fun _ => Fin 3) (Fin 2 → ZMod 2)) i₁,
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun _ => Fin 3) (Fin 2 → ZMod 2)) i₁ i₁',
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encProd encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encProd encBits encBits))) :=
  reinspire_palette_and_palette2_private_of_automorphCircularSecure growingUnifFamily
    witness_growingUnifFamily_isPolyTime_and_validMargin.1
    (fun _ : Fin P₁ => 3) (fun _ : Fin P₂ => 3) 2 2 nextIdx
    witness_growingUnifFamily_isPolyTime_and_validMargin.2.1
    (fun _ => witness_growingUnifFamily_isPolyTime_and_validMargin.2.2.1)
    (fun _ => witness_growingUnifFamily_isPolyTime_and_validMargin.2.2.1) hcirc₁ hcirc₂ hlwe₁ hlwe₂

/-! ### Non-Degenerate `vReinsPIReCheatGame` Witness -/

/-- Non-degenerate `vReinsPIReCheatGame` exact cheating-probability witness (`p = 2, κ = 1,
N = 1, W = 1`): when an adversary returns `yBad2 ≠ D2 0`, `vReinsPIReCheatGame` exercises
`vReinsPIReVerify` across all `(M, γ)` and attains exact probability `1 / 2 < 1`. -/
theorem witness_vReinsPIRe_cheatGame_p2_tight :
    let D2 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
    let yBad2 : Fin 1 → ZMod 2 := ![0]
    let zZero : Fin 1 → Fin 1 → ZMod 2 := fun _ => ![0]
    yBad2 ≠ D2 0 ∧
      ((Game.succProbability (vReinsPIReCheatGame D2 0 (fun _ _ => PMF.pure ([] : List Bool))
        (fun _ => PMF.pure (yBad2, zZero))) : ℝ≥0) : ℝ) = 1 / 2 ∧
      ((1 / (2 : ℝ)) ^ 1 : ℝ) < 1 := by
  extract_lets D2 yBad2 zZero
  refine ⟨by decide, ?_, by norm_num⟩
  rw [Game.coe_succProbability]
  have hgame :
      vReinsPIReCheatGame D2 0 (fun _ _ => PMF.pure ([] : List Bool))
          (fun _ => PMF.pure (yBad2, zZero)) =
        (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2))).map
          fun mg => decide (yBad2 ≠ D2 0 ∧
            vReinsPIReVerify (vReinsPIReDigest mg.1 D2) mg.2 yBad2 zZero = true) := by
    simp only [vReinsPIReCheatGame, PMF.map, PMF.pure_bind]
    rfl
  have htot : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2)) = 4 := by decide
  have hcnt : (Finset.univ.filter fun mg : Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2) =>
      yBad2 ≠ D2 0 ∧
        vReinsPIReVerify (vReinsPIReDigest mg.1 D2) mg.2 yBad2 zZero = true).card = 2 := by
    decide
  rw [hgame, PMF.map_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, htot, eq_comm (a := true), decide_eq_true_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt]
  simp only [Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv]
  norm_num

/-! ### Fail-Closed Canonical Wire Validation Regression Tests -/

/-- Regression test for `reinspireSingleServerCPIR` fail-closed decoding:
1. Empty query words (`[]`) fail closed in `answer` to `[]`.
2. Empty (`[]`) and non-canonical (`65537 = q`) client state words fail closed in `reconstruct` to
   `0`.
3. Empty (`[]`) and trailing-bit download words fail closed in `reconstruct` to `0` even with a
   valid client state word. -/
theorem witness_reinspireSingleServerCPIR_failClosed
    (D : Fin 3 → Fin 2 → ZMod witnessFamily.p) (idx : Fin 3)
    (s : Negacyclic (ZMod (witnessFamily.q 0)) (witnessFamily.d 0))
    (ans : Fin (witnessFamily.singleParams 3 2 0).numBlocks →
      AsymRLWECt (witnessFamily.singleParams 3 2 0).d (witnessFamily.singleParams 3 2 0).qA
        (witnessFamily.singleParams 3 2 0).qB)
    (aWord : List Bool) :
    (reinspireSingleServerCPIR witnessFamily 3 2).answer 0 D [] = [] ∧
    (reinspireSingleServerCPIR witnessFamily 3 2).reconstruct 0 idx [] aWord = 0 ∧
    (reinspireSingleServerCPIR witnessFamily 3 2).reconstruct 0 idx
      (encList encNat [65537, 0, 0, 0]) aWord = 0 ∧
    (reinspireSingleServerCPIR witnessFamily 3 2).reconstruct 0 idx
      (encList encNat (polyResidues s.coeffs)) [] = 0 ∧
    (reinspireSingleServerCPIR witnessFamily 3 2).reconstruct 0 idx
      (encList encNat (polyResidues s.coeffs))
      (encodeReInsPIReDownload (witnessFamily.singleParams 3 2 0) ans ++ [false]) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine reinspireSingleServerCPIR_answer_eq_nil_of_forall_ne witnessFamily 3 2 0 D [] ?_
    intro kb qs h
    have hne : (InspiRING.encodeClientView (kb, qs)).length ≠ 0 := by
      simp [InspiRING.encodeClientView, encProd, delimit]
    exact hne (congrArg List.length h)
  · refine reinspireSingleServerCPIR_reconstruct_eq_zero_of_forall_ne_state witnessFamily 3 2 0
      idx [] aWord ?_
    intro s' h
    have h4 : (polyResidues s'.coeffs).length = 4 := by
      simp [polyResidues, ReInsPIReFamily.d, witnessFamily]
    cases hxs : polyResidues s'.coeffs with
    | nil => simp [hxs] at h4
    | cons x xs =>
      rw [hxs, encList_cons] at h
      have hne : (delimit (encNat x) ++ encList encNat xs).length ≠ 0 := by simp [delimit]
      exact hne (congrArg List.length h)
  · refine reinspireSingleServerCPIR_reconstruct_eq_zero_of_forall_ne_state witnessFamily 3 2 0
      idx (encList encNat [65537, 0, 0, 0]) aWord ?_
    intro s' h
    have hlist := (encList encNat).injective h
    have h0 := congrArg (fun l => l.getD 0 0) hlist
    have hlt : (s'.coeffs ⟨0, by decide⟩).val < 65537 := ZMod.val_lt _
    simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 0 < witnessFamily.d 0 by decide, ↓reduceDIte, Option.getD_some,
      List.getElem?_cons_zero] at h0
    omega
  · rw [reinspireSingleServerCPIR_reconstruct_encode]
    have hnone : decodeReInsPIReDownload (witnessFamily.singleParams 3 2 0) [] = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro a ha
      have : NeZero (witnessFamily.singleParams 3 2 0).qA := ⟨by decide⟩
      have : NeZero (witnessFamily.singleParams 3 2 0).qB := ⟨by decide⟩
      have hlen := congrArg List.length
        ((decodeReInsPIReDownload_eq_some_iff _ [] a).mp ha)
      have hcomm := length_encodeReInsPIReDownload (witnessFamily.singleParams 3 2 0) a
      rw [hcomm] at hlen
      exact absurd hlen (by decide)
    rw [hnone, Option.elim_none]
  · rw [reinspireSingleServerCPIR_reconstruct_encode]
    have hnone : decodeReInsPIReDownload (witnessFamily.singleParams 3 2 0)
        (encodeReInsPIReDownload (witnessFamily.singleParams 3 2 0) ans ++ [false]) = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro a ha
      have : NeZero (witnessFamily.singleParams 3 2 0).qA := ⟨by decide⟩
      have : NeZero (witnessFamily.singleParams 3 2 0).qB := ⟨by decide⟩
      have hlen := congrArg List.length ((decodeReInsPIReDownload_eq_some_iff _ _ a).mp ha)
      have hcomm1 := length_encodeReInsPIReDownload (witnessFamily.singleParams 3 2 0) a
      have hcomm2 := length_encodeReInsPIReDownload (witnessFamily.singleParams 3 2 0) ans
      rw [hcomm1, List.length_append, hcomm2] at hlen
      simp at hlen
    rw [hnone, Option.elim_none]

end CslibFrontierTests.Crypto.ComputationalPIRReInsPIReSecurity
