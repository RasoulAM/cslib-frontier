/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD

import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Zero-Slack IND-CPA^D Equivalence for Budget-Gated Leveled BGV

Instantiates the stateful `IND-CPA^D` framework of
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD` ([LiMicciancio2021]) for leveled,
evaluation-key-bearing BGV ([BrakerskiGentryVaikuntanathan2014], [GentryHaleviSmart2012]) over
`Negacyclic (ZMod (P.q ℓ)) d`, reusing `BGV.LeveledParams`, `BGV.encrypt`, `BGV.decrypt`,
`BGV.modSwitch`, `BGV.add_phase_and_noise_le`, `BGV.mul_phase_and_noise_le`,
`BGV.automorphKeySwitch_phase_and_noise_le`, and `BGV.modSwitch_phase_and_noise_int` from
`CslibFrontier.Crypto.Computational.RLWE.BGV` and `BGV.Basic`, contrasting exact budget-gated BGV
(zero statistical slack, no noise flooding) with approximate noise-flooded CKKS in
`CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD` and completing the BFV/CKKS/BGV
triple alongside `CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledINDCPAD`:

1. **Budget-gated leveled BGV scheme** (`LeveledEvalKeys`, `LeveledOp`, `TrackedMeta`,
   `LeveledCt`, `LeveledLawBounds`, `bgvBudgetOk`, `modSwitchNoiseBound`, `bgvMinNoiseSteps`,
   `bgvMinNoiseBd`, `bgvEffMeta`, `bgvEffMsg`, `bgvRawStepMeta`, `bgvStepMeta`, `bgvLeveledKeyGen`,
   `bgvLeveledEvalPlain`, `bgvLeveledEvalCt`, `bgvDirectEnc`, `bgvMinEncSteps`, `bgvLeveledScheme`,
   `bgvLeveledIdealDecComp`):
   tracks level `ℓ : Fin (L + 1)` and phase `ℓ_∞` noise budget `noiseBd : ℕ` alongside each
   plaintext and ciphertext, supporting `add`, `sub`, `mulRelin`, `modSwitch`, and `automorph j`
   across all levels `0, …, L` using `t`-scaled relinearization and Galois-automorphism keys
   sampled independently via `RLWE.kskLaw` and `Probability.PMF.pi`. Modulus-switching budgets are
   computed exactly in `ℕ` via `modSwitchNoiseBound` without clamping switched or multiplied tags
   up to `P.freshBd` (so lower levels `P.q ℓ ≤ 2 * P.freshBd` remain reachable via `modSwitch`),
   while `bgvEffMeta` normalizes metadata against the per-level reachable minimum `bgvMinNoiseBd`,
   rejecting with `none` whenever `bgvBudgetOk (P.q L) P.freshBd = false`, `2 * noiseBd ≥ P.q ℓ`,
   a level/arity mismatch occurs, or `modSwitch` is invoked at level `0`.
2. **Exact-decryption invariant and zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`ValidEvalKeys`, `ValidTag`, `ValidPair`, `ValidState`, `validPair_enc`, `validPair_eval`,
   `bgvLeveled_dec_eq_some`, `bgvLeveled_indCPADSmudgingContract`,
   `indCPADRealGame_bgvLeveled_eq_indCPAGame`, `indCPADAdvantage_bgvLeveled_eq_indCPAAdvantage`,
   `indCPADGuessGame_bgvLeveled_eq_indCPAGuessGame`): establishes `INDCPADSmudgingContract` with
   `δ = 0` and applies `indCPADRealGame_eq_indCPADSimGame_of_zero` to obtain exact distribution
   equality between the real `IND-CPA^D` game and the passive `IND-CPA` game of
   `toPassiveAdversary` for every adversary `A` (with no bound on the number of decryption queries).
3. **Sharpness: exact `Adv = 1` unguarded BGV attack** (`bgvUnguardedScheme`,
   `bgvAddWrapAttackAdv`, `decQueryBounded_bgvAddWrapAttackAdv`,
   `indCPADAdvantage_bgvUnguarded_eq_one`): removes the noise-budget gate while retaining only the
   level index `Σ ℓ : Fin (L + 1), Ciphertext d (P.q ℓ.val)` and identical key generation,
   uniform-mask `BGV.encrypt`, homomorphic operations, and exact `BGV.decrypt`, and exhibits a
   `1`-decryption-query adversary (`Enc(0, 1)`, `Eval(.add, [0, 0])`, `Dec(1)`, where entry `1` has
   `msg0 = msg1 = 0`) achieving exact `indCPADAdvantage = 1` whenever the `t = 2` addition phase
   wraps across an odd top-level modulus `P.q L` (even when every fresh encryption decrypts without
   error).

## Scope

* `indCPADRealGame_bgvLeveled_eq_indCPAGame` and `indCPADAdvantage_bgvLeveled_eq_indCPAAdvantage`
  are exact game-law equivalences to passive `IND-CPA`, not standalone computational security
  theorems. Turning them into a computational bound requires:
  1. Restricting `Enc(m₀, m₁)` queries to matching effective metadata
     (`(bgvEffMsg P m₀).map Prod.fst = (bgvEffMsg P m₁).map Prod.fst`, e.g., both
     `some (⟨Fin.last L, P.freshBd⟩, ·)`). Because `ApproxHEScheme` fixes one message type
     `M = Option (TrackedMeta L × Negacyclic (ZMod t) d)` and `enc` exposes the effective metadata
     tag (or `none`), an unrestricted adversary querying `Enc(none, some (u, 0))` or unequal
     metadata tags distinguishes both games with `0` decryption queries (the equality still holds
     as `1 = 1`).
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (since `INDCPADAdversary` is an unbounded
     `ProbOracleComp` adversary).
  3. Computational RLWE and circular/KDM security assumptions for `bgvLeveledKeyGen` (`rlk`,
     `autk`) and fresh encryptions to bound `indCPAAdvantage` (including coprimality
     `Nat.Coprime t (P.q ℓ)` for the `BGV` rank-1 scaling reduction).
* `bgvBudgetOk (P.q L) P.freshBd = true` is not forced on the equivalence theorems: because
  `bgvEffMeta` checks `bgvBudgetOk (P.q L) P.freshBd`, if `2 * P.freshBd ≥ P.q L`, then every
  `enc` and `eval` returns `none` at every level `0, …, L`, so both games agree identically for
  arbitrary (even unbounded) secret and error laws. Accordingly, `validPair_enc` guards its bounds
  by `bgvBudgetOk (P.q L) P.freshBd = true →`, `bgvLeveled_indCPADSmudgingContract` guards `hfresh`
  and `herr` by `bgvBudgetOk (P.q L) P.freshBd = true →` (leaving `hs`, `hrlk`, and `haut`
  unguarded because `ValidState` requires `ValidEvalKeys`), and the three equivalence theorems
  guard `LeveledLawBounds` by `bgvBudgetOk (P.q L) P.freshBd = true →`. Witness 1 certifies a
  non-degenerate `L = 1` chain (`q 0 = 4093`, `q 1 = 65533`, `t = 3`) exercising `mulRelin`,
  `modSwitch` (shrinking noise `392 → 29`), `add`, and nontrivial `automorph` (`τ_3`); Witness 2
  certifies `indCPADAdvantage = 1` on `bgvUnguardedScheme` with non-constant odd chain
  `q 0 = 17`, `q 1 = 19` and clean fresh decryption; Witness 3 exercises
  `bgvBudgetOk (P.q L) P.freshBd = false` for arbitrary unbounded laws; Witness 4 certifies
  `modSwitch` and post-switch `add` into a sub-`2 * P.freshBd` level (`q 0 = 31 ≤ 2 * 16`).
* `BGV.LeveledParams d t L` enforces `2 ≤ t`, positive nondecreasing `P.q ℓ` with
  `P.q ℓ ≡ P.q (ℓ + 1) [MOD t]`, and gadget completeness `P.q ℓ ≤ 2 ^ (P.ksLen ℓ * P.b ℓ)`. No
  positivity premise is required on `d`, `m`, or `L` in Sections 1–4; `bgvAddWrapAttackAdv`
  requires `0 < d`.
* Both `bgvLeveledScheme` and `bgvUnguardedScheme` use symmetric-key encryption (`PK` holds only
  evaluation keys `rlk` and `autk`). On `bgvUnguardedScheme`, invalid arity, level mismatch, or
  level-`0` `modSwitch` returns `0` / `⟨Fin.last L, ⟨0, 0⟩⟩`. `bgvAddWrapAttackAdv` uses full
  uniform masks and arbitrary `secretLaw`, `rlkErrLaw`, and `autErrLaw`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.LeveledEvalKeys`, `Cslib.Crypto.RLWE.BGV.LeveledOp`,
  `Cslib.Crypto.RLWE.BGV.TrackedMeta`, `Cslib.Crypto.RLWE.BGV.LeveledCt`,
  `Cslib.Crypto.RLWE.BGV.LeveledLawBounds`: per-level `t`-scaled evaluation keys, leveled BGV
  operations, level/budget metadata, metadata-tagged ciphertexts, and support-bound record.
* `Cslib.Crypto.RLWE.BGV.bgvBudgetOk`, `Cslib.Crypto.RLWE.BGV.modSwitchNoiseBound`,
  `Cslib.Crypto.RLWE.BGV.bgvMinNoiseSteps`, `Cslib.Crypto.RLWE.BGV.bgvMinNoiseBd`,
  `Cslib.Crypto.RLWE.BGV.bgvEffMeta`, `Cslib.Crypto.RLWE.BGV.bgvEffMsg`,
  `Cslib.Crypto.RLWE.BGV.bgvRawStepMeta`, `Cslib.Crypto.RLWE.BGV.bgvStepMeta`,
  `Cslib.Crypto.RLWE.BGV.bgvRefreshMarginOk`: computable exact decryption guard, integer
  modulus-switching bound, per-level minimum reachable noise budget, normalization, per-operation
  transition, and shared bootstrapping quotient-margin check.
* `Cslib.Crypto.RLWE.BGV.bgvLeveledKeyGen`, `Cslib.Crypto.RLWE.BGV.bgvLeveledEvalPlain`,
  `Cslib.Crypto.RLWE.BGV.bgvLeveledEvalCt`, `Cslib.Crypto.RLWE.BGV.bgvDirectEnc`,
  `Cslib.Crypto.RLWE.BGV.bgvMinEncSteps`, `Cslib.Crypto.RLWE.BGV.bgvLeveledScheme`,
  `Cslib.Crypto.RLWE.BGV.bgvLeveledIdealDecComp`: key generation, budget-gated evaluation,
  direct and modulus-switched minimum-budget encryption, `ApproxHEScheme`, and deterministic
  plaintext-only decryption simulator.
* `Cslib.Crypto.RLWE.BGV.ValidEvalKeys`, `Cslib.Crypto.RLWE.BGV.ValidTag`,
  `Cslib.Crypto.RLWE.BGV.ValidPair`, `Cslib.Crypto.RLWE.BGV.ValidState`: evaluation-key, tag-only,
  ciphertext-message pair, and `IND-CPA^D` state invariants.
* `Cslib.Crypto.RLWE.BGV.bgvUnguardedScheme`, `Cslib.Crypto.RLWE.BGV.bgvAddWrapAttackAdv`:
  unguarded leveled BGV scheme and `1`-decryption-query attack adversary.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvEffMeta_eq_self`, `Cslib.Crypto.RLWE.BGV.bgvEffMsg_top_ok`,
  `Cslib.Crypto.RLWE.BGV.exists_tScaledKSK_of_mem_support`,
  `Cslib.Crypto.RLWE.BGV.validEvalKeys_of_keyGen`, `Cslib.Crypto.RLWE.BGV.cast_ct_phase`,
  `Cslib.Crypto.RLWE.BGV.bgvLeveled_all_none_of_top_bad`,
  `Cslib.Crypto.RLWE.BGV.forall₂_of_mapM_entries`: reusable metadata, key-support, phase-cast,
  out-of-budget collapse, and entry-alignment lemmas.
* `Cslib.Crypto.RLWE.BGV.validPair_enc`, `Cslib.Crypto.RLWE.BGV.validPair_eval`,
  `Cslib.Crypto.RLWE.BGV.bgvRefreshMarginOk_of_le`,
  `Cslib.Crypto.RLWE.BGV.validPair_of_topRefresh`,
  `Cslib.Crypto.RLWE.BGV.validPair_eval_unaryRefresh`,
  `Cslib.Crypto.RLWE.BGV.bgvLeveled_dec_eq_some`: invariant preservation, shared unary-refresh
  helpers, and exact decryption.
* `Cslib.Crypto.RLWE.BGV.bgvLeveled_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bgvLeveledScheme`.
* `Cslib.Crypto.RLWE.BGV.indCPADRealGame_bgvLeveled_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BGV.indCPADAdvantage_bgvLeveled_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BGV.indCPADGuessGame_bgvLeveled_eq_indCPAGuessGame`: exact zero-slack
  equivalence between real `IND-CPA^D` and passive `IND-CPA` for arbitrary adversaries.
* `Cslib.Crypto.RLWE.BGV.decQueryBounded_bgvAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.BGV.indCPADAdvantage_bgvUnguarded_eq_one`: `1`-decryption-query bound and
  exact `indCPADAdvantage = 1` attack on `bgvUnguardedScheme`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Keys, Operations, Metadata, and Exact Budget Gating -/

/-- Per-level `t`-scaled evaluation keys for leveled BGV: relinearization keys (`s ^ 2 → s`) and
`m` Galois-automorphism keys (`τ_{k_j}(s) → s`) at every modulus level `ℓ ∈ Fin (L + 1)`. -/
structure LeveledEvalKeys (d L : ℕ) (q ksLen : ℕ → ℕ) (m : ℕ) where
  /-- Per-level relinearization key switching `s ^ 2` to `s`. -/
  rlk : ∀ ℓ : Fin (L + 1), KeySwitchKey d (q ℓ.val) (ksLen ℓ.val)
  /-- Per-level automorphism keys switching `τ_{k_j}(s)` to `s`. -/
  autk : ∀ ℓ : Fin (L + 1), Fin m → KeySwitchKey d (q ℓ.val) (ksLen ℓ.val)

/-- Homomorphic operations supported by leveled BGV across levels `0, …, L`. -/
inductive LeveledOp (m : ℕ) : Type
  /-- Homomorphic addition of two ciphertexts at the same level. -/
  | add
  /-- Homomorphic subtraction of two ciphertexts at the same level. -/
  | sub
  /-- Homomorphic multiplication with `t`-scaled relinearization at the same level. -/
  | mulRelin
  /-- Residue-preserving modulus switch from level `ℓ + 1` down to level `ℓ`. -/
  | modSwitch
  /-- Galois-automorphism key-switching by `auts j` at the same level. -/
  | automorph (j : Fin m)
  deriving DecidableEq

/-- Public level and phase `ℓ_∞` noise budget metadata for a leveled BGV value. -/
structure TrackedMeta (L : ℕ) where
  /-- Current modulus level `ℓ ∈ Fin (L + 1)`. -/
  level : Fin (L + 1)
  /-- Coefficientwise `ℓ_∞` upper bound on the integer phase representative `v`. -/
  noiseBd : ℕ
  deriving DecidableEq

/-- A leveled BGV ciphertext paired with its public level and phase noise budget metadata. -/
structure LeveledCt (d L : ℕ) (q : ℕ → ℕ) where
  /-- Public level and phase `ℓ_∞` noise budget metadata. -/
  info : TrackedMeta L
  /-- RLWE ciphertext over `Negacyclic (ZMod (q info.level.val)) d`. -/
  ct : Ciphertext d (q info.level.val)

/-- Bundled `ℓ_∞` support bounds on the secret, fresh-encryption, relinearization-key, and
automorphism-key error laws, together with `t / 2 + t * freshErrBd ≤ P.freshBd`. -/
structure LeveledLawBounds {d t L m : ℕ} (P : LeveledParams d t L) (freshErrBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) : Prop where
  /-- Fresh encryption phase bound `t / 2 + t * freshErrBd` fits inside `P.freshBd`. -/
  fresh_phase_le : t / 2 + t * freshErrBd ≤ P.freshBd
  /-- Every sampled secret has coefficients bounded by `P.secretBd`. -/
  secret_le : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ)
  /-- Every sampled fresh encryption error has coefficients bounded by `freshErrBd`. -/
  err_le : ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshErrBd : ℤ)
  /-- Every sampled relinearization-key error has coefficients bounded by `P.kskBd`. -/
  rlk_le : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)
  /-- Every sampled automorphism-key error has coefficients bounded by `P.kskBd`. -/
  aut_le : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)

/-- Exact BGV decryption-guard predicate `2 * noiseBd < q`. -/
@[expose] def bgvBudgetOk (q noiseBd : ℕ) : Bool :=
  decide (2 * noiseBd < q)

/-- Exact integer ceiling bound for BGV modulus switching from `q` to `q'` at phase bound `B`:
`⌈(2 * q' * B + q * t * (1 + d * secretBd)) / (2 * q)⌉`. -/
@[expose] def modSwitchNoiseBound (d t q q' secretBd B : ℕ) : ℕ :=
  (2 * q' * B + q * t * (1 + d * secretBd) + (2 * q - 1)) / (2 * q)

private theorem bgvBudgetOk_of_le {q₁ q₂ B₁ B₂ : ℕ} (hq : q₁ ≤ q₂) (hB : B₁ ≤ B₂)
    (hok : bgvBudgetOk q₁ B₂ = true) : bgvBudgetOk q₂ B₁ = true := by
  simp only [bgvBudgetOk, decide_eq_true_eq] at hok ⊢
  omega

private theorem le_two_mul_modSwitchNoiseBound {d t q q' secretBd B : ℕ} (hq : 0 < q) :
    2 * q' * B + q * t * (1 + d * secretBd) ≤
      2 * q * modSwitchNoiseBound d t q q' secretBd B := by
  rw [modSwitchNoiseBound, ← Nat.add_sub_assoc (by omega),
    ← Nat.ceilDiv_eq_add_pred_div, Nat.mul_comm (2 * q)]
  exact Nat.le_ceilDiv_mul (by omega)

private theorem modSwitchNoiseBound_mono {d t q q' secretBd B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    modSwitchNoiseBound d t q q' secretBd B₁ ≤ modSwitchNoiseBound d t q q' secretBd B₂ :=
  Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * q') hB) _) _)

private theorem one_le_modSwitchNoiseBound {d t q q' secretBd B : ℕ}
    (ht : 2 ≤ t) (hq : 0 < q) :
    1 ≤ modSwitchNoiseBound d t q q' secretBd B := by
  rw [modSwitchNoiseBound, Nat.le_div_iff_mul_le (by omega), one_mul]
  have hqt : 2 * q ≤ q * t * (1 + d * secretBd) := by
    calc 2 * q = q * 2 * 1 := by ring
      _ ≤ q * t * (1 + d * secretBd) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left q ht) (by omega)
  omega

/-- Minimum phase `ℓ_∞` noise budget reachable `k` modulus-switching steps below top level `L`
(`k ≤ L`, corresponding to modulus level `L - k`). -/
@[expose] def bgvMinNoiseSteps {d t L : ℕ} (P : LeveledParams d t L) : ℕ → ℕ
  | 0 => if d = 0 then 0 else P.freshBd
  | k + 1 =>
      let topBd := if d = 0 then 0 else P.freshBd
      let src := L - k
      let dst := L - (k + 1)
      let B_src := bgvMinNoiseSteps P k
      let B_sw := modSwitchNoiseBound d t (P.q src) (P.q dst) P.secretBd B_src
      if bgvBudgetOk (P.q src) B_src && decide (B_sw < topBd) then B_sw else topBd

/-- Minimum phase `ℓ_∞` noise budget reachable at modulus level `ℓ ∈ Fin (L + 1)` from fresh
encryptions and iterated modulus switching. -/
@[expose] def bgvMinNoiseBd {d t L : ℕ} (P : LeveledParams d t L) (ℓ : Fin (L + 1)) : ℕ :=
  bgvMinNoiseSteps P (L - ℓ.val)

private theorem bgvMinNoiseSteps_eq_zero_of_top_zero {d t L : ℕ} (P : LeveledParams d t L)
    (htop : (if d = 0 then 0 else P.freshBd) = 0) : ∀ k, bgvMinNoiseSteps P k = 0
  | 0 => htop
  | k + 1 => by simp [bgvMinNoiseSteps, htop]

private theorem one_le_bgvMinNoiseSteps {d t L : ℕ} (P : LeveledParams d t L)
    (hd : d ≠ 0) (hf : 1 ≤ P.freshBd) : ∀ {k : ℕ}, k ≤ L → 1 ≤ bgvMinNoiseSteps P k
  | 0, _ => by simp [bgvMinNoiseSteps, hd, hf]
  | k + 1, hk => by
      simp only [bgvMinNoiseSteps, hd, ↓reduceIte]
      have hsw := one_le_modSwitchNoiseBound (d := d) (q' := P.q (L - (k + 1)))
        (secretBd := P.secretBd) (B := bgvMinNoiseSteps P k) P.ht (P.hq_pos (L - k) (by omega))
      split_ifs
      · exact hsw
      · exact hf

/-- Normalize metadata `u` against `bgvMinNoiseBd P u.level` (rejecting all metadata when top-level
fresh budget fails `bgvBudgetOk (P.q L) P.freshBd`) and check `bgvBudgetOk (P.q u.level.val)`. -/
@[expose] def bgvEffMeta {d t L : ℕ} (P : LeveledParams d t L) (u : TrackedMeta L) :
    Option (TrackedMeta L) :=
  if bgvBudgetOk (P.q L) P.freshBd then
    let B' := max u.noiseBd (bgvMinNoiseBd P u.level)
    if bgvBudgetOk (P.q u.level.val) B' then some ⟨u.level, B'⟩ else none
  else none

/-- Normalize an optional metadata-tagged plaintext via `bgvEffMeta`. -/
@[expose] def bgvEffMsg {d t L : ℕ} (P : LeveledParams d t L)
    (x : Option (TrackedMeta L × Negacyclic (ZMod t) d)) :
    Option (TrackedMeta L × Negacyclic (ZMod t) d) :=
  x.bind fun p => (bgvEffMeta P p.1).map (·, p.2)

/-- Raw per-operation metadata transition before decryption-guard checking, tracking exact `ℕ`
noise bounds without flooring `mulRelin` or `modSwitch` outputs at `P.freshBd`. -/
@[expose] def bgvRawStepMeta {d t L m : ℕ} (P : LeveledParams d t L)
    (op : LeveledOp m) (us : List (TrackedMeta L)) : Option (TrackedMeta L) :=
  match op, us with
  | .add, [u₁, u₂] | .sub, [u₁, u₂] =>
      if u₁.level = u₂.level then some ⟨u₁.level, u₁.noiseBd + u₂.noiseBd⟩ else none
  | .mulRelin, [u₁, u₂] =>
      if u₁.level = u₂.level then
        let j := u₁.level.val
        let B := d * u₁.noiseBd * u₂.noiseBd +
          t * P.ksLen j * d * (2 ^ P.b j - 1) * P.kskBd
        some ⟨u₁.level, B⟩
      else none
  | .modSwitch, [u] =>
      if h : 0 < u.level.val then
        let ℓ' : Fin (L + 1) := ⟨u.level.val - 1, by omega⟩
        let B := modSwitchNoiseBound d t (P.q u.level.val) (P.q ℓ'.val) P.secretBd u.noiseBd
        some ⟨ℓ', B⟩
      else none
  | .automorph _, [u] =>
      let j := u.level.val
      let B := u.noiseBd + t * P.ksLen j * d * (2 ^ P.b j - 1) * P.kskBd
      some ⟨u.level, B⟩
  | _, _ => none

/-- Budget-gated per-operation metadata transition returning `none` on arity/level mismatch,
level-`0` modulus switching, or decryption-guard overflow. -/
@[expose] def bgvStepMeta {d t L m : ℕ} (P : LeveledParams d t L)
    (op : LeveledOp m) (us : List (TrackedMeta L)) : Option (TrackedMeta L) :=
  (bgvRawStepMeta P op us).bind fun u =>
    if bgvBudgetOk (P.q u.level.val) u.noiseBd then some u else none

/-- `bgvEffMeta` is the identity on admissible metadata when the top-level budget holds. -/
theorem bgvEffMeta_eq_self {d t L : ℕ} (P : LeveledParams d t L) {u : TrackedMeta L}
    (htop : bgvBudgetOk (P.q L) P.freshBd = true)
    (hf : bgvMinNoiseBd P u.level ≤ u.noiseBd)
    (hok : bgvBudgetOk (P.q u.level.val) u.noiseBd = true) :
    bgvEffMeta P u = some u := by
  cases u with
  | mk ℓ B => simp [bgvEffMeta, htop, Nat.max_eq_left hf, hok]

/-- Successful `bgvEffMsg` normalization implies the top-level fresh budget check passed. -/
theorem bgvEffMsg_top_ok {d t L : ℕ} {P : LeveledParams d t L}
    {x : Option (TrackedMeta L × Negacyclic (ZMod t) d)}
    {y : TrackedMeta L × Negacyclic (ZMod t) d} (h : bgvEffMsg P x = some y) :
    bgvBudgetOk (P.q L) P.freshBd = true := by
  rcases x with _ | ⟨u, _⟩
  · simp [bgvEffMsg] at h
  · simp only [bgvEffMsg, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', -⟩ := h
    unfold bgvEffMeta at hu'
    by_cases htop : bgvBudgetOk (P.q L) P.freshBd = true
    · exact htop
    · simp [htop] at hu'

private theorem bgvStepMeta_some_iff {d t L m : ℕ} (P : LeveledParams d t L)
    {op : LeveledOp m} {us : List (TrackedMeta L)} {u' : TrackedMeta L} :
    bgvStepMeta P op us = some u' ↔
      bgvRawStepMeta P op us = some u' ∧ bgvBudgetOk (P.q u'.level.val) u'.noiseBd = true := by
  unfold bgvStepMeta
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r, hr, hif⟩
    split_ifs at hif with hok
    cases hif
    exact ⟨hr, hok⟩
  · rintro ⟨hr, hok⟩
    exact ⟨u', hr, by simp [hok]⟩

private theorem bgvMinNoiseBd_le_of_bgvRawStep {d t L m : ℕ} (P : LeveledParams d t L)
    {op : LeveledOp m} {us : List (TrackedMeta L)} {u' : TrackedMeta L}
    (hf : ∀ u ∈ us, bgvMinNoiseBd P u.level ≤ u.noiseBd ∧
      bgvBudgetOk (P.q u.level.val) u.noiseBd = true)
    (hraw : bgvRawStepMeta P op us = some u') :
    bgvMinNoiseBd P u'.level ≤ u'.noiseBd := by
  match op, us with
  | .add, [u₁, _] | .sub, [u₁, _] =>
    cases Option.some.inj (Option.ite_none_right_eq_some.mp hraw).2
    exact (hf u₁ (by simp)).1.trans (Nat.le_add_right _ _)
  | .automorph _, [u₁] =>
    cases hraw
    exact (hf u₁ (by simp)).1.trans (Nat.le_add_right _ _)
  | .mulRelin, [u₁, u₂] =>
    cases Option.some.inj (Option.ite_none_right_eq_some.mp hraw).2
    by_cases hz : (if d = 0 then 0 else P.freshBd) = 0
    · simp [bgvMinNoiseBd, bgvMinNoiseSteps_eq_zero_of_top_zero P hz]
    · have hd0 : d ≠ 0 := fun hd => hz (by simp [hd])
      have hf1 : 1 ≤ P.freshBd := Nat.pos_of_ne_zero (by simpa [hd0] using hz)
      have hu₂ : 1 ≤ d * u₂.noiseBd := Nat.mul_pos (Nat.pos_of_ne_zero hd0)
        ((one_le_bgvMinNoiseSteps P hd0 hf1 (by omega)).trans (hf u₂ (by simp)).1)
      have hmul : u₁.noiseBd ≤ d * u₁.noiseBd * u₂.noiseBd := by
        simpa only [Nat.mul_one, mul_comm d, mul_assoc] using Nat.mul_le_mul_left u₁.noiseBd hu₂
      exact (hf u₁ (by simp)).1.trans (hmul.trans (Nat.le_add_right _ _))
  | .modSwitch, [u] =>
    dsimp only [bgvRawStepMeta] at hraw
    split_ifs at hraw with hpos
    cases hraw
    obtain ⟨hmin_u, hok_u⟩ := hf u (by simp)
    have := u.level.isLt
    change bgvMinNoiseSteps P (L - (u.level.val - 1)) ≤ _
    rw [show L - (u.level.val - 1) = (L - u.level.val) + 1 by omega]
    dsimp only [bgvMinNoiseSteps]
    rw [show L - (L - u.level.val) = u.level.val by omega,
      show L - ((L - u.level.val) + 1) = u.level.val - 1 by omega, ← bgvMinNoiseBd]
    rw [bgvBudgetOk_of_le le_rfl hmin_u hok_u, Bool.true_and]
    refine (?_ : _ ≤ modSwitchNoiseBound d t (P.q u.level.val) (P.q (u.level.val - 1))
        P.secretBd (bgvMinNoiseBd P u.level)).trans (modSwitchNoiseBound_mono hmin_u)
    by_cases hlt : modSwitchNoiseBound d t (P.q u.level.val) (P.q (u.level.val - 1))
        P.secretBd (bgvMinNoiseBd P u.level) < if d = 0 then 0 else P.freshBd
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ### 2. Budget-Gated Leveled BGV Scheme and Ideal Simulator -/

/-- Key generation for leveled BGV: samples `s ← secretLaw` and, conditional on `s`, samples
independent `t`-scaled relinearization keys (`s ^ 2 → s`) and automorphism keys (`τ_{k_j}(s) → s`)
at every level `ℓ ∈ Fin (L + 1)` via `RLWE.kskLaw` and `Probability.PMF.pi`. -/
@[expose] noncomputable def bgvLeveledKeyGen {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    PMF (KeyPair (LeveledEvalKeys d L P.q P.ksLen m) (Negacyclic ℤ d)) :=
  let : ∀ ℓ : Fin (L + 1), NeZero (P.q ℓ.val) :=
    fun ℓ => ⟨P.q_ne_zero (Nat.lt_succ_iff.mp ℓ.isLt)⟩
  secretLaw.bind fun s =>
    (Probability.PMF.pi fun ℓ : Fin (L + 1) =>
      let sq : Negacyclic (ZMod (P.q ℓ.val)) d := castPoly s
      kskLaw (P.ksLen ℓ.val) (P.b ℓ.val)
        ((rlkErrLaw.map ((t : ℤ) • ·)).map (castPoly (q := P.q ℓ.val))) sq (sq ^ 2)).bind
    fun rlk =>
      (Probability.PMF.pi fun ℓ : Fin (L + 1) =>
        let sq : Negacyclic (ZMod (P.q ℓ.val)) d := castPoly s
        Probability.PMF.pi fun j : Fin m =>
          kskLaw (P.ksLen ℓ.val) (P.b ℓ.val)
            (((autErrLaw j).map ((t : ℤ) • ·)).map (castPoly (q := P.q ℓ.val))) sq
            (galoisAutomorph (auts j).val (auts j).property.1 sq)).map fun autk =>
        ⟨⟨rlk, autk⟩, s⟩

/-- Budget-gated plaintext semantics for `bgvLeveledScheme`. -/
@[expose] def bgvLeveledEvalPlain {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (op : LeveledOp m) (xs : List (Option (TrackedMeta L × Negacyclic (ZMod t) d))) :
    Option (TrackedMeta L × Negacyclic (ZMod t) d) :=
  (xs.mapM (bgvEffMsg P)).bind fun ys =>
    (bgvStepMeta P op (ys.map Prod.fst)).map fun u' =>
      (u', match op, ys with
        | .add, [p₁, p₂] => p₁.2 + p₂.2
        | .sub, [p₁, p₂] => p₁.2 - p₂.2
        | .mulRelin, [p₁, p₂] => p₁.2 * p₂.2
        | .modSwitch, [p] => p.2
        | .automorph j, [p] => galoisAutomorph (auts j).val (auts j).property.1 p.2
        | _, _ => 0)

/-- Budget-gated ciphertext evaluation for `bgvLeveledScheme`, wrapping every output with
`RLWE.materializeCiphertext`. -/
@[expose] def bgvLeveledEvalCt {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : LeveledEvalKeys d L P.q P.ksLen m)
    (op : LeveledOp m) (cs : List (Option (LeveledCt d L P.q))) :
    Option (LeveledCt d L P.q) :=
  (cs.mapM id).bind fun ds =>
    (bgvStepMeta P op (ds.map LeveledCt.info)).bind fun u' =>
      match op, ds with
      | .add, [c₁, c₂] =>
          if h₁ : c₁.info.level = u'.level then
            if h₂ : c₂.info.level = u'.level then
              some ⟨u', materializeCiphertext ((h₁ ▸ c₁.ct) + (h₂ ▸ c₂.ct))⟩
            else none
          else none
      | .sub, [c₁, c₂] =>
          if h₁ : c₁.info.level = u'.level then
            if h₂ : c₂.info.level = u'.level then
              some ⟨u', materializeCiphertext ((h₁ ▸ c₁.ct) - (h₂ ▸ c₂.ct))⟩
            else none
          else none
      | .mulRelin, [c₁, c₂] =>
          if h₁ : c₁.info.level = u'.level then
            if h₂ : c₂.info.level = u'.level then
              some ⟨u', materializeCiphertext
                (mulRelin (P.b u'.level.val) (P.ksLen u'.level.val) (pk.rlk u'.level)
                  (h₁ ▸ c₁.ct) (h₂ ▸ c₂.ct))⟩
            else none
          else none
      | .modSwitch, [c] =>
          some ⟨u', materializeCiphertext
            (BGV.modSwitch t (P.q c.info.level.val) (P.q u'.level.val) c.ct)⟩
      | .automorph j, [c] =>
          if h : c.info.level = u'.level then
            some ⟨u', materializeCiphertext
              (automorphKeySwitch (P.b u'.level.val) (P.ksLen u'.level.val)
                (auts j).val (auts j).property.1 (pk.autk u'.level j) (h ▸ c.ct))⟩
          else none
      | _, _ => none

/-- Direct fresh RLWE encryption at modulus level `ℓ ≤ L` for `bgvLeveledScheme`. -/
@[expose] noncomputable def bgvDirectEnc {d t L : ℕ} (P : LeveledParams d t L)
    (errLaw : PMF (Negacyclic ℤ d)) (s : Negacyclic ℤ d) (ℓ : ℕ) (hℓ : ℓ ≤ L)
    (msg : Negacyclic (ZMod t) d) : PMF (Ciphertext d (P.q ℓ)) :=
  letI : NeZero (P.q ℓ) := ⟨P.q_ne_zero hℓ⟩
  (Probability.PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ)) d)).bind fun a =>
    errLaw.map fun e => encrypt t (castPoly s) a e msg

/-- Minimum-budget fresh encryption `k` steps below top level `L` (`k ≤ L`), modulus-switching
from `k` to `k + 1` whenever `bgvMinNoiseSteps P (k + 1)` steps down via `modSwitchNoiseBound`. -/
@[expose] noncomputable def bgvMinEncSteps {d t L : ℕ} (P : LeveledParams d t L)
    (errLaw : PMF (Negacyclic ℤ d)) (s : Negacyclic ℤ d)
    (msg : Negacyclic (ZMod t) d) : (k : ℕ) → (hk : k ≤ L) → PMF (Ciphertext d (P.q (L - k)))
  | 0, _ => bgvDirectEnc P errLaw s (L - 0) (Nat.sub_le L 0) msg
  | k + 1, _ =>
      let topBd := if d = 0 then 0 else P.freshBd
      let src := L - k
      let dst := L - (k + 1)
      let B_src := bgvMinNoiseSteps P k
      let B_sw := modSwitchNoiseBound d t (P.q src) (P.q dst) P.secretBd B_src
      if bgvBudgetOk (P.q src) B_src && decide (B_sw < topBd) then
        (bgvMinEncSteps P errLaw s msg k (by omega)).map fun ct =>
          materializeCiphertext (BGV.modSwitch t (P.q src) (P.q dst) ct)
      else
        bgvDirectEnc P errLaw s dst (by omega) msg

/-- Budget-gated leveled BGV `ApproxHEScheme` with deterministic exact decryption (`BGV.decrypt`)
and symmetric-key uniform-mask encryption (`PK` holds only `rlk` and `autk`). Fresh budgets
`P.freshBd ≤ u'.noiseBd` encrypt directly at `u'.level`, while sub-fresh reachable budgets
modulus-switch down from a fresh encryption along `bgvMinEncSteps`. -/
@[expose] noncomputable def bgvLeveledScheme {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (TrackedMeta L × Negacyclic (ZMod t) d))
      (Option (LeveledCt d L P.q)) (LeveledEvalKeys d L P.q P.ksLen m) (Negacyclic ℤ d)
      (LeveledOp m) (Option (Negacyclic (ZMod t) d)) where
  keyGen := bgvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s x :=
    match x with
    | none => PMF.pure none
    | some (u, msg) =>
        match bgvEffMeta P u with
        | none => PMF.pure none
        | some u' =>
            if P.freshBd ≤ u'.noiseBd then
              (bgvDirectEnc P errLaw s u'.level.val (Nat.lt_succ_iff.mp u'.level.isLt) msg).map
                fun ct => some ⟨u', ct⟩
            else
              have hsub : L - (L - u'.level.val) = u'.level.val := by
                have := u'.level.isLt
                omega
              (bgvMinEncSteps P errLaw s msg (L - u'.level.val) (Nat.sub_le L _)).map
                fun ct => some ⟨u', hsub ▸ ct⟩
  evalPlain := bgvLeveledEvalPlain P auts
  evalCt := bgvLeveledEvalCt P auts
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lc => PMF.pure (some (decrypt t (castPoly (q := P.q lc.info.level.val) s) lc.ct))

/-- Deterministic plaintext-only `ProbComp` decryption simulator for `bgvLeveledScheme`. -/
@[expose] def bgvLeveledIdealDecComp {d t L m : ℕ} (P : LeveledParams d t L)
    (_pk : LeveledEvalKeys d L P.q P.ksLen m)
    (x : Option (TrackedMeta L × Negacyclic (ZMod t) d)) :
    ProbComp (Option (Negacyclic (ZMod t) d)) :=
  pure ((bgvEffMsg P x).map Prod.snd)

/-! ### 3. Invariants and Exact Decryption Correctness -/

/-- Well-formedness of per-level `t`-scaled BGV evaluation keys `(pk, s)`. -/
@[expose] def ValidEvalKeys {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : LeveledEvalKeys d L P.q P.ksLen m) (s : Negacyclic ℤ d) : Prop :=
  (∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ)) ∧
  (∀ ℓ : Fin (L + 1), ∃ e_r : Fin (P.ksLen ℓ.val) → Negacyclic ℤ d,
    IsKSK (P.b ℓ.val) (castPoly (q := P.q ℓ.val) s) ((castPoly (q := P.q ℓ.val) s) ^ 2)
      (pk.rlk ℓ) (fun r => (t : ℤ) • e_r r) ∧
    ∀ r i, |(e_r r).coeffs i| ≤ (P.kskBd : ℤ)) ∧
  (∀ ℓ : Fin (L + 1), ∀ j : Fin m, ∃ e_a : Fin (P.ksLen ℓ.val) → Negacyclic ℤ d,
    IsKSK (P.b ℓ.val) (castPoly (q := P.q ℓ.val) s)
      (galoisAutomorph (auts j).val (auts j).property.1 (castPoly (q := P.q ℓ.val) s))
      (pk.autk ℓ j) (fun r => (t : ℤ) • e_a r) ∧
    ∀ r i, |(e_a r).coeffs i| ≤ (P.kskBd : ℤ))

/-- Tag-only invariant matching normalized plaintext metadata and ciphertext metadata. -/
@[expose] def ValidTag {d t L : ℕ} (P : LeveledParams d t L)
    (x : Option (TrackedMeta L × Negacyclic (ZMod t) d))
    (ct : Option (LeveledCt d L P.q)) : Prop :=
  match bgvEffMsg P x, ct with
  | none, none => True
  | some (u, _), some lc =>
      lc.info = u ∧ bgvMinNoiseBd P u.level ≤ u.noiseBd ∧
        bgvBudgetOk (P.q u.level.val) u.noiseBd = true
  | _, _ => False

/-- Tracked phase invariant extending `ValidTag` with an `ℓ_∞`-bounded BGV integer phase witness. -/
@[expose] def ValidPair {d t L : ℕ} (P : LeveledParams d t L) (s : Negacyclic ℤ d)
    (x : Option (TrackedMeta L × Negacyclic (ZMod t) d))
    (ct : Option (LeveledCt d L P.q)) : Prop :=
  ValidTag P x ct ∧
    match bgvEffMsg P x, ct with
    | some (_, msg), some lc =>
        ∃ v : Negacyclic ℤ d,
          lc.ct.phase (castPoly (q := P.q lc.info.level.val) s) = castPoly v ∧
          castPoly (q := t) v = msg ∧
          ∀ i : Fin d, |v.coeffs i| ≤ (lc.info.noiseBd : ℤ)
    | _, _ => True

/-- `IND-CPA^D` state invariant: `ValidEvalKeys` holds for `(pk, sk)` and `ValidPair` holds for
every entry's challenge-world plaintext `if b then e.msg1 else e.msg0` and ciphertext `e.ct`. -/
@[expose] def ValidState {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : LeveledEvalKeys d L P.q P.ksLen m) (s : Negacyclic ℤ d) (b : Bool)
    (st : INDCPADState (Option (TrackedMeta L × Negacyclic (ZMod t) d))
      (Option (LeveledCt d L P.q))) : Prop :=
  ValidEvalKeys P auts pk s ∧
    ∀ e ∈ st.entries, ValidPair P s (if b then e.msg1 else e.msg0) e.ct

/-- Extract a `t`-scaled bounded integer error vector from a `kskLaw` support member. -/
theorem exists_tScaledKSK_of_mem_support {d t q b ℓ B : ℕ} [NeZero q]
    {errLaw : PMF (Negacyclic ℤ d)} {s target : Negacyclic (ZMod q) d}
    {ksk : KeySwitchKey d q ℓ}
    (hbd : ℓ ≠ 0 → ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (B : ℤ))
    (hmem : ksk ∈ (kskLaw ℓ b ((errLaw.map ((t : ℤ) • ·)).map (castPoly (q := q)))
      s target).support) :
    ∃ e : Fin ℓ → Negacyclic ℤ d,
      IsKSK b s target ksk (fun r => (t : ℤ) • e r) ∧
      ∀ r i, |(e r).coeffs i| ≤ (B : ℤ) := by
  obtain ⟨e', hksk, hm⟩ := exists_isKSK_of_mem_support_kskLaw hmem
  have hpre : ∀ r, ∃ e ∈ errLaw.support, (t : ℤ) • e = e' r := fun r =>
    (PMF.mem_support_map_iff _ _ _).mp (hm r)
  choose e he_m he_eq using hpre
  exact ⟨e, by simpa only [funext he_eq] using hksk,
    fun r i => hbd (Nat.zero_lt_of_lt r.isLt).ne' (e r) (he_m r) i⟩

/-- Every key pair in `bgvLeveledKeyGen.support` satisfies `ValidEvalKeys`. -/
theorem validEvalKeys_of_keyGen {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {secretLaw rlkErrLaw : PMF (Negacyclic ℤ d)} {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (LeveledEvalKeys d L P.q P.ksLen m) (Negacyclic ℤ d)}
    (hkp : kp ∈ (bgvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw).support) :
    ValidEvalKeys P auts kp.pk kp.sk := by
  let : ∀ ℓ : Fin (L + 1), NeZero (P.q ℓ.val) :=
    fun ℓ => ⟨P.q_ne_zero (Nat.lt_succ_iff.mp ℓ.isLt)⟩
  unfold bgvLeveledKeyGen at hkp
  supp_cases hkp with ⟨s, hs_m, rlk, hrlk_m, autk, haut_m, rfl⟩
  rw [Probability.PMF.mem_support_pi_iff] at hrlk_m haut_m
  exact ⟨hs s hs_m,
    fun ℓ => exists_tScaledKSK_of_mem_support (fun _ => hrlk) (hrlk_m ℓ),
    fun ℓ j => exists_tScaledKSK_of_mem_support (fun _ => haut j)
      ((Probability.PMF.mem_support_pi_iff _ (autk ℓ)).mp (haut_m ℓ) j)⟩

private theorem validTag_enc {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (pk : LeveledEvalKeys d L P.q P.ksLen m) (s : Negacyclic ℤ d)
    (x : Option (TrackedMeta L × Negacyclic (ZMod t) d)) {ct : Option (LeveledCt d L P.q)}
    (hct : ct ∈ ((bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support) : ValidTag P x ct := by
  dsimp only [bgvLeveledScheme] at hct
  rcases x with _ | ⟨u, _⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hct
    exact hct ▸ trivial
  · dsimp only at hct
    cases heff : bgvEffMeta P u with
    | none =>
      simp only [heff, PMF.support_pure, Set.mem_singleton_iff] at hct
      exact hct ▸ by simp [ValidTag, bgvEffMsg, heff]
    | some u' =>
      simp only [heff] at hct
      have h' := heff
      simp only [bgvEffMeta] at h'
      split_ifs at h' with htop hok
      cases h'
      split_ifs at hct <;>
      · supp_cases hct with ⟨_, _, rfl⟩
        simp [ValidTag, bgvEffMsg, heff, hok]

private theorem bgvDirectEnc_phase {d t L freshErrBd : ℕ} (P : LeveledParams d t L)
    {errLaw : PMF (Negacyclic ℤ d)}
    (hfresh : t / 2 + t * freshErrBd ≤ P.freshBd)
    (herr : ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshErrBd : ℤ))
    (s : Negacyclic ℤ d) {ℓ : ℕ} (hℓ : ℓ ≤ L) (msg : Negacyclic (ZMod t) d)
    {ct : Ciphertext d (P.q ℓ)} (hct : ct ∈ (bgvDirectEnc P errLaw s ℓ hℓ msg).support) :
    ∃ v : Negacyclic ℤ d,
      ct.phase (castPoly (q := P.q ℓ) s) = castPoly v ∧
      castPoly (q := t) v = msg ∧
      ∀ i : Fin d, |v.coeffs i| ≤ ((if d = 0 then 0 else P.freshBd : ℕ) : ℤ) := by
  let : NeZero t := ⟨by
    have := P.ht
    omega⟩
  unfold bgvDirectEnc at hct
  supp_cases hct with ⟨a, e, he, rfl⟩
  refine ⟨centerLiftPoly msg + (t : ℤ) • e, phase_encrypt t _ a e msg,
    by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero], fun i => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    exact i.elim0
  · simp only [hd0, ↓reduceIte]
    exact (abs_encrypt_phase_le msg (herr e he) i).trans (by exact_mod_cast hfresh)

private theorem modSwitch_phase_le_bound {d t q q' secretBd B : ℕ} (ht : 0 < t) (hq : 0 < q)
    (hmod : q' ≡ q [MOD t]) {s : Negacyclic ℤ d} (hs : ∀ i : Fin d, |s.coeffs i| ≤ (secretBd : ℤ))
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (msg : Negacyclic (ZMod t) d)
    (hph : ct.phase (castPoly (q := q) s) = castPoly v) (hm : castPoly (q := t) v = msg)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ (B : ℤ)) :
    ∃ v' : Negacyclic ℤ d,
      (BGV.modSwitch t q q' ct).phase (castPoly (q := q') s) = castPoly v' ∧
      castPoly (q := t) v' = msg ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (modSwitchNoiseBound d t q q' secretBd B : ℤ) := by
  obtain ⟨v', hph', hcast', hint⟩ := modSwitch_phase_and_noise_int ht hq hmod s hs ct v hph
  refine ⟨v', hph', hcast'.trans hm, fun i => ?_⟩
  have hv_bd : 2 * (q' : ℤ) * |v.coeffs i| ≤ 2 * (q' : ℤ) * (B : ℤ) :=
    mul_le_mul_of_nonneg_left (hv i) (by positivity)
  have hnum : (2 * (q' : ℤ) * (B : ℤ) + (q : ℤ) * (t : ℤ) * (1 + (d : ℤ) * (secretBd : ℤ))) ≤
      2 * (q : ℤ) * (modSwitchNoiseBound d t q q' secretBd B : ℤ) := by
    exact_mod_cast le_two_mul_modSwitchNoiseBound (d := d) (t := t) (q := q) (q' := q')
      (secretBd := secretBd) (B := B) hq
  have hle : 2 * (q : ℤ) * |v'.coeffs i| ≤
      2 * (q : ℤ) * (modSwitchNoiseBound d t q q' secretBd B : ℤ) := by linarith [hint i]
  exact le_of_mul_le_mul_left hle (by positivity)

private theorem bgvMinEncSteps_phase {d t L freshErrBd : ℕ} (P : LeveledParams d t L)
    {errLaw : PMF (Negacyclic ℤ d)} {s : Negacyclic ℤ d}
    (hfresh : t / 2 + t * freshErrBd ≤ P.freshBd)
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshErrBd : ℤ))
    (msg : Negacyclic (ZMod t) d) :
    ∀ (k : ℕ) (hk : k ≤ L) {ct : Ciphertext d (P.q (L - k))},
      ct ∈ (bgvMinEncSteps P errLaw s msg k hk).support →
      ∃ v : Negacyclic ℤ d,
        ct.phase (castPoly (q := P.q (L - k)) s) = castPoly v ∧
        castPoly (q := t) v = msg ∧
        ∀ i : Fin d, |v.coeffs i| ≤ (bgvMinNoiseSteps P k : ℤ)
  | 0, _, _, hct => bgvDirectEnc_phase P hfresh herr s (Nat.sub_le L 0) msg hct
  | k + 1, hk, _, hct => by
      dsimp only [bgvMinEncSteps, bgvMinNoiseSteps] at hct ⊢
      by_cases hsw : (bgvBudgetOk (P.q (L - k)) (bgvMinNoiseSteps P k) &&
          decide (modSwitchNoiseBound d t (P.q (L - k)) (P.q (L - (k + 1))) P.secretBd
            (bgvMinNoiseSteps P k) < if d = 0 then 0 else P.freshBd)) = true
      · simp only [hsw, ↓reduceIte] at hct ⊢
        supp_cases hct with ⟨ct_src, hsrc_mem, rfl⟩
        rw [materializeCiphertext_eq]
        obtain ⟨v_src, hph, hm, hv⟩ := bgvMinEncSteps_phase P hfresh hs herr msg k (by omega)
          hsrc_mem
        have hmod : P.q (L - (k + 1)) ≡ P.q (L - k) [MOD t] := by
          simpa only [show L - (k + 1) + 1 = L - k by omega] using P.hq_mod (L - (k + 1)) (by omega)
        exact modSwitch_phase_le_bound (by have := P.ht; omega) (P.hq_pos (L - k) (by omega))
          hmod hs ct_src v_src msg hph hm hv
      · simp only [Bool.not_eq_true] at hsw
        simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hct ⊢
        exact bgvDirectEnc_phase P hfresh herr s (by omega) msg hct

/-- Transport a ciphertext phase equality along an equality of modulus indices `a = b`. -/
theorem cast_ct_phase {ι : Type*} {d : ℕ} {q : ι → ℕ} {a b : ι} (h : a = b)
    (s : Negacyclic ℤ d) (ct : Ciphertext d (q a)) (v : Negacyclic ℤ d)
    (hph : ct.phase (castPoly (q := q a) s) = castPoly v) :
    (h ▸ ct).phase (castPoly (q := q b) s) = castPoly v := by
  subst h
  exact hph

/-- Fresh encryption preserves `ValidPair` whenever `s` and `errLaw` satisfy `P.secretBd` and
`freshErrBd` with `t / 2 + t * freshErrBd ≤ P.freshBd` under
`bgvBudgetOk (P.q L) P.freshBd = true`. -/
theorem validPair_enc {d t L m freshErrBd : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (hfresh : bgvBudgetOk (P.q L) P.freshBd = true → t / 2 + t * freshErrBd ≤ P.freshBd)
    {s : Negacyclic ℤ d}
    (hs : bgvBudgetOk (P.q L) P.freshBd = true → ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : bgvBudgetOk (P.q L) P.freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshErrBd : ℤ))
    (pk : LeveledEvalKeys d L P.q P.ksLen m)
    (x : Option (TrackedMeta L × Negacyclic (ZMod t) d)) {ct : Option (LeveledCt d L P.q)}
    (hct : ct ∈ ((bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support) : ValidPair P s x ct := by
  refine ⟨validTag_enc P auts pk s x hct, ?_⟩
  dsimp only [bgvLeveledScheme] at hct
  rcases x with _ | ⟨u, msg⟩
  · trivial
  · dsimp only at hct
    cases heff : bgvEffMeta P u with
    | none => simp [bgvEffMsg, heff]
    | some u' =>
      simp only [heff] at hct
      have h' := heff
      simp only [bgvEffMeta] at h'
      split_ifs at h' with htop hok
      cases h'
      simp only [bgvEffMsg, Option.bind_some, heff, Option.map_some]
      split_ifs at hct with hfb
      · supp_cases hct with ⟨c, hc, rfl⟩
        obtain ⟨v, hph, hm, hv⟩ := bgvDirectEnc_phase P (hfresh htop) (herr htop) s _ msg hc
        refine ⟨v, hph, hm, fun i => (hv i).trans ?_⟩
        have htop_le : (if d = 0 then 0 else P.freshBd) ≤ P.freshBd := by
          split_ifs <;> omega
        exact_mod_cast htop_le.trans hfb
      · supp_cases hct with ⟨c, hc, rfl⟩
        have hsub : L - (L - u.level.val) = u.level.val := by
          have := u.level.isLt
          omega
        obtain ⟨v, hph, hm, hv⟩ := bgvMinEncSteps_phase P (hfresh htop) (hs htop) (herr htop)
          msg (L - u.level.val) (Nat.sub_le L _) hc
        exact ⟨v, cast_ct_phase hsub s c v hph, hm, fun i => (hv i).trans
          (by exact_mod_cast le_max_right u.noiseBd (bgvMinNoiseBd P u.level))⟩

private theorem mapM_pair_align {d t L : ℕ} (P : LeveledParams d t L) (s : Negacyclic ℤ d)
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod t) d))}
    {cs : List (Option (LeveledCt d L P.q))}
    (hpair : List.Forall₂ (ValidPair P s) xs cs) :
    (xs.mapM (bgvEffMsg P) = none ∧ cs.mapM id = none) ∨
    ∃ ys ds, xs.mapM (bgvEffMsg P) = some ys ∧ cs.mapM id = some ds ∧
      List.Forall₂ (fun y lc => lc.info = y.1 ∧
        bgvBudgetOk (P.q L) P.freshBd = true ∧
        bgvMinNoiseBd P y.1.level ≤ y.1.noiseBd ∧
        bgvBudgetOk (P.q y.1.level.val) y.1.noiseBd = true ∧
        ∃ v : Negacyclic ℤ d,
          lc.ct.phase (castPoly (q := P.q lc.info.level.val) s) = castPoly v ∧
          castPoly (q := t) v = y.2 ∧ ∀ i : Fin d, |v.coeffs i| ≤ (lc.info.noiseBd : ℤ))
        ys ds := by
  induction hpair with
  | nil => exact Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | @cons x c xs cs ht _ ih =>
    rcases hx : bgvEffMsg P x with _ | y <;> rcases c with _ | lc
    · exact Or.inl ⟨by simp [List.mapM_cons, hx], by simp [List.mapM_cons]⟩
    · exact absurd ht.1 (by simp [ValidTag, hx])
    · exact absurd ht.1 (by simp [ValidTag, hx])
    · rcases ht with ⟨ht1, ht2⟩
      simp only [ValidTag, hx] at ht1 ht2
      rcases ih with ⟨hxs, hcs⟩ | ⟨ys, ds, hys, hds, hrel⟩
      · exact Or.inl ⟨by simp [List.mapM_cons, hx, hxs], by simp [List.mapM_cons, hcs]⟩
      · exact Or.inr ⟨y :: ys, lc :: ds, by simp [List.mapM_cons, hx, hys],
          by simp [List.mapM_cons, hds],
          .cons ⟨ht1.1, bgvEffMsg_top_ok hx, ht1.2.1, ht1.2.2, ht2⟩ hrel⟩

private theorem validPair_of_phase {d t L : ℕ} (P : LeveledParams d t L) (s : Negacyclic ℤ d)
    {u' : TrackedMeta L} {mOut : Negacyclic (ZMod t) d} {c : Ciphertext d (P.q u'.level.val)}
    {v : Negacyclic ℤ d} (htop : bgvBudgetOk (P.q L) P.freshBd = true)
    (hf : bgvMinNoiseBd P u'.level ≤ u'.noiseBd)
    (hok : bgvBudgetOk (P.q u'.level.val) u'.noiseBd = true)
    (hph : c.phase (castPoly s) = castPoly v) (hm : castPoly (q := t) v = mOut)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ (u'.noiseBd : ℤ)) :
    ValidPair P s (some (u', mOut)) (some ⟨u', materializeCiphertext c⟩) := by
  have heff : bgvEffMsg P (some (u', mOut)) = some (u', mOut) := by
    simp [bgvEffMsg, bgvEffMeta_eq_self P htop hf hok]
  refine ⟨by simp [ValidTag, heff, hf, hok], ?_⟩
  simp only [heff, materializeCiphertext_eq]
  exact ⟨v, hph, hm, hv⟩

private theorem mapM_info_eq {d t L : ℕ} {P : LeveledParams d t L} {R : _ → _ → Prop}
    {ys : List (TrackedMeta L × Negacyclic (ZMod t) d)} {ds : List (LeveledCt d L P.q)}
    (hrel : List.Forall₂ (fun y lc => lc.info = y.1 ∧ R y lc) ys ds) :
    ds.map LeveledCt.info = ys.map Prod.fst :=
  List.ext_getElem (by simp [hrel.length_eq]) fun k h1 h2 => by
    simp only [List.getElem_map]
    exact ((List.forall₂_iff_get.mp hrel).2 k (by simpa using h2) (by simpa using h1)).1

private theorem validPair_eval_modSwitch {d t L : ℕ} (P : LeveledParams d t L)
    {s : Negacyclic ℤ d} (hs : ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    {p : TrackedMeta L × Negacyclic (ZMod t) d} {lc : LeveledCt d L P.q}
    (hr : lc.info = p.1) (hpos : 0 < p.1.level.val) {v : Negacyclic ℤ d}
    (hp : lc.ct.phase (castPoly (q := P.q lc.info.level.val) s) = castPoly v)
    (hm : castPoly (q := t) v = p.2) (hb : ∀ i : Fin d, |v.coeffs i| ≤ (lc.info.noiseBd : ℤ))
    {B : ℕ} (hB : B = modSwitchNoiseBound d t (P.q p.1.level.val)
      (P.q (p.1.level.val - 1)) P.secretBd p.1.noiseBd)
    (htop : bgvBudgetOk (P.q L) P.freshBd = true)
    (hf : bgvMinNoiseBd P ⟨p.1.level.val - 1, by omega⟩ ≤ B)
    (hok : bgvBudgetOk (P.q (p.1.level.val - 1)) B = true) :
    ValidPair P s (some (⟨⟨p.1.level.val - 1, by omega⟩, B⟩, p.2))
      (some ⟨⟨⟨p.1.level.val - 1, by omega⟩, B⟩, materializeCiphertext
        (BGV.modSwitch t (P.q lc.info.level.val) (P.q (p.1.level.val - 1)) lc.ct)⟩) := by
  have hℓ : lc.info.level.val = p.1.level.val := congrArg Fin.val (congrArg TrackedMeta.level hr)
  have hmod : P.q (p.1.level.val - 1) ≡ P.q lc.info.level.val [MOD t] := by
    simpa only [Nat.sub_add_cancel hpos, hℓ] using
      P.hq_mod (p.1.level.val - 1) (by have := p.1.level.isLt; omega)
  obtain ⟨v', hph', hm', hv'⟩ := modSwitch_phase_le_bound (by have := P.ht; omega)
    (P.hq_pos _ (Nat.lt_succ_iff.mp lc.info.level.isLt)) hmod hs lc.ct v p.2 hp hm
    (by simpa only [congrArg TrackedMeta.noiseBd hr] using hb)
  exact validPair_of_phase P s (u' := ⟨⟨p.1.level.val - 1, by omega⟩, B⟩) htop hf hok hph' hm'
    (fun i => by
      dsimp only
      rw [hB]
      simpa only [hℓ] using hv' i)

private theorem validPair_eval_bin {d t L : ℕ} (P : LeveledParams d t L) (s : Negacyclic ℤ d)
    {p₁ p₂ : TrackedMeta L × Negacyclic (ZMod t) d} {lc₁ lc₂ : LeveledCt d L P.q}
    {u' : TrackedMeta L} {B : ℕ}
    (hr₁ : lc₁.info = p₁.1) (hr₂ : lc₂.info = p₂.1)
    (hraw : (if p₁.1.level = p₂.1.level then some ⟨p₁.1.level, B⟩ else none) = some u')
    {v₁ v₂ : Negacyclic ℤ d}
    (hp₁ : lc₁.ct.phase (castPoly (q := P.q lc₁.info.level.val) s) = castPoly v₁)
    (hp₂ : lc₂.ct.phase (castPoly (q := P.q lc₂.info.level.val) s) = castPoly v₂)
    (hb₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ (lc₁.info.noiseBd : ℤ))
    (hb₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ (lc₂.info.noiseBd : ℤ))
    (htop : bgvBudgetOk (P.q L) P.freshBd = true)
    (hf : bgvMinNoiseBd P u'.level ≤ u'.noiseBd)
    (hok : bgvBudgetOk (P.q u'.level.val) u'.noiseBd = true)
    {mOut : Negacyclic (ZMod t) d}
    {f : ∀ ℓ : Fin (L + 1), Ciphertext d (P.q ℓ.val) → Ciphertext d (P.q ℓ.val) →
      Ciphertext d (P.q ℓ.val)}
    (hstep : ∀ (a b : Ciphertext d (P.q p₁.1.level.val)),
      a.phase (castPoly s) = castPoly v₁ → b.phase (castPoly s) = castPoly v₂ →
      (∀ i : Fin d, |v₁.coeffs i| ≤ (p₁.1.noiseBd : ℤ)) →
      (∀ i : Fin d, |v₂.coeffs i| ≤ (p₂.1.noiseBd : ℤ)) →
      ∃ v, (f p₁.1.level a b).phase (castPoly s) = castPoly v ∧ castPoly (q := t) v = mOut ∧
        ∀ i : Fin d, |v.coeffs i| ≤ (B : ℤ)) :
    ValidPair P s (some (u', mOut))
      (if h₁ : lc₁.info.level = u'.level then
        if h₂ : lc₂.info.level = u'.level then
          some ⟨u', materializeCiphertext (f u'.level (h₁ ▸ lc₁.ct) (h₂ ▸ lc₂.ct))⟩
        else none
      else none) := by
  split_ifs at hraw with hl
  cases hraw
  have h₁ : lc₁.info.level = p₁.1.level := congrArg TrackedMeta.level hr₁
  have h₂ : lc₂.info.level = p₁.1.level := (congrArg TrackedMeta.level hr₂).trans hl.symm
  simp only [h₁, h₂, ↓reduceDIte]
  obtain ⟨v, hph, hm, hv⟩ := hstep (h₁ ▸ lc₁.ct) (h₂ ▸ lc₂.ct)
    (cast_ct_phase (q := fun ℓ : Fin (L + 1) => P.q ℓ.val) h₁ s _ _ hp₁)
    (cast_ct_phase (q := fun ℓ : Fin (L + 1) => P.q ℓ.val) h₂ s _ _ hp₂)
    (by simpa only [congrArg TrackedMeta.noiseBd hr₁] using hb₁)
    (by simpa only [congrArg TrackedMeta.noiseBd hr₂] using hb₂)
  exact validPair_of_phase P s (u' := ⟨p₁.1.level, B⟩) htop hf hok hph hm hv

/-- Every supported homomorphic operation preserves `ValidPair` under `ValidEvalKeys`. -/
theorem validPair_eval {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {pk : LeveledEvalKeys d L P.q P.ksLen m} {s : Negacyclic ℤ d}
    (hk : ValidEvalKeys P auts pk s) (op : LeveledOp m)
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod t) d))}
    {cs : List (Option (LeveledCt d L P.q))}
    (hpair : List.Forall₂ (ValidPair P s) xs cs) :
    ValidPair P s (bgvLeveledEvalPlain P auts op xs) (bgvLeveledEvalCt P auts pk op cs) := by
  rcases mapM_pair_align P s hpair with ⟨hxs, hcs⟩ | ⟨ys, ds, hys, hds, hrel⟩
  · simp [bgvLeveledEvalPlain, bgvLeveledEvalCt, hxs, hcs, ValidPair, ValidTag, bgvEffMsg]
  have hmap : ds.map LeveledCt.info = ys.map Prod.fst := mapM_info_eq (P := P) hrel
  cases hst : bgvStepMeta P op (ys.map Prod.fst) with
  | none => simp [bgvLeveledEvalPlain, bgvLeveledEvalCt, hys, hds, hmap, hst,
      ValidPair, ValidTag, bgvEffMsg]
  | some u' =>
    obtain ⟨hraw, hok⟩ := (bgvStepMeta_some_iff P).mp hst
    have hf := bgvMinNoiseBd_le_of_bgvRawStep P
      (fun u hu => (List.mem_map.mp hu).elim fun _ ⟨hy, heq⟩ =>
        heq ▸ ⟨(hrel.exists_mem_of_mem hy).choose_spec.2.2.2.1,
          (hrel.exists_mem_of_mem hy).choose_spec.2.2.2.2.1⟩) hraw
    simp only [bgvLeveledEvalPlain, bgvLeveledEvalCt, hys, hds, hmap, hst,
      Option.bind_some, Option.map_some]
    match ys, ds, hrel with
    | [p], [lc], .cons ⟨hr, htop, _, _, v, hp, hm, hb⟩ .nil =>
      cases op with
      | modSwitch =>
        simp only [List.map_cons, List.map_nil, bgvRawStepMeta] at hraw
        split_ifs at hraw with hpos
        cases hraw
        exact validPair_eval_modSwitch P hk.1 hr hpos hp hm hb rfl htop hf hok
      | automorph j =>
        cases hraw
        have hℓ : lc.info.level = p.1.level := congrArg TrackedMeta.level hr
        simp only [hℓ, ↓reduceDIte]
        let : NeZero (P.q p.1.level.val) := ⟨P.q_ne_zero (Nat.lt_succ_iff.mp p.1.level.isLt)⟩
        obtain ⟨e_a, haut, hae⟩ := hk.2.2 p.1.level j
        obtain ⟨hph', hm', hbd'⟩ := automorphKeySwitch_phase_and_noise_le (P.b _) (P.ksLen _)
          P.kskBd p.1.noiseBd (P.hq_decomp _ (Nat.lt_succ_iff.mp p.1.level.isLt)) (auts j).val
          (auts j).property.1 (auts j).property.2 (castPoly s) (pk.autk _ j) e_a haut hae
          (hℓ ▸ lc.ct) v p.2 (cast_ct_phase (q := fun ℓ : Fin (L + 1) => P.q ℓ.val) hℓ s _ _ hp)
          hm
          (by simpa only [congrArg TrackedMeta.noiseBd hr] using hb)
        exact validPair_of_phase P s htop hf hok hph' hm' hbd'
      | add | sub | mulRelin => simp [bgvRawStepMeta] at hraw
    | [p₁, p₂], [_, _], .cons ⟨hr₁, htop, _, _, v₁, hp₁, hm₁, hb₁⟩
        (.cons ⟨hr₂, _, _, _, v₂, hp₂, hm₂, hb₂⟩ .nil) =>
      cases op with
      | add => exact validPair_eval_bin P s (f := fun _ => (· + ·)) hr₁ hr₂ hraw hp₁ hp₂
                 hb₁ hb₂ htop hf hok fun _ _ h₁ h₂ b₁ b₂ =>
                   ⟨_, add_phase_and_noise_le _ _ _ v₁ v₂ _ _ h₁ h₂ hm₁ hm₂ b₁ b₂⟩
      | sub => exact validPair_eval_bin P s (f := fun _ => (· - ·)) hr₁ hr₂ hraw hp₁ hp₂
                 hb₁ hb₂ htop hf hok fun _ _ h₁ h₂ b₁ b₂ => ⟨v₁ - v₂,
                   by rw [Ciphertext.phase_sub, h₁, h₂, map_sub], by rw [map_sub, hm₁, hm₂],
                   fun i => by
                     simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
                       (abs_sub _ _).trans (add_le_add (b₁ i) (b₂ i))⟩
      | mulRelin => exact validPair_eval_bin P s
                      (f := fun ℓ => mulRelin (P.b ℓ.val) (P.ksLen ℓ.val) (pk.rlk ℓ))
                      hr₁ hr₂ hraw hp₁ hp₂ hb₁ hb₂ htop hf hok fun _ _ h₁ h₂ b₁ b₂ => by
                        let : NeZero (P.q p₁.1.level.val) :=
                          ⟨P.q_ne_zero (Nat.lt_succ_iff.mp p₁.1.level.isLt)⟩
                        obtain ⟨e_r, hrlk, hre⟩ := hk.2.1 p₁.1.level
                        obtain ⟨hph, hm, hbd⟩ := mul_phase_and_noise_le (P.b _) (P.ksLen _)
                          P.kskBd _ _ (P.hq_decomp _ (Nat.lt_succ_iff.mp p₁.1.level.isLt))
                          (castPoly s) (pk.rlk _) e_r hrlk hre _ _ v₁ v₂ p₁.2 p₂.2 h₁ h₂ hm₁ hm₂
                          b₁ b₂
                        exact ⟨_, hph, hm, hbd⟩
      | modSwitch | automorph _ => simp [bgvRawStepMeta] at hraw
    | [], [], .nil | _ :: _ :: _ :: _, _ :: _ :: _ :: _, .cons _ (.cons _ (.cons _ _)) =>
      cases op <;> simp [bgvRawStepMeta] at hraw

/-- Computable check of the worst-case `ℓ_∞` modulus-switching quotient margin for BGV
bootstrapping at ring dimension `d`, plaintext modulus `p ^ e`, digit count `r`, level-`0`
modulus `q`, lifting modulus `q₀`, secret bound `secretBd`, and input phase bound `B_in`. -/
@[expose] def bgvRefreshMarginOk (d p e r q q₀ secretBd B_in : ℕ) : Bool :=
  decide (
    2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * (B_in : ℤ) +
      (q : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * secretBd)) / (2 * (q : ℤ))) +
      (q₀ : ℤ) * (1 + (d : ℤ) * secretBd) ≤
      2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))

/-- `bgvRefreshMarginOk` is antitone in the input phase bound `B_in`. -/
theorem bgvRefreshMarginOk_of_le {d p e r q q₀ secretBd B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (hm : bgvRefreshMarginOk d p e r q q₀ secretBd B₂ = true) :
    bgvRefreshMarginOk d p e r q q₀ secretBd B₁ = true := by
  have hmi := of_decide_eq_true hm
  by_cases hq : q = 0
  · subst hq
    simpa [bgvRefreshMarginOk] using hm
  · refine decide_eq_true (le_trans (add_le_add ?_ le_rfl) hmi)
    refine mul_le_mul_of_nonneg_left (Int.ediv_le_ediv (by positivity : (0 : ℤ) < 2 * q) ?_)
      (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by positivity)) le_rfl

/-- Preserve `ValidPair` after a top-level refresh producing output budget
`outBd ≥ bgvMinNoiseBd P (Fin.last L)` and an integer phase witness `v_out` matching `y.2`
modulo `t`. -/
theorem validPair_of_topRefresh {d t L outBd : ℕ} (P : LeveledParams d t L)
    (s : Negacyclic ℤ d) {x : Option (TrackedMeta L × Negacyclic (ZMod t) d)}
    {y : TrackedMeta L × Negacyclic (ZMod t) d}
    {ct_out : Ciphertext d (P.q (Fin.last L).val)}
    (hmin : bgvMinNoiseBd P (Fin.last L) ≤ outBd)
    (hx_e : bgvEffMsg P x = some y)
    (hok : bgvBudgetOk (P.q L) outBd = true)
    (hphase : ∃ v_out : Negacyclic ℤ d,
      ct_out.phase (castPoly (q := P.q (Fin.last L).val) s) = castPoly v_out ∧
      castPoly (q := t) v_out = y.2 ∧
      ∀ i : Fin d, |v_out.coeffs i| ≤ (outBd : ℤ)) :
    ValidPair P s (some (⟨Fin.last L, outBd⟩, y.2)) (some ⟨⟨Fin.last L, outBd⟩, ct_out⟩) := by
  have htop : bgvBudgetOk (P.q L) P.freshBd = true := bgvEffMsg_top_ok hx_e
  have hok' : bgvBudgetOk (P.q (Fin.last L).val) outBd = true := by
    simpa only [Fin.val_last] using hok
  have heff : bgvEffMsg P (some (⟨Fin.last L, outBd⟩, y.2)) =
      some (⟨Fin.last L, outBd⟩, y.2) := by
    simp only [bgvEffMsg, Option.bind_some,
      bgvEffMeta_eq_self P (u := ⟨Fin.last L, outBd⟩) htop hmin hok', Option.map_some]
  exact ⟨by simpa only [ValidTag, heff] using ⟨trivial, hmin, hok'⟩, heff.symm ▸ hphase⟩

/-- Generic `ValidPair` preservation for any unary refresh operation gated by `stepMeta`. -/
theorem validPair_eval_unaryRefresh {d t L : ℕ} (P : LeveledParams d t L)
    (s : Negacyclic ℤ d)
    (stepMeta : TrackedMeta L → Option (TrackedMeta L))
    (evalCt1 : LeveledCt d L P.q → Option (LeveledCt d L P.q))
    (hnone : ∀ lc, stepMeta lc.info = none → evalCt1 lc = none)
    (hstep : ∀ x y lc u', bgvEffMsg P x = some y → lc.info = y.1 →
      bgvMinNoiseBd P y.1.level ≤ y.1.noiseBd →
      bgvBudgetOk (P.q y.1.level.val) y.1.noiseBd = true →
      stepMeta y.1 = some u' →
      (∃ v : Negacyclic ℤ d,
        lc.ct.phase (castPoly (q := P.q lc.info.level.val) s) = castPoly v ∧
        castPoly (q := t) v = y.2 ∧
        ∀ i : Fin d, |v.coeffs i| ≤ (lc.info.noiseBd : ℤ)) →
      ValidPair P s (some (u', y.2)) (evalCt1 lc))
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod t) d))}
    {cs : List (Option (LeveledCt d L P.q))}
    (hpair : List.Forall₂ (ValidPair P s) xs cs) :
    ValidPair P s
      ((xs.mapM (bgvEffMsg P)).bind fun ys =>
        match ys with
        | [y] => (stepMeta y.1).map (·, y.2)
        | _ => none)
      (List.casesOn cs none fun c cs' => List.casesOn cs' (c.bind evalCt1) fun _ _ => none) := by
  cases hpair with
  | nil => simp [ValidPair, ValidTag, bgvEffMsg]
  | cons h1 h2 =>
    cases h2 with
    | cons _ _ =>
      rename_i x _ x₂ _ xs' _ _ _
      cases ha : bgvEffMsg P x with
      | none =>
        simp only [List.mapM_cons, ha, Option.bind_eq_bind, Option.bind_none]
        simp [ValidPair, ValidTag, bgvEffMsg]
      | some a =>
        cases hb : bgvEffMsg P x₂ with
        | none =>
          simp only [List.mapM_cons, ha, hb, Option.bind_eq_bind, Option.bind_some,
            Option.bind_none]
          simp [ValidPair, ValidTag, bgvEffMsg]
        | some b =>
          cases ht : List.mapM (bgvEffMsg P) xs' with
          | none =>
            simp only [List.mapM_cons, ha, hb, ht, Option.bind_eq_bind, Option.bind_some,
              Option.bind_none]
            simp [ValidPair, ValidTag, bgvEffMsg]
          | some l =>
            simp only [List.mapM_cons, ha, hb, ht, Option.bind_eq_bind, Option.bind_some]
            simp [ValidPair, ValidTag, bgvEffMsg]
    | nil =>
      obtain ⟨htag, hphx⟩ := h1
      rename_i x c
      cases c with
      | none =>
        cases hx_e : bgvEffMsg P x with
        | none =>
          simp only [List.mapM_cons, List.mapM_nil, hx_e, Option.bind_eq_bind, Option.bind_none,
            ValidPair, ValidTag]
          simp [bgvEffMsg]
        | some y => simp [ValidTag, hx_e] at htag
      | some lc =>
        cases hx_e : bgvEffMsg P x with
        | none => simp [ValidTag, hx_e] at htag
        | some y =>
          simp only [ValidTag, hx_e] at htag hphx
          simp only [List.mapM_cons, List.mapM_nil, hx_e, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some]
          cases hst : stepMeta y.1 with
          | none =>
            simp only [Option.map_none, hnone lc (htag.1 ▸ hst), ValidPair, ValidTag, bgvEffMsg]
            exact ⟨trivial, trivial⟩
          | some u' =>
            simp only [Option.map_some]
            exact hstep x y lc u' hx_e htag.1 htag.2.1 htag.2.2 hst hphx

/-- Exact decryption correctness for `bgvLeveledScheme`: whenever `ValidPair` holds and the
effective plaintext is `some (u, msg)`, decryption returns `PMF.pure (some msg)`. -/
theorem bgvLeveled_dec_eq_some {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    {s : Negacyclic ℤ d} {x : Option (TrackedMeta L × Negacyclic (ZMod t) d)}
    {ct : Option (LeveledCt d L P.q)} {u : TrackedMeta L} {msg : Negacyclic (ZMod t) d}
    (hp : ValidPair P s x ct) (heff : bgvEffMsg P x = some (u, msg)) :
    (bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw).dec s ct =
      PMF.pure (some msg) := by
  have htag := hp.1
  have hv := hp.2
  simp only [ValidTag, heff] at htag
  cases ct with
  | none => exact htag.elim
  | some lc =>
    rcases htag with ⟨hinfo, _, hok⟩
    simp only [heff] at hv
    obtain ⟨v, hph, hmod, hvb⟩ := hv
    simp only [bgvBudgetOk, decide_eq_true_eq] at hok
    have hok' : 2 * lc.info.noiseBd < P.q lc.info.level.val := by rwa [hinfo]
    dsimp only [bgvLeveledScheme]
    rw [decrypt_of_phase (castPoly s) lc.ct v msg hph hmod fun i => by
      have hi := hvb i
      omega]

/-! ### 4. Zero-Slack IND-CPA^D = IND-CPA Equivalence -/

/-- When `bgvBudgetOk (P.q L) P.freshBd = false`, normalization, encryption, and leveled
evaluation all collapse to `none`. -/
theorem bgvLeveled_all_none_of_top_bad {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hbad : bgvBudgetOk (P.q L) P.freshBd = false) :
    (∀ x : Option (TrackedMeta L × Negacyclic (ZMod t) d), bgvEffMsg P x = none) ∧
    (∀ pk s x ct, ct ∈ ((bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support → ct = none) ∧
    (∀ pk op cs, (∀ c ∈ cs, c = none) → bgvLeveledEvalCt P auts pk op cs = none) := by
  have heff_none : ∀ u : TrackedMeta L, bgvEffMeta P u = none := fun u => by
    simp [bgvEffMeta, hbad]
  refine ⟨fun x => by cases x with | none => rfl | some p => simp [bgvEffMsg, heff_none],
    fun pk s x ct hct => by
      dsimp only [bgvLeveledScheme] at hct
      cases x with
      | none => exact (PMF.mem_support_pure_iff _ _).mp hct
      | some p =>
        simp only [heff_none, PMF.support_pure, Set.mem_singleton_iff] at hct
        exact hct,
    fun pk op cs hcs => by
      cases cs with
      | nil => cases op <;> simp [bgvLeveledEvalCt, bgvStepMeta, bgvRawStepMeta]
      | cons c rest =>
        have hc : c = none := hcs c (by simp)
        subst hc
        simp [bgvLeveledEvalCt, List.mapM_cons]⟩

/-- Lift a state-entry relation `R` across `List.mapM` index lookup. -/
theorem forall₂_of_mapM_entries {M Ct : Type} {R : M → Ct → Prop} {b : Bool}
    {st : INDCPADState M Ct} {idxs : List ℕ} {es : List (INDCPADEntry M Ct)}
    (hst : ∀ e ∈ st.entries, R (if b then e.msg1 else e.msg0) e.ct)
    (hmap : idxs.mapM (fun i => st.entries[i]?) = some es) :
    List.Forall₂ R (es.map fun e' => if b then e'.msg1 else e'.msg0)
      (es.map INDCPADEntry.ct) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun e he => hst e (mem_of_mapM_getElem? hmap e he)))

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bgvLeveledScheme`. -/
theorem bgvLeveled_indCPADSmudgingContract {d t L m freshErrBd : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hfresh : bgvBudgetOk (P.q L) P.freshBd = true → t / 2 + t * freshErrBd ≤ P.freshBd)
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : bgvBudgetOk (P.q L) P.freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshErrBd : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)) :
    INDCPADSmudgingContract
      (bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw)
      (fun pk x => (bgvLeveledIdealDecComp P pk x).eval) (ValidState P auts) 0 :=
  { init := fun _ _ hkp =>
      ⟨validEvalKeys_of_keyGen P auts hs hrlk haut hkp, fun _ h => by cases h⟩
    enc := fun _ kp _ _ _ _ _ hst hct => ⟨hst.1, fun e he =>
      (List.mem_append.mp he).elim (hst.2 e) fun h =>
        (List.mem_singleton.mp h) ▸ validPair_enc P auts hfresh (fun _ => hst.1.1) herr
          kp.pk _ hct⟩
    eval := fun b _ _ _ op _ _ hst hmap => ⟨hst.1, fun e he =>
      (List.mem_append.mp he).elim (hst.2 e) fun h => by
        rw [List.mem_singleton.mp h]
        have hres := validPair_eval P auts hst.1 op (forall₂_of_mapM_entries hst.2 hmap)
        cases b <;> simpa [bgvLeveledScheme] using hres⟩
    dec := fun _ _ _ _ _ e hst hget heq => by
      have hp := hst.2 e (List.mem_of_getElem? hget)
      rw [heq, ite_self] at hp
      rcases heff : bgvEffMsg P e.msg1 with _ | p
      · rcases hct : e.ct with _ | lc
        · simp [bgvLeveledScheme, bgvLeveledIdealDecComp, heff, heq, CloseTo.refl]
        · exact False.elim (by
            have htag := hp.1
            simp only [ValidTag, heff, hct] at htag)
      · rw [bgvLeveled_dec_eq_some P auts _ _ _ _ hp heff]
        simp [bgvLeveledIdealDecComp, heff, heq, CloseTo.refl] }

private theorem bgvLeveled_outOfBudgetContract {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hbad : bgvBudgetOk (P.q L) P.freshBd = false) :
    INDCPADSmudgingContract
      (bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw)
      (fun pk x => (bgvLeveledIdealDecComp P pk x).eval)
      (fun _ _ _ st => ∀ e ∈ st.entries, e.ct = none) 0 where
  init _ _ _ _ h := by simp at h
  enc _ kp _ _ _ _ _ hst hct e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      exact (bgvLeveled_all_none_of_top_bad P auts secretLaw errLaw rlkErrLaw autErrLaw hbad).2.1
        kp.pk kp.sk _ _ hct
  eval _ kp _ st op idxs es hst hmap e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      refine (bgvLeveled_all_none_of_top_bad P auts secretLaw errLaw rlkErrLaw autErrLaw hbad).2.2
        kp.pk op _ fun c hc => ?_
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
      exact hst entry (mem_of_mapM_getElem? hmap entry hentry)
  dec _ kp _ _ _ e hst hget _ := by
    have hnone := hst e (List.mem_of_getElem? hget)
    have heff := (bgvLeveled_all_none_of_top_bad P auts secretLaw errLaw rlkErrLaw autErrLaw hbad).1
    simp [bgvLeveledScheme, bgvLeveledIdealDecComp, hnone, heff, CloseTo.refl]

/-- Exact zero-slack `IND-CPA^D` = `IND-CPA` game equivalence: for every (even unbounded)
adversary `A` and challenge bit `b`, the real `IND-CPA^D` game of `bgvLeveledScheme` equals the
passive `IND-CPA` game of `toPassiveAdversary` identically. -/
theorem indCPADRealGame_bgvLeveled_eq_indCPAGame {d t L m freshErrBd : ℕ}
    (P : LeveledParams d t L) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : bgvBudgetOk (P.q L) P.freshBd = true →
      LeveledLawBounds P freshErrBd secretLaw errLaw rlkErrLaw autErrLaw)
    (b : Bool)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod t) d))
      (Option (LeveledCt d L P.q)) (LeveledEvalKeys d L P.q P.ksLen m) (LeveledOp m)
      (Option (Negacyclic (ZMod t) d))) :
    let S := bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bgvLeveledIdealDecComp P) A) := by
  intro S
  refine (?_ : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bgvLeveledIdealDecComp P pk x).eval) b A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bgvLeveledIdealDecComp P) b A)
  cases hok : bgvBudgetOk (P.q L) P.freshBd with
  | false =>
    exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
      (bgvLeveled_outOfBudgetContract P auts secretLaw errLaw rlkErrLaw autErrLaw hok) A
  | true =>
    have hbd := hb hok
    exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
      (bgvLeveled_indCPADSmudgingContract P auts secretLaw errLaw rlkErrLaw autErrLaw
        (fun _ => hbd.fresh_phase_le) hbd.secret_le (fun _ => hbd.err_le) hbd.rlk_le hbd.aut_le) A

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bgvLeveledScheme`. -/
theorem indCPADAdvantage_bgvLeveled_eq_indCPAAdvantage {d t L m freshErrBd : ℕ}
    (P : LeveledParams d t L) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : bgvBudgetOk (P.q L) P.freshBd = true →
      LeveledLawBounds P freshErrBd secretLaw errLaw rlkErrLaw autErrLaw)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod t) d))
      (Option (LeveledCt d L P.q)) (LeveledEvalKeys d L P.q P.ksLen m) (LeveledOp m)
      (Option (Negacyclic (ZMod t) d))) :
    let S := bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvLeveledIdealDecComp P) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bgvLeveled_eq_indCPAGame P auts secretLaw errLaw rlkErrLaw
      autErrLaw hb _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bgvLeveledScheme`. -/
theorem indCPADGuessGame_bgvLeveled_eq_indCPAGuessGame {d t L m freshErrBd : ℕ}
    (P : LeveledParams d t L) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : bgvBudgetOk (P.q L) P.freshBd = true →
      LeveledLawBounds P freshErrBd secretLaw errLaw rlkErrLaw autErrLaw)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod t) d))
      (Option (LeveledCt d L P.q)) (LeveledEvalKeys d L P.q P.ksLen m) (LeveledOp m)
      (Option (Negacyclic (ZMod t) d))) :
    let S := bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain (bgvLeveledIdealDecComp P) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bgvLeveled_eq_indCPAGame P auts secretLaw errLaw rlkErrLaw autErrLaw hb]

/-! ### 5. Sharpness: Exact `Adv = 1` Unguarded BGV Attack -/

/-- Unguarded leveled BGV `ApproxHEScheme`: identical key generation, top-level uniform-mask
`BGV.encrypt`, homomorphic operations (retaining only the level index
`Σ ℓ : Fin (L + 1), Ciphertext d (P.q ℓ.val)`), and exact `BGV.decrypt`, without the noise-budget
gate (returning `0` / `⟨Fin.last L, ⟨0, 0⟩⟩` on invalid arity, level mismatch, or level-`0`
`modSwitch`). -/
@[expose] noncomputable def bgvUnguardedScheme {d t L m : ℕ} (P : LeveledParams d t L)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod t) d) (Σ ℓ : Fin (L + 1), Ciphertext d (P.q ℓ.val))
      (LeveledEvalKeys d L P.q P.ksLen m) (Negacyclic ℤ d)
      (LeveledOp m) (Negacyclic (ZMod t) d) where
  keyGen := bgvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s msg :=
    letI : NeZero (P.q (Fin.last L).val) :=
      ⟨P.q_ne_zero (Nat.lt_succ_iff.mp (Fin.last L).isLt)⟩
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod (P.q (Fin.last L).val)) d)).bind fun a =>
      errLaw.map fun e => ⟨Fin.last L, encrypt t (castPoly s) a e msg⟩
  evalPlain op xs :=
    match op, xs with
    | .add, [m₁, m₂] => m₁ + m₂
    | .sub, [m₁, m₂] => m₁ - m₂
    | .mulRelin, [m₁, m₂] => m₁ * m₂
    | .modSwitch, [m₁] => m₁
    | .automorph j, [m₁] => galoisAutomorph (auts j).val (auts j).property.1 m₁
    | _, _ => 0
  evalCt pk op cs :=
    let dflt : Σ ℓ : Fin (L + 1), Ciphertext d (P.q ℓ.val) := ⟨Fin.last L, ⟨0, 0⟩⟩
    match op, cs with
    | .add, [⟨ℓ₁, c₁⟩, ⟨ℓ₂, c₂⟩] =>
        if h : ℓ₂ = ℓ₁ then ⟨ℓ₁, materializeCiphertext (c₁ + (h ▸ c₂))⟩ else dflt
    | .sub, [⟨ℓ₁, c₁⟩, ⟨ℓ₂, c₂⟩] =>
        if h : ℓ₂ = ℓ₁ then ⟨ℓ₁, materializeCiphertext (c₁ - (h ▸ c₂))⟩ else dflt
    | .mulRelin, [⟨ℓ₁, c₁⟩, ⟨ℓ₂, c₂⟩] =>
        if h : ℓ₂ = ℓ₁ then
          ⟨ℓ₁, materializeCiphertext
            (mulRelin (P.b ℓ₁.val) (P.ksLen ℓ₁.val) (pk.rlk ℓ₁) c₁ (h ▸ c₂))⟩
        else dflt
    | .modSwitch, [⟨ℓ, c⟩] =>
        if h : 0 < ℓ.val then
          let ℓ' : Fin (L + 1) := ⟨ℓ.val - 1, by omega⟩
          ⟨ℓ', materializeCiphertext (BGV.modSwitch t (P.q ℓ.val) (P.q ℓ'.val) c)⟩
        else dflt
    | .automorph j, [⟨ℓ, c⟩] =>
        ⟨ℓ, materializeCiphertext
          (automorphKeySwitch (P.b ℓ.val) (P.ksLen ℓ.val)
            (auts j).val (auts j).property.1 (pk.autk ℓ j) c)⟩
    | _, _ => dflt
  dec s lc := PMF.pure (decrypt t (castPoly (q := P.q lc.1.val) s) lc.2)

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `t = 2`: queries `Enc(0, 1)`,
adds entry `0` to itself (so `msg0 = 0 + 0 = 0 = 1 + 1 = msg1`), queries `Dec(1)`, and outputs
whether coefficient `0` of the decrypted polynomial is nonzero. -/
@[expose] def bgvAddWrapAttackAdv {d L m : ℕ} {q ksLen : ℕ → ℕ} (hd : 0 < d) :
    INDCPADAdversary (Negacyclic (ZMod 2) d) (Σ ℓ : Fin (L + 1), Ciphertext d (q ℓ.val))
      (LeveledEvalKeys d L q ksLen m) (LeveledOp m) (Negacyclic (ZMod 2) d) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod 2) d) 1)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.add : LeveledOp m) [0, 0])
    let y ← ProbOracleComp.query (INDCPADQuery.dec 1)
    return match y with
      | some msg => decide (msg.coeffs ⟨0, hd⟩ ≠ 0)
      | none => false

/-- `bgvAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_bgvAddWrapAttackAdv {d L m : ℕ} {q ksLen : ℕ → ℕ} (hd : 0 < d) :
    DecQueryBounded (bgvAddWrapAttackAdv (L := L) (m := m) (q := q) (ksLen := ksLen) hd) 1 := by
  intro _
  unfold bgvAddWrapAttackAdv
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) _ (0 + (0 + (1 + 0)))
  refine OracleComp.IsCostBounded.bind
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)) fun _ =>
    OracleComp.IsCostBounded.bind
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval _ _)) fun _ =>
    OracleComp.IsCostBounded.bind
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec _)) fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private theorem indCPADRealGame_bgvUnguarded_attack {d L m : ℕ} (hd : 0 < d)
    (P : LeveledParams d 2 L) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support,
      (((4 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod (P.q L)).valMinAbs : ZMod 2) = 0 ∧
      (((2 + 4 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod (P.q L)).valMinAbs : ZMod 2) = 1)
    (b : Bool) :
    indCPADRealGame (bgvUnguardedScheme P auts secretLaw errLaw rlkErrLaw autErrLaw) b
      (bgvAddWrapAttackAdv hd) = PMF.pure b := by
  have hone : (1 : Negacyclic (ZMod 2) d) + 1 = 0 := by
    ext i
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_one, Negacyclic.coeffs_zero,
      Pi.add_apply, Pi.zero_apply]
    split_ifs <;> decide
  have hdec (s : Negacyclic ℤ d) (a : Negacyclic (ZMod (P.q (Fin.last L).val)) d)
      (e : Negacyclic ℤ d) (hm : e ∈ errLaw.support) :
      decide ((decrypt 2 (castPoly s) (materializeCiphertext
        (encrypt 2 (castPoly s) a e (if b then 1 else 0) +
          encrypt 2 (castPoly s) a e (if b then 1 else 0)))).coeffs ⟨0, hd⟩ ≠ 0) = b := by
    rw [materializeCiphertext_eq, decrypt, Ciphertext.phase_add, phase_encrypt, ← map_add]
    have hc1 : (centerLiftPoly (1 : Negacyclic (ZMod 2) d)).coeffs ⟨0, hd⟩ = 1 := by
      rw [coeffs_centerLiftPoly, Negacyclic.coeffs_one]
      simp only [↓reduceIte]
      decide
    have hc0 : (centerLiftPoly (0 : Negacyclic (ZMod 2) d)).coeffs ⟨0, hd⟩ = 0 := by
      rw [coeffs_centerLiftPoly, Negacyclic.coeffs_zero]
      rfl
    let mb : Negacyclic (ZMod 2) d := if b then 1 else 0
    have hph0 : ((castPoly (q := P.q L)
        ((centerLiftPoly mb + (2 : ℤ) • e) + (centerLiftPoly mb + (2 : ℤ) • e))).coeffs
          ⟨0, hd⟩) =
        if b then ((2 + 4 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod (P.q L))
        else ((4 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod (P.q L)) := by
      cases b <;>
        simp only [mb, Bool.false_eq_true, ↓reduceIte, castPoly, coeffs_mapPoly,
          Int.coe_castRingHom, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hc0, hc1, Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;>
        ring
    have hcast_eq : (castPoly (q := 2) (centerLiftPoly (castPoly (q := P.q L)
        ((centerLiftPoly mb + (2 : ℤ) • e) + (centerLiftPoly mb + (2 : ℤ) • e))))).coeffs ⟨0, hd⟩ =
        if b then (1 : ZMod 2) else 0 := by
      rw [coeffs_mapPoly, coeffs_centerLiftPoly, hph0]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.coe_castRingHom,
        (he e hm).1, (he e hm).2]
    change decide ((castPoly (q := 2) (centerLiftPoly (castPoly (q := P.q L)
        ((centerLiftPoly mb + (2 : ℤ) • e) + (centerLiftPoly mb + (2 : ℤ) • e))))).coeffs
          ⟨0, hd⟩ ≠ 0) = b
    rw [hcast_eq]
    cases b <;> decide
  unfold indCPADRealGame bgvAddWrapAttackAdv
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    indCPADOracle, bgvUnguardedScheme, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, List.map_cons, List.map_nil, add_zero, hone, ↓reduceIte,
    ↓reduceDIte, List.nil_append, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  exact (Probability.PMF.bind_congr_on_support _ _ _ fun e hm =>
    congrArg PMF.pure (hdec kp.sk a e hm)).trans (PMF.bind_const _ _)

/-- Sharpness: removing the noise-budget gate breaks `IND-CPA^D` with exact advantage `1` in a
single legal decryption query (`Enc(0, 1)`, `Eval(.add, [0, 0])`, `Dec(1)`), under full uniform
masks and arbitrary `secretLaw`, `rlkErrLaw`, and `autErrLaw`. -/
theorem indCPADAdvantage_bgvUnguarded_eq_one {d L m : ℕ} (hd : 0 < d)
    (P : LeveledParams d 2 L) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support,
      (((4 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod (P.q L)).valMinAbs : ZMod 2) = 0 ∧
      (((2 + 4 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod (P.q L)).valMinAbs : ZMod 2) = 1) :
    indCPADAdvantage (bgvUnguardedScheme P auts secretLaw errLaw rlkErrLaw autErrLaw)
      (bgvAddWrapAttackAdv hd) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_bgvUnguarded_attack hd P auts secretLaw errLaw rlkErrLaw autErrLaw he false,
    indCPADRealGame_bgvUnguarded_attack hd P auts secretLaw errLaw rlkErrLaw autErrLaw he true]
  simp [Game.advantage, Game.succProbability]

/-! ### 6. Concrete Non-Degenerate Witnesses -/

private def witAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} :=
  fun _ => ⟨3, by decide, by decide⟩

private def witParams : LeveledParams 2 3 1 where
  q := fun ℓ => if ℓ = 0 then 4093 else 65533
  b := fun _ => 4
  ksLen := fun ℓ => if ℓ = 0 then 3 else 4
  freshBd := 4
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos := fun ℓ _ => by by_cases h : ℓ = 0 <;> simp [h]
  hq_mono := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_mod := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_decomp := fun ℓ hℓ => by
    rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> decide

-- Witness 1 (Budget-gated `L = 1` leveled BGV): `d = 2`, `t = 3`, `q 0 = 4093`, `q 1 = 65533`,
-- nonzero secret `s = ![1, -1]` (`s ^ 2 ≠ s`), nonzero masks `a₁ = ![67, 89]`, `a₂ = ![101, 131]`
-- (`a₁ * a₂ ≠ 0`, exercising `rlk`), nonzero fresh/RLK/automorphism errors, running
-- `mulRelin → modSwitch (noise 392 → 29) → add (with modSwitch c₂) → automorph τ_3` with
-- nontrivial `τ_3`, exact decryption of `mOut ≠ 0` at final budget `304` (`608 < 4093`), and
-- exact `indCPADAdvantage = indCPAAdvantage`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    let er : ∀ ℓ : Fin 2, Fin (witParams.ksLen ℓ.val) → Negacyclic ℤ 2 :=
      fun _ _ => Negacyclic.ofCoeffs ![-1, 1]
    let ar : ∀ ℓ : Fin 2, Fin (witParams.ksLen ℓ.val) → Negacyclic (ZMod (witParams.q ℓ.val)) 2 :=
      fun _ j => Negacyclic.ofCoeffs ![(j.val + 5 : ℕ), 7]
    let aa : ∀ ℓ : Fin 2, Fin (witParams.ksLen ℓ.val) → Negacyclic (ZMod (witParams.q ℓ.val)) 2 :=
      fun _ j => Negacyclic.ofCoeffs ![11, (j.val + 3 : ℕ)]
    let pk : LeveledEvalKeys 2 1 witParams.q witParams.ksLen 1 :=
      ⟨fun ℓ => kskEncrypt (witParams.b ℓ.val) (castPoly s) (castPoly s ^ 2) (ar ℓ)
          (fun r => (3 : ℤ) • er ℓ r),
       fun ℓ _ => kskEncrypt (witParams.b ℓ.val) (castPoly s)
          (galoisAutomorph 3 (by decide) (castPoly s)) (aa ℓ) (fun r => (3 : ℤ) • er ℓ r)⟩
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 0]
    let u0 : TrackedMeta 1 := ⟨Fin.last 1, 4⟩
    let a₁ : Negacyclic (ZMod (witParams.q 1)) 2 := Negacyclic.ofCoeffs ![67, 89]
    let a₂ : Negacyclic (ZMod (witParams.q 1)) 2 := Negacyclic.ofCoeffs ![101, 131]
    let c₁ : LeveledCt 2 1 witParams.q := ⟨u0, encrypt 3 (castPoly s) a₁ e₁ m₁⟩
    let c₂ : LeveledCt 2 1 witParams.q := ⟨u0, encrypt 3 (castPoly s) a₂ e₂ m₂⟩
    let S := bgvLeveledScheme witParams witAuts (PMF.pure s) (PMF.pure e₁)
      (PMF.pure (Negacyclic.ofCoeffs ![-1, 1])) (fun _ => PMF.pure (Negacyclic.ofCoeffs ![-1, 1]))
    let mOut := galoisAutomorph 3 (by decide) (m₁ * m₂ + m₂)
    let xMul := bgvLeveledEvalPlain witParams witAuts .mulRelin [some (u0, m₁), some (u0, m₂)]
    let xSw := bgvLeveledEvalPlain witParams witAuts .modSwitch [xMul]
    let xSw2 := bgvLeveledEvalPlain witParams witAuts .modSwitch [some (u0, m₂)]
    let xAdd := bgvLeveledEvalPlain witParams witAuts .add [xSw, xSw2]
    let xAut := bgvLeveledEvalPlain witParams witAuts (.automorph 0) [xAdd]
    let cMul := bgvLeveledEvalCt witParams witAuts pk .mulRelin [some c₁, some c₂]
    let cSw := bgvLeveledEvalCt witParams witAuts pk .modSwitch [cMul]
    let cSw2 := bgvLeveledEvalCt witParams witAuts pk .modSwitch [some c₂]
    let cAdd := bgvLeveledEvalCt witParams witAuts pk .add [cSw, cSw2]
    let cAut := bgvLeveledEvalCt witParams witAuts pk (.automorph 0) [cAdd]
    s ^ 2 ≠ s ∧ a₁ * a₂ ≠ 0 ∧ mOut ≠ m₁ * m₂ + m₂ ∧ mOut ≠ 0 ∧
      xMul = some (⟨1, 392⟩, m₁ * m₂) ∧ xSw = some (⟨0, 29⟩, m₁ * m₂) ∧
      xAut = some (⟨0, 304⟩, mOut) ∧ S.dec s cAut = PMF.pure (some mOut) ∧
      ∀ A, indCPADAdvantage S A =
        indCPAAdvantage S
          (toPassiveAdversary S.evalPlain (bgvLeveledIdealDecComp witParams) A) := by
  intro s e₁ e₂ er ar aa pk m₁ m₂ u0 a₁ a₂ c₁ c₂ S mOut xMul xSw xSw2 xAdd xAut cMul cSw cSw2
    cAdd cAut
  have hs : ∀ i, |s.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₁ : ∀ i, |e₁.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₂ : ∀ i, |e₂.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have her : ∀ ℓ r i, |(er ℓ r).coeffs i| ≤ (1 : ℤ) := fun _ _ i => by fin_cases i <;> decide
  have hk : ValidEvalKeys witParams witAuts pk s :=
    ⟨hs, fun ℓ => ⟨er ℓ, isKSK_kskEncrypt _ _ _ (ar ℓ) _, her ℓ⟩,
      fun ℓ _ => ⟨er ℓ, isKSK_kskEncrypt _ _ _ (aa ℓ) _, her ℓ⟩⟩
  have hp₁ : ValidPair witParams s (some (u0, m₁)) (some c₁) :=
    ⟨⟨rfl, le_rfl, by decide⟩, centerLiftPoly m₁ + (3 : ℤ) • e₁, phase_encrypt 3 _ _ e₁ m₁,
      by
        rw [map_add, castPoly_centerLiftPoly]
        ext i
        fin_cases i <;> decide,
      fun i => (abs_encrypt_phase_le m₁ he₁ i).trans (by decide)⟩
  have hp₂ : ValidPair witParams s (some (u0, m₂)) (some c₂) :=
    ⟨⟨rfl, le_rfl, by decide⟩, centerLiftPoly m₂ + (3 : ℤ) • e₂, phase_encrypt 3 _ _ e₂ m₂,
      by
        rw [map_add, castPoly_centerLiftPoly]
        ext i
        fin_cases i <;> decide,
      fun i => (abs_encrypt_phase_le m₂ he₂ i).trans (by decide)⟩
  have hpAut : ValidPair witParams s xAut cAut :=
    validPair_eval witParams witAuts hk (.automorph 0)
      (.cons (validPair_eval witParams witAuts hk .add
        (.cons (validPair_eval witParams witAuts hk .modSwitch
          (.cons (validPair_eval witParams witAuts hk .mulRelin
            (.cons hp₁ (.cons hp₂ .nil))) .nil))
        (.cons (validPair_eval witParams witAuts hk .modSwitch (.cons hp₂ .nil)) .nil))) .nil)
  have hxMul : xMul = some (⟨1, 392⟩, m₁ * m₂) := by decide
  have hxSw : xSw = some (⟨0, 29⟩, m₁ * m₂) := by
    change bgvLeveledEvalPlain witParams witAuts .modSwitch [xMul] =
      some (⟨0, 29⟩, m₁ * m₂)
    rw [hxMul]
    decide
  have hxAut : xAut = some (⟨0, 304⟩, mOut) := by
    change bgvLeveledEvalPlain witParams witAuts (.automorph 0)
      [bgvLeveledEvalPlain witParams witAuts .add [xSw, xSw2]] = some (⟨0, 304⟩, mOut)
    rw [hxSw, show xSw2 = some (⟨0, 5⟩, m₂) by decide]
    decide
  have hdec : S.dec s cAut = PMF.pure (some mOut) := by
    dsimp only [S]
    exact bgvLeveled_dec_eq_some (x := xAut) (ct := cAut) (u := ⟨0, 304⟩) (msg := mOut)
      witParams witAuts (PMF.pure s) (PMF.pure e₁) (PMF.pure (Negacyclic.ofCoeffs ![-1, 1]))
      (fun _ => PMF.pure (Negacyclic.ofCoeffs ![-1, 1])) hpAut
      (by
        rw [hxAut]
        decide)
  exact ⟨by decide, by decide, by decide, by decide, hxMul, hxSw, hxAut, hdec, fun A =>
    indCPADAdvantage_bgvLeveled_eq_indCPAAdvantage witParams witAuts _ _ _ _
      (fun _ => ⟨by decide, fun _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ hs,
        fun _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ he₁,
        fun _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ her 0 ⟨0, by decide⟩,
        fun _ _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ her 0 ⟨0, by decide⟩⟩) A⟩

-- Witness 2 (Exact `Adv = 1` unguarded BGV attack): non-constant odd chain `q 0 = 17`, `q 1 = 19`
-- (`t = 2`, `d = 2`), uniform nonzero `±1` secret/key-error laws, `errLaw` supported on `![2, -1]`
-- (every fresh encryption decrypts cleanly since `2 * (2 / 2 + 2 * 2) = 10 < 19`), and
-- `bgvAddWrapAttackAdv` achieves `indCPADAdvantage = 1` in `1` decryption query.
private example :
    let P : LeveledParams 2 2 1 :=
      { q := fun ℓ => if ℓ = 0 then 17 else 19, b := fun _ => 5, ksLen := fun _ => 1,
        freshBd := 5, kskBd := 1, secretBd := 1, ht := by decide,
        hq_pos := fun ℓ _ => by by_cases h : ℓ = 0 <;> simp [h],
        hq_mono := fun ℓ hℓ => by
          have : ℓ = 0 := by omega
          subst this
          decide,
        hq_mod := fun ℓ hℓ => by
          have : ℓ = 0 := by omega
          subst this
          decide,
        hq_decomp := fun ℓ hℓ => by rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> decide }
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let U := bgvUnguardedScheme P witAuts sLaw (PMF.pure e₀) sLaw (fun _ => sLaw)
    (∀ s a m, decrypt 2 (castPoly (q := P.q 1) s) (encrypt 2 (castPoly s) a e₀ m) = m) ∧
      bgvBudgetOk (P.q 1) 10 = false ∧
      DecQueryBounded (bgvAddWrapAttackAdv (d := 2) (L := 1) (m := 1)
        (q := P.q) (ksLen := P.ksLen) (by decide)) 1 ∧
      indCPADAdvantage U (bgvAddWrapAttackAdv (by decide)) = 1 := by
  intro P sLaw e₀ U
  refine ⟨fun s a m => decrypt_encrypt (B_e := 2) (castPoly s) a e₀ m
      (fun i => by fin_cases i <;> decide) (by decide),
    by decide, decQueryBounded_bgvAddWrapAttackAdv (by decide),
    indCPADAdvantage_bgvUnguarded_eq_one (by decide) P witAuts sLaw (PMF.pure e₀) sLaw
      (fun _ => sLaw) fun e he => by
        rw [(PMF.mem_support_pure_iff _ _).mp he]
        exact ⟨by decide, by decide⟩⟩

-- Witness 3 (Out-of-budget guard boundary): when `bgvBudgetOk (P.q L) P.freshBd = false`
-- (here `q 0 = 5`, `freshBd = 3`, so `2 * 3 = 6 ≥ 5`), exact advantage equality holds for all
-- (even unbounded) secret and error laws.
private example :
    let P : LeveledParams 1 2 0 :=
      { q := fun _ => 5, b := fun _ => 3, ksLen := fun _ => 1, freshBd := 3, kskBd := 1,
        secretBd := 1, ht := by decide, hq_pos := fun _ _ => by decide,
        hq_mono := fun _ h => by omega, hq_mod := fun _ h => by omega,
        hq_decomp := fun _ _ => by decide }
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 1} := fun _ => ⟨1, by decide, by decide⟩
    bgvBudgetOk (P.q 0) P.freshBd = false ∧
      ∀ (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ 1))
        (autErrLaw : Fin 1 → PMF (Negacyclic ℤ 1)) A,
        let S := bgvLeveledScheme P auts secretLaw errLaw rlkErrLaw autErrLaw
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvLeveledIdealDecComp P) A) :=
  ⟨by decide, fun _ _ _ _ A => indCPADAdvantage_bgvLeveled_eq_indCPAAdvantage (freshErrBd := 0)
    _ _ _ _ _ _ (fun h => absurd h (by decide)) A⟩

private def witSubFreshParams : LeveledParams 2 3 1 where
  q := fun ℓ => if ℓ = 0 then 31 else 310
  b := fun _ => 5
  ksLen := fun _ => 2
  freshBd := 16
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos := fun ℓ _ => by by_cases h : ℓ = 0 <;> simp [h]
  hq_mono := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_mod := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_decomp := fun ℓ hℓ => by rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> decide

-- Witness 4 (Sub-`2 * P.freshBd` modulus switching and level-`0` addition boundary):
-- `q 0 = 31 ≤ 2 * 16 = 32`, `q 1 = 310`, `freshBd = 16`, `freshErrBd = 5`. Fresh encryptions at
-- `uTop = ⟨1, 16⟩` modulus-switch to exact tag `⟨0, 7⟩` (`2 * 7 = 14 < 31`), level-`0` addition
-- produces `some (⟨0, 14⟩, m₁ + m₂)` (`2 * 14 = 28 < 31`) and decrypts to `some (m₁ + m₂)`, while
-- direct fresh encryption at `⟨0, 16⟩` (`32 ≥ 31`) and triple addition (`42 ≥ 31`) reject (`none`).
private example :
    let P := witSubFreshParams
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![5, -4]
    let er : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 1]
    let S := bgvLeveledScheme P witAuts (PMF.pure s) (PMF.pure e₀) (PMF.pure er)
      (fun _ => PMF.pure er)
    let uTop : TrackedMeta 1 := ⟨Fin.last 1, 16⟩
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 2]
    let xSw₁ := S.evalPlain .modSwitch [some (uTop, m₁)]
    let xSw₂ := S.evalPlain .modSwitch [some (uTop, m₂)]
    let xAdd := S.evalPlain .add [xSw₁, xSw₂]
    P.q 0 ≤ 2 * P.freshBd ∧
      xSw₁ = some (⟨0, 7⟩, m₁) ∧
      xAdd = some (⟨0, 14⟩, m₁ + m₂) ∧
      S.enc ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩⟩ s
        (some (⟨0, 16⟩, m₁)) = PMF.pure none ∧
      S.evalPlain .add [xAdd, xSw₁] = none ∧
      ∀ kp ∈ S.keyGen.support,
        ∀ c₁ ∈ (S.enc kp.pk kp.sk (some (uTop, m₁))).support,
        ∀ c₂ ∈ (S.enc kp.pk kp.sk (some (uTop, m₂))).support,
          S.dec kp.sk (S.evalCt kp.pk .add
            [S.evalCt kp.pk .modSwitch [c₁], S.evalCt kp.pk .modSwitch [c₂]]) =
            PMF.pure (some (m₁ + m₂)) := by
  intro P s e₀ er S uTop m₁ m₂ xSw₁ xSw₂ xAdd
  have hs : ∀ i, |s.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₀ : ∀ i, |e₀.coeffs i| ≤ (5 : ℤ) := fun i => by fin_cases i <;> decide
  have her : ∀ i, |er.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have hxSw₁ : xSw₁ = some (⟨0, 7⟩, m₁) := by decide
  have hxAdd : xAdd = some (⟨0, 14⟩, m₁ + m₂) := by decide
  refine ⟨by decide, hxSw₁, hxAdd, ?_, by decide, fun kp hkp c₁ hc₁ c₂ hc₂ => ?_⟩
  · have hnone : bgvEffMeta P ⟨0, 16⟩ = none := by decide
    simp [S, bgvLeveledScheme, hnone]
  · have hk : ValidEvalKeys P witAuts kp.pk kp.sk :=
      validEvalKeys_of_keyGen P witAuts
        (fun _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ hs)
        (fun _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ her)
        (fun _ _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ her) hkp
    have hp₁ := validPair_enc P witAuts (freshErrBd := 5) (fun _ => by decide) (fun _ => hk.1)
      (fun _ _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ he₀) kp.pk _ hc₁
    have hp₂ := validPair_enc P witAuts (freshErrBd := 5) (fun _ => by decide) (fun _ => hk.1)
      (fun _ _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ he₀) kp.pk _ hc₂
    have hpAdd := validPair_eval P witAuts hk .add
      (.cons (validPair_eval P witAuts hk .modSwitch (.cons hp₁ .nil))
        (.cons (validPair_eval P witAuts hk .modSwitch (.cons hp₂ .nil)) .nil))
    exact bgvLeveled_dec_eq_some P witAuts _ _ _ _ hpAdd (by
      change bgvEffMsg P xAdd = some (⟨0, 14⟩, m₁ + m₂)
      rw [hxAdd]
      decide)

end Cslib.Crypto.RLWE.BGV
