/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
public import CslibFrontier.Crypto.Computational.Kilian.MicaliRaw
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedBy
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Concrete query-bounded ROM soundness and tradeoffs for Micali's CS proofs

Unregistered `Game.SuccWithin` packaging and `(m, σ)` parameter calibration on top of
`MicaliSoundness` and `MicaliRaw` (the unsalted two-channel ROM adaptation of `[Micali2000]` and
`[ChiesaYogev2024]`, Construction 21.1.1 and Theorem 21.2.1, printed pp. 239-242) over
`MicaliBudget` (budgeted on supported replies of `micaliOracleDist V (σ n) (m n)`), achieving
`(2⁻¹) ^ κ` soundness error, together with both the legacy zero-query `m = 1` `fsGrindProver`
diagnostic and the genuinely complete, 1-query, `σ`-bit-root, general-`m` Merkle-committing
`natBitVerifier` / `natGrindProver` / `natGrindRawProver` grinding attacks achieving exact
`1 - (1 - (1 / 2) ^ m) ^ (t_FS + 1)` success for all `σ m t_FS : ℕ`.

## Main definitions

* `Cslib.Crypto.MicaliBudget`, `Cslib.Crypto.micaliSoundnessErr`, `Cslib.Crypto.WithinMicali`,
  `Cslib.Crypto.WithinMicaliRaw`: query budgets, explicit concrete ROM soundness error surface,
  and on-support prover admissibility predicates for structured and raw-byte Micali proofs.
* `Cslib.Crypto.micaliCalibratedReps`, `Cslib.Crypto.micaliCalibratedDigest`: explicit
  `(m, σ)` calibration achieving `(2⁻¹) ^ κ` concrete ROM soundness error.
* `Cslib.Crypto.grindVerifier`, `Cslib.Crypto.fsGrindProver`: legacy 0-query, `∅`-complete
  1-coin diagnostic verifier and `m = 1` grinding prover achieving `1 - (1 / 2) ^ (t_FS + 1)`.
* `Cslib.Crypto.natBitVerifier`, `Cslib.Crypto.natGrindProver`, `Cslib.Crypto.natGrindRawProver`:
  1-query PCP verifier complete for `({0} : Set ℕ)` and adaptive Merkle-committing grinding
  provers (structured and raw-byte with exact `σ`-bit roots) achieving
  `1 - (1 - (1 / 2) ^ m) ^ (t_FS + 1)` for all `σ m t_FS : ℕ`.

## Main results

* `Cslib.Crypto.succWithin_micaliSoundnessGame`,
  `Cslib.Crypto.succWithin_micaliRawSoundnessGame`,
  `Cslib.Crypto.micaliSoundnessErr_calibrated_le`,
  `Cslib.Crypto.succWithin_micaliSoundnessGame_calibrated`,
  `Cslib.Crypto.succWithin_micaliRawSoundnessGame_calibrated`: concrete and calibrated
  `Game.SuccWithin` two-channel ROM soundness bounds.
* `Cslib.Crypto.grindVerifier_sound`, `Cslib.Crypto.isCostBounded_fsGrindProver`,
  `Cslib.Crypto.withinMicali_fsGrindProver`, `Cslib.Crypto.succProbability_micali_grinding`,
  `Cslib.Crypto.not_succWithin_micali_grinding`: legacy `m = 1` zero-query grinding diagnostic.
* `Cslib.Crypto.natBitVerifier_tableVerifier_zero`,
  `Cslib.Crypto.natBitVerifier_mem_iff_exists_tableVerifier`,
  `Cslib.Crypto.natBitVerifier_sound`, `Cslib.Crypto.isCostBounded_natGrindProver`,
  `Cslib.Crypto.withinMicali_natGrindProver`,
  `Cslib.Crypto.withinMicaliRaw_natGrindRawProver`,
  `Cslib.Crypto.succProbability_micali_natGrinding`,
  `Cslib.Crypto.succProbability_micaliRaw_natGrinding`,
  `Cslib.Crypto.not_succWithin_micali_natGrinding`,
  `Cslib.Crypto.not_succWithin_micaliRaw_natGrinding`: complete 1-query, `σ`-bit-root,
  general-`m` Merkle-committing grinding attacks and `¬ Game.SuccWithin` refutations for both
  structured and raw-byte Micali soundness games.

## References

* [S. Micali, *Computationally Sound Proofs*][Micali2000].
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 21.1.1 and Theorem 21.2.1, printed pp. 239-242.
-/

public section

namespace Cslib.Crypto

open Cslib Complexity Probability OracleComp
open scoped NNReal ENNReal

/-! ### Query budgets and `Game.SuccWithin` ROM bounds -/

/-- Query budget for concrete Micali ROM security theorems: bounds the prover's Merkle-tree hash
calls, Fiat–Shamir oracle calls, and verifier Merkle-tree hash calls. -/
@[ext]
structure MicaliBudget where
  /-- Maximum Merkle-tree hash oracle queries made by the cheating prover. -/
  mtProver : ℕ
  /-- Maximum Fiat–Shamir oracle queries made by the cheating prover. -/
  fsProver : ℕ
  /-- Maximum Merkle-tree hash oracle queries made by `micaliVerify` on prover outputs. -/
  mtVerifier : ℕ
  deriving DecidableEq, Repr

/-- Explicit `ℝ≥0` concrete ROM soundness error against `r : MicaliBudget` with `σ n`-bit
Merkle digests and `m n` Fiat–Shamir repetitions. -/
@[expose] noncomputable def micaliSoundnessErr (σ m : ℕ → ℕ) (n : ℕ)
    (r : MicaliBudget) : ℝ≥0 :=
  ((r.fsProver + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ m n +
    ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0) *
      (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0)⁻¹) ^ σ n)

/-- Admissibility predicate for randomized structured Micali ROM cheating provers under
`MicaliBudget`, budgeted on supported replies of `micaliOracleDist V (σ n) (m n)`. -/
@[expose] def WithinMicali {α : Type} (V : PCPVerifier α) (σ m : ℕ → ℕ) (n : ℕ)
    (r : MicaliBudget)
    (P : ℕ → ProbOracleComp (MicaliSpec α) (α × MicaliProof)) : Prop :=
  (micaliProbClamp V (σ n) (m n) (P n)).IsCostBounded micaliProbMTCost r.mtProver ∧
    (micaliProbClamp V (σ n) (m n) (P n)).IsCostBounded micaliProbFSCost r.fsProver ∧
    ∀ x proof, (x, proof) ∈ (micaliProbClamp V (σ n) (m n) (P n)).support →
      OracleComp.IsCostBounded micaliMTCost
        (micaliClamp V (σ n) (m n) (micaliVerify V x proof)) r.mtVerifier

/-- Admissibility predicate for randomized bounded-prefix raw-byte Micali ROM cheating provers
under `MicaliBudget` when verifier queries per repetition are at most `d`, budgeted on supported
replies of `micaliOracleDist V (σ n) (m n)`. -/
@[expose] def WithinMicaliRaw {α : Type} (V : PCPVerifier α) (σ m : ℕ → ℕ) (d n : ℕ)
    (r : MicaliBudget) (P : ℕ → ProbOracleComp (MicaliSpec α) (α × List Bool)) : Prop :=
  (micaliProbClamp V (σ n) (m n) (P n)).IsCostBounded micaliProbMTCost r.mtProver ∧
    (micaliProbClamp V (σ n) (m n) (P n)).IsCostBounded micaliProbFSCost r.fsProver ∧
    ∀ x rawProof, (x, rawProof) ∈ (micaliProbClamp V (σ n) (m n) (P n)).support →
      m n * d * (kilianDepth V x + 1) ≤ r.mtVerifier

/-- Unregistered `Game.SuccWithin` packaging of `micaliSoundness_bound_of_prover_verifier_onSupport`
(the unsalted two-channel ROM soundness bound for structured Micali proofs). -/
theorem succWithin_micaliSoundnessGame {α : Type} [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ → ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x) :
    Game.SuccWithin (fun P n => micaliSoundnessGame V L (P n) (σ n) (m n))
      (WithinMicali V σ m) (micaliSoundnessErr σ m) := by
  intro n r P ⟨hMT, hFS, hV⟩
  ennreal_to_nnreal [Game.succProbability, micaliSoundnessErr, one_div, inv_pow] using
    micaliSoundness_bound_of_prover_verifier_onSupport V L (σ n) (m n) hsound hMT hFS hV

/-- Unregistered `Game.SuccWithin` packaging of `micaliRawSoundness_bound_onSupport` (the unsalted
two-channel ROM soundness bound for bounded-prefix raw Micali proofs). -/
theorem succWithin_micaliRawSoundnessGame {α : Type} [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ → ℕ) (d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    Game.SuccWithin (fun P n => micaliRawSoundnessGame V L (P n) (σ n) (m n))
      (WithinMicaliRaw V σ m d) (micaliSoundnessErr σ m) := by
  intro n r P ⟨hMT, hFS, hdepth⟩
  ennreal_to_nnreal [Game.succProbability, micaliSoundnessErr, one_div, inv_pow] using
    micaliRawSoundness_bound_onSupport V L (σ n) (m n) d hsound hq hMT hFS hdepth

/-! ### Concrete `(m, σ)` calibration -/

/-- Repetition count calibrated so `(fsProver + 1) * 2⁻ᵐ ≤ (1 / 2) * (2⁻¹) ^ κ`. -/
@[expose] def micaliCalibratedReps (κ fsProver : ℕ) : ℕ := κ + Nat.clog 2 (fsProver + 1) + 1

/-- Merkle digest length calibrated so the Merkle bad-event term is at most `(1 / 2) * 2⁻ᵏ`. -/
@[expose] def micaliCalibratedDigest (κ mtProver fsProver mtVerifier : ℕ) : ℕ :=
  κ + Nat.clog 2
    ((mtProver + mtVerifier) * (3 * (mtProver + mtVerifier) + fsProver + 1)) + 1

private theorem mul_inv_pow_clog_add_le {a b κ : ℕ} (ha : a ≤ 2 ^ Nat.clog 2 b) :
    (a : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + Nat.clog 2 b + 1))⁻¹ ≤
      (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
  set c := Nat.clog 2 b
  have hpow : ((2 : ℝ≥0) ^ c) ≠ 0 := by positivity
  have hpow_eq : ((2 : ℝ≥0) ^ (κ + c + 1))⁻¹ =
      ((2 : ℝ≥0) ^ c)⁻¹ * ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ) := by
    rw [one_div, inv_pow, ← mul_inv, ← mul_inv, ← pow_succ', ← pow_add,
      show c + (κ + 1) = κ + c + 1 by omega]
  calc (a : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + c + 1))⁻¹
      ≤ ((2 : ℝ≥0) ^ c) * (((2 : ℝ≥0) ^ c)⁻¹ * ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ)) := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    _ = (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- Explicit parameter calibration gives concrete ROM soundness error at most `(2⁻¹) ^ κ`. -/
theorem micaliSoundnessErr_calibrated_le (κ : ℕ) (r : MicaliBudget) :
    micaliSoundnessErr (fun _ => micaliCalibratedDigest κ r.mtProver r.fsProver r.mtVerifier)
      (fun _ => micaliCalibratedReps κ r.fsProver) 0 r ≤ ((2 : ℝ≥0)⁻¹) ^ κ := by
  unfold micaliSoundnessErr micaliCalibratedDigest micaliCalibratedReps
  have hfs_le : ((r.fsProver + 1 : ℕ) : ℝ≥0) *
      ((2 : ℝ≥0)⁻¹) ^ (κ + Nat.clog 2 (r.fsProver + 1) + 1) ≤
      (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
    rw [inv_pow]
    exact mul_inv_pow_clog_add_le (Nat.le_pow_clog (by decide) (r.fsProver + 1))
  have hmt_le :
      ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0) *
          (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0) *
            ((2 : ℝ≥0)⁻¹) ^ (κ + Nat.clog 2
              ((r.mtProver + r.mtVerifier) *
                (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1)) + 1)) ≤
        (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
    have hlog := Nat.le_pow_clog (by decide : 1 < 2)
      ((r.mtProver + r.mtVerifier) * (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1))
    rw [← mul_assoc, ← Nat.cast_mul, inv_pow]
    exact mul_inv_pow_clog_add_le (by simpa only [Nat.add_assoc] using hlog)
  have hhalf : (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ + (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ =
      ((2 : ℝ≥0)⁻¹) ^ κ := by
    rw [← add_mul]
    norm_num
  exact (add_le_add hfs_le hmt_le).trans_eq hhalf

/-- **Calibrated concrete ROM soundness (`Game.SuccWithin`)** achieving `(2⁻¹) ^ κ n` error under
`(micaliCalibratedDigest, micaliCalibratedReps)`. -/
theorem succWithin_micaliSoundnessGame_calibrated {α : Type} [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (κ : ℕ → ℕ) (B : ℕ → MicaliBudget)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x) :
    Game.SuccWithin
      (fun P n => micaliSoundnessGame V L (P n)
        (micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
        (micaliCalibratedReps (κ n) (B n).fsProver))
      (fun n _ P => WithinMicali V
        (fun k => micaliCalibratedDigest (κ k) (B k).mtProver (B k).fsProver (B k).mtVerifier)
        (fun k => micaliCalibratedReps (κ k) (B k).fsProver) n (B n) P)
      (fun n (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ κ n) :=
  fun n _ P hP => (succWithin_micaliSoundnessGame V L
    (fun k => micaliCalibratedDigest (κ k) (B k).mtProver (B k).fsProver (B k).mtVerifier)
    (fun k => micaliCalibratedReps (κ k) (B k).fsProver) hsound n (B n) P hP).trans
    (micaliSoundnessErr_calibrated_le (κ n) (B n))

/-- Raw-prover calibrated `2⁻ᵏ` ROM soundness counterpart. -/
theorem succWithin_micaliRawSoundnessGame_calibrated {α : Type} [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (κ : ℕ → ℕ) (B : ℕ → MicaliBudget) (d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    Game.SuccWithin
      (fun P n => micaliRawSoundnessGame V L (P n)
        (micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
        (micaliCalibratedReps (κ n) (B n).fsProver))
      (fun n _ P => WithinMicaliRaw V
        (fun k => micaliCalibratedDigest (κ k) (B k).mtProver (B k).fsProver (B k).mtVerifier)
        (fun k => micaliCalibratedReps (κ k) (B k).fsProver) d n (B n) P)
      (fun n (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ κ n) :=
  fun n _ P hP => (succWithin_micaliRawSoundnessGame V L
    (fun k => micaliCalibratedDigest (κ k) (B k).mtProver (B k).fsProver (B k).mtVerifier)
    (fun k => micaliCalibratedReps (κ k) (B k).fsProver) d hsound hq n (B n) P hP).trans
    (micaliSoundnessErr_calibrated_le (κ n) (B n))

/-! ### Concrete parameter-threshold attack (Fiat–Shamir grinding) -/

section Attacks

/-- Legacy minimal 0-query, 1-coin PCP verifier over `Bool` accepting `ρ = [true]` regardless of
`x.input` or proof bits: sound (`1 / 2`) outside `{false}`, but complete only for `∅` (not
`{false}`), with `0` PCP/Merkle queries. See `natBitVerifier` below for a genuinely complete,
1-query, `σ`-bit-root, general-`m` Merkle-committing verifier and attack family. -/
@[expose] def grindVerifier : PCPVerifier Bool where
  coins _ := 1
  queries _ := []
  verdict := fun x => decide (x.random = [true])

/-- `grindVerifier` has PCP soundness error `1 / 2` outside `{false}`. -/
theorem grindVerifier_sound :
    ∀ x ∉ ({false} : Set Bool), ∀ π : List Bool,
      2 * grindVerifier.acceptCount x π ≤ 2 ^ grindVerifier.coins x := by
  intro x hx π
  have hx' : x = true := by cases x <;> simp_all
  subst hx'
  have hcard : grindVerifier.acceptCount true π ≤ 1 := by
    unfold PCPVerifier.acceptCount acceptCount grindVerifier PCPVerifier.accepts PCPVerifier.answers
    simp only [decide_eq_true_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha0 : a 0 = true := by simpa using congrArg List.head? ha
    have hb0 : b 0 = true := by simpa using congrArg List.head? hb
    exact funext fun i => by rw [Fin.eq_zero i, ha0, hb0]
  simpa [grindVerifier] using Nat.mul_le_mul_left 2 hcard

private def fsGrindLoop (fallback : List Bool) :
    ℕ → ProbOracleComp (MicaliSpec Bool) (Bool × MicaliProof)
  | 0 => pure (true, { root := fallback, response := [[]] })
  | k + 1 => do
    let ρs ← ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, List.replicate k true))
    if ρs = [[true]] then
      pure (true, { root := List.replicate k true, response := [[]] })
    else
      fsGrindLoop fallback k

/-- Adaptive Fiat-Shamir grinding loop querying `t` distinct roots `List.replicate i true`
(`i = 0, ..., t - 1`) in `m = 1` repetition; on receiving `[[true]]`, it stops and returns that
winning root. If all `t` queries miss, it returns the fresh unqueried root `List.replicate t true`,
yielding `t + 1` independent trials (matching `fsProver + 1` in `micaliSoundnessErr`). Because
structured `micaliVerify` does not enforce `proof.root.length = σ`, `List.replicate i true` stays
distinct for every `σ : ℕ` even when `t + 1 > 2 ^ σ`. -/
def fsGrindProver (t : ℕ) : ProbOracleComp (MicaliSpec Bool) (Bool × MicaliProof) :=
  fsGrindLoop (List.replicate t true) t

/-- `fsGrindProver t` makes `0` Merkle queries and at most `t` Fiat-Shamir queries. -/
theorem isCostBounded_fsGrindProver (t : ℕ) :
    (fsGrindProver t).IsCostBounded micaliProbMTCost 0 ∧
      (fsGrindProver t).IsCostBounded micaliProbFSCost t := by
  have h : ∀ k, ProbOracleComp.IsQueryBoundedBy Sum.isRight (fun b => if b then k else 0)
      (fsGrindLoop (List.replicate t true) k) := fun k => by
    induction k with
    | zero => simp [fsGrindLoop]
    | succ k ih =>
      simp only [fsGrindLoop, ProbOracleComp.isQueryBoundedBy_query_bind_iff, Sum.isRight_inr,
        ↓reduceIte, Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
      intro _
      split_ifs
      · simp
      · exact ih.mono fun b => by cases b <;> simp
  exact ⟨(h t false).of_le fun | .inl _ | .inr (.inl _) | .inr (.inr _) => le_rfl,
    (h t true).of_le fun | .inl _ | .inr (.inl _) | .inr (.inr _) => le_rfl⟩

/-- Any family running `fsGrindProver t` with `t ≤ r.fsProver` satisfies `WithinMicali` for
`grindVerifier` (a zero-query diagnostic with `mtProver = 0` and `mtVerifier = 0`). -/
theorem withinMicali_fsGrindProver (σ m : ℕ → ℕ) (n : ℕ) (r : MicaliBudget) {t : ℕ}
    (ht : t ≤ r.fsProver) :
    WithinMicali grindVerifier σ m n r (fun _ => fsGrindProver t) := by
  have hbd := isCostBounded_fsGrindProver t
  refine ⟨(isCostBounded_micaliProbClamp_of_isCostBounded hbd.1).mono (Nat.zero_le _),
    (isCostBounded_micaliProbClamp_of_isCostBounded hbd.2).mono ht, fun x prf _ => ?_⟩
  refine isCostBounded_micaliClamp_of_isCostBounded ?_
  rw [← Nat.zero_add r.mtVerifier]
  refine (OracleComp.IsCostBounded.query (spec := MicaliSpec Bool) (cost := micaliMTCost)
    (.inr _)).bind fun ρs =>
      (OracleComp.IsCostBounded.liftLeft ?_ fun _ => le_rfl).mono (Nat.zero_le _)
  unfold kilianVerifyProg
  have hmapM : ∀ xs : List (List Bool × List (MerkleOpening Bool)),
      OracleComp.IsCostBounded (fun x => micaliMTCost (α := Bool) (.inl x))
        (xs.mapM fun p => kilianCheckProg grindVerifier x prf.root p.1 p.2) 0 := by
    intro xs
    induction xs with
    | nil => simpa using OracleComp.IsCostBounded.pure [] 0
    | cons hd tl ih =>
      have hhd : OracleComp.IsCostBounded (fun x => micaliMTCost (α := Bool) (.inl x))
          (kilianCheckProg grindVerifier x prf.root hd.1 hd.2) 0 := by
        simp only [kilianCheckProg, grindVerifier, List.zip_nil_left, List.mapM_nil, pure_bind]
        exact OracleComp.IsCostBounded.pure _ 0
      simpa [List.mapM_cons] using hhd.bind (m := 0) fun y =>
        ih.bind (m := 0) fun ys => OracleComp.IsCostBounded.pure (y :: ys) 0
  exact (hmapM (ρs.zip prf.response)).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem kilianChallenges_one_grind_eq :
    ProbComp.eval (kilianChallenges grindVerifier 1 true) =
      (PMF.uniformOfFintype Bool).map fun b => [[b]] := by
  simp only [kilianChallenges, OracleComp.replicate, grindVerifier, BitString.sampleList]
  simp

private theorem map_fst_runWith_grind_fs (σ : ℕ) (root : List Bool)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (hc : c (.inr (true, root)) = none)
    (k : List (List Bool) → ProbOracleComp (MicaliSpec Bool) Bool) :
    (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, root)) >>= k) c).map
        Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
          (k [[b]]) (Function.update c (.inr (true, root)) (some [[b]]))).map Prod.fst := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    RandomOracle.answer_of_none _ _ _ hc]
  simp only [micaliOracleDist, kilianChallenges_one_grind_eq, PMF.map_bind, PMF.bind_map,
    Function.comp_def]

private theorem verify_grind_singleton (σ : ℕ) (root : List Bool) (b : Bool)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (hc : c (.inr (true, root)) = some [[b]]) :
    ((OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliVerify grindVerifier true { root := root, response := [[]] }) c).map Prod.fst) =
      PMF.pure b := by
  have hkv : kilianVerifyProg grindVerifier true root [[b]] [[]] = pure b := by
    cases b <;> simp [kilianVerifyProg, kilianCheckProg, grindVerifier]
  simp only [micaliVerify, OracleComp.runWith_bind, OracleComp.liftRight_query,
    OracleComp.runWith_query, RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_bind,
    hkv, OracleComp.liftLeft_pure, OracleComp.runWith_pure, PMF.pure_map]

private theorem verify_grind_soundness_leaf (σ : ℕ) (L : Set Bool) (hL : (true : Bool) ∉ L)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (root : List Bool) (b : Bool) :
    ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier L (pure (true, { root := root, response := [[]] })))
        (Function.update c (.inr (true, root)) (some [[b]]))).map Prod.fst) = PMF.pure b := by
  have hup : Function.update c (.inr (true, root)) (some [[b]]) (.inr (true, root)) =
      some [[b]] := Function.update_self _ _ _
  rw [micaliSoundnessProg, pure_bind]
  dsimp only
  have hd : ∀ inst, @decide ((true : Bool) ∉ L) inst = true := fun _ => decide_eq_true hL
  rw [hd]
  simp only [Bool.true_and, bind_pure, ProbOracleComp.runWith_liftRight]
  exact verify_grind_singleton σ root b _ hup

private theorem runWith_fsGrindLoop_false (σ : ℕ) (fallback : List Bool) (m : ℕ)
    (hfb_len : m ≤ fallback.length) (c : RandomOracle.Cache (MicaliSpec Bool))
    (hfb : c (.inr (true, fallback)) = none)
    (hc : ∀ i < m, c (.inr (true, List.replicate i true)) = none) :
    ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier {false} (fsGrindLoop fallback m)) c).map Prod.fst)
      false = (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
  induction m generalizing c with
  | zero =>
    have hstep : micaliSoundnessProg grindVerifier {false} (fsGrindLoop fallback 0) =
        (ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, fallback)) >>= fun ρs =>
          OracleComp.liftRight (spec₁ := unifSpec) (OracleComp.liftLeft (spec₂ := MicaliFSSpec Bool)
            (kilianVerifyProg grindVerifier true fallback ρs [[]]))) := by
      simp [micaliSoundnessProg, fsGrindLoop, micaliVerify, ProbOracleComp.query,
        show true.and = id from funext Bool.true_and]
    rw [hstep, map_fst_runWith_grind_fs σ fallback c hfb, PMF.uniformOfFintype_bool_bind_apply]
    have hres : ∀ b : Bool,
        ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
          (OracleComp.liftRight (spec₁ := unifSpec)
            (OracleComp.liftLeft (spec₂ := MicaliFSSpec Bool)
              (kilianVerifyProg grindVerifier true fallback [[b]] [[]])))
          (Function.update c (.inr (true, fallback)) (some [[b]]))).map Prod.fst) = PMF.pure b :=
      fun b => by
        have hkv : kilianVerifyProg grindVerifier true fallback [[b]] [[]] = pure b := by
          cases b <;> simp [kilianVerifyProg, kilianCheckProg, grindVerifier]
        simp [hkv, OracleComp.liftLeft_pure, PMF.pure_map]
    simp [hres, PMF.pure_apply]
  | succ k ih =>
    have hk := hc k (Nat.lt_succ_self k)
    have hstep : fsGrindLoop fallback (k + 1) = (do
        let ρs ← ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, List.replicate k true))
        if ρs = [[true]] then
          pure (true, { root := List.replicate k true, response := [[]] })
        else fsGrindLoop fallback k) := rfl
    rw [micaliSoundnessProg, hstep, bind_assoc, map_fst_runWith_grind_fs σ _ c hk,
      PMF.uniformOfFintype_bool_bind_apply]
    have hne_len : ∀ (r : List Bool), r.length ≠ k →
        (.inr (true, r) : List Bool ⊕ Bool × List Bool) ≠ .inr (true, List.replicate k true) :=
      fun r hr heq => hr (by
        have := congrArg (fun q : List Bool ⊕ (Bool × List Bool) => match q with
          | .inl _ => 0 | .inr (_, l) => l.length) heq
        simpa only [List.length_replicate] using this)
    have hup_fb : Function.update c (.inr (true, List.replicate k true)) (some [[false]])
        (.inr (true, fallback)) = none := by
      rw [Function.update_of_ne (hne_len fallback (by omega)), hfb]
    have hup_none : ∀ i < k,
        Function.update c (.inr (true, List.replicate k true)) (some [[false]])
          (.inr (true, List.replicate i true)) = none := fun i hi => by
      rw [Function.update_of_ne (hne_len _ (by simp; omega)), hc i (Nat.lt_succ_of_lt hi)]
    have hbt := verify_grind_soundness_leaf σ {false} (by simp) c (List.replicate k true) true
    rw [micaliSoundnessProg] at hbt
    dsimp only
    rw [ite_eq_right (fun h : ([[false]] : List (List Bool)) = [[true]] => by cases h),
      ite_eq_left rfl, hbt, ← micaliSoundnessProg, ih (by omega) _ hup_fb hup_none]
    simp only [PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, pow_succ', one_div]
    ring

private theorem succProbability_eq_one_sub_pow_of_false {μ : PMF Bool} {p : ℝ≥0} {k : ℕ}
    (hfalse : μ false = (p : ℝ≥0∞) ^ k) :
    Game.succProbability μ = 1 - p ^ k := by
  have hprob : (Game.succProbability μ : ℝ) = 1 - (p : ℝ) ^ k := by
    change ((μ true).toNNReal : ℝ) = _
    rw [ENNReal.coe_toNNReal_eq_toReal, Cslib.Probability.PMF.toReal_true_eq_one_sub, hfalse,
      ENNReal.toReal_pow, ENNReal.coe_toReal]
  rw [← NNReal.coe_inj]
  have hsub : p ^ k ≤ 1 := ENNReal.coe_le_coe.mp (by
    rw [ENNReal.coe_pow, ← hfalse, ENNReal.coe_one]
    exact PMF.coe_le_one μ false)
  simpa only [NNReal.coe_sub hsub, NNReal.coe_one, NNReal.coe_pow] using hprob

/-- **Adaptive Fiat-Shamir grinding bound (`m = 1`)**: for every `σ t_FS : ℕ`, `fsGrindProver t_FS`
makes `0` Merkle queries and at most `t_FS` Fiat-Shamir queries while breaking `micaliSoundnessGame`
on `grindVerifier` with exact probability `1 - (1 / 2) ^ (t_FS + 1)` (structured `micaliVerify`
does not enforce `proof.root.length = σ`, so `List.replicate i true` stays distinct even when
`t_FS + 1 > 2 ^ σ`). -/
theorem succProbability_micali_grinding (σ t_FS : ℕ) :
    Game.succProbability (micaliSoundnessGame grindVerifier {false} (fsGrindProver t_FS) σ 1) =
      1 - (1 / 2 : ℝ≥0) ^ (t_FS + 1) :=
  succProbability_eq_one_sub_pow_of_false (p := 1 / 2) <| by
    have h := runWith_fsGrindLoop_false σ (List.replicate t_FS true) t_FS (by simp)
      (fun _ => none) rfl fun _ _ => rfl
    simpa only [micaliSoundnessGame, fsGrindProver, one_div,
      ENNReal.coe_inv (show (2 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat] using h

/-- **Legacy zero-query refutation of sub-grinding error at `m = 1`**: for every
`r : MicaliBudget`, any concrete error surface smaller than `1 - (1 / 2) ^ (r.fsProver + 1)`
fails `Game.SuccWithin` on the 0-query, empty-language diagnostic `grindVerifier` (using
arbitrary-length roots `List.replicate i true`). See `not_succWithin_micali_natGrinding` and
`not_succWithin_micaliRaw_natGrinding` below for the complete, 1-query, exact `σ`-bit-root,
general-`m` Merkle-committing refutations. -/
theorem not_succWithin_micali_grinding (σ : ℕ → ℕ) {ε : ℕ → MicaliBudget → ℝ≥0}
    {n₀ : ℕ} {r : MicaliBudget}
    (hε : ε n₀ r < 1 - (1 / 2 : ℝ≥0) ^ (r.fsProver + 1)) :
    ¬ Game.SuccWithin (fun P n => micaliSoundnessGame grindVerifier {false} (P n) (σ n) 1)
      (WithinMicali grindVerifier σ (fun _ => 1)) ε := by
  intro h
  have hwithin := withinMicali_fsGrindProver σ (fun _ => 1) n₀ r (t := r.fsProver) le_rfl
  exact not_lt_of_ge ((succProbability_micali_grinding (σ n₀) r.fsProver) ▸
    h n₀ r (fun _ => fsGrindProver r.fsProver) hwithin) hε

/-! ### Complete 1-query, `σ`-bit-root, general-`m` Merkle-committing grinding attack -/

/-- Complete 1-coin, 1-query PCP verifier for `({0} : Set ℕ)`: on `x = 0`, it accepts iff the
queried table bit at position `0` is `true` (complete with witness `[true]`, rejecting `[false]`);
on `x ≠ 0`, it requires the queried table bit to match the single random coin (soundness `1 / 2`
for every fixed table). -/
@[expose] def natBitVerifier : PCPVerifier ℕ where
  coins _ := 1
  queries _ := [0]
  verdict := fun y =>
    if y.input == 0 then decide (y.answers = [true]) else decide (y.answers = y.random)

/-- On the yes-instance `0 ∈ {0}`, `natBitVerifier` accepts the witness table `[true]`. -/
theorem natBitVerifier_tableVerifier_zero : natBitVerifier.tableVerifier (0, [true]) = true := by
  decide

/-- `natBitVerifier` decides `({0} : Set ℕ)` via existence of an accepting compact table. -/
theorem natBitVerifier_mem_iff_exists_tableVerifier (x : ℕ) :
    x ∈ ({0} : Set ℕ) ↔ ∃ table, natBitVerifier.tableVerifier (x, table) = true := by
  constructor
  · intro hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨[true], natBitVerifier_tableVerifier_zero⟩
  · rintro ⟨table, h⟩
    by_contra hne
    have hne' : (x == 0) = false := beq_false_of_ne hne
    simp only [PCPVerifier.tableVerifier, List.all_eq_true] at h
    have hfalse := h [false] (BitString.mem_enumList.mpr rfl)
    have htrue := h [true] (BitString.mem_enumList.mpr rfl)
    simp only [natBitVerifier, hne', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfalse htrue
    cases hfalse.symm.trans htrue

/-- `natBitVerifier` has PCP soundness error `1 / 2` outside `{0}`. -/
theorem natBitVerifier_sound :
    ∀ x ∉ ({0} : Set ℕ), ∀ π : List Bool,
      2 * natBitVerifier.acceptCount x π ≤ 2 ^ natBitVerifier.coins x := by
  intro x hx π
  have hne : (x == 0) = false := beq_false_of_ne hx
  have hcard : natBitVerifier.acceptCount x π ≤ 1 := by
    unfold PCPVerifier.acceptCount acceptCount natBitVerifier PCPVerifier.accepts
      PCPVerifier.answers
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha0 : a 0 = π.getD 0 false := by simpa using (congrArg List.head? ha).symm
    have hb0 : b 0 = π.getD 0 false := by simpa using (congrArg List.head? hb).symm
    exact funext fun i => by rw [Fin.eq_zero i, ha0, hb0]
  simpa [natBitVerifier] using Nat.mul_le_mul_left 2 hcard

private theorem queryTable_natBitVerifier (x : ℕ) : natBitVerifier.queryTable x = [0, 0] := by
  simp only [PCPVerifier.queryTable, natBitVerifier]
  decide

private theorem kilianDepth_natBitVerifier (x : ℕ) : kilianDepth natBitVerifier x = 1 := by
  simp only [kilianDepth, queryTable_natBitVerifier, List.length_cons, List.length_nil]
  decide

private theorem kilianPosition_natBitVerifier (x : ℕ) : kilianPosition natBitVerifier x 0 = 0 := by
  simp [kilianPosition, queryTable_natBitVerifier]

/-- Depth-1 Merkle-committing cheating proof for `natBitVerifier`: commits to `root` and repeats
`m` identical openings of leaf `true` with sibling `leafHash`. -/
@[expose] def natGrindProof (m : ℕ) (leafHash root : List Bool) : MicaliProof :=
  { root := root, response := List.replicate m [⟨true, [leafHash]⟩] }

private def natGrindLoop (m : ℕ) (leafHash root : List Bool) (fallback : ℕ) :
    ℕ → ProbOracleComp (MicaliSpec ℕ) (ℕ × MicaliProof)
  | 0 => pure (fallback, natGrindProof m leafHash root)
  | k + 1 => do
    let ρs ← ProbOracleComp.query (spec := MicaliSpec ℕ) (.inr (k + 1, root))
    if ρs = List.replicate m [true] then
      pure (k + 1, natGrindProof m leafHash root)
    else
      natGrindLoop m leafHash root fallback k

/-- Adaptive Merkle-committing Fiat-Shamir grinding prover for `natBitVerifier`: first queries the
Merkle hash oracle on leaf `[true]` to get `leafHash` and on
`encProd encBits encBits (leafHash, leafHash)` to get the genuine depth-1 `σ`-bit Merkle `root`
(`2` Merkle queries), then queries `t` distinct false statements `(k + 1, root)`
(`k = 0, ..., t - 1`) for `m` repetitions. On receiving `List.replicate m [true]`, it outputs that
statement and valid depth-1 Merkle openings with sibling `[leafHash]`; otherwise it outputs the
unqueried false statement `t + 1`. -/
def natGrindProver (m t : ℕ) : ProbOracleComp (MicaliSpec ℕ) (ℕ × MicaliProof) := do
  let leafHash ← ProbOracleComp.query (spec := MicaliSpec ℕ) (.inl [true])
  let root ← ProbOracleComp.query (spec := MicaliSpec ℕ)
    (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash)))
  natGrindLoop m leafHash root (t + 1) t

/-- Raw-byte counterpart of `natGrindProver`, emitting the framed encoding `encMicaliProof proof`
of the exact `σ`-bit-root depth-1 proof for `micaliRawSoundnessGame`. -/
def natGrindRawProver (m t : ℕ) : ProbOracleComp (MicaliSpec ℕ) (ℕ × List Bool) := do
  let (x, prf) ← natGrindProver m t
  return (x, encMicaliProof prf)

/-- `natGrindProver m t` makes `2` Merkle hash queries and at most `t` Fiat-Shamir queries. -/
theorem isCostBounded_natGrindProver (m t : ℕ) :
    (natGrindProver m t).IsCostBounded micaliProbMTCost 2 ∧
      (natGrindProver m t).IsCostBounded micaliProbFSCost t := by
  have hloop : ∀ leafHash root fallback k,
      ProbOracleComp.IsQueryBoundedBy Sum.isRight (fun b => if b then k else 0)
        (natGrindLoop m leafHash root fallback k) := fun leafHash root fallback k => by
    induction k with
    | zero => simp [natGrindLoop]
    | succ k ih =>
      simp only [natGrindLoop, ProbOracleComp.isQueryBoundedBy_query_bind_iff, Sum.isRight_inr,
        ↓reduceIte, Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
      intro _
      split_ifs
      · simp
      · exact ih.mono fun b => by cases b <;> simp
  constructor
  · refine ((ProbOracleComp.isCostBounded_query (spec := MicaliSpec ℕ) micaliMTCost
      (.inl [true])).bind (m := 1) fun leafHash =>
        (ProbOracleComp.isCostBounded_query (spec := MicaliSpec ℕ) micaliMTCost
          (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash)))).bind
          (m := 0) fun root =>
            (hloop leafHash root (t + 1) t false).of_le
              fun | .inl _ | .inr (.inl _) | .inr (.inr _) => le_rfl).mono (by decide)
  · refine ((ProbOracleComp.isCostBounded_query (spec := MicaliSpec ℕ) micaliFSCost
      (.inl [true])).bind (m := t) fun leafHash =>
        ((ProbOracleComp.isCostBounded_query (spec := MicaliSpec ℕ) micaliFSCost
          (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash)))).bind
          (m := t) fun root =>
            (hloop leafHash root (t + 1) t true).of_le
              fun | .inl _ | .inr (.inl _) | .inr (.inr _) => le_rfl).mono
          (by simp [micaliFSCost])).mono (by simp [micaliFSCost])

private theorem isCostBounded_natGrindRawProver (m t : ℕ) :
    (natGrindRawProver m t).IsCostBounded micaliProbMTCost 2 ∧
      (natGrindRawProver m t).IsCostBounded micaliProbFSCost t :=
  ⟨(isCostBounded_natGrindProver m t).1.bind fun _ => OracleComp.IsCostBounded.pure _ 0,
   (isCostBounded_natGrindProver m t).2.bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Any family running `natGrindProver (m n) t` with `2 ≤ r.mtProver`, `t ≤ r.fsProver`, and
`2 * m n ≤ r.mtVerifier` satisfies `WithinMicali` for `natBitVerifier`. -/
theorem withinMicali_natGrindProver (σ m : ℕ → ℕ) (n : ℕ) (r : MicaliBudget) {t : ℕ}
    (hmt : 2 ≤ r.mtProver) (hfs : t ≤ r.fsProver) (hv : 2 * m n ≤ r.mtVerifier) :
    WithinMicali natBitVerifier σ m n r (fun _ => natGrindProver (m n) t) := by
  have hbd := isCostBounded_natGrindProver (m n) t
  refine ⟨(isCostBounded_micaliProbClamp_of_isCostBounded hbd.1).mono hmt,
    (isCostBounded_micaliProbClamp_of_isCostBounded hbd.2).mono hfs, fun x prf _ => ?_⟩
  exact (isCostBounded_micaliMTCost_micaliClamp_micaliVerify (V := natBitVerifier) (d := 1)
    (fun _ _ => by simp [natBitVerifier]) prf).mono (by
      rw [kilianDepth_natBitVerifier]
      omega)

/-- Any family running `natGrindRawProver (m n) t` with `2 ≤ r.mtProver`, `t ≤ r.fsProver`, and
`2 * m n ≤ r.mtVerifier` satisfies `WithinMicaliRaw` for `natBitVerifier` at `d = 1`. -/
theorem withinMicaliRaw_natGrindRawProver (σ m : ℕ → ℕ) (n : ℕ) (r : MicaliBudget) {t : ℕ}
    (hmt : 2 ≤ r.mtProver) (hfs : t ≤ r.fsProver) (hv : 2 * m n ≤ r.mtVerifier) :
    WithinMicaliRaw natBitVerifier σ m 1 n r (fun _ => natGrindRawProver (m n) t) := by
  have hbd := isCostBounded_natGrindRawProver (m n) t
  refine ⟨(isCostBounded_micaliProbClamp_of_isCostBounded hbd.1).mono hmt,
    (isCostBounded_micaliProbClamp_of_isCostBounded hbd.2).mono hfs, fun x _ _ => ?_⟩
  rw [kilianDepth_natBitVerifier]
  omega

private theorem eval_kilianChallenges_natBit_replicate_true (m x : ℕ) :
    ProbComp.eval (kilianChallenges natBitVerifier m x) (List.replicate m [true]) =
      (1 / 2 : ℝ≥0∞) ^ m := by
  induction m with
  | zero => simp [kilianChallenges, OracleComp.replicate]
  | succ m ih =>
    have hbit : ProbComp.eval (BitString.sampleList 1) =
        (PMF.uniformOfFintype Bool).map fun b => [b] := by
      simp [BitString.sampleList]
    have hstep : ProbComp.eval (kilianChallenges natBitVerifier (m + 1) x) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          (ProbComp.eval (kilianChallenges natBitVerifier m x)).map fun ρs => [b] :: ρs := by
      simp only [kilianChallenges, natBitVerifier, OracleComp.replicate, List.replicate_succ,
        List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, hbit, PMF.bind_map,
        Function.comp_def]
      rfl
    rw [hstep, PMF.uniformOfFintype_bool_bind_apply]
    simp only [PMF.map_apply, List.replicate_succ]
    simp [ih, pow_succ', one_div, eq_comm]

private theorem tsum_pmf_mul_ite_eq {β : Type} [DecidableEq β] (μ : PMF β) (a₀ : β) (v : ℝ≥0∞) :
    (∑' a, μ a * if a = a₀ then 0 else v) = (1 - μ a₀) * v := by
  have h1 : (∑' a, if a = a₀ then (0 : ℝ≥0∞) else μ a) = 1 - μ a₀ := by
    have hsplit : (1 : ℝ≥0∞) = μ a₀ + ∑' a, if a = a₀ then 0 else μ a := by
      rw [← PMF.tsum_coe μ]
      convert tsum_eq_add_tsum_ite (f := fun a => μ a) a₀
    exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top μ a₀) (by
      rw [add_comm]
      exact hsplit.symm)
  rw [← h1, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  split_ifs <;> simp

private theorem encProd_self_ne_singleton_true (leafHash : List Bool) :
    Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash) ≠ [true] := by
  intro heq
  cases leafHash with
  | nil => simp [Encoding.encProd_apply, Encoding.encBits_apply, Encoding.delimit] at heq
  | cons b bs =>
    have hlen := congrArg List.length heq
    simp only [Encoding.encProd_apply, Encoding.encBits_apply, id_eq, List.length_append,
      Encoding.length_delimit, List.length_cons, List.length_nil] at hlen
    omega

private theorem runWith_kilianVerifyProg_natBit (σ m x : ℕ) (hx : x ≠ 0)
    (leafHash root : List Bool) (hlen : leafHash.length = root.length)
    (c : RandomOracle.Cache (MicaliSpec ℕ))
    (hleaf : c (.inl [true]) = some leafHash)
    (hroot : c (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash))) =
      some root)
    (ρs : List (List Bool)) :
    OracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
        (OracleComp.liftLeft (spec₂ := MicaliFSSpec ℕ)
          (kilianVerifyProg natBitVerifier x root ρs (List.replicate m [⟨true, [leafHash]⟩]))) c =
      PMF.pure (decide (ρs = List.replicate m [true]), c) := by
  have hne : (x == 0) = false := beq_false_of_ne hx
  have hpos : kilianPosition natBitVerifier x 0 = 0 := kilianPosition_natBitVerifier x
  have hchk : ∀ ρ : List Bool,
      OracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
          (OracleComp.liftLeft (spec₂ := MicaliFSSpec ℕ)
            (kilianCheckProg natBitVerifier x root ρ [⟨true, [leafHash]⟩])) c =
        PMF.pure (decide (ρ = [true]), c) := fun ρ => by
    unfold kilianCheckProg
    dsimp only
    rw [kilianDepth_natBitVerifier]
    have hq : natBitVerifier.queries (x, ρ) = [0] := rfl
    rw [hq, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, hpos]
    simp only [merkleVerifyProg, merkleRootOfPathProg, merkleInputsProg, merkleInputsStepProg,
      List.length_singleton, Nat.pow_one, Nat.zero_lt_two, and_self, ↓reduceIte,
      List.foldlM_cons, List.foldlM_nil, List.headD_cons, Nat.zero_mod,
      OracleComp.liftLeft_bind, OracleComp.liftLeft_query, OracleComp.liftLeft_pure,
      OracleComp.runWith_bind, OracleComp.runWith_query, OracleComp.runWith_pure,
      RandomOracle.answer_of_some _ _ _ _ hleaf, RandomOracle.answer_of_some _ _ _ _ hroot,
      PMF.pure_bind, hlen, beq_self_eq_true, List.all_cons, List.all_nil, Bool.and_true,
      Bool.true_and, natBitVerifier, hne, Bool.false_eq_true, eq_comm (a := [true]),
      List.map_cons, List.map_nil, id_eq]
  have hmap : ∀ (xs : List (List Bool)) (k : ℕ),
      OracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
          (OracleComp.liftLeft (spec₂ := MicaliFSSpec ℕ)
            ((xs.zip (List.replicate k [⟨true, [leafHash]⟩])).mapM fun p =>
              kilianCheckProg natBitVerifier x root p.1 p.2)) c =
        PMF.pure ((xs.take k).map fun ρ => decide (ρ = [true]), c) := fun xs => by
    induction xs with
    | nil =>
      intro k
      simp
    | cons hd tl ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.replicate_succ, List.zip_cons_cons, List.mapM_cons,
          OracleComp.liftLeft_bind, OracleComp.runWith_bind, hchk, PMF.pure_bind, ih k,
          OracleComp.liftLeft_pure, OracleComp.runWith_pure, List.take_succ_cons, List.map_cons]
  unfold kilianVerifyProg
  rw [OracleComp.liftLeft_bind, OracleComp.runWith_bind, hmap ρs m, PMF.pure_bind]
  simp only [OracleComp.liftLeft_pure, OracleComp.runWith_pure, List.length_replicate]
  refine congrArg (fun b => PMF.pure (b, c)) ?_
  by_cases hm : m = ρs.length
  · subst hm
    rw [beq_self_eq_true, Bool.true_and, List.take_length, Bool.eq_iff_iff]
    simp [List.eq_replicate_iff]
  · rw [beq_false_of_ne hm, Bool.false_and]
    exact (decide_eq_false fun h => hm (by rw [h, List.length_replicate])).symm

private theorem tsum_uniformList_const (σ : ℕ) (f : List Bool → ℝ≥0∞) (v : ℝ≥0∞)
    (hf : ∀ x, x.length = σ → f x = v) :
    (∑' x, BitString.uniformList σ x * f x) = v := by
  refine (tsum_congr fun x => ?_).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe (BitString.uniformList σ), one_mul])
  by_cases hx : x ∈ (BitString.uniformList σ).support
  · rw [hf x (BitString.length_of_mem_support_uniformList hx)]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [hx]

private theorem tsum_kilianChallenges_natBit_false (m x : ℕ) (f : List (List Bool) → ℝ≥0∞)
    (v : ℝ≥0∞) (h0 : f (List.replicate m [true]) = 0)
    (h1 : ∀ ρs, ρs.length = m → ρs ≠ List.replicate m [true] → f ρs = v) :
    (∑' ρs, ProbComp.eval (kilianChallenges natBitVerifier m x) ρs * f ρs) =
      (1 - (1 / 2 : ℝ≥0∞) ^ m) * v := by
  refine (tsum_congr fun ρs => ?_).trans
    (by rw [tsum_pmf_mul_ite_eq, eval_kilianChallenges_natBit_replicate_true m x])
  by_cases hsupp : ρs ∈ (ProbComp.eval (kilianChallenges natBitVerifier m x)).support
  · have hm := ((ProbComp.mem_support_replicate_iff _ _ _).mp
      (by simpa [kilianChallenges] using hsupp)).1
    by_cases hρ : ρs = List.replicate m [true]
    · simp [hρ, h0]
    · simp [hρ, h1 ρs hm hρ]
  · rw [PMF.mem_support_iff, not_not] at hsupp
    simp [hsupp]

private theorem runWith_natBit_pure (σ m x : ℕ) (hx : x ≠ 0) (leafHash root : List Bool)
    (hlen : leafHash.length = root.length) (c : RandomOracle.Cache (MicaliSpec ℕ))
    (hleaf : c (.inl [true]) = some leafHash)
    (hroot : c (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash))) =
      some root) :
    ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
        (micaliSoundnessProg natBitVerifier {0} (pure (x, natGrindProof m leafHash root))) c).map
        Prod.fst) false =
      match c (.inr (x, root)) with
      | some ρs => if ρs = List.replicate m [true] then 0 else 1
      | none => 1 - (1 / 2 : ℝ≥0∞) ^ m := by
  have hdec : ∀ inst, @decide (x ∉ ({0} : Set ℕ)) inst = true := fun _ => decide_eq_true hx
  simp only [micaliSoundnessProg, pure_bind, hdec, Bool.true_and, bind_pure,
    ProbOracleComp.runWith_liftRight, micaliVerify, natGrindProof, OracleComp.runWith_bind,
    OracleComp.liftRight_query, OracleComp.runWith_query]
  cases hq : c (.inr (x, root)) with
  | some ρs =>
    rw [RandomOracle.answer_of_some _ _ _ _ hq, PMF.pure_bind,
      runWith_kilianVerifyProg_natBit σ m x hx leafHash root hlen c hleaf hroot ρs]
    by_cases hρ : ρs = List.replicate m [true] <;> simp [hρ]
  | none =>
    simp only [RandomOracle.answer_of_none _ _ _ hq, micaliOracleDist, PMF.map_bind, PMF.bind_map,
      Function.comp_def, PMF.bind_apply]
    refine (tsum_kilianChallenges_natBit_false m x _ 1 ?_ fun ρs _ hρ => ?_).trans (by simp)
    · rw [runWith_kilianVerifyProg_natBit σ m x hx leafHash root hlen _
        (by rw [Function.update_of_ne (by simp), hleaf])
        (by rw [Function.update_of_ne (by simp), hroot]) _]
      simp
    · rw [runWith_kilianVerifyProg_natBit σ m x hx leafHash root hlen _
        (by rw [Function.update_of_ne (by simp), hleaf])
        (by rw [Function.update_of_ne (by simp), hroot]) ρs]
      simp [hρ]

private theorem runWith_natGrindLoop_false (σ m : ℕ) (leafHash root : List Bool)
    (hlen : leafHash.length = root.length) (fallback k : ℕ)
    (hfb_gt : k < fallback) (c : RandomOracle.Cache (MicaliSpec ℕ))
    (hleaf : c (.inl [true]) = some leafHash)
    (hroot : c (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash))) =
      some root)
    (hfb : c (.inr (fallback, root)) = none)
    (hc : ∀ i < k, c (.inr (i + 1, root)) = none) :
    ((ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
        (micaliSoundnessProg natBitVerifier {0} (natGrindLoop m leafHash root fallback k)) c).map
        Prod.fst) false =
      (1 - (1 / 2 : ℝ≥0∞) ^ m) ^ (k + 1) := by
  induction k generalizing c with
  | zero =>
    rw [natGrindLoop, runWith_natBit_pure σ m fallback (by omega) leafHash root hlen c hleaf hroot,
      hfb, pow_one]
  | succ k ih =>
    rw [show micaliSoundnessProg natBitVerifier {0}
          (natGrindLoop m leafHash root fallback (k + 1)) =
        ProbOracleComp.query (spec := MicaliSpec ℕ) (.inr (k + 1, root)) >>= fun ρs =>
          micaliSoundnessProg natBitVerifier {0}
            (if ρs = List.replicate m [true] then pure (k + 1, natGrindProof m leafHash root)
              else natGrindLoop m leafHash root fallback k) by
        simp only [micaliSoundnessProg, natGrindLoop, bind_assoc],
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      RandomOracle.answer_of_none _ _ _ (hc k (Nat.lt_succ_self k)), micaliOracleDist,
      PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.bind_apply]
    refine (tsum_kilianChallenges_natBit_false m (k + 1) _ ((1 - (1 / 2 : ℝ≥0∞) ^ m) ^ (k + 1))
      ?_ fun ρs _ hρ => ?_).trans (pow_succ' _ _).symm
    · dsimp only
      rw [ite_eq_left rfl, runWith_natBit_pure σ m (k + 1) (Nat.succ_ne_zero k) leafHash root hlen _
        (by rw [Function.update_of_ne (by simp), hleaf])
        (by rw [Function.update_of_ne (by simp), hroot]), Function.update_self]
      simp
    · dsimp only
      have hne : ∀ j ≠ k + 1, (.inr (j, root) : List Bool ⊕ ℕ × List Bool) ≠ .inr (k + 1, root) :=
        fun j hj h => hj (Prod.mk.inj (Sum.inr.inj h)).1
      rw [ite_eq_right hρ]
      exact ih (by omega) _ (by update_simp using hleaf) (by update_simp using hroot)
        ((Function.update_of_ne (hne fallback (by omega)) _ _).trans hfb)
        fun i hi => (Function.update_of_ne (hne (i + 1) (by omega)) _ _).trans (hc i (by omega))

/-- **Adaptive Merkle-committing Fiat-Shamir grinding bound (structured proofs, general `m`)**:
for every `σ m t_FS : ℕ`, `natGrindProver m t_FS` makes `2` Merkle queries (depth-1 tree) and at
most `t_FS` Fiat-Shamir queries while breaking `micaliSoundnessGame` on the complete 1-query
verifier `natBitVerifier` with exact probability `1 - (1 - (1 / 2) ^ m) ^ (t_FS + 1)`. -/
theorem succProbability_micali_natGrinding (σ m t_FS : ℕ) :
    Game.succProbability (micaliSoundnessGame natBitVerifier {0} (natGrindProver m t_FS) σ m) =
      1 - (1 - (1 / 2 : ℝ≥0) ^ m) ^ (t_FS + 1) := by
  refine succProbability_eq_one_sub_pow_of_false (p := 1 - (1 / 2 : ℝ≥0) ^ m) ?_
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_div (by norm_num),
    ENNReal.coe_one, ENNReal.coe_ofNat, micaliSoundnessGame,
    show micaliSoundnessProg natBitVerifier {0} (natGrindProver m t_FS) =
        ProbOracleComp.query (spec := MicaliSpec ℕ) (.inl [true]) >>= fun leafHash =>
          ProbOracleComp.query (spec := MicaliSpec ℕ)
              (.inl (Encoding.encProd Encoding.encBits Encoding.encBits (leafHash, leafHash))) >>=
            fun root => micaliSoundnessProg natBitVerifier {0}
              (natGrindLoop m leafHash root (t_FS + 1) t_FS) by
        simp only [micaliSoundnessProg, natGrindProver, bind_assoc],
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    RandomOracle.answer_of_none _ _ _ rfl, micaliOracleDist, PMF.map_bind, PMF.bind_map,
    Function.comp_def, PMF.bind_apply]
  refine tsum_uniformList_const σ _ _ fun leafHash hllen => ?_
  dsimp only
  have hne : (.inl (Encoding.encProd Encoding.encBits Encoding.encBits
      (leafHash, leafHash)) : List Bool ⊕ ℕ × List Bool) ≠ .inl [true] :=
    fun h => encProd_self_ne_singleton_true leafHash (Sum.inl.inj h)
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    RandomOracle.answer_of_none _ _ _ (by rw [Function.update_of_ne hne]),
    micaliOracleDist, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.bind_apply]
  refine tsum_uniformList_const σ _ _ fun root hrlen => ?_
  dsimp only
  exact runWith_natGrindLoop_false σ m leafHash root (hllen.trans hrlen.symm) (t_FS + 1) t_FS
    (Nat.lt_succ_self t_FS) _ (by rw [Function.update_of_ne hne.symm, Function.update_self])
    (Function.update_self _ _ _) (by update_simp) fun _ _ => by update_simp

private theorem runWith_micaliVerifyRawBounded_natGrindProof (σ m x : ℕ) (leafHash root : List Bool)
    (hleaf : leafHash.length = σ) (hroot : root.length = σ)
    (c : RandomOracle.Cache (MicaliSpec ℕ))
    (hc : ∀ ρs, c (.inr (x, root)) = some ρs →
      ρs ∈ MicaliSupportReply natBitVerifier σ m (.inr (x, root))) :
    OracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
        (micaliVerifyRawBounded natBitVerifier σ m x
          (encMicaliProof (natGrindProof m leafHash root))) c =
      OracleComp.runWith (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
        (micaliVerify natBitVerifier x (natGrindProof m leafHash root)) c := by
  have hresp : ∀ k, (encKilianResponse (List.replicate k [⟨true, [leafHash]⟩])).length =
      k * (8 * σ + 19) := fun k => by
    induction k with
    | zero => simp [encKilianResponse, Encoding.encList_nil]
    | succ k ih =>
      simp only [List.replicate_succ, encKilianResponse, Encoding.encList_cons,
        Encoding.encList_nil, encKilianOpening_apply, Encoding.encProd_apply,
        Encoding.encBool_apply, Encoding.encBits_apply, id_eq, List.length_append,
        Encoding.length_delimit, List.length_singleton, List.length_nil, hleaf] at ih ⊢
      rw [ih]
      ring
  unfold micaliVerifyRawBounded micaliVerify
  rw [(micaliHasRootPrefix_encMicaliProof_iff ..).trans (decide_eq_true hroot),
    undelimit_take_encMicaliProof (σ := σ) (natGrindProof m leafHash root) hroot.le]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleComp.runWith_bind,
    OracleComp.liftRight_query, OracleComp.runWith_query]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ρs, c₁⟩ hmem => ?_
  have hsupp : ρs ∈ MicaliSupportReply natBitVerifier σ m (.inr (x, root)) :=
    (mem_support_answer_micaliOracleDist natBitVerifier σ m
      (P := fun q a => q = .inr (x, root) → a ∈ MicaliSupportReply natBitVerifier σ m q)
      (fun _ _ h _ => h) (fun q' b hq' heq => by
        subst heq
        exact hc b hq') hmem).1 rfl
  have hch : (ρs.length == m && ρs.all fun ρ => ρ.length == natBitVerifier.coins x) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact hsupp
  have hnotgt : ¬ (encMicaliProof (natGrindProof m leafHash root)).length >
      kilianRawProverCap natBitVerifier (List.replicate σ false) x ρs := by
    unfold kilianRawProverCap
    rw [kilianDepth_natBitVerifier]
    simp only [encMicaliProof_apply, encMicaliProofFields, Encoding.encProd_apply,
      Encoding.encBits_apply, id_eq, List.length_append, Encoding.length_delimit, natGrindProof,
      hroot, hresp, natBitVerifier, kilianOpeningEncBound, List.length_replicate,
      List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul, hsupp.1]
    have hstep : 8 * σ + 19 = 2 * (1 * (2 * (3 + 1 * (2 * σ + 1)) + 1)) + 1 := by omega
    rw [hstep]
    omega
  have hstruct : kilianStructValid natBitVerifier x root ρs
      (List.replicate m [⟨true, [leafHash]⟩]) = true := by
    simp only [kilianStructValid, Bool.and_eq_true, beq_iff_eq, List.length_replicate, hsupp.1,
      true_and, List.all_eq_true]
    intro ⟨ρ, answers⟩ hzip
    have hans := List.eq_of_mem_replicate (List.of_mem_zip hzip).2
    subst hans
    have hq : natBitVerifier.queries (x, ρ) = [0] := rfl
    simp only [kilianCheckStructValid, hq, kilianDepth_natBitVerifier,
      kilianPosition_natBitVerifier, List.length_singleton, List.all_cons, List.all_nil, hleaf,
      hroot, beq_self_eq_true, Bool.and_true, Nat.zero_add, Nat.clog_one_right,
      Nat.zero_le, decide_true]
  rw [hch, ite_eq_right (by decide : ¬ (!true) = true), ite_eq_right hnotgt,
    micaliProofDecoder.decode_enc]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, natGrindProof,
    hstruct]

private theorem micaliRawSoundnessGame_natGrindRawProver_eq (σ m t_FS : ℕ) :
    micaliRawSoundnessGame natBitVerifier {0} (natGrindRawProver m t_FS) σ m =
      micaliSoundnessGame natBitVerifier {0} (natGrindProver m t_FS) σ m := by
  let Inv : RandomOracle.Cache (MicaliSpec ℕ) → Prop :=
    fun c => ∀ q a, c q = some a → a ∈ MicaliSupportReply natBitVerifier σ m q
  have hloop_out : ∀ leafHash root fallback k c x prf c', Inv c →
      ((x, prf), c') ∈ (ProbOracleComp.runWith
          (RandomOracle.answer (micaliOracleDist natBitVerifier σ m))
          (natGrindLoop m leafHash root fallback k) c).support →
        prf = natGrindProof m leafHash root ∧ Inv c' := by
    intro leafHash root fallback k
    induction k with
    | zero =>
      intro c x prf c' hc hmem
      simp only [natGrindLoop, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact ⟨hmem.1.2, hmem.2 ▸ hc⟩
    | succ k ih =>
      intro c x prf c' hc hmem
      obtain ⟨⟨ρs, c₁⟩, hq, hrest⟩ := (PMF.mem_support_bind_iff ..).mp (by
        simpa only [natGrindLoop, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          using hmem)
      have hc₁ := (mem_support_answer_micaliOracleDist natBitVerifier σ m
        (fun _ _ h => h) hc hq).2
      split_ifs at hrest
      · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hrest
        exact ⟨hrest.1.2, hrest.2 ▸ hc₁⟩
      · exact ih c₁ x prf c' hc₁ hrest
  simp only [micaliRawSoundnessGame, micaliSoundnessGame, micaliRawSoundnessProg,
    micaliSoundnessProg, natGrindRawProver, bind_assoc, pure_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_liftRight, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨x, prf⟩, c₁⟩ hmem => ?_
  supp_cases hmem [natGrindProver, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    with ⟨⟨leafHash, c₀⟩, hq0, ⟨root, c₀'⟩, hq1, hloop⟩
  obtain ⟨hleaf_len, hc₀⟩ := mem_support_answer_micaliOracleDist natBitVerifier σ m
    (fun _ _ h => h) (fun _ _ h => by simp at h) hq0
  obtain ⟨hroot_len, hc₀'⟩ := mem_support_answer_micaliOracleDist natBitVerifier σ m
    (fun _ _ h => h) hc₀ hq1
  obtain ⟨rfl, hc₁⟩ := hloop_out leafHash root (t_FS + 1) t_FS c₀' x prf c₁ hc₀' hloop
  rw [runWith_micaliVerifyRawBounded_natGrindProof σ m x leafHash root hleaf_len hroot_len c₁
    fun ρs hρs => hc₁ _ ρs hρs]

/-- **Adaptive Merkle-committing Fiat-Shamir grinding bound (raw-byte proofs, general `m`)**:
for every `σ m t_FS : ℕ`, `natGrindRawProver m t_FS` makes `2` Merkle queries (depth-1 tree) and at
most `t_FS` Fiat-Shamir queries while outputting valid exact-`σ`-bit-root raw proofs that break
`micaliRawSoundnessGame` on the complete 1-query verifier `natBitVerifier` with exact probability
`1 - (1 - (1 / 2) ^ m) ^ (t_FS + 1)`. -/
theorem succProbability_micaliRaw_natGrinding (σ m t_FS : ℕ) :
    Game.succProbability
        (micaliRawSoundnessGame natBitVerifier {0} (natGrindRawProver m t_FS) σ m) =
      1 - (1 - (1 / 2 : ℝ≥0) ^ m) ^ (t_FS + 1) := by
  rw [micaliRawSoundnessGame_natGrindRawProver_eq]
  exact succProbability_micali_natGrinding σ m t_FS

/-- **Refutation of sub-grinding error for structured proofs (complete 1-query verifier, general
`m`)**: for any `(σ, m)` and any budget `r` permitting the 2 Merkle prover queries and `2 * m n₀`
verifier Merkle queries (`2 ≤ r.mtProver ∧ 2 * m n₀ ≤ r.mtVerifier`), any concrete error surface
smaller than `1 - (1 - (1 / 2) ^ m n₀) ^ (r.fsProver + 1)` fails `Game.SuccWithin`. -/
theorem not_succWithin_micali_natGrinding (σ m : ℕ → ℕ) {ε : ℕ → MicaliBudget → ℝ≥0}
    {n₀ : ℕ} {r : MicaliBudget} (hmt : 2 ≤ r.mtProver) (hv : 2 * m n₀ ≤ r.mtVerifier)
    (hε : ε n₀ r < 1 - (1 - (1 / 2 : ℝ≥0) ^ m n₀) ^ (r.fsProver + 1)) :
    ¬ Game.SuccWithin (fun P n => micaliSoundnessGame natBitVerifier {0} (P n) (σ n) (m n))
      (WithinMicali natBitVerifier σ m) ε := by
  intro h
  have hwithin := withinMicali_natGrindProver σ m n₀ r (t := r.fsProver) hmt le_rfl hv
  exact not_lt_of_ge ((succProbability_micali_natGrinding (σ n₀) (m n₀) r.fsProver) ▸
    h n₀ r (fun n => natGrindProver (m n) r.fsProver) hwithin) hε

/-- **Refutation of sub-grinding error for raw-byte proofs (complete 1-query verifier, exact
`σ`-bit roots, general `m`)**: for any `(σ, m)` and any budget `r` with
`2 ≤ r.mtProver ∧ 2 * m n₀ ≤ r.mtVerifier`, any concrete error surface smaller than
`1 - (1 - (1 / 2) ^ m n₀) ^ (r.fsProver + 1)` fails `Game.SuccWithin` on
`micaliRawSoundnessGame`. -/
theorem not_succWithin_micaliRaw_natGrinding (σ m : ℕ → ℕ) {ε : ℕ → MicaliBudget → ℝ≥0}
    {n₀ : ℕ} {r : MicaliBudget} (hmt : 2 ≤ r.mtProver) (hv : 2 * m n₀ ≤ r.mtVerifier)
    (hε : ε n₀ r < 1 - (1 - (1 / 2 : ℝ≥0) ^ m n₀) ^ (r.fsProver + 1)) :
    ¬ Game.SuccWithin (fun P n => micaliRawSoundnessGame natBitVerifier {0} (P n) (σ n) (m n))
      (WithinMicaliRaw natBitVerifier σ m 1) ε := by
  intro h
  have hwithin := withinMicaliRaw_natGrindRawProver σ m n₀ r (t := r.fsProver) hmt le_rfl hv
  exact not_lt_of_ge ((succProbability_micaliRaw_natGrinding (σ n₀) (m n₀) r.fsProver) ▸
    h n₀ r (fun n => natGrindRawProver (m n) r.fsProver) hwithin) hε

end Attacks

end Cslib.Crypto
