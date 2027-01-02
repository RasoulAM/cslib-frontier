/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.ZeroKnowledge
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Attacks and Salted-vs-Unsalted Separation for Fiat-Shamir NIZK

This module gives a concrete complete, special-sound, `SpecialHVZK`, commitment-unpredictable
Sigma protocol `xorSigma k : SigmaProtocol Unit Bool (BitString k) (BitString k) (BitString k)`
and proves that salting is necessary against large preprocessing advice for **both** soundness and
zero knowledge:

* **Unsalted soundness break (`Salt = Unit`, `S = k`, `T = 0`)**: an offline-precomputed challenge
  fixed point yields an accepting proof of `false` with zero online RO queries with probability
  `1 - (1 - 1 / 2 ^ k) ^ (2 ^ k) >= 3 / 5`, whereas salting with `Salt = BitString 16` keeps all
  `(6, 1)`-`AI-ROM` provers below `1 / 4`.
* **Unsalted zero-knowledge break (`Salt = Unit`, `q = 1`, `T = 0`)**: when `|(BitString k ->
  BitString k)| <= 2 ^ S`, storing the unsalted challenge table in `S` advice bits distinguishes
  real proofs from simulated proofs with exact advantage `1 - 1 / 2 ^ k` (`31 / 32` at `k = 5,
  S = 160`), whereas salting with `Salt = BitString 24` keeps all `(160, 1)`-`AI-ROM`
  distinguishers below `1 / 4`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedNIZK.xorSigma`, `Cslib.Crypto.AIROM.SaltedNIZK.xorCommit`,
  `Cslib.Crypto.AIROM.SaltedNIZK.xorSim`: concrete XOR-mask Sigma protocol, its `ProbComp`
  commitment sampler, and its `SpecialHVZK` simulator.
* `Cslib.Crypto.AIROM.SaltedNIZK.unsaltedNizkSoundAdversary`,
  `Cslib.Crypto.AIROM.SaltedNIZK.unsaltedNizkZkAdversary`: zero-RO-query unsalted preprocessing
  adversaries.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkSound_separation`: concrete soundness
  separation (`>= 3 / 5` unsalted at `T = 0` vs `< 1 / 4` salted at `T = 0` and `T = 1`).
* `Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkZk_separation`: concrete zero-knowledge
  separation (`= 31 / 32` unsalted at `T = 0` vs `< 1 / 4` salted at `T = 0` and `T = 1`).
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Crypto.Protocols Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Concrete XOR-Mask Sigma Protocol -/

/-- Concrete Sigma protocol on `BitString k` (`Witness = Unit`, `Statement = Bool`,
`Commitment = Challenge = Response = BitString k`): relation `fun _ x => x = true`, uniform
commitment `(ρ, ρ)`, response `ρ + c`, and verification `decide (resp = com + c) && (x || decide
(com = c))`. -/
@[expose] public noncomputable def xorSigma (k : ℕ) :
    SigmaProtocol Unit Bool (BitString k) (BitString k) (BitString k) where
  State := BitString k
  commit _ _ := (PMF.uniformOfFintype (BitString k)).map fun ρ => (ρ, ρ)
  respond _ _ ρ c := ρ + c
  verify x com c resp := decide (resp = com + c) && (x || decide (com = c))

/-- `ProbComp` commitment sampler realizing `(xorSigma k).commit`. -/
@[expose] public noncomputable def xorCommit (k : ℕ) (_ : Unit) (_ : Bool) :
    ProbComp (BitString k × BitString k) :=
  (fun ρ => (ρ, ρ)) <$> ProbComp.uniform (BitString k)

private noncomputable def xorSimulate (k : ℕ) (x : Bool) (c : BitString k) :
    PMF (BitString k × BitString k) :=
  if x then (PMF.uniformOfFintype (BitString k)).map fun ρ => (ρ, ρ + c)
  else PMF.pure (c, c + c)

/-- Witness-free `ProbComp` simulator for `xorSigma k`. -/
@[expose] public noncomputable def xorSim (k : ℕ) (x : Bool) (c : BitString k) :
    ProbComp (BitString k × BitString k) :=
  if x then (fun ρ => (ρ, ρ + c)) <$> ProbComp.uniform (BitString k)
  else pure (c, c + c)

private theorem xorSigma_commitRealizedBy (k : ℕ) :
    (xorSigma k).CommitRealizedBy (xorCommit k) := by
  intro _ _
  simp [xorCommit, xorSigma]

private theorem xorSigma_complete (k : ℕ) :
    (xorSigma k).Complete (fun _ x => x = true) := by
  intro w x h c tz htz
  simp only [SigmaProtocol.transcript, xorSigma, PMF.map_comp, Function.comp_def,
    PMF.mem_support_map_iff] at htz
  obtain ⟨ρ, -, rfl⟩ := htz
  simp [SigmaProtocol.Accepts, xorSigma, h]

private theorem xorSigma_uniqueBadChallenge (k : ℕ) :
    UniqueBadChallenge (xorSigma k) {x | x = true} fun _ com => com := by
  intro x com c resp hx h
  simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hx
  simp only [xorSigma, hx, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.symm

private theorem xorSigma_specialHVZK (k : ℕ) :
    (xorSigma k).SpecialHVZK (fun _ x => x = true) (xorSimulate k) where
  accepts x c tz htz := by
    cases x
    · simp only [xorSimulate, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at htz
      subst htz
      simp [SigmaProtocol.Accepts, xorSigma]
    · simp only [xorSimulate, ↓reduceIte, PMF.mem_support_map_iff] at htz
      obtain ⟨ρ, -, rfl⟩ := htz
      simp [SigmaProtocol.Accepts, xorSigma]
  transcript_eq w x h c := by
    subst h
    simp [xorSimulate, SigmaProtocol.transcript, xorSigma, PMF.map_comp, Function.comp_def]

private theorem eval_xorSim (k : ℕ) (x : Bool) (c : BitString k) :
    ProbComp.eval (xorSim k x c) = xorSimulate k x c := by
  cases x <;> simp [xorSim, xorSimulate]

private theorem xorSigma_unpredictableCommitments (k : ℕ) :
    (xorSigma k).UnpredictableCommitments (fun _ x => x = true)
      ((Fintype.card (BitString k) : ℝ≥0)⁻¹) := by
  intro w x _ com
  simp [xorSigma, PMF.map_comp, Function.comp_def]

/-! ### Unsalted Zero-RO-Query Soundness Attack -/

private def comEmb (k S : ℕ) (hS : k ≤ S) : BitString k ↪ BitString S :=
  ⟨BitString.zeroExtend, BitString.zeroExtend_injective hS⟩

/-- Zero-RO-query preprocessing soundness attacker against unsalted (`Salt = Unit`) `xorSigma k`
when `k <= S`. -/
public noncomputable def unsaltedNizkSoundAdversary (k S : ℕ) (hS : k ≤ S) :
    AIROMAdversary (Unit × (Bool × BitString k)) (BitString k) S Unit
      (Bool × BitString k × BitString k) where
  preprocess H :=
    open scoped Classical in
    let com : BitString k :=
      if h : ∃ c : BitString k, H ((), (false, c)) = c then
        Classical.choose h
      else fun _ => false
    comEmb k S hS com
  online σ _ :=
    let com := Function.invFun (comEmb k S hS) σ
    pure (false, com, com + com)

private theorem isQueryBounded_unsaltedNizkSoundAdversary (k S : ℕ) (hS : k ≤ S) :
    (unsaltedNizkSoundAdversary k S hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact unsalted soundness break probability `1 - (1 - 1 / 2 ^ k) ^ (2 ^ k)`. -/
public theorem succProbability_unsaltedNizkSound_eq (k S : ℕ) (hS : k ≤ S) :
    (Game.succProbability (nizkSoundGame (xorSigma k) {x | x = true}
      (unsaltedNizkSoundAdversary k S hS)) : ℝ) =
      1 - (1 - 1 / (2 ^ k : ℝ)) ^ (2 ^ k) := by
  classical
  let D := Unit × (Bool × BitString k)
  let emb : BitString k ↪ D :=
    ⟨fun c => ((), (false, c)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  have hrun (H : D → BitString k) :
      Pr[(nizkSoundExp (xorSigma k) {x | x = true}
        ((unsaltedNizkSoundAdversary k S hS).online
          ((unsaltedNizkSoundAdversary k S hS).preprocess H))).run fun q => pure (H q)] =
        if ∃ c : BitString k, H ((), (false, c)) = c then (1 : ℝ) else 0 := by
    simp only [nizkSoundExp, corrHit, unsaltedNizkSoundAdversary, run_bind, run_sample, run_query,
      run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform, Finset.univ_unique,
      Finset.sum_singleton]
    rw [Function.leftInverse_invFun (comEmb k S hS).injective]
    by_cases hex : ∃ c : BitString k, H ((), (false, c)) = c
    · have hc : H ((), (false, Classical.choose hex)) = Classical.choose hex :=
        Classical.choose_spec hex
      simp [hex, forgeWin, forgeKey, xorSigma, hc]
    · have hne : H ((), (false, fun _ : Fin k => false)) ≠ fun _ => false := fun hc => hex ⟨_, hc⟩
      simp [hex, forgeWin, forgeKey, xorSigma, hne.symm]
  have hbind := Probability.PMF.bind_apply_toReal (uniformOracle D (BitString k))
    (fun H => ProbComp.eval ((nizkSoundExp (xorSigma k) {x | x = true}
      ((unsaltedNizkSoundAdversary k S hS).online
        ((unsaltedNizkSoundAdversary k S hS).preprocess H))).run fun q => pure (H q))) true
  rw [Game.coe_succProbability, nizkSoundGame, airomGame, hbind]
  simp only [hrun]
  let shift : (D → BitString k) ≃ (D → BitString k) :=
    { toFun := fun H q => H q - q.2.2
      invFun := fun H q => H q + q.2.2
      left_inv := fun H => funext fun q => add_sub_cancel_right (H q) q.2.2
      right_inv := fun H => funext fun q => sub_add_cancel (H q) q.2.2 }
  have hmap : (uniformOracle D (BitString k)).map shift = uniformOracle D (BitString k) := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_map_equiv shift
  have hshift := Probability.PMF.sum_map_mul (uniformOracle D (BitString k)) shift
    (fun H => if ∃ c : BitString k, H (emb c) = 0 then (1 : ℝ) else 0)
  rw [hmap] at hshift
  have hprob := prob_uniformOracle_exists_eq emb (0 : BitString k)
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hprob
  refine (Finset.sum_congr rfl fun H _ => ?_).trans (hshift.symm.trans hprob)
  congr 1
  refine if_congr (exists_congr fun c => ?_) rfl rfl
  exact sub_eq_zero.symm

/-- For every `k <= S`, the unsalted zero-RO-query soundness attacker succeeds with probability at
least `3 / 5`. -/
public theorem three_fifths_le_unsaltedNizkSound (k S : ℕ) (hS : k ≤ S) :
    (3 / 5 : ℝ) ≤
      (Game.succProbability (nizkSoundGame (xorSigma k) {x | x = true}
        (unsaltedNizkSoundAdversary k S hS)) : ℝ) := by
  rw [succProbability_unsaltedNizkSound_eq k S hS]
  have hle := one_sub_inv_pow_le_two_fifths (n := 2 ^ k) (Nat.one_le_pow k 2 two_pos)
  push_cast at hle
  linarith

/-! ### Unsalted Zero-RO-Query Zero-Knowledge Attack -/

/-- Zero-RO-query preprocessing zero-knowledge distinguisher against unsalted (`Salt = Unit`)
`xorSigma k` when `|(BitString k -> BitString k)| <= 2 ^ S`. -/
public noncomputable def unsaltedNizkZkAdversary (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    NizkZkAdversary Unit Unit Bool (BitString k) (BitString k) (BitString k) Unit S where
  preprocess H := tableEmb hS fun com => H ((), (true, com))
  online σ inp :=
    match inp.2 with
    | none => pure (.prove () true ())
    | some ((), some (com, resp)) =>
      pure (.done (decide (resp = com + Function.invFun (tableEmb hS) σ com)))
    | some ((), none) => pure (.done false)

private theorem isQueryBounded_unsaltedNizkZkAdversary (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (unsaltedNizkZkAdversary k S hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedNizkZkAdversary]
    rcases inp with ⟨_, none | ⟨⟨⟩, none | ⟨_, _⟩⟩⟩
    · exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedNizkZk_real_eq_one (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (Game.succProbability
      (nizkZkRealGame (xorSigma k) (xorCommit k) (fun _ x => x) 1
        (unsaltedNizkZkAdversary k S hS)) : ℝ) = 1 := by
  let A := unsaltedNizkZkAdversary k S hS
  have hrun (H : Unit × (Bool × BitString k) → BitString k) :
      ProbComp.eval ((nizkZkRealExp (xorSigma k) (xorCommit k) (fun _ x => x) 1
        (A.online (A.preprocess H))).run fun q => pure (H q)) = PMF.pure true := by
    simp only [nizkZkRealExp, nizkZkRealLoop, A, unsaltedNizkZkAdversary, run_bind, run_sample,
      run_query, run_pure, pure_bind, xorSigma, xorCommit, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_uniform]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    simp [Function.comp_def, ProbComp.eval_pure, PMF.bind_const]
  have hgame : nizkZkRealGame (xorSigma k) (xorCommit k) (fun _ x => x) 1 A = PMF.pure true := by
    dsimp only [nizkZkRealGame, airomGame]
    simp [hrun, PMF.bind_const]
  rw [Game.coe_succProbability, hgame]
  simp

private theorem unsaltedNizkZk_sim_eq_inv (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (Game.succProbability
      (nizkZkSimGame (fun _ x => x) (xorSim k) 1 (unsaltedNizkZkAdversary k S hS)) : ℝ) =
      1 / (2 ^ k : ℝ) := by
  let A := unsaltedNizkZkAdversary k S hS
  have hrun (H : Unit × (Bool × BitString k) → BitString k) :
      ProbComp.eval ((nizkZkSimExp (fun _ x => x) (xorSim k) 1
        (A.online (A.preprocess H))).run fun q => pure (H q)) true =
        (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ := by
    simp only [nizkZkSimExp, nizkZkSimLoop, simulateState_pure, StateT.run_pure, run_pure,
      run_bind, run_sample, pure_bind, A, unsaltedNizkZkAdversary, ↓reduceIte, xorSim,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map,
      Function.comp_def, PMF.bind_apply]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
      ProbComp.eval_pure, PMF.pure_apply, add_right_inj]
    have hsum :
        (∑ _ρ : BitString k,
          (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ * (Fintype.card (BitString k) : ℝ≥0∞)⁻¹) =
          (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        one_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr (M := ℝ≥0∞) rfl fun ρ _ => ?_) hsum
    rw [Finset.sum_eq_single (H ((), true, ρ))]
    · simp
    · intro a _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have htrue : nizkZkSimGame (fun _ x => x) (xorSim k) 1 A true =
      (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ := by
    rw [nizkZkSimGame, airomGame, PMF.bind_apply]
    simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, htrue, ENNReal.toReal_inv, ENNReal.toReal_natCast, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- Exact unsalted zero-knowledge distinguishing advantage `1 - 1 / 2 ^ k` at `q = 1`, `T = 0`. -/
public theorem advantage_unsaltedNizkZk_eq (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (Game.advantage
      (nizkZkRealGame (xorSigma k) (xorCommit k) (fun _ x => x) 1 (unsaltedNizkZkAdversary k S hS))
      (nizkZkSimGame (fun _ x => x) (xorSim k) 1 (unsaltedNizkZkAdversary k S hS)) : ℝ) =
      1 - 1 / (2 ^ k : ℝ) := by
  rw [Game.coe_advantage, unsaltedNizkZk_real_eq_one k S hS, unsaltedNizkZk_sim_eq_inv k S hS,
    abs_of_nonneg]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith [one_div_le_one_div_of_le one_pos hpow |>.trans_eq one_div_one]

/-! ### Concrete Salted-vs-Unsalted Separation Witnesses -/

/-- **Concrete Soundness Separation (`xorSigma 6`, `S = 6`).** An unsalted (`Salt = Unit`)
`(6, 0)`-`AI-ROM` prover wins with probability at least `3 / 5`, whereas with `Salt = BitString 16`
every `(6, 1)`-`AI-ROM` prover wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_nizkSound_separation :
    (∃ A : AIROMAdversary (Unit × (Bool × BitString 6)) (BitString 6) 6 Unit
        (Bool × BitString 6 × BitString 6),
      A.IsQueryBounded 0 ∧
        (3 / 5 : ℝ) ≤ (Game.succProbability (nizkSoundGame (xorSigma 6) {x | x = true} A) : ℝ)) ∧
    (∀ A : AIROMAdversary (BitString 16 × (Bool × BitString 6)) (BitString 6) 6 (BitString 16)
        (Bool × BitString 6 × BitString 6),
      A.IsQueryBounded 1 →
        (Game.succProbability (nizkSoundGame (xorSigma 6) {x | x = true} A) : ℝ) < 1 / 4) := by
  refine ⟨⟨unsaltedNizkSoundAdversary 6 6 le_rfl,
    isQueryBounded_unsaltedNizkSoundAdversary 6 6 le_rfl,
    three_fifths_le_unsaltedNizkSound 6 6 le_rfl⟩, fun A hA => ?_⟩
  have hbd := airom_nizkSound_le (xorSigma_uniqueBadChallenge 6) A hA (P := 200) (by omega)
    (slack := (4 : ℝ)) (by norm_num)
  have hlog : Real.exp (Real.log 2 * ((6 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (200 : ℝ)) ≤ 2 := by
    have hle : Real.log 2 * ((6 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (200 : ℝ) ≤ Real.log 2 := by
      have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log two_pos)
  have hnonneg : (0 : ℝ) ≤ (200 : ℝ) / (Fintype.card (BitString 16) : ℝ) +
      ((1 + 1 : ℕ) : ℝ) / (Fintype.card (BitString 6) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hlog hnonneg
  rw [BitString.card, BitString.card] at hbd hmul
  rw [Real.rpow_neg zero_le_two] at hbd
  norm_num at hbd hmul ⊢
  linarith

/-- **Concrete Zero-Knowledge Separation (`xorSigma 5`, `S = 160`, `q = 1`).** An unsalted
(`Salt = Unit`) `(160, 0)`-`AI-ROM` distinguisher achieves advantage `31 / 32`, whereas with
`Salt = BitString 24` every `(160, 1)`-`AI-ROM` distinguisher has advantage strictly below `1 / 4`.
-/
public theorem salted_vs_unsalted_nizkZk_separation {State : Type} :
    (∃ A : NizkZkAdversary Unit Unit Bool (BitString 5) (BitString 5) (BitString 5) Unit 160,
      A.IsQueryBounded 0 ∧
        (Game.advantage
          (nizkZkRealGame (xorSigma 5) (xorCommit 5) (fun _ x => x) 1 A)
          (nizkZkSimGame (fun _ x => x) (xorSim 5) 1 A) : ℝ) = 31 / 32) ∧
    (∀ A : NizkZkAdversary (BitString 24) Unit Bool (BitString 5) (BitString 5) (BitString 5)
        State 160,
      A.IsQueryBounded 1 →
        (Game.advantage
          (nizkZkRealGame (xorSigma 5) (xorCommit 5) (fun _ x => x) 1 A)
          (nizkZkSimGame (fun _ x => x) (xorSim 5) 1 A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by
    rw [Fintype.card_fun, BitString.card]
    norm_num
  refine ⟨⟨unsaltedNizkZkAdversary 5 160 hS, isQueryBounded_unsaltedNizkZkAdversary 5 160 hS, ?_⟩,
    fun A hA => ?_⟩
  · rw [advantage_unsaltedNizkZk_eq 5 160 hS]
    norm_num
  · have hbd := airom_nizkZk_le (q := 1) (xorSigma 5) (xorSigma_commitRealizedBy 5)
      (fun _ x => x) (fun _ _ h => h) (xorSigma_specialHVZK 5) (xorSim 5) (eval_xorSim 5)
      (xorSigma_unpredictableCommitments 5) A hA (P := 16384) (by omega) (slack := (4 : ℝ))
      (by norm_num)
    have hch : Nat.choose 1 2 = 0 := rfl
    rw [BitString.card, BitString.card, Real.rpow_neg zero_le_two, hch] at hbd
    refine hbd.trans_lt ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    calc (16384 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) +
          ((1 * ((1 + 1) * 1) + 0 : ℕ) : ℝ) * (((((2 ^ 5 : ℕ) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) +
          2 * Real.log 2 * ((160 : ℝ) + 4) * (((1 + 1) * 1 + 1 : ℕ) : ℝ) / (16384 : ℝ) +
          ((2 : ℝ) ^ (4 : ℕ))⁻¹
        ≤ (16384 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) +
          ((1 * ((1 + 1) * 1) + 0 : ℕ) : ℝ) * (((((2 ^ 5 : ℕ) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) +
          2 * 1 * ((160 : ℝ) + 4) * (((1 + 1) * 1 + 1 : ℕ) : ℝ) / (16384 : ℝ) +
          ((2 : ℝ) ^ (4 : ℕ))⁻¹ := by gcongr
      _ < 1 / 4 := by norm_num

/-! ### Inline Non-Vacuity Witnesses (`T = 1`, Boundary, and Asymptotic) -/

private example {Salt : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (H : Salt × (Bool × BitString 8) → BitString 8) (a : Salt) :
    ProbComp.eval (do
      let ts ← xorCommit 8 () true
      return fsVerify (xorSigma 8) H a true (fsProve (xorSigma 8) H a () true ts)) =
      PMF.pure true :=
  fsVerify_fsProve_prob (xorSigma_complete 8) (xorSigma_commitRealizedBy 8) H a rfl

private example {Salt : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : AIROMAdversary (Salt × (Bool × BitString 8)) (BitString 8) 0 Salt
      (Bool × BitString 8 × BitString 8))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (nizkSoundGame (xorSigma 8) {x | x = true} A) : ℝ) < 1 / 4 := by
  refine (rom_nizkSound_le (xorSigma_uniqueBadChallenge 8) A hA).trans_lt ?_
  rw [BitString.card]
  norm_num

private example {Salt State : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : NizkZkAdversary Salt Unit Bool (BitString 8) (BitString 8) (BitString 8) State 0)
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (nizkZkRealGame (xorSigma 8) (xorCommit 8) (fun _ x => x) 1 A)
      (nizkZkSimGame (fun _ x => x) (xorSim 8) 1 A) : ℝ) < 1 / 4 := by
  refine (rom_nizkZk_le (xorSigma 8) (xorSigma_commitRealizedBy 8) (fun _ x => x)
    (fun _ _ h => h) (xorSigma_specialHVZK 8) (xorSim 8) (eval_xorSim 8)
    (xorSigma_unpredictableCommitments 8) A hA).trans_lt ?_
  rw [BitString.card]
  norm_num

private example {Salt State : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : NizkZkAdversary Salt Unit Bool (BitString 8) (BitString 8) (BitString 8) State 0)
    (hA : A.IsQueryBounded 0) :
    Game.advantage (nizkZkRealGame (xorSigma 8) (xorCommit 8) (fun _ x => x) 1 A)
      (nizkZkSimGame (fun _ x => x) (xorSim 8) 1 A) = 0 := by
  have h := rom_nizkZk_le (q := 1) (xorSigma 8) (xorSigma_commitRealizedBy 8) (fun _ x => x)
    (fun _ _ h => h) (xorSigma_specialHVZK 8) (xorSim 8) (eval_xorSim 8)
    (xorSigma_unpredictableCommitments 8) A hA
  exact nonpos_iff_eq_zero.mp (NNReal.coe_le_coe.mp (by simpa using h))

private example {Salt State : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × (Bool × BitString 8)) (BitString 8) 0)
    (B : NizkZkOnline Salt Unit Bool (BitString 8) (BitString 8) (BitString 8) State)
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.advantage (bfromGame O (nizkZkRealExp (xorSigma 8) (xorCommit 8) (fun _ x => x) 0) B)
      (bfromGame O (nizkZkSimExp (fun _ x => x) (xorSim 8) 0) B) = 0 := by
  have h := bfrom_nizkZk_le (q := 0) (xorSigma 8) (xorSigma_commitRealizedBy 8) (fun _ x => x)
    (fun _ _ h => h) (xorSigma_specialHVZK 8) (xorSim 8) (eval_xorSim 8)
    (xorSigma_unpredictableCommitments 8) O B hB
  exact nonpos_iff_eq_zero.mp (NNReal.coe_le_coe.mp (by simpa using h))

private example
    (A : ∀ n, AIROMAdversary (BitString n × (Bool × BitString n)) (BitString n) n (BitString n)
      (Bool × BitString n × BitString n))
    (hA : ∀ n, (A n).IsQueryBounded (n + 1)) :
    Negligible (fun n => Game.succProbability (nizkSoundGame (xorSigma n) {x | x = true} (A n))) :=
  negligible_airom_nizkSound xorSigma (fun _ => {x | x = true}) (fun _ _ com => com)
    (.of_forall fun n => xorSigma_uniqueBadChallenge n) (by fun_prop)
    (by
      have hcard : ∀ (n : ℕ), ((n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) =
          ((n : ℝ≥0) / (2 : ℝ≥0) ^ n) := fun n => by simp
      simp_rw [hcard]
      negligible)
    (by
      have hinv : ∀ (n : ℕ), (Fintype.card (BitString n) : ℝ≥0)⁻¹ = ((2 : ℝ≥0) ^ n)⁻¹ :=
        fun n => by simp
      simp_rw [hinv]
      negligible)
    A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, NizkZkAdversary (BitString n) Unit Bool (BitString n) (BitString n) (BitString n)
      (State n) n)
    (hA : ∀ n, (A n).IsQueryBounded (n + 1)) :
    Negligible (fun n =>
      Game.advantage (nizkZkRealGame (xorSigma n) (xorCommit n) (fun _ x => x) n (A n))
        (nizkZkSimGame (fun _ x => x) (xorSim n) n (A n))) :=
  negligible_airom_nizkZk xorSigma xorCommit (.of_forall fun n => xorSigma_commitRealizedBy n)
    (fun _ _ x => x = true) (fun _ _ x => x) (.of_forall fun _ _ _ h => h) xorSimulate
    (.of_forall fun n => xorSigma_specialHVZK n) xorSim (.of_forall fun n => eval_xorSim n)
    (.of_forall fun n => xorSigma_unpredictableCommitments n)
    (by
      have hinv : ∀ (n : ℕ), (Fintype.card (BitString n) : ℝ≥0)⁻¹ = ((2 : ℝ≥0) ^ n)⁻¹ :=
        fun n => by simp
      simp_rw [hinv]
      negligible)
    PolynomiallyBounded.id (by fun_prop)
    (by
      have hcard : ∀ (n : ℕ), ((n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) =
          ((n : ℝ≥0) / (2 : ℝ≥0) ^ n) := fun n => by simp
      simp_rw [hcard]
      negligible)
    A (.of_forall hA)

end Cslib.Crypto.AIROM.SaltedNIZK
