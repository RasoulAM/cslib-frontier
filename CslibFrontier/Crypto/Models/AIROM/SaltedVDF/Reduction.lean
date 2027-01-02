/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Planting
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Adaptive-Root Extraction Reduction for Salted Wesolowski VDF

Proves the concrete `(P, T)`-`BF-ROM` soundness reduction for salted Wesolowski VDF over any finite
abelian group `G`:

* `Cslib.Crypto.AIROM.SaltedVDF.bfrom_saltedVdfSoundness_le`: against any `P`-bit-fixing oracle
  `O`, every `T`-query prover `B` cheats in `saltedVdfSoundnessExperiment` with probability at most
  `P / |Salt| + (T + 1) * Pr[saltedVdfAdaptiveRootGame]`.

The reduction decouples every unfixed salt slice via `BitFixingOracle.toPMF_bind_bind_extend`,
tracks distinct fresh salt-`a` queries directly via `ProbOracleComp.runState` with
`freshSaltDetOracle`, partitions winning outputs via `Cslib.Probability.PMF.map_true_le_sum`, and
applies the per-index cylinder-sum coupling `expected_saltedVdfTrack_le_root` from
`CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Planting`.
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {Salt G Time Chall : Type}

/-- Partition the soundness win probability under a fixed oracle `H` across the at most `T + 1`
distinct salt-`a` queries tracked by `freshSaltDetOracle` (including the verifier's final query). -/
private theorem prob_saltedVdfSoundnessCheck_le_sum_track [DecidableEq Salt] [CommGroup G]
    [DecidableEq G] [DecidableEq Time] {T : ℕ} (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H : SaltedVdfDomain Salt G Time → Chall)
    {p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)}
    (hp : p.IsQueryBounded T) :
    Pr[(saltedVdfSoundnessCheck steps lOf a p).run fun q => pure (H q)] ≤
      ∑ i : Fin (T + 1),
        Pr[(ProbOracleComp.runState p (freshSaltDetOracle a H)).run [] >>= fun ⟨claim, seen⟩ =>
          pure (vdfWinPred steps lOf a H claim &&
            decide ((finalSeen claim seen).reverse[i.val]? = some claim.stmt))] := by
  let μ := ProbComp.eval ((ProbOracleComp.runState p (freshSaltDetOracle a H)).run [])
  have hreal : ProbComp.eval ((saltedVdfSoundnessCheck steps lOf a p).run fun q => pure (H q)) =
      μ.map fun ⟨claim, _⟩ => vdfWinPred steps lOf a H claim := by
    change _ = PMF.map (vdfWinPred steps lOf a H ∘ Prod.fst) _
    rw [← PMF.map_comp, map_fst_freshSaltDet]
    simp only [saltedVdfSoundnessCheck, run_bind, run_query, run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  have htrack (i : Fin (T + 1)) :
      ProbComp.eval ((ProbOracleComp.runState p (freshSaltDetOracle a H)).run [] >>=
          fun ⟨claim, seen⟩ => pure (vdfWinPred steps lOf a H claim &&
            decide ((finalSeen claim seen).reverse[i.val]? = some claim.stmt))) =
        μ.map fun ⟨claim, seen⟩ => vdfWinPred steps lOf a H claim &&
          decide ((finalSeen claim seen).reverse[i.val]? = some claim.stmt) := by
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  rw [hreal]
  simp_rw [htrack]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)
    (Probability.PMF.map_true_le_sum μ Finset.univ ?_)).trans_eq
    (ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _)
  rintro ⟨claim, seen⟩ hcs hwin
  have hlen : seen.length ≤ T := by
    simpa using measure_runState_le (cost := fun _ => 1) hp (freshSaltDetOracle a H)
      List.length (fun ⟨a', s'⟩ st z hz => by
        dsimp only [freshSaltDetOracle, StateT.run] at hz
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hz
        rw [hz.2]
        split_ifs
        · simp
        · simp) [] (claim, seen) hcs
  have hmem : claim.stmt ∈ (finalSeen claim seen).reverse := by
    rw [List.mem_reverse]
    unfold finalSeen
    split_ifs with h
    · exact h
    · simp
  have hflen : (finalSeen claim seen).reverse.length ≤ T + 1 := by
    rw [List.length_reverse]
    unfold finalSeen
    split_ifs
    · omega
    · simpa using Nat.add_le_add_right hlen 1
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨k, lt_of_lt_of_le hk hflen⟩, Finset.mem_univ _, by
    simp [hwin, List.getElem?_eq_getElem hk, hget]⟩

end Helpers

/-! ### Main `BF-ROM` Adaptive-Root Reduction Theorem -/

private theorem bfrom_saltedVdfSoundness_split {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) :
    (Game.succProbability (bfromGame O (saltedVdfSoundnessExperiment steps lOf) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : SaltedVdfDomain Salt G Time → Chall, (O.toPMF H).toReal *
          Pr[(saltedVdfSoundnessCheck steps lOf a (B a)).run fun q => pure (H q)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedVdfSoundnessExperiment, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring

private theorem adaptiveRootGame_succ_eq {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) :
    ((T + 1 : ℕ) : ℝ) *
        (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H0 : SaltedVdfDomain Salt G Time → Chall, (O.toPMF H0).toReal *
          ∑ h : VdfStatement G Time → Chall,
            (uniformOracle (VdfStatement G Time) Chall h).toReal *
              ∑ i : Fin (T + 1),
                Pr[vdfRootStage1 a H0 h i.val (B a) [] >>= vdfRootStage2 steps lOf] := by
  have hTne : ((T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Game.coe_succProbability, saltedVdfAdaptiveRootGame]
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    Fintype.card_fin]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun H0 _ => ?_)
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg ((O.toPMF H0).toReal * ·) (Finset.sum_congr rfl fun h _ => ?_)
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg ((uniformOracle (VdfStatement G Time) Chall h).toReal * ·)
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc, mul_inv_cancel₀ hTne, one_mul]

/-- **BF-ROM Salted Wesolowski VDF Adaptive-Root Reduction.** Against any `P`-bit-fixing oracle
`O` on `Salt x VdfStatement G Time -> Chall` over any finite commutative group `G`, every `T`-query
cheating prover `B` wins `saltedVdfSoundnessExperiment` with probability at most
`P / |Salt| + (T + 1) * Pr[saltedVdfAdaptiveRootGame]`. Valid at all boundaries `P = 0`, `T = 0`,
and `|Salt| = 1`. -/
public theorem bfrom_saltedVdfSoundness_le {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] {P T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedVdfSoundnessExperiment steps lOf) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((T + 1 : ℕ) : ℝ) *
          (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O B) : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  let rootTerm (a : Salt) : ℝ :=
    ∑ H0 : SaltedVdfDomain Salt G Time → Chall, (O.toPMF H0).toReal *
      ∑ h : VdfStatement G Time → Chall, (uniformOracle (VdfStatement G Time) Chall h).toReal *
        ∑ i : Fin (T + 1), Pr[vdfRootStage1 a H0 h i.val (B a) [] >>= vdfRootStage2 steps lOf]
  have hterm (a : Salt) :
      (∑ H : SaltedVdfDomain Salt G Time → Chall, (O.toPMF H).toReal *
          Pr[(saltedVdfSoundnessCheck steps lOf a (B a)).run fun q => pure (H q)]) ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + rootTerm a := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : (∑ H : SaltedVdfDomain Salt G Time → Chall, (O.toPMF H).toReal *
          Pr[(saltedVdfSoundnessCheck steps lOf a (B a)).run fun q => pure (H q)]) ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      have hnn : 0 ≤ rootTerm a := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
      linarith
    · rw [ite_eq_right ha, zero_add]
      have h1 := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (O.toPMF_bind_bind_extend (e := fun s : VdfStatement G Time => (a, s))
          (fun _ _ hs => by simpa using hs)
          (fun s hs => ha (Finset.mem_image.mpr ⟨(a, s), hs, rfl⟩))
          fun H => ProbComp.eval ((saltedVdfSoundnessCheck steps lOf a (B a)).run fun q =>
            pure (H q))).symm
      simp_rw [extend_eq_plantSlice, Probability.PMF.bind_apply_toReal] at h1
      rw [h1]
      refine Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (prob_saltedVdfSoundnessCheck_le_sum_track steps lOf a (plantSlice a H0 h) (hB a))
        ENNReal.toReal_nonneg).trans ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun i _ =>
        expected_saltedVdfTrack_le_root steps lOf a H0 i.val (B a)).trans_eq Finset.sum_comm
  rw [bfrom_saltedVdfSoundness_split, adaptiveRootGame_succ_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_eq_div]
  gcongr
  exact_mod_cast Finset.card_image_le.trans O.card_le

end Cslib.Crypto.AIROM.SaltedVDF
