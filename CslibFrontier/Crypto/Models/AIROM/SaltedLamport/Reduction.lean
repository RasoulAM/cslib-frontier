/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.KeyHit
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `BF-ROM` Security Reduction for Salted Lamport One-Time Signatures

Proves the unconditional information-theoretic `(P, T)`-`BF-ROM` adaptive `EUF-1-CMA` forgery bound
for salted random-oracle Lamport one-time signatures: for `L >= 1`,
`Pr[bfromGame O saltedLamportExp B] <= P / (|Salt| * |K|) + P / (|Salt| * |R|) +
(2 * T + 1) / |K| + (2 * T + 1) / |R|`, and `<= 1` when `L = 0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedLamport.bfrom_saltedLamport_le`: unconditional `(P, T)`-`BF-ROM`
  `EUF-1-CMA` bound valid for all `L, P, T : Nat`.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedLamport.Internal
open scoped NNReal Probability

section Helpers

variable {Salt K R State : Type} {L : ℕ}

private instance [DecidableEq Salt] [DecidableEq R]
    (a : Salt) (y : LamportPK L R) (S : Finset (LamportOracleDom Salt L K))
    (f : LamportOracleDom Salt L K → R) : Decidable (avoidsTargets a y S f) :=
  decidable_of_iff (∀ u ∈ S, (fun (a', _, _) => a') u = a → f u ≠ y ((fun (_, ib, _) => ib) u))
    ⟨fun h a' ib k hm ha => h (a', ib, k) hm ha,
      fun h ⟨a', ib, k⟩ hm ha => h a' ib k hm ha⟩

private theorem avg_exists_fixed_eq_le {α ι β : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (saltOf : α → Salt) (coord : α → ι) (val : α → β) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (ι → β) : ℝ)⁻¹ *
      ∑ f : ι → β, (if ∃ u ∈ S, saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0) ≤
      (S.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card β : ℝ)) := by
  have hpt (a : Salt) (f : ι → β) :
      (if ∃ u ∈ S, saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0) ≤
        ∑ u ∈ S, if saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0 := by
    split_ifs with h
    · obtain ⟨u, hu, h1, h2⟩ := h
      exact (show (1 : ℝ) = if saltOf u = a ∧ val u = f (coord u) then 1 else 0 by
        simp [h1, h2]).trans_le (Finset.single_le_sum
          (f := fun u => if saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0)
          (fun _ _ => by positivity) hu)
    · exact Finset.sum_nonneg fun _ _ => by positivity
  have hu (u : α) :
      ∑ a : Salt, (Fintype.card (ι → β) : ℝ)⁻¹ * ∑ f : ι → β,
        (if saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0) = 1 / (Fintype.card β : ℝ) := by
    rw [Finset.sum_eq_single (saltOf u)]
    · simpa [eq_comm] using avg_eq_coord_eq (K := β) (coord u) (val u)
    · intro a _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (ι → β) : ℝ)⁻¹ *
            ∑ f : ι → β, ∑ u ∈ S,
              if saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0 := by
        gcongr with a _ f _
        exact hpt a f
    _ = (Fintype.card Salt : ℝ)⁻¹ * ∑ u ∈ S, ∑ a : Salt,
          (Fintype.card (ι → β) : ℝ)⁻¹ * ∑ f : ι → β,
            if saltOf u = a ∧ val u = f (coord u) then (1 : ℝ) else 0 := by
        congr 1
        refine (Finset.sum_congr rfl fun _ _ => ?_).trans Finset.sum_comm
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = (S.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card β : ℝ)) := by
        simp_rw [hu, Finset.sum_const, nsmul_eq_mul]
        ring

private theorem planted_body_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) (hL : 0 < L)
    (a : Salt) (sk : LamportSK L K)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ∑ H : LamportOracleDom Salt L K → R,
        (O.toPMF H).toReal * Pr[(saltedLamportBody a sk B).run fun x => pure (H x)] ≤
      (if ∃ ib, (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0) +
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ((if ¬ avoidsTargets a y O.fixed O.vals then (1 : ℝ) else 0) +
            (∑ H : LamportOracleDom Salt L K → R,
              (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B]) +
            (if avoidsTargets a y O.fixed O.vals then
              Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] else 0)) := by
  have h1 (f : (LamportOracleDom Salt L K → R) → ProbComp Bool) :
      ∑ H : LamportOracleDom Salt L K → R, (O.toPMF H).toReal * Pr[f H] ≤ 1 :=
    (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal O.toPMF)
  by_cases hbad : ∃ ib, (a, ib, sk ib) ∈ O.fixed
  · rw [ite_eq_left hbad]
    have hnn : 0 ≤ (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        ((if ¬ avoidsTargets a y O.fixed O.vals then (1 : ℝ) else 0) +
          (∑ H : LamportOracleDom Salt L K → R,
            (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B]) +
          (if avoidsTargets a y O.fixed O.vals then
            Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] else 0)) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => add_nonneg (add_nonneg
        (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) ?_)
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    linarith [h1 fun H => (saltedLamportBody a sk B).run fun x => pure (H x)]
  · rw [ite_eq_right hbad, zero_add]
    push Not at hbad
    rw [sum_toReal_plantAll_eq O a sk hbad]
    simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    rw [show (∑ H : LamportOracleDom Salt L K → R, (O.toPMF H).toReal *
          ((Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
            Pr[(saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)])) =
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ∑ H : LamportOracleDom Salt L K → R, (O.toPMF H).toReal *
            Pr[(saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)] by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases hy : avoidsTargets a y O.fixed O.vals
    · simp only [hy, not_true_eq_false, ↓reduceIte, zero_add, evalAgainstOracle,
        Probability.PMF.bind_apply_toReal, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (real_le_badKey_add_blindWin hL a sk H y B) ENNReal.toReal_nonneg
    · simp only [hy, not_false_eq_true, ↓reduceIte, add_zero]
      linarith [h1 fun H => (saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x),
        show 0 ≤ ∑ H : LamportOracleDom Salt L K → R,
          (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] from
          Finset.sum_nonneg fun _ _ => by positivity]

end Helpers

/-! ### Main `BF-ROM` Theorem -/

private theorem avg_le {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) {c : ℝ}
    (h : ∀ x, f x ≤ c) : (Fintype.card ι : ℝ)⁻¹ * ∑ x, f x ≤ c := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr hpos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

private theorem bfrom_saltedLamport_le_of_pos {Salt K R State : Type} {L P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (hL : 0 < L) (O : BitFixingOracle (LamportOracleDom Salt L K) R P)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hSK_pos : (0 : ℝ) < Fintype.card (LamportSK L K) := Nat.cast_pos.mpr Fintype.card_pos
  have havg_eq : (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
        ∑ sk : LamportSK L K, ∑ H : LamportOracleDom Salt L K → R, (O.toPMF H).toReal *
          Pr[(saltedLamportBody a sk B).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedLamportExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hbadR := avg_le (fun a : Salt => (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
    ∑ sk : LamportSK L K, (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
      (if avoidsTargets a y O.fixed O.vals then
        Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] else 0)) fun a =>
    avg_le _ fun sk => avg_le _ fun y => by
      split_ifs with hy
      · exact prob_blindWin_le O hL a sk y hy B hB
      · positivity
  have hbadSK := (avg_exists_fixed_eq_le O.fixed
    (fun (a', _, _) => a') (fun (_, ib, _) => ib) (fun (_, _, k) => k)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr O.card_le) (by positivity))
  have hbadY := (avg_exists_fixed_eq_le O.fixed
    (fun (a', _, _) => a') (fun (_, ib, _) => ib) O.vals).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr O.card_le) (by positivity))
  simp_rw [← show ∀ (a : Salt) (sk : LamportSK L K), (∃ ib, (a, ib, sk ib) ∈ O.fixed) ↔
      ∃ u ∈ O.fixed, (fun (a', _, _) => a') u = a ∧
        (fun (_, _, k) => k) u = sk ((fun (_, ib, _) => ib) u) from fun a sk =>
    ⟨fun ⟨ib, h⟩ => ⟨(a, ib, sk ib), h, rfl, rfl⟩,
      fun ⟨⟨_, ib', _⟩, hu, h1, h2⟩ => ⟨ib', h1 ▸ h2 ▸ hu⟩⟩] at hbadSK
  simp_rw [← show ∀ (a : Salt) (y : LamportPK L R), (¬ avoidsTargets a y O.fixed O.vals) ↔
      ∃ u ∈ O.fixed, (fun (a', _, _) => a') u = a ∧ O.vals u = y ((fun (_, ib, _) => ib) u) from
    fun _ _ => ⟨fun h => by
        obtain ⟨a', ib, k, hu, ha, heq⟩ := by
          simpa only [avoidsTargets, not_forall, not_not] using h
        exact ⟨(a', ib, k), hu, ha, heq⟩,
      fun ⟨⟨a', ib, k⟩, hu, ha, heq⟩ h => h a' ib k hu ha heq⟩] at hbadY
  have hsum_all : (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤ _ :=
    havg_eq.le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
        planted_body_term_le O hL a sk B) (inv_nonneg.mpr hSK_pos.le)) (by positivity))
  simp only [Finset.sum_add_distrib, mul_add] at hsum_all
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSK_pos.ne']
    at hsum_all
  linarith [hbadSK, hbadY, avg_badKeyProg_total_le O hL B hB, hbadR]

/-- **Unconditional `BF-ROM` Salted Lamport `EUF-1-CMA` Bound.** Against any `P`-bit-fixing
oracle `O` on `Salt x (Fin L x Bool) x K -> R`, every adaptive 1-signing-query adversary making at
most `T` random-oracle queries per stage forges with probability at most
`P / (|Salt| * |K|) + P / (|Salt| * |R|) + (2 * T + 1) / |K| + (2 * T + 1) / |R|` for `L >= 1`
(and at most `1` when `L = 0`). Valid for all `L, P, T : Nat`. -/
public theorem bfrom_saltedLamport_le {Salt K R State : Type} {L P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      if L = 0 then 1
      else
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  by_cases hL : L = 0
  · subst hL
    simpa using NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  · rw [ite_eq_right hL]
    exact bfrom_saltedLamport_le_of_pos (Nat.pos_of_ne_zero hL) O B hB

end Cslib.Crypto.AIROM.SaltedLamport
