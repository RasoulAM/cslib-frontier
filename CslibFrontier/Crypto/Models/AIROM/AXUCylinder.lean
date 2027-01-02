/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Shared Additive-Mask AXU Cylinder Bounds for `AI-ROM`

This module factors the information-theoretic cylinder induction lemmas shared by salted
random-oracle schemes that mask an `ε`-almost-Δ-universal (`IsDeltaUniversalHash`) digest
additively with a uniform per-nonce pad `h kh m + pad` in an arbitrary additive group `Tag`
(not necessarily commutative, and with arbitrary message type `M`):

* `Cslib.Crypto.AIROM.axuZKey`: pad assignment determined by the first matching nonce entry in a
  logged history (`-h kh (getMsg e) + getTag e`).
* `Cslib.Crypto.AIROM.axuAvgCyl`: uniform-hash-key average of `cylinderAcc` over the pad cylinder
  determined by the logged nonces.
* `Cslib.Crypto.AIROM.axuAvgCyl_sample_le`: averaging out an oracle-free `ProbComp` step.
* `Cslib.Crypto.AIROM.axuAvgCyl_fresh_eq`: conditioning on a fresh nonce query by reindexing
  `pad ↦ h kh m + pad`.
* `Cslib.Crypto.AIROM.axuAvgCyl_forge_le`: single-attempt forgery probability bound
  `max ε (1 / |Tag|) * (1 / |Tag| ^ |J|)` for reused and fresh nonces.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {KH M N Tag Entry : Type}

/-- Pad assignment determined by the first matching nonce entry in `log`: maps a logged nonce `iv`
to `-h kh (getMsg e) + getTag e` and any unlogged nonce to `0`. -/
@[expose] public noncomputable def axuZKey [DecidableEq N] [AddGroup Tag]
    (h : KH → M → Tag) (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (kh : KH) (iv : N) : Tag :=
  match log.find? (fun e => decide (getNonce e = iv)) with
  | some e => -h kh (getMsg e) + getTag e
  | none => 0

/-- Uniform-hash-key average of `cylinderAcc` over the pad cylinder determined by `log`. -/
@[expose] public noncomputable def axuAvgCyl [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (p : KH → ProbOracleComp (fun _ : N => Tag) Bool) : ℝ :=
  ∑ kh : KH, (PMF.uniformOfFintype KH kh).toReal *
    cylinderAcc (uniformOracle N Tag) (log.map getNonce).toFinset
      (axuZKey h getMsg getNonce getTag log kh) (p kh)

/-- An oracle-free `ProbComp` sampling step preserves any uniform upper bound on `axuAvgCyl`. -/
public theorem axuAvgCyl_sample_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag] {α : Type}
    (h : KH → M → Tag) (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (p : ProbComp α)
    (cont : α → KH → ProbOracleComp (fun _ : N => Tag) Bool) {C : ℝ}
    (hc : ∀ v, axuAvgCyl h getMsg getNonce getTag log (cont v) ≤ C) :
    axuAvgCyl h getMsg getNonce getTag log
      (fun kh => ProbOracleComp.sample p >>= fun v => cont v kh) ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using hc v
  | query_bind d next ih =>
    let g kh u := ProbOracleComp.sample (next u) >>= fun v => cont v kh
    have hq (kh : KH) : (ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query d) next) >>=
        fun v => cont v kh) = OracleComp.query (Sum.inl d) >>= g kh :=
      (congrArg (· >>= _) (OracleComp.substitute_bind _ _ _)).trans
        (bind_assoc (m := ProbOracleComp _) _ _ _)
    simp only [axuAvgCyl, hq] at ih ⊢
    simp only [fun kh => cylinderAcc_query_inl (uniformOracle N Tag)
      (log.map getNonce).toFinset (axuZKey h getMsg getNonce getTag log kh) d (g kh),
      mul_left_comm ((PMF.uniformOfFintype KH _).toReal), Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum (a := ((d + 1 : ℕ) : ℝ)⁻¹)]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ih u) (by positivity))
      (by simp [inv_mul_cancel_left₀ (by positivity : (d : ℝ) + 1 ≠ 0)])

/-- Conditioning on a fresh nonce query reindexes the pad by `Equiv.addLeft (h kh m)` and extends
the logged cylinder with `mk t`. -/
public theorem axuAvgCyl_fresh_eq [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (m : M) (iv : N) (mk : Tag → Entry)
    (hmk_msg : ∀ t, getMsg (mk t) = m) (hmk_nonce : ∀ t, getNonce (mk t) = iv)
    (hmk_tag : ∀ t, getTag (mk t) = t)
    (hnotJ : iv ∉ (log.map getNonce).toFinset)
    (cont : KH → Tag → ProbOracleComp (fun _ : N => Tag) Bool) :
    axuAvgCyl h getMsg getNonce getTag log
      (fun kh => ProbOracleComp.query iv >>= fun pad => cont kh (h kh m + pad)) =
      ∑ t : Tag, axuAvgCyl h getMsg getNonce getTag (mk t :: log) (fun kh => cont kh t) := by
  classical
  unfold axuAvgCyl
  refine (Finset.sum_congr rfl fun kh _ => ?_).trans Finset.sum_comm
  rw [← Finset.mul_sum, show ProbOracleComp.query iv = OracleComp.query (Sum.inr iv) from rfl,
    cylinderAcc_split_coord _ _ hnotJ, ← (Equiv.addLeft (h kh m)).symm.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsub : (Equiv.addLeft (h kh m)).symm t = -h kh m + t := by simp
  rw [hsub, add_neg_cancel_left,
    show ((mk t :: log).map getNonce).toFinset = insert iv (log.map getNonce).toFinset by
      simp [hmk_nonce]]
  refine Finset.sum_congr rfl fun f _ => if_congr (forall₂_congr fun x _ => ?_) rfl rfl
  by_cases hx : x = iv
  · simp [axuZKey, hx, hmk_msg, hmk_nonce, hmk_tag]
  · simp [axuZKey, hx, Ne.symm hx, hmk_nonce]

/-- Single forgery attempt at a previously logged nonce is bounded by `max ε (1 / |Tag|)` times
the current cylinder mass. -/
private theorem axuAvgCyl_forge_mem_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (m : M) (nonce : N) (tag : Tag)
    (fresh : Prop) [Decidable fresh]
    (hfresh : ∀ e ∈ log, getNonce e = nonce → getMsg e = m → getTag e = tag → ¬ fresh)
    (hmem : nonce ∈ (log.map getNonce).toFinset) :
    axuAvgCyl h getMsg getNonce getTag log (fun kh =>
      ProbOracleComp.query nonce >>= fun pad =>
        pure (decide (fresh ∧ h kh m + pad = tag))) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map getNonce).toFinset.card) := by
  classical
  obtain ⟨e, he, hiv⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  cases hf : log.find? (fun x => decide (getNonce x = nonce)) with
  | none => exact absurd ((List.find?_eq_none.mp hf) e he) (by simp [hiv])
  | some e' =>
    have he'_iv : getNonce e' = nonce := by simpa using List.find?_some hf
    simp only [axuAvgCyl, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun kh =>
        (if getMsg e' ≠ m ∧ h kh (getMsg e') - h kh m = getTag e' - tag then (1 : ℝ) else 0) *
          (1 / (Fintype.card Tag : ℝ) ^ (log.map getNonce).toFinset.card))
        fun kh _ => ?_) (by positivity)).trans ?_
    · rw [show ProbOracleComp.query nonce = OracleComp.query (Sum.inr nonce) from rfl,
        cylinderAcc_query_inr_mem _ _ hmem,
        show axuZKey h getMsg getNonce getTag log kh nonce = -h kh (getMsg e') + getTag e' by
          simp [axuZKey, hf]]
      by_cases h1 : fresh ∧ h kh m + (-h kh (getMsg e') + getTag e') = tag
      · have hne : getMsg e' ≠ m := fun hEq => by
          have htag : getTag e' = tag := by simpa [hEq] using h1.2
          exact hfresh e' (List.mem_of_find?_eq_some hf) he'_iv hEq htag h1.1
        have hstep1 : -h kh (getMsg e') + getTag e' = -h kh m + tag := eq_neg_add_of_add_eq h1.2
        have hstep2 : getTag e' = (h kh (getMsg e') - h kh m) + tag := by
          rw [sub_eq_add_neg, add_assoc]
          exact eq_add_of_neg_add_eq hstep1
        have hdiff : h kh (getMsg e') - h kh m = getTag e' - tag := eq_sub_of_add_eq hstep2.symm
        rw [decide_eq_true h1, ite_eq_left ⟨hne, hdiff⟩, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, one_mul]
      · rw [decide_eq_false h1, cylinderAcc_pure_false]
        positivity
    · rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_boole, inv_mul_eq_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hne : getMsg e' = m
      · simp [hne]
      · have hb := ENNReal.toReal_mono ENNReal.coe_ne_top (hAXU (getMsg e') m hne (getTag e' - tag))
        rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ENNReal.coe_toReal] at hb
        simpa [hne] using hb.trans (le_max_left _ _)

/-- Single forgery attempt at a fresh nonce is bounded by `max ε (1 / |Tag|)` times the current
cylinder mass. -/
private theorem axuAvgCyl_forge_notMem_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (ε : ℝ≥0)
    (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (m : M) (nonce : N) (tag : Tag)
    (fresh : Prop) [Decidable fresh]
    (hnot : nonce ∉ (log.map getNonce).toFinset) :
    axuAvgCyl h getMsg getNonce getTag log (fun kh =>
      ProbOracleComp.query nonce >>= fun pad =>
        pure (decide (fresh ∧ h kh m + pad = tag))) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map getNonce).toFinset.card) := by
  simp only [axuAvgCyl, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ =>
      (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map getNonce).toFinset.card))
      fun kh _ => ?_) (by positivity)).trans ?_
  · rw [show ProbOracleComp.query nonce = OracleComp.query (Sum.inr nonce) from rfl,
      cylinderAcc_split_coord _ _ hnot,
      Finset.sum_eq_single_of_mem (-h kh m + tag) (Finset.mem_univ _)]
    · by_cases hf : fresh
      · rw [decide_eq_true ⟨hf, add_neg_cancel_left _ _⟩, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hnot, pow_succ,
          one_div_mul_one_div, mul_comm]
      · rw [decide_eq_false (fun hc => hf hc.1), cylinderAcc_pure_false]
        positivity
    · intro u _ hne
      have hu : ¬ h kh m + u = tag := fun hc => hne (eq_neg_add_of_add_eq hc)
      rw [decide_eq_false (fun hc => hu hc.2), cylinderAcc_pure_false]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Combined single-attempt forgery bound covering both logged and fresh nonces. -/
public theorem axuAvgCyl_forge_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (getMsg : Entry → M) (getNonce : Entry → N) (getTag : Entry → Tag)
    (log : List Entry) (m : M) (nonce : N) (tag : Tag)
    (fresh : Prop) [Decidable fresh]
    (hfresh : ∀ e ∈ log, getNonce e = nonce → getMsg e = m → getTag e = tag → ¬ fresh) :
    axuAvgCyl h getMsg getNonce getTag log (fun kh =>
      ProbOracleComp.query nonce >>= fun pad =>
        pure (decide (fresh ∧ h kh m + pad = tag))) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map getNonce).toFinset.card) := by
  by_cases hmem : nonce ∈ (log.map getNonce).toFinset
  · exact axuAvgCyl_forge_mem_le h hAXU getMsg getNonce getTag log m nonce tag fresh hfresh hmem
  · exact axuAvgCyl_forge_notMem_le h ε getMsg getNonce getTag log m nonce tag fresh hmem

end Cslib.Crypto.AIROM
