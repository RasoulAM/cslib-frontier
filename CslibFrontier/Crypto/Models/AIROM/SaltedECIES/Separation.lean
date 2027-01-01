/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith

/-!
# Unsalted Hashed-ElGamal Preprocessing Break and Salted-vs-Unsalted Separation

This module gives a zero-random-oracle-query preprocessing adversary against unsalted
(`Salt = Unit`) hashed-ElGamal / ECIES using `S ≥ |G| * |G|` advice bits to store the first bit of
`H((), pk, u, CDH(pk, u))` indexed directly by `(pk, u) : G × G` (requiring no
`Function.Injective` hypothesis on `k ↦ k • g`).

It achieves exact advantage `1 / 2` in real-vs-random `IND$-CPA` and `1` in left-vs-right `IND-CPA`.
Combined with `airom_saltedECIESRealRand_of_cdh_le` and `airom_saltedECIESLR_of_cdh_le` (at `T = 0`
with `ε = 1`), this yields the concrete separation witness `salted_vs_unsalted_ecies_separation` at
`q = 3`, `G = ZMod 3`, `g = 1`, `mLen = 1`, `S = 9`, `T = 0`, and `Salt = BitString 12`: `1 / 2`
and `1` unsalted versus `< 1 / 4` salted in both games. Also includes closed `T = 1` non-vacuity
witnesses (`< 1`) for all four `BF-ROM` and `AI-ROM` security bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedECIES.unsaltedECIESTableAdversary`: zero-RO-query preprocessing
  distinguisher against unsalted (`Salt = Unit`) hashed-ElGamal.

## Main results

* `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_unsaltedECIESTableAdversary`: zero RO queries.
* `Cslib.Crypto.AIROM.SaltedECIES.advantage_unsaltedECIESTableAdversary_realRand_eq`: exact
  `IND$-CPA` advantage `1 / 2`.
* `Cslib.Crypto.AIROM.SaltedECIES.advantage_unsaltedECIESTableAdversary_lr_eq`: exact `IND-CPA`
  advantage `1`.
* `Cslib.Crypto.AIROM.SaltedECIES.salted_vs_unsalted_ecies_separation`: concrete separation witness
  (`1 / 2` and `1` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedECIES

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted `|G|²`-Bit Table Distinguisher (No Injectivity Hypothesis) -/

private noncomputable def dhFirstBit {G : Type} (q : ℕ) [AddCommGroup G] [Module (ZMod q) G]
    {mLen : ℕ} (g : G) (H : SaltedECIESDomain Unit G → BitString (mLen + 1)) (pk u : G) : Bool :=
  open scoped Classical in
  if h : ∃ x r : ZMod q, x • g = pk ∧ r • g = u then
    H ((), pk, u, (h.choose_spec.choose * h.choose) • g) 0
  else false

private theorem dhFirstBit_smul {G : Type} {q mLen : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedECIESDomain Unit G → BitString (mLen + 1)) (x r : ZMod q) :
    dhFirstBit q g H (x • g) (r • g) = H ((), x • g, r • g, (r * x) • g) 0 := by
  have hex : ∃ x' r' : ZMod q, x' • g = x • g ∧ r' • g = r • g := ⟨x, r, rfl, rfl⟩
  simp only [dhFirstBit, dite_eq_left hex]
  obtain ⟨hx', hr'⟩ := hex.choose_spec.choose_spec
  have hdh : (hex.choose_spec.choose * hex.choose) • g = (r * x) • g :=
    calc (hex.choose_spec.choose * hex.choose) • g
        = hex.choose_spec.choose • (hex.choose • g) := mul_smul _ _ _
      _ = hex.choose_spec.choose • (x • g) := congrArg (hex.choose_spec.choose • ·) hx'
      _ = (hex.choose_spec.choose * x) • g := (mul_smul _ _ _).symm
      _ = (x * hex.choose_spec.choose) • g := by rw [mul_comm]
      _ = x • (hex.choose_spec.choose • g) := mul_smul _ _ _
      _ = x • (r • g) := congrArg (x • ·) hr'
      _ = (r * x) • g := by rw [← mul_smul, mul_comm]
  rw [hdh]

private noncomputable def dhTableAdvice {G : Type} [Fintype G] {q mLen S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G)
    (H : SaltedECIESDomain Unit G → BitString (mLen + 1)) : BitString S :=
  fun i =>
    if h : i.val < Fintype.card (G × G) then
      let p := (Fintype.equivFin (G × G)).symm ⟨i.val, h⟩
      dhFirstBit q g H p.1 p.2
    else false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) hashed-ElGamal using
`S ≥ |G| * |G|` advice bits to store `H((), pk, u, CDH(pk, u)) 0` directly by `(pk, u) : G × G`.
-/
public noncomputable def unsaltedECIESTableAdversary {G Req : Type} [Fintype G] {q mLen S : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    SaltedECIESAdversary Unit G G Req (mLen + 1) S where
  preprocess H := dhTableAdvice (q := q) g H
  online σ
    | (_, pk, none) => pure (Sum.inl (req, pk))
    | (_, _, some (pk, (u, ct))) =>
      let idx := Fintype.equivFin (G × G) (pk, u)
      have hlt : idx.val < S :=
        lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_prod] using hS)
      pure (Sum.inr (ct 0 == σ ⟨idx.val, hlt⟩))

/-- `unsaltedECIESTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedECIESTableAdversary {G Req : Type} [Fintype G]
    {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] (g : G) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedECIESTableAdversary]
    rcases c with ⟨_, _, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_table_real_eq {G Req : Type} [Fintype G] [DecidableEq G]
    {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (sel : Req → BitString (mLen + 1)) (req : Req)
    (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.succProbability (airomGame (saltedECIESRealExp q g sel)
      (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  have hrun (H : SaltedECIESDomain Unit G → BitString (mLen + 1))
      (u : Unit) (x r : ZMod q) :
      Pr[(saltedECIESRealLoop g sel u x r
        ((unsaltedECIESTableAdversary (q := q) (mLen := mLen) g req hS).online
          (dhTableAdvice (q := q) g H))).run fun d => pure (H d)] =
      if sel req 0 then 0 else 1 := by
    cases u
    have hlt : (Fintype.equivFin (G × G) (x • g, r • g)).val <
        Fintype.card G * Fintype.card G := by
      simpa only [Fintype.card_prod] using (Fintype.equivFin (G × G) (x • g, r • g)).isLt
    have hidx : dhTableAdvice (q := q) (S := S) g H
        ⟨(Fintype.equivFin (G × G) (x • g, r • g)).val, lt_of_lt_of_le hlt hS⟩ =
        H ((), x • g, r • g, (r * x) • g) 0 := by
      simp only [dhTableAdvice, Fintype.card_prod, dite_eq_left hlt]
      have hsymm : (Fintype.equivFin (G × G)).symm
          ⟨(Fintype.equivFin (G × G) (x • g, r • g)).val,
            by simpa only [Fintype.card_prod] using hlt⟩ = (x • g, r • g) :=
        (Fintype.equivFin (G × G)).symm_apply_apply (x • g, r • g)
      rw [hsymm, dhFirstBit_smul]
    simp only [saltedECIESRealLoop, unsaltedECIESTableAdversary, run_bind, run_query, run_pure,
      pure_bind, ProbComp.eval_pure, PMF.pure_apply, hidx]
    have hbit : (sel req + H ((), x • g, r • g, (r * x) • g)) 0 =
        xor (sel req 0) (H ((), x • g, r • g, (r * x) • g) 0) := rfl
    rw [hbit]
    cases sel req 0 <;> cases H ((), x • g, r • g, (r * x) • g) 0 <;> norm_num
  have hinner (H : SaltedECIESDomain Unit G → BitString (mLen + 1)) :
      Pr[(saltedECIESRealExp q g sel
        ((unsaltedECIESTableAdversary (q := q) (mLen := mLen) g req hS).online
          (dhTableAdvice (q := q) g H))).run fun d => pure (H d)] =
      if sel req 0 then 0 else 1 := by
    simp only [saltedECIESRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, hrun H, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hcongr : ∑ H, (uniformOracle (SaltedECIESDomain Unit G) (BitString (mLen + 1)) H).toReal *
      Pr[(saltedECIESRealExp q g sel
        ((unsaltedECIESTableAdversary (q := q) (mLen := mLen) g req hS).online
          (dhTableAdvice (q := q) g H))).run fun d => pure (H d)] =
      ∑ H, (uniformOracle (SaltedECIESDomain Unit G) (BitString (mLen + 1)) H).toReal *
        (if sel req 0 then (0 : ℝ) else 1) :=
    Finset.sum_congr rfl fun H _ => by rw [hinner H]
  exact hcongr.trans (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- **Unsalted `IND$-CPA` Break.** Exact advantage `1 / 2` with zero RO queries and
`S ≥ |G| * |G|` advice bits. -/
public theorem advantage_unsaltedECIESTableAdversary_realRand_eq {G : Type}
    [Fintype G] [DecidableEq G] {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.advantage
      (saltedECIESRealGame (Salt := Unit) q g
        (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g (fun _ => false) hS))
      (saltedECIESRandGame (Salt := Unit) q g
        (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g (fun _ => false) hS)) : ℝ) =
      1 / 2 := by
  let A := unsaltedECIESTableAdversary (G := G) (Req := BitString (mLen + 1)) (q := q)
    (mLen := mLen) g (fun _ => false) hS
  have hreal : (Game.succProbability (saltedECIESRealGame (Salt := Unit) q g A) : ℝ) = 1 :=
    succProb_table_real_eq g id (fun _ : Fin (mLen + 1) => false) hS
  have hrand : (Game.succProbability (saltedECIESRandGame (Salt := Unit) q g A) : ℝ) = 1 / 2 := by
    have hloop (H : SaltedECIESDomain Unit G → BitString (mLen + 1))
        (u : Unit) (x r : ZMod q) :
        ProbComp.eval ((saltedECIESRandLoop g u x r (A.online (A.preprocess H))).run
          fun d => pure (H d)) true = 2⁻¹ := by
      unfold saltedECIESRandLoop
      dsimp only [A, unsaltedECIESTableAdversary]
      simp only [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure]
      let b := dhTableAdvice (q := q) (S := S) g H
        ⟨(Fintype.equivFin (G × G) (x • g, r • g)).val,
          lt_of_lt_of_le (Fintype.equivFin (G × G) (x • g, r • g)).isLt
            (by simpa only [Fintype.card_prod] using hS)⟩
      have hbeq : (fun ct : BitString (mLen + 1) => PMF.pure (ct 0 == b)) =
          fun ct => PMF.pure (decide (b = ct 0)) :=
        funext fun ct => congrArg PMF.pure (by cases ct 0 <;> cases b <;> rfl)
      rw [hbeq]
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using
        Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (mLen + 1)) (α := Bool) 0 b
    have hinner (H : SaltedECIESDomain Unit G → BitString (mLen + 1)) :
        ProbComp.eval ((saltedECIESRandExp q g (A.online (A.preprocess H))).run
          fun d => pure (H d)) true = 2⁻¹ := by
      simp only [saltedECIESRandExp, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_apply, hloop H, ENNReal.tsum_mul_right, PMF.tsum_coe,
        one_mul]
    rw [Game.coe_succProbability, saltedECIESRandGame, airomGame, PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hreal, hrand]
  norm_num

/-- **Unsalted Left-vs-Right `IND-CPA` Break.** Exact advantage `1` with zero RO queries and
`S ≥ |G| * |G|` advice bits. -/
public theorem advantage_unsaltedECIESTableAdversary_lr_eq {G : Type}
    [Fintype G] [DecidableEq G] {q mLen S : ℕ} [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (hS : Fintype.card G * Fintype.card G ≤ S) :
    (Game.advantage
      (saltedECIESLRGame (Salt := Unit) q g false
        (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g (fun _ => false, fun _ => true) hS))
      (saltedECIESLRGame (Salt := Unit) q g true
        (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g (fun _ => false, fun _ => true) hS))
      : ℝ) = 1 := by
  have hL : (Game.succProbability (saltedECIESLRGame (Salt := Unit) q g false
      (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g (fun _ => false, fun _ => true) hS))
      : ℝ) = 1 :=
    succProb_table_real_eq g (fun p : BitString (mLen + 1) × BitString (mLen + 1) =>
      if false then p.2 else p.1) (fun _ => false, fun _ => true) hS
  have hR : (Game.succProbability (saltedECIESLRGame (Salt := Unit) q g true
      (unsaltedECIESTableAdversary (q := q) (mLen := mLen) g (fun _ => false, fun _ => true) hS))
      : ℝ) = 0 :=
    succProb_table_real_eq g (fun p : BitString (mLen + 1) × BitString (mLen + 1) =>
      if true then p.2 else p.1) (fun _ => false, fun _ => true) hS
  rw [Game.coe_advantage, hL, hR]
  norm_num

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Hashed-ElGamal Separation Witness.** At `q = 3`, `G = ZMod 3`, `g = 1`,
`mLen = 1`, `S = 9`, and `T = 0`: unsalted achieves exact advantage `1 / 2` (`IND$-CPA`) and `1`
(`IND-CPA`), while every `(9, 0)`-`AI-ROM` adversary against `Salt = BitString 12` achieves
advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_ecies_separation :
    (∃ (hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9),
      (unsaltedECIESTableAdversary (G := ZMod 3) (Req := BitString 1) (q := 3) (mLen := 0)
        (1 : ZMod 3) (fun _ => false) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedECIESRealGame (Salt := Unit) 3 (1 : ZMod 3)
          (unsaltedECIESTableAdversary (G := ZMod 3) (Req := BitString 1) (q := 3) (mLen := 0)
            (1 : ZMod 3) (fun _ => false) hS))
        (saltedECIESRandGame (Salt := Unit) 3 (1 : ZMod 3)
          (unsaltedECIESTableAdversary (G := ZMod 3) (Req := BitString 1) (q := 3) (mLen := 0)
            (1 : ZMod 3) (fun _ => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedECIESLRGame (Salt := Unit) 3 (1 : ZMod 3) false
          (unsaltedECIESTableAdversary (G := ZMod 3) (Req := BitString 1 × BitString 1) (q := 3)
            (mLen := 0) (1 : ZMod 3) (fun _ => false, fun _ => true) hS))
        (saltedECIESLRGame (Salt := Unit) 3 (1 : ZMod 3) true
          (unsaltedECIESTableAdversary (G := ZMod 3) (Req := BitString 1 × BitString 1) (q := 3)
            (mLen := 0) (1 : ZMod 3) (fun _ => false, fun _ => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedECIESAdversary (BitString 12) (ZMod 3) State (BitString 1) 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedECIESRealGame 3 (1 : ZMod 3) A)
        (saltedECIESRandGame 3 (1 : ZMod 3) A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedECIESAdversary (BitString 12) (ZMod 3) State (BitString 1 × BitString 1) 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedECIESLRGame 3 (1 : ZMod 3) false A)
        (saltedECIESLRGame 3 (1 : ZMod 3) true A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9 := by simp [ZMod.card]
  have hg3 : Function.Injective (fun k : ZMod 3 => k • (1 : ZMod 3)) := by
    have h1 : ∀ z : ZMod 3, z • (1 : ZMod 3) = z := by decide
    intro x y h
    simpa only [h1] using h
  have haux {adv : ℝ}
      (h : adv ≤ (2048 : ℝ) / ((Fintype.card (BitString 12) : ℝ) * (3 : ℝ) ^ 2) +
        2 * (1 - Real.exp (-(Real.log 2 * ((9 : ℝ) + 4) * (1 : ℝ) / (2048 : ℝ)))) +
        (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hlin := Real.add_one_le_exp (-(Real.log 2 * ((9 : ℝ) + 4) * (1 : ℝ) / (2048 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow] at h
    linarith
  refine ⟨⟨hS, isQueryBounded_unsaltedECIESTableAdversary _ _ hS,
    advantage_unsaltedECIESTableAdversary_realRand_eq _ hS,
    advantage_unsaltedECIESTableAdversary_lr_eq _ hS⟩, ?_, ?_⟩
  · intro State A hA
    have h := airom_saltedECIESRealRand_of_cdh_le (1 : ZMod 3) hg3 A hA (P := 2048) (by norm_num)
      (slack := 4) (by norm_num) (ε := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_one]
      at h
    exact haux h
  · intro State A hA
    have h := airom_saltedECIESLR_of_cdh_le (1 : ZMod 3) hg3 A hA (P := 2048) (by norm_num)
      (slack := 4) (by norm_num) (ε := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_one]
      at h
    exact haux h

/-! ### Non-Vacuity Witnesses (`T = 1`, Strictly Below `1`) -/

private theorem prob_const_zero_cell {Salt : Type} {mLen : ℕ}
    (C : Salt × ZMod 17 × ZMod 17 →
      ProbOracleComp (fun _ : SaltedECIESDomain Salt (ZMod 17) => BitString mLen) (ZMod 17))
    (h1 : ∀ (c : Salt × ZMod 17 × ZMod 17)
      (H : SaltedECIESDomain Salt (ZMod 17) → BitString mLen),
      Pr[(fun w => decide (w = (0 : ZMod 17))) <$> (C c).run fun d => pure (H d)] = 1)
    (H : SaltedECIESDomain Salt (ZMod 17) → BitString mLen) (a : Salt) (x r : ZMod 17) :
    Pr[((fun w => decide (w = (r * x) • (1 : ZMod 17))) <$>
      C (a, x • (1 : ZMod 17), r • (1 : ZMod 17))).run fun d => pure (H d)] =
    if r * x = 0 then 1 else 0 := by
  have h17 : ∀ z : ZMod 17, z • (1 : ZMod 17) = z := by decide
  rw [run_map]
  by_cases hrx : r * x = 0
  · simpa [hrx] using h1 _ H
  · rw [ite_eq_right hrx]
    let p := (C (a, x • (1 : ZMod 17), r • (1 : ZMod 17))).run fun d => pure (H d)
    have hs := Probability.PMF.sum_toReal (ProbComp.eval p)
    have hp : ((ProbComp.eval p) 0).toReal + ((ProbComp.eval p) (r * x)).toReal ≤ 1 := by
      rw [← hs, ← Finset.sum_pair (f := fun w => ((ProbComp.eval p) w).toReal) (Ne.symm hrx)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    have h1' : ((ProbComp.eval p) 0).toReal = 1 := by
      simpa [p, run_map, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply_singleton] using h1 (a, x • (1 : ZMod 17), r • (1 : ZMod 17)) H
    have hnn : 0 ≤ ((ProbComp.eval p) (r * x)).toReal := ENNReal.toReal_nonneg
    have hz : ((ProbComp.eval p) (r * x)).toReal = 0 := by linarith
    simpa [p, h17, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_singleton] using hz

private theorem prob_const_zero_cdh_le {Salt : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {mLen P : ℕ}
    (O : BitFixingOracle (SaltedECIESDomain Salt (ZMod 17)) (BitString mLen) P)
    (C : Salt × ZMod 17 × ZMod 17 →
      ProbOracleComp (fun _ : SaltedECIESDomain Salt (ZMod 17) => BitString mLen) (ZMod 17))
    (h1 : ∀ (c : Salt × ZMod 17 × ZMod 17)
      (H : SaltedECIESDomain Salt (ZMod 17) → BitString mLen),
      Pr[(fun w => decide (w = (0 : ZMod 17))) <$> (C c).run fun d => pure (H d)] = 1) :
    (Game.succProbability (bfromGame O (saltedCDHExperiment 17 (1 : ZMod 17)) C) : ℝ) ≤ 2 / 17 := by
  have hzero17 : ∀ a b : ZMod 17, a * b = 0 → a = 0 ∨ b = 0 := by decide
  have hsum_x (x : ZMod 17) :
      (17 : ℝ)⁻¹ * ∑ r : ZMod 17, (if r * x = 0 then (1 : ℝ) else 0) ≤
        if x = 0 then (1 : ℝ) else 1 / 17 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hzero : ∀ r : ZMod 17, r * x = 0 ↔ r = 0 := fun r =>
        ⟨fun h => (hzero17 r x h).resolve_right hx, fun h => by rw [h, zero_mul]⟩
      simp [hx, hzero, one_div]
  have hsum_a : (17 : ℝ)⁻¹ * ∑ x : ZMod 17, (17 : ℝ)⁻¹ * ∑ r : ZMod 17,
      (if r * x = 0 then (1 : ℝ) else 0) ≤ 2 / 17 := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsum_x x)
      (by norm_num)).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17))]
    simp only [ite_true]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod 17), (if x = 0 then (1 : ℝ) else 1 / 17) =
        16 / 17 := by
      have hc : ∑ x ∈ Finset.univ.erase (0 : ZMod 17), (if x = 0 then (1 : ℝ) else 1 / 17) =
          ∑ _x ∈ Finset.univ.erase (0 : ZMod 17), (1 / 17 : ℝ) :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      norm_num
    rw [hrest]
    norm_num
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [saltedCDHExperiment, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_bind_apply_toReal]
  have hinner (a : Salt) :
      Pr[(do
        let x ← ProbOracleComp.sample ($ᵗ ZMod 17)
        let r ← ProbOracleComp.sample ($ᵗ ZMod 17)
        let w ← C (a, x • (1 : ZMod 17), r • (1 : ZMod 17))
        pure (@decide (w = (r * x) • (1 : ZMod 17)) (Classical.propDecidable _))).run
          fun d => pure (H d)] ≤ 2 / 17 := by
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card, div_eq_inv_mul]
    refine (le_of_eq (congrArg ((17 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_))).trans
      hsum_a
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card, div_eq_inv_mul]
    refine congrArg ((17 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ => ?_)
    have hc := prob_const_zero_cell C h1 H a x r
    rw [run_map, map_eq_pure_bind] at hc
    rw [run_bind]
    exact (congrArg (fun p : ProbComp Bool => Pr[p]) (congrArg (Bind.bind _)
      (funext fun w => congrArg pure (decide_eq_decide.mpr Iff.rfl)))).trans hc
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Salt)) fun a _ => hinner a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Salt))).mpr (by linarith)

private theorem prob_eciesToCDH_stage1_query_zero {Salt Req : Type} {mLen : ℕ}
    (mk : BitString mLen → Req)
    (a : Salt) (pk u : ZMod 17)
    (H : SaltedECIESDomain Salt (ZMod 17) → BitString mLen) :
    let B : SaltedECIESOnline Salt (ZMod 17) Unit Req mLen := fun c =>
      match c.2.2 with
      | none => ProbOracleComp.query (c.1, c.2.1, 0, 0) >>= fun pad => pure (Sum.inl (mk pad, ()))
      | some _ => pure (Sum.inr false)
    Pr[(fun w => decide (w = (0 : ZMod 17))) <$>
      (eciesToCDH 1 B (a, pk, u)).run fun d => pure (H d)] = 1 := by
  intro B
  have h1 : (ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedECIESDomain Salt (ZMod 17) => BitString mLen))
        (fun d _ => [d])) (B (a, pk, none))).run [] =
      ProbOracleComp.query (a, pk, 0, 0) >>= fun pad =>
        pure (Sum.inl (mk pad, ()), [(a, pk, 0, 0)]) := by
    dsimp only [B]
    rw [simulateState_bind, simulateState_query, StateT.run_bind]
    simp only [StateT.run, OracleComp.traceHandler_apply, simulateState_pure,
      List.singleton_append, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  have hget : ∀ i : Fin 2, ([0] : List (ZMod 17)).getD i.val 0 = 0 := fun ⟨n, _⟩ => by
    cases n <;> rfl
  unfold eciesToCDH
  dsimp only
  rw [h1]
  simp only [B, simulateState_pure, StateT.run_pure, run_bind, run_query, run_sample, run_pure,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, List.map_cons, List.map_nil, Nat.mul_zero, hget, decide_true, PMF.bind_const,
    PMF.pure_map, PMF.pure_apply_self, ENNReal.toReal_one]

private theorem injective_smul_one_17 :
    Function.Injective (fun k : ZMod 17 => k • (1 : ZMod 17)) := by
  have h1 : ∀ z : ZMod 17, z • (1 : ZMod 17) = z := by decide
  intro x y h
  simpa only [h1] using h

private example :
    let O : BitFixingOracle (SaltedECIESDomain (BitString 4) (ZMod 17)) (BitString 2) 4 :=
      { fixed := {(fun _ => false, 0, 0, 0)}, card_le := by norm_num, vals := fun _ _ => false }
    let B : SaltedECIESOnline (BitString 4) (ZMod 17) Unit (BitString 2) 2 := fun c =>
      match c.2.2 with
      | none => ProbOracleComp.query (c.1, c.2.1, 0, 0) >>= fun pad => pure (Sum.inl (pad, ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedECIESRealExp 17 (1 : ZMod 17) id) B)
      (bfromGame O (saltedECIESRandExp 17 (1 : ZMod 17)) B) : ℝ) < 1 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    dsimp only [B]
    cases c.2.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  have hbd := bfrom_saltedECIESRealRand_le (1 : ZMod 17) injective_smul_one_17 O B hB
  have hcdh : (Game.succProbability
      (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment 17 (1 : ZMod 17) 1 B)) : ℝ) ≤
      2 / 17 :=
    prob_const_zero_cdh_le O (eciesToCDH 1 B) fun ⟨a, pk, u⟩ H =>
      prob_eciesToCDH_stage1_query_zero id a pk u H
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd hcdh ⊢
  linarith

private example :
    let O : BitFixingOracle (SaltedECIESDomain (BitString 4) (ZMod 17)) (BitString 2) 4 :=
      { fixed := {(fun _ => false, 0, 0, 0)}, card_le := by norm_num, vals := fun _ _ => false }
    let B : SaltedECIESOnline (BitString 4) (ZMod 17) Unit (BitString 2 × BitString 2) 2 :=
      fun c => match c.2.2 with
      | none => ProbOracleComp.query (c.1, c.2.1, 0, 0) >>=
          fun pad => pure (Sum.inl ((pad, fun _ => false), ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedECIESLRExp 17 (1 : ZMod 17) false) B)
      (bfromGame O (saltedECIESLRExp 17 (1 : ZMod 17) true) B) : ℝ) < 1 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    dsimp only [B]
    cases c.2.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  have hbd := bfrom_saltedECIESLR_le (1 : ZMod 17) injective_smul_one_17 O B hB
  have hcdh : (Game.succProbability
      (evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment 17 (1 : ZMod 17) 1 B)) : ℝ) ≤
      2 / 17 :=
    prob_const_zero_cdh_le O (eciesToCDH 1 B) fun ⟨a, pk, u⟩ H =>
      prob_eciesToCDH_stage1_query_zero (fun pad => (pad, fun _ => false)) a pk u H
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  norm_num at hbd hcdh ⊢
  linarith

private example :
    let A : SaltedECIESAdversary (BitString 8) (ZMod 17) Unit (BitString 2) 2 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => match c.2.2 with
          | none => ProbOracleComp.query (c.1, c.2.1, 0, 0) >>=
              fun pad => pure (Sum.inl (pad, ()))
          | some _ => pure (Sum.inr false) }
    (Game.advantage (saltedECIESRealGame 17 (1 : ZMod 17) A)
      (saltedECIESRandGame 17 (1 : ZMod 17) A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A]
    cases c.2.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  have hbd := airom_saltedECIESRealRand_of_cdh_le (1 : ZMod 17) injective_smul_one_17
    A hA (P := 512) (by norm_num) (slack := 4) (by norm_num) (ε := 2 / 17) fun O σ =>
      prob_const_zero_cdh_le O (eciesToCDH 1 (A.online σ)) fun ⟨a, pk, u⟩ H =>
        prob_eciesToCDH_stage1_query_zero id a pk u H
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((4 : ℝ) + 4) * (3 : ℝ) / (512 : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  rw [h2pow] at hbd
  norm_num at hbd hlin ⊢
  linarith

private example :
    let A : SaltedECIESAdversary (BitString 8) (ZMod 17) Unit (BitString 2 × BitString 2) 2 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => match c.2.2 with
          | none => ProbOracleComp.query (c.1, c.2.1, 0, 0) >>=
              fun pad => pure (Sum.inl ((pad, fun _ => false), ()))
          | some _ => pure (Sum.inr false) }
    (Game.advantage (saltedECIESLRGame 17 (1 : ZMod 17) false A)
      (saltedECIESLRGame 17 (1 : ZMod 17) true A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A]
    cases c.2.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  have hbd := airom_saltedECIESLR_of_cdh_le (1 : ZMod 17) injective_smul_one_17
    A hA (P := 512) (by norm_num) (slack := 4) (by norm_num) (ε := 2 / 17) fun O σ =>
      prob_const_zero_cdh_le O (eciesToCDH 1 (A.online σ)) fun ⟨a, pk, u⟩ H =>
        prob_eciesToCDH_stage1_query_zero (fun pad => (pad, fun _ => false)) a pk u H
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((4 : ℝ) + 4) * (3 : ℝ) / (512 : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbd
  rw [h2pow] at hbd
  norm_num at hbd hlin ⊢
  linarith

end Cslib.Crypto.AIROM.SaltedECIES
