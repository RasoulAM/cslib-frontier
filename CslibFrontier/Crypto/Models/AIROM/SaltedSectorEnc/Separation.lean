/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Security
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted vs. Salted `AI-ROM` Separation for Sector-Tweakable Stream Encryption

This module constructs a zero-RO-query, one-sector-query preprocessing adversary
`unsaltedTableAdversary` against the unsalted (`Salt = Unit`) sector-tweakable stream encryption
scheme. Using `S >= 2 ^ m` advice bits to store the indicator bitvector of
`{H ((), k, tw0, 0) | k : K}`, it achieves advantage at least `1 - |K| / 2 ^ m` in `IND$-CPA` and
at least `1 - (|K| - 1) / 2 ^ m` in left-vs-right `IND-CPA` (for `0 < m`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSectorEnc.unsaltedTableAdversary`: zero-RO-query, one-sector-query
  indicator-table preprocessing adversary against the unsalted (`Salt = Unit`) scheme.

## Main results

* `Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_unsaltedTableAdversary`: exact `0`-query bound.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.advantage_unsaltedTableAdversary_realRand_ge`: unsalted
  `IND$-CPA` advantage lower bound `1 - |K| / 2 ^ m`.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.advantage_unsaltedTableAdversary_lr_ge`: unsalted
  left-vs-right `IND-CPA` advantage lower bound `1 - (|K| - 1) / 2 ^ m`.
* `Cslib.Crypto.AIROM.SaltedSectorEnc.salted_vs_unsalted_sectorEnc_separation`: concrete
  separation witness on `K = BitString 6`, `Tweak = BitString 2`, `L = 2`, `m = 7`, `S = 128`,
  `q = 1`, `T = 1` (`>= 1 / 2` unsalted vs `< 1 / 4` salted with `Salt = BitString 20` in both
  games).
-/

namespace Cslib.Crypto.AIROM.SaltedSectorEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Indicator-Table Preprocessing Adversary -/

private noncomputable def tableAdvice {K Tweak : Type} {l m S : ℕ}
    (tw0 : Tweak) (H : Domain Unit K Tweak (l + 1) → BitString m) : BitString S :=
  open scoped Classical in
  fun i => if h : i.val < 2 ^ m then
    decide (∃ k : K, H ((), k, tw0, 0) = (BitString.equivFin m).symm ⟨i.val, h⟩)
  else false

private theorem tableAdvice_lookup {K Tweak : Type} {l m S : ℕ}
    (tw0 : Tweak) (hS : 2 ^ m ≤ S) (H : Domain Unit K Tweak (l + 1) → BitString m)
    (y : BitString m) :
    tableAdvice (S := S) tw0 H
      ⟨(BitString.equivFin m y).val, lt_of_lt_of_le (BitString.equivFin m y).isLt hS⟩ =
      open scoped Classical in decide (∃ k : K, H ((), k, tw0, 0) = y) := by
  simp [tableAdvice, (BitString.equivFin m y).isLt]

/-- Zero-RO-query, one-sector-query preprocessing adversary against the unsalted (`Salt = Unit`)
sector-tweakable stream encryption scheme using `S >= 2 ^ m` advice bits to encode
`{H ((), k, tw0, 0) | k : K}`. -/
public noncomputable def unsaltedTableAdversary {K Tweak Req : Type} {l m S : ℕ}
    (tw0 : Tweak) (req : Req) (hS : 2 ^ m ≤ S) :
    AIROMAdversary (Domain Unit K Tweak (l + 1)) (BitString m) S
      (StateReply Unit Unit (l + 1) m) ((Tweak × Req × Unit) ⊕ Bool) where
  preprocess H := tableAdvice tw0 H
  online σ c := match c.2 with
    | none => pure (Sum.inl (tw0, req, ()))
    | some ((), some cs) =>
      let idx := BitString.equivFin m (cs 0)
      pure (Sum.inr (σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩))
    | some ((), none) => pure (Sum.inr false)

/-- `unsaltedTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedTableAdversary {K Tweak Req : Type}
    {l m S : ℕ} (tw0 : Tweak) (req : Req) (hS : 2 ^ m ≤ S) :
    (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedTableAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨⟨⟩, opt⟩
      cases opt <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Unsalted Advantage Lower Bounds -/

private theorem succProb_table_real_eq_one {K Tweak Req : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {l m S : ℕ} (sel : Req → Sector (l + 1) m) (tw0 : Tweak) (req : Req)
    (hreq0 : sel req 0 = 0) (hS : 2 ^ m ≤ S) :
    (Game.succProbability (airomGame (fun B => do
      let a ← ProbOracleComp.sample ($ᵗ Unit)
      let k ← ProbOracleComp.sample ($ᵗ K)
      realLoop sel a k B 1 ∅ none)
      (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 req hS)) : ℝ) = 1 := by
  classical
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hsum1 : ∑ H : Domain Unit K Tweak (l + 1) → BitString m,
      (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m) H).toReal = 1 :=
    Probability.PMF.sum_toReal (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m))
  have hall (H : Domain Unit K Tweak (l + 1) → BitString m) : Pr[(do
      let a ← ProbOracleComp.sample ($ᵗ Unit)
      let k ← ProbOracleComp.sample ($ᵗ K)
      realLoop sel a k ((unsaltedTableAdversary (K := K) tw0 req hS).online
        ((unsaltedTableAdversary (K := K) tw0 req hS).preprocess H)) 1 ∅ none).run
      fun x => pure (H x)] = 1 := by
    simp only [realLoop, sectorRealLoop, unsaltedTableAdversary, run_bind, run_sample,
      run_querySectorM, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.notMem_empty, ↓reduceIte, hreq0, zero_add]
    have hterm (k : K) : Pr[pure (tableAdvice (S := S) tw0 H
        ⟨(BitString.equivFin m (H ((), k, tw0, 0))).val,
          lt_of_lt_of_le (BitString.equivFin m (H ((), k, tw0, 0))).isLt hS⟩)] = 1 := by
      rw [tableAdvice_lookup tw0 hS H (H ((), k, tw0, 0))]
      simp only [show ∃ k' : K, H ((), k', tw0, 0) = H ((), k, tw0, 0) from ⟨k, rfl⟩,
        decide_true, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    simp_rw [hterm, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := K))
  simp_rw [hall, mul_one]
  exact hsum1

/-- **Unsalted Sector Encryption `IND$-CPA` Break.** With `S >= 2 ^ m` advice bits,
`unsaltedTableAdversary` breaks the unsalted (`Salt = Unit`) scheme with advantage at least
`1 - |K| / 2 ^ m`. -/
public theorem advantage_unsaltedTableAdversary_realRand_ge {K Tweak : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {l m S : ℕ} (tw0 : Tweak) (hS : 2 ^ m ≤ S) :
    1 - (Fintype.card K : ℝ) / (2 ^ m : ℝ) ≤
      (Game.advantage
        (realGame (Salt := Unit) 1
          (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 (fun _ _ => false) hS))
        (randGame (Salt := Unit) 1
          (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 (fun _ _ => false) hS)) : ℝ) := by
  classical
  have hreal := succProb_table_real_eq_one (K := K) (l := l) (m := m) id tw0
    (fun _ _ => false) rfl hS
  have hrand_le : (Game.succProbability (randGame (Salt := Unit) 1
      (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 (fun _ _ => false) hS)) : ℝ) ≤
      (Fintype.card K : ℝ) / (2 ^ m : ℝ) := by
    rw [Game.coe_succProbability, randGame, airomGame, Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    simp only [randExp, sectorRandExp, sectorRandLoop, unsaltedTableAdversary, run_bind,
      run_sample, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.notMem_empty, ↓reduceIte, tableAdvice_lookup tw0 hS H]
    have hmap := Probability.PMF.uniformOfFintype_pi_map_eval
      (π := fun _ : Fin (l + 1) => BitString m) 0
    have hsum := Probability.PMF.sum_map_mul (PMF.uniformOfFintype (Sector (l + 1) m))
      (fun cs : Sector (l + 1) m => cs 0)
      (fun y : BitString m => if ∃ k : K, H ((), k, tw0, 0) = y then (1 : ℝ) else 0)
    rw [hmap] at hsum
    rw [← Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_congr
      (g := fun cs : Sector (l + 1) m =>
        (PMF.uniformOfFintype (Sector (l + 1) m) cs).toReal *
          if ∃ k : K, H ((), k, tw0, 0) = cs 0 then (1 : ℝ) else 0) rfl fun cs _ => ?_).trans_le ?_
    · rw [Probability.PMF.uniformOfFintype_apply_toReal]
      by_cases h : ∃ k : K, H ((), k, tw0, 0) = cs 0 <;> simp [h]
    · rw [← hsum]
      simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, BitString.card, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [← Finset.mul_sum, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcard : (Finset.univ.filter fun y : BitString m =>
          ∃ k : K, H ((), k, tw0, 0) = y).card ≤ Fintype.card K := by
        have hsub : (Finset.univ.filter fun y : BitString m => ∃ k : K, H ((), k, tw0, 0) = y) ⊆
            Finset.univ.image fun k : K => H ((), k, tw0, 0) := fun y hy => by
          obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans_eq Finset.card_univ)
      simpa only [Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Game.coe_advantage, show (Game.succProbability (realGame (Salt := Unit) 1 _) : ℝ) = 1 from
    hreal]
  linarith [(le_abs_self (1 - (Game.succProbability (randGame (Salt := Unit) 1
    (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 (fun _ _ => false) hS)) : ℝ)))]

private theorem prob_shift_eq_other {K Tweak : Type}
    [Fintype K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {l m : ℕ} (tw0 : Tweak) (k k' : K) (hne : k' ≠ k) (delta : BitString m) :
    ∑ H : Domain Unit K Tweak (l + 1) → BitString m,
      (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m) H).toReal *
        (if H ((), k', tw0, 0) = delta + H ((), k, tw0, 0) then (1 : ℝ) else 0) =
      1 / (2 ^ m : ℝ) := by
  let e : Fin 2 ↪ Domain Unit K Tweak (l + 1) :=
    ⟨fun i => if i = 0 then ((), k, tw0, 0) else ((), k', tw0, 0), fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let fpair : (Fin 2 → BitString m) → ℝ := fun v => if v 1 = delta + v 0 then 1 else 0
  have hsum := Probability.PMF.sum_map_mul
    (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m)) (fun H i => H (e i)) fpair
  rw [uniformOracle, Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString m) e]
    at hsum
  change ∑ H : Domain Unit K Tweak (l + 1) → BitString m,
      (PMF.uniformOfFintype _ H).toReal * fpair (fun i => H (e i)) = _
  rw [← hsum]
  have hcard : (Fintype.card (Fin 2 → BitString m) : ℝ) = (2 ^ m : ℝ) * (2 ^ m : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Fintype.card_bool]
    ring
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, hcard, ← Finset.mul_sum]
  let pe : (Fin 2 → BitString m) ≃ BitString m × BitString m :=
    ⟨fun v => (v 0, v 1), fun p i => if i = 0 then p.1 else p.2,
      fun v => funext fun i => by fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
  rw [← Equiv.sum_comp pe.symm, Fintype.sum_prod_type]
  simp_rw [show ∀ x : BitString m, ∑ y : BitString m, fpair (pe.symm (x, y)) = 1 from
    fun _ => by simp [fpair, pe],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp [show (2 ^ m : ℝ) ≠ 0 by positivity]

private theorem prob_exists_shift_le {K Tweak : Type}
    [Fintype K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {l m : ℕ} (tw0 : Tweak) (k : K) (delta : BitString m)
    (hdelta : ∀ y : BitString m, delta + y ≠ y) :
    ∑ H : Domain Unit K Tweak (l + 1) → BitString m,
      (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m) H).toReal *
        (if ∃ k' : K, H ((), k', tw0, 0) = delta + H ((), k, tw0, 0) then 1 else 0) ≤
      ((Fintype.card K : ℝ) - 1) / (2 ^ m : ℝ) := by
  classical
  let g (H : Domain Unit K Tweak (l + 1) → BitString m) (k' : K) : ℝ :=
    if H ((), k', tw0, 0) = delta + H ((), k, tw0, 0) then 1 else 0
  have hunion (H : Domain Unit K Tweak (l + 1) → BitString m) :
      (if ∃ k' : K, H ((), k', tw0, 0) = delta + H ((), k, tw0, 0) then (1 : ℝ) else 0) ≤
      ∑ k' ∈ Finset.univ.erase k, g H k' := by
    by_cases h : ∃ k' : K, H ((), k', tw0, 0) = delta + H ((), k, tw0, 0)
    · obtain ⟨k', hk'⟩ := h
      have hne : k' ≠ k := fun heq => hdelta (H ((), k, tw0, 0)) (heq ▸ hk').symm
      rw [ite_eq_left ⟨k', hk'⟩, ← show g H k' = 1 from ite_eq_left hk']
      exact Finset.single_le_sum (f := g H) (fun _ _ => ite_nonneg (zero_le_one (α := ℝ)) le_rfl)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k'⟩)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => ite_nonneg (zero_le_one (α := ℝ)) le_rfl
  calc _ ≤ ∑ H, (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m) H).toReal *
          ∑ k' ∈ Finset.univ.erase k, g H k' :=
        Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hunion H) ENNReal.toReal_nonneg
    _ = ∑ k' ∈ Finset.univ.erase k, ∑ H,
          (uniformOracle (Domain Unit K Tweak (l + 1)) (BitString m) H).toReal * g H k' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ _k' ∈ Finset.univ.erase k, (1 / (2 ^ m : ℝ)) :=
        Finset.sum_congr rfl fun k' hk' =>
          prob_shift_eq_other tw0 k k' (Finset.ne_of_mem_erase hk') delta
    _ = ((Fintype.card K : ℝ) - 1) / (2 ^ m : ℝ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k⟩), Nat.cast_one, mul_one_div]

/-- **Unsalted Sector Encryption Left-vs-Right `IND-CPA` Break.** For `0 < m` and `S >= 2 ^ m`,
`unsaltedTableAdversary` on `(0, 1^m)` achieves advantage at least `1 - (|K| - 1) / 2 ^ m`. -/
public theorem advantage_unsaltedTableAdversary_lr_ge {K Tweak : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {l m S : ℕ} (hm : 0 < m) (tw0 : Tweak) (hS : 2 ^ m ≤ S) :
    let req : Sector (l + 1) m × Sector (l + 1) m := (fun _ _ => false, fun _ _ => true)
    1 - ((Fintype.card K : ℝ) - 1) / (2 ^ m : ℝ) ≤
      (Game.advantage
        (lrGame (Salt := Unit) 1 false
          (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 req hS))
        (lrGame (Salt := Unit) 1 true
          (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 req hS)) : ℝ) := by
  classical
  intro req
  have hL := succProb_table_real_eq_one (K := K) (l := l) (m := m)
    (fun p => if false then p.2 else p.1) tw0 req rfl hS
  have hones_ne : ∀ y : BitString m, (fun _ : Fin m => true : BitString m) + y ≠ y := fun y h => by
    have h0 := congrFun h ⟨0, hm⟩
    simp at h0
  let p (H : Domain Unit K Tweak (l + 1) → BitString m) (k : K) : ℝ :=
    if ∃ k' : K, H ((), k', tw0, 0) = (fun _ : Fin m => true) + H ((), k, tw0, 0) then 1 else 0
  have hR_le : (Game.succProbability (lrGame (Salt := Unit) 1 true
      (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 req hS)) : ℝ) ≤
      ((Fintype.card K : ℝ) - 1) / (2 ^ m : ℝ) := by
    rw [Game.coe_succProbability, lrGame, airomGame, Probability.PMF.bind_apply_toReal]
    have heq (H : Domain Unit K Tweak (l + 1) → BitString m) :
        Pr[(lrExp 1 true ((unsaltedTableAdversary (K := K) tw0 req hS).online
          ((unsaltedTableAdversary (K := K) tw0 req hS).preprocess H))).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K, p H k := by
      simp only [lrExp, sectorRealExp, sectorRealLoop, unsaltedTableAdversary, run_bind, run_sample,
        run_querySectorM, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
        one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Finset.notMem_empty, ↓reduceIte, req, tableAdvice_lookup tw0 hS H, ← Finset.mul_sum]
      refine congrArg ((Fintype.card K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ => ?_)
      by_cases h : ∃ k' : K, H ((), k', tw0, 0) = (fun _ : Fin m => true) + H ((), k, tw0, 0) <;>
        simp [p, h]
    simp_rw [heq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    refine (Finset.sum_le_sum (g := fun _ : K =>
        (Fintype.card K : ℝ)⁻¹ * (((Fintype.card K : ℝ) - 1) / (2 ^ m : ℝ))) fun k _ => ?_).trans_eq
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hK_pos.ne', one_mul])
    simp_rw [mul_left_comm _ (Fintype.card K : ℝ)⁻¹, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (prob_exists_shift_le tw0 k _ hones_ne) (by positivity)
  rw [Game.coe_advantage, show (Game.succProbability (lrGame (Salt := Unit) 1 false _) : ℝ) = 1
    from hL]
  linarith [le_abs_self (1 - (Game.succProbability (lrGame (Salt := Unit) 1 true
    (unsaltedTableAdversary (K := K) (l := l) (m := m) tw0 req hS)) : ℝ))]

/-! ### Concrete Separation Witness and Non-Vacuity Examples -/

/-- **Salted vs. Unsalted Sector-Tweakable Stream Encryption Separation Witness.** On
`K = BitString 6`, `Tweak = BitString 2`, `L = 2`, `m = 7`, `S = 128`, `q = 1`, and `T = 1`:
unsalted (`Salt = Unit`) encryption is broken with advantage at least `1 / 2` in both `IND$-CPA`
and left-vs-right `IND-CPA`, while every `(128, 1)`-`AI-ROM` adversary against
`Salt = BitString 20` achieves advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_sectorEnc_separation :
    (∃ (hS : 2 ^ 7 ≤ 128),
      let tw0 : BitString 2 := fun _ => false
      let req0 : Sector 2 7 := fun _ _ => false
      let reqLR : Sector 2 7 × Sector 2 7 := (fun _ _ => false, fun _ _ => true)
      (unsaltedTableAdversary (K := BitString 6) (l := 1) (m := 7) tw0 req0 hS).IsQueryBounded 1 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (realGame (Salt := Unit) 1
          (unsaltedTableAdversary (K := BitString 6) (l := 1) (m := 7) tw0 req0 hS))
        (randGame (Salt := Unit) 1
          (unsaltedTableAdversary (K := BitString 6) (l := 1) (m := 7) tw0 req0 hS)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (lrGame (Salt := Unit) 1 false
          (unsaltedTableAdversary (K := BitString 6) (l := 1) (m := 7) tw0 reqLR hS))
        (lrGame (Salt := Unit) 1 true
          (unsaltedTableAdversary (K := BitString 6) (l := 1) (m := 7) tw0 reqLR hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : Adversary (BitString 20) (BitString 6) (BitString 2) State 2 7 128),
      A.IsQueryBounded 1 →
      (Game.advantage (realGame 1 A) (randGame 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : LRAdversary (BitString 20) (BitString 6) (BitString 2) State 2 7 128),
      A.IsQueryBounded 1 →
      (Game.advantage (lrGame 1 false A) (lrGame 1 true A) : ℝ) < 1 / 4) := by
  have hS : 2 ^ 7 ≤ 128 := by norm_num
  have hK : Fintype.card (BitString 6) = 64 := by norm_num [BitString.card]
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have haux {adv : ℝ}
      (h : adv ≤ 257 / 4096 + 2 * (1 - Real.exp (-(Real.log 2 * 132 * 3 / 16384))) + 1 / 16) :
      adv < 1 / 4 := by
    have hlin := Real.add_one_le_exp (-(Real.log 2 * 132 * 3 / 16384))
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_right hlog (by norm_num : (0 : ℝ) ≤ 396 / 16384)]
  refine ⟨⟨hS, (isQueryBounded_unsaltedTableAdversary _ _ hS).mono (Nat.zero_le 1),
    ?_, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedTableAdversary_realRand_ge (K := BitString 6) (l := 1) (m := 7)
      (fun _ : Fin 2 => false) hS
    rw [hK] at h
    linarith
  · have h := advantage_unsaltedTableAdversary_lr_ge (K := BitString 6) (l := 1) (m := 7)
      (by norm_num) (fun _ : Fin 2 => false) hS
    rw [hK] at h
    linarith
  · intro State A hA
    have h := airom_realRand_le (q := 1) (P := 16384) A hA (by norm_num) (slack := 4) (by norm_num)
    rw [hSalt, hK, h2pow] at h
    norm_num at h
    exact haux (h.trans (by linarith))
  · intro State A hA
    have h := airom_lr_le (q := 1) (P := 16384) A hA (by norm_num) (slack := 4) (by norm_num)
    rw [hSalt, hK, h2pow] at h
    norm_num at h
    exact haux h

/-! ### Non-Vacuity Witnesses (Exercising `T >= 1`) -/

private example :
    let O : BitFixingOracle (Domain (BitString 8) (BitString 8) (BitString 4) 2)
        (BitString 4) 4 :=
      { fixed := {(fun _ => false, fun _ => false, fun _ => false, 0),
          (fun _ => false, fun _ => false, fun _ => false, 1)}
        card_le := (Finset.card_insert_le ..).trans (by norm_num)
        vals := fun _ => fun _ => false }
    let B : Online (BitString 8) (BitString 8) (BitString 4) Unit 2 4 := fun c =>
      match c.2 with
      | none => ProbOracleComp.query (c.1, fun _ => false, fun _ => false, 0) >>=
          fun pad => pure (Sum.inl (fun _ => false, fun _ => pad, ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (realExp 2) B) (bfromGame O (randExp 2) B) : ℝ) < 1 := by
  intro O B
  refine (bfrom_realRand_le (T := 1) O B fun c => ?_).trans_lt ?_
  · dsimp only [B]
    cases c.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

private example :
    let O : BitFixingOracle (Domain (BitString 8) (BitString 8) (BitString 4) 2)
        (BitString 4) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => fun _ => false }
    let B : LROnline (BitString 8) (BitString 8) (BitString 4) Unit 2 4 := fun c =>
      match c.2 with
      | none => ProbOracleComp.query (c.1, fun _ => false, fun _ => false, 0) >>=
          fun pad => pure (Sum.inl (fun _ => false, (fun _ => pad, fun _ _ => false), ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (lrExp 2 false) B) (bfromGame O (lrExp 2 true) B) : ℝ) < 1 := by
  intro O B
  refine (bfrom_lr_le (T := 1) O B fun c => ?_).trans_lt ?_
  · dsimp only [B]
    cases c.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

private example :
    let A : Adversary (BitString 10) (BitString 8) (BitString 4) Unit 2 4 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          match c.2 with
          | none => ProbOracleComp.query (c.1, fun _ => false, fun _ => false, 0) >>=
              fun pad => pure (Sum.inl (fun _ => false, fun _ => pad, ()))
          | some _ => pure (Sum.inr false) }
    (Game.advantage (realGame 1 A) (randGame 1 A) : ℝ) < 1 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A]
    cases c.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  have h := airom_realRand_le (q := 1) (P := 256) A hA (by norm_num) (slack := 4) (by norm_num)
  have hlin := Real.add_one_le_exp (-(Real.log 2 * ((4 : ℝ) + 4) * (((1 + 1) * 1 + 1 : ℕ) : ℝ) /
    (256 : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hSalt : Fintype.card (BitString 10) = 1024 := by norm_num [BitString.card]
  have hK : Fintype.card (BitString 8) = 256 := by norm_num [BitString.card]
  rw [hSalt, hK, h2pow] at h
  have h1 : (↑256 : ℝ) / (↑1024 * ↑256) + ↑((1 + 1) * 1) / ↑256 + 1 / 16 < 1 / 4 := by
    norm_num
  have h2 : 2 * (1 - Real.exp (-(Real.log 2 * (↑4 + 4) * ↑((1 + 1) * 1 + 1) / ↑256))) ≤
      2 * (Real.log 2 * (4 + 4) * ↑((1 + 1) * 1 + 1) / 256) := by
    linarith
  have h3 : 2 * (Real.log 2 * (4 + 4) * ↑((1 + 1) * 1 + 1) / 256) ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hlog (by norm_num : (0 : ℝ) ≤ 48 / 256)]
  exact h.trans_lt (by linarith [h1, h2, h3])

end Cslib.Crypto.AIROM.SaltedSectorEnc
