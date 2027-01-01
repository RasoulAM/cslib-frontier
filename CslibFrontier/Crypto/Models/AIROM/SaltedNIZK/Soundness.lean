/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.Positivity

/-!
# Salted Fiat-Shamir NIZK: Adaptive Soundness in the `BF-ROM` and `AI-ROM`

For a Sigma protocol with a unique bad challenge on false statements, an adaptive prover that
outputs `(x, com, resp)` with `x` not in `L` must hit `H (a, (x, com)) = bad x com`. Against any
`P`-bit-fixing oracle, salts whose slice carries a fixed hit point are charged `P / |Salt|`, and
each of the `T + 1` fresh queries hits with probability `1 / |Chal|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.bfrom_nizkSound_le`: `(P, T)`-`BF-ROM` bound
  `P / |Salt| + (T + 1) / |Chal|`, valid for all `P, T`.
* `Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkSound_le`: `(S, T)`-`AI-ROM` bound via bit-fixing
  presampling (requires `1 <= P` and `0 < slack`).
* `Cslib.Crypto.AIROM.SaltedNIZK.rom_nizkSound_le`: junk-free `S = 0` pure-ROM bound
  `(T + 1) / |Chal|`.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Crypto.Protocols Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Engine

variable {Salt D X : Type} [Fintype Salt] [DecidableEq Salt] [Fintype D] [DecidableEq D]
  [Fintype X] [Nonempty X] [DecidableEq X]

private theorem cylinderAcc_query_corr_le {P : ℕ} (O : BitFixingOracle (Salt × D) X P)
    {a : Salt} {tgt : D → X} {m : ℕ} {J : Finset (Salt × D)} (hJI : Disjoint J O.fixed)
    {z : Salt × D → X} {q : Salt × D}
    (hyI : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ tgt u.2)
    (hyJ : ∀ u ∈ J, u.1 = a → z u ≠ tgt u.2)
    (f : X → ProbOracleComp (fun _ : Salt × D => X) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed → (∀ u ∈ J', u.1 = a → z' u ≠ tgt u.2) →
      (q.1 = a → r ≠ tgt q.2) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (m : ℝ) / (Fintype.card X : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      ((m + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) ^ (J.card + 1) := by
  have hm := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    (show (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ (J.card + 1) by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    exact (hstep J z (O.vals q) hJI hyJ (hyI q hqI)).trans hm
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (hstep J z (z q) hJI hyJ (hyJ q hqJ)).trans hm
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  rw [cylinderAcc_split_coord O.toPMF z hqJ f]
  refine (Finset.sum_le_sum (g := fun r =>
    (if r = tgt q.2 then 1 / (Fintype.card X : ℝ) ^ (J.card + 1) else 0) +
      (m : ℝ) / (Fintype.card X : ℝ) ^ (J.card + 2)) fun r _ => ?_).trans_eq ?_
  · by_cases hry : r = tgt q.2
    · rw [ite_eq_left hry, ← Finset.card_insert_of_notMem hqJ,
        ← O.toPMF_cylinder_toReal hJI' (Function.update z q r)]
      exact (cylinderAcc_le_cylinder _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hry, zero_add]
      refine (hstep _ _ r hJI' (fun u hu hua => (Finset.mem_insert.mp hu).elim
        (fun h => by
          subst h
          simpa using hry) (fun h => by
          simp [show u ≠ q from fun e => hqJ (e ▸ h), hyJ u h hua])) (fun _ => hry)).trans_eq
        (by rw [Finset.card_insert_of_notMem hqJ])
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ite_eq_left (Finset.mem_univ _), pow_succ _ (J.card + 1), ← mul_div_assoc,
      mul_comm (Fintype.card X : ℝ), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr
        Fintype.card_ne_zero), ← add_div, Nat.cast_add, Nat.cast_one, add_comm]

private theorem cylinderAcc_corrHit_le {α : Type} {P : ℕ} (O : BitFixingOracle (Salt × D) X P)
    {a : Salt} {tgt : D → X} (key : α → D) (win : α → X → Bool)
    (hwin : ∀ o c, win o c = true → c = tgt (key o))
    (hyI : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ tgt u.2)
    {p : ProbOracleComp (fun _ : Salt × D => X) α} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ J, Disjoint J O.fixed → ∀ z, (∀ u ∈ J, u.1 = a → z u ≠ tgt u.2) →
      cylinderAcc O.toPMF J z (corrHit a key win p) ≤
        ((k + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure o n =>
    intro J hJI z hyJ
    simp only [corrHit, pure_bind, ProbOracleComp.query]
    exact cylinderAcc_query_corr_le (m := n) O hJI hyI hyJ _ fun _ _ r _ _ hr => by
      have hw : win o r = false := Bool.eq_false_iff.mpr fun h => hr rfl (hwin o r h)
      simp only [hw, cylinderAcc_pure_false]
      positivity
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    simp only [corrHit, bind_assoc]
    cases q with
    | inl m =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hyJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      exact cylinderAcc_query_corr_le (m := n + 1) O hJI hyI hyJ _ fun J' z' r hJ' hyJ' _ =>
        ih r J' hJ' z' hyJ'

end Engine

variable {Wit Stmt Com Chal Resp Salt : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
  [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
  {sp : SigmaProtocol Wit Stmt Com Chal Resp} {L : Set Stmt} [DecidablePred (· ∈ L)]
  {bad : Stmt → Com → Chal}

/-- **`BF-ROM` Adaptive Soundness of Salted Fiat-Shamir.** Against any `P`-bit-fixing oracle,
every `T`-query adaptive prover outputs an accepting proof of a false statement with probability
at most `P / |Salt| + (T + 1) / |Chal|`. Valid for all `P, T : Nat`. -/
public theorem bfrom_nizkSound_le {P T : ℕ} (hbad : UniqueBadChallenge sp L bad)
    (O : BitFixingOracle (Salt × (Stmt × Com)) Chal P)
    (B : Salt → ProbOracleComp (fun _ : Salt × (Stmt × Com) => Chal) (Stmt × Com × Resp))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (nizkSoundExp sp L) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card Chal : ℝ) := by
  classical
  let badSalt : Finset Salt :=
    (O.fixed.filter fun u => O.vals u = Function.uncurry bad u.2).image Prod.fst
  rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals, nizkSoundExp,
    cylinderAcc_sample_unif_eq]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun a => (if a ∈ badSalt then
    (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / Fintype.card Chal) fun a _ => ?_)
    (by positivity)).trans ?_
  · by_cases ha : a ∈ badSalt
    · rw [ite_eq_left ha, cylinderAcc_empty]
      exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right ha, zero_add]
      refine (cylinderAcc_corrHit_le O forgeKey (forgeWin sp L) (forgeWin_eq_bad hbad)
        (fun u hu hua hv => ha (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hv⟩, hua⟩))
        (hB a) ∅ (Finset.disjoint_empty_left _) O.vals (by simp)).trans_eq (by simp)
  · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add,
      inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    gcongr
    exact_mod_cast Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans O.card_le)

/-- **`AI-ROM` Adaptive Soundness of Salted Fiat-Shamir.** For every `(S, T)`-`AI-ROM` adaptive
prover, presampling budget `1 <= P`, and `0 < slack`, the soundness error is at most
`exp (log 2 * (S + slack) * (T + 1) / P) * (P / |Salt| + (T + 1) / |Chal|) + 2 ^ (-slack)`. -/
public theorem airom_nizkSound_le {S T P : ℕ} (hbad : UniqueBadChallenge sp L bad)
    (A : AIROMAdversary (Salt × (Stmt × Com)) Chal S Salt (Stmt × Com × Resp))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (nizkSoundGame sp L A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card Chal : ℝ)) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (nizkSoundExp sp L) (fun _ hB => isQueryBounded_nizkSoundExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using bfrom_nizkSound_le hbad O (A.online σ)
        (hA.online_bounded σ)

/-- **Pure-ROM Adaptive Soundness of Salted Fiat-Shamir.** With no advice (`S = 0`), every
`T`-query adaptive prover has soundness error at most `(T + 1) / |Chal|`. -/
public theorem rom_nizkSound_le {T : ℕ} (hbad : UniqueBadChallenge sp L bad)
    (A : AIROMAdversary (Salt × (Stmt × Com)) Chal 0 Salt (Stmt × Com × Resp))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (nizkSoundGame sp L A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card Chal : ℝ) := by
  let O : BitFixingOracle (Salt × (Stmt × Com)) Chal 0 :=
    ⟨∅, le_rfl, fun _ => Classical.arbitrary _⟩
  have h := bfrom_nizkSound_le hbad O (A.online fun _ => false) (hA.online_bounded _)
  rw [nizkSoundGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A O.vals fun _ => false]
  simpa using h

end Cslib.Crypto.AIROM.SaltedNIZK
