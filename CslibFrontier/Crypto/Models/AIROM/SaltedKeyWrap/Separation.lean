/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Key-Wrap Preprocessing Attacks, Separation, and Witnesses

Zero-RO-query preprocessing adversaries break unsalted (`Salt = Unit`) SIV key wrapping:
* `unsaltedKeyWrapIntCtxtAdversary` (`2 * kLen * 2 ^ kLen` bits, `qw = 1`) breaks `INT-CTXT`;
* `unsaltedKeyWrapCcaAdversary` (`2 * kLen * 2 ^ kLen` bits, `qw = 1, qu = 1`) breaks `IND-CCA`
  with zero ideal false-positive rate;
* `unsaltedKeyWrapCpaAdversary` (`kLen * 2 ^ kLen` bits, `qw = 1`) breaks wrap-only `IND$-CPA`
  using half the advice and half the wrap queries of the two-encryption SIV table attack.

`salted_vs_unsalted_keyWrap_separation` contrasts `K = BitString 3`, `kLen = 5`, `S = 320`,
`T = 0` (`>= 1/2` unsalted vs `< 1/4` with `Salt = BitString 30`) across all three notions.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Lookup-Table Adversaries -/

private theorem ones_ne_zero {kLen : ℕ} (hk : 0 < kLen) :
    (fun _ : Fin kLen => true : BitString kLen) ≠ 0 :=
  fun h => Bool.noConfusion (congrFun h ⟨0, hk⟩)

private noncomputable def unsaltedKWPairEmb {kLen S : ℕ} (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    (BitString kLen → BitString kLen × BitString kLen) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [BitString.card, Fintype.card_fun, Fintype.card_prod, BitString.card, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)))

private noncomputable def unsaltedKWSingleEmb {kLen S : ℕ} (hS : kLen * 2 ^ kLen ≤ S) :
    (BitString kLen → BitString kLen) ↪ BitString S :=
  tableEmb (R := BitString kLen) (by
    rw [Fintype.card_fun, BitString.card, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos hS)

private noncomputable def unsaltedKWPairTable {K : Type} {kLen : ℕ}
    (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) :
    BitString kLen → BitString kLen × BitString kLen :=
  open scoped Classical in
  Function.extend (fun wk : K => H ((), wk, .inl 0))
    (fun wk => WrappedKey.equivProd kLen (saltedKeyWrap () wk H (fun _ => true)))
    (fun _ => (0, 0))

private noncomputable def unsaltedKWSingleTable {K : Type} {kLen : ℕ}
    (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) :
    BitString kLen → BitString kLen :=
  open scoped Classical in
  Function.extend (fun wk : K => H ((), wk, .inl 0))
    (fun wk => H ((), wk, .inr (H ((), wk, .inl 0))))
    (fun _ => 0)

/-- Zero-RO-query, one-wrap-query preprocessing `INT-CTXT` forger against unsalted (`Salt = Unit`)
SIV key wrapping. -/
public noncomputable def unsaltedKeyWrapIntCtxtAdversary {K : Type} {kLen S : ℕ}
    (hS : 2 * kLen * 2 ^ kLen ≤ S) : SaltedKeyWrapIntCtxtAdversary Unit K Unit kLen S where
  preprocess H := unsaltedKWPairEmb hS (unsaltedKWPairTable H)
  online σ c := match c.2 with
    | none => pure (.wrap 0 ())
    | some (_, ct) =>
      let p := Function.invFun (unsaltedKWPairEmb hS) σ ct.siv
      pure (.forge ⟨p.1, p.2⟩)

/-- Zero-RO-query, one-wrap + one-unwrap preprocessing `IND-CCA` distinguisher against unsalted
(`Salt = Unit`) SIV key wrapping. -/
public noncomputable def unsaltedKeyWrapCcaAdversary {K : Type} {kLen S : ℕ}
    (hS : 2 * kLen * 2 ^ kLen ≤ S) : SaltedKeyWrapAdversary Unit K Bool kLen S where
  preprocess H := unsaltedKWPairEmb hS (unsaltedKWPairTable H)
  online σ c := match c.2 with
    | none => pure (.query (.wrap 0) false)
    | some (false, .wrap ct) =>
      let p := Function.invFun (unsaltedKWPairEmb hS) σ ct.siv
      pure (.query (.unwrap ⟨p.1, p.2⟩) true)
    | some (true, .unwrap res) => pure (.done res.isSome)
    | _ => pure (.done false)

/-- Zero-RO-query, single-wrap-query (`qw = 1`) preprocessing `IND$-CPA` distinguisher against
unsalted (`Salt = Unit`) SIV key wrapping using only `kLen * 2 ^ kLen` bits of advice. -/
public noncomputable def unsaltedKeyWrapCpaAdversary {K : Type} {kLen S : ℕ}
    (hS : kLen * 2 ^ kLen ≤ S) : SaltedKeyWrapCpaAdversary Unit K Unit kLen S where
  preprocess H := unsaltedKWSingleEmb hS (unsaltedKWSingleTable H)
  online σ c := match c.2 with
    | none => pure (.wrap 0 ())
    | some (_, ct) =>
      pure (.done (decide (ct.body = Function.invFun (unsaltedKWSingleEmb hS) σ ct.siv)))

/-- `unsaltedKeyWrapIntCtxtAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKeyWrapIntCtxtAdversary_isQueryBounded {K : Type} {kLen S : ℕ}
    (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    (unsaltedKeyWrapIntCtxtAdversary (K := K) (kLen := kLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKeyWrapIntCtxtAdversary]
    rcases c with ⟨_, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedKeyWrapCcaAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKeyWrapCcaAdversary_isQueryBounded {K : Type} {kLen S : ℕ}
    (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    (unsaltedKeyWrapCcaAdversary (K := K) (kLen := kLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKeyWrapCcaAdversary]
    rcases c with ⟨_, _ | ⟨_ | _, _ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedKeyWrapCpaAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKeyWrapCpaAdversary_isQueryBounded {K : Type} {kLen S : ℕ}
    (hS : kLen * 2 ^ kLen ≤ S) :
    (unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKeyWrapCpaAdversary]
    rcases c with ⟨_, _ | _⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Unsalted Lower Bounds -/

private theorem unsaltedKW_avg_hit_ge {K β : Type} {kLen : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq β]
    [Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen)]
    (val : (SaltedKeyWrapDomain Unit K kLen → BitString kLen) → K → β)
    (fallback : BitString kLen → β) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
            if val H wk = (open scoped Classical in
                Function.extend (fun k' : K => H ((), k', .inl 0)) (val H)
                  fallback (H ((), wk, .inl 0)))
            then (1 : ℝ) else 0) := by
  classical
  let e : K ↪ SaltedKeyWrapDomain Unit K kLen :=
    ⟨fun wk => ((), wk, .inl 0), fun _ _ h => by simpa using h⟩
  have hexp : ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
      (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
        ((Finset.univ.image fun wk : K => H ((), wk, .inl 0)).card : ℝ) =
      (2 ^ kLen : ℝ) * (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) := by
    have h := expected_image_card_uniformOracle (R := BitString kLen) e
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at h
    convert h
  rw [show ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
          ((Finset.univ.image fun wk : K => H ((), wk, .inl 0)).card : ℝ) by
      rw [hexp]
      ring, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun wk : K => H ((), wk, .inl 0))
      (fun wk _ => val H wk) fallback) (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedKW_pair_hit_win {K : Type} {kLen : ℕ} (hk : 0 < kLen)
    (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) (wk : K)
    (h : WrappedKey.equivProd kLen (saltedKeyWrap () wk H (fun _ => true)) =
      unsaltedKWPairTable H (H ((), wk, .inl 0))) :
    let ct0 := saltedKeyWrap () wk H 0
    let p := unsaltedKWPairTable H ct0.siv
    let ct1 : WrappedKey kLen := ⟨p.1, p.2⟩
    ct1 ≠ ct0 ∧ (saltedKeyUnwrap () wk H ct1).isSome = true := by
  intro ct0 p ct1
  have hct1 : ct1 = saltedKeyWrap () wk H (fun _ => true) := by
    change (WrappedKey.equivProd kLen).symm (unsaltedKWPairTable H (H ((), wk, .inl 0))) = _
    rw [← h, Equiv.symm_apply_apply]
  refine ⟨fun heq => ones_ne_zero hk (saltedKeyWrap_injective () wk H (hct1.symm.trans heq)), ?_⟩
  simp [hct1]

private theorem unsaltedKW_pair_exp_ge {K : Type} {kLen : ℕ} (hk : 0 < kLen)
    [Fintype K] [Nonempty K]
    (run : (SaltedKeyWrapDomain Unit K kLen → BitString kLen) → K → ProbComp Bool)
    (hp : ∀ H wk,
      let ct0 := saltedKeyWrap () wk H 0
      let p := unsaltedKWPairTable H ct0.siv
      let ct1 : WrappedKey kLen := ⟨p.1, p.2⟩
      ct1 ≠ ct0 → (saltedKeyUnwrap () wk H ct1).isSome = true → 1 ≤ Pr[run H wk]) :
    let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := by classical exact inferInstance
    letI : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ wk : K, Pr[run H wk]) := by
  classical
  refine (unsaltedKW_avg_hit_ge (K := K) (kLen := kLen)
    (fun H wk => WrappedKey.equivProd kLen (saltedKeyWrap () wk H (fun _ => true)))
    (fun _ => (0, 0))).trans
    (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun wk _ => ?_) (by positivity))
      ENNReal.toReal_nonneg)
  by_cases h : WrappedKey.equivProd kLen (saltedKeyWrap () wk H (fun _ => true)) =
      unsaltedKWPairTable H (H ((), wk, .inl 0))
  · rw [ite_eq_left (by simpa only [unsaltedKWPairTable] using h)]
    obtain ⟨hne, hdec⟩ := unsaltedKW_pair_hit_win hk H wk h
    exact hp H wk hne hdec
  · rw [ite_eq_right (by simpa only [unsaltedKWPairTable] using h)]
    exact ENNReal.toReal_nonneg

/-- **Unsalted Key-Wrap Fixed-Advice Break (`INT-CTXT`).** -/
public theorem succProbability_unsaltedKeyWrap_intCtxt_ge {K : Type} {kLen S : ℕ} (hk : 0 < kLen)
    [Fintype K] [Nonempty K] (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedKeyWrapIntCtxtGame (Salt := Unit) 1
        (unsaltedKeyWrapIntCtxtAdversary (K := K) (kLen := kLen) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := inferInstance
  let : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
  let A := unsaltedKeyWrapIntCtxtAdversary (K := K) (kLen := kLen) hS
  rw [Game.coe_succProbability, saltedKeyWrapIntCtxtGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  have hstep := unsaltedKW_pair_exp_ge (K := K) (kLen := kLen) hk
    (fun H wk => (saltedKeyWrapIntCtxtLoop () wk (A.online (A.preprocess H)) 1 [] none).run
      fun x => pure (H x))
    fun H wk hne hdec => by
      rw [saltedKeyWrapIntCtxtLoop]
      simp only [A, unsaltedKeyWrapIntCtxtAdversary, run_bind, run_pure, pure_bind,
        run_saltedKeyWrapM, saltedKeyWrapIntCtxtLoop, run_saltedKeyUnwrapM, List.mem_singleton,
        Function.leftInverse_invFun (unsaltedKWPairEmb hS).injective (unsaltedKWPairTable H),
        hne, hdec, not_false_eq_true, and_self, decide_true]
      simp [ProbComp.eval_pure]
  refine hstep.trans_eq (Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_)
  unfold saltedKeyWrapIntCtxtExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.mul_sum]
  rfl

/-- **Unsalted Key-Wrap Fixed-Advice Break (`IND-CCA`).** -/
public theorem advantage_unsaltedKeyWrap_indCca_ge {K : Type} {kLen S : ℕ} (hk : 0 < kLen)
    [Fintype K] [Nonempty K] (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      (Game.advantage
        (saltedKeyWrapCcaRealGame (Salt := Unit) 1 1
          (unsaltedKeyWrapCcaAdversary (K := K) (kLen := kLen) hS))
        (saltedKeyWrapCcaIdealGame (Salt := Unit) 1 1
          (unsaltedKeyWrapCcaAdversary (K := K) (kLen := kLen) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := inferInstance
  let : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
  let A := unsaltedKeyWrapCcaAdversary (K := K) (kLen := kLen) hS
  have hideal :
      (Game.succProbability (saltedKeyWrapCcaIdealGame (Salt := Unit) 1 1 A) : ℝ) = 0 := by
    rw [Game.coe_succProbability, saltedKeyWrapCcaIdealGame, airomGame_congr_decEq _ d, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun H _ => mul_eq_zero_of_right _ ?_
    unfold saltedKeyWrapCcaIdealExp saltedKeyWrapCcaIdealLoop A unsaltedKeyWrapCcaAdversary
    simp only [run_bind, run_sample, pure_bind, List.not_mem_nil, ↓reduceIte,
      saltedKeyWrapCcaIdealLoop, ProbComp.probability_bind, ProbComp.eval_uniform]
    refine Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun ct _ =>
      mul_eq_zero_of_right _ ?_
    split_ifs <;> simp [run_pure]
  rw [Game.coe_advantage, hideal, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
    Game.coe_succProbability, saltedKeyWrapCcaRealGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  have hstep := unsaltedKW_pair_exp_ge (K := K) (kLen := kLen) hk
    (fun H wk => (saltedKeyWrapCcaRealLoop () wk (A.online (A.preprocess H)) 1 1 [] [] none).run
      fun x => pure (H x))
    fun H wk hne hdec => by
      rw [saltedKeyWrapCcaRealLoop]
      simp only [A, unsaltedKeyWrapCcaAdversary, run_bind, pure_bind, run_saltedKeyWrapM,
        List.not_mem_nil, ↓reduceIte, saltedKeyWrapCcaRealLoop, List.mem_singleton,
        Function.leftInverse_invFun (unsaltedKWPairEmb hS).injective (unsaltedKWPairTable H),
        hne, run_saltedKeyUnwrapM, hdec, run_pure]
      simp [ProbComp.eval_pure]
  refine hstep.trans_eq (Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_)
  unfold saltedKeyWrapCcaRealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.mul_sum]
  rfl

/-- **Unsalted Key-Wrap Fixed-Advice Break (`IND$-CPA`, `qw = 1`, `kLen * 2 ^ kLen` advice).** -/
public theorem advantage_unsaltedKeyWrap_indCpa_ge {K : Type} {kLen S : ℕ}
    [Fintype K] [Nonempty K] (hS : kLen * 2 ^ kLen ≤ S) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) - 1 / (2 ^ kLen : ℝ) ≤
      (Game.advantage
        (saltedKeyWrapCpaRealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS))
        (saltedKeyWrapCpaIdealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := inferInstance
  let : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
  let A := unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS
  have hreal (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) :
      (Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
          (if H ((), wk, .inr (H ((), wk, .inl 0))) =
              unsaltedKWSingleTable H (H ((), wk, .inl 0)) then (1 : ℝ) else 0) =
        Pr[(saltedKeyWrapCpaRealExp 1 (A.online (A.preprocess H))).run fun x => pure (H x)] := by
    unfold saltedKeyWrapCpaRealExp saltedKeyWrapCcaRealExp
    simp only [A, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun wk _ => ?_)
    rw [saltedKeyWrapCcaRealLoop]
    simp only [embedSaltedKeyWrapCpaOnline, unsaltedKeyWrapCpaAdversary, Option.bind_none,
      Option.bind_some, run_bind, pure_bind, run_pure, run_saltedKeyWrapM, saltedKeyWrap,
      List.not_mem_nil, ↓reduceIte, saltedKeyWrapCcaRealLoop, zero_add,
      Function.leftInverse_invFun (unsaltedKWSingleEmb hS).injective (unsaltedKWSingleTable H)]
    by_cases h : H ((), wk, .inr (H ((), wk, .inl 0))) =
        unsaltedKWSingleTable H (H ((), wk, .inl 0)) <;>
      simp [h, ProbComp.eval_pure, PMF.pure_apply]
  have hideal : (Game.succProbability (saltedKeyWrapCpaIdealGame (Salt := Unit) 1 A) : ℝ) =
      1 / (2 ^ kLen : ℝ) := by
    have hcard : (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) := by simp [BitString]
    have hpos : (0 : ℝ) < (2 ^ kLen : ℝ) := by positivity
    rw [Game.coe_succProbability, saltedKeyWrapCpaIdealGame, airomGame_congr_decEq _ d,
      airomGame, Probability.PMF.bind_apply_toReal, Finset.sum_congr rfl fun H _ =>
        congrArg (_ * ·) (show Pr[(saltedKeyWrapCpaIdealExp 1 (A.online (A.preprocess H))).run
            fun x => pure (H x)] = 1 / (2 ^ kLen : ℝ) by
          unfold saltedKeyWrapCpaIdealExp saltedKeyWrapCcaIdealExp
          simp only [A, saltedKeyWrapCcaIdealLoop, embedSaltedKeyWrapCpaOnline,
            unsaltedKeyWrapCpaAdversary, Option.bind_none, Option.bind_some, run_bind, run_sample,
            run_pure, pure_bind, List.not_mem_nil, ↓reduceIte, ProbComp.probability_bind,
            ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
            Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
            PUnit.default_eq_unit, Finset.sum_singleton, ProbComp.eval_pure, PMF.pure_apply,
            apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, eq_comm (a := true),
            decide_eq_true_eq, Function.leftInverse_invFun (unsaltedKWSingleEmb hS).injective
              (unsaltedKWSingleTable H)]
          rw [Fintype.card_congr (WrappedKey.equivProd kLen), Fintype.card_prod,
            ← Equiv.sum_comp (WrappedKey.equivProd kLen).symm, Fintype.sum_prod_type]
          dsimp only [WrappedKey.equivProd, Equiv.coe_fn_symm_mk]
          simp only [← Finset.mul_sum, Nat.cast_mul, hcard]
          field_simp [hpos.ne']
          refine (Finset.sum_congr rfl fun x _ => (Finset.sum_eq_single
            (unsaltedKWSingleTable H x) (fun _ _ hne => ite_eq_right hne)
            (fun hm => (hm (Finset.mem_univ _)).elim)).trans (ite_eq_left rfl)).trans (by simp)),
      ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage, hideal]
  refine (sub_le_sub_right ?_ _).trans (le_abs_self _)
  rw [Game.coe_succProbability, saltedKeyWrapCpaRealGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal,
    Finset.sum_congr rfl fun H _ => congrArg (_ * ·) (hreal H).symm]
  exact unsaltedKW_avg_hit_ge (K := K) (kLen := kLen)
    (fun H wk => H ((), wk, .inr (H ((), wk, .inl 0)))) (fun _ => 0)

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Key-Wrap Separation Witness.** On `K = BitString 3`, `kLen = 5`,
`S = 320`, `T = 0`: unsalted (`Salt = Unit`) SIV key wrapping is broken (`>= 1 / 2`) in `INT-CTXT`
(`qw = 1`), `IND$-CPA` (`qw = 1`, using only `160 <= 320` bits), and `IND-CCA` (`qw = 1, qu = 1`),
while `Salt = BitString 30` stays `< 1 / 4` across all three notions. -/
public theorem salted_vs_unsalted_keyWrap_separation :
    (∃ (hS2 : 2 * 5 * 2 ^ 5 ≤ 320) (hS1 : 5 * 2 ^ 5 ≤ 320),
      (unsaltedKeyWrapIntCtxtAdversary (K := BitString 3) (kLen := 5) hS2).IsQueryBounded 0 ∧
      (unsaltedKeyWrapCpaAdversary (K := BitString 3) (kLen := 5) hS1).IsQueryBounded 0 ∧
      (unsaltedKeyWrapCcaAdversary (K := BitString 3) (kLen := 5) hS2).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedKeyWrapIntCtxtGame (Salt := Unit) 1
        (unsaltedKeyWrapIntCtxtAdversary (K := BitString 3) (kLen := 5) hS2)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedKeyWrapCpaRealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := BitString 3) (kLen := 5) hS1))
        (saltedKeyWrapCpaIdealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := BitString 3) (kLen := 5) hS1)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedKeyWrapCcaRealGame (Salt := Unit) 1 1
          (unsaltedKeyWrapCcaAdversary (K := BitString 3) (kLen := 5) hS2))
        (saltedKeyWrapCcaIdealGame (Salt := Unit) 1 1
          (unsaltedKeyWrapCcaAdversary (K := BitString 3) (kLen := 5) hS2)) : ℝ)) ∧
    (∀ {State : Type} (A : SaltedKeyWrapIntCtxtAdversary (BitString 30) (BitString 3) State 5 320),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedKeyWrapIntCtxtGame 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type} (A : SaltedKeyWrapAdversary (BitString 30) (BitString 3) State 5 320),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKeyWrapCcaRealGame 1 1 A)
        (saltedKeyWrapCcaIdealGame 1 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type} (A : SaltedKeyWrapCpaAdversary (BitString 30) (BitString 3) State 5 320),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKeyWrapCpaRealGame 2 A)
        (saltedKeyWrapCpaIdealGame 2 A) : ℝ) < 1 / 4) := by
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := BitString.card
  have hK : Fintype.card (BitString 3) = 8 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
  have h2_20 : (2 : ℝ) ^ 20 = 1024 ^ 2 := by
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by
    rw [show (30 : ℕ) = 10 * 3 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hterm : 2 * Real.log 2 * ((320 : ℝ) + 8) * (((2 + 1) * (0 + 2) : ℕ) : ℝ) /
      ((2 ^ 20 : ℕ) : ℝ) ≤ 2 * 1 * (320 + 8) * 6 / (2 ^ 20 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog2
      (by positivity : (0 : ℝ) ≤ 2 * ((320 : ℝ) + 8) * 6 / (2 ^ 20 : ℝ))
    cast_linarith
  have hcca_num : ((2 ^ 20 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
      0 + 1 / (2 : ℝ) ^ 5 + 2 * 1 * (320 + 8) * 6 / (2 ^ 20 : ℝ) + 1 / 256 < 1 / 4 := by
    norm_num [Nat.cast_pow, h2_20, h2_30]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS2 : 2 * 5 * 2 ^ 5 ≤ 320 := by norm_num
    have hS1 : 5 * 2 ^ 5 ≤ 320 := by norm_num
    refine ⟨hS2, hS1, unsaltedKeyWrapIntCtxtAdversary_isQueryBounded hS2,
      unsaltedKeyWrapCpaAdversary_isQueryBounded hS1,
      unsaltedKeyWrapCcaAdversary_isQueryBounded hS2,
      (by norm_num : (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8)).trans (by
        simpa [hK] using succProbability_unsaltedKeyWrap_intCtxt_ge
          (K := BitString 3) (kLen := 5) (by norm_num) hS2),
      (by norm_num :
        (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8) - 1 / 2 ^ 5).trans (by
          simpa [hK] using advantage_unsaltedKeyWrap_indCpa_ge (K := BitString 3) (kLen := 5) hS1),
      (by norm_num : (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8)).trans (by
        simpa [hK] using advantage_unsaltedKeyWrap_indCca_ge
          (K := BitString 3) (kLen := 5) (by norm_num) hS2)⟩
  · intro State A hA
    have hb := airom_saltedKeyWrap_intCtxt_le_two (qw := 1) (T := 0) (P := 1312) A hA 8
      (by norm_num)
    rw [hSalt, hK, h2pow] at hb
    exact lt_of_le_of_lt hb (by norm_num [Nat.cast_pow, h2_30])
  · intro State A hA
    have hb := airom_saltedKeyWrap_indCca_le (qw := 1) (qu := 1) (T := 0) (P := 2 ^ 20) (slack := 8)
      A hA (by norm_num) (by norm_num)
    rw [hSalt, hK, h2pow] at hb
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero, mul_zero, zero_add] at hb
    have h11 : (((1 + 1 + 1) * (0 + 2) : ℕ) : ℝ) = (((2 + 1) * (0 + 2) : ℕ) : ℝ) := by norm_num
    rw [h11] at hb
    linarith
  · intro State A hA
    have hb := airom_saltedKeyWrap_indCpa_le (qw := 2) (T := 0) (P := 2 ^ 20) (slack := 8)
      A hA (by norm_num) (by norm_num)
    rw [hSalt, hK, h2pow] at hb
    have hq : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (2 * (2 : ℝ) ^ 5) = 1 / (2 : ℝ) ^ 5 := by
      norm_num
    rw [hq] at hb
    simp only [mul_zero, Nat.cast_zero, zero_div, add_zero] at hb
    linarith

/-! ### Non-Vacuity and Boundary Witnesses -/

private example :
    let O : BitFixingOracle (SaltedKeyWrapDomain (BitString 10) (BitString 6) 6) (BitString 6) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => 0 }
    let B1 : SaltedKeyWrapIntCtxtOnline (BitString 10) (BitString 6) Unit 6 := fun _ =>
      ProbOracleComp.query (0, 0, .inl 0) >>= fun _ => pure (.forge ⟨0, 0⟩)
    let B2 : SaltedKeyWrapOnline (BitString 10) (BitString 6) Unit 6 := fun _ =>
      ProbOracleComp.query (0, 0, .inl 0) >>= fun _ => pure (.done true)
    (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp 2) B1) : ℝ) ≤ 1 / 8 ∧
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp 1 1) B2)
      (bfromGame O (saltedKeyWrapCcaIdealExp 1 1) B2) : ℝ) ≤ 1 / 8 :=
  ⟨(bfrom_saltedKeyWrap_intCtxt_le (P := 2) (qw := 2) (T := 1) _ _
      (fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0)).trans
      (by norm_num [BitString.card]),
    (bfrom_saltedKeyWrap_indCca_le (P := 2) (qw := 1) (qu := 1) (T := 1) _ _
      (fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0)).trans
      (by norm_num [BitString.card])⟩

private def witnessIntCtxt1 : SaltedKeyWrapIntCtxtAdversary (BitString 16) (BitString 8) Unit 8 4 :=
  { preprocess := fun _ => 0
    online := fun _ _ => ProbOracleComp.query (0, 0, .inl 0) >>= fun _ => pure (.forge ⟨0, 0⟩) }

private def witnessCca1 : SaltedKeyWrapAdversary (BitString 16) (BitString 8) Unit 8 4 :=
  { preprocess := fun _ => 0
    online := fun _ _ => ProbOracleComp.query (0, 0, .inl 0) >>= fun _ => pure (.done true) }

private example :
    (Game.succProbability (saltedKeyWrapIntCtxtGame 1 witnessIntCtxt1) : ℝ) < 1 / 2 ∧
    (Game.advantage (saltedKeyWrapCcaRealGame 1 1 witnessCca1)
      (saltedKeyWrapCcaIdealGame 1 1 witnessCca1) : ℝ) < 1 / 2 := by
  have h1 : witnessIntCtxt1.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h2 : witnessCca1.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h2p : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
  refine ⟨?_, ?_⟩
  · have hb := airom_saltedKeyWrap_intCtxt_le_two (qw := 1) (T := 1) (P := 48)
      witnessIntCtxt1 h1 4 (by norm_num)
    simp only [BitString.card, h2p] at hb
    exact lt_of_le_of_lt hb (by norm_num)
  · have hb := airom_saltedKeyWrap_indCca_le (qw := 1) (qu := 1) (T := 1) (P := 1024) (slack := 4)
      witnessCca1 h2 (by norm_num) (by norm_num)
    simp only [BitString.card, h2p] at hb
    have hmul := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * 8 * 9 / 1024)
    have hnum : ((1024 : ℕ) : ℝ) / (((2 ^ 16 : ℕ) : ℝ) * ((2 ^ 8 : ℕ) : ℝ)) +
        (((1 + 1 + 1) * 1 : ℕ) : ℝ) / ((2 ^ 8 : ℕ) : ℝ) +
        (1 : ℝ) * ((1 : ℝ) - 1) / (2 * (2 : ℝ) ^ 8) + (1 : ℝ) / (2 : ℝ) ^ 8 +
        2 * 1 * 8 * 9 / 1024 + 1 / 16 < 1 / 2 := by
      norm_num
    cast_linarith

private example :
    let O : BitFixingOracle (SaltedKeyWrapDomain (BitString 4) (BitString 4) 4) (BitString 4) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => 0 }
    (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp (State := Unit) 0)
      (fun _ => pure (.forge ⟨0, 0⟩))) : ℝ) ≤ 1 / 16 ∧
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp (State := Unit) 0 0)
        (fun _ => pure (.done false)))
      (bfromGame O (saltedKeyWrapCcaIdealExp (State := Unit) 0 0)
        (fun _ => pure (.done false))) : ℝ) = 0 :=
  ⟨(bfrom_saltedKeyWrap_intCtxt_le _ _ fun _ => .pure _ 0).trans_eq (by norm_num),
    le_antisymm ((bfrom_saltedKeyWrap_indCca_le _ _ fun _ => .pure _ 0).trans_eq (by simp))
      (NNReal.coe_nonneg _)⟩

private example
    (A1 : ∀ n, SaltedKeyWrapIntCtxtAdversary (BitString n) (BitString n) Unit n (2 ^ n))
    (A2 : ∀ n, SaltedKeyWrapAdversary (BitString n) (BitString n) Unit n (2 ^ n))
    (A3 : ∀ n, SaltedKeyWrapCpaAdversary (BitString n) (BitString n) Unit n (2 ^ n))
    (h1 : ∀ n, (A1 n).IsQueryBounded n)
    (h2 : ∀ n, (A2 n).IsQueryBounded n)
    (h3 : ∀ n, (A3 n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedKeyWrapIntCtxtGame n (A1 n))) ∧
    Negligible (fun n => Game.advantage (saltedKeyWrapCcaRealGame n n (A2 n))
      (saltedKeyWrapCcaIdealGame n n (A2 n))) ∧
    Negligible (fun n => Game.advantage (saltedKeyWrapCpaRealGame n (A3 n))
      (saltedKeyWrapCpaIdealGame n (A3 n))) :=
  ⟨negligible_airom_saltedKeyWrap_intCtxt .id .id (.of_forall fun _ => by simp)
      (.of_forall fun _ => by simp) (.of_forall fun _ => le_rfl) A1 (.of_forall h1),
    negligible_airom_saltedKeyWrap_indCca .id .id .id (.of_forall fun _ => by simp)
      (.of_forall fun _ => by simp) (.of_forall fun _ => le_rfl) A2 (.of_forall h2),
    negligible_airom_saltedKeyWrap_indCpa .id .id (.of_forall fun _ => by simp)
      (.of_forall fun _ => by simp) (.of_forall fun _ => le_rfl) A3 (.of_forall h3)⟩

end Cslib.Crypto.AIROM
