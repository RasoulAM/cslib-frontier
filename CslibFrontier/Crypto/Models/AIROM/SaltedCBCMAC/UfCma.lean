/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# UF-CMA Security of Salted Domain-Separated CBC-MAC in `BF-ROM` and `AI-ROM`

This module reduces adaptive `q`-signing-query UF-CMA unforgeability for salted domain-separated
CBC-MAC (EMAC) to the `(q + 1)`-query PRF bound in
`CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Security`, deriving concrete `BF-ROM` and
`AI-ROM` bounds (including the balanced square-root bound) and the asymptotic `Negligible` lift
via `Cslib.Crypto.Negligible.sqrt`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedCBCMAC_ufCma_le`: concrete `(P, T)`-`BF-ROM` UF-CMA bound
  `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 * 3 * L ^ 2 / 2 ^ m + 1 / 2 ^ m`.
* `Cslib.Crypto.AIROM.airom_saltedCBCMAC_ufCma_le`,
  `Cslib.Crypto.AIROM.airom_saltedCBCMAC_ufCma_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedCBCMAC_ufCma_le_sqrt`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedCBCMAC_ufCma`: concrete and asymptotic `AI-ROM`
  UF-CMA bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section UfCmaBounds

variable {Salt K State : Type} {L m : ℕ}

private abbrev UfToPrfState (State : Type) (L m : ℕ) : Type :=
  (State × List (BoundedMsg L m) × ℕ) ⊕ BitString m

private noncomputable def ufToPrfOnline (q : ℕ) (B : SaltedCBCMACUfOnline Salt K State L m) :
    SaltedCBCMACPrfOnline Salt K (UfToPrfState State L m) L m := fun c =>
  match c.2 with
  | some (.inr t, t') => pure (.inr (decide (t' = t)))
  | none => B (c.1, none) >>= fun
      | .inl (msg, st') =>
        Nat.casesOn q (pure (.inr false)) fun q' => pure (.inl (msg, .inl (st', [msg], q')))
      | .inr (msg, t) => pure (.inl (msg, .inr t))
  | some (.inl (st, log, rem), t_prev) => B (c.1, some (st, t_prev)) >>= fun
      | .inl (msg, st') => match rem with
        | 0 => pure (.inr false)
        | rem' + 1 => pure (.inl (msg, .inl (st', msg :: log, rem')))
      | .inr (msg, t) =>
        if msg ∈ log then pure (.inr false) else pure (.inl (msg, .inr t))

private theorem match_q_succ {α : Type} (q r' : ℕ) (z : α) (f : ℕ → α) (hq : r' + 1 = q) :
    Nat.rec (motive := fun _ => α) z (fun n _ => f n) q = f r' := by
  subst hq
  rfl

private theorem isQueryBounded_ufToPrfOnline {q T : ℕ}
    {B : SaltedCBCMACUfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (ufToPrfOnline q B c).IsQueryBounded T := fun c => by
  rcases c with ⟨salt, _ | ⟨⟨st | t, t_prev⟩⟩⟩
  · dsimp only [ufToPrfOnline]
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inl p => cases q <;> exact .pure _ 0
    | inr _ => exact .pure _ 0
  · dsimp only [ufToPrfOnline]
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inl p =>
      dsimp only
      cases st.2.2 <;> exact .pure _ 0
    | inr p =>
      dsimp only
      split_ifs <;> exact .pure _ 0
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le T)

private theorem lookup_iff_cons_same {α β : Type} [BEq α]
    {log : List α} {logPrf : List (α × β)} {x : α} {t : β}
    (hiff : ∀ a, a ∈ log ↔ ∃ b, logPrf.lookup a = some b)
    (hlk : logPrf.lookup x = some t) :
    ∀ a, a ∈ x :: log ↔ ∃ b, logPrf.lookup a = some b := fun a => by
  simp only [List.mem_cons]
  exact ⟨fun h => h.elim (fun he => he ▸ ⟨t, hlk⟩) (hiff a).mp, fun h => Or.inr ((hiff a).mpr h)⟩

private theorem lookup_iff_cons_fresh {α β : Type} [BEq α] [LawfulBEq α]
    {log : List α} {logPrf : List (α × β)} {x : α} {t : β}
    (hiff : ∀ a, a ∈ log ↔ ∃ b, logPrf.lookup a = some b) :
    ∀ a, a ∈ x :: log ↔ ∃ b, ((x, t) :: logPrf).lookup a = some b := fun a => by
  simp only [List.mem_cons, List.lookup_cons]
  cases he : (a == x) with
  | true => simp [eq_of_beq he]
  | false => simp [ne_of_beq_false he, hiff a]

private theorem uf_real_inr (a : Salt) {k : K} (q : ℕ)
    (B : SaltedCBCMACUfOnline Salt K State L m) (r : ℕ)
    {H : SaltedCBCMACDomain Salt K m → BitString m}
    {log : List (BoundedMsg L m)} {logPrf : List (BoundedMsg L m × BitString m)}
    (p : BoundedMsg L m × BitString m)
    (hiff : ∀ msg, msg ∈ log ↔ ∃ t, logPrf.lookup msg = some t)
    (next : (BoundedMsg L m × UfToPrfState State L m) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool)
    (hinl : ∀ msg st', logPrf.lookup msg = none →
      next (.inl (msg, st')) = saltedCBCMACQuery a k msg.val >>= fun t =>
        saltedCBCMACPrfRealLoop a k (ufToPrfOnline q B) r ((msg, t) :: logPrf) (some (st', t)))
    (hinr : ∀ b, next (.inr b) = pure b) :
    Pr[(saltedCBCMACQuery a k p.1.val >>= fun t' =>
      pure (decide (p.1 ∉ log ∧ t' = p.2))).run fun x => pure (H x)] =
    Pr[((if p.1 ∈ log then pure (.inr false) else pure (.inl (p.1, .inr p.2))) >>=
      next).run fun x => pure (H x)] := by
  by_cases hmem : p.1 ∈ log
  · simp [hmem, hinr, saltedCBCMACQuery_run]
  · simp only [hmem, ↓reduceIte, not_false_eq_true, true_and, pure_bind]
    cases hlk : logPrf.lookup p.1 with
    | some t => exact absurd ((hiff p.1).mpr ⟨t, hlk⟩) hmem
    | none =>
      rw [hinl p.1 (.inr p.2) hlk]
      simp only [run_bind, saltedCBCMACQuery_run, pure_bind]
      cases r <;> simp [saltedCBCMACPrfRealLoop, ufToPrfOnline]

private theorem ufCmaLoop_eq_prfRealLoop (a : Salt) (k : K) (q : ℕ)
    (B : SaltedCBCMACUfOnline Salt K State L m)
    (H : SaltedCBCMACDomain Salt K m → BitString m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m)) (logPrf : List (BoundedMsg L m × BitString m))
      (st : Option (State × BitString m)),
      (∀ msg, msg ∈ log ↔ ∃ t, logPrf.lookup msg = some t) →
      (∀ p ∈ logPrf, p.2 = saltedCBCMACKeyed a k H p.1.val) →
      (st = none → log = [] ∧ r = q) →
      Pr[(saltedCBCMACUfCmaLoop a k B r log st).run fun x => pure (H x)] =
        Pr[(saltedCBCMACPrfRealLoop a k (ufToPrfOnline q B) (r + 1) logPrf
          (st.map fun p => (.inl (p.1, log, r), p.2))).run fun x => pure (H x)]
  | 0, log, logPrf, st, hiff, _, hnone => by
    cases st with
    | none =>
      rcases hnone rfl with ⟨rfl, hq0⟩
      rw [saltedCBCMACUfCmaLoop, saltedCBCMACPrfRealLoop]
      simp only [Option.map_none, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_eq (B (a, none)) _ _ (fun x => pure (H x)) fun
        | .inl _ => by simp [← hq0]
        | .inr p => uf_real_inr a q B 0 p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl
    | some pair =>
      rw [saltedCBCMACUfCmaLoop, saltedCBCMACPrfRealLoop]
      simp only [Option.map_some, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_eq (B (a, some pair)) _ _ (fun x => pure (H x)) fun
        | .inl _ => by simp [pure_bind]
        | .inr p => uf_real_inr a q B 0 p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl
  | r' + 1, log, logPrf, st, hiff, hval, hnone => by
    have hinl (p : BoundedMsg L m × State) :
        Pr[(saltedCBCMACQuery a k p.1.val >>= fun t =>
          saltedCBCMACUfCmaLoop a k B r' (p.1 :: log) (some (p.2, t))).run fun x => pure (H x)] =
        Pr[(match logPrf.lookup p.1 with
          | some t => saltedCBCMACPrfRealLoop a k (ufToPrfOnline q B) (r' + 1) logPrf
              (some (.inl (p.2, p.1 :: log, r'), t))
          | none => saltedCBCMACQuery a k p.1.val >>= fun t =>
            saltedCBCMACPrfRealLoop a k (ufToPrfOnline q B) (r' + 1) ((p.1, t) :: logPrf)
              (some (.inl (p.2, p.1 :: log, r'), t))).run fun x => pure (H x)] := by
      cases hlk : logPrf.lookup p.1 with
      | some t =>
        simp only [run_bind, saltedCBCMACQuery_run, pure_bind,
          ← hval _ (List.mem_of_lookup_eq_some hlk)]
        exact ufCmaLoop_eq_prfRealLoop a k q B H r' (p.1 :: log) logPrf (some (p.2, t))
          (lookup_iff_cons_same hiff hlk) hval (by simp)
      | none =>
        simp only [run_bind, saltedCBCMACQuery_run, pure_bind]
        exact ufCmaLoop_eq_prfRealLoop a k q B H r' (p.1 :: log)
          ((p.1, saltedCBCMACKeyed a k H p.1.val) :: logPrf)
          (some (p.2, saltedCBCMACKeyed a k H p.1.val)) (lookup_iff_cons_fresh hiff)
          (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ rfl) (hval x)) (by simp)
    cases st with
    | none =>
      rcases hnone rfl with ⟨rfl, hq⟩
      rw [saltedCBCMACUfCmaLoop, saltedCBCMACPrfRealLoop]
      simp only [Option.map_none, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_eq (B (a, none)) _ _ (fun x => pure (H x)) fun
        | .inl p => by
          dsimp only
          rw [match_q_succ q r' _ _ hq, pure_bind]
          exact hinl p
        | .inr p => uf_real_inr a q B (r' + 1) p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl
    | some pair =>
      rw [saltedCBCMACUfCmaLoop, saltedCBCMACPrfRealLoop]
      simp only [Option.map_some, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_eq (B (a, some pair)) _ _ (fun x => pure (H x)) fun
        | .inl p => by
          dsimp only
          rw [pure_bind]
          exact hinl p
        | .inr p => uf_real_inr a q B (r' + 1) p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl

private theorem uf_ideal_inr (a : Salt) (q : ℕ)
    (B : SaltedCBCMACUfOnline Salt K State L m) (r : ℕ)
    {H : SaltedCBCMACDomain Salt K m → BitString m}
    {log : List (BoundedMsg L m)} {logPrf : List (BoundedMsg L m × BitString m)}
    (p : BoundedMsg L m × BitString m)
    (hiff : ∀ msg, msg ∈ log ↔ ∃ t, logPrf.lookup msg = some t)
    (next : (BoundedMsg L m × UfToPrfState State L m) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool)
    (hinl : ∀ msg st', logPrf.lookup msg = none →
      next (.inl (msg, st')) = ProbOracleComp.sample ($ᵗ BitString m) >>= fun t =>
        saltedCBCMACPrfIdealLoop a (ufToPrfOnline q B) r ((msg, t) :: logPrf) (some (st', t)))
    (hinr : ∀ b, next (.inr b) = pure b) :
    Pr[((if p.1 ∈ log then pure (.inr false) else pure (.inl (p.1, .inr p.2))) >>=
      next).run fun x => pure (H x)] ≤ 1 / (2 ^ m : ℝ) := by
  by_cases hmem : p.1 ∈ log
  · simp [hmem, hinr]
  · simp only [hmem, ↓reduceIte, pure_bind]
    cases hlk : logPrf.lookup p.1 with
    | some t => exact absurd ((hiff p.1).mpr ⟨t, hlk⟩) hmem
    | none =>
      rw [hinl p.1 (.inr p.2) hlk]
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        show (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) by simp [BitString]]
      cases r <;> simp [saltedCBCMACPrfIdealLoop, ufToPrfOnline, apply_ite ENNReal.toReal, one_div]

private theorem ufCma_ideal_le (a : Salt) (q : ℕ)
    (B : SaltedCBCMACUfOnline Salt K State L m)
    (H : SaltedCBCMACDomain Salt K m → BitString m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m)) (logPrf : List (BoundedMsg L m × BitString m))
      (st : Option (State × BitString m)),
      (∀ msg, msg ∈ log ↔ ∃ t, logPrf.lookup msg = some t) →
      (st = none → log = [] ∧ r = q) →
      Pr[(saltedCBCMACPrfIdealLoop a (ufToPrfOnline q B) (r + 1) logPrf
        (st.map fun p => (.inl (p.1, log, r), p.2))).run fun x => pure (H x)] ≤
        1 / (2 ^ m : ℝ)
  | 0, log, logPrf, st, hiff, hnone => by
    cases st with
    | none =>
      rcases hnone rfl with ⟨rfl, hq0⟩
      rw [saltedCBCMACPrfIdealLoop]
      simp only [Option.map_none, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_le (B (a, none)) _ (fun x => pure (H x)) fun
        | .inl _ => by simp [← hq0]
        | .inr p => uf_ideal_inr a q B 0 p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl
    | some pair =>
      rw [saltedCBCMACPrfIdealLoop]
      simp only [Option.map_some, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_le (B (a, some pair)) _ (fun x => pure (H x)) fun
        | .inl _ => by simp [pure_bind]
        | .inr p => uf_ideal_inr a q B 0 p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl
  | r' + 1, log, logPrf, st, hiff, hnone => by
    have hinl (p : BoundedMsg L m × State) :
        Pr[(match logPrf.lookup p.1 with
          | some t => saltedCBCMACPrfIdealLoop a (ufToPrfOnline q B) (r' + 1) logPrf
              (some (.inl (p.2, p.1 :: log, r'), t))
          | none => ProbOracleComp.sample ($ᵗ BitString m) >>= fun t =>
            saltedCBCMACPrfIdealLoop a (ufToPrfOnline q B) (r' + 1) ((p.1, t) :: logPrf)
              (some (.inl (p.2, p.1 :: log, r'), t))).run fun x => pure (H x)] ≤
          1 / (2 ^ m : ℝ) := by
      cases hlk : logPrf.lookup p.1 with
      | some t =>
        exact ufCma_ideal_le a q B H r' (p.1 :: log) logPrf (some (p.2, t))
          (lookup_iff_cons_same hiff hlk) (by simp)
      | none =>
        simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
        refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ =>
          ufCma_ideal_le a q B H r' (p.1 :: log) ((p.1, t) :: logPrf) (some (p.2, t))
            (lookup_iff_cons_fresh hiff) (by simp)) (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ (by positivity)]
    cases st with
    | none =>
      rcases hnone rfl with ⟨rfl, hq⟩
      rw [saltedCBCMACPrfIdealLoop]
      simp only [Option.map_none, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_le (B (a, none)) _ (fun x => pure (H x)) fun
        | .inl p => by
          dsimp only
          rw [match_q_succ q r' _ _ hq, pure_bind]
          exact hinl p
        | .inr p => uf_ideal_inr a q B (r' + 1) p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl
    | some pair =>
      rw [saltedCBCMACPrfIdealLoop]
      simp only [Option.map_some, ufToPrfOnline, bind_assoc]
      exact prob_run_bind_le (B (a, some pair)) _ (fun x => pure (H x)) fun
        | .inl p => by
          rw [pure_bind]
          exact hinl p
        | .inr p => uf_ideal_inr a q B (r' + 1) p hiff _ (fun _ _ h => by simp [h]) fun _ => rfl

/-- **BF-ROM Salted CBC-MAC UF-CMA Bound.** Deduced from `bfrom_saltedCBCMAC_prf_le` by reducing
a `q`-signing-query forgery adversary to a `(q + 1)`-query PRF distinguisher. -/
public theorem bfrom_saltedCBCMAC_ufCma_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {P q T : ℕ} (O : BitFixingOracle (SaltedCBCMACDomain Salt K m) (BitString m) P)
    (B : SaltedCBCMACUfOnline Salt K State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedCBCMACUfCmaExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1).choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) +
        1 / (2 ^ m : ℝ) := by
  let : Fintype (SaltedCBCMACDomain Salt K m → BitString m) := Pi.instFintype
  have hreal : (Game.succProbability (bfromGame O (saltedCBCMACUfCmaExp q) B) : ℝ) =
      (Game.succProbability (bfromGame O (saltedCBCMACPrfRealExp (q + 1)) (ufToPrfOnline q B)) :
        ℝ) := by
    rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, bfromGame,
      evalAgainstOracle, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => congrArg _ ?_
    simp only [saltedCBCMACUfCmaExp, saltedCBCMACPrfRealExp, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun a _ =>
      congrArg (· / _) (Finset.sum_congr rfl fun k _ => ?_))
    exact ufCmaLoop_eq_prfRealLoop a k q B H q [] [] none (by simp) (by simp) (by simp)
  have hideal : (Game.succProbability (bfromGame O (saltedCBCMACPrfIdealExp (q + 1))
      (ufToPrfOnline q B)) : ℝ) ≤ 1 / (2 ^ m : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    simp only [saltedCBCMACPrfIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
      ufCma_ideal_le a q B H q [] [] none (by simp) (by simp)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := Salt))]
  have hprf := bfrom_saltedCBCMAC_prf_le (q := q + 1) O (ufToPrfOnline q B)
    (isQueryBounded_ufToPrfOnline hB)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hprf
  have hdiff := (le_abs_self _).trans hprf
  rw [show q + 1 + 1 = q + 2 by omega] at hdiff
  change (Game.succProbability (bfromGame O (saltedCBCMACPrfRealExp (q + 1)) (ufToPrfOnline q B))
      : ℝ) -
    (Game.succProbability (bfromGame O (saltedCBCMACPrfIdealExp (q + 1)) (ufToPrfOnline q B))
      : ℝ) ≤ _ at hdiff
  linarith

/-- **AI-ROM Salted CBC-MAC UF-CMA Bound (general `(P, slack)` form).** -/
public theorem airom_saltedCBCMAC_ufCma_le
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {S q T P : ℕ} (A : SaltedCBCMACUfAdversary Salt K State L m S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℕ := (q + 1) * (T + L + 1)
    (Game.succProbability (saltedCBCMACUfCmaGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (((q + 1).choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) +
            1 / (2 ^ m : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_search_of_le (saltedCBCMACUfCmaExp q)
    (fun _ hB => isQueryBounded_saltedCBCMACUfCmaExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedCBCMAC_ufCma_le O (A.online σ) (hA.online_bounded σ)
  simpa only [saltedCBCMACUfCmaGame] using h

/-- **AI-ROM Salted CBC-MAC UF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + L + 1) <= P`.** -/
public theorem airom_saltedCBCMAC_ufCma_le_two
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {S q T P : ℕ} (A : SaltedCBCMACUfAdversary Salt K State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedCBCMACUfCmaGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (((q + 1).choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) +
            1 / (2 ^ m : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + L + 1) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hexp_le :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ)) ≤
        2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
      _ = 2 := Real.exp_log two_pos
  exact (airom_saltedCBCMAC_ufCma_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

/-- **Balanced Square-Root `AI-ROM` Salted CBC-MAC UF-CMA Bound.** -/
public theorem airom_saltedCBCMAC_ufCma_le_sqrt
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {S q T : ℕ} (A : SaltedCBCMACUfAdversary Salt K State L m S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℕ := (q + 1) * (T + L + 1)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.succProbability (saltedCBCMACUfCmaGame q A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * (T_exp : ℝ) / SK) + 1 / SK +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (((q + 1).choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) +
            1 / (2 ^ m : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  have h := airom_sqrt_of_two_mul_le
    (adv := (Game.succProbability (saltedCBCMACUfCmaGame q A) : ℝ))
    (SK := SK)
    (num := ((S : ℝ) + slack) * (T_exp : ℝ))
    (rest := (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (((q + 1).choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) + 1 / (2 ^ m : ℝ))
    (slack := slack) (by positivity) (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) (by positivity)
    fun P _ hnum_le => by
      have h2 := airom_saltedCBCMAC_ufCma_le_two (P := P) A hA hslack hnum_le
      linarith
  linarith [h]

private theorem ufCma_negl_step {Salt K State : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Nonempty K] {S q T L m n : ℕ}
    (hSKn : (S + n + 1) * 2 ^ n ≤ Fintype.card Salt * Fintype.card K)
    (hKn : 2 ^ n ≤ Fintype.card K) (hmn : n ≤ m)
    (A : SaltedCBCMACUfAdversary Salt K State L m S) (hA : A.IsQueryBounded T) :
    let Texp := (q + 1) * (T + L + 1)
    let poly : ℕ := 2 * (1 + (q + 2) * T + (q + 1).choose 2 * (3 * L ^ 2) + 1)
    let rad : ℝ≥0 := (Texp : ℝ≥0) / (2 : ℝ≥0) ^ n
    (Game.succProbability (saltedCBCMACUfCmaGame q A) : ℝ) ≤
      ((2 * NNReal.sqrt rad + ((poly : ℝ≥0) / (2 : ℝ≥0) ^ n +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹) : ℝ≥0) : ℝ) := by
  intro Texp poly rad
  have hb := airom_saltedCBCMAC_ufCma_le_sqrt (q := q) A hA
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
  dsimp only at hb
  have hSK' : ((S + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    rw [add_assoc] at hSKn
    exact_mod_cast hSKn
  have hSK2 : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ ((S + (n + 1) : ℕ) : ℝ) by
        exact_mod_cast (by omega : 1 ≤ S + (n + 1)),
      show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have hK' : (2 : ℝ) ^ n ≤ (Fintype.card K : ℝ) := by exact_mod_cast hKn
  have hm' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hmn
  have hrad_le : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤ (rad : ℝ) := by
    dsimp only [rad]
    push_cast at hSK' ⊢
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (Texp : ℝ) by positivity]
  have hsq : Real.sqrt (rad : ℝ) = (NNReal.sqrt rad : ℝ) :=
    (Real.sqrt_eq_iff_eq_sq (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mpr
      (by exact_mod_cast (NNReal.sq_sqrt rad).symm)
  have ht_sq : Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) ≤ (NNReal.sqrt rad : ℝ) := by
    rw [← hsq]
    exact Real.sqrt_le_sqrt hrad_le
  have ht1 : 1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht2 : (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  have ht3 : (((q + 1).choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) ≤
      (((q + 1).choose 2 * (3 * L ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    gcongr
  have ht4 : 1 / (2 ^ m : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  rw [show (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]] at hb
  have hsum : 2 * (1 / (2 : ℝ) ^ n + (((q + 2) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      (((q + 1).choose 2 * (3 * L ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) =
      (poly : ℝ) / (2 : ℝ) ^ n := by
    dsimp only [poly]
    push_cast
    ring
  change _ ≤ 2 * (NNReal.sqrt rad : ℝ) + ((poly : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹)
  dsimp only [Texp] at ht_sq
  linarith [hb, ht_sq, ht1, ht2, ht3, ht4, hsum]

/-- **Asymptotic `AI-ROM` Salted CBC-MAC UF-CMA Security.** Uses the balanced square-root bound
and `Cslib.Crypto.Negligible.sqrt` directly. -/
public theorem negligible_airom_saltedCBCMAC_ufCma
    {Salt K State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {S q T L m : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, SaltedCBCMACUfAdversary (Salt n) (K n) (State n) (L n) (m n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedCBCMACUfCmaGame (q n) (A n))) := by
  let Texp : ℕ → ℕ := fun n => (q n + 1) * (T n + L n + 1)
  have hTexp : PolynomiallyBounded Texp :=
    (hq.add (.const 1)).mul ((hT.add hL).add (.const 1))
  let poly : ℕ → ℕ := fun n =>
    2 * (1 + (q n + 2) * T n + (q n + 1).choose 2 * (3 * (L n) ^ 2) + 1)
  have hpoly : PolynomiallyBounded poly :=
    ((PolynomiallyBounded.const 2).mul
      ((((PolynomiallyBounded.const 1).add ((hq.add (.const 2)).mul hT)).add
        (((hq.add (.const 1)).pow 2).mul ((PolynomiallyBounded.const 3).mul (hL.pow 2)))).add
        (.const 1))).mono (Filter.Eventually.of_forall fun n => by
          dsimp only [poly]
          have hc : (q n + 1).choose 2 ≤ (q n + 1) ^ 2 :=
            (by omega : (q n + 1).choose 2 ≤ 2 * (q n + 1).choose 2).trans
              (Cslib.ForMathlib.Nat.two_mul_choose_two_le (q n + 1))
          gcongr)
  let rad : ℕ → ℝ≥0 := fun n => (Texp n : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hrad_neg : Negligible rad := by negligible
  have hsqrt_neg : Negligible (fun n => 2 * NNReal.sqrt (rad n)) :=
    (Negligible.sqrt hrad_neg).polynomiallyBounded_mul (.const 2)
  have htail_neg : Negligible (fun n =>
      (poly n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by negligible
  exact negligible_of_eventually_le (hsqrt_neg.add htail_neg) (by
    filter_upwards [hSK, hK, hm] with n hSKn hKn hmn
    rw [← NNReal.coe_le_coe]
    exact ufCma_negl_step (q := q n) hSKn hKn hmn (A n) (hA n))

end UfCmaBounds

end Cslib.Crypto.AIROM
