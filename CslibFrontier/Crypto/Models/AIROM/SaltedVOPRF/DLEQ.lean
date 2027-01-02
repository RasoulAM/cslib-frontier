/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic Soundness of the Salted DLEQ Proof in `BF-ROM` and `AI-ROM`

This module proves that a malicious VOPRF server cannot produce a verifying salted Chaum-Pedersen
DLEQ proof for a false statement `(pk, M, Z)` (in particular for `Z != k * M` when `pk = k * g`,
see `not_dleqRel_smul_iff`):

* `bfrom_dleqSound_le`: every `T`-query prover against a `P`-bit-fixing oracle succeeds with
  probability at most `P / |Salt| + (T + 1) / |F|`. A fixed point can only help on a salt it
  covers (probability `<= P / |Salt|` over the uniform salt); on an unfixed salt slice every
  random-oracle answer is fresh, and by DLEQ special soundness (`dleq_challenge_unique`) each
  queried point has at most one valid challenge, which a fresh uniform answer hits with
  probability `1 / |F|` (`T` adversary queries plus the final verification query).
* `airom_dleqSound_le` (for `1 <= P`, `0 < slack`) and `airom_dleqSound_le_two` (in the regime
  `(S + slack) * (T + 1) <= P`): `(S, T)`-`AI-ROM` bounds via bit-fixing presampling.
* `airom_dleqSound_le_of_zero_advice`: the junk-free pure random-oracle bound `(T + 1) / |F|` for
  `S = 0`.
* `negligible_dleqSound`: negligible soundness error whenever `T` is polynomially bounded and
  both `S / |Salt|` and `1 / |F|` are negligible.

All concrete bounds hold at every boundary `P = 0`, `T = 0`, and `|Salt| = 1`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_dleqSound_le`, `Cslib.Crypto.AIROM.airom_dleqSound_le`,
  `Cslib.Crypto.AIROM.airom_dleqSound_le_two`,
  `Cslib.Crypto.AIROM.airom_dleqSound_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.negligible_dleqSound`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Fresh-Hit Bound for a Final Verification Query -/

private theorem prob_run_pure_le {D R : Type} (b : Bool) (p : Prop) [Decidable p]
    (hb : b = true → p) (H : D → R) :
    Pr[(pure b : ProbOracleComp (fun _ : D => R) Bool).run fun x => pure (H x)] ≤
      Pr[(if p then pure true else pure false :
        ProbOracleComp (fun _ : D => R) Bool).run fun x => pure (H x)] := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    cases b with
    | false => simp
    | true => simp
  · have hf : b = false := Bool.eq_false_iff.mpr fun h => hp (hb h)
    simp [hp, hf]

section FinalHit

variable {D R α : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

private theorem cylinderAcc_query_mono (μ : PMF (D → R)) (J : Finset D) (z : D → R) (q : D)
    {k₁ k₂ : R → ProbOracleComp (fun _ : D => R) Bool}
    (hk : ∀ (r : R) (H : D → R),
      Pr[(k₁ r).run fun x => pure (H x)] ≤ Pr[(k₂ r).run fun x => pure (H x)]) :
    cylinderAcc μ J z (OracleComp.query (Sum.inr q) >>= k₁) ≤
      cylinderAcc μ J z (OracleComp.query (Sum.inr q) >>= k₂) := by
  refine Finset.sum_le_sum fun H _ => ?_
  split_ifs
  · rw [prob_run_query_inr, prob_run_query_inr]
    exact mul_le_mul_of_nonneg_left (hk _ H) ENNReal.toReal_nonneg
  · exact le_rfl

/-- Final verification query at a single point `q`: accepting only on the (at most one) hitting
reply, it has acceptance mass at most `(1 / |R|) / |R| ^ |J|` on every hit-free cylinder `J`. -/
private theorem cylinderAcc_check_le [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (q : D)
    (hit : R → Prop) (huniq : ∀ r₁ r₂, hit r₁ → hit r₂ → r₁ = r₂)
    (hfix : q ∈ O.fixed → ∀ r, ¬ hit r) (acc : R → Bool) (hacc : ∀ r, acc r = true → hit r)
    {J : Finset D} (hJI : Disjoint J O.fixed) (z : D → R) (hz : q ∈ J → ¬ hit (z q)) :
    cylinderAcc O.toPMF J z ((OracleComp.query (Sum.inr q) : ProbOracleComp (fun _ : D => R) R) >>=
        fun r => pure (acc r)) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  classical
  have hfalse (r : R) (hr : ¬ hit r) : acc r = false :=
    Bool.eq_false_iff.mpr fun h => hr (hacc r h)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z
      (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI, hfalse _ (hfix hqI _),
      cylinderAcc_pure_false]
    positivity
  · by_cases hqJ : q ∈ J
    · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ, hfalse _ (hz hqJ), cylinderAcc_pure_false]
      positivity
    · refine (cylinderAcc_query_mono _ J z _ fun r H =>
        prob_run_pure_le (acc r) (hit r) (hacc r) H).trans
        ((cylinderAcc_query_inr_hit_le O (n := 0) hJI hqI hqJ hit huniq (fun _ => pure false)
          fun r _ => by simp [cylinderAcc_pure_false]).trans_eq ?_)
      norm_num

/-- Fresh-hit bound: if a `n`-query program `p` is followed by one verification query at `pt out`
accepting only on a reply `r` with `hit (pt out) r`, where every point has at most one hitting
reply and fixed points never hit, then on every hit-free cylinder `J` disjoint from the fixed set
the acceptance mass is at most `((n + 1) / |R|) / |R| ^ |J|`. -/
private theorem cylinderAcc_finalHit_le [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P)
    (hit : D → R → Prop) (huniq : ∀ d r₁ r₂, hit d r₁ → hit d r₂ → r₁ = r₂)
    (hfix : ∀ d ∈ O.fixed, ∀ r, ¬ hit d r)
    (pt : α → D) (acc : α → R → Bool) (hacc : ∀ out r, acc out r = true → hit (pt out) r)
    {p : ProbOracleComp (fun _ : D => R) α} {n : ℕ} (hp : p.IsQueryBounded n) :
    ∀ J, Disjoint J O.fixed → ∀ z, (∀ d ∈ J, ¬ hit d (z d)) →
      cylinderAcc O.toPMF J z (p >>= fun out =>
          (OracleComp.query (Sum.inr (pt out)) : ProbOracleComp (fun _ : D => R) R) >>= fun r =>
            pure (acc out r)) ≤
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  induction hp with
  | pure out n =>
    intro J hJI z hz
    rw [pure_bind]
    refine (cylinderAcc_check_le O (pt out) (hit (pt out)) (huniq _) (hfix _) (acc out) (hacc out)
      hJI z (hz _)).trans ?_
    gcongr
    exact_mod_cast Nat.le_add_left 1 n
  | liftBind q cont n _ ih =>
    intro J hJI z hz
    rw [bind_assoc]
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      exact cylinderAcc_query_inl_le O.toPMF J z m _ fun c => ih c J hJI z hz
    | inr d =>
      simp only [Sum.elim_inr]
      have hmono : (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
          (1 / (Fintype.card R : ℝ) ^ J.card) ≤
          (((n + 1 + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
        gcongr
        omega
      by_cases hqI : d ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih _ J hJI z hz).trans hmono
      · by_cases hqJ : d ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih _ J hJI z hz).trans hmono
        · refine (cylinderAcc_query_mono _ J z d fun r H => ?_).trans
            (cylinderAcc_query_inr_hit_le O hJI hqI hqJ (hit d) (huniq d)
              (fun r => cont r >>= fun out =>
                (OracleComp.query (Sum.inr (pt out)) : ProbOracleComp (fun _ : D => R) R) >>=
                  fun r' => pure (acc out r')) fun r hr => ?_)
          · by_cases hr : hit d r
            · simp only [hr, ↓reduceIte]
              exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_of_eq (by simp))
            · simp [hr]
          · rw [← Finset.card_insert_of_notMem hqJ]
            refine ih r (insert d J) (Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩)
              (Function.update z d r) fun u hu => ?_
            rcases Finset.mem_insert.mp hu with rfl | huJ
            · simpa [Function.update_self] using hr
            · simpa [Function.update_of_ne (ne_of_mem_of_not_mem huJ hqJ)] using hz u huJ

end FinalHit

/-! ### Concrete `BF-ROM` DLEQ Soundness -/

section DLEQBFROM

variable {Salt F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Valid-challenge predicate at salt `a`: the point lies on the salt-`a` slice, its statement is
false, and `r` admits a valid response for its commitments. -/
private def dleqHit (g : G) (a : Salt) : DleqDomain Salt G → F → Prop
  | (a', pk, M, Z, t₁, t₂), r =>
    a' = a ∧ ¬ DleqRel F g pk M Z ∧ ∃ s : F, t₁ = s • g + r • pk ∧ t₂ = s • M + r • Z

private theorem dleqHit_unique (g : G) (a : Salt) :
    ∀ (d : DleqDomain Salt G) (r₁ r₂ : F), dleqHit g a d r₁ → dleqHit g a d r₂ → r₁ = r₂
  | (_, _, _, _, _, _), _, _, ⟨_, hL, _, h₁, h₂⟩, ⟨_, _, _, h₁', h₂'⟩ =>
    dleq_challenge_unique hL h₁ h₂ h₁' h₂'

/-- Verification point of a forgery. -/
private def dleqPt (g : G) (a : Salt) : DleqForgery F G → DleqDomain Salt G
  | ⟨pk, M, Z, c, s⟩ => dleqPoint g a pk M Z c s

variable [Fintype F] [DecidableEq F] [DecidableEq G]

/-- Acceptance of a forgery given the verification reply `r`. -/
private def dleqAcc (g : G) : DleqForgery F G → F → Bool
  | ⟨pk, M, Z, c, _⟩, r => decide (¬ DleqRel F g pk M Z ∧ r = c)

private theorem dleqAcc_hit (g : G) (a : Salt) :
    ∀ (out : DleqForgery F G) (r : F), dleqAcc g out r = true → dleqHit g a (dleqPt g a out) r
  | ⟨_, _, _, _, s⟩, _, h => by
    simp only [dleqAcc, decide_eq_true_eq] at h
    obtain ⟨hL, rfl⟩ := h
    exact ⟨rfl, hL, s, rfl, rfl⟩

variable [Fintype Salt] [DecidableEq Salt] [Fintype G]

private theorem prob_dleqSalt_le {P T : ℕ} (O : BitFixingOracle (DleqDomain Salt G) F P) (g : G)
    {B : Salt → ProbOracleComp (fun _ : DleqDomain Salt G => F) (DleqForgery F G)}
    (hB : ∀ a, (B a).IsQueryBounded T) (a : Salt) (hfree : ∀ d ∈ O.fixed, d.1 ≠ a) :
    Pr[evalAgainstOracle O.toPMF (B a >>= dleqCheck g a)] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have hcheck : dleqCheck (Salt := Salt) g a = fun out =>
      (OracleComp.query (Sum.inr (dleqPt g a out)) :
        ProbOracleComp (fun _ : DleqDomain Salt G => F) F) >>= fun r => pure (dleqAcc g out r) :=
    funext fun ⟨_, _, _, _, _⟩ => rfl
  have h := cylinderAcc_finalHit_le O (dleqHit g a) (dleqHit_unique g a)
    (fun ⟨_, _, _, _, _, _⟩ hd _ hh => hfree _ hd hh.1) (dleqPt g a) (dleqAcc g)
    (dleqAcc_hit g a) (hB a) ∅ (Finset.disjoint_empty_left _) (fun _ => 0) (by simp)
  rw [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] at h
  rwa [hcheck]

variable [Nonempty Salt]

/-- **BF-ROM DLEQ Soundness.** Every `T`-query malicious prover against a `P`-bit-fixing oracle
outputs a verifying salted DLEQ proof for a false statement with probability at most
`P / |Salt| + (T + 1) / |F|`. -/
public theorem bfrom_dleqSound_le {P T : ℕ} (O : BitFixingOracle (DleqDomain Salt G) F P) (g : G)
    {B : Salt → ProbOracleComp (fun _ : DleqDomain Salt G => F) (DleqForgery F G)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (dleqSoundExperiment g) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let bad : Finset Salt := O.fixed.image Prod.fst
  let f : Salt → ℝ := fun a => Pr[evalAgainstOracle O.toPMF (B a >>= dleqCheck g a)]
  have havg : (Game.succProbability (bfromGame O (dleqSoundExperiment g) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, f a := by
    simp only [f, Game.coe_succProbability, bfromGame, evalAgainstOracle, dleqSoundExperiment,
      Probability.PMF.bind_apply_toReal, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring_nf)
  have hpt (a : Salt) : f a ≤ (if a ∈ bad then 1 else 0) +
      ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    by_cases ha : a ∈ bad
    · simpa [ha] using (Probability.PMF.toReal_apply_le_one _ _).trans
        (le_add_of_nonneg_right (by positivity))
    · simpa [ha] using prob_dleqSalt_le O g hB a fun d hd hda =>
        ha (Finset.mem_image.mpr ⟨d, hd, hda⟩)
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
  have hbad : (bad.card : ℝ) ≤ P := by exact_mod_cast Finset.card_image_le.trans O.card_le
  rw [havg]
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a, f a
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ((bad.card : ℝ) +
          (Fintype.card Salt : ℝ) * (((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ => hpt a).trans_eq ?_)
          (by positivity)
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hSalt.ne', one_mul, inv_mul_eq_div]
        gcongr

end DLEQBFROM

/-! ### Concrete `AI-ROM` DLEQ Soundness -/

section DLEQAIROM

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- **AI-ROM DLEQ Soundness.** For every `(S, T)`-`AI-ROM` malicious prover, every `1 <= P`, and
every `0 < slack`, the soundness error is at most
`exp (log 2 * (S + slack) * (T + 1) / P) * (P / |Salt| + (T + 1) / |F|) + 2 ^ (-slack)`. -/
public theorem airom_dleqSound_le {S T P : ℕ} (g : G)
    (A : AIROMAdversary (DleqDomain Salt G) F S Salt (DleqForgery F G))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (dleqSoundGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (dleqSoundExperiment g)
    (fun _ hB => isQueryBounded_dleqSoundExperiment g hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using bfrom_dleqSound_le O g (hA.online_bounded σ)

/-- **AI-ROM DLEQ Soundness (factor-`2` regime).** Whenever `(S + slack) * (T + 1) <= P`, the
soundness error is at most `2 * (P / |Salt| + (T + 1) / |F|) + 2 ^ (-slack)`. -/
public theorem airom_dleqSound_le_two {S T P : ℕ} (g : G)
    (A : AIROMAdversary (DleqDomain Salt G) F S Salt (DleqForgery F G))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (dleqSoundGame g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  AdaptivePRF.airom_search_le_two_of_le (by exact_mod_cast Game.succProbability_le_one _)
    (by positivity) (Nat.succ_pos T) hregime fun hP hslack => airom_dleqSound_le g A hA hP hslack

/-- **Pure random-oracle DLEQ Soundness (`S = 0`).** Without advice, every `T`-query malicious
prover has soundness error at most `(T + 1) / |F|`, independently of the salt space. -/
public theorem airom_dleqSound_le_of_zero_advice {S T : ℕ} (hS : S = 0) (g : G)
    (A : AIROMAdversary (DleqDomain Salt G) F S Salt (DleqForgery F G))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (dleqSoundGame g A) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  subst hS
  have h := bfrom_dleqSound_le (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle (DleqDomain Salt G) F 0)
    g (hA.online_bounded fun _ => false)
  rw [dleqSoundGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) (fun _ => false)]
  simpa using h

end DLEQAIROM

/-! ### Asymptotic DLEQ Soundness -/

section Asymptotic

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private theorem dleqSound_le_rem {S T : ℕ} (n : ℕ) (g : G)
    (A : AIROMAdversary (DleqDomain Salt G) F S Salt (DleqForgery F G))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (dleqSoundGame g A) : ℝ) ≤
      2 * (((n + 2) * (T + 1) : ℕ) : ℝ) * ((S : ℝ) / (Fintype.card Salt : ℝ)) +
        2 * ((T + 1 : ℕ) : ℝ) * (1 / (Fintype.card F : ℝ)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hF : 0 ≤ ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by positivity
  have hnn : 0 ≤ 2 * (((n + 2) * (T + 1) : ℕ) : ℝ) * ((S : ℝ) / (Fintype.card Salt : ℝ)) := by
    positivity
  have hrew : 2 * ((T + 1 : ℕ) : ℝ) * (1 / (Fintype.card F : ℝ)) =
      2 * (((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by ring
  rcases Nat.eq_zero_or_pos S with hS | hS
  · have h := airom_dleqSound_le_of_zero_advice hS g A hA
    have hpow : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    linarith
  · have h := airom_dleqSound_le_two (P := (S + (n + 1)) * (T + 1)) (slack := ((n + 1 : ℕ) : ℝ))
      g A hA (by exact_mod_cast le_rfl)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h
    have hP : (((S + (n + 1)) * (T + 1) : ℕ) : ℝ) ≤ (((n + 2) * (T + 1) : ℕ) : ℝ) * (S : ℝ) := by
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
      push_cast
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (T + 1) by positivity]
    have hdiv : (((S + (n + 1)) * (T + 1) : ℕ) : ℝ) / (Fintype.card Salt : ℝ) ≤
        (((n + 2) * (T + 1) : ℕ) : ℝ) * ((S : ℝ) / (Fintype.card Salt : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hP (by positivity)
    linarith

end Asymptotic

/-- **Asymptotic DLEQ Soundness.** If the query budget `T` is polynomially bounded, the
advice-to-salt ratio `S / |Salt|` is negligible, and the inverse challenge-space size `1 / |F|` is
negligible, then every eventually `T`-query `(S, T)`-`AI-ROM` malicious prover has negligible
soundness error (the `S = 0` pure random-oracle case needs no assumption on `|Salt|`). -/
public theorem negligible_dleqSound {Salt F G : ℕ → Type} {S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, Fintype (G n)]
    [∀ n, DecidableEq (G n)] (g : ∀ n, G n) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (A : ∀ n, AIROMAdversary (DleqDomain (Salt n) (G n)) (F n) (S n) (Salt n)
      (DleqForgery (F n) (G n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible fun n => Game.succProbability (dleqSoundGame (g n) (A n)) := by
  have hb : ∀ᶠ n in Filter.atTop, (Game.succProbability (dleqSoundGame (g n) (A n)) : ℝ) ≤
      2 * (((n + 2) * (T n + 1) : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
        2 * ((T n + 1 : ℕ) : ℝ) * (1 / (Fintype.card (F n) : ℝ)) + ((2 : ℝ) ^ (n + 1))⁻¹ :=
    hA.mono fun n hAn => dleqSound_le_rem n (g n) (A n) hAn
  negligible eventually hb

end Cslib.Crypto.AIROM
