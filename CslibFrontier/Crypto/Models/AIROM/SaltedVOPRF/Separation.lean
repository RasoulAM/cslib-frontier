/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.DLEQ
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing DLEQ Forgery, Concrete Separation, and Non-Vacuity for the Salted VOPRF

This module proves that salting the DLEQ challenge oracle is necessary against preprocessing: when
`Salt = Unit`, the zero-RO-query preprocessing forger `unsaltedDleqAdversary` stores a response
`s` with `H_dleq ((), (pk, M, Z, s * g, s * M)) = 0` for a fixed false statement `(pk, M, Z)` and
outputs the challenge-`0` proof `(0, s)`; it succeeds with probability exactly
`1 - (1 - 1 / |F|) ^ |F|` (`succProbability_unsaltedDleqAdversary_eq`).

On `F = G = ZMod 31`, `g = 1`, `S = 5`, the unsalted forger wins with probability `>= 1 / 2`,
whereas every `(5, 1)`-`AI-ROM` malicious prover against the salted proof with `Salt = BitString 20`
wins with probability `< 1 / 4`, unconditionally (`salted_vs_unsalted_dleq_separation`).

Closed non-vacuity examples instantiate the pseudorandomness bounds at `T = 0` and `T = 1`.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedDleqPoint`, `Cslib.Crypto.AIROM.unsaltedDleqAdversary`: the
  unsalted preprocessing DLEQ forger.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedDleqAdversary`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedDleqAdversary_eq`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_dleq_separation`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing DLEQ Forgery -/

section UnsaltedDLEQ

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]

/-- Unsalted verification point `((), (pk, M, Z, s * g, s * M))` of the challenge-`0` forgery
`(pk, M, Z, 0, s)`. -/
@[expose] public def unsaltedDleqPoint (g pk M Z : G) (s : F) : DleqDomain Unit G :=
  ((), pk, M, Z, s • g, s • M)

/-- Zero-RO-query preprocessing forger against the unsalted (`Salt = Unit`) DLEQ proof: offline it
stores (via `emb`) a response `s` with `H ((), (pk, M, Z, s * g, s * M)) = 0` if one exists;
online it outputs the challenge-`0` proof `(pk, M, Z, 0, s)`. -/
@[expose] public noncomputable def unsaltedDleqAdversary {S : ℕ}
    (emb : F ↪ BitString S) (g pk M Z : G) :
    AIROMAdversary (DleqDomain Unit G) F S Unit (DleqForgery F G) where
  preprocess H := emb (open scoped Classical in
    if h : ∃ s : F, H (unsaltedDleqPoint g pk M Z s) = 0 then Classical.choose h else 0)
  online σ _ := pure ⟨pk, M, Z, 0, Function.invFun emb σ⟩

/-- `unsaltedDleqAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedDleqAdversary {S : ℕ}
    (emb : F ↪ BitString S) (g pk M Z : G) :
    (unsaltedDleqAdversary emb g pk M Z).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

variable [DecidableEq G]

private theorem prob_run_unsaltedDleq {S : ℕ} (emb : F ↪ BitString S) {g pk M Z : G}
    (hL : ¬ DleqRel F g pk M Z) (H : DleqDomain Unit G → F) :
    Pr[(dleqSoundExperiment g ((unsaltedDleqAdversary emb g pk M Z).online
        ((unsaltedDleqAdversary emb g pk M Z).preprocess H))).run fun x => pure (H x)] =
      open scoped Classical in
      if ∃ s : F, H (unsaltedDleqPoint g pk M Z s) = 0 then 1 else 0 := by
  classical
  simp only [dleqSoundExperiment, unsaltedDleqAdversary, pure_bind, dleqCheck, run_bind, run_sample,
    run_query, run_pure, ProbComp.probability_bind]
  have hinv (x : F) : Function.invFun emb (emb x) = x :=
    Function.leftInverse_invFun emb.injective x
  have hpt (s : F) : dleqPoint g () pk M Z (0 : F) s = unsaltedDleqPoint g pk M Z s := by
    simp [dleqPoint, unsaltedDleqPoint]
  rw [Fintype.sum_unique]
  by_cases h : ∃ s : F, H (unsaltedDleqPoint g pk M Z s) = 0
  · simp [hinv, hpt, h, hL, Classical.choose_spec h, PMF.uniformOfFintype_apply]
  · have h0 : H (unsaltedDleqPoint g pk M Z (0 : F)) ≠ 0 := fun h0 => h ⟨0, h0⟩
    simp [hinv, hpt, h, h0]

/-- **Unsalted DLEQ preprocessing forgery.** For every nonzero generator `g` and false statement
`(pk, M, Z)`, the zero-RO-query forger wins the unsalted (`Salt = Unit`) DLEQ soundness game with
probability exactly `1 - (1 - 1 / |F|) ^ |F|`. -/
public theorem succProbability_unsaltedDleqAdversary_eq [Fintype G] {S : ℕ}
    (emb : F ↪ BitString S) {g pk M Z : G} (hg : g ≠ 0) (hL : ¬ DleqRel F g pk M Z) :
    (Game.succProbability
        (dleqSoundGame (Salt := Unit) g (unsaltedDleqAdversary emb g pk M Z)) : ℝ) =
      1 - (1 - 1 / (Fintype.card F : ℝ)) ^ Fintype.card F := by
  let e : F ↪ DleqDomain Unit G := ⟨unsaltedDleqPoint g pk M Z, fun s s' h => by
    simp only [unsaltedDleqPoint, Prod.mk.injEq, true_and] at h
    exact smul_left_injective F hg h.1⟩
  rw [Game.coe_succProbability, dleqSoundGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [prob_run_unsaltedDleq emb hL]
  exact prob_uniformOracle_exists_eq e 0

end UnsaltedDLEQ

/-! ### Concrete Salted-vs-Unsalted Separation -/

/-- `31` is prime, so `ZMod 31` is a field. -/
public instance fact_prime_thirtyOne : Fact (Nat.Prime 31) :=
  ⟨by norm_num⟩

/-- **Salted vs. unsalted DLEQ soundness separation.** On `F = G = ZMod 31`, generator `g = 1`, and
the false statement `(1, 1, 0)` with `S = 5` advice bits:
1. On `Salt = Unit`, the zero-RO-query forger `unsaltedDleqAdversary` wins with probability
   `>= 1 / 2`.
2. On `Salt = BitString 20`, every `(5, 1)`-`AI-ROM` malicious prover (hence also every
   `(5, 0)`-prover) wins with probability `< 1 / 4`, unconditionally. -/
public theorem salted_vs_unsalted_dleq_separation :
    (∃ emb : ZMod 31 ↪ BitString 5,
      (unsaltedDleqAdversary emb (1 : ZMod 31) 1 1 0).IsQueryBounded 0 ∧
      1 / 2 ≤ (Game.succProbability
        (dleqSoundGame (Salt := Unit) (1 : ZMod 31) (unsaltedDleqAdversary emb 1 1 1 0)) : ℝ)) ∧
    ∀ A : AIROMAdversary (DleqDomain (BitString 20) (ZMod 31)) (ZMod 31) 5 (BitString 20)
        (DleqForgery (ZMod 31) (ZMod 31)),
      A.IsQueryBounded 1 → (Game.succProbability (dleqSoundGame (1 : ZMod 31) A) : ℝ) < 1 / 4 := by
  have hcard : Fintype.card (ZMod 31) = 31 := ZMod.card 31
  have hemb : Fintype.card (ZMod 31) ≤ Fintype.card (BitString 5) := by
    rw [hcard, BitString.card]
    norm_num
  let emb : ZMod 31 ↪ BitString 5 := Classical.choice (Function.Embedding.nonempty_of_card_le hemb)
  refine ⟨⟨emb, isQueryBounded_unsaltedDleqAdversary emb 1 1 1 0, ?_⟩, fun A hA => ?_⟩
  · rw [succProbability_unsaltedDleqAdversary_eq emb one_ne_zero (fun ⟨k, h1, h0⟩ => by
      rw [smul_eq_mul, mul_one] at h1 h0
      exact one_ne_zero (h1.trans h0.symm)), hcard]
    have h := one_sub_inv_pow_le_two_fifths (n := 31) (by norm_num)
    push_cast at h ⊢
    linarith
  · have h := airom_dleqSound_le_two (P := 18) (slack := 4) (1 : ZMod 31) A hA (by norm_num)
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
    rw [hcard, BitString.card, h2pow] at h
    norm_num at h ⊢
    linarith

/-! ### Non-Vacuity Witnesses -/

/-- `1`-RO-query VOPRF adversary querying the finalize point `(a, (false, 0))` and then
challenging on `true`; its only query never equals the challenge finalize point. -/
private noncomputable def probeOnline {Salt : Type} :
    SaltedVOPRFOnline Salt Bool (ZMod 2) Bool Unit
  | (a, _, none) =>
    ProbOracleComp.query (a, (), (false, 0), ()) >>= fun _ => pure (.challenge true ())
  | (_, _, some _) => pure (.guess false)

private theorem probeOnline_isQueryBounded {Salt : Type} :
    ∀ c, (probeOnline (Salt := Salt) c).IsQueryBounded 1
  | (a, _, none) =>
    ((IsQueryBounded.query (a, (), (false, (0 : ZMod 2)), ())).bind (m := 0) fun _ =>
      .pure _ 0).mono (by omega)
  | (_, _, some _) => .pure _ 1

private theorem succProb_probe_hit_eq_zero {Salt : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {P : ℕ} (O : BitFixingOracle (SaltedVOPRFDomain Salt Bool (ZMod 2)) Bool P) :
    Game.succProbability (bfromGame O
      (saltedVoprfHitExperiment (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1) probeOnline) = 0 := by
  have hgame : bfromGame O (saltedVoprfHitExperiment (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1)
      probeOnline = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedVoprfHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun k _ => ?_).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have hlog : ((simulateState logHandler (saltedVoprfTrackLoop (1 : ZMod 2) (fun _ _ => 1) false
        a k probeOnline 1 [] none)).run []).run (fun d => pure (H d)) =
        ($ᵗ Bool) >>= fun _ =>
          pure ((false, some true), [((a, (), (false, 0), ()), H (a, (), (false, 0), ()))]) := by
      rw [run_simulateState]
      simp only [saltedVoprfTrackLoop, saltedVoprfPostLoop, probeOnline, runState_bind,
        runState_query, runState_pure, StateT.run_bind, StateT.run_pure, List.not_mem_nil,
        ↓reduceIte, Bool.false_eq_true, pure_bind]
      simp only [logHandler, run_bind, run_query, run_pure, pure_bind, StateT.run,
        List.nil_append, runState_bind, runState_sample, runState_pure]
      change ((StateT.lift ($ᵗ Bool) >>= fun _ => pure (false, some true)) :
        StateT _ ProbComp _).run _ = _
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
    rw [hlog, ProbComp.eval_bind, PMF.bind_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun _ _ => by simp [ProbComp.eval_pure]).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- Non-vacuity check 1: boundary `P = 0`, `q = 0`, `T = 0`, `Salt = Unit` (`Adv <= 0`). -/
private example :
    let O : BitFixingOracle (SaltedVOPRFDomain Unit Bool (ZMod 2)) Bool 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => false }
    let B : SaltedVOPRFOnline Unit Bool (ZMod 2) Bool Unit := fun _ => pure (.guess false)
    (Game.advantage
      (bfromGame O (saltedVoprfRealExperiment (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 0) B)
      (bfromGame O (saltedVoprfIdealExperiment (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 0) B) :
        ℝ) ≤ 0 := by
  intro O B
  refine (bfrom_saltedVoprf_le O 1 (fun _ _ => 1) ($ᵗ ZMod 2) B).trans_eq ?_
  rw [succProbability_saltedVoprfHit_eq_zero_of_zero_queries O 1 (fun _ _ => 1) ($ᵗ ZMod 2)
    fun _ => .pure _ 0]
  simp

/-- Non-vacuity check 2: closed `BF-ROM` bound strictly `< 1 / 16` with `P = 2`, `q = 1`,
`T = 1`. -/
private example :
    let O : BitFixingOracle (SaltedVOPRFDomain (BitString 8) Bool (ZMod 2)) Bool 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => false }
    (Game.advantage
      (bfromGame O (saltedVoprfRealExperiment (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1)
        probeOnline)
      (bfromGame O (saltedVoprfIdealExperiment (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1)
        probeOnline) : ℝ) < 1 / 16 := by
  intro O
  have h := bfrom_saltedVoprf_le (q := 1) O 1 (fun _ _ => 1) ($ᵗ ZMod 2) probeOnline
  rw [succProb_probe_hit_eq_zero O, NNReal.coe_zero, BitString.card] at h
  norm_num at h ⊢
  linarith

/-- Non-vacuity check 3: closed `AI-ROM` bound strictly `< 1 / 4` with `S = 4 > 0`, `q = 1`,
`T = 1`. -/
private example :
    let A : SaltedVOPRFAdversary (BitString 20) Bool (ZMod 2) Bool Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeOnline }
    (Game.advantage (saltedVoprfRealGame (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1 A)
      (saltedVoprfIdealGame (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1 A) : ℝ) < 1 / 4 := by
  intro A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => probeOnline_isQueryBounded
  have hb := airom_saltedVoprf_le_of_hit_le (q := 1) (P := 16384) (ε := 0) 1 (fun _ _ => 1)
    ($ᵗ ZMod 2) A hA (by norm_num) (slack := 4) (by norm_num) fun O _ => by
      rw [succProb_probe_hit_eq_zero O]
      simp
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, h2pow] at hb
  norm_num at hb ⊢
  linarith

/-- Non-vacuity check 4: closed asymptotic `AI-ROM` instantiation with `S n = n + 1 > 0`,
`q n = 1`, `T n = 1`, and `Salt n = BitString n`. -/
private example :
    let A : ∀ n, SaltedVOPRFAdversary (BitString n) Bool (ZMod 2) Bool Unit (n + 1) := fun _ =>
      { preprocess := fun _ _ => false, online := fun _ => probeOnline }
    Negligible fun n =>
      Game.advantage (saltedVoprfRealGame (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1 (A n))
        (saltedVoprfIdealGame (1 : ZMod 2) (fun _ _ => 1) ($ᵗ ZMod 2) 1 (A n)) := by
  intro A
  have hA (n : ℕ) : (A n).IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => probeOnline_isQueryBounded
  refine negligible_airom_saltedVoprf_of_hit_le (Salt := fun n => BitString n) (X := fun _ => Bool)
    (F := fun _ => ZMod 2) (G := fun _ => ZMod 2) (Out := fun _ => Bool) (State := fun _ => Unit)
    (fun _ => 1) (fun _ _ _ => 1) (fun _ => $ᵗ ZMod 2)
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1) ?_ (ε := fun _ _ => 0)
    (fun _ => by negligible) A (.of_forall hA) fun _ => .of_forall fun n O _ => by
      rw [succProb_probe_hit_eq_zero O]
  have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
      ((n + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
    simp [div_eq_mul_inv]
  negligible using hle

end Cslib.Crypto.AIROM
