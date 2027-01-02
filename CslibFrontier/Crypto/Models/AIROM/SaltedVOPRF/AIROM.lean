/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.BFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Concrete, Pure-ROM, and Asymptotic `AI-ROM` Reduction Steps for the Salted VOPRF

This module lifts the concrete `(P, T)`-`BF-ROM` bound `bfrom_saltedVoprf_le` to `(S, T)`-`AI-ROM`
adversaries via `Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` (total experiment query count
`(q + 2) * T + (q + 1)`), proving:

* `airom_saltedVoprf_le_of_hit_le`: conditional concrete reduction step giving the bound
  `P / |Salt| + eps + 2 * log 2 * (S + slack) * ((q + 2) * T + (q + 1)) / P + 2 ^ (-slack)` for
  every `1 <= P` and `0 < slack`, where `eps` bounds the `BF-ROM` output-hitting probability of the
  same adversary's online stage against every `P`-bit-fixing oracle and advice string.
* `airom_saltedVoprf_le_of_zero_advice`: the junk-free pure random-oracle reduction step (no `P`,
  no `slack`) for `S = 0`: the advantage is at most the output-hitting probability.
* `negligible_airom_saltedVoprf_of_hit_le`: conditional asymptotic `Negligible` reduction step over
  the polynomial-factor bit-fixing budget family
  `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))`.

These conditional `AI-ROM` and asymptotic theorems are reduction steps rather than standalone
computational pseudorandomness theorems: `AIROMAdversary` is computationally unbounded
(query-bounded only, with no adversary efficiency class or DH/OMDH assumption), and each theorem
assumes `hHit` directly on `saltedVoprfHitExperiment ... ((A n).online σ)` (which an unbounded
DLog solver breaks in `1` RO query). Bounding `hHit` from a computational (one-more) Diffie-Hellman
assumption on the group also requires `H_in` to avoid collisions and linear relations. Standalone
computational pseudorandomness for the salted VOPRF in `AI-ROM` remains open.

## Main results

* `Cslib.Crypto.AIROM.airom_saltedVoprf_le_of_hit_le`,
  `Cslib.Crypto.AIROM.airom_saltedVoprf_le_of_zero_advice`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVoprf_of_hit_le`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` Adaptive Pseudorandomness -/

section ConcreteAIROM

variable {Salt X F G Out State : Type} [Field F] [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X]
  [Fintype G] [DecidableEq G] [Fintype Out] [Nonempty Out]

/-- Conditional `AI-ROM` reduction step (not a standalone pseudorandomness theorem): lifts
`bfrom_saltedVoprf_le` through bit-fixing presampling for every `(S, T)`-`AI-ROM` adversary with `q`
adaptive pre- and post-challenge evaluation queries, every `1 <= P`, and every `0 < slack`, assuming
`hHit` directly on `saltedVoprfHitExperiment` (no adversary efficiency class or DH/OMDH assumption).
Standalone computational pseudorandomness remains open. -/
public theorem airom_saltedVoprf_le_of_hit_le {S q T P : ℕ} (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (A : SaltedVOPRFAdversary Salt X G Out State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVOPRFDomain Salt X G) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVoprfHitExperiment g hashIn keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVoprfRealGame g hashIn keyGen q A)
      (saltedVoprfIdealGame g hashIn keyGen q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedVoprfRealExperiment g hashIn keyGen q)
    (saltedVoprfIdealExperiment g hashIn keyGen q)
    (fun _ hB => isQueryBounded_saltedVoprfRealExperiment g hashIn keyGen hB)
    (fun _ hB => (isQueryBounded_saltedVoprfIdealExperiment g hashIn keyGen hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedVoprf_le O g hashIn keyGen (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- Pure-ROM (`S = 0`) salted VOPRF reduction step (not a standalone pseudorandomness theorem):
without advice, the advantage is at most the output-hitting probability against a uniform random
oracle (no `P` or `slack`). -/
public theorem airom_saltedVoprf_le_of_zero_advice {S q : ℕ} (hS : S = 0) (g : G)
    (hashIn : Salt → X → G) (keyGen : ProbComp F) (A : SaltedVOPRFAdversary Salt X G Out State S) :
    (Game.advantage (saltedVoprfRealGame g hashIn keyGen q A)
      (saltedVoprfIdealGame g hashIn keyGen q A) : ℝ) ≤
      (Game.succProbability (airomGame (saltedVoprfHitExperiment g hashIn keyGen q) A) : ℝ) := by
  subst hS
  let v₀ : SaltedVOPRFDomain Salt X G → Out := fun _ => Classical.arbitrary Out
  have h := bfrom_saltedVoprf_le (q := q) (⟨∅, le_rfl, v₀⟩ : BitFixingOracle _ Out 0) g hashIn
    keyGen (A.online fun _ => false)
  rw [saltedVoprfRealGame, saltedVoprfIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedVoprfIdealExperiment g hashIn keyGen q) A v₀
      (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  simpa using h

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Adaptive Pseudorandomness -/

section Asymptotic

variable {Salt X F G Out State : ℕ → Type} {S q T : ℕ → ℕ}
  [∀ n, Field (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]

/-- Conditional asymptotic `AI-ROM` reduction step (not a standalone pseudorandomness theorem):
lifts `airom_saltedVoprf_le_of_hit_le` to `Negligible` when `q` and `T` are polynomially bounded,
`S / |Salt|` is negligible, the adversary is eventually `T`-query bounded, and for every `d` the
output-hitting probability is eventually at most a negligible `eps d` against every bit-fixing
oracle with `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))` fixed
points (no adversary efficiency class or DH/OMDH assumption). Standalone computational
pseudorandomness remains open. -/
public theorem negligible_airom_saltedVoprf_of_hit_le (g : ∀ n, G n)
    (hashIn : ∀ n, Salt n → X n → G n) (keyGen : ∀ n, ProbComp (F n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVOPRFAdversary (Salt n) (X n) (G n) (Out n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVOPRFDomain (Salt n) (X n) (G n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedVoprfHitExperiment (g n) (hashIn n) (keyGen n) (q n)) ((A n).online σ)) ≤
          ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVoprfRealGame (g n) (hashIn n) (keyGen n) (q n) (A n))
        (saltedVoprfIdealGame (g n) (hashIn n) (keyGen n) (q n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 2) * T n + (q n + 1)) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSalt hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedVoprf_le O (g n) (hashIn n) (keyGen n) B) (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_natCast] using
      airom_saltedVoprf_le_of_hit_le (g n) (hashIn n) (keyGen n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

end Asymptotic

end Cslib.Crypto.AIROM
