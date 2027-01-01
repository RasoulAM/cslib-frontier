/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Forking
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Reduction
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Presampling Reduction Steps for Salted Schnorr Signatures

Lifts the `(P, T)`-`BF-ROM` forking reduction `bfrom_saltedSchnorr_le` to:

* a junk-free zero-advice (`S = 0`) pure-ROM corollary `airom_saltedSchnorr_zero_advice_le` (with no
  `P` or `slack` parameters, via `airomGame_zero_advice_eq_bfromGame`);
* concrete `(S, T)`-`AI-ROM` reduction steps `airom_saltedSchnorr_le_of_forkDLog_le` (requiring
  `1 <= P` and `0 < slack`) and `airom_saltedSchnorr_le_two_of_forkDLog_le` (via
  `airom_to_bfrom_search_of_le`);
* an asymptotic `Filter.Eventually` `Negligible` reduction step
  `negligible_airom_saltedSchnorr_of_forkDLog_le`.

These theorems are conditional reduction steps, not standalone computational `EUF-CMA` security
theorems: each `AI-ROM` theorem assumes a uniform `(O, sigma)` upper bound `hFork` directly on the
proof-built `saltedSchnorrForkDLogExperiment`, which embeds `schnorrForkExtractor` (bounded to
`2 * ((q + 1) * T)` external oracle queries, with no adversary efficiency class or PPT/TM runtime
certificate). Computational discrete-logarithm `EUF-CMA` security for salted Schnorr in the
`AI-ROM` remains open. Moreover, for `T >= 2` (and unrestricted `T >= 1` adversaries in general),
when `P >= p`, `|Salt| >= 2`, and `M` is nonempty, a `P`-bit-fixing oracle `O` can fix
`H (a0, sk * g, 0, m0) = sk` on an auxiliary salt `a0 != a` for every `sk : ZMod p`, so `hFork`
against unrestricted `T >= 2` adversaries requires `P < p`.

Because `EUF-CMA` is a search game, `airom_to_bfrom_search_of_le` incurs a multiplicative factor
`exp (log 2 * (S + slack) * T_exp / P)` rather than an additive distinguishing loss. Setting
`slack = n + 1` and the single polynomial-factor budget
`P n = (S n + (n + 1)) * ((q n + 1) * (T n + 1))` already yields factor at most `2`, giving a
strictly weaker premise than quantifying over degree-indexed budgets
`P_d n = (n + 1) ^ (d + 1) * (S n + (n + 1)) * ((q n + 1) * (T n + 1))`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.airom_saltedSchnorr_zero_advice_le`: junk-free `S = 0` pure-ROM
  reduction bound.
* `Cslib.Crypto.AIROM.SaltedSchnorr.airom_saltedSchnorr_le_of_forkDLog_le`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.airom_saltedSchnorr_le_two_of_forkDLog_le`: concrete
  `(S, T)`-`AI-ROM` `EUF-CMA` reduction steps conditioned on `saltedSchnorrForkDLogExperiment`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.negligible_airom_saltedSchnorr_of_forkDLog_le`: asymptotic
  `Negligible` reduction step under `Filter.Eventually` hypotheses.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Zero-Advice Pure-ROM and Concrete `(S, T)`-`AI-ROM` Reduction Steps -/

section ConcreteAIROM

variable {Salt G M State : Type} [AddCommGroup G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]

/-- Reduction step (not a standalone security theorem): junk-free zero-advice (`S = 0`) pure-ROM
corollary of `bfrom_saltedSchnorr_le` with no `P` or `slack` parameters, reducing
`saltedSchnorrGame` directly to `airomGame (saltedSchnorrForkDLogExperiment p g q T) A` (which
embeds `schnorrForkExtractor` with no PPT/TM runtime certificate). -/
public theorem airom_saltedSchnorr_zero_advice_le {p q T : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    {g : G} (hg : g ≠ 0) (A : SchnorrAdversary Salt G M State p 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedSchnorrGame p g q A) : ℝ) ≤
      ((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) *
          (Game.succProbability
            (airomGame (saltedSchnorrForkDLogExperiment p g q T) A) : ℝ)) := by
  unfold saltedSchnorrGame
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) (saltedSchnorrExperiment p g q) A
      (fun _ => 0) (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedSchnorrForkDLogExperiment p g q T) A
      (fun _ => 0) (fun _ => false)]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedSchnorr_le hg (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
      BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) 0) (A.online fun _ => false)
      (hA.online_bounded fun _ => false)

/-- Reduction step (not a standalone security theorem): after `bfrom_saltedSchnorr_le`, lifts the
`(P, T)`-`BF-ROM` forking reduction through `airom_to_bfrom_search_of_le` assuming a per-adversary
uniform `(O, sigma)` bound `hFork` directly on the proof-built `saltedSchnorrForkDLogExperiment`
(which embeds `schnorrForkExtractor`, with no adversary efficiency class or PPT/TM runtime
certificate). Requires `1 <= P` and `0 < slack`. Computational discrete-logarithm `EUF-CMA`
security remains open; against unrestricted `T >= 2` adversaries with `|Salt| >= 2` and nonempty
`M`, `hFork` requires `P < p` (otherwise `O` can fix `H (a0, sk * g, 0, m0) = sk` on an auxiliary
salt `a0 != a`). -/
public theorem airom_saltedSchnorr_le_of_forkDLog_le {p S q T P : ℕ}
    [Fact p.Prime] [Module (ZMod p) G] {g : G} (hg : g ≠ 0)
    (A : SchnorrAdversary Salt G M State p S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_fork : ℝ} (hslack : 0 < slack)
    (hFork : ∀ (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedSchnorrForkDLogExperiment p g q T) (A.online σ)) : ℝ) ≤ eps_fork) :
    (Game.succProbability (saltedSchnorrGame p g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (p : ℝ)) +
            ((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
            (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ) +
            Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * eps_fork)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedSchnorrExperiment p g q)
    (fun _ hB => isQueryBounded_saltedSchnorrExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedSchnorr_le hg O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hFork O σ) (by positivity))))

/-- Reduction step (not a standalone security theorem): specializes
`airom_saltedSchnorr_le_of_forkDLog_le` to `(S + slack) * ((q + 1) * (T + 1)) <= P` (with
`0 < slack`, which implies `1 <= P`), replacing the exponential presampling factor by `2`. Assumes
`hFork` directly on the proof-built `saltedSchnorrForkDLogExperiment` (no PPT/TM runtime
certificate); computational discrete-logarithm `EUF-CMA` security remains open, and against
unrestricted `T >= 2` adversaries with `|Salt| >= 2` and nonempty `M`, `hFork` requires `P < p`. -/
public theorem airom_saltedSchnorr_le_two_of_forkDLog_le {p S q T P : ℕ}
    [Fact p.Prime] [Module (ZMod p) G] {g : G} (hg : g ≠ 0)
    (A : SchnorrAdversary Salt G M State p S) (hA : A.IsQueryBounded T)
    {slack eps_fork : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hFork : ∀ (O : BitFixingOracle (SchnorrDomain Salt G M) (ZMod p) P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedSchnorrForkDLogExperiment p g q T) (A.online σ)) : ℝ) ≤ eps_fork) :
    (Game.succProbability (saltedSchnorrGame p g q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (p : ℝ)) +
            ((q * (q + (q + 1) * T) : ℕ) : ℝ) / (p : ℝ) +
            (((q + 1) * T + 1 : ℕ) : ℝ) / (p : ℝ) +
            Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * eps_fork)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + 1) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 :=
    (Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))).trans_eq
      (Real.exp_log two_pos)
  exact (airom_saltedSchnorr_le_of_forkDLog_le hg A hA hP hslack hFork).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Reduction Step -/

section Asymptotic

/-- Reduction step (not a standalone security theorem): after
`airom_saltedSchnorr_le_two_of_forkDLog_le`, deduces negligible `EUF-CMA` forgery probability under
the following positive sufficient hypotheses: `p n` is prime for all `n`, `Salt n` is finite and
nonempty for all `n`, `g n != 0` eventually, `q` and `T` are `PolynomiallyBounded`,
`S n / (|Salt n| * p n)` is `Negligible`, `1 / p n` is `Negligible`, `eps_fork` is `Negligible`,
`(A n).IsQueryBounded (T n)` eventually, and eventually for all `P n`-bit-fixing oracles `O` and
advice strings `sigma : BitString (S n)` at the single polynomial-factor budget
`P n = (S n + (n + 1)) * ((q n + 1) * (T n + 1))`, the proof-built
`saltedSchnorrForkDLogExperiment` succeeds with probability at most `eps_fork n`.

Because search-game presampling is multiplicative, this single `P n` (with `slack = n + 1`) already
gives factor `2` and is strictly weaker than assuming a bound for every degree-indexed
`P_d n = (n + 1) ^ (d + 1) * P n`. No adversary efficiency class or PPT/TM runtime certificate for
`schnorrForkExtractor` is provided; computational discrete-logarithm `EUF-CMA` security remains
open. Against unrestricted `T n >= 2` adversaries with `|Salt n| >= 2` and nonempty `M n`, `hFork`
requires `P n < p n`. -/
public theorem negligible_airom_saltedSchnorr_of_forkDLog_le
    {Salt G M State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {p S q T : ℕ → ℕ} [∀ n, Fact (p n).Prime] [∀ n, Module (ZMod (p n)) (G n)]
    {eps_fork : ℕ → ℝ≥0}
    (g : ∀ n, G n) (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (p n : ℝ≥0))))
    (hp : Negligible (fun n => (1 : ℝ≥0) / (p n : ℝ≥0)))
    (hε : Negligible eps_fork)
    (A : ∀ n, SchnorrAdversary (Salt n) (G n) (M n) (State n) (p n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hFork : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SchnorrDomain (Salt n) (G n) (M n)) (ZMod (p n))
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        (Game.succProbability
          (bfromGame O (saltedSchnorrForkDLogExperiment (p n) (g n) (q n) (T n))
            ((A n).online σ)) : ℝ) ≤ (eps_fork n : ℝ)) :
    Negligible (fun n => Game.succProbability (saltedSchnorrGame (p n) (g n) (q n) (A n))) := by
  let polyQ : ℕ → ℕ := fun n => (q n + 1) * (T n + 1)
  let polyK : ℕ → ℕ := fun n => (q n + 1) * T n + 1
  let polyP : ℕ → ℕ := fun n => (n + 1) * polyQ n + q n * (q n + (q n + 1) * T n) + polyK n
  have hpolyQ : PolynomiallyBounded polyQ := (hq.add (.const 1)).mul (hT.add (.const 1))
  have hpolyK : PolynomiallyBounded polyK := ((hq.add (.const 1)).mul hT).add (.const 1)
  have hpolyP : PolynomiallyBounded polyP :=
    (((PolynomiallyBounded.id.add (.const 1)).mul hpolyQ).add
      (hq.mul (hq.add ((hq.add (.const 1)).mul hT)))).add hpolyK
  let sFrac : ℕ → ℝ≥0 := fun n =>
    (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (p n : ℝ≥0))
  have hsFrac : Negligible sFrac := hSaltS
  have hsqrtε : Negligible (fun n => NNReal.sqrt (eps_fork n)) := hε.sqrt
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedSchnorrGame (p n) (g n) (q n) (A n)) : ℝ) ≤
        2 * ((polyQ n : ℝ) * (sFrac n : ℝ) +
          (polyP n : ℝ) * ((1 : ℝ) / (p n : ℝ)) +
          (polyK n : ℝ) * (NNReal.sqrt (eps_fork n) : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hg, hA, hFork] with n hgn hAn hForkn
    have hb := airom_saltedSchnorr_le_two_of_forkDLog_le hgn (A n) hAn
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      (by cast_linarith :
        ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
          (((S n + (n + 1)) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ)) hForkn
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hp_pos : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr (Fact.out : (p n).Prime).pos
    have hSalt1 : (1 : ℝ) ≤ (Fintype.card (Salt n) : ℝ) :=
      Nat.one_le_cast.mpr (Fintype.card_pos (α := Salt n))
    have hslackTerm : (((n + 1) * polyQ n : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (p n : ℝ)) ≤
        (((n + 1) * polyQ n : ℕ) : ℝ) / (p n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hp_pos
        (le_mul_of_one_le_left hp_pos.le hSalt1)
    have hPsplit : (((S n + (n + 1)) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (p n : ℝ)) =
        (polyQ n : ℝ) * (sFrac n : ℝ) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (p n : ℝ)) := by
      simp only [polyQ, sFrac, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
    have hK1 : (1 : ℝ) ≤ (polyK n : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have hsq : Real.sqrt ((polyK n : ℝ) * (eps_fork n : ℝ)) ≤
        (polyK n : ℝ) * (NNReal.sqrt (eps_fork n) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [mul_pow, ← NNReal.coe_pow, NNReal.sq_sqrt]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (NNReal.coe_nonneg _)⟩
    have hPsum : (((n + 1) * polyQ n : ℕ) : ℝ) / (p n : ℝ) +
          ((q n * (q n + (q n + 1) * T n) : ℕ) : ℝ) / (p n : ℝ) +
          (polyK n : ℝ) / (p n : ℝ) = (polyP n : ℝ) * ((1 : ℝ) / (p n : ℝ)) := by
      dsimp only [polyP]
      push_cast
      ring
    dsimp only [polyK] at hsq hPsum
    linarith
  negligible eventually hle

end Asymptotic

end Cslib.Crypto.AIROM.SaltedSchnorr
