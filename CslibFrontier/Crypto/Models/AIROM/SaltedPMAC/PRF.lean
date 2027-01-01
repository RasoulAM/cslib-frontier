/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.Composition
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Random-Oracle PMAC

This module proves adaptive `q`-query PRF distinguishing bounds for bounded-length salted
random-oracle PMAC `H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, msg_i))))` in both `(P, T)`-
`BF-ROM` and `(S, T)`-`AI-ROM`, together with a balanced square-root bound and an asymptotic
`Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.bfrom_saltedPmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / 2 ^ m` for all
  `P, q, T, m, L : Nat`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacPRF_le_sqrt`: balanced square-root `AI-ROM` bound
  valid for all `S, q, T, m, L : Nat` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedPMAC.negligible_airom_saltedPmacPRF`: asymptotic `Negligible` PRF
  security for polynomially bounded `(q, T, L)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `n <= m n`.
-/

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key-Hit Decoupling and `BF-ROM` PRF Bound -/

section BFROM

variable {Salt K State : Type} {m L : ℕ}

private def pmacEquiv :
    Salt × K × ((BitString m × Fin L) ⊕ BitString m) ≃ PMACDomain Salt K m L where
  toFun
    | (a, k, .inl (b, i)) => (a, .inl (k, i, b))
    | (a, k, .inr d) => (a, .inr (k, d))
  invFun
    | (a, .inl (k, i, b)) => (a, k, .inl (b, i))
    | (a, .inr (k, d)) => (a, k, .inr d)
  left_inv := by rintro ⟨_, _, ⟨_, _⟩ | _⟩ <;> rfl
  right_inv := by rintro ⟨_, ⟨_, _, _⟩ | ⟨_, _⟩⟩ <;> rfl

private abbrev pmacSliceF (f : (BitString m × Fin L) ⊕ BitString m → BitString m)
    (msg : PMACMsg m L) : BitString m :=
  f (.inr (UHF.xorHash (fun p => f (.inl p)) msg))

private abbrev pmacSliceSpec (Salt K : Type) (m L : ℕ) :=
  fun _ : Salt × K × ((BitString m × Fin L) ⊕ BitString m) => BitString m

private abbrev pmacSim {α : Type}
    (p : ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) α) :
    ProbOracleComp (pmacSliceSpec Salt K m L) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (pmacEquiv.symm q)) p

private theorem saltedPmacEval_plant [DecidableEq Salt] [DecidableEq K] (a : Salt) (k : K)
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (msg : PMACMsg m L) :
    saltedPmacEval (fun x => plantOracle a k H f (pmacEquiv.symm x)) a k msg =
      pmacSliceF f msg := by
  unfold saltedPmacEval pmacDigest pmacSliceF UHF.xorHash
  simp [pmacEquiv, plantOracle]

private noncomputable def hitPmacLoop [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ℕ → Option (State × BitString m) → ProbComp Bool
  | 0, st => evalFlag H a k false (pmacSim (B (a, st))) fun _ => pure false
  | r' + 1, st =>
    evalFlag H a k false (pmacSim (B (a, st))) fun resp =>
      match resp with
      | .inr _ => pure false
      | .inl p => hitPmacLoop H f a k B r' (some (p.2, pmacSliceF f p.1))

private theorem abs_pmacReal_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      |Pr[(AdaptivePRF.saltedPrfLoop a (saltedPmacEvalM a k) B r st).run
          fun x => pure (plantOracle a k H f (pmacEquiv.symm x))] -
        Pr[(AdaptivePRF.saltedPrfLoop a (fun msg => pure (pmacSliceF f msg)) B r st).run
          fun x => pure (H (pmacEquiv.symm x))]| ≤ Pr[hitPmacLoop H f a k B r st]
  | 0, st => by
    let c : (PMACMsg m L × State) ⊕ Bool → ProbOracleComp (pmacSliceSpec Salt K m L) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have hrun (G : _ → BitString m) g : (AdaptivePRF.saltedPrfLoop a g B 0 st).run
        (fun x => pure (G (pmacEquiv.symm x))) =
        (pmacSim (B (a, st)) >>= c).run (fun x => pure (G x)) := by
      rw [AdaptivePRF.saltedPrfLoop, run_bind, run_bind, run_simulate]
      exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp [c, run_pure])
    rw [hrun, hrun, hitPmacLoop]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c, run_pure]
  | r' + 1, st => by
    let c₁ : (PMACMsg m L × State) ⊕ Bool → ProbOracleComp (pmacSliceSpec Salt K m L) Bool
      | .inr b => pure b
      | .inl p => pmacSim (saltedPmacEvalM a k p.1 >>= fun t =>
          AdaptivePRF.saltedPrfLoop a (saltedPmacEvalM a k) B r' (some (p.2, t)))
    let c₂ : (PMACMsg m L × State) ⊕ Bool → ProbOracleComp (pmacSliceSpec Salt K m L) Bool
      | .inr b => pure b
      | .inl p => pmacSim (AdaptivePRF.saltedPrfLoop a (fun msg => pure (pmacSliceF f msg)) B r'
          (some (p.2, pmacSliceF f p.1)))
    rw [show (AdaptivePRF.saltedPrfLoop a (saltedPmacEvalM a k) B (r' + 1) st).run
          (fun x => pure (plantOracle a k H f (pmacEquiv.symm x))) =
        (pmacSim (B (a, st)) >>= c₁).run (fun x => pure (plantOracle a k H f x)) by
      rw [AdaptivePRF.saltedPrfLoop, run_bind, run_bind, run_simulate]
      exact congrArg (_ >>= ·) (funext fun resp => by
        cases resp <;> simp [c₁, pmacSim, run_pure, run_simulate]),
      show (AdaptivePRF.saltedPrfLoop a (fun msg => pure (pmacSliceF f msg)) B (r' + 1) st).run
          (fun x => pure (H (pmacEquiv.symm x))) =
        (pmacSim (B (a, st)) >>= c₂).run (fun x => pure (H x)) by
      rw [AdaptivePRF.saltedPrfLoop, run_bind, run_bind, run_simulate]
      exact congrArg (_ >>= ·) (funext fun resp => by
        cases resp <;> simp [c₂, pmacSim, run_pure, pure_bind, run_simulate]), hitPmacLoop]
    refine abs_plant_step_le H f a k c₁ c₂ _ fun
      | .inr _ => by simp [c₁, c₂, run_pure]
      | .inl p => by
        simpa only [c₁, c₂, pmacSim, run_simulate, run_query, run_bind, run_saltedPmacEvalM_pure,
          saltedPmacEval_plant, pure_bind] using
          abs_pmacReal_plant_sub_blind_le H f a k B r' (some (p.2, pmacSliceF f p.1))

private theorem sum_hitPmacLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : Salt × K × ((BitString m × Fin L) ⊕ BitString m) → BitString m)
    (f : (BitString m × Fin L) ⊕ BitString m → BitString m) (a : Salt)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      ∑ k : K, Pr[hitPmacLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    simpa [hitPmacLoop] using
      sum_evalFlag_le H a ((hB (a, st)).simulate fun q => .query (pmacEquiv.symm q))
        (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, st => by
    refine (sum_evalFlag_le H a ((hB (a, st)).simulate fun q => .query (pmacEquiv.symm q))
      (fun k => fun
        | .inr _ => pure false
        | .inl p => hitPmacLoop H f a k B r' (some (p.2, pmacSliceF f p.1)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun
        | .inr _ => (Finset.sum_eq_zero fun _ _ => by simp).trans_le (by positivity)
        | .inl p => sum_hitPmacLoop_le H f a hB r' (some (p.2, pmacSliceF f p.1))).trans_eq ?_
    push_cast
    ring

/-- **BF-ROM Salted RO PMAC PRF Bound.** Holds unconditionally for all `P, q, T, m, L : Nat`
(including `P = 0`, `q = 0`, `T = 0`, `m = 0`, and `L = 0`). -/
public theorem bfrom_saltedPmacPRF_le
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {P q T : ℕ} (O : BitFixingOracle (PMACDomain Salt K m L) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.advantage (bfromGame O (saltedPmacRealExp q) B)
      (bfromGame O (saltedPmacRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (2 : ℝ) ^ m := by
  classical
  rw [bfromGame_eq, bfromGame_eq, saltedPmacRealExp, saltedPmacRandExp,
    AdaptivePRF.saltedPrfRealExperiment, AdaptivePRF.saltedPrfRandExperiment,
    AdaptivePRF.bfrom_salted_adv_eq_reindex pmacEquiv O]
  convert bfrom_slice_avg_le (O.reindex pmacEquiv)
    (fun a k H' => Pr[(AdaptivePRF.saltedPrfLoop a (saltedPmacEvalM a k) B q none).run
      fun x => pure (H' (pmacEquiv.symm x))])
    (fun a H' f => Pr[(AdaptivePRF.saltedPrfLoop a (fun msg => pure (pmacSliceF f msg)) B q
      none).run fun x => pure (H' (pmacEquiv.symm x))])
    (fun a k H' f => Pr[hitPmacLoop H' f a k B q none])
    (fun a H' => Pr[(PMF.uniformOfFintype (PMACMsg m L → BitString m)).bind fun rf =>
      ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun msg => pure (rf msg)) B q none).run
        fun x => pure (H' (pmacEquiv.symm x)))])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H' f => abs_pmacReal_plant_sub_blind_le H' f a k B q none)
    (fun a H' f => sum_hitPmacLoop_le H' f a hB q none)
    (err := (q.choose 2 : ℝ) / (2 : ℝ) ^ m) fun a H' => ?_
  have hspec := AdaptivePRF.compilePrfLoop_spec (H' ∘ pmacEquiv.symm) a B q none
  have hsp := AdaptivePRF.uniformOracle_sum_split (A := BitString m × Fin L) (B := BitString m)
    (R := BitString m) (fun f => ProbComp.eval
      ((AdaptivePRF.compilePrfLoop (H' ∘ pmacEquiv.symm) a B q none).run
        fun msg => pure (pmacSliceF f msg)))
  simp only [pmacSliceF, Sum.elim_inl, Sum.elim_inr] at hsp
  rw [show ∑ f, (uniformOracle ((BitString m × Fin L) ⊕ BitString m) (BitString m) f).toReal *
        Pr[(AdaptivePRF.saltedPrfLoop a (fun msg => pure (pmacSliceF f msg)) B q none).run
          fun x => pure (H' (pmacEquiv.symm x))] =
        (Game.succProbability ((uniformOracle (BitString m × Fin L) (BitString m)).bind fun fIn =>
          (uniformOracle (BitString m) (BitString m)).bind fun fOut =>
            ProbComp.eval ((AdaptivePRF.compilePrfLoop (H' ∘ pmacEquiv.symm) a B q none).run
              fun msg => pure (fOut (UHF.xorHash fIn msg)))) : ℝ) by
      rw [Game.coe_succProbability, ← hsp, Probability.PMF.bind_apply_toReal]
      exact Finset.sum_congr rfl fun f _ => congrArg
        ((uniformOracle ((BitString m × Fin L) ⊕ BitString m) (BitString m) f).toReal * ·)
        (congrArg (fun μ => (μ true).toReal) (hspec.2 (pmacSliceF f))),
    show Pr[(PMF.uniformOfFintype (PMACMsg m L → BitString m)).bind fun rf =>
          ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun msg => pure (rf msg)) B q none).run
            fun x => pure (H' (pmacEquiv.symm x)))] =
        (Game.succProbability ((uniformOracle (PMACMsg m L) (BitString m)).bind fun rf =>
          ProbComp.eval ((AdaptivePRF.compilePrfLoop (H' ∘ pmacEquiv.symm) a B q none).run
            fun msg => pure (rf msg))) : ℝ) from
      congrArg (fun μ => (μ true).toReal) (congrArg (PMF.bind _) (funext fun rf => hspec.2 rf)),
    ← Game.coe_advantage]
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    advantage_compose_twoUniversal_le (uniformOracle (BitString m × Fin L) (BitString m))
      UHF.xorHash
      (UHF.isDeltaUniversalHash_xorHash (X := BitString m) (Y := BitString m)
        (ℓ := L)).isUniversalHash _ hspec.1

end BFROM

/-! ### `AI-ROM` and Asymptotic PRF Bounds -/

section AIROM

variable {Salt K State : Type} {m L : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]

/-- **AI-ROM Salted RO PMAC PRF Bound.** Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedPmacPRF_le {S q T P : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPmacRealGame q A) (saltedPmacRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (2 : ℝ) ^ m) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  open scoped Classical in
  airom_to_bfrom_distinguish_exp_of_le (saltedPmacRealExp q) (saltedPmacRandExp q)
    (fun _ hB => isQueryBounded_saltedPmacRealExp hB)
    (fun _ hB => (isQueryBounded_saltedPmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedPmacPRF_le O (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` Salted RO PMAC PRF Bound.** Valid for all
`S, q, T, m, L : Nat` and `0 < slack`. -/
public theorem airom_saltedPmacPRF_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedPmacRealGame q A) (saltedPmacRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (2 : ℝ) ^ m + (2 : ℝ) ^ (-slack) := by
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedPmacRealGame q A) (saltedPmacRandGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (q.choose 2 : ℝ) / (2 : ℝ) ^ m)
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedPmacPRF_le (q := q) (P := P) A hA hP hslack
      have harg :
          Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + q * (L + 1) : ℕ) : ℝ)) / (P : ℝ) := by
        ring
      rw [harg] at hp
      linarith
  linarith

end AIROM

/-- **Asymptotic `AI-ROM` Salted RO PMAC PRF Security.** Requires no separate lower bound on
`|Salt n|` beyond `Nonempty (Salt n)`; accepts `S n = 0` with `Salt n = Unit` as well as canonical
`Salt n = K n = BitString n`, `m n = n`, `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedPmacPRF
    {Salt K State : ℕ → Type} {m L S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (PMACDomain (Salt n) (K n) (m n) (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n))) ((PMACMsg (m n) (L n) × State n) ⊕ Bool))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedPmacRealGame (q n) (A n))
      (saltedPmacRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n * (L n + 1)
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add (hq.mul (hL.add (.const 1)))
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedPmacRealGame (q n) (A n))
        (saltedPmacRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hm, hA] with n hKn hmn hAn
    have hsqrt := airom_saltedPmacPRF_le_sqrt (q := q n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    exact AdaptivePRF.airom_prf_asymp_step (Tcard := 2 ^ m n) Fintype.card_pos hKn
      (Nat.pow_le_pow_right (by norm_num) hmn) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hsqrt)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedPMAC
