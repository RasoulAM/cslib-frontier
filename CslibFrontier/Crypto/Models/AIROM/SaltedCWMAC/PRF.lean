/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.Composition
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Carter-Wegman-Shoup MAC

This module proves adaptive `q`-query PRF distinguishing bounds for the salted Carter-Wegman-Shoup
universal-hash-then-RO MAC over any `eps`-almost-universal hash family `h : KH -> M -> Digest`
(and hence any `eps`-AXU family via `IsDeltaUniversalHash.isUniversalHash`) in both `(P, T)`-
`BF-ROM` and `(S, T)`-`AI-ROM`, together with a junk-free `S = 0` pure-ROM corollary, a balanced
square-root bound, and a sharp `Filter.Eventually` `Negligible` lift.

The key-hit decoupling step reuses `Cslib.Crypto.AIROM.bfrom_slice_avg_le`,
`Cslib.Crypto.AIROM.abs_plant_step_le`, `Cslib.Crypto.AIROM.sum_evalFlag_le`, and
`Cslib.Crypto.AIROM.AdaptivePRF.bfrom_salted_adv_eq_reindex`; the adaptive UHF-then-RO switching
step reuses `Cslib.Crypto.AIROM.advantage_compose_le` and
`Cslib.Crypto.AIROM.AdaptivePRF.uniformOracle_sum_split`; the fixed-oracle loop compilation reuses
`Cslib.Crypto.AIROM.AdaptivePRF.compilePrfLoop_spec`; and the `S = 0` pure-ROM lift reuses
`Cslib.Crypto.AIROM.airomGame_zero_advice_eq_bfromGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.bfrom_saltedCwmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 * eps` for all `P, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le_pure`: junk-free `S = 0` pure-ROM bound
  `((q + 1) * T) / |K| + q.choose 2 * eps` with no `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacPRF_le_sqrt`: balanced square-root `AI-ROM`
  bound valid for all `S, q, T : Nat` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.negligible_airom_saltedCwmacPRF`: asymptotic `Negligible` PRF
  security under sharp positive sufficient hypotheses on `q`, `T`, `S / (|Salt| * |K|)`, `1 / |K|`,
  and `eps`.
-/

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key-Hit Decoupling and `BF-ROM` PRF Bound -/

section BFROM

variable {Salt K KH M Digest Tag State : Type}

/-- Reindex `CwmacDomain Salt K Digest` as `Salt x K x (Unit + Digest)`. -/
private def cwmacEquiv :
    Salt × K × (Unit ⊕ Digest) ≃ CwmacDomain Salt K Digest where
  toFun
    | (a, k, .inl ()) => (a, .inl k)
    | (a, k, .inr d) => (a, .inr (k, d))
  invFun
    | (a, .inl k) => (a, k, .inl ())
    | (a, .inr (k, d)) => (a, k, .inr d)
  left_inv := by
    rintro ⟨_, _, ⟨⟩ | _⟩
    · rfl
    · rfl
  right_inv := by
    rintro ⟨_, _ | ⟨_, _⟩⟩
    · rfl
    · rfl

/-- Evaluate `MAC` from a detached `(a, k)`-slice table `f : Unit + Digest -> KH x Tag`. -/
private abbrev cwmacSliceEval (h : KH → M → Digest) (f : Unit ⊕ Digest → CwmacRange KH Tag)
    (m : M) : Tag :=
  (f (.inr (h (f (.inl ())).1 m))).2

private abbrev cwmacSpec (Salt K KH Digest Tag : Type) :=
  fun _ : Salt × K × (Unit ⊕ Digest) => CwmacRange KH Tag

private abbrev cwmacSim {α : Type}
    (p : ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) α) :
    ProbOracleComp (cwmacSpec Salt K KH Digest Tag) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query (cwmacEquiv.symm q)) p

private theorem eval_realLoop_plant_eq_pure [DecidableEq Salt] [DecidableEq K]
    (h : KH → M → Digest) (a : Salt) (k : K)
    (H : Salt × K × (Unit ⊕ Digest) → CwmacRange KH Tag)
    (f : Unit ⊕ Digest → CwmacRange KH Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (cwmacQueryM h a k) B r st).run
        fun x => pure (plantOracle a k H f (cwmacEquiv.symm x))) =
        ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (cwmacSliceEval h f m)) B r
          st).run fun x => pure (plantOracle a k H f (cwmacEquiv.symm x)))
  | 0, _ => by
    rw [AdaptivePRF.saltedPrfLoop, AdaptivePRF.saltedPrfLoop]
  | r' + 1, st => by
    rw [AdaptivePRF.saltedPrfLoop, AdaptivePRF.saltedPrfLoop]
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      simpa [cwmacQueryM, cwmacSliceEval, cwmacEquiv, plantOracle,
        run_bind, run_query, run_pure] using
        eval_realLoop_plant_eq_pure h a k H f B r' (some (p.2, cwmacSliceEval h f p.1))

private theorem uniformOracle_cwmac_split [Fintype KH] [Nonempty KH]
    [Fintype Digest] [DecidableEq Digest] [Fintype Tag] [Nonempty Tag] {α : Type}
    (g : KH → (Digest → Tag) → PMF α) :
    (uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag)).bind
      (fun f => g (f (.inl ())).1 (fun d => (f (.inr d)).2)) =
      (PMF.uniformOfFintype KH).bind fun kh =>
        (uniformOracle Digest Tag).bind fun fOut => g kh fOut := by
  rw [AdaptivePRF.uniformOracle_sum_split]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (uniformOracle Unit (KH × Tag)).map (fun fIn => (fIn ()).1) =
      PMF.uniformOfFintype KH := by
    rw [uniformOracle, show (fun fIn : Unit → KH × Tag => (fIn ()).1) =
        Prod.fst ∘ (Equiv.funUnique Unit (KH × Tag)) from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv, Probability.PMF.uniformOfFintype_prod_map_fst]
  have h2 : (uniformOracle Digest (KH × Tag)).map (fun fOut d => (fOut d).2) =
      uniformOracle Digest Tag := by
    rw [uniformOracle, uniformOracle,
      show (fun fOut : Digest → KH × Tag => fun d => (fOut d).2) =
        Prod.snd ∘ (Equiv.arrowProdEquivProdArrow ..) from rfl,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv,
      Probability.PMF.uniformOfFintype_prod_map_snd]
  rw [← h1, ← h2]
  simp [PMF.bind_map, Function.comp_def]

/-- **BF-ROM Salted Carter-Wegman-Shoup MAC PRF Bound.** Holds unconditionally for all
`P, q, T : Nat` (including `P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, and `eps = 0`) and any
`eps`-almost-universal hash family `h` (including any `eps`-AXU family via
`IsDeltaUniversalHash.isUniversalHash`). -/
public theorem bfrom_saltedCwmacPRF_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    {P q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (O : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCwmacRealExp h q) B)
      (bfromGame O (saltedCwmacRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) * (ε : ℝ) := by
  rw [show bfromGame O (saltedCwmacRealExp h q) B = evalAgainstOracle O.toPMF
        (AdaptivePRF.saltedPrfRealExperiment (cwmacQueryM h) q B) from rfl,
      show bfromGame O (saltedCwmacRandExp q) B = evalAgainstOracle O.toPMF
        (AdaptivePRF.saltedPrfRandExperiment q B) from rfl,
      AdaptivePRF.saltedPrfRealExperiment, AdaptivePRF.saltedPrfRandExperiment,
      AdaptivePRF.bfrom_salted_adv_eq_reindex cwmacEquiv O]
  let prog (a : Salt) (f : Unit ⊕ Digest → CwmacRange KH Tag) :=
    AdaptivePRF.saltedPrfLoop a (fun m => pure (cwmacSliceEval h f m)) B q none
  refine bfrom_slice_avg_le (O.reindex cwmacEquiv)
    (fun a k H' => Pr[(AdaptivePRF.saltedPrfLoop a (cwmacQueryM h a k) B q none).run
      fun x => pure (H' (cwmacEquiv.symm x))])
    (fun a H' f => Pr[(prog a f).run fun x => pure (H' (cwmacEquiv.symm x))])
    (fun a k H' f => Pr[evalFlag H' a k false (cwmacSim (prog a f)) fun _ => pure false])
    (fun a H' => Pr[(PMF.uniformOfFintype (M → Tag)).bind fun rf =>
      ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B q none).run
        fun x => pure (H' (cwmacEquiv.symm x)))])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H' f => by
      rw [congrArg (fun μ => (μ true).toReal) (eval_realLoop_plant_eq_pure h a k H' f B q none)]
      simpa only [cwmacSim, bind_pure, run_simulate, run_query] using
        abs_plant_step_le H' f a k pure pure (fun _ => pure false) (p := cwmacSim (prog a f))
          fun _ => by simp [run_pure])
    (fun a H' f => by
      have hq : (prog a f).IsQueryBounded ((q + 1) * T) := by
        simpa [prog] using
          AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a (fun _ => .pure _ 0) hB q none
      simpa only [zero_add] using sum_evalFlag_le H' a
        (hq.simulate fun q => .query (cwmacEquiv.symm q)) (fun _ _ => pure false) (C := 0)
        (by simp))
    (err := (q.choose 2 : ℝ) * (ε : ℝ)) fun a H' => ?_
  have hspec := AdaptivePRF.compilePrfLoop_spec (H' ∘ cwmacEquiv.symm) a B q none
  let comp := AdaptivePRF.compilePrfLoop (H' ∘ cwmacEquiv.symm) a B q none
  have hsp := uniformOracle_cwmac_split
    (g := fun kh fOut => ProbComp.eval (comp.run fun m => pure (fOut (h kh m))))
  rw [show ∑ f, (uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag) f).toReal *
        Pr[(prog a f).run fun x => pure (H' (cwmacEquiv.symm x))] =
        (Game.succProbability ((PMF.uniformOfFintype KH).bind fun kh =>
          (uniformOracle Digest Tag).bind fun fOut =>
            ProbComp.eval (comp.run fun m => pure (fOut (h kh m)))) : ℝ) by
      rw [Game.coe_succProbability, ← hsp, Probability.PMF.bind_apply_toReal]
      exact Finset.sum_congr rfl fun f _ => congrArg
        ((uniformOracle (Unit ⊕ Digest) (CwmacRange KH Tag) f).toReal * ·)
        (congrArg (fun μ => (μ true).toReal) (hspec.2 (cwmacSliceEval h f))),
    show Pr[(PMF.uniformOfFintype (M → Tag)).bind fun rf =>
          ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B q none).run
            fun x => pure (H' (cwmacEquiv.symm x)))] =
        (Game.succProbability ((uniformOracle M Tag).bind fun rf =>
          ProbComp.eval (comp.run fun m => pure (rf m))) : ℝ) from
      congrArg (fun μ => (μ true).toReal) (congrArg (PMF.bind _) (funext fun rf => hspec.2 rf)),
    ← Game.coe_advantage]
  exact advantage_compose_le (PMF.uniformOfFintype KH) h hh _ hspec.1

end BFROM

/-! ### `AI-ROM`, Pure-ROM, and Asymptotic PRF Bounds -/

section AIROM

variable {Salt K KH M Digest Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]

/-- **AI-ROM Salted Carter-Wegman-Shoup MAC PRF Bound.** Valid for all `P >= 1` and `slack > 0`. -/
public theorem airom_saltedCwmacPRF_le {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) * (ε : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedCwmacRealExp h q) (saltedCwmacRandExp q)
    (fun _ hB => isQueryBounded_saltedCwmacRealExp h hB)
    (fun _ hB => (isQueryBounded_saltedCwmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedCwmacPRF_le h hh O (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) Salted Carter-Wegman-Shoup MAC PRF Corollary.** Junk-free bound with no
presampling budget `P` or `slack`. -/
public theorem airom_saltedCwmacPRF_le_pure {q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q.choose 2 : ℝ) * (ε : ℝ) := by
  let d : CwmacRange KH Tag := Classical.choice inferInstance
  let v : CwmacDomain Salt K Digest → CwmacRange KH Tag := fun _ => d
  let σ : BitString 0 := fun i => Fin.elim0 i
  rw [saltedCwmacRealGame, saltedCwmacRandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ]
  have hb := bfrom_saltedCwmacPRF_le (q := q) h hh
    (⟨∅, le_rfl, v⟩ : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0)
    (A.online σ) (hA.online_bounded σ)
  simpa only [Nat.cast_zero, zero_div, zero_add] using hb

/-- **Balanced Square-Root `AI-ROM` Salted Carter-Wegman-Shoup MAC PRF Bound.** Valid for all
`S, q, T : Nat` and `slack > 0`. -/
public theorem airom_saltedCwmacPRF_le_sqrt {S q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) * (ε : ℝ) + (2 : ℝ) ^ (-slack) := by
  have hb := airom_sqrt_of_exp_le
    (adv := (Game.advantage (saltedCwmacRealGame h q A) (saltedCwmacRandGame q A) : ℝ))
    (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))
    (num := ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q.choose 2 : ℝ) * (ε : ℝ))
    (slack := slack) (by positivity) (by positivity) fun P hP => by
      have hp := airom_saltedCwmacPRF_le (q := q) (P := P) h hh A hA hP hslack
      have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  linarith

end AIROM

private theorem cwmac_prf_asymp_step {S q T Scard Kcard n : ℕ} {ε adv : ℝ}
    (hS_pos : 0 < Scard) (hK_pos : 0 < Kcard) (hε : 0 ≤ ε)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) * ε + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) * (Kcard : ℝ)⁻¹) * (((q + 1) * T + 2 * q : ℕ) : ℝ)) +
      ((1 + (q + 1) * T : ℕ) : ℝ) * (Kcard : ℝ)⁻¹ +
      ((q * q : ℕ) : ℝ) * ε + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hScard_ge : (1 : ℝ) ≤ (Scard : ℝ) := by exact_mod_cast hS_pos
  have hSK_ge : (Kcard : ℝ) ≤ (Scard : ℝ) * (Kcard : ℝ) :=
    le_mul_of_one_le_left (by positivity) hScard_ge
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) * (Kcard : ℝ)⁻¹) *
        (((q + 1) * T + 2 * q : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul, ← one_div,
      mul_one_div]
    gcongr
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ (Kcard : ℝ)⁻¹ := by
    rw [← one_div]
    gcongr
  have hch : q.choose 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : (q.choose 2 : ℝ) * ε ≤ ((q * q : ℕ) : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hch) hε
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  have hlin : (Kcard : ℝ)⁻¹ + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) =
      ((1 + (q + 1) * T : ℕ) : ℝ) * (Kcard : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted Carter-Wegman-Shoup MAC PRF Security.** Sharp lift requiring only
`PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * |K n|))`,
`Negligible (1 / |K n|)`, eventual `eps n`-universality of `h n`, `Negligible eps`, and eventual
`T n`-query boundedness of `A n`. -/
public theorem negligible_airom_saltedCwmacPRF
    {Salt K KH M Digest Tag State : ℕ → Type} {S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (KH n)] [∀ n, Nonempty (KH n)]
    [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    (h : ∀ n, KH n → M n → Digest n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : Negligible (fun n => (Fintype.card (K n) : ℝ≥0)⁻¹))
    (hε_univ : ∀ᶠ n in Filter.atTop,
      IsUniversalHash (PMF.uniformOfFintype (KH n)) (h n) (ε n))
    (hε_neg : Negligible ε)
    (A : ∀ n, AIROMAdversary (CwmacDomain (Salt n) (K n) (Digest n)) (CwmacRange (KH n) (Tag n))
      (S n) (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ Bool))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCwmacRealGame (h n) (q n) (A n))
      (saltedCwmacRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + 2 * q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n
  let poly3 : ℕ → ℕ := fun n => q n * q n
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add ((PolynomiallyBounded.const 2).mul hq)
  have hpoly2 : PolynomiallyBounded poly2 :=
    (PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)
  have hpoly3 : PolynomiallyBounded poly3 := hq.mul hq
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedCwmacRealGame (h n) (q n) (A n))
        (saltedCwmacRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) * (Fintype.card (K n) : ℝ)⁻¹) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) * (Fintype.card (K n) : ℝ)⁻¹ +
        (poly3 n : ℝ) * (ε n : ℝ) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hε_univ, hA] with n hεn hAn
    exact cwmac_prf_asymp_step Fintype.card_pos Fintype.card_pos (NNReal.coe_nonneg (ε n))
      (airom_saltedCwmacPRF_le_sqrt (q := q n) (h n) hεn (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedCWMAC
