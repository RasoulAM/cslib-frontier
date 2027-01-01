/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.PRF
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Carter-Wegman-Shoup MAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for salted Carter-Wegman-Shoup universal-hash-then-RO MAC over any
`eps`-almost-universal hash family `h : KH -> M -> Digest` (hence any `eps`-AXU family via
`IsDeltaUniversalHash.isUniversalHash`) in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` via the generic
PRF-to-MAC reduction `Cslib.Crypto.AIROM.AdaptivePRF.bfrom_mac_of_prf_le` applied to
`bfrom_saltedCwmacPRF_le`, together with a junk-free `S = 0` pure-ROM corollary and a sharp
`Filter.Eventually` `Negligible` lift.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.bfrom_saltedCwmacMac_le`: unconditional `(P, T)`-`BF-ROM`
  EUF-CMA bound `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 * eps + 1 / |Tag|`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le_two`: multiplicative-factor-2 `AI-ROM`
  bound when `(S + slack) * ((q + 1) * (T + 2)) <= P` (also handling `P = 0` when `S = 0` and
  `slack <= 0`).
* `Cslib.Crypto.AIROM.SaltedCWMAC.airom_saltedCwmacMac_le_pure`: junk-free `S = 0` pure-ROM bound
  `((q + 2) * T) / |K| + (q + 1).choose 2 * eps + 1 / |Tag|` with no `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.SaltedCWMAC.negligible_airom_saltedCwmacMac`: asymptotic `Negligible`
  EUF-CMA security under sharp positive sufficient hypotheses on `q`, `T`, `S / (|Salt| * |K|)`,
  `1 / |K|`, `1 / |Tag|`, and `eps`.
-/

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Main `BF-ROM`, `AI-ROM`, Pure-ROM, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K KH M Digest Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
  [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

private theorem bfrom_saltedCwmacMac_zero_of_infinite
    {Salt K KH M Digest Tag State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
    [Infinite M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {P T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (O : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedCwmacMacExp h 0) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((0 + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((0 + 1).choose 2 : ℝ) * (ε : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  have : Nonempty M := Infinite.nonempty M
  let m₀ : M := Classical.arbitrary M
  let hfin (p : Salt × (CwmacDomain Salt K Digest → CwmacRange KH Tag)) :
      (ProbComp.eval ((B (p.1, none)).run fun x => pure (p.2 x))).support.Finite :=
    ProbComp.eval_support_finite _
  let S : Finset M := insert m₀ (Finset.univ.biUnion fun p =>
    (hfin p).toFinset.biUnion fun
      | .inr (m, _) => {m}
      | .inl _ => ∅)
  have hm₀ : m₀ ∈ S := Finset.mem_insert_self m₀ _
  let hS : KH → {m : M // m ∈ S} → Digest := fun kh m => h kh m.val
  have hhS : IsUniversalHash (PMF.uniformOfFintype KH) hS ε :=
    hh.precompose Subtype.coe_injective
  let BS : Salt × Option (Unit × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        (({m : M // m ∈ S} × Unit) ⊕ ({m : M // m ∈ S} × Tag)) := fun c =>
    match c.2 with
    | some _ => pure (Sum.inl (⟨m₀, hm₀⟩, ()))
    | none => do
      match ← B (c.1, none) with
      | Sum.inl _ => return Sum.inl (⟨m₀, hm₀⟩, ())
      | Sum.inr (m, t) =>
        if hm : m ∈ S then return Sum.inr (⟨m, hm⟩, t)
        else return Sum.inl (⟨m₀, hm₀⟩, ())
  have hBS : ∀ c, (BS c).IsQueryBounded T := by
    rintro ⟨a, _ | _⟩
    · refine ((hB (a, none)).bind (m := 0) fun resp => ?_).mono (by simp)
      cases resp with
      | inl _ => exact .pure _ 0
      | inr p =>
        dsimp only
        split_ifs <;> exact .pure _ 0
    · exact .pure _ T
  have hEq : bfromGame O (saltedCwmacMacExp h 0) B =
      bfromGame O (saltedCwmacMacExp hS 0) BS := by
    simp only [bfromGame, evalAgainstOracle, saltedCwmacMacExp,
      AdaptivePRF.saltedMacExperiment, run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind O.toPMF) (funext fun H =>
      congrArg (PMF.bind _) (funext fun a =>
        congrArg (PMF.bind _) (funext fun k => ?_)))
    simp only [AdaptivePRF.saltedMacLoop, BS, run_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.ext fun b => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun resp => ?_
    by_cases hmem : resp ∈ (ProbComp.eval ((B (a, none)).run fun x => pure (H x))).support
    · cases resp with
      | inl _ => simp [run_pure]
      | inr p =>
        have hpS : p.1 ∈ S := Finset.mem_insert_of_mem <|
          Finset.mem_biUnion.mpr ⟨(a, H), Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨Sum.inr p, (hfin (a, H)).mem_toFinset.mpr hmem,
              Finset.mem_singleton_self _⟩⟩
        simp [hpS, hS, cwmacQueryM]
    · have hz : ProbComp.eval ((B (a, none)).run fun x => pure (H x)) resp = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hmem)
      rw [hz, zero_mul, zero_mul]
  rw [hEq]
  exact AdaptivePRF.bfrom_mac_of_prf_le O (cwmacQueryM hS) BS hBS fun B' hB' =>
    bfrom_saltedCwmacPRF_le (q := 1) hS hhS O B' hB'

/-- **BF-ROM Salted Carter-Wegman-Shoup MAC EUF-CMA Bound.** Derived via
`AdaptivePRF.bfrom_mac_of_prf_le` from `bfrom_saltedCwmacPRF_le`. Holds unconditionally for all
`P, q, T : Nat` (including `P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, and `eps = 0`). -/
public theorem bfrom_saltedCwmacMac_le {P q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (O : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedCwmacMacExp h q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  rcases finite_or_infinite M with hM | hM
  · let := Fintype.ofFinite M
    exact AdaptivePRF.bfrom_mac_of_prf_le O (cwmacQueryM h) B hB fun B' hB' =>
      bfrom_saltedCwmacPRF_le (q := q + 1) h hh O B' hB'
  · rcases eq_or_ne q 0 with rfl | hq
    · have : Infinite M := hM
      exact bfrom_saltedCwmacMac_zero_of_infinite h hh O B hB
    · have : Infinite M := hM
      obtain ⟨m₁, m₂, hne, heq⟩ :=
        Finite.exists_ne_map_eq_of_infinite (fun m kh => h kh m : M → (KH → Digest))
      have hε1_enn : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞) :=
        hh.one_le_of_forall_eq hne (congrFun heq)
      have hε1 : (1 : ℝ) ≤ (ε : ℝ) := by
        exact_mod_cast (ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_one] using hε1_enn))
      have hch1 : (1 : ℝ) ≤ ((q + 1).choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 2 ≤ q + 1)
      have hprob : (Game.succProbability (bfromGame O (saltedCwmacMacExp h q) B) : ℝ) ≤ 1 :=
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
      have hprod : (1 : ℝ) ≤ ((q + 1).choose 2 : ℝ) * (ε : ℝ) := by nlinarith
      linarith [show (0 : ℝ) ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) by
          positivity,
        show (0 : ℝ) ≤ (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) by positivity,
        show (0 : ℝ) ≤ 1 / (Fintype.card Tag : ℝ) by positivity]

/-- **AI-ROM Salted Carter-Wegman-Shoup MAC EUF-CMA Bound.** Valid for all `P >= 1` and
`slack > 0`. -/
public theorem airom_saltedCwmacMac_le {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedCwmacMacExp h q)
    (fun _ hB => isQueryBounded_saltedCwmacMacExp h hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedCwmacMac_le h hh O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Carter-Wegman-Shoup MAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 2) <= P`.** Holds for arbitrary `slack : Real` (also handling
`P = 0` when `S = 0` and `slack <= 0`). -/
public theorem airom_saltedCwmacMac_le_two {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  AdaptivePRF.airom_search_le_two_of_le (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    (by positivity) (by positivity) hregime fun hP hslack =>
      airom_saltedCwmacMac_le h hh A hA hP hslack

/-- **Pure-ROM (`S = 0`) Salted Carter-Wegman-Shoup MAC EUF-CMA Corollary.** Junk-free bound with
no presampling budget `P` or `slack`. -/
public theorem airom_saltedCwmacMac_le_pure {q T : ℕ} {ε : ℝ≥0} (h : KH → M → Digest)
    (hh : IsUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) * (ε : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  let d : CwmacRange KH Tag := Classical.choice inferInstance
  let v : CwmacDomain Salt K Digest → CwmacRange KH Tag := fun _ => d
  let σ : BitString 0 := fun i => Fin.elim0 i
  rw [saltedCwmacMacGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ]
  have hb := bfrom_saltedCwmacMac_le (q := q) h hh
    (⟨∅, le_rfl, v⟩ : BitFixingOracle (CwmacDomain Salt K Digest) (CwmacRange KH Tag) 0)
    (A.online σ) (hA.online_bounded σ)
  simpa only [Nat.cast_zero, zero_div, zero_add] using hb

end MainBounds

private theorem cwmac_mac_negl_step {Salt K KH M Digest Tag State : Type} {S q T n : ℕ} {ε : ℝ≥0}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
    [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (h : KH → M → Digest) (hh : IsUniversalHash (PMF.uniformOfFintype KH) h (ε : ℝ≥0∞))
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedCwmacMacGame h q A) : ℝ) ≤
      ((2 * ((q + 1) * (T + 2)) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      ((2 * ((q + 1) * (T + 2) * (n + 1) + (q + 2) * T) : ℕ) : ℝ) * (Fintype.card K : ℝ)⁻¹ +
      ((2 * ((q + 1) * (q + 1)) : ℕ) : ℝ) * (ε : ℝ) +
      2 * (Fintype.card Tag : ℝ)⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P : ℕ := (S + (n + 1)) * ((q + 1) * (T + 2))
  have hb := airom_saltedCwmacMac_le_two h hh A hA (slack := ((n + 1 : ℕ) : ℝ))
    (P := P) (by
      dsimp only [P]
      push_cast
      rfl)
  have hSK_ge : (Fintype.card K : ℝ) ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast Fintype.card_pos (α := Salt))
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((q + 1) * (T + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (((q + 1) * (T + 2) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Fintype.card K : ℝ)⁻¹ := by
    rw [show (P : ℝ) = (((q + 1) * (T + 2) : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      dsimp only [P]
      push_cast
      ring, mul_div_assoc, add_div, mul_add, mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hSK_ge) (by positivity)
  have hch : (q + 1).choose 2 ≤ (q + 1) * (q + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : ((q + 1).choose 2 : ℝ) * (ε : ℝ) ≤ (((q + 1) * (q + 1) : ℕ) : ℝ) * (ε : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (NNReal.coe_nonneg ε)
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div,
    div_eq_mul_inv (a := (((q + 2) * T : ℕ) : ℝ))] at hb
  push_cast at hb ht1 ht3 ⊢
  linarith

/-- **Asymptotic `AI-ROM` Salted Carter-Wegman-Shoup MAC EUF-CMA Security.** Sharp lift requiring
only `PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * |K n|))`,
`Negligible (1 / |K n|)`, `Negligible (1 / |Tag n|)`, eventual `eps n`-universality of `h n`,
`Negligible eps`, and eventual `T n`-query boundedness of `A n`. -/
public theorem negligible_airom_saltedCwmacMac
    {Salt K KH M Digest Tag State : ℕ → Type} {S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (KH n)] [∀ n, Nonempty (KH n)]
    [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)] [∀ n, DecidableEq (Tag n)]
    (h : ∀ n, KH n → M n → Digest n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : Negligible (fun n => (Fintype.card (K n) : ℝ≥0)⁻¹))
    (hTag : Negligible (fun n => (Fintype.card (Tag n) : ℝ≥0)⁻¹))
    (hε_univ : ∀ᶠ n in Filter.atTop,
      IsUniversalHash (PMF.uniformOfFintype (KH n)) (h n) (ε n))
    (hε_neg : Negligible ε)
    (A : ∀ n, AIROMAdversary (CwmacDomain (Salt n) (K n) (Digest n)) (CwmacRange (KH n) (Tag n))
      (S n) (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ (M n × Tag n)))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedCwmacMacGame (h n) (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2))
  let p2 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2) * (n + 1) + (q n + 2) * T n)
  let p3 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (q n + 1))
  have hp1 : PolynomiallyBounded p1 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 2)))
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      ((((hq.add (.const 1)).mul (hT.add (.const 2))).mul
          (PolynomiallyBounded.id.add (.const 1))).add ((hq.add (.const 2)).mul hT))
  have hp3 : PolynomiallyBounded p3 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hq.add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedCwmacMacGame (h n) (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) * (Fintype.card (K n) : ℝ)⁻¹ +
          (p3 n : ℝ) * (ε n : ℝ) +
          2 * (Fintype.card (Tag n) : ℝ)⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hε_univ, hA] with n hεn hAn
    exact cwmac_mac_negl_step (h n) hεn (A n) hAn
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedCWMAC
