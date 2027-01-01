/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Generic uniform nonzero sampling and conditioning bounds

Defines `sampleNonzero α` (uniform over nonzero elements of a finite type `α` with `0`, returning
`0` when `α` is a subsingleton), bounded-trial rejection selection `firstNonzero`, and the
approximate nonzero bit-word sampler `sampleApproxNonzeroBits`, together with exact support,
equivariance, bounded-trial `CloseTo` approximation, `Game.advantage` conditioning bounds, and
generic row-0 coordinate-hybrid advantage identities shared across LWE and Module-LWE reductions.

## Main definitions

* `Cslib.Probability.sampleNonzero`: uniform sampler over nonzero elements of a finite type `α`.
* `Cslib.Probability.firstNonzero`: first element of a list failing an `isZero` predicate.
* `Cslib.Probability.sampleApproxNonzeroBits`: `trials`-trial approximate nonzero `len`-bit word
  sampler.

## Main results

* `Cslib.Probability.eval_sampleNonzero_of_forall_eq_zero`,
  `Cslib.Probability.eval_sampleNonzero_map_equiv`,
  `Cslib.Probability.mem_support_sampleNonzero_iff`: law, zero-preserving bijection equivariance,
  and support of `sampleNonzero`.
* `Cslib.Probability.closeTo_replicate_firstNonzero`: `t`-trial bounded rejection closeness
  `t * ε + (2⁻¹) ^ t` to `sampleNonzero α`.
* `Cslib.Probability.length_of_mem_support_sampleApproxNonzeroBits`: every supported output of
  `sampleApproxNonzeroBits len trials` has exact length `len`.
* `Cslib.Probability.advantage_sampleNonzero_bind_le`,
  `Cslib.Probability.advantage_sampleNonzero_bind_mask_le`,
  `Cslib.Probability.advantage_sampleNonzero_pair_le`: conditioning `Game.advantage` bounds
  when replacing uniform draws by `sampleNonzero`.
* `Cslib.Probability.advantage_row0_hybrid_sum_le`,
  `Cslib.Probability.advantage_row0_uniformHybrid_eq`: row-0 zero-secret coordinate-hybrid
  bounds and identities for summed and uniformly sampled hybrid index `j`.
-/

public section

namespace Cslib.Probability

open Cslib Cslib.Crypto
open scoped BigOperators NNReal ENNReal

/-- Sample uniformly from the nonzero elements of a finite type `α` with `0`, returning `0` when
`α` has no nonzero element (`Fintype.card α ≤ 1`). -/
@[expose] noncomputable def sampleNonzero (α : Type) [Fintype α] [DecidableEq α] [Zero α] :
    ProbComp α :=
  if h : ∃ x : α, x ≠ 0 then
    have : Nonempty {x : α // x ≠ 0} := ⟨⟨h.choose, h.choose_spec⟩⟩
    Subtype.val <$> ProbComp.uniform {x : α // x ≠ 0}
  else pure 0

private theorem eval_sampleNonzero_of_exists {α : Type} [Fintype α] [DecidableEq α] [Zero α]
    (h : ∃ x : α, x ≠ 0) :
    ProbComp.eval (sampleNonzero α) =
      PMF.uniformOfFinset (Finset.univ.erase (0 : α))
        (let ⟨x, hx⟩ := h; ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩) := by
  have : Nonempty {x : α // x ≠ 0} := ⟨⟨h.choose, h.choose_spec⟩⟩
  have : Nonempty ↥(Finset.univ.erase (0 : α)) :=
    ⟨⟨h.choose, Finset.mem_erase.mpr ⟨h.choose_spec, Finset.mem_univ _⟩⟩⟩
  let e : {x : α // x ≠ 0} ≃ {x : α // x ∈ Finset.univ.erase (0 : α)} :=
    Equiv.subtypeEquivRight fun x => by simp
  simp only [sampleNonzero, dite_eq_left h, ProbComp.eval_map, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_finset_map_val]
  relabel_uniform e

/-- When `α` has no nonzero element, `sampleNonzero α` agrees with `PMF.uniformOfFintype α`. -/
theorem eval_sampleNonzero_of_forall_eq_zero {α : Type} [Fintype α] [DecidableEq α] [Zero α]
    (h : ∀ x : α, x = 0) :
    ProbComp.eval (sampleNonzero α) = PMF.uniformOfFintype α := by
  have hne : ¬ ∃ x : α, x ≠ 0 := fun ⟨x, hx⟩ => hx (h x)
  have hcard : Fintype.card α = 1 := by
    have : Unique α := ⟨⟨0⟩, h⟩
    exact Fintype.card_unique
  simp only [sampleNonzero, dite_eq_right hne, ProbComp.eval_pure]
  ext x
  rw [h x, PMF.pure_apply_self, PMF.uniformOfFintype_apply, hcard, Nat.cast_one, inv_one]

/-- Mapping `sampleNonzero α` along a bijection preserving `0` gives `sampleNonzero β`. -/
theorem eval_sampleNonzero_map_equiv {α β : Type} [Fintype α] [DecidableEq α] [Zero α]
    [Fintype β] [DecidableEq β] [Zero β] (e : α ≃ β) (h0 : e 0 = 0) :
    (ProbComp.eval (sampleNonzero α)).map e = ProbComp.eval (sampleNonzero β) := by
  by_cases h : ∃ x : α, x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    have h' : ∃ x : α, x ≠ 0 := ⟨x₀, hx₀⟩
    have hb : ∃ y : β, y ≠ 0 := ⟨e x₀, fun he => hx₀ (e.injective (he.trans h0.symm))⟩
    have : Nonempty {x : α // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
    have : Nonempty {y : β // y ≠ 0} := ⟨⟨hb.choose, hb.choose_spec⟩⟩
    let es : {x : α // x ≠ 0} ≃ {y : β // y ≠ 0} :=
      Equiv.subtypeEquiv e fun x =>
        ⟨fun hx he => hx (e.injective (he.trans h0.symm)), fun hy hx => hy (hx ▸ h0)⟩
    simp only [sampleNonzero, dite_eq_left h', dite_eq_left hb, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.map_comp]
    relabel_uniform es
  · push Not at h
    have hb : ∀ y : β, y = 0 := fun y => by rw [← e.apply_symm_apply y, h (e.symm y), h0]
    rw [eval_sampleNonzero_of_forall_eq_zero h, eval_sampleNonzero_of_forall_eq_zero hb,
      PMF.uniformOfFintype_map_equiv]

/-- When `α` has a nonzero element, the support of `sampleNonzero α` is `{x : α | x ≠ 0}`. -/
theorem mem_support_sampleNonzero_iff {α : Type} [Fintype α] [DecidableEq α] [Zero α]
    (h : ∃ x : α, x ≠ 0) (x : α) :
    x ∈ (ProbComp.eval (sampleNonzero α)).support ↔ x ≠ 0 := by
  rw [eval_sampleNonzero_of_exists h, PMF.mem_support_uniformOfFinset_iff]
  simp

private theorem succProbability_uniform_eq_mix {α : Type} [Fintype α] [DecidableEq α] [Zero α]
    (h : ∃ x : α, x ≠ 0) (f : α → Game) :
    (Game.succProbability ((PMF.uniformOfFintype α).bind f) : ℝ) =
      (Fintype.card α : ℝ)⁻¹ * Game.succProbability (f 0) +
        (((Fintype.card α - 1 : ℕ) : ℝ) / Fintype.card α) *
          Game.succProbability ((ProbComp.eval (sampleNonzero α)).bind f) := by
  obtain ⟨x, hx⟩ := h
  have hcard : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨x, 0, hx⟩
  have hN0 : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card α ≠ 0)
  have hN1 : ((Fintype.card α - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α - 1 ≠ 0)
  have herase : (Finset.univ.erase (0 : α)).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hnz : (Game.succProbability ((ProbComp.eval (sampleNonzero α)).bind f) : ℝ) =
      ((Fintype.card α - 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : α), (f a true).toReal := by
    rw [Game.coe_succProbability, eval_sampleNonzero_of_exists ⟨x, hx⟩, PMF.bind_apply_toReal]
    simp only [PMF.uniformOfFinset_apply, herase]
    ennreal_to_real
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  rw [Game.coe_succProbability, PMF.bind_apply_toReal, hnz]
  simp only [PMF.uniformOfFintype_apply]
  ennreal_to_real
  rw [← Finset.mul_sum,
    ← Finset.add_sum_erase Finset.univ (fun a => (f a true).toReal) (Finset.mem_univ 0),
    mul_add, Game.coe_succProbability]
  congr 1
  field_simp [hN0, hN1]

private theorem half_le_pred_div {n : ℕ} (hn : 1 < n) :
    (1 : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) / n := by
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (by omega : 0 < n))]
  have h : n ≤ 2 * (n - 1) := by omega
  cast_linarith [h]

/-- Conditioning a uniform finite draw on `x ≠ 0` preserves indistinguishability against any target
game `u` up to a factor of `2` plus the `|α|⁻¹`-weighted zero-point advantage. -/
theorem advantage_sampleNonzero_bind_le {α : Type} [Fintype α] [DecidableEq α] [Zero α]
    (f : α → Game) (u : Game) :
    Game.advantage ((ProbComp.eval (sampleNonzero α)).bind f) u ≤
      2 * (Game.advantage ((PMF.uniformOfFintype α).bind f) u +
        (Fintype.card α : ℝ≥0)⁻¹ * Game.advantage (f 0) u) := by
  by_cases h : ∃ x : α, x ≠ 0
  · obtain ⟨x, hx⟩ := h
    have hcard : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨x, 0, hx⟩
    have hNpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    have h1 : (Fintype.card α : ℝ)⁻¹ + ((Fintype.card α - 1 : ℕ) : ℝ) / Fintype.card α = 1 := by
      field_simp [hNpos.ne']
      exact_mod_cast (by omega : 1 + (Fintype.card α - 1) = Fintype.card α)
    have hgap : (((Fintype.card α - 1 : ℕ) : ℝ) / Fintype.card α) *
        ((Game.succProbability ((ProbComp.eval (sampleNonzero α)).bind f) : ℝ) -
          Game.succProbability u) =
        ((Game.succProbability ((PMF.uniformOfFintype α).bind f) : ℝ) - Game.succProbability u) -
          (Fintype.card α : ℝ)⁻¹ * ((Game.succProbability (f 0) : ℝ) - Game.succProbability u) := by
      have hm := succProbability_uniform_eq_mix ⟨x, hx⟩ f
      have hu : (Game.succProbability u : ℝ) =
          (Fintype.card α : ℝ)⁻¹ * Game.succProbability u +
            (((Fintype.card α - 1 : ℕ) : ℝ) / Fintype.card α) * Game.succProbability u := by
        rw [← add_mul, h1, one_mul]
      linarith
    rw [← NNReal.coe_le_coe]
    push_cast [Game.coe_advantage, NNReal.dist_eq, Game.coe_succProbability]
    have habs := congrArg abs hgap
    rw [abs_mul, abs_of_nonneg (by positivity)] at habs
    have htri : |(Game.succProbability ((PMF.uniformOfFintype α).bind f) : ℝ) -
        Game.succProbability u -
        (Fintype.card α : ℝ)⁻¹ * ((Game.succProbability (f 0) : ℝ) - Game.succProbability u)| ≤
        |(Game.succProbability ((PMF.uniformOfFintype α).bind f) : ℝ) - Game.succProbability u| +
          (Fintype.card α : ℝ)⁻¹ * |(Game.succProbability (f 0) : ℝ) - Game.succProbability u| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (a := (Fintype.card α : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hhalf := (mul_le_mul_of_nonneg_right (half_le_pred_div hcard) (abs_nonneg _)).trans
      (habs.le.trans htri)
    simp only [Game.coe_succProbability] at hhalf
    linarith
  · push Not at h
    rw [eval_sampleNonzero_of_forall_eq_zero h]
    exact le_self_add.trans (le_mul_of_one_le_left bot_le (by norm_num))

/-- Public zero-masking bound for `sampleNonzero α`: masking `x = 0` to `PMF.pure false` in a
uniform draw loses at most a factor of `2` in distinguishing advantage. -/
theorem advantage_sampleNonzero_bind_mask_le {α : Type} [Fintype α] [DecidableEq α] [Zero α]
    (h : ∃ x : α, x ≠ 0) (f g : α → Game) :
    Game.advantage ((ProbComp.eval (sampleNonzero α)).bind f)
        ((ProbComp.eval (sampleNonzero α)).bind g) ≤
      2 * Game.advantage
        ((PMF.uniformOfFintype α).bind fun x => if x = 0 then PMF.pure false else f x)
        ((PMF.uniformOfFintype α).bind fun x => if x = 0 then PMF.pure false else g x) := by
  obtain ⟨x₀, hx₀⟩ := h
  have hcard : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨x₀, 0, hx₀⟩
  have hmask (k : α → Game) :
      (Game.succProbability ((PMF.uniformOfFintype α).bind
        fun x => if x = 0 then PMF.pure false else k x) : ℝ) =
      (((Fintype.card α - 1 : ℕ) : ℝ) / Fintype.card α) *
        Game.succProbability ((ProbComp.eval (sampleNonzero α)).bind k) := by
    have hm := succProbability_uniform_eq_mix ⟨x₀, hx₀⟩
      (fun x => if x = 0 then PMF.pure false else k x)
    have hnz : (ProbComp.eval (sampleNonzero α)).bind
        (fun x => if x = 0 then PMF.pure false else k x) =
        (ProbComp.eval (sampleNonzero α)).bind k :=
      PMF.bind_congr_on_support _ _ _ fun x hx =>
        ite_eq_right ((mem_support_sampleNonzero_iff ⟨x₀, hx₀⟩ x).mp hx)
    simp only [↓reduceIte, Game.succProbability_pure_false, NNReal.coe_zero, mul_zero, zero_add,
      hnz] at hm
    exact hm
  have heq :
      Game.advantage
        ((PMF.uniformOfFintype α).bind fun x => if x = 0 then PMF.pure false else f x)
        ((PMF.uniformOfFintype α).bind fun x => if x = 0 then PMF.pure false else g x) =
      (((Fintype.card α - 1 : ℕ) : ℝ≥0) / Fintype.card α) *
        Game.advantage ((ProbComp.eval (sampleNonzero α)).bind f)
          ((ProbComp.eval (sampleNonzero α)).bind g) :=
    Game.advantage_eq_mul_of_sub_eq (by
      rw [hmask f, hmask g, ← mul_sub, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast])
  rw [← NNReal.coe_le_coe, heq, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_natCast]
  have hcoef := half_le_pred_div hcard
  have hpos : (0 : ℝ) ≤ Game.advantage ((ProbComp.eval (sampleNonzero α)).bind f)
      ((ProbComp.eval (sampleNonzero α)).bind g) := NNReal.coe_nonneg _
  nlinarith

/-- Two-stage nonzero conditioning: conditioning both a public parameter `x : α` and secret `s : S`
to be nonzero (while masking `x = 0` to `PMF.pure false`) costs at most `4` times the
uniform-`(x, s)` advantage plus the `|S|⁻¹`-weighted zero-secret advantage. -/
theorem advantage_sampleNonzero_pair_le {α S : Type} [Fintype α] [DecidableEq α] [Zero α]
    [Fintype S] [DecidableEq S] [Zero S]
    (hA : ∃ x : α, x ≠ 0) (f : α → S → Game) (u : α → Game) (fm : α → S → Game) (um : α → Game)
    (hfm : ∀ x s, fm x s = if x = 0 then PMF.pure false else f x s)
    (hum : ∀ x, um x = if x = 0 then PMF.pure false else u x) :
    Game.advantage
        ((ProbComp.eval (sampleNonzero α)).bind fun x =>
          (ProbComp.eval (sampleNonzero S)).bind fun s => f x s)
        ((ProbComp.eval (sampleNonzero α)).bind u) ≤
      4 * (Game.advantage
            ((PMF.uniformOfFintype α).bind fun x =>
              (PMF.uniformOfFintype S).bind fun s => fm x s)
            ((PMF.uniformOfFintype α).bind um) +
          (Fintype.card S : ℝ≥0)⁻¹ * Game.advantage
            ((PMF.uniformOfFintype α).bind fun x => fm x 0)
            ((PMF.uniformOfFintype α).bind um)) := by
  have h1 := advantage_sampleNonzero_bind_mask_le hA
    (fun x => (ProbComp.eval (sampleNonzero S)).bind fun s => f x s) u
  have hbind (x : α) : (if x = 0 then PMF.pure false else
      (ProbComp.eval (sampleNonzero S)).bind fun s => f x s) =
      (ProbComp.eval (sampleNonzero S)).bind fun s => fm x s := by
    by_cases hx : x = 0 <;> simp [hfm, hx, PMF.bind_const]
  simp only [hbind, ← hum] at h1
  rw [PMF.bind_comm (PMF.uniformOfFintype α)] at h1
  have h2 := advantage_sampleNonzero_bind_le
    (fun s => (PMF.uniformOfFintype α).bind fun x => fm x s) ((PMF.uniformOfFintype α).bind um)
  rw [PMF.bind_comm (PMF.uniformOfFintype S)] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left (a := (2 : ℝ≥0)) h2 bot_le).trans_eq ?_)
  rw [← mul_assoc]
  norm_num

/-- Select the first element `x` in `xs` with `isZero x = false`, or `fallback` if none exists. -/
@[expose] def firstNonzero {α : Type} (isZero : α → Bool) (fallback : α) (xs : List α) : α :=
  (xs.find? fun x => !isZero x).getD fallback

private theorem firstNonzero_cons {α : Type} (isZero : α → Bool) (fallback x : α) (xs : List α) :
    firstNonzero isZero fallback (x :: xs) =
      if isZero x then firstNonzero isZero fallback xs else x := by
  unfold firstNonzero
  cases hx : isZero x <;> simp [hx]

private theorem closeTo_replicate_uniform_firstNonzero {α : Type} [Fintype α] [DecidableEq α]
    [Zero α] (fallback : α) (t : ℕ) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate t (ProbComp.uniform α))).map
        (firstNonzero (fun a : α => decide (a = 0)) fallback))
      (ProbComp.eval (sampleNonzero α)) ((2 : ℝ≥0)⁻¹ ^ t) := by
  let μ n := (ProbComp.eval (OracleComp.replicate n (ProbComp.uniform α))).map
    (firstNonzero (fun a : α => decide (a = 0)) fallback)
  by_cases h : ∃ x : α, x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    have hcard : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨x₀, 0, hx₀⟩
    let p : ℝ≥0 := (Fintype.card α : ℝ≥0)⁻¹
    let q : ℝ≥0 := ((Fintype.card α - 1 : ℕ) : ℝ≥0)⁻¹
    have hp_le : p ≤ (2 : ℝ≥0)⁻¹ := inv_anti₀ two_pos (by exact_mod_cast hcard)
    have hrec (n : ℕ) : (1 - p ^ (n + 1) : ℝ≥0) * q = p * ((1 - p ^ n : ℝ≥0) * q) + p := by
      rw [← NNReal.coe_inj]
      simp only [p, q, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
        NNReal.coe_sub (pow_le_one₀ bot_le (hp_le.trans (by norm_num))), NNReal.coe_natCast,
        NNReal.coe_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
      rw [pow_succ']
      field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
        sub_ne_zero.mpr (by exact_mod_cast hcard.ne' : (Fintype.card α : ℝ) ≠ 1)]
      ring
    refine (CloseTo.of_one_sub_mul_le fun a => ?_).mono (by
      simpa only [← ENNReal.coe_pow] using ENNReal.coe_le_coe.mpr (pow_le_pow_left₀ bot_le hp_le t))
    by_cases ha : a = 0
    · simp [ha, eval_sampleNonzero_of_exists ⟨x₀, hx₀⟩, PMF.uniformOfFinset_apply]
    · have hlb : ∀ n, ((1 - p ^ n : ℝ≥0) : ℝ≥0∞) * (q : ℝ≥0∞) ≤ μ n a :=
        Nat.rec (by simp) fun n ih => by
          rw [show μ (n + 1) a = (p : ℝ≥0∞) * μ n a + (p : ℝ≥0∞) by
              simp only [μ, OracleComp.replicate_succ, firstNonzero_cons, PMF.map_bind,
                PMF.bind_apply, tsum_fintype, pmf_norm, PMF.map_comp, Function.comp_def]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : α)),
                Finset.sum_eq_single a (fun x hx hxa => by
                  simp [(Finset.mem_erase.mp hx).1, PMF.map, PMF.pure_apply_of_ne _ _ hxa.symm])
                (fun h => (h (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)).elim)]
              simp [p, ha, PMF.map, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)],
            ← ENNReal.coe_mul, hrec n, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left ih bot_le) le_rfl
      simpa only [q, eval_sampleNonzero_of_exists ⟨x₀, hx₀⟩, PMF.uniformOfFinset_apply,
        Finset.mem_erase, ha, ne_eq, not_false_eq_true, Finset.mem_univ, and_self, ↓reduceIte,
        Finset.card_erase_of_mem, Finset.card_univ, ENNReal.coe_natCast, ENNReal.coe_sub,
        ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega : Fintype.card α - 1 ≠ 0))] using hlb t
  · have h0 : ∀ x : α, x = 0 := fun x => of_not_not fun hx => h ⟨x, hx⟩
    have : Unique α := ⟨⟨0⟩, h0⟩
    exact (show μ t = ProbComp.eval (sampleNonzero α) from PMF.ext fun x => by
      simp [μ, show firstNonzero _ fallback = fun _ => 0 from funext fun _ => h0 _, h0 x,
        eval_sampleNonzero_of_forall_eq_zero h0, PMF.uniformOfFintype_apply, Fintype.card_unique]) ▸
      (CloseTo.refl _).mono bot_le

/-- Selecting the first nonzero element from `t` independent trials of an `ε`-approximate uniform
sampler is within `t * ε + (2⁻¹) ^ t` of `sampleNonzero α`. -/
theorem closeTo_replicate_firstNonzero {α β : Type} [Fintype α] [DecidableEq α] [Zero α]
    (samp : ProbComp β) (dec : β → α) (isZero : β → Bool) (fallback : β) (ε : ℝ≥0) (t : ℕ)
    (hclose : CloseTo ((ProbComp.eval samp).map dec) (PMF.uniformOfFintype α) ε)
    (hzero : ∀ b ∈ (ProbComp.eval samp).support, isZero b = decide (dec b = 0)) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate t samp)).map
        (fun xs => dec (firstNonzero isZero fallback xs)))
      (ProbComp.eval (sampleNonzero α))
      (((t : ℝ≥0) * ε + (2 : ℝ≥0)⁻¹ ^ t : ℝ≥0)) := by
  have hmap : ∀ xs, (∀ b ∈ xs, b ∈ (ProbComp.eval samp).support) →
      dec (firstNonzero isZero fallback xs) =
        firstNonzero (fun a : α => decide (a = 0)) (dec fallback) (xs.map dec) :=
    fun xs => List.recOn xs (fun _ => rfl) fun b bs ih hm => by
      rw [List.map_cons, firstNonzero_cons, firstNonzero_cons, hzero b (hm b List.mem_cons_self)]
      by_cases hb : dec b = 0 <;> simp [hb, ih fun x hx => hm x (List.mem_cons_of_mem b hx)]
  rw [show (ProbComp.eval (OracleComp.replicate t samp)).map _ =
        ((ProbComp.eval (OracleComp.replicate t samp)).map (List.map dec)).map
          (firstNonzero (fun a : α => decide (a = 0)) (dec fallback)) from
      (PMF.map_comp ..).symm ▸ PMF.map_congr_on_support _ _ _ fun xs hxs =>
        hmap xs ((ProbComp.mem_support_replicate_iff t samp xs).mp hxs).2,
    ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow, ← ProbComp.eval_map,
    ← OracleComp.replicate_map, ProbComp.eval_replicate_iid, ProbComp.eval_map]
  exact (((hclose.iid t).map List.ofFn).map _).trans <| by
    simpa only [← ProbComp.eval_replicate_iid, ← ProbComp.eval_uniform] using
      closeTo_replicate_uniform_firstNonzero (dec fallback) t

/-- Bounded-trial approximate nonzero bit-word sampler: draws `trials` uniform `len`-bit words and
returns the first containing a `true` bit, falling back to `Cslib.BitString.lowBits len 1`. -/
@[expose] noncomputable def sampleApproxNonzeroBits (len trials : ℕ) : ProbComp (List Bool) :=
  firstNonzero (fun word : List Bool => !word.any id) (Cslib.BitString.lowBits len 1) <$>
    OracleComp.replicate trials (BitString.sampleList len)

/-- Every supported output of `sampleApproxNonzeroBits len trials` has exact length `len`. -/
theorem length_of_mem_support_sampleApproxNonzeroBits {len trials : ℕ} {bs : List Bool}
    (hbs : bs ∈ (ProbComp.eval (sampleApproxNonzeroBits len trials)).support) :
    bs.length = len := by
  simp only [sampleApproxNonzeroBits, ProbComp.eval_map, PMF.mem_support_map_iff] at hbs
  rcases hbs with ⟨xs, hxs, rfl⟩
  have hmem := ((ProbComp.mem_support_replicate_iff trials (BitString.sampleList len) xs).mp hxs).2
  unfold firstNonzero
  cases hf : xs.find? (fun bs => !(!bs.any id)) with
  | none => simp
  | some b =>
    have hb := hmem b (List.mem_of_find?_eq_some hf)
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨f, -, rfl⟩
    simp

/-! ### Row-0 Coordinate-Hybrid Conditioning Identities -/

private theorem pi_hybrid_update_eq_bind {c : ℕ} {α : Type} [Finite α]
    (p q r : PMF α) (j : Fin c) :
    PMF.pi (Function.update (fun i : Fin c => if i.val < j.val then p else q) j r) =
      r.bind fun x => (PMF.pi fun _ : Fin c => p).bind fun u =>
        (PMF.pi fun _ : Fin c => q).map fun e =>
          fun i : Fin c => if i.val < j.val then u i else if i = j then x else e i := by
  have hsplit : (PMF.pi fun i : Fin c => if i.val < j.val then p else q) =
      (PMF.pi fun _ : Fin c => p).bind fun u =>
        (PMF.pi fun _ : Fin c => q).map fun e =>
          fun i : Fin c => if i.val < j.val then u i else e i := by
    rw [PMF.pi_eq_bind_map_piEquivPiSubtypeProd_symm (fun i : Fin c => i.val < j.val)]
    have hp1 : (PMF.pi fun i : {i : Fin c // i.val < j.val} =>
        if i.val.val < j.val then p else q) =
        (PMF.pi fun _ : Fin c => p).map (fun u i => u i.val) := by
      rw [PMF.pi_map_restrict (fun i : Fin c => i.val < j.val) (fun _ : Fin c => p)]
      exact congrArg PMF.pi (funext fun i => by simp [i.property])
    have hp2 : (PMF.pi fun i : {i : Fin c // ¬ i.val < j.val} =>
        if i.val.val < j.val then p else q) =
        (PMF.pi fun _ : Fin c => q).map (fun e i => e i.val) := by
      rw [PMF.pi_map_restrict (fun i : Fin c => ¬ i.val < j.val) (fun _ : Fin c => q)]
      exact congrArg PMF.pi (funext fun i => by simp [i.property])
    rw [hp1, hp2, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    simp only [Function.comp_def, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun e => funext fun i => ?_)
    by_cases hi : i.val < j.val <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hupd := PMF.bind_pi_function_update
    (fun i : Fin c => if i.val < j.val then p else q) j r PMF.pure
  rw [PMF.bind_pure] at hupd
  rw [← hupd, hsplit]
  refine congrArg (PMF.bind r) (funext fun x => ?_)
  simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun u =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure (funext fun i => ?_)))
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Function.update, hij]

private theorem update_hybrid_eq {c : ℕ} {α : Type*} (μU μN : PMF α) (j : Fin c) :
    Function.update (fun i : Fin c => if i.val < j.val then μU else μN) j μN =
      (fun i : Fin c => if i.val < j.val then μU else μN) ∧
    Function.update (fun i : Fin c => if i.val < j.val then μU else μN) j μU =
      (fun i : Fin c => if i.val < j.val + 1 then μU else μN) := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · by_cases hij : i = j <;> simp [Function.update, hij]
  · by_cases hij : i = j
    · simp [Function.update, hij]
    · simp only [Function.update_of_ne hij, show (i.val < j.val + 1) ↔ i.val < j.val by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega]

private theorem succProbability_uniform_maskRow0 {c : ℕ} {Row : Type*} [Fintype Row]
    [DecidableEq Row] [Zero Row] (row0 : Fin c) (g : Game) :
    (Game.succProbability ((PMF.uniformOfFintype (Fin c → Row)).bind fun A =>
        if A row0 = 0 then g else PMF.pure false) : ℝ) =
      (Fintype.card Row : ℝ)⁻¹ * Game.succProbability g := by
  have hmap : ((PMF.uniformOfFintype (Fin c → Row)).bind fun A =>
        if A row0 = 0 then g else PMF.pure false) =
      (PMF.uniformOfFintype Row).bind fun r => if r = 0 then g else PMF.pure false := by
    rw [← PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin c => Row) row0, PMF.bind_map]
    rfl
  rw [hmap, Game.coe_succProbability, PMF.bind_apply_toReal, Finset.sum_eq_single (0 : Row)]
  · simp [PMF.uniformOfFintype_apply, Game.coe_succProbability]
  · intro r _ hr
    simp [hr]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem bind_row0_hybrid_eq {c : ℕ} {Row R : Type} [Fintype Row] [DecidableEq Row]
    [Zero Row] [Fintype R] [Nonempty R]
    (μN q : PMF R) (Dm : (Fin c → Row) → (Fin c → R) → ProbComp Bool) (j : Fin c)
    (A : Fin c → Row) :
    let row0 : Fin c := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    let μA := PMF.uniformOfFintype (Fin c → Row)
    let μU := PMF.uniformOfFintype R
    ((PMF.pi fun _ : Fin c => q).bind fun b =>
      if A row0 = 0 then
        μA.bind fun A' => (PMF.uniformOfFintype (Fin c → R)).bind fun u =>
          (PMF.pi fun _ : Fin c => μN).bind fun e =>
            ProbComp.eval (Dm A' fun i =>
              if i.val < j.val then u i else if i = j then b row0 else e i)
      else PMF.pure false) =
    if A row0 = 0 then
      μA.bind fun A' => (PMF.pi (Function.update
        (fun i : Fin c => if i.val < j.val then μU else μN) j q)).bind fun v =>
        ProbComp.eval (Dm A' v)
    else PMF.pure false := by
  intro row0 μA μU
  by_cases hA : A row0 = 0
  · simp only [hA, ↓reduceIte, pi_hybrid_update_eq_bind, μU, PMF.pi_uniformOfFintype, pmf_norm]
    conv_rhs => rw [← PMF.pi_map_eval (fun _ : Fin c => q) row0]
    simp only [PMF.bind_map, Function.comp_def]
    pmf_swap
  · simp only [hA, ↓reduceIte, PMF.bind_const]

/-- Summing the row-0 coordinate hybrids over `j : Fin c` bounds the `(Fintype.card Row)⁻¹`-scaled
zero-secret advantage from pure noise `μN` to uniform over `Fin c → R`. -/
theorem advantage_row0_hybrid_sum_le {c : ℕ} {Row R S : Type} [Fintype Row] [DecidableEq Row]
    [Zero Row] [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
    (sampleRow : (Fin c → Row) → S → (Fin c → R) → (Fin c → R))
    (hrow0 : ∀ A s e (i : Fin c), A i = 0 → sampleRow A s e i = e i)
    (μN : PMF R) (Dm : (Fin c → Row) → (Fin c → R) → ProbComp Bool) :
    let μA := PMF.uniformOfFintype (Fin c → Row)
    let hybridD (j : Fin c) (A : Fin c → Row) (b : Fin c → R) : Game :=
      if A ⟨0, Nat.zero_lt_of_lt j.isLt⟩ = 0 then
        μA.bind fun A' => (PMF.uniformOfFintype (Fin c → R)).bind fun u =>
          (PMF.pi fun _ : Fin c => μN).bind fun e =>
            ProbComp.eval (Dm A' fun i =>
              if i.val < j.val then u i else if i = j then b ⟨0, Nat.zero_lt_of_lt j.isLt⟩
              else e i)
      else PMF.pure false
    (Fintype.card Row : ℝ≥0)⁻¹ * Game.advantage
        (μA.bind fun A' => (PMF.pi fun _ : Fin c => μN).bind fun v => ProbComp.eval (Dm A' v))
        (μA.bind fun A' => (PMF.uniformOfFintype (Fin c → R)).bind fun v =>
          ProbComp.eval (Dm A' v)) ≤
      ∑ j : Fin c, Game.advantage
        (μA.bind fun A => (PMF.uniformOfFintype S).bind fun s =>
          (PMF.pi fun _ : Fin c => μN).bind fun e => hybridD j A (sampleRow A s e))
        (μA.bind fun A => (PMF.uniformOfFintype (Fin c → R)).bind fun b => hybridD j A b) := by
  intro μA hybridD
  let μU := PMF.uniformOfFintype R
  let H k := μA.bind fun A' =>
    (PMF.pi fun i : Fin c => if i.val < k then μU else μN).bind fun v => ProbComp.eval (Dm A' v)
  have hstep (j : Fin c) : (Fintype.card Row : ℝ≥0)⁻¹ * Game.advantage (H j.val) (H (j.val + 1)) =
      Game.advantage
        (μA.bind fun A => (PMF.uniformOfFintype S).bind fun s =>
          (PMF.pi fun _ : Fin c => μN).bind fun e => hybridD j A (sampleRow A s e))
        (μA.bind fun A => (PMF.uniformOfFintype (Fin c → R)).bind fun b => hybridD j A b) := by
    let row0 : Fin c := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    have hreal : (μA.bind fun A => (PMF.uniformOfFintype S).bind fun s =>
          (PMF.pi fun _ : Fin c => μN).bind fun e => hybridD j A (sampleRow A s e)) =
        μA.bind fun A => if A row0 = 0 then H j.val else PMF.pure false :=
      congrArg (PMF.bind μA) (funext fun A => by
        have harg s e : hybridD j A (sampleRow A s e) = hybridD j A e := by
          by_cases hA : A row0 = 0
          · simp only [hybridD, row0, hA, ↓reduceIte, hrow0 A s e row0 hA]
          · simp only [hybridD, row0, hA, ↓reduceIte]
        simp only [harg, PMF.bind_const]
        simpa only [hybridD, row0, μA, μU, H, (update_hybrid_eq μU μN j).1] using
          bind_row0_hybrid_eq μN μN Dm j A)
    have hrand : (μA.bind fun A => (PMF.uniformOfFintype (Fin c → R)).bind fun b =>
          hybridD j A b) =
        μA.bind fun A => if A row0 = 0 then H (j.val + 1) else PMF.pure false :=
      congrArg (PMF.bind μA) (funext fun A => by
        rw [← PMF.pi_uniformOfFintype]
        simpa only [hybridD, row0, μA, μU, H, (update_hybrid_eq μU μN j).2] using
          bind_row0_hybrid_eq μN μU Dm j A)
    refine (Game.advantage_eq_mul_of_sub_eq ?_).symm
    rw [hreal, hrand, succProbability_uniform_maskRow0 row0, succProbability_uniform_maskRow0 row0,
      ← mul_sub, NNReal.coe_inv, NNReal.coe_natCast]
  have h0 : H 0 = μA.bind fun A' => (PMF.pi fun _ : Fin c => μN).bind fun v =>
      ProbComp.eval (Dm A' v) := by simp [H]
  have hc : H c = μA.bind fun A' => (PMF.uniformOfFintype (Fin c → R)).bind fun v =>
      ProbComp.eval (Dm A' v) := by
    simp only [H, μU, Fin.isLt, ↓reduceIte, PMF.pi_uniformOfFintype]
  rw [← h0, ← hc]
  exact (mul_le_mul_of_nonneg_left (Game.advantage_hybrid_le_fin_sum H c) bot_le).trans_eq
    ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => hstep j))

/-- Uniform-`j` telescoping variant of `advantage_row0_hybrid_eq`: averaging the row-0 hybrid over a
uniform slot `j : Fin c` telescopes the full prefix-hybrid chain from `0` to `c`, scaling the
advantage by `(Fintype.card Row * c)⁻¹` (unconditionally for all `c : ℕ`). -/
theorem advantage_row0_uniformHybrid_eq {c : ℕ} {Row R S : Type} [Fintype Row] [DecidableEq Row]
    [Zero Row] [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
    (sampleRow : (Fin c → Row) → S → (Fin c → R) → (Fin c → R))
    (hrow0 : ∀ A s e (i : Fin c), A i = 0 → sampleRow A s e i = e i)
    (μN : PMF R) (Dm : (Fin c → Row) → (Fin c → R) → ProbComp Bool) :
    let μA := PMF.uniformOfFintype (Fin c → Row)
    let hybridD (A : Fin c → Row) (b : Fin c → R) : Game :=
      if h : 0 < c then
        if A ⟨0, h⟩ = 0 then
          have : NeZero c := ⟨h.ne'⟩
          (PMF.uniformOfFintype (Fin c)).bind fun j =>
            μA.bind fun A' => (PMF.uniformOfFintype (Fin c → R)).bind fun u =>
              (PMF.pi fun _ : Fin c => μN).bind fun e =>
                ProbComp.eval (Dm A' fun i =>
                  if i.val < j.val then u i else if i = j then b ⟨0, h⟩ else e i)
        else PMF.pure false
      else PMF.pure false
    Game.advantage
        (μA.bind fun A => (PMF.uniformOfFintype S).bind fun s =>
          (PMF.pi fun _ : Fin c => μN).bind fun e => hybridD A (sampleRow A s e))
        (μA.bind fun A => (PMF.uniformOfFintype (Fin c → R)).bind fun b => hybridD A b) =
      ((Fintype.card Row * c : ℕ) : ℝ≥0)⁻¹ * Game.advantage
        (μA.bind fun A' => (PMF.pi fun _ : Fin c => μN).bind fun v => ProbComp.eval (Dm A' v))
        (μA.bind fun A' => (PMF.uniformOfFintype (Fin c → R)).bind fun v =>
          ProbComp.eval (Dm A' v)) := by
  intro μA hybridD
  by_cases hc : 0 < c
  · have : NeZero c := ⟨hc.ne'⟩
    let row0 : Fin c := ⟨0, hc⟩
    let μU := PMF.uniformOfFintype R
    let H (k : ℕ) : Game := μA.bind fun A' =>
      (PMF.pi fun i : Fin c => if i.val < k then μU else μN).bind fun v => ProbComp.eval (Dm A' v)
    have hrow (q : PMF R) (A : Fin c → Row) : ((PMF.pi fun _ : Fin c => q).bind fun b =>
          hybridD A b) =
        if A row0 = 0 then (PMF.uniformOfFintype (Fin c)).bind fun j =>
          μA.bind fun A' => (PMF.pi (Function.update
            (fun i : Fin c => if i.val < j.val then μU else μN) j q)).bind fun v =>
            ProbComp.eval (Dm A' v)
        else PMF.pure false := by
      by_cases hA : A row0 = 0
      · simp only [hybridD, hc, ↓reduceDIte, show A ⟨0, hc⟩ = 0 from hA, hA, ↓reduceIte]
        refine Eq.trans ?_ (congrArg (PMF.bind _) (funext fun j => by
          simpa only [show (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin c) = row0 from rfl, hA,
            ↓reduceIte] using bind_row0_hybrid_eq μN q Dm j A))
        pmf_swap
      · simp only [hybridD, hc, ↓reduceDIte, show A ⟨0, hc⟩ ≠ 0 from hA, hA, ↓reduceIte,
          PMF.bind_const]
    have hreal : (μA.bind fun A => (PMF.uniformOfFintype S).bind fun s =>
          (PMF.pi fun _ : Fin c => μN).bind fun e => hybridD A (sampleRow A s e)) =
        μA.bind fun A => if A row0 = 0 then (PMF.uniformOfFintype (Fin c)).bind fun j => H j.val
          else PMF.pure false :=
      congrArg (PMF.bind μA) (funext fun A => by
        have harg s e : hybridD A (sampleRow A s e) = hybridD A e := by
          by_cases hA : A row0 = 0
          · simp only [hybridD, hc, ↓reduceDIte, show A ⟨0, hc⟩ = 0 from hA, ↓reduceIte,
              show sampleRow A s e ⟨0, hc⟩ = e ⟨0, hc⟩ from hrow0 A s e row0 hA]
          · simp only [hybridD, hc, ↓reduceDIte, show A ⟨0, hc⟩ ≠ 0 from hA, ↓reduceIte]
        simp only [harg, PMF.bind_const, hrow μN A, (update_hybrid_eq μU μN _).1, H])
    have hrand : (μA.bind fun A => (PMF.uniformOfFintype (Fin c → R)).bind fun b => hybridD A b) =
        μA.bind fun A => if A row0 = 0 then
          (PMF.uniformOfFintype (Fin c)).bind fun j => H (j.val + 1) else PMF.pure false :=
      congrArg (PMF.bind μA) (funext fun A => by
        rw [← PMF.pi_uniformOfFintype]
        simpa only [(update_hybrid_eq μU μN _).2, H] using hrow μU A)
    have hfin (G : Fin c → Game) :
        (Game.succProbability ((PMF.uniformOfFintype (Fin c)).bind G) : ℝ) =
          (c : ℝ)⁻¹ * ∑ j : Fin c, (Game.succProbability (G j) : ℝ) := by
      rw [Game.coe_succProbability, PMF.bind_apply_toReal]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
      ennreal_to_real
      simp only [← Finset.mul_sum, Game.coe_succProbability]
    refine Game.advantage_eq_mul_of_sub_eq ?_
    rw [hreal, hrand, succProbability_uniform_maskRow0 row0, succProbability_uniform_maskRow0 row0,
      hfin, hfin, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc,
      Fin.sum_univ_eq_sum_range (fun k => (Game.succProbability (H k) : ℝ) -
        Game.succProbability (H (k + 1))),
      Finset.sum_range_sub' (fun k => (Game.succProbability (H k) : ℝ)) c]
    simp only [H, μU, Nat.not_lt_zero, Fin.isLt, ↓reduceIte, PMF.pi_uniformOfFintype]
    push_cast
    rw [mul_inv, mul_comm (Fintype.card Row : ℝ)⁻¹]
  · simp [hybridD, PMF.bind_const, show c = 0 by omega]

end Cslib.Probability
