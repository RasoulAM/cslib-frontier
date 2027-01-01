/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete `BF-ROM` IND-CPA and IND$-CPA Bounds for Salted Random-Oracle KEM

This module proves concrete `(P, T)`-`BF-ROM` key-indistinguishability bounds for the plain salted
random-oracle KEM (`ct = f pk x`, `K = H (a, Sum.inl (pk, x))`) defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs`, reducing IND-CPA and IND$-CPA to the
forward-only trapdoor-free OWF preimage-extraction experiment `saltedKEMCPAOWFExperiment`.

All bounds hold unconditionally for every `P, T : Nat`, including `P = 0`, `T = 0`, and
`|Salt| = 1`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPAIdeal_eq_uniform`: ideal-key and uniform-`(ct, K)`
  experiments coincide identically because each `f pk : X ~ X` is a bijection.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPAHit_eq_owf`: blind seed-hitting and forward-only OWF
  preimage extraction coincide identically because each `f pk` is injective.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealIdeal_le`: `(P, T)`-`BF-ROM` real-vs-ideal bound in
  seed-hitting form.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealIdeal_le_owf`,
  `Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealUniform_le_owf`: `(P, T)`-`BF-ROM` IND-CPA and
  IND$-CPA bounds reduced to `saltedKEMCPAOWFExperiment`.
* `Cslib.Crypto.AIROM.succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries`: zero-query
  online adversaries have zero OWF extraction probability.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Reprogramming and Fixed-Coordinate Helpers -/

section Helpers

variable {Salt PK X : Type} {kLen : ℕ}

private theorem adv_cpa_update_le [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen)
    (a : Salt) (pk : PK) (x : X)
    (H₀ : SaltedKEMDomain Salt PK X → BitString kLen) (u : BitString kLen) :
    (Game.advantage
      (ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run
        fun q => pure (Function.update H₀ (a, Sum.inl (pk, x)) u q)))
      (ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run fun q => pure (H₀ q))) : ℝ≥0∞) ≤
      ((ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).runLog fun q => pure (H₀ q))).map
        fun z => z.2.any fun (q, _) => decide (q = (a, Sum.inl (pk, x)))) true := by
  let prog := B ⟨a, pk, f pk x, u⟩
  let bad : SaltedKEMDomain Salt PK X → BitString kLen → Bool :=
    fun q _ => decide (q = (a, Sum.inl (pk, x)))
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun q => PMF.pure (H₀ q))
    (fun q => PMF.pure (Function.update H₀ (a, Sum.inl (pk, x)) u q)) bad fun q _ hq => by
      have hne : q ≠ (a, Sum.inl (pk, x)) := fun h => by simp [bad, h] at hq
      simp [hne]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun q => PMF.pure (H₀ q)) = fun q => ProbComp.eval (pure (H₀ q)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun q => pure (H₀ q)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem adv_unfixed_cpa_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : (a, Sum.inl (pk, x)) ∉ O.fixed) :
    (Game.advantage
      (O.toPMF.bind fun H =>
        ProbComp.eval ((B ⟨a, pk, f pk x, H (a, Sum.inl (pk, x))⟩).run fun q => pure (H q)))
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
        ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run fun q => pure (H q))) : ℝ≥0∞) ≤
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
        (ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).runLog fun q => pure (H q))).map
          fun z => z.2.any fun (q, _) => decide (q = (a, Sum.inl (pk, x)))) true := by
  rw [show (O.toPMF.bind fun H =>
      ProbComp.eval ((B ⟨a, pk, f pk x, H (a, Sum.inl (pk, x))⟩).run fun q => pure (H q))) =
      O.toPMF.bind fun H₀ => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
        ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run
          fun q => pure (Function.update H₀ (a, Sum.inl (pk, x)) u q)) by
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.bind_apply]
  exact (Game.coe_advantage_bind_le_tsum _ _ _).trans <| tsum_le_tsum fun u =>
    mul_le_mul_of_nonneg_left (adv_cpa_update_le f B a pk x H₀ u) zero_le

private theorem card_fixed_key_slice_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P) (pk : PK) :
    ∑ a : Salt, ∑ x : X, (if (a, Sum.inl (pk, x)) ∈ O.fixed then (1 : ℝ≥0∞) else 0) ≤
      (P : ℝ≥0∞) := by
  let g : Salt × X → SaltedKEMDomain Salt PK X := fun p => (p.1, Sum.inl (pk, p.2))
  let s : Finset (Salt × X) := Finset.univ.filter fun p => g p ∈ O.fixed
  have heq : ∑ a : Salt, ∑ x : X, (if (a, Sum.inl (pk, x)) ∈ O.fixed then (1 : ℝ≥0∞) else 0) =
      s.card := by
    rw [← Fintype.sum_prod_type']
    simp [s, g]
  rw [heq]
  have hsub : s.image g ⊆ O.fixed := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2
  have hinj : Function.Injective g := fun ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h => by
    simp only [g, Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨ha, -, hx⟩ := h
    exact Prod.ext ha hx
  rw [← Finset.card_image_of_injective s hinj]
  exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans O.card_le)

private theorem bad_fixed_key_mass_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) :
    let μ := (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype X).bind fun x => PMF.pure (a, pk, x)
    (μ.bind fun (a, pk, x) => PMF.pure (decide ((a, Sum.inl (pk, x)) ∈ O.fixed))) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)) := by
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply]
  have hpk_le (pk : PK) : ∑' a : Salt, (Fintype.card Salt : ℝ≥0∞)⁻¹ *
      ∑' x : X, (Fintype.card X : ℝ≥0∞)⁻¹ *
        PMF.pure (decide ((a, Sum.inl (pk, x)) ∈ O.fixed)) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)) := by
    simp_rw [tsum_fintype, ← Finset.mul_sum]
    have hc' : ∑ a : Salt, ∑ x : X,
        PMF.pure (decide ((a, Sum.inl (pk, x)) ∈ O.fixed)) true ≤ (P : ℝ≥0∞) := by
      simpa only [PMF.pure_apply, Bool.true_eq, decide_eq_true_eq] using
        card_fixed_key_slice_le O pk
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' zero_le) zero_le).trans_eq ?_
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  calc _ ≤ ∑' pk : PK, ProbComp.eval pkGen pk *
        ((P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞))) :=
        tsum_le_tsum fun pk => mul_le_mul_of_nonneg_left (hpk_le pk) zero_le
    _ = _ := by rw [ENNReal.tsum_mul_right, (ProbComp.eval pkGen).tsum_coe, one_mul]

private theorem findKeyPreimage_eq_any
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK) (x : X)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) :
    (match saltedKEMFindKeyPreimage (fun pk => f pk) a pk (f pk x) log with
      | some x' => decide (f pk x' = f pk x)
      | none => false) =
      log.any fun (q, _) => decide (q = (a, Sum.inl (pk, x))) := by
  cases hf : saltedKEMFindKeyPreimage (fun pk => f pk) a pk (f pk x) log with
  | some x' =>
    obtain ⟨_, ⟨q, m⟩, _, hmem, hres, _⟩ := List.findSome?_eq_some_iff.mp hf
    rcases q with ⟨a', ⟨pk', x₀⟩ | ⟨pk', x₀⟩⟩
    · dsimp only at hres
      split_ifs at hres with hcond
      cases hres
      obtain ⟨ha, hpk, hfx⟩ := hcond
      have hx0 : x' = x := (f pk).injective hfx
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun _ => ⟨((a', Sum.inl (pk', x')), m), by simp [hmem], by simp [ha, hpk, hx0]⟩,
        fun _ => hfx⟩
    · simp at hres
  | none =>
    symm
    refine List.any_eq_false.mpr fun ⟨q, m⟩ hp h => ?_
    have hnone := List.findSome?_eq_none_iff.mp hf (q, m) hp
    obtain rfl := of_decide_eq_true h
    simp at hnone

end Helpers

/-! ### Main `BF-ROM` IND-CPA and IND$-CPA Bounds -/

section MainCPA

variable {Salt PK X : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

omit [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [DecidableEq X] in
private theorem eval_cpaIdeal_eq_uniform (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (B : SaltedKEMCPAOnline Salt PK X kLen) (H : SaltedKEMDomain Salt PK X → BitString kLen) :
    ProbComp.eval ((saltedKEMCPAIdealExperiment pkGen f B).run fun q => pure (H q)) =
      ProbComp.eval ((saltedKEMCPAUniformExperiment pkGen B).run fun q => pure (H q)) := by
  simp only [saltedKEMCPAIdealExperiment, saltedKEMCPAUniformExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun pk => ?_))
  let k (y : X) : Game := (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
    ProbComp.eval ((B ⟨a, pk, y, u⟩).run fun q => pure (H q))
  simpa only [k, PMF.bind_map, Function.comp_def] using
    congrArg (fun ν => ν.bind k) (Probability.PMF.uniformOfFintype_map_equiv (f pk))

/-- Because `f pk : X ~ X` is a bijection for every `pk`, the ideal-key and uniform-`(ct, K)`
IND-CPA experiments induce identical `BF-ROM` games. -/
public theorem bfrom_saltedKEMCPAIdeal_eq_uniform {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    bfromGame O (saltedKEMCPAIdealExperiment pkGen f) B =
      bfromGame O (saltedKEMCPAUniformExperiment pkGen) B :=
  congrArg (PMF.bind O.toPMF) (funext (eval_cpaIdeal_eq_uniform pkGen f B))

/-- Because `f pk : X ~ X` is a bijection for every `pk`, the ideal-key and uniform-`(ct, K)`
`AI-ROM` IND-CPA games are identical. -/
public theorem saltedKEMCPAIdealGame_eq_uniformGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (A : SaltedKEMCPAAdversary Salt PK X kLen S) :
    saltedKEMCPAIdealGame pkGen f A = saltedKEMCPAUniformGame pkGen A :=
  congrArg (PMF.bind _)
    (funext fun H => eval_cpaIdeal_eq_uniform pkGen f (A.online (A.preprocess H)) H)

/-- Because each `f pk : X ~ X` is injective, blind seed-hitting and forward-only OWF preimage
extraction induce identical `BF-ROM` games. -/
public theorem bfrom_saltedKEMCPAHit_eq_owf {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    bfromGame O (saltedKEMCPAHitExperiment pkGen f) B =
      bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) B := by
  simp only [bfromGame, evalAgainstOracle, saltedKEMCPAHitExperiment, saltedKEMCPAOWFExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    run_simulateState_log]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun pk => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun z => ?_))))
  rw [← findKeyPreimage_eq_any f a pk x z.2]
  cases saltedKEMFindKeyPreimage (fun pk => f pk) a pk (f pk x) z.2 <;>
    simp [run_pure, ProbComp.eval_pure]

/-- **BF-ROM Salted KEM IND-CPA Bound (seed-hitting form).** -/
public theorem bfrom_saltedKEMCPARealIdeal_le {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment pkGen f) B)
      (bfromGame O (saltedKEMCPAIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (Game.succProbability (bfromGame O (saltedKEMCPAHitExperiment pkGen f) B) : ℝ) := by
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hX0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [bfromGame, evalAgainstOracle, saltedKEMCPARealExperiment, saltedKEMCPAIdealExperiment,
    saltedKEMCPAHitExperiment, run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, run_simulateState_log]
  simp_rw [bind_comm_triple O.toPMF]
  let μ := (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype Salt).bind fun a =>
    (PMF.uniformOfFintype X).bind fun x => PMF.pure (a, pk, x)
  let g₁ (a : Salt) (pk : PK) (x : X) : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((B ⟨a, pk, f pk x, H (a, Sum.inl (pk, x))⟩).run fun q => pure (H q))
  let g₂ (a : Salt) (pk : PK) (x : X) : Game := O.toPMF.bind fun H =>
    (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
      ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run fun q => pure (H q))
  let hit (a : Salt) (pk : PK) (x : X) : Game := O.toPMF.bind fun H =>
    (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
      (ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).runLog fun q => pure (H q))).map
        fun z => z.2.any fun (q, _) => decide (q = (a, Sum.inl (pk, x)))
  have havg (h : Salt → PK → X → Game) :
      ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype X).bind fun x => h a pk x) =
        μ.bind fun (a, pk, x) => h a pk x := by
    simp only [μ, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
  have hpt : ∀ t : Salt × PK × X, match t with
      | (a, pk, x) =>
        (Game.advantage (g₁ a pk x) (g₂ a pk x) : ℝ≥0∞) ≤
          PMF.pure (decide ((a, Sum.inl (pk, x)) ∈ O.fixed)) true + hit a pk x true :=
    fun ⟨a, pk, x⟩ => by
      by_cases hp : (a, Sum.inl (pk, x)) ∈ O.fixed
      · simp only [hp, decide_true, PMF.pure_apply_self]
        exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
      · simp only [hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
        exact adv_unfixed_cpa_le O f B a pk x hp
  have hbd : (Game.advantage (μ.bind fun (a, pk, x) => g₁ a pk x)
      (μ.bind fun (a, pk, x) => g₂ a pk x) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card X) +
        (μ.bind fun (a, pk, x) => hit a pk x) true := by
    refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
    refine (tsum_le_tsum fun t =>
      (mul_le_mul_of_nonneg_left (hpt t) zero_le).trans_eq (mul_add ..)).trans ?_
    rw [tsum_add, ← PMF.bind_apply, ← PMF.bind_apply]
    refine add_le_add ?_ le_rfl
    simpa only using bad_fixed_key_mass_le O pkGen
  rw [← havg g₁, ← havg g₂, ← havg hit] at hbd
  have hd : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card X) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (mul_ne_zero hS0 hX0)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd, PMF.apply_ne_top _ _⟩) hbd
  rw [ENNReal.toReal_add hd (PMF.apply_ne_top _ _), ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  simpa only [g₁, g₂, hit, PMF.map, Function.comp_def, ENNReal.coe_toReal,
    Game.coe_succProbability] using hr

/-- **BF-ROM Salted KEM IND-CPA Bound (forward-only OWF form).** -/
public theorem bfrom_saltedKEMCPARealIdeal_le_owf {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment pkGen f) B)
      (bfromGame O (saltedKEMCPAIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) B) : ℝ) := by
  rw [← bfrom_saltedKEMCPAHit_eq_owf O pkGen f B]
  exact bfrom_saltedKEMCPARealIdeal_le O pkGen f B

/-- **BF-ROM Salted KEM IND$-CPA Bound (real vs. uniform `(ct, K)`, forward-only OWF form).** -/
public theorem bfrom_saltedKEMCPARealUniform_le_owf {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment pkGen f) B)
      (bfromGame O (saltedKEMCPAUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) B) : ℝ) := by
  rw [← bfrom_saltedKEMCPAIdeal_eq_uniform O pkGen f B]
  exact bfrom_saltedKEMCPARealIdeal_le_owf O pkGen f B

/-- Any zero-query online IND-CPA adversary has zero OWF preimage-extraction probability. -/
public theorem succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (fFwd : PK → X → X)
    {B : SaltedKEMCPAOnline Salt PK X kLen} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedKEMCPAOWFExperiment pkGen fFwd) B) = 0 := by
  have hgame : bfromGame O (saltedKEMCPAOWFExperiment pkGen fFwd) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedKEMCPAOWFExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, run_simulateState_log]
    have hz (H : SaltedKEMDomain Salt PK X → BitString kLen) (pk : PK) (x : X) (a : Salt)
        (u : BitString kLen) :
        ((ProbComp.eval ((B ⟨a, pk, fFwd pk x, u⟩).runLog fun q => pure (H q))).bind
          fun z => match z with
            | (_, log) =>
              ProbComp.eval ((match saltedKEMFindKeyPreimage fFwd a pk (fFwd pk x) log with
                | some x' => pure (decide (fFwd pk x' = fFwd pk x))
                | none => pure false :
                  ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool).run
                fun q => pure (H q))) = PMF.pure false := by
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z h => ?_)
        |>.trans (PMF.bind_const _ _)
      have hnil := List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero ((hB ⟨a, pk, fFwd pk x, u⟩).length_runLog_le _ z h))
      simp [hnil, saltedKEMFindKeyPreimage, run_pure, ProbComp.eval_pure]
    refine (congrArg (PMF.bind O.toPMF) (funext fun H =>
      (congrArg (PMF.bind _) (funext fun pk =>
        (congrArg (PMF.bind _) (funext fun x =>
          (congrArg (PMF.bind _) (funext fun a =>
            (congrArg (PMF.bind _) (funext fun u => hz H pk x a u)).trans
              (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

end MainCPA

end Cslib.Crypto.AIROM
