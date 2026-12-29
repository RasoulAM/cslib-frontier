/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch.Ops
import CslibFrontier.DataStructure.StateTransition.ExpectedAmortized
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Ring

/-!
# Expected Amortized Sequence Telescope (`Dispatch.Amortized`)

Couples `Dispatch.exec_op_coupled` across `HasSchemeProductLaw` and `opSeedWaitLaw`, bounds
leaf dynamic-matching rounds and cumulative quadratic `sqQueryCost` rehash weight, and telescopes
the flat potential along any valid oblivious history of `Dynamic.spec U V n` in `ℝ≥0∞` without
subtraction for the large-redundancy dynamic dictionary of [LiLiangYuZhou2024]
(`arXiv:2310.20536v1`, Section 5, printed pp. 24–35 / PDF pp. 25–36; Lemma 5.3, stated on printed
p. 33 / PDF p. 34 with proof on printed p. 34 / PDF p. 35, is used internally via `RehashExec` and
not exported as a standalone Word-RAM theorem; part of `#5349`).

## Main definitions

* `cUpd`: `noncomputable` universal amortized per-update multiplier
  (`3 * cUpdBase + 28 * cUpdRounds + 240 * cUpdReh`).
* `cInit`: `noncomputable` universal expected-initialization multiplier (`3 * cInitTree + 436`).
* `cInitPot`: `noncomputable` universal initial-potential multiplier (`30300 * potWeight`).
* `amortCharge`: `noncomputable` tight per-operation charge (`O_{q_min, p_max}(1)` for `query`,
  `O_{q_min, p_max}(log* n + log(n / R))` for `insert` and `delete`).
* `InitDistInv`: initial distributional invariant satisfied by `Dispatch.setup_exec_coupled` and
  `Dispatch.initFresh_exec_coupled`.
* `ExecStepsOfFnBounded`: `SeedCoupled.ExecStepsOfFn` specialization for `subroutineCode h w`
  retaining `ExecCodeDistBounded w (base + fullSpaceWords h w)` at every operation.

## Main results

* `steps_expected_amortized_of_init`: expected amortized `ExecStepsOfFnBounded` bound over any valid
  history from `Dictionary.empty U` starting from any `ν₀` satisfying `InitDistInv`.

## Implementation notes

* `cUpd`, `cInit`, `cInitPot`, and `amortCharge` are `noncomputable` because they are built from
  the `Classical.choose`-extracted universal constants of `Dispatch.Ops`. `cInit` and `cInitPot`
  are `@[expose]` so the endpoint module relates them directly to `setupTimeBound` and
  `3 * potWeight * 10100 * n`.
* At `R = n`, `Nat.log 2 (n / R) = 0`. Outside `ValidRegime` (`R = 0` or `R > n`), `n / R = 0` so
  `Nat.log 2 (n / R)` takes the totalized value `0`; `ValidRegime` enforces `1 ≤ R ≤ n`.
* The rehash bound `240 * M * Nat.logStar n` is relaxed via `≤` to
  `240 * M * (Nat.logStar n + Nat.log 2 (n / R))` when combined into `amortCharge`. End-to-end
  closed witnesses live in `CslibFrontierTests.DataStructure.WordRAM.SubconstantRedundancy`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

open Cslib.WordRAM Cslib.OracleComp Cslib.Probability
open Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.DynamicMatching (Scheme schemePMF)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState (hasBadSeedOn)
open Layout LeafSort SubtreeRehash
/-! ## Section 1: Product-Law Preservation and Marginals -/

section ProductLaw

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- The joint pushforward of `(scheme, obsSW h w base x)` under `ν` is the independent product of
`DynamicMatching.schemePMF` and a scheme-free `(seeds, waitEntries)` distribution `q`. -/
private def HasSchemeProductLaw {r : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ)
    (ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r))
    (q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)) : Prop :=
  ν.map (fun p => (p.1, obsSW h w base p.2)) =
    (schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))).bind
      fun sc => q.map (sc, ·)

/-- `HasSchemeProductLaw` is preserved by any transition kernel whose `(scheme, obsSW)` pushforward
keeps `p.1` fixed and advances `obsSW` by the scheme-independent `opSeedWaitLaw`. -/
private theorem HasSchemeProductLaw.bind_opSeedWaitLaw {r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}
    {ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r)}
    {q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    (hprod : HasSchemeProductLaw h w base ν q)
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (μ : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r →
      PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r))
    (hstep : ∀ p ∈ ν.support,
      (μ p).map (fun p' => (p'.1, obsSW h w base p'.2)) =
        (opSeedWaitLaw h s o (obsSW h w base p.2)).map (p.1, ·)) :
    HasSchemeProductLaw h w base (ν.bind μ) (q.bind (opSeedWaitLaw h s o)) := by
  let P := canonicalSchedule h
  let obs := fun p : Scheme (leafU P) (leafN P) × Data r => (p.1, obsSW h w base p.2)
  let step := fun pair : Scheme (leafU P) (leafN P) × (P.SeedAssignment × WaitEntries) =>
    (opSeedWaitLaw h s o pair.2).map (pair.1, ·)
  have hmap : ν.map obs = (schemePMF (leafU P) (leafN P)).bind fun sc => q.map (sc, ·) := hprod
  change (ν.bind μ).map obs =
    (schemePMF (leafU P) (leafN P)).bind fun sc => (q.bind (opSeedWaitLaw h s o)).map (sc, ·)
  rw [PMF.map_bind, PMF.bind_congr_on_support ν (fun p => (μ p).map obs) (step ∘ obs) hstep,
    ← PMF.bind_map ν obs step, hmap, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun sc => ?_)
  rw [PMF.bind_map, PMF.map_bind]
  rfl

/-- Under `HasSchemeProductLaw`, the scheme marginal of `ν` is `schemePMF`. -/
private theorem HasSchemeProductLaw.map_fst {r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}
    {ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r)}
    {q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    (hprod : HasSchemeProductLaw h w base ν q) :
    ν.map Prod.fst = schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) := by
  dsimp only [HasSchemeProductLaw] at hprod
  have h1 := congrArg (PMF.map Prod.fst) hprod
  rw [PMF.map_comp, PMF.map_fst_bind_pair _ (fun _ => q)] at h1
  exact h1

/-- Under `HasSchemeProductLaw`, the extracted seed marginal of `ν` equals `q.map Prod.fst`. -/
private theorem HasSchemeProductLaw.map_seed {r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}
    {ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r)}
    {q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    (hprod : HasSchemeProductLaw h w base ν q) :
    ν.map (fun p => (obsSW h w base p.2).1) = q.map Prod.fst := by
  dsimp only [HasSchemeProductLaw] at hprod
  have h1 := congrArg (PMF.map (Prod.fst ∘ Prod.snd)) hprod
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const] at h1
  exact h1

/-- Seed marginal of `q.bind (opSeedWaitLaw h s o)`: unchanged on non-swaps, and the two-step
delete-then-insert `idealStepSeedLaw` composition on swaps. -/
private theorem bind_opSeedWaitLaw_map_fst (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)) :
    (q.bind (opSeedWaitLaw h s o)).map Prod.fst =
      let P := canonicalSchedule h
      let hcr := canonicalSchedule_concentrationReady h
      match opSwapKeys h s o with
      | none => q.map Prod.fst
      | some (z, x) =>
        let S₁ := (canonPaddedSet h s).erase z
        let S₂ := Insert.insert x S₁
        (q.map Prod.fst).bind fun g₀ =>
          (idealStepSeedLaw P hcr S₁ g₀).bind (idealStepSeedLaw P hcr S₂) := by
  rw [PMF.map_bind]
  simp only [opSeedWaitLaw_map_fst]
  cases opSwapKeys h s o with
  | none => rfl
  | some zx =>
    rcases zx with ⟨z, x⟩
    let P := canonicalSchedule h
    let hcr := canonicalSchedule_concentrationReady h
    let S₁ := (canonPaddedSet h s).erase z
    exact (PMF.bind_map q Prod.fst fun g₀ =>
      (idealStepSeedLaw P hcr S₁ g₀).bind (idealStepSeedLaw P hcr (Insert.insert x S₁))).symm

end ProductLaw

/-! ## Section 2: Leaf-Capacity Ratio Bound and Expected `leafRoundsOf` -/

section LeafRounds

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Under `ValidRegime`, `Nat.clog 2 (leafN (canonicalSchedule h)) + 2` is at most
`28 * (Nat.logStar n + Nat.log 2 (n / R))` (including `R = n`, where `Nat.log 2 (n / R) = 0`). -/
private theorem clog_leafN_add_two_le (h : ValidRegime U V n R p_min q_min p_max q_max) :
    Nat.clog 2 (leafN (canonicalSchedule h)) + 2 ≤
      28 * (Nat.logStar n + Nat.log 2 (n / R)) := by
  set P := canonicalSchedule h
  let r := redundancyRatio n R
  let k := treeDepth U r
  have hd_ne : P.depth ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
  have hk_ne : k ≠ 0 := fun hk => hd_ne ((canonicalSchedule_depth h).trans hk)
  have hleaf_le_nf : leafN P ≤ P.nFloor P.depth :=
    (P.nLow_le (Nat.le_of_succ_le P.two_le_depth) le_rfl).1
  obtain ⟨ht_pos, ht_le⟩ := canonical_target_bounds h
  have hnf_lt := (targetSize_le_nFloor_and_lt (ht_pos k le_rfl) (ht_le k le_rfl)).2
  have ht_eq : targetSize n U r k k = r ^ 9 := by
    dsimp only [targetSize]
    rw [ite_eq_right hk_ne, ite_eq_right (Nat.lt_irrefl k)]
  have hleaf_le : leafN P ≤ 2 * r ^ 9 := by
    refine hleaf_le_nf.trans ?_
    dsimp only [P]
    rw [canonicalSchedule_nFloor_eq h, canonicalSchedule_depth h]
    exact hnf_lt.le.trans_eq (congrArg (2 * ·) ht_eq)
  have hclog_leaf : Nat.clog 2 (leafN P) ≤ 1 + 9 * Nat.clog 2 r := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hleaf_le.trans ?_)
    calc
      2 * r ^ 9 ≤ 2 * (2 ^ Nat.clog 2 r) ^ 9 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two r) 9)
      _ = 2 ^ (1 + 9 * Nat.clog 2 r) := by
        rw [← Nat.pow_mul, Nat.mul_comm (Nat.clog 2 r) 9, Nat.pow_add, Nat.pow_one]
  obtain ⟨hmin_r, hpow_r, -⟩ := h.redundancyRatio_bounds
  let M₀ := max minRedundancyRatio (2 ^ Nat.logStar n)
  have hM_pos : 0 < M₀ :=
    Nat.lt_of_lt_of_le (by decide : 0 < minRedundancyRatio) (le_max_left _ _)
  have hM_le_n : M₀ ≤ n :=
    (max_le hmin_r hpow_r).trans (h.redundancyRatio_le_log.trans (Nat.log_le_self 2 n))
  have hqm_pos : 1 ≤ n / M₀ := Nat.div_pos hM_le_n hM_pos
  have hls : 3 ≤ Nat.logStar n := h.three_le_logStar
  have hr_eq : r = n / min R (n / M₀) := by
    dsimp only [r, redundancyRatio]
    rw [max_eq_left (effRedundancy_pos h.redundancy_pos n), effRedundancy]
    exact congrArg (fun t => n / min R t) (max_eq_right hqm_pos)
  by_cases hR : R ≤ n / M₀
  · have hcr : Nat.clog 2 r ≤ Nat.log 2 (n / R) + 1 := by
      refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
      rw [hr_eq, min_eq_left hR]
      exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (n / R)).le
    omega
  · have hn_le : n ≤ (n / M₀) * (2 * M₀) := by
      have h1 : M₀ * (n / M₀ + 1) ≤ M₀ * (2 * (n / M₀)) := Nat.mul_le_mul_left M₀ (by omega)
      exact ((Nat.lt_mul_div_succ n hM_pos).le.trans h1).trans_eq (by ring)
    have hM_pow : M₀ ≤ 2 ^ max 8 (Nat.logStar n) :=
      max_le ((by decide : minRedundancyRatio ≤ 2 ^ 8).trans
          (Nat.pow_le_pow_right Nat.two_pos (le_max_left 8 _)))
        (Nat.pow_le_pow_right Nat.two_pos (le_max_right 8 _))
    have hcr : Nat.clog 2 r ≤ 1 + max 8 (Nat.logStar n) := by
      refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
      rw [hr_eq, min_eq_right (by omega : n / M₀ ≤ R), Nat.pow_add, Nat.pow_one]
      exact (Nat.div_le_of_le_mul hn_le).trans (Nat.mul_le_mul_left 2 hM_pow)
    have hmax : max 8 (Nat.logStar n) ≤ 3 * Nat.logStar n - 1 := max_le (by omega) (by omega)
    omega

/-- Conditioning on `q` under `HasSchemeProductLaw`, the expected leaf dynamic-matching round count
`leafRoundsOf` is at most `Nat.clog 2 (leafN (canonicalSchedule h)) + 2`. -/
private theorem tsum_leafRoundsOf_le {r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w base : ℕ}
    {ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data r)}
    {q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    (hprod : HasSchemeProductLaw h w base ν q)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (z : Fin (canonicalSchedule h).paddedUniv)
    (hcard : ∀ p ∈ ν.support,
      (leafDomOfWaitEntries (canonicalSchedule h) (obsSW h w base p.2).1 (obsSW h w base p.2).2 S
        ((obsSW h w base p.2).1.nodeAt (canonicalSchedule h).depth le_rfl z)).card ≤
        leafN (canonicalSchedule h)) :
    (∑' p, ν p * (leafRoundsOf (canonicalSchedule h) p.1 (obsSW h w base p.2) S z : ℝ≥0∞)) ≤
      ((Nat.clog 2 (leafN (canonicalSchedule h)) + 2 : ℕ) : ℝ≥0∞) := by
  let P := canonicalSchedule h
  let scP := schemePMF (leafU P) (leafN P)
  let obs := fun p : Scheme (leafU P) (leafN P) × Data r => (p.1, obsSW h w base p.2)
  let cost := fun pair : Scheme (leafU P) (leafN P) × (P.SeedAssignment × WaitEntries) =>
    (leafRoundsOf P pair.1 pair.2 S z : ℝ≥0∞)
  have hmap : ν.map obs = scP.bind fun sc => q.map (sc, ·) := hprod
  have hswap : (∑' p, ν p * cost (obs p)) =
      ∑' sw, q sw * ∑' sc, scP sc * (leafRoundsOf P sc sw S z : ℝ≥0∞) := by
    rw [← PMF.tsum_map_mul ν obs cost, hmap, PMF.tsum_bind_mul]
    refine (tsum_congr fun sc =>
      congrArg (scP sc * ·) (PMF.tsum_map_mul q (sc, ·) cost)).trans ?_
    dsimp only [cost]
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _
  refine hswap.le.trans (PMF.tsum_mul_le_of_support q fun sw hsw => ?_)
  obtain ⟨sc₀, hsc₀⟩ := scP.support_nonempty
  have hmem : (sc₀, sw) ∈ (ν.map obs).support := by
    rw [hmap, PMF.mem_support_bind_iff]
    exact ⟨sc₀, hsc₀, (PMF.mem_support_map_iff (sc₀, ·) q (sc₀, sw)).mpr ⟨sw, hsw, rfl⟩⟩
  obtain ⟨p, hp, hpeq⟩ := (PMF.mem_support_map_iff obs ν (sc₀, sw)).mp hmem
  have hsw_eq : obsSW h w base p.2 = sw := congrArg Prod.snd hpeq
  let A : Finset (Fin (leafU P)) :=
    leafDomOfWaitEntries P sw.1 sw.2 S (sw.1.nodeAt P.depth le_rfl z)
  have hA : A.card ≤ leafN P := by
    have hc := hcard p hp
    rwa [hsw_eq] at hc
  have hAB : A.card ≤ (Finset.univ : Finset (Fin (leafN P))).card := by
    rwa [Finset.card_univ, Fintype.card_fin]
  have hnn : ∀ sc ∈ (Finset.univ : Finset (Scheme (leafU P) (leafN P))),
      0 ≤ (schemePMF (leafU P) (leafN P) sc).toReal *
        (DynamicMatching.roundsOn sc A Finset.univ : ℝ) :=
    fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hreal := ENNReal.ofReal_le_ofReal (DynamicMatching.expect_roundsOn_le hAB)
  rw [ENNReal.ofReal_sum_of_nonneg hnn,
    ENNReal.ofReal_add (Nat.cast_nonneg (Nat.clog 2 A.card)) zero_le_two,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] at hreal
  rw [tsum_fintype]
  have hlhs : (∑ sc : Scheme (leafU P) (leafN P),
        scP sc * (leafRoundsOf P sc sw S z : ℝ≥0∞)) =
      ∑ sc : Scheme (leafU P) (leafN P),
        ENNReal.ofReal ((schemePMF (leafU P) (leafN P) sc).toReal *
          (DynamicMatching.roundsOn sc A Finset.univ : ℝ)) := by
    refine Finset.sum_congr rfl fun sc _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ sc), ENNReal.ofReal_natCast,
      ← DynamicMatching.rounds_eq_roundsOn]
    rfl
  have hcast : (Nat.clog 2 A.card : ℝ≥0∞) + 2 = ((Nat.clog 2 A.card + 2 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_add, Nat.cast_ofNat]
  exact (hlhs.le.trans (hreal.trans_eq hcast)).trans
    (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.clog_mono_right 2 hA) 2))

end LeafRounds

/-! ## Section 3: Single-Step and Initial-Law `sqQueryCost` Bounds -/

section RehashStep

/-- `noncomputable` idealized initial full-seed distribution on `S₀` obtained by evaluating
`TreeSchedule.initIdealTrunc (P.depth + 1)` under `P.goodSeedLaw hcr`. -/
private noncomputable def idealInitSeedLaw (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S₀ : Finset (Fin P.paddedUniv)) : PMF P.SeedAssignment :=
  evalWith (P.goodSeedLaw hcr)
    (P.initIdealTrunc (P.depth + 1) le_rfl S₀ >>= fun ts => pure ts.toFull)

/-- On any root-window-valid target set `S'`, `rehashSqCost P g S'` is at most the expected
`P.sqQueryCost` of `P.stepIdealTrunc (P.depth + 1)` from `P.truncOfSeeds (P.depth + 1) g`. -/
private theorem rehashSqCost_le_expectedCost {P : TreeSchedule}
    (hl : (q : P.GoodSeedQuery) → PMF (P.goodSeedSpec q))
    (g : P.SeedAssignment) {S' : Finset (Fin P.paddedUniv)}
    (hS' : P.nLow 0 ≤ S'.card ∧ S'.card ≤ P.nHigh 0) :
    (rehashSqCost P g S' : ℝ≥0∞) ≤
      expectedCost hl P.sqQueryCost
        (P.stepIdealTrunc (P.depth + 1) le_rfl S' (P.truncOfSeeds (P.depth + 1) g)) := by
  classical
  dsimp only [rehashSqCost]
  by_cases hbad : ∃ ℓ, hasBadSeedOn g S' ℓ
  · have hm : ∃ ℓ₀, minBadLevel P g S' = ℓ₀ ∧ hasBadSeedOn g S' ℓ₀ := by
      dsimp only [minBadLevel]
      rw [dite_eq_left hbad]
      exact ⟨_, rfl, @Nat.find_spec _ _ hbad⟩
    obtain ⟨ℓ₀, hm_eq, hℓ₀, w_bad, hw_bad⟩ := hm
    rw [ite_eq_left (hm_eq.le.trans hℓ₀), hm_eq, Nat.cast_pow]
    have hone : (1 : ℝ≥0∞) ≤ expectedCost hl (P.levelQueryCost ℓ₀)
        (P.stepIdealTrunc (ℓ₀ + 1) (Nat.succ_le_succ hℓ₀) S' (P.truncOfSeeds (ℓ₀ + 1) g)) := by
      rw [TreeSchedule.expectedCost_stepIdealTrunc_self hl hℓ₀ hS']
      refine PMF.le_tsum_mul_of_support _ fun res hres => ?_
      obtain ⟨hgood, hanc⟩ := TreeSchedule.mem_support_stepIdealTrunc (ℓ₀ + 1)
        (Nat.succ_le_succ hℓ₀) S' hS' (P.truncOfSeeds (ℓ₀ + 1) g)
        (mem_support_of_mem_support_evalWith hres)
      have hreh : res.rehashed (Nat.succ_pos ℓ₀) w_bad = true := by
        cases hval : res.rehashed (Nat.succ_pos ℓ₀) w_bad with
        | true => rfl
        | false =>
          exfalso
          have hseed : res.seeds.seed ℓ₀ (Nat.lt_succ_self ℓ₀) hℓ₀ (P.ancestorAt le_rfl w_bad) =
              g.seed ℓ₀ hℓ₀ (P.ancestorAt le_rfl w_bad) :=
            hanc (Nat.succ_pos ℓ₀) w_bad hval ℓ₀ le_rfl
          rw [P.ancestorAt_refl] at hseed
          have hprim : res.seeds.toFull.primSetAt S' ℓ₀ hℓ₀ w_bad =
              g.primSetAt S' ℓ₀ hℓ₀ w_bad :=
            TreeSchedule.SeedAssignment.primSetAt_congr_ancestors S' hℓ₀ w_bad fun j hj => by
              rw [res.seeds.toFull_seed (Nat.lt_succ_of_lt hj) (hj.le.trans hℓ₀)]
              exact hanc (Nat.succ_pos ℓ₀) w_bad hval j hj.le
          have hok := hgood.2 ℓ₀ (Nat.lt_succ_self ℓ₀) hℓ₀ w_bad
          rw [hseed, hprim] at hok
          exact hw_bad hok
      rw [← Nat.cast_one (R := ℝ≥0∞)]
      refine Nat.cast_le.mpr (le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w_bad)))
      rw [ite_eq_left hreh]
    have hpref := hone.trans (TreeSchedule.expectedCost_stepIdealTrunc_mono_prefix hl
      (P.levelQueryCost ℓ₀) S' g (Nat.succ_le_succ hℓ₀) le_rfl)
    rw [TreeSchedule.expectedCost_sqQueryCost_eq]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ₀)))
    exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hpref zero_le)
  · have hm : minBadLevel P g S' = P.depth + 1 := by
      dsimp only [minBadLevel]
      exact dite_eq_right hbad
    rw [ite_eq_right (fun hle => Nat.not_succ_le_self P.depth (hm.symm.le.trans hle)),
      Nat.cast_zero]
    exact zero_le

/-- Unfold the expected query cost of `runIdealTruncSteps` on `st :: sts` through
`idealStepSeedLaw`. -/
private theorem expectedCost_runIdealTruncSteps_cons {P : TreeSchedule}
    (hcr : P.ConcentrationReady) (cost : P.GoodSeedQuery → ℝ≥0∞)
    (st : P.PaddedStep) (sts : List P.PaddedStep) (g : P.SeedAssignment) :
    expectedCost (P.goodSeedLaw hcr) cost
        (P.runIdealTruncSteps (P.depth + 1) le_rfl (st :: sts)
          (P.truncOfSeeds (P.depth + 1) g)) =
      expectedCost (P.goodSeedLaw hcr) cost
          (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet (P.truncOfSeeds (P.depth + 1) g)) +
        ∑' g₁, idealStepSeedLaw P hcr st.postSet g g₁ *
          expectedCost (P.goodSeedLaw hcr) cost
            (P.runIdealTruncSteps (P.depth + 1) le_rfl sts
              (P.truncOfSeeds (P.depth + 1) g₁)) := by
  have hstep : idealStepSeedLaw P hcr st.postSet g =
      (evalWith (P.goodSeedLaw hcr)
        (P.stepIdealTrunc (P.depth + 1) le_rfl st.postSet (P.truncOfSeeds (P.depth + 1) g))).map
        (fun res => res.seeds.toFull) := by
    dsimp only [idealStepSeedLaw]
    simp only [evalWith_bind, evalWith_pure]
    rfl
  rw [TreeSchedule.runIdealTruncSteps_cons, expectedCost_bind, expectedCost_map, evalWith_map,
    PMF.tsum_map_mul, hstep, PMF.tsum_map_mul]
  refine congrArg (_ + ·) (tsum_congr fun res => ?_)
  rw [TreeSchedule.truncOfSeeds_toFull]

/-- From `idealInitSeedLaw` on `canonPaddedSet h (Dictionary.empty U)`, any padded update chain of
length at most `2 * M` incurs expected `sqQueryCost` at most `240 * M * Nat.logStar n`. -/
private theorem expectedCost_runIdealTruncSteps_init_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sts : List (canonicalSchedule h).PaddedStep} {M : ℕ}
    (hchain : TreeSchedule.ChainSteps (canonPaddedSet h (Dictionary.empty U)) sts)
    (hlen : sts.length ≤ 2 * M) :
    let P := canonicalSchedule h
    let hcr := canonicalSchedule_concentrationReady h
    (∑' g₀, idealInitSeedLaw P hcr (canonPaddedSet h (Dictionary.empty U)) g₀ *
        expectedCost (P.goodSeedLaw hcr) P.sqQueryCost
          (P.runIdealTruncSteps (P.depth + 1) le_rfl sts
            (P.truncOfSeeds (P.depth + 1) g₀))) ≤
      ((240 * M * Nat.logStar n : ℕ) : ℝ≥0∞) := by
  intro P hcr
  let S₀ := canonPaddedSet h (Dictionary.empty U)
  have hc0 : S₀.card = P.cap :=
    card_canonPaddedSet h ((Dictionary.card_dom_empty U).le.trans (Nat.zero_le n))
  have hS₀ : P.nLow 0 ≤ S₀.card ∧ S₀.card ≤ P.nHigh 0 := by
    rw [P.nLow_zero_eq, P.nHigh_zero_eq, hc0]
    exact ⟨Nat.sub_le _ _, le_rfl⟩
  have hinit : idealInitSeedLaw P hcr (canonPaddedSet h (Dictionary.empty U)) =
      (evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc (P.depth + 1) le_rfl S₀)).map TreeSchedule.TruncSeeds.toFull := by
    dsimp only [idealInitSeedLaw]
    simp only [evalWith_bind, evalWith_pure]
    rfl
  rw [hinit, PMF.tsum_map_mul]
  simp only [TreeSchedule.truncOfSeeds_toFull]
  refine (TreeSchedule.expectedCost_runIdealTruncSteps_sqQueryCost_le hcr hS₀ hchain).trans
    (Nat.cast_le.mpr ?_)
  have hd : P.depth + 1 ≤ 3 * Nat.logStar n := by
    dsimp only [P]
    rw [canonicalSchedule_depth h]
    exact h.treeDepth_add_one_le_three_mul_logStar
  exact (Nat.mul_le_mul hd (by omega : 40 * sts.length ≤ 80 * M)).trans_eq (by ring)

end RehashStep

/-! ## Section 4: Cumulative Quadratic Rehash Cost -/

section SeqRehash

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- `noncomputable` per-operation quadratic rehash-size weight (`0` on non-swaps, and the two-step
delete-then-insert expected `rehashSqCost` sum on swaps). -/
private noncomputable def opRehashSqCost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (g : (canonicalSchedule h).SeedAssignment) : ℝ≥0∞ :=
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  match opSwapKeys h s o with
  | none => 0
  | some (z, x) =>
    let S₁ := (canonPaddedSet h s).erase z
    let S₂ := Insert.insert x S₁
    (rehashSqCost P g S₁ : ℝ≥0∞) +
      ∑' g₁, idealStepSeedLaw P hcr S₁ g g₁ * (rehashSqCost P g₁ S₂ : ℝ≥0∞)

/-- `noncomputable` cumulative expected `opRehashSqCost` along an operation list `ops` as `q`
advances via `opSeedWaitLaw`. -/
private noncomputable def seqRehashSqCost (h : ValidRegime U V n R p_min q_min p_max q_max) :
    Dictionary.State U → List (Dynamic.Op U) →
      PMF ((canonicalSchedule h).SeedAssignment × WaitEntries) → ℝ≥0∞
  | _, [], _ => 0
  | s, o :: ops, q =>
    (∑' g, (q.map Prod.fst) g * opRehashSqCost h s o g) +
      seqRehashSqCost h (Dynamic.step s o).1 ops (q.bind (opSeedWaitLaw h s o))

private theorem exists_op_paddedSteps_sqQueryCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : Dictionary.State U} (hs : (Dictionary.dom s).card ≤ n)
    {o : Dynamic.Op U} (hv : Dynamic.valid V n s o)
    (q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries))
    {sts : List (canonicalSchedule h).PaddedStep}
    (hchain : TreeSchedule.ChainSteps (canonPaddedSet h (Dynamic.step s o).1) sts) :
    let P := canonicalSchedule h
    let hcr := canonicalSchedule_concentrationReady h
    ∃ sts' : List P.PaddedStep,
      TreeSchedule.ChainSteps (canonPaddedSet h s) sts' ∧
      sts'.length ≤ sts.length + (if o.isUpdate then 2 else 0) ∧
      (∑' g, (q.map Prod.fst) g * opRehashSqCost h s o g) +
          (∑' g', ((q.bind (opSeedWaitLaw h s o)).map Prod.fst) g' *
            expectedCost (P.goodSeedLaw hcr) P.sqQueryCost
              (P.runIdealTruncSteps (P.depth + 1) le_rfl sts
                (P.truncOfSeeds (P.depth + 1) g'))) ≤
        ∑' g, (q.map Prod.fst) g *
          expectedCost (P.goodSeedLaw hcr) P.sqQueryCost
            (P.runIdealTruncSteps (P.depth + 1) le_rfl sts'
              (P.truncOfSeeds (P.depth + 1) g)) := by
  intro P hcr
  have hmarg := bind_opSeedWaitLaw_map_fst h s o q
  cases hsw : opSwapKeys h s o with
  | none =>
    refine ⟨sts, ?_, Nat.le_add_right _ _, ?_⟩
    · rwa [← canonPaddedSet_step_of_opSwapKeys_none h hsw]
    · simp only [hsw] at hmarg
      rw [hmarg]
      simp only [opRehashSqCost, hsw, mul_zero, tsum_zero, zero_add]
      exact le_rfl
  | some zx =>
    rcases zx with ⟨z, x⟩
    obtain ⟨hz, hx, hS₂⟩ := opSwapKeys_some_spec h hs hv hsw
    have hupd : o.isUpdate = true := by
      cases o with
      | query _ =>
        dsimp only [opSwapKeys] at hsw
        cases hsw
      | insert _ _ | delete _ => rfl
    have hc0 : (canonPaddedSet h s).card = P.cap := card_canonPaddedSet h hs
    have hcap2 : 2 ≤ P.cap := P.two_le_cap
    let S₀ := canonPaddedSet h s
    let S₁ := S₀.erase z
    let S₂ := Insert.insert x S₁
    have hc1 : S₁.card = P.cap - 1 :=
      (Finset.card_erase_of_mem hz).trans (congrArg (· - 1) hc0)
    have hx' : x ∉ S₁ := hx
    have hc2 : S₂.card = P.cap := (Finset.card_insert_of_notMem hx').trans (by omega)
    have hb1 : P.nLow 0 ≤ S₁.card ∧ S₁.card ≤ P.nHigh 0 := by
      rw [P.nLow_zero_eq, P.nHigh_zero_eq, hc1]
      omega
    have hb2 : P.nLow 0 ≤ S₂.card ∧ S₂.card ≤ P.nHigh 0 := by
      rw [P.nLow_zero_eq, P.nHigh_zero_eq, hc2]
      omega
    let st₁ := P.mkDeleteStep S₀ z hb1
    let st₂ := P.mkInsertStep S₁ x hb2
    refine ⟨st₁ :: st₂ :: sts, ⟨rfl, rfl, by rwa [← hS₂] at hchain⟩, ?_, ?_⟩
    · refine le_of_eq ?_
      rw [List.length_cons, List.length_cons, ite_eq_left hupd]
    · simp only [hsw] at hmarg
      rw [hmarg, PMF.tsum_bind_mul, ← tsum_add]
      refine tsum_le_tsum fun g₀ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [opRehashSqCost, hsw]
      rw [PMF.tsum_bind_mul, add_assoc, ← tsum_add,
        expectedCost_runIdealTruncSteps_cons hcr P.sqQueryCost st₁ (st₂ :: sts) g₀]
      refine add_le_add (rehashSqCost_le_expectedCost (P.goodSeedLaw hcr) g₀ hb1) ?_
      refine tsum_le_tsum fun g₁ => ?_
      rw [← mul_add, expectedCost_runIdealTruncSteps_cons hcr P.sqQueryCost st₂ sts g₁]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (rehashSqCost_le_expectedCost (P.goodSeedLaw hcr) g₁ hb2) le_rfl) zero_le

/-- Starting from any `q₀` with seed marginal `idealInitSeedLaw` on `Dictionary.empty U`, the
cumulative expected quadratic rehash weight along any valid history `ops` is at most
`240 * ops.countP Dynamic.Op.isUpdate * Nat.logStar n`. -/
private theorem seqRehashSqCost_init_le
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {q₀ : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    (hq₀ : q₀.map Prod.fst =
      idealInitSeedLaw (canonicalSchedule h) (canonicalSchedule_concentrationReady h)
        (canonPaddedSet h (Dictionary.empty U)))
    {ops : List (Dynamic.Op U)}
    (hvh : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) ops) :
    seqRehashSqCost h (Dictionary.empty U) ops q₀ ≤
      ((240 * ops.countP Dynamic.Op.isUpdate * Nat.logStar n : ℕ) : ℝ≥0∞) := by
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  have hchain_ex : ∀ (os : List (Dynamic.Op U)) (s : Dictionary.State U)
      (q : PMF (P.SeedAssignment × WaitEntries)),
      (Dictionary.dom s).card ≤ n → (Dynamic.spec U V n).ValidHistory s os →
      ∃ sts : List P.PaddedStep,
        TreeSchedule.ChainSteps (canonPaddedSet h s) sts ∧
        sts.length ≤ 2 * os.countP Dynamic.Op.isUpdate ∧
        seqRehashSqCost h s os q ≤
          ∑' g, (q.map Prod.fst) g *
            expectedCost (P.goodSeedLaw hcr) P.sqQueryCost
              (P.runIdealTruncSteps (P.depth + 1) le_rfl sts
                (P.truncOfSeeds (P.depth + 1) g)) := by
    intro os
    induction os with
    | nil => exact fun _ _ _ _ => ⟨[], trivial, Nat.zero_le _, zero_le⟩
    | cons o os ih =>
      intro s q hs ⟨hv, hrest⟩
      obtain ⟨sts, hch, hlen, hle⟩ :=
        ih (Dynamic.step s o).1 (q.bind (opSeedWaitLaw h s o))
          (Dynamic.card_dom_step_le_of_valid hs hv) hrest
      obtain ⟨sts', hch', hlen', hle'⟩ :=
        exists_op_paddedSteps_sqQueryCost_le h hs hv q hch
      refine ⟨sts', hch', ?_, (add_le_add le_rfl hle).trans hle'⟩
      rw [List.countP_cons]
      by_cases hu : o.isUpdate = true
      · rw [ite_eq_left hu] at hlen' ⊢
        omega
      · rw [ite_eq_right hu] at hlen' ⊢
        omega
  have hempty : (Dictionary.dom (Dictionary.empty U)).card ≤ n :=
    (Dictionary.card_dom_empty U).le.trans (Nat.zero_le n)
  obtain ⟨sts, hch, hlen, hle⟩ := hchain_ex ops (Dictionary.empty U) q₀ hempty hvh
  rw [hq₀] at hle
  exact hle.trans (expectedCost_runIdealTruncSteps_init_le h hch hlen)

end SeqRehash

/-! ## Section 5: Expected `opAmortBound` and Coupled Single-Step Lift -/

section SingleStep

/-- `noncomputable` per-operation non-rehash instruction charge covering `query`, or the base
update step (`3 * cUpdBase`) plus expected leaf dynamic-matching rounds (`28 * cUpdRounds`). -/
private noncomputable def baseCharge {U : ℕ} (q_min p_max n R : ℕ) : Dynamic.Op U → ℕ
  | .query _ => cQuery * (maxLevelStepCost q_min p_max + 1)
  | .insert _ _ | .delete _ =>
    (3 * cUpdBase + 28 * cUpdRounds) * (maxLevelStepCost q_min p_max + 1) *
      (Nat.logStar n + Nat.log 2 (n / R))

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem opAmortBound_split_of_not_query
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (sc : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (s : Dictionary.State U) {o : Dynamic.Op U} (hnq : ¬∃ u, o = .query u)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) :
    opAmortBound h sc s o sw =
      ((cUpdBase * (maxLevelStepCost q_min p_max + 1) *
          ((canonicalSchedule h).depth + 1) : ℕ) : ℝ≥0∞) +
        (match opSwapKeys h s o with
         | none => 0
         | some (z, _) =>
           (cUpdRounds : ℝ≥0∞) *
             (leafRoundsOf (canonicalSchedule h) sc sw (canonPaddedSet h s) z : ℝ≥0∞)) +
        ((cUpdReh * (maxLevelStepCost q_min p_max + 1) : ℕ) : ℝ≥0∞) *
          opRehashSqCost h s o sw.1 := by
  cases ho : o with
  | query u => exact absurd ⟨u, ho⟩ hnq
  | insert _ _ | delete _ =>
    dsimp only [opAmortBound, updAmortBound, opRehashSqCost]
    rw [← ho]
    cases opSwapKeys h s o with
    | none =>
      dsimp only
      rw [add_zero, mul_zero, add_zero]
    | some zx =>
      rcases zx with ⟨z, x⟩
      dsimp only
      rw [Nat.cast_mul cUpdRounds]

/-- Under `HasSchemeProductLaw` and pointwise `Rep`, expected `opAmortBound` is at most
`baseCharge` plus `cUpdReh * (maxLevelStepCost q_min p_max + 1)` times expected
`opRehashSqCost`. -/
private theorem tsum_opAmortBound_le {w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst)}
    {q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    {s : Dictionary.State U} (o : Dynamic.Op U)
    (hprod : HasSchemeProductLaw h w base ν q)
    (hrep : ∀ p ∈ ν.support, Rep h w base p.1 s p.2) :
    (∑' p, ν p * opAmortBound h p.1 s o (obsSW h w base p.2)) ≤
      (baseCharge q_min p_max n R o : ℝ≥0∞) +
        ((cUpdReh * (maxLevelStepCost q_min p_max + 1) : ℕ) : ℝ≥0∞) *
          ∑' g, (q.map Prod.fst) g * opRehashSqCost h s o g := by
  by_cases hq : ∃ u, o = .query u
  · rcases hq with ⟨u, rfl⟩
    dsimp only [opAmortBound, baseCharge]
    rw [PMF.tsum_mul_const]
    exact le_self_add
  · let Mq := maxLevelStepCost q_min p_max + 1
    let D := (canonicalSchedule h).depth + 1
    let L := Nat.logStar n + Nat.log 2 (n / R)
    have hD : D ≤ 3 * L :=
      ((congrArg (· + 1) (canonicalSchedule_depth h)).le.trans
        h.treeDepth_add_one_le_three_mul_logStar).trans
        (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _))
    have hb_le : cUpdBase * Mq * D ≤ 3 * cUpdBase * Mq * L :=
      (Nat.mul_le_mul_left (cUpdBase * Mq) hD).trans_eq (by ring)
    have hbc : baseCharge q_min p_max n R o = (3 * cUpdBase + 28 * cUpdRounds) * Mq * L := by
      cases o with
      | query u => exact absurd ⟨u, rfl⟩ hq
      | insert _ _ | delete _ => rfl
    have hreh : (∑' p, ν p * (((cUpdReh * Mq : ℕ) : ℝ≥0∞) *
          opRehashSqCost h s o (obsSW h w base p.2).1)) =
        ((cUpdReh * Mq : ℕ) : ℝ≥0∞) *
          ∑' g, (q.map Prod.fst) g * opRehashSqCost h s o g := by
      refine (tsum_congr fun _ => mul_left_comm _ _ _).trans ?_
      rw [ENNReal.tsum_mul_left, ← hprod.map_seed,
        PMF.tsum_map_mul ν (fun p => (obsSW h w base p.2).1) (opRehashSqCost h s o)]
    rw [hbc]
    refine (tsum_congr fun p => (congrArg (ν p * ·)
      (opAmortBound_split_of_not_query p.1 s hq (obsSW h w base p.2))).trans
        ((mul_add (ν p) _ _).trans (congrArg (· + _) (mul_add (ν p) _ _)))).trans_le ?_
    rw [tsum_add, tsum_add, PMF.tsum_mul_const]
    refine add_le_add ?_ hreh.le
    cases opSwapKeys h s o with
    | none =>
      simp only [mul_zero, tsum_zero, add_zero]
      exact Nat.cast_le.mpr (hb_le.trans (by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.le_add_right _ _))
    | some zx =>
      rcases zx with ⟨z, _⟩
      dsimp only
      have hlr := (tsum_leafRoundsOf_le hprod (canonPaddedSet h s) z
        (fun p hp => ((hrep p hp).card_leafDomOfWaitEntries _).le)).trans
        (Nat.cast_le.mpr (clog_leafN_add_two_le h))
      have hlr_term : (∑' p, ν p * ((cUpdRounds : ℝ≥0∞) *
            (leafRoundsOf (canonicalSchedule h) p.1 (obsSW h w base p.2)
              (canonPaddedSet h s) z : ℝ≥0∞))) ≤
          ((28 * cUpdRounds * Mq * L : ℕ) : ℝ≥0∞) := by
        refine (tsum_congr fun _ => mul_left_comm _ _ _).trans_le ?_
        rw [ENNReal.tsum_mul_left]
        refine (mul_le_mul_of_nonneg_left hlr zero_le).trans ?_
        rw [← Nat.cast_mul]
        have h1 : cUpdRounds ≤ cUpdRounds * Mq := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        exact Nat.cast_le.mpr ((Nat.mul_le_mul_right (28 * L) h1).trans_eq (by ring))
      refine (add_le_add (Nat.cast_le.mpr hb_le) hlr_term).trans_eq ?_
      rw [← Nat.cast_add]
      exact congrArg Nat.cast (by ring)

/-- Lift `Dispatch.exec_op_coupled` across a coupled distribution `ν` satisfying
`HasSchemeProductLaw` and pointwise `Rep`, returning an access-bounded transition kernel that
preserves `HasSchemeProductLaw` and `Rep` with expected amortized cost bounded by expected
`opAmortBound`. -/
private theorem coupled_step_advance {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {s : Dictionary.State U} (o : Dynamic.Op U) (hv : Dynamic.valid V n s o)
    {ν : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst)}
    {q : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)}
    (hprod : HasSchemeProductLaw h w base ν q)
    (hrep : ∀ p ∈ ν.support, Rep h w base p.1 s p.2) :
    let C := safeChargeImpl h hU hV hfit
    ∃ (μ : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst →
        PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst))
      (T : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
        Data rSubconst → ℝ≥0∞),
      (∀ p ∈ ν.support,
        ExecCodeDistBounded w (base + fullSpaceWords h w) (subroutineCode h w).code
          (C.prepare o p.2) ((μ p).map Prod.snd) (T p) ∧
        ∀ p' ∈ (μ p).support,
          C.decode o p'.2.regs = some (Dynamic.step s o).2 ∧
          C.rep p'.1 (Dynamic.step s o).1 p'.2 ∧
          Modifies (Block.mk base C.space).footprint p.2.mem p'.2.mem) ∧
      HasSchemeProductLaw h w base (ν.bind μ) (q.bind (opSeedWaitLaw h s o)) ∧
      (∀ p' ∈ (ν.bind μ).support, Rep h w base p'.1 (Dynamic.step s o).1 p'.2) ∧
      (∑' p, ν p * T p) + (∑' p', (ν.bind μ) p' * (potential h w base p'.2 : ℝ≥0∞)) ≤
        (∑' p, ν p * opAmortBound h p.1 s o (obsSW h w base p.2)) +
          ∑' p, ν p * (potential h w base p.2 : ℝ≥0∞) := by
  classical
  intro C
  have hrun (p) (hp : p ∈ ν.support) :=
    exec_op_coupled h hU hV hfit hv (C.prepare_rep (hrep p hp) hv) (C.prepare_argMatch o p.2)
  let stepD (p : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst) : PMF (Data rSubconst) :=
    if hp : p ∈ ν.support then (hrun p hp).choose else PMF.pure p.2
  let T (p : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst) : ℝ≥0∞ :=
    if hp : p ∈ ν.support then (hrun p hp).choose_spec.choose else 0
  have hstepD (p) (hp : p ∈ ν.support) : stepD p = (hrun p hp).choose := dite_eq_left hp
  have hTp (p) (hp : p ∈ ν.support) : T p = (hrun p hp).choose_spec.choose := dite_eq_left hp
  let μ (p : Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst) :
      PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst) :=
    (stepD p).map (p.1, ·)
  have hstep : ∀ p ∈ ν.support,
      ExecCodeDistBounded w (base + fullSpaceWords h w) (subroutineCode h w).code
        (C.prepare o p.2) ((μ p).map Prod.snd) (T p) ∧
      ∀ p' ∈ (μ p).support,
        C.decode o p'.2.regs = some (Dynamic.step s o).2 ∧
        C.rep p'.1 (Dynamic.step s o).1 p'.2 ∧
        Modifies (Block.mk base C.space).footprint p.2.mem p'.2.mem := by
    intro p hp
    obtain ⟨he, -, hsup, -⟩ := (hrun p hp).choose_spec.choose_spec
    dsimp only [μ]
    rw [hstepD p hp, hTp p hp, subroutineCode_code]
    have hsnd : ((hrun p hp).choose.map (p.1, ·)).map Prod.snd = (hrun p hp).choose :=
      (PMF.map_comp _ _ _).trans (PMF.map_id _)
    refine ⟨he.congr_dist hsnd.symm le_rfl, fun p' hp' => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp'
    exact hsup z hz
  refine ⟨μ, T, hstep, hprod.bind_opSeedWaitLaw s o μ fun p hp => ?_, fun p' hp' => ?_, ?_⟩
  · obtain ⟨-, hlaw, -, -⟩ := (hrun p hp).choose_spec.choose_spec
    dsimp only [μ]
    rw [hstepD p hp, PMF.map_comp, ← obsSW_congr_mem h w base (C.prepare_mem o p.2)]
    exact (PMF.map_comp (obsSW h w base) (hrun p hp).choose (p.1, ·)).symm.trans
      (congrArg (PMF.map (p.1, ·)) hlaw)
  · obtain ⟨p, hp, hp'⟩ := (PMF.mem_support_bind_iff ..).mp hp'
    obtain ⟨-, hr', -⟩ := (hstep p hp).2 p' hp'
    exact hr'
  · rw [PMF.tsum_bind_mul, ← tsum_add]
    have hpt : (∑' p, ν p * (T p + ∑' p', μ p p' * (potential h w base p'.2 : ℝ≥0∞))) ≤
        ∑' p, ν p * (opAmortBound h p.1 s o (obsSW h w base p.2) +
          (potential h w base p.2 : ℝ≥0∞)) :=
      PMF.tsum_mul_mono_support ν fun p hp => by
        obtain ⟨-, -, -, ham⟩ := (hrun p hp).choose_spec.choose_spec
        dsimp only [μ]
        rw [hstepD p hp, hTp p hp,
          PMF.tsum_map_mul _ (p.1, ·) (fun p' => (potential h w base p'.2 : ℝ≥0∞)),
          add_comm (opAmortBound h p.1 s o (obsSW h w base p.2))]
        exact ham
    refine (tsum_congr fun _ => (mul_add _ _ _).symm).trans_le (hpt.trans_eq ?_)
    rw [← tsum_add]
    exact tsum_congr fun _ => mul_add _ _ _

end SingleStep

/-! ## Section 6: Public Cost Constants, Charge, and Initial Distributional Invariant -/

/-- `noncomputable` universal expected-amortized per-update multiplier combining the base step
(`3 * cUpdBase`), expected leaf dynamic-matching rounds (`28 * cUpdRounds`), and expected
quadratic rehash cost (`240 * cUpdReh`). -/
noncomputable def cUpd : ℕ := 3 * cUpdBase + 28 * cUpdRounds + 240 * cUpdReh

/-- `noncomputable` universal expected-initialization multiplier (`3 * cInitTree + 436`, absorbing
the `3`-step `allocSpan` and `433`-step `initSetup` prologue). -/
@[expose] noncomputable def cInit : ℕ := 3 * cInitTree + 436

/-- `noncomputable` universal initial-potential multiplier (`30300 * potWeight`, matching
`3 * potWeight * 10100`). -/
@[expose] noncomputable def cInitPot : ℕ := 30300 * potWeight

/-- `noncomputable` per-operation amortized instruction charge:
`cQuery * (maxLevelStepCost q_min p_max + 1)` for `query`, and
`cUpd * (maxLevelStepCost q_min p_max + 1) * (Nat.logStar n + Nat.log 2 (n / R))` for `insert` and
`delete`. At `R = n`, `Nat.log 2 (n / R) = 0`; at the degenerate boundaries `R = 0` or `R > n`
(both excluded by `ValidRegime`), natural-number division yields `n / R = 0` and hence
`Nat.log 2 (n / R) = 0`. -/
@[expose] noncomputable def amortCharge {U : ℕ} (q_min p_max n R : ℕ) : Dynamic.Op U → ℕ
  | .query _ => cQuery * (maxLevelStepCost q_min p_max + 1)
  | .insert _ _ | .delete _ =>
    cUpd * (maxLevelStepCost q_min p_max + 1) * (Nat.logStar n + Nat.log 2 (n / R))

/-- Initial distributional invariant for a coupled `(scheme, x)` distribution `ν₀` produced by
`setup_exec_coupled` or `initFresh_exec_coupled` at `Dictionary.empty U`. -/
structure InitDistInv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (ν₀ : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst)) : Prop where
  /-- `(scheme, obsSW h w base x)` follows the independent product of `schemePMF` and the
  idealized initial seed law paired with `canonFullWait` on `P.paddedDom P.initPaddedDict`. -/
  law :
    let P := canonicalSchedule h
    let S_init := P.paddedDom P.initPaddedDict
    let q_init := evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
      (P.initIdealTrunc (P.depth + 1) le_rfl S_init >>= fun ts => pure ts.toFull)
    ν₀.map (fun p => (p.1, obsSW h w base p.2)) =
      (schemePMF (leafU P) (leafN P)).bind
        (fun sc => q_init.map fun g => (sc, (g, canonFullWait P g S_init)))
  /-- Every supported state represents `Dictionary.empty U` with potential at most
  `cInitPot * n`. -/
  support : ∀ p ∈ ν₀.support,
    Rep h w base p.1 (Dictionary.empty U) p.2 ∧
    potential h w base p.2 ≤ cInitPot * n

/-- Access-bounded specialization of `SeedCoupled.ExecStepsOfFn` for `subroutineCode h w`, keeping
every operation's `ExecCodeDistBounded w (base + fullSpaceWords h w)` derivation (all intermediate
loads and stores strictly below `base + fullSpaceWords h w`; no `≥ base` lower bound when
`base > 0`). -/
abbrev ExecStepsOfFnBounded {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) :
    Dictionary.State U → List (Dynamic.Op U) →
      PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst) →
      PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst) →
      ℝ≥0∞ → Prop :=
  SeedCoupled.ExecStepsOfFn (D := Dynamic.spec U V n)
    (fun _ o x μ T =>
      ExecCodeDistBounded w (base + fullSpaceWords h w) (subroutineCode h w).code
        ((subroutineCode h w).prepare encode o x) μ T)
    (fun o x θ' s' y a =>
      decode o y.regs = some a ∧ Rep h w base θ' s' y ∧
        Modifies (Block.mk base (fullSpaceWords h w)).footprint x.mem y.mem)

/-! ## Section 7: `ExecStepsOfFn` Potential Telescoping -/

section Telescope

private theorem baseCharge_sum_add_rehash_le {U : ℕ} (q_min p_max n R : ℕ)
    (ops : List (Dynamic.Op U)) :
    (ops.map (baseCharge q_min p_max n R)).sum +
        cUpdReh * (maxLevelStepCost q_min p_max + 1) *
          (240 * ops.countP Dynamic.Op.isUpdate * Nat.logStar n) ≤
      (ops.map (amortCharge q_min p_max n R)).sum := by
  let Mq := maxLevelStepCost q_min p_max + 1
  let ls := Nat.logStar n
  let lg := Nat.log 2 (n / R)
  have hupd : (3 * cUpdBase + 28 * cUpdRounds) * Mq * (ls + lg) +
      cUpdReh * Mq * (240 * ls) ≤ cUpd * Mq * (ls + lg) := by
    have hle : cUpdReh * Mq * (240 * ls) ≤ cUpdReh * Mq * (240 * (ls + lg)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 240 (Nat.le_add_right ls lg))
    refine (Nat.add_le_add_left hle _).trans_eq ?_
    dsimp only [cUpd]
    ring
  induction ops with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.mul_zero, Nat.zero_mul,
      Nat.add_zero]
    exact le_rfl
  | cons o os ih =>
    cases o with
    | query _ =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Dynamic.Op.isUpdate,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, baseCharge, amortCharge]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left ih _
    | insert _ _ | delete _ =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Dynamic.Op.isUpdate,
        ↓reduceIte, baseCharge, amortCharge]
      refine le_trans (le_of_eq ?_) (Nat.add_le_add hupd ih)
      dsimp only [Mq, ls, lg]
      ring

variable {U V n R p_min q_min p_max q_max : ℕ}

private structure CoupledStepState (h : ValidRegime U V n R p_min q_min p_max q_max) where
  dict : Dictionary.State U
  dist : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) × Data rSubconst)
  swLaw : PMF ((canonicalSchedule h).SeedAssignment × WaitEntries)

/-- Starting from any initial coupled distribution `ν₀` satisfying `InitDistInv h w base ν₀`, every
valid oblivious operation history `ops` of `Dynamic.spec U V n` from `Dictionary.empty U` executes
under `ExecStepsOfFnBounded h w base` (every intermediate load and store strictly below
`base + fullSpaceWords h w`) with exact final scheme marginal `schemePMF`,
`Rep` on the final abstract state, and expected total operation-body time plus expected final
potential at most `cInitPot * n + (ops.map (amortCharge q_min p_max n R)).sum`. -/
theorem steps_expected_amortized_of_init {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : Fits w U) (hV : Fits w V) (hfit : Fits w (base + fullSpaceWords h w))
    {ν₀ : PMF (Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ×
      Data rSubconst)}
    (hinv : InitDistInv h w base ν₀)
    (ops : List (Dynamic.Op U))
    (hvh : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) ops) :
    let C := safeChargeImpl h hU hV hfit
    ∃ (ν_f : PMF (C.Seed × Data rSubconst)) (T_ops : ℝ≥0∞),
      ExecStepsOfFnBounded h w base (Dictionary.empty U) ops ν₀ ν_f T_ops ∧
      ν_f.map Prod.fst = schemePMF (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)) ∧
      (∀ p ∈ ν_f.support,
        C.rep p.1 ((Dynamic.spec U V n).run (Dictionary.empty U) ops).1 p.2) ∧
      T_ops + ∑' p, ν_f p * (C.potential p.1 p.2 : ℝ≥0∞) ≤
        ((cInitPot * n : ℕ) : ℝ≥0∞) +
          ((ops.map (amortCharge q_min p_max n R)).sum : ℝ≥0∞) := by
  intro C
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let S_init := P.paddedDom P.initPaddedDict
  let q₀ := (idealInitSeedLaw P hcr S_init).map fun g => (g, canonFullWait P g S_init)
  let cR : ℝ≥0∞ := ((cUpdReh * (maxLevelStepCost q_min p_max + 1) : ℕ) : ℝ≥0∞)
  have hprod₀ : HasSchemeProductLaw h w base ν₀ q₀ :=
    Eq.trans hinv.law (congrArg (PMF.bind _) (funext fun sc =>
      (PMF.map_comp (fun g => (g, canonFullWait P g S_init))
        (idealInitSeedLaw P hcr S_init) (sc, ·)).symm))
  let pot (st : CoupledStepState h) : ℝ≥0∞ :=
    ∑' p, st.dist p * (potential h w base p.2 : ℝ≥0∞)
  let inv (os : List (Dynamic.Op U)) (st : CoupledStepState h) : Prop :=
    (Dynamic.spec U V n).ValidHistory st.dict os ∧
    HasSchemeProductLaw h w base st.dist st.swLaw ∧
    ∀ p ∈ st.dist.support, Rep h w base p.1 st.dict p.2
  let exec (os : List (Dynamic.Op U)) (st stf : CoupledStepState h) (T acc : ℝ≥0∞) : Prop :=
    stf.dict = ((Dynamic.spec U V n).run st.dict os).1 ∧
    ExecStepsOfFnBounded h w base st.dict os st.dist stf.dist T ∧
    acc = ((os.map (baseCharge q_min p_max n R)).sum : ℝ≥0∞) +
      cR * seqRehashSqCost h st.dict os st.swLaw
  obtain ⟨stf, T_ops, acc, ⟨hdict, hex, hacc⟩, ⟨-, hprodf, hrepf⟩, ham⟩ :=
    expectedAmortizedSequence pot inv exec
      (fun st => ⟨rfl, (by
        dsimp only [ExecStepsOfFnBounded]
        exact SeedCoupled.ExecStepsOfFn.nil (D := Dynamic.spec U V n) st.dict st.dist), by
        simp only [List.map_nil, List.sum_nil, Nat.cast_zero, seqRehashSqCost, mul_zero,
          add_zero]⟩)
      (fun o os st ⟨⟨hv, hrest⟩, hprod, hrep⟩ => by
        obtain ⟨μ, T, hstep, hprod', hrep', hcost⟩ :=
          coupled_step_advance h hU hV hfit o hv hprod hrep
        refine ⟨⟨(Dynamic.step st.dict o).1, st.dist.bind μ,
            st.swLaw.bind (opSeedWaitLaw h st.dict o)⟩,
          ∑' p, st.dist p * T p,
          (baseCharge q_min p_max n R o : ℝ≥0∞) +
            cR * ∑' g, (st.swLaw.map Prod.fst) g * opRehashSqCost h st.dict o g,
          ⟨hrest, hprod', hrep'⟩,
          hcost.trans (add_le_add (tsum_opAmortBound_le o hprod hrep) le_rfl),
          fun _ _ _ ⟨hd, hr, hc⟩ =>
            ⟨hd, SeedCoupled.ExecStepsOfFn.cons hstep hr, ?_⟩⟩
        rw [hc]
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, seqRehashSqCost, mul_add]
        ac_rfl)
      ops ⟨Dictionary.empty U, ν₀, q₀⟩ ⟨hvh, hprod₀, fun p hp => (hinv.support p hp).1⟩
  have hq₀ : q₀.map Prod.fst = idealInitSeedLaw P hcr (canonPaddedSet h (Dictionary.empty U)) := by
    dsimp only [q₀, S_init, P]
    rw [PMF.map_comp, ← canonPaddedSet_empty h]
    exact PMF.map_id _
  have hacc_le : acc ≤ ((ops.map (amortCharge q_min p_max n R)).sum : ℝ≥0∞) := by
    rw [hacc]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (seqRehashSqCost_init_le h hq₀ hvh) zero_le)).trans ?_
    dsimp only [cR]
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact Nat.cast_le.mpr (baseCharge_sum_add_rehash_le q_min p_max n R ops)
  have hpot₀ : pot ⟨Dictionary.empty U, ν₀, q₀⟩ ≤ ((cInitPot * n : ℕ) : ℝ≥0∞) :=
    PMF.tsum_mul_le_of_support ν₀ fun p hp => Nat.cast_le.mpr (hinv.support p hp).2
  exact ⟨stf.dist, T_ops, hex, hprodf.map_fst, fun p hp => hdict ▸ hrepf p hp,
    ham.trans ((add_le_add hacc_le hpot₀).trans_eq (add_comm _ _))⟩

end Telescope

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

end
