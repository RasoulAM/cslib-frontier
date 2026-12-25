/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import Batteries.Data.Nat.Bitwise.Lemmas
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seed-Prefix Facility and Cubby Load Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). This module establishes the high-probability facility
load concentration (`FacConc`, `toOuterMeasure_not_facConc_le`), high-probability joint failure
bound on `FacConc ∧ ¬ CubbyConc` (`CubbyConc`, `toOuterMeasure_facConc_and_not_cubbyConc_le`),
and deterministic 3-case cubby-level Zone-2 spillover conservation
(`sum_cubbySpillover_le_zone2Slots`) over uniformly sampled 32-seed prefixes
`KickSeedPrefix c U n_max 32` for the large-capacity quotiented `k`-kick tree supporting
Section 5.1 (printed pp. 27-30 / PDF pp. 28-31) of [BenderFarachColtonKuszmaulKuszmaulLiu2022]
(`arXiv:2111.00602v2`) over Thorup's double tabulation ([Thorup2013]).

The concrete `KickSeedPrefix` facility/cubby load-concentration bounds and deterministic 3-case
cubby-level Zone-2 spillover accounting in this file are **original** formalization adaptations for
seeded Word-RAM execution toward #5186 rather than verbatim transcriptions of standalone paper
lemmas.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.deltaFac`, `deltaCub`, `zone2Slots`,
  `capBackFac`, `kIndepKick`, `mConc`: per-facility and per-cubby concentration margins, Zone-2
  overflow slot budget, per-facility spillover cap, seed independence degree, and moment exponent.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.facLoad`, `cubbyLoad`, `FacConc`, `CubbyConc`:
  per-facility and per-cubby key counts under `encodeKey` and their concentration predicates.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sum_cubbySpillover_le_zone2Slots`: deterministic
  3-case cubby-level spillover conservation bounding total Zone-2 overflow by `zone2Slots n_max`
  and per-facility spillover by `capBackFac n_max + deltaFac n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_not_facConc_le`,
  `toOuterMeasure_facConc_and_not_cubbyConc_le`, `cubbyLoad_le_three_of_conc`,
  `toOuterMeasure_cubbyLoad_gt_six_le`: inverse-polynomial upper bounds
  `≤ 1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` on `¬ FacConc` (`Seed 0`) and
  `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`), plus the `≤ 6 * cubbySize n_max` cubby-load
  concentration bound for `#Z_pot ≤ 2 * n_max`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.one_le_mConc`, `le_slabScale_of_kickThreshold`,
  `bkt_hs5`, `mConc_scaled_le_slabScale_sq`, `mConc_mul_scale_pow_le_kIndepKick`,
  `mConc_mul_le_kIndepKick`, `two_mul_half_pow_mConc_le`, `redBitsKick_le_cTab_mul_bChar`:
  positivity of `mConc` and large-regime scale, limb-count, moment-budget, tail, and input-width
  bounds reused by downstream concentration modules.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.facOfSeed0`, `facOfSeed0_lt`,
  `encodeKey_fac_eq_facOfSeed0`, `cLoc01Seed`, `encodeKey_cLocal_eq_cLoc01Seed`: `Seed 0` and
  `(Seed 0, Seed 1)` facility and cubby coordinate maps, range bound, and `encodeKey` projection
  identities reused by downstream concentration modules.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sum_facLoad`, `sum_cubbyLoad`: exact partition
  sum identities connecting `facLoad` and `cubbyLoad` to `sum_cubbySpillover_le_zone2Slots`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_seed_bad_of_goodTop_le`,
  `toOuterMeasure_not_goodTop_single_le`, `dens_union_le_inv_256`: two-stage double-tabulation
  union bound, single-seed `GoodTop` failure bound `≤ 1 / (256 * n_max ^ (SuccinctWhp.cEff c + 4))`,
  and finite-index bottom-table density union bound at the same budget.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284-1297 (`arXiv:2111.00602v2`, Section 5.1, printed pp. 27-30 / PDF pp. 28-31).
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Concentration margins, scale separation, and moment budget -/

/-- Per-facility load concentration margin
`n_max / (SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2))`. -/
@[expose] def deltaFac (n_max : ℕ) : ℕ :=
  n_max / (SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2))

/-- Per-cubby load concentration margin `(slabScale n_max) ^ 4 / 64`. -/
@[expose] def deltaCub (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 4 / 64

/-- Total Zone-2 shared backyard overflow slots
`n_max - SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max`. -/
@[expose] def zone2Slots (n_max : ℕ) : ℕ :=
  n_max - SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max

/-- Per-facility Zone-2 spillover budget `8 * deltaFac n_max + cubbySize n_max` before cubby-level
margin slack. -/
@[expose] def capBackFac (n_max : ℕ) : ℕ :=
  8 * deltaFac n_max + cubbySize n_max

/-- Required `k`-wise independence degree `(slabScale n_max) ^ 28` for large-regime
double-tabulation seeds. -/
@[expose] def kIndepKick (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 28

/-- Moment exponent `(SuccinctWhp.cEff c + 6) * (⌊log₂ n_max⌋ + 1)` for `2m`-th moment
concentration. -/
@[expose] def mConc (c n_max : ℕ) : ℕ :=
  (SuccinctWhp.cEff c + 6) * (Nat.log 2 n_max + 1)

/-- Positivity `1 ≤ mConc c n_max`. -/
theorem one_le_mConc (c n_max : ℕ) : 1 ≤ mConc c n_max :=
  Nat.mul_pos (Nat.add_pos_right _ (by decide)) (Nat.succ_pos _)

/-- Above `kickThreshold c`, `64000000000000000000 ≤ slabScale n_max`. -/
theorem le_slabScale_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    64000000000000000000 ≤ slabScale n_max :=
  (log_ge_big_of_kickThreshold hth).trans (SuccinctWhp.log_le_scaleWhp n_max)

/-- Limb-count admissibility `5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max` above `kickThreshold c`. -/
theorem bkt_hs5 {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hb4 : 4 ≤ SuccinctWhp.bCharWhp n_max := by stride_omega
  exact (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos hb4)

private theorem deltaFac_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 10 / 8 ≤ deltaFac n_max ∧
      deltaFac n_max < 2 * (slabScale n_max) ^ 10 + 1 := by
  have hFL12 := numFac_mul_scale_pow12_le hth
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hF : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  have hL : 0 < slabScale n_max := slabScale_pos n_max
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr
      (((by ring : _ = SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 2 *
          (8 * ((slabScale n_max) ^ 10 / 8))).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_div_le _ 8))).trans
        ((by ring : _ = SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12).trans_le hFL12)),
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      have : 0 < SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2) := by positivity
      nlinarith
        [show (slabScale n_max) ^ 12 = (slabScale n_max) ^ 2 * (slabScale n_max) ^ 10 by ring])⟩

attribute [local wram_arith] cTabKick qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff

/-- Above `kickThreshold c`, any `k ≤ 256000000` satisfies
`k * mConc c n_max ≤ (slabScale n_max) ^ 2`. -/
theorem mConc_scaled_le_slabScale_sq {c n_max k : ℕ} (hth : kickThreshold c ≤ n_max)
    (hk : k ≤ 256000000) :
    k * mConc c n_max ≤ (slabScale n_max) ^ 2 := by
  have hC1 : 448 ≤ cTabKick c + 4 := by stride_omega
  have hQ : 32 * (SuccinctWhp.cEff c + 6) ≤ qTabKick c := by stride_omega
  set M := 16 * (cTabKick c + 4) ^ 2 * qTabKick c
  have hM_ge : 512000000 * (SuccinctWhp.cEff c + 6) ≤ 16 * M := by
    dsimp only [M]
    nlinarith [Nat.pow_le_pow_left hC1 2]
  have hM_sq : 16 * M ≤ bMinKick c := by
    rw [bMinKick_eq]
    omega
  have hcEff : 512000000 * (SuccinctWhp.cEff c + 6) ≤ slabScale n_max :=
    (hM_ge.trans hM_sq).trans
      ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans (SuccinctWhp.log_le_scaleWhp n_max))
  have h2k : 2 * k * (SuccinctWhp.cEff c + 6) ≤ slabScale n_max := by nlinarith
  unfold mConc
  nlinarith [SuccinctWhp.log_le_scaleWhp n_max, le_slabScale_of_kickThreshold hth]

/-- Above `kickThreshold c`, `2 * mConc c n_max * (a * (slabScale n_max) ^ p) ≤ kIndepKick n_max`
whenever `2 * a ≤ 256000000` and `p + 2 ≤ 28`. -/
theorem mConc_mul_scale_pow_le_kIndepKick {c n_max a p : ℕ} (hth : kickThreshold c ≤ n_max)
    (ha : 2 * a ≤ 256000000) (hp : p + 2 ≤ 28) :
    2 * mConc c n_max * (a * (slabScale n_max) ^ p) ≤ kIndepKick n_max :=
  calc 2 * mConc c n_max * (a * (slabScale n_max) ^ p)
      = (2 * a * mConc c n_max) * (slabScale n_max) ^ p := by ring
    _ ≤ (slabScale n_max) ^ (2 + p) :=
        (Nat.mul_le_mul_right _ (mConc_scaled_le_slabScale_sq hth ha)).trans_eq
          (Nat.pow_add _ 2 p).symm
    _ ≤ kIndepKick n_max := Nat.pow_le_pow_right (slabScale_pos n_max) (by omega)

/-- Independence budget bound `20 * mConc c n_max * (slabScale n_max) ^ 6 ≤ kIndepKick n_max`. -/
theorem mConc_mul_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    20 * mConc c n_max * (slabScale n_max) ^ 6 ≤ kIndepKick n_max :=
  (mConc_mul_scale_pow_le_kIndepKick hth (a := 10) (p := 6) (by decide) (by decide)).trans_eq'
    (by ring)

/-- Tail bound `2 * (1 / 2) ^ mConc c n_max ≤ 1 / (256 * n_max ^ (SuccinctWhp.cEff c + 5))`. -/
theorem two_mul_half_pow_mConc_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * ((1 : ℝ) / 2) ^ mConc c n_max ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
  have hm := log_ge_of_kickThreshold hth
  have hexp : 9 + (SuccinctWhp.cEff c + 5) * (Nat.log 2 n_max + 1) ≤ mConc c n_max := by
    unfold mConc
    nlinarith
  have hpow_nat : 512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 2 ^ mConc c n_max := by nat_log
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith [show (512 : ℝ) * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5) ≤ (2 : ℝ) ^ mConc c n_max by
    exact_mod_cast hpow_nat]

/-! ## Section 2: Facility and cubby loads and deterministic 3-case spillover conservation -/

/-- Facility load count of `S` at facility `f` under `encodeKey`. -/
@[expose] def facLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℕ :=
  #{u ∈ S | (encodeKey c U n_max θ u).fac = f.val}

/-- Cubby load count of `S` at `(f, cl)` under `encodeKey`. -/
@[expose] def cubbyLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) : ℕ :=
  #{u ∈ S | (encodeKey c U n_max θ u).fac = f.val ∧ (encodeKey c U n_max θ u).cLocal = cl.val}

/-- Per-facility load concentration event: every facility load lies within `deltaFac n_max + 1`
of `n / SuccinctWhp.numBucketsWhp n_max`. -/
@[expose] def FacConc (n_max n : ℕ) (load : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ) : Prop :=
  ∀ f, load f ≤ n / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 ∧
    n / SuccinctWhp.numBucketsWhp n_max ≤ load f + deltaFac n_max + 1

/-- Per-cubby load concentration event: every cubby load at facility `f` lies within
`deltaCub n_max + 1` of `loadF f / cubbiesPerFac n_max`. -/
@[expose] def CubbyConc (n_max : ℕ) (loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ)
    (loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ) : Prop :=
  ∀ f cl, loadC f cl ≤ loadF f / cubbiesPerFac n_max + deltaCub n_max + 1 ∧
    loadF f / cubbiesPerFac n_max ≤ loadC f cl + deltaCub n_max + 1

private theorem cubbiesPerFac_lt_two_pow6 (n_max : ℕ) :
    cubbiesPerFac n_max < 2 * (slabScale n_max) ^ 6 := by
  have h := cubbiesPerFac_lt n_max
  rwa [Nat.pow_succ, Nat.mul_comm, ← cubbySize, cubbySize_eq_slabScale_pow] at h

private theorem deltaCub_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    0 < deltaCub n_max ∧ (slabScale n_max) ^ 4 ≤ 128 * deltaCub n_max ∧
      deltaCub n_max + 1 ≤ (slabScale n_max) ^ 6 := by
  have hL := le_slabScale_of_kickThreshold hth
  have hL4 : 64 ≤ (slabScale n_max) ^ 4 :=
    (by omega : 64 ≤ slabScale n_max).trans (Nat.le_self_pow (by decide) _)
  have hL46 : (slabScale n_max) ^ 4 ≤ (slabScale n_max) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  unfold deltaCub
  omega

private theorem sum_fiber_hit_card_eq {α β γ : Type*} [DecidableEq β]
    (S : Finset α) (toW : α → β) (W : Finset β) (hW : ∀ u ∈ S, toW u ∈ W)
    (hVal : β → γ) (hit : α → γ → Prop) [DecidableRel hit] :
    ∑ z : W, (#(S.filter fun u => toW u = z.val ∧ hit u (hVal z.val)) : ℝ) =
      (#(S.filter fun u => hit u (hVal (toW u))) : ℝ) := by
  rw [← Nat.cast_sum,
    Finset.sum_coe_sort W (fun z => #(S.filter fun u => toW u = z ∧ hit u (hVal z))),
    Finset.card_eq_sum_card_fiberwise (f := toW) (t := W)
      (fun u hu => Finset.mem_coe.mpr (hW u (Finset.mem_filter.mp hu).1))]
  refine congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_congr rfl fun z _ =>
    congrArg Finset.card (Finset.ext fun u => ?_))
  simp only [Finset.mem_filter]
  grind

/-- Facility loads partition `S`: `∑ f, facLoad c U n_max θ S f = #S` for every `c, U, n_max, θ`.
-/
theorem sum_facLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) :
    ∑ f, facLoad c U n_max θ S f = #S := by
  let toF (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ u).fac,
      Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (evalFacSeed_lt c U n_max θ _)⟩
  simpa only [facLoad, Fin.ext_iff] using
    (Finset.card_eq_sum_card_fiberwise (f := toF) (s := S) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

/-- Cubby loads partition each facility whenever `0 < cubbiesPerFac n_max`:
`∑ cl, cubbyLoad c U n_max θ S f cl = facLoad c U n_max θ S f`. -/
theorem sum_cubbyLoad {c U n_max : ℕ} (hcf : 0 < cubbiesPerFac n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    ∑ cl, cubbyLoad c U n_max θ S f cl = facLoad c U n_max θ S f := by
  have hcl (u : Fin U) : (encodeKey c U n_max θ u).cLocal < cubbiesPerFac n_max := by
    change _ % max 1 (cubbiesPerFac n_max) < cubbiesPerFac n_max
    rw [max_eq_right hcf]
    exact Nat.mod_lt _ hcf
  let toCl (u : Fin U) : Fin (cubbiesPerFac n_max) := ⟨(encodeKey c U n_max θ u).cLocal, hcl u⟩
  simpa only [cubbyLoad, facLoad, Finset.filter_filter, toCl, Fin.ext_iff] using
    (Finset.card_eq_sum_card_fiberwise (f := toCl)
      (s := S.filter fun u => (encodeKey c U n_max θ u).fac = f.val) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

private theorem cubbiesPerFac_mul_deltaCub_le_deltaFac {c n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) :
    cubbiesPerFac n_max * (deltaCub n_max + 1) + 4 ≤ deltaFac n_max := by
  set L := slabScale n_max
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hL4 : 1024 ≤ L ^ 4 := (by omega : 1024 ≤ L).trans (Nat.le_self_pow (by decide) L)
  have hcf := cubbiesPerFac_lt_two_pow6 n_max
  have h1 : (cubbiesPerFac n_max * (L ^ 4 / 64 + 1) + 4) * 8 ≤ L ^ 6 * L ^ 4 := by
    nlinarith [one_le_pow₀ (by omega : 1 ≤ L) (n := 6),
      show 16 * (L ^ 4 / 64) + 48 ≤ L ^ 4 by omega]
  exact ((Nat.le_div_iff_mul_le (by decide)).mpr (h1.trans_eq (by ring))).trans
    (deltaFac_bounds hth).1

private theorem four_mul_fac_deltaFac_le (n_max : ℕ) :
    SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) +
      4 * (SuccinctWhp.numBucketsWhp n_max * deltaFac n_max) ≤ n_max := by
  set F := SuccinctWhp.numBucketsWhp n_max
  have h1 : F * (8 * (slabScale n_max) ^ 2) * deltaFac n_max ≤ n_max := Nat.mul_div_le _ _
  have hL2 : 1 ≤ (slabScale n_max) ^ 2 := one_le_pow₀ (slabScale_pos n_max)
  have h4δ : 4 * deltaFac n_max ≤ n_max / F :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by
      change 4 * deltaFac n_max * F ≤ n_max
      nlinarith)
  have hsum : cubbiesPerFac n_max * cubbySize n_max + 4 * deltaFac n_max ≤ n_max / F :=
    Nat.add_le_of_le_sub h4δ (Nat.div_mul_le_self _ _)
  nlinarith [Nat.mul_le_mul_left F hsum, Nat.mul_div_le n_max F]

private theorem facSpillover_le_capBackFac {n_max n : ℕ} (hδ : 1 ≤ deltaFac n_max)
    (hn : n ≤ n_max) {loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ}
    (hfac : FacConc n_max n loadF) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    loadF f - cubbiesPerFac n_max * cubbySize n_max ≤ capBackFac n_max := by
  have hlt : n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max <
      cubbySize n_max * (cubbiesPerFac n_max + 1) :=
    Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  have hcf_mul : cubbySize n_max * (cubbiesPerFac n_max + 1) =
      cubbiesPerFac n_max * cubbySize n_max + cubbySize n_max := by ring
  have hhi := (hfac f).1
  have hdiv_le : n / SuccinctWhp.numBucketsWhp n_max ≤ n_max / SuccinctWhp.numBucketsWhp n_max :=
    Nat.div_le_div_right hn
  unfold capBackFac
  omega

private theorem facLoad_le_two_mul_cubbies {c n_max n : ℕ} (hth : kickThreshold c ≤ n_max)
    (hn : n ≤ n_max) {loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ}
    (hfac : FacConc n_max n loadF) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    loadF f ≤ 2 * (cubbiesPerFac n_max * cubbySize n_max) := by
  let L := slabScale n_max
  have hL : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hcf_lo : L ^ 6 / 2 < cubbiesPerFac n_max := cubbiesPerFac_bounds hth
  have hK_eq : cubbySize n_max = L ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hδ1 := cubbiesPerFac_mul_deltaCub_le_deltaFac hth
  have hspill := facSpillover_le_capBackFac (by omega) hn hfac f
  have hδ_ub : deltaFac n_max < 2 * L ^ 10 + 1 := (deltaFac_bounds hth).2
  have hK_le : cubbySize n_max ≤ L ^ 10 := hK_eq ▸ Nat.pow_le_pow_right (by omega) (by decide)
  have h17 : 17 * L ^ 10 ≤ cubbiesPerFac n_max * L ^ 6 := by
    nlinarith [show L ^ 12 = L ^ 2 * L ^ 10 by ring, show L ^ 12 = L ^ 6 * L ^ 6 by ring,
      (by omega : 34 ≤ L).trans (Nat.le_self_pow (by decide : 2 ≠ 0) L),
      show L ^ 6 ≤ 2 * cubbiesPerFac n_max by omega]
  unfold capBackFac at hspill
  rw [hK_eq] at hspill ⊢
  omega

/-- **3-case cubby-level spillover conservation**: for `kickThreshold c ≤ n_max`, `n ≤ n_max`,
facility loads summing to `n` (`∑ f, loadF f = n`), and cubby loads partitioning each facility
(`∀ f, ∑ cl, loadC f cl = loadF f`), whenever `FacConc n_max n loadF` and
`CubbyConc n_max loadF loadC` hold, total cubby-full spillover across all Zone-1 cubbies is at
most `zone2Slots n_max`, and every facility's cubby-full spillover is at most
`capBackFac n_max + deltaFac n_max`. -/
theorem sum_cubbySpillover_le_zone2Slots {c n_max n : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n ≤ n_max)
    (loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ)
    (loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ)
    (hsumF : ∑ f, loadF f = n)
    (hsumC : ∀ f, ∑ cl, loadC f cl = loadF f)
    (hfac : FacConc n_max n loadF)
    (hcub : CubbyConc n_max loadF loadC) :
    (∑ f, ∑ cl, (loadC f cl - cubbySize n_max)) ≤ zone2Slots n_max ∧
      ∀ f, (∑ cl, (loadC f cl - cubbySize n_max)) ≤ capBackFac n_max + deltaFac n_max := by
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  have hCf_half := cubbiesPerFac_mul_deltaCub_le_deltaFac hth
  have h4Fδ := four_mul_fac_deltaFac_le n_max
  have hstep f : (∑ cl, (loadC f cl - cubbySize n_max)) ≤
      (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
        cubbiesPerFac n_max * (deltaCub n_max + 1) := by
    refine le_trans (Finset.sum_le_sum
      (g := fun _ => loadF f / cubbiesPerFac n_max - cubbySize n_max + (deltaCub n_max + 1))
      fun cl _ => by
        have := (hcub f cl).1
        omega) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_add, Nat.mul_sub]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right (Nat.mul_div_le _ _) _) _
  refine ⟨?_, fun f => (hstep f).trans
    (Nat.add_le_add (facSpillover_le_capBackFac (by omega) hn hfac f) (by omega))⟩
  rw [zone2Slots, mul_assoc]
  by_cases hcase3 : cubbiesPerFac n_max * cubbySize n_max + 2 * deltaFac n_max ≤
      n / SuccinctWhp.numBucketsWhp n_max
  · have hgeF f : cubbiesPerFac n_max * (cubbySize n_max + deltaCub n_max + 1) ≤ loadF f := by
      nlinarith [(hfac f).2]
    have hall_ge f cl : cubbySize n_max ≤ loadC f cl := by
      have := (Nat.le_div_iff_mul_le hcf_pos).mpr (Nat.mul_comm _ _ ▸ hgeF f)
      have := (hcub f cl).2
      omega
    simp_rw [Finset.sum_tsub_distrib Finset.univ fun cl _ => hall_ge _ cl, hsumC,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_tsub_distrib Finset.univ fun f _ =>
          (Nat.mul_le_mul_left _ (by omega)).trans (hgeF f),
      hsumF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.sub_le_sub_right hn _
  · exact (Finset.sum_le_sum fun f _ => by
      have := (hfac f).1
      have := hstep f
      omega : _ ≤ ∑ _f : Fin (SuccinctWhp.numBucketsWhp n_max), 4 * deltaFac n_max).trans (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm]
        omega)

/-! ## Section 3: Seed-prefix projections and two-stage `GoodTop` union bound -/

private theorem one_div_two_mul_add_self (x : ℝ≥0∞) :
    1 / (2 * x) + 1 / (2 * x) = 1 / x := by
  rw [one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← add_mul, ← one_div, ENNReal.add_halves 1, one_mul, ← one_div]

/-- Two-stage double-tabulation union bound combining `GoodTop` failure with a bottom-table
density bound. -/
theorem toOuterMeasure_seed_bad_of_goodTop_le {c n_max w₀ R c_tab d b : ℕ}
    (W : Finset (Fin (2 ^ w₀)))
    (Bad : BitPackedDoubleTabulation.Seed w₀ c_tab d b b → Prop)
    (hm : (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b b)).toOuterMeasure
      {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max)
        W s.alpha s.top} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞))
    (hbot : ∀ (α : Fin (2 ^ (w₀ - 1))) (t1 : DoubleTabTopSeed (c_tab + 1) d b),
      BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max) W α t1 →
      ∀ [DecidablePred (fun t2 : DoubleTabBotSeed d b b => Bad ⟨α, t1, t2⟩)],
        (dens ({t2 : DoubleTabBotSeed d b b | Bad ⟨α, t1, t2⟩} : Finset _) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b b)).toOuterMeasure
      {s | Bad s} ≤ 1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  rcases Nat.eq_zero_or_pos n_max with rfl | hn_pos
  · rw [Nat.cast_zero, zero_pow (by omega), mul_zero, ENNReal.div_zero (by norm_num)]
    exact le_top
  let e := BitPackedDoubleTabulation.Seed.equivTopBot (w₀ := w₀) (c_tab := c_tab) (d := d)
    (b_char := b) (M_out := b)
  let Good (p : Fin (2 ^ (w₀ - 1)) × DoubleTabTopSeed (c_tab + 1) d b) : Prop :=
    BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max) W p.1 p.2
  let B : ℝ≥0∞ := 1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4))
  refine le_trans (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le e Good Bad
    (p_top := B) (p_bot := B) ?_ (fun ⟨α, t1⟩ hp => ?_)) ?_
  · rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun p => ¬ Good p)]
    exact hm.trans_eq (by simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat])
  · refine le_of_le_of_eq (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le _
      ({t2 : DoubleTabBotSeed d b b | Bad ⟨α, t1, t2⟩} : Finset _)
      (fun _ ht => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
      (hbot α t1 hp)) ?_
    simpa only [B, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      ENNReal.ofReal_div_natCast 1 (256 * n_max ^ (SuccinctWhp.cEff c + 4)) (by positivity)
  · dsimp only [B]
    rw [show (256 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) =
        2 * (128 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) by ring, one_div_two_mul_add_self]
    refine ENNReal.div_le_div_left ?_ 1
    exact_mod_cast Nat.mul_le_mul (by decide : 64 ≤ 128)
      (Nat.pow_le_pow_right hn_pos (by omega : SuccinctWhp.cEff c + 3 ≤ SuccinctWhp.cEff c + 4))

/-- Above `kickThreshold c`, the stage-1 reduced width `redBitsKick c n_max` fits inside
`cTabKick c * SuccinctWhp.bCharWhp n_max`. -/
theorem redBitsKick_le_cTab_mul_bChar {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    redBitsKick c n_max ≤ cTabKick c * SuccinctWhp.bCharWhp n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hbm := le_bMinKick c
  have hn4 : 4 ≤ n_max := by
    unfold kickThreshold at hth
    nat_log
  have hcl : Nat.clog 2 (max n_max 4) ≤ 8 * SuccinctWhp.bCharWhp n_max := by
    have h2 : Nat.log 2 n_max + 1 ≤ 8 * SuccinctWhp.bCharWhp n_max := by stride_omega
    rw [max_eq_left hn4]
    nat_log
  rw [redBitsKick, show cTabKick c = (8 * (max c 1 + 6) + 6) * 8 by stride_omega, mul_assoc]
  exact Nat.mul_le_mul_left _ hcl

/-- Single-seed `GoodTop` failure bound on any subset `W` of size `≤ 8 * n_max`. -/
theorem toOuterMeasure_not_goodTop_single_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) W s.alpha s.top} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
  have hm := log_ge_of_kickThreshold hth
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hq2 : 2 ≤ qTabKick c := by stride_omega
  set C_bd := doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c) (kIndepKick n_max)
  set b := SuccinctWhp.bCharWhp n_max
  set e := SuccinctWhp.cEff c + 4
  have hcode : 2 * C_bd ≤ 2 ^ b := by
    refine (Nat.mul_le_mul_left 2 ?_).trans (two_mul_doubleTabCodeBound_kick_le hth)
    dsimp only [C_bd, doubleTabCodeBound, dTabKick]
    have h1 := (Nat.pow_le_pow_left (Nat.mul_le_mul_right (kIndepKick n_max)
      (by omega : cTabKick c + 1 ≤ cTabKick c + 4)) (2 * (cTabKick c + 1))).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (pow_pos (slabScale_pos n_max) 28))
        (by omega : 2 * (cTabKick c + 1) ≤ 2 * (cTabKick c + 4)))
    exact Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (by omega))) _)
  have hdiv {a d : ℕ} (hd : d ≠ 0) (hle : a * (512 * n_max ^ e) ≤ d) :
      (a : ℝ≥0∞) / (d : ℝ≥0∞) ≤ 1 / (512 * (n_max : ℝ≥0∞) ^ e) := by
    simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (ENNReal.natCast_div_le_natCast_div_iff (c := 1) hd (by positivity)).2
        (hle.trans_eq (one_mul _).symm)
  let B : ℝ≥0∞ := 1 / (512 * (n_max : ℝ≥0∞) ^ e)
  refine le_of_le_of_eq (le_trans (BitPackedDoubleTabulation.toOuterMeasure_not_goodTop_le
    (d := dTabKick c) (M_out := b) (SuccinctWhp.w0Whp_pos U) le_rfl (by omega) rfl
    (hcode.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by omega)))) W)
    (add_le_add (b := B) (d := B) ?_ ?_)) ?_
  · set cl := Nat.clog 2 (max n_max 4)
    have hn_cl : n_max ≤ 2 ^ cl := (le_max_left _ _).trans (Nat.le_pow_clog Nat.one_lt_two _)
    have hcl1 : 1 ≤ cl := Nat.clog_pos Nat.one_lt_two (by omega)
    have hW2 : #W * (#W - 1) ≤ 64 * n_max ^ 2 := by nlinarith [Nat.sub_le #W 1]
    have hnat : #W * (#W - 1) * (512 * n_max ^ e) ≤ 2 ^ redBitsKick c n_max := by
      refine ((Nat.mul_le_mul_right _ hW2).trans_eq
        (show 64 * n_max ^ 2 * (512 * n_max ^ e) = 2 ^ 15 * n_max ^ (e + 2) by ring)).trans ?_
      refine ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_cl _)).trans_eq
        (by rw [← Nat.pow_mul, ← Nat.pow_add])).trans (Nat.pow_le_pow_right two_pos ?_)
      change 15 + cl * (max c 1 + 4 + 2) ≤ (8 * (max c 1 + 6) + 6) * cl
      nlinarith [Nat.zero_le (max c 1)]
    simpa only [B, Nat.cast_pow, Nat.cast_ofNat] using hdiv (by positivity) hnat
  · have hq_sub : qTabKick c - 2 = 4 * (8 * (SuccinctWhp.cEff c + 6) + 6) := by stride_omega
    have h4b : Nat.log 2 n_max ≤ 4 * b + 3 := by stride_omega
    have hb_big : 1000 ≤ b := by stride_omega
    have h2C : 2 * C_bd ^ 2 ≤ 2 ^ (2 * b) := by
      nlinarith [Nat.pow_le_pow_left hcode 2, show 2 ^ (2 * b) = (2 ^ b) ^ 2 by ring]
    have h512 : 512 * n_max ^ e ≤ 2 ^ (9 + (Nat.log 2 n_max + 1) * e) := by
      rw [Nat.pow_add 2, Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _).le _)
    have hnat : 2 * C_bd ^ 2 * (512 * n_max ^ e) ≤ (2 ^ ((qTabKick c - 1) * b)) ^ 2 := by
      refine ((Nat.mul_le_mul h2C h512).trans_eq (Nat.pow_add _ _ _).symm).trans
        ((Nat.pow_le_pow_right two_pos ?_).trans_eq (Nat.pow_mul _ _ _))
      rw [show qTabKick c - 1 = 1 + (qTabKick c - 2) by omega, hq_sub]
      nlinarith [show e = SuccinctWhp.cEff c + 4 from rfl, Nat.zero_le (SuccinctWhp.cEff c)]
    simpa only [B, C_bd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hdiv (by positivity) hnat
  · dsimp only [B]
    rw [show (512 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ e = 2 * (256 * (n_max : ℝ≥0∞) ^ e) by ring,
      one_div_two_mul_add_self]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, e]

/-! ## Section 4: Shared moment-concentration helper -/

/-- Union bound over a finite index set `I` of size at most `M`, reducing the bottom-table density
budget `1 / (256 * n_max ^ (SuccinctWhp.cEff c + 4))` to per-index bounds
`1 / (M * (256 * n_max ^ (SuccinctWhp.cEff c + 4)))`. -/
theorem dens_union_le_inv_256 {c n_max M : ℕ} {Bot ι : Type*} [Fintype Bot]
    (hM : 0 < M) (I : Finset ι) (hcard : #I ≤ M)
    (S : Finset Bot) (bad : ι → Finset Bot)
    (hsub : ∀ t ∈ S, ∃ i ∈ I, t ∈ bad i)
    (hper : ∀ i ∈ I, (dens (bad i) : ℝ) ≤
      1 / ((M : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :
    (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hbi : S ⊆ I.biUnion bad := fun t ht => Finset.mem_biUnion.mpr (hsub t ht)
  calc (dens S : ℝ)
      ≤ ∑ i ∈ I, (dens (bad i) : ℝ) :=
        ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens hbi).trans
          Finset.dens_biUnion_le)).trans_eq (NNRat.cast_sum _ _)
    _ ≤ (#I : ℝ) * (1 / ((M : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (M : ℝ) * (1 / ((M : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        rw [mul_one_div, ← div_div, div_self (Nat.cast_ne_zero.mpr hM.ne')]

private theorem seed_fiber_load_conc_le {c U n_max D δ μ scale : ℕ} {ι γ : Type*}
    [Fintype ι] [Fintype γ] [Nonempty γ] [DecidableEq γ]
    (hth : kickThreshold c ≤ n_max) (hcard : Fintype.card ι ≤ n_max)
    (hD : 0 < D) (hs : 0 < scale) (hδ : 0 < δ) (hδμ : δ ≤ μ)
    (h6 : 6 * mConc c n_max * μ * scale ≤ δ ^ 2)
    (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (toW : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U))
    (Si : ι → Finset (Fin U)) (hSi_sub : ∀ i, Si i ⊆ S) (hSi_ub : ∀ i, #(Si i) + D ≤ μ * D)
    (H : SingleKickSeed c U n_max → Fin (2 ^ SuccinctWhp.w0Whp U) → γ)
    (hh : ∀ (α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1)))
      (t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)),
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (S.image toW) α t1 →
      IsKWiseIndependentHash (2 * mConc c n_max)
        (fun t2 (z : S.image toW) => H ⟨α, t1, t2⟩ z.val))
    (hit : ι → Fin U → γ → Prop) [∀ i, DecidableRel (hit i)]
    (hfib : ∀ i (z : Fin (2 ^ SuccinctWhp.w0Whp U)) y,
      #((Si i).filter fun u => toW u = z ∧ hit i u y) ≤ scale)
    {bias : ℝ} (hbias : ∀ i, (#(Si i) : ℝ) * bias ≤ 1)
    (hpt : ∀ i u,
      1 / (D : ℝ) - bias ≤ (𝔼 y : γ, if hit i u y then (1 : ℝ) else 0) ∧
        (𝔼 y : γ, if hit i u y then (1 : ℝ) else 0) ≤ 1 / (D : ℝ) + bias) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s | ¬ ∀ i : ι,
        #{u ∈ Si i | hit i u (H s (toW u))} ≤ #(Si i) / D + δ + 1 ∧
          #(Si i) / D ≤ #{u ∈ Si i | hit i u (H s (toW u))} + δ + 1} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsr : (0 : ℝ) < scale := Nat.cast_pos.mpr hs
  let W := S.image toW
  let gFn (i : ι) (z : W) (y : γ) : ℝ :=
    (#((Si i).filter fun u => toW u = z.val ∧ hit i u y) : ℝ) / scale
  have hsum (i : ι) (hVal : Fin (2 ^ SuccinctWhp.w0Whp U) → γ) :
      ∑ z : W, gFn i z (hVal z.val) = (#{u ∈ Si i | hit i u (hVal (toW u))} : ℝ) / scale := by
    rw [← Finset.sum_div, sum_fiber_hit_card_eq (Si i) toW W
      (fun u hu => Finset.mem_image_of_mem _ (hSi_sub i hu)) hVal (hit i)]
  have hmean (i : ι) :
      (#(Si i) : ℝ) / D - 1 ≤ (∑ z : W, 𝔼 y, gFn i z y) * scale ∧
        (∑ z : W, 𝔼 y, gFn i z y) * scale ≤ (#(Si i) : ℝ) / D + 1 := by
    have heq : (∑ z : W, 𝔼 y, gFn i z y) * scale =
        ∑ u ∈ Si i, 𝔼 y : γ, if hit i u y then (1 : ℝ) else 0 := by
      rw [← Finset.expect_sum_comm, ← Finset.expect_sum_comm]
      simp_rw [fun y => hsum i (fun _ => y), ← Finset.expect_div, div_mul_cancel₀ _ hsr.ne',
        Finset.sum_boole]
    rw [heq]
    have hlo := Finset.card_nsmul_le_sum (Si i) _ _ fun u _ => (hpt i u).1
    have hhi := Finset.sum_le_card_nsmul (Si i) _ _ fun u _ => (hpt i u).2
    simp only [nsmul_eq_mul, mul_sub, mul_add, mul_one_div] at hlo hhi
    exact ⟨by linarith [hbias i], by linarith [hbias i]⟩
  have h6' : 6 * (mConc c n_max : ℝ) * ((μ : ℝ) / scale) ≤ ((δ : ℝ) / scale) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hsr 2), sq (scale : ℝ), ← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ hsr.ne']
    exact_mod_cast h6
  refine toOuterMeasure_seed_bad_of_goodTop_le W _
    (toOuterMeasure_not_goodTop_single_le hth W (Finset.card_image_le.trans (by omega)))
    fun α t1 hp _ => dens_union_le_inv_256 (M := n_max) ((Nat.two_pow_pos _).trans_le hth)
      Finset.univ (Finset.card_univ.le.trans hcard) _
      (fun i => {t2 | (δ : ℝ) / scale ≤
        |∑ z ∈ (Finset.univ : Finset W), (gFn i z (H ⟨α, t1, t2⟩ z.val) - 𝔼 y, gFn i z y)|})
      (fun t2 ht2 => ?_) (fun i _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht2
    obtain ⟨i, hi⟩ := Classical.not_forall.mp ht2
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_sub_distrib, hsum]
    by_contra hlt
    obtain ⟨hneg, hpos⟩ := abs_lt.mp (not_le.mp hlt)
    have hdiv_lo : ((#(Si i) / D : ℕ) : ℝ) ≤ (#(Si i) : ℝ) / D :=
      (le_div_iff₀ hDr).mpr (by exact_mod_cast Nat.div_mul_le_self _ D)
    have hdiv_hi : (#(Si i) : ℝ) / D < ((#(Si i) / D : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hDr).mpr (by exact_mod_cast Nat.mul_comm D _ ▸ Nat.lt_mul_div_succ _ hD)
    have h3 := mul_lt_mul_of_pos_right hpos hsr
    have h4 := mul_lt_mul_of_pos_right hneg hsr
    simp only [sub_mul, neg_mul, div_mul_cancel₀ _ hsr.ne'] at h3 h4
    exact hi ⟨Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp (by
        simp only [Nat.cast_succ, Nat.cast_add]
        linarith [(hmean i).2])),
      ((Nat.cast_lt (α := ℝ)).mp (by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [(hmean i).1])).le⟩
  · have hμ : ∑ z : W, 𝔼 y, gFn i z y ≤ (μ : ℝ) / scale := (le_div_iff₀ hsr).mpr <|
      (hmean i).2.trans (le_sub_iff_add_le.mp ((div_le_iff₀ hDr).mpr
        (by linarith [show (#(Si i) : ℝ) + D ≤ (μ : ℝ) * D by exact_mod_cast hSi_ub i])))
    exact ((dens_abs_sum_sub_expect_le_two_pow (one_le_mConc c n_max) (hh α t1 hp) Finset.univ
      (gFn i) (fun z _ y => ⟨by positivity, (div_le_one hsr).mpr (Nat.cast_le.mpr (hfib i z y))⟩)
      hμ (div_pos (Nat.cast_pos.mpr hδ) hsr) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hδμ)
        hsr.le) h6').trans (two_mul_half_pow_mConc_le hth)).trans_eq (congrArg (1 / ·) (by ring))

/-! ## Section 5: Facility load concentration (`Seed 0`) -/

private theorem eq_of_mask_shiftRight {a b k : ℕ}
    (hlo : a &&& (2 ^ k - 1) = b &&& (2 ^ k - 1)) (hhi : a >>> k = b >>> k) : a = b := by
  rw [← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft a k,
    ← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft b k, hlo, hhi]

/-- Single-seed (`Seed 0`) facility assignment of `u`. -/
@[expose] def facOfSeed0 {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  (u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
    (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      0 5 (SuccinctWhp.bWhp n_max) (by simpa only [Nat.zero_add] using hs5) s0
      ⟨(u.val >>> SuccinctWhp.bWhp n_max) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val

/-- Projection identity `(encodeKey c U n_max θ u).fac = facOfSeed0 hs5 (θ 0) u`. -/
theorem encodeKey_fac_eq_facOfSeed0 {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).fac = facOfSeed0 hs5 (θ 0) u := by
  unfold encodeKey evalFacSeed facOfSeed0
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hs5)]

/-- **High-probability facility load concentration (`Seed 0`)**: for `kickThreshold c ≤ n_max`
and any `S : Finset (Fin U)` with `#S ≤ n_max`, the event
`¬ FacConc n_max #S (facLoad c U n_max θ S)` has probability at most
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` under a uniformly random
`KickSeedPrefix c U n_max 32`. -/
theorem toOuterMeasure_not_facConc_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  have hm_ge := log_ge_of_kickThreshold hth
  have hs5 := bkt_hs5 hth
  have hb_pos : 0 < SuccinctWhp.bCharWhp n_max := by stride_omega
  have hcov_out : SuccinctWhp.bWhp n_max ≤ 5 * SuccinctWhp.bCharWhp n_max := by stride_omega
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  have : Nonempty (Fin (SuccinctWhp.numBucketsWhp n_max)) := ⟨⟨0, hF_pos⟩⟩
  set L := slabScale n_max
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  obtain ⟨hδ_ge, hδ_ub⟩ := deltaFac_bounds hth
  have hL9 : L ^ 9 ≤ deltaFac n_max := ((Nat.le_div_iff_mul_le (by decide)).mpr
    ((Nat.mul_le_mul_left _ (by omega : 8 ≤ L)).trans_eq (by ring))).trans hδ_ge
  have hL10 : slabScale n_max ^ 10 ≤ L ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : 6 * mConc c n_max * (3 * L ^ 12) * 1 ≤ deltaFac n_max ^ 2 := by
    have hm := Nat.mul_le_mul_right (L ^ 12)
      (mConc_scaled_le_slabScale_sq hth (k := 18) (by decide))
    have h14 : L ^ 14 ≤ L ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.pow_le_pow_left hL9 2, show L ^ 2 * L ^ 12 = L ^ 14 by ring,
      show L ^ 18 = (L ^ 9) ^ 2 by ring]
  have hk_ind : 5 * (2 * mConc c n_max) ≤ kIndepKick n_max :=
    (mConc_mul_scale_pow_le_kIndepKick hth (a := 5) (p := 0) (by decide) (by decide)).trans_eq'
      (by ring)
  let toW₀ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) := ⟨u.val >>> SuccinctWhp.bWhp n_max,
    (Nat.shiftRight_le _ _).trans_lt (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U))⟩
  let H (s0 : SingleKickSeed c U n_max) (z : Fin (2 ^ SuccinctWhp.w0Whp U)) :
      Fin (SuccinctWhp.numBucketsWhp n_max) :=
    MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) 0 5
      (SuccinctWhp.bWhp n_max) (show 0 + 5 ≤ _ from hs5) s0 z
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update 0 _ fun θ₀ =>
    le_trans (MeasureTheory.measure_mono fun s0 hbad => ?_)
      (seed_fiber_load_conc_le (D := SuccinctWhp.numBucketsWhp n_max) (δ := deltaFac n_max)
        (μ := 3 * L ^ 12) (scale := 1) hth
        ((Fintype.card_fin _).trans_le
          (SuccinctWhp.numBucketsWhp_le ((Nat.two_pow_pos _).trans_le hth)))
        hF_pos one_pos ((pow_pos (by omega) 9).trans_le hL9) (by omega) h6 S hS toW₀
        (fun _ => S) (fun _ => Subset.rfl)
        (fun _ => by nlinarith [SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max,
          one_le_pow₀ (by omega : 1 ≤ L) (n := 12)])
        H (fun _ _ hp => MultiLimbDoubleTabulation.isKWiseIndependentHash_evalMultiLimb_of_goodTop
          hb_pos (show 0 + 5 ≤ _ from hs5) hcov_out
          ((min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)) ⟨hp.1, hp.2.mono hk_ind⟩)
        (fun f u y => ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val)
        (fun f z y => Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_)
        (bias := 0) (fun _ => by simp only [mul_zero, zero_le_one]) (fun f u => ?_))
  · exact fun hall => hbad fun f => by
      simpa only [facLoad, encodeKey_fac_eq_facOfSeed0 hs5, facOfSeed0, H, toW₀,
        Nat.mod_eq_of_lt (toW₀ _).isLt, Function.update_self] using hall f
  · obtain ⟨_, hz₁, hx₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, hz₂, hx₂⟩ := Finset.mem_filter.mp hu₂
    exact Fin.ext (eq_of_mask_shiftRight (Nat.xor_left_inj.mp (hx₁.trans hx₂.symm))
      (congrArg Fin.val (hz₁.trans hz₂.symm)))
  · have h := expect_card_xor_keyLow_eq (𝕜 := ℝ) ({u} : Finset (Fin U)) f
    simp only [Finset.card_filter, Finset.sum_singleton, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.card_singleton, keyLow, ← Nat.and_two_pow_sub_one_eq_mod] at h
    simp_rw [Nat.xor_comm _ (u.val &&& _)] at h
    exact ⟨(sub_zero _).trans_le h.ge, h.le.trans_eq (add_zero _).symm⟩

/-! ## Section 6: Joint event `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`) -/

private theorem inCub_eq_or_shiftLeft {U n_max : ℕ} (facFn : Fin U → ℕ) (u : Fin U) :
    (facFn u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) =
      facFn u ||| (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<<
        SuccinctWhp.bWhp n_max) := by
  rw [Nat.or_assoc, Nat.add_comm (SuccinctWhp.bWhp n_max) (cubbyExp n_max),
    Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib]
  exact congrArg (facFn u ||| · <<< SuccinctWhp.bWhp n_max)
    (Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft _ _)

private theorem expect_add_mod_eq_bounds {b C : ℕ} (a : ℕ) (cl : Fin C) :
    1 / (C : ℝ) - 1 / (2 ^ b : ℝ) ≤
      (𝔼 y : Fin (2 ^ b), if (a + y.val % C) % C = cl.val then (1 : ℝ) else 0) ∧
    (𝔼 y : Fin (2 ^ b), if (a + y.val % C) % C = cl.val then (1 : ℝ) else 0) ≤
      1 / (C : ℝ) + 1 / (2 ^ b : ℝ) := by
  have hC : 0 < C := Nat.zero_lt_of_lt cl.isLt
  let r := cl.val + C - a % C
  have har : (a + r) % C = cl.val := by
    rw [← Nat.mod_add_mod, Nat.add_comm, Nat.sub_add_cancel ((Nat.mod_lt a hC).le.trans
      (Nat.le_add_left _ _)), Nat.add_mod_right, Nat.mod_eq_of_lt cl.isLt]
  simp_rw [Nat.add_mod_mod, ← har, show ∀ y : Fin (2 ^ b),
    (a + y.val) % C = (a + r) % C ↔ y.val ≡ r [MOD C] from
    fun _ => ⟨Nat.ModEq.add_left_cancel' a, Nat.ModEq.add_left a⟩]
  rw [Fintype.expect_boole, nnratCast_dens, Fintype.card_fin, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun k => if k ≡ r [MOD C] then 1 else 0), ← Finset.card_filter,
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hC r, Nat.cast_pow, Nat.cast_ofNat]
  have hle : ((2 ^ b / C : ℕ) : ℝ) / 2 ^ b ≤ 1 / (C : ℝ) := (div_le_div_iff₀ (by positivity)
    (by positivity)).mpr (by exact_mod_cast (Nat.div_mul_le_self _ C).trans_eq (one_mul _).symm)
  have hge : 1 / (C : ℝ) ≤ ((2 ^ b / C : ℕ) : ℝ) / 2 ^ b + 1 / 2 ^ b := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.lt_mul_div_succ _ hC).le.trans_eq (mul_comm ..)
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  split_ifs <;> simp only [add_zero, Nat.cast_add, Nat.cast_one, add_div] <;>
    exact ⟨by linarith, by linarith⟩

/-- Range bound `facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.bWhp n_max`. -/
theorem facOfSeed0_lt {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u : Fin U) :
    facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.bWhp n_max :=
  Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
    (MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ 0 5 _ _ _ _).isLt

private theorem facOfSeed0_inj {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) {u₁ u₂ : Fin U}
    (hsh : u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max)
    (hfeq : facOfSeed0 hs5 s0 u₁ = facOfSeed0 hs5 s0 u₂) : u₁ = u₂ :=
  Fin.ext (eq_of_mask_shiftRight (by simpa only [facOfSeed0, hsh, Nat.xor_left_inj] using hfeq) hsh)

private theorem inCub_lt_two_pow_w0Whp {c U n_max : ℕ}
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 : SingleKickSeed c U n_max) (u : Fin U) :
    (facOfSeed0 hs5 s0 u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) < 2 ^ SuccinctWhp.w0Whp U := by
  rw [inCub_eq_or_shiftLeft]
  refine Nat.or_lt_two_pow ((facOfSeed0_lt hs5 s0 u).trans_le (Nat.pow_le_pow_right two_pos hb)) ?_
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact ((Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans (Nat.div_mul_le_self _ _)).trans_lt
    (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U))

/-- `(Seed 0, Seed 1)`-determined intra-facility cubby index `cLocal` for key `u`. -/
@[expose] def cLoc01Seed {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  let inCub :=
    facOfSeed0 hs5 s0 u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))
  (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s1
      (⟨0, Nat.two_pow_pos _⟩,
        ⟨inCub % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).val %
      cubbiesPerFac n_max) % cubbiesPerFac n_max

/-- Rewrites `(encodeKey c U n_max θ u).cLocal` in terms of `cLoc01Seed` using `Seed 0` and
`Seed 1`. -/
theorem encodeKey_cLocal_eq_cLoc01Seed {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).cLocal = cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u := by
  have hf := encodeKey_fac_eq_facOfSeed0 (bkt_hs5 hth) θ u
  dsimp only [encodeKey, cLoc01Seed] at hf ⊢
  rw [hf]
  simp only [max_eq_right (a := 1) (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)), evalSingleSeed,
    Nat.zero_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]

private theorem cubbyConc_cond_seed1_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U))
    (hS : #S ≤ n_max) (s0 : SingleKickSeed c U n_max)
    (hs0 : FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s1 | ¬ CubbyConc n_max (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})
        (fun f cl => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val ∧
          cLoc01Seed hs5 s0 s1 u = cl.val})} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  set L := slabScale n_max
  let C := cubbiesPerFac n_max
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hcf_lo : L ^ 6 / 2 < C := cubbiesPerFac_bounds hth
  have hK : cubbySize n_max = L ^ 6 := cubbySize_eq_slabScale_pow n_max
  obtain ⟨hδ_pos, hL4_δ, hδ_ub⟩ := deltaCub_bounds hth
  have h6 : 6 * mConc c n_max * (3 * L ^ 6) * 2 ≤ deltaCub n_max ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (L ^ 6) (mConc_scaled_le_slabScale_sq hth (k := 589824)
      (by decide)), Nat.pow_le_pow_left hL4_δ 2, show L ^ 2 * L ^ 6 = (L ^ 4) ^ 2 by ring]
  have hFC : Fintype.card (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin C) ≤ n_max := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [four_mul_fac_deltaFac_le n_max, show 1 ≤ cubbySize n_max from Nat.two_pow_pos _]
  let toW₁ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) := ⟨_, inCub_lt_two_pow_w0Whp hb hs5 s0 u⟩
  let cOf (u : Fin U) := (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)
  let Sf (f : ℕ) := S.filter fun u => facOfSeed0 hs5 s0 u = f
  have hSf (f : Fin _) : #(Sf f) ≤ 2 * (C * L ^ 6) := hK ▸ facLoad_le_two_mul_cubbies hth hS hs0 f
  let H (s1 : SingleKickSeed c U n_max) (z : Fin (2 ^ SuccinctWhp.w0Whp U)) :=
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s1 (⟨0, Nat.two_pow_pos _⟩, z)
  refine le_trans (MeasureTheory.measure_mono fun s1 hbad => ?_)
    (seed_fiber_load_conc_le (D := C) (δ := deltaCub n_max) (μ := 3 * L ^ 6) (scale := 2) hth hFC
      (Nat.zero_lt_of_lt hcf_lo) two_pos hδ_pos (by linarith) h6 S hS toW₁ (fun fc => Sf fc.1.val)
      (fun _ => Finset.filter_subset _ _) (fun fc => by nlinarith [hSf fc.1]) H
      (fun _ _ hp => (BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
        (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl
        ((min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth))
        ⟨hp.1, hp.2.mono ((mConc_scaled_le_slabScale_sq hth (by decide)).trans
          (Nat.pow_le_pow_right (slabScale_pos _) (by decide)))⟩).comp
        (e := fun z : S.image toW₁ => (⟨0, Nat.two_pow_pos _⟩, z)) (fun _ _ h => (Prod.mk.inj h).2))
      (fun fc u y => (cOf u + y.val % C) % C = fc.2.val) (fun fc z y => ?_)
      (bias := 1 / 2 ^ SuccinctWhp.bCharWhp n_max) (fun fc => ?_)
      (fun fc u => expect_add_mod_eq_bounds (cOf u) fc.2))
  · exact fun hall => hbad fun f cl => by
      simpa only [Sf, Finset.filter_filter, cLoc01Seed, cOf, C, H, toW₁,
        Nat.mod_eq_of_lt (inCub_lt_two_pow_w0Whp hb hs5 s0 _)] using hall (f, cl)
  · have hq (u : Fin U) : cOf u / C < 2 := Nat.div_lt_of_lt_mul
      ((show cOf u < cubbySize n_max from Nat.and_two_pow_sub_one_lt _ _).trans (by omega))
    refine (Finset.card_le_card_of_injOn (fun u => (⟨cOf u / C, hq u⟩ : Fin 2))
      (fun _ _ => Finset.mem_univ _) fun u₁ hu₁ u₂ hu₂ hm => ?_).trans_eq (Fintype.card_fin 2)
    obtain ⟨⟨_, hf₁⟩, hz₁, hc₁⟩ := by simpa only [Sf, Finset.mem_coe, Finset.mem_filter] using hu₁
    obtain ⟨⟨_, hf₂⟩, hz₂, hc₂⟩ := by simpa only [Sf, Finset.mem_coe, Finset.mem_filter] using hu₂
    have hc_eq : cOf u₁ = cOf u₂ := by
      rw [← Nat.div_add_mod (cOf u₁) C, ← Nat.div_add_mod (cOf u₂) C,
        show cOf u₁ / C = cOf u₂ / C from congrArg Fin.val hm,
        Nat.ModEq.add_right_cancel' (y.val % C) (hc₁.trans hc₂.symm)]
    have hz := congrArg Fin.val (hz₁.trans hz₂.symm)
    simp_rw [toW₁, inCub_eq_or_shiftLeft, Nat.or_shiftLeft_eq_add_mul (facOfSeed0_lt hs5 s0 _),
      hf₁, hf₂] at hz
    exact facOfSeed0_inj hs5 s0 (eq_of_mask_shiftRight hc_eq
      (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel hz))) (hf₁.trans hf₂.symm)
  · rw [mul_one_div, div_le_one (by positivity)]
    have h640 := bCharWhp_ge_mul_ell hth
    have h13 : 2 * (C * L ^ 6) ≤ L ^ 13 := by
      nlinarith [cubbiesPerFac_lt_two_pow6 n_max, show L ^ 13 = L * (L ^ 6 * L ^ 6) by ring]
    exact_mod_cast (hSf fc.1).trans (h13.trans ((Nat.pow_mul 2 _ 13).symm.le.trans
      (Nat.pow_le_pow_right two_pos (by omega))))

/-- **High-probability bound on the joint event `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`)**:
for `kickThreshold c ≤ n_max` and any `S : Finset (Fin U)` with `#S ≤ n_max`, the joint event that
`FacConc n_max #S (facLoad c U n_max θ S)` holds while
`CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)` fails has probability at most
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` under a uniformly random
`KickSeedPrefix c U n_max 32`. -/
theorem toOuterMeasure_facConc_and_not_cubbyConc_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
        ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  have hs5 := bkt_hs5 hth
  by_cases hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U
  · refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update 1 _ fun θ₀ => ?_
    have h0 (s1 : SingleKickSeed c U n_max) : Function.update θ₀ 1 s1 0 = θ₀ 0 := rfl
    by_cases hs0 : FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 (θ₀ 0) u = f.val})
    · refine le_trans (MeasureTheory.measure_mono fun s1 ⟨_, hnc⟩ => ?_)
        (cubbyConc_cond_seed1_le hth hb hs5 S hS (θ₀ 0) hs0)
      simpa only [Set.mem_ofPred_eq, CubbyConc, facLoad, cubbyLoad, encodeKey_fac_eq_facOfSeed0 hs5,
        encodeKey_cLocal_eq_cLoc01Seed hth, h0, Function.update_self] using hnc
    · exact le_trans (MeasureTheory.measure_mono (t := ∅) fun s1 ⟨hf, _⟩ => hs0 (by
        simpa only [FacConc, facLoad, encodeKey_fac_eq_facOfSeed0 hs5, h0] using hf))
        (MeasureTheory.measure_empty.trans_le zero_le)
  · refine le_trans (MeasureTheory.measure_mono (t := ∅) fun θ ⟨_, hnc⟩ => hnc fun f cl => ?_)
      (MeasureTheory.measure_empty.trans_le zero_le)
    have hsh (u : Fin U) : u.val >>> SuccinctWhp.bWhp n_max = 0 :=
      (Nat.shiftRight_eq_div_pow _ _).trans (Nat.div_eq_of_lt ((u.isLt.trans_le
        (SuccinctWhp.le_two_pow_w0Whp U)).trans (Nat.pow_lt_pow_right one_lt_two (not_le.mp hb))))
    have hfac1 : facLoad c U n_max θ S f ≤ 1 := Finset.card_le_one.mpr fun a ha b hb' =>
      facOfSeed0_inj hs5 (θ 0) ((hsh a).trans (hsh b).symm)
        ((encodeKey_fac_eq_facOfSeed0 hs5 θ a).symm.trans (((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb').2.symm).trans (encodeKey_fac_eq_facOfSeed0 hs5 θ b)))
    exact ⟨((card_le_card (monotone_filter_right S fun _ _ h => h.1)).trans hfac1).trans
      (Nat.le_add_left 1 _), (Nat.div_le_self _ _).trans (hfac1.trans (Nat.le_add_left 1 _))⟩

/-- Under `FacConc` and `CubbyConc` on `S` (`#S ≤ n_max`), every cubby `(f, cl)` receives at most
`3 * cubbySize n_max` items. -/
theorem cubbyLoad_le_three_of_conc {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (hfac : FacConc n_max #S (facLoad c U n_max θ S))
    (hcub : CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ S f cl ≤ 3 * cubbySize n_max := by
  have hdiv : facLoad c U n_max θ S f / cubbiesPerFac n_max ≤ 2 * cubbySize n_max :=
    Nat.div_le_of_le_mul ((facLoad_le_two_mul_cubbies hth hS hfac f).trans_eq (mul_left_comm ..))
  obtain ⟨_, _, hδ_ub⟩ := deltaCub_bounds hth
  rw [← cubbySize_eq_slabScale_pow] at hδ_ub
  have hc := (hcub f cl).1
  omega

/-- **High-probability `6 * cubbySize` load bound for any `#Z_pot ≤ 2 * n_max`**:
splitting `Z_pot` into two halves of size at most `n_max`, every cubby `(f, cl)` receives at
most `6 * cubbySize n_max` items outside probability `1 / (16 * n_max ^ (SuccinctWhp.cEff c + 3))`.
-/
theorem toOuterMeasure_cubbyLoad_gt_six_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  obtain ⟨Z_a, hZa_sub, hZa_eq⟩ := Finset.exists_subset_card_eq (min_le_right n_max #Z_pot)
  have hZa : #Z_a ≤ n_max := hZa_eq.le.trans (min_le_left _ _)
  have hZb : #(Z_pot \ Z_a) ≤ n_max := by
    rw [Finset.card_sdiff_of_subset hZa_sub]
    omega
  let D := (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)
  let Bad (S : Finset (Fin U)) := {θ : KickSeedPrefix c U n_max 32 |
    ¬ (FacConc n_max #S (facLoad c U n_max θ S) ∧
      CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S))}
  have hbad (S : Finset (Fin U)) (hS : #S ≤ n_max) :
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure (Bad S) ≤
        1 / (32 * D) :=
    le_of_le_of_eq (le_trans (MeasureTheory.measure_mono fun θ h =>
      (Classical.em (FacConc n_max #S (facLoad c U n_max θ S))).elim
        (fun hf => Or.inr ⟨hf, fun hc => h ⟨hf, hc⟩⟩) Or.inl)
      ((MeasureTheory.measure_union_le _ _).trans (add_le_add
        (toOuterMeasure_not_facConc_le hth S hS)
        (toOuterMeasure_facConc_and_not_cubbyConc_le hth S hS))))
      (by rw [show (64 : ℝ≥0∞) * D = 2 * (32 * D) by ring, one_div_two_mul_add_self])
  refine le_of_le_of_eq (le_trans (MeasureTheory.measure_mono fun θ hbadθ => ?_)
    ((MeasureTheory.measure_union_le (Bad Z_a) (Bad (Z_pot \ Z_a))).trans
      (add_le_add (hbad Z_a hZa) (hbad (Z_pot \ Z_a) hZb))))
    (by rw [show (32 : ℝ≥0∞) * D = 2 * (16 * D) by ring, one_div_two_mul_add_self])
  by_contra hmem
  simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
  obtain ⟨⟨hfa, hca⟩, ⟨hfb, hcb⟩⟩ := hmem
  refine hbadθ fun f cl => ?_
  have hcard : cubbyLoad c U n_max θ Z_pot f cl ≤
      cubbyLoad c U n_max θ Z_a f cl + cubbyLoad c U n_max θ (Z_pot \ Z_a) f cl := by
    unfold cubbyLoad
    conv_lhs => rw [← Finset.union_sdiff_of_subset hZa_sub, Finset.filter_union]
    exact Finset.card_union_le _ _
  exact hcard.trans ((Nat.add_le_add (cubbyLoad_le_three_of_conc hth θ Z_a hZa hfa hca f cl)
    (cubbyLoad_le_three_of_conc hth θ (Z_pot \ Z_a) hZb hfb hcb f cl)).trans_eq (by ring))

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
