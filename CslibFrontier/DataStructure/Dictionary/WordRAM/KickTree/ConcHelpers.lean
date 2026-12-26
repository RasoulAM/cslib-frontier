/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedConc
public import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Bucket-Sizing, Two-Seed Conditioning, and `sPref` Helpers for `k`-Kick Trees

Shared internal building block used by
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketConc`,
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc`, and
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc`:

* Mini-table sizing and cell-sum bounds (`bktCapKick`, `bktTableExp`, `bktTableCells`,
  `bktTableCells_bounds`, `sum_bktTableCells_trunc_le`, `expect_sum_bktTableCells_le`) and
  large-regime scale bounds (`sixtyFive_le_logLogFactor`, `cEff_add_le_slabScale`,
  `inv_256_pow_five_le_four`, `toW0`, `numFac_mul_cubbies_mul_cubbySize_le`).
* `(Seed 0, Seed 1)` pre-permutation maps and identities (`inPre01Seed`, `inPre01Seed_lt`,
  `inPre01Seed_disj_and_inj`, `evalSingleSeed_eq_evalSalted`, `encodeKey_sPref_eq_prePerm`,
  `or_shift_inj`, `sPrefBucket`, `sPrefLoad`, `uSlotOf`, `uSlotOf_lt`,
  `sPrefLoad_le_two_of_lt_keyBits`), building on `bkt_hs5`, `cLoc01Seed`, and
  `encodeKey_cLocal_eq_cLoc01Seed` re-exported from `SeedConc`.
* Unified single-seed, `KickSeedPrefix`, and bottom-table tail reductions (`maskSaltedSeed2`,
  `evalSalted_goodTop_kWise`, `toOuterMeasure_singleSeed_of_bot_dens_le`,
  `toOuterMeasure_kickSeed_of_bot_dens_le`, `dens_cubby_hashHit_ge_le`,
  `dens_sum_nat_restrict_gt_le`, `toOuterMeasure_seed2_sPrefLoad_le`).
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

attribute [local wram_arith] qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff cubbyExp

/-- Per-bucket router capacity `4 * Dynamic.logLogFactor n_max + 4`. -/
@[expose] def bktCapKick (n_max : ℕ) : ℕ :=
  4 * Dynamic.logLogFactor n_max + 4

/-- Base-2 logarithm `3 * ⌈log₂ (max m 2)⌉ + 2` of the salted intra-bucket mini-table size for a
bucket of `m` keys (`4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` when `1 ≤ m`). -/
@[expose] def bktTableExp (m : ℕ) : ℕ :=
  3 * Nat.clog 2 (max m 2) + 2

/-- Power-of-two cell count `2 ^ bktTableExp m` of a salted intra-bucket mini-table. -/
@[expose] def bktTableCells (m : ℕ) : ℕ :=
  2 ^ bktTableExp m

/-- Cubic sizing bounds `4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` for every `1 ≤ m`. -/
theorem bktTableCells_bounds {m : ℕ} (hm : 1 ≤ m) :
    4 * m ^ 3 ≤ bktTableCells m ∧ bktTableCells m ≤ 32 * m ^ 3 := by
  rcases hm.eq_or_lt with rfl | hm2
  · decide
  · unfold bktTableCells bktTableExp
    rw [max_eq_left hm2]
    exact ⟨by nat_log, by nat_log⟩

/-- Deterministic upper bound on a sum of `bktTableCells` over `K` bins truncated at `rCap` whose
loads sum to at most `S`. -/
theorem sum_bktTableCells_trunc_le {K rCap S : ℕ} (load : Fin K → ℕ)
    (hsum : ∑ s : Fin K, load s ≤ S) :
    (∑ s : Fin K, if 2 ≤ load s ∧ load s ≤ rCap then bktTableCells (load s) else 0) ≤
      32 * rCap ^ 2 * S :=
  calc (∑ s : Fin K, if 2 ≤ load s ∧ load s ≤ rCap then bktTableCells (load s) else 0)
      ≤ ∑ s : Fin K, 32 * rCap ^ 2 * load s := Finset.sum_le_sum fun s _ => by
        split_ifs with hcond
        · refine (bktTableCells_bounds (by omega)).2.trans ?_
          rw [show 32 * load s ^ 3 = 32 * load s ^ 2 * load s by ring]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hcond.2 2))
        · exact Nat.zero_le _
    _ = 32 * rCap ^ 2 * ∑ s : Fin K, load s := (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * rCap ^ 2 * S := Nat.mul_le_mul_left _ hsum

/-- Under `3`-wise independence, the expected total `bktTableCells` across `K` bins is at most
`160 * K` whenever every bin has expected hit count at most `1`. -/
theorem expect_sum_bktTableCells_le {Bot X : Type*} [Fintype Bot] {K : ℕ}
    {H : Bot → X → Fin K} (hh : IsKWiseIndependentHash 3 H)
    (R : Finset X) (P : Fin K → X → Fin K → Prop) [∀ s, DecidableRel (P s)]
    (hmean : ∀ s : Fin K, ∑ z ∈ R, (𝔼 y : Fin K, if P s z y then (1 : ℝ) else 0) ≤ 1) :
    𝔼 t : Bot, ((∑ s : Fin K,
      let m := #{z ∈ R | P s z (H t z)}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤ 160 * (K : ℝ) := by
  simp_rw [Nat.cast_sum]
  rw [Finset.expect_sum_comm]
  refine le_of_le_of_eq (Finset.sum_le_sum (g := fun _ => (160 : ℝ)) fun s _ => ?_) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])
  have h2 := expect_choose_hit_le (hh.mono (by decide : 2 ≤ 3)) R (P s) (hmean s)
  have h3 := expect_choose_hit_le hh R (P s) (hmean s)
  norm_num [Nat.factorial] at h2 h3
  have hcell (m : ℕ) :
      (if 2 ≤ m then bktTableCells m else 0) ≤ 192 * m.choose 3 + 256 * m.choose 2 := by
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hd2 := (k + 2).descFactorial_eq_factorial_mul_choose 2
      have hd3 := (k + 2).descFactorial_eq_factorial_mul_choose 3
      norm_num [Nat.descFactorial_succ, Nat.factorial] at hd2 hd3
      nlinarith [(bktTableCells_bounds (by omega : 1 ≤ k + 2)).2]
    · exact Nat.zero_le _
  have hpt (t : Bot) :
      ((let m := #{z ∈ R | P s z (H t z)}
        if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤
      192 * (((#{z ∈ R | P s z (H t z)}).choose 3 : ℕ) : ℝ) +
        256 * (((#{z ∈ R | P s z (H t z)}).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hcell _
  refine (Finset.expect_le_expect fun t _ => hpt t).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  linarith

/-- Above `kickThreshold c`, `4 * (SuccinctWhp.cEff c + 8) ≤ slabScale n_max`. -/
theorem cEff_add_le_slabScale {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    4 * (SuccinctWhp.cEff c + 8) ≤ slabScale n_max := by
  have hQ : 4 * (SuccinctWhp.cEff c + 8) ≤ qTabKick c := by wram_omega
  have hbm : qTabKick c ≤ bMinKick c := by
    rw [bMinKick_eq]
    nlinarith [one_le_pow₀ (by omega : 1 ≤ cTabKick c + 4) (n := 2)]
  exact hQ.trans (hbm.trans ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans
    (SuccinctWhp.log_le_scaleWhp n_max)))

/-- Monotonicity `1 / (256 * n_max ^ (SuccinctWhp.cEff c + 5)) ≤
1 / (256 * n_max ^ (SuccinctWhp.cEff c + 4))` above `kickThreshold c`. -/
theorem inv_256_pow_five_le_four {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (1 : ℝ) / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  have hn1 : (1 : ℝ) ≤ n_max := by
    exact_mod_cast (Nat.two_pow_pos _ : 0 < 2 ^ bMinKick c).trans_le hth
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (by norm_num))

/-- Embed `Fin U` into the `w0Whp U`-bit hash domain `Fin (2 ^ SuccinctWhp.w0Whp U)`. -/
@[expose] def toW0 {U : ℕ} (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
  ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
    (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩

/-- Above `kickThreshold c`, `Dynamic.logLogFactor n_max` is at least `65`. -/
theorem sixtyFive_le_logLogFactor {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    65 ≤ Dynamic.logLogFactor n_max :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((by decide : 2 ^ 65 ≤ 64000000000000000000).trans (le_slabScale_of_kickThreshold hth))

/-- Pre-permutation input word fed to `Seed 2`, determined purely by `(Seed 0, Seed 1)`. -/
@[expose] def inPre01Seed {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
    ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) <<<
      (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) |||
    ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
      (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))

private theorem bWrap_lt_two {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max) (u : Fin U) :
    ((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max <
      2 ^ 1 := by
  have huCub_lt : (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1) <
      (slabScale n_max) ^ 6 :=
    cubbySize_eq_slabScale_pow n_max ▸ Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)
  have hcf_lo := cubbiesPerFac_bounds hth
  stride_omega

private theorem pfx01_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) <
      2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) :=
  Nat.or_lt_two_pow
    ((facOfSeed0_lt hs5 s0 u).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    ((Nat.shiftLeft_lt ((Nat.mod_lt _ (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))).trans
      (cubbiesPerFac_lt n_max))).trans_le (Nat.pow_le_pow_right two_pos (by omega)))

/-- Bound `inPre01Seed < 2 ^ SuccinctWhp.w0Whp U` when `keyBits U` fits `bWhp + cubbyExp + 2`. -/
theorem inPre01Seed_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    inPre01Seed (bkt_hs5 hth) s0 s1 u < 2 ^ SuccinctWhp.w0Whp U := by
  have hw0 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ SuccinctWhp.w0Whp U :=
    hkey.trans (le_max_right 1 _)
  have hell := Dynamic.one_le_logLogFactor n_max
  have h2e : 2 ≤ cubbyExp n_max := by wram_omega
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow
    ((pfx01_lt hth (bkt_hs5 hth) s0 s1 u).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    ((Nat.shiftLeft_lt (bWrap_lt_two hth u)).trans_le (Nat.pow_le_pow_right two_pos (by omega)))) ?_
  rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))).trans
    (Nat.div_mul_le_self _ _)).trans_lt (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U))

/-- Unfolds `evalSingleSeed` into `BitPackedDoubleTabulation.evalSalted` masked to `b` low bits
when `s < 2 ^ bCharWhp n_max` and `w < 2 ^ w0Whp U`. -/
theorem evalSingleSeed_eq_evalSalted {c U n_max : ℕ} (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) {s : ℕ} (hs : s < 2 ^ SuccinctWhp.bCharWhp n_max)
    {w : ℕ} (hw : w < 2 ^ SuccinctWhp.w0Whp U) (b : ℕ) :
    evalSingleSeed c U n_max j θ s w b =
      (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ j)
        (⟨s, hs⟩, ⟨w, hw⟩)).val &&& (2 ^ b - 1) := by
  simp only [evalSingleSeed, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hw]

/-- Rewrites `(encodeKey c U n_max θ u).sPref` as `intraNREquiv` applied to the pre-permutation
`inPre01Seed` slot. -/
theorem encodeKey_sPref_eq_prePerm {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).sPref =
      (intraNREquiv c U n_max θ
        (facOfSeed0 (bkt_hs5 hth) (θ 0) u |||
          (cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u <<< SuccinctWhp.bWhp n_max))
        ⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          evalSingleSeed c U n_max 2 θ 0 (inPre01Seed (bkt_hs5 hth) (θ 0) (θ 1) u)
            (cubbyExp n_max)) % cubbySize n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val := by
  have hf := encodeKey_fac_eq_facOfSeed0 (bkt_hs5 hth) θ u
  have hc := encodeKey_cLocal_eq_cLoc01Seed hth θ u
  dsimp only [encodeKey, inPre01Seed] at hf hc ⊢
  simp only [hc]
  simp only [hf, max_eq_right (a := 1) (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))]

/-- Separates a packed low-and-shifted-high pair when the low part is strictly below `2 ^ sh`. -/
theorem or_shift_inj {a₁ b₁ a₂ b₂ sh : ℕ} (ha₁ : a₁ < 2 ^ sh) (ha₂ : a₂ < 2 ^ sh)
    (heq : (a₁ ||| (b₁ <<< sh)) = (a₂ ||| (b₂ <<< sh))) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Nat.or_shiftLeft_eq_add_mul ha₁, Nat.or_shiftLeft_eq_add_mul ha₂] at heq
  stride_omega

/-- Cross-cubby separation and intra-cubby `(inPre01Seed, uSlot)` injectivity. -/
theorem inPre01Seed_disj_and_inj {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (s0 s1 : SingleKickSeed c U n_max) :
    (∀ u₁ u₂ : Fin U,
      (facOfSeed0 (bkt_hs5 hth) s0 u₁ ≠ facOfSeed0 (bkt_hs5 hth) s0 u₂ ∨
        cLoc01Seed (bkt_hs5 hth) s0 s1 u₁ ≠ cLoc01Seed (bkt_hs5 hth) s0 s1 u₂) →
      (⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₁, inPre01Seed_lt hth hkey s0 s1 u₁⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ≠
      ⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₂, inPre01Seed_lt hth hkey s0 s1 u₂⟩) ∧
    (∀ u₁ u₂ : Fin U,
      (⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₁, inPre01Seed_lt hth hkey s0 s1 u₁⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) =
      ⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₂, inPre01Seed_lt hth hkey s0 s1 u₂⟩ →
      (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) =
        (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) →
      u₁ = u₂) := by
  have hs5 := bkt_hs5 hth
  have hparts {u₁ u₂ : Fin U} (heq : inPre01Seed hs5 s0 s1 u₁ = inPre01Seed hs5 s0 s1 u₂) := by
    have hsplit (u : Fin U) : inPre01Seed hs5 s0 s1 u =
        (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
          (((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max)
            ||| ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max)
              <<< 1)) <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) := by
      unfold inPre01Seed
      rw [Nat.or_assoc (_ ||| _), Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.add_comm 1]
    rw [hsplit u₁, hsplit u₂] at heq
    obtain ⟨hpfx, htail⟩ := or_shift_inj (pfx01_lt hth hs5 s0 s1 u₁)
      (pfx01_lt hth hs5 s0 s1 u₂) heq
    exact And.intro (or_shift_inj (facOfSeed0_lt hs5 s0 u₁) (facOfSeed0_lt hs5 s0 u₂) hpfx)
      (or_shift_inj (bWrap_lt_two hth u₁) (bWrap_lt_two hth u₂) htail)
  refine ⟨fun _ _ hdiff heq => ?_, fun u₁ u₂ hpeq hseq => ?_⟩
  · obtain ⟨⟨hf, hc⟩, _⟩ := hparts (congrArg Fin.val heq)
    exact hdiff.elim (fun h => h hf) (fun h => h hc)
  · have hp : inPre01Seed hs5 s0 s1 u₁ = inPre01Seed hs5 s0 s1 u₂ := congrArg Fin.val hpeq
    obtain ⟨⟨hfeq, hceq⟩, hbw_eq, hq_eq⟩ := hparts hp
    let θ : KickSeedPrefix c U n_max 32 := fun i => if i = 1 then s1 else s0
    refine encodeKey_injective c U n_max θ ((EncodedKey.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_, hq_eq⟩)
    · exact (encodeKey_fac_eq_facOfSeed0 hs5 θ u₁).trans
        (hfeq.trans (encodeKey_fac_eq_facOfSeed0 hs5 θ u₂).symm)
    · exact (encodeKey_cLocal_eq_cLoc01Seed hth θ u₁).trans
        (hceq.trans (encodeKey_cLocal_eq_cLoc01Seed hth θ u₂).symm)
    · rw [max_eq_right (a := 1) (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)), hbw_eq]
    · refine (encodeKey_sPref_eq_prePerm hth θ u₁).trans
        (Eq.trans ?_ (encodeKey_sPref_eq_prePerm hth θ u₂).symm)
      simp only [show θ 0 = s0 from rfl, show θ 1 = s1 from rfl, hfeq, hceq, hp, hseq]

/-- Keys in `Z` mapping to Zone-1 `(f, cl, r)` `sPref`-bucket under seed prefix `θ`. -/
@[expose] def sPrefBucket (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) : Finset (Fin U) :=
  {u ∈ Z | (encodeKey c U n_max θ u).fac = f.val ∧
    (encodeKey c U n_max θ u).cLocal = cl.val ∧
    (encodeKey c U n_max θ u).sPref = r.val}

/-- Load of `sPref`-bucket `(f, cl, r)` in `Z`. -/
@[expose] def sPrefLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) : ℕ :=
  #(sPrefBucket c U n_max θ Z f cl r)

/-- Raw intra-cubby slot field extracted from `u : Fin U` before `Seed 2` masking. -/
@[expose] def uSlotOf (n_max : ℕ) {U : ℕ} (u : Fin U) : ℕ :=
  ((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)

/-- Upper bound `uSlotOf n_max u < cubbySize n_max`. -/
theorem uSlotOf_lt (n_max : ℕ) {U : ℕ} (u : Fin U) : uSlotOf n_max u < cubbySize n_max :=
  Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)

/-- `Seed 2` low-bit masked `cubbySize n_max`-bit hash evaluation. -/
@[expose] def maskSaltedSeed2 {c U n_max : ℕ} (s2 : SingleKickSeed c U n_max)
    (x : Fin (2 ^ SuccinctWhp.w0Whp U)) : Fin (cubbySize n_max) :=
  maskLowBits (cubbyExp n_max)
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s2
      (⟨0, Nat.two_pow_pos _⟩, x))

private theorem sPrefLoad_intraNREquiv_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) :
    sPrefLoad c U n_max θ Z f cl
        (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) s) =
      #{u ∈ Z.attach | facOfSeed0 (bkt_hs5 hth) (θ 0) u.val = f.val ∧
        cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u.val = cl.val ∧
        (uSlotOf n_max u.val ^^^ (maskSaltedSeed2 (θ 2)
          ⟨inPre01Seed (bkt_hs5 hth) (θ 0) (θ 1) u.val,
            inPre01Seed_lt hth hkey (θ 0) (θ 1) u.val⟩).val) = s.val} := by
  unfold sPrefLoad sPrefBucket
  conv_lhs => rw [← Finset.attach_map_val (s := Z), Finset.filter_map, Finset.card_map]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  dsimp only [Function.comp_apply, Function.Embedding.coe_subtype]
  rw [encodeKey_fac_eq_facOfSeed0 (bkt_hs5 hth), encodeKey_cLocal_eq_cLoc01Seed hth]
  refine and_congr_right fun hf => and_congr_right fun hc => ?_
  rw [encodeKey_sPref_eq_prePerm hth θ u.val, hf, hc, ← Fin.ext_iff,
    Equiv.apply_eq_iff_eq, Fin.ext_iff]
  dsimp only [uSlotOf, maskSaltedSeed2, maskLowBits, cubbySize]
  rw [evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
      (inPre01Seed_lt hth hkey (θ 0) (θ 1) u.val) (cubbyExp n_max),
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
      (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)))]

/-- `kDeg`-wise independence of `evalSalted` bottom-table evaluations conditioned on `GoodTop`. -/
theorem evalSalted_goodTop_kWise {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    {α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1))}
    {t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)}
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W α t1) :
    IsKWiseIndependentHash kDeg
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max))
        (p : Fin (2 ^ SuccinctWhp.bCharWhp n_max) × W) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
          (p.1, p.2.val)) := by
  exact BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
    (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl
    ((min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)) ⟨hp.1, hp.2.mono hk⟩

/-- Reduces a single `SingleKickSeed c U n_max` tail event under an injective salt projection
`saltMap`, key set `W` (`#W ≤ 8 * n_max`), and `sOut ≤ SuccinctWhp.bCharWhp n_max` bit masking to
a bottom-table `kDeg`-wise independent density bound. -/
theorem toOuterMeasure_singleSeed_of_bot_dens_le {c U n_max kDeg sOut : ℕ} {α : Type}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (hsOut : sOut ≤ SuccinctWhp.bCharWhp n_max)
    (saltMap : α → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) (hsalt : Function.Injective saltMap)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max)
    (Bad : (α × W → Fin (2 ^ sOut)) → Prop)
    (hbot : ∀ {Bot : Type} [Fintype Bot] (H : Bot → α × W → Fin (2 ^ sOut)),
      IsKWiseIndependentHash kDeg H →
      ∀ [DecidablePred (fun t2 : Bot => Bad (H t2))],
        (dens ({t2 : Bot | Bad (H t2)} : Finset Bot) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {sj | Bad fun p => maskLowBits sOut
        (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) sj
          (saltMap p.1, p.2.val))} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  exact toOuterMeasure_seed_bad_of_goodTop_le W _
    (toOuterMeasure_not_goodTop_single_le hth W hW) fun _ _ hp _ =>
      hbot _ (((evalSalted_goodTop_kWise hth hk W hp).comp
        (e := fun p : α × W => (saltMap p.1, p.2))
        (fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (hsalt (Prod.mk.inj h).1)
          (Prod.mk.inj h).2)).maskLowBits hsOut)

/-- Single-coordinate (`j : Fin 32`) `KickSeedPrefix` concentration reduction via
`toOuterMeasure_uniformOfFintype_pi_le_of_update` and `toOuterMeasure_singleSeed_of_bot_dens_le`. -/
theorem toOuterMeasure_kickSeed_of_bot_dens_le {c U n_max kDeg sOut : ℕ} {α : Type}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (hsOut : sOut ≤ SuccinctWhp.bCharWhp n_max) (j : Fin 32)
    (saltMap : α → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) (hsalt : Function.Injective saltMap)
    (Ev : KickSeedPrefix c U n_max 32 → Prop)
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      ∃ (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (Bad : (α × W → Fin (2 ^ sOut)) → Prop),
        #W ≤ 8 * n_max ∧
        (∀ sj : SingleKickSeed c U n_max, Ev (Function.update θ₀ j sj) →
          Bad fun p => maskLowBits sOut
            (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
              (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
              (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
              (2 ^ SuccinctWhp.bCharWhp n_max) sj (saltMap p.1, p.2.val))) ∧
        ∀ {Bot : Type} [Fintype Bot] (H : Bot → α × W → Fin (2 ^ sOut)),
          IsKWiseIndependentHash kDeg H →
          ∀ [DecidablePred (fun t2 : Bot => Bad (H t2))],
            (dens ({t2 : Bot | Bad (H t2)} : Finset Bot) : ℝ) ≤
              1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure {θ | Ev θ} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update j _ fun θ₀ => ?_
  obtain ⟨W, Bad, hW, hEv, hbot⟩ := hfib θ₀
  exact (MeasureTheory.measure_mono fun sj hsj => hEv sj hsj).trans
    (toOuterMeasure_singleSeed_of_bot_dens_le hth hk hsOut saltMap hsalt W hW Bad hbot)

/-- Product bound `numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max ≤ n_max`. -/
theorem numFac_mul_cubbies_mul_cubbySize_le (n_max : ℕ) :
    SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max ≤ n_max :=
  (Nat.mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _
    ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))).trans (Nat.mul_div_le n_max _))

/-- In the tiny-universe edge case `keyBits U < bWhp + cubbyExp + 2`, `sPrefLoad ≤ 2`. -/
theorem sPrefLoad_le_two_of_lt_keyBits {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) :
    sPrefLoad c U n_max θ S f cl r ≤ 2 := by
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell := sixtyFive_le_logLogFactor hth
  have hlt_log : keyBits U < Nat.log 2 n_max := by wram_omega
  have hfb : fullQuotBits U n_max = 0 := by wram_omega
  have hquot0 (u : Fin U) : (encodeKey c U n_max θ u).quot = 0 := by
    obtain ⟨_, _, _, _, hq⟩ := valid_encodeKey hth θ u
    rw [hfb, pow_zero] at hq
    omega
  refine (Finset.card_le_card_of_injOn
    (fun u : Fin U => (⟨(encodeKey c U n_max θ u).bWrap,
      let ⟨_, _, hbw, _, _⟩ := valid_encodeKey hth θ u
      hbw⟩ : Fin 2))
    (fun _ _ => Finset.mem_univ _) fun u₁ hu₁ u₂ hu₂ h => ?_).trans_eq (Fintype.card_fin 2)
  obtain ⟨_, hf₁, hcl₁, hr₁⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨_, hf₂, hcl₂, hr₂⟩ := Finset.mem_filter.mp hu₂
  exact encodeKey_injective c U n_max θ ((EncodedKey.mk.injEq ..).mpr
    ⟨hf₁.trans hf₂.symm, hcl₁.trans hcl₂.symm, congrArg Fin.val h, hr₁.trans hr₂.symm,
      (hquot0 u₁).trans (hquot0 u₂).symm⟩)

/-- Single-slot overflow density bound for a `cubbySize n_max` XOR-masked `hashHitIndicator` bin
when `#Zsub ≤ 6 * cubbySize n_max` and `6 ^ r * D ≤ r.factorial`. -/
theorem dens_cubby_hashHit_ge_le {Bot α W : Type*} [Fintype Bot] [DecidableEq W]
    {n_max r D : ℕ} (hD : 0 < D) (hfac : 6 ^ r * D ≤ r.factorial)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    {H : Bot → W → Fin (cubbySize n_max)} (hh : IsKWiseIndependentHash r H)
    (s : Fin (cubbySize n_max)) [instHit : DecidableRel (hashHitIndicator uSlot Zsub inPre s)] :
    (dens ({t : Bot | r ≤ #{z ∈ Zsub.image inPre |
      hashHitIndicator uSlot Zsub inPre s z (H t z)}} : Finset Bot) : ℝ) ≤ 1 / (D : ℝ) := by
  have hmean : ∑ z ∈ Zsub.image inPre,
      (𝔼 v : Fin (cubbySize n_max),
        if hashHitIndicator uSlot Zsub inPre s z v then (1 : ℝ) else 0) ≤ 6 := by
    let _ : DecidableRel (hashHitIndicator (K := 2 ^ cubbyExp n_max) uSlot Zsub inPre s) := instHit
    exact (sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max)
        uSlot huSlot Zsub inPre hinj s).le.trans
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr (by exact_mod_cast hZ))
  have hhit := dens_card_hit_ge_le hh (Zsub.image inPre) (hashHitIndicator uSlot Zsub inPre s) hmean
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  refine ((le_div_iff₀' hfac_pos).mpr hhit).trans ?_
  rw [div_le_div_iff₀ hfac_pos (Nat.cast_pos.mpr hD), one_mul]
  exact_mod_cast hfac

/-- Scaled `ℕ`-valued disjoint-restriction tail bound at moment exponent `mConc c n_max`, combining
`dens_sum_restrict_gt_le_two_pow` with `two_mul_half_pow_mConc_le`. -/
theorem dens_sum_nat_restrict_gt_le {c n_max blkCap kIndep D p μ a : ℕ}
    {Bot α β Y : Type*} [Fintype Bot] [Fintype β] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hth : kickThreshold c ≤ n_max) {H : Bot → α → Y}
    (hh : IsKWiseIndependentHash kIndep H) (hk : 2 * mConc c n_max * blkCap ≤ kIndep)
    (B : β → Finset α) (hB : ∀ b, #(B b) ≤ blkCap)
    (hdisj : Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    (raw : (b : β) → (B b → Y) → ℕ) (hraw : ∀ b ρ, raw b ρ ≤ D)
    (hper : ∀ b, 𝔼 t : Bot, (raw b ((B b).restrict (H t)) : ℝ) ≤ (p : ℝ))
    (hmean : Fintype.card β * p ≤ μ)
    (haμ : a ≤ μ) (h6 : 6 * mConc c n_max * μ * D ≤ a ^ 2)
    (S : Finset Bot) (hsub : ∀ t ∈ S, μ + a < ∑ b : β, raw b ((B b).restrict (H t))) :
    (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
  classical
  have hempty (h0 : ∀ t ∈ S, ∀ b : β, raw b ((B b).restrict (H t)) = 0) :
      (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
      have := hsub t ht
      simp only [h0 t ht, Finset.sum_const_zero] at this
      omega
    rw [hS, Finset.dens_empty, NNRat.cast_zero]
    positivity
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact hempty fun _ _ b => Nat.eq_zero_of_le_zero (hraw b _)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hm := one_le_mConc c n_max
    simp only [zero_pow two_ne_zero, Nat.le_zero, mul_eq_zero] at h6
    have hμ0 : μ = 0 := by omega
    refine hempty fun t _ b => Classical.byContradiction fun hne => (hper b).not_gt ?_
    have : Nonempty β := ⟨b⟩
    have hp0 : p = 0 :=
      (mul_eq_zero.mp (Nat.eq_zero_of_le_zero (hμ0 ▸ hmean))).resolve_left Fintype.card_ne_zero
    rw [hp0, Nat.cast_zero]
    exact Finset.expect_pos' (fun _ _ => Nat.cast_nonneg _)
      ⟨t, Finset.mem_univ t, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)⟩
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let score (b : β) (ρ : B b → Y) : ℝ := (raw b ρ : ℝ) / (D : ℝ)
  have hmean' : ∑ b ∈ (Finset.univ : Finset β),
      (𝔼 t : Bot, score b ((B b).restrict (H t))) ≤ (μ : ℝ) / (D : ℝ) := by
    dsimp only [score]
    simp_rw [← Finset.expect_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hDr.le
    refine (Finset.sum_le_sum fun b _ => hper b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast hmean
  have h6' : 6 * (mConc c n_max : ℝ) * ((μ : ℝ) / (D : ℝ)) ≤ ((a : ℝ) / (D : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hDr 2), sq (D : ℝ), ← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ hDr.ne']
    exact_mod_cast h6
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh hk Finset.univ B
    (fun b _ => hB b) (fun _ _ _ _ hne => hdisj hne) score
    (fun b _ ρ => ⟨by positivity, (div_le_one hDr).mpr (Nat.cast_le.mpr (hraw b ρ))⟩)
    hmean' (div_pos (Nat.cast_pos.mpr ha) hDr)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr haμ) hDr.le) h6'
  refine le_trans ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t ht => ?_))
    (hconc.trans (two_mul_half_pow_mConc_le hth))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  dsimp only [score]
  rw [← add_div, ← Finset.sum_div, div_lt_div_iff_of_pos_right hDr, ← Nat.cast_add, ← Nat.cast_sum]
  exact Nat.cast_lt.mpr (hsub t ht)

/-- Conditioned `Seed 2` reduction for any slot-permutation-invariant `sPrefLoad` bad event under
per-cubby load `≤ M * cubbySize n_max` (`M ≤ 8`), handling the tiny-universe case
`keyBits U < bWhp n_max + cubbyExp n_max + 2` via `sPrefLoad_le_two_of_lt_keyBits`. -/
theorem toOuterMeasure_seed2_sPrefLoad_le {c U n_max M kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hM : M ≤ 8) (hk : kDeg ≤ kIndepKick n_max)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (BadLoad : (Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) →
      Fin (cubbySize n_max) → ℕ) → Prop)
    (hsmall : ∀ ld, (∀ f cl r, ld f cl r ≤ 2) → ¬ BadLoad ld)
    (hperm : ∀ ld (e : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) →
        Equiv.Perm (Fin (cubbySize n_max))),
      BadLoad ld → BadLoad fun f cl s => ld f cl (e f cl s))
    (hbot : ∀ {α W : Type} [DecidableEq W]
      (Zfc : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → Finset α)
      (uSlot : α → ℕ), (∀ u, uSlot u < cubbySize n_max) →
      ∀ (inPre : α → W),
      (∀ f cl, #(Zfc f cl) ≤ M * cubbySize n_max) →
      (Pairwise fun (p₁ p₂ : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) =>
        Disjoint ((Zfc p₁.1 p₁.2).image inPre) ((Zfc p₂.1 p₂.2).image inPre)) →
      (∀ u₁ u₂, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂) →
      ∀ {Bot : Type} [Fintype Bot] (H : Bot → W → Fin (cubbySize n_max)),
        IsKWiseIndependentHash kDeg H →
        ∀ (S : Finset Bot),
          (∀ t ∈ S, BadLoad fun f cl s =>
            hashLoad uSlot (Zfc f cl) inPre (((Zfc f cl).image inPre).restrict (H t)) s) →
          (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ (ZOf (θ 0) (θ 1)) f cl ≤ M * cubbySize n_max) ∧
        BadLoad (sPrefLoad c U n_max θ (ZOf (θ 0) (θ 1)))} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · have hs5 := bkt_hs5 hth
    have h640 := bCharWhp_ge_mul_ell hth
    have hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max := by wram_omega
    refine toOuterMeasure_kickSeed_of_bot_dens_le hth hk hsix_le_b 2
      (fun (_ : Unit) => ⟨0, Nat.two_pow_pos _⟩) (fun _ _ _ => rfl) _ fun θ₀ => ?_
    let Z := ZOf (θ₀ 0) (θ₀ 1)
    let inPreFn (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
      ⟨inPre01Seed hs5 (θ₀ 0) (θ₀ 1) u, inPre01Seed_lt hth hkey (θ₀ 0) (θ₀ 1) u⟩
    let Zfc (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :=
      Z.attach.filter fun u =>
        facOfSeed0 hs5 (θ₀ 0) u.val = f.val ∧ cLoc01Seed hs5 (θ₀ 0) (θ₀ 1) u.val = cl.val
    let inPre (u : Z) : Z.image inPreFn := ⟨inPreFn u.val, Finset.mem_image_of_mem _ u.property⟩
    by_cases hp : ∀ f cl, cubbyLoad c U n_max θ₀ Z f cl ≤ M * cubbySize n_max
    · have hZ : #Z ≤ 8 * n_max := by
        rw [← sum_facLoad c U n_max θ₀ Z]
        simp_rw [← sum_cubbyLoad (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))]
        refine le_trans (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ => hp f cl) ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        nlinarith [numFac_mul_cubbies_mul_cubbySize_le n_max]
      refine ⟨Z.image inPreFn, fun h => BadLoad fun f cl s =>
          hashLoad (fun u => uSlotOf n_max u.val) (Zfc f cl) inPre
            (((Zfc f cl).image inPre).restrict fun z => h ((), z)) s,
        Finset.card_image_le.trans hZ, fun sj ⟨_, hbad⟩ => ?_, fun {Bot} _ H hh _ => ?_⟩
      · refine Eq.mp (congrArg BadLoad (funext fun f => funext fun cl => funext fun s => ?_))
          (hperm _ (fun f cl => intraNREquiv c U n_max (Function.update θ₀ 2 sj)
            (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max))) hbad)
        rw [sPrefLoad_intraNREquiv_eq hth hkey]
        dsimp only [Zfc, cubbySize] at s ⊢
        rw [hashLoad_filter_and_eq]
        rfl
      · obtain ⟨hdisj, hinj⟩ := inPre01Seed_disj_and_inj hth hkey (θ₀ 0) (θ₀ 1)
        refine hbot Zfc (fun u => uSlotOf n_max u.val) (fun u => uSlotOf_lt n_max u.val)
          inPre (fun f cl => ?_) (fun p₁ p₂ hne => ?_)
          (fun u₁ u₂ hp' hs' => Subtype.ext (hinj u₁.val u₂.val (congrArg Subtype.val hp') hs'))
          (fun t z => H t ((), z))
          (hh.comp (e := fun z : Z.image inPreFn => ((), z)) (fun _ _ h => (Prod.mk.inj h).2))
          _ (fun _ ht => (Finset.mem_filter.mp ht).2)
        · have h := hp f cl
          simp only [cubbyLoad, encodeKey_fac_eq_facOfSeed0 hs5,
            encodeKey_cLocal_eq_cLoc01Seed hth] at h
          rwa [← Finset.attach_map_val (s := Z), Finset.filter_map, Finset.card_map] at h
        · refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hz₁
          obtain ⟨u₂, hu₂, hzeq⟩ := Finset.mem_image.mp hz₂
          obtain ⟨_, hf₁, hc₁⟩ := Finset.mem_filter.mp hu₁
          obtain ⟨_, hf₂, hc₂⟩ := Finset.mem_filter.mp hu₂
          exact hdisj u₁.val u₂.val (not_and_or.mp fun ⟨h1, h2⟩ => hne (Prod.ext
            (Fin.ext (by omega)) (Fin.ext (by omega)))) (congrArg Subtype.val hzeq.symm)
    · refine ⟨∅, fun _ => False, by simp only [Finset.card_empty, Nat.zero_le],
        fun sj ⟨hc, _⟩ => hp fun f cl => ?_, fun _ _ _ => ?_⟩
      · have h := hc f cl
        simp only [cubbyLoad, encodeKey_fac_eq_facOfSeed0 hs5,
          encodeKey_cLocal_eq_cLoc01Seed hth] at h ⊢
        exact h
      · simp only [Finset.filter_false, Finset.dens_empty, NNRat.cast_zero]
        positivity
  · exact le_trans (MeasureTheory.measure_mono (t := ∅) fun θ ⟨_, hbad⟩ =>
      hsmall _ (sPrefLoad_le_two_of_lt_keyBits hth (not_le.mp hkey) θ _) hbad)
      (MeasureTheory.measure_empty.trans_le zero_le)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
