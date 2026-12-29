/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRouting
public import CslibFrontierTests.SubconstantParams

/-!
# Shared Test Fixtures for Subconstant-Redundancy Seed Samplers

Shared `canonicalSchedule sublinearRegime` root-occupancy and universe/capacity fixtures (`canonP`,
`zero_lt_depth`, `one_le_depth`, `four_le_sublinear_univ`, `two_lt_canonP_cap`,
`mul_inv_two_pow_lt_one`, `rootSetHi`, `card_rootSetHi`, `sentinel0`, `sentinel0_mem_rootSetHi`,
`rootSetLo`, `card_rootSetLo`, `rootBounds_rootSetHi`, `rootBounds_rootSetLo`) reused across
`SubconstantTreeModel`, `SubconstantSingleNodeExec`, `SubconstantSeedTruncExec`, and
`SubconstantRehashExec`.
-/

public section

open scoped ENNReal

namespace CslibFrontierTests.DataStructure.SubconstantSeedTestSupport

open Cslib
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open CslibFrontierTests.SubconstantParams
open Finset

/-- Canonical sublinear-regime schedule shared across seed-sampler test suites. -/
abbrev canonP : TreeSchedule := canonicalSchedule sublinearRegime

/-- Positive depth of `canonP`. -/
theorem zero_lt_depth : 0 < canonP.depth :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two canonP.two_le_depth

/-- Depth of `canonP` is at least `1`. -/
theorem one_le_depth : 1 ≤ canonP.depth :=
  Nat.le_trans (by decide) canonP.two_le_depth

/-- Concrete universe lower bound `4 ≤ canonP.univ`. -/
theorem four_le_sublinear_univ : 4 ≤ canonP.univ := by
  rw [canonicalSchedule_univ sublinearRegime]
  have := sublinearRegime.two_mul_n_le_univ
  have := sublinearRegime.two_le_n
  omega

/-- Concrete capacity lower bound `2 < canonP.cap`. -/
theorem two_lt_canonP_cap : 2 < canonP.cap := by
  rw [canonicalSchedule_cap sublinearRegime]
  have h16 : 16 ≤ testN := (by decide : 16 ≤ 2 ^ 4).trans
    ((Nat.pow_le_pow_right Nat.two_pos (ValidRegime.four_le_thresholdLogN 1 1)).trans
      sublinearRegime.n_ge_threshold)
  omega

/-- Retry exhaustion bound `(N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (N + 1) < 1` for `fuel = N + 1`. -/
theorem mul_inv_two_pow_lt_one (N : ℕ) : (N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (N + 1) < 1 := by
  have hlt : N < 2 ^ (N + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self N))
  have h2ne0 : (2 : ℝ≥0∞) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2net : (2 : ℝ≥0∞) ^ (N + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (Or.inl h2ne0) (Or.inl h2net), one_mul]
  exact_mod_cast hlt

/-- Initial padded domain of `canonP.initPaddedDict`. -/
@[expose] def rootSetHi : Finset (Fin canonP.paddedUniv) :=
  canonP.paddedDom canonP.initPaddedDict

/-- Cardinality of `rootSetHi` equals `canonP.cap`. -/
theorem card_rootSetHi : #rootSetHi = canonP.cap := by
  dsimp only [rootSetHi]
  rw [canonP.paddedDom_initPaddedDict, card_map, card_univ, Fintype.card_fin]

/-- First sentinel key of `canonP`. -/
@[expose] def sentinel0 : Fin canonP.paddedUniv :=
  canonP.sentinelKey ⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩

/-- `sentinel0` belongs to `rootSetHi`. -/
theorem sentinel0_mem_rootSetHi : sentinel0 ∈ rootSetHi := by
  dsimp only [rootSetHi, sentinel0]
  rw [canonP.paddedDom_initPaddedDict, mem_map]
  exact ⟨⟨0, Nat.lt_of_lt_of_le (by decide) canonP.two_le_cap⟩, mem_univ _, rfl⟩

/-- Root key set obtained by erasing `sentinel0` from `rootSetHi`. -/
@[expose] def rootSetLo : Finset (Fin canonP.paddedUniv) :=
  rootSetHi.erase sentinel0

/-- Cardinality of `rootSetLo` equals `canonP.cap - 1`. -/
theorem card_rootSetLo : #rootSetLo = canonP.cap - 1 := by
  dsimp only [rootSetLo]
  rw [card_erase_of_mem sentinel0_mem_rootSetHi, card_rootSetHi]

/-- `rootSetHi` satisfies the root occupancy window of `canonP`. -/
theorem rootBounds_rootSetHi :
    canonP.nLow 0 ≤ #rootSetHi ∧ #rootSetHi ≤ canonP.nHigh 0 :=
  ⟨canonP.matchesExternal_initPaddedDict.card_lo, canonP.matchesExternal_initPaddedDict.card_hi⟩

/-- `rootSetLo` satisfies the root occupancy window of `canonP`. -/
theorem rootBounds_rootSetLo :
    canonP.nLow 0 ≤ #rootSetLo ∧ #rootSetLo ≤ canonP.nHigh 0 := by
  dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh]
  rw [card_rootSetLo]
  exact ⟨le_rfl, Nat.sub_le _ _⟩

end CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
