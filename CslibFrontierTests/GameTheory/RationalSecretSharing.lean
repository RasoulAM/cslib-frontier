/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.RationalCrypto.SecretSharing
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Rational Secret Sharing

Concrete finite witnesses for `Cslib.GameTheory.RationalCrypto`:

1. Concrete preference parameters `U⁺ = 10 > U = 4 > U⁻ = 0` with critical stopping probability
   `criticalStoppingProb = 2 / 5`.
2. Concrete `2`-out-of-`2` (`Fin 2`), `3`-out-of-`3` (`Fin 3`), and `2`-out-of-`4` (`Fin 4`)
   reconstruction outcomes, showing pivotal exclusivity payoffs (`10` vs `4` vs `0`), causal
   `T = 2` `uniformRampGame` payoffs (`![0, 1] -> (5, 0)`, `![1, 1] -> (2, 2)`,
   `![1, 2] -> (7, 2)`), `T = 0` payoff `uMinus = 0`, failure of `HasBackwardInductionDominance`
   for `q = ![9 / 10, 1]`, Halpern-Teague `IDoWDS` collapse across single-round simultaneous
   broadcast and `4`-round uniform-ramp gradual release, and `knownHorizonGame 2` collapsing in
   step 1 to `{1}` with payoff `0`.
3. Sharpness of the stage-game geometric stopping threshold `p = 2 / 5` on `3`-out-of-`3`:
   strict pure Nash equilibrium and `IDoWDS = {true}` at `p = 1 / 4`, non-strict pure Nash
   equilibrium at the boundary `p = 2 / 5`, and failure of Nash equilibrium at `p = 1 / 2`.
4. Concrete fail-stop cryptographic `GeometricProtocol.ofShamir` instances over `ZMod 5` with
   `genuine ≠ dummy` for `(3, 3)`, `(2, 3)`, and the non-trivial `t < n` no-honest-majority
   binding regime `(3, 4)` (`4 < 2 * 3 - 1 = 5`): individual and pooled-coalition
   `AccessScheme.correct` reconstruction bridges, `IsFailStopJointCoalitionProofUpTo` resilience at
   `p = 1 / 4`, failure at `p = 1 / 2`, strict expected utility loss (`< 4`) under a genuinely
   share-inspecting deviation (`sh = 0` in round `0`), and concrete 2-party coalition share-pooling
   deviations.
5. Kernel-checked `ZMod 3 × Bool` forged-share separation witness showing that an unauthenticated
   perfectly private, perfectly correct `AccessScheme` satisfies fail-stop
   `IsFailStopJointCoalitionProofUpTo 1` at `p = 1 / 4 < 2 / 5` yet is broken by an undetectable
   in-support share-forging deviation earning `U⁺ = 10 > 4 = U`.
-/

public section

namespace CslibFrontierTests.GameTheory.RationalSecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.GameTheory
open Cslib.GameTheory.RationalCrypto
open Cslib.Probability Cslib.Probability.PMF

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Concrete preference levels and critical stopping probability -/

/-- Canonical finite test preferences `U⁺ = 10 > U = 4 > U⁻ = 0`, giving threshold `2 / 5`. -/
def testPrefs : SecretSharingPrefs where
  uPlus := 10
  uAll := 4
  uMinus := 0
  uMinus_lt_uAll := by norm_num
  uAll_lt_uPlus := by norm_num

example : testPrefs.criticalStoppingProb = 2 / 5 := by
  norm_num [testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]

/-- `2`-out-of-`2` rational secret-sharing game on `Fin 2`. -/
def game2of2 : ReconstructionGame (Fin 2) :=
  ReconstructionGame.allOfAll (Fin 2) testPrefs (by decide)

/-- `3`-out-of-`3` rational secret-sharing game on `Fin 3`. -/
def game3of3 : ReconstructionGame (Fin 3) :=
  ReconstructionGame.allOfAll (Fin 3) testPrefs (by decide)

/-- `2`-out-of-`4` rational secret-sharing game on `Fin 4`. -/
def game2of4 : ReconstructionGame (Fin 4) where
  prefs := testPrefs
  threshold := 2
  two_le_threshold := by decide
  threshold_le_card := by decide

/-! ### 2. Pivotal outcomes and Halpern-Teague cutoff-game impossibility -/

/-- In `3`-out-of-`3`, if players `0` and `1` broadcast while player `2` withholds, only player `2`
reconstructs the secret (`learnedSet = {2}`), earning `U⁺ = 10` while `0` and `1` get `U⁻ = 0`. -/
example :
    let s : Fin 3 → Bool := ![true, true, false]
    game3of3.learnedSet (ReconstructionGame.broadcastSet s) = {2} ∧
      game3of3.simultaneousGame.payoff 2 s = 10 ∧
      game3of3.simultaneousGame.payoff 0 s = 0 := by
  have hB : ReconstructionGame.broadcastSet ![true, true, false] = {0, 1} := by
    ext j
    simp only [ReconstructionGame.mem_broadcastSet_iff]
    fin_cases j <;> decide
  have hlearn :
      game3of3.learnedSet (ReconstructionGame.broadcastSet ![true, true, false]) = {2} := by
    ext j
    simp only [ReconstructionGame.mem_learnedSet_iff, hB, game3of3,
      ReconstructionGame.allOfAll_threshold, Fintype.card_fin]
    fin_cases j <;> decide
  have hne : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  refine ⟨hlearn, ?_, ?_⟩
  · rw [ReconstructionGame.simultaneousGame_payoff, hlearn,
      SecretSharingPrefs.outcomeUtility_of_mem_of_ne_univ _ (Finset.mem_singleton_self 2) hne]
    simp [game3of3, ReconstructionGame.allOfAll_prefs, testPrefs]
  · rw [ReconstructionGame.simultaneousGame_payoff, hlearn,
      SecretSharingPrefs.outcomeUtility_of_not_mem _ (by decide)]
    simp [game3of3, ReconstructionGame.allOfAll_prefs, testPrefs]

/-- In `2`-out-of-`4`, if only player `0` broadcasts (`![true, false, false, false]`), all three
non-broadcasters `{1, 2, 3}` combine their private share with `0`'s broadcast share to learn the
secret (`U⁺ = 10`), while broadcaster `0` fails to learn (`U⁻ = 0`). -/
example :
    let s : Fin 4 → Bool := ![true, false, false, false]
    game2of4.learnedSet (ReconstructionGame.broadcastSet s) = {1, 2, 3} ∧
      game2of4.simultaneousGame.payoff 0 s = 0 ∧
      game2of4.simultaneousGame.payoff 1 s = 10 := by
  have hB : ReconstructionGame.broadcastSet ![true, false, false, false] = {0} := by
    ext j
    simp only [ReconstructionGame.mem_broadcastSet_iff]
    fin_cases j <;> decide
  have hlearn :
      game2of4.learnedSet (ReconstructionGame.broadcastSet ![true, false, false, false]) =
        {1, 2, 3} := by
    ext j
    simp only [ReconstructionGame.mem_learnedSet_iff, hB, game2of4]
    fin_cases j <;> decide
  have hne : ({1, 2, 3} : Finset (Fin 4)) ≠ Finset.univ := by decide
  have hmem : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  have hnmem : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) := by decide
  refine ⟨hlearn, ?_, ?_⟩
  · rw [ReconstructionGame.simultaneousGame_payoff, hlearn,
      SecretSharingPrefs.outcomeUtility_of_not_mem _ hnmem]
    simp [game2of4, testPrefs]
  · rw [ReconstructionGame.simultaneousGame_payoff, hlearn,
      SecretSharingPrefs.outcomeUtility_of_mem_of_ne_univ _ hmem hne]
    simp [game2of4, testPrefs]

/-- One round of `IDoWDS` on simultaneous `2`-out-of-`4` broadcast eliminates `true` for every
player, matches `CostGame.idowdsSeq` on `toCostGame`, and the surviving profile yields utility `0`.
-/
example :
    game2of4.simultaneousGame.idowdsIter 1 = (fun _ => {false}) ∧
      game2of4.simultaneousGame.toCostGame.idowdsSeq 1 = (fun _ => {false}) ∧
      ∀ i : Fin 4, game2of4.simultaneousGame.payoff i (fun _ => false) = 0 := by
  refine ⟨game2of4.idowdsIter_simultaneousGame_one, ?_, fun i => ?_⟩
  · rw [← PayoffGame.idowdsIter_eq_toCostGame_idowdsSeq]
    exact game2of4.idowdsIter_simultaneousGame_one
  · simp [ReconstructionGame.simultaneousGame_payoff, game2of4, testPrefs]

/-- Backward-induction `IDoWDS` on the `4`-round uniform-ramp game on `Fin 3`: after `2` rounds of
deletion only cutoffs `{0, 1, 2}` survive, and after `4` rounds only `{0}` survives. -/
example :
    (game3of3.uniformRampGame 4).idowdsIter 2 =
        (fun _ => { r : Fin 5 | r.val ≤ 2 }) ∧
      (game3of3.uniformRampGame 4).idowdsIter 4 = fun _ => {0} :=
  ⟨PayoffGame.idowdsIter_eq_le_sub (game3of3.hasBackwardInductionDominance_uniformRampGame 4)
      (by decide),
    game3of3.idowdsIter_uniformRampGame 4⟩

/-- In the `3`-round known-final-round `2`-out-of-`4` game, every profile surviving a single step
of `IDoWDS` yields utility `0` (`U⁻`) to every player. -/
example (s : Fin 4 → Fin 4)
    (hs : ∀ j, s j ∈ (game2of4.knownHorizonGame 3).idowdsIter 1 j) (i : Fin 4) :
    (game2of4.knownHorizonGame 3).payoff i s = 0 :=
  game2of4.payoff_knownHorizonGame_eq_uMinus_of_mem_idowdsIter_one hs i

private theorem game2of2_learnedSet_singleton (j : Fin 2) :
    game2of2.learnedSet {j} = {1 - j} := by
  ext m
  simp only [ReconstructionGame.mem_learnedSet_iff, game2of2,
    ReconstructionGame.allOfAll_threshold, Fintype.card_fin]
  fin_cases j <;> fin_cases m <;> decide

private theorem game2of2_gradual2_payoff (q : Fin 2 → ℝ) (i : Fin 2) (a b : Fin 3) :
    (game2of2.gradualReleaseGame 2 q).payoff i ![a, b] =
      let x := if i = 0 then a else b
      let y := if i = 0 then b else a
      if x = 0 then
        if y = 0 then 0 else q 0 * 10
      else if y = 0 then
        0
      else if x = 1 then
        if y = 1 then q 0 * 4 else q 0 * 4 + (q 1 - q 0) * 10
      else if y = 1 then
        q 0 * 4
      else
        q 1 * 4 := by
  have h10 : testPrefs.outcomeUtility ({0} : Finset (Fin 2)) 0 = 10 := by
    rw [SecretSharingPrefs.outcomeUtility_of_mem_of_ne_univ _ (by decide) (by decide)]
    rfl
  have h01 : testPrefs.outcomeUtility ({1} : Finset (Fin 2)) 1 = 10 := by
    rw [SecretSharingPrefs.outcomeUtility_of_mem_of_ne_univ _ (by decide) (by decide)]
    rfl
  have h00 : testPrefs.outcomeUtility ({0} : Finset (Fin 2)) 1 = 0 := by
    rw [SecretSharingPrefs.outcomeUtility_of_not_mem _ (by decide)]
    rfl
  have h11 : testPrefs.outcomeUtility ({1} : Finset (Fin 2)) 0 = 0 := by
    rw [SecretSharingPrefs.outcomeUtility_of_not_mem _ (by decide)]
    rfl
  have hst : game2of2.stopRound ![a, b] = min a.val b.val := by
    simp only [ReconstructionGame.stopRound, ReconstructionGame.roundActive, game2of2,
      ReconstructionGame.allOfAll_threshold, Fintype.card_fin]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  have hact :
      ReconstructionGame.roundActive ![a, b] (min a.val b.val) =
        if a = b then ∅ else if a < b then {1} else {0} := by
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  simp only [ReconstructionGame.gradualReleaseGame, hst]
  rcases hi with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rw [hact] <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, min_self, Nat.min_eq_left, Nat.min_eq_right,
      Nat.zero_le, Nat.one_le_ofNat, Nat.lt_irrefl, Nat.zero_lt_two, Nat.one_lt_two,
      Nat.zero_lt_one, ↓reduceDIte, ↓reduceIte, ReconstructionGame.learnedSet_empty,
      game2of2_learnedSet_singleton, Fin.reduceEq, Fin.reduceLT, Nat.reduceSub, Fin.reduceSub,
      Fin.mk_zero, Fin.mk_one] <;>
    simp only [game2of2, ReconstructionGame.allOfAll_prefs,
      SecretSharingPrefs.outcomeUtility_empty, h10, h01, h00, h11] <;>
    simp only [testPrefs] <;>
    ring

/-- Causal `T = 2` `uniformRampGame` payoff witnesses on `game2of2` (`q = ![1 / 2, 1]`):
`![0, 1] -> (5, 0)`, `![1, 1] -> (2, 2)` (preserving the `1 / 2` round-`0` `uAll` mass), and
`![1, 2] -> (7, 2)`, plus `T = 0 -> uMinus = 0`. -/
example :
    (game2of2.uniformRampGame 2).payoff 0 ![0, 1] = 5 ∧
      (game2of2.uniformRampGame 2).payoff 1 ![0, 1] = 0 ∧
      (game2of2.uniformRampGame 2).payoff 0 ![1, 1] = 2 ∧
      (game2of2.uniformRampGame 2).payoff 1 ![1, 1] = 2 ∧
      (game2of2.uniformRampGame 2).payoff 0 ![1, 2] = 7 ∧
      (game2of2.uniformRampGame 2).payoff 1 ![1, 2] = 2 ∧
      ∀ i : Fin 2,
        (game2of2.gradualReleaseGame 0 Fin.elim0).payoff i (fun _ => 0) = 0 ∧
          (game2of2.uniformRampGame 0).payoff i (fun _ => 0) = 0 ∧
          (game2of2.knownHorizonGame 0).payoff i (fun _ => 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · rw [ReconstructionGame.uniformRampGame, game2of2_gradual2_payoff]
    norm_num
  · rw [ReconstructionGame.uniformRampGame, game2of2_gradual2_payoff]
    norm_num
  · rw [ReconstructionGame.uniformRampGame, game2of2_gradual2_payoff]
    norm_num
  · rw [ReconstructionGame.uniformRampGame, game2of2_gradual2_payoff]
    norm_num
  · rw [ReconstructionGame.uniformRampGame, game2of2_gradual2_payoff]
    norm_num
  · rw [ReconstructionGame.uniformRampGame, game2of2_gradual2_payoff]
    norm_num
  · simp [ReconstructionGame.uniformRampGame, ReconstructionGame.knownHorizonGame,
      ReconstructionGame.gradualReleaseGame, game2of2, testPrefs]

/-- Negative witness for `HasBackwardInductionDominance`: under the causal payoff semantics with
`q = ![9 / 10, 1]` on `game2of2`, cutoff `0` weakly dominates cutoff `1` in step 1
(`0 ≥ 0`, `9 > 3.6`, `9 > 4.6`), violating survival at `m = 1, r = 1`. -/
example : ¬ (game2of2.gradualReleaseGame 2 ![9 / 10, 1]).HasBackwardInductionDominance := by
  intro hbi
  refine (hbi 1 (by decide)).2 0 1 (by decide) ⟨0, by decide, fun s _ => ?_, ?_⟩
  · have h0 : Function.update s 0 0 = ![0, s 1] := by
      funext j
      fin_cases j <;> rfl
    have h1 : Function.update s 0 1 = ![1, s 1] := by
      funext j
      fin_cases j <;> rfl
    rw [h0, h1, game2of2_gradual2_payoff, game2of2_gradual2_payoff]
    generalize s 1 = b
    fin_cases b <;> norm_num
  · refine ⟨![0, 2], fun j => by fin_cases j <;> decide, ?_⟩
    have h0 : Function.update (![0, 2] : Fin 2 → Fin 3) 0 0 = ![0, 2] := by
      funext j
      fin_cases j <;> rfl
    have h1 : Function.update (![0, 2] : Fin 2 → Fin 3) 0 1 = ![1, 2] := by
      funext j
      fin_cases j <;> rfl
    rw [h0, h1, game2of2_gradual2_payoff, game2of2_gradual2_payoff]
    norm_num

/-- Concrete `knownHorizonGame 2` check on `game2of2`: cutoff `1` weakly dominates both `0` and
`2` in step 1, so `idowdsIter 1 = fun _ => {1}` (not `{0}`), while the surviving profile `(1, 1)`
still pays `0 = uMinus` to both players. -/
example :
    (game2of2.knownHorizonGame 2).idowdsIter 1 = (fun _ => {1}) ∧
      ∀ i : Fin 2, (game2of2.knownHorizonGame 2).payoff i (fun _ => 1) = 0 := by
  have hupd (s : Fin 2 → Fin 3) (i : Fin 2) (a : Fin 3) :
      Function.update s i a = if i = 0 then ![a, s 1] else ![s 0, a] := by
    funext j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> fin_cases j <;> rfl
  have hdom (i : Fin 2) (a : Fin 3) (ha : a ≠ 1) :
      (game2of2.knownHorizonGame 2).WeaklyDominatesOn (fun _ => Set.univ) i 1 a := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    refine ⟨fun s _ => ?_, ⟨fun _ => 2, fun _ => trivial, ?_⟩⟩
    · rcases hi with rfl | rfl
      · rw [hupd s 0 1, hupd s 0 a, ite_eq_left rfl, ite_eq_left rfl,
          ReconstructionGame.knownHorizonGame, game2of2_gradual2_payoff, game2of2_gradual2_payoff]
        generalize s 1 = b
        fin_cases a <;> fin_cases b <;> norm_num
      · rw [hupd s 1 1, hupd s 1 a, ite_eq_right (by decide), ite_eq_right (by decide),
          ReconstructionGame.knownHorizonGame, game2of2_gradual2_payoff, game2of2_gradual2_payoff]
        generalize s 0 = b
        fin_cases a <;> fin_cases b <;> norm_num
    · have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      rcases hi with rfl | rfl
      · rw [hupd _ 0 1, hupd _ 0 a, ite_eq_left rfl, ite_eq_left rfl,
          ReconstructionGame.knownHorizonGame, game2of2_gradual2_payoff, game2of2_gradual2_payoff]
        rcases ha' with rfl | rfl | rfl <;> first | exact absurd rfl ha | norm_num
      · rw [hupd _ 1 1, hupd _ 1 a, ite_eq_right (by decide), ite_eq_right (by decide),
          ReconstructionGame.knownHorizonGame, game2of2_gradual2_payoff, game2of2_gradual2_payoff]
        rcases ha' with rfl | rfl | rfl <;> first | exact absurd rfl ha | norm_num
  refine ⟨funext fun i => Set.ext fun r => ?_, fun i => ?_⟩
  · simp only [PayoffGame.mem_idowdsIter_succ_iff, PayoffGame.idowdsIter_zero, Set.mem_univ,
      true_and, Set.mem_singleton_iff]
    refine ⟨fun hnd => by_contra fun hne => hnd ⟨1, trivial, hdom i r hne⟩, ?_⟩
    rintro rfl ⟨a, _, ha⟩
    rcases eq_or_ne a 1 with rfl | hne
    · exact (game2of2.knownHorizonGame 2).not_weaklyDominatesOn_self _ i 1 ha
    · obtain ⟨_, s, _, hlt⟩ := hdom i a hne
      exact (ha.1 s fun _ => trivial).not_gt hlt
  · have h1 : (fun _ : Fin 2 => (1 : Fin 3)) = ![1, 1] := by
      funext j
      fin_cases j <;> rfl
    rw [h1, ReconstructionGame.knownHorizonGame, game2of2_gradual2_payoff]
    fin_cases i <;> norm_num

/-! ### 3. Stage-game threshold sharpness (`p = 1/4`, `p = 2/5`, `p = 1/2`) -/

/-- Below threshold (`p = 1 / 4 < 2 / 5`), honest broadcast in `game3of3` is a strict pure Nash
equilibrium, a `CostGame` pure Nash equilibrium, and the unique survivor of `IDoWDS`. -/
example :
    (game3of3.geometricStageGame (1 / 4)).IsStrictPureNash (fun _ => true) ∧
      (game3of3.geometricStageGame (1 / 4)).toCostGame.IsPureNash (fun _ => true) ∧
      (game3of3.geometricStageGame (1 / 4)).idowdsIter 1 = fun _ => {true} := by
  have hp0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hp : (1 / 4 : ℝ) < game3of3.prefs.criticalStoppingProb := by
    norm_num [game3of3, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hstrict := game3of3.honest_isStrictPureNash_geometricStageGame hp0 hp
  exact ⟨hstrict,
    (PayoffGame.isPureNash_toCostGame_iff _).mpr hstrict.isPureNash,
    game3of3.idowdsIter_geometricStageGame_one hp0 hp
      (by simp [game3of3, ReconstructionGame.allOfAll_threshold])⟩

/-- At the exact critical boundary `p = 2 / 5`, honest broadcast is a pure Nash equilibrium of
`game3of3.geometricStageGame (2 / 5)`, but **not** a strict pure Nash equilibrium because
unilateral withholding achieves `(2 / 5) * 10 + (3 / 5) * 0 = 4 = U`. -/
example :
    (game3of3.geometricStageGame (2 / 5)).IsPureNash (fun _ => true) ∧
      ¬ (game3of3.geometricStageGame (2 / 5)).IsStrictPureNash (fun _ => true) := by
  have hp : (2 / 5 : ℝ) ≤ game3of3.prefs.criticalStoppingProb := by
    norm_num [game3of3, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  refine ⟨game3of3.honest_isPureNash_geometricStageGame (by norm_num) hp, fun hstrict => ?_⟩
  have hlt := hstrict 0 false Bool.false_ne_true
  have hB :
      ReconstructionGame.broadcastSet (Function.update (fun _ : Fin 3 => true) 0 false) = {1, 2} :=
    by
    ext j
    simp only [ReconstructionGame.mem_broadcastSet_iff]
    fin_cases j <;> decide
  have hL : game3of3.learnedSet {1, 2} = {0} := by
    ext j
    simp only [ReconstructionGame.mem_learnedSet_iff, game3of3,
      ReconstructionGame.allOfAll_threshold, Fintype.card_fin]
    fin_cases j <;> decide
  have hnot_all : ¬ ∀ j : Fin 3, Function.update (fun _ : Fin 3 => true) 0 false j = true := by
    decide
  have hne : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have htrue : ∀ _ : Fin 3, True := fun _ => trivial
  simp_rw [ReconstructionGame.geometricStageGame_payoff] at hlt
  split_ifs at hlt
  rw [hB, hL,
    SecretSharingPrefs.outcomeUtility_of_mem_of_ne_univ _ (Finset.mem_singleton_self 0) hne]
    at hlt
  norm_num [game3of3, ReconstructionGame.allOfAll_prefs, testPrefs] at hlt

/-- Above threshold (`p = 1 / 2 > 2 / 5`), honest broadcast is NOT a pure Nash equilibrium of
`game3of3.geometricStageGame (1 / 2)`. -/
example : ¬ (game3of3.geometricStageGame (1 / 2)).IsPureNash (fun _ => true) := by
  rw [game3of3.honest_isPureNash_geometricStageGame_iff (by norm_num)
    (by simp [game3of3, ReconstructionGame.allOfAll_threshold])]
  norm_num [game3of3, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]

/-! ### 4. Cryptographic `GeometricProtocol.ofShamir` witnesses over `ZMod 5` -/

/-- `(3, 3)` Shamir parameters over `ZMod 5` (degree `2`, evaluation points `1, 2, 3`). -/
def shamirParams3of3 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- `(2, 3)` Shamir parameters over `ZMod 5` (degree `1`, evaluation points `1, 2, 3`). -/
def shamirParams2of3 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- `(3, 4)` Shamir parameters over `ZMod 5` (degree `2`, evaluation points `1, 2, 3, 4`), giving
a non-trivial `t < n` no-honest-majority binding regime (`4 < 2 * 3 - 1 = 5`). -/
def shamirParams3of4 : Shamir.Params (ZMod 5) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete `(3, 3)` Shamir geometric-stopping protocol over `ZMod 5` with `p = 1 / 4`, genuine
secret `3`, and dummy value `0`. -/
noncomputable def proto3of3Good :
    GeometricProtocol (Fin 3) (ZMod 5) (Shamir.Randomness shamirParams3of3) (fun _ => ZMod 5) :=
  GeometricProtocol.ofShamir testPrefs shamirParams3of3 3 0 (by decide) (1 / 4)
    (by norm_num) (by norm_num)

/-- Concrete `(3, 3)` Shamir geometric-stopping protocol over `ZMod 5` with `p = 1 / 2 > 2 / 5`. -/
noncomputable def proto3of3TooFast :
    GeometricProtocol (Fin 3) (ZMod 5) (Shamir.Randomness shamirParams3of3) (fun _ => ZMod 5) :=
  GeometricProtocol.ofShamir testPrefs shamirParams3of3 3 0 (by decide) (1 / 2)
    (by norm_num) (by norm_num)

/-- Concrete `(2, 3)` Shamir geometric-stopping protocol over `ZMod 5` with `p = 1 / 3 ≤ 2 / 5`. -/
noncomputable def proto2of3Good :
    GeometricProtocol (Fin 3) (ZMod 5) (Shamir.Randomness shamirParams2of3) (fun _ => ZMod 5) :=
  GeometricProtocol.ofShamir testPrefs shamirParams2of3 4 1 (by decide) (1 / 3)
    (by norm_num) (by norm_num)

/-- Concrete `(3, 4)` Shamir geometric-stopping protocol over `ZMod 5` (`t = 3 < 4 = n`,
`4 < 2 * 3 - 1 = 5`) with `p = 1 / 4 ≤ 2 / 5`, genuine secret `3`, and dummy value `0`. -/
noncomputable def proto3of4Good :
    GeometricProtocol (Fin 4) (ZMod 5) (Shamir.Randomness shamirParams3of4) (fun _ => ZMod 5) :=
  GeometricProtocol.ofShamir testPrefs shamirParams3of4 3 0 (by decide) (1 / 4)
    (by norm_num) (by norm_num)

/-- Concrete `(3, 4)` Shamir geometric-stopping protocol over `ZMod 5` (`t = 3 < 4 = n`,
`4 < 2 * 3 - 1 = 5`) with `p = 1 / 2 > 2 / 5`. -/
noncomputable def proto3of4TooFast :
    GeometricProtocol (Fin 4) (ZMod 5) (Shamir.Randomness shamirParams3of4) (fun _ => ZMod 5) :=
  GeometricProtocol.ofShamir testPrefs shamirParams3of4 3 0 (by decide) (1 / 2)
    (by norm_num) (by norm_num)

/-- In `proto3of3Good` (`p = 1 / 4 ≤ 2 / 5`), `honestProfile` achieves expected utility `4`, is
fail-stop `2`-resilient against joint share-pooling coalitions
(`IsFailStopJointCoalitionProofUpTo 2`), `2`-resilient against independent fail-stop deviations
(`IsCoalitionProofUpTo 2`), and is a `CostGame` pure Nash equilibrium. -/
example :
    proto3of3Good.toFailStopPayoffGame.payoff 0 GeometricProtocol.honestProfile = 4 ∧
      proto3of3Good.IsFailStopJointCoalitionProofUpTo 2 ∧
      proto3of3Good.toFailStopPayoffGame.IsCoalitionProofUpTo 2 GeometricProtocol.honestProfile ∧
      proto3of3Good.toFailStopPayoffGame.toCostGame.IsPureNash GeometricProtocol.honestProfile := by
  have hp : (1 / 4 : ℝ) ≤ testPrefs.criticalStoppingProb := by
    norm_num [testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hjoint : proto3of3Good.IsFailStopJointCoalitionProofUpTo 2 :=
    GeometricProtocol.ofShamir_honestProfile_isJointCoalitionProofUpTo testPrefs shamirParams3of3
      3 0 (by decide) (1 / 4) (by norm_num) (by norm_num) hp
  have hcoal :
      proto3of3Good.toFailStopPayoffGame.IsCoalitionProofUpTo 2 GeometricProtocol.honestProfile :=
    hjoint.toFailStopPayoffGame (by decide)
  refine ⟨?_, hjoint, hcoal,
    (PayoffGame.isPureNash_toCostGame_iff _).mpr (hcoal.isPureNash (by decide))⟩
  simp [proto3of3Good, testPrefs]

/-- **Concrete `2`-party coalition share-pooling deviation**: in `3`-out-of-`3` Shamir sharing, when
coalition `{0, 1}` pools its shares and withholds together in round `0` (`fun _ _ _ => false`)
while honest party `2` broadcasts, `{0, 1}` learns exclusively when round `0` is genuine:
- in `proto3of3TooFast` (`p = 1 / 2 > 2 / 5`), member `0` achieves `coalitionPayoff = 5 > 4`,
  refuting `IsFailStopJointCoalitionProofUpTo 2`;
- in `proto3of3Good` (`p = 1 / 4 ≤ 2 / 5`), member `0` obtains at most `4`. -/
example :
    let C : Finset (Fin 3) := {0, 1}
    let τC : GeometricProtocol.FailStopCoalitionStrategy (Share := fun _ : Fin 3 => ZMod 5) C :=
      fun _ _ _ => false
    proto3of3TooFast.coalitionPayoff C τC 0 = 5 ∧
      4 < proto3of3TooFast.coalitionPayoff C τC 0 ∧
      ¬ proto3of3TooFast.IsFailStopJointCoalitionProofUpTo 2 ∧
      proto3of3Good.coalitionPayoff C τC 0 ≤ 4 := by
  intro C τC
  have hC_univ : C ≠ Finset.univ := by decide
  have hOutFast : ¬ proto3of3TooFast.scheme.access.authorized (Finset.univ \ C) := by
    simp only [proto3of3TooFast, GeometricProtocol.ofShamir_scheme,
      shamirUniformAccessScheme_access, shamirAccessStructure, shamirParams3of3,
      AccessStructure.threshold_authorized_iff]
    decide
  have hpayFast : proto3of3TooFast.coalitionPayoff C τC 0 = 5 := by
    rw [proto3of3TooFast.coalitionPayoff_const_false hC_univ hOutFast (by decide)]
    norm_num [proto3of3TooFast, testPrefs]
  have hnotJoint : ¬ proto3of3TooFast.IsFailStopJointCoalitionProofUpTo 2 := by
    have hthresh : proto3of3TooFast.scheme.access = AccessStructure.threshold (Fin 3) 3 := by
      simp [proto3of3TooFast, shamirAccessStructure, shamirParams3of3]
    rw [proto3of3TooFast.honestProfile_isJointCoalitionProofUpTo_iff (by decide) hthresh]
    norm_num [proto3of3TooFast, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hpGood : (1 / 4 : ℝ) ≤ testPrefs.criticalStoppingProb := by
    norm_num [testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hjointGood : proto3of3Good.IsFailStopJointCoalitionProofUpTo 2 :=
    GeometricProtocol.ofShamir_honestProfile_isJointCoalitionProofUpTo testPrefs shamirParams3of3
      3 0 (by decide) (1 / 4) (by norm_num) (by norm_num) hpGood
  have hpayGood : proto3of3Good.coalitionPayoff C τC 0 ≤ 4 := by
    simpa [proto3of3Good, testPrefs] using hjointGood C (by decide) τC 0 (by decide)
  refine ⟨hpayFast, by linarith, hnotJoint, hpayGood⟩

/-- Share-inspecting fail-stop deviation in `proto3of3Good`: player `0` inspects its `ZMod 5` share
in round `0` and withholds iff that share is `0` (`fun r sh => decide (r ≠ 0 ∨ sh ≠ 0)`). Because
Shamir shares hit `0` with positive probability in round `0`, player `0`'s infinite-horizon
expected utility is strictly less than `4`. -/
example :
    let σ₀ : GeometricProtocol.FailStopStrategy (Share := fun _ : Fin 3 => ZMod 5) 0 :=
      fun r sh => decide (r ≠ 0 ∨ sh ≠ 0)
    proto3of3Good.toFailStopPayoffGame.payoff 0
        (Function.update GeometricProtocol.honestProfile 0 σ₀) < 4 := by
  intro σ₀
  have hp : proto3of3Good.stopProb < proto3of3Good.prefs.criticalStoppingProb := by
    norm_num [proto3of3Good, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hunauth : ¬ proto3of3Good.scheme.access.authorized ({0} : Finset (Fin 3)) := by
    simp [proto3of3Good, Shamir.authorized, shamirParams3of3]
  have hwithhold :
      0 < 1 - proto3of3Good.roundContinueProb
          (Function.update GeometricProtocol.honestProfile 0 σ₀) 0 := by
    set σ := Function.update GeometricProtocol.honestProfile 0 σ₀
    set d := proto3of3Good.roundBroadcastDist σ 0 proto3of3Good.dummy
    let b₀ : Fin 3 → Bool := Function.update (fun _ => true) 0 false
    have hb_ne : b₀ ≠ (fun _ => true) :=
      fun h => Bool.false_ne_true (by simpa [b₀] using congrFun h 0)
    have hpos_b₀ : 0 < (d b₀).toReal := by
      have hne0 : d b₀ ≠ 0 := by
        dsimp only [d]
        rw [GeometricProtocol.roundBroadcastDist_eq_map, ne_eq, PMF.apply_eq_zero_iff,
          PMF.mem_support_map_iff, not_not]
        refine ⟨0, ?_, ?_⟩
        · simp [proto3of3Good, uniformOfFintype]
        · funext j
          fin_cases j
          · simp [σ, σ₀, proto3of3Good, shamirUniformAccessScheme, shamirAccessSchemeOf, b₀]
          · simp [σ, b₀]
          · simp [σ, b₀]
      exact ENNReal.toReal_pos hne0 (PMF.apply_ne_top d b₀)
    have hsum := sum_toReal d
    have htwo :
        (d (fun _ => true)).toReal + (d b₀).toReal ≤ ∑ b : Fin 3 → Bool, (d b).toReal := by
      rw [← Finset.sum_pair (f := fun b => (d b).toReal) hb_ne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => ENNReal.toReal_nonneg
    have hcont : proto3of3Good.roundContinueProb σ 0 = (d (fun _ => true)).toReal :=
      proto3of3Good.roundContinueProb_eq σ 0
    linarith
  have hlt := proto3of3Good.payoff_lt_uAll_of_withholdProb_pos hp hunauth ⟨0, hwithhold⟩
  simpa [proto3of3Good, testPrefs] using hlt

/-- Above threshold (`p = 1 / 2 > 2 / 5`), `honestProfile` is NOT a pure Nash equilibrium of the
`(3, 3)` Shamir fail-stop geometric-stopping game `proto3of3TooFast`. -/
example : ¬ proto3of3TooFast.toFailStopPayoffGame.IsPureNash GeometricProtocol.honestProfile := by
  have hall : proto3of3TooFast.scheme.access = AccessStructure.all (Fin 3) := by
    simp [proto3of3TooFast, shamirAccessStructure, shamirParams3of3,
      AccessStructure.all_eq_threshold]
  rw [proto3of3TooFast.honestProfile_isPureNash_iff hall (by decide)]
  norm_num [proto3of3TooFast, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]

/-- In the `(2, 3)` Shamir geometric-stopping protocol `proto2of3Good` (`p = 1 / 3 ≤ 2 / 5`),
`honestProfile` is fail-stop `1`-resilient against joint share-pooling coalitions
(`IsFailStopJointCoalitionProofUpTo 1`) and therefore `1`-coalitionally resilient
(`IsCoalitionProofUpTo 1`) and a pure Nash equilibrium. -/
example :
    proto2of3Good.IsFailStopJointCoalitionProofUpTo 1 ∧
      proto2of3Good.toFailStopPayoffGame.IsCoalitionProofUpTo 1 GeometricProtocol.honestProfile ∧
      proto2of3Good.toFailStopPayoffGame.IsPureNash GeometricProtocol.honestProfile := by
  have hp : (1 / 3 : ℝ) ≤ testPrefs.criticalStoppingProb := by
    norm_num [testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hjoint : proto2of3Good.IsFailStopJointCoalitionProofUpTo 1 :=
    GeometricProtocol.ofShamir_honestProfile_isJointCoalitionProofUpTo testPrefs shamirParams2of3
      4 1 (by decide) (1 / 3) (by norm_num) (by norm_num) hp
  have hcoal :
      proto2of3Good.toFailStopPayoffGame.IsCoalitionProofUpTo 1 GeometricProtocol.honestProfile :=
    hjoint.toFailStopPayoffGame (by decide)
  exact ⟨hjoint, hcoal, hcoal.isPureNash (by decide)⟩

/-- Non-trivial `t < n` binding-regime witness (`(3, 4)` Shamir over `ZMod 5`, where
`4 < 2 * 3 - 1 = 5`): verifies `genuine ≠ dummy`, the `AccessScheme.correct` reconstruction bridge
on `proto3of4Good`, fail-stop `2`-resilience at `p = 1 / 4 ≤ 2 / 5`, and failure of
`IsFailStopJointCoalitionProofUpTo 2` (with coalition `{0, 1}` achieving `5 > 4`) at
`p = 1 / 2 > 2 / 5`. -/
example (kGen kDum : Shamir.Randomness shamirParams3of4) :
    let b : Fin 4 → Bool := ![true, true, true, false]
    let S := insert (3 : Fin 4) (ReconstructionGame.broadcastSet b)
    proto3of4Good.genuine ≠ proto3of4Good.dummy ∧
      proto3of4Good.scheme.reconstruct S (proto3of4Good.scheme.view S kGen 3) = 3 ∧
      proto3of4Good.scheme.reconstruct S (proto3of4Good.scheme.view S kDum 0) = 0 ∧
      proto3of4Good.IsFailStopJointCoalitionProofUpTo 2 ∧
      ¬ proto3of4TooFast.IsFailStopJointCoalitionProofUpTo 2 ∧
      proto3of4TooFast.coalitionPayoff ({0, 1} : Finset (Fin 4)) (fun _ _ _ => false) 0 = 5 := by
  intro b S
  have hB : ReconstructionGame.broadcastSet b = {0, 1, 2} := by
    ext j
    simp only [ReconstructionGame.mem_broadcastSet_iff, b]
    fin_cases j <;> decide
  have hm : (3 : Fin 4) ∈ proto3of4Good.learnedFromVec b := by
    rw [GeometricProtocol.mem_learnedFromVec_iff, hB]
    simp only [proto3of4Good, GeometricProtocol.ofShamir_scheme, shamirUniformAccessScheme_access,
      shamirAccessStructure, shamirParams3of4, AccessStructure.threshold_authorized_iff]
    decide
  obtain ⟨hgen, hdum, _⟩ := proto3of4Good.reconstruct_eq_of_mem_learnedFromVec hm kGen kDum
  rw [proto3of4Good, GeometricProtocol.ofShamir_genuine] at hgen
  rw [proto3of4Good, GeometricProtocol.ofShamir_dummy] at hdum
  have hpGood : (1 / 4 : ℝ) ≤ testPrefs.criticalStoppingProb := by
    norm_num [testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hjointGood : proto3of4Good.IsFailStopJointCoalitionProofUpTo 2 :=
    GeometricProtocol.ofShamir_honestProfile_isJointCoalitionProofUpTo testPrefs shamirParams3of4
      3 0 (by decide) (1 / 4) (by norm_num) (by norm_num) hpGood
  have hnotJointFast : ¬ proto3of4TooFast.IsFailStopJointCoalitionProofUpTo 2 := by
    have hthresh : proto3of4TooFast.scheme.access = AccessStructure.threshold (Fin 4) 3 := by
      simp [proto3of4TooFast, shamirAccessStructure, shamirParams3of4]
    rw [proto3of4TooFast.honestProfile_isJointCoalitionProofUpTo_iff (by decide) hthresh]
    norm_num [proto3of4TooFast, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hOutFast :
      ¬ proto3of4TooFast.scheme.access.authorized (Finset.univ \ ({0, 1} : Finset (Fin 4))) := by
    simp only [proto3of4TooFast, GeometricProtocol.ofShamir_scheme,
      shamirUniformAccessScheme_access, shamirAccessStructure, shamirParams3of4,
      AccessStructure.threshold_authorized_iff]
    decide
  have hpayFast :
      proto3of4TooFast.coalitionPayoff ({0, 1} : Finset (Fin 4)) (fun _ _ _ => false) 0 = 5 := by
    rw [proto3of4TooFast.coalitionPayoff_const_false (by decide) hOutFast (by decide)]
    norm_num [proto3of4TooFast, testPrefs]
  exact ⟨proto3of4Good.genuine_ne_dummy, hgen, hdum, hjointGood, hnotJointFast, hpayFast⟩

/-- Pooled-coalition reconstruction bridge witness on `proto3of4Good` (`(3, 4)` Shamir over
`ZMod 5`): when coalition `C = {0, 1}` withholds while honest party `2` broadcasts
(`b = ![false, false, true, false]`), member `0` does not learn individually
(`0 ∉ learnedFromVec b`), yet pooling `C` with `{2}` yields `S = {0, 1, 2}` and exercises
`reconstruct_eq_of_mem_learnedFromCoalition` to reconstruct genuine `3`, dummy `0`, and `3 ≠ 0`.
-/
example (kGen kDum : Shamir.Randomness shamirParams3of4) :
    let C : Finset (Fin 4) := {0, 1}
    let b : Fin 4 → Bool := ![false, false, true, false]
    let S := C ∪ ReconstructionGame.broadcastSet b
    (0 : Fin 4) ∉ proto3of4Good.learnedFromVec b ∧
      (0 : Fin 4) ∈ proto3of4Good.learnedFromCoalition C b ∧
      proto3of4Good.scheme.reconstruct S (proto3of4Good.scheme.view S kGen 3) = 3 ∧
      proto3of4Good.scheme.reconstruct S (proto3of4Good.scheme.view S kDum 0) = 0 ∧
      proto3of4Good.scheme.reconstruct S (proto3of4Good.scheme.view S kGen 3) ≠
        proto3of4Good.scheme.reconstruct S (proto3of4Good.scheme.view S kDum 0) := by
  intro C b S
  have hB : ReconstructionGame.broadcastSet b = {2} := by
    ext j
    simp only [ReconstructionGame.mem_broadcastSet_iff, b]
    fin_cases j <;> decide
  have hnotVec : (0 : Fin 4) ∉ proto3of4Good.learnedFromVec b := by
    rw [GeometricProtocol.mem_learnedFromVec_iff, hB]
    simp only [proto3of4Good, GeometricProtocol.ofShamir_scheme, shamirUniformAccessScheme_access,
      shamirAccessStructure, shamirParams3of4, AccessStructure.threshold_authorized_iff]
    decide
  have hmemCoal : (0 : Fin 4) ∈ proto3of4Good.learnedFromCoalition C b := by
    rw [GeometricProtocol.mem_learnedFromCoalition_iff, ite_eq_left (by decide : (0 : Fin 4) ∈ C),
      hB]
    simp only [C, proto3of4Good, GeometricProtocol.ofShamir_scheme,
      shamirUniformAccessScheme_access, shamirAccessStructure, shamirParams3of4,
      AccessStructure.threshold_authorized_iff]
    decide
  obtain ⟨hgen, hdum, hne⟩ :=
    proto3of4Good.reconstruct_eq_of_mem_learnedFromCoalition hmemCoal kGen kDum
  rw [ite_eq_left (by decide : (0 : Fin 4) ∈ C)] at hgen hdum hne
  have hG : proto3of4Good.genuine = 3 := GeometricProtocol.ofShamir_genuine ..
  have hD : proto3of4Good.dummy = 0 := GeometricProtocol.ofShamir_dummy ..
  rw [hG] at hgen hne
  rw [hD] at hdum hne
  exact ⟨hnotVec, hmemCoal, hgen, hdum, hne⟩

/-! ### 5. Forged-share separation witness (`ZMod 3 × Bool`) -/

/-- Share types for the `2`-out-of-`2` separation scheme over `ZMod 3`: party `0` receives a key
pair `(k, b) : ZMod 3 × Bool`, while party `1` receives `k + s` (when `b = false`) or `k + 2 * s`
(when `b = true`). -/
@[expose] def forgedShareType : Fin 2 → Type
  | 0 => ZMod 3 × Bool
  | 1 => ZMod 3

/-- Sharing algorithm for the `ZMod 3 × Bool` separation scheme. -/
@[expose] def forgedShare (kb : ZMod 3 × Bool) (s : ZMod 3) : (i : Fin 2) → forgedShareType i
  | 0 => kb
  | 1 => if kb.2 then kb.1 + 2 * s else kb.1 + s

/-- Reconstruction algorithm for the `ZMod 3 × Bool` separation scheme. -/
@[expose] def forgedReconstruct (S : Finset (Fin 2)) (v : (i : S) → forgedShareType i.val) :
    ZMod 3 :=
  if h : (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then
    let kb : ZMod 3 × Bool := v ⟨0, h.1⟩
    let y : ZMod 3 := v ⟨1, h.2⟩
    if kb.2 then 2 * (y - kb.1) else y - kb.1
  else
    0

private theorem forgedShare_correct (kb : ZMod 3 × Bool) (s : ZMod 3) (S : Finset (Fin 2))
    (hS : (AccessStructure.all (Fin 2)).authorized S) :
    forgedReconstruct S (fun i => forgedShare kb s i.val) = s := by
  have hmem : (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S := by
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS
    subst huniv
    exact ⟨Finset.mem_univ 0, Finset.mem_univ 1⟩
  rcases kb with ⟨k, b⟩
  simp only [forgedReconstruct, hmem, forgedShare]
  cases b
  · simp
  · simp only [↓reduceIte, add_sub_cancel_left]
    decide +revert

private theorem forgedShare_view_indist (P : PMF (ZMod 3 × Bool))
    (hP : P ∈ SourceClass.singleton (uniformOfFintype (ZMod 3 × Bool)))
    (S : Finset (Fin 2)) (hS : ¬ (AccessStructure.all (Fin 2)).authorized S)
    (s₀ s₁ : ZMod 3) :
    AccessStructure.viewDistOf P forgedShare S s₀ =
      AccessStructure.viewDistOf P forgedShare S s₁ := by
  rcases Set.mem_singleton_iff.mp hP with rfl
  by_cases h1 : (1 : Fin 2) ∈ S
  · have h0 : (0 : Fin 2) ∉ S := fun h0 => hS fun j => by
      fin_cases j
      · exact h0
      · exact h1
    let e : (ZMod 3 × Bool) ≃ (ZMod 3 × Bool) :=
      { toFun := fun kb => (if kb.2 then kb.1 + 2 * (s₀ - s₁) else kb.1 + (s₀ - s₁), kb.2)
        invFun := fun kb => (if kb.2 then kb.1 - 2 * (s₀ - s₁) else kb.1 - (s₀ - s₁), kb.2)
        left_inv := fun ⟨k, b⟩ => by cases b <;> simp
        right_inv := fun ⟨k, b⟩ => by cases b <;> simp }
    have hcomp :
        (fun kb (i : S) => forgedShare kb s₀ i.val) =
          (fun kb (i : S) => forgedShare kb s₁ i.val) ∘ e := by
      funext ⟨k, b⟩ ⟨j, hj⟩
      have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj_cases with rfl | rfl
      · exact absurd hj h0
      · cases b
        · simp only [Function.comp_apply, e, Equiv.coe_fn_mk, forgedShare, Bool.false_eq_true,
            ↓reduceIte]
          change k + s₀ = k + (s₀ - s₁) + s₁
          ring
        · simp only [Function.comp_apply, e, Equiv.coe_fn_mk, forgedShare, ↓reduceIte]
          change k + 2 * s₀ = k + 2 * (s₀ - s₁) + 2 * s₁
          ring
    rw [AccessStructure.viewDistOf, AccessStructure.viewDistOf, hcomp, ← PMF.map_comp,
      uniformOfFintype_map_equiv e]
  · simp only [AccessStructure.viewDistOf]
    congr 1
    funext kb
    funext ⟨j, hj⟩
    fin_cases j
    · rfl
    · exact absurd hj h1

/-- Perfectly correct, perfectly private `2`-out-of-`2` `AccessScheme` over `ZMod 3` with
malleable unauthenticated shares. -/
noncomputable def forgedAccessScheme :
    AccessScheme (ZMod 3) (ZMod 3 × Bool) (Fin 2) forgedShareType where
  access := AccessStructure.all (Fin 2)
  sources := SourceClass.singleton (uniformOfFintype (ZMod 3 × Bool))
  share := forgedShare
  reconstruct := forgedReconstruct
  correct := forgedShare_correct
  view_indist := forgedShare_view_indist

/-- `GeometricProtocol` instantiated on `forgedAccessScheme` with `genuine = 1`, `dummy = 0`, and
`stopProb = 1 / 4 < criticalStoppingProb = 2 / 5`. -/
noncomputable def forgedProto :
    GeometricProtocol (Fin 2) (ZMod 3) (ZMod 3 × Bool) forgedShareType where
  prefs := testPrefs
  scheme := forgedAccessScheme
  source := uniformOfFintype (ZMod 3 × Bool)
  source_mem := Set.mem_singleton_self _
  genuine := 1
  dummy := 0
  genuine_ne_dummy := by decide
  stopProb := 1 / 4
  stopProb_pos := by norm_num
  stopProb_lt_one := by norm_num
  univ_authorized := fun _ => Finset.mem_univ _

/-- **Kernel-checked forged-share separation witness**: although `forgedProto` satisfies fail-stop
`1`-resilience (`IsFailStopJointCoalitionProofUpTo 1`) at `p = 1 / 4 < 2 / 5`, if party `0`
broadcasts the in-support forged share `(k, !b)` every round:
- in every dummy round (`s = 0`), the forged transcript equals the honest sharing under `(k, !b)`,
  has the exact same joint distribution as an honest dummy round (so party `1` never detects
  cheating or aborts), and reconstructs to `0 = dummy`;
- in the genuine round (`s = 1`), party `0` reconstructs `1 = genuine` from its true share while
  party `1` reconstructs `2 ≠ 1` from the forged share (matching an honest sharing of `2`),
  giving party `0` exclusive payoff `U⁺ = 10 > 4 = U` despite `p < criticalStoppingProb`. -/
example :
    let forgeView (kb : ZMod 3 × Bool) (s : ZMod 3) :
        (i : (Finset.univ : Finset (Fin 2))) → forgedShareType i.val :=
      fun i => match i.val with
        | 0 => (kb.1, !kb.2)
        | 1 => forgedShare kb s 1
    forgedProto.IsFailStopJointCoalitionProofUpTo 1 ∧
      (∀ kb, forgeView kb 0 = forgedAccessScheme.view Finset.univ (kb.1, !kb.2) 0 ∧
        forgedAccessScheme.reconstruct Finset.univ (forgeView kb 0) = 0) ∧
      forgedProto.source.map (fun kb => forgeView kb 0) =
        forgedAccessScheme.viewDist forgedProto.source Finset.univ 0 ∧
      (∀ kb,
        forgedAccessScheme.reconstruct Finset.univ
            (forgedAccessScheme.view Finset.univ kb 1) = 1 ∧
          forgeView kb 1 = forgedAccessScheme.view Finset.univ (kb.1, !kb.2) 2 ∧
          forgedAccessScheme.reconstruct Finset.univ (forgeView kb 1) = 2 ∧
          forgedAccessScheme.reconstruct Finset.univ (forgeView kb 1) ≠ 1) ∧
      forgedProto.toFailStopPayoffGame.payoff 0 GeometricProtocol.honestProfile <
        testPrefs.outcomeUtility ({0} : Finset (Fin 2)) 0 := by
  intro forgeView
  have hp : forgedProto.stopProb ≤ forgedProto.prefs.criticalStoppingProb := by
    norm_num [forgedProto, testPrefs, SecretSharingPrefs.criticalStoppingProb_eq]
  have hacc : forgedProto.scheme.access = AccessStructure.threshold (Fin 2) 2 := by
    simpa [forgedProto, forgedAccessScheme] using AccessStructure.all_eq_threshold (Party := Fin 2)
  have hfs : forgedProto.IsFailStopJointCoalitionProofUpTo 1 :=
    forgedProto.honestProfile_isJointCoalitionProofUpTo (t := 2) hacc hp
  have hdum_eq (kb : ZMod 3 × Bool) :
      forgeView kb 0 = forgedAccessScheme.view Finset.univ (kb.1, !kb.2) 0 := by
    funext ⟨j, _⟩
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl <;> rcases kb with ⟨k, b⟩ <;> cases b <;>
      simp only [forgeView, forgedAccessScheme, AccessScheme.view, forgedShare,
        Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero] <;>
      rfl
  have hgen_eq (kb : ZMod 3 × Bool) :
      forgeView kb 1 = forgedAccessScheme.view Finset.univ (kb.1, !kb.2) 2 := by
    funext ⟨j, _⟩
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rfl
    · rcases kb with ⟨k, b⟩
      cases b
      · change k + 1 = k + 2 * 2
        exact congrArg (k + ·) (by decide)
      · change k + 2 * 1 = k + 2
        exact congrArg (k + ·) (by decide)
  let eFlip : (ZMod 3 × Bool) ≃ (ZMod 3 × Bool) :=
    { toFun := fun kb => (kb.1, !kb.2)
      invFun := fun kb => (kb.1, !kb.2)
      left_inv := fun ⟨k, b⟩ => by simp
      right_inv := fun ⟨k, b⟩ => by simp }
  have hdist :
      forgedProto.source.map (fun kb => forgeView kb 0) =
        forgedAccessScheme.viewDist forgedProto.source Finset.univ 0 := by
    rw [show (fun kb => forgeView kb 0) =
        (fun kb => forgedAccessScheme.view Finset.univ kb 0) ∘ eFlip from funext hdum_eq,
      ← PMF.map_comp, forgedProto, uniformOfFintype_map_equiv eFlip]
    rfl
  refine ⟨hfs, fun kb => ⟨hdum_eq kb, ?_⟩, hdist, fun kb => ⟨?_, hgen_eq kb, ?_, ?_⟩, ?_⟩
  · rw [hdum_eq kb]
    exact forgedAccessScheme.reconstruct_view_eq_secret (kb.1, !kb.2) 0 fun _ => Finset.mem_univ _
  · exact forgedAccessScheme.reconstruct_view_eq_secret kb 1 fun _ => Finset.mem_univ _
  · rw [hgen_eq kb]
    exact forgedAccessScheme.reconstruct_view_eq_secret (kb.1, !kb.2) 2 fun _ => Finset.mem_univ _
  · rw [hgen_eq kb,
      forgedAccessScheme.reconstruct_view_eq_secret (kb.1, !kb.2) 2 fun _ => Finset.mem_univ _]
    decide
  · rw [forgedProto.payoff_honestProfile 0,
      SecretSharingPrefs.outcomeUtility_of_mem_of_ne_univ _ (by decide) (by decide)]
    norm_num [forgedProto, testPrefs]

end CslibFrontierTests.GameTheory.RationalSecretSharing
