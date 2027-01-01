/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.StateTransition.EpochAmortized
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Epoch-Bounded Randomized Amortization Tests

Non-vacuous behavioral tests for `Cslib.DataStructure.EpochModel` and
`Cslib.DataStructure.epochAmortizedSequence_fromFresh`:
1. A `seedSlack = 4` dictionary model (`Seed := Fin 64`, `epochCap := 4`, `bad := {0}`,
   `4 * (1 / 64) * 8 = 1 / 2 ≤ 1`) exercising `reactiveMass_mul_two_cap_le`, proactive rebuilds
   at `L = 4`, randomized seed-preserving queries, and mixed `query`/`update` sequences of length
   `12` crossing more than two full epochs.
2. An all-reactive (`fastSet = ∅`) handover producing a zero-mass phantom piece at `L = 1 < 2`,
   followed by a randomized seed-preserving query and a second update step.
3. A boundary `epochCap = 0` sequence with nonzero operation cost `T x = 1` (`F = 1`, `R = 0`).
-/

@[expose] public section

namespace CslibFrontierTests.DataStructure.EpochAmortized

open Cslib.DataStructure
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal

/-! ## 1. `seedSlack = 4` dictionary over more than two full epochs -/

/-- Dictionary operations: randomized seed-preserving `query` and epoch-advancing `update`. -/
inductive DictOp where
  | query
  | update

/-- Concrete machine configuration `(seed, coin, version, age)`. -/
structure DictMachine where
  /-- Seed value in `Fin 64`. -/
  seed : Fin 64
  /-- Auxiliary coin tag flipped by queries. -/
  coin : Bool
  /-- Abstract state version. -/
  version : ℕ
  /-- Current epoch age. -/
  age : ℕ
  deriving DecidableEq

/-- Dictionary epoch model with `seedSlack = 4` and `epochCap = 4`. -/
noncomputable def dictModel : EpochModel ℕ DictMachine (Fin 64) ℕ where
  seedOf x := x.seed
  seedLaw := uniformOfFintype (Fin 64)
  seedSlack := 4
  epochCap := 4
  epochLen := id
  pieceInv ep st x := x.version = st ∧ x.age = ep

/-- Randomized seed-preserving query kernel flipping an auxiliary `Bool` tag uniformly. -/
noncomputable def dictQueryKernel (x : DictMachine) : PMF DictMachine :=
  (uniformOfFintype Bool).map fun b => ⟨x.seed, b, x.version, x.age⟩

/-- Update kernel at abstract post-state `st + 1`: fast seed-preserving advance for non-zero
seeds below `epochCap = 4`, and uniform re-seeding otherwise. -/
noncomputable def dictUpdateKernel (st : ℕ) (x : DictMachine) : PMF DictMachine :=
  if x.age < 4 ∧ x.seed ≠ 0 then
    PMF.pure ⟨x.seed, x.coin, st + 1, x.age + 1⟩
  else
    (uniformOfFintype (Fin 64)).map fun s' => ⟨s', false, st + 1, 0⟩

/-- Per-configuration cost of a dictionary update: `1` on the fast path, `5` on reactive
re-seeding, and `9` on a proactive rebuild at `age = 4`. -/
noncomputable def dictUpdateCost (x : DictMachine) : ℝ≥0∞ :=
  if x.age < 4 then (if x.seed = 0 then 5 else 1) else 9

/-- Exact step-by-step execution relation for dictionary operations. -/
inductive DictExec :
    List DictOp → ℕ → PMF DictMachine → PMF DictMachine → ℝ≥0∞ → ℝ≥0∞ → Prop where
  | nil (st : ℕ) (ν : PMF DictMachine) : DictExec [] st ν ν 0 0
  | query (os : List DictOp) (st : ℕ) (ν νf : PMF DictMachine) (Tr Cr : ℝ≥0∞) :
      DictExec os st (ν.bind dictQueryKernel) νf Tr Cr →
      DictExec (.query :: os) st ν νf ((∑' x, ν x * 1) + Tr) (1 + Cr)
  | update (os : List DictOp) (st : ℕ) (ν νf : PMF DictMachine) (Tr Cr : ℝ≥0∞) :
      DictExec os (st + 1) (ν.bind (dictUpdateKernel st)) νf Tr Cr →
      DictExec (.update :: os) st ν νf
        ((∑' x, ν x * dictUpdateCost x) + Tr) (epochUpdateCharge 1 1 + Cr)

private theorem uniform64_seedBounded_map (st ep : ℕ) :
    dictModel.SeedBounded
      ((uniformOfFintype (Fin 64)).map fun s => ⟨s, false, st, ep⟩) := by
  intro θ
  have hmap : ((uniformOfFintype (Fin 64)).map fun s => ⟨s, false, st, ep⟩).map
      dictModel.seedOf = uniformOfFintype (Fin 64) := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  rw [hmap]
  change uniformOfFintype (Fin 64) θ ≤ 4 * uniformOfFintype (Fin 64) θ
  calc
    uniformOfFintype (Fin 64) θ = 1 * uniformOfFintype (Fin 64) θ := (one_mul _).symm
    _ ≤ 4 * uniformOfFintype (Fin 64) θ := mul_le_mul_left (by norm_num) _

private theorem dict_bad_prob_le :
    dictModel.seedSlack * dictModel.seedLaw.toOuterMeasure ({0} : Set (Fin 64)) *
      ((2 * dictModel.epochCap : ℕ) : ℝ≥0∞) ≤ 1 := by
  have hmeas : dictModel.seedLaw.toOuterMeasure ({0} : Set (Fin 64)) = (64 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single (0 : Fin 64)]
    · simp only [Set.indicator_of_mem (Set.mem_singleton_self (0 : Fin 64)), dictModel,
        uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
    · intro θ hθ
      simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hθ)]
  rw [hmeas]
  change (4 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ * ((8 : ℕ) : ℝ≥0∞) ≤ 1
  calc
    (4 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ * ((8 : ℕ) : ℝ≥0∞) = (4 * 8 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ := by
      rw [Nat.cast_ofNat]
      ring
    _ ≤ 1 := by
      rw [ENNReal.mul_inv_le_iff (by norm_num) (by norm_num)]
      norm_num

private theorem dict_fast_step {st : ℕ} (P : dictModel.EpochPiece st)
    (hlt : dictModel.epochLen P.epoch < dictModel.epochCap) :
    P.FastReactiveStep (st + 1) (dictUpdateKernel st) dictUpdateCost 1 1 := by
  refine ⟨{x | x.seed ≠ 0}, P.epoch + 1, rfl, fun x hx hfx y hy => ?_,
    fun x hx hfx => ?_, ?_, ?_⟩
  · have hage : x.age = P.epoch := (P.supp_inv x hx).2
    have hlt4 : x.age < 4 := hage ▸ hlt
    have hne0 : x.seed ≠ 0 := hfx
    have hker : dictUpdateKernel st x = PMF.pure ⟨x.seed, x.coin, st + 1, x.age + 1⟩ := by
      dsimp only [dictUpdateKernel]
      split_ifs with hc
      · rfl
      · exact absurd ⟨hlt4, hne0⟩ hc
    rw [hker, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl, congrArg (· + 1) hage⟩
  · have heq0 : x.seed = 0 := not_not.mp hfx
    have hker : dictUpdateKernel st x =
        (uniformOfFintype (Fin 64)).map fun s' => ⟨s', false, st + 1, 0⟩ := by
      simp only [dictUpdateKernel, heq0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    refine ⟨0, rfl, hker.symm ▸ uniform64_seedBounded_map (st + 1) 0, fun y hy => ?_⟩
    rw [hker, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  · calc
      (∑' x, P.mass x * dictUpdateCost x)
          = ∑' x, (P.mass x * 1 + Set.indicator {x | x.seed ≠ 0}ᶜ P.mass x * (4 * 1)) := by
        refine tsum_congr fun x => ?_
        by_cases hx : P.mass x = 0
        · simp only [hx, zero_mul, Set.indicator_apply, ite_self, add_zero]
        · have hage : x.age = P.epoch := (P.supp_inv x hx).2
          have hlt4 : x.age < 4 := hage ▸ hlt
          by_cases h0 : x.seed = 0
          · have hmem : x ∈ ({x | x.seed ≠ 0} : Set DictMachine)ᶜ := by simp [h0]
            simp only [dictUpdateCost, hlt4, h0, ↓reduceIte, Set.indicator_of_mem hmem]
            ring
          · have hnmem : x ∉ ({x | x.seed ≠ 0} : Set DictMachine)ᶜ := by simp [h0]
            simp only [dictUpdateCost, hlt4, h0, ↓reduceIte, Set.indicator_of_notMem hnmem,
              zero_mul, add_zero]
      _ = P.totalMass * 1 +
          (∑' x, Set.indicator {x | x.seed ≠ 0}ᶜ P.mass x) * ((dictModel.epochCap : ℝ≥0∞) * 1) := by
        rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
        rfl
      _ ≤ (P.totalMass + P.phantom) * 1 +
          (∑' x, Set.indicator {x | x.seed ≠ 0}ᶜ P.mass x) * ((dictModel.epochCap : ℝ≥0∞) * 1) :=
        add_le_add (mul_le_mul_left le_self_add 1) le_rfl
  · refine P.reactiveMass_mul_two_cap_le (bad := ({0} : Set (Fin 64))) ?_ dict_bad_prob_le
    intro x _ hfx
    exact Set.mem_singleton_iff.mpr (not_not.mp hfx)

private theorem dict_proactive_step {st : ℕ} (P : dictModel.EpochPiece st)
    (heq : dictModel.epochLen P.epoch = dictModel.epochCap) :
    P.ProactiveStep (st + 1) (dictUpdateKernel st) dictUpdateCost 1 1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hage : x.age = P.epoch := (P.supp_inv x hx).2
    have h4 : ¬x.age < 4 := by
      rw [hage]
      change P.epoch = 4 at heq
      omega
    have hker : dictUpdateKernel st x =
        (uniformOfFintype (Fin 64)).map fun s' => ⟨s', false, st + 1, 0⟩ := by
      simp only [dictUpdateKernel, h4, false_and, ↓reduceIte]
    refine ⟨0, rfl, hker.symm ▸ uniform64_seedBounded_map (st + 1) 0, fun y hy => ?_⟩
    rw [hker, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  · have hcost : ∀ x, P.mass x * dictUpdateCost x =
        P.mass x * (epochUpdateCharge 1 1 + (dictModel.epochCap : ℝ≥0∞) * 1) := fun x => by
      by_cases hx : P.mass x = 0
      · simp only [hx, zero_mul]
      · have hage : x.age = P.epoch := (P.supp_inv x hx).2
        have h4 : ¬x.age < 4 := by
          rw [hage]
          change P.epoch = 4 at heq
          omega
        simp only [dictUpdateCost, h4, ↓reduceIte, epochUpdateCharge, dictModel]
        ring
    simp_rw [hcost, ENNReal.tsum_mul_right]
    exact le_rfl

private theorem dict_advance : EpochAdvance dictModel (fun _ _ => True) 1 1 DictExec := by
  intro o os st ν E _
  cases o with
  | query =>
    have hpres : E.PreserveStep st dictQueryKernel := fun i x hx y hy => by
      have hinv := (E.pieces i).supp_inv x hx
      rw [dictQueryKernel, PMF.mem_support_map_iff] at hy
      obtain ⟨_, _, rfl⟩ := hy
      exact ⟨rfl, hinv⟩
    obtain ⟨E₁, _, hle⟩ := E.step_preserve_of_bound dictQueryKernel (fun _ => 1) 1 1 1 hpres
      (fun _ _ => le_rfl)
    exact ⟨st, dictQueryKernel, fun _ => 1, 1, E₁, trivial, hle,
      fun νf Tr Cr hr => DictExec.query os st ν νf Tr Cr hr⟩
  | update =>
    obtain ⟨E₁, hle⟩ := E.step_update (dictUpdateKernel st) dictUpdateCost 1 1
      (fun i _ hlt => dict_fast_step (E.pieces i) hlt)
      (fun i _ heq => dict_proactive_step (E.pieces i) heq)
    exact ⟨st + 1, dictUpdateKernel st, dictUpdateCost, epochUpdateCharge 1 1, E₁, trivial, hle,
      fun νf Tr Cr hr => DictExec.update os st ν νf Tr Cr hr⟩

/-- Mixed 12-operation sequence (`9` updates across `> 2` full epochs of cap `4`, plus `3`
randomized seed-preserving queries). -/
def dictOps12 : List DictOp :=
  [.update, .update, .query, .update, .update, .update,
   .query, .update, .update, .update, .query, .update]

/-- Concrete witness across `dictOps12` from a fresh uniform seed distribution: `DictExec` holds,
every reachable final configuration has a valid epoch invariant, and `T + Ef.potential 1 1 ≤ C`.
-/
theorem dict_mixed_two_plus_epochs :
    ∃ (stf : ℕ) (νf : PMF DictMachine) (T C : ℝ≥0∞)
      (Ef : dictModel.EpochEnsemble stf νf),
      DictExec dictOps12 0 ((uniformOfFintype (Fin 64)).map fun s => ⟨s, false, 0, 0⟩)
        νf T C ∧
      (∀ x ∈ νf.support, ∃ ep, dictModel.pieceInv ep stf x) ∧
      T + Ef.potential 1 1 ≤ C ∧
      (∃ x ∈ νf.support, x.version = stf) := by
  let ν₀ : PMF DictMachine :=
    (uniformOfFintype (Fin 64)).map fun s => ⟨s, false, 0, 0⟩
  have hinv₀ : ∀ x ∈ ν₀.support, dictModel.pieceInv 0 0 x := fun x hx => by
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact ⟨rfl, rfl⟩
  obtain ⟨stf, νf, T, C, Ef, hexec, _, hsupp, hle⟩ :=
    epochAmortizedSequence_fromFresh dictModel (fun _ _ => True) 1 1 DictExec
      DictExec.nil dict_advance dictOps12 0 ν₀ 0 rfl (uniform64_seedBounded_map 0 0) hinv₀ trivial
  obtain ⟨x, hx⟩ := νf.support_nonempty
  obtain ⟨ep, hep⟩ := hsupp x hx
  exact ⟨stf, νf, T, C, Ef, hexec, hsupp, hle, ⟨x, hx, hep.1⟩⟩

/-! ## 2. All-reactive handover (`fastSet = ∅`) followed by query and update -/

/-- Four-seed machine `(seed, coin, version, age)` for testing an all-reactive handover. -/
structure AllReactiveMachine where
  /-- Seed value in `Fin 4`. -/
  seed : Fin 4
  /-- Auxiliary coin tag flipped by queries. -/
  coin : Bool
  /-- Abstract state version. -/
  version : ℕ
  /-- Current epoch age. -/
  age : ℕ
  deriving DecidableEq

/-- Model with `Seed := Fin 4`, `seedSlack := 1`, `epochCap := 2` allowing `totalMass = 1`,
`phantom = 3`, and `fastSet = ∅`. -/
noncomputable def allReactiveModel : EpochModel ℕ AllReactiveMachine (Fin 4) ℕ where
  seedOf x := x.seed
  seedLaw := uniformOfFintype (Fin 4)
  seedSlack := 1
  epochCap := 2
  epochLen := id
  pieceInv ep st x := x.version = st ∧ x.age = ep

/-- Initial piece at `epoch = 0` with `totalMass = 1` and `phantom = 3` (`1 * (2 * 2) ≤ 1 + 3`). -/
noncomputable def allReactivePiece : allReactiveModel.EpochPiece 0 where
  mass := fun x => if x = ⟨0, false, 0, 0⟩ then 1 else 0
  phantom := 3
  epoch := 0
  len_le := Nat.zero_le _
  supp_inv := fun x hx => by
    have h0 : x = ⟨0, false, 0, 0⟩ := Classical.byContradiction fun hne => by
      apply hx
      simp only [hne, ↓reduceIte]
    subst h0
    exact ⟨rfl, rfl⟩
  seed_le := fun θ => by
    classical
    have hle1 : (∑' x : AllReactiveMachine, Set.indicator {x | θ = allReactiveModel.seedOf x}
        (fun x => if x = ⟨0, false, 0, 0⟩ then (1 : ℝ≥0∞) else 0) x) ≤ 1 := by
      calc
        (∑' x : AllReactiveMachine, Set.indicator {x | θ = allReactiveModel.seedOf x}
            (fun x => if x = ⟨0, false, 0, 0⟩ then (1 : ℝ≥0∞) else 0) x)
            ≤ ∑' x : AllReactiveMachine, if x = ⟨0, false, 0, 0⟩ then (1 : ℝ≥0∞) else 0 :=
          tsum_le_tsum fun x => Set.indicator_le_self _ _ x
        _ = 1 := by simp [tsum_ite_eq]
    have htot : (∑' x : AllReactiveMachine, if x = ⟨0, false, 0, 0⟩ then (1 : ℝ≥0∞) else 0) =
        1 := by simp [tsum_ite_eq]
    have hrhs : ((1 : ℝ≥0∞) + 3) * (allReactiveModel.seedSlack * allReactiveModel.seedLaw θ) =
        1 := by
      simp only [allReactiveModel, uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
        one_mul]
      norm_num
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [htot, hrhs]
    exact hle1

/-- Kernel that re-seeds every configuration uniformly at `(st + 1, 0)`. -/
noncomputable def allReactiveUpdateKernel (st : ℕ) (_ : AllReactiveMachine) :
    PMF AllReactiveMachine :=
  (uniformOfFintype (Fin 4)).map fun s' => ⟨s', false, st + 1, 0⟩

/-- Mixed update kernel for step 2: fast advance for nonzero seeds below `epochCap = 2`,
and uniform re-seeding on `seed = 0` or `age = 2`. -/
noncomputable def allReactiveNextKernel (st : ℕ) (x : AllReactiveMachine) :
    PMF AllReactiveMachine :=
  if x.age < 2 ∧ x.seed ≠ 0 then
    PMF.pure ⟨x.seed, x.coin, st + 1, x.age + 1⟩
  else
    (uniformOfFintype (Fin 4)).map fun s' => ⟨s', false, st + 1, 0⟩

/-- Cost for `allReactiveNextKernel`: `1` on fast path, `3` on reactive re-seed, `7` on
proactive rebuild (`epochUpdateCharge 1 1 + 2 * 1 = 7`). -/
noncomputable def allReactiveNextCost (x : AllReactiveMachine) : ℝ≥0∞ :=
  if x.age < 2 then (if x.seed = 0 then 3 else 1) else 7

/-- Randomized seed-preserving query kernel flipping the auxiliary `Bool` tag uniformly. -/
noncomputable def allReactiveQueryKernel (x : AllReactiveMachine) : PMF AllReactiveMachine :=
  (uniformOfFintype Bool).map fun b => ⟨x.seed, b, x.version, x.age⟩

private theorem uniform4_seedBounded_map (st ep : ℕ) :
    allReactiveModel.SeedBounded
      ((uniformOfFintype (Fin 4)).map fun s => ⟨s, false, st, ep⟩) := by
  intro θ
  have hmap : ((uniformOfFintype (Fin 4)).map fun s => ⟨s, false, st, ep⟩).map
      allReactiveModel.seedOf = uniformOfFintype (Fin 4) := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  rw [hmap]
  change uniformOfFintype (Fin 4) θ ≤ 1 * uniformOfFintype (Fin 4) θ
  rw [one_mul]

private theorem allReactive_reseed_uniform4 (st : ℕ) :
    ∃ ep_reh, allReactiveModel.epochLen ep_reh = 0 ∧
      allReactiveModel.SeedBounded
        ((uniformOfFintype (Fin 4)).map fun s' => ⟨s', false, st + 1, 0⟩) ∧
      ∀ y ∈ ((uniformOfFintype (Fin 4)).map fun s' => ⟨s', false, st + 1, 0⟩).support,
        allReactiveModel.pieceInv ep_reh (st + 1) y := by
  refine ⟨0, rfl, uniform4_seedBounded_map (st + 1) 0, fun y hy => ?_⟩
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact ⟨rfl, rfl⟩

private theorem allReactive_step1_fast :
    allReactivePiece.FastReactiveStep 1 (allReactiveUpdateKernel 0) (fun _ => 1 + 2) 1 1 := by
  refine ⟨∅, 1, by simp [allReactiveModel, allReactivePiece],
    fun _ _ hx => absurd hx (Set.notMem_empty _),
    fun _ _ _ => allReactive_reseed_uniform4 0, ?_, ?_⟩
  · have hind : (∑' x : AllReactiveMachine, Set.indicator (∅ : Set AllReactiveMachine)ᶜ
        allReactivePiece.mass x) = allReactivePiece.totalMass := by
      simp [EpochModel.EpochPiece.totalMass]
    rw [hind, ENNReal.tsum_mul_right]
    change allReactivePiece.totalMass * (1 + 2 : ℝ≥0∞) ≤
      (allReactivePiece.totalMass + allReactivePiece.phantom) * 1 +
        allReactivePiece.totalMass * ((2 : ℝ≥0∞) * 1)
    calc
      allReactivePiece.totalMass * (1 + 2 : ℝ≥0∞)
          = allReactivePiece.totalMass * 1 + allReactivePiece.totalMass * ((2 : ℝ≥0∞) * 1) := by
        ring
      _ ≤ (allReactivePiece.totalMass + allReactivePiece.phantom) * 1 +
          allReactivePiece.totalMass * ((2 : ℝ≥0∞) * 1) :=
        add_le_add (mul_le_mul_left le_self_add 1) le_rfl
  · have hind : (∑' x : AllReactiveMachine, Set.indicator (∅ : Set AllReactiveMachine)ᶜ
        allReactivePiece.mass x) = 1 := by
      simp [allReactivePiece, tsum_ite_eq]
    have htot : allReactivePiece.totalMass = 1 := by
      simp [EpochModel.EpochPiece.totalMass, allReactivePiece]
    rw [hind, htot]
    simp only [allReactivePiece, allReactiveModel]
    norm_num

private theorem allReactive_next_fast {st : ℕ} (P : allReactiveModel.EpochPiece st)
    (hlt : allReactiveModel.epochLen P.epoch < allReactiveModel.epochCap) :
    P.FastReactiveStep (st + 1) (allReactiveNextKernel st) allReactiveNextCost 1 1 := by
  refine ⟨{x | x.seed ≠ 0}, P.epoch + 1, rfl, fun x hx hfx y hy => ?_,
    fun x hx hfx => ?_, ?_, ?_⟩
  · have hage : x.age = P.epoch := (P.supp_inv x hx).2
    have hlt2 : x.age < 2 := hage ▸ hlt
    have hne0 : x.seed ≠ 0 := hfx
    have hker : allReactiveNextKernel st x = PMF.pure ⟨x.seed, x.coin, st + 1, x.age + 1⟩ := by
      dsimp only [allReactiveNextKernel]
      split_ifs with hc
      · rfl
      · exact absurd ⟨hlt2, hne0⟩ hc
    rw [hker, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl, congrArg (· + 1) hage⟩
  · have heq0 : x.seed = 0 := not_not.mp hfx
    have hker : allReactiveNextKernel st x =
        (uniformOfFintype (Fin 4)).map fun s' => ⟨s', false, st + 1, 0⟩ := by
      simp only [allReactiveNextKernel, heq0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    rw [hker]
    exact allReactive_reseed_uniform4 st
  · calc
      (∑' x, P.mass x * allReactiveNextCost x)
          = ∑' x, (P.mass x * 1 + Set.indicator {x | x.seed ≠ 0}ᶜ P.mass x * (2 * 1)) := by
        refine tsum_congr fun x => ?_
        by_cases hx : P.mass x = 0
        · simp only [hx, zero_mul, Set.indicator_apply, ite_self, add_zero]
        · have hlt2 : x.age < 2 := (P.supp_inv x hx).2 ▸ hlt
          by_cases h0 : x.seed = 0
          · have hmem : x ∈ ({x | x.seed ≠ 0} : Set AllReactiveMachine)ᶜ := by simp [h0]
            simp only [allReactiveNextCost, hlt2, h0, ↓reduceIte, Set.indicator_of_mem hmem]
            ring
          · have hnmem : x ∉ ({x | x.seed ≠ 0} : Set AllReactiveMachine)ᶜ := by simp [h0]
            simp only [allReactiveNextCost, hlt2, h0, ↓reduceIte,
              Set.indicator_of_notMem hnmem, zero_mul, add_zero]
      _ = P.totalMass * 1 + (∑' x, Set.indicator {x | x.seed ≠ 0}ᶜ P.mass x) *
          ((allReactiveModel.epochCap : ℝ≥0∞) * 1) := by
        rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
        rfl
      _ ≤ (P.totalMass + P.phantom) * 1 + (∑' x, Set.indicator {x | x.seed ≠ 0}ᶜ P.mass x) *
          ((allReactiveModel.epochCap : ℝ≥0∞) * 1) :=
        add_le_add (mul_le_mul_left le_self_add 1) le_rfl
  · refine P.reactiveMass_mul_two_cap_le (bad := ({0} : Set (Fin 4)))
      (fun _ _ hfx => Set.mem_singleton_iff.mpr (not_not.mp hfx)) ?_
    have hmeas : allReactiveModel.seedLaw.toOuterMeasure ({0} : Set (Fin 4)) = (4 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_single (0 : Fin 4)]
      · simp only [Set.indicator_of_mem (Set.mem_singleton_self (0 : Fin 4)), allReactiveModel,
          uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
      · intro θ hθ
        simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hθ)]
    rw [hmeas]
    change (1 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ * ((4 : ℕ) : ℝ≥0∞) ≤ 1
    rw [one_mul, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private theorem allReactive_next_proactive {st : ℕ} (P : allReactiveModel.EpochPiece st)
    (heq : allReactiveModel.epochLen P.epoch = allReactiveModel.epochCap) :
    P.ProactiveStep (st + 1) (allReactiveNextKernel st) allReactiveNextCost 1 1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have h2 : ¬x.age < 2 := by
      rw [(P.supp_inv x hx).2]
      change P.epoch = 2 at heq
      omega
    have hker : allReactiveNextKernel st x =
        (uniformOfFintype (Fin 4)).map fun s' => ⟨s', false, st + 1, 0⟩ := by
      simp only [allReactiveNextKernel, h2, false_and, ↓reduceIte]
    rw [hker]
    exact allReactive_reseed_uniform4 st
  · have hcost : ∀ x, P.mass x * allReactiveNextCost x =
        P.mass x * (epochUpdateCharge 1 1 + (allReactiveModel.epochCap : ℝ≥0∞) * 1) := fun x => by
      by_cases hx : P.mass x = 0
      · simp only [hx, zero_mul]
      · have h2 : ¬x.age < 2 := by
          rw [(P.supp_inv x hx).2]
          change P.epoch = 2 at heq
          omega
        simp only [allReactiveNextCost, h2, ↓reduceIte, epochUpdateCharge, allReactiveModel]
        ring
    simp_rw [hcost, ENNReal.tsum_mul_right]
    exact le_rfl

/-- All-reactive `fastSet = ∅` handover followed by a randomized seed-preserving query and a
second update step (testing that zero-mass phantom pieces pass `step_update` cleanly). -/
theorem allReactive_handover_then_query_and_update :
    let ν₀ : PMF AllReactiveMachine := PMF.pure ⟨0, false, 0, 0⟩
    let E₀ : allReactiveModel.EpochEnsemble 0 ν₀ :=
      { Idx := PUnit
        pieces := fun _ => allReactivePiece
        decomp := fun x => by
          rw [(hasSum_unique _).tsum_eq]
          by_cases h : x = ⟨0, false, 0, 0⟩
          · simp [ν₀, allReactivePiece, PMF.pure_apply, h]
          · simp [ν₀, allReactivePiece, PMF.pure_apply, h] }
    let ν₁ := ν₀.bind (allReactiveUpdateKernel 0)
    let ν₂ := ν₁.bind allReactiveQueryKernel
    let ν₃ := ν₂.bind (allReactiveNextKernel 1)
    ∃ (E₁ : allReactiveModel.EpochEnsemble 1 ν₁)
      (E₂ : allReactiveModel.EpochEnsemble 1 ν₂)
      (E₃ : allReactiveModel.EpochEnsemble 2 ν₃),
      (∑' x, ν₀ x * (1 + 2 : ℝ≥0∞)) + E₁.potential 1 1 ≤
        epochUpdateCharge 1 1 + E₀.potential 1 1 ∧
      E₂.potential 1 1 = E₁.potential 1 1 ∧
      (∑' x, ν₂ x * allReactiveNextCost x) + E₃.potential 1 1 ≤
        epochUpdateCharge 1 1 + E₂.potential 1 1 := by
  intro ν₀ E₀ ν₁ ν₂ ν₃
  obtain ⟨E₁, hstep₁⟩ := E₀.step_update (allReactiveUpdateKernel 0) (fun _ => 1 + 2) 1 1
    (fun _ _ _ => allReactive_step1_fast)
    (fun _ _ heq => by
      dsimp only [E₀] at heq
      simp [allReactiveModel, allReactivePiece] at heq)
  have hpres : E₁.PreserveStep 1 allReactiveQueryKernel := fun i x hx y hy => by
    have hinv := (E₁.pieces i).supp_inv x hx
    rw [allReactiveQueryKernel, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact ⟨rfl, hinv⟩
  obtain ⟨E₂, hpot₂, _⟩ := E₁.step_preserve_of_bound allReactiveQueryKernel (fun _ => 1) 1 1 1
    hpres (fun _ _ => le_rfl)
  obtain ⟨E₃, hstep₃⟩ := E₂.step_update (allReactiveNextKernel 1) allReactiveNextCost 1 1
    (fun i _ hlt => allReactive_next_fast (E₂.pieces i) hlt)
    (fun i _ heq => allReactive_next_proactive (E₂.pieces i) heq)
  exact ⟨E₁, E₂, E₃, hstep₁, hpot₂, hstep₃⟩

/-! ## 3. Boundary `epochCap = 0` with nonzero cost `T x = 1` (`F = 1`, `R = 0`) -/

/-- Zero-capacity model (`epochCap = 0`) where every step triggers `ProactiveStep` cleanly with
nonzero cost `T x = 1`. -/
noncomputable def zeroCapModel : EpochModel ℕ (Fin 4 × ℕ) (Fin 4) ℕ where
  seedOf x := x.1
  seedLaw := uniformOfFintype (Fin 4)
  seedSlack := 1
  epochCap := 0
  epochLen := id
  pieceInv ep st x := x.2 = st ∧ ep = 0

/-- Exact execution relation for `zeroCapModel` with constant cost `T x = 1`. -/
inductive ZeroCapExec :
    List Unit → ℕ → PMF (Fin 4 × ℕ) → PMF (Fin 4 × ℕ) → ℝ≥0∞ → ℝ≥0∞ → Prop where
  | nil (st : ℕ) (ν : PMF (Fin 4 × ℕ)) : ZeroCapExec [] st ν ν 0 0
  | cons (os : List Unit) (st : ℕ) (ν νf : PMF (Fin 4 × ℕ)) (Tr Cr : ℝ≥0∞) :
      ZeroCapExec os (st + 1)
        (ν.bind fun _ => (uniformOfFintype (Fin 4)).map fun s => (s, st + 1)) νf Tr Cr →
      ZeroCapExec (() :: os) st ν νf ((∑' x, ν x * 1) + Tr) (epochUpdateCharge 1 0 + Cr)

/-- Three-step sequence at `epochCap = 0`, `F = 1`, `R = 0`, `T x = 1`, verifying `T = 3` and
`3 + Ef.potential 1 0 ≤ 6`. -/
theorem zeroCap_nonzero_cost_sequence :
    let ν₀ : PMF (Fin 4 × ℕ) := (uniformOfFintype (Fin 4)).map fun s => (s, 0)
    ∃ (stf : ℕ) (νf : PMF (Fin 4 × ℕ)) (T C : ℝ≥0∞)
      (Ef : zeroCapModel.EpochEnsemble stf νf),
      ZeroCapExec [(), (), ()] 0 ν₀ νf T C ∧
      T = 3 ∧
      T + Ef.potential 1 0 ≤ 6 := by
  intro ν₀
  have hseed : ∀ st, zeroCapModel.SeedBounded
      ((uniformOfFintype (Fin 4)).map fun s => (s, st)) := by
    intro st θ
    have hmap : ((uniformOfFintype (Fin 4)).map fun s => (s, st)).map zeroCapModel.seedOf =
        uniformOfFintype (Fin 4) := by
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [hmap]
    change uniformOfFintype (Fin 4) θ ≤ 1 * uniformOfFintype (Fin 4) θ
    rw [one_mul]
  have hinv : ∀ st y, y ∈ ((uniformOfFintype (Fin 4)).map fun s => (s, st)).support →
      zeroCapModel.pieceInv 0 st y := by
    intro st y hy
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨rfl, rfl⟩
  have hadv : EpochAdvance zeroCapModel (fun _ _ => True) 1 0 ZeroCapExec := by
    intro _ os st ν E _
    let μ : Fin 4 × ℕ → PMF (Fin 4 × ℕ) :=
      fun _ => (uniformOfFintype (Fin 4)).map fun s => (s, st + 1)
    obtain ⟨E₁, hle⟩ := E.step_update μ (fun _ => 1) 1 0
      (fun i _ hlt => by
        have hle0 := (E.pieces i).len_le
        change zeroCapModel.epochLen (E.pieces i).epoch < 0 at hlt
        omega)
      (fun i _ _ => ⟨fun _ _ => ⟨0, rfl, hseed (st + 1), hinv (st + 1)⟩, by
        rw [ENNReal.tsum_mul_right, ← EpochModel.EpochPiece.totalMass]
        refine mul_le_mul_right ?_ _
        simp only [epochUpdateCharge, zeroCapModel, Nat.cast_zero, zero_mul, add_zero, mul_one]
        norm_num⟩)
    exact ⟨st + 1, μ, fun _ => 1, epochUpdateCharge 1 0, E₁, trivial, hle,
      fun νf Tr Cr hr => ZeroCapExec.cons os st ν νf Tr Cr hr⟩
  obtain ⟨stf, νf, T, C, Ef, hexec, _, _, hle⟩ :=
    epochAmortizedSequence_fromFresh zeroCapModel (fun _ _ => True) 1 0 ZeroCapExec
      ZeroCapExec.nil hadv [(), (), ()] 0 ν₀ 0 rfl (hseed 0) (hinv 0) trivial
  have hTC : T = 3 ∧ C = 6 := by
    cases hexec with
    | cons _ _ _ _ _ _ h1 =>
      cases h1 with
      | cons _ _ _ _ _ _ h2 =>
        cases h2 with
        | cons _ _ _ _ _ _ h3 =>
          cases h3
          simp only [mul_one, PMF.tsum_coe, add_zero, epochUpdateCharge, mul_zero]
          norm_num
  refine ⟨stf, νf, T, C, Ef, hexec, hTC.1, ?_⟩
  simpa only [hTC.2] using hle

end CslibFrontierTests.DataStructure.EpochAmortized
