/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseChecker
meta import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseChecker
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.WorstDistance
meta import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.WorstDistance
import Mathlib.Algebra.Order.Group.Int

/-!
# Tests for `ExtendedSTNU.worstDist` and `STNU.reductionCheck`

Kernel-verified boundary checks and compiled regressions for
`Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.worstDist` and
`Cslib.Algorithms.TemporalNetworks.STNU.reductionCheck`:

* exact small-instance `worstDist` evaluation (`n = 2, 3`, empty pivots `ks = []`, duplicate
  pivots, disconnected vertex returning `⊤`, and zero contingent links `K = Fin 0`) verified by
  `decide +kernel`;
* compiled `#guard` checks on `n = 7` and `n = 15` (single-pair and full `n × n` multi-pair reads
  through a partially applied `let wd := N.worstDist ks`) plus a multi-link (`k = 3`) instance at
  `n = 10` that time out if `@[csimp]` materialization or LCNF arity-lifting protection is reverted;
* compiled `#guard` checks and kernel-verified positive and negative boundary witnesses for
  `STNU.reductionCheck` (isolating each well-formedness and executable-activation precheck guard
  as well as uncontrollable networks).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Algorithms.TemporalNetworks.Uncertainty.WorstDistance

open Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.TemporalNetworks.ExtendedSTNU

/-- An `n`-vertex chain STNU with forward edges of weight `5`, backward edges of weight `-1`, one
contingent link `(0, 1)` with bounds `[1, 3]`, and uniform wait `-2`. -/
def chainStnu (n : ℕ) (hn : 0 < n) : ExtendedSTNU (Fin n) (Fin 1) ℤ where
  req i j :=
    if i = j then (0 : ℤ)
    else if i.val + 1 = j.val then (5 : ℤ)
    else if j.val + 1 = i.val then (-1 : ℤ)
    else ⊤
  act _ := ⟨0, hn⟩
  tgt _ := ⟨if h : 1 < n then 1 else 0, by split_ifs with h <;> omega⟩
  lower _ := 1
  upper _ := 3
  wait _ _ := (-2 : ℤ)

/-- An `n`-vertex STNU with `3` contingent links and an isolated vertex `n - 1` (no edges to or
from `n - 1`) to test multi-link waits alongside `⊤` entries. -/
def multiLinkStnu (n : ℕ) (hn : 4 < n) : ExtendedSTNU (Fin n) (Fin 3) ℤ where
  req i j :=
    if i = j then (0 : ℤ)
    else if i.val + 1 = n ∨ j.val + 1 = n then ⊤
    else if i.val + 1 = j.val then (4 : ℤ)
    else if j.val + 1 = i.val then (-1 : ℤ)
    else ⊤
  act k := ⟨k.val, by omega⟩
  tgt k := ⟨k.val + 1, by omega⟩
  lower _ := 1
  upper _ := 2
  wait x k := if x.val + 1 = n then ⊤ else if x.val = k.val + 2 then (-1 : ℤ) else ⊤

/-- An `n`-vertex network with zero contingent links (`K = Fin 0`). -/
def zeroLinkStnu (n : ℕ) : ExtendedSTNU (Fin n) (Fin 0) ℤ where
  req i j :=
    if i = j then (0 : ℤ)
    else if i.val + 1 = j.val then (3 : ℤ)
    else if j.val + 1 = i.val then (-1 : ℤ)
    else ⊤
  act k := k.elim0
  tgt k := k.elim0
  lower k := k.elim0
  upper k := k.elim0
  wait _ k := k.elim0

/-- Kernel-verified base values on `chainStnu 2` and `chainStnu 3`, plus empty-pivot (`ks = []`),
duplicate-pivot (`ks.length = 5` vs `3`), and zero-link boundary cases. -/
example :
    (chainStnu 2 (by decide)).worstDist (List.finRange 2) ⟨0, by decide⟩ ⟨1, by decide⟩ =
      ((0 : ℤ) : WithTop ℤ) ∧
    (chainStnu 3 (by decide)).worstDist (List.finRange 3) ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((4 : ℤ) : WithTop ℤ) ∧
    (chainStnu 3 (by decide)).worstDist [] ⟨0, by decide⟩ ⟨2, by decide⟩ = ⊤ ∧
    (chainStnu 3 (by decide)).worstDist [0, 0, 1, 2, 1] ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((2 : ℤ) : WithTop ℤ) ∧
    (zeroLinkStnu 3).worstDist (List.finRange 3) ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((6 : ℤ) : WithTop ℤ) ∧
    (zeroLinkStnu 3).worstDist [0, 0, 1, 2, 1] ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ((6 : ℤ) : WithTop ℤ) ∧
    (zeroLinkStnu 3).worstDist (List.finRange 3) ⟨2, by decide⟩ ⟨0, by decide⟩ =
      ((-2 : ℤ) : WithTop ℤ) := by
  decide +kernel

/-- Sums all finite entries and counts non-`⊤` entries over all pairs `(x, y)` using a single
partially applied `let wd := N.worstDist ks` table. -/
meta def allPairsSummary {n c : ℕ} (N : ExtendedSTNU (Fin n) (Fin c) ℤ) (ks : List (Fin n)) :
    ℕ × ℤ :=
  let wd := N.worstDist ks
  let vs := List.finRange n
  vs.foldl (fun acc x =>
    vs.foldl (fun (cnt, sum) y =>
      match wd x y with
      | ⊤ => (cnt, sum)
      | (v : ℤ) => (cnt + 1, sum + v)) acc) (0, 0)

-- Compiled `@[csimp]` regressions: unmaterialized `worstDist` hangs past 20s already at `n = 7`
-- for a single pair and blows up as `Theta((n + k + 1)^n * n^3)`.
#guard (chainStnu 7 (by decide)).worstDist (List.finRange 7)
    ⟨0, by decide⟩ ⟨6, by decide⟩ == ((20 : ℤ) : WithTop ℤ)
#guard allPairsSummary (chainStnu 7 (by decide)) (List.finRange 7) == (49, 96)

#guard (chainStnu 15 (by decide)).worstDist (List.finRange 15)
    ⟨0, by decide⟩ ⟨14, by decide⟩ == ((52 : ℤ) : WithTop ℤ)
#guard allPairsSummary (chainStnu 15 (by decide)) (List.finRange 15) == (225, 1437)
#guard
  let wd := (chainStnu 15 (by decide)).worstDist (List.finRange 15)
  let rows := List.ofFn fun i : Fin 15 => List.ofFn fun j : Fin 15 => wd i j
  rows.length == 15 && decide (∀ u v : Fin 15, wd u v ≤ ((52 : ℤ) : WithTop ℤ))

-- Multi-link (`k = 3`) with an isolated vertex (`n - 1`) at `n = 10`: verifies both finite paths
-- across multiple contingent waits and `⊤` preservation for unreachable pairs.
#guard
  let N := multiLinkStnu 10 (by decide)
  let wd := N.worstDist (List.finRange 10)
  wd ⟨0, by decide⟩ ⟨8, by decide⟩ == ((26 : ℤ) : WithTop ℤ) &&
    wd ⟨8, by decide⟩ ⟨0, by decide⟩ == ((-8 : ℤ) : WithTop ℤ) &&
    wd ⟨0, by decide⟩ ⟨9, by decide⟩ == ⊤ &&
    wd ⟨9, by decide⟩ ⟨0, by decide⟩ == ⊤ &&
    wd ⟨9, by decide⟩ ⟨9, by decide⟩ == ((0 : ℤ) : WithTop ℤ)

-- Zero-link (`k = 0`) scaling check at `n = 10`.
#guard
  let N := zeroLinkStnu 10
  let wd := N.worstDist (List.finRange 10)
  wd ⟨0, by decide⟩ ⟨9, by decide⟩ == ((27 : ℤ) : WithTop ℤ) &&
    wd ⟨9, by decide⟩ ⟨0, by decide⟩ == ((-9 : ℤ) : WithTop ℤ)

/-! ### Regression witnesses for `STNU.reductionCheck` -/

/-- Acyclic chained contingent DAG `0 ==[1, 3]==> 1 ==[1, 3]==> 2` with deadline `req 0 2 = 4`. -/
def chainedDagStnu : STNU (Fin 3) (Fin 2) ℤ where
  req i j := if i = 0 ∧ j = 2 then (4 : ℤ) else ⊤
  act := ![0, 1]
  tgt := ![1, 2]
  lower := ![1, 1]
  upper := ![3, 3]

/-- Cyclic contingent activations `0 ==[1, 1]==> 1 ==[1, 1]==> 0`. -/
def contingentCycleStnu : STNU (Fin 2) (Fin 2) ℤ where
  req _ _ := ⊤
  act := ![0, 1]
  tgt := ![1, 0]
  lower := ![1, 1]
  upper := ![1, 1]

/-- Executable-activation STNU with `lower = 0` (`0 ==[0, 2]==> 1`, deadline `req 0 1 = 1`). -/
def zeroLowerStnu : STNU (Fin 2) (Fin 1) ℤ where
  req i j := if i = j then (0 : ℤ) else if i = 0 ∧ j = 1 then (1 : ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![0]
  upper := ![2]

/-- Executable-activation `WeaklyWellFormed` STNU with `lower = 0` and no tight deadline
(`0 ==[0, 2]==> 1`, `req = ⊤`): the round loop terminates and accepts, isolating `0 < lower`. -/
def zeroLowerPassableStnu : STNU (Fin 2) (Fin 1) ℤ where
  req _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![0]
  upper := ![2]

/-- Ill-formed STNU with duplicate contingent target (`tgt 0 = tgt 1 = 1`). -/
def dupTargetStnu : STNU (Fin 2) (Fin 2) ℤ where
  req _ _ := ⊤
  act := ![0, 0]
  tgt := ![1, 1]
  lower := ![1, 1]
  upper := ![2, 2]

/-- Ill-formed STNU with inverted duration bounds (`lower = 3 > upper = 1`). -/
def invertedBoundsStnu : STNU (Fin 2) (Fin 1) ℤ where
  req _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![3]
  upper := ![1]

/-- Well-formed executable-activation STNU with no dynamic strategy (`req 0 1 = 2 < upper = 3`). -/
def uncontrollableExecStnu : STNU (Fin 2) (Fin 1) ℤ where
  req i j := if i = 0 ∧ j = 1 then (2 : ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

/-- Valid 1-link dynamically controllable STNU (`0 ==[1, 3]==> 1`, `2` follows `1` within `[0, 2]`
and `0` within `5`). -/
def validDcStnu : STNU (Fin 3) (Fin 1) ℤ where
  req i j :=
    if i = 1 ∧ j = 2 then (2 : ℤ)
    else if i = 2 ∧ j = 1 then (0 : ℤ)
    else if i = 0 ∧ j = 2 then (5 : ℤ)
    else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

/-- Valid 2-link dynamically controllable STNU where link `1` blocks link `0` (`req 2 1 = 1`). -/
def twoLinkDcStnu : STNU (Fin 4) (Fin 2) ℤ where
  req i j := if i = 2 ∧ j = 1 then (1 : ℤ) else ⊤
  act := ![0, 2]
  tgt := ![1, 3]
  lower := ![1, 1]
  upper := ![3, 3]

/-- Empty 0-node 0-link STNU. -/
def emptyStnu : STNU (Fin 0) (Fin 0) ℤ where
  req _ _ := ⊤
  act k := k.elim0
  tgt k := k.elim0
  lower k := k.elim0
  upper k := k.elim0

-- Compiled `#guard` checks exercising executable `STNU.reductionCheck` on all negative and
-- positive regression instances.
#guard chainedDagStnu.reductionCheck == false
#guard contingentCycleStnu.reductionCheck == false
#guard zeroLowerStnu.reductionCheck == false
#guard zeroLowerPassableStnu.reductionCheck == false
#guard dupTargetStnu.reductionCheck == false
#guard invertedBoundsStnu.reductionCheck == false
#guard uncontrollableExecStnu.reductionCheck == false
#guard emptyStnu.reductionCheck == true
#guard validDcStnu.reductionCheck == true
#guard twoLinkDcStnu.reductionCheck == true

/-- The rejected chained contingent DAG, contingent cycle, zero-lower-bound, and uncontrollable
networks have no viable schedule. -/
theorem rejected_stnus_unviable :
    (¬ ∃ σ, chainedDagStnu.IsViable σ) ∧
    (¬ ∃ σ, contingentCycleStnu.IsViable σ) ∧
    (¬ ∃ σ, zeroLowerStnu.IsViable σ) ∧
    (¬ ∃ σ, uncontrollableExecStnu.IsViable σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    have hsit : chainedDagStnu.IsSituation (fun _ => 3) := fun k => by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · decide
      · decide
    have h0 := hσ.follows _ hsit 0
    have h1 := hσ.follows _ hsit 1
    have hm := hσ.meets _ hsit 0 2
    simp only [chainedDagStnu, Matrix.cons_val_zero, Matrix.cons_val_one, true_and, ↓reduceIte]
      at h0 h1 hm
    have hle : σ (fun _ => 3) 2 ≤ σ (fun _ => 3) 0 + 4 := by exact_mod_cast hm
    omega
  · rintro ⟨σ, hσ⟩
    have hsit : contingentCycleStnu.IsSituation (fun _ => 1) := fun k => by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · decide
      · decide
    have h0 := hσ.follows _ hsit 0
    have h1 := hσ.follows _ hsit 1
    simp only [contingentCycleStnu, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  · rintro ⟨σ, hσ⟩
    have hsit : zeroLowerStnu.IsSituation (fun _ => 2) := fun k => by
      obtain rfl : k = 0 := Fin.eq_zero k
      decide
    have h0 := hσ.follows _ hsit 0
    have hm := hσ.meets _ hsit 0 1
    simp only [zeroLowerStnu, Matrix.cons_val_zero, show ¬((0 : Fin 2) = 1) by decide,
      true_and, ↓reduceIte] at h0 hm
    have hle : σ (fun _ => 2) 1 ≤ σ (fun _ => 2) 0 + 1 := by exact_mod_cast hm
    omega
  · rintro ⟨σ, hσ⟩
    have hsit : uncontrollableExecStnu.IsSituation (fun _ => 3) := fun k => by
      obtain rfl : k = 0 := Fin.eq_zero k
      decide
    have h0 := hσ.follows _ hsit 0
    have hm := hσ.meets _ hsit 0 1
    simp only [uncontrollableExecStnu, Matrix.cons_val_zero, true_and, ↓reduceIte] at h0 hm
    have hle : σ (fun _ => 3) 1 ≤ σ (fun _ => 3) 0 + 2 := by exact_mod_cast hm
    omega

/-- Negative boundary theorems: `reductionCheck` rejects chained contingent activations, contingent
cycles, zero lower bounds, duplicate targets, inverted bounds, and uncontrollable well-formed
networks. -/
theorem reductionCheck_negative_boundaries :
    chainedDagStnu.reductionCheck = false ∧
    contingentCycleStnu.reductionCheck = false ∧
    zeroLowerStnu.reductionCheck = false ∧
    zeroLowerPassableStnu.reductionCheck = false ∧
    dupTargetStnu.reductionCheck = false ∧
    invertedBoundsStnu.reductionCheck = false ∧
    uncontrollableExecStnu.reductionCheck = false := by
  refine ⟨Bool.eq_false_iff.mpr fun h => (STNU.reductionCheck_eq_true_iff.mp h).2.1 1 ⟨0, rfl⟩,
    Bool.eq_false_iff.mpr fun h => (STNU.reductionCheck_eq_true_iff.mp h).2.1 0 ⟨1, rfl⟩,
    Bool.eq_false_iff.mpr fun h =>
      absurd ((STNU.reductionCheck_eq_true_iff.mp h).1.lower_pos 0) (by decide),
    Bool.eq_false_iff.mpr fun h =>
      absurd ((STNU.reductionCheck_eq_true_iff.mp h).1.lower_pos 0) (by decide),
    Bool.eq_false_iff.mpr fun h =>
      absurd ((STNU.reductionCheck_eq_true_iff.mp h).1.tgt_injective
        (show dupTargetStnu.tgt 0 = dupTargetStnu.tgt 1 from rfl)) (by decide),
    Bool.eq_false_iff.mpr fun h =>
      absurd ((STNU.reductionCheck_eq_true_iff.mp h).1.lower_le_upper 0) (by decide),
    Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨σ, hσ, _⟩ := (STNU.reductionCheck_eq_true_iff.mp h).2.2
  exact rejected_stnus_unviable.2.2.2 ⟨σ, hσ⟩

/-- Positive witnesses for `emptyStnu` and `validDcStnu`: both are well-formed with executable
activations and dynamically controllable, so `reductionCheck` accepts them. -/
theorem reductionCheck_positive_empty_and_single :
    emptyStnu.reductionCheck = true ∧
    validDcStnu.reductionCheck = true := by
  refine ⟨STNU.reductionCheck_eq_true_iff.mpr
      ⟨⟨fun k => k.elim0, fun k => k.elim0, fun i => i.elim0⟩, fun k => k.elim0,
        ⟨fun _ x => x.elim0, ⟨fun _ _ k => k.elim0, fun _ _ i => i.elim0⟩,
          fun _ _ _ _ x => x.elim0⟩⟩,
    STNU.reductionCheck_eq_true_iff.mpr
      ⟨⟨fun k => by
          obtain rfl : k = 0 := Fin.eq_zero k
          decide,
        fun k => by
          obtain rfl : k = 0 := Fin.eq_zero k
          decide,
        fun i j _ => Subsingleton.elim i j⟩,
      fun k ⟨j, hj⟩ => by
        obtain rfl : k = 0 := Fin.eq_zero k
        obtain rfl : j = 0 := Fin.eq_zero j
        exact absurd hj (by decide),
      ⟨fun ω x => if x = 0 then 0 else if x = 1 then ω 0 else 3,
        ⟨fun ω _ k => by
          obtain rfl : k = 0 := Fin.eq_zero k
          simp [validDcStnu],
         fun ω hω i j => by
          have h0 := hω 0
          simp only [validDcStnu, Matrix.cons_val_zero] at h0 ⊢
          obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            · simp
            · simp
            · simp only [show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide,
                show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
                and_self, false_and, ↓reduceIte]
              exact_mod_cast (by omega : (3 : ℤ) ≤ 0 + 5)
          · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            · simp
            · simp
            · simp only [show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide,
                show ¬((1 : Fin 3) = 0) by decide, and_self, ↓reduceIte]
              exact_mod_cast (by omega : (3 : ℤ) ≤ ω 0 + 2)
          · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            · simp
            · simp only [show ¬((1 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 0) by decide,
                show ¬((2 : Fin 3) = 1) by decide, and_self, false_and, ↓reduceIte]
              exact_mod_cast (by omega : ω 0 ≤ 3 + 0)
            · simp⟩,
        fun _ _ _ _ x hx _ => by
          obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
          · rfl
          · exact absurd ⟨0, rfl⟩ hx
          · rfl⟩⟩⟩

/-- Positive witness for `twoLinkDcStnu`: well-formed with executable activations and dynamically
controllable despite link `1` blocking link `0`, so `reductionCheck` accepts it. -/
theorem reductionCheck_positive_twoLink : twoLinkDcStnu.reductionCheck = true := by
  refine STNU.reductionCheck_eq_true_iff.mpr
    ⟨⟨fun k => by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · decide
        · decide,
      fun k => by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · decide
        · decide,
      fun i j hij => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rfl
          · exact absurd hij (by decide)
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · exact absurd hij (by decide)
          · rfl⟩,
    fun k ⟨j, hj⟩ => by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact absurd hj (by decide)
        · exact absurd hj (by decide),
    ⟨fun ω x => if x = 0 then 0 else if x = 1 then ω 0 else if x = 2 then 3 else 3 + ω 1,
      ⟨fun ω _ k => by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · simp [twoLinkDcStnu]
        · simp [twoLinkDcStnu],
       fun ω hω i j => by
        have h0 := hω 0
        simp only [twoLinkDcStnu, Matrix.cons_val_zero] at h0 ⊢
        by_cases hij : i = 2 ∧ j = 1
        · obtain ⟨rfl, rfl⟩ := hij
          simp only [and_self, ↓reduceIte]
          exact_mod_cast (by omega : ω 0 ≤ 3 + 1)
        · simp [hij]⟩,
      fun _ _ _ _ x hx _ => by
        obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        · rfl
        · exact absurd ⟨0, rfl⟩ hx
        · rfl
        · exact absurd ⟨1, rfl⟩ hx⟩⟩

end CslibFrontierTests.Algorithms.TemporalNetworks.Uncertainty.WorstDistance
