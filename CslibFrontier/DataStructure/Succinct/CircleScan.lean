/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.DynamicMatching
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.SplitIfs

/-!
# Pure Circular Successor Scan for Dynamic Matching Rounds

Shared pure accumulator state, step function, and correctness lemmas for scanning a sampled
`DynamicMatching.RoundPerm` circle in index order to locate the next clockwise active ball or bin
([LiLiangYuZhou2024], §3.3–§3.4). Used by minimap table initialization and placed outside
minimap-specific modules for reuse by dynamic-matching table builders (such as multi-way adapter
table construction, `#5349`). All definitions and proofs here are original formalization
infrastructure.

## Main definitions

* `Cslib.DataStructure.Succinct.ScanCircleState`: six-word accumulator state tracking the minimal
  active element above the query position and the global minimal active element.
* `Cslib.DataStructure.Succinct.scanCircleNextIdx`: extracts the next clockwise item index from a
  completed `ScanCircleState`.
* `Cslib.DataStructure.Succinct.scanCircleStepPure`: single-index pure accumulator transition.

## Main results

* `Cslib.DataStructure.Succinct.scanCircleStepPure_nextZ_spec`: proves the scanned successor is
  active and satisfies circular-successor minimality around the query ball.
* `Cslib.DataStructure.Succinct.scanCircleStepPure_spec`: equates the scanned successor with
  `DynamicMatching.roundMatchOpt`.
* `Cslib.DataStructure.Succinct.round_act_mem_iff`: translates an active-flag function `ℕ → ℕ` for
  balls and bins into the `Finset` membership predicate expected by the scan theorems.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

open Cslib.DataStructure.Dictionary

/-- Six-word accumulator state for the circular successor scan on `[0, N)`. -/
structure ScanCircleState where
  /-- Current item index `z` (`0 ≤ z ≤ N`). -/
  z : ℕ
  /-- Flag `1` iff at least one active item `z₀ < z` satisfies `perm z₀ > pa`. -/
  fg : ℕ
  /-- Minimum `perm z₀` among active items with `perm z₀ > pa` (initialized to `N`). -/
  mgp : ℕ
  /-- Item index `z₀` achieving `mgp`. -/
  mgz : ℕ
  /-- Global minimum `perm z₀` among all active items (initialized to `N`). -/
  map_ : ℕ
  /-- Item index `z₀` achieving `map_`. -/
  maz : ℕ
  deriving DecidableEq

/-- Extracts the next clockwise item index `mgz` (when `fg = 1`) or `maz` from
`ScanCircleState`. -/
abbrev scanCircleNextIdx (out : ScanCircleState) : ℕ :=
  if out.fg = 1 then out.mgz else out.maz

/-- Pure accumulator step tracking both the minimal active element with `perm z > pa` and the
global minimal active element on `[0, N)`. -/
@[expose] def scanCircleStepPure (act perm : ℕ → ℕ) (pa : ℕ) :
    ScanCircleState → ScanCircleState
  | ⟨z, fg, mgp, mgz, map_, maz⟩ =>
    if act z = 1 then
      let pz := perm z
      let fg' := if pa < pz ∧ pz < mgp then 1 else fg
      let mgp' := if pa < pz ∧ pz < mgp then pz else mgp
      let mgz' := if pa < pz ∧ pz < mgp then z else mgz
      let map' := if pz < map_ then pz else map_
      let maz' := if pz < map_ then z else maz
      ⟨z + 1, fg', mgp', mgz', map', maz'⟩
    else
      ⟨z + 1, fg, mgp, mgz, map_, maz⟩

private def ScanCirclePureInv (act perm : ℕ → ℕ) (pa N k : ℕ) : ScanCircleState → Prop
  | ⟨z, fg, mgp, mgz, map_, maz⟩ =>
    z = k ∧
    ((fg = 0 ∧ mgp = N ∧ ∀ z₀ < k, act z₀ = 1 → perm z₀ ≤ pa) ∨
      (fg = 1 ∧ mgz < k ∧ act mgz = 1 ∧ perm mgz = mgp ∧ pa < mgp ∧ mgp < N ∧
        ∀ z₀ < k, act z₀ = 1 → pa < perm z₀ → mgp ≤ perm z₀)) ∧
    (((∀ z₀ < k, act z₀ ≠ 1) ∧ map_ = N) ∨
      (maz < k ∧ act maz = 1 ∧ perm maz = map_ ∧ map_ < N ∧
        ∀ z₀ < k, act z₀ = 1 → map_ ≤ perm z₀))

private theorem scanCirclePureInv_step {act perm : ℕ → ℕ} {pa N k : ℕ}
    (hk : k < N) (hperm : ∀ z₀ < N, perm z₀ < N)
    {st : ScanCircleState} (hinv : ScanCirclePureInv act perm pa N k st) :
    ScanCirclePureInv act perm pa N (k + 1) (scanCircleStepPure act perm pa st) := by
  rcases st with ⟨z, fg, mgp, mgz, map_, maz⟩
  obtain ⟨hz, hgt, hall⟩ := hinv
  subst z
  have hpk := hperm k hk
  have ext {P : ℕ → Prop} (h1 : ∀ z₀ < k, P z₀) (h2 : P k) : ∀ z₀ < k + 1, P z₀ :=
    fun z₀ hz₀ => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hz₀)).elim (· ▸ h2) (h1 z₀)
  dsimp only [scanCircleStepPure, ScanCirclePureInv]
  by_cases ha : act k = 1
  · simp only [ha, ↓reduceIte]
    refine ⟨trivial, ?_, ?_⟩
    · by_cases hc : pa < perm k ∧ perm k < mgp
      · simp only [hc, and_self, ↓reduceIte]
        exact .inr ⟨trivial, Nat.lt_succ_self k, ha, trivial, trivial, hpk,
          ext (fun z₀ hz₀ ha₀ hp₀ => hgt.elim
            (fun ⟨_, _, hle⟩ => absurd hp₀ (Nat.not_lt.mpr (hle z₀ hz₀ ha₀)))
            fun ⟨_, _, _, _, _, _, hmin⟩ => hc.2.le.trans (hmin z₀ hz₀ ha₀ hp₀))
            fun _ _ => le_rfl⟩
      · simp only [hc, ↓reduceIte]
        exact hgt.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ext h3 fun _ => by omega⟩)
          fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
            ⟨h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6, ext h7 fun _ _ => by omega⟩
    · by_cases hc : perm k < map_
      · simp only [hc, ↓reduceIte]
        exact .inr ⟨Nat.lt_succ_self k, ha, trivial, hpk, ext (fun z₀ hz₀ ha₀ =>
          hall.elim (fun h => absurd ha₀ (h.1 z₀ hz₀)) fun ⟨_, _, _, _, hmin⟩ =>
            hc.le.trans (hmin z₀ hz₀ ha₀)) fun _ => le_rfl⟩
      · simp only [hc, ↓reduceIte]
        exact .inr (hall.elim (fun h => by omega) fun ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, ext h5 fun _ => by omega⟩)
  · simp only [ha, ↓reduceIte]
    exact ⟨trivial, hgt.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ext h3 fun h => absurd h ha⟩)
        (fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
          ⟨h1, Nat.lt_succ_of_lt h2, h3, h4, h5, h6, ext h7 fun h => absurd h ha⟩),
      hall.imp (fun ⟨h1, h2⟩ => ⟨ext h1 ha, h2⟩) fun ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, ext h5 fun h => absurd h ha⟩⟩

private theorem scanCirclePureInv_iter (act perm : ℕ → ℕ) (pa N : ℕ)
    (hperm : ∀ z₀ < N, perm z₀ < N) :
    ∀ k ≤ N, ScanCirclePureInv act perm pa N k
      ((scanCircleStepPure act perm pa)^[k] ⟨0, 0, N, 0, N, 0⟩)
  | 0, _ => by
    rw [Function.iterate_zero_apply]
    exact ⟨rfl, .inl ⟨rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩,
      .inl ⟨fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩⟩
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    exact scanCirclePureInv_step hk hperm (scanCirclePureInv_iter act perm pa N hperm k (by omega))

private theorem scanCircle_mem_iff {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n'))
    {act : ℕ → ℕ}
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (z : Fin (U' + n')) :
    ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) ↔ act z.val = 1 := by
  rw [hact z]
  cases z using Fin.addCases with
  | left a =>
    simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta]
    exact ⟨fun h => h.elim
      (fun ⟨a', ha, heq⟩ => (Fin.ext (congrArg Fin.val heq).symm : a' = a) ▸ ha)
      fun ⟨b', _, heq⟩ => absurd (congrArg Fin.val heq)
        (Nat.ne_of_lt (a.isLt.trans_le (Nat.le_add_right U' b'.val))), fun ha => .inl ⟨a, ha, rfl⟩⟩
  | right b =>
    simp only [Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right U' b.val), ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta]
    exact ⟨fun h => h.elim (fun ⟨a', _, heq⟩ => absurd (congrArg Fin.val heq)
        (Nat.ne_of_gt (a'.isLt.trans_le (Nat.le_add_right U' b.val))))
      fun ⟨_, hb, heq⟩ => Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)).symm ▸ hb,
      fun hb => .inr ⟨b, hb, rfl⟩⟩

/-- Output index `nextZ` from `N = U' + n'` steps of `scanCircleStepPure` is an active element
satisfying the circular-successor minimality condition around `π (Fin.castAdd n' a)`. -/
theorem scanCircleStepPure_nextZ_spec {U' n' : ℕ} (π : DynamicMatching.RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') (ha : a ∈ A)
    (act perm : ℕ → ℕ)
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (hperm : ∀ z : Fin (U' + n'), perm z.val = (π z).val) :
    let N := U' + n'
    let pa := (π (Fin.castAdd n' a)).val
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    let nextZ := scanCircleNextIdx out
    ∃ hlt : nextZ < N,
      let nz : Fin (U' + n') := ⟨nextZ, hlt⟩
      ((∃ a' ∈ A, nz = Fin.castAdd n' a') ∨ (∃ b' ∈ B, nz = Fin.natAdd U' b')) ∧
      ((π (Fin.castAdd n' a) < π nz ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π (Fin.castAdd n' a) < π z → π nz ≤ π z) ∨
        ((∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π z ≤ π (Fin.castAdd n' a)) ∧
          ∀ z : Fin (U' + n'),
            ((∃ a' ∈ A, z = Fin.castAdd n' a') ∨ (∃ b' ∈ B, z = Fin.natAdd U' b')) →
            π nz ≤ π z)) := by
  intro N pa out nextZ
  have hinv : ScanCirclePureInv act perm pa N N out := scanCirclePureInv_iter act perm pa N
    (fun z₀ hz₀ => hperm ⟨z₀, hz₀⟩ ▸ (π ⟨z₀, hz₀⟩).isLt) N le_rfl
  rcases h_out : out with ⟨z, fg, mgp, mgz, map_, maz⟩
  obtain ⟨_, hgt, hall⟩ := h_out ▸ hinv
  have hmem := scanCircle_mem_iff A B hact
  rcases hall with ⟨hnone, _⟩ | ⟨hmaz, hamaz, hpm, _, hmin_all⟩
  · exact absurd ((hact (Fin.castAdd n' a)).mpr
        (by simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta, ha]))
      (hnone a.val (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)))
  rcases hgt with ⟨hfg, _, hle⟩ | ⟨hfg, hmgz, hamgz, hpm', hpa, _, hmin_gt⟩
  · simp only [nextZ, h_out, hfg]
    exact ⟨hmaz, (hmem ⟨maz, hmaz⟩).mpr hamaz, .inr
      ⟨fun w hw => Fin.le_def.mpr (hperm w ▸ hle w.val w.isLt ((hmem w).mp hw)),
        fun w hw => Fin.le_def.mpr (hperm ⟨maz, hmaz⟩ ▸ hperm w ▸ hpm ▸
          hmin_all w.val w.isLt ((hmem w).mp hw))⟩⟩
  · simp only [nextZ, h_out, hfg]
    exact ⟨hmgz, (hmem ⟨mgz, hmgz⟩).mpr hamgz, .inl
      ⟨Fin.lt_def.mpr (hperm ⟨mgz, hmgz⟩ ▸ hpm' ▸ hpa), fun w hw hlt =>
        Fin.le_def.mpr (hperm ⟨mgz, hmgz⟩ ▸ hperm w ▸ hpm' ▸
          hmin_gt w.val w.isLt ((hmem w).mp hw) (hperm w ▸ Fin.lt_def.mp hlt))⟩⟩

/-- Exact correspondence between the pure circular-scan successor `nextZ` and
`DynamicMatching.roundMatchOpt π A B a`. -/
theorem scanCircleStepPure_spec {U' n' : ℕ} (π : DynamicMatching.RoundPerm U' n')
    (A : Finset (Fin U')) (B : Finset (Fin n')) (a : Fin U') (ha : a ∈ A)
    (act perm : ℕ → ℕ)
    (hact : ∀ z : Fin (U' + n'), act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B))
    (hperm : ∀ z : Fin (U' + n'), perm z.val = (π z).val) :
    let N := U' + n'
    let pa := (π (Fin.castAdd n' a)).val
    let out := (scanCircleStepPure act perm pa)^[N] ⟨0, 0, N, 0, N, 0⟩
    let nextZ := scanCircleNextIdx out
    (if h : U' ≤ nextZ then some (⟨nextZ - U', by
      have : nextZ < N := (scanCircleStepPure_nextZ_spec π A B a ha act perm hact hperm).1
      omega⟩ : Fin n') else none) = DynamicMatching.roundMatchOpt π A B a := by
  intro N pa out nextZ
  obtain ⟨hlt, hact_nz, hcw⟩ := scanCircleStepPure_nextZ_spec π A B a ha act perm hact hperm
  have hlt' : nextZ < U' + n' := hlt
  let nz : Fin (U' + n') := ⟨nextZ, hlt⟩
  ext b
  rw [DynamicMatching.roundMatchOpt_eq_some_iff]
  refine ⟨fun hif => ?_, fun ⟨_, hbB, hcw_b⟩ => ?_⟩
  · split_ifs at hif with hge
    cases Option.some.inj hif
    refine ⟨ha, hact_nz.elim
      (fun ⟨a', _, heq⟩ => absurd (congrArg Fin.val heq) (Nat.ne_of_gt (a'.isLt.trans_le hge)))
      fun ⟨b', hb', heq⟩ => (Fin.ext (Nat.eq_sub_of_add_eq' (congrArg Fin.val heq).symm) :
        b' = ⟨nextZ - U', by omega⟩) ▸ hb',
      (Fin.ext (Nat.add_sub_of_le hge).symm :
        nz = Fin.natAdd U' ⟨nextZ - U', by omega⟩).symm ▸ hcw⟩
  · have hbin : (∃ a' ∈ A, Fin.natAdd U' b = Fin.castAdd n' a') ∨
        (∃ b' ∈ B, Fin.natAdd U' b = Fin.natAdd U' b') := .inr ⟨b, hbB, rfl⟩
    have hp_eq : π nz = π (Fin.natAdd U' b) := by
      rcases hcw with ⟨h1, m1⟩ | ⟨M1, m1⟩ <;> rcases hcw_b with ⟨h2, m2⟩ | ⟨M2, m2⟩
      · exact le_antisymm (m1 _ hbin h2) (m2 _ hact_nz h1)
      · exact absurd h1 (not_lt_of_ge (M2 nz hact_nz))
      · exact absurd h2 (not_lt_of_ge (M1 _ hbin))
      · exact le_antisymm (m1 _ hbin) (m2 _ hact_nz)
    have hnz_val : nextZ = U' + b.val := congrArg Fin.val (π.injective hp_eq)
    rw [dite_eq_left (hnz_val ▸ Nat.le_add_right U' b.val)]
    exact congrArg some (Fin.ext (by simp only [hnz_val, Nat.add_sub_cancel_left]))

/-- Translates an active-flag function `act : ℕ → ℕ` for balls in `[0, U')` and bins in
`[U', U' + n')` into the `Finset` membership predicate required by
`scanCircleStepPure_nextZ_spec` and `scanCircleStepPure_spec`. -/
theorem round_act_mem_iff {U' n' : ℕ} (A : Finset (Fin U')) (B : Finset (Fin n'))
    {act : ℕ → ℕ}
    (hA : ∀ u : Fin U', act u.val = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin n', act (U' + b.val) = if b ∈ B then 1 else 0)
    (z : Fin (U' + n')) :
    act z.val = 1 ↔
      (if h : z.val < U' then (⟨z.val, h⟩ : Fin U') ∈ A else ⟨z.val - U', by omega⟩ ∈ B) := by
  cases z using Fin.addCases with
  | left a =>
    simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta, hA a]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨False.elim, fun ha => absurd ha h⟩
  | right b =>
    simp only [Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right U' b.val), ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta, hB b]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨False.elim, fun hb => absurd hb h⟩

end Cslib.DataStructure.Succinct

end
