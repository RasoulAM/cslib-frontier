/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
-- upstream: candidate

import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.RequestSharp

/-! A zero-start actual increment consumes the sharp no-overflow comparison at a positive
floor. This tests the weighted preloss/final-error conclusion with exact raw prefixes. -/

open Finset Cslib Matrix Cslib.LogSpaceDerandomization Cslib.RowCompression
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

namespace NormalizedAtomSharpTests

private lemma singleton_rank (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (d : Unit → ℝ) : kthLargest HP.K univ d = 0 := by
  apply le_antisymm _ kthLargest_nonneg
  apply le_of_not_gt
  intro h
  have hh := (lt_kthLargest_iff (rank_pos HP) (le_refl (0 : ℝ))).mp h
  have hc := card_filter_le (s := (univ : Finset Unit)) (p := fun y => 0 < d y)
  have hk := rank_gt_one HP
  simp only [card_univ, Fintype.card_unit] at hc
  omega

/-- An exact first raw prefix gives zero root discrepancy after actual positive-floor
compression, starting from the zero state. The true first entry can be arbitrarily large. -/
theorem exact_increment (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (D : ℝ) (hD : 0 ≤ D) :
    let scale := HP.η / 2
    let ζ := scale / 4
    let w : Unit → Fin 2 → ℝ := fun _ ν => if ν = 0 then D else ζ * (3/4 : ℝ)
    let a := iterate univ (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1)
      (fun _ => w) ⟨0, 0⟩ 1
    stateRootError (output HP ζ) univ HP.K a ⟨0, w⟩ () = 0 := by
  classical
  let scale := HP.η / 2
  let ζ := scale / 4
  let w : Unit → Fin 2 → ℝ := fun _ ν => if ν = 0 then D else ζ * (3/4 : ℝ)
  have hs : 0 < scale := half_pos HP.η_pos
  have hζ : 0 < ζ := div_pos hs (by norm_num)
  have hmargin : scale ≤ HP.η := by dsimp only [scale]; linarith [HP.η_pos]
  obtain ⟨_, hfun⟩ := exists_rowFunction HP hζ
  obtain ⟨Cf, _, hfinal⟩ := hfun.sharp_noOverflow (rank_pos HP) hs hmargin
  obtain ⟨Cp, _, hbound⟩ := hfinal scale hs le_rfl
  have hno : ∀ i < 1, stepThreshold univ (fun _ => HP.K) (fun _ => HP.K)
      (dyadicFloor scale 1) (fun _ => w) (⟨0, 0⟩ : State Unit) i ≤ dyadicFloor scale 1 i := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simp only [stepThreshold, inputRow, iterate_zero, zero_add, threshold, singleton_rank HP]
    rw [max_eq_left (dyadicFloor_nonneg hs.le 1 0),
      max_eq_right (dyadicFloor_nonneg hs.le 1 0)]
  have he (i : ℕ) (_hi : i < 1) (y : Unit) (_hy : y ∈ (univ : Finset Unit))
      (_hd : scale / 2 ≤ w y 0) :
      clippedError (w y 0) (w y 1) (uncompressedRow (fun _ => w) 0 (i+1) y) ≤ 0 := by
    have hi0 : i = 0 := by omega
    subst i
    have hw : uncompressedRow (fun _ => w) 0 1 y = w y := by
      funext ν
      simp only [uncompressedRow, sum_range_one, Pi.zero_apply, zero_add]
    rw [hw, clippedError_self (w y 0) (w y 1) (w y) rfl rfl]
  have hf : ∀ y ∈ (univ : Finset Unit),
      clippedError (w y 0) (w y 1) (uncompressedRow (fun _ => w) 0 1 y) ≤ 0 := by
    intro y hy
    have hw : uncompressedRow (fun _ => w) 0 1 y = w y := by
      funext ν
      simp only [uncompressedRow, sum_range_one, Pi.zero_apply, zero_add]
    rw [hw, clippedError_self (w y 0) (w y 1) (w y) rfl rfl]
  have hb := hbound univ (fun _ => HP.K) (fun _ => w) 0 w 1 hno
    (fun _ _ => hD) (fun _ => 0) (by intros; exact le_rfl) he 0 le_rfl hf () (mem_univ _)
  simp only [mul_zero, sum_const_zero, add_zero] at hb
  exact abs_nonpos_iff.mp hb

/-- Extracting `Cfinal` and `Cpre` once from `normalizedRequest_sharp_noOverflow` yields a single
pair of constants that instantiates both `(P = 2, J = 2, V = Fin 1)` and
`(P = 3, J = 3, V = Fin 4)`. -/
theorem uniform_noOverflow_two_instances (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    let scale := HP.η / 2
    let ζ := scale / 4
    let r2 : HierarchyParams.HierarchyTask.Request 0 (Fin 2) (ZMod 2) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    let r3 : HierarchyParams.HierarchyTask.Request 0 (Fin 3) (ZMod 3) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ Cfinal Cpre : ℝ, 0 ≤ Cfinal ∧ 0 ≤ Cpre ∧
      (∀ (σ : HierarchyParams.H4RankEnvironment.Environment 2 2) (x y : Fin 1),
        let s := ({z | r2.terminal.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2))
          σ ((fun _ : Fin 1 => (0 : ZMod 2)) z)} : Finset (Fin 1))
        y ∈ s →
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 2)
          (fun _ : Fin 1 => (0 : ZMod 2)) r2 0 0 σ x
        let a := iterate s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 0) (fun _ => 0)
          ⟨0, signals⟩ 0
        |(if r2.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2)) σ 0 then
            output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
          else 0) ^ (4⁻¹ : ℝ) -
          HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 2)
            (fun _ : Fin 1 => (0 : ZMod 2)) r2 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
            0 0 σ x y ^ (4⁻¹ : ℝ)| ≤
          Cpre * ∑ i ∈ range 0, dyadicFloor scale 0 i * (0 : ℝ) + Cfinal * 0) ∧
      (∀ (σ : HierarchyParams.H4RankEnvironment.Environment 3 3) (x y : Fin 4),
        let s := ({z | r3.terminal.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3))
          σ (z.val : ZMod 3)} : Finset (Fin 4))
        y ∈ s →
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 3)
          (fun v : Fin 4 => (v.val : ZMod 3)) r3 0 0 σ x
        let a := iterate s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 0) (fun _ => 0)
          ⟨0, signals⟩ 0
        |(if r3.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3)) σ
            (y.val : ZMod 3) then
            output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
          else 0) ^ (4⁻¹ : ℝ) -
          HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 3)
            (fun v : Fin 4 => (v.val : ZMod 3)) r3 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
            0 0 σ x y ^ (4⁻¹ : ℝ)| ≤
          Cpre * ∑ i ∈ range 0, dyadicFloor scale 0 i * (0 : ℝ) + Cfinal * 0) := by
  classical
  let scale := HP.η / 2
  let ζ := scale / 4
  have hs : 0 < scale := half_pos HP.η_pos
  have hζ : 0 < ζ := div_pos hs (by norm_num)
  have hmargin : scale ≤ HP.η := by dsimp only [scale]; linarith [HP.η_pos]
  obtain ⟨Cf, hCf, hno⟩ :=
    HierarchyParams.H4RankEnvironment.normalizedRequest_sharp_noOverflow HP hζ hs hmargin
  obtain ⟨Cp, hCp, hbound⟩ := hno scale hs le_rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Cf, Cp, hCf, hCp, fun σ x y hy => ?_, fun σ x y hy => ?_⟩
  · exact hbound (P := 2) (J := 2) (V := Fin 1) (0 : ZMod 2) (fun _ => 0)
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
      0 0 0 0 σ x (fun _ => HP.K) (fun _ => 0) 0
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun _ _ => by simp only [Pi.zero_apply,
        Matrix.zero_apply, zero_div, le_rfl])
      (fun _ => 0) (fun _ _ => le_rfl) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      0 le_rfl (fun _ _ => by simp only [uncompressedRow, sum_range_zero, add_zero,
        clippedError_self, le_rfl])
      y hy
  · exact hbound (P := 3) (J := 3) (V := Fin 4) (0 : ZMod 3) (fun v => (v.val : ZMod 3))
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
      0 0 0 0 σ x (fun _ => HP.K) (fun _ => 0) 0
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun _ _ => by simp only [Pi.zero_apply,
        Matrix.zero_apply, zero_div, le_rfl])
      (fun _ => 0) (fun _ _ => le_rfl) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      0 le_rfl (fun _ _ => by simp only [uncompressedRow, sum_range_zero, add_zero,
        clippedError_self, le_rfl])
      y hy

private lemma fullRate_firstOverflow {P J : ℕ} [Fact P.Prime] {V : Type} [Fintype V]
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (hK : HP.K ≤ Fintype.card V)
    (ζ : ℝ) {scale : ℝ} (hs : 0 < scale)
    (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyParams.HierarchyTask.Request 0 (Fin J) (ZMod P)) (hrate : r.terminal.rate = 1)
    (σ : HierarchyParams.H4RankEnvironment.Environment P J) (x : V) :
    let s := ({z | r.terminal.retains (HierarchyParams.H4RankEnvironment.channels D) σ
      (ident z)} : Finset V)
    let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ D ident r
      (fun _ _ _ => scale) 0 σ x
    s = univ ∧
      IsFirstOverflow s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1) 0
        ⟨0, signals⟩ 0 := by
  classical
  have hs_univ :
      ({z | r.terminal.retains (HierarchyParams.H4RankEnvironment.channels D) σ
        (ident z)} : Finset V) = univ := by
    ext z
    simp only [mem_filter, mem_univ, true_and, iff_true,
      HierarchyParams.CorrectionRowTask.Channel.retains,
      HierarchyParams.H4RankEnvironment.channels, hrate,
      HierarchyParams.H4RankEnvironment.semanticSide, Real.one_rpow, mul_one, Nat.ceil_natCast]
    exact HierarchyParams.H4RankEnvironment.full_retains _ _
  refine ⟨hs_univ, fun _ hi => (Nat.not_lt_zero _ hi).elim, ?_⟩
  have hfloor_lt : dyadicFloor scale 1 0 < scale := by
    simp only [dyadicFloor, dyadicSlack, Nat.zero_add, Nat.sub_self, pow_zero, pow_one]
    linarith
  have hcard : HP.K ≤ #{y ∈ ({z | r.terminal.retains
      (HierarchyParams.H4RankEnvironment.channels D) σ (ident z)} : Finset V) |
      dyadicFloor scale 1 0 < entrySize (HierarchyParams.H4RankEnvironment.requestSignals
        ζ D ident r (fun _ _ _ => scale) 0 σ x y)} := by
    rw [hs_univ, filter_true_of_mem, card_univ]
    · exact hK
    · intro y _
      refine hfloor_lt.trans_le ?_
      have h0 : HierarchyParams.H4RankEnvironment.requestSignals ζ D ident r
          (fun _ _ _ => scale) 0 σ x y 0 = scale := by
        simp only [HierarchyParams.H4RankEnvironment.requestSignals, ↓reduceIte, hrate, div_one]
      exact h0.symm.trans_le (apply_le_entrySize _ 0)
  have hrank := (lt_kthLargest_iff (rank_pos HP) (dyadicFloor_nonneg hs.le 1 0)).mpr hcard
  refine hrank.trans_le ?_
  simp only [stepThreshold, inputRow, iterate_zero, Pi.zero_apply, add_zero, threshold]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Extracting `Ctail` and `Cpre` once from `normalizedRequest_sharp_firstOverflow` yields a single
pair of constants that applies to genuinely inhabited first-overflow configurations on both
`(P = 2, J = 2, V = Fin HP.K)` and `(P = 3, J = 3, V = Fin (HP.K + 1))`. -/
theorem uniform_firstOverflow_two_instances (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    let scale := min (HP.η / 2) (HP.toHierarchyParams.atomCap / 10000)
    let ζ := scale / 4
    let r2 : HierarchyParams.HierarchyTask.Request 0 (Fin 2) (ZMod 2) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    let r3 : HierarchyParams.HierarchyTask.Request 0 (Fin 3) (ZMod 3) :=
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nonempty (HierarchyParams.H4RankEnvironment.Environment 2 2) ∧
    Nonempty (HierarchyParams.H4RankEnvironment.Environment 3 3) ∧
    Nonempty (Fin HP.K) ∧
    ∃ Ctail Cpre : ℝ, 0 ≤ Ctail ∧ 0 ≤ Cpre ∧
      (∀ (σ : HierarchyParams.H4RankEnvironment.Environment 2 2) (x : Fin HP.K),
        let s := ({z | r2.terminal.retains
          (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2))
          σ ((fun _ : Fin HP.K => (0 : ZMod 2)) z)} : Finset (Fin HP.K))
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 2)
          (fun _ : Fin HP.K => (0 : ZMod 2)) r2 (fun _ _ _ => scale) 0 σ x
        let a := iterate s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1) 0
          ⟨0, signals⟩ 1
        IsFirstOverflow s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1) 0
          ⟨0, signals⟩ 0 ∧
        ∀ (ε : ℕ → ℝ), (∀ i < 1, 0 ≤ ε i) → ∀ y : Fin HP.K,
          y ∈ s ∧
          |(if r2.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2))
              σ 0 then
              output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
            else 0) ^ (4⁻¹ : ℝ) -
            HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 2)
              (fun _ : Fin HP.K => (0 : ZMod 2)) r2 HP.toHierarchyParams.atomCutoff HP.ρ HP.K
              (fun _ _ _ => scale) 0 σ x y ^ (4⁻¹ : ℝ)| ≤
            Cpre * ∑ i ∈ range 0, dyadicFloor scale 1 i * ε i +
              Ctail * ∑ i ∈ Ico 0 1, 28 ^ (1 - i) * ε i) ∧
      (∀ (σ : HierarchyParams.H4RankEnvironment.Environment 3 3) (x : Fin (HP.K + 1)),
        let s := ({z | r3.terminal.retains
          (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3))
          σ (z.val : ZMod 3)} : Finset (Fin (HP.K + 1)))
        let signals := HierarchyParams.H4RankEnvironment.requestSignals ζ (0 : ZMod 3)
          (fun v : Fin (HP.K + 1) => (v.val : ZMod 3)) r3 (fun _ _ _ => scale) 0 σ x
        let a := iterate s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1) 0
          ⟨0, signals⟩ 1
        IsFirstOverflow s (fun _ => HP.K) (fun _ => HP.K) (dyadicFloor scale 1) 0
          ⟨0, signals⟩ 0 ∧
        ∀ (ε : ℕ → ℝ), (∀ i < 1, 0 ≤ ε i) → ∀ y : Fin (HP.K + 1),
          y ∈ s ∧
          |(if r3.usage.retains (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3))
              σ (y.val : ZMod 3) then
              output HP ζ (a.row y 0) (a.row y 1) (firstRank s HP.K a.defaultValue a.row)
            else 0) ^ (4⁻¹ : ℝ) -
            HierarchyParams.H4RankEnvironment.normalizedRequest (0 : ZMod 3)
              (fun v : Fin (HP.K + 1) => (v.val : ZMod 3)) r3 HP.toHierarchyParams.atomCutoff
              HP.ρ HP.K (fun _ _ _ => scale) 0 σ x y ^ (4⁻¹ : ℝ)| ≤
            Cpre * ∑ i ∈ range 0, dyadicFloor scale 1 i * ε i +
              Ctail * ∑ i ∈ Ico 0 1, 28 ^ (1 - i) * ε i) := by
  classical
  let scale := min (HP.η / 2) (HP.toHierarchyParams.atomCap / 10000)
  let ζ := scale / 4
  have hatom_pos : 0 < HP.toHierarchyParams.atomCap :=
    lt_trans HP.θ_pos (lt_of_lt_of_le HP.θ_lt_θ₂
      ((le_max_right _ _).trans HP.toHierarchyParams.atomCap_gt.le))
  have hs : 0 < scale := lt_min (half_pos HP.η_pos) (by positivity)
  have hζ : 0 < ζ := div_pos hs (by norm_num)
  have hmargin : scale ≤ HP.η := (min_le_left _ _).trans (by linarith [HP.η_pos])
  have hsmall : ζ ≤ scale / 2 := by dsimp only [ζ]; linarith
  have hcapscale : scale ≤ HP.toHierarchyParams.atomCap / 10000 := min_le_right _ _
  obtain ⟨Ct, hCt, hfo⟩ := HierarchyParams.H4RankEnvironment.normalizedRequest_sharp_firstOverflow
    HP hζ hs hmargin hsmall hcapscale
  obtain ⟨Cp, hCp, hbound⟩ := hfo scale hs le_rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨inferInstance, inferInstance, ⟨⟨0, rank_pos HP⟩⟩, Ct, Cp, hCt, hCp, fun σ x => ?_,
    fun σ x => ?_⟩
  · have ⟨hs_univ, hover⟩ := fullRate_firstOverflow (P := 2) (J := 2) (V := Fin HP.K) HP
      (by simp only [Fintype.card_fin, le_rfl]) ζ hs (0 : ZMod 2) (fun _ => 0)
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ rfl σ x
    refine ⟨hover, fun ε hε y => ?_⟩
    have hy : y ∈ ({z | (⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ :
        HierarchyParams.HierarchyTask.Request 0 (Fin 2) (ZMod 2)).terminal.retains
        (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 2)) σ 0} : Finset (Fin HP.K)) := by
      rw [hs_univ]
      exact mem_univ y
    refine ⟨hy, hbound (P := 2) (J := 2) (V := Fin HP.K) (0 : ZMod 2) (fun _ => 0)
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
      (fun _ _ _ => scale) 0 (fun _ _ _ => scale) 0 σ x (fun _ => HP.K) 0 1 0 Nat.zero_lt_one
      hover (fun _ _ => by simp only [div_one]; exact hs.le)
      (fun _ _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ _ => le_rfl) ε hε
      (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      (fun i _ hi y _ => by
        simp only [uncompressedRow, Pi.zero_apply, sum_const_zero, add_zero, clippedError_self]
        exact hε i hi)
      y hy⟩
  · have ⟨hs_univ, hover⟩ := fullRate_firstOverflow (P := 3) (J := 3) (V := Fin (HP.K + 1)) HP
      (by simp only [Fintype.card_fin]; omega) ζ hs (0 : ZMod 3) (fun v => (v.val : ZMod 3))
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ rfl σ x
    refine ⟨hover, fun ε hε y => ?_⟩
    have hy : y ∈ ({z | (⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ :
        HierarchyParams.HierarchyTask.Request 0 (Fin 3) (ZMod 3)).terminal.retains
        (HierarchyParams.H4RankEnvironment.channels (0 : ZMod 3)) σ
        (z.val : ZMod 3)} : Finset (Fin (HP.K + 1))) := by
      rw [hs_univ]
      exact mem_univ y
    refine ⟨hy, hbound (P := 3) (J := 3) (V := Fin (HP.K + 1)) (0 : ZMod 3)
      (fun v => (v.val : ZMod 3))
      ⟨.row 0 .base, ⟨0, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩⟩ ⟨by decide, rfl, rfl⟩
      (fun _ _ _ => scale) 0 (fun _ _ _ => scale) 0 σ x (fun _ => HP.K) 0 1 0 Nat.zero_lt_one
      hover (fun _ _ => by simp only [div_one]; exact hs.le)
      (fun _ _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ _ => le_rfl) ε hε
      (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      (fun i _ hi y _ => by
        simp only [uncompressedRow, Pi.zero_apply, sum_const_zero, add_zero, clippedError_self]
        exact hε i hi)
      y hy⟩

end NormalizedAtomSharpTests
