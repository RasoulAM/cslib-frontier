/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Checker
public import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Basic
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.FinCases

/-!
# A checker for conditional temporal networks with uncertain durations

`CSTNU.isControllable` checks whether a conditional network with uncertain durations, and integers
as bounds, is well-formed (`CSTNU.WellFormed`) and has a viable dynamic strategy. On ill-formed
networks it returns `none`; on well-formed networks it turns the durations into observations
(`CSTNU.toConditional`) and runs the checker for conditional networks (`CSTN.isConsistent`),
returning `some true` or `some false`.

This is Algorithm 1 of [HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete] (Section 5),
guarded by a decidable well-formedness check, with the differences described
in `ConditionalUncertainty.Reduction` and `Conditional.Checker`. The program takes numbered
time-points, propositions and links. The source has real numbers as bounds. Here the answer also
holds for integer multiples of one positive number, and for real times.
There is no claim about the running time.

## Main definitions

* `CSTNU.scale`: scales integer bounds by a group element.
* `CSTNU.isControllable`: decides dynamic controllability on well-formed integer-bounded networks,
  returning `none` when the network is not well-formed.

## Main results

* `CSTNU.isControllable_eq_none_iff`, `CSTNU.isControllable_eq_some_iff_scale`,
  `CSTNU.isControllable_eq_some_iff`: full specification of `CSTNU.isControllable`.
* `CSTNU.isControllable_iff_scale`, `CSTNU.isControllable_iff`: `CSTNU.isControllable` returns
  `some true` if and only if the network is well-formed and dynamically controllable.

## References

* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete]
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

namespace CSTNU

section Scale

variable {V P K G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The network with the bounds of `N` as multiples of `g`. -/
@[expose] def scale (N : CSTNU V P K ℤ) (g : G) : CSTNU V P K G where
  toCSTN := N.toCSTN.scale g
  act := N.act
  tgt := N.tgt
  lower k := N.lower k • g
  upper k := N.upper k • g

private theorem WellFormed.scale {N : CSTNU V P K ℤ} (hN : N.WellFormed) {g : G} (hg : 0 < g) :
    (N.scale g).WellFormed where
  obs_injective := hN.obs_injective
  tgt_injective := hN.tgt_injective
  obs_ne_tgt := hN.obs_ne_tgt
  lower_pos k := by
    change 0 < N.lower k • g
    simpa using zsmul_left_strictMono hg (hN.lower_pos k)
  lower_le_upper k := zsmul_le_zsmul_left hg.le (hN.lower_le_upper k)

/-- The conversion does not depend on the unit of time. -/
private theorem toConditional_scale [DecidableEq V] [DecidableEq K] [Fintype P]
    [Fintype K] {N : CSTNU V P K ℤ} {g : G} (hg : 0 < g) :
    (N.scale g).toConditional = N.toConditional.scale g := by
  have hm : Monotone (WithTop.map fun z : ℤ => z • g) :=
    WithTop.monotone_map_iff.mpr (zsmul_left_strictMono hg).monotone
  simp only [toConditional, scale, CSTN.scale, CSTN.mk.injEq, true_and]
  funext x y l
  rcases x with i | k <;> rcases y with j | k' <;>
    simp only [apply_ite (WithTop.map fun z : ℤ => z • g), hm.map_inf, sub_smul, neg_smul,
      ← WithTop.coe_zero, WithTop.map_coe, WithTop.map_top, zero_smul] <;>
    congr!

end Scale

variable {n k m : ℕ}

/-- Decides whether a numbered network satisfies `WellFormed`. -/
private def isWellFormed (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) : Bool :=
  decide ((∀ i : Fin m, 0 < N.lower i ∧ N.lower i ≤ N.upper i) ∧
    (∀ p q : Fin k, N.obs p = N.obs q → p = q) ∧
    (∀ i j : Fin m, N.tgt i = N.tgt j → i = j) ∧
    (∀ p : Fin k, ∀ i : Fin m, N.obs p ≠ N.tgt i))

private theorem isWellFormed_iff {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} :
    N.isWellFormed = true ↔ N.WellFormed := by
  simp only [isWellFormed, decide_eq_true_eq]
  exact ⟨fun ⟨hlu, ho, ht, hne⟩ => ⟨⟨fun i => (hlu i).1, fun i => (hlu i).2, ht⟩, ho, hne⟩,
    fun h => ⟨fun i => ⟨h.lower_pos i, h.lower_le_upper i⟩, h.obs_injective, h.tgt_injective,
      h.obs_ne_tgt⟩⟩

/-- Checks whether a well-formed network with whole numbers as bounds has a viable dynamic strategy
(`isControllable_iff`), returning `none` if the network is not well-formed
(`isControllable_eq_none_iff`). -/
def isControllable (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) : Option Bool :=
  if N.isWellFormed then
    some (N.toConditional.relabel finSumFinEquiv finSumFinEquiv).isConsistent
  else
    none

/-- The checker returns `none` if and only if the network is not well-formed. -/
theorem isControllable_eq_none_iff {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} :
    N.isControllable = none ↔ ¬ N.WellFormed := by
  unfold isControllable
  split_ifs with hw
  · simp [isWellFormed_iff.mp hw]
  · simp [← isWellFormed_iff, hw]

/-- **The program is correct** for times in any linearly ordered commutative group, and bounds that
are multiples of one positive `g`: it returns `some b` exactly when the network is well-formed and
`b` records whether the scaled network has a viable dynamic strategy. -/
theorem isControllable_eq_some_iff_scale {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} {g : G} (hg : 0 < g)
    {b : Bool} :
    N.isControllable = some b ↔
      N.WellFormed ∧ (b = true ↔ ∃ h, (N.scale g).IsDynamicallyControllable h) := by
  unfold isControllable
  split_ifs with hw
  · have hN : N.WellFormed := isWellFormed_iff.mp hw
    have ho : Function.Injective (N.toConditional.relabel finSumFinEquiv finSumFinEquiv).obs :=
      finSumFinEquiv.injective.comp
        ((hN.obs_injective.sumMap Function.injective_id).comp finSumFinEquiv.symm.injective)
    have hiff : (N.toConditional.relabel finSumFinEquiv finSumFinEquiv).isConsistent = true ↔
        ∃ h, (N.scale g).IsDynamicallyControllable h := by
      rw [CSTN.isConsistent_iff_scale ho hg]
      refine exists_congr fun h => ?_
      rw [← toConditional_iff (hN.scale hg), toConditional_scale hg]
      exact CSTN.isDynamicallyConsistent_relabel_iff (N := N.toConditional.scale g)
    simp only [Option.some.injEq, hN, true_and, ← hiff]
    exact eq_comm.trans Bool.eq_iff_iff
  · simp [← isWellFormed_iff, hw]

/-- **The program is correct** for whole numbers: it returns `some b` exactly when the network is
well-formed and `b` records whether there is a viable dynamic strategy. -/
theorem isControllable_eq_some_iff {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} {b : Bool} :
    N.isControllable = some b ↔
      N.WellFormed ∧ (b = true ↔ ∃ h, N.IsDynamicallyControllable h) := by
  have h₁ : N.scale (1 : ℤ) = N := by
    obtain ⟨⟨z, o, c⟩, a, t, l, u⟩ := N
    simp only [scale, CSTN.scale, smul_eq_mul, mul_one]
    congr
    funext x y l
    exact congrFun WithTop.map_id _
  simpa only [h₁] using isControllable_eq_some_iff_scale (N := N) (g := (1 : ℤ)) one_pos (b := b)

/-- For times in any linearly ordered commutative group and bounds that are multiples of one
positive `g`, the checker returns `some true` exactly when the network is well-formed and the
scaled network has a viable dynamic strategy. -/
theorem isControllable_iff_scale {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} {g : G} (hg : 0 < g) :
    N.isControllable = some true ↔
      N.WellFormed ∧ ∃ h, (N.scale g).IsDynamicallyControllable h := by
  simpa using isControllable_eq_some_iff_scale (N := N) hg (b := true)

/-- For whole numbers, the checker returns `some true` exactly when the network is well-formed and
has a viable dynamic strategy. -/
theorem isControllable_iff {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} :
    N.isControllable = some true ↔ N.WellFormed ∧ ∃ h, N.IsDynamicallyControllable h := by
  simpa using isControllable_eq_some_iff (N := N) (b := true)

/-! ### Examples -/

/-- `1` is the end of a link of duration 1 to 3 from `0`. The observation `2` is made exactly `d`
after the end. -/
private def report (d : ℤ) : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![2]
  con x y l :=
    if x = 1 ∧ y = 2 ∧ l 0 = none then (d : WithTop ℤ)
    else if x = 2 ∧ y = 1 ∧ l 0 = none then ((-d : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

private theorem report_wellFormed (d : ℤ) : (report d).WellFormed :=
  ⟨⟨fun _ => by simp [report], fun _ => by simp [report], fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp [report]⟩

/-- The end can be reported when it happens. -/
private example : (report 0).isControllable = some true := by
  refine isControllable_iff.mpr ⟨report_wellFormed 0, 3,
    fun ω => ⟨fun _ => ![0, ω 0, ω 0], fun _ _ => 0⟩, ⟨fun ω hω => ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩,
    ⟨fun _ _ _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩⟩
  · have := (hω 0).1
    intro _ x
    fin_cases x <;> simp_all [report] <;> lia
  · have := (hω 0).2
    intro _ x
    fin_cases x <;> simp_all [report]
  · intro s x y l _
    fin_cases x <;> fin_cases y <;> by_cases h : l 0 = none <;> simp [report, h]
  · intro ω _ _ k
    fin_cases k
    simp [report]
  · intro ω _ s p q h
    rw [Subsingleton.elim p q] at h
    exact absurd h (lt_irrefl _)
  · intro s₁ s₂ ω₁ _ ω₂ _ x hx _ hD
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨0, rfl⟩ hx
    · have := ((Set.ext_iff.mp hD (0, ω₁ 0)).mp (by simp [STNU.history, report])).2
      exact ⟨by simpa [report] using this, rfl⟩

/-- It cannot be announced: with the durations 1 and 3, nothing is known at the time `0`. -/
private example : (report (-1)).isControllable = some false := by
  refine isControllable_eq_some_iff.mpr ⟨report_wellFormed _, ?_⟩
  simp only [Bool.false_eq_true, false_iff]
  rintro ⟨h, σ, hv, hd⟩
  have mem : ∀ d : ℤ, 1 ≤ d → d ≤ 3 → (fun _ => d) ∈ {ω | (report (-1)).links.IsSituation ω} :=
    fun d h₁ h₂ k => by fin_cases k; exact ⟨h₁, h₂⟩
  have t : ∀ d : ℤ, 1 ≤ d → d ≤ 3 → (σ fun _ => d).time (fun _ => true) 0 = 0 ∧
      (σ fun _ => d).time (fun _ => true) 1 = d ∧ (σ fun _ => d).time (fun _ => true) 2 = d - 1 :=
    fun d h₁ h₂ => by
      have hω := mem d h₁ h₂
      have z : (σ fun _ => d).time (fun _ => true) 0 = 0 := (hv.viable _ hω).zero _
      have e : (σ fun _ => d).time (fun _ => true) 1 = (σ fun _ => d).time (fun _ => true) 0 + d :=
        hv.follows _ hω _ 0
      have a : (σ fun _ => d).time (fun _ => true) 2 ≤ (σ fun _ => d).time (fun _ => true) 1 + -1 :=
        WithTop.coe_le_coe.mp
          ((hv.viable _ hω).meets (fun _ => true) 1 2 (fun _ => none) (by simp [CSTN.Sat]))
      have b : (σ fun _ => d).time (fun _ => true) 1 ≤ (σ fun _ => d).time (fun _ => true) 2 + 1 :=
        WithTop.coe_le_coe.mp
          ((hv.viable _ hω).meets (fun _ => true) 2 1 (fun _ => none) (by simp [CSTN.Sat]))
      lia
  have t₁ := t 1 le_rfl (by lia)
  have t₃ := t 3 (by lia) le_rfl
  have := (hd.dynamic (fun _ => true) (fun _ => true) _ (mem 1 le_rfl (by lia)) _
    (mem 3 (by lia) le_rfl) 2 (by simp [STNU.IsContingent, report]) ?_ ?_).1
  · lia
  · ext ⟨p, b⟩
    rw [Subsingleton.elim p 0]
    constructor
    · rintro ⟨_, _, hlt⟩
      exact absurd hlt
        (CSTN.pos_obs (report_wellFormed (-1)).obs_injective _ 0 ▸ lt_irrefl _)
    · rintro ⟨_, hle, _⟩
      exact absurd (t₃.2.2.symm.trans_le (hle.trans t₁.2.2.le)) (by decide)
  · ext ⟨k, d⟩
    fin_cases k
    simp [STNU.history, report, t₁, t₃]

/-- `1` is the end of a link of duration 1 to 3 from `0`, where `p` is observed. If `p` is true, `2`
comes with the end, and otherwise at `0`. -/
private def follow : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l :=
    if (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) ∧ l 0 = some true then 0
    else if x = 0 ∧ y = 2 ∧ l 0 = some false then 0 else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

/-- The strategy uses the observation and the duration. -/
private example : follow.isControllable = some true := by
  have hw : follow.WellFormed := ⟨⟨fun _ => by simp [follow], fun _ => by simp [follow],
    fun _ _ _ => Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ => by simp [follow]⟩
  refine isControllable_iff.mpr ⟨hw, 3,
    fun ω => ⟨fun s => ![0, ω 0, if s 0 then ω 0 else 0], fun _ _ => 0⟩,
    ⟨fun ω hω => ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩,
    ⟨fun _ _ _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩⟩
  · have := (hω 0).1
    intro s x
    fin_cases x <;> cases h : s 0 <;> simp_all [follow] <;> lia
  · have := (hω 0).2
    intro s x
    fin_cases x <;> cases h : s 0 <;> simp_all [follow]
  · intro s x y l hl
    have := hl 0
    fin_cases x <;> fin_cases y <;> rcases h : l 0 with _ | _ | _ <;> simp_all [follow]
  · intro ω _ _ k
    fin_cases k
    simp [follow]
  · intro ω _ s p q h
    rw [Subsingleton.elim p q] at h
    exact absurd h (lt_irrefl _)
  · intro s₁ s₂ ω₁ h₁ ω₂ _ x hx hH hD
    have h0 : 1 ≤ ω₁ 0 := (h₁ 0).1
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨0, rfl⟩ hx
    · have hs : s₁ 0 = s₂ 0 := ((Set.ext_iff.mp hH (0, s₁ 0)).mp ⟨rfl, by
        cases h : s₁ 0 <;> simp [follow, h]; lia, by simp [CSTN.pos, follow]⟩).1
      cases h : s₁ 0 with
      | false => simp [h, ← hs, CSTN.pos, follow]
      | true =>
        have := ((Set.ext_iff.mp hD (0, ω₁ 0)).mp (by simp [STNU.history, follow, h])).2
        exact ⟨by simpa [follow, h, ← hs] using this, by simp [CSTN.pos, follow]⟩

/-- Boundary witness showing `0 < g` in `isControllable_eq_some_iff_scale` and
`isControllable_iff_scale` cannot be weakened to `0 ≤ g`: scaling an uncontrollable well-formed
network by `g = 0` collapses all bounds and durations to `0`, making the scaled network
dynamically controllable at horizon `0` even though `isControllable = some false`. -/
private example :
    let N : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ := {
      zero := 0
      obs := Fin.elim0
      con := fun x y _ => if x = 0 ∧ y = 1 then ((1 : ℤ) : WithTop ℤ) else ⊤
      act := ![0]
      tgt := ![1]
      lower := ![1]
      upper := ![2]
    }
    N.WellFormed ∧ N.isControllable = some false ∧
      (N.scale (0 : ℤ)).IsDynamicallyControllable 0 := by
  intro N
  have hw : N.WellFormed :=
    ⟨⟨fun _ => by simp [N], fun _ => by simp [N], fun _ _ _ => Subsingleton.elim _ _⟩,
      fun p => p.elim0, fun p => p.elim0⟩
  have hnot : ¬ ∃ h, N.IsDynamicallyControllable h := by
    rintro ⟨h, σ, hv, _⟩
    have hω : (fun _ : Fin 1 => (2 : ℤ)) ∈ {ω | N.links.IsSituation ω} :=
      fun k => by fin_cases k; decide
    have hf : (σ fun _ => 2).time Fin.elim0 1 = (σ fun _ => 2).time Fin.elim0 0 + 2 := by
      simpa [N] using hv.follows _ hω Fin.elim0 0
    have hm : (σ fun _ => 2).time Fin.elim0 1 ≤ (σ fun _ => 2).time Fin.elim0 0 + 1 :=
      WithTop.coe_le_coe.mp (by
        simpa [N] using (hv.viable _ hω).meets Fin.elim0 0 1 (fun _ => none) fun p => p.elim0)
    omega
  refine ⟨hw, isControllable_eq_some_iff.mpr ⟨hw, by simpa using hnot⟩,
    fun _ => ⟨fun _ _ => 0, fun _ => Fin.elim0⟩,
    ⟨fun _ _ => ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ x y _ _ => ?_⟩,
      fun ω hω _ k => ?_⟩,
    ⟨fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0,
      fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, by simp [CSTN.pos]⟩⟩⟩
  · fin_cases x <;> fin_cases y <;> simp [scale, CSTN.scale, N]
  · have hk := hω k
    fin_cases k
    dsimp [links, STNU.IsSituation, scale, N] at hk ⊢
    omega

/-- A 5-vertex, 0-proposition, 2-link network over `ℤ` with `[0, 1]` durations (`0 = lower < upper`,
injective `obs`, injective `tgt`, `obs_ne_tgt`) that is dynamically controllable at horizon `3` yet
violates `0 < lower`. -/
private def overlapZ : CSTNU (Fin 5) (Fin 0) (Fin 2) ℤ where
  zero := 4
  obs := Fin.elim0
  con x y _ :=
    if x = 2 ∧ y = 0 then (-1 : ℤ)
    else if x = 3 ∧ y = 2 then (1 : ℤ)
    else ⊤
  act := ![1, 0]
  tgt := ![2, 3]
  lower := ![0, 0]
  upper := ![1, 1]

/-- `overlapZ` (`0 = lower < upper`) has a non-empty situation set and a constructive dynamic
strategy over `ℤ` at horizon `3`, yet `isControllable` rejects it as `none` because `0 < lower`
fails. -/
private example :
    ((![0, 0] : Fin 2 → ℤ) ∈ {ω | overlapZ.links.IsSituation ω}) ∧
    overlapZ.IsDynamicallyControllable 3 ∧
    ¬ overlapZ.WellFormed ∧
    overlapZ.isControllable = none := by
  have hnotwf : ¬ overlapZ.WellFormed := fun h => by
    have := h.lower_pos 0
    simp [overlapZ] at this
  refine ⟨fun k => by fin_cases k <;> decide, ?_, hnotwf, isControllable_eq_none_iff.mpr hnotwf⟩
  let start (ω : Fin 2 → ℤ) : ℤ := if ω 0 = 0 ∧ ω 1 = 0 then 0 else 1
  let σ (ω : Fin 2 → ℤ) : CSTN.Strategy (Fin 5) (Fin 0) ℤ :=
    ⟨fun _ => ![start ω, 1 + ω 1, 1 + ω 1 + ω 0, start ω + ω 1, 0], fun _ => Fin.elim0⟩
  refine ⟨σ, ⟨fun ω hω => ?_, fun ω _ _ k => by fin_cases k <;> simp [σ, overlapZ]⟩,
    ⟨fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0, ?_⟩⟩
  · have h01 : (ω 0 = 0 ∨ ω 0 = 1) ∧ (ω 1 = 0 ∨ ω 1 = 1) := by
      have h0 := hω 0
      have h1 := hω 1
      dsimp [links, STNU.IsSituation, overlapZ] at h0 h1
      omega
    obtain ⟨h0, h1⟩ := h01
    refine ⟨fun _ => rfl, fun _ x => ?_, fun _ x => ?_, fun _ x y _ _ => ?_⟩
    · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases x <;>
        simp [σ, start, h0, h1]
    · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases x <;>
        simp [σ, start, h0, h1]
    · by_cases h20 : x = 2 ∧ y = 0
      · obtain ⟨rfl, rfl⟩ := h20
        simp only [overlapZ, and_self, ↓reduceIte]
        exact WithTop.coe_le_coe.mpr (by
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [σ, start, h0, h1])
      · by_cases h32 : x = 3 ∧ y = 2
        · obtain ⟨rfl, rfl⟩ := h32
          simp only [overlapZ, show ¬ ((3 : Fin 5) = 2 ∧ (2 : Fin 5) = 0) by decide,
            ↓reduceIte, and_self]
          exact WithTop.coe_le_coe.mpr (by
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [σ, start, h0, h1])
        · simp [overlapZ, h20, h32]
  · intro s₁ s₂ ω₁ _ ω₂ _ x hx _ hlink
    refine ⟨?_, by simp [CSTN.pos]⟩
    have hmem (k : Fin 2) (d : ℤ) := Set.ext_iff.mp hlink (k, d)
    simp only [STNU.history, Set.mem_ofPred_eq, STNU.Reaction.seen_instantaneous,
      overlapZ] at hmem
    fin_cases x
    · by_cases hc1 : ω₁ 0 = 0 ∧ ω₁ 1 = 0 <;> by_cases hc2 : ω₂ 0 = 0 ∧ ω₂ 1 = 0
      · simp [σ, start, hc1, hc2]
      · have h0 := (hmem 1 0).mp (by simp [σ, start, hc1])
        have h21 : ω₂ 1 = 0 := by simpa [σ] using h0.2
        have h20 : ω₂ 0 ≠ 0 := fun h => hc2 ⟨h, h21⟩
        have hle : (1 : ℤ) ≤ 0 := by simpa [σ, start, hc1, h20, h21] using h0.1
        omega
      · have h10 : ω₁ 0 = 0 := by
          simpa [σ] using ((hmem 0 0).mpr (by simp [σ, start, hc1, hc2])).2
        have h11 : ω₁ 1 = 0 := by
          simpa [σ] using ((hmem 1 0).mpr (by simp [σ, start, hc1, hc2])).2
        exact (hc1 ⟨h10, h11⟩).elim
      · simp [σ, start, hc1, hc2]
    · have hle1 : (σ ω₁).time s₁ 3 ≤ (σ ω₁).time s₁ 1 := by
        dsimp [σ, start]
        split_ifs <;> omega
      have h21 : ω₂ 1 = ω₁ 1 := by simpa [σ] using ((hmem 1 (ω₁ 1)).mp ⟨hle1, by simp [σ]⟩).2
      simp [σ, h21]
    · exact (hx ⟨0, rfl⟩).elim
    · exact (hx ⟨1, rfl⟩).elim
    · rfl

/-- Inverted link bounds (`upper < lower`) leave the situation set empty, so dynamic controllability
holds vacuously for every horizon `h : ℤ`, yet `isControllable` rejects the network with `none`. -/
private example :
    let N : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ := {
      zero := 0
      obs := Fin.elim0
      con := fun _ _ _ => ⊤
      act := ![0]
      tgt := ![1]
      lower := ![3]
      upper := ![1]
    }
    (∀ h : ℤ, N.IsDynamicallyControllable h) ∧ ¬ N.WellFormed ∧ N.isControllable = none := by
  intro N
  have hempty : ∀ ω : Fin 1 → ℤ, ¬ N.links.IsSituation ω := fun ω hω => by
    have h0 := hω 0
    dsimp [links, N] at h0
    omega
  have hnotwf : ¬ N.WellFormed := fun h => by
    have := h.lower_le_upper 0
    simp [N] at this
  refine ⟨fun h => ⟨fun _ => ⟨fun _ _ => 0, fun _ => Fin.elim0⟩,
    ⟨fun ω hω => (hempty ω hω).elim, fun ω hω => (hempty ω hω).elim⟩,
    ⟨fun ω hω => (hempty ω hω).elim, fun ω hω => (hempty ω hω).elim,
      fun _ _ ω hω => (hempty ω hω).elim⟩⟩,
    hnotwf, isControllable_eq_none_iff.mpr hnotwf⟩

/-- Isolated boundary witnesses for the remaining three `WellFormed` clauses (duplicate `obs`,
duplicate `tgt`, and `obs p = tgt k`): each fails well-formedness and returns `none`. -/
private example :
    let dupObs : CSTNU (Fin 2) (Fin 2) (Fin 0) ℤ := {
      zero := 0, obs := ![1, 1], con := fun _ _ _ => ⊤,
      act := Fin.elim0, tgt := Fin.elim0, lower := Fin.elim0, upper := Fin.elim0
    }
    let dupTgt : CSTNU (Fin 2) (Fin 0) (Fin 2) ℤ := {
      zero := 0, obs := Fin.elim0, con := fun _ _ _ => ⊤,
      act := ![0, 0], tgt := ![1, 1], lower := ![1, 1], upper := ![2, 2]
    }
    let obsEqTgt : CSTNU (Fin 2) (Fin 1) (Fin 1) ℤ := {
      zero := 0, obs := ![1], con := fun _ _ _ => ⊤,
      act := ![0], tgt := ![1], lower := ![1], upper := ![2]
    }
    dupObs.isControllable = none ∧ dupTgt.isControllable = none ∧
      obsEqTgt.isControllable = none := by
  intro dupObs dupTgt obsEqTgt
  refine ⟨isControllable_eq_none_iff.mpr fun h => absurd (@h.obs_injective 0 1 rfl) (by decide),
    isControllable_eq_none_iff.mpr fun h => absurd (@h.tgt_injective 0 1 rfl) (by decide),
    isControllable_eq_none_iff.mpr fun h => h.obs_ne_tgt 0 0 rfl⟩

end CSTNU

end Cslib.Algorithms.TemporalNetworks
