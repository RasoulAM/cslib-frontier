/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Recursion.Potential
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Nat.ChooseLog
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Babai Recursion Progress, Label Invariants, and Abstract Recurrence Bounds

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). Building on `Potential.lean`, it formalizes the pure-math progress
invariants and macro-step recurrence bounds governing Babai's recursion:

1. **Equivariant hints and window halving (`IsHint`, `orbit_child`, `card_orbit_le_half`):**
   non-constant equivariant labels partition a transitive window into equal-size fibers of at most
   `|W| / 2` points, so passing to a subgroup orbit either preserves a valid hint or halves the
   window; in the giant-base pullback case (Case 2a), fixing a majority subset `Φ` of a giant base
   also forces every orbit to have at most `|W'| / 2` points.
2. **Johnson-scheme label invariant (`johnson_step_label`, `LabelInv`):** across a Johnson
   embedding `C(m', s) ≤ m` above `labelThreshold n₀ = max (2 ^ 11) ((Nat.log 2 n₀ + 1) ^ 3)`,
   label sizes may grow by a factor `s`, yet `t * (Nat.log 2 m + 1) ^ 2` stays bounded by
   `2 * (Nat.log 2 n₀ + 1) ^ 2`.
3. **Macro-step dispatcher (`MacroCase`, `pot_branching_step`, `pot_macroStep_le`):** unified
   potential recurrence across all nine Babai macro-step branches (`base`, `chain`, `m0`..`m5`),
   incorporating small-base branching, Split-or-Johnson, and local-certificate counted calls.
4. **Abstract quasipolynomial recurrence (`RecStep`, `cost_le_pot_add`, `depth_le_rank`):**
   well-founded induction over `Measure.wf_lt` bounding both total step cost (`≤ (μ x).pot Q 2 + Q`)
   and recursion-tree / DFS stack depth (`≤ (μ x).rank bound`) for any system satisfying the
   macro-step recurrence.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.IsHint`, `fiber`: equivariant non-constant
  label hints and label fibers on a finite window.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.labelThreshold`, `LabelInv`: threshold and
  invariant controlling label blowup across Johnson steps.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.MacroCase`, `RecStep`: Babai's nine
  macro-step branches and abstract one-step recurrence contract over an arbitrary instance type.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.card_fiber_le`, `orbit_child`,
  `card_orbit_le_half`: window-halving progress under constant labels and giant-base pullbacks.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.johnson_step_label`, `LabelInv.johnson`,
  `LabelInv.mul_log2_le`: Johnson-scheme label invariant and union-cell bound
  `t * Nat.log 2 m ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.pot_branching_step`, `pot_macroStep_le`:
  one-step macro-step potential bounds with small-base, SoJ, and local-certificate branches.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.cost_le_pot_add`, `depth_le_rank`:
  abstract well-founded potential and stack-depth bounds for any `RecStep` recursion.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically
  lean/GraphIso/Recursion/Hint.lean, lean/GraphIso/Recursion/Potential.lean,
  lean/GraphIso/Recursion/Pullback.lean, lean/GraphIso/Main/Frame.lean (`ell0`, `LabInvAt`),
  lean/GraphIso/Main/FullCase.lean, and lean/GraphIso/Main/FullPot.lean.
  Modifications (Apache-2.0 Section 4(b)): placed in
  `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion` on Lean 4.38, reused
  `CslibFrontier.Foundations.Data.Nat.ChooseLog` and
  `CslibFrontier.Foundations.Combinatorics.CentralBinomial` for binomial and choose-log estimates,
  sharpened `johnson_step_label` (dropping ambient `n₀`/`ℓ` parameters as well as `2 ≤ s` and
  `2 * s ≤ m'`), `LabelInv.johnson` (weakening `2 ≤ s` to `1 ≤ s`), `card_fiber_le` (dropping
  `u ∈ W`), `card_filter_lab_eq_of_alt_le` (dropping unused `u ∈ W'`), `card_orbit_le_half`
  (dropping derived `u ∈ W'`, weakening `2 * t ≤ |Γ|` to `t < |Γ|`, and weakening `|Γ| < 2 * |Φ|`
  to `|Γ| ≤ 2 * |Φ|`), and `pot_branching_step` / `pot_macroStep_le` / `RecStep` (weakening
  `p + 2 ≤ Q` to `2 ≤ Q` and `F + a + b ≤ Q` to `F + a + b ≤ Q ^ 2`, dropping `win_add_two_le`,
  dropping `counted_only_m5`, and simplifying `small_base` to `m ≤ 1 → F ≤ 1`), eliminated
  PHOAS/cost-program dependencies in favor of the abstract `RecStep`
  recurrence contract and `Measure.wf_lt` induction (`cost_le_pot_add`, `depth_le_rank`),
  minimized `@[expose]`, and added scoped `simp`/`grind` lemmas and boundary witnesses.
* [Babai2017GraphIsomorphism]: hint/label invariants, Split-or-Johnson, and local-certificate
  recurrences (tracking issue `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Recursion

open Equiv MulAction Pointwise

/-! ### 1. Equivariant hints and window-halving progress -/

section Hints

variable {M Ω Γ : Type*} [Group M] [MulAction M Ω] [DecidableEq Γ]

/-- Labels `lab : Ω → Finset Γ` are equivariant on `W` under `ψ : M →* Perm Γ`. -/
@[expose] def Equivar (ψ : M →* Perm Γ) (W : Finset Ω) (lab : Ω → Finset Γ) : Prop :=
  ∀ g : M, ∀ u ∈ W, lab (g • u) = ψ g • lab u

/-- Labels `lab` take at least two distinct values on `W`. -/
@[expose] def NonConst (W : Finset Ω) (lab : Ω → Finset Γ) : Prop :=
  ∃ u ∈ W, ∃ v ∈ W, lab u ≠ lab v

/-- A **hint** on `W`: equivariant, non-constant subset labels in a base `Γ`. -/
structure IsHint (ψ : M →* Perm Γ) (W : Finset Ω) (lab : Ω → Finset Γ) : Prop where
  /-- Equivariance of labels under `ψ`. -/
  equivar : Equivar ψ W lab
  /-- Non-constancy of labels on `W`. -/
  nonconst : NonConst W lab

/-- The label fiber of `u` inside `W`: all points of `W` sharing `lab u`. -/
@[expose] def fiber (W : Finset Ω) (lab : Ω → Finset Γ) (u : Ω) : Finset Ω :=
  W.filter fun v => lab v = lab u

variable {ψ : M →* Perm Γ} {W : Finset Ω} {lab : Ω → Finset Γ}

/-- Equivariant label fibers are permuted by `M`, hence have equal cardinality along orbits. -/
theorem card_fiber_smul (hW : ∀ g : M, ∀ u ∈ W, g • u ∈ W) (h : Equivar ψ W lab) (g : M)
    {u : Ω} (hu : u ∈ W) :
    (fiber W lab (g • u)).card = (fiber W lab u).card := by
  have hgu := h g u hu
  refine Finset.card_nbij' (fun v => g⁻¹ • v) (fun v => g • v) ?_ ?_
    (fun v _ => smul_inv_smul g v) (fun v _ => inv_smul_smul g v)
  · intro v hv
    simp only [fiber, Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨hW g⁻¹ v hv.1, ?_⟩
    rw [h g⁻¹ v hv.1, hv.2, hgu, map_inv, inv_smul_smul]
  · intro v hv
    simp only [fiber, Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
    exact ⟨hW g v hv.1, by rw [h g v hv.1, hv.2, hgu]⟩

/-- When `M` acts transitively on `W`, every fiber of a hint has at most `|W| / 2` points. -/
theorem card_fiber_le (hW : ∀ g : M, ∀ u ∈ W, g • u ∈ W)
    (hT : ∀ u ∈ W, ∀ v ∈ W, ∃ g : M, g • u = v) (hh : IsHint ψ W lab) (u : Ω) :
    2 * (fiber W lab u).card ≤ W.card := by
  rcases (fiber W lab u).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · simp [hemp]
  have hwW : w ∈ W := (Finset.mem_filter.1 hw).1
  have hwu : fiber W lab u = fiber W lab w := by
    ext x
    simp only [fiber, Finset.mem_filter, (Finset.mem_filter.1 hw).2]
  rw [hwu]
  obtain ⟨a, ha, b, hb, hab⟩ := hh.nonconst
  obtain ⟨v, hv, hvw⟩ : ∃ v ∈ W, lab v ≠ lab w := by
    by_cases haw : lab a = lab w
    · exact ⟨b, hb, fun hbw => hab (haw.trans hbw.symm)⟩
    · exact ⟨a, ha, haw⟩
  obtain ⟨g, rfl⟩ := hT w hwW v hv
  have hcard := card_fiber_smul hW hh.equivar g hwW
  have hdisj : Disjoint (fiber W lab w) (fiber W lab (g • w)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [fiber, Finset.mem_filter] at hx hx'
    exact hvw (hx'.2.symm.trans hx.2)
  have hsub : (fiber W lab w).disjUnion (fiber W lab (g • w)) hdisj ⊆ W := by
    intro x hx
    rcases Finset.mem_disjUnion.1 hx with hx | hx <;> exact (Finset.mem_filter.1 hx).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_disjUnion, hcard] at hle
  omega

/-- Any subset `O ⊆ W` on which a hint's labels are constant has at most `|W| / 2` points. -/
theorem card_le_of_const (hW : ∀ g : M, ∀ u ∈ W, g • u ∈ W)
    (hT : ∀ u ∈ W, ∀ v ∈ W, ∃ g : M, g • u = v) (hh : IsHint ψ W lab)
    {O : Finset Ω} (hO : O ⊆ W) (hc : ¬ NonConst O lab) :
    2 * O.card ≤ W.card := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  have hsub : O ⊆ fiber W lab u₀ := by
    intro u hu
    refine Finset.mem_filter.2 ⟨hO hu, ?_⟩
    by_contra hne
    exact hc ⟨u, hu, u₀, hu₀, hne⟩
  have h1 := card_fiber_le hW hT hh u₀
  have h2 := Finset.card_le_card hsub
  omega

/-- Restricting a hint to a subgroup `H` and a subwindow `O` where labels remain non-constant. -/
theorem IsHint.restrict (h : Equivar ψ W lab) (H : Subgroup M) {O : Finset Ω} (hO : O ⊆ W)
    (hn : NonConst O lab) :
    IsHint (ψ.comp H.subtype) O lab :=
  ⟨fun g u hu => h g u (hO hu), hn⟩

/-- **Window-halving dichotomy for subgroup orbits:** on any `O ⊆ W`, either the hint restricts to
`O` under `H`, or `2 * O.card ≤ W.card` so the hint may be dropped. -/
theorem orbit_child (hW : ∀ g : M, ∀ u ∈ W, g • u ∈ W)
    (hT : ∀ u ∈ W, ∀ v ∈ W, ∃ g : M, g • u = v) (hh : IsHint ψ W lab)
    (H : Subgroup M) {O : Finset Ω} (hO : O ⊆ W) :
    IsHint (ψ.comp H.subtype) O lab ∨ 2 * O.card ≤ W.card := by
  by_cases hn : NonConst O lab
  · exact Or.inl (IsHint.restrict hh.equivar H hO hn)
  · exact Or.inr (card_le_of_const hW hT hh hO hn)

/-! ### 2. Binomial counting and giant-base pullback halving (Case 2a) -/

/-- Under a giant base action (`alternatingGroup Γ ≤ ψ.range`, `3 ≤ |Γ|`) with equivariant
`t`-subset labels on `W'`, every `t`-subset `T ⊆ Γ` has the same fiber size as `lab u`. -/
theorem card_filter_lab_eq_of_alt_le [Fintype Γ] {ψ : M →* Perm Γ} {W' : Finset Ω}
    {lab : Ω → Finset Γ} (hgiant : alternatingGroup Γ ≤ ψ.range) (h3 : 3 ≤ Fintype.card Γ)
    (hW : ∀ g : M, ∀ v ∈ W', g • v ∈ W') (he : Equivar ψ W' lab) {t : ℕ}
    {u : Ω} (htu : (lab u).card = t) {T : Finset Γ} (hT : T.card = t) :
    (W'.filter fun v => lab v = T).card = (fiber W' lab u).card := by
  have htr := Set.powersetCard.isPretransitive_alternatingGroup (α := Γ) (n := t)
    (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (alternatingGroup Γ)
    (⟨lab u, htu⟩ : Set.powersetCard Γ t) ⟨T, hT⟩
  have hσT : (σ : Perm Γ) • lab u = T := by
    simpa [Set.powersetCard.coe_smul, Subgroup.smul_def] using
      congrArg (fun s : Set.powersetCard Γ t => (s : Finset Γ)) hσ
  obtain ⟨g, hg⟩ := hgiant σ.property
  symm
  refine Finset.card_nbij' (fun v => g • v) (fun v => g⁻¹ • v) ?_ ?_
    (fun v _ => inv_smul_smul g v) (fun v _ => smul_inv_smul g v)
  · intro v hv
    simp only [fiber, Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
    exact ⟨hW g v hv.1, by rw [he g v hv.1, hv.2, hg, hσT]⟩
  · intro v hv
    simp only [fiber, Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
    have hv' := hW g⁻¹ v hv.1
    refine ⟨hv', ?_⟩
    have hact := he g (g⁻¹ • v) hv'
    rw [smul_inv_smul, hv.2, hg, ← hσT] at hact
    exact ((smul_left_cancel_iff (σ : Perm Γ)).1 hact).symm

private theorem card_orbit_le_half_of_le_half [Fintype Γ] {ψ : M →* Perm Γ} {W' : Finset Ω}
    {lab : Ω → Finset Γ} (hgiant : alternatingGroup Γ ≤ ψ.range) (h3 : 3 ≤ Fintype.card Γ)
    (hW : ∀ g : M, ∀ v ∈ W', g • v ∈ W') (he : Equivar ψ W' lab) {t : ℕ}
    (ht : ∀ v ∈ W', (lab v).card = t) (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ Fintype.card Γ)
    {Φ : Finset Γ} (hΦ : Fintype.card Γ ≤ 2 * Φ.card) (K : Subgroup M)
    (hK : ∀ k ∈ K, ∀ γ ∈ Φ, ψ k γ = γ) {u : Ω} {O : Finset Ω} (hO : O ⊆ W')
    (hOK : ∀ v ∈ O, ∃ k ∈ K, k • u = v) :
    2 * O.card ≤ W'.card := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  obtain ⟨k₀, -, hk₀⟩ := hOK v₀ hv₀
  have hu : u ∈ W' := inv_smul_smul k₀ u ▸ hW k₀⁻¹ _ (hk₀ ▸ hO hv₀)
  set R := lab u ∩ Φ
  set 𝒯 := (Finset.univ : Finset Γ).powersetCard t
  set 𝒯' := 𝒯.filter fun T => T ∩ Φ = R
  set S := W'.filter fun v => lab v ∩ Φ = R
  have hfib : ∀ T ∈ 𝒯, (W'.filter fun v => lab v = T).card = (fiber W' lab u).card := fun T hT =>
    card_filter_lab_eq_of_alt_le hgiant h3 hW he (ht u hu) (Finset.mem_powersetCard.1 hT).2
  have hlab : ∀ v ∈ W', lab v ∈ 𝒯 := fun v hv =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ht v hv⟩
  have hWcard : W'.card = 𝒯.card * (fiber W' lab u).card := by
    rw [Finset.card_eq_sum_card_fiberwise hlab, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul]
  have hScard : S.card = 𝒯'.card * (fiber W' lab u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := lab) (t := 𝒯') fun v hv =>
      Finset.mem_filter.2 ⟨hlab v (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩]
    have hcongr : ∀ T ∈ 𝒯', (S.filter fun v => lab v = T).card = (fiber W' lab u).card :=
      fun T hT => by
        rw [← hfib T (Finset.mem_filter.1 hT).1]
        refine congrArg Finset.card (Finset.ext fun v => ?_)
        simp only [S, Finset.mem_filter]
        exact ⟨fun ⟨⟨hv, _⟩, e⟩ => ⟨hv, e⟩,
          fun ⟨hv, e⟩ => ⟨⟨hv, e ▸ (Finset.mem_filter.1 hT).2⟩, e⟩⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have h𝒯' : 𝒯'.card ≤ (Φᶜ).card.choose (t - R.card) := by
    rw [← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun T => T \ Φ) (fun T hT => ?_)
      (fun T₁ h₁ T₂ h₂ (h : T₁ \ Φ = T₂ \ Φ) => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
      have hs := Finset.card_sdiff_add_card_inter T Φ
      rw [hT.2, hT.1.2] at hs
      exact Finset.mem_coe.2 (Finset.mem_powersetCard.2
        ⟨fun γ hγ => Finset.mem_compl.2 (Finset.mem_sdiff.1 hγ).2, Nat.eq_sub_of_add_eq hs⟩)
    · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      rw [← Finset.sdiff_union_inter T₁ Φ, ← Finset.sdiff_union_inter T₂ Φ, h, h₁.2, h₂.2]
  have hOS : O ⊆ S := fun v hv => by
    obtain ⟨k, hk, rfl⟩ := hOK v hv
    refine Finset.mem_filter.2 ⟨hO hv, ?_⟩
    rw [he k u hu]
    ext γ
    simp only [Finset.mem_inter, R, Finset.mem_smul_finset, Perm.smul_def]
    exact ⟨fun ⟨⟨δ, hδ, hδγ⟩, hγΦ⟩ => ⟨(ψ k).injective (hδγ.trans (hK k hk γ hγΦ).symm) ▸ hδ, hγΦ⟩,
      fun ⟨hγ, hγΦ⟩ => ⟨⟨γ, hγ, hK k hk γ hγΦ⟩, hγΦ⟩⟩
  have hΦcard : 2 * (Φᶜ).card ≤ Fintype.card Γ := by
    have := Finset.card_compl_add_card Φ
    omega
  calc 2 * O.card ≤ 2 * S.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hOS)
    _ = 2 * 𝒯'.card * (fiber W' lab u).card := by rw [hScard, mul_assoc]
    _ ≤ 2 * (Φᶜ).card.choose (t - R.card) * (fiber W' lab u).card := by gcongr
    _ ≤ (Fintype.card Γ).choose t * (fiber W' lab u).card :=
        Nat.mul_le_mul_right _ (Cslib.two_mul_choose_le hΦcard (Nat.sub_le t R.card) ht1 ht2)
    _ = W'.card := by rw [hWcard, Finset.card_powersetCard, Finset.card_univ]

/-- **Giant-base pullback halving (Case 2a):** when `alternatingGroup Γ ≤ ψ.range` (`3 ≤ |Γ|`)
acts on `t`-subset labels (`1 ≤ t`, `t < |Γ|`) and `K ≤ M` fixes pointwise a subset
`Φ ⊆ Γ` of at least half the base (`|Γ| ≤ 2 * |Φ|`), every `K`-orbit `O ⊆ W'` has at most
`|W'| / 2` points. -/
theorem card_orbit_le_half [Fintype Γ] {ψ : M →* Perm Γ} {W' : Finset Ω} {lab : Ω → Finset Γ}
    (hgiant : alternatingGroup Γ ≤ ψ.range) (h3 : 3 ≤ Fintype.card Γ)
    (hW : ∀ g : M, ∀ v ∈ W', g • v ∈ W') (he : Equivar ψ W' lab) {t : ℕ}
    (ht : ∀ v ∈ W', (lab v).card = t) (ht1 : 1 ≤ t) (ht2 : t < Fintype.card Γ)
    {Φ : Finset Γ} (hΦ : Fintype.card Γ ≤ 2 * Φ.card) (K : Subgroup M)
    (hK : ∀ k ∈ K, ∀ γ ∈ Φ, ψ k γ = γ) {u : Ω} {O : Finset Ω} (hO : O ⊆ W')
    (hOK : ∀ v ∈ O, ∃ k ∈ K, k • u = v) :
    2 * O.card ≤ W'.card := by
  rcases le_or_gt (2 * t) (Fintype.card Γ) with hle | hgt
  · exact card_orbit_le_half_of_le_half hgiant h3 hW he ht ht1 hle hΦ K hK hO hOK
  · have he' : Equivar ψ W' (fun v => (lab v)ᶜ) := fun g v hv => by
      dsimp only
      rw [he g v hv]
      ext γ
      simp only [Finset.mem_compl, Finset.mem_smul_finset, Perm.smul_def]
      constructor
      · intro h
        exact ⟨(ψ g).symm γ, fun h' => h ⟨_, h', (ψ g).apply_symm_apply γ⟩,
          (ψ g).apply_symm_apply γ⟩
      · rintro ⟨δ, hδ, rfl⟩ ⟨δ', hδ', heq⟩
        exact hδ ((ψ g).injective heq ▸ hδ')
    have ht' : ∀ v ∈ W', ((lab v)ᶜ).card = Fintype.card Γ - t := fun v hv => by
      rw [Finset.card_compl, ht v hv]
    exact card_orbit_le_half_of_le_half hgiant h3 hW he' ht' (by omega) (by omega) hΦ K hK hO hOK

end Hints

/-! ### 3. Johnson-scheme label invariant -/

section JohnsonLabel

/-- **Sharp Johnson-step label inequality:** across a Johnson step `C(m', s) ≤ m` with
`2 ^ 11 ≤ m'` and `s ^ 3 ≤ m'`,
`s * (Nat.log 2 m' + 1) ^ 2 ≤ (Nat.log 2 m + 1) ^ 2`. -/
theorem johnson_step_label {m m' s : ℕ} (hC : m'.choose s ≤ m)
    (hm' : 2 ^ 11 ≤ m') (hs3 : s ^ 3 ≤ m') :
    s * (Nat.log 2 m' + 1) ^ 2 ≤ (Nat.log 2 m + 1) ^ 2 := by
  match s with
  | 0 => simp
  | 1 =>
    rw [Nat.choose_one_right] at hC
    simpa only [one_mul] using
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hC) 1) 2
  | s + 2 =>
    set L := Nat.log 2 m
    set L' := Nat.log 2 m'
    have hs' : (s + 2) + 2 ≤ m' := calc
      (s + 2) + 2 ≤ 2 * (s + 2) := by omega
      _ ≤ (s + 2) ^ 2 * (s + 2) := Nat.mul_le_mul_right _
          (le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
      _ = (s + 2) ^ 3 := by ring
      _ ≤ m' := hs3
    have h11 : 11 ≤ L' := Nat.le_log_of_pow_le one_lt_two hm'
    have h8 : 3 * (L' * (s + 2)) < (L' + 1) * (s + 2) + 3 * (L + 1) :=
      Cslib.ForMathlib.Nat.three_mul_log_two_mul_lt hC hs3
    have h9 : 2 * L' ≤ L + 2 := Cslib.ForMathlib.Nat.two_mul_log_two_le_add_two hC (by omega) hs'
    obtain ⟨D, hD⟩ : ∃ D, D + 1 = 2 * L' := ⟨2 * L' - 1, by omega⟩
    have hDs : D * (s + 2) < 3 * (L + 1) := by
      have e1 : (L' + 1) * (s + 2) = L' * (s + 2) + (s + 2) := by ring
      have e2 : 2 * (L' * (s + 2)) = D * (s + 2) + (s + 2) := by
        calc 2 * (L' * (s + 2)) = (2 * L') * (s + 2) := by ring
          _ = (D + 1) * (s + 2) := by rw [hD]
          _ = D * (s + 2) + (s + 2) := by ring
      omega
    have hDL : D ≤ L + 1 := by omega
    have hsq : 3 * (L' + 1) ^ 2 ≤ D ^ 2 := by
      have e : 4 * (3 * (L' + 1) ^ 2) = 3 * (D + 3) ^ 2 := by
        have h2 : 2 * (L' + 1) = D + 3 := by omega
        calc 4 * (3 * (L' + 1) ^ 2) = 3 * (2 * (L' + 1)) ^ 2 := by ring
          _ = 3 * (D + 3) ^ 2 := by rw [h2]
      have hD21 : 21 ≤ D := by omega
      have hquad : 3 * (D + 3) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
      omega
    have key : D * ((s + 2) * (L' + 1) ^ 2) < D * (L + 1) ^ 2 := calc
      D * ((s + 2) * (L' + 1) ^ 2) = D * (s + 2) * (L' + 1) ^ 2 := by ring
      _ < 3 * (L + 1) * (L' + 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hDs (by positivity)
      _ = (L + 1) * (3 * (L' + 1) ^ 2) := by ring
      _ ≤ (L + 1) * D ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = D * (D * (L + 1)) := by ring
      _ ≤ D * ((L + 1) * (L + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hDL)
      _ = D * (L + 1) ^ 2 := by ring
    exact (Nat.lt_of_mul_lt_mul_left key).le

/-- Base threshold `max (2 ^ 11) ((Nat.log 2 n₀ + 1) ^ 3)` above which the Johnson label
invariant holds. -/
@[expose] def labelThreshold (n₀ : ℕ) : ℕ :=
  max (2 ^ 11) ((Nat.log 2 n₀ + 1) ^ 3)

/-- Boundary value of `labelThreshold` at `0`. -/
@[simp, scoped grind =]
theorem labelThreshold_zero : labelThreshold 0 = 2048 := by
  decide

/-- Boundary value of `labelThreshold` at `1`. -/
@[simp, scoped grind =]
theorem labelThreshold_one : labelThreshold 1 = 2048 := by
  decide

/-- `labelThreshold n₀` is at least `2 ^ 11`. -/
theorem two_pow_eleven_le_labelThreshold (n₀ : ℕ) : 2 ^ 11 ≤ labelThreshold n₀ :=
  le_max_left _ _

/-- `labelThreshold n₀` is at least `(Nat.log 2 n₀ + 1) ^ 3`. -/
theorem cube_le_labelThreshold (n₀ : ℕ) : (Nat.log 2 n₀ + 1) ^ 3 ≤ labelThreshold n₀ :=
  le_max_right _ _

scoped grind_pattern two_pow_eleven_le_labelThreshold => labelThreshold n₀
scoped grind_pattern cube_le_labelThreshold => labelThreshold n₀

/-- `labelThreshold` is monotone. -/
theorem monotone_labelThreshold : Monotone labelThreshold := fun _ _ h =>
  max_le_max le_rfl (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) 3)

/-- **Johnson-scheme label invariant** at ambient size `n₀`, base size `m`, and label size `t`:
`m ≤ n₀`, and whenever `labelThreshold n₀ < m`,
`t * (Nat.log 2 m + 1) ^ 2 ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2`. -/
structure LabelInv (n₀ m t : ℕ) : Prop where
  /-- Base size does not exceed `n₀`. -/
  base_le : m ≤ n₀
  /-- Above `labelThreshold n₀`, label length times `(log₂ m + 1)²` stays within
  `2 * (log₂ n₀ + 1)²`. -/
  bound : labelThreshold n₀ < m → t * (Nat.log 2 m + 1) ^ 2 ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2

namespace LabelInv

/-- Passing to a smaller base with shorter labels preserves `LabelInv`. -/
theorem mono {n₀ m t m' t' : ℕ} (h : LabelInv n₀ m t) (hm : m' ≤ m) (ht : t' ≤ t) :
    LabelInv n₀ m' t' := by
  refine ⟨hm.trans h.base_le, fun hgt => ?_⟩
  have hl : (Nat.log 2 m' + 1) ^ 2 ≤ (Nat.log 2 m + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hm) 1) 2
  exact (Nat.mul_le_mul ht hl).trans (h.bound (lt_of_lt_of_le hgt hm))

/-- Labels of length at most `1` satisfy `LabelInv` on any base `m ≤ n₀`. -/
theorem of_le_one {n₀ m t : ℕ} (hm : m ≤ n₀) (ht : t ≤ 1) : LabelInv n₀ m t := by
  refine ⟨hm, fun _ => ?_⟩
  have hl : (Nat.log 2 m + 1) ^ 2 ≤ (Nat.log 2 n₀ + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hm) 1) 2
  calc t * (Nat.log 2 m + 1) ^ 2 ≤ 1 * (Nat.log 2 n₀ + 1) ^ 2 := Nat.mul_le_mul ht hl
    _ ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)

/-- A Johnson step (`C(m', s) ≤ m`, `1 ≤ s`, `2 * s ≤ m'`, `t' ≤ t * s`) preserves `LabelInv`. -/
theorem johnson {n₀ m t m' s t' : ℕ} (h : LabelInv n₀ m t) (hC : m'.choose s ≤ m)
    (hs : 1 ≤ s) (hs' : 2 * s ≤ m') (ht : t' ≤ t * s) :
    LabelInv n₀ m' t' := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs2
  · exact h.mono (by simpa only [Nat.choose_one_right] using hC) (by omega)
  have hm'le : m' ≤ m := by
    have h2 : m' ≤ m'.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
      exact Nat.mul_le_mul_left m' (by omega)
    exact h2.trans ((Cslib.choose_le_choose_of_le_of_le_half hs2 (by omega)).trans hC)
  refine ⟨hm'le.trans h.base_le, fun hgt => ?_⟩
  have hs_le : s ≤ Nat.log 2 n₀ :=
    (Cslib.ForMathlib.Nat.le_log_two_of_choose_le hC hs').trans (Nat.log_mono_right h.base_le)
  have hs3 : s ^ 3 ≤ m' :=
    (Nat.pow_le_pow_left (by omega : s ≤ Nat.log 2 n₀ + 1) 3).trans
      ((cube_le_labelThreshold n₀).trans hgt.le)
  have hJ := johnson_step_label hC ((two_pow_eleven_le_labelThreshold n₀).trans hgt.le) hs3
  calc t' * (Nat.log 2 m' + 1) ^ 2 ≤ t * s * (Nat.log 2 m' + 1) ^ 2 := Nat.mul_le_mul_right _ ht
    _ = t * (s * (Nat.log 2 m' + 1) ^ 2) := by ring
    _ ≤ t * (Nat.log 2 m + 1) ^ 2 := Nat.mul_le_mul_left _ hJ
    _ ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2 := h.bound (lt_of_lt_of_le hgt hm'le)

/-- Union-cell bound above `labelThreshold n₀`: `t * Nat.log 2 m ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2`. -/
theorem mul_log2_le {n₀ m t : ℕ} (h : LabelInv n₀ m t) (hm : labelThreshold n₀ < m) :
    t * Nat.log 2 m ≤ 2 * (Nat.log 2 n₀ + 1) ^ 2 := by
  have h1 : Nat.log 2 m ≤ (Nat.log 2 m + 1) ^ 2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_le_mul_left t h1).trans (h.bound hm)

end LabelInv

end JohnsonLabel

/-! ### 4. Macro-step dispatcher and abstract quasipolynomial recurrence -/

section MacroRecurrence

/-- The nine macro-step branches of Babai's recursion:
* `base`: trivial/fixed window;
* `chain`: unhinted orbit/block decomposition;
* `m0`: hint creation on effective base `2 * p + 1`;
* `m1`: invariant base orbit restriction;
* `m2a`: block-system quotient coarsening;
* `m2b`: block-stabilizer branching;
* `m3`: small-base subgroup branching;
* `m4`: orbital Split-or-Johnson branching;
* `m5`: giant-base local certificates, alignment, and counted calls. -/
inductive MacroCase
  | base
  | chain
  | m0
  | m1
  | m2a
  | m2b
  | m3
  | m4
  | m5
  deriving DecidableEq, Repr, Inhabited

/-- Child progress predicate associated with each `MacroCase` branch on window `p` and base `m`. -/
@[expose] def MacroCase.childPred (c : MacroCase) (p m : ℕ) : Measure → Prop :=
  match c with
  | .chain => ChainChild p
  | .m0 => FreeChild p (2 * p + 1)
  | .m1 | .m2a => FreeChild p m
  | .base | .m2b | .m3 | .m4 | .m5 => StepChild p m

/-- **Branching step with counted certificate and halving calls:** combines `StepChild` children
with `a` unhinted certificate calls on window `p / k` (`2 ≤ k`) and `b` unhinted halving calls on
window `p / 2` (for all `2 ≤ Q` and `F + a + b ≤ Q ^ 2`). -/
theorem pot_branching_step {Q p m k F a b W : ℕ} {ch : List Measure} (hp : 1 ≤ p) (hm : 2 ≤ m)
    (hk : 2 ≤ k) (hQ : 2 ≤ Q) (hW : W ≤ Q) (hFab : F + a + b ≤ Q ^ 2)
    (hch : ChildBudget p F (StepChild p m) ch) :
    (ch.map fun x => 1 + (x.pot Q 2 + Q)).sum +
        a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) +
        b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) + W ≤
      pot Q 2 p m + Q := by
  set all := ch ++ List.replicate a (Measure.mk (p / k) none) ++
    List.replicate b (Measure.mk (p / 2) none)
  have hsum_eq : (ch.map fun x => 1 + (x.pot Q 2 + Q)).sum +
        a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) +
        b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) =
      (all.map fun x => x.pot Q 2 + (Q + 1)).sum := by
    have hcongr : ∀ l : List Measure, (l.map fun x => 1 + (x.pot Q 2 + Q)).sum =
        (l.map fun x => x.pot Q 2 + (Q + 1)).sum := fun l =>
      congrArg List.sum (List.map_congr_left fun _ _ => by omega)
    simp only [all, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, ← hcongr]
    ring
  rw [hsum_eq]
  have hpk : p / k ≤ p / 2 := Nat.div_le_div_left hk two_pos
  have h2 : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
  refine pot_step_off (by decide) hm hQ hFab ?_ ?_ ?_ (by omega) hW
  · simp only [all, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    have h1 := hch.sum_win_le
    have hka : a * (p / k) ≤ a * p := Nat.mul_le_mul_left a (Nat.div_le_self p k)
    have hkb : b * (p / 2) ≤ b * p := Nat.mul_le_mul_left b (Nat.div_le_self p 2)
    have he : (F + a + b) * p = F * p + a * p + b * p := by ring
    omega
  · intro x hx
    simp only [all, List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact hch.all_pred x hx
    · exact ⟨Nat.div_le_self p k, Or.inr ⟨rfl, by dsimp only; omega⟩⟩
    · exact ⟨Nat.div_le_self p 2, Or.inr ⟨rfl, h2⟩⟩
  · simp only [all, List.length_append, List.length_replicate]
    have hl := hch.length_le
    have hap : a ≤ a * p := Nat.le_mul_of_pos_right a hp
    have hbp : b ≤ b * p := Nat.le_mul_of_pos_right b hp
    have hmul : (F + a + b) * p ≤ Q ^ 3 * p :=
      Nat.mul_le_mul_right p (hFab.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))
    have he : (F + a + b) * p = F * p + a * p + b * p := by ring
    omega

private theorem counted_calls_add_off_le {Q p k m L a b : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k)
    (hQ : 2 ≤ Q) (hab : a + b ≤ Q ^ 2) (hL : L ≤ p) :
    L * (Q + 1) +
        a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) +
        b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) ≤
      p * Q ^ (2 * potExp p m) := by
  set K := Q ^ (2 * potExp p m)
  have hK6 : Q ^ 6 ≤ K :=
    Nat.pow_le_pow_right (by omega) (by have := le_potExp p m; omega)
  have hQ2 : 4 ≤ Q ^ 2 := by nlinarith
  have hQ3 : 8 ≤ Q ^ 3 := by nlinarith
  have hQ4 : 8 * Q ≤ Q ^ 6 := calc
    8 * Q ≤ Q ^ 3 * Q := Nat.mul_le_mul_right Q hQ3
    _ = Q ^ 4 := by ring
    _ ≤ Q ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 4 * (L * (Q + 1)) ≤ p * K := calc
    4 * (L * (Q + 1)) ≤ 4 * (p * (2 * Q)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul hL (by omega))
    _ = p * (8 * Q) := by ring
    _ ≤ p * K := Nat.mul_le_mul_left p (hQ4.trans hK6)
  have hdrop : Q ^ 4 * (Measure.mk (p / 2) none).pot Q 2 ≤ (p / 2) * K := by
    simpa only [Measure.pot_mk_none] using
      pot_dropped_four_mul_le (Q := Q) (b := 2) (m := m) (by decide) (Nat.mul_div_le p 2) hQ
  have h2 : 4 * ((a + b) * (Measure.mk (p / 2) none).pot Q 2) ≤ p * K := by
    have h4ab : 4 * (a + b) ≤ Q ^ 4 := calc
      4 * (a + b) ≤ Q ^ 2 * Q ^ 2 := Nat.mul_le_mul hQ2 hab
      _ = Q ^ 4 := by ring
    calc 4 * ((a + b) * (Measure.mk (p / 2) none).pot Q 2)
        = 4 * (a + b) * (Measure.mk (p / 2) none).pot Q 2 := by ring
      _ ≤ Q ^ 4 * (Measure.mk (p / 2) none).pot Q 2 := Nat.mul_le_mul_right _ h4ab
      _ ≤ (p / 2) * K := hdrop
      _ ≤ p * K := Nat.mul_le_mul_right K (Nat.div_le_self p 2)
  have h3 : 4 * ((a + b) * (Q + 1)) ≤ p * K := by
    have h6 : 8 * Q ^ 3 ≤ Q ^ 6 := calc
      8 * Q ^ 3 ≤ Q ^ 3 * Q ^ 3 := Nat.mul_le_mul_right _ hQ3
      _ = Q ^ 6 := by ring
    calc 4 * ((a + b) * (Q + 1)) ≤ 4 * (Q ^ 2 * (2 * Q)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul hab (by omega))
      _ = 8 * Q ^ 3 := by ring
      _ ≤ K := h6.trans hK6
      _ ≤ p * K := Nat.le_mul_of_pos_left K hp
  have hmono : (Measure.mk (p / k) none).pot Q 2 ≤ (Measure.mk (p / 2) none).pot Q 2 :=
    Measure.pot_none_mono (Nat.div_le_div_left hk two_pos)
  have hC : a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) +
        b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) ≤
      (a + b) * (Measure.mk (p / 2) none).pot Q 2 + (a + b) * (Q + 1) := by
    have ha : a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) ≤
        a * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) :=
      Nat.mul_le_mul_left a (by omega)
    have he : a * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) +
          b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) =
        (a + b) * (Measure.mk (p / 2) none).pot Q 2 + (a + b) * (Q + 1) := by ring
    omega
  omega

/-- **Unified one-step macro-step potential inequality** covering all nine `MacroCase` branches
(`base`, `chain`, `m0`..`m5`), including empty windows, `m = 1` bases, and counted calls on any
branch (for all `2 ≤ Q` and `F + a + b ≤ Q ^ 2`). -/
theorem pot_macroStep_le {Q p k m F a b W : ℕ} {c : MacroCase} {bo : Option ℕ}
    {ch : List Measure} (hk : 2 ≤ k) (hQ : 2 ≤ Q) (hW : W ≤ Q) (hFab : F + a + b ≤ Q ^ 2)
    (hch : ChildBudget p F (c.childPred p m) ch)
    (hnone : bo = none → c = .base ∨ c = .chain ∨ c = .m0)
    (hsome : ∀ m', bo = some m' → m' = m ∧ 1 ≤ m ∧ c ≠ .chain ∧ c ≠ .m0)
    (hF0 : c = .base → F = 0)
    (hF1 : c = .chain ∨ c = .m0 ∨ c = .m1 ∨ c = .m2a → F ≤ 1)
    (hm1 : m ≤ 1 → F ≤ 1) (hp0 : p = 0 → a = 0 ∧ b = 0) :
    (ch.map fun x => 1 + (x.pot Q 2 + Q)).sum +
        a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) +
        b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) + W ≤
      (Measure.mk p bo).pot Q 2 + Q := by
  have hsplit : (ch.map fun x => 1 + (x.pot Q 2 + Q)).sum =
      (ch.map (Measure.pot Q 2)).sum + ch.length * (Q + 1) := by
    have h1 : (ch.map fun x => 1 + (x.pot Q 2 + Q)).sum =
        (ch.map fun x => x.pot Q 2 + (Q + 1)).sum :=
      congrArg List.sum (List.map_congr_left fun _ _ => by omega)
    rw [h1, List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨rfl, rfl⟩ := hp0 rfl
    rw [hch.eq_nil_of_zero]; simp only [List.map_nil, List.sum_nil]; omega
  have hfree : ∀ {m'}, ChildBudget p F (FreeChild p m') ch → F ≤ 1 →
      (ch.map fun x => 1 + (x.pot Q 2 + Q)).sum +
          a * (1 + ((Measure.mk (p / k) none).pot Q 2 + Q)) +
          b * (1 + ((Measure.mk (p / 2) none).pot Q 2 + Q)) + W ≤ pot Q 2 p m' + Q := by
    intro m' hc hF
    have hpot := pot_free_sum_le (Q := Q) (b := 2) (by decide) hQ
      (hc.sum_win_le.trans (by nlinarith)) hc.all_pred
    have hcnt := counted_calls_add_off_le (m := m') (a := a) (b := b) hp hk hQ (by omega)
      (hc.length_le.trans (by nlinarith))
    rw [hsplit]
    omega
  rcases bo with _ | m'
  · rcases hnone rfl with rfl | rfl | rfl
    · have hlen := hch.length_le
      rw [hF0 rfl, zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hlen
      have hcnt := counted_calls_add_off_le (m := 2 * p + 1) (a := a) (b := b)
        hp hk hQ (by omega) (Nat.zero_le p)
      have hle : p * Q ^ (2 * potExp p (2 * p + 1)) ≤ (Measure.mk p none).pot Q 2 := by
        simp only [Measure.pot_mk_none, pot]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      rw [hlen]
      simp only [List.map_nil, List.sum_nil, zero_mul, zero_add] at hcnt ⊢
      omega
    · have hF := hF1 (Or.inl rfl)
      have hpot := pot_chain_sum_le (Q := Q) (b := 2)
        (hch.sum_win_le.trans (by nlinarith)) hch.all_pred
      have hcnt := counted_calls_add_off_le (m := 2 * p + 1) (a := a) (b := b) hp hk hQ (by omega)
        (hch.length_le.trans (by nlinarith))
      have h2p : p * Q ^ (2 * potExp p (2 * p + 1)) ≤ 2 * p * Q ^ (2 * potExp p (2 * p + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hsplit]
      omega
    · exact hfree (m' := 2 * p + 1) hch (hF1 (Or.inr (Or.inl rfl)))
  · obtain ⟨rfl, hm1', hc1, hc2⟩ := hsome m' rfl
    rw [Measure.pot_mk_some]
    rcases Nat.lt_or_ge m' 2 with hlt | hge
    · refine hfree ⟨hch.sum_win_le, fun x hx => ?_, hch.all_win_pos⟩ (hm1 (by omega))
      have hx' := hch.all_pred x hx
      cases c <;> first
        | exact absurd rfl hc1 | exact absurd rfl hc2 | exact hx'
        | (obtain ⟨hxp, ⟨m'', he, h43⟩ | hd⟩ := hx'
           · exact ⟨hxp, Or.inl ⟨m'', he, by omega, Or.inl (by omega)⟩⟩
           · exact ⟨hxp, Or.inr hd⟩)
    · cases c
      case chain => exact absurd rfl hc1
      case m0 => exact absurd rfl hc2
      case m1 => exact hfree hch (hF1 (Or.inr (Or.inr (Or.inl rfl))))
      case m2a => exact hfree hch (hF1 (Or.inr (Or.inr (Or.inr rfl))))
      all_goals exact pot_branching_step hp hge hk hQ hW hFab hch

/-- Abstract one-step Babai macro-step recurrence contract at parameter `(Q, k)` for an arbitrary
instance type `α`, measure map `μ : α → Measure`, and cost function `cost : α → ℕ`. -/
structure RecStep {α : Type*} (Q k : ℕ) (μ : α → Measure) (cost : α → ℕ) (x : α) where
  /-- Macro-step case taken at `x`. -/
  macroCase : MacroCase
  /-- Effective base size recorded when hinted (arbitrary when unhinted). -/
  baseSize : ℕ
  /-- Branching factor for primary children. -/
  factor : ℕ
  /-- Local work performed at `x`. -/
  work : ℕ
  /-- Primary recursive children. -/
  children : List α
  /-- Counted certificate calls, unhinted on windows of size at most `(μ x).win / k`. -/
  certCalls : List α
  /-- Counted halving calls, unhinted on windows of size at most `(μ x).win / 2`. -/
  halfCalls : List α
  /-- Local work fits inside `Q`. -/
  work_le : work ≤ Q
  /-- Branching factor plus counted calls fits inside `Q ^ 2`. -/
  budget_le : factor + certCalls.length + halfCalls.length ≤ Q ^ 2
  /-- Primary children satisfy the `MacroCase` child budget. -/
  child_budget : ChildBudget (μ x).win factor (macroCase.childPred (μ x).win baseSize)
    (children.map μ)
  /-- Unhinted instances only take `base`, `chain`, or `m0`. -/
  unhinted_case : (μ x).base = none →
    macroCase = .base ∨ macroCase = .chain ∨ macroCase = .m0
  /-- Hinted instances carry positive `baseSize` and do not take `chain` or `m0`. -/
  hinted_case : ∀ m', (μ x).base = some m' →
    m' = baseSize ∧ 1 ≤ baseSize ∧ macroCase ≠ .chain ∧ macroCase ≠ .m0
  /-- `base` has branching factor `0`. -/
  base_factor : macroCase = .base → factor = 0
  /-- Non-branching cases have factor at most `1`. -/
  free_factor : macroCase = .chain ∨ macroCase = .m0 ∨ macroCase = .m1 ∨ macroCase = .m2a →
    factor ≤ 1
  /-- Bases of size at most `1` have branching factor at most `1`. -/
  small_base : baseSize ≤ 1 → factor ≤ 1
  /-- Empty windows spawn no counted calls. -/
  zero_win_counted : (μ x).win = 0 → certCalls = [] ∧ halfCalls = []
  /-- Every certificate call is unhinted on a window of size at most `(μ x).win / k`. -/
  cert_measure : ∀ y ∈ certCalls, (μ y).base = none ∧ (μ y).win ≤ (μ x).win / k
  /-- Every halving call is unhinted on a window of size at most `(μ x).win / 2`. -/
  half_measure : ∀ y ∈ halfCalls, (μ y).base = none ∧ (μ y).win ≤ (μ x).win / 2
  /-- Cost recurrence inequality at `x`. -/
  cost_le :
    cost x ≤ (children.map fun y => 1 + cost y).sum +
      (certCalls.map fun y => 1 + cost y).sum +
      (halfCalls.map fun y => 1 + cost y).sum + work

private theorem RecStep.child_lt {α : Type*} {Q k : ℕ} {μ : α → Measure} {cost : α → ℕ} {x : α}
    (h : RecStep Q k μ cost x) {y : α} (hy : y ∈ h.children) :
    (μ y).Lt (μ x) := by
  have hp : 1 ≤ (μ x).win := by
    by_contra h0
    have h0' : (μ x).win = 0 := by omega
    have hcb : ChildBudget 0 h.factor (h.macroCase.childPred 0 h.baseSize) (h.children.map μ) :=
      h0' ▸ h.child_budget
    exact List.not_mem_nil (hcb.eq_nil_of_zero ▸ List.mem_map_of_mem hy)
  have hpred := h.child_budget.all_pred (μ y) (List.mem_map_of_mem hy)
  rcases hbo : (μ x).base with _ | m'
  · rcases h.unhinted_case hbo with hc | hc | hc
    · have hlen := h.child_budget.length_le
      rw [h.base_factor hc, zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact False.elim (List.not_mem_nil (hlen ▸ List.mem_map_of_mem hy))
    · rw [hc] at hpred
      exact Measure.lt_of_win_lt hpred.2
    · rw [hc] at hpred
      have hlt := FreeChild.measure_lt hpred hp
      rcases hlt with hw | ⟨hw, hb⟩
      · exact Measure.lt_of_win_lt hw
      · exact Measure.lt_of_effBase_lt hw (by simpa [Measure.effBase, hbo] using hb)
  · obtain ⟨rfl, hm1, hc1, hc2⟩ := h.hinted_case m' hbo
    rw [(Measure.ext rfl hbo : μ x = Measure.mk (μ x).win (some h.baseSize))]
    cases hc : h.macroCase <;> rw [hc] at hpred <;> first
      | exact absurd hc hc1 | exact absurd hc hc2
      | exact FreeChild.measure_lt hpred hp
      | exact StepChild.measure_lt hpred hp hm1

/-- **Abstract quasipolynomial potential bound:** any system satisfying `RecStep Q k μ cost` at
every instance (with `2 ≤ k` and `2 ≤ Q`) satisfies `cost x ≤ (μ x).pot Q 2 + Q`. -/
theorem cost_le_pot_add {α : Type*} {Q k : ℕ} {μ : α → Measure} {cost : α → ℕ} (hk : 2 ≤ k)
    (hQ : 2 ≤ Q) (hstep : ∀ x : α, RecStep Q k μ cost x) (x : α) :
    cost x ≤ (μ x).pot Q 2 + Q := by
  induction hm : μ x using Measure.wf_lt.induction generalizing x with
  | _ m ih =>
    subst hm
    have h := hstep x
    have hch_sum : (h.children.map fun y => 1 + cost y).sum ≤
        ((h.children.map μ).map fun z => 1 + (z.pot Q 2 + Q)).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun y hy =>
        Nat.add_le_add_left (ih (μ y) (h.child_lt hy) y rfl) 1
    have hcounted : ∀ {d : ℕ} {ls : List α}, 2 ≤ d → ((μ x).win = 0 → ls = []) →
        (∀ y ∈ ls, (μ y).base = none ∧ (μ y).win ≤ (μ x).win / d) →
        (ls.map fun y => 1 + cost y).sum ≤
          ls.length * (1 + ((Measure.mk ((μ x).win / d) none).pot Q 2 + Q)) :=
      fun {d _} hd hzero hmeas => by
        refine (List.sum_le_length_nsmul _ _ fun v hv => ?_).trans_eq
          (by rw [List.length_map, smul_eq_mul])
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        obtain ⟨hb, hw⟩ := hmeas y hy
        have hp : 1 ≤ (μ x).win := by
          by_contra h0
          exact List.not_mem_nil (hzero (by omega) ▸ hy)
        have hlt : (μ y).Lt (μ x) :=
          Measure.lt_of_win_lt (lt_of_le_of_lt hw (Nat.div_lt_self hp hd))
        have hyc := ih (μ y) hlt y rfl
        have hmono : (μ y).pot Q 2 ≤ (Measure.mk ((μ x).win / d) none).pot Q 2 := by
          rw [(Measure.ext rfl hb : μ y = Measure.mk (μ y).win none)]
          exact Measure.pot_none_mono hw
        omega
    have hcert_sum := hcounted hk (fun h0 => (h.zero_win_counted h0).1) h.cert_measure
    have hhalf_sum := hcounted le_rfl (fun h0 => (h.zero_win_counted h0).2) h.half_measure
    have hmacro := pot_macroStep_le (Q := Q) (p := (μ x).win) (k := k) (m := h.baseSize)
      (F := h.factor) (a := h.certCalls.length) (b := h.halfCalls.length) (W := h.work)
      (c := h.macroCase) (bo := (μ x).base) (ch := h.children.map μ) hk hQ h.work_le h.budget_le
      h.child_budget h.unhinted_case h.hinted_case h.base_factor h.free_factor h.small_base
      (fun hp => by obtain ⟨h1, h2⟩ := h.zero_win_counted hp; simp [h1, h2])
    exact (h.cost_le.trans (by omega)).trans hmacro

/-- **Abstract recursion-depth bound:** if every node `x` with `RecStep Q k μ cost x` has
recursion depth bounded by `1 + max_{y ∈ children ∪ certCalls ∪ halfCalls} depth y`, and every
instance has effective base at most `bound + 1`, then `depth x ≤ (μ x).rank bound`. -/
theorem depth_le_rank {α : Type*} {Q k bound : ℕ} {μ : α → Measure} {cost depth : α → ℕ}
    (hk : 2 ≤ k) (hstep : ∀ x : α, RecStep Q k μ cost x)
    (heff : ∀ x : α, (μ x).effBase ≤ bound + 1)
    (hdepth : ∀ x : α,
      depth x ≤ (((hstep x).children ++ (hstep x).certCalls ++ (hstep x).halfCalls).map
        fun y => depth y + 1).foldr max 0)
    (x : α) :
    depth x ≤ (μ x).rank bound := by
  induction hm : μ x using Measure.wf_lt.induction generalizing x with
  | _ m ih =>
    subst hm
    have hfold : ∀ l : List α, (∀ y ∈ l, depth y + 1 ≤ (μ x).rank bound) →
        (l.map fun y => depth y + 1).foldr max 0 ≤ (μ x).rank bound := fun l hl => by
      induction l with
      | nil => exact Nat.zero_le _
      | cons y ys ihy =>
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hl y List.mem_cons_self)
          (ihy fun z hz => hl z (List.mem_cons_of_mem _ hz))
    refine (hdepth x).trans (hfold _ fun y hy => ?_)
    have hlt : (μ y).Lt (μ x) := by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact (hstep x).child_lt hy
      · obtain ⟨-, hw⟩ := (hstep x).cert_measure y hy
        have hp : 1 ≤ (μ x).win := by
          by_contra h0
          exact List.not_mem_nil (((hstep x).zero_win_counted (by omega)).1 ▸ hy)
        exact Measure.lt_of_win_lt (lt_of_le_of_lt hw (Nat.div_lt_self hp hk))
      · obtain ⟨-, hw⟩ := (hstep x).half_measure y hy
        have hp : 1 ≤ (μ x).win := by
          by_contra h0
          exact List.not_mem_nil (((hstep x).zero_win_counted (by omega)).2 ▸ hy)
        exact Measure.lt_of_win_lt (lt_of_le_of_lt hw (Nat.div_lt_self hp one_lt_two))
    have hrd := ih (μ y) hlt y rfl
    have hrlt := Measure.rank_lt_of_lt hlt (heff y)
    omega

end MacroRecurrence

/-! ### 5. Inline boundary witnesses -/

-- Concrete boundary witnesses for `labelThreshold` and `LabelInv` at `n = 0, 1, 2`.
private example :
    labelThreshold 0 = 2048 ∧ labelThreshold 1 = 2048 ∧ LabelInv 2 2 1 :=
  ⟨by simp, by simp, LabelInv.of_le_one le_rfl le_rfl⟩

-- Concrete witnesses for `johnson_step_label` at `s = 1` and `s = 2`, `m' = 2048`.
private example :
    1 * (Nat.log 2 2048 + 1) ^ 2 ≤ (Nat.log 2 (Nat.choose 2048 1) + 1) ^ 2 ∧
      2 * (Nat.log 2 2048 + 1) ^ 2 ≤ (Nat.log 2 (Nat.choose 2048 2) + 1) ^ 2 :=
  ⟨johnson_step_label le_rfl (by decide) (by decide),
    johnson_step_label le_rfl (by decide) (by decide)⟩

-- Concrete witness for `pot_branching_step` with `F + a + b = 4 ≤ Q ^ 2` on `p = 2, m = 4`,
-- any `Q ≥ 2`.
private example (Q : ℕ) (hQ : 2 ≤ Q) :
    (([] : List Measure).map fun x => 1 + (x.pot Q 2 + Q)).sum +
      2 * (1 + ((Measure.mk (2 / 2) none).pot Q 2 + Q)) +
      2 * (1 + ((Measure.mk (2 / 2) none).pot Q 2 + Q)) + Q ≤ pot Q 2 2 4 + Q :=
  pot_branching_step (Q := Q) (p := 2) (m := 4) (k := 2) (F := 0) (a := 2) (b := 2) (W := Q)
    (ch := []) (by decide) (by decide) (by decide) hQ le_rfl (by nlinarith)
    ⟨by simp, by simp, by simp⟩

-- Concrete witness for `pot_macroStep_le` on a small base (`m = 1`, `c = .m5`) with counted calls.
private example (Q : ℕ) (hQ : 2 ≤ Q) :
    (([] : List Measure).map fun x => 1 + (x.pot Q 2 + Q)).sum +
      2 * (1 + ((Measure.mk (2 / 2) none).pot Q 2 + Q)) +
      2 * (1 + ((Measure.mk (2 / 2) none).pot Q 2 + Q)) + Q ≤
      (Measure.mk 2 (some 1)).pot Q 2 + Q :=
  pot_macroStep_le (Q := Q) (p := 2) (k := 2) (m := 1) (F := 0) (a := 2) (b := 2) (W := Q)
    (c := .m5) (bo := some 1) (ch := []) (by decide) hQ le_rfl (by nlinarith)
    ⟨by simp, by simp, by simp⟩ (fun h => by cases h)
    (fun _ h => ⟨(Option.some.inj h).symm, le_rfl, by decide, by decide⟩)
    (fun h => by cases h) (fun h => by rcases h with h | h | h | h <;> cases h)
    (fun _ => Nat.zero_le _) (fun h => by cases h)

end Cslib.Algorithms.GraphIsomorphism.Babai.Recursion
