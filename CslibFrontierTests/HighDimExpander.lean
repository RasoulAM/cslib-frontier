/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (high-dimensional expander worked examples and boundary witnesses)

import CslibFrontier.Foundations.Combinatorics.HighDimExpander.CoveringCocycle
import CslibFrontier.Foundations.Combinatorics.HighDimExpander.CosetAmalgam
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked examples and boundary counterexamples for high-dimensional expanders

Passing witnesses and failing boundary counterexamples exercising the `HighDimExpander` API:

* **Complete complex `K_4^(3)`:** explicit `IsTwoSidedHDX (1 / 2)`,
  `HasCoboundaryExpansion Sym_3 2`, `IsConnected`, `NoConnectedCovering _ M`, `upOp_normSq_le`
  with `2 * a > d`, and computable face-count evaluation on `PureComplex.complete`.
* **Symbolic non-vacuity on `K_{10^11 + 3}^(4)`:** jointly satisfies all hypotheses of
  `hasCosystolicExpansion_of_local_coboundary_expansion`, `hasCoboundaryExpansion_of_h1_trivial`,
  and `hasCoboundaryExpansion_perm_of_local_and_no_covering` at `β₀ = 1`, `λ = 10⁻¹¹`.
* **Coset-amalgam trivial kernel:** `r₀ = 3`, `G = Equiv.Perm (Fin 2)`, `H = ![⊥, ⊤, ⊤]`
  satisfies `amalgamKernel H = ⊥` and `Z¹ = B¹` for every group `Γ`.
* **Bowtie boundary witness:** globally connected `PureComplex (Fin 5) 3` with disconnected vertex
  link `{4}`, failing `IsTwoSidedHDX lam` for every `lam < 1`.
* **Single triangle `Δ_2 = K_3^(3)`:** satisfies `HasCoboundaryExpansion Γ 3` and `IsTwoSidedHDX 1`,
  yet fails `IsTwoSidedHDX lam` for every `lam < 1` due to the `-1` eigenvalue of `K_2`.
* **Hollow triangle `C_3`:** explicit non-coboundary `Sym_2` `1`-cocycle whose `liftComplex` is the
  connected 6-cycle `C_6`, witnessing `¬ HasCoboundaryExpansion Sym_2 β` (`β > 0`) and
  `¬ NoConnectedCovering C_3 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HighDimExpander

open Finset Cslib.HighDimExpander
open scoped BigOperators

/-! ### Passing example 1: complete complex `K_4^(3)` and computable `PureComplex.complete` -/

/-- The `3`-uniform complete simplicial complex `K_4^(3)` on `4` vertices. -/
private def k4Complex : PureComplex (Fin 4) 3 :=
  PureComplex.complete univ 3 (by decide)

/-- Uniform top-level weighting on `K_4^(3)`. -/
private noncomputable def k4Weighted : WeightedPureComplex (Fin 4) 3 :=
  WeightedPureComplex.uniform k4Complex

/-- Computable face enumeration on `PureComplex.complete` matches `∑_{k ≤ 2} C(5, k) = 16`. -/
private example :
    (PureComplex.complete (univ : Finset (Fin 5)) 2 (by decide)).faces.card = 16 := by
  decide

/-- Regression test for `PureComplex.complete`: `Fin 20, d = 2` enumerates `1 + 20 + 190 = 211`
faces directly via `powersetCard` instead of `2^20 = 1048576` subsets. -/
private example :
    (PureComplex.complete (univ : Finset (Fin 20)) 2 (by decide)).faces.card = 211 := by
  decide +kernel

private theorem k4_isTwoSidedHDX : k4Weighted.IsTwoSidedHDX (1 / 2) := by
  have h := WeightedPureComplex.complete_isTwoSidedHDX
    (univ : Finset (Fin 4)) (d := 3) (by decide)
  have hval : (1 / (((univ : Finset (Fin 4)).card - 3 + 1 : ℕ) : ℝ)) = 1 / 2 := by
    norm_num
  rwa [hval] at h

private theorem k4_hasCoboundaryExpansion :
    k4Weighted.HasCoboundaryExpansion (Equiv.Perm (Fin 3)) 2 := by
  have h := WeightedPureComplex.complete_hasCoboundaryExpansion
    (univ : Finset (Fin 4)) (d := 3) (by omega) (by decide) (Equiv.Perm (Fin 3))
  have hval : (((univ : Finset (Fin 4)).card : ℝ) /
      (((univ : Finset (Fin 4)).card - 2 : ℕ) : ℝ)) = 2 := by
    norm_num
  rwa [hval] at h

private theorem k4_isConnected : k4Complex.IsConnected :=
  k4_isTwoSidedHDX.isConnected_of_lt_one (by omega) (by norm_num)

private theorem k4_noConnectedCovering (M : ℕ) : NoConnectedCovering k4Complex M :=
  (forall_isCoboundary_iff_noConnectedCovering (by omega) k4_isConnected M).mp fun _ _ _ _ hcoc =>
    WeightedPureComplex.complete_isCocycle_isCoboundary (univ : Finset (Fin 4)) (by omega)
      (by decide) hcoc

/-- `upOp_normSq_le` applies at `a = 2, m = 3, d = 3` (where `2 * a > d`). -/
private example (ψ : Finset (Fin 4) → ℝ)
    (hψ : wmean (k4Complex.level 2) (k4Weighted.weight 2) ψ = 0) :
    wnormSq (k4Complex.level 3) (k4Weighted.weight 3) (k4Weighted.upOp 2 3 ψ) ≤
      ((2 : ℝ) ^ 2 / 3 + 2 * (1 / 2)) * wnormSq (k4Complex.level 2) (k4Weighted.weight 2) ψ :=
  k4Weighted.upOp_normSq_le (a := 2) (m := 3) (by omega) (by omega) (by omega) k4_isTwoSidedHDX hψ

/-! ### Passing example 2: symbolic non-vacuity on `K_{10^11 + 3}^(4)` -/

private abbrev bigN : ℕ := 100000000003

private def bigComplex : PureComplex (Fin bigN) 4 :=
  PureComplex.complete univ 4 (by simp [bigN])

private noncomputable def bigWeighted : WeightedPureComplex (Fin bigN) 4 :=
  WeightedPureComplex.uniform bigComplex

private theorem big_isTwoSidedHDX : bigWeighted.IsTwoSidedHDX (1 / 100000000000) := by
  have h := WeightedPureComplex.complete_isTwoSidedHDX
    (univ : Finset (Fin bigN)) (d := 4) (by simp [bigN])
  have hval : (1 / (((univ : Finset (Fin bigN)).card - 4 + 1 : ℕ) : ℝ)) = 1 / 100000000000 := by
    simp [bigN]
  rwa [hval] at h

private theorem big_lam_le_spectralBound : (1 / 100000000000 : ℝ) ≤ cosysSpectralBound 1 := by
  unfold cosysSpectralBound cosysAlpha
  refine le_min le_rfl ?_
  rw [one_mul, le_div_iff₀ (by positivity)]
  have hsq : ((1 / 100000000000 : ℝ) * (80 * Real.sqrt 3)) ^ 2 ≤ 1 / 40000000 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact (Real.le_sqrt (by positivity) (by norm_num)).mpr hsq

private theorem big_local_coboundary (Γ : Type*) [Group Γ] (v : Fin bigN)
    (hv : ({v} : Finset (Fin bigN)) ∈ bigWeighted.complex.level 1) :
    (bigWeighted.link 1 {v} hv).HasCoboundaryExpansion Γ 1 := by
  dsimp only [bigWeighted, bigComplex]
  rw [WeightedPureComplex.uniform_complete_link_eq (univ : Finset (Fin bigN)) (by simp [bigN]) hv]
  have hcard : ((univ : Finset (Fin bigN)) \ {v}).card = bigN - 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
  have hge3 : 3 ≤ ((univ : Finset (Fin bigN)) \ {v}).card := by
    rw [hcard]; simp [bigN]
  have hcb := WeightedPureComplex.complete_hasCoboundaryExpansion
    ((univ : Finset (Fin bigN)) \ {v}) (d := 3) (by omega) hge3 Γ
  refine hcb.mono ?_
  rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), one_mul]
  exact Nat.cast_le.mpr (by omega)

/-- Non-vacuity of unconditional local-to-global `1`-cosystolic expansion for arbitrary `Γ`. -/
private theorem big_hasCosystolicExpansion (Γ : Type*) [Group Γ] :
    bigWeighted.HasCosystolicExpansion Γ (min cosysDistFactor⁻¹ (cosysThreshold 1)) :=
  bigWeighted.hasCosystolicExpansion_of_local_coboundary_expansion (by omega) (by norm_num)
    big_isTwoSidedHDX big_lam_le_spectralBound (big_local_coboundary Γ)

/-- Monotonicity of `HasCosystolicExpansion` yields an explicit positive constant `1 / 10^10`. -/
private example (Γ : Type*) [Group Γ] :
    bigWeighted.HasCosystolicExpansion Γ (1 / 10000000000) := by
  refine (big_hasCosystolicExpansion Γ).mono ?_
  unfold cosysDistFactor cosysThreshold cosysAlpha
  norm_num

/-- `HasCosystolicExpansion.hasCoboundaryExpansion_of_h1_trivial` needs no `0 ≤ β` hypothesis. -/
private example (Γ : Type*) [Group Γ] :
    bigWeighted.HasCoboundaryExpansion Γ (-1) :=
  ((big_hasCosystolicExpansion Γ).mono (by
    unfold cosysDistFactor cosysThreshold cosysAlpha
    norm_num)).hasCoboundaryExpansion_of_h1_trivial
      (fun _ hcoc => WeightedPureComplex.complete_isCocycle_isCoboundary
        (univ : Finset (Fin bigN)) (by omega) (by simp [bigN]) hcoc)

/-- Non-vacuity of unconditional local-to-global `1`-coboundary expansion for arbitrary `Γ`. -/
private theorem big_hasCoboundaryExpansion_general (Γ : Type*) [Group Γ] :
    bigWeighted.HasCoboundaryExpansion Γ (min cosysDistFactor⁻¹ (cosysThreshold 1)) :=
  bigWeighted.hasCoboundaryExpansion_of_h1_trivial (by omega) (by norm_num)
    big_isTwoSidedHDX big_lam_le_spectralBound (big_local_coboundary Γ)
    (fun _ hcoc => WeightedPureComplex.complete_isCocycle_isCoboundary
      (univ : Finset (Fin bigN)) (by omega) (by simp [bigN]) hcoc)

/-- Non-vacuity of the covering-free permutation coboundary corollary without manual `hconn`. -/
private theorem big_hasCoboundaryExpansion_perm :
    bigWeighted.HasCoboundaryExpansion (Equiv.Perm (Fin 3))
      (min cosysDistFactor⁻¹ (cosysThreshold 1)) := by
  have hconn : bigComplex.IsConnected :=
    big_isTwoSidedHDX.isConnected_of_lt_one (by omega) (by norm_num)
  have hno : NoConnectedCovering bigComplex 3 :=
    (forall_isCoboundary_iff_noConnectedCovering (by omega) hconn 3).mp fun _ _ _ _ hcoc =>
      WeightedPureComplex.complete_isCocycle_isCoboundary (univ : Finset (Fin bigN))
        (by omega) (by simp [bigN]) hcoc
  exact hasCoboundaryExpansion_perm_of_local_and_no_covering bigWeighted (by omega) (M := 3)
    le_rfl hno (by norm_num) big_isTwoSidedHDX big_lam_le_spectralBound
    (big_local_coboundary (Equiv.Perm (Fin 3)))

/-! ### Passing example 3: `CosetAmalgam` trivial amalgam kernel -/

private def trivSubgroups : Fin 3 → Subgroup (Equiv.Perm (Fin 2)) :=
  ![⊥, ⊤, ⊤]

private theorem trivSubgroups_gen : ⨆ i : Fin 3, trivSubgroups i = ⊤ :=
  top_unique <| by
    have h1 : trivSubgroups 1 = ⊤ := rfl
    exact h1 ▸ le_iSup trivSubgroups 1

private theorem trivSubgroups_amalgamKernel_eq_bot : amalgamKernel trivSubgroups = ⊥ := by
  let inv : Equiv.Perm (Fin 2) →* AmalgamGroup trivSubgroups :=
    (amalgamOf trivSubgroups 1).comp
      { toFun := fun g => ⟨g, trivial⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hleft : ∀ x : AmalgamGroup trivSubgroups, inv (amalgamProj trivSubgroups x) = x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H w =>
      induction w using Monoid.CoprodI.induction_on with
      | one => simp only [QuotientGroup.mk_one, map_one]
      | of i h =>
        change inv (amalgamProj trivSubgroups (amalgamOf trivSubgroups i h)) =
          amalgamOf trivSubgroups i h
        rw [amalgamProj_of]
        exact amalgamOf_eq_of_mem trivSubgroups (i := 1) (j := i) trivial h.property
      | mul a b iha ihb =>
        rw [QuotientGroup.mk_mul, map_mul, map_mul, iha, ihb]
  ext x
  simp only [amalgamKernel, MonoidHom.mem_ker, Subgroup.mem_bot]
  exact ⟨fun hx => by rw [← hleft x, hx, map_one], fun hx => by rw [hx, map_one]⟩

private theorem trivSubgroups_isCoboundary (Γ : Type*) [Group Γ]
    [DecidableEq (CosetVertex trivSubgroups)]
    (φ : Cochain1 (cosetComplex trivSubgroups) Γ) (hcoc : φ.IsCocycle) :
    φ.IsCoboundary := by
  refine cosetComplex_isCoboundary_of_trivial_hom (by omega) trivSubgroups_gen ?_ hcoc
  intro f
  ext ⟨k, hk⟩
  have hk1 : k = 1 := by simpa [trivSubgroups_amalgamKernel_eq_bot] using hk
  have h1 : (⟨k, hk⟩ : amalgamKernel trivSubgroups) = 1 := Subtype.ext hk1
  rw [h1, map_one, one_apply]

/-! ### Failing witness 1: bowtie complex (connected global graph, disconnected vertex link) -/

private def bowtieComplex : PureComplex (Fin 5) 3 where
  faces := ({0, 1, 4} : Finset (Fin 5)).powerset ∪ ({2, 3, 4} : Finset (Fin 5)).powerset
  down_closed := by
    intro s t hs hts
    simp only [mem_union, mem_powerset] at hs ⊢
    exact hs.imp (hts.trans ·) (hts.trans ·)
  nonempty_top := ⟨{0, 1, 4}, by decide⟩
  pure := by
    intro s hs
    simp only [mem_union, mem_powerset] at hs
    rcases hs with h | h
    · exact ⟨{0, 1, 4}, by decide, by decide, h⟩
    · exact ⟨{2, 3, 4}, by decide, by decide, h⟩

private theorem bowtie_isConnected : bowtieComplex.IsConnected := by
  have hadj : ∀ x : Fin 5, x ≠ 4 → bowtieComplex.edgeAdj x 4 := by
    intro x hx
    unfold PureComplex.edgeAdj
    fin_cases x
    · decide
    · decide
    · decide
    · decide
    · exact (hx rfl).elim
  intro u _ v _
  have hu4 : Relation.ReflTransGen bowtieComplex.edgeAdj u 4 := by
    by_cases h : u = 4
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (hadj u h)
  have h4v : Relation.ReflTransGen bowtieComplex.edgeAdj 4 v := by
    by_cases h : v = 4
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (bowtieComplex.edgeAdj_symm (hadj v h))
  exact hu4.trans h4v

private theorem bowtie_link_edge_props :
    let W := WeightedPureComplex.uniform bowtieComplex
    ∀ a b : Fin 5, (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) →
      W.condWeight 1 {4} 1 {a} = 1 / 4 ∧ bowtieComplex.linkLevel ({4} ∪ {a}) 1 = {{b}} := by
  intro W a b hab
  have h4L : ({4} : Finset (Fin 5)) ∈ bowtieComplex.level 1 := by decide
  have htop_card : (bowtieComplex.level 3).card = 2 := by decide
  have hw1_4 : W.weight 1 {4} = 1 / 3 := by
    rw [W.weight_of_mem h4L, WeightedPureComplex.uniform_complex]
    have hfilt : (bowtieComplex.level 3).filter (fun F => ({4} : Finset (Fin 5)) ⊆ F) =
        {{0, 1, 4}, {2, 3, 4}} := by decide
    have hsub : ∀ F ∈ (bowtieComplex.level 3).filter (fun F => ({4} : Finset (Fin 5)) ⊆ F),
        W.topWeight F = (2 : ℝ)⁻¹ := fun F hF => by
      simp only [W, WeightedPureComplex.uniform, (mem_filter.mp hF).1, ↓reduceIte, htop_card]
      norm_num
    rw [sum_congr rfl hsub, hfilt, sum_pair (by decide)]
    norm_num
  have h_case : ∀ a b : Fin 5,
      ({a, 4} : Finset (Fin 5)) ∈ bowtieComplex.level 2 →
      ((bowtieComplex.level 3).filter (fun F => ({a, 4} : Finset (Fin 5)) ⊆ F)).card = 1 →
      ({a} : Finset (Fin 5)) ∈ bowtieComplex.linkLevel {4} 1 →
      bowtieComplex.linkLevel ({4} ∪ {a}) 1 = {{b}} →
      W.condWeight 1 {4} 1 {a} = 1 / 4 ∧ bowtieComplex.linkLevel ({4} ∪ {a}) 1 = {{b}} := by
    intro a b ha4 hcard haL hnb
    have hw2 : W.weight 2 {a, 4} = 1 / 6 := by
      rw [W.weight_of_mem ha4, WeightedPureComplex.uniform_complex]
      have hsub : ∀ F ∈ (bowtieComplex.level 3).filter (fun F => ({a, 4} : Finset (Fin 5)) ⊆ F),
          W.topWeight F = (2 : ℝ)⁻¹ := fun F hF => by
        simp only [W, WeightedPureComplex.uniform, (mem_filter.mp hF).1, ↓reduceIte, htop_card]
        norm_num
      rw [sum_congr rfl hsub, sum_const, hcard, one_nsmul]
      norm_num
    refine ⟨?_, hnb⟩
    rw [W.condWeight_of_mem h4L haL, show ({a} : Finset (Fin 5)) ∪ {4} = {a, 4} from rfl,
      hw2, hw1_4]
    norm_num
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h_case 0 1 (by decide) (by decide) (by decide) (by decide)
  · exact h_case 1 0 (by decide) (by decide) (by decide) (by decide)
  · exact h_case 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact h_case 3 2 (by decide) (by decide) (by decide) (by decide)

private theorem bowtie_not_isTwoSidedHDX {lam : ℝ} (hlam : lam < 1) :
    ¬ (WeightedPureComplex.uniform bowtieComplex).IsTwoSidedHDX lam := by
  let W := WeightedPureComplex.uniform bowtieComplex
  intro hW
  have h4 : ({4} : Finset (Fin 5)) ∈ W.complex.level 1 := by decide
  have hlink1 : W.complex.linkLevel {4} 1 = {{0}, {1}, {2}, {3}} := by decide
  have hwt0 := (bowtie_link_edge_props 0 1 (Or.inl ⟨rfl, rfl⟩)).1
  have hwt1 := (bowtie_link_edge_props 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
  have hwt2 := (bowtie_link_edge_props 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1
  have hwt3 := (bowtie_link_edge_props 3 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).1
  let f : Finset (Fin 5) → ℝ := fun s => if s = {0} ∨ s = {1} then 1 else -1
  have hmean : wmean (W.complex.linkLevel {4} 1) (W.condWeight 1 {4} 1) f = 0 := by
    rw [wmean, hlink1, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, hwt0, hwt1, hwt2, hwt3]
    norm_num [f]
  have hstep : ∀ a b : Fin 5,
      ({a} : Finset (Fin 5)) ∈ bowtieComplex.linkLevel {4} 1 →
      bowtieComplex.linkLevel ({4} ∪ {a}) 1 = {{b}} → f {b} = f {a} →
      (W.link 1 {4} h4).swapWalk 1 1 f {a} = f {a} := by
    intro a b haL hnb hfb
    have hnb' : (W.link 1 {4} h4).complex.linkLevel {a} 1 = {{b}} := by
      rw [WeightedPureComplex.link_complex,
        W.complex.link_linkLevel_eq h4 (mem_filter.mp haL).1 1]
      exact hnb
    have hsum1 := (W.link 1 {4} h4).sum_condWeight_eq_one (r := 1) (t := 1) (by omega) haL
    rw [hnb', sum_singleton] at hsum1
    rw [WeightedPureComplex.swapWalk, hnb', sum_singleton, hsum1, one_mul, hfb]
  have hwalk : ∀ u ∈ W.complex.linkLevel {4} 1, (W.link 1 {4} h4).swapWalk 1 1 f u = f u := by
    intro u hu
    rw [hlink1] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hstep 0 1 (by decide) (by decide) (by simp [f])
    · exact hstep 1 0 (by decide) (by decide) (by simp [f])
    · exact hstep 2 3 (by decide) (by decide) (by simp [f])
    · exact hstep 3 2 (by decide) (by decide) (by simp [f])
  have hbd := hW.2 1 {4} h4 (by omega) f hmean
  have hnorm_eq : wnormSq (W.complex.linkLevel {4} 1) (W.condWeight 1 {4} 1)
      ((W.link 1 {4} h4).swapWalk 1 1 f) =
      wnormSq (W.complex.linkLevel {4} 1) (W.condWeight 1 {4} 1) f :=
    sum_congr rfl fun u hu => by rw [hwalk u hu]
  have hnorm_one : wnormSq (W.complex.linkLevel {4} 1) (W.condWeight 1 {4} 1) f = 1 := by
    rw [wnormSq, hlink1, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, hwt0, hwt1, hwt2, hwt3]
    norm_num [f]
  rw [hnorm_eq, hnorm_one] at hbd
  nlinarith [hW.1]

/-! ### Failing witness 2: single triangle `Δ_2 = K_3^(3)` (two-sided `-1` eigenvalue boundary) -/

private def triComplex : PureComplex (Fin 3) 3 :=
  PureComplex.complete univ 3 (by decide)

private noncomputable def triWeighted : WeightedPureComplex (Fin 3) 3 :=
  WeightedPureComplex.uniform triComplex

private theorem tri_hasCoboundaryExpansion (Γ : Type*) [Group Γ] :
    triWeighted.HasCoboundaryExpansion Γ 3 := by
  have h := WeightedPureComplex.complete_hasCoboundaryExpansion
    (univ : Finset (Fin 3)) (d := 3) (by omega) (by decide) Γ
  have hval : (((univ : Finset (Fin 3)).card : ℝ) /
      (((univ : Finset (Fin 3)).card - 2 : ℕ) : ℝ)) = 3 := by
    norm_num
  rwa [hval] at h

private theorem tri_isTwoSidedHDX_one : triWeighted.IsTwoSidedHDX 1 := by
  have h := WeightedPureComplex.complete_isTwoSidedHDX
    (univ : Finset (Fin 3)) (d := 3) (by decide)
  have hval : (1 / (((univ : Finset (Fin 3)).card - 3 + 1 : ℕ) : ℝ)) = 1 := by
    norm_num
  rwa [hval] at h

private theorem tri_not_isTwoSidedHDX_lt_one {lam : ℝ} (hlam : lam < 1) :
    ¬ triWeighted.IsTwoSidedHDX lam := by
  intro hW
  have h0 : ({0} : Finset (Fin 3)) ∈ triWeighted.complex.level 1 := by decide
  have hlink1 : triWeighted.complex.linkLevel {0} 1 = {{1}, {2}} := by decide
  have hwt1 : triWeighted.condWeight 1 {0} 1 {1} = 1 / 2 := by
    have h := WeightedPureComplex.uniform_complete_condWeight (univ : Finset (Fin 3)) (d := 3)
      (r := 1) (k := 1) (by decide) (by omega) (τ := {0}) (σ := {1}) (by decide) (by decide)
    simpa [triWeighted, triComplex] using h
  have hwt2 : triWeighted.condWeight 1 {0} 1 {2} = 1 / 2 := by
    have h := WeightedPureComplex.uniform_complete_condWeight (univ : Finset (Fin 3)) (d := 3)
      (r := 1) (k := 1) (by decide) (by omega) (τ := {0}) (σ := {2}) (by decide) (by decide)
    simpa [triWeighted, triComplex] using h
  let f : Finset (Fin 3) → ℝ := fun s => if s = {1} then 1 else -1
  have hmean :
      wmean (triWeighted.complex.linkLevel {0} 1) (triWeighted.condWeight 1 {0} 1) f = 0 := by
    rw [wmean, hlink1, sum_pair (by decide), hwt1, hwt2]
    norm_num [f]
  have hwalk_step : ∀ a b : Fin 3,
      ({a} : Finset (Fin 3)) ∈ triComplex.linkLevel {0} 1 →
      triComplex.linkLevel ({0} ∪ {a}) 1 = {{b}} →
      (triWeighted.link 1 {0} h0).swapWalk 1 1 f {a} = f {b} := by
    intro a b haL hnb
    have hL : (triWeighted.link 1 {0} h0).complex.linkLevel {a} 1 = {{b}} := by
      rw [WeightedPureComplex.link_complex,
        triWeighted.complex.link_linkLevel_eq h0 (mem_filter.mp haL).1 1]
      exact hnb
    have hs1 := (triWeighted.link 1 {0} h0).sum_condWeight_eq_one (r := 1) (t := 1) (by omega) haL
    rw [hL, sum_singleton] at hs1
    rw [WeightedPureComplex.swapWalk, hL, sum_singleton, hs1, one_mul]
  have hwalk1 : (triWeighted.link 1 {0} h0).swapWalk 1 1 f {1} = -1 := by
    rw [hwalk_step 1 2 (by decide) (by decide)]
    simp [f]
  have hwalk2 : (triWeighted.link 1 {0} h0).swapWalk 1 1 f {2} = 1 := by
    rw [hwalk_step 2 1 (by decide) (by decide)]
    simp [f]
  have hbd := hW.2 1 {0} h0 (by omega) f hmean
  rw [wnormSq, wnormSq, hlink1, sum_pair (by decide), sum_pair (by decide),
    hwt1, hwt2, hwalk1, hwalk2] at hbd
  simp only [f, ↓reduceIte, show ({2} : Finset (Fin 3)) ≠ {1} by decide] at hbd
  nlinarith [hW.1]

/-! ### Failing witness 3: hollow triangle `C_3` (non-coboundary `Sym_2` cocycle, `2`-cover) -/

private def c3Complex : PureComplex (Fin 3) 2 :=
  PureComplex.complete univ 2 (by decide)

private noncomputable def c3Weighted : WeightedPureComplex (Fin 3) 2 :=
  WeightedPureComplex.uniform c3Complex

private def c3Cocycle : Cochain1 c3Complex (Equiv.Perm (Fin 2)) where
  val u v := if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Equiv.swap 0 1 else 1
  inv_symm {u v} _ := by
    by_cases h : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
    · have h' : (v = 0 ∧ u = 2) ∨ (v = 2 ∧ u = 0) := by tauto
      simp only [h, h', ↓reduceIte]
      exact (Equiv.swap_inv (0 : Fin 2) 1).symm
    · have h' : ¬ ((v = 0 ∧ u = 2) ∨ (v = 2 ∧ u = 0)) := by tauto
      simp only [h, h', ↓reduceIte, inv_one]

private theorem c3Cocycle_isCocycle : c3Cocycle.IsCocycle := by
  intro t ht
  have hc := c3Complex.card_le_dim (PureComplex.mem_level.mp ht).1
  have ht3 := (PureComplex.mem_level.mp ht).2
  omega

private theorem c3Cocycle_not_isCoboundary : ¬ c3Cocycle.IsCoboundary := by
  rintro ⟨g, hg⟩
  have h01 : c3Cocycle.val 0 1 = (g 0)⁻¹ * g 1 := hg (by decide)
  have h12 : c3Cocycle.val 1 2 = (g 1)⁻¹ * g 2 := hg (by decide)
  have h20 : c3Cocycle.val 2 0 = (g 2)⁻¹ * g 0 := hg (by decide)
  have hprod : c3Cocycle.val 0 1 * c3Cocycle.val 1 2 * c3Cocycle.val 2 0 = 1 := by
    rw [h01, h12, h20]
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
  have hne : (Equiv.swap (0 : Fin 2) 1) 0 ≠ (1 : Equiv.Perm (Fin 2)) 0 := by decide
  have heq : c3Cocycle.val 0 1 * c3Cocycle.val 1 2 * c3Cocycle.val 2 0 = Equiv.swap 0 1 := by
    simp [c3Cocycle]
  exact hne (by rw [← heq, hprod])

private theorem c3_not_hasCoboundaryExpansion {β : ℝ} (hβ : 0 < β) :
    ¬ c3Weighted.HasCoboundaryExpansion (Equiv.Perm (Fin 2)) β := by
  intro hcb
  have h := hcb c3Cocycle
  have hd0 : c3Weighted.defectWeight c3Cocycle = 0 :=
    (c3Weighted.defectWeight_eq_zero_iff c3Cocycle).mpr c3Cocycle_isCocycle
  have hpos : 0 < c3Weighted.coboundaryDist c3Cocycle :=
    lt_of_le_of_ne (c3Weighted.coboundaryDist_nonneg c3Cocycle) fun heq =>
      c3Cocycle_not_isCoboundary ((c3Weighted.coboundaryDist_eq_zero_iff c3Cocycle).mp heq.symm)
  nlinarith

/-- The `2`-sheeted `liftComplex` of `c3Cocycle` is the connected `6`-cycle `C_6`. -/
private theorem c3_liftComplex_isConnected :
    (liftComplex c3Complex (by omega) (by omega) c3Cocycle_isCocycle).IsConnected := by
  set Xt := liftComplex c3Complex (by omega) (by omega) c3Cocycle_isCocycle
  have step : ∀ (u v : Fin 3) (s : Fin 2), ({u, v} : Finset (Fin 3)) ∈ c3Complex.level 2 →
      Xt.edgeAdj (v, s) (u, c3Cocycle.val u v s) := fun u v s huv =>
    liftComplex_edgeAdj (by omega) (by omega) c3Cocycle_isCocycle huv s
  have e01 : Xt.edgeAdj (0, 0) (1, 0) := by
    simpa [c3Cocycle] using step 1 0 0 (by decide)
  have e12 : Xt.edgeAdj (1, 0) (2, 0) := by
    simpa [c3Cocycle] using step 2 1 0 (by decide)
  have e20 : Xt.edgeAdj (2, 0) (0, 1) := by
    simpa [c3Cocycle] using step 0 2 0 (by decide)
  have e01' : Xt.edgeAdj (0, 1) (1, 1) := by
    simpa [c3Cocycle] using step 1 0 1 (by decide)
  have e12' : Xt.edgeAdj (1, 1) (2, 1) := by
    simpa [c3Cocycle] using step 2 1 1 (by decide)
  have hreach : ∀ w : Fin 3 × Fin 2, Relation.ReflTransGen Xt.edgeAdj (0, 0) w := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact Relation.ReflTransGen.refl
    · exact ((Relation.ReflTransGen.single e01).tail e12).tail e20
    · exact Relation.ReflTransGen.single e01
    · exact (((Relation.ReflTransGen.single e01).tail e12).tail e20).tail e01'
    · exact (Relation.ReflTransGen.single e01).tail e12
    · exact ((((Relation.ReflTransGen.single e01).tail e12).tail e20).tail e01').tail e12'
  have hsymm : ∀ {a b : Fin 3 × Fin 2}, Relation.ReflTransGen Xt.edgeAdj a b →
      Relation.ReflTransGen Xt.edgeAdj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (Xt.edgeAdj_symm hbc)).trans ih
  intro u _ v _
  exact (hsymm (hreach u)).trans (hreach v)

private theorem c3_not_noConnectedCovering : ¬ NoConnectedCovering c3Complex 2 := fun hno =>
  hno 2 le_rfl le_rfl (liftComplex c3Complex (by omega) (by omega) c3Cocycle_isCocycle) Prod.fst
    (liftComplex_isCovering (by omega) (by omega) c3Cocycle_isCocycle)
    c3_liftComplex_isConnected

end CslibFrontierTests.HighDimExpander
