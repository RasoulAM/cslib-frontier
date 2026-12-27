/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Cochain
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.SwapWalk
public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Unramified coverings, `Sym_r` 1-cocycles, and cosystolic-to-coboundary collapse

For any connected finite pure `d`-uniform abstract simplicial
complex `X` (`d ≥ 3`, matching `2`-dimensional faces `X[3]`) and integer `M ≥ 2`:

1. **Covering-cocycle equivalence:** `Z¹(X; Equiv.Perm (Fin r)) = B¹(X; Equiv.Perm (Fin r))` for
   all `r ≤ M` if and only if `X` admits no connected unramified `m`-sheeted simplicial covering for
   any `2 ≤ m ≤ M`. Specifically, every connected unramified `m`-sheeted covering (`m ≥ 2`) produces
   an explicit non-coboundary cocycle `ψ ∈ Z¹(X; Sym_m) \ B¹(X; Sym_m)`.
2. **Cosystolic-to-coboundary collapse:** Combining vanishing of connected `m`-sheeted coverings
   (`2 ≤ m ≤ M`) with small-defect cosystolic expansion (`wt(δφ) < η₀ → dist(φ, Z¹) ≤ κ⁻¹ wt(δφ)`)
   upgrades it to full global `1`-coboundary expansion `h¹(X; Sym_r) ≥ min κ η₀`.
3. **End-to-end corollary:** Chaining local-to-global cosystolic expansion (`LocalToGlobal`) with
   covering-cocycle collapse yields explicit positive global `1`-coboundary expansion
   `h¹(X; Sym_r) ≥ min (C₀⁻¹) (δ₀(β₀))` on any two-sided `λ`-HDX (`d ≥ 4`, `λ ≤ λ_cosys(β₀)`) with
   expanding vertex links and no connected unramified `m`-sheeted coverings (`2 ≤ m ≤ M`), deriving
   `1`-skeleton connectedness automatically via `IsTwoSidedHDX.isConnected_of_lt_one`.

## Main definitions

* `Cslib.HighDimExpander.PureComplex.edgeAdj`: adjacency of the `1`-skeleton `(V(X), X[2])`.
* `Cslib.HighDimExpander.PureComplex.IsConnected`: path-connectedness of the `1`-skeleton.
* `Cslib.HighDimExpander.UnramifiedCovering`: unramified `m`-sheeted simplicial covering.
* `Cslib.HighDimExpander.NoConnectedCovering`: absence of connected unramified `m`-sheeted coverings
  for `2 ≤ m ≤ M`.
* `Cslib.HighDimExpander.liftComplex`: the `r`-sheeted simplicial covering `X_ψ` induced by a
  `1`-cocycle `ψ ∈ Z¹(X; Sym_r)`.

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.IsTwoSidedHDX.isConnected_of_lt_one`: every two-sided
  `λ`-HDX with `2 ≤ d` and `λ < 1` has a connected `1`-skeleton.
* `Cslib.HighDimExpander.isCoboundary_of_no_connected_covering`: no connected coverings implies
  every `Sym_r` `1`-cocycle is a `1`-coboundary.
* `Cslib.HighDimExpander.exists_nonCoboundary_cocycle_of_covering`: every connected `m`-sheeted
  covering yields a non-coboundary `Sym_m` `1`-cocycle.
* `Cslib.HighDimExpander.forall_isCoboundary_iff_noConnectedCovering`: full `↔` equivalence.
* `Cslib.HighDimExpander.hasCoboundaryExpansion_of_noConnectedCovering`: cosystolic-to-coboundary
  collapse for `Sym_r` (`r ≤ M`).
* `Cslib.HighDimExpander.hasCoboundaryExpansion_perm_of_local_and_no_covering`: combined
  local-to-global + no-covering global coboundary expansion theorem.

## Scope

The coboundary-expansion theorems here use the discrete `0-1` edge metric of [DinurMeshulam2019]
and [DiksteinDinur2024], rather than the normalized permutation Hamming metric on `Sym(n)` of
[ChapmanLubotzky2024I] (Section 5.2, footnote 20). The covering-cocycle correspondence and
cohomology-vanishing collapse correspond to [DinurMeshulam2019] (Thm. 3-4) and
[ChapmanLubotzky2024I] (Section 5.5 Fact 5.10, Section 6.1).

## References

* [ChapmanLubotzky2024I]: M. Chapman and A. Lubotzky, *Stability of Homomorphisms, Coverings and
  Cocycles I: Equivalence* (arXiv:2310.17474v2), Section 5.2 footnote 20, Section 5.5 Fact 5.10,
  and Section 6.1.
* [DiksteinDinur2024]: Y. Dikstein and I. Dinur, *Coboundary and cosystolic expansion without
  dependence on dimension or degree* (arXiv:2304.01608v3), Section 2.1.
* [DinurMeshulam2019]: I. Dinur and R. Meshulam, *Near Coverings and Cosystolic Expansion*
  (arXiv:1909.08507v1), Thm. 3 and Thm. 4.
-/

open scoped BigOperators
open Finset

namespace Cslib.HighDimExpander

public section

section CoveringDef

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The `1`-skeleton adjacency relation on `X`: vertices `u, v` are adjacent iff `{u, v} ∈ X[2]`. -/
@[expose] def PureComplex.edgeAdj {d : ℕ} (X : PureComplex α d) (u v : α) : Prop :=
  ({u, v} : Finset α) ∈ X.level 2

/-- Symmetry of `edgeAdj`. -/
theorem PureComplex.edgeAdj_symm {d : ℕ} (X : PureComplex α d) {u v : α}
    (h : X.edgeAdj u v) : X.edgeAdj v u := by
  unfold PureComplex.edgeAdj at h ⊢; rwa [pair_comm]

/-- Distinctness of endpoints of an edge in `edgeAdj`. -/
theorem PureComplex.edgeAdj_ne {d : ℕ} (X : PureComplex α d) {u v : α}
    (h : X.edgeAdj u v) : u ≠ v :=
  Cochain1.ne_of_mem_level_two h

/-- Endpoints of an edge in `edgeAdj` belong to `X.verts`. -/
theorem PureComplex.edgeAdj_mem_left {d : ℕ} (X : PureComplex α d) {u v : α}
    (h : X.edgeAdj u v) : u ∈ X.verts :=
  X.mem_verts_iff.mpr (X.down_closed (PureComplex.mem_level.mp h).1
    (singleton_subset_iff.mpr (mem_insert_self u {v})))

/-- A pure `d`-uniform simplicial complex is connected if its `1`-skeleton graph is connected. -/
@[expose] def PureComplex.IsConnected {d : ℕ} (X : PureComplex α d) : Prop :=
  ∀ u ∈ X.verts, ∀ v ∈ X.verts, Relation.ReflTransGen X.edgeAdj u v

/-- **Two-sided local spectral expansion implies `1`-skeleton connectivity:**
for any weighted pure `d`-uniform complex (`2 ≤ d`) that is a two-sided `λ`-HDX with `λ < 1`,
the underlying `1`-skeleton is connected. -/
theorem WeightedPureComplex.IsTwoSidedHDX.isConnected_of_lt_one {d : ℕ}
    {W : WeightedPureComplex α d} {lam : ℝ}
    (hW : W.IsTwoSidedHDX lam) (hd : 2 ≤ d) (hlam : lam < 1) :
    W.complex.IsConnected := by
  classical
  intro u₀ hu₀ v₀ hv₀
  by_contra hnot
  set C : Finset (Finset α) := (W.complex.level 1).filter
    (fun s => ∃ x, s = {x} ∧ Relation.ReflTransGen W.complex.edgeAdj u₀ x)
  have hCsub : C ⊆ W.complex.level 1 := filter_subset _ _
  have hu0L : ({u₀} : Finset α) ∈ W.complex.level 1 :=
    PureComplex.mem_level.mpr ⟨W.complex.mem_verts_iff.mp hu₀, card_singleton u₀⟩
  have hv0L : ({v₀} : Finset α) ∈ W.complex.level 1 :=
    PureComplex.mem_level.mpr ⟨W.complex.mem_verts_iff.mp hv₀, card_singleton v₀⟩
  have hu0C : ({u₀} : Finset α) ∈ C :=
    mem_filter.mpr ⟨hu0L, u₀, rfl, Relation.ReflTransGen.refl⟩
  have hv0C : ({v₀} : Finset α) ∉ C := by
    intro hmem
    obtain ⟨_, x, hx, hreach⟩ := mem_filter.mp hmem
    exact hnot (singleton_injective hx ▸ hreach)
  set p := ∑ s ∈ C, W.weight 1 s
  have hp_pos : 0 < p :=
    lt_of_lt_of_le (W.weight_pos hu0L)
      (single_le_sum (fun s _ => W.weight_nonneg 1 s) hu0C)
  have hp_lt : p < 1 := by
    have hsub : insert ({v₀} : Finset α) C ⊆ W.complex.level 1 := insert_subset hv0L hCsub
    have hle : W.weight 1 {v₀} + p ≤ 1 := by
      rw [← sum_insert hv0C, ← W.sum_weight_eq_one (r := 1) (by omega)]
      exact sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => W.weight_nonneg 1 s
    linarith [W.weight_pos hv0L]
  set f : Finset α → ℝ := fun s => (if s ∈ C then 1 else 0) - p
  have hsum1 := W.sum_weight_eq_one (r := 1) (by omega)
  have hmean : wmean (W.complex.level 1) (W.weight 1) f = 0 := by
    have hm : wmean (W.complex.level 1) (W.weight 1)
        (fun s => if s ∈ C then (1 : ℝ) else 0) = p := by
      simp only [wmean, mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hCsub, p]
    simpa only [hm] using wmean_sub_wmean hsum1 (fun s => if s ∈ C then (1 : ℝ) else 0)
  have hfixed : ∀ s ∈ W.complex.level 1, W.swapWalk 1 1 f s = f s := by
    intro s hs
    obtain ⟨x, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hs).2
    have hconst : ∀ t ∈ W.complex.linkLevel {x} 1, f t = f {x} := fun t ht => by
      obtain ⟨y, rfl⟩ := card_eq_one.mp (PureComplex.mem_linkLevel.mp ht).2.2.2
      have hxy : W.complex.edgeAdj x y := by
        change ({x, y} : Finset α) ∈ W.complex.level 2
        exact (singleton_union x {y}) ▸ W.complex.union_mem_level_of_mem_linkLevel hs ht
      have hiff : ({y} : Finset α) ∈ C ↔ ({x} : Finset α) ∈ C := by
        simp only [C, mem_filter, singleton_inj, exists_eq_left', hs,
          W.complex.linkLevel_subset_level {x} 1 ht, true_and]
        exact ⟨fun h => h.tail (W.complex.edgeAdj_symm hxy), fun h => h.tail hxy⟩
      simp only [f, hiff]
    unfold WeightedPureComplex.swapWalk
    rw [sum_congr rfl fun t ht => by rw [hconst t ht], ← sum_mul,
      W.sum_condWeight_eq_one (r := 1) (t := 1) hd hs, one_mul]
  have hnorm_eq : wnormSq (W.complex.level 1) (W.weight 1) (W.swapWalk 1 1 f) =
      wnormSq (W.complex.level 1) (W.weight 1) f :=
    sum_congr rfl fun s hs => by rw [hfixed s hs]
  have hspec := W.swapWalk_one_one_normSq_le hW hd hmean
  rw [hnorm_eq, wnormSq_indicator_sub_mean hCsub hsum1] at hspec
  have hprod : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt)
  have hlam2 : 1 ≤ lam ^ 2 := by nlinarith
  nlinarith [hW.1]

/-- `UnramifiedCovering X Xtilde m p` witnesses that `(Xtilde, p)` is an unramified `m`-sheeted
simplicial covering of the pure `d`-uniform complex `X` via vertex map `p : β → α`:
1. `p` maps every face of `Xtilde` injectively to a face of `X` of the same cardinality;
2. every fiber `p⁻¹(v) ∩ V(Xtilde)` (`v ∈ V(X)`) has exact cardinality `m`;
3. `p` is a local star isomorphism: for every `w ∈ V(Xtilde)` and face `F ∈ X` containing `p w`,
   there is a unique face `s ∈ Xtilde` containing `w` with `s.image p = F`. -/
structure UnramifiedCovering {d : ℕ} (X : PureComplex α d) (Xtilde : PureComplex β d)
    (m : ℕ) (p : β → α) : Prop where
  /-- `p` is injective on every face `s ∈ Xtilde.faces` and sends it to a face of `X`. -/
  map_face : ∀ {s : Finset β}, s ∈ Xtilde.faces →
    Set.InjOn p (s : Set β) ∧ s.image p ∈ X.faces
  /-- Every vertex fiber `p⁻¹(v)` inside `Xtilde.verts` has cardinality `m`. -/
  fiber_card : ∀ {v : α}, v ∈ X.verts → (Xtilde.verts.filter (fun w => p w = v)).card = m
  /-- Local star bijection: unique lifting of faces at every vertex `w ∈ Xtilde.verts`. -/
  unique_lift : ∀ {w : β}, w ∈ Xtilde.verts → ∀ {F : Finset α}, F ∈ X.faces → p w ∈ F →
    ∃! s : Finset β, s ∈ Xtilde.faces ∧ w ∈ s ∧ s.image p = F

/-- In an unramified covering, `p` maps vertices of `Xtilde` into vertices of `X`. -/
theorem UnramifiedCovering.map_mem_verts {d : ℕ} {X : PureComplex α d}
    {Xtilde : PureComplex β d} {m : ℕ} {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    {w : β} (hw : w ∈ Xtilde.verts) : p w ∈ X.verts := by
  have h1 := (hc.map_face (Xtilde.mem_verts_iff.mp hw)).2
  simpa only [image_singleton] using X.mem_verts_iff.mpr h1

/-- In an unramified covering, `s.image p` has the same cardinality as `s`. -/
theorem UnramifiedCovering.card_image {d : ℕ} {X : PureComplex α d}
    {Xtilde : PureComplex β d} {m : ℕ} {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    {s : Finset β} (hs : s ∈ Xtilde.faces) : (s.image p).card = s.card :=
  card_image_of_injOn (hc.map_face hs).1

/-- Absence of connected unramified `m`-sheeted simplicial coverings in the universe of `α`
for all `2 ≤ m ≤ M`. -/
@[expose] def NoConnectedCovering.{u} {α : Type u} [DecidableEq α] {d : ℕ}
    (X : PureComplex α d) (M : ℕ) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → m ≤ M →
    ∀ {γ : Type u} [DecidableEq γ] (Xtilde : PureComplex γ d) (p : γ → α),
      UnramifiedCovering X Xtilde m p → ¬ Xtilde.IsConnected

end CoveringDef

section LiftConstruction

variable {α : Type*} [DecidableEq α] {d r : ℕ}

/-- Compatibility predicate for a lifted simplex `s ⊆ V(X) × Fin r` under `ψ ∈ Z¹(X; Sym_r)`. -/
@[expose] def isFlatLift (X : PureComplex α d) (ψ : Cochain1 X (Equiv.Perm (Fin r)))
    (s : Finset (α × Fin r)) : Prop :=
  s.image Prod.fst ∈ X.faces ∧ Set.InjOn Prod.fst (s : Set (α × Fin r)) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ψ.val x.1 y.1 y.2 = x.2

/-- Subsets of flat lifts are flat lifts. -/
theorem isFlatLift_subset {X : PureComplex α d} {ψ : Cochain1 X (Equiv.Perm (Fin r))}
    {s t : Finset (α × Fin r)} (hs : isFlatLift X ψ s) (hts : t ⊆ s) :
    isFlatLift X ψ t :=
  ⟨X.down_closed hs.1 (image_subset_image hts), hs.2.1.mono hts,
    fun x hx y hy hne => hs.2.2 x (hts hx) y (hts hy) hne⟩

/-- Cocycle transport identity: for `{u, v, w} ∈ X[3]`, `ψ(v, w) * ψ(w, u) = ψ(v, u)`. -/
private theorem cocycle_perm_mul {X : PureComplex α d} {ψ : Cochain1 X (Equiv.Perm (Fin r))}
    (hcoc : ψ.IsCocycle) {u v w : α} (ht : ({u, v, w} : Finset α) ∈ X.level 3)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ψ.val v w * ψ.val w u = ψ.val v u := by
  have he_uv : ({u, v} : Finset α) ∈ X.level 2 :=
    PureComplex.mem_level.mpr ⟨X.down_closed (PureComplex.mem_level.mp ht).1 (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz ⊢; tauto), card_pair huv⟩
  have hflat : ψ.val v w * ψ.val w u * ψ.val u v = 1 :=
    hcoc {u, v, w} ht v w u (by ext z; simp only [mem_insert, mem_singleton]; tauto)
      hvw huw.symm huv.symm
  have hinv := ψ.inv_symm he_uv
  have := congrArg (· * (ψ.val u v)⁻¹) hflat
  simp only [mul_assoc, mul_inv_cancel, mul_one, one_mul] at this
  exact this.trans hinv.symm

/-- Explicit unique lifted simplex of `F ∈ X.faces` anchored at `(v, s₀) ∈ α × Fin r`. -/
@[expose] def liftFace {X : PureComplex α d} (ψ : Cochain1 X (Equiv.Perm (Fin r))) (v : α)
    (s₀ : Fin r) (F : Finset α) : Finset (α × Fin r) :=
  F.image (fun u => (u, if u = v then s₀ else ψ.val u v s₀))

/-- Symmetry of the reflexive-transitive closure of a symmetric relation. -/
private theorem reflTransGen_symm {γ : Type*} {R : γ → γ → Prop}
    (hsym : ∀ a b, R a b → R b a) {a b : γ} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsym _ _ hbc)).trans ih

/-- Projection of `liftFace` equals `F`. -/
@[simp, scoped grind =]
theorem liftFace_image_fst {X : PureComplex α d} (ψ : Cochain1 X (Equiv.Perm (Fin r)))
    (v : α) (s₀ : Fin r) (F : Finset α) : (liftFace ψ v s₀ F).image Prod.fst = F := by
  ext u; simp only [liftFace, mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => h ▸ ha,
    fun hu => ⟨(u, if u = v then s₀ else ψ.val u v s₀), ⟨u, hu, rfl⟩, rfl⟩⟩

/-- `liftFace` contains the anchor `(v, s₀)` whenever `v ∈ F`. -/
theorem mem_liftFace_anchor {X : PureComplex α d} (ψ : Cochain1 X (Equiv.Perm (Fin r)))
    {v : α} {s₀ : Fin r} {F : Finset α} (hv : v ∈ F) :
    (v, s₀) ∈ liftFace ψ v s₀ F :=
  mem_image.mpr ⟨v, hv, by simp only [↓reduceIte]⟩

/-- `liftFace` satisfies `isFlatLift` whenever `ψ.IsCocycle`, `F ∈ X.faces`, and `v ∈ F`. -/
theorem liftFace_isFlatLift {X : PureComplex α d} {ψ : Cochain1 X (Equiv.Perm (Fin r))}
    (hcoc : ψ.IsCocycle) {F : Finset α} (hF : F ∈ X.faces) {v : α} (hv : v ∈ F) (s₀ : Fin r) :
    isFlatLift X ψ (liftFace ψ v s₀ F) := by
  refine ⟨by rw [liftFace_image_fst]; exact hF, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hy
    change u = w at hxy; subst hxy; rfl
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hab : a ≠ b := fun h => by subst h; exact hne rfl
    by_cases hbv : b = v
    · have ha' : a ≠ v := hbv ▸ hab
      simp only [hbv, ha', ↓reduceIte]
    · by_cases hav : a = v
      · have he : ({b, v} : Finset α) ∈ X.level 2 :=
          PureComplex.mem_level.mpr ⟨X.down_closed hF (fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
            card_pair hbv⟩
        have hinv : ψ.val v b = (ψ.val b v)⁻¹ := ψ.inv_symm he
        simp only [hav, hbv, ↓reduceIte]
        rw [hinv]; exact (ψ.val b v).symm_apply_apply s₀
      · simp only [hav, hbv, ↓reduceIte]
        have htri : ({v, a, b} : Finset α) ∈ X.level 3 :=
          PureComplex.mem_level.mpr ⟨X.down_closed hF (fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption),
            by rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton,
                Ne.symm hav, Ne.symm hbv, or_self, not_false_eq_true]), card_pair hab]⟩
        have hmul := cocycle_perm_mul hcoc htri (Ne.symm hav) hab (Ne.symm hbv)
        change (ψ.val a b * ψ.val b v) s₀ = ψ.val a v s₀
        rw [hmul]

/-- Uniqueness of flat lifts with projection `F` containing `(v, s₀)`. -/
theorem eq_liftFace_of_isFlatLift {X : PureComplex α d} {ψ : Cochain1 X (Equiv.Perm (Fin r))}
    {s : Finset (α × Fin r)} (hs : isFlatLift X ψ s) {v : α} {s₀ : Fin r}
    (hv : (v, s₀) ∈ s) : s = liftFace ψ v s₀ (s.image Prod.fst) := by
  ext ⟨u, t⟩; constructor
  · intro hmem
    refine mem_image.mpr ⟨u, mem_image.mpr ⟨(u, t), hmem, rfl⟩, Prod.ext rfl ?_⟩
    by_cases huv : u = v
    · have heq : (u, t) = (v, s₀) := hs.2.1 hmem hv huv
      simp only [huv, ↓reduceIte, (Prod.mk.inj heq).2]
    · simp only [huv, ↓reduceIte]
      exact hs.2.2 (u, t) hmem (v, s₀) hv (fun h => huv (congrArg Prod.fst h))
  · intro hmem
    obtain ⟨u', hu', heq⟩ := mem_image.mp hmem
    obtain ⟨⟨a, t'⟩, ha, rfl⟩ := mem_image.mp hu'
    obtain ⟨hau, htu⟩ := Prod.mk.inj heq
    subst hau
    by_cases hav : a = v
    · simp only [hav, ↓reduceIte] at htu
      have haeq : (a, t') = (v, s₀) := hs.2.1 ha hv hav
      have htt : t' = s₀ := (Prod.mk.inj haeq).2
      rw [← htu, ← htt]; exact ha
    · simp only [hav, ↓reduceIte] at htu
      have ht' : ψ.val a v s₀ = t' :=
        hs.2.2 (a, t') ha (v, s₀) hv (fun h => hav (congrArg Prod.fst h))
      rw [← htu, ht']; exact ha

/-- The unramified `r`-sheeted simplicial covering complex `X_ψ` induced by a `1`-cocycle
`ψ ∈ Z¹(X; Equiv.Perm (Fin r))` when `1 ≤ r` and `1 ≤ d`. -/
noncomputable def liftComplex (X : PureComplex α d) (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) :
    PureComplex (α × Fin r) d := by
  classical
  exact
    { faces := (X.verts ×ˢ (univ : Finset (Fin r))).powerset.filter (isFlatLift X ψ)
      down_closed := fun {s t} hs hts => by
        obtain ⟨hp, hfl⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨mem_powerset.mpr (hts.trans (mem_powerset.mp hp)),
          isFlatLift_subset hfl hts⟩
      nonempty_top := by
        obtain ⟨τ, hτ⟩ := X.nonempty_top
        have hcard : 0 < τ.card := by rw [(PureComplex.mem_level.mp hτ).2]; omega
        obtain ⟨v, hv⟩ := card_pos.mp hcard
        let s := liftFace ψ v ⟨0, hr⟩ τ
        have hfl : isFlatLift X ψ s :=
          liftFace_isFlatLift hcoc (PureComplex.mem_level.mp hτ).1 hv ⟨0, hr⟩
        refine ⟨s, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, hfl⟩, ?_⟩⟩
        · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
          exact mem_product.mpr ⟨X.mem_verts_iff.mpr
            (X.down_closed (PureComplex.mem_level.mp hτ).1 (singleton_subset_iff.mpr hu)),
            mem_univ _⟩
        · rw [← card_image_of_injOn hfl.2.1, liftFace_image_fst]
          exact (PureComplex.mem_level.mp hτ).2
      pure := fun {s} hs => by
        obtain ⟨_, hfl⟩ := mem_filter.mp hs
        by_cases hemp : s.Nonempty
        · obtain ⟨⟨v, s₀⟩, hv⟩ := hemp
          obtain ⟨τ, hτ, hτc, hsub⟩ := X.pure hfl.1
          have hvτ : v ∈ τ := hsub (mem_image.mpr ⟨(v, s₀), hv, rfl⟩)
          let st := liftFace ψ v s₀ τ
          have hfl_t : isFlatLift X ψ st := liftFace_isFlatLift hcoc hτ hvτ s₀
          refine ⟨st, mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, hfl_t⟩, ?_, ?_⟩
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
            exact mem_product.mpr ⟨X.mem_verts_iff.mpr
              (X.down_closed hτ (singleton_subset_iff.mpr hu)), mem_univ _⟩
          · rw [← card_image_of_injOn hfl_t.2.1, liftFace_image_fst]; exact hτc
          · rw [eq_liftFace_of_isFlatLift hfl hv]; exact image_subset_image hsub
        · obtain ⟨τ, hτ⟩ := X.nonempty_top
          have hcard : 0 < τ.card := by rw [(PureComplex.mem_level.mp hτ).2]; omega
          obtain ⟨v, hv⟩ := card_pos.mp hcard
          let st := liftFace ψ v ⟨0, hr⟩ τ
          have hfl_t : isFlatLift X ψ st :=
            liftFace_isFlatLift hcoc (PureComplex.mem_level.mp hτ).1 hv ⟨0, hr⟩
          refine ⟨st, mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, hfl_t⟩, ?_, ?_⟩
          · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
            exact mem_product.mpr ⟨X.mem_verts_iff.mpr
              (X.down_closed (PureComplex.mem_level.mp hτ).1 (singleton_subset_iff.mpr hu)),
              mem_univ _⟩
          · rw [← card_image_of_injOn hfl_t.2.1, liftFace_image_fst]
            exact (PureComplex.mem_level.mp hτ).2
          · rw [not_nonempty_iff_eq_empty.mp hemp]; exact empty_subset _ }

/-- Membership characterization for `liftComplex`. -/
@[simp, scoped grind =]
theorem mem_liftComplex_faces {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) {s : Finset (α × Fin r)} :
    s ∈ (liftComplex X hd hr hcoc).faces ↔ isFlatLift X ψ s := by
  classical
  unfold liftComplex
  simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro hfl x hx
  exact mem_product.mpr ⟨X.mem_verts_iff.mpr (X.down_closed hfl.1
    (singleton_subset_iff.mpr (mem_image.mpr ⟨x, hx, rfl⟩))), mem_univ _⟩

/-- The vertex set of `liftComplex` is precisely `X.verts × Fin r`. -/
@[scoped grind =]
theorem mem_liftComplex_verts {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) {w : α × Fin r} :
    w ∈ (liftComplex X hd hr hcoc).verts ↔ w.1 ∈ X.verts := by
  rw [PureComplex.mem_verts_iff, mem_liftComplex_faces]
  refine ⟨fun h => X.mem_verts_iff.mpr (by simpa only [image_singleton] using h.1), fun hv => ?_⟩
  refine ⟨by simpa only [image_singleton] using X.mem_verts_iff.mp hv,
    by simp only [coe_singleton, Set.injOn_singleton],
    fun x hx y hy hne => (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim⟩

/-- An edge `{(v, s), (u, ψ(u, v) s)}` belongs to the `1`-skeleton of `liftComplex`. -/
theorem liftComplex_edgeAdj {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle)
    {u v : α} (huv : X.edgeAdj u v) (s : Fin r) :
    (liftComplex X hd hr hcoc).edgeAdj (v, s) (u, ψ.val u v s) := by
  have hne : u ≠ v := X.edgeAdj_ne huv
  have hne' : (v, s) ≠ (u, ψ.val u v s) := fun h => hne (congrArg Prod.fst h).symm
  refine PureComplex.mem_level.mpr ⟨(mem_liftComplex_faces hd hr hcoc).mpr ?_, card_pair hne'⟩
  have hface : ({(v, s), (u, ψ.val u v s)} : Finset (α × Fin r)).image Prod.fst = {u, v} := by
    ext a; simp only [mem_image, mem_insert, mem_singleton]
    refine ⟨fun ⟨x, hx, hxa⟩ => ?_, fun ha => ?_⟩
    · rcases hx with rfl | rfl <;> [exact Or.inr hxa.symm; exact Or.inl hxa.symm]
    · rcases ha with ha | ha
      · exact ⟨(u, ψ.val u v s), Or.inr rfl, ha.symm⟩
      · exact ⟨(v, s), Or.inl rfl, ha.symm⟩
  refine ⟨by rw [hface]; exact (PureComplex.mem_level.mp huv).1, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (hne hxy.symm).elim
    · exact (hne hxy).elim
    · rfl
  · intro x hx y hy hne_xy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne_xy rfl).elim
    · rw [ψ.inv_symm huv]; exact (ψ.val u v).symm_apply_apply s
    · rfl
    · exact (hne_xy rfl).elim

/-- `liftComplex X` together with `Prod.fst` is an unramified `r`-sheeted simplicial covering. -/
theorem liftComplex_isCovering {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) :
    UnramifiedCovering X (liftComplex X hd hr hcoc) r Prod.fst where
  map_face hs := by
    have hfl := (mem_liftComplex_faces hd hr hcoc).mp hs
    exact ⟨hfl.2.1, hfl.1⟩
  fiber_card := fun {v} hv => by
    have hbij : (liftComplex X hd hr hcoc).verts.filter (fun w => w.1 = v) =
        (univ : Finset (Fin r)).image (fun s => (v, s)) := by
      ext ⟨u, s⟩
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_liftComplex_verts]
      exact ⟨fun ⟨_, rfl⟩ => ⟨s, rfl⟩, fun ⟨t, ht⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht; exact ⟨hv, rfl⟩⟩
    rw [hbij, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_univ,
      Fintype.card_fin]
  unique_lift := fun {w} _ {F} hF hv => by
    refine ⟨liftFace ψ w.1 w.2 F, ⟨(mem_liftComplex_faces hd hr hcoc).mpr
      (liftFace_isFlatLift hcoc hF hv w.2), mem_liftFace_anchor ψ hv,
      liftFace_image_fst ψ w.1 w.2 F⟩, fun s ⟨hs, hws, himg⟩ => ?_⟩
    have hfl := (mem_liftComplex_faces hd hr hcoc).mp hs
    rw [eq_liftFace_of_isFlatLift hfl hws, himg]

/-- Restricted pure subcomplex of `liftComplex` on a single connected component `C` anchored at
`w₀ : α × Fin r`. -/
noncomputable def liftComp {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) (w₀ : α × Fin r)
    (hw₀ : w₀.1 ∈ X.verts) : PureComplex (α × Fin r) d := by
  classical
  let Xt := liftComplex X hd hr hcoc
  let inC : α × Fin r → Prop := fun w => Relation.ReflTransGen Xt.edgeAdj w₀ w
  exact
    { faces := Xt.faces.filter (fun s => ∀ w ∈ s, inC w)
      down_closed := fun {s t} hs hts => by
        obtain ⟨hsf, hsc⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨Xt.down_closed hsf hts, fun w hw => hsc w (hts hw)⟩
      nonempty_top := by
        have hws : ({w₀} : Finset (α × Fin r)) ∈ Xt.faces :=
          Xt.mem_verts_iff.mp ((mem_liftComplex_verts hd hr hcoc).mpr hw₀)
        obtain ⟨τ, hτ, hτc, hsub⟩ := Xt.pure hws
        refine ⟨τ, mem_filter.mpr ⟨mem_filter.mpr ⟨hτ, fun w hw => ?_⟩, hτc⟩⟩
        by_cases heq : w = w₀
        · subst heq; exact Relation.ReflTransGen.refl
        · have he : ({w₀, w} : Finset (α × Fin r)) ∈ Xt.level 2 :=
            PureComplex.mem_level.mpr ⟨Xt.down_closed hτ (fun z hz => by
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hsub (mem_singleton_self _)
              · exact hw), card_pair (Ne.symm heq)⟩
          exact Relation.ReflTransGen.single he
      pure := fun {s} hs => by
        obtain ⟨hsf, hsc⟩ := mem_filter.mp hs
        by_cases hemp : s.Nonempty
        · obtain ⟨u, hu⟩ := hemp
          obtain ⟨τ, hτ, hτc, hsub⟩ := Xt.pure hsf
          refine ⟨τ, mem_filter.mpr ⟨hτ, fun w hw => ?_⟩, hτc, hsub⟩
          by_cases heq : w = u
          · exact heq ▸ hsc u hu
          · have he : ({u, w} : Finset (α × Fin r)) ∈ Xt.level 2 :=
              PureComplex.mem_level.mpr ⟨Xt.down_closed hτ (fun z hz => by
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hsub hu
                · exact hw), card_pair (Ne.symm heq)⟩
            exact (hsc u hu).tail he
        · obtain ⟨τ, hτ⟩ := (by
            have hws : ({w₀} : Finset (α × Fin r)) ∈ Xt.faces :=
              Xt.mem_verts_iff.mp ((mem_liftComplex_verts hd hr hcoc).mpr hw₀)
            obtain ⟨τ, hτ, hτc, hsub⟩ := Xt.pure hws
            exact ⟨τ, hτ, hτc, hsub⟩ : ∃ τ ∈ Xt.faces, τ.card = d ∧ {w₀} ⊆ τ)
          refine ⟨τ, mem_filter.mpr ⟨hτ.1, fun w hw => ?_⟩, hτ.2.1, ?_⟩
          · by_cases heq : w = w₀
            · subst heq; exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single (PureComplex.mem_level.mpr ⟨Xt.down_closed hτ.1
                (fun z hz => by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hτ.2.2 (mem_singleton_self _)
                  · exact hw), card_pair (Ne.symm heq)⟩)
          · rw [not_nonempty_iff_eq_empty.mp hemp]; exact empty_subset _ }

/-- `w` lies in `liftComp` vertices iff reachable from `w₀` in `liftComplex`. -/
theorem mem_liftComp_verts {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) {w₀ : α × Fin r}
    (hw₀ : w₀.1 ∈ X.verts) {w : α × Fin r} :
    w ∈ (liftComp hd hr hcoc w₀ hw₀).verts ↔
      w ∈ (liftComplex X hd hr hcoc).verts ∧
        Relation.ReflTransGen (liftComplex X hd hr hcoc).edgeAdj w₀ w := by
  classical
  rw [PureComplex.mem_verts_iff, PureComplex.mem_verts_iff]
  change ({w} : Finset _) ∈ (liftComplex X hd hr hcoc).faces.filter _ ↔ _
  simp only [mem_filter, mem_singleton, forall_eq]

/-- Any face in `liftComplex` containing a vertex reachable from `w₀` lies wholly in `liftComp`. -/
private theorem face_mem_liftComp_of_mem {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) {w₀ : α × Fin r}
    (hw₀ : w₀.1 ∈ X.verts) {s : Finset (α × Fin r)}
    (hs : s ∈ (liftComplex X hd hr hcoc).faces) {u : α × Fin r} (hu : u ∈ s)
    (hreach : Relation.ReflTransGen (liftComplex X hd hr hcoc).edgeAdj w₀ u) :
    s ∈ (liftComp hd hr hcoc w₀ hw₀).faces := by
  classical
  refine mem_filter.mpr ⟨hs, fun w hw => ?_⟩
  by_cases heq : w = u
  · subst heq; exact hreach
  · exact hreach.tail (PureComplex.mem_level.mpr
      ⟨(liftComplex X hd hr hcoc).down_closed hs (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
        card_pair (Ne.symm heq)⟩)

/-- `liftComp` is path-connected (`1`-skeleton connected). -/
theorem liftComp_isConnected {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) {w₀ : α × Fin r}
    (hw₀ : w₀.1 ∈ X.verts) : (liftComp hd hr hcoc w₀ hw₀).IsConnected := by
  let Xt := liftComplex X hd hr hcoc
  let Xc := liftComp hd hr hcoc w₀ hw₀
  have hlift : ∀ {a b : α × Fin r}, Relation.ReflTransGen Xt.edgeAdj w₀ a →
      Relation.ReflTransGen Xt.edgeAdj a b → Relation.ReflTransGen Xc.edgeAdj a b := by
    intro a b ha hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d' hac hcd ih =>
      have hreach_c : Relation.ReflTransGen Xt.edgeAdj w₀ c := ha.trans hac
      have hed : Xc.edgeAdj c d' := PureComplex.mem_level.mpr
        ⟨face_mem_liftComp_of_mem hd hr hcoc hw₀ (PureComplex.mem_level.mp hcd).1
          (mem_insert_self c {d'}) hreach_c, (PureComplex.mem_level.mp hcd).2⟩
      exact ih.tail hed
  intro u hu v hv
  have hru := (mem_liftComp_verts hd hr hcoc hw₀).mp hu
  have hrv := (mem_liftComp_verts hd hr hcoc hw₀).mp hv
  have hu0 : Relation.ReflTransGen Xc.edgeAdj u w₀ :=
    reflTransGen_symm (fun _ _ h => Xc.edgeAdj_symm h) (hlift Relation.ReflTransGen.refl hru.2)
  exact hu0.trans (hlift Relation.ReflTransGen.refl hrv.2)

/-- Fiber size of `liftComp` is constant across `X.edgeAdj` edges, hence constant on `X.verts`. -/
theorem liftComp_fiber_card_const {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hconn : X.IsConnected) {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle)
    {w₀ : α × Fin r} (hw₀ : w₀.1 ∈ X.verts) {v : α} (hv : v ∈ X.verts) :
    ((liftComp hd hr hcoc w₀ hw₀).verts.filter (fun w => w.1 = v)).card =
      ((liftComp hd hr hcoc w₀ hw₀).verts.filter (fun w => w.1 = w₀.1)).card := by
  let Xc := liftComp hd hr hcoc w₀ hw₀
  have hstep : ∀ {a b : α}, X.edgeAdj a b →
      (Xc.verts.filter (fun w => w.1 = a)).card =
        (Xc.verts.filter (fun w => w.1 = b)).card := by
    intro a b hab
    let f : α × Fin r → α × Fin r := fun w => (b, ψ.val b a w.2)
    have hf_inj : ∀ w₁ w₂ : α × Fin r, w₁.1 = a → w₂.1 = a → f w₁ = f w₂ → w₁ = w₂ := by
      intro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ ha₁ ha₂ h
      exact Prod.ext (ha₁.trans ha₂.symm) ((ψ.val b a).injective (Prod.mk.inj h).2)
    refine card_bij (fun w _ => f w) ?_ (fun w₁ h₁ w₂ h₂ heq =>
        hf_inj w₁ w₂ (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 heq) ?_
    · intro ⟨a', s⟩ hw; obtain ⟨hvm, ha'⟩ := mem_filter.mp hw
      have hae : a' = a := ha'
      have ⟨_, hreach⟩ := (mem_liftComp_verts hd hr hcoc hw₀).mp hvm
      refine mem_filter.mpr ⟨(mem_liftComp_verts hd hr hcoc hw₀).mpr
        ⟨(mem_liftComplex_verts hd hr hcoc).mpr (X.edgeAdj_mem_left (X.edgeAdj_symm hab)),
          (hae ▸ hreach).tail (liftComplex_edgeAdj hd hr hcoc (X.edgeAdj_symm hab) s)⟩, rfl⟩
    · intro ⟨b', t⟩ hw; obtain ⟨hvm, hb'⟩ := mem_filter.mp hw
      have hbe : b' = b := hb'
      have ⟨_, hreach⟩ := (mem_liftComp_verts hd hr hcoc hw₀).mp hvm
      refine ⟨(a, ψ.val a b t), mem_filter.mpr ⟨(mem_liftComp_verts hd hr hcoc hw₀).mpr
        ⟨(mem_liftComplex_verts hd hr hcoc).mpr (X.edgeAdj_mem_left hab),
          (hbe ▸ hreach).tail (liftComplex_edgeAdj hd hr hcoc hab t)⟩, rfl⟩,
        Prod.ext hbe.symm (by change ψ.val b a (ψ.val a b t) = t
                              rw [ψ.inv_symm hab]; exact (ψ.val a b).symm_apply_apply t)⟩
  have hpath := hconn w₀.1 hw₀ v hv
  induction hpath with
  | refl => rfl
  | @tail a b _ hab ih => exact (hstep hab).symm.trans (ih (X.edgeAdj_mem_left hab))

/-- Each connected component `liftComp` is a connected unramified `m`-sheeted covering of `X`. -/
theorem liftComp_isCovering {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hconn : X.IsConnected) {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle)
    {w₀ : α × Fin r} (hw₀ : w₀.1 ∈ X.verts) :
    let m := ((liftComp hd hr hcoc w₀ hw₀).verts.filter (fun w => w.1 = w₀.1)).card
    UnramifiedCovering X (liftComp hd hr hcoc w₀ hw₀) m Prod.fst := by
  intro m
  have hcov := liftComplex_isCovering hd hr hcoc
  refine ⟨fun {s} hs => hcov.map_face (by classical exact (mem_filter.mp hs).1),
    fun {v} hv => liftComp_fiber_card_const hd hr hconn hcoc hw₀ hv,
    fun {w} hw {F} hF hpw => ?_⟩
  have hwm := (mem_liftComp_verts hd hr hcoc hw₀).mp hw
  obtain ⟨s, ⟨hs, hws, himg⟩, huniq⟩ := hcov.unique_lift hwm.1 hF hpw
  refine ⟨s, ⟨face_mem_liftComp_of_mem hd hr hcoc hw₀ hs hws hwm.2, hws, himg⟩,
    fun t ⟨ht, hwt, hti⟩ => huniq t ⟨by classical exact (mem_filter.mp ht).1, hwt, hti⟩⟩

/-- Every `liftComp` meets each fiber exactly once under `NoConnectedCovering`. -/
private theorem liftComp_fiber_card_eq_one {X : PureComplex α d} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hconn : X.IsConnected) {M : ℕ} (hrM : r ≤ M) (hno : NoConnectedCovering X M)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle)
    {v₀ : α} (hv₀ : v₀ ∈ X.verts) (s₀ : Fin r) {v : α} (hv : v ∈ X.verts) :
    ((liftComp hd hr hcoc (v₀, s₀) hv₀).verts.filter (fun w => w.1 = v)).card = 1 := by
  let Xt := liftComplex X hd hr hcoc
  let m := ((liftComp hd hr hcoc (v₀, s₀) hv₀).verts.filter (fun w => w.1 = v₀)).card
  have hm_pos : 1 ≤ m := card_pos.mpr ⟨(v₀, s₀), mem_filter.mpr
    ⟨(mem_liftComp_verts hd hr hcoc hv₀).mpr
      ⟨(mem_liftComplex_verts hd hr hcoc).mpr hv₀, Relation.ReflTransGen.refl⟩, rfl⟩⟩
  have hm_le : m ≤ r := by
    have hsub : (liftComp hd hr hcoc (v₀, s₀) hv₀).verts.filter (fun w => w.1 = v₀) ⊆
        Xt.verts.filter (fun w => w.1 = v₀) := fun w hw => by
      obtain ⟨hvm, h1⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨((mem_liftComp_verts hd hr hcoc hv₀).mp hvm).1, h1⟩
    exact (card_le_card hsub).trans_eq ((liftComplex_isCovering hd hr hcoc).fiber_card hv₀)
  have hm_eq : m = 1 := by
    by_contra hne
    exact hno m (by omega) (hm_le.trans hrM) _ Prod.fst
      (liftComp_isCovering hd hr hconn hcoc hv₀) (liftComp_isConnected hd hr hcoc hv₀)
  exact (liftComp_fiber_card_const hd hr hconn hcoc hv₀ hv).trans hm_eq

/-- **Covering–cocycle equivalence (⇐):** if `X` is connected and admits no connected unramified
`m`-sheeted covering for any `2 ≤ m ≤ M`, then every `1`-cocycle `ψ ∈ Z¹(X; Equiv.Perm (Fin r))`
(`r ≤ M`) is a `1`-coboundary `ψ ∈ B¹(X; Equiv.Perm (Fin r))`. -/
theorem isCoboundary_of_no_connected_covering {X : PureComplex α d} (hd : 1 ≤ d)
    (hconn : X.IsConnected) {M r : ℕ} (hrM : r ≤ M)
    (hno : NoConnectedCovering X M)
    {ψ : Cochain1 X (Equiv.Perm (Fin r))} (hcoc : ψ.IsCocycle) :
    ψ.IsCoboundary := by
  by_cases hr0 : r = 0
  · subst hr0; refine ⟨fun _ => 1, fun {u v} _ => Subsingleton.elim _ _⟩
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  obtain ⟨v₀, hv₀⟩ := X.verts_nonempty hd
  let Xt := liftComplex X hd hr hcoc
  have hex : ∀ (v : α), v ∈ X.verts → ∀ (s₀ : Fin r),
      ∃! t : Fin r, Relation.ReflTransGen Xt.edgeAdj (v₀, s₀) (v, t) := fun v hv s₀ => by
    obtain ⟨w, hwu⟩ := card_eq_one.mp
      (liftComp_fiber_card_eq_one hd hr hconn hrM hno hcoc hv₀ s₀ hv)
    have hw_mem : w ∈ (liftComp hd hr hcoc (v₀, s₀) hv₀).verts.filter (fun w => w.1 = v) := by
      rw [hwu]; exact mem_singleton_self w
    obtain ⟨hwv, hw1⟩ := mem_filter.mp hw_mem
    refine ⟨w.2, (Prod.ext hw1 rfl : w = (v, w.2)) ▸
        ((mem_liftComp_verts hd hr hcoc hv₀).mp hwv).2, fun t ht => ?_⟩
    have htm : (v, t) ∈ ({w} : Finset (α × Fin r)) := by
      rw [← hwu]; exact mem_filter.mpr ⟨(mem_liftComp_verts hd hr hcoc hv₀).mpr
        ⟨(mem_liftComplex_verts hd hr hcoc).mpr hv, ht⟩, rfl⟩
    exact congrArg Prod.snd (mem_singleton.mp htm)
  classical
  let f : α → Fin r → Fin r := fun v s₀ =>
    if hv : v ∈ X.verts then (hex v hv s₀).choose else s₀
  have hf_spec : ∀ {v : α} (hv : v ∈ X.verts) (s₀ : Fin r),
      Relation.ReflTransGen Xt.edgeAdj (v₀, s₀) (v, f v s₀) := fun {v} hv s₀ => by
    simp only [f, hv, ↓reduceDIte]; exact (hex v hv s₀).choose_spec.1
  have hf_inj : ∀ {v : α}, Function.Injective (f v) := fun {v} s₁ s₂ heq => by
    by_cases hv : v ∈ X.verts
    · have h1 := hf_spec hv s₁
      have h2 := heq ▸ hf_spec hv s₂
      have h12 : Relation.ReflTransGen Xt.edgeAdj (v₀, s₁) (v₀, s₂) :=
        h1.trans (reflTransGen_symm (fun _ _ h => Xt.edgeAdj_symm h) h2)
      exact ((hex v₀ hv₀ s₁).unique h12 Relation.ReflTransGen.refl).symm
    · simp only [f, hv, ↓reduceDIte] at heq; exact heq
  let τ : α → Equiv.Perm (Fin r) := fun v => Equiv.ofBijective (f v)
    ((Fintype.bijective_iff_injective_and_card (f v)).mpr ⟨hf_inj, rfl⟩)
  refine ⟨fun v => (τ v)⁻¹, fun {u v} huv => ?_⟩
  rw [inv_inv]; apply Equiv.ext; intro s₀
  have hu : u ∈ X.verts := X.edgeAdj_mem_left huv
  have hv : v ∈ X.verts := X.edgeAdj_mem_left (X.edgeAdj_symm huv)
  rw [Equiv.Perm.mul_apply]
  set q := (τ v)⁻¹ s₀
  have hqv : f v q = s₀ := (τ v).apply_symm_apply s₀
  have hstep : Relation.ReflTransGen Xt.edgeAdj (v₀, q) (u, ψ.val u v s₀) := by
    rw [← hqv]; exact (hf_spec hv q).tail (liftComplex_edgeAdj hd hr hcoc huv (f v q))
  exact (hex u hu q).unique hstep (hf_spec hu q)

end LiftConstruction

section CoveringToCocycle

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {d m : ℕ}

/-- Pick `β v : Fin m ≃ {w ∈ Xtilde.verts // p w = v}` from `UnramifiedCovering.fiber_card`,
and define the monodromy permutation across an edge `{u, v} ∈ X[2]`. -/
private noncomputable def coveringEdgeMap {X : PureComplex α d} {Xtilde : PureComplex β d}
    {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    (triv : ∀ v : α, v ∈ X.verts → Fin m ≃ {w : β // w ∈ Xtilde.verts ∧ p w = v})
    (u v : α) (huv : X.edgeAdj u v) (s : Fin m) : Fin m := by
  classical
  have hv : v ∈ X.verts := X.edgeAdj_mem_left (X.edgeAdj_symm huv)
  have hu : u ∈ X.verts := X.edgeAdj_mem_left huv
  let w := (triv v hv s).val
  have hw : w ∈ Xtilde.verts := (triv v hv s).property.1
  have hpw : p w = v := (triv v hv s).property.2
  have hex := hc.unique_lift hw (PureComplex.mem_level.mp huv).1
    (by rw [hpw]; exact mem_insert_of_mem (mem_singleton_self v))
  let e : Finset β := hex.choose
  have he_mem : e ∈ Xtilde.faces := hex.choose_spec.1.1
  have he_img : e.image p = {u, v} := hex.choose_spec.1.2.2
  have hu_ex : ∃ w' ∈ e, p w' = u := by
    have : u ∈ e.image p := by rw [he_img]; exact mem_insert_self u {v}
    exact mem_image.mp this
  let w' := hu_ex.choose
  have hw'_mem : w' ∈ Xtilde.verts := Xtilde.mem_verts_iff.mpr (Xtilde.down_closed he_mem
    (singleton_subset_iff.mpr hu_ex.choose_spec.1))
  exact (triv u hu).symm ⟨w', hw'_mem, hu_ex.choose_spec.2⟩

/-- The lifted edge `{triv u (coveringEdgeMap u v s), triv v s}` belongs to `Xtilde.level 2`. -/
private theorem coveringEdgeMap_spec {X : PureComplex α d} {Xtilde : PureComplex β d}
    {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    (triv : ∀ v : α, v ∈ X.verts → Fin m ≃ {w : β // w ∈ Xtilde.verts ∧ p w = v})
    {u v : α} (huv : X.edgeAdj u v) (s : Fin m) :
    let hu := X.edgeAdj_mem_left huv
    let hv := X.edgeAdj_mem_left (X.edgeAdj_symm huv)
    ({(triv u hu (coveringEdgeMap hc triv u v huv s)).val, (triv v hv s).val} : Finset β) ∈
      Xtilde.faces := by
  intro hu hv
  have hne : u ≠ v := X.edgeAdj_ne huv
  let w := (triv v hv s).val
  have hw : w ∈ Xtilde.verts := (triv v hv s).property.1
  have hpw : p w = v := (triv v hv s).property.2
  have hex := hc.unique_lift hw (PureComplex.mem_level.mp huv).1
    (by rw [hpw]; exact mem_insert_of_mem (mem_singleton_self v))
  set e := hex.choose
  have he_spec := hex.choose_spec.1
  have he_img : e.image p = {u, v} := he_spec.2.2
  have he_card : e.card = 2 := by
    rw [← hc.card_image he_spec.1, he_img, card_pair hne]
  have hsub_t : (triv u hu (coveringEdgeMap hc triv u v huv s)).val ∈ e := by
    unfold coveringEdgeMap; simp only [Equiv.apply_symm_apply]
    have hm : u ∈ e.image p := by rw [he_img]; exact mem_insert_self u {v}
    exact (mem_image.mp hm).choose_spec.1
  refine Xtilde.down_closed he_spec.1 fun z hz => ?_
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hsub_t
  · exact he_spec.2.1

/-- Uniqueness characterization: any `t` forming a face with `triv v s` equals `coveringEdgeMap`. -/
private theorem eq_coveringEdgeMap_of_face {X : PureComplex α d} {Xtilde : PureComplex β d}
    {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    (triv : ∀ v : α, v ∈ X.verts → Fin m ≃ {w : β // w ∈ Xtilde.verts ∧ p w = v})
    {u v : α} (huv : X.edgeAdj u v) {s t : Fin m}
    (hf : ({(triv u (X.edgeAdj_mem_left huv) t).val,
      (triv v (X.edgeAdj_mem_left (X.edgeAdj_symm huv)) s).val} : Finset β) ∈ Xtilde.faces) :
    t = coveringEdgeMap hc triv u v huv s := by
  have hu := X.edgeAdj_mem_left huv
  have hv := X.edgeAdj_mem_left (X.edgeAdj_symm huv)
  have hne : u ≠ v := X.edgeAdj_ne huv
  let w := (triv v hv s).val
  let wt := (triv u hu t).val
  let w' := (triv u hu (coveringEdgeMap hc triv u v huv s)).val
  have hpf : ({wt, w} : Finset β).image p = {u, v} := by
    rw [image_insert, image_singleton, (triv u hu t).property.2, (triv v hv s).property.2]
  have hpf' : ({w', w} : Finset β).image p = {u, v} := by
    rw [image_insert, image_singleton, (triv u hu _).property.2, (triv v hv s).property.2]
  have hf' := coveringEdgeMap_spec hc triv huv s
  have heq : ({wt, w} : Finset β) = {w', w} :=
    (hc.unique_lift (triv v hv s).property.1 (PureComplex.mem_level.mp huv).1
      (by rw [(triv v hv s).property.2]; exact mem_insert_of_mem (mem_singleton_self v))).unique
      ⟨hf, mem_insert_of_mem (mem_singleton_self w), hpf⟩
      ⟨hf', mem_insert_of_mem (mem_singleton_self w), hpf'⟩
  have hmem : wt ∈ ({w', w} : Finset β) := heq ▸ mem_insert_self wt {w}
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with he | he
  · exact (triv u hu).injective (Subtype.ext he)
  · exfalso; apply hne
    calc u = p wt := (triv u hu t).property.2.symm
      _ = p w := congrArg p he
      _ = v := (triv v hv s).property.2

/-- The `1`-cochain in `C¹(X; Equiv.Perm (Fin m))` built from a trivialization `triv` of an
unramified `m`-sheeted simplicial covering `(Xtilde, p)`. -/
private noncomputable def coveringCochain {X : PureComplex α d} {Xtilde : PureComplex β d}
    {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    (triv : ∀ v : α, v ∈ X.verts → Fin m ≃ {w : β // w ∈ Xtilde.verts ∧ p w = v}) :
    Cochain1 X (Equiv.Perm (Fin m)) := by
  classical
  have hinv_law : ∀ {u v : α} (huv : X.edgeAdj u v) (s : Fin m),
      coveringEdgeMap hc triv v u (X.edgeAdj_symm huv)
        (coveringEdgeMap hc triv u v huv s) = s := fun {u v} huv s => by
    have hf : ({(triv u (X.edgeAdj_mem_left huv)
        (coveringEdgeMap hc triv u v huv s)).val,
      (triv v (X.edgeAdj_mem_left (X.edgeAdj_symm huv)) s).val} : Finset β) ∈ Xtilde.faces :=
      coveringEdgeMap_spec hc triv huv s
    rw [pair_comm] at hf
    exact (eq_coveringEdgeMap_of_face hc triv (X.edgeAdj_symm huv) hf).symm
  let permOfEdge : ∀ u v : α, X.edgeAdj u v → Equiv.Perm (Fin m) := fun u v huv =>
    { toFun := coveringEdgeMap hc triv u v huv
      invFun := coveringEdgeMap hc triv v u (X.edgeAdj_symm huv)
      left_inv := hinv_law huv
      right_inv := hinv_law (X.edgeAdj_symm huv) }
  exact
    { val := fun u v => if h : X.edgeAdj u v then permOfEdge u v h else 1
      inv_symm := fun {u v} h => by
        have h' : X.edgeAdj v u := X.edgeAdj_symm h
        have hu : X.edgeAdj u v := h
        simp only [hu, h', ↓reduceDIte]; rfl }

/-- `coveringCochain` is always a `1`-cocycle (`ψ ∈ Z¹(X; Sym_m)`). -/
private theorem coveringCochain_isCocycle {X : PureComplex α d} {Xtilde : PureComplex β d}
    {p : β → α} (hc : UnramifiedCovering X Xtilde m p)
    (triv : ∀ v : α, v ∈ X.verts → Fin m ≃ {w : β // w ∈ Xtilde.verts ∧ p w = v}) :
    (coveringCochain hc triv).IsCocycle := by
  classical
  let ψ := coveringCochain hc triv
  intro t ht u v w htuw huv hvw huw
  have pair_sub {a b : α} (hab : a ≠ b) (ha : a ∈ t) (hb : b ∈ t) : X.edgeAdj a b :=
    PureComplex.mem_level.mpr ⟨X.down_closed (PureComplex.mem_level.mp ht).1 (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
      card_pair hab⟩
  have hmem_u : u ∈ t := htuw ▸ mem_insert_self u {v, w}
  have hmem_v : v ∈ t := htuw ▸ mem_insert_of_mem (mem_insert_self v {w})
  have hmem_w : w ∈ t := htuw ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w))
  have he_vu : X.edgeAdj v u := pair_sub huv.symm hmem_v hmem_u
  have he_wv : X.edgeAdj w v := pair_sub hvw.symm hmem_w hmem_v
  have he_uw : X.edgeAdj u w := pair_sub huw hmem_u hmem_w
  have hprod_inv : ψ.val u w * ψ.val w v * ψ.val v u = 1 := by
    apply Equiv.ext; intro s
    have huV := X.edgeAdj_mem_left he_uw
    have hex := hc.unique_lift (triv u huV s).property.1 (PureComplex.mem_level.mp ht).1
      (by rw [(triv u huV s).property.2, htuw]; exact mem_insert_self u {v, w})
    set T := hex.choose
    have hT := hex.choose_spec.1
    obtain ⟨w₁, hw₁T, hpw₁⟩ := mem_image.mp (show v ∈ T.image p by
      rw [hT.2.2, htuw]; exact mem_insert_of_mem (mem_insert_self v {w}))
    obtain ⟨w₂, hw₂T, hpw₂⟩ := mem_image.mp (show w ∈ T.image p by
      rw [hT.2.2, htuw]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w)))
    have hvV := X.edgeAdj_mem_left he_vu
    have hwV := X.edgeAdj_mem_left he_wv
    let s₁ := (triv v hvV).symm ⟨w₁, Xtilde.mem_verts_iff.mpr (Xtilde.down_closed hT.1
      (singleton_subset_iff.mpr hw₁T)), hpw₁⟩
    let s₂ := (triv w hwV).symm ⟨w₂, Xtilde.mem_verts_iff.mpr (Xtilde.down_closed hT.1
      (singleton_subset_iff.mpr hw₂T)), hpw₂⟩
    have hs₁_val : (triv v hvV s₁).val = w₁ :=
      congrArg Subtype.val ((triv v hvV).apply_symm_apply _)
    have hs₂_val : (triv w hwV s₂).val = w₂ :=
      congrArg Subtype.val ((triv w hwV).apply_symm_apply _)
    have e1 := eq_coveringEdgeMap_of_face hc triv he_vu (t := s₁) (s := s)
      (Xtilde.down_closed hT.1 fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        · rw [hs₁_val]; exact hw₁T
        · exact hT.2.1)
    have e2 := eq_coveringEdgeMap_of_face hc triv he_wv (t := s₂) (s := s₁)
      (Xtilde.down_closed hT.1 fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        · rw [hs₂_val]; exact hw₂T
        · rw [hs₁_val]; exact hw₁T)
    have e3 := eq_coveringEdgeMap_of_face hc triv he_uw (t := s) (s := s₂)
      (Xtilde.down_closed hT.1 fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        · exact hT.2.1
        · rw [hs₂_val]; exact hw₂T)
    change (ψ.val u w * ψ.val w v * ψ.val v u) s = s
    simp only [ψ, coveringCochain, Equiv.Perm.mul_apply, he_vu, he_wv, he_uw, ↓reduceDIte]
    change coveringEdgeMap hc triv u w he_uw
      (coveringEdgeMap hc triv w v he_wv (coveringEdgeMap hc triv v u he_vu s)) = s
    rw [← e1, ← e2, ← e3]
  have hinv_eq : (ψ.val u w * ψ.val w v * ψ.val v u)⁻¹ =
      ψ.val u v * ψ.val v w * ψ.val w u := by
    simp only [mul_inv_rev, mul_assoc]
    rw [← ψ.inv_symm he_vu, ← ψ.inv_symm he_wv, ← ψ.inv_symm he_uw]
  rw [← hinv_eq, hprod_inv, inv_one]

/-- Connectedness with `m ≥ 2` forbids `coveringCochain` from being a coboundary. -/
private theorem coveringCochain_not_isCoboundary {X : PureComplex α d} (hd : 1 ≤ d)
    {Xtilde : PureComplex β d} {p : β → α} (hm : 2 ≤ m)
    (hc : UnramifiedCovering X Xtilde m p) (hconn : Xtilde.IsConnected)
    (triv : ∀ v : α, v ∈ X.verts → Fin m ≃ {w : β // w ∈ Xtilde.verts ∧ p w = v}) :
    ¬ (coveringCochain hc triv).IsCoboundary := by
  classical
  rintro ⟨g, hg⟩
  let τ : α → Equiv.Perm (Fin m) := fun v => (g v)⁻¹
  let sheet : β → Prop := fun w => ∃ (v : α) (hv : v ∈ X.verts),
    w = (triv v hv (τ v ⟨0, by omega⟩)).val
  have hclosed : ∀ {x y : β}, Xtilde.edgeAdj x y → sheet x → sheet y := by
    intro x y hxy ⟨v, hv, hx_eq⟩
    subst hx_eq
    have hyV : y ∈ Xtilde.verts := Xtilde.edgeAdj_mem_left (Xtilde.edgeAdj_symm hxy)
    set u := p y; have hu : u ∈ X.verts := hc.map_mem_verts hyV
    have himg := hc.map_face (PureComplex.mem_level.mp hxy).1
    have heq_img : ({(triv v hv (τ v ⟨0, by omega⟩)).val, y} : Finset β).image p = {u, v} := by
      rw [image_insert, image_singleton, (triv v hv _).property.2, pair_comm]
    have huv : X.edgeAdj u v := PureComplex.mem_level.mpr
      ⟨heq_img ▸ himg.2, by rw [← heq_img, card_image_of_injOn himg.1]
                            exact (PureComplex.mem_level.mp hxy).2⟩
    let s := (triv u hu).symm ⟨y, hyV, rfl⟩
    have hs_eq := eq_coveringEdgeMap_of_face hc triv huv (s := τ v ⟨0, by omega⟩) (t := s)
      (by have hs_v : (triv u hu s).val = y :=
            congrArg Subtype.val ((triv u hu).apply_symm_apply ⟨y, hyV, rfl⟩)
          rw [hs_v, pair_comm]; exact (PureComplex.mem_level.mp hxy).1)
    have hψ_val : (coveringCochain hc triv).val u v = τ u * (τ v)⁻¹ := by
      rw [hg huv]; simp only [τ, inv_inv]
    have hs_val : s = τ u ⟨0, by omega⟩ := by
      rw [hs_eq]
      have hcomp : coveringEdgeMap hc triv u v huv (τ v ⟨0, by omega⟩) =
          (coveringCochain hc triv).val u v (τ v ⟨0, by omega⟩) := by
        simp only [coveringCochain, huv, ↓reduceDIte]; rfl
      rw [hcomp, hψ_val, Equiv.Perm.mul_apply]; exact congrArg (τ u) ((τ v).symm_apply_apply _)
    exact ⟨u, hu, by
      have hs_v : (triv u hu s).val = y :=
        congrArg Subtype.val ((triv u hu).apply_symm_apply ⟨y, hyV, rfl⟩)
      rw [← hs_val, hs_v]⟩
  obtain ⟨v₀, hv₀⟩ := X.verts_nonempty hd
  let w₀ := (triv v₀ hv₀ (τ v₀ ⟨0, by omega⟩)).val
  let w₁ := (triv v₀ hv₀ (τ v₀ ⟨1, by omega⟩)).val
  have hreach_fn : ∀ {z : β}, Relation.ReflTransGen Xtilde.edgeAdj w₀ z → sheet z := by
    intro z hz
    induction hz with
    | refl => exact ⟨v₀, hv₀, rfl⟩
    | tail _ hab ih => exact hclosed hab ih
  have hreach : sheet w₁ := hreach_fn
    (hconn w₀ (triv v₀ hv₀ _).property.1 w₁ (triv v₀ hv₀ _).property.1)
  obtain ⟨v', hv', heqv⟩ := hreach
  have hp_eq : v₀ = v' :=
    (triv v₀ hv₀ _).property.2.symm.trans (congrArg p heqv |>.trans (triv v' hv' _).property.2)
  subst hp_eq
  have : (1 : ℕ) = 0 := congrArg Fin.val ((τ v₀).injective ((triv v₀ hv₀).injective
    (Subtype.ext heqv)))
  omega

/-- **Covering–cocycle equivalence (⇒):** any connected unramified `m`-sheeted simplicial covering
(`m ≥ 2`) yields a non-coboundary `1`-cocycle
`ψ ∈ Z¹(X; Equiv.Perm (Fin m)) \ B¹(X; Equiv.Perm (Fin m))`. -/
theorem exists_nonCoboundary_cocycle_of_covering {X : PureComplex α d} (hd : 1 ≤ d)
    {Xtilde : PureComplex β d} {p : β → α} (hm : 2 ≤ m)
    (hc : UnramifiedCovering X Xtilde m p) (hconn : Xtilde.IsConnected) :
    ∃ ψ : Cochain1 X (Equiv.Perm (Fin m)), ψ.IsCocycle ∧ ¬ ψ.IsCoboundary := by
  classical
  let sType (v : α) := {w : β // w ∈ Xtilde.verts ∧ p w = v}
  have htriv_ex : ∀ v : α, v ∈ X.verts → Nonempty (Fin m ≃ sType v) := fun v hv => by
    let e : (Xtilde.verts.filter (fun w => p w = v)) ≃ sType v :=
      { toFun := fun x => ⟨x.val, mem_filter.mp x.property⟩
        invFun := fun x => ⟨x.val, mem_filter.mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : (Xtilde.verts.filter (fun w => p w = v)).card = m := hc.fiber_card hv
    exact ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe _ |>.trans hcard)).symm.trans e⟩
  let triv : ∀ v : α, v ∈ X.verts → Fin m ≃ sType v := fun v hv => (htriv_ex v hv).some
  exact ⟨coveringCochain hc triv, coveringCochain_isCocycle hc triv,
    coveringCochain_not_isCoboundary hd hm hc hconn triv⟩

/-- **Covering–cocycle equivalence (full `↔`):** on a connected finite pure `d`-uniform complex
`X` (`1 ≤ d`), `Z¹(X; Sym_r) = B¹(X; Sym_r)` for all `2 ≤ r ≤ M` if and only if `X` admits no
connected unramified `m`-sheeted simplicial covering for any `2 ≤ m ≤ M`. -/
theorem forall_isCoboundary_iff_noConnectedCovering {X : PureComplex α d} (hd : 1 ≤ d)
    (hconn : X.IsConnected) (M : ℕ) :
    (∀ r : ℕ, 2 ≤ r → r ≤ M → ∀ ψ : Cochain1 X (Equiv.Perm (Fin r)),
      ψ.IsCocycle → ψ.IsCoboundary) ↔ NoConnectedCovering X M := by
  constructor
  · intro htriv m hm hmM γ _ Xtilde p hcov hconnt
    obtain ⟨ψ, hcoc, hnot⟩ := exists_nonCoboundary_cocycle_of_covering hd hm hcov hconnt
    exact hnot (htriv m hm hmM ψ hcoc)
  · intro hno r _ hrM ψ hcoc
    exact isCoboundary_of_no_connected_covering hd hconn hrM hno hcoc

end CoveringToCocycle

section CosystolicCollapse

variable {α : Type*} [DecidableEq α] {d : ℕ}

/-- **Cosystolic-to-coboundary collapse:**
if `X` is connected (`2 ≤ d`) and admits no connected unramified `m`-sheeted covering for any
`2 ≤ m ≤ M`, and satisfies small-defect cosystolic expansion with parameters `κ, η₀ > 0` for
`Sym_r` (`r ≤ M`), then `W` has global `1`-coboundary expansion `h¹(X; Sym_r) ≥ min κ η₀`. -/
theorem hasCoboundaryExpansion_of_noConnectedCovering (W : WeightedPureComplex α d)
    (hd : 2 ≤ d) (hconn : W.complex.IsConnected) {M r : ℕ} (hrM : r ≤ M)
    (hno : NoConnectedCovering W.complex M) {κ η₀ : ℝ} (hκ : 0 < κ) (hη₀ : 0 < η₀)
    (hcosys : ∀ φ : Cochain1 W.complex (Equiv.Perm (Fin r)),
      W.defectWeight φ ≤ η₀ →
      ∃ ψ : Cochain1 W.complex (Equiv.Perm (Fin r)),
        ψ.IsCocycle ∧ W.cochainDist φ ψ ≤ κ⁻¹ * W.defectWeight φ) :
    W.HasCoboundaryExpansion (Equiv.Perm (Fin r)) (min κ η₀) := by
  intro φ
  by_cases hsmall : W.defectWeight φ ≤ η₀
  · obtain ⟨ψ, hcoc, hdist⟩ := hcosys φ hsmall
    obtain ⟨g, hg⟩ := isCoboundary_of_no_connected_covering (by omega) hconn hrM hno hcoc
    have hzero : W.cochainDist ψ (Cochain1.coboundary W.complex g) = 0 :=
      (W.cochainDist_eq_zero_iff ψ _).mpr hg
    have hcd : W.coboundaryDist φ ≤ κ⁻¹ * W.defectWeight φ :=
      (W.coboundaryDist_le φ g).trans
        ((W.cochainDist_triangle φ ψ (Cochain1.coboundary W.complex g)).trans (by linarith))
    have hmul : κ * W.coboundaryDist φ ≤ W.defectWeight φ := by
      have := mul_le_mul_of_nonneg_left hcd hκ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at this
    exact (mul_le_mul_of_nonneg_right (min_le_left κ η₀)
      (W.coboundaryDist_nonneg φ)).trans hmul
  · have hge : η₀ < W.defectWeight φ := not_le.mp hsmall
    have hbd : W.coboundaryDist φ ≤ 1 := W.coboundaryDist_le_one hd φ
    calc min κ η₀ * W.coboundaryDist φ
        ≤ η₀ * W.coboundaryDist φ :=
          mul_le_mul_of_nonneg_right (min_le_right κ η₀) (W.coboundaryDist_nonneg φ)
      _ ≤ η₀ * 1 := mul_le_mul_of_nonneg_left hbd hη₀.le
      _ ≤ W.defectWeight φ := by linarith

/-- **End-to-end global coboundary expansion corollary:**
On any finite pure `d`-uniform (`d ≥ 4`) two-sided `λ`-HDX whose vertex links satisfy
`1`-coboundary expansion `h¹(X_v; Sym_r) ≥ β₀ > 0`, with `λ ≤ cosysSpectralBound β₀`, and which
admits no connected unramified `m`-sheeted simplicial covering for `2 ≤ m ≤ M`, every `r ≤ M`
enjoys global `1`-coboundary expansion with constant `min cosysDistFactor⁻¹ (cosysThreshold β₀)`.
Connectivity of the `1`-skeleton is deduced automatically from `hW` and `hlam`. -/
theorem hasCoboundaryExpansion_perm_of_local_and_no_covering (W : WeightedPureComplex α d)
    (hd : 4 ≤ d) {M r : ℕ} (hrM : r ≤ M)
    (hno : NoConnectedCovering W.complex M) {lam β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion (Equiv.Perm (Fin r)) β₀) :
    W.HasCoboundaryExpansion (Equiv.Perm (Fin r))
      (min cosysDistFactor⁻¹ (cosysThreshold β₀)) := by
  have hlam_lt : lam < 1 := by
    have h1 : lam ≤ 1 / 100000000000 := hlam.trans (min_le_left _ _)
    linarith
  have hconn : W.complex.IsConnected := hW.isConnected_of_lt_one (by omega) hlam_lt
  exact W.hasCoboundaryExpansion_of_h1_trivial hd hβ₀ hW hlam hlocal
    (fun _ hcoc => isCoboundary_of_no_connected_covering (by omega) hconn hrM hno hcoc)

end CosystolicCollapse

end

end Cslib.HighDimExpander
