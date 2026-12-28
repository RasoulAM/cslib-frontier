/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JohnsonScheme
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Foundations.Combinatorics.CoherentConfig.Classical
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv

/-!
# Bridge Between Weisfeiler–Leman Stabilization and Coherent Configurations

Connects `CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman` and
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinement` to `k`-ary and classical
coherent configurations, and supplies canonical `k`-ary Weisfeiler–Leman stabilization
`stableTupleWL` for arbitrary tuple colorings `c : (Fin k → V) → α`.

## Main definitions

* `Cslib.Combinatorics.CoherentConfig.stableWL2`: the binary pair coloring obtained from
  stabilizing `2`-dimensional Weisfeiler–Leman on a finite simple graph `G`.
* `Cslib.Combinatorics.CoherentConfig.TupleWLColor`,
  `Cslib.Combinatorics.CoherentConfig.tupleWLRefine`,
  `Cslib.Combinatorics.CoherentConfig.tupleWLColoring`,
  `Cslib.Combinatorics.CoherentConfig.stableTupleWL`: canonical `k`-ary Weisfeiler–Leman
  refinement of an arbitrary coloring `c : (Fin k → V) → α`.

## Main results

* `Cslib.Combinatorics.CoherentConfig.isCoherent_stableWLColoring`: for every `k : ℕ`,
  stabilizing `k`-WL on a finite simple graph yields a `k`-ary coherent configuration.
* `Cslib.Combinatorics.CoherentConfig.isCoherent2_stableWL2`: `2`-WL stabilization yields a
  classical coherent configuration (`IsCoherent2`).
* `Cslib.Combinatorics.CoherentConfig.stableWL2_adj_iff`,
  `Cslib.Combinatorics.CoherentConfig.IsCoherent2.isEquitable_diag`,
  `Cslib.Combinatorics.CoherentConfig.stableWL2_diag_isEquitable`,
  `Cslib.Combinatorics.CoherentConfig.ker_stableWL2_diag_le_stableColoring`,
  `Cslib.Combinatorics.CoherentConfig.stableWL2_degree_eq`: adjacency, degree, and `1`-WL color
  refinement properties.
* `Cslib.Combinatorics.CoherentConfig.iso_stableWL2_heq`,
  `Cslib.Combinatorics.CoherentConfig.iso_stableWL2_eq_iff`,
  `Cslib.Combinatorics.CoherentConfig.aut_stableWL2_comp`,
  `Cslib.Combinatorics.CoherentConfig.isTwin2_stableWL2_iff`: isomorphism equivariance and exact
  characterization of `2`-WL twins as graph transposition automorphisms.
* `Cslib.Combinatorics.CoherentConfig.stableWL2_eq_of_isCoherent2`: `2`-WL is the coarsest
  classical coherent configuration refining `G`.
* `Cslib.Combinatorics.CoherentConfig.isCoherent_stableTupleWL`,
  `Cslib.Combinatorics.CoherentConfig.stableTupleWL_refines`,
  `Cslib.Combinatorics.CoherentConfig.tupleWLColoring_natural`,
  `Cslib.Combinatorics.CoherentConfig.stableTupleWL_comp_perm`,
  `Cslib.Combinatorics.CoherentConfig.isTwin_stableTupleWL_iff`: coherence, refinement,
  naturality under equivalences, and twin preservation for arbitrary `k`-ary colorings.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [WL.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/WL.lean)
  and [WLOn.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/WLOn.lean).
  Modified per Apache-2.0 Section 4(b): bridged directly into `SimpleGraph.WeisfeilerLeman` and
  `SimpleGraph.ColorRefinement` (proving `IsCoherent` for all `k`, `IsCoherent2` and universality
  for `k = 2`, equitability of diagonal fibers, and Johnson-graph specialization), and replaced
  `Fin m`/`insertionSort`/`Trunc.lift` in `wlOn` with multiset-based `stableTupleWL` over
  arbitrary color types `α`.
* [CaiFurerImmerman1992], Section 5.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism].
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Sections 2.3 and 2.5.
-/

public section

namespace Cslib.Combinatorics.CoherentConfig

open Finset Function SimpleGraph
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_card_fiber_eq exists_apply_eq_iff_map_univ_eq)
open Cslib.SetPartition

/-! ### `k`-WL and `2`-WL bridge to `SimpleGraph.WeisfeilerLeman` -/

section GraphWL

variable {V W : Type*} [Fintype V]

/-- Every round of `k`-WL is equivariant under coordinate permutations `σ : Equiv.Perm (Fin k)`. -/
theorem wlColoring_comp_perm_eq (G : SimpleGraph V) {k : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin k))
    {x y : Fin k → V} (h : G.wlColoring n x = G.wlColoring n y) :
    G.wlColoring n (x ∘ σ) = G.wlColoring n (y ∘ σ) := by
  induction n generalizing x y with
  | zero =>
    rw [wlColoring_zero] at h ⊢
    exact tupleAtom_comp_eq h σ
  | succ n ih =>
    obtain ⟨hxy, hmap⟩ := wlColoring_succ_eq_iff.mp h
    obtain ⟨f, hf⟩ := exists_apply_eq_iff_map_univ_eq.mpr hmap
    let σ' : Fin (k + 1) → Fin (k + 1) :=
      Fin.lastCases (Fin.last k) fun i => (σ i).castSucc
    have hsnoc (w : Fin k → V) (v : V) : Fin.snoc (w ∘ σ) v = Fin.snoc w v ∘ σ' := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [σ']
      · simp [σ']
    have hupd (w : Fin k → V) (j : Fin k) (v : V) : update (w ∘ σ) j v = update w (σ j) v ∘ σ := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, σ.injective.ne hij]
    refine wlColoring_succ_eq_iff.mpr ⟨ih hxy, exists_apply_eq_iff_map_univ_eq.mp ⟨f, fun v => ?_⟩⟩
    obtain ⟨ha, hu⟩ := wlStepProfile_eq_iff.mp (hf v)
    refine wlStepProfile_eq_iff.mpr ⟨?_, fun j => ?_⟩
    · rw [hsnoc, hsnoc]; exact tupleAtom_comp_eq ha σ'
    · rw [hupd, hupd]; exact ih (hu (σ j))

private theorem stableWLColoring_update_coord_eq (G : SimpleGraph V) {k : ℕ} {x y : Fin k → V}
    (h : G.stableWLColoring k x = G.stableWLColoring k y) (i j : Fin k) :
    G.stableWLColoring k (update x j (x i)) = G.stableWLColoring k (update y j (y i)) := by
  have hsucc : G.wlColoring (Fintype.card V ^ k + 1) x = G.wlColoring (Fintype.card V ^ k + 1) y :=
    (ker_stableWLColoring (G := G) (k := k) (Nat.le_succ _)).ge h
  obtain ⟨_, hmap⟩ := wlColoring_succ_eq_iff.mp hsucc
  obtain ⟨f, hf⟩ := exists_apply_eq_iff_map_univ_eq.mpr hmap
  obtain ⟨ha, hu⟩ := wlStepProfile_eq_iff.mp (hf (x i))
  have hfxi : f (x i) = y i := by
    have hEq := (tupleAtom_eq_iff.mp ha (Fin.last k) i.castSucc).1
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
    exact hEq.mpr trivial
  have hstep := hu j
  rw [hfxi] at hstep
  rw [stableWLColoring_eq]
  exact hstep.symm

/-- Stabilized `k`-WL on a finite simple graph is a `k`-ary configuration. -/
theorem isConfig_stableWLColoring (G : SimpleGraph V) (k : ℕ) :
    IsConfig (G.stableWLColoring k) where
  eq_iff {x y} h i j := by
    rw [stableWLColoring_eq] at h
    have h0 := wlColoring_eq_of_le (Nat.zero_le _) h
    rw [wlColoring_zero] at h0
    exact (tupleAtom_eq_iff.mp h0 i j).1
  comp {x y} h τ := by
    suffices ∀ d, ∀ τ : Fin k → Fin k, k - (univ.image τ).card = d →
        G.stableWLColoring k (x ∘ τ) = G.stableWLColoring k (y ∘ τ) from this _ τ rfl
    intro d
    induction d with
    | zero =>
      intro τ hd
      have hcard : (univ.image τ).card = k := by
        have hle : (univ.image τ).card ≤ k := (card_le_univ _).trans (by simp)
        omega
      have hsurj : Surjective τ := fun b => by
        have hfull : univ.image τ = univ := eq_univ_of_card _ (by simpa using hcard)
        obtain ⟨a, _, ha⟩ := mem_image.mp (hfull ▸ mem_univ b)
        exact ⟨a, ha⟩
      rw [stableWLColoring_eq] at h ⊢
      exact wlColoring_comp_perm_eq G _
        (Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hsurj)) h
    | succ d ih =>
      intro τ hd
      have hlt : (univ.image τ).card < (univ : Finset (Fin k)).card := by simp; omega
      obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hnotinj : ¬ Injective τ := fun hinj => by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hlt
        exact lt_irrefl _ hlt
      unfold Injective at hnotinj
      push Not at hnotinj
      obtain ⟨a₁, a₂, hτeq, hne⟩ := hnotinj
      let τ' : Fin k → Fin k := update τ a₁ b
      have himg : univ.image τ' = insert b (univ.image τ) := by
        refine Finset.ext fun c => ?_
        simp only [mem_image, mem_univ, true_and, mem_insert]
        refine ⟨fun ⟨i, hi⟩ => ?_, fun hc => ?_⟩
        · by_cases hia : i = a₁
          · left; subst hia; simpa [τ'] using hi.symm
          · right; exact ⟨i, by simpa [τ', hia] using hi⟩
        · rcases hc with rfl | ⟨i, rfl⟩
          · exact ⟨a₁, by simp [τ']⟩
          · by_cases hia : i = a₁
            · exact ⟨a₂, by simp [τ', hne.symm, hia, hτeq]⟩
            · exact ⟨i, by simp [τ', hia]⟩
      have hcard' : (univ.image τ').card = (univ.image τ).card + 1 := by
        rw [himg, card_insert_of_notMem hb]
      have hih := ih τ' (by omega)
      have hcopy (w : Fin k → V) : w ∘ τ = update (w ∘ τ') a₁ ((w ∘ τ') a₂) := funext fun i => by
        by_cases hia : i = a₁
        · subst hia; simp [τ', hne.symm, hτeq]
        · simp [τ', hia]
      rw [hcopy x, hcopy y]
      exact stableWLColoring_update_coord_eq G hih a₂ a₁

/-- For every `k : ℕ`, stabilizing `k`-WL on a finite simple graph yields a `k`-ary coherent
configuration. -/
theorem isCoherent_stableWLColoring (G : SimpleGraph V) (k : ℕ) :
    IsCoherent (G.stableWLColoring k) where
  toIsConfig := isConfig_stableWLColoring G k
  card_cvec_eq {x y} h r := by
    have hsucc :
        G.wlColoring (Fintype.card V ^ k + 1) x = G.wlColoring (Fintype.card V ^ k + 1) y :=
      (ker_stableWLColoring (G := G) (k := k) (Nat.le_succ _)).ge h
    obtain ⟨_, hmap⟩ := wlColoring_succ_eq_iff.mp hsucc
    obtain ⟨f, hf⟩ := exists_apply_eq_iff_map_univ_eq.mpr hmap
    exact exists_apply_eq_iff_card_fiber_eq.mp ⟨f, fun z =>
      funext fun j => by
        rw [cvec_apply, cvec_apply, stableWLColoring_eq]
        exact (wlStepProfile_eq_iff.mp (hf z)).2 j⟩ r

/-- The binary coloring of vertex pairs given by stabilized `2`-dimensional Weisfeiler–Leman. -/
def stableWL2 (G : SimpleGraph V) (u v : V) :
    SimpleGraph.WLColor 2 (Fintype.card V ^ 2) :=
  G.stableWLColoring 2 ![u, v]

/-- Unfolding `stableWL2`. -/
@[simp, scoped grind =]
theorem stableWL2_apply (G : SimpleGraph V) (u v : V) :
    stableWL2 G u v = G.stableWLColoring 2 ![u, v] := by rw [stableWL2]

/-- Stabilizing `2`-WL on a finite simple graph produces a classical coherent configuration. -/
theorem isCoherent2_stableWL2 (G : SimpleGraph V) : IsCoherent2 (stableWL2 G) := by
  have heq : stableWL2 G = skel2 (G.stableWLColoring 2) [] := by
    funext u v
    rw [stableWL2_apply, skel2_apply]
    refine congrArg (G.stableWLColoring 2) (funext fun i => ?_)
    fin_cases i
    · exact (pad2_eq [] u v 0 rfl).symm
    · exact (pad2_gt [] u v 1 Nat.zero_lt_one).symm
  rw [heq]
  exact isCoherent2_skel2 (isCoherent_stableWLColoring G 2) (by simp)

/-- `2`-WL colors determine graph adjacency. -/
theorem stableWL2_adj_iff (G : SimpleGraph V) {u v u' v' : V}
    (h : stableWL2 G u v = stableWL2 G u' v') : G.Adj u v ↔ G.Adj u' v' := by
  rw [stableWL2_apply, stableWL2_apply, stableWLColoring_eq] at h
  have h0 := wlColoring_eq_of_le (Nat.zero_le _) h
  rw [wlColoring_zero] at h0
  exact (tupleAtom_eq_iff.mp h0 0 1).2

omit [Fintype V] in
/-- Any classical coherent configuration refining `G.Adj` has an equitable diagonal vertex
coloring in the sense of `SimpleGraph.IsEquitable`. -/
theorem IsCoherent2.isEquitable_diag {α : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → α} (hc : IsCoherent2 c)
    (hadj : ∀ {x y x' y' : V}, c x y = c x' y' → (G.Adj x y ↔ G.Adj x' y')) :
    G.IsEquitable (fun u => c u u) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isEquitable_iff_card_filter]
  intro v w hvw κ
  let P (a _ : α) : Prop := (∃ x y, c x y = a ∧ G.Adj x y) ∧ (∃ x y, c x y = a ∧ c y y = κ)
  have hfilt (u : V) :
      ((G.neighborFinset u).filter fun z => c z z = κ) =
        univ.filter fun z => P (c u z) (c z u) := by
    refine Finset.ext fun z => ?_
    simp only [mem_filter, mem_neighborFinset, mem_univ, true_and, P]
    exact ⟨fun ⟨huz, hzk⟩ => ⟨⟨u, z, rfl, huz⟩, u, z, rfl, hzk⟩,
      fun ⟨⟨x, y, e1, hxy⟩, ⟨x', y', e2, hy'⟩⟩ =>
        ⟨(hadj e1).mp hxy, (hc.right_diag_eq e2).symm.trans hy'⟩⟩
  rw [hfilt v, hfilt w]
  exact hc.card_filter_pred hvw P

/-- The diagonal coloring of any classical coherent configuration refining `G` refines `1`-WL
(`SimpleGraph.stableColoring`). -/
theorem IsCoherent2.ker_diag_le_stableColoring {α : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → α} (hc : IsCoherent2 c)
    (hadj : ∀ {x y x' y' : V}, c x y = c x' y' → (G.Adj x y ↔ G.Adj x' y')) :
    Setoid.ker (fun u => c u u) ≤ Setoid.ker (G.stableColoring (fun _ => ())) :=
  (hc.isEquitable_diag hadj).ker_le_ker_stableColoring fun _ _ _ => rfl

/-- The diagonal vertex coloring of `stableWL2 G` is equitable. -/
theorem stableWL2_diag_isEquitable (G : SimpleGraph V) [G.LocallyFinite] :
    G.IsEquitable (fun u => stableWL2 G u u) :=
  (isCoherent2_stableWL2 G).isEquitable_diag (stableWL2_adj_iff G)

/-- The diagonal vertex coloring of `stableWL2 G` refines `1`-WL color refinement. -/
theorem ker_stableWL2_diag_le_stableColoring (G : SimpleGraph V) [G.LocallyFinite] :
    Setoid.ker (fun u => stableWL2 G u u) ≤ Setoid.ker (G.stableColoring (fun _ => ())) :=
  (isCoherent2_stableWL2 G).ker_diag_le_stableColoring (stableWL2_adj_iff G)

/-- Vertices of the same `2`-WL diagonal color have the same degree. -/
theorem stableWL2_degree_eq (G : SimpleGraph V) [G.LocallyFinite] {u v : V}
    (h : stableWL2 G u u = stableWL2 G v v) : G.degree u = G.degree v := by
  have heq := isEquitable_iff.mp (stableWL2_diag_isEquitable G) h
  have hcard := congrArg Multiset.card heq
  simpa only [Multiset.card_map, Finset.card_val, card_neighborFinset_eq_degree] using hcard

/-- Graph isomorphisms preserve `stableWL2` colors up to the cardinality cast. -/
theorem iso_stableWL2_heq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v : V) : HEq (stableWL2 H (e u) (e v)) (stableWL2 G u v) := by
  rw [stableWL2_apply, stableWL2_apply, stableWLColoring_eq, stableWLColoring_eq]
  have hcomp : e ∘ ![u, v] = ![e u, e v] := funext fun i => by fin_cases i <;> rfl
  have hwl := e.wlColoring_comp (Fintype.card V ^ 2) ![u, v]
  rw [hcomp] at hwl
  have hcard : Fintype.card W ^ 2 = Fintype.card V ^ 2 :=
    congrArg (· ^ 2) (Fintype.card_congr e.toEquiv).symm
  exact (by rw [hcard] : HEq (H.wlColoring (Fintype.card W ^ 2) ![e u, e v])
    (H.wlColoring (Fintype.card V ^ 2) ![e u, e v])).trans (heq_of_eq hwl)

/-- Graph isomorphisms preserve equality of `stableWL2` colors. -/
theorem iso_stableWL2_eq_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v u' v' : V) :
    stableWL2 H (e u) (e v) = stableWL2 H (e u') (e v') ↔ stableWL2 G u v = stableWL2 G u' v' := by
  have h1 := iso_stableWL2_heq e u v
  have h2 := iso_stableWL2_heq e u' v'
  exact ⟨fun h => eq_of_heq (h1.symm.trans ((heq_of_eq h).trans h2)),
    fun h => eq_of_heq (h1.trans ((heq_of_eq h).trans h2.symm))⟩

/-- Graph automorphisms preserve `stableWL2` colors. -/
theorem aut_stableWL2_comp {G : SimpleGraph V} (e : G ≃g G) (u v : V) :
    stableWL2 G (e u) (e v) = stableWL2 G u v := by
  have hcomp : e ∘ ![u, v] = ![e u, e v] := by funext i; fin_cases i <;> rfl
  rw [stableWL2_apply, stableWL2_apply, stableWLColoring_eq, ← hcomp]
  exact e.wlColoring_comp (Fintype.card V ^ 2) ![u, v]

/-- Two vertices are twins of `stableWL2 G` iff swapping them is a graph automorphism of `G`. -/
theorem isTwin2_stableWL2_iff [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    IsTwin2 (stableWL2 G) u v ↔
      ∀ x y : V, G.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ G.Adj x y := by
  refine ⟨fun h x y => stableWL2_adj_iff G (isTwin2_iff.mp h x y), fun h => ?_⟩
  let φ : G ≃g G := { toEquiv := Equiv.swap u v, map_rel_iff' := fun {x y} => h x y }
  exact isTwin2_iff.mpr fun x y => aut_stableWL2_comp φ x y

/-- **Universality of `2`-WL**: every classical coherent configuration refining `G.Adj` is at
least as fine as `stableWL2 G` (hence `stableWL2 G` is the coarsest classical coherent
configuration refining `G`). -/
theorem stableWL2_eq_of_isCoherent2 {α : Type*} {G : SimpleGraph V} {c : V → V → α}
    (hc : IsCoherent2 c)
    (hadj : ∀ {x y x' y' : V}, c x y = c x' y' → (G.Adj x y ↔ G.Adj x' y'))
    {x y x' y' : V} (h : c x y = c x' y') : stableWL2 G x y = stableWL2 G x' y' := by
  suffices ∀ n, ∀ {a b a' b' : V},
      c a b = c a' b' → G.wlColoring n ![a, b] = G.wlColoring n ![a', b'] by
    rw [stableWL2_apply, stableWL2_apply, stableWLColoring_eq]
    exact this _ h
  intro n
  induction n with
  | zero =>
    intro a b a' b' hab
    rw [wlColoring_zero]
    refine tupleAtom_eq_iff.mpr fun i j => ?_
    fin_cases i <;> fin_cases j
    · simp
    · exact ⟨hc.diag_iff hab, hadj hab⟩
    · exact ⟨hc.diag_iff (hc.transpose_eq hab), hadj (hc.transpose_eq hab)⟩
    · simp
  | succ n ih =>
    intro a b a' b' hab
    obtain ⟨f, hf⟩ := (exists_apply_eq_iff_card_fiber_eq (f := fun z => (c a z, c z b))
      (g := fun z => (c a' z, c z b'))).mpr fun ⟨r, s⟩ => by
        simpa only [Prod.mk.injEq] using hc.inter_card_eq hab r s
    refine wlColoring_succ_eq_iff.mpr ⟨ih hab, exists_apply_eq_iff_map_univ_eq.mp ⟨f, fun z => ?_⟩⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hf z)
    refine wlStepProfile_eq_iff.mpr ⟨tupleAtom_eq_iff.mpr fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j
      · simp
      · exact ⟨hc.diag_iff hab.symm, hadj hab.symm⟩
      · exact ⟨hc.diag_iff h1, hadj h1⟩
      · exact ⟨hc.diag_iff (hc.transpose_eq hab.symm), hadj (hc.transpose_eq hab.symm)⟩
      · simp
      · exact ⟨hc.diag_iff (hc.transpose_eq h2), hadj (hc.transpose_eq h2)⟩
      · exact ⟨hc.diag_iff (hc.transpose_eq h1), hadj (hc.transpose_eq h1)⟩
      · exact ⟨hc.diag_iff h2, hadj h2⟩
      · simp
    · fin_cases i
      · have hu' : update ![a', b'] ⟨0, by decide⟩ (f z) = ![f z, b'] :=
          funext fun j => by fin_cases j <;> rfl
        have hu : update ![a, b] ⟨0, by decide⟩ z = ![z, b] :=
          funext fun j => by fin_cases j <;> rfl
        rw [hu', hu]
        exact ih h2
      · have hu' : update ![a', b'] ⟨1, by decide⟩ (f z) = ![a', f z] :=
          funext fun j => by fin_cases j <;> rfl
        have hu : update ![a, b] ⟨1, by decide⟩ z = ![a, z] :=
          funext fun j => by fin_cases j <;> rfl
        rw [hu', hu]
        exact ih h1

/-- Equal Johnson scheme colors receive equal `2`-WL colors on `johnsonGraph m t`. -/
theorem stableWL2_johnsonGraph_eq_of_johnsonColor_eq {m t : ℕ}
    {u v u' v' : Cslib.ForMathlib.SimpleGraph.JohnsonVertex m t}
    (h : Cslib.ForMathlib.SimpleGraph.johnsonColor m t u v =
      Cslib.ForMathlib.SimpleGraph.johnsonColor m t u' v') :
    stableWL2 (Cslib.ForMathlib.SimpleGraph.johnsonGraph m t) u v =
      stableWL2 (Cslib.ForMathlib.SimpleGraph.johnsonGraph m t) u' v' :=
  stableWL2_eq_of_isCoherent2 (isCoherent2_johnsonColor m t)
    (fun heq => by
      rw [← Cslib.ForMathlib.SimpleGraph.johnsonColor_eq_one_iff,
        ← Cslib.ForMathlib.SimpleGraph.johnsonColor_eq_one_iff, heq]) h

end GraphWL

/-! ### Canonical `k`-ary Weisfeiler–Leman refinement for arbitrary colorings -/

section TupleWL

variable {V W α β γ : Type*}

/-- Colors of round `n` of canonical `k`-ary Weisfeiler–Leman starting from colors in `α`. -/
@[expose] def TupleWLColor (α : Type*) (k : ℕ) : ℕ → Type _
  | 0 => α × (Fin k → Fin k → Prop)
  | n + 1 =>
    TupleWLColor α k n × ((Fin k → Fin k) → TupleWLColor α k n) ×
      Multiset (Fin k → TupleWLColor α k n)

/-- One round of `k`-ary Weisfeiler–Leman refinement on a tuple coloring `χ`. -/
def tupleWLRefine [Fintype V] {k : ℕ} (χ : (Fin k → V) → β) (x : Fin k → V) :
    β × ((Fin k → Fin k) → β) × Multiset (Fin k → β) :=
  (χ x, fun τ => χ (x ∘ τ), (univ : Finset V).val.map (cvec χ x))

/-- The `k`-ary Weisfeiler–Leman coloring of an arbitrary coloring `c` after `n` rounds. -/
def tupleWLColoring [Fintype V] {k : ℕ} (c : (Fin k → V) → α) :
    (n : ℕ) → (Fin k → V) → TupleWLColor α k n
  | 0, x => (c x, fun i j => x i = x j)
  | n + 1, x => tupleWLRefine (tupleWLColoring c n) x

/-- Stabilized `k`-ary Weisfeiler–Leman coloring of `c` (after `|V| ^ k` rounds). -/
def stableTupleWL [Fintype V] {k : ℕ} (c : (Fin k → V) → α) :
    (Fin k → V) → TupleWLColor α k (Fintype.card V ^ k) :=
  tupleWLColoring c (Fintype.card V ^ k)

/-- Unfolding one round of `k`-ary tuple Weisfeiler–Leman refinement. -/
@[scoped grind =]
theorem tupleWLRefine_apply [Fintype V] {k : ℕ} (χ : (Fin k → V) → β) (x : Fin k → V) :
    tupleWLRefine χ x = (χ x, fun τ => χ (x ∘ τ), (univ : Finset V).val.map (cvec χ x)) := by
  rw [tupleWLRefine]

/-- Round `0` of `k`-ary tuple Weisfeiler–Leman records the initial color and coordinate equality
pattern. -/
@[simp, scoped grind =]
theorem tupleWLColoring_zero [Fintype V] {k : ℕ} (c : (Fin k → V) → α) (x : Fin k → V) :
    tupleWLColoring c 0 x = (c x, fun i j => x i = x j) := by rw [tupleWLColoring]

/-- Round `n + 1` of `k`-ary tuple Weisfeiler–Leman applies `tupleWLRefine` to round `n`. -/
@[simp, scoped grind =]
theorem tupleWLColoring_succ [Fintype V] {k : ℕ} (c : (Fin k → V) → α) (n : ℕ) (x : Fin k → V) :
    tupleWLColoring c (n + 1) x = tupleWLRefine (tupleWLColoring c n) x := by
  rw [tupleWLColoring]

/-- Unfolding `stableTupleWL` as round `|V| ^ k` of `tupleWLColoring`. -/
@[scoped grind =]
theorem stableTupleWL_eq [Fintype V] {k : ℕ} (c : (Fin k → V) → α) :
    stableTupleWL c = tupleWLColoring c (Fintype.card V ^ k) := by rw [stableTupleWL]

private theorem ker_tupleWLRefine_le [Fintype V] {k : ℕ} (χ : (Fin k → V) → β) :
    Setoid.ker (tupleWLRefine χ) ≤ Setoid.ker χ :=
  fun _ _ h => (Prod.ext_iff.mp h).1

private theorem ker_tupleWLRefine_mono [Fintype V] {k : ℕ} {χ : (Fin k → V) → β}
    {ψ : (Fin k → V) → γ} (h : Setoid.ker χ ≤ Setoid.ker ψ) :
    Setoid.ker (tupleWLRefine χ) ≤ Setoid.ker (tupleWLRefine ψ) := by
  intro x y hxy
  obtain ⟨h0, hcomp, hmult⟩ := Prod.ext_iff.mp hxy |>.imp id Prod.ext_iff.mp
  refine Prod.ext (h h0) (Prod.ext (funext fun τ => h (congrFun hcomp τ)) ?_)
  obtain ⟨f, hf⟩ := exists_apply_eq_iff_map_univ_eq.mpr hmult
  exact exists_apply_eq_iff_map_univ_eq.mp ⟨f, fun z => funext fun j => by
    rw [cvec_apply, cvec_apply]
    have hEq : χ (update y j (f z)) = χ (update x j z) := by
      simpa only [cvec_apply] using congrFun (hf z) j
    exact h hEq⟩

private theorem ker_tupleWLColoring_stable [Fintype V] {k : ℕ} (c : (Fin k → V) → α) :
    Setoid.ker (tupleWLColoring c (Fintype.card V ^ k + 1)) =
      Setoid.ker (stableTupleWL c) := by
  have hle (n : ℕ) : Setoid.ker (tupleWLColoring c (n + 1)) ≤ Setoid.ker (tupleWLColoring c n) :=
    ker_tupleWLRefine_le _
  have hprop {n r : ℕ}
      (hn : Setoid.ker (tupleWLColoring c (n + 1)) = Setoid.ker (tupleWLColoring c n))
      (hnr : n ≤ r) : Setoid.ker (tupleWLColoring c r) = Setoid.ker (tupleWLColoring c n) := by
    induction r, hnr using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      exact (le_antisymm (ker_tupleWLRefine_mono ih.le) (ker_tupleWLRefine_mono ih.ge)).trans hn
  suffices ∃ i ≤ Fintype.card V ^ k,
      Setoid.ker (tupleWLColoring c (i + 1)) = Setoid.ker (tupleWLColoring c i) by
    obtain ⟨i, hi, hfix⟩ := this
    exact (hprop hfix (by omega)).trans (hprop hfix hi).symm
  by_contra! hne
  have hgrow : ∀ i ≤ Fintype.card V ^ k + 1,
      blocks (Setoid.ker (tupleWLColoring c 0)) + i ≤ blocks (Setoid.ker (tupleWLColoring c i)) :=
    Nat.rec (fun _ => le_rfl) fun i ih hi => (ih (by omega)).trans_lt
      (blocks_lt_of_lt (lt_of_le_of_ne (hle i) (hne i (by omega))))
  have h1 := hgrow (Fintype.card V ^ k + 1) le_rfl
  have h2 := blocks_le_card (Setoid.ker (tupleWLColoring c (Fintype.card V ^ k + 1)))
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at h2
  have h0 : 0 < blocks (Setoid.ker (tupleWLColoring c 0)) ∨ Fintype.card V ^ k = 0 := by
    by_cases he : IsEmpty (Fin k → V)
    · right
      have := Fintype.card_eq_zero (α := Fin k → V)
      simpa only [Fintype.card_fun, Fintype.card_fin] using this
    · left
      have : Nonempty (Fin k → V) := not_isEmpty_iff.mp he
      exact blocks_pos _
  omega

/-- Agreement in round `n` of `tupleWLColoring c` implies agreement in round `0`. -/
theorem tupleWLColoring_zero_of_eq [Fintype V] {k : ℕ} (c : (Fin k → V) → α) :
    ∀ n {x y : Fin k → V}, tupleWLColoring c n x = tupleWLColoring c n y →
      tupleWLColoring c 0 x = tupleWLColoring c 0 y
  | 0, _, _, h => h
  | n + 1, _, _, h => tupleWLColoring_zero_of_eq c n (Prod.ext_iff.mp h).1

/-- `stableTupleWL c` refines the input coloring `c`. -/
theorem stableTupleWL_refines [Fintype V] {k : ℕ} (c : (Fin k → V) → α) {x y : Fin k → V}
    (h : stableTupleWL c x = stableTupleWL c y) : c x = c y :=
  (Prod.ext_iff.mp (tupleWLColoring_zero_of_eq c _ h)).1

/-- Stabilized `k`-ary Weisfeiler–Leman of any coloring is a `k`-ary coherent configuration. -/
theorem isCoherent_stableTupleWL [Fintype V] {k : ℕ} (c : (Fin k → V) → α) :
    IsCoherent (stableTupleWL c) where
  eq_iff {x y} h i j := by
    have h0 := (Prod.ext_iff.mp (tupleWLColoring_zero_of_eq c _ h)).2
    exact iff_of_eq (congrFun (congrFun h0 i) j)
  comp {x y} h τ :=
    congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp ((ker_tupleWLColoring_stable c).ge h)).2).1 τ
  card_cvec_eq {x y} h r :=
    exists_apply_eq_iff_card_fiber_eq.mp (exists_apply_eq_iff_map_univ_eq.mpr
      (Prod.ext_iff.mp (Prod.ext_iff.mp ((ker_tupleWLColoring_stable c).ge h)).2).2) r

/-- Naturality of `tupleWLColoring` under vertex equivalences `e : V ≃ W`. -/
theorem tupleWLColoring_natural [Fintype V] [Fintype W] {k : ℕ} (e : V ≃ W)
    (c : (Fin k → W) → α) (n : ℕ) (x : Fin k → V) :
    tupleWLColoring (fun t => c (⇑e ∘ t)) n x = tupleWLColoring c n (⇑e ∘ x) := by
  induction n generalizing x with
  | zero =>
    refine Prod.ext rfl (funext fun i => funext fun j => ?_)
    exact propext e.injective.eq_iff.symm
  | succ n ih =>
    refine Prod.ext (ih x) (Prod.ext (funext fun τ => ih (x ∘ τ)) ?_)
    exact exists_apply_eq_iff_map_univ_eq.mp ⟨e, fun z => funext fun j => by
      simp only [cvec_apply, comp_update, ih (update x j z)]⟩

/-- Naturality of `stableTupleWL` under vertex permutations `π : Equiv.Perm V`. -/
theorem stableTupleWL_comp_perm [Fintype V] {k : ℕ} (π : Equiv.Perm V) (c : (Fin k → V) → α)
    (x : Fin k → V) :
    stableTupleWL (fun t => c (⇑π ∘ t)) x = stableTupleWL c (⇑π ∘ x) :=
  tupleWLColoring_natural π c _ x

/-- `stableTupleWL c` has the exact same twins as `c`. -/
theorem isTwin_stableTupleWL_iff [Fintype V] [DecidableEq V] {k : ℕ} (c : (Fin k → V) → α)
    (u v : V) : IsTwin (stableTupleWL c) u v ↔ IsTwin c u v := by
  refine ⟨fun h => isTwin_iff.mpr fun x => stableTupleWL_refines c (isTwin_iff.mp h x),
    fun h => isTwin_iff.mpr fun x => ?_⟩
  have hfun : (fun t => c (⇑(Equiv.swap u v) ∘ t)) = c := funext (isTwin_iff.mp h)
  rw [← stableTupleWL_comp_perm (Equiv.swap u v) c x, hfun]

end TupleWL

/-! ### Boundary witnesses (`n = 0`, `n = 1`, `K_3`, and `J(5, 2)`) -/

section Witnesses

private example : IsCoherent2 (stableWL2 (⊥ : SimpleGraph (Fin 0))) :=
  isCoherent2_stableWL2 ⊥

private example : IsCoherent2 (stableWL2 (⊥ : SimpleGraph (Fin 1))) :=
  isCoherent2_stableWL2 ⊥

private example :
    let G : SimpleGraph (Fin 3) := ⊤
    IsCoherent2 (stableWL2 G) ∧ IsHomog (univ : Finset (Fin 3)) (stableWL2 G) ∧
      IsClique (stableWL2 G) univ ∧ ∀ u v : Fin 3, IsTwin2 (stableWL2 G) u v := by
  intro G
  have htw (u v : Fin 3) : IsTwin2 (stableWL2 G) u v :=
    (isTwin2_stableWL2_iff G u v).mpr fun x y => by simp [G]
  refine ⟨isCoherent2_stableWL2 G, isHomog_iff.mpr fun x _ y _ => ?_,
    isClique_iff.mpr fun u _ v _ u' _ v' _ huv hu'v' => ?_, htw⟩
  · simpa only [Equiv.swap_apply_left] using (isTwin2_iff.mp (htw x y) x x).symm
  · have htr : ∃ π : Equiv.Perm (Fin 3), π u = u' ∧ π v = v' := by
      let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap u u'
      let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap (σ₁ v) v'
      refine ⟨σ₂ * σ₁, ?_, Equiv.swap_apply_left _ _⟩
      have h1 : σ₁ v ≠ u' := fun e => huv (σ₁.injective ((Equiv.swap_apply_left u u').trans e.symm))
      change σ₂ (σ₁ u) = u'
      rw [Equiv.swap_apply_left u u', Equiv.swap_apply_of_ne_of_ne h1.symm hu'v']
    obtain ⟨π, rfl, rfl⟩ := htr
    exact (aut_stableWL2_comp (G := G) { toEquiv := π, map_rel_iff' := by simp [G] } u v).symm

private example :
    let J := Cslib.ForMathlib.SimpleGraph.johnsonGraph 5 2
    IsCoherent2 (stableWL2 J) ∧ IsHomog univ (stableWL2 J) :=
  ⟨isCoherent2_stableWL2 _, isHomog_iff.mpr fun u _ v _ =>
    stableWL2_johnsonGraph_eq_of_johnsonColor_eq (by
      simp only [Cslib.ForMathlib.SimpleGraph.johnsonColor_self])⟩

end Witnesses

end Cslib.Combinatorics.CoherentConfig
