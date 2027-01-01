/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Basic

/-!
# Snake-embedding transformations for discrete Brouwer coloring triples

Formalizes the three pure-math coloring-triple transformations `L1`, `L2`, and `L3` of Chen, Deng,
and Teng [ChenDengTeng2009] (Section 7.1, Figures 4-7, Property 3, Statements 1-8, Lemmas 7.1-7.3)
over `Cslib.Complexity.Brouwer.ColoringTriple`:

* `padDim` (`L1(T, t, u)`): pads `T.dims t` to `u` (`2 ≤ u` preserves validity; `u ≥ T.dims t`
  for pullback, fixing the typo `p_t ≤ r_t` in Figure 4 to `p t < T.dims t`, `padDim_isValid`,
  `padDim_pullback`, Lemma 7.1).
* `addDim` (`L2(T, u)`): appends a side of length `u` (`3 ≤ u` is sharp for the pullback since
  `u = 2` puts `p_{d+1} = 1` on the upper boundary, `addDim_isValid`, `addDim_pullback`, Lemma 7.2).
* `snakeEmbed` (`L3(T, t, a, b)`): for `T.dims t = a * (2 * b + 1) + 5`, embeds coordinate `t`
  along `W` (`inSnake2D`, `snakeCoord`, `snakeMap`) in coordinates `t` (`a + 5`) and `d + 1`
  (`4 * b + 3`). Property 3 (`snakeMap_boundaryPreserving`) yields `snakeEmbed_isValid` for all
  `a, b`, and Statements 1-8 (requiring `3 ≤ T.dims i` and `1 ≤ b`) yield `snakeEmbed_pullback`
  (Lemma 7.3).

## Main definitions

* `Cslib.Complexity.Brouwer.ColoringTriple.IsIndexedSimplex`, `Cslib.Complexity.Brouwer.minCorner`,
  `Cslib.Complexity.Brouwer.padDim`, `Cslib.Complexity.Brouwer.addDim`,
  `Cslib.Complexity.Brouwer.snakeEmbed`, `Cslib.Complexity.Brouwer.inSnake2D`,
  `Cslib.Complexity.Brouwer.snakeCoord`, `Cslib.Complexity.Brouwer.snakeDims`,
  `Cslib.Complexity.Brouwer.snakeMap`, `Cslib.Complexity.Brouwer.snakePullbackPoint`.

## Main results

* `Cslib.Complexity.Brouwer.padDim_isValid`, `padDim_pullback`, `padDim_pullback_indexed`.
* `Cslib.Complexity.Brouwer.addDim_isValid`, `addDim_pullback`, `addDim_pullback_indexed`.
* `Cslib.Complexity.Brouwer.snakeMap_boundaryPreserving`, `snakeEmbed_isValid`,
  `snakeEmbed_stmt1`..`snakeEmbed_stmt8`, `snakeEmbed_pullback`, `snakeEmbed_pullback_indexed`.

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 7.1 (Figures 4-7, Property 3, Statements 1-8,
  Lemmas 7.1-7.3).
-/

public section

namespace Cslib.Complexity.Brouwer

open Cslib.Sperner

/-! ### Indexed simplices, minimum corners, and shared boundary helpers -/

/-- A color-indexed panchromatic simplex of `T`: `d + 1` grid points `q 0, ..., q d` where `q c`
receives color `c` and every two points differ by at most `1` in every coordinate. -/
def ColoringTriple.IsIndexedSimplex (T : ColoringTriple)
    (q : Fin (T.d + 1) → Fin T.d → ℕ) : Prop :=
  (∀ c : Fin (T.d + 1), T.InGrid (q c)) ∧
    (∀ c : Fin (T.d + 1), T.color (q c) = c) ∧
    ∀ c₁ c₂ : Fin (T.d + 1), ∀ i : Fin T.d, q c₁ i ≤ q c₂ i + 1

/-- Unfolding lemma for `ColoringTriple.IsIndexedSimplex`. -/
theorem ColoringTriple.isIndexedSimplex_iff (T : ColoringTriple)
    (q : Fin (T.d + 1) → Fin T.d → ℕ) :
    T.IsIndexedSimplex q ↔
      (∀ c : Fin (T.d + 1), T.InGrid (q c)) ∧
        (∀ c : Fin (T.d + 1), T.color (q c) = c) ∧
        ∀ c₁ c₂ : Fin (T.d + 1), ∀ i : Fin T.d, q c₁ i ≤ q c₂ i + 1 :=
  Iff.rfl

/-- Every color-indexed simplex induces a `Finset` panchromatic simplex via its image. -/
theorem ColoringTriple.IsIndexedSimplex.to_isPanchromaticSimplex {T : ColoringTriple}
    {q : Fin (T.d + 1) → Fin T.d → ℕ} (hq : T.IsIndexedSimplex q) :
    T.IsPanchromaticSimplex (Finset.univ.image q) := by
  obtain ⟨hgrid, hcol, hadj⟩ := hq
  have hinj : Function.Injective q := fun c₁ c₂ h => by
    have := congrArg T.color h
    rwa [hcol c₁, hcol c₂] at this
  have hne : (Finset.univ.image q).Nonempty := ⟨q 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [ColoringTriple.isPanchromaticSimplex_iff]
  refine ⟨(accommodated_iff_pairwise_le_add_one hne).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp i
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
    exact (ColoringTriple.inGrid_iff T (q c)).mp (hgrid c) i
  · intro p₁ h₁ p₂ h₂ i
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp h₂
    exact hadj c₁ c₂ i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro p₁ h₁ p₂ h₂ hceq
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    rw [hcol c₁, hcol c₂] at hceq
    rw [hceq]

/-- Coordinatewise minimum corner of a nonempty finite set of grid points. -/
@[expose] def minCorner {d : ℕ} (P : Finset (Fin d → ℕ)) (hP : P.Nonempty) : Fin d → ℕ :=
  fun i => (P.image (· i)).min' (hP.image _)

/-- Every point of `P` lies coordinatewise above `minCorner P hP`. -/
theorem minCorner_le {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : P.Nonempty) {q : Fin d → ℕ}
    (hq : q ∈ P) (i : Fin d) : minCorner P hP i ≤ q i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)

/-- In each coordinate `i`, some point of `P` attains `minCorner P hP i`. -/
theorem exists_eq_minCorner {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : P.Nonempty) (i : Fin d) :
    ∃ q ∈ P, q i = minCorner P hP i := by
  obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image (· i)))
  exact ⟨q, hq, hmin⟩

/-- Every accommodated nonempty set `P` lies in the unit hypercube `K_{minCorner P hP}`. -/
theorem inUnitCube_minCorner {d : ℕ} {dims : Fin d → ℕ} {P : Finset (Fin d → ℕ)}
    (hP : P.Nonempty) (hacc : Accommodated dims P) :
    (∀ i : Fin d, minCorner P hP i < dims i) ∧
      ∀ q ∈ P, InUnitCube (minCorner P hP) q := by
  obtain ⟨hgrid, hpair⟩ := (accommodated_iff_pairwise_le_add_one hP).mp hacc
  refine ⟨fun i => ?_, fun q hq => (inUnitCube_iff _ _).mpr fun i => ?_⟩
  · obtain ⟨q₀, hq₀, hmin⟩ := exists_eq_minCorner hP i
    rw [← hmin]
    exact hgrid q₀ hq₀ i
  · have hle := minCorner_le hP hq i
    obtain ⟨q₀, hq₀, hmin⟩ := exists_eq_minCorner hP i
    have hge : q i ≤ minCorner P hP i + 1 := by
      rw [← hmin]
      exact hpair q hq q₀ hq₀ i
    omega

/-- Every color `c : Fin (T.d + 1)` is attained by a point of a panchromatic simplex. -/
theorem ColoringTriple.IsPanchromaticSimplex.exists_color {T : ColoringTriple}
    {P : Finset (Fin T.d → ℕ)} (hP : T.IsPanchromaticSimplex P) (c : Fin (T.d + 1)) :
    ∃ q ∈ P, T.color q = c := by
  obtain ⟨-, hcard, hinj⟩ := (ColoringTriple.isPanchromaticSimplex_iff T P).mp hP
  have himg : P.image T.color = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
  exact Finset.mem_image.mp (himg ▸ Finset.mem_univ c)

/-- Every panchromatic simplex is nonempty. -/
theorem ColoringTriple.IsPanchromaticSimplex.nonempty {T : ColoringTriple}
    {P : Finset (Fin T.d → ℕ)} (hP : T.IsPanchromaticSimplex P) : P.Nonempty :=
  let ⟨q, hq, _⟩ := hP.exists_color 0
  ⟨q, hq⟩

/-- Stepping down by `1` in coordinate `t` preserves boundary membership and valid color when
`1 ≤ v` and `v + 3 ≤ T.dims t`. -/
private theorem boundaryContinuity_sub_one {T : ColoringTriple} (hT : T.IsValid)
    {p : Fin T.d → ℕ} (hp : T.OnBoundary p) {t : Fin T.d} {v : ℕ}
    (hpv : p t = v + 1) (hlo : 1 ≤ v) (hhi : v + 3 ≤ T.dims t) :
    T.OnBoundary (Function.update p t v) ∧ T.color (Function.update p t v) = T.color p := by
  obtain ⟨hpgrid, j, hj⟩ := (ColoringTriple.onBoundary_iff T p).mp hp
  set p' := Function.update p t v
  have hgrid' : T.InGrid p' := (ColoringTriple.inGrid_iff T p').mpr fun i => by
    by_cases hi : i = t
    · simpa [p', hi] using (by omega : v < T.dims t)
    · simpa [p', hi] using (ColoringTriple.inGrid_iff T p).mp hpgrid i
  have hjt : j ≠ t := fun h => by
    rw [h, hpv] at hj
    omega
  have hbdy' : T.OnBoundary p' :=
    (ColoringTriple.onBoundary_iff T p').mpr
      ⟨hgrid', j, by simpa only [p', Function.update_of_ne hjt] using hj⟩
  have hstep : Function.update p' t (p' t + 1) = p := by
    funext i
    by_cases hi : i = t <;> simp [p', hi, hpv]
  have hbc := ColoringTriple.boundaryContinuity hT hbdy' (t := t)
    (by simp [p', hlo]) (by simpa [p'] using (by omega : v + 2 ≤ T.dims t))
  rw [hstep] at hbc
  exact ⟨hbdy', hbc.2.symm⟩

/-- Shared pullback constructor: mapping all non-`last` vertices of a `(d + 1)`-dimensional
panchromatic simplex `P'` via `f` preserves color (up to `Fin.castSucc`), grid membership, and
unit-cube adjacency, yielding a `d`-dimensional panchromatic simplex of `T`. -/
private theorem isPanchromaticSimplex_of_lift_pullback {T : ColoringTriple}
    {P' : Finset (Fin (T.d + 1) → ℕ)} {c' : (Fin (T.d + 1) → ℕ) → Fin (T.d + 2)}
    (hcard : P'.card = T.d + 2) (hinj : Set.InjOn c' P')
    (hsurj : ∃ q ∈ P', c' q = Fin.last (T.d + 1))
    (f : (Fin (T.d + 1) → ℕ) → Fin T.d → ℕ)
    (hgrid : ∀ q ∈ P', c' q ≠ Fin.last (T.d + 1) → T.InGrid (f q))
    (hcol : ∀ q ∈ P', c' q ≠ Fin.last (T.d + 1) → (T.color (f q)).castSucc = c' q)
    (hadj : ∀ q₁ ∈ P', c' q₁ ≠ Fin.last (T.d + 1) →
      ∀ q₂ ∈ P', c' q₂ ≠ Fin.last (T.d + 1) → ∀ i : Fin T.d, f q₁ i ≤ f q₂ i + 1) :
    T.IsPanchromaticSimplex ((P'.filter fun q => (c' q).val ≠ T.d + 1).image f) := by
  let S := P'.filter fun q => (c' q).val ≠ T.d + 1
  have hne_iff (q : Fin (T.d + 1) → ℕ) : (c' q).val ≠ T.d + 1 ↔ c' q ≠ Fin.last (T.d + 1) := by
    simp [Fin.ext_iff]
  have hS_inj : Set.InjOn f S := fun q₁ h₁ q₂ h₂ hfeq => by
    obtain ⟨hq₁, hne₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hq₂, hne₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    apply hinj hq₁ hq₂
    rw [← hcol q₁ hq₁ ((hne_iff q₁).mp hne₁), ← hcol q₂ hq₂ ((hne_iff q₂).mp hne₂), hfeq]
  obtain ⟨qL, hqL_mem, hqL_col⟩ := hsurj
  have hS_eq : S = P'.erase qL := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_erase, ne_eq, hne_iff]
    exact ⟨fun ⟨hq, hne⟩ => ⟨fun heq => hne (heq ▸ hqL_col), hq⟩,
      fun ⟨hne, hq⟩ => ⟨hq, fun heq => hne (hinj hq hqL_mem (heq.trans hqL_col.symm))⟩⟩
  have hS_card : S.card = T.d + 1 := by
    rw [hS_eq, Finset.card_erase_of_mem hqL_mem, hcard]
    omega
  have hne : (S.image f).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.card_pos.mp (by omega)
  have hmem {x} (hx : x ∈ S.image f) : ∃ q ∈ P', c' q ≠ Fin.last (T.d + 1) ∧ f q = x := by
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq, hne⟩ := Finset.mem_filter.mp hqS
    exact ⟨q, hq, (hne_iff q).mp hne, rfl⟩
  rw [ColoringTriple.isPanchromaticSimplex_iff]
  refine ⟨(accommodated_iff_pairwise_le_add_one hne).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx i
    obtain ⟨q, hq, hne, rfl⟩ := hmem hx
    exact (ColoringTriple.inGrid_iff T _).mp (hgrid q hq hne) i
  · intro x₁ hx₁ x₂ hx₂ i
    obtain ⟨q₁, hq₁, hne₁, rfl⟩ := hmem hx₁
    obtain ⟨q₂, hq₂, hne₂, rfl⟩ := hmem hx₂
    exact hadj q₁ hq₁ hne₁ q₂ hq₂ hne₂ i
  · rw [Finset.card_image_of_injOn hS_inj, hS_card]
  · intro x₁ hx₁ x₂ hx₂ hceq
    obtain ⟨q₁, hq₁, hne₁, rfl⟩ := hmem (Finset.mem_coe.mp hx₁)
    obtain ⟨q₂, hq₂, hne₂, rfl⟩ := hmem (Finset.mem_coe.mp hx₂)
    rw [hinj hq₁ hq₂ (by rw [← hcol q₁ hq₁ hne₁, ← hcol q₂ hq₂ hne₂, hceq])]

/-! ### Transformation `L1(T, t, u)`: Padding a Dimension (CDT Lemma 7.1, Figure 4) -/

/-- `L1(T, t, u)` ([ChenDengTeng2009], Figure 4, fixing `p_t ≤ r_t` to `p t < T.dims t`): pad
coordinate `t` of coloring triple `T` from `T.dims t` to `u`. -/
@[expose] def padDim (T : ColoringTriple) (t : Fin T.d) (u : ℕ) : ColoringTriple where
  d := T.d
  dims := Function.update T.dims t u
  color := fun p =>
    if ∃ i : Fin T.d, p i = 0 ∨ p i + 1 = Function.update T.dims t u i then
      hypergridBoundaryColor p
    else if p t < T.dims t then
      T.color p
    else
      0

@[simp, scoped grind =]
theorem padDim_d (T : ColoringTriple) (t : Fin T.d) (u : ℕ) : (padDim T t u).d = T.d := rfl

@[simp, scoped grind =]
theorem padDim_dims (T : ColoringTriple) (t : Fin T.d) (u : ℕ) :
    (padDim T t u).dims = Function.update T.dims t u := rfl

/-- `L1(T, t, u)` preserves validity whenever `2 ≤ u` ([ChenDengTeng2009], Lemma 7.1). -/
theorem padDim_isValid {T : ColoringTriple} (hT : T.IsValid) (t : Fin T.d) {u : ℕ}
    (hu : 2 ≤ u) : (padDim T t u).IsValid := by
  obtain ⟨h2, -⟩ := (ColoringTriple.isValid_iff T).mp hT
  rw [ColoringTriple.isValid_iff]
  refine ⟨?_, fun p hp => ?_⟩
  · change ∀ i : Fin T.d, 2 ≤ Function.update T.dims t u i
    intro i
    by_cases hi : i = t
    · simpa [hi] using hu
    · simpa [hi] using h2 i
  · obtain ⟨-, hbdy⟩ := (ColoringTriple.onBoundary_iff _ p).mp hp
    exact ite_eq_left hbdy

/-- Inside the original hypergrid `A^d_r`, `padDim T t u` agrees identically with `T.color`. -/
theorem padDim_color_of_inGrid {T : ColoringTriple} (hT : T.IsValid) (t : Fin T.d) {u : ℕ}
    (hu : T.dims t ≤ u) {p : Fin T.d → ℕ} (hp : T.InGrid p) :
    (padDim T t u).color p = T.color p := by
  obtain ⟨-, hTbdy⟩ := (ColoringTriple.isValid_iff T).mp hT
  have hpi := (ColoringTriple.inGrid_iff T p).mp hp
  simp only [padDim]
  split_ifs with hbdy hlt
  · obtain ⟨i, hi | hi⟩ := hbdy
    · exact (hTbdy p ((ColoringTriple.onBoundary_iff T p).mpr ⟨hp, i, Or.inl hi⟩)).symm
    · by_cases hit : i = t
      · rw [hit, Function.update_self] at hi
        have hpt := hpi t
        exact (hTbdy p ((ColoringTriple.onBoundary_iff T p).mpr ⟨hp, t, Or.inr (by omega)⟩)).symm
      · rw [Function.update_of_ne hit] at hi
        exact (hTbdy p ((ColoringTriple.onBoundary_iff T p).mpr ⟨hp, i, Or.inr hi⟩)).symm
  · rfl
  · exact absurd (hpi t) hlt

/-- No grid point of `padDim T t u` with `T.dims t - 1 ≤ p t` receives color `t.succ`. -/
theorem padDim_color_ne_succ {T : ColoringTriple} (hT : T.IsValid) (t : Fin T.d) {u : ℕ}
    {p : Fin T.d → ℕ} (hp : (padDim T t u).InGrid p)
    (hpt : T.dims t - 1 ≤ p t) : (padDim T t u).color p ≠ t.succ := by
  obtain ⟨h2, hTbdy⟩ := (ColoringTriple.isValid_iff T).mp hT
  have hpi := (ColoringTriple.inGrid_iff (padDim T t u) p).mp hp
  have h2t : 2 ≤ T.dims t := h2 t
  have hnz : p t ≠ 0 := by omega
  simp only [padDim]
  split_ifs with hbdy hlt
  · exact hypergridBoundaryColor_ne_succ hnz
  · have hgrid : T.InGrid p := (ColoringTriple.inGrid_iff T p).mpr fun i => by
      by_cases hi : i = t
      · exact hi ▸ hlt
      · simpa [padDim_dims, hi] using hpi i
    rw [hTbdy p ((ColoringTriple.onBoundary_iff T p).mpr ⟨hgrid, t, Or.inr (by omega)⟩)]
    exact hypergridBoundaryColor_ne_succ hnz
  · exact (Fin.succ_ne_zero t).symm

/-- **CDT Lemma 7.1 (Part B, `Finset` form):** every panchromatic simplex of `padDim T t u` lies
in `T`'s hypergrid and is already a panchromatic simplex of `T`. -/
theorem padDim_pullback {T : ColoringTriple} (hT : T.IsValid) (t : Fin T.d) {u : ℕ}
    (hu : T.dims t ≤ u) {P : Finset (Fin T.d → ℕ)}
    (hP : (padDim T t u).IsPanchromaticSimplex P) : T.IsPanchromaticSimplex P := by
  obtain ⟨h2, -⟩ := (ColoringTriple.isValid_iff T).mp hT
  obtain ⟨hacc, hcard, hinj⟩ := (ColoringTriple.isPanchromaticSimplex_iff (padDim T t u) P).mp hP
  change P.card = T.d + 1 at hcard
  have hne : P.Nonempty := hP.nonempty
  obtain ⟨hgrid', hpair⟩ := (accommodated_iff_pairwise_le_add_one hne).mp hacc
  obtain ⟨qt, hqtP, hqtCol⟩ := hP.exists_color t.succ
  have hqt_lt : qt t < T.dims t - 1 := by
    by_contra hge
    exact padDim_color_ne_succ hT t ((ColoringTriple.inGrid_iff _ _).mpr (hgrid' qt hqtP))
      (by omega) hqtCol
  have hgrid : ∀ q ∈ P, T.InGrid q := fun q hq =>
    (ColoringTriple.inGrid_iff T q).mpr fun i => by
      by_cases hi : i = t
      · rw [hi]
        have hdiff := hpair q hq qt hqtP t
        have h2t := h2 t
        omega
      · simpa [padDim_dims, hi] using hgrid' q hq i
  rw [ColoringTriple.isPanchromaticSimplex_iff]
  refine ⟨(accommodated_iff_pairwise_le_add_one hne).mpr
    ⟨fun q hq => (ColoringTriple.inGrid_iff T q).mp (hgrid q hq), hpair⟩, hcard, ?_⟩
  intro q₁ h₁ q₂ h₂ hceq
  apply hinj h₁ h₂
  rw [padDim_color_of_inGrid hT t hu (hgrid q₁ (Finset.mem_coe.mp h₁)),
    padDim_color_of_inGrid hT t hu (hgrid q₂ (Finset.mem_coe.mp h₂)), hceq]

/-- **CDT Lemma 7.1 (Part B, color-indexed form):** every color-indexed panchromatic simplex of
`padDim T t u` is already a color-indexed panchromatic simplex of `T`. -/
theorem padDim_pullback_indexed {T : ColoringTriple} (hT : T.IsValid) (t : Fin T.d) {u : ℕ}
    (hu : T.dims t ≤ u) {q : Fin (T.d + 1) → Fin T.d → ℕ}
    (hq : (padDim T t u).IsIndexedSimplex q) : T.IsIndexedSimplex q := by
  obtain ⟨h2, -⟩ := (ColoringTriple.isValid_iff T).mp hT
  have hqt_lt : q t.succ t < T.dims t - 1 := by
    by_contra hge
    exact padDim_color_ne_succ hT t (hq.1 t.succ) (by omega) (hq.2.1 t.succ)
  have hgrid : ∀ c, T.InGrid (q c) := fun c =>
    (ColoringTriple.inGrid_iff T (q c)).mpr fun i => by
      by_cases hi : i = t
      · rw [hi]
        have hdiff := hq.2.2 c t.succ t
        have h2t := h2 t
        omega
      · simpa [padDim_dims, hi] using (ColoringTriple.inGrid_iff _ _).mp (hq.1 c) i
  refine ⟨hgrid, fun c => ?_, hq.2.2⟩
  rw [← padDim_color_of_inGrid hT t hu (hgrid c)]
  exact hq.2.1 c

/-! ### Transformation `L2(T, u)`: Adding a Dimension (CDT Lemma 7.2, Figure 5) -/

/-- `L2(T, u)` ([ChenDengTeng2009], Figure 5): append a new coordinate of side length `u` to
coloring triple `T`, embedding `T.color` on the slice `p (Fin.last T.d) = 1`. -/
@[expose] def addDim (T : ColoringTriple) (u : ℕ) : ColoringTriple where
  d := T.d + 1
  dims := Fin.snoc (α := fun _ => ℕ) T.dims u
  color := fun p =>
    if ∃ i : Fin (T.d + 1), p i = 0 ∨ p i + 1 = Fin.snoc (α := fun _ => ℕ) T.dims u i then
      hypergridBoundaryColor p
    else if p (Fin.last T.d) = 1 then
      (T.color (Fin.init p)).castSucc
    else
      0

@[simp, scoped grind =]
theorem addDim_d (T : ColoringTriple) (u : ℕ) : (addDim T u).d = T.d + 1 := rfl

@[simp, scoped grind =]
theorem addDim_dims (T : ColoringTriple) (u : ℕ) :
    (addDim T u).dims = Fin.snoc (α := fun _ => ℕ) T.dims u := rfl

/-- `L2(T, u)` preserves validity whenever `2 ≤ u` ([ChenDengTeng2009], Lemma 7.2). -/
theorem addDim_isValid {T : ColoringTriple} (hT : T.IsValid) {u : ℕ} (hu : 2 ≤ u) :
    (addDim T u).IsValid := by
  obtain ⟨h2, -⟩ := (ColoringTriple.isValid_iff T).mp hT
  rw [ColoringTriple.isValid_iff]
  refine ⟨fun i => ?_, fun p hp => ?_⟩
  · simp only [addDim_dims]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hu
    · simpa using h2 j
  · obtain ⟨-, hbdy⟩ := (ColoringTriple.onBoundary_iff _ p).mp hp
    exact ite_eq_left hbdy

/-- A point receives the new coordinate color `Fin.last (T.d + 1)` under `addDim T u` iff its last
coordinate is `0`. -/
theorem addDim_color_eq_last_iff (T : ColoringTriple) (u : ℕ) (p : Fin (T.d + 1) → ℕ) :
    (addDim T u).color p = Fin.last (T.d + 1) ↔ p (Fin.last T.d) = 0 := by
  simp only [addDim]
  by_cases h0 : p (Fin.last T.d) = 0
  · have hb : ∃ i : Fin (T.d + 1), p i = 0 ∨ p i + 1 = Fin.snoc (α := fun _ => ℕ) T.dims u i :=
      ⟨Fin.last T.d, Or.inl h0⟩
    simp [hb, hypergridBoundaryColor, h0]
  · simp only [h0, iff_false]
    split_ifs with hbdy h1
    · simp [hypergridBoundaryColor, h0, Fin.castSucc_ne_last]
    · exact Fin.castSucc_ne_last _
    · exact Fin.last_pos.ne

/-- On the slice `p (Fin.last T.d) = 1`, `addDim T u` lifts `T.color (Fin.init p)` via
`Fin.castSucc` whenever `3 ≤ u` (sharp: at `u = 2`, `p (Fin.last T.d) = 1` lies on the upper
boundary). -/
theorem addDim_color_last_one {T : ColoringTriple} (hT : T.IsValid) {u : ℕ} (hu : 3 ≤ u)
    {p : Fin (T.d + 1) → ℕ} (hp : (addDim T u).InGrid p) (h1 : p (Fin.last T.d) = 1) :
    (addDim T u).color p = (T.color (Fin.init p)).castSucc := by
  obtain ⟨-, hTbdy⟩ := (ColoringTriple.isValid_iff T).mp hT
  have hpi := (ColoringTriple.inGrid_iff (addDim T u) p).mp hp
  have hgrid : T.InGrid (Fin.init p) := (ColoringTriple.inGrid_iff T _).mpr fun j => by
    simpa [addDim_dims, Fin.init] using hpi j.castSucc
  simp only [addDim]
  split_ifs with hbdy
  · obtain ⟨i, hi⟩ := hbdy
    have hne : i ≠ Fin.last T.d := fun heq => by
      rw [heq, Fin.snoc_last, h1] at hi
      omega
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    simp only [Fin.snoc_castSucc] at hi
    rw [hTbdy (Fin.init p) ((ColoringTriple.onBoundary_iff T _).mpr ⟨hgrid, j, hi⟩)]
    simp [hypergridBoundaryColor, h1]
  · rfl

/-- **CDT Lemma 7.2 (Part B, `Finset` form):** dropping the vertex of color `d + 1` and projecting
by `Fin.init` pulls any panchromatic simplex of `addDim T u` (`3 ≤ u`) back to a panchromatic
simplex of `T`. -/
theorem addDim_pullback {T : ColoringTriple} (hT : T.IsValid) {u : ℕ} (hu : 3 ≤ u)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (addDim T u).IsPanchromaticSimplex P) :
    T.IsPanchromaticSimplex
      ((P.filter fun q => ((addDim T u).color q).val ≠ T.d + 1).image Fin.init) := by
  obtain ⟨hacc, hcard, hinj⟩ := (ColoringTriple.isPanchromaticSimplex_iff (addDim T u) P).mp hP
  change P.card = T.d + 2 at hcard
  have hne : P.Nonempty := hP.nonempty
  obtain ⟨hgrid', hpair⟩ := (accommodated_iff_pairwise_le_add_one hne).mp hacc
  obtain ⟨qL, hqL_mem, hqL_col⟩ := hP.exists_color (Fin.last (T.d + 1))
  have hqL_zero : qL (Fin.last T.d) = 0 := (addDim_color_eq_last_iff T u qL).mp hqL_col
  refine isPanchromaticSimplex_of_lift_pullback (c' := (addDim T u).color) hcard hinj
    ⟨qL, hqL_mem, hqL_col⟩ Fin.init ?_ ?_ ?_
  · intro q hq _
    exact (ColoringTriple.inGrid_iff T _).mpr fun j => by
      simpa [addDim_dims, Fin.init] using hgrid' q hq j.castSucc
  · intro q hq hneL
    have hq_nz : q (Fin.last T.d) ≠ 0 := mt (addDim_color_eq_last_iff T u q).mpr hneL
    have hq_le : q (Fin.last T.d) ≤ 1 := by
      have := hpair q hq qL hqL_mem (Fin.last T.d)
      omega
    exact (addDim_color_last_one hT hu ((ColoringTriple.inGrid_iff _ _).mpr (hgrid' q hq))
      (by omega)).symm
  · intro q₁ h₁ _ q₂ h₂ _ i
    exact hpair q₁ h₁ q₂ h₂ i.castSucc

/-- **CDT Lemma 7.2 (Part B, color-indexed form):** dropping color `d + 1` and applying `Fin.init`
pulls any color-indexed panchromatic simplex of `addDim T u` (`3 ≤ u`) back to `T`. -/
theorem addDim_pullback_indexed {T : ColoringTriple} (hT : T.IsValid) {u : ℕ} (hu : 3 ≤ u)
    {q : Fin (T.d + 2) → Fin (T.d + 1) → ℕ} (hq : (addDim T u).IsIndexedSimplex q) :
    T.IsIndexedSimplex (fun c => Fin.init (q c.castSucc)) := by
  have hL0 : q (Fin.last (T.d + 1)) (Fin.last T.d) = 0 :=
    (addDim_color_eq_last_iff T u _).mp (hq.2.1 (Fin.last (T.d + 1)))
  refine ⟨fun c => (ColoringTriple.inGrid_iff T _).mpr fun j => ?_, fun c => ?_,
    fun c₁ c₂ i => hq.2.2 c₁.castSucc c₂.castSucc i.castSucc⟩
  · simpa [addDim_dims, Fin.init] using
      (ColoringTriple.inGrid_iff _ _).mp (hq.1 c.castSucc) j.castSucc
  · have hnz : q c.castSucc (Fin.last T.d) ≠ 0 := fun h0 => by
      have hcol := (addDim_color_eq_last_iff T u _).mpr h0
      rw [hq.2.1 c.castSucc] at hcol
      exact Fin.castSucc_ne_last c hcol
    have hle := hq.2.2 c.castSucc (Fin.last (T.d + 1)) (Fin.last T.d)
    have hcol := addDim_color_last_one hT hu (hq.1 c.castSucc) (by omega)
    rw [hq.2.1 c.castSucc] at hcol
    exact Fin.castSucc_injective _ hcol.symm

/-! ### Transformation `L3(T, t, a, b)`: Snake Embedding (CDT Lemma 7.3, Figures 6-7) -/

/-- Two-dimensional membership predicate for the snake region `W ⊂ [0, a + 4] × [0, 4 * b + 2]`
([ChenDengTeng2009], Section 7.1, Figure 6) projected to coordinates `(p_t, p_{d+1})`. -/
@[expose] def inSnake2D (a b x y : ℕ) : Bool :=
  if y = 1 then decide (2 ≤ x ∧ x ≤ a + 4)
  else if y = 4 * b + 1 then decide (x ≤ a + 2)
  else if 1 ≤ y ∧ y ≤ 4 * b then
    match y % 4 with
    | 0 => decide (x = a + 2)
    | 2 => decide (x = 2)
    | _ => decide (2 ≤ x ∧ x ≤ a + 2)
  else false

/-- Surjective 1D coordinate map `ψ_t(x, y)` mapping the snake region `W` onto
`[0, a * (2 * b + 1) + 4]` ([ChenDengTeng2009], Section 7.1, pp. 29-30). -/
@[expose] def snakeCoord (a b x y : ℕ) : ℕ :=
  if y = 1 then 2 * a * b + x
  else if y = 4 * b + 1 then x
  else
    match y % 4 with
    | 0 => (2 * (b - y / 4) + 1) * a + 2
    | 1 => (2 * (b - 1 - y / 4) + 2) * a + x
    | 2 => (2 * (b - 1 - y / 4) + 2) * a + 2
    | _ => (2 * (b - 1 - y / 4) + 2) * a + 4 - x

/-- Side lengths `r'` of `L3(T, t, a, b)`: `r'_t = a + 5`, `r'_{d+1} = 4 * b + 3`, and
`r'_j = T.dims j` for `j ≠ t`. -/
@[expose] def snakeDims {d : ℕ} (dims : Fin d → ℕ) (t : Fin d) (a b : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (Function.update dims t (a + 5)) (4 * b + 3)

@[simp, scoped grind =]
theorem snakeDims_last {d : ℕ} (dims : Fin d → ℕ) (t : Fin d) (a b : ℕ) :
    snakeDims dims t a b (Fin.last d) = 4 * b + 3 := Fin.snoc_last _ _

@[simp, scoped grind =]
theorem snakeDims_castSucc_self {d : ℕ} (dims : Fin d → ℕ) (t : Fin d) (a b : ℕ) :
    snakeDims dims t a b t.castSucc = a + 5 := by simp [snakeDims]

@[scoped grind =]
theorem snakeDims_castSucc_of_ne {d : ℕ} (dims : Fin d → ℕ) {t j : Fin d} (h : j ≠ t) (a b : ℕ) :
    snakeDims dims t a b j.castSucc = dims j := by simp [snakeDims, h]

/-- Surjective snake embedding map `ψ : W → A^d_r` updating coordinate `t` via `snakeCoord`. -/
@[expose] def snakeMap {d : ℕ} (t : Fin d) (a b : ℕ) (p : Fin (d + 1) → ℕ) : Fin d → ℕ :=
  Function.update (Fin.init p) t (snakeCoord a b (p t.castSucc) (p (Fin.last d)))

@[simp, scoped grind =]
theorem snakeMap_self {d : ℕ} (t : Fin d) (a b : ℕ) (p : Fin (d + 1) → ℕ) :
    snakeMap t a b p t = snakeCoord a b (p t.castSucc) (p (Fin.last d)) := by simp [snakeMap]

@[scoped grind =]
theorem snakeMap_of_ne {d : ℕ} {t j : Fin d} (h : j ≠ t) (a b : ℕ) (p : Fin (d + 1) → ℕ) :
    snakeMap t a b p j = p j.castSucc := by simp [snakeMap, h, Fin.init]

/-- `L3(T, t, a, b)` ([ChenDengTeng2009], Figure 7): snake-embedding transformation mapping a
coloring triple `T` with `T.dims t = a * (2 * b + 1) + 5` to a `(T.d + 1)`-dimensional coloring
triple with `r'_t = a + 5` and `r'_{d+1} = 4 * b + 3`. -/
@[expose] def snakeEmbed (T : ColoringTriple) (t : Fin T.d) (a b : ℕ) : ColoringTriple where
  d := T.d + 1
  dims := snakeDims T.dims t a b
  color := fun p =>
    let x := p t.castSucc
    let y := p (Fin.last T.d)
    if inSnake2D a b x y then
      (T.color (snakeMap t a b p)).castSucc
    else if ∃ i : Fin (T.d + 1), p i = 0 ∨ p i + 1 = snakeDims T.dims t a b i then
      hypergridBoundaryColor p
    else if y % 4 = 0 ∧ 4 ≤ y ∧ y ≤ 4 * b ∧ 1 ≤ x ∧ x ≤ a + 1 then
      Fin.last (T.d + 1)
    else if y % 4 ≠ 0 ∧ 1 ≤ y ∧ y ≤ 4 * b - 1 ∧ x = 1 then
      Fin.last (T.d + 1)
    else
      0

@[simp, scoped grind =]
theorem snakeEmbed_d (T : ColoringTriple) (t : Fin T.d) (a b : ℕ) :
    (snakeEmbed T t a b).d = T.d + 1 := rfl

@[simp, scoped grind =]
theorem snakeEmbed_dims (T : ColoringTriple) (t : Fin T.d) (a b : ℕ) :
    (snakeEmbed T t a b).dims = snakeDims T.dims t a b := rfl

@[simp, scoped grind =]
theorem snakeEmbed_color_of_inSnake2D {T : ColoringTriple} {t : Fin T.d} {a b : ℕ}
    {p : Fin (T.d + 1) → ℕ} (hW : inSnake2D a b (p t.castSucc) (p (Fin.last T.d)) = true) :
    (snakeEmbed T t a b).color p = (T.color (snakeMap t a b p)).castSucc :=
  ite_eq_left hW

/-- Joint characterization of `inSnake2D` and `snakeCoord`: on `W`, `1 ≤ y ≤ 4 * b + 1`,
`x ≤ a + 4`, `snakeCoord < a * (2 * b + 1) + 5`, `snakeCoord = 0 ↔ x = 0`, and
`snakeCoord + 1 = a * (2 * b + 1) + 5 ↔ x + 1 = a + 5`. -/
theorem snakeCoord_spec {a b x y : ℕ} (h : inSnake2D a b x y = true) :
    1 ≤ y ∧ y ≤ 4 * b + 1 ∧ x ≤ a + 4 ∧ snakeCoord a b x y < a * (2 * b + 1) + 5 ∧
      (snakeCoord a b x y = 0 ↔ x = 0) ∧
      (snakeCoord a b x y + 1 = a * (2 * b + 1) + 5 ↔ x + 1 = a + 5) := by
  unfold inSnake2D at h
  unfold snakeCoord
  split_ifs at h ⊢ with h1 h2 h3
  · simp only [decide_eq_true_eq] at h
    refine ⟨by omega, by omega, by omega, by nlinarith, ?_, ?_⟩ <;>
      exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  · simp only [decide_eq_true_eq] at h
    have hb : 1 ≤ b := by omega
    exact ⟨by omega, by omega, by omega, by nlinarith, Iff.rfl,
      ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩⟩
  · have hb : 1 ≤ b := by omega
    rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with hm | hm | hm | hm
    · simp only [hm, decide_eq_true_eq] at h ⊢
      have hsub : b - y / 4 + 1 ≤ b := by omega
      refine ⟨by omega, by omega, by omega, by nlinarith, ?_, ?_⟩ <;>
        exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
    · simp only [hm, decide_eq_true_eq] at h ⊢
      have hsub : b - 1 - y / 4 + 2 ≤ b := by omega
      refine ⟨by omega, by omega, by omega, by nlinarith, ?_, ?_⟩ <;>
        exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
    · simp only [hm, decide_eq_true_eq] at h ⊢
      have hsub : b - 1 - y / 4 + 1 ≤ b := by omega
      refine ⟨by omega, by omega, by omega, by nlinarith, ?_, ?_⟩ <;>
        exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
    · simp only [hm, decide_eq_true_eq] at h ⊢
      have hsub : b - 1 - y / 4 + 1 ≤ b := by omega
      have hmul : 2 * a ≤ (2 * (b - 1 - y / 4) + 2) * a := by nlinarith
      have hlo : a + 2 ≤ (2 * (b - 1 - y / 4) + 2) * a + 4 - x := by omega
      have hhi : (2 * (b - 1 - y / 4) + 2) * a + 4 - x ≤ (2 * (b - 1 - y / 4) + 2) * a + 2 := by
        omega
      exact ⟨by omega, by omega, by omega, by nlinarith,
        ⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩⟩

/-- Continuity of `snakeCoord` at the right-hand upper turns (`x = a + 2`, `4 * k` vs `4 * k + 1`).
-/
private theorem snakeCoord_turn_right_up {a b k : ℕ} (hkb : k ≤ b) :
    snakeCoord a b (a + 2) (4 * k) = snakeCoord a b (a + 2) (4 * k + 1) := by
  unfold snakeCoord
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.mul_zero, Nat.zero_add, show (0 : ℕ) ≠ 1 by omega,
      show (0 : ℕ) ≠ 4 * b + 1 by omega, ↓reduceIte, Nat.zero_mod, Nat.zero_div, Nat.sub_zero]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [show (4 * k) % 4 = 0 by omega, show (4 * k) / 4 = k by omega]
    by_cases hkb' : k = b
    · simp [hkb']
    · rw [ite_eq_right (by omega)]
      simp only [show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega,
        show b - k = b - 1 - k + 1 by omega]
      ring

/-- Continuity of `snakeCoord` at the right-hand lower turns (`x = a + 2`, `4 * k + 4` vs
`4 * k + 3`). -/
private theorem snakeCoord_turn_right_down {a b k : ℕ} :
    snakeCoord a b (a + 2) (4 * k + 4) = snakeCoord a b (a + 2) (4 * k + 3) := by
  unfold snakeCoord
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp only [show (4 * k + 4) % 4 = 0 by omega, show (4 * k + 4) / 4 = k + 1 by omega,
    show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega,
    show b - (k + 1) = b - 1 - k by omega]
  have hl : (2 * (b - 1 - k) + 2) * a + 4 = (2 * (b - 1 - k) + 1) * a + 2 + (a + 2) := by ring
  omega

/-- Constant value of `snakeCoord` across a left-hand turn (`x = 2`,
`y ∈ {4 * k + 1, 4 * k + 2, 4 * k + 3}`). -/
private theorem snakeCoord_turn_left {a b k y : ℕ} (hkb : k < b)
    (hy : y = 4 * k + 1 ∨ y = 4 * k + 2 ∨ y = 4 * k + 3) :
    snakeCoord a b 2 y = (2 * (b - 1 - k) + 2) * a + 2 := by
  unfold snakeCoord
  rcases hy with rfl | rfl | rfl
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, Nat.sub_zero,
        show 2 * (b - 1) + 2 = 2 * b by omega]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega]
    omega

section SnakeEmbed

variable {T : ColoringTriple} {t : Fin T.d} {a b : ℕ}

/-- `snakeMap` maps points of `W` inside `A^{d+1}_{r'}` into `A^d_r`. -/
theorem snakeMap_inGrid (ht : a * (2 * b + 1) + 5 ≤ T.dims t)
    {p : Fin (T.d + 1) → ℕ} (hp : (snakeEmbed T t a b).InGrid p)
    (hW : inSnake2D a b (p t.castSucc) (p (Fin.last T.d)) = true) :
    T.InGrid (snakeMap t a b p) := by
  have hpi := (ColoringTriple.inGrid_iff (snakeEmbed T t a b) p).mp hp
  refine (ColoringTriple.inGrid_iff T _).mpr fun j => ?_
  by_cases hjt : j = t
  · rw [hjt, snakeMap_self]
    exact lt_of_lt_of_le (snakeCoord_spec hW).2.2.2.1 ht
  · rw [snakeMap_of_ne hjt]
    have := hpi j.castSucc
    rwa [snakeEmbed_dims, snakeDims_castSucc_of_ne _ hjt] at this

/-- **Property 3 (Boundary Preserving)** ([ChenDengTeng2009], Section 7.1, p. 30): for any
`p ∈ W ∩ ∂(A^{d+1}_{r'})`, `snakeMap t a b p` lies on `∂(A^d_r)` and `hypergridBoundaryColor p`
agrees with `(hypergridBoundaryColor (snakeMap t a b p)).castSucc`. -/
theorem snakeMap_boundaryPreserving (ht : T.dims t = a * (2 * b + 1) + 5)
    {p : Fin (T.d + 1) → ℕ} (hp : (snakeEmbed T t a b).OnBoundary p)
    (hW : inSnake2D a b (p t.castSucc) (p (Fin.last T.d)) = true) :
    T.OnBoundary (snakeMap t a b p) ∧
      hypergridBoundaryColor p = (hypergridBoundaryColor (snakeMap t a b p)).castSucc := by
  obtain ⟨hpgrid, i, hi⟩ := (ColoringTriple.onBoundary_iff (snakeEmbed T t a b) p).mp hp
  have hspec := snakeCoord_spec hW
  have hgrid : T.InGrid (snakeMap t a b p) := snakeMap_inGrid ht.ge hpgrid hW
  have hzero : ∀ j : Fin T.d, snakeMap t a b p j = 0 ↔ Fin.init p j = 0 := fun j => by
    by_cases hjt : j = t
    · rw [hjt, snakeMap_self]
      exact hspec.2.2.2.2.1
    · rw [snakeMap_of_ne hjt]
      rfl
  have hne : i ≠ Fin.last T.d := fun heq => by
    rw [heq, snakeEmbed_dims, snakeDims_last] at hi
    omega
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
  have hbdy : T.OnBoundary (snakeMap t a b p) := by
    refine (ColoringTriple.onBoundary_iff T _).mpr ⟨hgrid, j, ?_⟩
    by_cases hjt : j = t
    · rw [hjt, snakeEmbed_dims, snakeDims_castSucc_self] at hi
      rw [hjt, snakeMap_self, hspec.2.2.2.2.1, ht, hspec.2.2.2.2.2]
      exact hi
    · rw [snakeMap_of_ne hjt]
      simpa [snakeEmbed_dims, snakeDims_castSucc_of_ne _ hjt] using hi
  refine ⟨hbdy, ?_⟩
  have hnz : p (Fin.last T.d) ≠ 0 := by omega
  simp only [hypergridBoundaryColor, hnz, ↓reduceIte]
  exact congrArg Fin.castSucc (hypergridBoundaryColor_eq_of_zero_iff (fun k => (hzero k).symm))

/-- `L3(T, t, a, b)` preserves validity whenever `T.dims t = a * (2 * b + 1) + 5`
([ChenDengTeng2009], Lemma 7.3). -/
theorem snakeEmbed_isValid (hT : T.IsValid) (ht : T.dims t = a * (2 * b + 1) + 5) :
    (snakeEmbed T t a b).IsValid := by
  obtain ⟨h2, hTbdy⟩ := (ColoringTriple.isValid_iff T).mp hT
  rw [ColoringTriple.isValid_iff]
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.lastCases (by simp [snakeEmbed_dims]) (fun j => ?_) i
    by_cases hjt : j = t
    · simp [snakeEmbed_dims, hjt]
    · simpa [snakeEmbed_dims, snakeDims_castSucc_of_ne _ hjt] using h2 j
  · change ∀ p : Fin (T.d + 1) → ℕ, (snakeEmbed T t a b).OnBoundary p →
      (snakeEmbed T t a b).color p = hypergridBoundaryColor p
    intro p hp
    simp only [snakeEmbed]
    by_cases hW : inSnake2D a b (p t.castSucc) (p (Fin.last T.d)) = true
    · rw [ite_eq_left hW]
      obtain ⟨hb, hcol⟩ := snakeMap_boundaryPreserving ht hp hW
      rw [hTbdy _ hb, hcol]
    · have hb : ∃ i : Fin (T.d + 1), p i = 0 ∨ p i + 1 = snakeDims T.dims t a b i :=
        ((ColoringTriple.onBoundary_iff (snakeEmbed T t a b) p).mp hp).2
      rw [ite_eq_right hW, ite_eq_left hb]

/-! ### Statements 1-8 and explicit pullback for `L3(T, t, a, b)` -/

/-- Exact characterization of points in `snakeEmbed T t a b` receiving the new color
`Fin.last (T.d + 1)`. -/
theorem snakeEmbed_color_eq_last_imp {q : Fin (T.d + 1) → ℕ}
    (hcol : (snakeEmbed T t a b).color q = Fin.last (T.d + 1)) :
    q (Fin.last T.d) = 0 ∨
      (q (Fin.last T.d) % 4 = 0 ∧ 4 ≤ q (Fin.last T.d) ∧ q (Fin.last T.d) ≤ 4 * b ∧
        1 ≤ q t.castSucc ∧ q t.castSucc ≤ a + 1) ∨
      (q (Fin.last T.d) % 4 ≠ 0 ∧ 1 ≤ q (Fin.last T.d) ∧ q (Fin.last T.d) ≤ 4 * b - 1 ∧
        q t.castSucc = 1) := by
  simp only [snakeEmbed] at hcol
  split_ifs at hcol with hW hbdy h8 h10
  · exact absurd hcol (Fin.castSucc_ne_last _)
  · by_cases h0 : q (Fin.last T.d) = 0
    · exact Or.inl h0
    · simp [hypergridBoundaryColor, h0, Fin.castSucc_ne_last] at hcol
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr h10)
  · exact absurd hcol Fin.last_pos.ne

/-- **Statement 8** ([ChenDengTeng2009], Section 7.1, p. 32): any unit hypercube `K_{p*}`
containing a panchromatic simplex of `snakeEmbed T t a b` satisfies `p* (Fin.last T.d) ≤ 4 * b`. -/
theorem snakeEmbed_stmt8 {P : Finset (Fin (T.d + 1) → ℕ)}
    (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q) :
    pStar (Fin.last T.d) ≤ 4 * b := by
  obtain ⟨qL, hqL, hcol⟩ := hP.exists_color (Fin.last (T.d + 1))
  have hq := (inUnitCube_iff _ _).mp (hcube qL hqL) (Fin.last T.d)
  rcases snakeEmbed_color_eq_last_imp hcol with h0 | h8 | h10 <;> omega

/-- Any unit hypercube `K_{p*}` containing a panchromatic simplex of `snakeEmbed T t a b` satisfies
`p* t.castSucc ≤ a + 3`. -/
private theorem snakeEmbed_x_le (hT : T.IsValid) (ht : T.dims t = a * (2 * b + 1) + 5)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q) :
    pStar t.castSucc ≤ a + 3 := by
  by_contra hge
  obtain ⟨qt, hqt, hcol⟩ := hP.exists_color t.castSucc.succ
  obtain ⟨hacc, -, -⟩ := (ColoringTriple.isPanchromaticSimplex_iff _ _).mp hP
  have hqt_grid : (snakeEmbed T t a b).InGrid qt :=
    (ColoringTriple.inGrid_iff _ _).mpr (((accommodated_iff _ _).mp hacc).1 qt hqt)
  have hqt_lt : qt t.castSucc < a + 5 := by
    simpa [snakeEmbed_dims] using (ColoringTriple.inGrid_iff _ _).mp hqt_grid t.castSucc
  have hqt_x : qt t.castSucc = a + 4 := by
    have := (inUnitCube_iff _ _).mp (hcube qt hqt) t.castSucc
    omega
  have hbdy : (snakeEmbed T t a b).OnBoundary qt :=
    (ColoringTriple.onBoundary_iff _ _).mpr
      ⟨hqt_grid, t.castSucc, Or.inr (by simp [snakeEmbed_dims, hqt_x])⟩
  have hval := (ColoringTriple.isValid_iff _).mp (snakeEmbed_isValid hT ht)
  rw [hval.2 qt hbdy] at hcol
  exact hypergridBoundaryColor_ne_succ (by omega : qt t.castSucc ≠ 0) hcol

/-- Points with `x ≤ 1` and `y ≤ 4 * b` never belong to the snake region `W`. -/
private theorem inSnake2D_false_of_x_le_one {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 4 * b) :
    inSnake2D a b x y = false := by
  unfold inSnake2D
  split_ifs with h1 h2 h3
  · simp only [decide_eq_false_iff_not]
    omega
  · omega
  · rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with hm | hm | hm | hm <;>
      simp only [hm, decide_eq_false_iff_not] <;> omega
  · rfl

/-- **Statement 1** ([ChenDengTeng2009], Section 7.1, p. 31): if `p* t.castSucc = 0`, then
`p* (Fin.last T.d) = 4 * b`. Requires `∀ i, 3 ≤ T.dims i` (sharp: at `dims j = 2`, the face
`q j = 1` admits a spurious panchromatic simplex at `p*_{d+1} = 0`). -/
theorem snakeEmbed_stmt1 (hdims3 : ∀ i : Fin T.d, 3 ≤ T.dims i)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q)
    (hx0 : pStar t.castSucc = 0) : pStar (Fin.last T.d) = 4 * b := by
  have hy_le : pStar (Fin.last T.d) ≤ 4 * b := snakeEmbed_stmt8 hP hcube
  by_contra hne
  have hy_lt : pStar (Fin.last T.d) < 4 * b := by omega
  have hnotW : ∀ q ∈ P, inSnake2D a b (q t.castSucc) (q (Fin.last T.d)) = false := fun q hq => by
    have hqx := (inUnitCube_iff _ _).mp (hcube q hq) t.castSucc
    have hqy := (inUnitCube_iff _ _).mp (hcube q hq) (Fin.last T.d)
    exact inSnake2D_false_of_x_le_one (by omega) (by omega)
  obtain ⟨q0, hq0, hcol0⟩ := hP.exists_color 0
  have hq0x := (inUnitCube_iff _ _).mp (hcube q0 hq0) t.castSucc
  have hq0y := (inUnitCube_iff _ _).mp (hcube q0 hq0) (Fin.last T.d)
  have hq0_bdy : ∃ i : Fin (T.d + 1), q0 i = 0 ∨ q0 i + 1 = snakeDims T.dims t a b i := by
    by_contra hnb
    simp only [snakeEmbed, hnotW q0 hq0, Bool.false_eq_true, ↓reduceIte, hnb] at hcol0
    have hqx1 : q0 t.castSucc = 1 :=
      by_contra fun hne1 => hnb ⟨t.castSucc, Or.inl (by omega)⟩
    have hqy_pos : 1 ≤ q0 (Fin.last T.d) :=
      by_contra fun h0 => hnb ⟨Fin.last T.d, Or.inl (by omega)⟩
    split_ifs at hcol0 with h8 h10
    · exact Fin.last_pos.ne' hcol0
    · exact Fin.last_pos.ne' hcol0
    · by_cases hm : q0 (Fin.last T.d) % 4 = 0
      · exact h8 ⟨hm, by omega, by omega, by omega, by omega⟩
      · exact h10 ⟨hm, by omega, by omega, hqx1⟩
  simp only [snakeEmbed, hnotW q0 hq0, Bool.false_eq_true, ↓reduceIte, hq0_bdy] at hcol0
  obtain ⟨l, hl0 | hltop⟩ := hq0_bdy
  · exact Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (castSucc_lt_hypergridBoundaryColor hl0))
      hcol0
  · have hl_ne_last : l ≠ Fin.last T.d := fun heq => by
      rw [heq, snakeDims_last] at hltop
      omega
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl_ne_last
    have hjt : j ≠ t := fun heq => by
      rw [heq, snakeDims_castSucc_self] at hltop
      omega
    rw [snakeDims_castSucc_of_ne _ hjt] at hltop
    have hj3 : 3 ≤ T.dims j := hdims3 j
    obtain ⟨ql, hql, hcoll⟩ := hP.exists_color j.castSucc.succ
    have hql_j : ql j.castSucc ≠ 0 := by
      have h1 := (inUnitCube_iff _ _).mp (hcube q0 hq0) j.castSucc
      have h2 := (inUnitCube_iff _ _).mp (hcube ql hql) j.castSucc
      omega
    simp only [snakeEmbed, hnotW ql hql, Bool.false_eq_true, ↓reduceIte] at hcoll
    split_ifs at hcoll with hb h8 h10
    · exact hypergridBoundaryColor_ne_succ hql_j hcoll
    · exact Fin.castSucc_ne_last j.succ hcoll.symm
    · exact Fin.castSucc_ne_last j.succ hcoll.symm
    · exact (Fin.succ_ne_zero j.castSucc) hcoll.symm

/-- **Statement 2** ([ChenDengTeng2009], Section 7.1, p. 31): if `a + 2 ≤ p* t.castSucc`, then
`p* (Fin.last T.d) = 0`. -/
theorem snakeEmbed_stmt2 {P : Finset (Fin (T.d + 1) → ℕ)}
    (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q)
    (hx : a + 2 ≤ pStar t.castSucc) : pStar (Fin.last T.d) = 0 := by
  obtain ⟨qL, hqL, hcol⟩ := hP.exists_color (Fin.last (T.d + 1))
  have hqx := (inUnitCube_iff _ _).mp (hcube qL hqL) t.castSucc
  have hqy := (inUnitCube_iff _ _).mp (hcube qL hqL) (Fin.last T.d)
  rcases snakeEmbed_color_eq_last_imp hcol with h0 | h8 | h10 <;> omega

/-- **Statement 4 (cube position)** ([ChenDengTeng2009], Section 7.1, p. 31): if
`p* (Fin.last T.d) = 4 * k + 1` or `4 * k + 2` with `k < b`, then `p* t.castSucc = 1`. -/
theorem snakeEmbed_stmt4_x (hdims3 : ∀ i : Fin T.d, 3 ≤ T.dims i)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q)
    (hylt : pStar (Fin.last T.d) < 4 * b)
    (hymod : pStar (Fin.last T.d) % 4 = 1 ∨ pStar (Fin.last T.d) % 4 = 2) :
    pStar t.castSucc = 1 := by
  have hx0 : pStar t.castSucc ≠ 0 := fun h0 => by
    have := snakeEmbed_stmt1 hdims3 hP hcube h0
    omega
  obtain ⟨qL, hqL, hcol⟩ := hP.exists_color (Fin.last (T.d + 1))
  have hqx := (inUnitCube_iff _ _).mp (hcube qL hqL) t.castSucc
  have hqy := (inUnitCube_iff _ _).mp (hcube qL hqL) (Fin.last T.d)
  rcases snakeEmbed_color_eq_last_imp hcol with h0 | h8 | h10 <;> omega

/-- Explicit pullback map for `L3(T, t, a, b)` given the last coordinate `yStar = p* (Fin.last d)`
of the enclosing unit hypercube `K_{p*}`, unifying Statements 1-7 of [ChenDengTeng2009]. -/
@[expose] def snakePullbackPoint {d : ℕ} (t : Fin d) (a b yStar : ℕ)
    (q : Fin (d + 1) → ℕ) : Fin d → ℕ :=
  let x := q t.castSucc
  let y := q (Fin.last d)
  let x' :=
    if yStar = 4 * b then x
    else if yStar % 4 = 1 ∨ yStar % 4 = 2 then 2
    else max 2 x
  let y' :=
    if yStar = 4 * b then 4 * b + 1
    else if yStar = 0 then 1
    else if yStar % 4 = 0 then yStar + 1
    else if yStar % 4 = 3 then yStar
    else y
  Function.update (Fin.init q) t (snakeCoord a b x' y')

@[scoped grind =]
theorem snakePullbackPoint_of_ne {d : ℕ} {t j : Fin d} (h : j ≠ t) (a b yStar : ℕ)
    (q : Fin (d + 1) → ℕ) : snakePullbackPoint t a b yStar q j = q j.castSucc := by
  simp [snakePullbackPoint, h, Fin.init]

/-- Express `snakePullbackPoint` as `snakeMap` at an updated point `q'`. -/
private theorem snakePullbackPoint_eq_snakeMap {d : ℕ} {t : Fin d} {a b yStar : ℕ}
    {q q' : Fin (d + 1) → ℕ}
    (hother : ∀ j : Fin d, j ≠ t → q' j.castSucc = q j.castSucc)
    (htcoord : snakeCoord a b (q' t.castSucc) (q' (Fin.last d)) =
      snakePullbackPoint t a b yStar q t) :
    snakePullbackPoint t a b yStar q = snakeMap t a b q' := by
  funext j
  by_cases hjt : j = t
  · rw [hjt, snakeMap_self, htcoord]
  · rw [snakePullbackPoint_of_ne hjt, snakeMap_of_ne hjt, hother j hjt]

/-- Stepping `q` from `x = 1` to `x = 2` inside `snakeEmbed` when `color q ≠ last` and
`1 ≤ y ≤ 4 * b - 1` with `y % 4 ≠ 0` preserves color. -/
private theorem snakeEmbed_step_x1_to_x2 (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hx1 : q t.castSucc = 1) (hy1 : 1 ≤ q (Fin.last T.d))
    (hyhi : q (Fin.last T.d) ≤ 4 * b - 1) (hymod : q (Fin.last T.d) % 4 ≠ 0)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (snakeEmbed T t a b).color (Function.update q t.castSucc 2) = (snakeEmbed T t a b).color q := by
  have hnotW := inSnake2D_false_of_x_le_one (a := a) (b := b) (x := q t.castSucc)
    (y := q (Fin.last T.d)) (by omega) (by omega)
  have hbdy : (snakeEmbed T t a b).OnBoundary q := by
    refine (ColoringTriple.onBoundary_iff _ _).mpr ⟨hq, ?_⟩
    by_contra hnb
    change ¬∃ i : Fin (T.d + 1), q i = 0 ∨ q i + 1 = snakeDims T.dims t a b i at hnb
    simp only [snakeEmbed, hnotW, Bool.false_eq_true, ↓reduceIte, hnb] at hneL
    split_ifs at hneL with h8 h10
    · exact hneL rfl
    · exact hneL rfl
    · exact h10 ⟨hymod, hy1, hyhi, hx1⟩
  have hbc := ColoringTriple.boundaryContinuity (snakeEmbed_isValid hT ht) hbdy
    (t := t.castSucc) (by omega)
    (by simpa [snakeEmbed_dims] using (by omega : q t.castSucc ≤ a + 3))
  simpa [hx1] using hbc.2

/-- A point on the horizontal line `y = 4 * k` (`1 ≤ k ≤ b`) with `x ≤ a + 1` and color `≠ last`
must lie on the boundary `∂(A^{d+1}_{r'})`. -/
private theorem snakeEmbed_onBoundary_of_y_mod4_zero {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hx : q t.castSucc ≤ a + 1) (hy1 : 4 ≤ q (Fin.last T.d))
    (hy2 : q (Fin.last T.d) ≤ 4 * b) (hymod : q (Fin.last T.d) % 4 = 0)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (snakeEmbed T t a b).OnBoundary q := by
  have hnotW : inSnake2D a b (q t.castSucc) (q (Fin.last T.d)) = false := by
    unfold inSnake2D
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp [hymod, show q t.castSucc ≠ a + 2 by omega]
  refine (ColoringTriple.onBoundary_iff _ _).mpr ⟨hq, ?_⟩
  by_contra hnb
  change ¬∃ i : Fin (T.d + 1), q i = 0 ∨ q i + 1 = snakeDims T.dims t a b i at hnb
  simp only [snakeEmbed, hnotW, Bool.false_eq_true, ↓reduceIte, hnb] at hneL
  have hqx_pos : 1 ≤ q t.castSucc := by
    by_contra h0
    exact hnb ⟨t.castSucc, Or.inl (by omega)⟩
  have h8 : q (Fin.last T.d) % 4 = 0 ∧ 4 ≤ q (Fin.last T.d) ∧ q (Fin.last T.d) ≤ 4 * b ∧
      1 ≤ q t.castSucc ∧ q t.castSucc ≤ a + 1 := ⟨hymod, hy1, hy2, hqx_pos, hx⟩
  simp [h8] at hneL

/-- On any interior horizontal snake row (`1 ≤ y ≤ 4 * b - 1`, `y % 4 ≠ 0`) where `max 2 x` lies
in `W`, clamping `x` via `max 2 x` preserves color whenever `color q ≠ last`. -/
private theorem snakeEmbed_color_max2 (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hx1 : 1 ≤ q t.castSucc) (hy1 : 1 ≤ q (Fin.last T.d))
    (hyhi : q (Fin.last T.d) ≤ 4 * b - 1) (hymod : q (Fin.last T.d) % 4 ≠ 0)
    (hWmax : inSnake2D a b (max 2 (q t.castSucc)) (q (Fin.last T.d)) = true)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakeMap t a b (Function.update q t.castSucc (max 2 (q t.castSucc))))).castSucc =
      (snakeEmbed T t a b).color q := by
  by_cases hx2 : 2 ≤ q t.castSucc
  · have hmax : max 2 (q t.castSucc) = q t.castSucc := Nat.max_eq_right hx2
    rw [hmax] at hWmax ⊢
    rw [Function.update_eq_self]
    simp [snakeEmbed, hWmax]
  · have hx1' : q t.castSucc = 1 := by omega
    have hmax : max 2 (q t.castSucc) = 2 := by omega
    rw [hmax] at hWmax ⊢
    rw [← snakeEmbed_step_x1_to_x2 hT ht hq hx1' hy1 hyhi hymod hneL]
    exact (snakeEmbed_color_of_inSnake2D (by
      simpa [Function.update_of_ne (Fin.castSucc_ne_last t).symm] using hWmax)).symm

/-- Updating the last coordinate of a grid point to a value `< 4 * b + 3` preserves `InGrid`. -/
private theorem snakeEmbed_inGrid_update_last {q : Fin (T.d + 1) → ℕ} {v : ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hv : v < 4 * b + 3) :
    (snakeEmbed T t a b).InGrid (Function.update q (Fin.last T.d) v) := by
  rw [ColoringTriple.inGrid_iff]
  change ∀ i : Fin (T.d + 1), Function.update q (Fin.last T.d) v i < snakeDims T.dims t a b i
  intro i
  by_cases hi : i = Fin.last T.d
  · rw [hi, Function.update_self, snakeDims_last]
    exact hv
  · rw [Function.update_of_ne hi]
    exact (ColoringTriple.inGrid_iff _ _).mp hq i

/-- Stepping `q` vertically up from `y = 4 * k` (`1 ≤ k ≤ b`) to `y + 1` preserves `InGrid` and
`color` whenever `q_x ≤ a + 2` and `color q ≠ last`. -/
private theorem snakeEmbed_step_y_up (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hx : q t.castSucc ≤ a + 2)
    (hy1 : 4 ≤ q (Fin.last T.d)) (hy2 : q (Fin.last T.d) ≤ 4 * b)
    (hymod : q (Fin.last T.d) % 4 = 0)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    let q' : Fin (T.d + 1) → ℕ := Function.update q (Fin.last T.d) (q (Fin.last T.d) + 1)
    (snakeEmbed T t a b).InGrid q' ∧
      (snakeEmbed T t a b).color q' = (snakeEmbed T t a b).color q := by
  intro q'
  set y := q (Fin.last T.d)
  by_cases hxa : q t.castSucc = a + 2
  · have hW0 : inSnake2D a b (q t.castSucc) y = true := by
      unfold inSnake2D
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [hymod, hxa]
    have hW1 : inSnake2D a b (q' t.castSucc) (q' (Fin.last T.d)) = true := by
      simp only [q', Function.update_of_ne (Fin.castSucc_ne_last t), Function.update_self, hxa]
      unfold inSnake2D
      rw [ite_eq_right (by omega)]
      by_cases hyb : y + 1 = 4 * b + 1
      · rw [ite_eq_left hyb]
        simp
      · rw [ite_eq_right hyb, ite_eq_left (by omega)]
        simp [show (q (Fin.last T.d) + 1) % 4 = 1 by omega]
    have hmap : snakeMap t a b q' = snakeMap t a b q := by
      funext j
      by_cases hjt : j = t
      · rw [hjt, snakeMap_self, snakeMap_self]
        simp only [q', Function.update_of_ne (Fin.castSucc_ne_last t), Function.update_self, hxa]
        have hturn := snakeCoord_turn_right_up (a := a) (b := b) (k := y / 4) (by omega)
        rw [show 4 * (y / 4) = y by omega] at hturn
        exact hturn.symm
      · simp [snakeMap_of_ne hjt, q']
    refine ⟨snakeEmbed_inGrid_update_last hq (by omega), ?_⟩
    rw [snakeEmbed_color_of_inSnake2D (p := q') hW1, snakeEmbed_color_of_inSnake2D hW0, hmap]
  · have hbdy := snakeEmbed_onBoundary_of_y_mod4_zero hq (by omega) hy1 hy2 hymod hneL
    have hbc := ColoringTriple.boundaryContinuity (snakeEmbed_isValid hT ht) hbdy
      (t := Fin.last T.d) (by omega)
      (by simpa [snakeEmbed_dims] using (by omega : q (Fin.last T.d) ≤ 4 * b + 1))
    exact ⟨((ColoringTriple.onBoundary_iff _ _).mp hbc.1).1, hbc.2⟩

/-- Stepping `q` vertically down from `y = 4 * k + 4` (`k < b`) to `4 * k + 3` preserves `InGrid`
and `color` whenever `q_x ≤ a + 2` and `color q ≠ last`. -/
private theorem snakeEmbed_step_y_down (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {yStar : ℕ} (hylt : yStar < 4 * b)
    (hymod : yStar % 4 = 3) {q : Fin (T.d + 1) → ℕ} (hq : (snakeEmbed T t a b).InGrid q)
    (hx : q t.castSucc ≤ a + 2) (hy1 : q (Fin.last T.d) = yStar + 1)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    let q' : Fin (T.d + 1) → ℕ := Function.update q (Fin.last T.d) yStar
    (snakeEmbed T t a b).InGrid q' ∧
      (snakeEmbed T t a b).color q' = (snakeEmbed T t a b).color q := by
  intro q'
  by_cases hxa : q t.castSucc = a + 2
  · have hW1 : inSnake2D a b (q t.castSucc) (q (Fin.last T.d)) = true := by
      unfold inSnake2D
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [show (q (Fin.last T.d)) % 4 = 0 by omega, hxa]
    have hW0 : inSnake2D a b (q' t.castSucc) (q' (Fin.last T.d)) = true := by
      simp only [q', Function.update_of_ne (Fin.castSucc_ne_last t), Function.update_self, hxa]
      unfold inSnake2D
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [hymod]
    have hmap : snakeMap t a b q' = snakeMap t a b q := by
      funext j
      by_cases hjt : j = t
      · rw [hjt, snakeMap_self, snakeMap_self]
        simp only [q', Function.update_of_ne (Fin.castSucc_ne_last t), Function.update_self, hxa,
          hy1]
        have hturn := snakeCoord_turn_right_down (a := a) (b := b) (k := yStar / 4)
        rw [show 4 * (yStar / 4) + 4 = yStar + 1 by omega,
          show 4 * (yStar / 4) + 3 = yStar by omega] at hturn
        exact hturn.symm
      · simp [snakeMap_of_ne hjt, q']
    refine ⟨snakeEmbed_inGrid_update_last hq (by omega), ?_⟩
    rw [snakeEmbed_color_of_inSnake2D (p := q') hW0, snakeEmbed_color_of_inSnake2D hW1, hmap]
  · have hbdy := snakeEmbed_onBoundary_of_y_mod4_zero hq (by omega) (by omega) (by omega)
      (by omega) hneL
    have hbc := boundaryContinuity_sub_one (snakeEmbed_isValid hT ht) hbdy hy1
      (by omega) (by simpa [snakeEmbed_dims] using (by omega : yStar ≤ 4 * b))
    exact ⟨((ColoringTriple.onBoundary_iff _ _).mp hbc.1).1, hbc.2⟩

/-- **Statement 3** ([ChenDengTeng2009], Section 7.1, p. 31): pullback color preservation when
`yStar = 4 * b` (covering both Statement 1 and Statement 3). -/
theorem snakeEmbed_stmt3 (hT : T.IsValid) (hb : 1 ≤ b)
    (ht : T.dims t = a * (2 * b + 1) + 5) {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hqx : q t.castSucc ≤ a + 2)
    (hqy : q (Fin.last T.d) = 4 * b ∨ q (Fin.last T.d) = 4 * b + 1)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakePullbackPoint t a b (4 * b) q)).castSucc = (snakeEmbed T t a b).color q := by
  set q1 : Fin (T.d + 1) → ℕ := Function.update q (Fin.last T.d) (4 * b + 1)
  have hstep : (snakeEmbed T t a b).color q1 = (snakeEmbed T t a b).color q := by
    rcases hqy with hy0 | hy1
    · have hs := snakeEmbed_step_y_up hT ht hq hqx (by omega) (by omega) (by omega) hneL
      simpa [q1, hy0] using hs.2
    · exact congrArg (snakeEmbed T t a b).color (by simp [q1, ← hy1])
  have hW : inSnake2D a b (q1 t.castSucc) (q1 (Fin.last T.d)) = true := by
    simp only [q1, Function.update_of_ne (Fin.castSucc_ne_last t), Function.update_self]
    unfold inSnake2D
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    simp [hqx]
  have hpb := snakePullbackPoint_eq_snakeMap (t := t) (a := a) (b := b) (yStar := 4 * b)
    (q := q) (q' := q1) (fun j _ => Function.update_of_ne (Fin.castSucc_ne_last j) _ _)
    (by simp [snakePullbackPoint, q1, Fin.castSucc_ne_last])
  rw [hpb, ← hstep, snakeEmbed_color_of_inSnake2D hW]

/-- **Statement 7** ([ChenDengTeng2009], Section 7.1, p. 32): pullback color preservation when
`yStar = 0` (covering both Statement 2 and Statement 7). -/
theorem snakeEmbed_stmt7 (hT : T.IsValid) (hb : 1 ≤ b)
    (ht : T.dims t = a * (2 * b + 1) + 5) {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hqx1 : 1 ≤ q t.castSucc)
    (hqy : q (Fin.last T.d) = 0 ∨ q (Fin.last T.d) = 1)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakePullbackPoint t a b 0 q)).castSucc = (snakeEmbed T t a b).color q := by
  have hqx2 : q t.castSucc ≤ a + 4 := by
    have hlt := (ColoringTriple.inGrid_iff _ _).mp hq t.castSucc
    simp only [snakeEmbed_dims, snakeDims_castSucc_self] at hlt
    omega
  have hy1 : q (Fin.last T.d) = 1 := by
    rcases hqy with hy0 | hy1
    · exfalso
      have hbdy := (ColoringTriple.onBoundary_iff _ _).mpr ⟨hq, Fin.last T.d, Or.inl hy0⟩
      rw [((ColoringTriple.isValid_iff _).mp (snakeEmbed_isValid hT ht)).2 q hbdy] at hneL
      simp [hypergridBoundaryColor, hy0] at hneL
    · exact hy1
  have hW : inSnake2D a b (max 2 (q t.castSucc)) (q (Fin.last T.d)) = true := by
    unfold inSnake2D
    rw [ite_eq_left hy1]
    simp only [decide_eq_true_eq]
    omega
  have hpb := snakePullbackPoint_eq_snakeMap (t := t) (a := a) (b := b) (yStar := 0) (q := q)
    (q' := Function.update q t.castSucc (max 2 (q t.castSucc)))
    (fun j hjt => Function.update_of_ne (Fin.castSucc_inj.ne.mpr hjt) _ _)
    (by
      simp [snakePullbackPoint, show (0 : ℕ) ≠ 4 * b by omega, hy1,
        (Fin.castSucc_ne_last t).symm])
  rw [hpb]
  exact snakeEmbed_color_max2 hT ht hq hqx1 (by omega) (by omega) (by omega) hW hneL

/-- Shared pullback tail for Statements 5 and 6 (`y' % 4 = 1` or `y' % 4 = 3`). -/
private theorem snakeEmbed_stmt56_tail (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {yStar y' : ℕ} {q q' : Fin (T.d + 1) → ℕ}
    (hq' : (snakeEmbed T t a b).InGrid q')
    (hcol : (snakeEmbed T t a b).color q' = (snakeEmbed T t a b).color q)
    (hqx1 : 1 ≤ q t.castSucc) (hqx2 : q t.castSucc ≤ a + 2)
    (hq'_cast : ∀ j : Fin T.d, q' j.castSucc = q j.castSucc)
    (hq'_last : q' (Fin.last T.d) = y') (hy'2 : 2 ≤ y') (hy'le : y' ≤ 4 * b - 1)
    (hy'mod : y' % 4 = 1 ∨ y' % 4 = 3)
    (hpb_t : snakePullbackPoint t a b yStar q t = snakeCoord a b (max 2 (q t.castSucc)) y')
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakePullbackPoint t a b yStar q)).castSucc = (snakeEmbed T t a b).color q := by
  have hW : inSnake2D a b (max 2 (q' t.castSucc)) (q' (Fin.last T.d)) = true := by
    rw [hq'_cast t, hq'_last]
    unfold inSnake2D
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rcases hy'mod with hm | hm <;> simp only [hm, decide_eq_true_eq] <;> omega
  have hpb := snakePullbackPoint_eq_snakeMap (t := t) (a := a) (b := b) (yStar := yStar) (q := q)
    (q' := Function.update q' t.castSucc (max 2 (q' t.castSucc)))
    (fun j hjt => by rw [Function.update_of_ne (Fin.castSucc_inj.ne.mpr hjt), hq'_cast j])
    (by
      rw [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last t).symm,
        hq'_cast t, hq'_last, hpb_t])
  rw [hpb, ← hcol]
  exact snakeEmbed_color_max2 hT ht hq' (hq'_cast t ▸ hqx1)
    (by omega) (by omega) (by omega) hW (hcol.symm ▸ hneL)

/-- **Statement 5** ([ChenDengTeng2009], Section 7.1, p. 31): pullback color preservation when
`0 < yStar < 4 * b` and `yStar % 4 = 0`. -/
theorem snakeEmbed_stmt5 (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {yStar : ℕ} (hypos : 0 < yStar) (hylt : yStar < 4 * b)
    (hymod : yStar % 4 = 0) {q : Fin (T.d + 1) → ℕ} (hq : (snakeEmbed T t a b).InGrid q)
    (hqx1 : 1 ≤ q t.castSucc) (hqx2 : q t.castSucc ≤ a + 2)
    (hqy : q (Fin.last T.d) = yStar ∨ q (Fin.last T.d) = yStar + 1)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakePullbackPoint t a b yStar q)).castSucc = (snakeEmbed T t a b).color q := by
  set q1 := Function.update q (Fin.last T.d) (yStar + 1)
  have hq1 : (snakeEmbed T t a b).InGrid q1 ∧
      (snakeEmbed T t a b).color q1 = (snakeEmbed T t a b).color q := by
    rcases hqy with hy0 | hy1
    · have hs := snakeEmbed_step_y_up hT ht hq hqx2 (by omega) (by omega) (by omega) hneL
      rw [hy0] at hs
      exact hs
    · have heq : q1 = q := by simp [q1, ← hy1]
      exact ⟨heq ▸ hq, congrArg _ heq⟩
  exact snakeEmbed_stmt56_tail hT ht hq1.1 hq1.2 hqx1 hqx2
    (fun j => Function.update_of_ne (Fin.castSucc_ne_last j) _ _) (Function.update_self _ _ _)
    (by omega) (by omega) (Or.inl (by omega))
    (by simp [snakePullbackPoint, show yStar ≠ 4 * b by omega, show yStar ≠ 0 by omega, hymod]) hneL

/-- **Statement 6** ([ChenDengTeng2009], Section 7.1, p. 32): pullback color preservation when
`yStar < 4 * b` and `yStar % 4 = 3`. -/
theorem snakeEmbed_stmt6 (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {yStar : ℕ} (hylt : yStar < 4 * b)
    (hymod : yStar % 4 = 3) {q : Fin (T.d + 1) → ℕ} (hq : (snakeEmbed T t a b).InGrid q)
    (hqx1 : 1 ≤ q t.castSucc) (hqx2 : q t.castSucc ≤ a + 2)
    (hqy : q (Fin.last T.d) = yStar ∨ q (Fin.last T.d) = yStar + 1)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakePullbackPoint t a b yStar q)).castSucc = (snakeEmbed T t a b).color q := by
  set q0 := Function.update q (Fin.last T.d) yStar
  have hq0 : (snakeEmbed T t a b).InGrid q0 ∧
      (snakeEmbed T t a b).color q0 = (snakeEmbed T t a b).color q := by
    rcases hqy with hy0 | hy1
    · have heq : q0 = q := by simp [q0, ← hy0]
      exact ⟨heq ▸ hq, congrArg _ heq⟩
    · exact snakeEmbed_step_y_down hT ht hylt hymod hq hqx2 hy1 hneL
  exact snakeEmbed_stmt56_tail hT ht hq0.1 hq0.2 hqx1 hqx2
    (fun j => Function.update_of_ne (Fin.castSucc_ne_last j) _ _) (Function.update_self _ _ _)
    (by omega) (by omega) (Or.inr hymod)
    (by simp [snakePullbackPoint, show yStar ≠ 4 * b by omega, show yStar ≠ 0 by omega, hymod]) hneL

/-- **Statement 4 (pullback color)** ([ChenDengTeng2009], Section 7.1, p. 31): pullback color
preservation when `yStar < 4 * b` and `yStar % 4 = 1 ∨ yStar % 4 = 2`. -/
theorem snakeEmbed_stmt4 (hT : T.IsValid)
    (ht : T.dims t = a * (2 * b + 1) + 5) {yStar : ℕ} (hylt : yStar < 4 * b)
    (hymod : yStar % 4 = 1 ∨ yStar % 4 = 2) {q : Fin (T.d + 1) → ℕ}
    (hq : (snakeEmbed T t a b).InGrid q) (hqx : q t.castSucc = 1 ∨ q t.castSucc = 2)
    (hqy : q (Fin.last T.d) = yStar ∨ q (Fin.last T.d) = yStar + 1)
    (hneL : (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1)) :
    (T.color (snakePullbackPoint t a b yStar q)).castSucc = (snakeEmbed T t a b).color q := by
  have hmax2 : max 2 (q t.castSucc) = 2 := by omega
  have hW : inSnake2D a b (max 2 (q t.castSucc)) (q (Fin.last T.d)) = true := by
    rw [hmax2]
    unfold inSnake2D
    split_ifs with h1 h2 h3
    · simp
    · omega
    · rcases (by omega : q (Fin.last T.d) % 4 = 1 ∨ q (Fin.last T.d) % 4 = 2 ∨
        q (Fin.last T.d) % 4 = 3) with h | h | h <;> simp [h]
    · omega
  have hpb := snakePullbackPoint_eq_snakeMap (t := t) (a := a) (b := b) (yStar := yStar) (q := q)
    (q' := Function.update q t.castSucc (max 2 (q t.castSucc)))
    (fun j hjt => Function.update_of_ne (Fin.castSucc_inj.ne.mpr hjt) _ _)
    (by
      simp [snakePullbackPoint, show yStar ≠ 4 * b by omega, show yStar ≠ 0 by omega,
        show yStar % 4 ≠ 3 by omega, show yStar % 4 ≠ 0 by omega, hymod, hmax2,
        (Fin.castSucc_ne_last t).symm])
  rw [hpb]
  exact snakeEmbed_color_max2 hT ht hq (by omega) (by omega) (by omega) (by omega) hW hneL

/-- Coordinate `t` of `snakePullbackPoint` stays strictly below `a * (2 * b + 1) + 5` and varies
by at most `1` across `K_{p*}`. -/
private theorem snakePullbackPoint_t_bounds {d : ℕ} {t : Fin d} {a b yStar : ℕ}
    (hb : 1 ≤ b) {pStar q₁ q₂ : Fin (d + 1) → ℕ}
    (h1 : InUnitCube pStar q₁) (h2 : InUnitCube pStar q₂) (hpY : pStar (Fin.last d) = yStar)
    (hreg : (yStar = 4 * b ∧ pStar t.castSucc ≤ a + 1) ∨
      (yStar = 0 ∧ 1 ≤ pStar t.castSucc ∧ pStar t.castSucc ≤ a + 3) ∨
      (0 < yStar ∧ yStar < 4 * b ∧ (yStar % 4 = 0 ∨ yStar % 4 = 3) ∧
        1 ≤ pStar t.castSucc ∧ pStar t.castSucc ≤ a + 1) ∨
      (yStar < 4 * b ∧ (yStar % 4 = 1 ∨ yStar % 4 = 2) ∧ pStar t.castSucc = 1)) :
    snakePullbackPoint t a b yStar q₁ t < a * (2 * b + 1) + 5 ∧
      snakePullbackPoint t a b yStar q₁ t ≤ snakePullbackPoint t a b yStar q₂ t + 1 := by
  have hx1 := (inUnitCube_iff _ _).mp h1 t.castSucc
  have hx2 := (inUnitCube_iff _ _).mp h2 t.castSucc
  have hy1 := (inUnitCube_iff _ _).mp h1 (Fin.last d)
  have hy2 := (inUnitCube_iff _ _).mp h2 (Fin.last d)
  rcases hreg with ⟨rfl, hxle⟩ | ⟨rfl, hlo, hhi⟩ | ⟨hypos, hylt, hm03, hlo, hhi⟩ |
    ⟨hylt, hm, hxeq⟩
  · have hq1le : q₁ t.castSucc ≤ a + 2 := by omega
    simp only [snakePullbackPoint, ↓reduceIte, Function.update_self, snakeCoord,
      ite_eq_right (show 4 * b + 1 ≠ 1 by omega)]
    exact ⟨by nlinarith, by omega⟩
  · have hq1le : max 2 (q₁ t.castSucc) ≤ a + 4 := by omega
    have hdiff : max 2 (q₁ t.castSucc) ≤ max 2 (q₂ t.castSucc) + 1 := by omega
    have hnm : ¬((0 : ℕ) % 4 = 1 ∨ (0 : ℕ) % 4 = 2) := by omega
    simp only [snakePullbackPoint, ite_eq_right (show (0 : ℕ) ≠ 4 * b by omega),
      ite_eq_right hnm, ↓reduceIte, Function.update_self, snakeCoord]
    exact ⟨by nlinarith, by omega⟩
  · have hq1le : max 2 (q₁ t.castSucc) ≤ a + 2 := by omega
    have hq2le : max 2 (q₂ t.castSucc) ≤ a + 2 := by omega
    have hnm : ¬(yStar % 4 = 1 ∨ yStar % 4 = 2) := by omega
    have hpb (q : Fin (d + 1) → ℕ) :
        snakePullbackPoint t a b yStar q t =
          if yStar % 4 = 0 then snakeCoord a b (max 2 (q t.castSucc)) (yStar + 1)
          else snakeCoord a b (max 2 (q t.castSucc)) yStar := by
      simp only [snakePullbackPoint, Function.update_self]
      rw [ite_eq_right (by omega), ite_eq_right hnm, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      rcases hm03 with hm0 | hm3
      · rw [ite_eq_left hm0, ite_eq_left hm0]
      · rw [ite_eq_right (by omega), ite_eq_left hm3, ite_eq_right (by omega)]
    rw [hpb q₁, hpb q₂]
    rcases hm03 with hm0 | hm3
    · simp only [hm0, ↓reduceIte, snakeCoord, ite_eq_right (show yStar + 1 ≠ 1 by omega),
        ite_eq_right (show yStar + 1 ≠ 4 * b + 1 by omega), show (yStar + 1) % 4 = 1 by omega]
      have hsub : b - 1 - (yStar + 1) / 4 + 2 ≤ b := by omega
      exact ⟨by nlinarith, by omega⟩
    · simp only [hm3, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, snakeCoord,
        ite_eq_right (show yStar ≠ 1 by omega), ite_eq_right (show yStar ≠ 4 * b + 1 by omega)]
      have hsub : b - 1 - yStar / 4 + 1 ≤ b := by omega
      have hle1 : (2 * (b - 1 - yStar / 4) + 2) * a + 4 - max 2 (q₁ t.castSucc) ≤
          (2 * (b - 1 - yStar / 4) + 2) * a + 2 := by omega
      have hbig : max 2 (q₂ t.castSucc) ≤ (2 * (b - 1 - yStar / 4) + 2) * a + 4 := by nlinarith
      exact ⟨by nlinarith, by omega⟩
  · simp only [snakePullbackPoint, ite_eq_right (show yStar ≠ 4 * b by omega),
      ite_eq_right (show yStar ≠ 0 by omega), ite_eq_right (show yStar % 4 ≠ 0 by omega),
      ite_eq_right (show yStar % 4 ≠ 3 by omega), hm, ↓reduceIte, Function.update_self]
    rw [snakeCoord_turn_left (k := yStar / 4) (by omega) (by omega),
      snakeCoord_turn_left (k := yStar / 4) (by omega) (by omega)]
    have hsub : b - 1 - yStar / 4 + 1 ≤ b := by omega
    exact ⟨by nlinarith, by omega⟩

/-- Classification of the enclosing unit hypercube `K_{p*}` into one of the four regimes of
Statements 1-8. -/
private theorem snakeEmbed_classify_cube (hT : T.IsValid) (hdims3 : ∀ i : Fin T.d, 3 ≤ T.dims i)
    (hb : 1 ≤ b) (ht : T.dims t = a * (2 * b + 1) + 5)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q) :
    let yStar := pStar (Fin.last T.d)
    (yStar = 4 * b ∧ pStar t.castSucc ≤ a + 1) ∨
      (yStar = 0 ∧ 1 ≤ pStar t.castSucc ∧ pStar t.castSucc ≤ a + 3) ∨
      (0 < yStar ∧ yStar < 4 * b ∧ (yStar % 4 = 0 ∨ yStar % 4 = 3) ∧
        1 ≤ pStar t.castSucc ∧ pStar t.castSucc ≤ a + 1) ∨
      (yStar < 4 * b ∧ (yStar % 4 = 1 ∨ yStar % 4 = 2) ∧ pStar t.castSucc = 1) := by
  set yStar := pStar (Fin.last T.d)
  have hyle : yStar ≤ 4 * b := snakeEmbed_stmt8 hP hcube
  have hxle : pStar t.castSucc ≤ a + 3 := snakeEmbed_x_le hT ht hP hcube
  have hx_pos : yStar < 4 * b → 1 ≤ pStar t.castSucc := fun hlt => by
    by_contra h
    have := snakeEmbed_stmt1 hdims3 hP hcube (by omega)
    omega
  have hx_top : yStar ≠ 0 → pStar t.castSucc ≤ a + 1 := fun hne =>
    by_contra fun h => hne (snakeEmbed_stmt2 hP hcube (by omega))
  by_cases hy4b : yStar = 4 * b
  · exact Or.inl ⟨hy4b, hx_top (by omega)⟩
  · by_cases hy0 : yStar = 0
    · exact Or.inr (Or.inl ⟨hy0, hx_pos (by omega), hxle⟩)
    · have hx1 := hx_pos (by omega)
      have hx2 := hx_top hy0
      rcases (by omega : yStar % 4 = 0 ∨ yStar % 4 = 1 ∨ yStar % 4 = 2 ∨ yStar % 4 = 3) with
        hm | hm | hm | hm
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl hm, hx1, hx2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl hm,
          snakeEmbed_stmt4_x hdims3 hP hcube (by omega) (Or.inl hm)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr hm,
          snakeEmbed_stmt4_x hdims3 hP hcube (by omega) (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr hm, hx1, hx2⟩))

/-- Unified pointwise specification of `snakePullbackPoint` on any unit hypercube `K_{p*}`
enclosing a panchromatic simplex `P` of `snakeEmbed T t a b`. -/
theorem snakeEmbed_pullbackPoint_spec (hT : T.IsValid) (hdims3 : ∀ i : Fin T.d, 3 ≤ T.dims i)
    (hb : 1 ≤ b) (ht : T.dims t = a * (2 * b + 1) + 5)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P)
    {pStar : Fin (T.d + 1) → ℕ} (hcube : ∀ q ∈ P, InUnitCube pStar q) :
    let yStar := pStar (Fin.last T.d)
    (∀ q ∈ P, (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1) →
      T.InGrid (snakePullbackPoint t a b yStar q)) ∧
      (∀ q ∈ P, (snakeEmbed T t a b).color q ≠ Fin.last (T.d + 1) →
        (T.color (snakePullbackPoint t a b yStar q)).castSucc = (snakeEmbed T t a b).color q) ∧
      (∀ q₁ ∈ P, (snakeEmbed T t a b).color q₁ ≠ Fin.last (T.d + 1) →
        ∀ q₂ ∈ P, (snakeEmbed T t a b).color q₂ ≠ Fin.last (T.d + 1) →
        ∀ i : Fin T.d, snakePullbackPoint t a b yStar q₁ i ≤
          snakePullbackPoint t a b yStar q₂ i + 1) := by
  have hreg := snakeEmbed_classify_cube hT hdims3 hb ht hP hcube
  obtain ⟨hacc, -, -⟩ := (ColoringTriple.isPanchromaticSimplex_iff _ _).mp hP
  have hgridP : ∀ q ∈ P, (snakeEmbed T t a b).InGrid q := fun q hq =>
    (ColoringTriple.inGrid_iff _ _).mpr (((accommodated_iff _ _).mp hacc).1 q hq)
  refine ⟨fun q hq _ => (ColoringTriple.inGrid_iff T _).mpr fun i => ?_, fun q hq hneL => ?_,
    fun q₁ h₁ _ q₂ h₂ _ i => ?_⟩
  · by_cases hit : i = t
    · rw [hit, ht]
      exact (snakePullbackPoint_t_bounds hb (hcube q hq) (hcube q hq) rfl hreg).1
    · rw [snakePullbackPoint_of_ne hit]
      have := (ColoringTriple.inGrid_iff _ _).mp (hgridP q hq) i.castSucc
      rwa [snakeEmbed_dims, snakeDims_castSucc_of_ne _ hit] at this
  · have hqx := (inUnitCube_iff _ _).mp (hcube q hq) t.castSucc
    have hqy := (inUnitCube_iff _ _).mp (hcube q hq) (Fin.last T.d)
    rcases hreg with ⟨hy4b, hxle'⟩ | ⟨hy0, hx1, hx2⟩ | ⟨hypos, hylt, hm0 | hm3, hx1, hx2⟩ |
      ⟨hylt, hm, hx1⟩
    · rw [hy4b]
      exact snakeEmbed_stmt3 hT hb ht (hgridP q hq) (by omega) (by omega) hneL
    · rw [hy0]
      exact snakeEmbed_stmt7 hT hb ht (hgridP q hq) (by omega) (by omega) hneL
    · exact snakeEmbed_stmt5 hT ht hypos hylt hm0 (hgridP q hq) (by omega) (by omega)
        (by omega) hneL
    · exact snakeEmbed_stmt6 hT ht hylt hm3 (hgridP q hq) (by omega) (by omega)
        (by omega) hneL
    · exact snakeEmbed_stmt4 hT ht hylt hm (hgridP q hq) (by omega) (by omega) hneL
  · by_cases hit : i = t
    · rw [hit]
      exact (snakePullbackPoint_t_bounds hb (hcube q₁ h₁) (hcube q₂ h₂) rfl hreg).2
    · rw [snakePullbackPoint_of_ne hit, snakePullbackPoint_of_ne hit]
      have ha₁ := (inUnitCube_iff _ _).mp (hcube q₁ h₁) i.castSucc
      have ha₂ := (inUnitCube_iff _ _).mp (hcube q₂ h₂) i.castSucc
      omega

/-- **CDT Lemma 7.3 (Part B, `Finset` form):** given a panchromatic simplex `P` of
`snakeEmbed T t a b` (with `∀ i, 3 ≤ T.dims i`, `1 ≤ b`, and `T.dims t = a * (2 * b + 1) + 5`),
applying `snakePullbackPoint` with `yStar = minCorner P _ last` to all vertices of color `≠ d + 1`
yields a panchromatic simplex of `T`. -/
theorem snakeEmbed_pullback (hT : T.IsValid) (hdims3 : ∀ i : Fin T.d, 3 ≤ T.dims i)
    (hb : 1 ≤ b) (ht : T.dims t = a * (2 * b + 1) + 5)
    {P : Finset (Fin (T.d + 1) → ℕ)} (hP : (snakeEmbed T t a b).IsPanchromaticSimplex P) :
    T.IsPanchromaticSimplex
      ((P.filter fun q => ((snakeEmbed T t a b).color q).val ≠ T.d + 1).image
        (snakePullbackPoint t a b (minCorner P hP.nonempty (Fin.last T.d)))) := by
  obtain ⟨hacc, hcard, hinj⟩ := (ColoringTriple.isPanchromaticSimplex_iff _ _).mp hP
  change P.card = T.d + 2 at hcard
  obtain ⟨-, hcube⟩ := inUnitCube_minCorner hP.nonempty hacc
  obtain ⟨hgrid, hcol, hadj⟩ := snakeEmbed_pullbackPoint_spec hT hdims3 hb ht hP hcube
  exact isPanchromaticSimplex_of_lift_pullback (c' := (snakeEmbed T t a b).color) hcard hinj
    (hP.exists_color (Fin.last (T.d + 1))) _ hgrid hcol hadj

/-- **CDT Lemma 7.3 (Part B, color-indexed form):** applying `snakePullbackPoint` with `yStar`
equal to the minimum last coordinate pulls any color-indexed panchromatic simplex of
`snakeEmbed T t a b` back to `T`. -/
theorem snakeEmbed_pullback_indexed (hT : T.IsValid) (hdims3 : ∀ i : Fin T.d, 3 ≤ T.dims i)
    (hb : 1 ≤ b) (ht : T.dims t = a * (2 * b + 1) + 5)
    {q : Fin (T.d + 2) → Fin (T.d + 1) → ℕ} (hq : (snakeEmbed T t a b).IsIndexedSimplex q)
    {yStar : ℕ} (hyStar : (∀ c : Fin (T.d + 2), yStar ≤ q c (Fin.last T.d)) ∧
      ∃ c : Fin (T.d + 2), q c (Fin.last T.d) = yStar) :
    T.IsIndexedSimplex (fun c => snakePullbackPoint t a b yStar (q c.castSucc)) := by
  have hP := hq.to_isPanchromaticSimplex
  have hne : (Finset.univ.image q).Nonempty := ⟨q 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  obtain ⟨hacc, -, -⟩ := (ColoringTriple.isPanchromaticSimplex_iff _ _).mp hP
  obtain ⟨-, hcube⟩ := inUnitCube_minCorner hne hacc
  have hyEq : minCorner (Finset.univ.image q) hne (Fin.last T.d) = yStar := by
    apply le_antisymm
    · obtain ⟨c₀, hc₀⟩ := hyStar.2
      rw [← hc₀]
      exact minCorner_le hne (Finset.mem_image_of_mem _ (Finset.mem_univ c₀)) (Fin.last T.d)
    · obtain ⟨q₀, hq₀, hmin⟩ := exists_eq_minCorner hne (Fin.last T.d)
      obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hq₀
      rw [← hmin]
      exact hyStar.1 c₀
  obtain ⟨hgrid, hcol, hadj⟩ := snakeEmbed_pullbackPoint_spec hT hdims3 hb ht hP hcube
  rw [hyEq] at hgrid hcol hadj
  have hmem (c : Fin (T.d + 1)) : q c.castSucc ∈ Finset.univ.image q :=
    Finset.mem_image_of_mem _ (Finset.mem_univ c.castSucc)
  have hneL (c : Fin (T.d + 1)) :
      (snakeEmbed T t a b).color (q c.castSucc) ≠ Fin.last (T.d + 1) := by
    rw [hq.2.1 c.castSucc]
    exact Fin.castSucc_ne_last c
  refine ⟨fun c => hgrid _ (hmem c) (hneL c), fun c => ?_,
    fun c₁ c₂ i => hadj _ (hmem c₁) (hneL c₁) _ (hmem c₂) (hneL c₂) i⟩
  have h := hcol _ (hmem c) (hneL c)
  rw [hq.2.1 c.castSucc] at h
  exact Fin.castSucc_injective _ h

end SnakeEmbed

/-! ### Inline boundary and continuity witnesses for `b = 1` -/

section Witnesses

private example : inSnake2D 1 1 0 5 = true ∧ snakeCoord 1 1 0 5 = 0 := by decide
private example : inSnake2D 1 1 5 1 = true ∧ snakeCoord 1 1 5 1 = 7 := by decide
private example : snakeCoord 1 1 3 4 = snakeCoord 1 1 3 5 ∧
    snakeCoord 1 1 3 4 = snakeCoord 1 1 3 3 := by decide
private example : snakeCoord 1 1 2 3 = snakeCoord 1 1 2 2 ∧
    snakeCoord 1 1 2 2 = snakeCoord 1 1 2 1 := by decide

private abbrev witness1DTriple : ColoringTriple where
  d := 1
  dims := ![8]
  color := fun p => if p 0 = 0 then 1 else 0

private example : (snakeEmbed witness1DTriple 0 1 1).color ![1, 4] = 2 := by decide
private example : (snakeEmbed witness1DTriple 0 1 1).color ![4, 4] = 0 := by decide
private example : (snakeEmbed witness1DTriple 0 1 1).color ![0, 5] = 1 := by decide

end Witnesses

end Cslib.Complexity.Brouwer
