/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Crossing
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OrthogonalLineGraph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.NormNum

/-!
# The number of distinct patterns in a subcube partition

Give a row weight equal to the number of inputs that it covers. Read each fixed bit as its
sign and each free bit as zero. The signed coordinate columns, together with the constant
column, are orthogonal. For each crossing edge take the product of the two endpoint
columns and remove its components along them. These residuals depend only on the retained
pattern. Disjoint edges have orthogonal residuals, so we can color them with different
colors using the dimension left over after accounting for the original columns.

## Main results

* `IsPartition.sum_prod_sign_eq_zero` proves cancellation for every nonempty square-free
  product of columns.
* `IsPartition.rank_le` bounds the number of retained coordinates plus the size of any
  matching on them, plus one, by the number of distinct patterns.
* `IsPartition.card_le_pow_of_support_card_le` bounds the number of cells in terms of their
  maximum codimension, and `IsPartition.clog_le_of_support_card_le` bounds that maximum from
  below.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} {P : Finset (PartialAssignment ι)}

section Cancellation

variable [Fintype ι]

/-- Sum a product of one-bit factors on the cube by splitting it into the partition cells. -/
private theorem sum_prod_cells (h : IsPartition P) (f : ι → Bool → ℝ) :
    (∑ ρ ∈ P, ∏ i, ∑ b : Bool, if ∀ v, ρ i = some v → b = v then f i b else 0) =
      ∏ i, ∑ b, f i b := by
  classical
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨ρ, ⟨hρ, ha⟩, hu⟩ := h x
  rw [sum_eq_single_of_mem ρ hρ]
  · exact prod_congr rfl fun i _ => ite_eq_left (ha i)
  · intro τ hτ hne
    have hbad : ¬τ.Agrees x := fun ht => hne (hu τ ⟨hτ, ht⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Every nonempty product of distinct signed coordinates has weighted sum zero over a
partition. Free coordinates contribute zero and a row is counted once per input it covers. -/
public theorem IsPartition.sum_prod_sign_eq_zero (h : IsPartition P) {s : Finset ι}
    (hs : s.Nonempty) :
    ∑ ρ ∈ P, (2 : ℝ) ^ ρ.free.card * ∏ i ∈ s, ((ρ i).map signVal).getD 0 = 0 := by
  classical
  let f (i : ι) (b : Bool) : ℝ := if i ∈ s then signVal b else 1
  have bit (ρ : PartialAssignment ι) (i : ι) :
      (∑ b : Bool, if ∀ v, ρ i = some v → b = v then f i b else 0) =
        (if i ∈ ρ.free then 2 else 1) * (if i ∈ s then ((ρ i).map signVal).getD 0 else 1) := by
    by_cases hi : i ∈ s <;> rcases hρ : ρ i with _ | (_ | _) <;>
      simp [f, hi, hρ, one_add_one_eq_two]
  have he := sum_prod_cells h f
  simp only [bit, prod_mul_distrib, prod_ite_mem_eq, prod_const] at he
  rw [he]
  obtain ⟨i, hi⟩ := hs
  exact prod_eq_zero (mem_univ i) (by simp [f, hi])

end Cancellation

section Orthogonality

variable {α β : Type*} (μ : (α → ℝ) →ₗ[ℝ] ℝ) (X Y : α → ℝ)

/-- Remove the two endpoint components of a product of orthogonal columns. -/
private noncomputable def residual : α → ℝ :=
  X * Y - ((μ (X * Y * X) / μ (X * X)) • X + (μ (X * Y * Y) / μ (Y * Y)) • Y)

private theorem residual_comm : residual μ X Y = residual μ Y X := by
  rw [residual, residual, mul_comm X Y, add_comm]

private theorem residual_mul_left (hxy : μ (X * Y) = 0) (hx : μ (X * X) ≠ 0) :
    μ (residual μ X Y * X) = 0 := by
  simp [residual, sub_mul, add_mul, mul_comm Y X, hxy, div_mul_cancel₀ _ hx]

/-- If the product were in the plane of the two columns with a nonzero coefficient on
`X`, then `X` would vanish wherever `Y` vanishes. In that case `X * Y * Y = X`, forcing
the coefficient on `Y` to vanish. -/
private theorem residual_ne_zero (hx : μ X = 0) (hy : ∀ z, Y z ≠ 0 → Y z * Y z = 1)
    (hxy : ∀ a : ℝ, X * Y ≠ a • X) (hyx : ∀ b : ℝ, X * Y ≠ b • Y) :
    residual μ X Y ≠ 0 := by
  intro heq
  let a := μ (X * Y * X) / μ (X * X)
  let b := μ (X * Y * Y) / μ (Y * Y)
  have he : X * Y = a • X + b • Y := sub_eq_zero.mp heq
  have ha : a ≠ 0 := fun h => hyx b (by simpa [h] using he)
  have hxyy : X * Y * Y = X := by
    funext z
    by_cases hz : Y z = 0
    · have h : X z = 0 := by simpa [hz, ha] using (congrFun he z).symm
      simp [hz, h]
    · simp [mul_assoc, hy z hz]
  have hb : b = 0 := by simp [b, hxyy, hx]
  exact hxy a (by simpa [hb] using he)

variable {μ} {C : β → α → ℝ}
  (hm : ∀ s : Finset β, s.Nonempty → μ (∏ i ∈ s, C i) = 0)

include hm in
private theorem pair_zero {i j : β} (hij : i ≠ j) : μ (C i * C j) = 0 := by
  classical
  simpa only [prod_pair hij] using hm {i, j} (by simp)

include hm in
private theorem residual_mul_prod {i j : β} (hij : i ≠ j) (s : Finset β)
    (hi : i ∉ s) (hj : j ∉ s) :
    μ (residual μ (C i) (C j) * ∏ k ∈ s, C k) = 0 := by
  classical
  have h (k : β) (hk : k ∉ s) : μ (C k * ∏ v ∈ s, C v) = 0 := by
    simpa only [prod_insert hk] using hm (insert k s) (insert_nonempty _ _)
  have hi' : i ∉ insert j s := by simp [hij, hi]
  have h' := hm (insert i (insert j s)) (insert_nonempty _ _)
  rw [prod_insert hi', prod_insert hj, ← mul_assoc] at h'
  simp [residual, sub_mul, add_mul, h', h i hi, h j hj]

include hm in
private theorem residual_mul_column (hn : ∀ i, μ (C i * C i) ≠ 0) {i j : β}
    (hij : i ≠ j) (k : β) : μ (residual μ (C i) (C j) * C k) = 0 := by
  rcases eq_or_ne k i with rfl | hi
  · exact residual_mul_left _ _ _ (pair_zero hm hij) (hn _)
  rcases eq_or_ne k j with rfl | hj
  · rw [residual_comm]
    exact residual_mul_left _ _ _ (pair_zero hm hij.symm) (hn _)
  simpa using residual_mul_prod hm hij {k} (by simp [hi.symm]) (by simp [hj.symm])

end Orthogonality

/-- The constant and the coordinate columns reserve orthogonal directions.
The residuals of products on disjoint edges are orthogonal to each other. -/
private theorem colorable_of_moments {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (μ : (α → ℝ) →ₗ[ℝ] ℝ) (C : β → α → ℝ) (G : SimpleGraph β)
    (hn : ∀ X, X ≠ 0 → μ (X * X) ≠ 0)
    (hm : ∀ s : Finset β, s.Nonempty → μ (∏ i ∈ s, C i) = 0)
    (hc : ∀ i, C i ≠ 0)
    (hr : ∀ i j, G.Adj i j → residual μ (C i) (C j) ≠ 0) :
    ∃ n, G.lineGraphᶜ.Colorable n ∧ 1 + Fintype.card β + n ≤ Fintype.card α := by
  classical
  let R i j := residual μ (C i) (C j)
  let w : Option β → α → ℝ := fun p => p.elim 1 C
  have hz (i : β) : μ (C i) = 0 := by simpa using hm {i} (singleton_nonempty _)
  have wn (i) : w i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some i => exact hc i
  have wo (i j) (ne : i ≠ j) : μ (w i * w j) = 0 := by
    cases i <;> cases j
    · contradiction
    · simpa [w] using hz _
    · simpa [w] using hz _
    · exact pair_zero hm (by simpa using ne)
  have res (i j) (hij : i ≠ j) (k) : μ (R i j * C k) = 0 :=
    residual_mul_column hm (fun u => hn _ (hc u)) hij k
  let B := (LinearMap.mul ℝ (α → ℝ)).compr₂ μ
  have hres (i j) (e : G.Adj i j) (t) : B (R i j) (w t) = 0 := by
    cases t with
    | none =>
      change μ (R i j * 1) = 0
      simpa [R] using residual_mul_prod hm e.ne ∅ (by simp) (by simp)
    | some k => exact res i j e.ne k
  have hfar (i j) (e : G.Adj i j) (k l) (f : G.Adj k l)
      (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) : B (R i j) (R k l) = 0 := by
    have he : μ (R i j * (C k * C l)) = 0 := by
      rw [← prod_pair f.ne]
      exact residual_mul_prod hm e.ne _ (by simp [ik, il]) (by simp [jk, jl])
    change μ (R i j * residual μ (C k) (C l)) = 0
    simp [residual, mul_sub, mul_add, he, res i j e.ne]
  have hw : LinearIndependent ℝ w :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := B) (LinearMap.isOrthoᵢ_def.mpr wo)
      (fun i => hn _ (wn i))
  let edge (e : G.edgeSet) := Sym2.lift ⟨R, fun _ _ => residual_comm ..⟩ e.val
  have bound : ∃ n, G.lineGraphᶜ.Colorable n ∧
      Nat.card (Option β) + n ≤ Module.finrank ℝ (α → ℝ) := by
    refine Cslib.ForMathlib.SimpleGraph.exists_colorable_compl_lineGraph_of_orthogonal
      G B hn w hw edge ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, e⟩
      exact hr i j e
    · rintro ⟨⟨i, j⟩, e⟩
      exact hres i j e
    · rintro ⟨⟨i, j⟩, e⟩ ⟨⟨k, l⟩, f⟩ ⟨ne, dis⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists] at dis
      have hd (x : β) (hx : x = i ∨ x = j) (hy : x = k ∨ x = l) : False :=
        dis ⟨ne, x, Sym2.mem_iff.mpr hx, Sym2.mem_iff.mpr hy⟩
      exact hfar i j e k l f (fun h => hd i (.inl rfl) (.inl h))
        (fun h => hd i (.inl rfl) (.inr h)) (fun h => hd j (.inr rfl) (.inl h))
        (fun h => hd j (.inr rfl) (.inr h))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.add_comm (Fintype.card β) 1,
    Module.finrank_pi] using bound

section Patterns

/-- No two different rows coalesce when all coordinates are retained. -/
@[simp] public theorem patterns_card_univ (P : Finset (PartialAssignment ι)) :
    (patterns P Set.univ).card = P.card := by
  classical
  rw [patterns, card_image_of_injective]
  intro ρ τ he
  funext i
  exact congrFun he ⟨i, Set.mem_univ i⟩

variable {U : Set ι}

open Classical in
/-- The pattern in the projection corresponding to a given row. -/
private noncomputable def patternOf (U : Set ι) (ρ : P) : patterns P U :=
  ⟨fun i => ρ.val i, mem_image_of_mem _ ρ.property⟩

private theorem patternOf_surjective (U : Set ι) :
    Function.Surjective (patternOf U (P := P)) := by
  classical
  intro p
  obtain ⟨ρ, hρ, he⟩ := mem_image.mp p.property
  exact ⟨⟨ρ, hρ⟩, Subtype.ext he⟩

/-- Read a projected coordinate by its sign, with a zero for a free coordinate. -/
@[expose] public noncomputable def column (P : Finset (PartialAssignment ι)) (i : U)
    (p : patterns P U) : ℝ :=
  ((p.val i).map signVal).getD 0

private theorem sign_injective :
    Function.Injective (fun o : Option Bool => (o.map signVal).getD 0) := by
  rintro (_ | (_ | _)) (_ | (_ | _)) <;> norm_num

private theorem column_mul_ne_smul {i j : U} (hij : (crossingGraph P).Adj i j)
    (a : ℝ) : column P i * column P j ≠ a • column P i := by
  intro he
  have fixed (ρ : PartialAssignment ι) (hρ : ρ ∈ P) (hi : ρ i ≠ none) :
      column P j (patternOf U ⟨ρ, hρ⟩) = a := by
    let p := patternOf U (P := P) ⟨ρ, hρ⟩
    have hv : column P i p ≠ 0 := sign_injective.ne hi
    apply mul_left_cancel₀ hv
    exact (congrFun he p).trans (mul_comm a _)
  obtain ⟨_, ⟨ρ, hρ, hi, hj⟩, hn, _⟩ := hij
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hj
  apply hn
  refine ⟨b, fun τ hτ ht => ?_⟩
  rw [← hb]
  exact sign_injective ((fixed τ hτ ht).trans (fixed ρ hρ hi).symm)

variable [Fintype ι]

/-- Sum a function on patterns, counting each row according to its volume. -/
public noncomputable def mass (P : Finset (PartialAssignment ι)) (U : Set ι) :
    (patterns P U → ℝ) →ₗ[ℝ] ℝ :=
  ∑ ρ : P, (2 : ℝ) ^ ρ.val.free.card • LinearMap.proj (patternOf U ρ)

/-- Evaluate `mass` as the volume-weighted sum over rows of the partition. -/
public theorem mass_apply (f : patterns P U → ℝ) :
    mass P U f = ∑ ρ : P, (2 : ℝ) ^ ρ.val.free.card *
      f ⟨fun i => ρ.val i,
        @mem_image_of_mem _ _ (Classical.decEq _) P (fun τ (i : U) => τ i) ρ.val ρ.property⟩ := by
  simp only [mass, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, patternOf]

/-- The weighted sum of squares of a nonzero function on patterns is nonzero. -/
public theorem mass_mul_self_ne_zero (f : patterns P U → ℝ) (hf : f ≠ 0) :
    mass P U (f * f) ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hf
  obtain ⟨ρ, hp'⟩ := patternOf_surjective U p
  simp only [mass, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Pi.mul_apply]
  apply ne_of_gt
  refine sum_pos' (fun _ _ => mul_nonneg (pow_nonneg zero_le_two _) (mul_self_nonneg _))
    ⟨ρ, mem_univ _, mul_pos (pow_pos zero_lt_two _) ?_⟩
  rw [hp']
  exact mul_self_pos.mpr hp

/-- A nonempty product of distinct projected columns has weighted sum zero. -/
public theorem mass_prod_column (h : IsPartition P) (s : Finset U) (hs : s.Nonempty) :
    mass P U (∏ i ∈ s, column P i) = 0 := by
  classical
  have hs' : (s.map (Function.Embedding.subtype (· ∈ U))).Nonempty := hs.map
  have he := h.sum_prod_sign_eq_zero hs'
  rw [← sum_attach P] at he
  simp only [mass, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Finset.prod_apply]
  simp only [prod_map] at he
  exact he

end Patterns

/-- Disjoint crossings on retained coordinates admit distinct colors. The number of
colors, plus one for the constant column and one per retained coordinate, is at most
the number of distinct patterns of the tight partition on those coordinates. -/
private theorem IsPartition.exists_crossing_coloring [Finite ι] (h : IsPartition P) (ht : Tight P)
    (U : Set ι) :
    ∃ n, ((crossingGraph P).induce U).lineGraphᶜ.Colorable n ∧
      1 + U.ncard + n ≤ (patterns P U).card := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨ρ, ⟨hρ, _⟩, _⟩ := h (fun _ => false)
  have : Nonempty (patterns P U) := ⟨patternOf U ⟨ρ, hρ⟩⟩
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_coe]
  refine colorable_of_moments (mass P U) (column P) ((crossingGraph P).induce U)
    mass_mul_self_ne_zero (mass_prod_column h) ?_ ?_
  · intro i hi
    obtain ⟨τ, hτ, hfix⟩ := ht i
    exact sign_injective.ne hfix (congrFun hi (patternOf U ⟨τ, hτ⟩))
  · intro i j ha
    have e : (crossingGraph P).Adj i j := ha
    refine residual_ne_zero _ _ _ ?_ ?_ (column_mul_ne_smul e) ?_
    · simpa using mass_prod_column h {i} (singleton_nonempty _)
    · intro p hp
      cases hv : p.val j <;> simp [column, hv, signVal_mul_self] at hp ⊢
    · rw [mul_comm]
      exact column_mul_ne_smul e.symm

/-- Retaining a set `U` of coordinates of a tight partition leaves at least one pattern for
the constant column, one per retained coordinate and one per edge of any matching on `U`
in the crossing graph. -/
public theorem IsPartition.rank_le [Finite ι] (h : IsPartition P) (ht : Tight P)
    (U : Set ι) (M : (crossingGraph P).Subgraph) (hm : M.IsMatching)
    (hU : M.verts ⊆ U) : 1 + U.ncard + M.edgeSet.ncard ≤ (patterns P U).card := by
  obtain ⟨n, hcol, hbound⟩ := h.exists_crossing_coloring ht U
  have endpoints (e : M.edgeSet) : ∃ i j : U, M.Adj i j ∧ s(i.val, j.val) = e.val := by
    rcases e with ⟨⟨i, j⟩, he⟩
    have hij : M.Adj i j := he
    exact ⟨⟨i, hU hij.fst_mem⟩, ⟨j, hU hij.snd_mem⟩, hij, rfl⟩
  choose u v huv he using endpoints
  let edge (e : M.edgeSet) : ((crossingGraph P).induce U).edgeSet :=
    ⟨s(u e, v e), (huv e).adj_sub⟩
  have mem (e : M.edgeSet) (i : U) (hi : i ∈ (edge e).val) : i.val ∈ e.val := by
    rw [← he e]
    simpa [edge, Sym2.mem_iff, Subtype.ext_iff] using hi
  apply le_trans _ hbound
  refine Nat.add_le_add_left (hcol.card_le_of_pairwise_adj edge ?_) _
  intro e f hef
  have disjoint (i : U) (hi : i ∈ (edge e).val) (hj : i ∈ (edge f).val) : False := by
    obtain ⟨a, ha⟩ := mem e i hi
    obtain ⟨b, hb⟩ := mem f i hj
    have adj {k : ι} {g : M.edgeSet} (hk : s(i.val, k) = g.val) : M.Adj i k := by
      rw [← SimpleGraph.Subgraph.mem_edgeSet, hk]
      exact g.property
    have hab := hm.eq_of_adj_left (adj ha.symm) (adj hb.symm)
    subst b
    exact hef (Subtype.ext (ha.trans hb.symm))
  refine ⟨?_, ?_⟩
  · intro h
    apply disjoint (u e) (by simp [edge])
    rw [← h]
    simp [edge]
  · intro ha
    obtain ⟨_, i, hi, hj⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ha
    exact disjoint i hi hj

section Width

variable [Fintype ι] {w : ℕ}

/-- If every cell fixes at most `w` coordinates, the partition has at most `2 ^ w` cells. -/
public theorem IsPartition.card_le_pow_of_support_card_le (h : IsPartition P)
    (hw : ∀ ρ ∈ P, ρ.support.card ≤ w) : P.card ≤ 2 ^ w := by
  classical
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (Fintype.card ι))
  calc
    _ = ∑ _ρ ∈ P, 2 ^ Fintype.card ι := by simp
    _ ≤ ∑ ρ ∈ P, 2 ^ w * 2 ^ ρ.free.card := by
      refine sum_le_sum fun ρ hρ => ?_
      have he := card_add_card_compl ρ.support
      rw [PartialAssignment.compl_support] at he
      rw [← pow_add, ← he]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hw ρ hρ) _)
    _ = _ := by rw [← mul_sum, h.volume]

/-- A tight partition in `n` coordinates has a cell fixing at least `⌈log₂(n + 1)⌉`
coordinates, giving an upper bound on its minimum cell dimension. -/
public theorem IsPartition.clog_le_of_support_card_le (h : IsPartition P) (ht : Tight P)
    (hw : ∀ ρ ∈ P, ρ.support.card ≤ w) : Nat.clog 2 (Fintype.card ι + 1) ≤ w := by
  classical
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  obtain ⟨n, _, hp⟩ := h.exists_crossing_coloring ht Set.univ
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Nat.add_comm 1, patterns_card_univ] at hp
  exact (Nat.le_add_right _ n).trans (hp.trans (h.card_le_pow_of_support_card_le hw))

end Width

end Cslib.BitString.SubcubePartition
