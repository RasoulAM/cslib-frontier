/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.GabberGalil
public import CslibFrontier.Foundations.Combinatorics.Expander.Loops
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Locally invertible rotation maps and parity-walk operator contraction

A `D`-regular rotation map `G : RotationMap V D` is *locally invertible* with respect to an
involution `φ : D → D` [Ta-Shma, Section 2.2, Definition 9, pp. 10-11][TaShma2017] if the return
label of every dart depends only on its outgoing label: `(G.rot (v, i)).2 = φ i` for all `v` and
`i`, so `G.rot (v, i) = (G.neighbor v i, φ i)`. On any nonempty vertex set, `(G.rot (v, i)).2 = φ i`
automatically forces `φ` to be an involution (`HasLocalInversion.of_snd_rot`) and determines `φ`
uniquely (`HasLocalInversion.unique`).

Every label `i : D` of a locally invertible graph induces a vertex permutation
`h.stepPerm i : Equiv.Perm V` sending `v ↦ G.neighbor v i` with inverse `h.stepPerm (φ i)`, so the
walk operator averages over permutations (`walk_eq_expect_stepPerm`). Local invertibility holds for
every permutation multigraph `ofPerms σ` (in particular `gabberGalil m`), every involution graph
`ofInvolutive`, and is preserved under graph powers `G.pow r` via `powLocalInv φ k j = φ (k j.rev)`,
vertex reindexing (`reindex`), and edge relabelling (`relabel`). In particular,
`(gabberGalil m).pow r` is locally invertible with exact power-of-2 degree `2 ^ (3 * r)` and
spectral expansion at most `(23 / 24) ^ r`.

This module also defines the `L^2(V)` walk operator `walkOp G` and signed diagonal operator
`diagSign χ` on `EuclideanSpace ℝ V` for `|χ v| ≤ 1`, and proves the ordinary parity-walk
contraction bounds of [Ta-Shma, Section 3, Theorem 15(4)-(5), pp. 15-16][TaShma2017] together with
the Rozenman-Wigderson one-step bias bound:

* `norm_walk_diagSign_walk_le`: `‖walkOp G * diagSign χ * walkOp G‖ ≤ |𝔼 v, χ v| + 2 * λ(G)`.
* `norm_diagSign_walk_sq_le`: `‖(diagSign χ * walkOp G) ^ 2‖ ≤ |𝔼 v, χ v| + 2 * λ(G)`.
* `norm_diagSign_walk_pow_le`:
  `‖(diagSign χ * walkOp G) ^ t‖ ≤ (|𝔼 v, χ v| + 2 * λ(G)) ^ (t / 2)`.
* `abs_expect_diagSign_walk_diagSign_le`: `|𝔼 v, χ v * G.walk χ v| ≤ (𝔼 v, χ v) ^ 2 + λ(G)`.

## Main definitions

* `Cslib.RotationMap.HasLocalInversion`: predicate stating that `φ` is an involutive local edge
  inversion for `G`.
* `Cslib.RotationMap.LocallyInvertibleGraph`: a rotation map bundled with its local inversion.
* `Cslib.RotationMap.HasLocalInversion.stepPerm`: the vertex permutation induced by label `i`.
* `Cslib.RotationMap.powLocalInv`: local edge-label inversion `k ↦ fun j ↦ φ (k j.rev)` on
  `G.pow r`.
* `Cslib.RotationMap.walkOp`: the walk operator of `G` as a continuous linear map on
  `EuclideanSpace ℝ V`.
* `Cslib.RotationMap.diagSign`: pointwise multiplication by `χ : V → ℝ` as a continuous linear map
  on `EuclideanSpace ℝ V`.

## Main results

* `Cslib.RotationMap.HasLocalInversion.ofPerms`, `Cslib.RotationMap.hasLocalInversion_gabberGalil`,
  `Cslib.RotationMap.HasLocalInversion.pow`,
  `Cslib.RotationMap.hasLocalInversion_gabberGalil_pow`,
  `Cslib.RotationMap.spectralExpansion_gabberGalil_pow_le`,
  `Cslib.RotationMap.HasLocalInversion.reindex`, `Cslib.RotationMap.HasLocalInversion.relabel`,
  `Cslib.RotationMap.HasLocalInversion.ofInvolutive`: instances and closure properties.
* `Cslib.RotationMap.norm_walk_diagSign_walk_le`, `Cslib.RotationMap.norm_diagSign_walk_sq_le`,
  `Cslib.RotationMap.norm_diagSign_walk_pow_le`,
  `Cslib.RotationMap.abs_expect_diagSign_walk_diagSign_le`: two-step, multi-step, and one-step
  parity-walk spectral contraction bounds.

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 2.2 (Definition 9, pp. 10-11) and Section 3 (Theorem 15, pp. 15-16).
* [A. Ben-Aroya, A. Ta-Shma, *A Combinatorial Construction of Almost-Ramanujan Graphs Using the
  Zig-Zag Product*][BenAroyaTaShma2011].
* Builds on `CslibFrontier.Foundations.Combinatorics.Expander.{Basic,Loops,Power}` (Bolton Bailey,
  Samuel Schlesinger) and `CslibFrontier.Foundations.Combinatorics.Expander.GabberGalil`
  (Edward Lockhart, Samuel Schlesinger).
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators RealInnerProductSpace

section LocalInversion

variable {V W D E K : Type*}

/-- A rotation map `G` is *locally invertible* with respect to `φ : D → D`
[Ta-Shma, Section 2.2, Definition 9, pp. 10-11][TaShma2017] when `φ` is an involution on the label
type `D` and the return label of every dart `(v, i)` equals `φ i`, independent of `v`. -/
def HasLocalInversion (G : RotationMap V D) (φ : D → D) : Prop :=
  Function.Involutive φ ∧ ∀ v i, (G.rot (v, i)).2 = φ i

/-- Unfolding characterization of `HasLocalInversion`. -/
theorem hasLocalInversion_iff (G : RotationMap V D) (φ : D → D) :
    G.HasLocalInversion φ ↔ Function.Involutive φ ∧ ∀ v i, (G.rot (v, i)).2 = φ i :=
  Iff.rfl

/-- On a nonempty vertex set, `(G.rot (v, i)).2 = φ i` automatically forces `φ` to be involutive,
so it suffices for `G.HasLocalInversion φ`. -/
theorem HasLocalInversion.of_snd_rot [Nonempty V] {G : RotationMap V D} {φ : D → D}
    (h : ∀ v i, (G.rot (v, i)).2 = φ i) : G.HasLocalInversion φ := by
  refine ⟨fun i => ?_, h⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have hrot : G.rot (v, i) = (G.neighbor v i, φ i) := Prod.ext rfl (h v i)
  have h2 := congrArg Prod.snd (G.rot_rot (v, i))
  rw [hrot, h] at h2
  exact h2

namespace HasLocalInversion

variable {G : RotationMap V D} {φ φ₁ φ₂ : D → D}

/-- The local inversion map `φ` is an involution. -/
theorem involutive (h : G.HasLocalInversion φ) : Function.Involutive φ :=
  h.1

/-- Applying the local inversion twice returns the original label. -/
theorem apply_apply (h : G.HasLocalInversion φ) (i : D) : φ (φ i) = i :=
  h.1 i

/-- The return label of the dart `(v, i)` is `φ i`. -/
theorem snd_rot (h : G.HasLocalInversion φ) (v : V) (i : D) : (G.rot (v, i)).2 = φ i :=
  h.2 v i

/-- The rotation map of a locally invertible graph acts as `(v, i) ↦ (G.neighbor v i, φ i)`. -/
theorem rot_eq (h : G.HasLocalInversion φ) (v : V) (i : D) :
    G.rot (v, i) = (G.neighbor v i, φ i) :=
  Prod.ext rfl (h.2 v i)

/-- Following edge `i` from `v` and then edge `φ i` returns to `v`. -/
theorem neighbor_neighbor (h : G.HasLocalInversion φ) (v : V) (i : D) :
    G.neighbor (G.neighbor v i) (φ i) = v := by
  have := G.neighbor_neighbor_rot v i
  rwa [h.snd_rot v i] at this

/-- On a nonempty vertex set, the local inversion of a rotation map is unique. -/
theorem unique [Nonempty V] (h₁ : G.HasLocalInversion φ₁) (h₂ : G.HasLocalInversion φ₂) :
    φ₁ = φ₂ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  funext i
  rw [← h₁.snd_rot v i, h₂.snd_rot v i]

/-- The vertex permutation `v ↦ G.neighbor v i` induced by edge label `i` in a locally invertible
graph, with inverse `v ↦ G.neighbor v (φ i)`. -/
def stepPerm (h : G.HasLocalInversion φ) (i : D) : Equiv.Perm V where
  toFun v := G.neighbor v i
  invFun v := G.neighbor v (φ i)
  left_inv v := h.neighbor_neighbor v i
  right_inv v := by
    simpa only [h.apply_apply i] using h.neighbor_neighbor v (φ i)

/-- Applying `h.stepPerm i` moves `v` to its `i`-th neighbor. -/
@[simp, scoped grind =]
theorem stepPerm_apply (h : G.HasLocalInversion φ) (i : D) (v : V) :
    h.stepPerm i v = G.neighbor v i := by
  rfl

/-- The inverse of `h.stepPerm i` is `h.stepPerm (φ i)`. -/
@[simp, scoped grind =]
theorem stepPerm_symm (h : G.HasLocalInversion φ) (i : D) :
    (h.stepPerm i).symm = h.stepPerm (φ i) := by
  ext v
  rfl

/-- Averaging along any fixed edge label `i` of a locally invertible graph preserves the uniform
expectation over `V`. -/
theorem expect_comp_neighbor [Fintype V] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (h : G.HasLocalInversion φ) (i : D) (f : V → M) :
    𝔼 v, f (G.neighbor v i) = 𝔼 v, f v :=
  Fintype.expect_equiv (h.stepPerm i) (fun v => f (G.neighbor v i)) f fun _ => rfl

/-- The walk operator of a locally invertible graph averages `f` over the permutations
`h.stepPerm i`. -/
theorem walk_eq_expect_stepPerm [Fintype D] (h : G.HasLocalInversion φ) (f : V → ℝ) (v : V) :
    G.walk f v = 𝔼 i, f (h.stepPerm i v) := by
  rfl

/-- Every permutation multigraph `ofPerms σ` is locally invertible with local inversion
`Prod.map id (!·)`, which swaps forward and backward labels `(k, b) ↦ (k, !b)`. -/
theorem ofPerms (σ : K → Equiv.Perm V) :
    (RotationMap.ofPerms σ).HasLocalInversion (Prod.map id (!·)) := by
  refine ⟨fun ⟨k, b⟩ => by simp [Prod.map], fun v p => ?_⟩
  rcases p with ⟨k, _ | _⟩ <;> rfl

/-- Vertex reindexing preserves local invertibility with the same local inversion `φ`. -/
theorem reindex (h : G.HasLocalInversion φ) (e : V ≃ W) :
    (G.reindex e).HasLocalInversion φ :=
  ⟨h.1, fun w i => by
    rw [rot_reindex]
    exact h.2 (e.symm w) i⟩

/-- Relabelling edges along `e : D ≃ E` conjugates the local inversion `φ` to `e ∘ φ ∘ e.symm`. -/
theorem relabel (h : G.HasLocalInversion φ) (e : D ≃ E) :
    (G.relabel e).HasLocalInversion (e ∘ φ ∘ e.symm) :=
  ⟨fun j => by
      simp only [Function.comp_apply, e.symm_apply_apply, h.apply_apply, e.apply_symm_apply],
    fun v j => by simp only [rot_relabel, Prod.map_snd, Function.comp_apply, h.snd_rot]⟩

/-- The `1`-regular multigraph of an involution is locally invertible with `φ = id`. -/
theorem ofInvolutive (f : V → V) (hf : Function.Involutive f) :
    (RotationMap.ofInvolutive f hf).HasLocalInversion id :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

end HasLocalInversion

/-- A `D`-regular rotation map on `V` bundled with its local edge-label inversion
[Ta-Shma, Section 2.2, Definition 9, pp. 10-11][TaShma2017]. -/
@[ext]
structure LocallyInvertibleGraph (V D : Type*) where
  /-- The underlying `D`-regular rotation map on `V`. -/
  graph : RotationMap V D
  /-- The local edge-label inversion involution on `D`. -/
  localInv : D → D
  /-- Proof that `localInv` is a local inversion for `graph`. -/
  hasLocalInversion : graph.HasLocalInversion localInv

namespace LocallyInvertibleGraph

variable (L : LocallyInvertibleGraph V D)

/-- Applying `L.localInv` twice returns the original label. -/
@[simp, scoped grind =]
theorem localInv_localInv (i : D) : L.localInv (L.localInv i) = i :=
  L.hasLocalInversion.apply_apply i

/-- The return label of dart `(v, i)` in `L.graph` is `L.localInv i`. -/
@[simp, scoped grind =]
theorem snd_rot (v : V) (i : D) : (L.graph.rot (v, i)).2 = L.localInv i :=
  L.hasLocalInversion.snd_rot v i

/-- Following label `i` and then `L.localInv i` in `L.graph` returns to `v`. -/
@[simp, scoped grind =]
theorem neighbor_neighbor (v : V) (i : D) :
    L.graph.neighbor (L.graph.neighbor v i) (L.localInv i) = v :=
  L.hasLocalInversion.neighbor_neighbor v i

end LocallyInvertibleGraph

/-- The local edge-label inversion on walk tuples `Fin r → D` of the `r`-th graph power `G.pow r`:
reverses the tuple and applies `φ` to each step label. -/
@[expose]
def powLocalInv (φ : D → D) {r : ℕ} (k : Fin r → D) : Fin r → D :=
  fun j => φ (k j.rev)

/-- Evaluation formula for `powLocalInv`. -/
@[simp, scoped grind =]
theorem powLocalInv_apply (φ : D → D) {r : ℕ} (k : Fin r → D) (j : Fin r) :
    powLocalInv φ k j = φ (k j.rev) := by
  rfl

/-- `powLocalInv φ` is an involution whenever `φ` is an involution. -/
theorem powLocalInv_involutive {φ : D → D} (hφ : Function.Involutive φ) (r : ℕ) :
    Function.Involutive (powLocalInv φ (r := r)) := by
  intro k
  funext j
  simp only [powLocalInv_apply, Fin.rev_rev, hφ (k j)]

/-- Powers of a locally invertible rotation map are locally invertible via `powLocalInv φ`. -/
theorem HasLocalInversion.pow {G : RotationMap V D} {φ : D → D}
    (h : G.HasLocalInversion φ) (r : ℕ) :
    (G.pow r).HasLocalInversion (powLocalInv φ) := by
  refine ⟨powLocalInv_involutive h.involutive r, ?_⟩
  induction r with
  | zero =>
    intro v k
    funext j
    exact j.elim0
  | succ r ih =>
    intro v k
    funext j
    rw [rot_pow_succ]
    refine j.lastCases ?_ fun i => ?_
    · simp only [Fin.snoc_last, powLocalInv_apply, Fin.rev_last, h.snd_rot]
    · simp only [Fin.snoc_castSucc, powLocalInv_apply, Fin.rev_castSucc]
      rw [ih (G.rot (v, k 0)).1 (Fin.tail k)]
      rfl

/-- The `8`-regular unit-shear Gabber-Galil expander is locally invertible via
`Prod.map id (!·)`. -/
theorem hasLocalInversion_gabberGalil (m : ℕ) :
    (gabberGalil m).HasLocalInversion (Prod.map id (!·)) :=
  HasLocalInversion.ofPerms (gabberGalilMove m)

/-- The `r`-th power of the unit-shear Gabber-Galil expander is locally invertible via
`powLocalInv (Prod.map id (!·))`. -/
theorem hasLocalInversion_gabberGalil_pow (m r : ℕ) :
    ((gabberGalil m).pow r).HasLocalInversion (powLocalInv (Prod.map id (!·))) :=
  (hasLocalInversion_gabberGalil m).pow r

/-- The edge-label set of `(gabberGalil m).pow r` has exact power-of-2 cardinality
`8 ^ r = 2 ^ (3 * r)`. -/
theorem card_labels_gabberGalil_pow (r : ℕ) :
    Fintype.card (Fin r → Fin 4 × Bool) = 2 ^ (3 * r) := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool, pow_mul]
  norm_num

/-- The `r`-th power of `gabberGalil m` (`m ≥ 1`) has spectral expansion at most `(23 / 24) ^ r`. -/
theorem spectralExpansion_gabberGalil_pow_le (m r : ℕ) [NeZero m] :
    ((gabberGalil m).pow r).spectralExpansion ≤ (23 / 24 : ℝ) ^ r :=
  (spectralExpansion_pow_le _ r).trans <|
    pow_le_pow_left₀ (spectralExpansion_nonneg _) (spectralExpansion_gabberGalil_le m) r

end LocalInversion

section Operators

variable {V D : Type*} [Fintype V]

/-- The Euclidean inner product on `EuclideanSpace ℝ V` equals `|V|` times the uniform expectation
of the pointwise product. -/
theorem card_mul_expect_mul_ofLp (x y : EuclideanSpace ℝ V) :
    (Fintype.card V : ℝ) * 𝔼 v, x.ofLp v * y.ofLp v = ⟪x, y⟫ := by
  rw [Fintype.card_mul_expect, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The walk operator of `G` as a continuous linear operator on `EuclideanSpace ℝ V`. -/
noncomputable def walkOp [Fintype D] (G : RotationMap V D) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  LinearMap.toContinuousLinearMap (G.walk.withLpMap 2)

/-- Evaluating `walkOp G x` at `v` applies `G.walk` to `x.ofLp`. -/
@[simp, scoped grind =]
theorem walkOp_apply_ofLp [Fintype D] (G : RotationMap V D) (x : EuclideanSpace ℝ V) (v : V) :
    (walkOp G x).ofLp v = G.walk x.ofLp v := by
  rfl

/-- For positive degree, `walkOp G` fixes constant vectors. -/
@[simp]
theorem walkOp_const [Fintype D] [Nonempty D] (G : RotationMap V D) (c : ℝ) :
    walkOp G (WithLp.toLp 2 fun _ : V => c) = WithLp.toLp 2 fun _ : V => c := by
  ext v
  simp only [walkOp_apply_ofLp, G.walk_const c]

/-- `walkOp G` is self-adjoint on `EuclideanSpace ℝ V`. -/
theorem inner_walkOp_left [Fintype D] (G : RotationMap V D) (x y : EuclideanSpace ℝ V) :
    ⟪walkOp G x, y⟫ = ⟪x, walkOp G y⟫ := by
  simp only [← card_mul_expect_mul_ofLp, walkOp_apply_ofLp, G.expect_mul_walk_comm]

/-- `walkOp G` does not increase Euclidean norm. -/
theorem norm_walkOp_apply_le [Fintype D] (G : RotationMap V D) (x : EuclideanSpace ℝ V) :
    ‖walkOp G x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← WithLp.toLp_ofLp 2 (walkOp G x), ← WithLp.toLp_ofLp 2 x, ← card_mul_expect_sq,
    ← card_mul_expect_sq]
  exact mul_le_mul_of_nonneg_left (G.expect_walk_sq_le x.ofLp) (Nat.cast_nonneg _)

scoped grind_pattern norm_walkOp_apply_le => ‖walkOp G x‖

/-- `walkOp G` is a contraction: `‖walkOp G‖ ≤ 1`. -/
theorem norm_walkOp_le_one [Fintype D] (G : RotationMap V D) : ‖walkOp G‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa only [one_mul] using norm_walkOp_apply_le G x

scoped grind_pattern norm_walkOp_le_one => ‖walkOp G‖

/-- On vectors of expectation zero, `walkOp G` contracts the Euclidean norm by
`G.spectralExpansion`. -/
theorem norm_walkOp_le_spectralExpansion_mul [Fintype D] (G : RotationMap V D)
    {x : EuclideanSpace ℝ V} (hx : 𝔼 v, x.ofLp v = 0) :
    ‖walkOp G x‖ ≤ G.spectralExpansion * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg G.spectralExpansion_nonneg (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, ← WithLp.toLp_ofLp 2 (walkOp G x), ← WithLp.toLp_ofLp 2 x, ← card_mul_expect_sq,
    ← card_mul_expect_sq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (G.expect_walk_sq_le_spectralExpansion_sq_mul hx)
    (Nat.cast_nonneg _)

/-- The walk operator of `G.pow t` equals the `t`-th power of `walkOp G`. -/
theorem walkOp_pow [Fintype D] (G : RotationMap V D) (t : ℕ) :
    walkOp (G.pow t) = walkOp G ^ t := by
  induction t with
  | zero =>
    ext x v
    simp only [walkOp_apply_ofLp, walk_pow, pow_zero, one_apply_eq_self]
  | succ t ih =>
    rw [pow_succ']
    ext x v
    simp only [← ih, mul_apply_eq_comp, walkOp_apply_ofLp, walk_pow, pow_succ']
    exact congrFun (congrArg G.walk (funext fun w => (walk_pow G t ▸ rfl))) v

/-- Pointwise multiplication by `χ : V → ℝ` as a continuous linear operator on
`EuclideanSpace ℝ V`. -/
noncomputable def diagSign (χ : V → ℝ) : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun v => χ v * x.ofLp v
      map_add' x y := by
        ext v
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]
      map_smul' c x := by
        ext v
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm] }

/-- Evaluating `diagSign χ x` at `v` multiplies `x.ofLp v` by `χ v`. -/
@[simp, scoped grind =]
theorem diagSign_apply_ofLp (χ : V → ℝ) (x : EuclideanSpace ℝ V) (v : V) :
    (diagSign χ x).ofLp v = χ v * x.ofLp v := by
  rfl

/-- `diagSign χ` is self-adjoint on `EuclideanSpace ℝ V`. -/
theorem inner_diagSign_left (χ : V → ℝ) (x y : EuclideanSpace ℝ V) :
    ⟪diagSign χ x, y⟫ = ⟪x, diagSign χ y⟫ := by
  simp only [← card_mul_expect_mul_ofLp, diagSign_apply_ofLp]
  congr 1
  exact expect_congr rfl fun v _ => by ring

/-- If `|χ v| ≤ 1` pointwise, then `diagSign χ` does not increase Euclidean norm. -/
theorem norm_diagSign_apply_le {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) (x : EuclideanSpace ℝ V) :
    ‖diagSign χ x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← WithLp.toLp_ofLp 2 (diagSign χ x), ← WithLp.toLp_ofLp 2 x, ← card_mul_expect_sq,
    ← card_mul_expect_sq]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun v _ => ?_) (Nat.cast_nonneg _)
  rw [diagSign_apply_ofLp, mul_pow, ← sq_abs (χ v)]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_nonneg (χ v), hχ v])

scoped grind_pattern norm_diagSign_apply_le => ‖diagSign χ x‖

/-- If `|χ v| ≤ 1` pointwise, then `diagSign χ` is a contraction: `‖diagSign χ‖ ≤ 1`. -/
theorem norm_diagSign_le_one {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) : ‖diagSign χ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa only [one_mul] using norm_diagSign_apply_le hχ x

scoped grind_pattern norm_diagSign_le_one => ‖diagSign χ‖

/-- For any operator `A` on `EuclideanSpace ℝ V`, the uniform average of `A 1` has absolute value
at most the operator norm `‖A‖`. -/
theorem abs_expect_apply_one_le_opNorm (A : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) :
    |𝔼 v, (A (WithLp.toLp 2 fun _ : V => (1 : ℝ))).ofLp v| ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp only [univ_eq_empty, expect_empty, abs_zero, norm_nonneg]
  set oneV : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V => (1 : ℝ)
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hone : ‖oneV‖ ^ 2 = Fintype.card V := by
    rw [← card_mul_expect_sq (fun _ : V => (1 : ℝ))]
    simp only [one_pow, Fintype.expect_const, mul_one]
  have hinner : (Fintype.card V : ℝ) * 𝔼 v, (A oneV).ofLp v = ⟪oneV, A oneV⟫ := by
    simpa only [oneV, WithLp.ofLp_toLp, one_mul] using card_mul_expect_mul_ofLp oneV (A oneV)
  refine (le_of_mul_le_mul_left ?_ hcard)
  rw [← abs_of_pos hcard, ← abs_mul, hinner]
  calc |⟪oneV, A oneV⟫|
      ≤ ‖oneV‖ * ‖A oneV‖ := abs_real_inner_le_norm oneV (A oneV)
    _ ≤ ‖oneV‖ * (‖A‖ * ‖oneV‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm oneV) (norm_nonneg _)
    _ = |(Fintype.card V : ℝ)| * ‖A‖ := by
        rw [abs_of_pos hcard, mul_left_comm, ← sq, hone, mul_comm]

/-- Orthogonal decomposition of a vector into a constant vector and a mean-zero vector, each
having Euclidean norm at most `‖x‖`. -/
private theorem decomp_const_add_meanZero (x : EuclideanSpace ℝ V) :
    ∃ (μ : ℝ) (xPerp : EuclideanSpace ℝ V),
      x = (WithLp.toLp 2 fun _ : V => μ) + xPerp ∧ (𝔼 v, xPerp.ofLp v = 0) ∧
        ‖(WithLp.toLp 2 fun _ : V => μ : EuclideanSpace ℝ V)‖ ≤ ‖x‖ ∧ ‖xPerp‖ ≤ ‖x‖ := by
  let μ : ℝ := 𝔼 v, x.ofLp v
  let xPar : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V => μ
  let xPerp : EuclideanSpace ℝ V := x - xPar
  have hzero : 𝔼 v, xPerp.ofLp v = 0 := by
    simp only [xPerp, xPar, μ, WithLp.ofLp_sub, Pi.sub_apply]
    exact Fintype.expect_balance x.ofLp
  have hinner : ⟪xPar, xPerp⟫ = 0 := by
    rw [← card_mul_expect_mul_ofLp]
    simp only [xPar, ← mul_expect, hzero, mul_zero]
  have hpyth : ‖x‖ ^ 2 = ‖xPar‖ ^ 2 + ‖xPerp‖ ^ 2 := by
    conv_lhs => rw [(add_sub_cancel xPar x).symm, norm_add_sq_real, hinner, mul_zero, add_zero]
  refine ⟨μ, xPerp, (add_sub_cancel xPar x).symm, hzero,
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by linarith [sq_nonneg ‖xPerp‖]),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by linarith [sq_nonneg ‖xPar‖])⟩

/-- Bilinear form bound for `G * Π * G`: `|⟪y, walkOp G (diagSign χ (walkOp G x))⟫|` is at most
`(|𝔼 v, χ v| + 2 * λ(G)) * ‖y‖ * ‖x‖`. -/
private theorem abs_inner_walk_diagSign_walk_le [Fintype D] (G : RotationMap V D)
    {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) (x y : EuclideanSpace ℝ V) :
    |⟪y, (walkOp G * diagSign χ * walkOp G) x⟫| ≤
      (|𝔼 v, χ v| + 2 * G.spectralExpansion) * ‖y‖ * ‖x‖ := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Subsingleton.elim x 0, map_zero, inner_zero_right, abs_zero]
    positivity
  rcases isEmpty_or_nonempty D with _ | _
  · have hzero : (walkOp G * diagSign χ * walkOp G) x = 0 := by
      ext v
      simp only [mul_apply_eq_comp, walkOp_apply_ofLp, walk_apply,
        univ_eq_empty, expect_empty, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hzero, inner_zero_right, abs_zero]
    positivity
  obtain ⟨μx, xPerp, hx_eq, hx_zero, hxPar, hxPerp⟩ := decomp_const_add_meanZero x
  obtain ⟨μy, yPerp, hy_eq, hy_zero, hyPar, hyPerp⟩ := decomp_const_add_meanZero y
  set xPar : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V => μx
  set yPar : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V => μy
  have hGx : walkOp G x = xPar + walkOp G xPerp := by
    conv_lhs => rw [hx_eq]
    rw [map_add, walkOp_const]
  have hGy : walkOp G y = yPar + walkOp G yPerp := by
    conv_lhs => rw [hy_eq]
    rw [map_add, walkOp_const]
  have hsplit : ⟪y, (walkOp G * diagSign χ * walkOp G) x⟫ =
      ⟪yPar, diagSign χ xPar⟫ + ⟪yPar, diagSign χ (walkOp G xPerp)⟫ +
        ⟪walkOp G yPerp, diagSign χ (walkOp G x)⟫ := by
    simp only [mul_apply_eq_comp]
    rw [← inner_walkOp_left, hGy, inner_add_left]
    congr 1
    rw [hGx, map_add, inner_add_right]
  have h1 : |⟪yPar, diagSign χ xPar⟫| ≤ |𝔼 v, χ v| * ‖y‖ * ‖x‖ := by
    have hpar : ⟪yPar, diagSign χ xPar⟫ = (𝔼 v, χ v) * ⟪yPar, xPar⟫ := by
      simp only [← card_mul_expect_mul_ofLp, diagSign_apply_ofLp, yPar, xPar]
      simp only [mul_left_comm μy (χ _) μx, ← expect_mul, Fintype.expect_const]
      ring
    rw [hpar, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm yPar xPar).trans (by gcongr)) (abs_nonneg _)
  have h2 : |⟪yPar, diagSign χ (walkOp G xPerp)⟫| ≤ G.spectralExpansion * ‖y‖ * ‖x‖ :=
    ((abs_real_inner_le_norm yPar _).trans <|
      mul_le_mul hyPar ((norm_diagSign_apply_le hχ _).trans
        ((G.norm_walkOp_le_spectralExpansion_mul hx_zero).trans
          (mul_le_mul_of_nonneg_left hxPerp G.spectralExpansion_nonneg)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have h3 : |⟪walkOp G yPerp, diagSign χ (walkOp G x)⟫| ≤ G.spectralExpansion * ‖y‖ * ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul ((G.norm_walkOp_le_spectralExpansion_mul hy_zero).trans (by gcongr))
        ((norm_diagSign_apply_le hχ _).trans (norm_walkOp_apply_le G x))
        (norm_nonneg _) (by positivity)
  rw [hsplit]
  linarith [abs_add_three ⟪yPar, diagSign χ xPar⟫ ⟪yPar, diagSign χ (walkOp G xPerp)⟫
    ⟪walkOp G yPerp, diagSign χ (walkOp G x)⟫]

/-- **Two-step walk-sign-walk contraction**: for any `G` and any `χ : V → ℝ` with `|χ v| ≤ 1`,
`‖walkOp G * diagSign χ * walkOp G‖ ≤ |𝔼 v, χ v| + 2 * G.spectralExpansion`.
This is the operator core of [Ta-Shma, Section 3, Theorem 15(4), pp. 15-16][TaShma2017] and also
supplies the scalar-to-operator small-bias lifting step. -/
theorem norm_walk_diagSign_walk_le [Fintype D] (G : RotationMap V D)
    {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) :
    ‖walkOp G * diagSign χ * walkOp G‖ ≤ |𝔼 v, χ v| + 2 * G.spectralExpansion := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set z := (walkOp G * diagSign χ * walkOp G) x
  rcases eq_or_lt_of_le (norm_nonneg z) with hz | hz
  · rw [← hz]
    positivity
  have hsq : ‖z‖ * ‖z‖ ≤ (|𝔼 v, χ v| + 2 * G.spectralExpansion) * ‖z‖ * ‖x‖ := by
    have h := abs_inner_walk_diagSign_walk_le G hχ x z
    rw [real_inner_self_eq_norm_mul_norm,
      abs_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg z))] at h
    exact h
  exact le_of_mul_le_mul_left (hsq.trans_eq (by ring)) hz

/-- **Two-step parity-walk contraction** [Ta-Shma, Section 3, Theorem 15(4), pp. 15-16][TaShma2017]:
`‖(diagSign χ * walkOp G) ^ 2‖ ≤ |𝔼 v, χ v| + 2 * G.spectralExpansion` whenever `|χ v| ≤ 1`. -/
theorem norm_diagSign_walk_sq_le [Fintype D] (G : RotationMap V D)
    {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) :
    ‖(diagSign χ * walkOp G) ^ 2‖ ≤ |𝔼 v, χ v| + 2 * G.spectralExpansion := by
  have heq : (diagSign χ * walkOp G) ^ 2 =
      diagSign χ * (walkOp G * diagSign χ * walkOp G) := by
    simp only [sq, mul_assoc]
  rw [heq]
  calc ‖diagSign χ * (walkOp G * diagSign χ * walkOp G)‖
      ≤ ‖diagSign χ‖ * ‖walkOp G * diagSign χ * walkOp G‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (|𝔼 v, χ v| + 2 * G.spectralExpansion) :=
        mul_le_mul (norm_diagSign_le_one hχ) (norm_walk_diagSign_walk_le G hχ)
          (norm_nonneg _) zero_le_one
    _ = |𝔼 v, χ v| + 2 * G.spectralExpansion := one_mul _

/-- For any continuous linear endomorphism `A` of a real normed space `E` with `‖A‖ ≤ c`,
`‖A ^ n‖ ≤ c ^ n` for every `n : ℕ` (including `n = 0` and subsingleton `E`). -/
theorem opNorm_pow_le_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {c : ℝ} (hA : ‖A‖ ≤ c) (n : ℕ) : ‖A ^ n‖ ≤ c ^ n := by
  cases n with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ n =>
    exact (norm_pow_le' A n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg A) hA _)

/-- **Multi-step parity-walk contraction** [Ta-Shma, Section 3, Theorem 15(5), p. 16][TaShma2017]:
for every `t : ℕ` and every `χ : V → ℝ` with `|χ v| ≤ 1`,
`‖(diagSign χ * walkOp G) ^ t‖ ≤ (|𝔼 v, χ v| + 2 * G.spectralExpansion) ^ (t / 2)`. -/
theorem norm_diagSign_walk_pow_le [Fintype D] (G : RotationMap V D)
    {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) (t : ℕ) :
    ‖(diagSign χ * walkOp G) ^ t‖ ≤ (|𝔼 v, χ v| + 2 * G.spectralExpansion) ^ (t / 2) := by
  set A := diagSign χ * walkOp G
  have hA1 : ‖A‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (norm_diagSign_le_one hχ) (norm_walkOp_le_one G)
        (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hpow : ‖(A ^ 2) ^ (t / 2)‖ ≤ (|𝔼 v, χ v| + 2 * G.spectralExpansion) ^ (t / 2) :=
    opNorm_pow_le_pow (norm_diagSign_walk_sq_le G hχ) (t / 2)
  have hdecomp : A ^ t = (A ^ 2) ^ (t / 2) * A ^ (t % 2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hdecomp]
  rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
  · simpa only [hmod, pow_zero, mul_one] using hpow
  · rw [hmod, pow_one]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul hpow hA1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- **Rozenman-Wigderson one-step bias bound**: for any regular graph `G` and `χ : V → ℝ` with
`|χ v| ≤ 1`, `|𝔼 v, χ v * G.walk χ v| ≤ (𝔼 v, χ v) ^ 2 + G.spectralExpansion`
(see [Ta-Shma, Section 1, pp. 2-3][TaShma2017]). -/
theorem abs_expect_diagSign_walk_diagSign_le [Fintype D] (G : RotationMap V D)
    {χ : V → ℝ} (hχ : ∀ v, |χ v| ≤ 1) :
    |𝔼 v, χ v * G.walk χ v| ≤ (𝔼 v, χ v) ^ 2 + G.spectralExpansion := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp only [univ_eq_empty, expect_empty, abs_zero]
    positivity
  rcases isEmpty_or_nonempty D with _ | _
  · simp only [walk_apply, univ_eq_empty, expect_empty, mul_zero, expect_const_zero, abs_zero]
    positivity
  set μ : ℝ := 𝔼 v, χ v
  set χ₀ : V → ℝ := fun v => χ v - μ
  have hzero : 𝔼 v, χ₀ v = 0 := Fintype.expect_balance χ
  have hsplit : 𝔼 v, χ v * G.walk χ v = μ ^ 2 + 𝔼 v, χ₀ v * G.walk χ₀ v := by
    have hwalk : G.walk χ₀ = fun v => G.walk χ v - μ := by
      simpa only [χ₀, walk_const, Pi.sub_def] using map_sub G.walk χ fun _ => μ
    have hcross : 𝔼 v, χ₀ v * μ = 0 := by
      simp only [← expect_mul, hzero, zero_mul]
    have hcross2 : 𝔼 v, μ * G.walk χ₀ v = 0 := by
      simp only [← mul_expect, G.expect_walk_eq_zero hzero, mul_zero]
    have hexp : ∀ v, χ v * G.walk χ v = μ ^ 2 + χ₀ v * μ + μ * G.walk χ₀ v +
        χ₀ v * G.walk χ₀ v := fun v => by
      simp only [χ₀, hwalk]
      ring
    simp only [hexp, expect_add_distrib, Fintype.expect_const, hcross, hcross2, add_zero]
  have hsq_le : 𝔼 v, χ₀ v ^ 2 ≤ 1 := by
    have hvar : 𝔼 v, χ₀ v ^ 2 = (𝔼 v, χ v ^ 2) - μ ^ 2 := by
      have hexp : ∀ v, χ₀ v ^ 2 = χ v ^ 2 - 2 * μ * χ v + μ ^ 2 := fun v => by
        simp only [χ₀]
        ring
      simp only [hexp, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
      ring
    have hle1 : 𝔼 v, χ v ^ 2 ≤ 1 := by
      refine expect_le univ_nonempty fun v _ => ?_
      rw [← sq_abs (χ v)]
      nlinarith [abs_nonneg (χ v), hχ v]
    linarith [sq_nonneg μ]
  have hbound : |𝔼 v, χ₀ v * G.walk χ₀ v| ≤ G.spectralExpansion :=
    (G.abs_expect_mul_walk_le hzero).trans <|
      (mul_le_mul_of_nonneg_left hsq_le G.spectralExpansion_nonneg).trans_eq (mul_one _)
  rw [hsplit]
  calc |μ ^ 2 + 𝔼 v, χ₀ v * G.walk χ₀ v|
      ≤ |μ ^ 2| + |𝔼 v, χ₀ v * G.walk χ₀ v| := abs_add_le _ _
    _ = μ ^ 2 + |𝔼 v, χ₀ v * G.walk χ₀ v| := by rw [abs_of_nonneg (sq_nonneg μ)]
    _ ≤ μ ^ 2 + G.spectralExpansion := by linarith

end Operators

section Witnesses

/-- Non-vacuity witness: `(gabberGalil 2).pow 17` is locally invertible with exact degree
`2 ^ 51` and strictly contractive two-step parity-walk operator for a balanced sign function. -/
private example :
    ∃ (L : LocallyInvertibleGraph (ZMod 2 × ZMod 2) (Fin 17 → Fin 4 × Bool))
      (χ : ZMod 2 × ZMod 2 → ℝ),
      (∀ v, |χ v| ≤ 1) ∧
      Fintype.card (Fin 17 → Fin 4 × Bool) = 2 ^ 51 ∧
      ‖(diagSign χ * walkOp L.graph) ^ 2‖ < 1 := by
  let L : LocallyInvertibleGraph (ZMod 2 × ZMod 2) (Fin 17 → Fin 4 × Bool) :=
    ⟨(gabberGalil 2).pow 17, powLocalInv (Prod.map id (!·)),
      hasLocalInversion_gabberGalil_pow 2 17⟩
  let χ : ZMod 2 × ZMod 2 → ℝ := fun v => if v.1 = 0 then 1 else -1
  have hχ : ∀ v, |χ v| ≤ 1 := fun v => by
    dsimp only [χ]
    split_ifs <;> norm_num
  have hmean : 𝔼 v, χ v = 0 := by
    rw [Fintype.expect_comp_fst (fun a : ZMod 2 => if a = 0 then (1 : ℝ) else -1),
      Fintype.expect_eq_sum_div_card, show (univ : Finset (ZMod 2)) = {0, 1} by decide,
      sum_pair (by decide)]
    norm_num
  have hspec : L.graph.spectralExpansion ≤ (23 / 24 : ℝ) ^ 17 :=
    spectralExpansion_gabberGalil_pow_le 2 17
  refine ⟨L, χ, hχ, card_labels_gabberGalil_pow 17, ?_⟩
  have hsq := norm_diagSign_walk_sq_le L.graph hχ
  rw [hmean, abs_zero, zero_add] at hsq
  exact hsq.trans_lt (by linarith [show (23 / 24 : ℝ) ^ 17 < 1 / 2 by norm_num])

/-- Explicit `2`-regular rotation map on the 3-cycle `Fin 3` with no self-loops and no parallel
edges that is *not* locally invertible (cf. [Ta-Shma, Section 2.2, p. 11][TaShma2017]). -/
private def nonLocallyInvertibleTriangle : RotationMap (Fin 3) Bool where
  rot
    | (⟨0, _⟩, false) => (⟨1, by omega⟩, false)
    | (⟨1, _⟩, false) => (⟨0, by omega⟩, false)
    | (⟨1, _⟩, true)  => (⟨2, by omega⟩, true)
    | (⟨2, _⟩, true)  => (⟨1, by omega⟩, true)
    | (⟨2, _⟩, false) => (⟨0, by omega⟩, true)
    | (⟨0, _⟩, true)  => (⟨2, by omega⟩, false)
  rot_involutive := by
    rintro ⟨v, b⟩
    fin_cases v <;> cases b <;> rfl

/-- Boundary witness: `nonLocallyInvertibleTriangle` is a genuine simple 3-cycle rotation map
(no self-loops, distinct neighbors at every vertex) admitting no local inversion `φ`, whereas the
Cayley labeling of the 3-cycle via `ofPerms` is locally invertible. -/
private example :
    (∀ v : Fin 3, nonLocallyInvertibleTriangle.neighbor v false ≠ v ∧
      nonLocallyInvertibleTriangle.neighbor v true ≠ v ∧
      nonLocallyInvertibleTriangle.neighbor v false ≠
        nonLocallyInvertibleTriangle.neighbor v true) ∧
    (¬ ∃ φ, nonLocallyInvertibleTriangle.HasLocalInversion φ) ∧
    (ofPerms (fun _ : Unit => Equiv.addRight (1 : ZMod 3))).HasLocalInversion
      (Prod.map id (!·)) := by
  refine ⟨fun v => by fin_cases v <;> decide, ?_, HasLocalInversion.ofPerms _⟩
  rintro ⟨φ, hφ⟩
  have h0 : φ false = false := (hφ.snd_rot ⟨0, by omega⟩ false).symm
  have h2 : φ false = true := (hφ.snd_rot ⟨2, by omega⟩ false).symm
  exact Bool.false_ne_true (h0.symm.trans h2)

end Witnesses

end Cslib.RotationMap
