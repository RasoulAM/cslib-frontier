/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.LocalInversion
public import CslibFrontier.Foundations.Combinatorics.Expander.Tensor
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# The `s`-wide replacement walk and its parity-walk operator algebra

Given an outer locally invertible `D₁`-regular rotation map `G : RotationMap V₁ D₁` with local
inversion `φ : D₁ → D₁`, a width `s > 0`, and an inner `D₂`-regular graph
`H : RotationMap (Fin s → D₁) D₂` on the `s`-tuple clouds `Fin s → D₁`, the `s`-wide replacement
walk [Ben-Aroya and Ta-Shma][BenAroyaTaShma2011] [Ta-Shma, Section 2.4, Definition 13,
pp. 12-13][TaShma2017] maintains a state `(v, a) : V₁ × (Fin s → D₁)`. At step `r` with label
`d : D₂` and cyclic coordinate `j = ⟨r % s, _⟩`:

1. Move inside the cloud `H` from `a` to `a' = H.neighbor a d`.
2. Take the inter-cloud step `sWideStep G φ j`: move `v` in `G` along coordinate `a' j` to
   `G.neighbor v (a' j)` and invert coordinate `j` of `a'` via `coordInv φ j`.

Because `G` is locally invertible with respect to `φ`, the cloud update `coordInv φ j` does not
depend on `v`, and `sWideStep G φ j` is an involution on `V₁ × (Fin s → D₁)`
(`sWideStep_involutive`). Consequently, its pullback operator `sWideShiftOp G φ j` on
`EuclideanSpace ℝ (V₁ × (Fin s → D₁))` is a self-adjoint isometry (`inner_sWideShiftOp_left`,
`norm_sWideShiftOp_apply`). Together with the cloud walk `cloudWalk V₁ H` (`I ⊗ W_H` via
`(loops V₁ Unit).tensor H`) and the lifted signed diagonal operator `liftDiagSign _ χ`, each step
corresponds to the operator

`sWideStepOp sys χ j = liftDiagSign (Fin s → D₁) χ * sWideShiftOp sys.outer sys.localInv j *`
`cloudWalk V₁ sys.inner`

(`L̇_j = Π̇ Ġ_j H̃` in [Ta-Shma, Section 4, Theorem 18, pp. 18-19][TaShma2017]).

Using the exact self-adjointness of `cloudWalk`, `sWideShiftOp`, and `liftDiagSign`, this module
establishes the exact algebraic parity identity (`expect_prod_sign_sWidePath_eq_inner`, Theorem
18(2)-(3)) and the cycle-power norm reduction (`abs_expect_prod_sign_sWidePath_le_opNorm_pow`,
Theorem 18(4)):

`|𝔼 p, 𝔼 steps, ∏ r : Fin (t + 1), χ (sWidePath sys p steps r)| ≤ ‖sWideCycleOp sys χ‖ ^ (t / s)`.

## Main definitions

* `Cslib.RotationMap.SWideSystem`: bundled data `(outer, localInv, inner, width_pos)` for an
  `s`-wide replacement system.
* `Cslib.RotationMap.coordInv`: coordinatewise local-inversion involution on `Fin s → D₁`.
* `Cslib.RotationMap.sWideStep`, `Cslib.RotationMap.sWideStepPerm`: the inter-cloud involution
  `Ġ_j` on `V₁ × (Fin s → D₁)`.
* `Cslib.RotationMap.sWideTransition`, `Cslib.RotationMap.sWideWalkAt`,
  `Cslib.RotationMap.sWidePath`: one step, full state trajectory, and outer-vertex path of the
  `s`-wide replacement walk.
* `Cslib.RotationMap.cloudWalk`, `Cslib.RotationMap.sWideShiftOp`,
  `Cslib.RotationMap.liftDiagSign`: product-space operators `H̃`, `Ġ_j`, and `Π̇`.
* `Cslib.RotationMap.sWideStepOp`, `Cslib.RotationMap.sWideBlockOp`,
  `Cslib.RotationMap.sWideProdOp`, `Cslib.RotationMap.sWideCycleOp`: single-step operator `L̇_j`,
  contiguous subinterval block operator, `t`-step ordered product, and full `s`-step cycle
  operator.

## Main results

* `Cslib.RotationMap.coordInv_involutive`, `Cslib.RotationMap.sWideStep_involutive`: exact
  involutivity of coordinate inversion and inter-cloud steps.
* `Cslib.RotationMap.norm_cloudWalk_le_spectralExpansion_mul`,
  `Cslib.RotationMap.inner_sWideShiftOp_left`, `Cslib.RotationMap.norm_sWideShiftOp_apply`:
  spectral contraction of `cloudWalk` on mean-zero fibers and self-adjoint isometry of
  `sWideShiftOp`.
* `Cslib.RotationMap.sWideBlockOp_add`, `Cslib.RotationMap.sWideProdOp_eq_rem_mul_cycleOp_pow`:
  subinterval concatenation and cyclic factorization `sWideProdOp t = rem * cycle ^ (t / s)`.
* `Cslib.RotationMap.expect_prod_sign_sWidePath_eq_inner`: exact parity-walk algebraic identity
  [Ta-Shma, Theorem 18(2)-(3), pp. 18-19][TaShma2017].
* `Cslib.RotationMap.abs_expect_prod_sign_sWidePath_le_opNorm_pow`: cycle-power operator-norm
  bound [Ta-Shma, Theorem 18(4), p. 18][TaShma2017].

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 2.4 (Definition 13, pp. 12-13) and Section 4 (Theorem 18, pp. 18-19).
* [A. Ben-Aroya, A. Ta-Shma, *A Combinatorial Construction of Almost-Ramanujan Graphs Using the
  Zig-Zag Product*][BenAroyaTaShma2011].
* Builds on `CslibFrontier.Foundations.Combinatorics.Expander.Tensor` (Bolton Bailey, Samuel
  Schlesinger) and
  `CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.LocalInversion`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators RealInnerProductSpace

section Dynamics

variable {V₁ D₁ D₂ : Type*} {s : ℕ}

/-- Bundled components of an `s`-wide replacement system
[Ta-Shma, Section 2.4, Definition 13, pp. 12-13][TaShma2017]: an outer locally invertible
`D₁`-regular rotation map on `V₁`, an inner `D₂`-regular rotation map on the `s`-tuple cloud
`Fin s → D₁`, and a proof that `0 < s`. -/
structure SWideSystem (V₁ D₁ D₂ : Type*) (s : ℕ) where
  /-- The outer `D₁`-regular rotation map on `V₁`. -/
  outer : RotationMap V₁ D₁
  /-- The local edge-label inversion involution on `D₁`. -/
  localInv : D₁ → D₁
  /-- Proof that `localInv` is a local inversion for `outer`. -/
  hasLocalInversion : outer.HasLocalInversion localInv
  /-- The inner `D₂`-regular rotation map on the cloud `Fin s → D₁`. -/
  inner : RotationMap (Fin s → D₁) D₂
  /-- The width `s` is positive. -/
  width_pos : 0 < s

namespace SWideSystem

variable (sys : SWideSystem V₁ D₁ D₂ s)

/-- The outer locally invertible graph bundled as a `LocallyInvertibleGraph`. -/
@[expose]
def outerGraph : LocallyInvertibleGraph V₁ D₁ :=
  ⟨sys.outer, sys.localInv, sys.hasLocalInversion⟩

/-- The underlying rotation map of `sys.outerGraph` is `sys.outer`. -/
@[simp, scoped grind =]
theorem outerGraph_graph : sys.outerGraph.graph = sys.outer :=
  rfl

/-- The local inversion of `sys.outerGraph` is `sys.localInv`. -/
@[simp, scoped grind =]
theorem outerGraph_localInv : sys.outerGraph.localInv = sys.localInv :=
  rfl

/-- Applying `sys.localInv` twice returns the original edge label. -/
@[simp, scoped grind =]
theorem localInv_localInv (i : D₁) : sys.localInv (sys.localInv i) = i :=
  sys.outerGraph.localInv_localInv i

/-- Following `i` and then `sys.localInv i` in `sys.outer` returns to `v`. -/
@[simp, scoped grind =]
theorem neighbor_neighbor (v : V₁) (i : D₁) :
    sys.outer.neighbor (sys.outer.neighbor v i) (sys.localInv i) = v :=
  sys.outerGraph.neighbor_neighbor v i

end SWideSystem

/-- Coordinatewise local inversion on `Fin s → D₁`: replaces coordinate `j` of `a` by `φ (a j)`
and leaves all other coordinates unchanged. -/
@[expose]
def coordInv (φ : D₁ → D₁) (j : Fin s) (a : Fin s → D₁) : Fin s → D₁ :=
  Function.update a j (φ (a j))

/-- At coordinate `j`, `coordInv φ j a` applies `φ` to `a j`. -/
@[simp, scoped grind =]
theorem coordInv_apply_self (φ : D₁ → D₁) (j : Fin s) (a : Fin s → D₁) :
    coordInv φ j a j = φ (a j) := by
  simp only [coordInv, Function.update_self]

/-- Away from coordinate `j`, `coordInv φ j a` leaves coordinate `k` unchanged. -/
@[simp, scoped grind =]
theorem coordInv_apply_ne (φ : D₁ → D₁) {j k : Fin s} (hk : k ≠ j) (a : Fin s → D₁) :
    coordInv φ j a k = a k := by
  simp only [coordInv, Function.update_of_ne hk]

/-- Coordinatewise local inversion is an involution whenever `φ` is an involution. -/
theorem coordInv_involutive {φ : D₁ → D₁} (hφ : Function.Involutive φ) (j : Fin s) :
    Function.Involutive (coordInv φ j) := by
  intro a
  funext k
  rcases eq_or_ne k j with rfl | hk
  · simp only [coordInv_apply_self, hφ (a k)]
  · simp only [coordInv_apply_ne _ hk]

/-- Applying `coordInv φ j` twice restores `a` when `φ` is involutive. -/
theorem coordInv_coordInv {φ : D₁ → D₁} (hφ : Function.Involutive φ) (j : Fin s)
    (a : Fin s → D₁) : coordInv φ j (coordInv φ j a) = a :=
  coordInv_involutive hφ j a

/-- The `j`-th inter-cloud step `Ġ_j` of the `s`-wide replacement product
[Ta-Shma, Section 2.4, Definition 13, pp. 12-13][TaShma2017]: from `(v, a)`, move `v` in `G` along
edge label `a j` and invert coordinate `j` of `a` by `φ`. -/
@[expose]
def sWideStep (G : RotationMap V₁ D₁) (φ : D₁ → D₁) (j : Fin s)
    (p : V₁ × (Fin s → D₁)) : V₁ × (Fin s → D₁) :=
  (G.neighbor p.1 (p.2 j), coordInv φ j p.2)

/-- The vertex component of `sWideStep G φ j p` is the `(p.2 j)`-th neighbor of `p.1` in `G`. -/
@[simp, scoped grind =]
theorem sWideStep_fst (G : RotationMap V₁ D₁) (φ : D₁ → D₁) (j : Fin s)
    (p : V₁ × (Fin s → D₁)) : (sWideStep G φ j p).1 = G.neighbor p.1 (p.2 j) := by
  rfl

/-- The cloud component of `sWideStep G φ j p` inverts coordinate `j` of `p.2` by `φ`. -/
@[simp, scoped grind =]
theorem sWideStep_snd (G : RotationMap V₁ D₁) (φ : D₁ → D₁) (j : Fin s)
    (p : V₁ × (Fin s → D₁)) : (sWideStep G φ j p).2 = coordInv φ j p.2 := by
  rfl

/-- When `G` is locally invertible via `φ`, the inter-cloud step `sWideStep G φ j` is an
involution on `V₁ × (Fin s → D₁)`. -/
theorem sWideStep_involutive {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) :
    Function.Involutive (sWideStep G φ j) := by
  intro ⟨v, a⟩
  refine Prod.ext ?_ ?_
  · simp only [sWideStep_fst, sWideStep_snd, coordInv_apply_self, hG.neighbor_neighbor]
  · simp only [sWideStep_snd, coordInv_coordInv hG.involutive]

/-- Applying `sWideStep G φ j` twice returns the starting state when `G.HasLocalInversion φ`. -/
theorem sWideStep_sWideStep {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) (p : V₁ × (Fin s → D₁)) :
    sWideStep G φ j (sWideStep G φ j p) = p :=
  sWideStep_involutive hG j p

/-- The inter-cloud step `sWideStep G φ j` packaged as a self-inverse permutation of
`V₁ × (Fin s → D₁)`. -/
def sWideStepPerm {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) : Equiv.Perm (V₁ × (Fin s → D₁)) :=
  Function.Involutive.toPerm (sWideStep G φ j) (sWideStep_involutive hG j)

/-- Evaluating `sWideStepPerm hG j` applies `sWideStep G φ j`. -/
@[simp, scoped grind =]
theorem sWideStepPerm_apply {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) (p : V₁ × (Fin s → D₁)) :
    sWideStepPerm hG j p = sWideStep G φ j p := by
  rfl

/-- `sWideStepPerm hG j` is its own inverse. -/
@[simp, scoped grind =]
theorem sWideStepPerm_symm {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) :
    (sWideStepPerm hG j).symm = sWideStepPerm hG j :=
  Equiv.ext fun _ => rfl

/-- One transition of the `s`-wide replacement walk at coordinate `j` with inner label `d : D₂`:
first move inside the cloud `H` along `d`, then apply the inter-cloud step `sWideStep G φ j`. -/
@[expose]
def sWideTransition (G : RotationMap V₁ D₁) (φ : D₁ → D₁) (H : RotationMap (Fin s → D₁) D₂)
    (j : Fin s) (p : V₁ × (Fin s → D₁)) (d : D₂) : V₁ × (Fin s → D₁) :=
  sWideStep G φ j (p.1, H.neighbor p.2 d)

/-- Outer vertex component of one `s`-wide transition. -/
@[simp, scoped grind =]
theorem sWideTransition_fst (G : RotationMap V₁ D₁) (φ : D₁ → D₁)
    (H : RotationMap (Fin s → D₁) D₂) (j : Fin s) (p : V₁ × (Fin s → D₁)) (d : D₂) :
    (sWideTransition G φ H j p d).1 = G.neighbor p.1 (H.neighbor p.2 d j) := by
  rfl

/-- Cloud component of one `s`-wide transition. -/
@[simp, scoped grind =]
theorem sWideTransition_snd (G : RotationMap V₁ D₁) (φ : D₁ → D₁)
    (H : RotationMap (Fin s → D₁) D₂) (j : Fin s) (p : V₁ × (Fin s → D₁)) (d : D₂) :
    (sWideTransition G φ H j p d).2 = coordInv φ j (H.neighbor p.2 d) := by
  rfl

/-- The state `(v_r, a_r)` of the `s`-wide replacement walk on `sys` after `r` steps from `p`
along inner labels `steps : Fin t → D₂`
[Ta-Shma, Section 2.4, Definition 13, pp. 12-13][TaShma2017].
After step `t` the trajectory remains at its endpoint. -/
@[expose]
def sWideWalkAt (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) : ℕ → V₁ × (Fin s → D₁)
  | 0 => p
  | r + 1 =>
    if h : r < t then
      sWideTransition sys.outer sys.localInv sys.inner ⟨r % s, Nat.mod_lt r sys.width_pos⟩
        (sWideWalkAt sys p steps r) (steps ⟨r, h⟩)
    else
      sWideWalkAt sys p steps r

/-- The `s`-wide walk starts at `p`. -/
@[simp, scoped grind =]
theorem sWideWalkAt_zero (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) :
    sWideWalkAt sys p steps 0 = p := by
  rfl

/-- For `r < t`, step `r + 1` of `sWideWalkAt` applies `sWideTransition` at coordinate `r % s`
using label `steps ⟨r, h⟩`. -/
theorem sWideWalkAt_succ_of_lt (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) {r : ℕ} (h : r < t) :
    sWideWalkAt sys p steps (r + 1) =
      sWideTransition sys.outer sys.localInv sys.inner ⟨r % s, Nat.mod_lt r sys.width_pos⟩
        (sWideWalkAt sys p steps r) (steps ⟨r, h⟩) := by
  simp only [sWideWalkAt, dite_eq_left h]

/-- After step `t`, `sWideWalkAt` stays put. -/
theorem sWideWalkAt_succ_of_le (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) {r : ℕ} (h : t ≤ r) :
    sWideWalkAt sys p steps (r + 1) = sWideWalkAt sys p steps r := by
  simp only [sWideWalkAt, dite_eq_right (Nat.not_lt.2 h)]

/-- Appending a final label `d` to `steps` does not alter the first `t` steps of `sWideWalkAt`. -/
theorem sWideWalkAt_snoc_of_le (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (d : D₂) {r : ℕ} (hr : r ≤ t) :
    sWideWalkAt sys p (Fin.snoc steps d) r = sWideWalkAt sys p steps r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : r < t := Nat.lt_of_succ_le hr
    rw [sWideWalkAt_succ_of_lt sys p (Fin.snoc steps d) (Nat.lt_succ_of_lt hlt),
      sWideWalkAt_succ_of_lt sys p steps hlt, ih hlt.le]
    have hsnoc : Fin.snoc (α := fun _ => D₂) steps d ⟨r, Nat.lt_succ_of_lt hlt⟩ =
        steps ⟨r, hlt⟩ :=
      Fin.snoc_castSucc (α := fun _ => D₂) d steps ⟨r, hlt⟩
    rw [hsnoc]

/-- Step `t + 1` along `Fin.snoc steps d` applies `sWideTransition` at coordinate `t % s` with
label `d` to the state after `t` steps along `steps`. -/
theorem sWideWalkAt_snoc_succ (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (d : D₂) :
    sWideWalkAt sys p (Fin.snoc steps d) (t + 1) =
      sWideTransition sys.outer sys.localInv sys.inner ⟨t % s, Nat.mod_lt t sys.width_pos⟩
        (sWideWalkAt sys p steps t) d := by
  rw [sWideWalkAt_succ_of_lt sys p (Fin.snoc steps d) (Nat.lt_succ_self t),
    sWideWalkAt_snoc_of_le sys p steps d le_rfl]
  have hlast : Fin.snoc (α := fun _ => D₂) steps d ⟨t, Nat.lt_succ_self t⟩ = d :=
    Fin.snoc_last (α := fun _ => D₂) d steps
  rw [hlast]

/-- The sequence of `t + 1` outer vertices in `V₁` visited by a `t`-step `s`-wide replacement walk
[Ta-Shma, Section 2.4, Definition 13, pp. 12-13][TaShma2017]. -/
@[expose]
def sWidePath (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (r : Fin (t + 1)) : V₁ :=
  (sWideWalkAt sys p steps r).1

/-- Unfolding `sWidePath` at `r` as the outer-vertex component of `sWideWalkAt`. -/
theorem sWidePath_eq (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (r : Fin (t + 1)) :
    sWidePath sys p steps r = (sWideWalkAt sys p steps r).1 :=
  rfl

/-- The `0`-th vertex of `sWidePath` is the starting outer vertex `p.1`. -/
@[simp, scoped grind =]
theorem sWidePath_zero (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) :
    sWidePath sys p steps 0 = p.1 := by
  rfl

/-- Appending a step `d` preserves the first `t + 1` vertices of `sWidePath`. -/
theorem sWidePath_snoc_castSucc (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (d : D₂) (r : Fin (t + 1)) :
    sWidePath sys p (Fin.snoc steps d) r.castSucc = sWidePath sys p steps r := by
  simp only [sWidePath_eq, Fin.val_castSucc,
    sWideWalkAt_snoc_of_le sys p steps d (Nat.le_of_lt_succ r.isLt)]

/-- The last vertex of `sWidePath` along `Fin.snoc steps d` is the outer vertex reached by one more
`sWideTransition` with label `d`. -/
theorem sWidePath_snoc_last (sys : SWideSystem V₁ D₁ D₂ s) {t : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (d : D₂) :
    sWidePath sys p (Fin.snoc steps d) (Fin.last (t + 1)) =
      (sWideTransition sys.outer sys.localInv sys.inner ⟨t % s, Nat.mod_lt t sys.width_pos⟩
        (sWideWalkAt sys p steps t) d).1 := by
  simp only [sWidePath_eq, Fin.val_last, sWideWalkAt_snoc_succ]

end Dynamics

section ProductOperators

variable {V₁ V₂ D₁ D₂ : Type*} {s : ℕ}

/-- The cloud walk operator `H̃ = I ⊗ W_H` on `EuclideanSpace ℝ (V₁ × V₂)`, realized as the walk
operator of `(loops V₁ Unit).tensor H`. -/
noncomputable def cloudWalk (V₁ : Type*) [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) :
    EuclideanSpace ℝ (V₁ × V₂) →L[ℝ] EuclideanSpace ℝ (V₁ × V₂) :=
  walkOp ((loops V₁ Unit).tensor H)

/-- `cloudWalk V₁ H` is the walk operator of `(loops V₁ Unit).tensor H`. -/
theorem cloudWalk_eq_walkOp_loops_tensor [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) :
    cloudWalk V₁ H = walkOp ((loops V₁ Unit).tensor H) := by
  rfl

/-- Evaluating `cloudWalk V₁ H x` at `(v, a)` applies `H.walk` along the fiber `{v} × V₂`. -/
@[simp, scoped grind =]
theorem cloudWalk_apply_ofLp [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) (x : EuclideanSpace ℝ (V₁ × V₂)) (p : V₁ × V₂) :
    (cloudWalk V₁ H x).ofLp p = H.walk (fun w => x.ofLp (p.1, w)) p.2 := by
  simp only [cloudWalk, walkOp_apply_ofLp, walk_loops_tensor_apply]

/-- `cloudWalk V₁ H` is self-adjoint on `EuclideanSpace ℝ (V₁ × V₂)`. -/
theorem inner_cloudWalk_left [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) (x y : EuclideanSpace ℝ (V₁ × V₂)) :
    ⟪cloudWalk V₁ H x, y⟫ = ⟪x, cloudWalk V₁ H y⟫ :=
  inner_walkOp_left ((loops V₁ Unit).tensor H) x y

/-- `cloudWalk V₁ H` does not increase Euclidean norm. -/
theorem norm_cloudWalk_apply_le [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) (x : EuclideanSpace ℝ (V₁ × V₂)) :
    ‖cloudWalk V₁ H x‖ ≤ ‖x‖ :=
  norm_walkOp_apply_le ((loops V₁ Unit).tensor H) x

scoped grind_pattern norm_cloudWalk_apply_le => ‖cloudWalk V₁ H x‖

/-- `cloudWalk V₁ H` is a contraction: `‖cloudWalk V₁ H‖ ≤ 1`. -/
theorem norm_cloudWalk_le_one [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) : ‖cloudWalk V₁ H‖ ≤ 1 :=
  norm_walkOp_le_one ((loops V₁ Unit).tensor H)

scoped grind_pattern norm_cloudWalk_le_one => ‖cloudWalk V₁ H‖

/-- For positive inner degree, `cloudWalk V₁ H` fixes every vector constant on each fiber
`{v} × V₂`. -/
@[simp]
theorem cloudWalk_comp_fst [Fintype V₁] [Fintype V₂] [Fintype D₂] [Nonempty D₂]
    (H : RotationMap V₂ D₂) (φ : V₁ → ℝ) :
    cloudWalk V₁ H (WithLp.toLp 2 fun p : V₁ × V₂ => φ p.1) =
      WithLp.toLp 2 fun p : V₁ × V₂ => φ p.1 := by
  ext p
  simp only [cloudWalk, walkOp_apply_ofLp, walk_loops_tensor_comp_fst]

/-- On vectors with average zero on every fiber `{v} × V₂`, `cloudWalk V₁ H` contracts the
Euclidean norm by `H.spectralExpansion`. -/
theorem norm_cloudWalk_le_spectralExpansion_mul [Fintype V₁] [Fintype V₂] [Fintype D₂]
    (H : RotationMap V₂ D₂) {x : EuclideanSpace ℝ (V₁ × V₂)}
    (hx : ∀ v, 𝔼 a, x.ofLp (v, a) = 0) :
    ‖cloudWalk V₁ H x‖ ≤ H.spectralExpansion * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg H.spectralExpansion_nonneg (norm_nonneg _)) two_ne_zero).1 ?_
  have hof : (cloudWalk V₁ H x).ofLp = ((loops V₁ Unit).tensor H).walk x.ofLp :=
    funext fun p => walkOp_apply_ofLp ((loops V₁ Unit).tensor H) x p
  rw [mul_pow, ← WithLp.toLp_ofLp 2 (cloudWalk V₁ H x), ← WithLp.toLp_ofLp 2 x,
    ← card_mul_expect_sq, ← card_mul_expect_sq, hof, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (H.expect_walk_loops_tensor_sq_le hx) (Nat.cast_nonneg _)

/-- The inter-cloud shift operator `Ġ_j` on `EuclideanSpace ℝ (V₁ × (Fin s → D₁))` induced by
pullback along `sWideStep G φ j`. -/
noncomputable def sWideShiftOp [Fintype V₁] [Fintype D₁] (G : RotationMap V₁ D₁) (φ : D₁ → D₁)
    (j : Fin s) :
    EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)) :=
  LinearMap.toContinuousLinearMap ((LinearMap.funLeft ℝ ℝ (sWideStep G φ j)).withLpMap 2)

/-- Evaluating `sWideShiftOp G φ j x` at `p` evaluates `x` at `sWideStep G φ j p`. -/
@[simp, scoped grind =]
theorem sWideShiftOp_apply_ofLp [Fintype V₁] [Fintype D₁] (G : RotationMap V₁ D₁) (φ : D₁ → D₁)
    (j : Fin s) (x : EuclideanSpace ℝ (V₁ × (Fin s → D₁))) (p : V₁ × (Fin s → D₁)) :
    (sWideShiftOp G φ j x).ofLp p = x.ofLp (sWideStep G φ j p) := by
  rfl

/-- Under `G.HasLocalInversion φ`, `sWideShiftOp G φ j` is an involution: `Ġ_j * Ġ_j = 1`. -/
theorem sWideShiftOp_mul_self [Fintype V₁] [Fintype D₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) :
    sWideShiftOp G φ j * sWideShiftOp G φ j = 1 := by
  ext x p
  simp only [mul_apply_eq_comp, one_apply_eq_self, sWideShiftOp_apply_ofLp,
    sWideStep_sWideStep hG]

/-- Under `G.HasLocalInversion φ`, `sWideShiftOp G φ j` is self-adjoint. -/
theorem inner_sWideShiftOp_left [Fintype V₁] [Fintype D₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s)
    (x y : EuclideanSpace ℝ (V₁ × (Fin s → D₁))) :
    ⟪sWideShiftOp G φ j x, y⟫ = ⟪x, sWideShiftOp G φ j y⟫ := by
  simp only [← card_mul_expect_mul_ofLp, sWideShiftOp_apply_ofLp]
  congr 1
  exact Fintype.expect_equiv (sWideStepPerm hG j) _ _ fun p => by
    simp only [sWideStepPerm_apply, sWideStep_sWideStep hG]

/-- Under `G.HasLocalInversion φ`, `sWideShiftOp G φ j` is an isometry on
`EuclideanSpace ℝ (V₁ × (Fin s → D₁))`. -/
theorem norm_sWideShiftOp_apply [Fintype V₁] [Fintype D₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) (x : EuclideanSpace ℝ (V₁ × (Fin s → D₁))) :
    ‖sWideShiftOp G φ j x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← WithLp.toLp_ofLp 2 (sWideShiftOp G φ j x), ← WithLp.toLp_ofLp 2 x,
    ← card_mul_expect_sq, ← card_mul_expect_sq]
  congr 1
  exact Fintype.expect_equiv (sWideStepPerm hG j) _ _ fun _ => rfl

/-- Under `G.HasLocalInversion φ`, `sWideShiftOp G φ j` has operator norm at most `1`. -/
theorem norm_sWideShiftOp_le_one [Fintype V₁] [Fintype D₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) (j : Fin s) :
    ‖sWideShiftOp G φ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [norm_sWideShiftOp_apply hG, one_mul]

scoped grind_pattern norm_sWideShiftOp_le_one => ‖sWideShiftOp G φ j‖

/-- Lifted signed diagonal operator `Π̇ = Π ⊗ I` on `EuclideanSpace ℝ (V₁ × V₂)`, acting by
pointwise multiplication by `χ p.1`. -/
noncomputable def liftDiagSign (V₂ : Type*) [Fintype V₁] [Fintype V₂] (χ : V₁ → ℝ) :
    EuclideanSpace ℝ (V₁ × V₂) →L[ℝ] EuclideanSpace ℝ (V₁ × V₂) :=
  diagSign fun p : V₁ × V₂ => χ p.1

/-- Evaluating `liftDiagSign V₂ χ x` at `p` multiplies `x.ofLp p` by `χ p.1`. -/
@[simp, scoped grind =]
theorem liftDiagSign_apply_ofLp [Fintype V₁] [Fintype V₂] (χ : V₁ → ℝ)
    (x : EuclideanSpace ℝ (V₁ × V₂)) (p : V₁ × V₂) :
    (liftDiagSign V₂ χ x).ofLp p = χ p.1 * x.ofLp p :=
  diagSign_apply_ofLp (fun q : V₁ × V₂ => χ q.1) x p

/-- `liftDiagSign V₂ χ` is self-adjoint on `EuclideanSpace ℝ (V₁ × V₂)`. -/
theorem inner_liftDiagSign_left [Fintype V₁] [Fintype V₂] (χ : V₁ → ℝ)
    (x y : EuclideanSpace ℝ (V₁ × V₂)) :
    ⟪liftDiagSign V₂ χ x, y⟫ = ⟪x, liftDiagSign V₂ χ y⟫ :=
  inner_diagSign_left (fun p : V₁ × V₂ => χ p.1) x y

/-- If `|χ v| ≤ 1` pointwise, then `liftDiagSign V₂ χ` does not increase Euclidean norm. -/
theorem norm_liftDiagSign_apply_le [Fintype V₁] [Fintype V₂] {χ : V₁ → ℝ}
    (hχ : ∀ v, |χ v| ≤ 1) (x : EuclideanSpace ℝ (V₁ × V₂)) :
    ‖liftDiagSign V₂ χ x‖ ≤ ‖x‖ :=
  norm_diagSign_apply_le (fun p : V₁ × V₂ => hχ p.1) x

scoped grind_pattern norm_liftDiagSign_apply_le => ‖liftDiagSign V₂ χ x‖

/-- If `|χ v| ≤ 1` pointwise, then `liftDiagSign V₂ χ` is a contraction. -/
theorem norm_liftDiagSign_le_one [Fintype V₁] [Fintype V₂] {χ : V₁ → ℝ}
    (hχ : ∀ v, |χ v| ≤ 1) : ‖liftDiagSign V₂ χ‖ ≤ 1 :=
  norm_diagSign_le_one fun p : V₁ × V₂ => hχ p.1

scoped grind_pattern norm_liftDiagSign_le_one => ‖liftDiagSign V₂ χ‖

end ProductOperators

section StepAndCycleOperators

variable {V₁ D₁ D₂ : Type*} {s : ℕ} [Fintype V₁] [Fintype D₁] [Fintype D₂]

/-- The `j`-th `s`-wide parity-walk step operator `L̇_j = Π̇ Ġ_j H̃`
[Ta-Shma, Section 4, Theorem 18, pp. 18-19][TaShma2017]. -/
noncomputable def sWideStepOp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (j : Fin s) :
    EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)) :=
  liftDiagSign (Fin s → D₁) χ * sWideShiftOp sys.outer sys.localInv j * cloudWalk V₁ sys.inner

/-- Factorization `sWideStepOp sys χ j = Π̇ * Ġ_j * H̃`. -/
theorem sWideStepOp_eq (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (j : Fin s) :
    sWideStepOp sys χ j =
      liftDiagSign (Fin s → D₁) χ * sWideShiftOp sys.outer sys.localInv j *
        cloudWalk V₁ sys.inner := by
  rfl

/-- Adjoint identity for `sWideStepOp`: `(Π̇ Ġ_j H̃)* = H̃ Ġ_j Π̇`. -/
theorem inner_sWideStepOp_left (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (j : Fin s)
    (x y : EuclideanSpace ℝ (V₁ × (Fin s → D₁))) :
    ⟪sWideStepOp sys χ j x, y⟫ =
      ⟪x, (cloudWalk V₁ sys.inner * sWideShiftOp sys.outer sys.localInv j *
        liftDiagSign (Fin s → D₁) χ) y⟫ := by
  simp only [sWideStepOp, mul_apply_eq_comp]
  rw [inner_liftDiagSign_left, inner_sWideShiftOp_left sys.hasLocalInversion, inner_cloudWalk_left]

/-- Under `|χ v| ≤ 1`, every single-step operator `sWideStepOp sys χ j` is a contraction. -/
theorem norm_sWideStepOp_le_one (sys : SWideSystem V₁ D₁ D₂ s) {χ : V₁ → ℝ}
    (hχ : ∀ v, |χ v| ≤ 1) (j : Fin s) :
    ‖sWideStepOp sys χ j‖ ≤ 1 := by
  rw [sWideStepOp_eq]
  have h12 : ‖liftDiagSign (Fin s → D₁) χ * sWideShiftOp sys.outer sys.localInv j‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (norm_liftDiagSign_le_one hχ)
        (norm_sWideShiftOp_le_one sys.hasLocalInversion j)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul h12 (norm_cloudWalk_le_one sys.inner)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

scoped grind_pattern norm_sWideStepOp_le_one => ‖sWideStepOp sys χ j‖

/-- Contiguous subinterval product `L̇_{(start + len - 1) mod s} * ... * L̇_{start mod s}` of length
`len` starting at cyclic step index `start`. -/
noncomputable def sWideBlockOp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start : ℕ) :
    ℕ → (EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)))
  | 0 => 1
  | len + 1 =>
    sWideStepOp sys χ ⟨(start + len) % s, Nat.mod_lt _ sys.width_pos⟩ *
      sWideBlockOp sys χ start len

/-- A zero-length block operator is the identity. -/
@[simp, scoped grind =]
theorem sWideBlockOp_zero (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start : ℕ) :
    sWideBlockOp sys χ start 0 = 1 := by
  rfl

/-- Extending a block by one step prepends `sWideStepOp` at `(start + len) % s`. -/
theorem sWideBlockOp_succ (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start len : ℕ) :
    sWideBlockOp sys χ start (len + 1) =
      sWideStepOp sys χ ⟨(start + len) % s, Nat.mod_lt _ sys.width_pos⟩ *
        sWideBlockOp sys χ start len := by
  rfl

/-- A length-`1` block is a single `sWideStepOp`. -/
@[simp]
theorem sWideBlockOp_one (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start : ℕ) :
    sWideBlockOp sys χ start 1 =
      sWideStepOp sys χ ⟨start % s, Nat.mod_lt _ sys.width_pos⟩ := by
  simp only [sWideBlockOp_succ, sWideBlockOp_zero, add_zero, mul_one]

/-- Splitting a block of length `a + b` factors it as the upper block of length `b` composed after
the lower block of length `a`. -/
theorem sWideBlockOp_add (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start a b : ℕ) :
    sWideBlockOp sys χ start (a + b) =
      sWideBlockOp sys χ (start + a) b * sWideBlockOp sys χ start a := by
  induction b with
  | zero => simp only [add_zero, sWideBlockOp_zero, one_mul]
  | succ b ih =>
    rw [← Nat.add_assoc, sWideBlockOp_succ, sWideBlockOp_succ, ih, mul_assoc]
    congr 2
    exact Fin.ext (by simp only [Nat.add_assoc])

/-- Shifting `start` by a multiple of the width `s` leaves `sWideBlockOp` unchanged. -/
theorem sWideBlockOp_start_add_mul (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ)
    (start q len : ℕ) :
    sWideBlockOp sys χ (start + q * s) len = sWideBlockOp sys χ start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [sWideBlockOp_succ, sWideBlockOp_succ, ih]
    congr 2
    exact Fin.ext (by
      change (start + q * s + len) % s = (start + len) % s
      rw [Nat.add_right_comm, Nat.add_mul_mod_self_right])

/-- Every contiguous block operator is a contraction whenever `|χ v| ≤ 1`. -/
theorem norm_sWideBlockOp_le_one (sys : SWideSystem V₁ D₁ D₂ s) {χ : V₁ → ℝ}
    (hχ : ∀ v, |χ v| ≤ 1) (start len : ℕ) :
    ‖sWideBlockOp sys χ start len‖ ≤ 1 := by
  induction len with
  | zero =>
    rw [sWideBlockOp_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ len ih =>
    rw [sWideBlockOp_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (norm_sWideStepOp_le_one sys hχ _) ih
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

scoped grind_pattern norm_sWideBlockOp_le_one => ‖sWideBlockOp sys χ start len‖

/-- The `t`-step ordered operator product `L̇_{(t-1) mod s} * ... * L̇_0`. -/
noncomputable def sWideProdOp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)) :=
  sWideBlockOp sys χ 0 t

/-- Unfolding `sWideProdOp` as the block operator starting at `0` of length `t`. -/
theorem sWideProdOp_eq (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (t : ℕ) :
    sWideProdOp sys χ t = sWideBlockOp sys χ 0 t := by
  rfl

/-- The full `s`-step cycle operator `L̇_{s-1} * ... * L̇_0`
[Ta-Shma, Section 4, Theorem 18, pp. 18-19][TaShma2017]. -/
noncomputable def sWideCycleOp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) :
    EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)) :=
  sWideBlockOp sys χ 0 s

/-- Unfolding `sWideCycleOp` as the block operator starting at `0` of length `s`. -/
theorem sWideCycleOp_eq (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) :
    sWideCycleOp sys χ = sWideBlockOp sys χ 0 s := by
  rfl

/-- `sWideProdOp` at `0` is the identity. -/
@[simp, scoped grind =]
theorem sWideProdOp_zero (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) :
    sWideProdOp sys χ 0 = 1 := by
  rfl

/-- `sWideProdOp` at `t + 1` prepends `sWideStepOp` at `t % s`. -/
theorem sWideProdOp_succ (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (t : ℕ) :
    sWideProdOp sys χ (t + 1) =
      sWideStepOp sys χ ⟨t % s, Nat.mod_lt t sys.width_pos⟩ * sWideProdOp sys χ t := by
  simp only [sWideProdOp_eq, sWideBlockOp_succ, Nat.zero_add]

/-- `q` full cycles of length `s` equal the `q`-th power of `sWideCycleOp`. -/
theorem sWideProdOp_mul_width (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (q : ℕ) :
    sWideProdOp sys χ (q * s) = sWideCycleOp sys χ ^ q := by
  induction q with
  | zero => simp only [Nat.zero_mul, sWideProdOp_zero, pow_zero]
  | succ q ih =>
    have hshift : sWideBlockOp sys χ (q * s) s = sWideCycleOp sys χ := by
      simpa only [Nat.zero_add, ← sWideCycleOp_eq] using sWideBlockOp_start_add_mul sys χ 0 q s
    rw [Nat.succ_mul, sWideProdOp_eq, sWideBlockOp_add, Nat.zero_add, hshift, ← sWideProdOp_eq, ih,
      pow_succ']

/-- Cyclic factorization of `sWideProdOp`: any `t`-step product factors into a remainder of
length `t % s` after `t / s` copies of `sWideCycleOp`. -/
theorem sWideProdOp_eq_rem_mul_cycleOp_pow (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (t : ℕ) :
    sWideProdOp sys χ t = sWideProdOp sys χ (t % s) * sWideCycleOp sys χ ^ (t / s) := by
  have hshift : sWideBlockOp sys χ (t / s * s) (t % s) = sWideProdOp sys χ (t % s) := by
    simpa only [Nat.zero_add, ← sWideProdOp_eq] using
      sWideBlockOp_start_add_mul sys χ 0 (t / s) (t % s)
  conv_lhs => rw [← Nat.div_add_mod t s, mul_comm s (t / s)]
  rw [sWideProdOp_eq, sWideBlockOp_add, Nat.zero_add, hshift, ← sWideProdOp_eq,
    sWideProdOp_mul_width]

end StepAndCycleOperators

section ParityIdentity

variable {V₁ D₁ D₂ : Type*} {s : ℕ} [Fintype V₁] [Fintype D₁] [Fintype D₂]

/-- Generalized algebraic parity-walk identity: averaging the product of vertex signs along a
`t`-step `s`-wide walk weighted by any test function `f` at the endpoint equals the uniform
inner product of `(sWideProdOp sys χ t * liftDiagSign _ χ) 1` with `f`. -/
theorem expect_prod_sign_mul_sWideWalkAt_eq_inner (sys : SWideSystem V₁ D₁ D₂ s)
    (χ : V₁ → ℝ) (t : ℕ) (f : V₁ × (Fin s → D₁) → ℝ) :
    (𝔼 p : V₁ × (Fin s → D₁), 𝔼 steps : Fin t → D₂,
      (∏ r : Fin (t + 1), χ (sWidePath sys p steps r)) * f (sWideWalkAt sys p steps t)) =
    𝔼 p : V₁ × (Fin s → D₁),
      ((sWideProdOp sys χ t * liftDiagSign (Fin s → D₁) χ)
        (WithLp.toLp 2 fun _ => (1 : ℝ))).ofLp p * f p := by
  induction t generalizing f with
  | zero =>
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, sWidePath_zero, sWideWalkAt_zero,
      Fintype.expect_unique, sWideProdOp_zero, one_mul, liftDiagSign_apply_ofLp]
  | succ t ih =>
    let j : Fin s := ⟨t % s, Nat.mod_lt t sys.width_pos⟩
    let g : V₁ × (Fin s → D₁) → ℝ := fun q =>
      𝔼 d : D₂,
        χ (sWideTransition sys.outer sys.localInv sys.inner j q d).1 *
          f (sWideTransition sys.outer sys.localInv sys.inner j q d)
    have hlhs :
        (𝔼 p : V₁ × (Fin s → D₁), 𝔼 steps : Fin (t + 1) → D₂,
          (∏ r : Fin (t + 2), χ (sWidePath sys p steps r)) *
            f (sWideWalkAt sys p steps (t + 1))) =
        𝔼 p : V₁ × (Fin s → D₁), 𝔼 u : Fin t → D₂,
          (∏ r : Fin (t + 1), χ (sWidePath sys p u r)) * g (sWideWalkAt sys p u t) := by
      refine expect_congr rfl fun p _ => ?_
      rw [← Fintype.expect_fin_snoc]
      refine expect_congr rfl fun u _ => ?_
      simp only [g, mul_expect]
      refine expect_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_castSucc, mul_assoc]
      simp only [sWidePath_snoc_castSucc, sWidePath_snoc_last, sWideWalkAt_snoc_succ, j]
    have hg : WithLp.toLp 2 g =
        (cloudWalk V₁ sys.inner * sWideShiftOp sys.outer sys.localInv j *
          liftDiagSign (Fin s → D₁) χ) (WithLp.toLp 2 f) := by
      ext q
      simp only [mul_apply_eq_comp, cloudWalk_apply_ofLp, walk_apply, sWideShiftOp_apply_ofLp,
        liftDiagSign_apply_ofLp, g, sWideTransition]
    rw [hlhs, ih g]
    rcases isEmpty_or_nonempty (V₁ × (Fin s → D₁)) with _ | _
    · simp only [univ_eq_empty, expect_empty]
    have hcard : (Fintype.card (V₁ × (Fin s → D₁)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine mul_left_cancel₀ hcard ?_
    set v : EuclideanSpace ℝ (V₁ × (Fin s → D₁)) :=
      (sWideProdOp sys χ t * liftDiagSign (Fin s → D₁) χ) (WithLp.toLp 2 fun _ => (1 : ℝ))
    have hstep : (sWideProdOp sys χ (t + 1) * liftDiagSign (Fin s → D₁) χ)
        (WithLp.toLp 2 fun _ => (1 : ℝ)) = sWideStepOp sys χ j v := by
      simp only [sWideProdOp_succ, mul_assoc, mul_apply_eq_comp, v, j]
    rw [hstep, card_mul_expect_mul_ofLp v (WithLp.toLp 2 g),
      card_mul_expect_mul_ofLp (sWideStepOp sys χ j v) (WithLp.toLp 2 f), hg,
      inner_sWideStepOp_left]

/-- **Exact algebraic parity-walk identity**
[Ta-Shma, Section 4, Theorem 18(2)-(3), pp. 18-19][TaShma2017]: the uniform expectation of the
product of signs `∏ r : Fin (t + 1), χ (sWidePath sys p steps r)` over all starting states `p` and
`t`-step inner labels `steps` equals
`⟪1, (sWideProdOp sys χ t * liftDiagSign _ χ) 1⟫ / |V₁ × (Fin s → D₁)|`. -/
theorem expect_prod_sign_sWidePath_eq_inner [Nonempty V₁] [Nonempty D₁]
    (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (t : ℕ) :
    (𝔼 p : V₁ × (Fin s → D₁), 𝔼 steps : Fin t → D₂,
      ∏ r : Fin (t + 1), χ (sWidePath sys p steps r)) =
    ⟪WithLp.toLp 2 (fun _ : V₁ × (Fin s → D₁) => (1 : ℝ)),
      (sWideProdOp sys χ t * liftDiagSign (Fin s → D₁) χ)
        (WithLp.toLp 2 fun _ => (1 : ℝ))⟫ /
      Fintype.card (V₁ × (Fin s → D₁)) := by
  have h := expect_prod_sign_mul_sWideWalkAt_eq_inner sys χ t (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  have hcard : (Fintype.card (V₁ × (Fin s → D₁)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinner := card_mul_expect_mul_ofLp
    (WithLp.toLp 2 fun _ : V₁ × (Fin s → D₁) => (1 : ℝ))
    ((sWideProdOp sys χ t * liftDiagSign (Fin s → D₁) χ) (WithLp.toLp 2 fun _ => (1 : ℝ)))
  simp only [one_mul] at hinner
  rw [← hinner, mul_div_cancel_left₀ _ hcard]

/-- **Cycle-power norm reduction** [Ta-Shma, Section 4, Theorem 18(4), p. 18][TaShma2017]: for
every sign function `χ : V₁ → ℝ` with `|χ v| ≤ 1` and every `t : ℕ`, the expected sign product
along a uniformly random `t`-step `s`-wide walk is bounded in absolute value by
`‖sWideCycleOp sys χ‖ ^ (t / s)`. -/
theorem abs_expect_prod_sign_sWidePath_le_opNorm_pow (sys : SWideSystem V₁ D₁ D₂ s)
    {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) (t : ℕ) :
    |𝔼 p : V₁ × (Fin s → D₁), 𝔼 steps : Fin t → D₂,
      ∏ r : Fin (t + 1), χ (sWidePath sys p steps r)| ≤
    ‖sWideCycleOp sys χ‖ ^ (t / s) := by
  have h := expect_prod_sign_mul_sWideWalkAt_eq_inner sys χ t (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  refine (abs_expect_apply_one_le_opNorm _).trans ?_
  rw [sWideProdOp_eq_rem_mul_cycleOp_pow]
  have hrem : ‖sWideProdOp sys χ (t % s)‖ ≤ 1 := norm_sWideBlockOp_le_one sys hχ 0 (t % s)
  have hcyc : ‖sWideCycleOp sys χ ^ (t / s)‖ ≤ ‖sWideCycleOp sys χ‖ ^ (t / s) :=
    opNorm_pow_le_pow le_rfl (t / s)
  have hpi : ‖liftDiagSign (Fin s → D₁) χ‖ ≤ 1 := norm_liftDiagSign_le_one hχ
  calc ‖sWideProdOp sys χ (t % s) * sWideCycleOp sys χ ^ (t / s) * liftDiagSign (Fin s → D₁) χ‖
      ≤ ‖sWideProdOp sys χ (t % s) * sWideCycleOp sys χ ^ (t / s)‖ *
          ‖liftDiagSign (Fin s → D₁) χ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖sWideProdOp sys χ (t % s)‖ * ‖sWideCycleOp sys χ ^ (t / s)‖) *
          ‖liftDiagSign (Fin s → D₁) χ‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖sWideCycleOp sys χ‖ ^ (t / s)) * 1 :=
        mul_le_mul (mul_le_mul hrem hcyc (norm_nonneg _) zero_le_one) hpi (norm_nonneg _)
          (by positivity)
    _ = ‖sWideCycleOp sys χ‖ ^ (t / s) := by ring

end ParityIdentity

section Witnesses

/-- Non-vacuity and boundary witness: a concrete `s = 2` `SWideSystem` over `gabberGalil 2` with
`loops` inner cloud satisfies `sWideStep_involutive`, exact identity at `t = 0`, and non-divisible
cycle bound at `t = 3` (`3 / 2 = 1`). -/
private example :
    ∃ sys : SWideSystem (ZMod 2 × ZMod 2) (Fin 4 × Bool) Unit 2,
      (∀ j : Fin 2, Function.Involutive (sWideStep sys.outer sys.localInv j)) ∧
      (∀ χ : ZMod 2 × ZMod 2 → ℝ,
        (𝔼 p : (ZMod 2 × ZMod 2) × (Fin 2 → Fin 4 × Bool), 𝔼 steps : Fin 0 → Unit,
          ∏ r : Fin 1, χ (sWidePath sys p steps r)) =
        ⟪WithLp.toLp 2 (fun _ : (ZMod 2 × ZMod 2) × (Fin 2 → Fin 4 × Bool) => (1 : ℝ)),
          (sWideProdOp sys χ 0 * liftDiagSign (Fin 2 → Fin 4 × Bool) χ)
            (WithLp.toLp 2 fun _ => (1 : ℝ))⟫ /
          Fintype.card ((ZMod 2 × ZMod 2) × (Fin 2 → Fin 4 × Bool))) ∧
      (∀ χ : ZMod 2 × ZMod 2 → ℝ, (∀ v, |χ v| ≤ 1) →
        |𝔼 p : (ZMod 2 × ZMod 2) × (Fin 2 → Fin 4 × Bool), 𝔼 steps : Fin 3 → Unit,
          ∏ r : Fin 4, χ (sWidePath sys p steps r)| ≤ ‖sWideCycleOp sys χ‖) := by
  let sys : SWideSystem (ZMod 2 × ZMod 2) (Fin 4 × Bool) Unit 2 :=
    { outer := gabberGalil 2
      localInv := Prod.map id (!·)
      hasLocalInversion := hasLocalInversion_gabberGalil 2
      inner := loops (Fin 2 → Fin 4 × Bool) Unit
      width_pos := by omega }
  refine ⟨sys, fun j => sWideStep_involutive sys.hasLocalInversion j,
    fun χ => expect_prod_sign_sWidePath_eq_inner sys χ 0, fun χ hχ => ?_⟩
  have hdiv : (3 : ℕ) / 2 = 1 := rfl
  simpa only [hdiv, pow_one] using abs_expect_prod_sign_sWidePath_le_opNorm_pow sys hχ 3

end Witnesses

end Cslib.RotationMap
