/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.RowMatrix
import Mathlib.Tactic.Linarith

/-!
# Polyhedra that a piecewise affine system never leaves

A clocked system with finitely many affine modes: in every clock the state `x` moves to
`A x + B w + c` for some mode `(A, B, c)` whose guard, a polyhedron, contains `x`, and for some
input `w` in a polyhedron. An example is a loop with a comparator, which has one mode for each
decision. This module checks a certificate that the state never leaves a given polyhedron, for
every choice of modes and inputs. Nothing is said about where in the polyhedron the state goes, so
the motion may be chaotic.

For a mode and a face `h ⬝ᵥ x ≤ k` of the region, the condition to check is that
`h ⬝ᵥ (A x + B w + c) ≤ k` follows from the constraints of the region, of the guard and of the
input. A nonnegative combination of the constraints shows it. The certificate has the multipliers,
and the check recomputes the combination by exact arithmetic. By Farkas' lemma such multipliers
exist whenever the constraints are consistent and imply the inequality; this is not used here.

## Main definitions

* `Cslib.LinearAlgebra.HalfSpace`, `Cslib.LinearAlgebra.polyhedron`: a rational linear inequality,
  and the real points that satisfy a list of them.
* `Cslib.LinearAlgebra.HalfSpace.follows`: the check that a combination with given multipliers
  shows an inequality.
* `Cslib.LinearAlgebra.PiecewiseAffine`, `Cslib.LinearAlgebra.PiecewiseAffine.Step`: the system,
  and its transitions.
* `Cslib.LinearAlgebra.InvariantPolyhedronCert`,
  `Cslib.LinearAlgebra.InvariantPolyhedronCert.check`: the certificate and its check.

## Main results

* `Cslib.LinearAlgebra.HalfSpace.dotProduct_le_of_follows`: an accepted combination proves the
  inequality on the polyhedron. It also gives bounds on the region, such as the largest value of a
  coordinate.
* `Cslib.LinearAlgebra.InvariantPolyhedronCert.mem_of_check`: with an accepted certificate, every
  sequence of transitions that starts in the region stays in it for ever.

## Implementation notes

Guards may overlap, and then every mode whose guard holds is covered. This is how a comparator
with an uncertain threshold, or a tie, is written. The guards need not cover the region: a state
outside all guards has no transition, and the statement is about the transitions that exist. That
a system has a transition from every state is for its user to show.

A certificate contains a point of the region and an input that is allowed, and the check rejects a
system without modes. Otherwise the statement could be accepted because it is about nothing. A
rejected certificate says nothing about the system.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- The linear inequality `normal ⬝ᵥ x ≤ bound`. -/
structure HalfSpace where
  /-- The coefficients of the left-hand side. -/
  normal : List ℚ
  /-- The right-hand side. -/
  bound : ℚ

/-- The points of `ℝⁿ` that satisfy all inequalities of the list. -/
@[expose] def polyhedron (n : ℕ) (P : List HalfSpace) : Set (Fin n → ℝ) :=
  {x | ∀ c ∈ P, realOfList n c.normal ⬝ᵥ x ≤ c.bound}

namespace HalfSpace

/-- Whether the combination of the inequalities `P` with the multipliers `w` is
`normal ⬝ᵥ x ≤ b` with `b ≤ bound`, for the inequality `normal ⬝ᵥ x ≤ bound` in `n` unknowns
given by `c`. The multipliers must be nonnegative. The list `w` may be shorter than `P`: the
multipliers of the remaining inequalities are zero. -/
@[expose] def follows (n : ℕ) (P : List HalfSpace) (w : List ℚ) (c : HalfSpace) : Bool :=
  decide (w.length ≤ P.length) && w.all (fun a => decide (0 ≤ a)) &&
    rowsVecMul n w (P.map normal) == c.normal &&
    decide (rowDot w (P.map bound) ≤ c.bound)

/-- **A nonnegative combination proves an inequality** on the whole polyhedron. -/
theorem dotProduct_le_of_follows {n : ℕ} {P : List HalfSpace} {w : List ℚ} {c : HalfSpace}
    (h : follows n P w c = true) {x : Fin n → ℝ} (hx : x ∈ polyhedron n P) :
    realOfList n c.normal ⬝ᵥ x ≤ c.bound := by
  simp only [follows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, hw⟩, hn⟩, hb⟩ := h
  have h0 (j : Fin P.length) : 0 ≤ realOfList P.length w j := by
    have : ∀ a ∈ w.getD j 0 :: w, 0 ≤ a := by
      rw [List.getD_eq_getElem?_getD]
      cases hc : w[(j : ℕ)]? with
      | none => simpa using hw
      | some a => simpa using ⟨hw a (List.mem_of_getElem? hc), hw⟩
    simpa [realOfList, ofList_apply] using this _ (List.mem_cons_self ..)
  have hle : realOfRows P.length n (P.map normal) *ᵥ x ≤ realOfList P.length (P.map bound) :=
    fun j => by
      simpa [mulVec, dotProduct, realOfList, ofLists_apply, ofList_apply,
        List.getD_eq_getElem?_getD] using hx _ (List.getElem_mem j.is_lt)
  calc realOfList n c.normal ⬝ᵥ x
      = realOfList P.length w ⬝ᵥ realOfRows P.length n (P.map normal) *ᵥ x := by
        rw [← hn, realOfList_rowsVecMul n P.length hl, ← dotProduct_mulVec]
    _ ≤ realOfList P.length w ⬝ᵥ realOfList P.length (P.map bound) :=
        dotProduct_le_dotProduct_of_nonneg_left hle h0
    _ = ((rowDot w (P.map bound) : ℚ) : ℝ) := by
        rw [← cast_rowDot_take, List.take_of_length_le hl]
    _ ≤ c.bound := mod_cast hb

end HalfSpace

/-- One mode of a piecewise affine system: the map `x ↦ A x + B w + c`, taken from states in the
polyhedron `guard`. -/
structure AffineMode where
  /-- The rows of the matrix of the state. -/
  A : List (List ℚ)
  /-- The rows of the matrix of the input. -/
  B : List (List ℚ)
  /-- The constant term. -/
  c : List ℚ
  /-- The states from which the mode can be taken. -/
  guard : List HalfSpace

/-- The next state of the mode for the state `x` and the input `w`. -/
@[expose] noncomputable def AffineMode.next (m : AffineMode) (n p : ℕ) (x : Fin n → ℝ)
    (w : Fin p → ℝ) : Fin n → ℝ :=
  realOfRows n n m.A *ᵥ x + realOfRows n p m.B *ᵥ w + realOfList n m.c

/-- A clocked system with finitely many affine modes and inputs in a polyhedron. The numbers `n` of
states and `p` of inputs are arguments of the functions below. -/
structure PiecewiseAffine where
  /-- The modes. -/
  modes : List AffineMode
  /-- The inequalities that every input satisfies. -/
  input : List HalfSpace

namespace PiecewiseAffine

/-- `x` can move to `x'` in one clock: by some mode whose guard contains `x`, with some input. -/
@[expose] def Step (S : PiecewiseAffine) (n p : ℕ) (x x' : Fin n → ℝ) : Prop :=
  ∃ m ∈ S.modes, x ∈ polyhedron n m.guard ∧ ∃ w ∈ polyhedron p S.input, x' = m.next n p x w

/-- Whether the lists of the system have the shapes of `n` states and `p` inputs, and there is a
mode. -/
@[expose] def wellFormed (S : PiecewiseAffine) (n p : ℕ) : Bool :=
  !S.modes.isEmpty && S.input.all (·.normal.length == p) &&
    S.modes.all fun m => isShape n n m.A && isShape n p m.B && m.c.length == n &&
      m.guard.all (·.normal.length == n)

end PiecewiseAffine

/-- An untrusted certificate that a system never leaves the polyhedron `region`. -/
structure InvariantPolyhedronCert where
  /-- The inequalities of the region. -/
  region : List HalfSpace
  /-- A point of the region. -/
  start : List ℚ
  /-- An input that is allowed. -/
  input : List ℚ
  /-- For every mode and every inequality of the region, the multipliers of the inequalities of the
  region, of the guard and of the input, in this order. -/
  mult : List (List (List ℚ))

namespace InvariantPolyhedronCert

variable (c : InvariantPolyhedronCert) (S : PiecewiseAffine) (n p : ℕ)

/-- The inequalities that hold in a clock with the mode `m`, on the state followed by the input. -/
@[expose] def constraints (m : AffineMode) : List HalfSpace :=
  (c.region ++ m.guard).map (fun h => ⟨h.normal ++ List.replicate p 0, h.bound⟩) ++
    S.input.map fun h => ⟨List.replicate n 0 ++ h.normal, h.bound⟩

/-- The inequality `h` for the next state of the mode `m`, as one on the state followed by the
input. -/
@[expose] def pullback (m : AffineMode) (h : HalfSpace) : HalfSpace :=
  ⟨rowsVecMul n h.normal m.A ++ rowsVecMul p h.normal m.B, h.bound - rowDot h.normal m.c⟩

/-- Whether `c` certifies that the system `S`, with `n` states and `p` inputs, never leaves the
region: all vectors and matrices have the right shapes, `start` is in the region and `input` is
allowed, and for every mode the multipliers, one list for each inequality of the region, show that
inequality for the next state. -/
@[expose] def check : Bool :=
  S.wellFormed n p && c.region.all (·.normal.length == n) &&
    c.start.length == n && c.input.length == p &&
    c.region.all (fun h => decide (rowDot h.normal c.start ≤ h.bound)) &&
    S.input.all (fun h => decide (rowDot h.normal c.input ≤ h.bound)) &&
    c.mult.length == S.modes.length &&
    (S.modes.zip c.mult).all fun (m, W) =>
      let P := c.constraints S n p m
      W.length == c.region.length &&
        (c.region.zip W).all fun (h, w) => HalfSpace.follows (n + p) P w (pullback n p m h)

variable {c S n p}

private theorem exists_mem_zip {α β : Type*} {l : List α} {l' : List β}
    (hl : l'.length = l.length) {a : α} (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip l' := by
  rw [← List.map_fst_zip hl.ge, List.mem_map] at ha
  obtain ⟨⟨_, b⟩, hb, rfl⟩ := ha
  exact ⟨b, hb⟩

/-- The state followed by the input, as one vector. -/
private abbrev join (x : Fin n → ℝ) (w : Fin p → ℝ) : Fin (n + p) → ℝ :=
  Sum.elim x w ∘ finSumFinEquiv.symm

private theorem dotProduct_join {a : List ℚ} (ha : a.length = n) (b : List ℚ) (x : Fin n → ℝ)
    (w : Fin p → ℝ) : realOfList (n + p) (a ++ b) ⬝ᵥ join x w =
      realOfList n a ⬝ᵥ x + realOfList p b ⬝ᵥ w := by
  have : realOfList (n + p) (a ++ b) = join (realOfList n a) (realOfList p b) := by
    funext i
    rw [realOfList, ofList_append ha]
    simp only [join, Function.comp_apply]
    cases finSumFinEquiv.symm i <;> rfl
  rw [this, join, join, comp_equiv_dotProduct_comp_equiv, sumElim_dotProduct_sumElim]

private theorem realOfList_replicate (k : ℕ) : realOfList k (List.replicate k 0) = 0 := by
  funext i
  simp [realOfList]

/-- What the pulled-back inequality says about the next state. -/
private theorem dotProduct_next {m : AffineMode} {h : HalfSpace} (hh : h.normal.length = n)
    (x : Fin n → ℝ) (w : Fin p → ℝ) : realOfList n h.normal ⬝ᵥ m.next n p x w =
      realOfList (n + p) (pullback n p m h).normal ⬝ᵥ join x w +
        ((rowDot h.normal m.c : ℚ) : ℝ) := by
  have hc := cast_rowDot_take n h.normal m.c
  rw [List.take_of_length_le hh.le] at hc
  rw [pullback, dotProduct_join (length_rowsVecMul _ _ _), realOfList_rowsVecMul n n hh.le,
    realOfList_rowsVecMul p n hh.le, hc, AffineMode.next, dotProduct_add, dotProduct_add,
    dotProduct_mulVec, dotProduct_mulVec]

/-- The polyhedron of the region contains the point `start`. -/
theorem start_mem (h : c.check S n p = true) : realOfList n c.start ∈ polyhedron n c.region := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro f hf
  rw [← cast_rowDot_take, List.take_of_length_le (h.1.1.1.1.1.1.2 f hf).le]
  exact_mod_cast h.1.1.1.2 f hf

/-- There is an input that is allowed. -/
theorem input_mem (h : c.check S n p = true) : realOfList p c.input ∈ polyhedron p S.input := by
  simp only [check, PiecewiseAffine.wellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  intro f hf
  rw [← cast_rowDot_take, List.take_of_length_le (h.1.1.1.1.1.1.1.1.2 f hf).le]
  exact_mod_cast h.1.1.2 f hf

/-- **One clock stays in the region**, for every mode whose guard holds and every input. -/
theorem mem_of_step (h : c.check S n p = true) {x x' : Fin n → ℝ} (hx : x ∈ polyhedron n c.region)
    (hs : S.Step n p x x') : x' ∈ polyhedron n c.region := by
  simp only [check, PiecewiseAffine.wellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hm⟩, hr⟩, -⟩, -⟩, -⟩, -⟩, hl⟩, H⟩ := h
  obtain ⟨m, hmem, hg, w, hw, rfl⟩ := hs
  obtain ⟨W, hW⟩ := exists_mem_zip hl hmem
  obtain ⟨hWl, hf⟩ := H _ hW
  intro f hfm
  obtain ⟨v, hv⟩ := exists_mem_zip hWl hfm
  have hx' : join x w ∈ polyhedron (n + p) (c.constraints S n p m) := by
    simp only [polyhedron, constraints, Set.mem_ofPred_eq, List.mem_append, List.mem_map]
    rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · have hlen : k.normal.length = n := hk.elim (hr k) ((hm m hmem).2 k)
      rw [dotProduct_join hlen, realOfList_replicate, zero_dotProduct, add_zero]
      exact hk.elim (hx k) (hg k)
    · rw [dotProduct_join (List.length_replicate ..), realOfList_replicate, zero_dotProduct,
        zero_add]
      exact hw k hk
  have key := HalfSpace.dotProduct_le_of_follows (hf _ hv) hx'
  rw [dotProduct_next (hr f hfm)]
  simp only [pullback, Rat.cast_sub] at key ⊢
  linarith

/-- **The system never leaves the region**: every sequence of transitions that starts in it stays
in it for ever. -/
theorem mem_of_check (h : c.check S n p = true) {x : ℕ → Fin n → ℝ}
    (h0 : x 0 ∈ polyhedron n c.region) (hs : ∀ t, S.Step n p (x t) (x (t + 1))) (t : ℕ) :
    x t ∈ polyhedron n c.region := by
  induction t with
  | zero => exact h0
  | succ t ih => exact mem_of_step h ih (hs t)

end InvariantPolyhedronCert

end Cslib.LinearAlgebra
