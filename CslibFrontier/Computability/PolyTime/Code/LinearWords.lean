/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Code.WordEnumeration
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Computing weights of linear images on a multi-tape machine

Rows are framed lists of field elements. For each fixed finite field, addition
and multiplication are finite dispatches. Word and matrix dimensions vary.
-/

public section

namespace Cslib.Code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Matrix

variable {F X : Type} {k n : ℕ} {e : X ↪ List Bool}

/-- The list of rows of a matrix, with each row in coordinate order. -/
@[expose] def matrixWords (G : Matrix (Fin n) (Fin k) F) : List (List F) :=
  List.ofFn (fun i => List.ofFn (G i))

section Weight

variable [Zero F] [Finite F] [DecidableEq F]

/-- Hamming weight computed on framed words. -/
@[expose] def wordWeight (x : List F) : ℕ := x.countP fun a => decide (a ≠ 0)

omit [Finite F] in
theorem wordWeight_ofFn (x : Fin k → F) : wordWeight (List.ofFn x) = hammingNorm x := by
  simp [wordWeight, List.countP_ofFn, hammingNorm]

theorem wordWeight_polyTime {x : X → List F}
    (hx : ComputableInPolyTime x e (encList (encFinite F))) :
    ComputableInPolyTime (fun p => wordWeight (x p)) e encUnary :=
  countPWithInput hx (finite_cases (branch := fun a _ => decide (a ≠ 0))
    (snd _ (encFinite F)) (fun _ => const _))

end Weight

variable [Field F] [DecidableEq F]

private def innerWord (u v : List F) : F :=
  ((List.range u.length).map fun i => u.getD i 0 * v.getD i 0).sum

omit [DecidableEq F] in
private theorem innerWord_ofFn (u x : Fin k → F) :
    innerWord (List.ofFn u) (List.ofFn x) = u ⬝ᵥ x := by
  rw [innerWord, List.length_ofFn, List.sum_map_range]
  exact Finset.sum_congr rfl fun j _ => by rw [List.getD_ofFn, List.getD_ofFn]

/-- Weight of the product of a list of rows and a column vector. -/
def imageWeight (rows : List (List F)) (x : List F) : ℕ :=
  wordWeight (rows.map fun row => innerWord row x)

theorem imageWeight_matrixWords (G : Matrix (Fin n) (Fin k) F) (x : Fin k → F) :
    imageWeight (matrixWords G) (List.ofFn x) = hammingNorm (G *ᵥ x) := by
  rw [imageWeight, matrixWords, List.map_ofFn, wordWeight_ofFn]
  congr 1
  funext i
  exact innerWord_ofFn (G i) x

omit [DecidableEq F] in
private theorem innerWord_polyTime [Finite F] {u v : X → List F}
    (hu : ComputableInPolyTime u e (encList (encFinite F)))
    (hv : ComputableInPolyTime v e (encList (encFinite F))) :
    ComputableInPolyTime (fun p => innerWord (u p) (v p)) e (encFinite F) := by
  let E := encFinite F
  have hr := unary_range' ((ComputableInPolyTime.length E).comp hu)
  have hi := snd e encUnary
  have hp := (listGetDWithInput (hu.comp (fst e encUnary)) hi 0).prod
    (listGetDWithInput (hv.comp (fst e encUnary)) hi 0)
  have hm := mapWithInput (f := fun p i => (u p).getD i 0 * (v p).getD i 0) hr
    (finite_cases (branch := fun a _ => a.1 * a.2) hp (fun _ => const _ (encOut := E)))
  simp only [innerWord, List.sum_eq_foldl]
  exact foldl_inv (step := (· + ·)) hm (const 0)
    (finite_cases (branch := fun a _ => a.1 + a.2) (id' (encIn := encProd E E))
      (fun _ => const _)) (fun _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) (.const (Nat.card F)) (fun _ a _ => (length_encFinite_lt a).le)

theorem imageWeight_nil (x : List F) : imageWeight [] x = 0 := by
  simp [imageWeight, wordWeight]

theorem imageWeight_cons (u x : Fin k → F) (rows : List (List F)) :
    imageWeight (List.ofFn u :: rows) (List.ofFn x) =
      imageWeight rows (List.ofFn x) + if u ⬝ᵥ x = 0 then 0 else 1 := by
  by_cases hu : u ⬝ᵥ x = 0 <;> simp [imageWeight, wordWeight, innerWord_ofFn, hu]

theorem imageWeight_polyTime [Fintype F] {rows : X → List (List F)} {x : X → List F}
    (hG : ComputableInPolyTime rows e (encCodeRows F))
    (hx : ComputableInPolyTime x e (encList (encFinite F))) :
    ComputableInPolyTime (fun p => imageWeight (rows p) (x p)) e encUnary :=
  wordWeight_polyTime (mapWithInput (f := fun p row => innerWord row (x p)) hG
    (innerWord_polyTime (snd _ _) (hx.comp (fst _ _))))

end Cslib.Code
