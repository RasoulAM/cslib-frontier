/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.Sort
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Matrix.OfLists
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Kernel-checked adjugates of matrices of multivariate polynomials

The resolvent check of `CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate` checks
`(s I - A) Y (s) = χ (s) I` for a rational matrix `A`, so that `(s I - A)⁻¹ = Y (s) / χ (s)`
wherever `χ (s) ≠ 0`. This module checks the same kind of identity, `M Y = D I`, for a square
matrix `M` whose entries are **multivariate** polynomials over `ℚ`, with a certificate `Y` and
`D` of the same kind. The motivating case is the pencil `s E (p) - F (p)` of a circuit whose
component values `p` are symbols: the variables are the Laplace variable `s` and the components.

## Polynomials as term lists

A `Cslib.LinearAlgebra.SymPoly` is a list of terms (`SymPoly.Term`), each a monomial `vars` (a
list of variable indices, with repetitions) and a rational coefficient `coeff`. Its meaning is
the polynomial `SymPoly.toMvPolynomial P : MvPolynomial ℕ ℚ`, and its value at `v : ℕ → K` in
any commutative `ℚ`-algebra `K` is `SymPoly.eval v P`, the evaluation of that polynomial.
Products (`SymPoly.mul`, which multiplies monomials by inserting variables with
`List.insertSorted`, the kernel-evaluable `List.orderedInsert`) and sums (`++`) are computed
term by term.

By convention the variable list of a monomial is **sorted** (`[0, 2, 2]` for `x₀ x₂²`); `mul`
keeps sorted lists sorted. `SymPoly.normalize` sorts the terms by a numeric key of their
variable lists (`SymPoly.normalize.key`, the exponent vector packed in base `64`) and, where keys
are equal, by core's lexicographic `List.lex`, with a natural bottom-up merge sort. It adds terms
whose variable lists are equal **as written** as soon as two runs meet, and drops zero sums. For
`n` terms it makes `O(n log n)` comparisons of keys; terms with equal keys also compare their
variable lists. `List.sortBy` followed by one pass that adds equal neighbours computes the same
result, but keeps all `n` terms until the end; products of polynomials repeat each monomial many
times, so merging early saves the kernel time and memory.

`SymPoly.isZero P`, whether `normalize P` is empty, is a **sound zero check**: `isZero P` implies
that `P` is the zero polynomial (`SymPoly.toMvPolynomial_eq_zero_of_isZero`), and only that is
proved. It may reject the zero polynomial: `[⟨[0, 1], 1⟩, ⟨[1, 0], -1⟩]` is zero but fails the
check, because its two variable lists differ as written. A failed check proves nothing.

## The adjugate check

`Cslib.LinearAlgebra.adjCheck N M Y D` checks, for `N × N` matrices `M` and `Y` of term lists
given by their rows, that every entry of `M Y - D I` passes the zero check. It reads `M` and `Y`
at the given dimension `N`: a missing row or entry is the zero polynomial, and rows and entries
beyond `N` are ignored (as in `Cslib.LinearAlgebra.SymPoly.evalRows`). Acceptance gives
`M (v) Y (v) = D (v) I` at every point `v` of every commutative `ℚ`-algebra
(`Cslib.LinearAlgebra.adjCheck_mul`), and, in a field, at every point with `D (v) ≠ 0`, that
`M (v)` is invertible with inverse `Y (v) / D (v)` (`Cslib.LinearAlgebra.adjCheck_inv`).
`D` need not be the determinant of `M`; the check pins down only the identity.

## Main definitions

* `Cslib.LinearAlgebra.SymPoly.Term`, `Cslib.LinearAlgebra.SymPoly`, `SymPoly.toMvPolynomial`,
  `SymPoly.eval`, `SymPoly.mul`, `SymPoly.normalize`, `SymPoly.isZero`, `SymPoly.isZeroImpl`.
* `Cslib.LinearAlgebra.SymPoly.evalRows`: the matrix of values of rows of term lists.
* `Cslib.LinearAlgebra.adjCheck`, `Cslib.LinearAlgebra.adjCheckImpl`.

## Main results

* `Cslib.LinearAlgebra.SymPoly.toMvPolynomial_mul`, `toMvPolynomial_normalize`,
  `toMvPolynomial_eq_zero_of_isZero`, `toMvPolynomial_eq_of_isZero_sub`,
  `SymPoly.isZero_eq_isZeroImpl`.
* `Cslib.LinearAlgebra.adjCheck_mul`, `Cslib.LinearAlgebra.adjCheck_inv`,
  `Cslib.LinearAlgebra.adjCheck_eq_adjCheckImpl`.
-/

public section

open Matrix MvPolynomial Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-- A term of a `SymPoly`: a monomial and its coefficient. -/
structure SymPoly.Term where
  /-- The monomial, as the list of its variables with repetitions, sorted by convention
  (`[0, 2, 2]` is `x₀ x₂²`). -/
  vars : List ℕ
  /-- The coefficient. -/
  coeff : ℚ

/-- A multivariate polynomial over `ℚ` in the variables `0, 1, 2, …`, as a list of terms
(`SymPoly.Term`). Equal monomials may occur more than once. -/
abbrev SymPoly := List SymPoly.Term

namespace SymPoly

/-- The polynomial of a term list. -/
@[expose] noncomputable def toMvPolynomial (P : SymPoly) : MvPolynomial ℕ ℚ :=
  (P.map fun t => C t.coeff * (t.vars.map X).prod).sum

/-- The value of a term list at the point `v`, in a commutative `ℚ`-algebra. -/
@[expose] noncomputable def eval {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)
    (P : SymPoly) : K :=
  aeval v P.toMvPolynomial

/-- The constant `c` (the empty list for `0`). -/
@[expose] def const (c : ℚ) : SymPoly := if c = 0 then [] else [⟨[], c⟩]

/-- The variable `i`. -/
@[expose] def var (i : ℕ) : SymPoly := [⟨[i], 1⟩]

/-- The multiple `c P`. -/
@[expose] def scale (c : ℚ) (P : SymPoly) : SymPoly :=
  P.map fun t => { t with coeff := c * t.coeff }

/-- The product, term by term. -/
@[expose] def mul (P Q : SymPoly) : SymPoly :=
  P.flatMap fun t => Q.map fun u => ⟨mergeVars t.vars u.vars, t.coeff * u.coeff⟩
where
  /-- The product of two sorted monomials, sorted: the variables of `xs` inserted into `ys` by
  `List.insertSorted`, which is `List.orderedInsert (· ≤ ·)` with a body the kernel can evaluate
  in a module that imports this one. -/
  mergeVars (xs ys : List ℕ) : List ℕ := xs.foldr List.insertSorted ys

/-- The normal form: terms sorted by `normalize.le` with a natural bottom-up merge sort (starting
from the runs of increasing keys), terms with equal variable lists (as written) added, zero
coefficients dropped. -/
@[expose] def normalize (P : SymPoly) : SymPoly :=
  (mergeAll P.length (runs ((P.filter fun t => t.coeff ≠ 0).map fun t => (key t.vars, t)))).map
    Prod.snd
where
  /-- The sort key of a variable list: its exponent vector packed in base `64`, `∑ 64 ^ v`.
  Multiplying monomials adds keys, so a product of a term with a key-sorted list is key-sorted
  (a run of the merge sort). Different variable lists can share a key: an exponent of `64` or more
  carries (`x₀ ^ 64` and `x₁`), and so do two orders of the same variables. -/
  key (vs : List ℕ) : ℕ := vs.foldl (fun a v => a + 64 ^ v) 0
  /-- The order of keyed terms: by key and, where keys are equal, by `List.lex` on the variable
  lists, so that a third list with the same key cannot separate two equal ones. -/
  le (x y : ℕ × Term) : Bool :=
    Nat.blt x.1 y.1 || (Nat.beq x.1 y.1 && !y.2.vars.lex x.2.vars)
  /-- Merge two keyed term lists sorted by `le`, adding terms with equal key and variable list and
  dropping zero sums; `n` is fuel (the sum of the lengths suffices). -/
  merge : ℕ → List (ℕ × Term) → List (ℕ × Term) → List (ℕ × Term)
    | 0, xs, ys => xs ++ ys
    | _ + 1, [], ys => ys
    | _ + 1, x :: xs, [] => x :: xs
    | n + 1, x :: xs, y :: ys =>
      if x.1 = y.1 ∧ x.2.vars = y.2.vars then
        (if x.2.coeff + y.2.coeff = 0 then merge n xs ys
          else (x.1, ⟨x.2.vars, x.2.coeff + y.2.coeff⟩) :: merge n xs ys)
      else if le x y then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys
  /-- The maximal runs of strictly increasing keys, the natural start of the merge sort. -/
  runs : List (ℕ × Term) → List (List (ℕ × Term))
    | [] => []
    | x :: xs =>
      match runs xs with
      | (y :: r) :: rs => if x.1 < y.1 then (x :: y :: r) :: rs else [x] :: (y :: r) :: rs
      | rs => [x] :: rs
  /-- One round of the merge sort: merge neighbouring runs. -/
  mergePairs : List (List (ℕ × Term)) → List (List (ℕ × Term))
    | a :: b :: rest => merge (a.length + b.length) a b :: mergePairs rest
    | l => l
  /-- Rounds of `mergePairs` until one run is left; `n` is fuel. -/
  mergeAll : ℕ → List (List (ℕ × Term)) → List (ℕ × Term)
    | 0, ls => ls.flatten
    | _ + 1, [] => []
    | _ + 1, [a] => a
    | n + 1, a :: b :: rest => mergeAll n (mergePairs (a :: b :: rest))

/-- **The sound zero check**: whether the normal form is empty; then `P` is the zero polynomial
(`toMvPolynomial_eq_zero_of_isZero`). Variable lists are compared as written, so the check can
reject the zero polynomial when they are not sorted (`[⟨[0, 1], 1⟩, ⟨[1, 0], -1⟩]`). -/
@[expose] def isZero (P : SymPoly) : Bool := (normalize P).isEmpty

@[simp] theorem toMvPolynomial_nil : toMvPolynomial [] = 0 := rfl

theorem toMvPolynomial_cons (t : Term) (P : SymPoly) :
    toMvPolynomial (t :: P) = C t.coeff * (t.vars.map X).prod + toMvPolynomial P := by
  simp [toMvPolynomial]

@[simp] theorem toMvPolynomial_append (P Q : SymPoly) :
    toMvPolynomial (P ++ Q) = toMvPolynomial P + toMvPolynomial Q := by
  simp [toMvPolynomial]

@[simp] theorem toMvPolynomial_const (c : ℚ) : toMvPolynomial (const c) = C c := by
  unfold const
  split_ifs with h <;> simp [toMvPolynomial, h]

@[simp] theorem toMvPolynomial_var (i : ℕ) : toMvPolynomial (var i) = X i := by
  simp [toMvPolynomial, var]

@[simp] theorem toMvPolynomial_scale (c : ℚ) (P : SymPoly) :
    toMvPolynomial (scale c P) = C c * toMvPolynomial P := by
  induction P with
  | nil => simp [scale]
  | cons t P ih =>
    simp only [scale, List.map_cons] at ih ⊢
    rw [toMvPolynomial_cons, toMvPolynomial_cons, ih, map_mul]
    ring

private theorem mergeVars_perm (xs ys : List ℕ) : (mul.mergeVars xs ys).Perm (xs ++ ys) := by
  induction xs with
  | nil => simp [mul.mergeVars]
  | cons x xs ih =>
    simp only [mul.mergeVars, List.foldr_cons] at ih ⊢
    rw [List.insertSorted_eq_orderedInsert]
    exact (List.perm_orderedInsert _ x _).trans (ih.cons x)

private theorem toMvPolynomial_map_mul (t : Term) (Q : SymPoly) :
    toMvPolynomial (Q.map fun u => ⟨mul.mergeVars t.vars u.vars, t.coeff * u.coeff⟩) =
      C t.coeff * (t.vars.map X).prod * toMvPolynomial Q := by
  induction Q with
  | nil => simp
  | cons u Q ih =>
    rw [List.map_cons, toMvPolynomial_cons, ih, toMvPolynomial_cons, mul_add,
      ((mergeVars_perm t.vars u.vars).map X).prod_eq, List.map_append, List.prod_append, map_mul]
    ring

/-- `mul` computes the product. -/
@[simp] theorem toMvPolynomial_mul (P Q : SymPoly) :
    toMvPolynomial (mul P Q) = toMvPolynomial P * toMvPolynomial Q := by
  induction P with
  | nil => simp [mul]
  | cons t P ih =>
    simp only [mul, List.flatMap_cons, toMvPolynomial_append] at ih ⊢
    rw [ih, toMvPolynomial_cons, add_mul, toMvPolynomial_map_mul]

/-- The sum of an additive term valuation over a keyed term list. -/
private abbrev keyedSum {M : Type*} [AddCommMonoid M] (f : Term → M) (l : List (ℕ × Term)) : M :=
  (l.map fun x => f x.2).sum

private theorem keyedSum_merge {M : Type*} [AddCommMonoid M] (f : Term → M)
    (h0 : ∀ vs, f ⟨vs, 0⟩ = 0) (hadd : ∀ vs a b, f ⟨vs, a + b⟩ = f ⟨vs, a⟩ + f ⟨vs, b⟩) :
    ∀ (n : ℕ) (xs ys : List (ℕ × Term)),
      keyedSum f (normalize.merge n xs ys) = keyedSum f xs + keyedSum f ys
  | 0, xs, ys => by simp [normalize.merge, keyedSum]
  | _ + 1, [], ys => by simp [normalize.merge, keyedSum]
  | _ + 1, x :: xs, [] => by simp [normalize.merge, keyedSum]
  | n + 1, (kx, ⟨vx, cx⟩) :: xs, (ky, ⟨vy, cy⟩) :: ys => by
    unfold normalize.merge
    split_ifs with h₁ h₂ h₃
    · obtain ⟨_, rfl⟩ := h₁
      simp only [keyedSum, List.map_cons, List.sum_cons, keyedSum_merge f h0 hadd n]
      have hxy : f ⟨vx, cx⟩ + f ⟨vx, cy⟩ = 0 := by rw [← hadd, h₂, h0]
      rw [add_add_add_comm, hxy, zero_add]
    · obtain ⟨_, rfl⟩ := h₁
      simp only [keyedSum, List.map_cons, List.sum_cons, keyedSum_merge f h0 hadd n, hadd]
      rw [add_add_add_comm]
    · simp only [keyedSum, List.map_cons, List.sum_cons, keyedSum_merge f h0 hadd n, add_assoc]
    · simp only [keyedSum, List.map_cons, List.sum_cons, keyedSum_merge f h0 hadd n]
      rw [add_left_comm]

private theorem keyedSum_mergePairs {M : Type*} [AddCommMonoid M] (f : Term → M)
    (h0 : ∀ vs, f ⟨vs, 0⟩ = 0) (hadd : ∀ vs a b, f ⟨vs, a + b⟩ = f ⟨vs, a⟩ + f ⟨vs, b⟩) :
    ∀ ls : List (List (ℕ × Term)),
      ((normalize.mergePairs ls).map (keyedSum f)).sum = (ls.map (keyedSum f)).sum
  | a :: b :: rest => by
    simp only [normalize.mergePairs, List.map_cons, List.sum_cons, keyedSum_merge f h0 hadd,
      keyedSum_mergePairs f h0 hadd rest, add_assoc]
  | [] => rfl
  | [_] => rfl

private theorem keyedSum_mergeAll {M : Type*} [AddCommMonoid M] (f : Term → M)
    (h0 : ∀ vs, f ⟨vs, 0⟩ = 0) (hadd : ∀ vs a b, f ⟨vs, a + b⟩ = f ⟨vs, a⟩ + f ⟨vs, b⟩) :
    ∀ (n : ℕ) (ls : List (List (ℕ × Term))),
      keyedSum f (normalize.mergeAll n ls) = (ls.map (keyedSum f)).sum
  | 0, ls => by
    simp only [normalize.mergeAll, keyedSum, List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  | _ + 1, [] => rfl
  | _ + 1, [a] => by simp [normalize.mergeAll]
  | n + 1, a :: b :: rest => by
    rw [normalize.mergeAll, keyedSum_mergeAll f h0 hadd n, keyedSum_mergePairs f h0 hadd]

private theorem keyedSum_runs {M : Type*} [AddCommMonoid M] (f : Term → M) :
    ∀ l : List (ℕ × Term), ((normalize.runs l).map (keyedSum f)).sum = keyedSum f l
  | [] => rfl
  | x :: xs => by
    have ih := keyedSum_runs f xs
    unfold normalize.runs
    split
    · rename_i y r rs h
      rw [h] at ih
      split_ifs <;> simp only [keyedSum, List.map_cons, List.sum_cons] at ih ⊢ <;>
        rw [← ih] <;> simp [add_assoc]
    · simp [keyedSum, ih]

private theorem keyedSum_keys {M : Type*} [AddCommMonoid M] (f : Term → M)
    (h0 : ∀ vs, f ⟨vs, 0⟩ = 0) (P : SymPoly) :
    keyedSum f ((P.filter fun t => t.coeff ≠ 0).map fun t => (normalize.key t.vars, t)) =
      (P.map f).sum := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases ht : t.coeff = 0
    · rcases t with ⟨vs, c⟩
      simp only at ht
      subst ht
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, ih, List.map_cons, List.sum_cons, h0, zero_add]
    · simp only [List.filter_cons, ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, keyedSum, List.sum_cons] at ih ⊢
      rw [ih]

private theorem termSum_normalize {M : Type*} [AddCommMonoid M] (f : Term → M)
    (h0 : ∀ vs, f ⟨vs, 0⟩ = 0) (hadd : ∀ vs a b, f ⟨vs, a + b⟩ = f ⟨vs, a⟩ + f ⟨vs, b⟩)
    (P : SymPoly) : ((normalize P).map f).sum = (P.map f).sum := by
  have hmap : ((normalize P).map f).sum =
      keyedSum f (normalize.mergeAll P.length (normalize.runs
        ((P.filter fun t => t.coeff ≠ 0).map fun t => (normalize.key t.vars, t)))) := by
    simp [normalize, keyedSum, List.map_map, Function.comp_def]
  rw [hmap, keyedSum_mergeAll f h0 hadd, keyedSum_runs, keyedSum_keys f h0]

/-- `normalize` keeps the polynomial. -/
@[simp] theorem toMvPolynomial_normalize (P : SymPoly) :
    toMvPolynomial (normalize P) = toMvPolynomial P :=
  termSum_normalize (fun t => C t.coeff * (t.vars.map X).prod)
    (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]) P

/-- Total coefficient of terms whose variable list equals `vs` as written. -/
private def coeffSum (vs : List ℕ) (P : SymPoly) : ℚ :=
  (P.map fun t => if t.vars = vs then t.coeff else 0).sum

/-- The `(key, vars)` comparison key of a keyed term. -/
private abbrev termKey (x : ℕ × Term) : ℕ × List ℕ := (x.1, x.2.vars)

private theorem keyLt_of_ne {x y : ℕ × Term} (hne : ¬(x.1 = y.1 ∧ x.2.vars = y.2.vars)) :
    if normalize.le x y then Prod.Lex (· < ·) (· < ·) (termKey x) (termKey y)
    else Prod.Lex (· < ·) (· < ·) (termKey y) (termKey x) := by
  have htri := lt_trichotomy x.2.vars y.2.vars
  have hlex := List.lex_eq_true_iff_lex (l₁ := y.2.vars) (l₂ := x.2.vars) (· < ·)
  simp only [decide_eq_true_eq, List.lex_lt] at hlex
  simp only [normalize.le, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq,
    Nat.beq_eq, Prod.lex_iff]
  split_ifs <;> grind

/-- Invariant on sorted runs produced inside `normalize`. -/
private def ValidRun (l : List (ℕ × Term)) : Prop :=
  (l.map termKey).Pairwise (Prod.Lex (· < ·) (· < ·)) ∧
    ∀ x ∈ l, x.1 = normalize.key x.2.vars ∧ x.2.coeff ≠ 0

private theorem validRun_merge : ∀ (n : ℕ) (xs ys : List (ℕ × Term)),
    xs.length + ys.length ≤ n → ValidRun xs → ValidRun ys →
      ValidRun (normalize.merge n xs ys) ∧
        ∀ k ∈ (normalize.merge n xs ys).map termKey,
          k ∈ xs.map termKey ∨ k ∈ ys.map termKey
  | 0, xs, ys, hn, _, _ => by cases xs <;> cases ys <;> simp_all [normalize.merge, ValidRun]
  | _ + 1, [], ys, _, _, hy => ⟨hy, fun _ hk => Or.inr hk⟩
  | _ + 1, x :: xs, [], _, hx, _ => ⟨hx, fun _ hk => Or.inl hk⟩
  | n + 1, x :: xs, y :: ys, hn, hx, hy => by
    have hxsV : ValidRun xs := ⟨(List.pairwise_cons.1 hx.1).2, fun z hz => hx.2 z (by grind)⟩
    have hysV : ValidRun ys := ⟨(List.pairwise_cons.1 hy.1).2, fun z hz => hy.2 z (by grind)⟩
    unfold normalize.merge
    split_ifs with heq hc hle
    · have := validRun_merge n xs ys (by grind) hxsV hysV
      grind
    · have := validRun_merge n xs ys (by grind) hxsV hysV
      have hxy : termKey x = termKey y := Prod.ext heq.1 heq.2
      simp only [ValidRun, List.map_cons, List.pairwise_cons, List.mem_cons] at hx hy this ⊢
      grind
    · have hxy := keyLt_of_ne heq
      have := validRun_merge n xs (y :: ys) (by grind) hxsV hy
      simp only [ValidRun, List.map_cons, List.pairwise_cons, List.mem_cons, hle, ↓reduceIte]
        at hx hy hxy this ⊢
      grind [-Prod.lex_iff, @Prod.Lex.trans ℕ (List ℕ) (· < ·) (· < ·)]
    · have hyx := keyLt_of_ne heq
      have := validRun_merge n (x :: xs) ys (by grind) hx hysV
      simp only [ValidRun, List.map_cons, List.pairwise_cons, List.mem_cons, hle]
        at hx hy hyx this ⊢
      grind [-Prod.lex_iff, @Prod.Lex.trans ℕ (List ℕ) (· < ·) (· < ·)]

private theorem validRun_runs : ∀ l : List (ℕ × Term),
    (∀ x ∈ l, x.1 = normalize.key x.2.vars ∧ x.2.coeff ≠ 0) →
      (∀ r ∈ normalize.runs l, ValidRun r) ∧ (normalize.runs l).length ≤ l.length
  | [], _ => by simp [normalize.runs]
  | x :: xs, hl => by
    obtain ⟨ihV, ihL⟩ := validRun_runs xs fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hsingle : ValidRun [x] := ⟨by simp, by simp [hl x List.mem_cons_self]⟩
    unfold normalize.runs
    split
    · rename_i y r rs h
      rw [h] at ihV ihL
      split_ifs with hxy
      · have h1 := ihV (y :: r) List.mem_cons_self
        have h2 := hl x List.mem_cons_self
        refine ⟨List.forall_mem_cons.2 ⟨?_, fun u hu => ihV u (List.mem_cons_of_mem _ hu)⟩,
          by grind⟩
        simp only [ValidRun, List.map_cons, List.pairwise_cons, List.mem_cons] at h1 ⊢
        grind
      · exact ⟨List.forall_mem_cons.2 ⟨hsingle, ihV⟩, by grind⟩
    · exact ⟨List.forall_mem_cons.2 ⟨hsingle, ihV⟩, by grind⟩

private theorem validRun_mergePairs : ∀ ls : List (List (ℕ × Term)),
    (∀ r ∈ ls, ValidRun r) →
      (∀ r ∈ normalize.mergePairs ls, ValidRun r) ∧
        (normalize.mergePairs ls).length ≤ ls.length ∧
        (2 ≤ ls.length → (normalize.mergePairs ls).length < ls.length)
  | [] => fun _ => by simp [normalize.mergePairs]
  | [a] => fun h => ⟨h, le_rfl, fun h2 => by simp at h2⟩
  | a :: b :: rest => fun h => by
    obtain ⟨ihV, ihL, _⟩ := validRun_mergePairs rest fun r hr =>
      h r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    exact ⟨List.forall_mem_cons.2 ⟨(validRun_merge (a.length + b.length) a b le_rfl
      (h a List.mem_cons_self) (h b (List.mem_cons_of_mem _ List.mem_cons_self))).1, ihV⟩,
      by grind [normalize.mergePairs], fun _ => by grind [normalize.mergePairs]⟩

private theorem validRun_mergeAll : ∀ (n : ℕ) (ls : List (List (ℕ × Term))),
    ls.length ≤ n → (∀ r ∈ ls, ValidRun r) → ValidRun (normalize.mergeAll n ls)
  | 0, ls, hn, _ => by cases ls <;> simp_all [normalize.mergeAll, ValidRun]
  | _ + 1, [], _, _ => by simp [normalize.mergeAll, ValidRun]
  | _ + 1, [a], _, h => h a List.mem_cons_self
  | n + 1, a :: b :: rest, hn, h => by
    obtain ⟨hV, _, hlt⟩ := validRun_mergePairs (a :: b :: rest) h
    exact validRun_mergeAll n _ (Nat.lt_succ_iff.1 ((hlt (by simp)).trans_le hn)) hV

private theorem isZero_iff (P : SymPoly) : isZero P = true ↔ ∀ vs : List ℕ, coeffSum vs P = 0 := by
  have hsum : ∀ vs, coeffSum vs (normalize P) = coeffSum vs P := fun vs =>
    termSum_normalize (fun t => if t.vars = vs then t.coeff else 0)
      (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp) P
  refine ⟨fun h vs => by simpa [List.isEmpty_iff.1 h, coeffSum] using (hsum vs).symm,
    fun hall => ?_⟩
  obtain ⟨hR, hRL⟩ := validRun_runs
    ((P.filter fun t => t.coeff ≠ 0).map fun t => (normalize.key t.vars, t)) fun _ hx => by
      rcases List.mem_map.1 hx with ⟨_, ht, rfl⟩
      exact ⟨rfl, of_decide_eq_true (List.mem_filter.1 ht).2⟩
  have hV := validRun_mergeAll P.length _ (hRL.trans (by simpa using List.length_filter_le _ _)) hR
  rw [isZero, List.isEmpty_iff, normalize]
  cases hM : normalize.mergeAll P.length _ with
  | nil => rfl
  | cons x xs =>
    rw [hM] at hV
    have hhead := hV.2 x List.mem_cons_self
    have hxs0 : (xs.map fun y => if y.2.vars = x.2.vars then y.2.coeff else 0).sum = 0 :=
      List.sum_eq_zero fun _ hc => by
        rcases List.mem_map.1 hc with ⟨y, hy, rfl⟩
        have := (List.pairwise_cons.1 hV.1).1 (termKey y) (List.mem_map_of_mem hy)
        have := hV.2 y (List.mem_cons_of_mem _ hy)
        have := Std.Irrefl.irrefl (r := Prod.Lex (· < ·) (· < ·)) (termKey x)
        grind
    have htot := hall x.2.vars
    rw [← hsum x.2.vars, normalize, hM] at htot
    simp only [List.map_cons, coeffSum, List.map_map, Function.comp_def, List.sum_cons, ↓reduceIte,
      hxs0, add_zero] at htot
    exact (hhead.2 htot).elim

/-- Shared empty coefficient map (allocated once as a closed constant). -/
private def emptyMap : Std.HashMap (List ℕ) ℚ := Std.HashMap.emptyWithCapacity 0

/-- Update a coefficient map by adding `c` to monomial `vs`, erasing entries that cancel to `0`. -/
private def addCoeff (m : Std.HashMap (List ℕ) ℚ) (vs : List ℕ) (c : ℚ) :
    Std.HashMap (List ℕ) ℚ :=
  if c = 0 then m
  else
    let s := m.getD vs 0 + c
    if s = 0 then m.erase vs else m.insert vs s

/-- Tail-recursive accumulation of all terms of `P` into a coefficient map. -/
private def accumPoly (m : Std.HashMap (List ℕ) ℚ) : SymPoly → Std.HashMap (List ℕ) ℚ
  | [] => m
  | t :: P => accumPoly (addCoeff m t.vars t.coeff) P

/-- Every stored coefficient in the accumulator map is nonzero. -/
private def ValidMap (m : Std.HashMap (List ℕ) ℚ) : Prop :=
  ∀ vs : List ℕ, m[vs]? ≠ some 0

private theorem validMap_empty : ValidMap emptyMap := fun _ => by simp [emptyMap]

private theorem addCoeff_spec {m : Std.HashMap (List ℕ) ℚ} (hm : ValidMap m)
    (vs : List ℕ) (c : ℚ) :
    ValidMap (addCoeff m vs c) ∧
      ∀ ws, (addCoeff m vs c).getD ws 0 = m.getD ws 0 + if vs = ws then c else 0 := by
  dsimp only [addCoeff]
  split_ifs with hc hs
  · exact ⟨hm, fun ws => by simp [hc]⟩
  · refine ⟨fun ws => ?_, fun ws => ?_⟩
    · rw [Std.HashMap.getElem?_erase]
      split_ifs <;> simp [hm ws]
    · by_cases h : vs = ws
      · simp [← h, hs]
      · simp [Std.HashMap.getD_erase, beq_eq_false_iff_ne.2 h, h]
  · refine ⟨fun ws => ?_, fun ws => ?_⟩
    · rw [Std.HashMap.getElem?_insert]
      split_ifs <;> simp [hs, hm ws]
    · by_cases h : vs = ws
      · simp [← h]
      · simp [Std.HashMap.getD_insert, beq_eq_false_iff_ne.2 h, h]

private theorem accumPoly_spec (P : SymPoly) :
    ∀ {m : Std.HashMap (List ℕ) ℚ}, ValidMap m →
      ValidMap (accumPoly m P) ∧
        ∀ ws, (accumPoly m P).getD ws 0 = m.getD ws 0 + coeffSum ws P := by
  induction P with
  | nil => exact fun hm => ⟨hm, fun ws => by simp [accumPoly, coeffSum]⟩
  | cons t P ih =>
    intro m hm
    obtain ⟨hm1, hg1⟩ := addCoeff_spec hm t.vars t.coeff
    obtain ⟨hm2, hg2⟩ := ih hm1
    exact ⟨hm2, fun ws => by simp [accumPoly, hg2 ws, hg1 ws, coeffSum, add_assoc]⟩

private theorem isEmpty_iff_forall_getD {m : Std.HashMap (List ℕ) ℚ} (hm : ValidMap m) :
    m.isEmpty = true ↔ ∀ vs, m.getD vs 0 = 0 := by
  rw [Std.HashMap.isEmpty_iff_forall_contains]
  refine forall_congr' fun vs => ?_
  rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getD_eq_getD_getElem?]
  cases h : m[vs]? with
  | none => simp
  | some c => exact by simp [show c ≠ 0 from fun hc => hm vs (hc ▸ h)]

/-- Compiler backend for `SymPoly.isZero` avoiding base-64 key exponentiation (`64 ^ v`).
Performs a single pass of `P.length` `Std.HashMap` updates keyed by exact variable lists, erasing
canceling keys and checking whether the resulting map is empty (expected/amortized lookup and
update cost is subject to `Std.HashMap` hash collisions, and total work scales with term count,
variable-list lengths, and arbitrary-precision `ℚ` coefficient bit-lengths). -/
def isZeroImpl (P : SymPoly) : Bool :=
  (accumPoly emptyMap P).isEmpty

/-- `SymPoly.isZero` equals `SymPoly.isZeroImpl` for every term list. -/
@[csimp] theorem isZero_eq_isZeroImpl : @isZero = @isZeroImpl := by
  funext P
  apply Bool.eq_iff_iff.2
  obtain ⟨hV, hG⟩ := accumPoly_spec P validMap_empty
  rw [isZero_iff, isZeroImpl, isEmpty_iff_forall_getD hV]
  refine forall_congr' fun vs => ?_
  rw [hG vs]
  simp [emptyMap, Std.HashMap.getD_emptyWithCapacity]

/-- Terms cancel when another monomial with the same key stands between them: `x₀ ^ 64` and `x₁`
both have the key `64`. -/
private example : isZero [⟨List.replicate 64 0, 1⟩, ⟨[1], 1⟩, ⟨[1], -1⟩,
    ⟨List.replicate 64 0, -1⟩] = true := by decide +kernel

/-- The same for two orders of the variables of one monomial, which stay apart as written. -/
private example : isZero [⟨[0, 1], 1⟩, ⟨[1, 0], 1⟩, ⟨[1, 0], -1⟩, ⟨[0, 1], -1⟩] = true ∧
    isZero [⟨[0, 1], 1⟩, ⟨[1, 0], -1⟩] = false := by decide +kernel

/-- **Soundness of the zero test.** -/
theorem toMvPolynomial_eq_zero_of_isZero {P : SymPoly} (h : isZero P = true) :
    toMvPolynomial P = 0 := by
  rw [← toMvPolynomial_normalize, List.isEmpty_iff.1 h, toMvPolynomial_nil]

/-- Two term lists whose difference passes the zero test are the same polynomial. -/
theorem toMvPolynomial_eq_of_isZero_sub {P Q : SymPoly} (h : isZero (P ++ scale (-1) Q) = true) :
    toMvPolynomial P = toMvPolynomial Q := by
  have := toMvPolynomial_eq_zero_of_isZero h
  rw [toMvPolynomial_append, toMvPolynomial_scale, map_neg, map_one, neg_one_mul,
    ← sub_eq_add_neg, sub_eq_zero] at this
  exact this

section Eval

variable {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)

@[simp] theorem eval_nil : eval v [] = 0 := by simp [eval]

@[simp] theorem eval_append (P Q : SymPoly) : eval v (P ++ Q) = eval v P + eval v Q := by
  simp [eval]

@[simp] theorem eval_mul (P Q : SymPoly) : eval v (mul P Q) = eval v P * eval v Q := by
  simp [eval]

@[simp] theorem eval_scale (c : ℚ) (P : SymPoly) :
    eval v (scale c P) = algebraMap ℚ K c * eval v P := by
  simp [eval]

@[simp] theorem eval_const (c : ℚ) : eval v (const c) = algebraMap ℚ K c := by simp [eval]

@[simp] theorem eval_var (i : ℕ) : eval v (var i) = v i := by simp [eval]

theorem eval_eq_zero_of_isZero {P : SymPoly} (h : isZero P = true) : eval v P = 0 := by
  rw [eval, toMvPolynomial_eq_zero_of_isZero h, map_zero]

theorem eval_eq_of_isZero_sub {P Q : SymPoly} (h : isZero (P ++ scale (-1) Q) = true) :
    eval v P = eval v Q := by
  rw [eval, eval, toMvPolynomial_eq_of_isZero_sub h]

/-- The value of a sum of term lists. -/
theorem eval_flatMap {α : Type*} (l : List α) (f : α → SymPoly) :
    eval v (l.flatMap f) = (l.map fun a => eval v (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The value of a multiple `x P` that is omitted when `x = 0`. -/
theorem eval_ite_scale (x : ℚ) (P : SymPoly) :
    eval v (if x = 0 then [] else scale x P) = algebraMap ℚ K x * eval v P := by
  split_ifs with hx <;> simp [hx]

/-- `normalize` keeps the value. -/
@[simp] theorem eval_normalize (P : SymPoly) : eval v (normalize P) = eval v P := by
  rw [eval, eval, toMvPolynomial_normalize]

end Eval

/-- Entry `(i, j)` of rows of term lists (`[]`, the zero polynomial, outside). -/
@[expose] def entry (rows : List (List SymPoly)) (i j : ℕ) : SymPoly :=
  (rows.getD i []).getD j []

/-- The `a × b` matrix of values at `v` of rows of term lists. -/
@[expose] noncomputable def evalRows {K : Type*} [CommRing K] [Algebra ℚ K] (v : ℕ → K)
    (a b : ℕ) (rows : List (List SymPoly)) : Matrix (Fin a) (Fin b) K :=
  Matrix.of fun i j => eval v (entry rows i j)

end SymPoly

open SymPoly

/-- **The adjugate check**: every entry of `M Y - D I` passes the zero check, for `N × N`
matrices `M` and `Y` of term lists, read at the dimension `N` (`SymPoly.entry`: missing rows and
entries are zero, rows and entries beyond `N` are ignored). -/
@[expose] def adjCheck (N : ℕ) (M Y : List (List SymPoly)) (D : SymPoly) : Bool :=
  (List.range N).all fun r => (List.range N).all fun j => isZero (residual r j)
where
  /-- Entry `(r, j)` of `M Y - D I`, as a term list. -/
  residual (r j : ℕ) : SymPoly :=
    ((List.range N).flatMap fun c => mul (entry M r c) (entry Y c j)) ++
      (if r = j then scale (-1) D else [])

private def accumTermMul (m : Std.HashMap (List ℕ) ℚ) (t : Term) :
    SymPoly → Std.HashMap (List ℕ) ℚ
  | [] => m
  | u :: Q => accumTermMul (addCoeff m (mul.mergeVars t.vars u.vars) (t.coeff * u.coeff)) t Q

private def accumMul (m : Std.HashMap (List ℕ) ℚ) :
    SymPoly → SymPoly → Std.HashMap (List ℕ) ℚ
  | [], _ => m
  | _, [] => m
  | t :: P, Q => accumMul (accumTermMul m t Q) P Q

@[specialize] private def takeMapArr {α β : Type} (f : α → β) :
    ℕ → List α → Array β → Array β
  | 0, _, acc => acc
  | _, [], acc => acc
  | k + 1, a :: as, acc => takeMapArr f k as (acc.push (f a))

private def toSparseRow (N : ℕ) (row : List SymPoly) : Array (ℕ × SymPoly) :=
  go 0 row #[]
where
  go (c : ℕ) : List SymPoly → Array (ℕ × SymPoly) → Array (ℕ × SymPoly)
    | [], acc => acc
    | p :: ps, acc =>
      if c < N then
        go (c + 1) ps (if p.isEmpty then acc else acc.push (c, p))
      else acc

private def toDenseMat (N : ℕ) (rows : List (List SymPoly)) : Array (Array SymPoly) :=
  takeMapArr (fun row => takeMapArr id N row #[]) N rows #[]

private def toSparseMat (N : ℕ) (rows : List (List SymPoly)) : Array (Array (ℕ × SymPoly)) :=
  takeMapArr (toSparseRow N) N rows #[]

private def accumRowDot (mRow : Array (ℕ × SymPoly)) (yArr : Array (Array SymPoly)) (j : ℕ)
    (i : ℕ) (acc : Std.HashMap (List ℕ) ℚ) : Std.HashMap (List ℕ) ℚ :=
  if h : i < mRow.size then
    let p := mRow[i]
    accumRowDot mRow yArr j (i + 1) (accumMul acc p.2 ((yArr.getD p.1 #[]).getD j []))
  else acc
termination_by mRow.size - i

@[inline] private def checkEntry (mRow : Array (ℕ × SymPoly)) (yArr : Array (Array SymPoly))
    (negD : SymPoly) (r j : ℕ) : Bool :=
  (accumPoly (accumRowDot mRow yArr j 0 emptyMap) (if r = j then negD else [])).isEmpty

private def checkCols (N : ℕ) (mRow : Array (ℕ × SymPoly)) (yArr : Array (Array SymPoly))
    (negD : SymPoly) (r j : ℕ) : Bool :=
  if j < N then
    if checkEntry mRow yArr negD r j then checkCols N mRow yArr negD r (j + 1) else false
  else true
termination_by N - j

private def checkRows (N : ℕ) (mArr : Array (Array (ℕ × SymPoly)))
    (yArr : Array (Array SymPoly)) (negD : SymPoly) (r : ℕ) : Bool :=
  if r < N then
    if checkCols N (mArr.getD r #[]) yArr negD r 0 then checkRows N mArr yArr negD (r + 1)
    else false
  else true
termination_by N - r

/-- Compiler backend for `adjCheck` avoiding `O(N)` `List.getD` indexing inside the `N^3` product
loop and base-64 key exponentiation in `SymPoly.isZero`. Materializes the leading `N × N`
submatrices of `M` (as sparse non-empty row entries) and `Y` (as dense arrays) once in at most
`O(N^2)` list traversals, then checks the `N^2` entries (exiting early on `false`) in at most `N`
row lookups and `N * nnz(M) <= N^3` matrix-entry product steps (constant-factor array reads each),
accumulating term products directly into a `Std.HashMap` keyed by exact variable lists
(expected/amortized lookup and update cost is subject to `Std.HashMap` hash collisions, and term
work scales with polynomial term counts, variable-list lengths, and arbitrary-precision `ℚ`
coefficient bit-lengths). -/
def adjCheckImpl (N : ℕ) (M Y : List (List SymPoly)) (D : SymPoly) : Bool :=
  let mArr := toSparseMat N M
  let yArr := toDenseMat N Y
  let negD := scale (-1) D
  checkRows N mArr yArr negD 0

private theorem accumTermMul_spec (t : Term) (Q : SymPoly) :
    ∀ {m : Std.HashMap (List ℕ) ℚ}, ValidMap m →
      ValidMap (accumTermMul m t Q) ∧
        ∀ ws, (accumTermMul m t Q).getD ws 0 = m.getD ws 0 +
          coeffSum ws (Q.map fun u => ⟨mul.mergeVars t.vars u.vars, t.coeff * u.coeff⟩) := by
  induction Q with
  | nil => exact fun hm => ⟨hm, fun ws => by simp [accumTermMul, coeffSum]⟩
  | cons u Q ih =>
    intro m hm
    obtain ⟨hV1, hG1⟩ := addCoeff_spec hm (mul.mergeVars t.vars u.vars) (t.coeff * u.coeff)
    obtain ⟨hV2, hG2⟩ := ih hV1
    exact ⟨hV2, fun ws => by simp [accumTermMul, hG2 ws, hG1 ws, coeffSum, add_assoc]⟩

private theorem accumMul_spec (m : Std.HashMap (List ℕ) ℚ) (P Q : SymPoly) (hm : ValidMap m) :
    ValidMap (accumMul m P Q) ∧
      ∀ ws, (accumMul m P Q).getD ws 0 = m.getD ws 0 + coeffSum ws (mul P Q) := by
  fun_induction accumMul m P Q with
  | case1 => exact ⟨hm, fun _ => by simp [mul, coeffSum]⟩
  | case2 P m => exact ⟨hm, fun _ => by simp [show mul P [] = [] from by simp [mul], coeffSum]⟩
  | case3 m t P Q _ ih =>
    obtain ⟨hV1, hG1⟩ := accumTermMul_spec t Q hm
    obtain ⟨hV2, hG2⟩ := ih hV1
    exact ⟨hV2, fun ws => by simp [hG2 ws, hG1 ws, mul, coeffSum, add_assoc]⟩

private theorem takeMapArr_eq {α β : Type} (f : α → β) :
    ∀ (k : ℕ) (l : List α) (acc : Array β),
      takeMapArr f k l acc = acc ++ ((l.take k).map f).toArray
  | 0, _, acc => by simp [takeMapArr]
  | _ + 1, [], acc => by simp [takeMapArr]
  | k + 1, a :: as, acc => by
    rw [takeMapArr, takeMapArr_eq f k as, List.take_succ_cons, List.map_cons,
      List.toArray_cons, ← Array.append_assoc, Array.push_eq_append]

private theorem getD_toDenseMat {N c j : ℕ} (Y : List (List SymPoly)) (hc : c < N) (hj : j < N) :
    ((toDenseMat N Y).getD c #[]).getD j [] = entry Y c j := by
  simp only [toDenseMat, takeMapArr_eq, Array.empty_append, entry, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, List.getElem?_toArray, List.getElem?_map, List.getElem?_take,
    hc, ↓reduceIte]
  cases Y[c]? <;> simp [List.getElem?_toArray, hj]

private theorem getD_toSparseMat {N r : ℕ} (M : List (List SymPoly)) (hr : r < N) :
    (toSparseMat N M).getD r #[] = toSparseRow N (M.getD r []) := by
  simp only [toSparseMat, takeMapArr_eq, Array.empty_append, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, List.getElem?_toArray, List.getElem?_map, List.getElem?_take,
    hr, ↓reduceIte]
  cases M[r]? <;> rfl

private theorem toSparseRow_go_sum (N : ℕ) (f : ℕ → SymPoly) (ws : List ℕ) :
    ∀ (c : ℕ) (ps : List SymPoly) (acc : Array (ℕ × SymPoly)),
      ((toSparseRow.go N c ps acc).toList.map fun p => coeffSum ws (mul p.2 (f p.1))).sum =
        (acc.toList.map fun p => coeffSum ws (mul p.2 (f p.1))).sum +
          coeffSum ws ((List.range (N - c)).flatMap fun k => mul (ps.getD k []) (f (c + k)))
  | c, [], acc => by
    have hz : ((List.range (N - c)).flatMap fun k => mul [] (f (c + k))) = [] :=
      List.flatMap_eq_nil_iff.2 fun _ _ => rfl
    simp [toSparseRow.go, hz, coeffSum]
  | c, p :: ps, acc => by
    unfold toSparseRow.go
    by_cases hc : c < N
    · rw [ite_eq_left hc, toSparseRow_go_sum N f ws (c + 1) ps,
        show N - c = (N - (c + 1)) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      split_ifs with hp
      · simp [List.isEmpty_iff.1 hp, mul, coeffSum, Nat.add_assoc, Nat.add_comm 1]
      · simp [coeffSum, Nat.add_comm 1, add_assoc]
    · rw [ite_eq_right hc, show N - c = 0 by omega]
      simp [coeffSum]

private theorem accumRowDot_spec (mRow : Array (ℕ × SymPoly)) (yArr : Array (Array SymPoly))
    (j i : ℕ) (acc : Std.HashMap (List ℕ) ℚ) (hacc : ValidMap acc) :
    ValidMap (accumRowDot mRow yArr j i acc) ∧
      ∀ ws, (accumRowDot mRow yArr j i acc).getD ws 0 = acc.getD ws 0 +
        ((mRow.toList.drop i).map fun p =>
          coeffSum ws (mul p.2 ((yArr.getD p.1 #[]).getD j []))).sum := by
  fun_induction accumRowDot mRow yArr j i acc with
  | case1 i acc hi p ih =>
    obtain ⟨hV1, hG1⟩ := accumMul_spec acc p.2 ((yArr.getD p.1 #[]).getD j []) hacc
    obtain ⟨hV2, hG2⟩ := ih hV1
    exact ⟨hV2, fun ws => by
      rw [hG2 ws, hG1 ws, List.drop_eq_getElem_cons (i := i) (by simpa using hi),
        List.map_cons, List.sum_cons, add_assoc]
      rfl⟩
  | case2 i acc hi =>
    exact ⟨hacc, fun _ => by
      rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)]
      simp⟩

private theorem checkEntry_eq {N r j : ℕ} (M Y : List (List SymPoly)) (D : SymPoly) (hj : j < N) :
    checkEntry (toSparseRow N (M.getD r [])) (toDenseMat N Y) (scale (-1) D) r j =
      isZero (adjCheck.residual N M Y D r j) := by
  apply Bool.eq_iff_iff.2
  obtain ⟨hV0, hG0⟩ :=
    accumRowDot_spec (toSparseRow N (M.getD r [])) (toDenseMat N Y) j 0 emptyMap validMap_empty
  obtain ⟨hV1, hG1⟩ := accumPoly_spec (if r = j then scale (-1) D else []) hV0
  rw [checkEntry, isEmpty_iff_forall_getD hV1, isZero_iff]
  refine forall_congr' fun ws => ?_
  have hsr := toSparseRow_go_sum N (fun c => ((toDenseMat N Y).getD c #[]).getD j []) ws 0
    (M.getD r []) #[]
  simp only [List.map_nil, List.sum_nil, zero_add, Nat.sub_zero] at hsr
  rw [hG1 ws, hG0 ws, List.drop_zero, show (toSparseRow N (M.getD r [])).toList =
    (toSparseRow.go N 0 (M.getD r []) #[]).toList from rfl, hsr,
    List.flatMap_congr fun c hc => by rw [getD_toDenseMat Y (List.mem_range.1 hc) hj]]
  simp [emptyMap, Std.HashMap.getD_emptyWithCapacity, adjCheck.residual, entry, coeffSum]

private theorem boundedAll_eq {N : ℕ} {loop step : ℕ → Bool} {P : ℕ → Prop}
    (hloop : ∀ i, loop i = if i < N then if step i then loop (i + 1) else false else true)
    (hstep : ∀ i < N, step i = true ↔ P i) :
    ∀ i, loop i = true ↔ ∀ k, i ≤ k → k < N → P k := by
  intro i
  rw [hloop i]
  split_ifs with hi hs
  · rw [boundedAll_eq hloop hstep (i + 1)]
    have hp := (hstep i hi).1 hs
    exact ⟨fun h k hik hk => (eq_or_lt_of_le hik).elim (· ▸ hp) (fun hlt => h k hlt hk),
      fun h k hik hk => h k (by omega) hk⟩
  · exact ⟨by simp, fun h => hs ((hstep i hi).2 (h i le_rfl hi))⟩
  · exact ⟨fun _ k _ _ => by omega, fun _ => rfl⟩
termination_by i => N - i

private theorem checkCols_eq (N : ℕ) (M Y : List (List SymPoly)) (D : SymPoly) (r j : ℕ) :
    checkCols N (toSparseRow N (M.getD r [])) (toDenseMat N Y) (scale (-1) D) r j = true ↔
      ∀ k, j ≤ k → k < N → isZero (adjCheck.residual N M Y D r k) = true :=
  boundedAll_eq (fun i => by rw [checkCols]) (fun k hk => by rw [checkEntry_eq M Y D hk]) j

private theorem checkRows_eq (N : ℕ) (M Y : List (List SymPoly)) (D : SymPoly) (r : ℕ) :
    checkRows N (toSparseMat N M) (toDenseMat N Y) (scale (-1) D) r = true ↔
      ∀ i, r ≤ i → i < N → ∀ j < N, isZero (adjCheck.residual N M Y D i j) = true :=
  boundedAll_eq (fun i => by rw [checkRows]) (fun i hi => by
    rw [getD_toSparseMat M hi, checkCols_eq]
    exact ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩) r

/-- `adjCheck` equals `adjCheckImpl` for all dimensions, row matrices, and denominators. -/
@[csimp] theorem adjCheck_eq_adjCheckImpl : @adjCheck = @adjCheckImpl := by
  funext N M Y D
  apply Bool.eq_iff_iff.2
  simp only [adjCheck, adjCheckImpl, List.all_eq_true, List.mem_range, checkRows_eq]
  exact ⟨fun h r _ hr j hj => h r hr j hj, fun h r hr j hj => h r (Nat.zero_le _) hr j hj⟩

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **The adjugate identity.** If `adjCheck N M Y D` accepts, then `M (v) Y (v) = D (v) I` at
every point `v` of every commutative `ℚ`-algebra. -/
theorem adjCheck_mul {N : ℕ} {M Y : List (List SymPoly)} {D : SymPoly}
    (h : adjCheck N M Y D = true) (v : ℕ → K) :
    evalRows v N N M * evalRows v N N Y = eval v D • (1 : Matrix (Fin N) (Fin N) K) := by
  ext r j
  have hz := eval_eq_zero_of_isZero v (by
    simp only [adjCheck, List.all_eq_true, List.mem_range] at h
    exact h r r.is_lt j j.is_lt)
  rw [adjCheck.residual, eval_append, eval_flatMap] at hz
  have hs : ((List.range N).map fun c => eval v (mul (entry M r c) (entry Y c j))).sum =
      (evalRows v N N M * evalRows v N N Y) r j := by
    rw [Matrix.mul_apply, List.sum_map_range]
    simp [evalRows]
  rw [hs] at hz
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hrj : r = j
  · subst hrj
    simp only [ite_true, eval_scale, map_neg, map_one, neg_one_mul] at hz
    rw [Matrix.one_apply_eq, mul_one, ← sub_eq_zero, sub_eq_add_neg]
    exact hz
  · have hrj' : (r : ℕ) ≠ j := fun h => hrj (Fin.ext h)
    simp only [hrj', ite_false, eval_nil, add_zero] at hz
    rw [Matrix.one_apply_ne hrj, mul_zero, hz]

/-- **The inverse from an accepted adjugate.** In a field, at every point with `D (v) ≠ 0`, the
matrix `M (v)` is invertible with inverse `Y (v) / D (v)`. -/
theorem adjCheck_inv {K : Type*} [Field K] [Algebra ℚ K] {N : ℕ} {M Y : List (List SymPoly)}
    {D : SymPoly} (h : adjCheck N M Y D = true) {v : ℕ → K} (hD : eval v D ≠ 0) :
    IsUnit (evalRows v N N M) ∧ (evalRows v N N M)⁻¹ = (eval v D)⁻¹ • evalRows v N N Y := by
  have h1 : evalRows v N N M * ((eval v D)⁻¹ • evalRows v N N Y) = 1 := by
    rw [Matrix.mul_smul, adjCheck_mul h, smul_smul, inv_mul_cancel₀ hD, one_smul]
  exact ⟨⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩

/-- Entry `(o, k)` of the product `H Y G`, as a term list, for a rational `a × N` matrix `H`
and a rational `N × b` matrix `G` given by their rows. -/
@[expose] def sandwich (N : ℕ) (H : List (List ℚ)) (Y : List (List SymPoly))
    (G : List (List ℚ)) (o k : ℕ) : SymPoly :=
  (List.range N).flatMap fun j => (List.range N).flatMap fun r =>
    let x := (H.getD o []).getD j 0 * (G.getD r []).getD k 0
    if x = 0 then [] else scale x (entry Y j r)

/-- `sandwich` computes the entries of `H Y G`. -/
theorem eval_sandwich {a b : ℕ} (N : ℕ) (H : List (List ℚ)) (Y : List (List SymPoly))
    (G : List (List ℚ)) (v : ℕ → K) (o : Fin a) (k : Fin b) :
    eval v (sandwich N H Y G o k) = ((ofLists a N H).map (algebraMap ℚ K) * evalRows v N N Y *
      (ofLists N b G).map (algebraMap ℚ K)) o k := by
  simp only [sandwich, eval_flatMap, eval_ite_scale, List.sum_map_range, Matrix.mul_apply,
    Finset.sum_mul,
    map_apply, ofLists_apply, ofList_apply, evalRows, of_apply, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **The transfer function from an accepted adjugate.** If `adjCheck N M Y D` accepts, then
in a field, at every point with `D (v) ≠ 0`, the entry `(o, k)` of `H M (v)⁻¹ G` is
`sandwich N H Y G o k` divided by `D`, for rational `H` and `G`. -/
theorem adjCheck_sandwich {K : Type*} [Field K] [Algebra ℚ K] {N a b : ℕ}
    {M Y : List (List SymPoly)} {D : SymPoly} (h : adjCheck N M Y D = true) {v : ℕ → K}
    (hD : eval v D ≠ 0) (H G : List (List ℚ)) (o : Fin a) (k : Fin b) :
    ((ofLists a N H).map (algebraMap ℚ K) * (evalRows v N N M)⁻¹ *
      (ofLists N b G).map (algebraMap ℚ K)) o k = eval v (sandwich N H Y G o k) / eval v D := by
  rw [(adjCheck_inv h hD).2, eval_sandwich, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

end Cslib.LinearAlgebra
