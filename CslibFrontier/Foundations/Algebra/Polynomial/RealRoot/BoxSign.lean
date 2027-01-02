/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign

import CslibFrontier.Foundations.Data.Rat.ClearDenom

/-!
# Kernel-checked sign conditions for bivariate rational polynomials on boxes

A **bivariate coefficient list** `P : List (List ℚ)` lists the coefficients of a polynomial in a
parameter `κ`, constant coefficient first, each a coefficient list in a second variable `u`:
its value is `P (u, κ) = Σⱼ κ ^ j Pⱼ (u)` (`Cslib.RealRoot.biEval`). This module certifies
`P ≥ 0` and `P > 0` on a box `[κ₁, κ₂] × [u₁, u₂]`, where `u₂ = ∞` is allowed, by Boolean
checks that the kernel evaluates by `decide +kernel`. A failed check is inconclusive.

## Bernstein coefficients in the parameter

On `κ ∈ [lo, hi]` put `x = hi - κ` and `y = κ - lo`, so that `x, y ≥ 0`, `x + y = hi - lo` and
`lo x + hi y = κ (hi - lo)`. For `P` of degree `m` in `κ`,

  `(hi - lo) ^ m P (u, κ) = Σⱼ Pⱼ (u) (lo x + hi y) ^ j (x + y) ^ (m - j)`
  `                      = Σ_k b_k (u) x ^ (m - k) y ^ k`,

and the `b_k` are, up to the positive factors `C(m, k)`, the Bernstein coefficients of `P` in `κ`
on `[lo, hi]`. `Cslib.RealRoot.bernstein` computes them by Horner's rule in homogeneous form,
`H (c :: P') = c (x + y) ^ m + (lo x + hi y) H (P')`, with exact rational arithmetic on the
coefficient lists in `u`. If every `b_k (u)` is nonnegative, so is `P (u, κ)` on the interval
(`Cslib.RealRoot.biEval_nonneg_of_bernstein`); if every `b_k (u)` is positive, so is `P (u, κ)`
(`Cslib.RealRoot.biEval_pos_of_bernstein`). Each `b_k` is a polynomial in `u` alone, checked on
`[u₁, u₂]` by the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign`: `Cslib.RealRoot.nonnegOn`,
or `Cslib.RealRoot.posOn` for positivity. The variable `u` is not expanded in Bernstein form, so
a half-line `u ≥ u₁` needs no change of variables.

## Subdivision

A `Cslib.RealRoot.BoxTree` splits the box at rational points, in `κ` (`splitK`) or in `u`
(`splitU`), and its leaves are the cells on which the Bernstein check is run.
`Cslib.RealRoot.boxCheck` runs a leaf check on every cell, and
`Cslib.RealRoot.forall_of_boxCheck` turns sound leaf checks into a statement on the whole box. A
split point needs no check: a point of the box lies on one side of it, and a cell that is
empty because of an ill-placed split point holds vacuously. An untrusted search supplies the trees.

Even a uniform positive lower bound need not yield a finite certificate on a half-line.
Consider `P (u, κ) = 1 + (κ u - 1)²` on `[0, 1] × [0, ∞)`. Every finite subdivision has a leaf
covering all sufficiently small positive `κ` and all sufficiently large `u` (follow the upper
child at each `u` split and the side containing small positive values at each `κ` split).
On its parameter interval `[a, b]` with `a ≤ 0 < b`, the middle homogeneous coefficient is
`4 - 2 (a + b) u + 2 a b u²`. This is eventually negative, quadratically if `a < 0` and
linearly if `a = 0`. Thus both checks reject every such tree even though `P ≥ 1`.

## Main definitions

* `Cslib.RealRoot.biEval`, `Cslib.RealRoot.biEvalQ`: values over `ℝ` and over `ℚ`.
* `Cslib.RealRoot.biAdd`, `Cslib.RealRoot.biSub`, `Cslib.RealRoot.biSmul`,
  `Cslib.RealRoot.biMul`, `Cslib.RealRoot.biShiftU`: arithmetic of bivariate coefficient lists.
* `Cslib.RealRoot.bernstein`, `Cslib.RealRoot.bernsteinImpl`: the homogeneous Bernstein
  coefficients in `κ` on an interval and their compiled `@[csimp]` implementation.
* `Cslib.RealRoot.BoxTree`, `Cslib.RealRoot.boxCheck`, `Cslib.RealRoot.nonnegBox`,
  `Cslib.RealRoot.posBox`: the subdivision certificate and the checks.

## Main results

* `Cslib.RealRoot.biEval_biAdd`, `biEval_biSub`, `biEval_biSmul`, `biEval_biMul`,
  `biEval_biShiftU`, `Cslib.RealRoot.biEvalQ_cast`: the arithmetic is exact.
* `Cslib.RealRoot.bernstein_eq_bernsteinImpl`: unconditional `@[csimp]` compiler replacement
  for `bernstein`.
* `Cslib.RealRoot.homEval_bernstein`: the homogeneous Bernstein identity above.
* `Cslib.RealRoot.biEval_nonneg_of_nonnegBox`, `Cslib.RealRoot.biEval_pos_of_posBox`: soundness
  of the box checks.
-/

public section

namespace Cslib.RealRoot

open Polynomial Set

/-! ### Bivariate coefficient lists -/

/-- The value `Σⱼ κ ^ j Pⱼ (u)` of the bivariate coefficient list `P`, by Horner's rule in `κ`. -/
@[expose] noncomputable def biEval (P : List (List ℚ)) (u κ : ℝ) : ℝ :=
  P.foldr (fun c acc => aeval u (ofCoeffList c) + κ * acc) 0

/-- The value of `P` at rational `u` and `κ`, computed in `ℚ`. -/
@[expose] def biEvalQ (P : List (List ℚ)) (u κ : ℚ) : ℚ :=
  P.foldr (fun c acc => evalAt c u + κ * acc) 0

/-- The sum of bivariate coefficient lists. -/
@[expose] def biAdd : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => CoeffList.add p q :: biAdd P Q

/-- The product of a bivariate coefficient list by a rational. -/
@[expose] def biSmul (a : ℚ) (P : List (List ℚ)) : List (List ℚ) := P.map (CoeffList.smul a)

/-- The difference of bivariate coefficient lists. -/
@[expose] def biSub (P Q : List (List ℚ)) : List (List ℚ) := biAdd P (biSmul (-1) Q)

/-- The product of a bivariate coefficient list by `u`. -/
@[expose] def biShiftU (P : List (List ℚ)) : List (List ℚ) := P.map (CoeffList.shift 1)

/-- The product of bivariate coefficient lists. -/
@[expose] def biMul : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | p :: P, Q => biAdd (Q.map (CoeffList.mul p)) ([] :: biMul P Q)

section Arith

variable (u κ : ℝ)

/-- The empty list is the zero polynomial. -/
@[simp] theorem biEval_nil : biEval [] u κ = 0 := rfl

/-- Horner's step in `κ`. -/
@[simp] theorem biEval_cons (c : List ℚ) (P : List (List ℚ)) :
    biEval (c :: P) u κ = aeval u (ofCoeffList c) + κ * biEval P u κ := rfl

private theorem biEval_map {f : List ℚ → List ℚ} {c : ℝ}
    (hf : ∀ p, aeval u (ofCoeffList (f p)) = c * aeval u (ofCoeffList p)) (P : List (List ℚ)) :
    biEval (P.map f) u κ = c * biEval P u κ := by
  induction P with
  | nil => simp
  | cons p P ih => simp only [List.map_cons, biEval_cons, hf, ih]; ring

/-- `biAdd` is the sum. -/
theorem biEval_biAdd (P Q : List (List ℚ)) :
    biEval (biAdd P Q) u κ = biEval P u κ + biEval Q u κ := by
  match P, Q with
  | [], Q => simp [biAdd]
  | p :: P, [] => simp [biAdd]
  | p :: P, q :: Q =>
    simp only [biAdd, biEval_cons, CoeffList.ofCoeffList_add, map_add, biEval_biAdd P Q]; ring

/-- `biSmul` is the product by a rational. -/
theorem biEval_biSmul (a : ℚ) (P : List (List ℚ)) :
    biEval (biSmul a P) u κ = a * biEval P u κ :=
  biEval_map u κ (by simp) P

/-- `biSub` is the difference. -/
theorem biEval_biSub (P Q : List (List ℚ)) :
    biEval (biSub P Q) u κ = biEval P u κ - biEval Q u κ := by
  simp only [biSub, biEval_biAdd, biEval_biSmul, Rat.cast_neg, Rat.cast_one]; ring

/-- `biShiftU` is the product by `u`. -/
theorem biEval_biShiftU (P : List (List ℚ)) :
    biEval (biShiftU P) u κ = u * biEval P u κ :=
  biEval_map u κ (by simp) P

/-- `biMul` is the product. -/
theorem biEval_biMul (P Q : List (List ℚ)) :
    biEval (biMul P Q) u κ = biEval P u κ * biEval Q u κ := by
  induction P with
  | nil => simp [biMul]
  | cons p P ih =>
    simp only [biMul, biEval_biAdd,
      biEval_map u κ (f := CoeffList.mul p) (c := aeval u (ofCoeffList p)) (by simp), biEval_cons,
      ofCoeffList_nil, map_zero, ih]; ring

/-- The rational value `biEvalQ` is the real value at rational points. -/
theorem biEvalQ_cast (P : List (List ℚ)) (u κ : ℚ) :
    ((biEvalQ P u κ : ℚ) : ℝ) = biEval P u κ := by
  induction P <;> simp_all [biEvalQ, aeval_ratCast]

end Arith

/-! ### Homogeneous Bernstein coefficients -/

/-- The value `Σ_k h_k (u) x ^ (m - k) y ^ k` of a homogeneous list `h = [h₀, …, h_m]` of
coefficient lists in `u`. -/
@[expose] noncomputable def homEval (u x y : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | h :: t => aeval u (ofCoeffList h) * x ^ t.length + y * homEval u x y t

/-- The product of a homogeneous list by `a x + b y`, carrying the previous entry `prev`. -/
@[expose] def mulLinAux (a b : ℚ) (prev : List ℚ) : List (List ℚ) → List (List ℚ)
  | [] => [CoeffList.smul b prev]
  | h :: t => CoeffList.add (CoeffList.smul a h) (CoeffList.smul b prev) :: mulLinAux a b h t

/-- The product of a homogeneous list by `a x + b y`. -/
@[expose] def mulLin (a b : ℚ) (h : List (List ℚ)) : List (List ℚ) := mulLinAux a b [] h

/-- The homogeneous list of `c (x + y) ^ m`. -/
@[expose] def binomHom (c : List ℚ) (m : ℕ) : List (List ℚ) := (mulLin 1 1)^[m] [c]

private def pascalNextAux (prev : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => (prev :: acc).reverse
  | b :: rest, acc => pascalNextAux b rest ((b + prev) :: acc)

private def pascalNext (row : List ℕ) : List ℕ :=
  pascalNextAux 0 row []

private theorem pascalNextAux_choose (n j k : ℕ) (acc : List ℕ) (hjk : j + k = n) :
    pascalNextAux (n.choose j) ((List.range' (j + 1) k).map n.choose) acc =
      acc.reverse ++ (List.range' (j + 1) (k + 1)).map (n + 1).choose := by
  induction k generalizing j acc with
  | zero =>
    subst hjk
    simp [pascalNextAux]
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, pascalNextAux,
      add_comm (n.choose (j + 1)) (n.choose j), ← Nat.choose_succ_succ,
      ih (j + 1) ((n + 1).choose (j + 1) :: acc) (by omega)]
    simp [List.range'_succ, List.append_assoc]

private theorem pascalNext_choose (n : ℕ) :
    pascalNext ((List.range (n + 1)).map n.choose) = (List.range (n + 2)).map (n + 1).choose := by
  rw [pascalNext, List.range_eq_range', List.range'_succ, List.map_cons, pascalNextAux]
  simpa [List.range_eq_range', List.range'_succ] using
    pascalNextAux_choose n 0 n [1] (Nat.zero_add n)

private theorem mulLinAux_one_one_map_smul (c : List ℚ) (p : ℕ) (ns acc : List ℕ) :
    (acc.reverse.map fun b : ℕ => CoeffList.smul (b : ℚ) c) ++
      mulLinAux 1 1 (CoeffList.smul (p : ℚ) c) (ns.map fun b : ℕ => CoeffList.smul (b : ℚ) c) =
      (pascalNextAux p ns acc).map fun b : ℕ => CoeffList.smul (b : ℚ) c := by
  induction ns generalizing p acc with
  | nil =>
    have h1 := (CoeffList.isTrimmed_smul 1 (CoeffList.smul (p : ℚ) c)).eq_of_ofCoeffList_eq
      (CoeffList.isTrimmed_smul (p : ℚ) c) (by simp)
    simp [mulLinAux, pascalNextAux, h1]
  | cons b rest ih =>
    have hadd := (CoeffList.isTrimmed_add (CoeffList.smul 1 (CoeffList.smul (b : ℚ) c))
      (CoeffList.smul 1 (CoeffList.smul (p : ℚ) c))).eq_of_ofCoeffList_eq
      (CoeffList.isTrimmed_smul ((b + p : ℕ) : ℚ) c)
      (by simp [Nat.cast_add]; ring)
    simpa [mulLinAux, pascalNextAux, hadd, List.append_assoc] using ih b ((b + p) :: acc)

private theorem binomHom_succ_eq_choose (c : List ℚ) (n : ℕ) :
    binomHom c (n + 1) =
      ((List.range (n + 2)).map (n + 1).choose).map fun p : ℕ => CoeffList.smul (p : ℚ) c := by
  induction n with
  | zero =>
    simp [binomHom, mulLin, mulLinAux, List.range_succ,
      (CoeffList.isTrimmed_add (CoeffList.smul 1 c) (CoeffList.smul 1 [])).eq_of_ofCoeffList_eq
        (CoeffList.isTrimmed_smul 1 c) (by simp)]
  | succ n ih =>
    have h0 := CoeffList.isTrimmed_nil.eq_of_ofCoeffList_eq
      (CoeffList.isTrimmed_smul ((0 : ℕ) : ℚ) c) (by simp)
    rw [binomHom, Function.iterate_succ_apply', ← binomHom, ih, mulLin, h0,
      ← pascalNext_choose (n + 1), pascalNext]
    simpa using mulLinAux_one_one_map_smul c 0 ((List.range (n + 2)).map (n + 1).choose) []

/-- **Homogeneous Bernstein coefficients.** For `P` of degree `m` in `κ`, the list
`[b₀, …, b_m]` with `(hi - lo) ^ m P (u, κ) = Σ_k b_k (u) (hi - κ) ^ (m - k) (κ - lo) ^ k`
(`Cslib.RealRoot.homEval_bernstein`), by Horner's rule
`H (c :: P') = c (x + y) ^ m + (lo x + hi y) H (P')`. -/
@[expose] def bernstein (lo hi : ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | [c] => [c]
  | c :: d :: P => biAdd (binomHom c (P.length + 1)) (mulLin lo hi (bernstein lo hi (d :: P)))

section Bernstein

variable {u x y : ℝ}

private theorem length_mulLinAux (a b : ℚ) (prev : List ℚ) (h : List (List ℚ)) :
    (mulLinAux a b prev h).length = h.length + 1 := by
  induction h generalizing prev <;> simp [mulLinAux, *]

private theorem homEval_mulLinAux (a b : ℚ) (prev : List ℚ) (h : List (List ℚ)) :
    homEval u x y (mulLinAux a b prev h) =
      (a * x + b * y) * homEval u x y h + b * aeval u (ofCoeffList prev) * x ^ h.length := by
  induction h generalizing prev <;>
    simp_all only [mulLinAux, homEval, length_mulLinAux, CoeffList.ofCoeffList_add,
      CoeffList.ofCoeffList_smul, map_add, map_mul, aeval_C, eq_ratCast,
      List.length_cons, List.length_nil] <;> ring

private theorem homEval_mulLin (a b : ℚ) (h : List (List ℚ)) :
    homEval u x y (mulLin a b h) = (a * x + b * y) * homEval u x y h := by
  simp only [mulLin, homEval_mulLinAux, ofCoeffList_nil, map_zero]; ring

private theorem length_biAdd {P Q : List (List ℚ)} (hl : P.length = Q.length) :
    (biAdd P Q).length = P.length := by
  match P, Q with
  | [], [] => rfl
  | p :: P, q :: Q =>
    simp only [List.length_cons, add_left_inj] at hl
    simp only [biAdd, List.length_cons, length_biAdd hl]

private theorem homEval_biAdd {P Q : List (List ℚ)} (hl : P.length = Q.length) :
    homEval u x y (biAdd P Q) = homEval u x y P + homEval u x y Q := by
  match P, Q with
  | [], [] => simp [biAdd, homEval]
  | p :: P, q :: Q =>
    simp only [List.length_cons, add_left_inj] at hl
    simp only [biAdd, homEval, length_biAdd hl, homEval_biAdd hl, CoeffList.ofCoeffList_add,
      map_add, hl]; ring

private theorem length_binomHom (c : List ℚ) (m : ℕ) : (binomHom c m).length = m + 1 := by
  induction m <;> simp_all [binomHom, Function.iterate_succ_apply', mulLin, length_mulLinAux]

private theorem homEval_binomHom (c : List ℚ) (m : ℕ) :
    homEval u x y (binomHom c m) = aeval u (ofCoeffList c) * (x + y) ^ m := by
  induction m <;>
    simp_all only [binomHom, Function.iterate_succ_apply', homEval_mulLin, homEval,
      List.length_nil, Function.iterate_zero_apply, Rat.cast_one] <;> ring

/-- A polynomial of degree `m` in `κ` has `m + 1` Bernstein coefficients. -/
theorem length_bernstein (lo hi : ℚ) (P : List (List ℚ)) :
    (bernstein lo hi P).length = P.length := by
  match P with
  | [] | [_] => rfl
  | c :: d :: P =>
    have ih := length_bernstein lo hi (d :: P)
    exact (length_biAdd (by simp [length_binomHom, mulLin, length_mulLinAux, ih])).trans
      (length_binomHom _ _)

/-- **The homogeneous Bernstein identity.** With `x + y = hi - lo` and `lo x + hi y = κ (hi - lo)`
(that is `x = hi - κ` and `y = κ - lo` when `lo < hi`),
`Σ_k b_k (u) x ^ (m - k) y ^ k = (hi - lo) ^ m P (u, κ)` for `P = c :: P'` of degree
`m = P'.length` in `κ`. -/
theorem homEval_bernstein {lo hi : ℚ} {κ : ℝ} (hs : x + y = hi - lo)
    (hl : lo * x + hi * y = κ * (hi - lo)) (c : List ℚ) (P : List (List ℚ)) :
    homEval u x y (bernstein lo hi (c :: P)) =
      ((hi : ℝ) - lo) ^ P.length * biEval (c :: P) u κ := by
  induction P generalizing c with
  | nil => simp [bernstein, homEval]
  | cons d P ih =>
    rw [bernstein, homEval_biAdd (by simp [length_binomHom, mulLin, length_mulLinAux,
      length_bernstein]), homEval_binomHom, homEval_mulLin, ih, hs, hl]
    simp only [biEval_cons, List.length_cons]; ring

/-- A homogeneous list with nonnegative entries has a nonnegative value at `x, y ≥ 0`. -/
private theorem homEval_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ {h : List (List ℚ)}, (∀ b ∈ h, 0 ≤ aeval u (ofCoeffList b)) → 0 ≤ homEval u x y h
  | [], _ => le_rfl
  | b :: _, hh => add_nonneg (mul_nonneg (hh b List.mem_cons_self) (pow_nonneg hx _))
      (mul_nonneg hy (homEval_nonneg hx hy fun c hc => hh c (List.mem_cons_of_mem b hc)))

/-- A nonempty homogeneous list with positive entries has a positive value at `x, y ≥ 0` with
`x + y > 0`. -/
private theorem homEval_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    ∀ {h : List (List ℚ)}, h ≠ [] → (∀ b ∈ h, 0 < aeval u (ofCoeffList b)) → 0 < homEval u x y h
  | [], hne, _ => absurd rfl hne
  | [b], _, hh => by simpa [homEval] using hh b List.mem_cons_self
  | b :: c :: t, _, hh =>
    have hb := hh b List.mem_cons_self
    have hrest := homEval_pos hx hy hxy (List.cons_ne_nil c t) fun d hd =>
      hh d (List.mem_cons_of_mem b hd)
    (by grind : 0 < x ∨ 0 < y).elim
      (fun hx' => add_pos_of_pos_of_nonneg (mul_pos hb (pow_pos hx' _)) (mul_nonneg hy hrest.le))
      (fun hy' => add_pos_of_nonneg_of_pos (mul_nonneg hb.le (pow_nonneg hx _)) (mul_pos hy' hrest))

/-- **Nonnegativity from Bernstein coefficients.** If every Bernstein coefficient of `P` on
`[lo, hi]` (with `lo < hi`) is nonnegative at `u`, then `P (u, κ) ≥ 0` for `κ ∈ [lo, hi]`. -/
theorem biEval_nonneg_of_bernstein {lo hi : ℚ} (hlh : lo < hi) {P : List (List ℚ)}
    (hb : ∀ b ∈ bernstein lo hi P, 0 ≤ aeval u (ofCoeffList b)) {κ : ℝ}
    (hκ : κ ∈ Icc (lo : ℝ) hi) : 0 ≤ biEval P u κ := by
  cases P with
  | nil => exact le_rfl
  | cons c P =>
    have h := homEval_nonneg (sub_nonneg.2 hκ.2) (sub_nonneg.2 hκ.1) hb
    rw [homEval_bernstein (κ := κ) (by ring) (by ring)] at h
    exact nonneg_of_mul_nonneg_right h (pow_pos (sub_pos.2 (Rat.cast_lt.2 hlh)) _)

/-- **Positivity from Bernstein coefficients.** If `P` is nonempty and every Bernstein
coefficient of `P` on `[lo, hi]` (with `lo < hi`) is positive at `u`, then `P (u, κ) > 0` for
`κ ∈ [lo, hi]`. -/
theorem biEval_pos_of_bernstein {lo hi : ℚ} (hlh : lo < hi) {P : List (List ℚ)} (hP : P ≠ [])
    (hb : ∀ b ∈ bernstein lo hi P, 0 < aeval u (ofCoeffList b)) {κ : ℝ}
    (hκ : κ ∈ Icc (lo : ℝ) hi) : 0 < biEval P u κ := by
  cases P with
  | nil => exact absurd rfl hP
  | cons c P =>
    have h := homEval_pos (sub_nonneg.2 hκ.2) (sub_nonneg.2 hκ.1)
      (by linarith [(Rat.cast_lt (K := ℝ)).2 hlh])
      (List.length_pos_iff.1 (by simp [length_bernstein])) hb
    rw [homEval_bernstein (κ := κ) (by ring) (by ring)] at h
    exact pos_of_mul_pos_right h (pow_nonneg (sub_nonneg.2 (Rat.cast_le.2 hlh.le)) _)

end Bernstein

/-! ### Compiled Bernstein implementation -/

private def lcmDensBiAux (d : ℕ) (P : List (List ℚ)) : ℕ :=
  P.foldl (fun acc row => Nat.lcm acc (lcmDens row)) d

private theorem lcmDensBiAux_spec (P : List (List ℚ)) (d : ℕ) (hd : 0 < d) :
    0 < lcmDensBiAux d P ∧ d ∣ lcmDensBiAux d P ∧
      ∀ row ∈ P, ∀ q ∈ row, q.den ∣ lcmDensBiAux d P := by
  induction P generalizing d with
  | nil => exact ⟨hd, dvd_refl d, by simp⟩
  | cons row P ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lcm d (lcmDens row)) (Nat.lcm_pos hd (one_le_lcmDens row))
    exact ⟨h1, (Nat.dvd_lcm_left _ _).trans h2, fun r hr q hq => (List.mem_cons.mp hr).elim
      (fun h => (dvd_lcmDens (h ▸ hq)).trans ((Nat.dvd_lcm_right _ _).trans h2)) (h3 r · q hq)⟩

private def clearRow (D : ℕ) (row : List ℚ) : List ℤ :=
  row.map fun q => q.num * ((D / q.den : ℕ) : ℤ)

private theorem ofCoeffList_clearRow {D : ℕ} {row : List ℚ} (hD : ∀ q ∈ row, q.den ∣ D) :
    (ofCoeffList (CoeffList.trim (clearRow D row))).map (algebraMap ℤ ℚ) =
      C (D : ℚ) * ofCoeffList row := by
  rw [CoeffList.ofCoeffList_trim, Polynomial.map_ofCoeffList, clearRow, List.map_map,
    ← Polynomial.ofCoeffList_map_mul]
  exact congrArg ofCoeffList (List.map_congr_left fun q hq => (Rat.clearDenom_entry (hD q hq)).symm)

private def linComb3ZLoop (a b s : ℤ) (p q r acc : List ℤ) : List ℤ :=
  match p with
  | x :: xs =>
    match q with
    | y :: ys =>
      match r with
      | z :: zs => linComb3ZLoop a b s xs ys zs ((a * x + b * y + s * z) :: acc)
      | [] => linComb3ZLoop a b s xs ys [] ((a * x + b * y) :: acc)
    | [] => linComb3ZLoop a b s xs [] r.tail ((a * x + s * r.headD 0) :: acc)
  | [] =>
    if q.isEmpty && r.isEmpty then acc.reverse
    else linComb3ZLoop a b s [] q.tail r.tail ((b * q.headD 0 + s * r.headD 0) :: acc)
termination_by p.length + q.length + r.length
decreasing_by
  all_goals first | (simp_all; omega) | (cases q <;> cases r <;> simp_all; omega)

private theorem ofCoeffList_linComb3ZLoop (a b s : ℤ) (p q r acc : List ℤ) :
    ofCoeffList (linComb3ZLoop a b s p q r acc) =
      ofCoeffList acc.reverse +
        X ^ acc.length * (C a * ofCoeffList p + C b * ofCoeffList q + C s * ofCoeffList r) := by
  fun_induction linComb3ZLoop a b s p q r acc with
  | case4 _ _ _ h => simp_all [List.isEmpty_iff]
  | case1 _ _ _ _ _ _ _ ih | case2 _ _ _ _ _ ih =>
    simp [ih, ofCoeffList_append, ofCoeffList_cons, pow_succ]
    ring
  | case3 r _ _ _ ih =>
    rw [ih]
    cases r <;> simp [ofCoeffList_append, ofCoeffList_cons, pow_succ] <;> ring
  | case5 q r _ _ ih =>
    rw [ih]
    cases q <;> cases r <;> simp [ofCoeffList_append, ofCoeffList_cons, pow_succ] <;> ring

private def bernsteinStepZAux (aZ bZ : ℤ) (powDen : ℕ) (cZ prev : List ℤ) :
    List (List ℤ) → List ℕ → List (List ℤ) → List (List ℤ)
  | [], [p], acc =>
    let s : ℤ := if cZ.isEmpty then 0 else ((powDen * p : ℕ) : ℤ)
    (linComb3ZLoop aZ bZ s [] prev cZ [] :: acc).reverse
  | h :: hs, p :: ps, acc =>
    let s : ℤ := if cZ.isEmpty then 0 else ((powDen * p : ℕ) : ℤ)
    bernsteinStepZAux aZ bZ powDen cZ h hs ps (linComb3ZLoop aZ bZ s h prev cZ [] :: acc)
  | _, _, acc => acc.reverse

private def ScaledEq (trim : Bool) (scale : ℚ) (H : List (List ℤ)) (B : List (List ℚ)) : Prop :=
  List.Forall₂ (fun hz bq =>
    (ofCoeffList hz).map (algebraMap ℤ ℚ) = C scale * ofCoeffList bq ∧
      (trim = true → CoeffList.IsTrimmed bq)) H B

private theorem scaledEq_linComb3Z {lo hi : ℚ} {aZ bZ : ℤ} {denP denLH powDen : ℕ}
    (ha : (denLH : ℚ) * lo = aZ) (hb : (denLH : ℚ) * hi = bZ)
    {c : List ℚ} {cZ : List ℤ}
    (hc : (ofCoeffList cZ).map (algebraMap ℤ ℚ) = C (denP : ℚ) * ofCoeffList c)
    {hZ prevZ : List ℤ} {hQ prevQ : List ℚ}
    (hh : (ofCoeffList hZ).map (algebraMap ℤ ℚ) = C ((denP : ℚ) * powDen) * ofCoeffList hQ)
    (hprev : (ofCoeffList prevZ).map (algebraMap ℤ ℚ) = C ((denP : ℚ) * powDen) * ofCoeffList prevQ)
    (p : ℕ) :
    (ofCoeffList (linComb3ZLoop aZ bZ (if cZ.isEmpty then 0 else ((powDen * denLH * p : ℕ) : ℤ))
        hZ prevZ cZ [])).map (algebraMap ℤ ℚ) =
      C ((denP : ℚ) * (powDen * denLH : ℕ)) *
        ofCoeffList (CoeffList.add (CoeffList.smul (p : ℚ) c)
          (CoeffList.add (CoeffList.smul lo hQ) (CoeffList.smul hi prevQ))) := by
  simp only [ofCoeffList_linComb3ZLoop, List.reverse_nil, ofCoeffList_nil, zero_add,
    List.length_nil, pow_zero, one_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  simp only [eq_intCast, CoeffList.ofCoeffList_add, CoeffList.ofCoeffList_smul, hh, hprev,
    ← ha, ← hb, Nat.cast_mul, map_mul]
  split_ifs with h0
  · simp only [List.isEmpty_iff.mp h0, ofCoeffList_nil, Polynomial.map_zero] at hc ⊢
    linear_combination C (denLH : ℚ) * C (powDen : ℚ) * C (p : ℚ) * hc
  · simp only [hc, Int.cast_mul, Int.cast_natCast, map_mul]
    ring

private theorem bernsteinStepZAux_spec {t : Bool} {lo hi : ℚ} {aZ bZ : ℤ} {denP denLH powDen : ℕ}
    (ha : (denLH : ℚ) * lo = aZ) (hb : (denLH : ℚ) * hi = bZ)
    {c : List ℚ} {cZ : List ℤ}
    (hc : (ofCoeffList cZ).map (algebraMap ℤ ℚ) = C (denP : ℚ) * ofCoeffList c)
    (prevZ : List ℤ) (prevQ : List ℚ)
    (hprev : (ofCoeffList prevZ).map (algebraMap ℤ ℚ) = C ((denP : ℚ) * powDen) * ofCoeffList prevQ)
    {H : List (List ℤ)} {B : List (List ℚ)} (hHB : ScaledEq t ((denP : ℚ) * powDen) H B)
    (ps : List ℕ) (hps : ps.length = H.length + 1)
    (accZ : List (List ℤ)) (accQ : List (List ℚ))
    (hacc : ScaledEq true ((denP : ℚ) * (powDen * denLH : ℕ)) accZ.reverse accQ) :
    ScaledEq true ((denP : ℚ) * (powDen * denLH : ℕ))
      (bernsteinStepZAux aZ bZ (powDen * denLH) cZ prevZ H ps accZ)
      (accQ ++ biAdd (ps.map fun p : ℕ => CoeffList.smul (p : ℚ) c) (mulLinAux lo hi prevQ B)) := by
  induction hHB generalizing prevZ prevQ ps accZ accQ with
  | nil =>
    rcases ps with _ | ⟨p, _ | _⟩ <;> simp at hps
    have h0 := scaledEq_linComb3Z ha hb hc (hZ := []) (hQ := []) (by simp) hprev p
    simpa [bernsteinStepZAux, mulLinAux, biAdd, ScaledEq, List.reverse_cons] using
      List.rel_append hacc (.cons ⟨by simpa using h0, fun _ => CoeffList.isTrimmed_add _ _⟩ .nil)
  | @cons hZ bQ hs bs hrel _ ih =>
    obtain ⟨p, ps, rfl⟩ : ∃ p ps', ps = p :: ps' := by cases ps <;> simp_all
    have hacc' : ScaledEq true _ (_ ++ _) (_ ++ _) := List.rel_append hacc (.cons
      ⟨scaledEq_linComb3Z ha hb hc hrel.1 hprev p, fun _ => CoeffList.isTrimmed_add _ _⟩ .nil)
    have h1 := ih hZ bQ hrel.1 ps (by simpa using hps) _ _ (by rwa [List.reverse_cons])
    simpa [bernsteinStepZAux, mulLinAux, biAdd, List.append_assoc] using h1

private def bernsteinLoopZ (aZ bZ : ℤ) (denP denLH : ℕ) :
    List (List ℚ) → List (List ℤ) → List ℕ → ℕ → List (List ℤ) × ℕ
  | [], H, _, powDen => (H, powDen)
  | c :: cs, H, pascal, powDen =>
    let powDen' := powDen * denLH
    let pascal' := pascalNext pascal
    let cZ := CoeffList.trim (clearRow denP c)
    let H' := bernsteinStepZAux aZ bZ powDen' cZ [] H pascal' []
    bernsteinLoopZ aZ bZ denP denLH cs H' pascal' powDen'

private theorem bernsteinLoopZ_spec {lo hi : ℚ} {aZ bZ : ℤ} {denP denLH : ℕ}
    (ha : (denLH : ℚ) * lo = aZ) (hb : (denLH : ℚ) * hi = bZ)
    (cs : List (List ℚ)) (hcs : ∀ row ∈ cs, ∀ q ∈ row, q.den ∣ denP)
    (d : List ℚ) (tailP : List (List ℚ)) (H : List (List ℤ))
    (hH : ScaledEq (!tailP.isEmpty) ((denP : ℚ) * (denLH ^ tailP.length : ℕ)) H
      (bernstein lo hi (d :: tailP))) :
    let res := bernsteinLoopZ aZ bZ denP denLH cs H
      ((List.range (tailP.length + 1)).map tailP.length.choose) (denLH ^ tailP.length)
    res.2 = denLH ^ (tailP.length + cs.length) ∧
      ScaledEq (!cs.isEmpty || !tailP.isEmpty)
        ((denP : ℚ) * (denLH ^ (tailP.length + cs.length) : ℕ))
        res.1 (bernstein lo hi (cs.reverse ++ d :: tailP)) := by
  induction cs generalizing d tailP H with
  | nil => exact ⟨rfl, by simpa [bernsteinLoopZ] using hH⟩
  | cons c cs ih =>
    simp only [bernsteinLoopZ, pascalNext_choose]
    have hstep := bernsteinStepZAux_spec ha hb (ofCoeffList_clearRow (hcs c List.mem_cons_self))
      [] [] (by simp) hH ((List.range (tailP.length + 2)).map (tailP.length + 1).choose)
      (by simp [hH.length_eq, length_bernstein]) [] [] .nil
    obtain ⟨h1, h2⟩ := ih (fun r hr => hcs r (List.mem_cons_of_mem c hr)) c (d :: tailP) _
      (by simpa [bernstein, mulLin, pow_succ, binomHom_succ_eq_choose] using hstep)
    rw [List.length_cons, pow_succ, Nat.add_assoc _ 1 cs.length, Nat.add_comm 1 cs.length] at h1 h2
    exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩

private def unscaleRow (totalDen : ℕ) (row : List ℤ) : List ℚ :=
  let dZ : ℤ := totalDen
  (CoeffList.trim row).map fun z => Rat.divInt z dZ

private theorem unscaleRow_eq_of_scaledEq {totalDen : ℕ} (hD : 0 < totalDen)
    {hz : List ℤ} {bq : List ℚ} (hb : CoeffList.IsTrimmed bq)
    (h : (ofCoeffList hz).map (algebraMap ℤ ℚ) = C (totalDen : ℚ) * ofCoeffList bq) :
    unscaleRow totalDen hz = bq := by
  have hne : (totalDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ((CoeffList.isTrimmed_trim hz).map _ fun z hz0 => by
    simpa [Rat.divInt_eq_div, hne] using hz0).eq_of_ofCoeffList_eq hb ?_
  have hfun : (fun z : ℤ => Rat.divInt z totalDen) = ((totalDen : ℚ)⁻¹ * ·) ∘ algebraMap ℤ ℚ :=
    funext fun z => by simp [Rat.divInt_eq_div, div_eq_inv_mul]
  rw [hfun, ← List.map_map, Polynomial.ofCoeffList_map_mul, ← Polynomial.map_ofCoeffList,
    CoeffList.ofCoeffList_trim, h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- Compiled implementation of `bernstein`. For degree `m` (`P.length = m + 1`), after clearing
denominators once into exact integers and trimming trailing zeros on each row, the bottom-up
Horner pass advances a Pascal row of length `k + 1` at step `k = 1 .. m` (`O(m^2)`
Pascal-triangle entries total) and fuses the three row updates across the trimmed
`u`-coefficient rows in exact arbitrary-precision integers (whose values grow with
`(Nat.lcm lo.den hi.den) ^ m` and the binomial entries, increasing bit-lengths with `m`), then
trims and divides back into `ℚ` once at the end. -/
def bernsteinImpl (lo hi : ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | [c] => [c]
  | c :: d :: P =>
    let denLH := Nat.lcm lo.den hi.den
    let aZ : ℤ := lo.num * ((denLH / lo.den : ℕ) : ℤ)
    let bZ : ℤ := hi.num * ((denLH / hi.den : ℕ) : ℤ)
    let full := c :: d :: P
    let denP := lcmDensBiAux 1 full
    match full.reverse with
    | [] => []
    | last :: revTail =>
      let (H, powDen) :=
        bernsteinLoopZ aZ bZ denP denLH revTail [CoeffList.trim (clearRow denP last)] [1] 1
      H.map (unscaleRow (denP * powDen))

/-- Unconditional `@[csimp]` replacement of `bernstein` by `bernsteinImpl`. -/
@[csimp] theorem bernstein_eq_bernsteinImpl : @bernstein = @bernsteinImpl :=
  funext fun lo => funext fun hi => funext fun
    | [] | [_] => rfl
    | c :: d :: rest => by
      obtain ⟨init, last, hinit⟩ := (List.eq_nil_or_concat (d :: rest)).resolve_left (by simp)
      obtain ⟨hdenP, _, hdvdP⟩ := lcmDensBiAux_spec (c :: d :: rest) 1 Nat.one_pos
      obtain ⟨hpow, hscaled⟩ := bernsteinLoopZ_spec
        (Rat.clearDenom_entry (Nat.dvd_lcm_left lo.den hi.den))
        (Rat.clearDenom_entry (Nat.dvd_lcm_right lo.den hi.den)) (c :: init).reverse
        (fun r hr => hdvdP r (by grind)) last [] [CoeffList.trim (clearRow _ last)]
        (.cons ⟨by simpa using ofCoeffList_clearRow (hdvdP last (by simp [hinit])), by simp⟩ .nil)
      simp only [List.length_nil, Nat.zero_add, List.range_one, List.map_singleton, Nat.choose_self,
        pow_zero, List.reverse_reverse, ← List.concat_eq_append, List.concat_cons, ← hinit,
        List.isEmpty_reverse, List.isEmpty_cons, Bool.not_false, Bool.true_or] at hpow hscaled
      simp only [bernsteinImpl, show (c :: d :: rest).reverse = last :: (c :: init).reverse by
        simp [hinit]]
      rw [eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
      exact hscaled.imp fun hz bq ⟨h1, h2⟩ => unscaleRow_eq_of_scaledEq
        (hpow ▸ Nat.mul_pos hdenP (Nat.pow_pos (Nat.lcm_pos lo.den_pos hi.den_pos))) (h2 rfl)
        (by rwa [Nat.cast_mul, hpow])

/-! ### Subdivision trees -/

/-- A **subdivision** of a box `[κ₁, κ₂] × [u₁, u₂]`: a leaf, or a split at a rational point in
`κ` or in `u` with a subdivision of each side. -/
inductive BoxTree where
  /-- A cell checked as a whole. -/
  | leaf
  /-- A split of `[κ₁, κ₂]` at `m`, with the subdivisions of `[κ₁, m]` and `[m, κ₂]`. -/
  | splitK (m : ℚ) (lo hi : BoxTree)
  /-- A split of `[u₁, u₂]` at `m`, with the subdivisions of `[u₁, m]` and `[m, u₂]`. -/
  | splitU (m : ℚ) (lo hi : BoxTree)
  deriving Repr

/-- Runs the cell check `leaf κ₁ κ₂ u₁ u₂` on every cell of the subdivision `t` of
`[κ₁, κ₂] × [u₁, u₂]` (with `u₂ = none` for `u ≥ u₁`). -/
@[expose] def boxCheck (leaf : ℚ → ℚ → ℚ → Option ℚ → Bool) :
    BoxTree → ℚ → ℚ → ℚ → Option ℚ → Bool
  | .leaf, k₁, k₂, u₁, u₂ => leaf k₁ k₂ u₁ u₂
  | .splitK m l r, k₁, k₂, u₁, u₂ => boxCheck leaf l k₁ m u₁ u₂ && boxCheck leaf r m k₂ u₁ u₂
  | .splitU m l r, k₁, k₂, u₁, u₂ =>
    boxCheck leaf l k₁ k₂ u₁ (some m) && boxCheck leaf r k₁ k₂ m u₂

/-- **Soundness of the subdivision.** If an accepted cell check proves `Q u κ` on its cell, an
accepted `boxCheck` proves `Q u κ` on the whole box. -/
theorem forall_of_boxCheck {leaf : ℚ → ℚ → ℚ → Option ℚ → Bool} {Q : ℝ → ℝ → Prop}
    (hleaf : ∀ k₁ k₂ u₁ u₂, leaf k₁ k₂ u₁ u₂ = true →
      ∀ κ ∈ Icc (k₁ : ℝ) k₂, ∀ u ∈ bandSet u₁ u₂, Q u κ)
    {t : BoxTree} {k₁ k₂ u₁ : ℚ} {u₂ : Option ℚ} (h : boxCheck leaf t k₁ k₂ u₁ u₂ = true)
    {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂) {u : ℝ} (hu : u ∈ bandSet u₁ u₂) : Q u κ := by
  induction t generalizing k₁ k₂ u₁ u₂ with
  | leaf => exact hleaf _ _ _ _ h κ hκ u hu
  | splitK m l r ihl ihr =>
    simp only [boxCheck, Bool.and_eq_true] at h
    exact (le_total κ m).elim (fun hm => ihl h.1 ⟨hκ.1, hm⟩ hu) (fun hm => ihr h.2 ⟨hm, hκ.2⟩ hu)
  | splitU m l r ihl ihr =>
    simp only [boxCheck, Bool.and_eq_true] at h
    exact (le_total u m).elim
      (fun hm => ihl h.1 hκ ⟨hu.1, fun _ hb => Option.mem_some_iff.1 hb ▸ hm⟩)
      (fun hm => ihr h.2 hκ ⟨hm, hu.2⟩)

/-- The cell check of `nonnegBox`: `κ₁ < κ₂` and every Bernstein coefficient of `P` on
`[κ₁, κ₂]` is nonnegative on `[u₁, u₂]`. -/
@[expose] def nonnegCell (P : List (List ℚ)) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) : Bool :=
  decide (k₁ < k₂) && (bernstein k₁ k₂ P).all fun b => nonnegOn b u₁ u₂

/-- The cell check of `posBox`: `P` is nonempty, `κ₁ < κ₂`, and every Bernstein coefficient of
`P` on `[κ₁, κ₂]` is positive on `[u₁, u₂]`. -/
@[expose] def posCell (P : List (List ℚ)) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) : Bool :=
  !P.isEmpty && decide (k₁ < k₂) && (bernstein k₁ k₂ P).all fun b => posOn b u₁ u₂

/-- **Nonnegativity certificate on a box.** Acceptance certifies `P (u, κ) ≥ 0` for
`κ ∈ [κ₁, κ₂]` and `u ∈ [u₁, u₂]` (`u ≥ u₁` when `u₂ = none`) using the subdivision `t`.
Rejection is inconclusive. -/
@[expose] def nonnegBox (P : List (List ℚ)) (t : BoxTree) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) :
    Bool :=
  boxCheck (nonnegCell P) t k₁ k₂ u₁ u₂

/-- **Positivity certificate on a box.** As `nonnegBox`, for `P (u, κ) > 0`. -/
@[expose] def posBox (P : List (List ℚ)) (t : BoxTree) (k₁ k₂ u₁ : ℚ) (u₂ : Option ℚ) : Bool :=
  boxCheck (posCell P) t k₁ k₂ u₁ u₂

/-- **Soundness of `nonnegBox`.** -/
theorem biEval_nonneg_of_nonnegBox {P : List (List ℚ)} {t : BoxTree} {k₁ k₂ u₁ : ℚ}
    {u₂ : Option ℚ} (h : nonnegBox P t k₁ k₂ u₁ u₂ = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {u : ℝ} (hu : u ∈ bandSet u₁ u₂) : 0 ≤ biEval P u κ :=
  forall_of_boxCheck (Q := fun u κ => 0 ≤ biEval P u κ) (fun _ _ _ _ hc _ hκ _ hu => by
    simp only [nonnegCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    exact biEval_nonneg_of_bernstein hc.1
      (fun e he => by simpa only [eval_map_algebraMap] using eval_nonneg_of_nonnegOn (hc.2 e he) hu)
      hκ) h hκ hu

/-- **Soundness of `posBox`.** -/
theorem biEval_pos_of_posBox {P : List (List ℚ)} {t : BoxTree} {k₁ k₂ u₁ : ℚ}
    {u₂ : Option ℚ} (h : posBox P t k₁ k₂ u₁ u₂ = true) {κ : ℝ} (hκ : κ ∈ Icc (k₁ : ℝ) k₂)
    {u : ℝ} (hu : u ∈ bandSet u₁ u₂) : 0 < biEval P u κ :=
  forall_of_boxCheck (Q := fun u κ => 0 < biEval P u κ) (fun _ _ _ _ hc _ hκ _ hu => by
    simp only [posCell, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true] at hc
    exact biEval_pos_of_bernstein hc.1.2 hc.1.1 (fun e he => eval_pos_of_posOn (hc.2 e he) hu) hκ)
    h hκ hu

end Cslib.RealRoot
