/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.Algorithms.Ellipsoid.Rounded
public import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Perturbation

/-!
# Khachiyan's algorithm decides feasibility of integer linear inequalities

`isFeasible A b` runs the ellipsoid method with rounding on an integer system
`∑ j, A i j * x j ≤ b i`, in exact rational arithmetic, and decides whether the system has a
rational solution (`isFeasible_iff`). This is the algorithm in the proof of Theorem 4.18 of
[KorteVygen2008], due to [Khachiyan1979], for the feasibility problem of Proposition 4.16. Its
running time is not analysed here.

The algorithm:

1. Add two zero columns, so that the dimension `n` is at least `2`, as the analysis of the rounded
   method needs. This does not change whether the system has a solution.
2. Loosen every inequality by `ε = 1 / (m C + 1)`, where `C` bounds a Farkas certificate. By
   `Cslib.ForMathlib.Matrix.exists_mulVec_le_add_iff` this does not change whether the system has
   a solution, and by `Cslib.ForMathlib.Matrix.exists_box_subset_mulVec_le_add` the loosened system
   then contains a ball of radius `r = ε / (n (B + 1))` inside the ball of radius `R` about `0`.
3. Start from the ball of radius `R` about `0`. For `N > 5 n² ln (R / r)` steps: if the center
   solves the loosened system, answer yes; otherwise cut with the first violated inequality, and
   round the new shape and center to the grid `2⁻ᵖ`.
4. Answer no.

A yes answer is right by step 2. If the system has a solution, every cut keeps the ball of
solutions, and `IsRoundedRun.exists_lt_of_ball_subset` shows that this cannot go on for `N` steps.

The new shape `(2n² + 3) / (2n²) (A - 2 / (n + 1) (A a)(A a)ᵀ / (aᵀ A a))` is rational, and is
rounded down entrywise. The new center `c - (A a) / ((n + 1) √(aᵀ A a))` needs a square root, but
rounding it needs none: for `u ≥ 0` and `s > 0`, `⌊2ᵖ u / √s⌋ = Nat.sqrt ⌊4ᵖ u² / s⌋`.

## Main definitions

* `Cslib.Algorithms.Ellipsoid.Khachiyan.RatState`, with `RatState.toReal` into
  `Cslib.Algorithms.Ellipsoid.State`: an ellipsoid with rational shape and center.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.step`: one rounded step over `ℚ`, rounding the shape with
  `Rat.roundDown`.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.search`: the run, cutting with the first violated
  inequality, as a loop over `StoredState`, which keeps the shape and center as arrays. A `Matrix`
  is a function, so passing matrices from step to step would recompute every earlier step.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasible`: the algorithm, with its parameters `ε`, `R`,
  `N` and `p` computed from the size of the system.

## Main results

* `Cslib.Algorithms.Ellipsoid.Khachiyan.isRoundedCut_step`: a step is a rounded cut, with
  `δ = 2⁻ᵖ`.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.search_eq_true`: if the solutions contain a ball of
  radius `r` inside the first ball and `N` and `p` are large enough, the search finds a solution.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasible_iff`: `isFeasible A b = true` exactly when the
  system has a rational solution.

## Differences from the source

* **Inputs.** The source takes a rational system and states its parameters through the encoding
  length. Here the system is integer, and `ε`, `R`, `N` and `p` are computed from the number of
  rows `m`, of columns `n` and the largest entry `B`, through the bounds of
  `Matrix.exists_int_farkas_certificate` and `Matrix.exists_int_mulVec_le`. They are polynomial in
  the encoding length after taking logarithms.
* **Box constraints.** The source adds `-R ≤ x ≤ R` to the loosened system and checks the centers
  against both. Here only the loosened system is checked: the ball of solutions lies in the first
  ball anyway.
* **Dimension.** The source assumes `n ≥ 2` for the analysis of the rounded method. Here two zero
  columns are added.
* **Parameters.** The source takes `N = ⌈10 n² (2 log n + 5 size)⌉` steps and
  `p = ⌈6N + log (9n³)⌉`. Here `N = 5 n² (⌊log₂ (R / r)⌋ + 1) + 1` and
  `p = 2N + ⌈log₂ (108 n³)⌉`, which meet the hypotheses of `IsRoundedRun.exists_lt_of_ball_subset`.
* **Rounding.** The source computes the new center and shape "up to `p` decimal places", and its
  analysis uses an error of `2⁻ᵖ`. Here the shape is rounded down entrywise to the grid `2⁻ᵖ`, which
  keeps it symmetric, and the center is rounded through `Nat.sqrt`.
* **Sign of the cut.** The source cuts with `a_k := -a` for a violated inequality `a x ≤ β`, and
  keeps `a_k x ≥ a_k x_k`. Here the cut normal is `a` itself, and the kept half is
  `a x ≤ a x_k`, as in `IsRoundedCut`.
* **Result.** The source's algorithm finds an optimum basic solution of a linear program, through
  Proposition 4.16. Here only feasibility is decided, and no running time is claimed.

## References

* [B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2008],
  4th ed., Section 4.5, Proposition 4.17 and Theorem 4.18
* [L. G. Khachiyan, *A polynomial algorithm in linear programming*][Khachiyan1979]
-/

public section

namespace Cslib.Algorithms.Ellipsoid.Khachiyan

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One rounded step over `ℚ` -/

section Step

/-- The state of the method over `ℚ`: the ellipsoid `E(shape, center)`. -/
structure RatState (ι : Type*) where
  /-- The shape matrix of the current ellipsoid. -/
  shape : Matrix ι ι ℚ
  /-- The center of the current ellipsoid. -/
  center : ι → ℚ

/-- The same ellipsoid over `ℝ`. -/
@[expose] noncomputable def RatState.toReal (s : RatState ι) : State ι where
  shape := s.shape.map (Rat.cast : ℚ → ℝ)
  center := fun i => (s.center i : ℝ)

/-- The enlarged shape `(2n² + 3) / (2n²) · (A - 2 / (n + 1) · (A a)(A a)ᵀ / (aᵀ A a))` over `ℚ`,
which needs no square root. -/
@[expose] def shapeQ (A : Matrix ι ι ℚ) (a : ι → ℚ) : Matrix ι ι ℚ :=
  ((2 * (Fintype.card ι : ℚ) ^ 2 + 3) / (2 * (Fintype.card ι : ℚ) ^ 2)) •
    (A - (2 / ((Fintype.card ι : ℚ) + 1) / (a ⬝ᵥ (A *ᵥ a))) • vecMulVec (A *ᵥ a) (A *ᵥ a))

/-- The new center, with the square root rounded exactly: `⌊|u| / √s⌋` on the grid `2⁻ᵖ` is
`Nat.sqrt ⌊u² 4ᵖ / s⌋ / 2ᵖ`, for `u = (A a)ᵢ / (n + 1)` and `s = aᵀ A a`. -/
@[expose] def centerQ (p : ℕ) (A : Matrix ι ι ℚ) (c a : ι → ℚ) : ι → ℚ := fun i =>
  let u := (A *ᵥ a) i / ((Fintype.card ι : ℚ) + 1)
  let t : ℚ := (Nat.sqrt ⌊u ^ 2 * 4 ^ p / (a ⬝ᵥ (A *ᵥ a))⌋₊ : ℚ) / 2 ^ p
  if u < 0 then c i + t else c i - t

/-- One rounded step with cut normal `a`: the enlarged shape rounded down entrywise to the grid
`2⁻ᵖ`, and the rounded center. -/
@[expose] def step (p : ℕ) (s : RatState ι) (a : ι → ℚ) : RatState ι where
  shape := (shapeQ s.shape a).map (Rat.roundDown (2 ^ p))
  center := centerQ p s.shape s.center a

omit [DecidableEq ι] in
private theorem map_mulVec_cast (A : Matrix ι ι ℚ) (v : ι → ℚ) :
    A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun i => (v i : ℝ)) = fun i => ((A *ᵥ v) i : ℝ) := by
  ext i
  exact (RingHom.map_mulVec (Rat.castHom ℝ) A v i).symm

omit [DecidableEq ι] in
/-- Over `ℝ`, `shapeQ` is the enlarged shape `enlargedCutShape`. -/
theorem map_shapeQ {A : Matrix ι ι ℚ} {a : ι → ℚ} (hs : 0 < a ⬝ᵥ (A *ᵥ a)) :
    (shapeQ A a).map (Rat.cast : ℚ → ℝ) =
      enlargedCutShape (A.map (Rat.cast : ℚ → ℝ)) (fun i => (a i : ℝ)) := by
  have hsR : (0 : ℝ) < ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := by exact_mod_cast hs
  have hsq := Real.sq_sqrt hsR.le
  have hs0 := (Real.sqrt_pos.2 hsR).ne'
  have hdot : (fun i => (a i : ℝ)) ⬝ᵥ (fun i => ((A *ᵥ a) i : ℝ)) =
      ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := (RingHom.map_dotProduct (Rat.castHom ℝ) _ _).symm
  rw [enlargedCutShape, Matrix.centralCutDir, map_mulVec_cast, hdot]
  ext i j
  simp only [shapeQ, map_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  field_simp
  rw [hsq]
  ring

/-- For `r ≥ 0`, `Nat.sqrt ⌊r⌋₊` is within `1` below `√r`. -/
private theorem nat_sqrt_floor_le {r : ℝ} (hr : 0 ≤ r) :
    (Nat.sqrt ⌊r⌋₊ : ℝ) ≤ √r ∧ √r < Nat.sqrt ⌊r⌋₊ + 1 := by
  refine ⟨Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (Nat.floor_le hr)), ?_⟩
  have hk := Nat.lt_succ_sqrt ⌊r⌋₊
  have h1 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  have h2 : (⌊r⌋₊ : ℝ) + 1 ≤ ((Nat.sqrt ⌊r⌋₊ : ℝ) + 1) ^ 2 := by
    have : ⌊r⌋₊ + 1 ≤ (Nat.sqrt ⌊r⌋₊ + 1) * (Nat.sqrt ⌊r⌋₊ + 1) := hk
    exact_mod_cast (show ⌊r⌋₊ + 1 ≤ (Nat.sqrt ⌊r⌋₊ + 1) ^ 2 by rw [sq]; exact this)
  calc √r < √(((Nat.sqrt ⌊r⌋₊ : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt hr (h1.trans_le h2)
    _ = _ := Real.sqrt_sq (by positivity)

omit [DecidableEq ι] in
/-- The rounded center is within `2⁻ᵖ` of the exact new center in each coordinate. -/
theorem abs_centerQ_sub_le (p : ℕ) {A : Matrix ι ι ℚ} {c a : ι → ℚ} (hs : 0 < a ⬝ᵥ (A *ᵥ a))
    (i : ι) :
    |(centerQ p A c a i : ℝ) - Matrix.centralCutCenter (A.map (Rat.cast : ℚ → ℝ))
      (fun i => (c i : ℝ)) (fun i => (a i : ℝ)) i| ≤ (2 ^ p)⁻¹ := by
  set s : ℚ := a ⬝ᵥ (A *ᵥ a)
  set u : ℚ := (A *ᵥ a) i / ((Fintype.card ι : ℚ) + 1)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  set r : ℝ := (u : ℝ) ^ 2 * 4 ^ p / s
  have hr : 0 ≤ r := by positivity
  have hfloor : ⌊u ^ 2 * 4 ^ p / s⌋₊ = ⌊r⌋₊ := by
    have e : (((u ^ 2 * 4 ^ p / s : ℚ)) : ℝ) = r := by push_cast; rfl
    rw [← e, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]
  obtain ⟨hlo, hhi⟩ := nat_sqrt_floor_le hr
  have hsqrt : √r = |(u : ℝ)| * 2 ^ p / √s := by
    rw [show r = ((u : ℝ) ^ 2 * 4 ^ p) / s from rfl, Real.sqrt_div' _ hsR.le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, show (4 : ℝ) ^ p = (2 ^ p) ^ 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm], Real.sqrt_sq h2.le]
  have hcen : Matrix.centralCutCenter (A.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ))
      (fun i => (a i : ℝ)) i = c i - (u : ℝ) / √s := by
    have hdot : (fun i => (a i : ℝ)) ⬝ᵥ (fun i => ((A *ᵥ a) i : ℝ)) =
        ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := (RingHom.map_dotProduct (Rat.castHom ℝ) _ _).symm
    simp only [Matrix.centralCutCenter, Matrix.centralCutDir, map_mulVec_cast, hdot,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [u, s, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    field_simp
  set t : ℝ := (Nat.sqrt ⌊r⌋₊ : ℝ)
  have hsq0 : (0 : ℝ) < √s := Real.sqrt_pos.2 hsR
  have hclose : |(|(u : ℝ)| / √s) - t / 2 ^ p| ≤ (2 ^ p)⁻¹ := by
    have e : |(u : ℝ)| / √s = √r / 2 ^ p := by rw [hsqrt]; field_simp
    rw [e, ← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2, inv_mul_cancel₀ h2.ne', abs_le]
    constructor <;> linarith
  have hval : (centerQ p A c a i : ℝ) =
      if u < 0 then (c i : ℝ) + t / 2 ^ p else (c i : ℝ) - t / 2 ^ p := by
    simp only [centerQ]
    split_ifs <;> simp [t, hfloor, u, s]
  rw [hval, hcen]
  split_ifs with hu
  · have hu' : (u : ℝ) < 0 := by exact_mod_cast hu
    rw [abs_of_neg hu'] at hclose
    rw [show (c i : ℝ) + t / 2 ^ p - (c i - u / √s) = -(-(u : ℝ) / √s - t / 2 ^ p) by ring,
      abs_neg]
    simpa [neg_div] using hclose
  · have hu' : (0 : ℝ) ≤ u := by exact_mod_cast not_lt.1 hu
    rw [abs_of_nonneg hu'] at hclose
    rw [show (c i : ℝ) - t / 2 ^ p - (c i - u / √s) = (u : ℝ) / √s - t / 2 ^ p by ring]
    exact hclose

omit [DecidableEq ι] in
private theorem isSymm_shapeQ {A : Matrix ι ι ℚ} (hA : A.IsSymm) (a : ι → ℚ) :
    (shapeQ A a).IsSymm := by
  ext i j
  have hij : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [shapeQ, transpose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    smul_eq_mul, hij]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem cast_ne_zero {a : ι → ℚ} (ha : a ≠ 0) : (fun i => (a i : ℝ)) ≠ 0 := by
  intro h
  exact ha (funext fun i => by simpa using congrFun h i)

omit [DecidableEq ι] in
/-- A positive definite shape gives `aᵀ A a > 0` for a nonzero normal `a`. -/
theorem dotProduct_mulVec_pos {s : RatState ι} {a : ι → ℚ} (hA : s.toReal.shape.PosDef)
    (ha : a ≠ 0) : 0 < a ⬝ᵥ (s.shape *ᵥ a) := by
  have := hA.dotProduct_mulVec_pos (cast_ne_zero ha)
  have hdot : (fun i => (a i : ℝ)) ⬝ᵥ (fun i => ((s.shape *ᵥ a) i : ℝ)) =
      ((a ⬝ᵥ (s.shape *ᵥ a) : ℚ) : ℝ) := (RingHom.map_dotProduct (Rat.castHom ℝ) _ _).symm
  rw [star_trivial, RatState.toReal, map_mulVec_cast, hdot] at this
  exact_mod_cast this

omit [DecidableEq ι] in
/-- A rounded step from a positive definite shape, with a nonzero normal, is a rounded cut in the
sense of `IsRoundedCut`, with `δ = 2⁻ᵖ`. -/
theorem isRoundedCut_step (p : ℕ) {s : RatState ι} {a : ι → ℚ} (hA : s.toReal.shape.PosDef)
    (ha : a ≠ 0) :
    IsRoundedCut (2 ^ p)⁻¹ s.toReal.shape s.toReal.center (fun i => (a i : ℝ))
      (step p s a).toReal.shape (step p s a).toReal.center := by
  have ha' := cast_ne_zero ha
  have hs := dotProduct_mulVec_pos hA ha
  have hsymm : s.shape.IsSymm := by
    ext i j
    have := congrFun (congrFun hA.isHermitian i) j
    simp only [RatState.toReal, conjTranspose_apply, star_trivial, map_apply] at this
    exact_mod_cast this
  refine ⟨ha', ?_, fun i j => ?_, fun i => abs_centerQ_sub_le p hs i⟩
  · ext i j
    have := congrFun (congrFun (isSymm_shapeQ hsymm a) i) j
    simp only [transpose_apply] at this
    simp [RatState.toReal, step, this]
  · have e := congrFun (congrFun (map_shapeQ hs) i) j
    simp only [map_apply] at e
    simp only [RatState.toReal, step, map_apply, ← e]
    have h := Cslib.ForMathlib.Rat.abs_roundDown_sub_le (c := 2 ^ p) (by positivity)
      (shapeQ s.shape a i j)
    have h' : ((|Rat.roundDown (2 ^ p) (shapeQ s.shape a i j) - shapeQ s.shape a i j| : ℚ) : ℝ) ≤
        (((2 ^ p)⁻¹ : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'

end Step

/-! ### The algorithm -/

section Algorithm

variable {m k : ℕ}

/-- A state stored as data, with entries in `α`: a `Matrix` is a function, so a run that passed
matrices from step to step would recompute every earlier step for each entry. -/
structure StoredState (α : Type*) (k : ℕ) where
  /-- The rows of the shape matrix. -/
  shape : Vector (Vector α k) k
  /-- The center. -/
  center : Vector α k

/-- The state that a stored state represents. -/
@[expose] def StoredState.toState (s : StoredState ℚ k) : RatState (Fin k) where
  shape := of fun i j => s.shape[i][j]
  center := fun i => s.center[i]

/-- A state stored as data. -/
@[expose] def StoredState.ofState (s : RatState (Fin k)) : StoredState ℚ k where
  shape := Vector.ofFn fun i => Vector.ofFn fun j => s.shape i j
  center := Vector.ofFn s.center

@[simp] theorem StoredState.toState_ofState (s : RatState (Fin k)) :
    (StoredState.ofState s).toState = s := by
  cases s
  simp only [StoredState.toState, StoredState.ofState, RatState.mk.injEq]
  exact ⟨by ext; simp, by ext; simp⟩

/-- The first row of the system `∑ j, A i j * x j ≤ b i` that `x` violates, if any. -/
@[expose] def violated (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (x : Fin k → ℚ) :
    Option (Fin m) :=
  (List.finRange m).find? fun i => decide (b i < ∑ j, (A i j : ℚ) * x j)

theorem violated_eq_none_iff {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ} :
    violated A b x = none ↔ ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i := by
  simp [violated, List.find?_eq_none]

theorem lt_of_violated_eq_some {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ}
    {i : Fin m} (h : violated A b x = some i) : b i < ∑ j, (A i j : ℚ) * x j := by
  simpa using List.find?_some h

/-- The normal of the next cut: the first violated row, or `0` if there is none. -/
@[expose] def cut (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (x : Fin k → ℚ) : Fin k → ℚ :=
  match violated A b x with
  | some i => fun j => (A i j : ℚ)
  | none => 0

/-- The states of the run that starts from the ball of radius `R` about `0` and cuts with the
first violated row of `∑ j, A i j * x j ≤ b i`. -/
@[expose] def iterate (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (R : ℚ) :
    ℕ → RatState (Fin k)
  | 0 => ⟨(R ^ 2) • 1, 0⟩
  | k + 1 =>
    let s := iterate p A b R k
    step p s (cut A b s.center)

/-- Whether one of the next `N` centers, from the stored state `s`, solves the system: the loop
that carries the state from step to step. -/
@[expose] def searchFrom (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) :
    ℕ → StoredState ℚ k → Bool
  | 0, _ => false
  | N + 1, s =>
    let c := s.toState.center
    (violated A b c).isNone ||
      searchFrom p A b N (StoredState.ofState (step p s.toState (cut A b c)))

private def gridFastSqrtAux : ℕ → ℕ → ℕ
  | 0, n => Nat.sqrt n
  | fuel + 1, n =>
    if n.log2 < 64 then
      Nat.sqrt n
    else
      let s := n.log2 / 4
      let hi := gridFastSqrtAux fuel (n >>> (2 * s))
      let g := (hi + 1) <<< s
      let g1 := (g + n / g) >>> 1
      if g1 * g1 ≤ n then g1 else g1 - 1

private def gridFastSqrt (n : ℕ) : ℕ :=
  gridFastSqrtAux 64 n

private def gridDotRowAux {d : ℕ} (a x : Vector ℤ d) : (j : ℕ) → j ≤ d → ℤ → ℤ
  | 0, _, acc => acc
  | j + 1, hj, acc =>
    let aj := a[j]
    let acc' :=
      if aj == 0 then acc
      else
        let xj := x[j]
        if xj == 0 then acc
        else if aj == 1 then acc + xj
        else if aj == -1 then acc - xj
        else acc + aj * xj
    gridDotRowAux a x j (Nat.le_of_succ_le hj) acc'

private def gridDotRow {d : ℕ} (a x : Vector ℤ d) : ℤ :=
  gridDotRowAux a x d le_rfl 0

private def gridIsZeroRowAux {d : ℕ} (a : Vector ℤ d) : (j : ℕ) → j ≤ d → Bool
  | 0, _ => true
  | j + 1, hj => if a[j] == 0 then gridIsZeroRowAux a j (Nat.le_of_succ_le hj) else false

private def gridIsZeroRow {d : ℕ} (a : Vector ℤ d) : Bool :=
  gridIsZeroRowAux a d le_rfl

private def gridCheckSymm {d : ℕ} (S : Vector (Vector ℤ d) d) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j => S[i][j] == S[j][i]

private def gridFindViolatedAux {r d : ℕ} (rowsA : Vector (Vector ℤ d) r) (bNum bDen : Vector ℤ r)
    (X : Vector ℤ d) : (rem : ℕ) → rem ≤ r → Option (Fin r)
  | 0, _ => none
  | rem + 1, hrem =>
    let idx : Fin r := ⟨r - (rem + 1), by omega⟩
    if bNum[idx] < bDen[idx] * gridDotRow rowsA[idx] X then
      some idx
    else
      gridFindViolatedAux rowsA bNum bDen X rem (Nat.le_of_succ_le hrem)

private def gridFastNewEntry (twoN2 numScale n1 twoN2N1 σ n1σ denomS vi vj s : ℤ) : ℤ :=
  if vi == 0 || vj == 0 then
    if s == 0 then 0 else (numScale * s) / twoN2
  else if vi == σ then
    (numScale * (n1 * s - 2 * vj)) / twoN2N1
  else if vi == -σ then
    (numScale * (n1 * s + 2 * vj)) / twoN2N1
  else if vj == σ then
    (numScale * (n1 * s - 2 * vi)) / twoN2N1
  else if vj == -σ then
    (numScale * (n1 * s + 2 * vi)) / twoN2N1
  else if s == 0 then
    (numScale * (-(2 * vi * vj))) / denomS
  else
    (numScale * (n1σ * s - 2 * vi * vj)) / denomS

private def gridFastNewCenter (p n1SqNat σNat denomCNat : ℕ) (x vi : ℤ) : ℤ :=
  if vi == 0 then x
  else
    let vNat := vi.natAbs
    let q :=
      if vNat == σNat then
        (σNat <<< p) / n1SqNat
      else
        ((vNat * vNat) <<< p) / denomCNat
    let t : ℤ := (gridFastSqrt q : ℤ)
    if vi < 0 then x + t else x - t

private def gridBuildSymmRows {d : ℕ} (f : Fin d → Fin d → ℤ) :
    (rem : ℕ) → rem ≤ d → (acc : Array (Vector ℤ d)) → acc.size = d - rem → Vector (Vector ℤ d) d
  | 0, _, acc, hacc => ⟨acc, by omega⟩
  | rem + 1, hrem, acc, hacc =>
    let i := d - (rem + 1)
    let iFin : Fin d := ⟨i, by omega⟩
    let row : Vector ℤ d := Vector.ofFn fun j : Fin d =>
      if hj : j.val < i then
        acc[j.val][iFin]
      else
        f iFin j
    gridBuildSymmRows f rem (Nat.le_of_succ_le hrem) (acc.push row) (by simp [hacc]; omega)

private def gridSearchGo {r d : ℕ} (p : ℕ) (rowsA : Vector (Vector ℤ d) r) (bNum bDen : Vector ℤ r)
    (twoN2 numScale n1 twoN2N1 : ℤ) (n1SqNat : ℕ)
    (fallback : ℕ → Vector (Vector ℤ d) d → Vector ℤ d → Bool) (isSymm : Bool) :
    ℕ → Vector (Vector ℤ d) d → Vector ℤ d → Bool
  | 0, _, _ => false
  | rem + 1, S, X =>
    match gridFindViolatedAux rowsA bNum bDen X r le_rfl with
    | none => true
    | some idx =>
      match rem with
      | 0 => false
      | rem' + 1 =>
        let a := rowsA[idx]
        if gridIsZeroRow a then
          false
        else
          let v : Vector ℤ d := Vector.ofFn fun i => gridDotRow a S[i]
          let σ : ℤ := gridDotRow a v
          if 0 < σ then
            let n1σ := n1 * σ
            let denomS := twoN2 * n1σ
            let σNat := σ.toNat
            let denomCNat := n1SqNat * σNat
            let entryFn : Fin d → Fin d → ℤ := fun i j =>
              gridFastNewEntry twoN2 numScale n1 twoN2N1 σ n1σ denomS v[i] v[j] S[i][j]
            let S' : Vector (Vector ℤ d) d :=
              if isSymm then
                gridBuildSymmRows entryFn d le_rfl #[] (by simp)
              else
                Vector.ofFn fun i => Vector.ofFn fun j => entryFn i j
            let X' : Vector ℤ d := Vector.ofFn fun i =>
              gridFastNewCenter p n1SqNat σNat denomCNat X[i] v[i]
            gridSearchGo p rowsA bNum bDen twoN2 numScale n1 twoN2N1 n1SqNat fallback isSymm
              (rem' + 1) S' X'
          else
            fallback (rem' + 2) S X

/-- Materialized integer-grid ellipsoid search over `2^p`-scaled state arrays `(S, X)` with
precomputed violation check `bNum[i] < bDen[i] * (rowsA[i] · X)` (meaning row `i` is violated by
`X`; a center is feasible when no row satisfies this strict inequality). Uses precision-doubling
integer square roots, algebraic cancellation on sparse and coordinate cuts, and symmetric matrix
updates, falling back to `fallback rem S X` if a nonzero cut yields a nonpositive quadratic form
`aᵀ S a ≤ 0`. -/
def gridSearch (p N : ℕ) (rowsA : Vector (Vector ℤ k) m)
    (bNum bDen : Vector ℤ m) (S : Vector (Vector ℤ k) k) (X : Vector ℤ k)
    (fallback : ℕ → Vector (Vector ℤ k) k → Vector ℤ k → Bool) : Bool :=
  match N with
  | 0 => false
  | _ =>
    let n : ℤ := (k : ℤ)
    let twoN2 : ℤ := 2 * n * n
    let numScale : ℤ := twoN2 + 3
    let n1 : ℤ := n + 1
    let twoN2N1 : ℤ := twoN2 * n1
    let n1SqNat : ℕ := (k + 1) * (k + 1)
    let isSymm : Bool := gridCheckSymm S
    gridSearchGo p rowsA bNum bDen twoN2 numScale n1 twoN2N1 n1SqNat fallback isSymm N S X

private theorem gridSearch_fastSqrt_eq (fuel n : ℕ) :
    gridFastSqrtAux fuel n = Nat.sqrt n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    unfold gridFastSqrtAux
    split_ifs with h
    · rfl
    · dsimp only
      set s := n.log2 / 4
      have hne0 : n ≠ 0 := fun h0 => by
        subst h0
        simp at h
      have hshr : n >>> (2 * s) = n / 2 ^ (2 * s) := Nat.shiftRight_eq_div_pow n (2 * s)
      rw [ih, hshr]
      set hi := Nat.sqrt (n / 2 ^ (2 * s))
      set g := (hi + 1) <<< s
      set g1 := (g + n / g) >>> 1
      set r0 := Nat.sqrt n
      have h2p : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [show 2 * s = s + s by omega, pow_add]
      have h2s_le_hi : 2 ^ s ≤ hi :=
        Nat.le_sqrt.2 <| h2p ▸ (Nat.le_div_iff_mul_le (by positivity)).2
          (by rw [← pow_add, show 2 * s + 2 * s = 4 * s by omega]
              exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.log2_self_le hne0))
      have hhi_sh_le : hi * 2 ^ s ≤ r0 := Nat.le_sqrt.2 <| by
        have := (Nat.le_div_iff_mul_le (by positivity)).1 (Nat.sqrt_le (n / 2 ^ (2 * s)))
        nlinarith [h2p]
      have hg_eq : g = (hi + 1) * 2 ^ s := Nat.shiftLeft_eq _ _
      have hr0_lt_g : r0 < g := Nat.sqrt_lt'.2 <| by
        have := (Nat.div_lt_iff_lt_mul (by positivity)).1 (Nat.lt_succ_sqrt (n / 2 ^ (2 * s)))
        nlinarith [h2p, hg_eq]
      have hg1_eq : g1 = (g + n / g) / 2 := Nat.shiftRight_eq_div_pow _ 1
      have hr0_le_g1 : r0 ≤ g1 := by
        by_contra hlt'
        rw [hg1_eq] at hlt'
        have hlt_sum : g + n / g < 2 * r0 := by omega
        have hmul : n < g * (2 * r0 - g) :=
          (Nat.lt_mul_div_succ n (by omega)).trans_le (Nat.mul_le_mul_left g (by omega))
        have hsq : r0 * r0 ≤ n := Nat.sqrt_le n
        zify [(Nat.le_add_right g (n / g)).trans hlt_sum.le] at hmul hsq
        nlinarith
      have hg1_le : g1 ≤ r0 + 1 := by
        have h2s_sq : 2 ^ s * 2 ^ s ≤ r0 := by nlinarith [h2s_le_hi, hhi_sh_le]
        have hg_le : g ≤ r0 + 2 ^ s := by nlinarith [hg_eq, hhi_sh_le]
        have hle3 : g ≤ 2 * r0 + 3 := by nlinarith [Nat.one_le_two_pow (n := s), h2s_sq, hg_le]
        have hmul : n < g * (2 * r0 + 3 - g) := by
          have h1 : n < (r0 + 1) * (r0 + 1) := Nat.lt_succ_sqrt n
          zify [hle3] at h1 hr0_lt_g hg_le h2s_sq ⊢
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ s - (g - r0) by linarith)
            (show (0 : ℤ) ≤ (2 : ℤ) ^ s + (g - r0) by linarith)]
        have := Nat.div_lt_of_lt_mul hmul
        omega
      split_ifs with hsq
      · exact le_antisymm (Nat.le_sqrt.2 hsq) hr0_le_g1
      · have hne : g1 ≠ r0 := fun heq => hsq (heq ▸ Nat.sqrt_le n)
        omega

private theorem gridSearch_dotRowAux_eq {d : ℕ} (a x : Vector ℤ d) (j : ℕ) (hj : j ≤ d) (acc : ℤ) :
    gridDotRowAux a x j hj acc = acc + ∑ i : Fin j, a[i.val] * x[i.val] := by
  induction j generalizing acc with
  | zero => simp [gridDotRowAux]
  | succ j ih =>
    rw [gridDotRowAux, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hterm :
        (if a[j] == 0 then acc
          else if x[j] == 0 then acc
          else if a[j] == 1 then acc + x[j]
          else if a[j] == -1 then acc - x[j]
          else acc + a[j] * x[j]) = acc + a[j] * x[j] := by
      simp only [beq_iff_eq]
      split_ifs with ha0 hx0 ha1 ham1
      · simp [ha0]
      · simp [hx0]
      · simp [ha1]
      · simp [ham1, sub_eq_add_neg]
      · rfl
    rw [hterm]
    ring

private theorem gridSearch_dotRow_eq {d : ℕ} (a x : Vector ℤ d) :
    gridDotRow a x = ∑ i : Fin d, a[i] * x[i] := by
  simpa [gridDotRow] using gridSearch_dotRowAux_eq a x d le_rfl 0

private theorem gridSearch_isZeroRowAux_eq {d : ℕ} (a : Vector ℤ d) (j : ℕ) (hj : j ≤ d) :
    gridIsZeroRowAux a j hj = true ↔ ∀ i : Fin j, a[i.val] = 0 := by
  induction j with
  | zero => simp [gridIsZeroRowAux]
  | succ j ih =>
    rw [gridIsZeroRowAux]
    by_cases h : a[j] = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, ih]
      refine ⟨fun hall i => ?_, fun hall i' => hall i'.castSucc⟩
      by_cases hij : i.val < j
      · exact hall ⟨i.val, hij⟩
      · have heq : i.val = j := by omega
        simpa [heq] using h
    · simp only [beq_iff_eq, h, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨Fin.last j, h⟩

private theorem gridSearch_isZeroRow_eq {d : ℕ} (a : Vector ℤ d) :
    gridIsZeroRow a = true ↔ ∀ i : Fin d, a[i] = 0 := by
  simpa [gridIsZeroRow] using gridSearch_isZeroRowAux_eq a d le_rfl

private theorem gridSearch_checkSymm_eq {d : ℕ} (S : Vector (Vector ℤ d) d) :
    gridCheckSymm S = true ↔ ∀ i j : Fin d, S[i][j] = S[j][i] := by
  simp [gridCheckSymm]

private theorem gridSearch_findViolatedAux_eq {r d : ℕ} (rowsA : Vector (Vector ℤ d) r)
    (bNum bDen : Vector ℤ r) (X : Vector ℤ d) (rem : ℕ) (hrem : rem ≤ r) :
    gridFindViolatedAux rowsA bNum bDen X rem hrem =
      ((List.finRange r).drop (r - rem)).find? fun idx =>
        decide (bNum[idx] < bDen[idx] * ∑ j : Fin d, rowsA[idx][j] * X[j]) := by
  induction rem with
  | zero =>
    have hge : (List.finRange r).length ≤ r - 0 := by simp
    rw [gridFindViolatedAux, List.drop_eq_nil_of_le hge, List.find?_nil]
  | succ rem ih =>
    rw [gridFindViolatedAux]
    dsimp only
    set idx : Fin r := ⟨r - (rem + 1), by omega⟩
    have hdrop : (List.finRange r).drop (r - (rem + 1)) =
        idx :: (List.finRange r).drop (r - rem) := by
      have hlen : r - (rem + 1) < (List.finRange r).length := by simp; omega
      have hsucc : r - (rem + 1) + 1 = r - rem := by omega
      simpa [idx, List.getElem_finRange, hsucc] using List.drop_eq_getElem_cons hlen
    rw [hdrop, List.find?_cons]
    simp only [gridSearch_dotRow_eq, Fin.getElem_fin]
    split_ifs with hc
    · simp only [idx, hc, decide_true]
    · simp only [idx, hc, decide_false]
      exact ih (Nat.le_of_succ_le hrem)

/-- The new shape entry in fixed point in dimension `n`, from the old entry `s`, `v i`, `v j` and
`σ`: `⌊(2n² + 3)((n + 1) σ s - 2 v i v j) / (2n²(n + 1) σ)⌋`. -/
@[expose] def newEntry (n σ vi vj s : ℤ) : ℤ :=
  (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * vi * vj) / (2 * n ^ 2 * (n + 1) * σ)

/-- The new center coordinate in fixed point in dimension `n`, from the old coordinate `x`, `v i`,
`σ` and `twoP = 2ᵖ`: `x ∓ Nat.sqrt ⌊2ᵖ v i² / ((n + 1)² σ)⌋`, with `+` when `v i < 0`. -/
@[expose] def newCenter (twoP n σ x vi : ℤ) : ℤ :=
  let t : ℤ := Nat.sqrt (twoP * vi ^ 2 / ((n + 1) ^ 2 * σ)).toNat
  if vi < 0 then x + t else x - t

private theorem newEntry_comm (n σ vi vj s : ℤ) :
    newEntry n σ vi vj s = newEntry n σ vj vi s := by
  unfold newEntry
  congr 2
  ring

omit [DecidableEq ι] in
/-- Matrix-vector multiplication on the `2⁻ᵖ` grid scales integer `mulVec` by `2⁻ᵖ`. -/
theorem mulVec_div_two_pow (p : ℕ) (S : Matrix ι ι ℤ) (a : ι → ℤ) :
    (of fun i j => (S i j : ℚ) / 2 ^ p) *ᵥ (fun j => (a j : ℚ)) =
      fun i => ((S *ᵥ a) i : ℚ) / 2 ^ p := by
  ext i
  simp only [mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
/-- Rational dot product against a `2⁻ᵖ`-scaled integer vector scales the integer dot product. -/
theorem dotProduct_div_two_pow (p : ℕ) (a v : ι → ℤ) :
    (fun i => (a i : ℚ)) ⬝ᵥ (fun i => (v i : ℚ) / 2 ^ p) = ((a ⬝ᵥ v : ℤ) : ℚ) / 2 ^ p := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

omit [DecidableEq ι] in
/-- An integer-scaled violation check `num * 2ᵖ < den * ∑ j, a j * X j` agrees with the rational
check `num / den < ∑ j, a j * (X j / 2ᵖ)`. -/
theorem scaled_lt_iff_div_lt_sum (p : ℕ) {num : ℤ} {den : ℕ} (hden : 0 < den)
    (a X : ι → ℤ) :
    num * (2 : ℤ) ^ p < (den : ℤ) * ∑ j, a j * X j ↔
      (num : ℚ) / den < ∑ j, (a j : ℚ) * ((X j : ℚ) / 2 ^ p) := by
  have hden' : (0 : ℚ) < den := by exact_mod_cast hden
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have hs : ∑ j, (a j : ℚ) * ((X j : ℚ) / 2 ^ p) = ((∑ j, a j * X j : ℤ) : ℚ) / 2 ^ p :=
    dotProduct_div_two_pow p a X
  rw [hs, div_lt_div_iff₀ hden' h2, mul_comm _ (den : ℚ)]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Rounding the scaled rational shape update to `2⁻ᵖ` agrees with `newEntry`. -/
theorem newEntry_div_two_pow (p : ℕ) {N : ℕ} (hN : 0 < N) {σ : ℤ} (hσ : 0 < σ)
    (vi vj s : ℤ) :
    (newEntry (N : ℤ) σ vi vj s : ℚ) / 2 ^ p =
      Rat.roundDown (2 ^ p)
        (((2 * (N : ℚ) ^ 2 + 3) / (2 * (N : ℚ) ^ 2)) *
          ((s : ℚ) / 2 ^ p -
            (2 / ((N : ℚ) + 1) / ((σ : ℚ) / 2 ^ p)) *
              (((vi : ℚ) / 2 ^ p) * ((vj : ℚ) / 2 ^ p)))) := by
  have hσQ : (0 : ℚ) < σ := by exact_mod_cast hσ
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have hD : (0 : ℤ) < 2 * (N : ℤ) ^ 2 * ((N : ℤ) + 1) * σ := by positivity
  simp only [newEntry, Rat.roundDown]
  rw [← Cslib.ForMathlib.Rat.floor_intCast_div_intCast _ hD.le]
  congr 2
  push_cast
  field_simp

/-- Rounding the scaled rational center update to `2⁻ᵖ` agrees with `newCenter`. -/
theorem newCenter_div_two_pow (p N : ℕ) {σ : ℤ} (hσ : 0 < σ) (x vi : ℤ) :
    (newCenter (2 ^ p) (N : ℤ) σ x vi : ℚ) / 2 ^ p =
      let u : ℚ := (vi : ℚ) / 2 ^ p / ((N : ℚ) + 1)
      let t : ℚ := (Nat.sqrt ⌊u ^ 2 * 4 ^ p / ((σ : ℚ) / 2 ^ p)⌋₊ : ℚ) / 2 ^ p
      if u < 0 then (x : ℚ) / 2 ^ p + t else (x : ℚ) / 2 ^ p - t := by
  have hσQ : (0 : ℚ) < σ := by exact_mod_cast hσ
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have hu : ((vi : ℚ) / 2 ^ p / ((N : ℚ) + 1) < 0) ↔ vi < 0 := by
    rw [div_div, div_neg_iff]
    refine ⟨?_, fun h => Or.inr ⟨by exact_mod_cast h, by positivity⟩⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 (by positivity))
    · exact_mod_cast h
  have hfl : ⌊((vi : ℚ) / 2 ^ p / ((N : ℚ) + 1)) ^ 2 * 4 ^ p / ((σ : ℚ) / 2 ^ p)⌋₊ =
      ((2 : ℤ) ^ p * vi ^ 2 / (((N : ℤ) + 1) ^ 2 * σ)).toNat := by
    have hq : ((vi : ℚ) / 2 ^ p / ((N : ℚ) + 1)) ^ 2 * 4 ^ p / ((σ : ℚ) / 2 ^ p) =
        (((2 : ℤ) ^ p * vi ^ 2 : ℤ) : ℚ) / ((((N : ℤ) + 1) ^ 2 * σ : ℤ) : ℚ) := by
      rw [show (4 : ℚ) ^ p = 2 ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
      push_cast
      field_simp
    rw [hq, ← Int.floor_toNat, Cslib.ForMathlib.Rat.floor_intCast_div_intCast _ (by positivity)]
  dsimp only [newCenter]
  rw [hfl]
  by_cases h : vi < 0
  · simp only [h, hu.2 h, ↓reduceIte]
    push_cast
    ring
  · simp only [h, mt hu.1 h, ↓reduceIte]
    push_cast
    ring

private theorem gridSearch_fastNewEntry_eq (d : ℕ) {σ : ℤ} (hσ : 0 < σ) (vi vj s : ℤ) :
    let n : ℤ := (d : ℤ)
    let twoN2 : ℤ := 2 * n * n
    let numScale : ℤ := twoN2 + 3
    let n1 : ℤ := n + 1
    let twoN2N1 : ℤ := twoN2 * n1
    let n1σ : ℤ := n1 * σ
    let denomS : ℤ := twoN2 * n1σ
    gridFastNewEntry twoN2 numScale n1 twoN2N1 σ n1σ denomS vi vj s =
      newEntry n σ vi vj s := by
  intro n twoN2 numScale n1 twoN2N1 n1σ denomS
  have hn1σ : (0 : ℤ) < (n + 1) * σ := mul_pos (by positivity) hσ
  have hcancel : ∀ a b : ℤ, (σ * a) / (σ * b) = a / b := fun a b =>
    Int.mul_ediv_mul_of_pos a b hσ
  unfold gridFastNewEntry newEntry
  simp only [twoN2, numScale, n1, twoN2N1, n1σ, denomS, Bool.or_eq_true, beq_iff_eq]
  split_ifs with h0 hs hvi hvim hvj hvjm hs0
  · rw [hs]
    rcases h0 with rfl | rfl <;> simp
  · have hmul : vi * vj = 0 := by rcases h0 with rfl | rfl <;> simp
    rw [show (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * vi * vj) =
        ((n + 1) * σ) * ((2 * n * n + 3) * s) by rw [mul_assoc 2, hmul]; ring,
      show 2 * n ^ 2 * (n + 1) * σ = ((n + 1) * σ) * (2 * n * n) by ring,
      Int.mul_ediv_mul_of_pos _ _ hn1σ]
  · rw [hvi, show (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * σ * vj) =
        σ * ((2 * n * n + 3) * ((n + 1) * s - 2 * vj)) by ring,
      show 2 * n ^ 2 * (n + 1) * σ = σ * (2 * n * n * (n + 1)) by ring, hcancel]
  · rw [hvim, show (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * -σ * vj) =
        σ * ((2 * n * n + 3) * ((n + 1) * s + 2 * vj)) by ring,
      show 2 * n ^ 2 * (n + 1) * σ = σ * (2 * n * n * (n + 1)) by ring, hcancel]
  · rw [hvj, show (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * vi * σ) =
        σ * ((2 * n * n + 3) * ((n + 1) * s - 2 * vi)) by ring,
      show 2 * n ^ 2 * (n + 1) * σ = σ * (2 * n * n * (n + 1)) by ring, hcancel]
  · rw [hvjm, show (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * vi * -σ) =
        σ * ((2 * n * n + 3) * ((n + 1) * s + 2 * vi)) by ring,
      show 2 * n ^ 2 * (n + 1) * σ = σ * (2 * n * n * (n + 1)) by ring, hcancel]
  · rw [hs0]
    congr 1 <;> ring
  · congr 1 <;> ring

private theorem gridSearch_fastNewCenter_eq (p d : ℕ) {σ : ℤ} (hσ : 0 < σ) (x vi : ℤ) :
    let n1SqNat : ℕ := (d + 1) * (d + 1)
    let σNat : ℕ := σ.toNat
    let denomCNat : ℕ := n1SqNat * σNat
    gridFastNewCenter p n1SqNat σNat denomCNat x vi =
      newCenter (2 ^ p) (d : ℤ) σ x vi := by
  intro n1SqNat σNat denomCNat
  unfold gridFastNewCenter newCenter
  dsimp only
  by_cases h0 : vi = 0
  · simp [h0]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    have hσNat_pos : 0 < σNat := by omega
    have hσ_cast : (σNat : ℤ) = σ := Int.toNat_of_nonneg hσ.le
    have hnum : (2 : ℤ) ^ p * vi ^ 2 = (((vi.natAbs * vi.natAbs) <<< p : ℕ) : ℤ) := by
      rw [Nat.shiftLeft_eq]
      push_cast
      rw [← sq, sq_abs, mul_comm]
    have hden : (((d : ℤ) + 1) ^ 2 * σ) = (denomCNat : ℤ) := by
      simp only [denomCNat, n1SqNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hσ_cast, sq]
    have hdiv : ((2 : ℤ) ^ p * vi ^ 2 / (((d : ℤ) + 1) ^ 2 * σ)).toNat =
        ((vi.natAbs * vi.natAbs) <<< p) / denomCNat := by
      rw [hnum, hden, ← Int.natCast_ediv, Int.toNat_natCast]
    have hq : (if vi.natAbs = σNat then (σNat <<< p) / n1SqNat
        else ((vi.natAbs * vi.natAbs) <<< p) / denomCNat) =
        ((vi.natAbs * vi.natAbs) <<< p) / denomCNat := by
      split_ifs with hvs
      · rw [hvs, show denomCNat = n1SqNat * σNat from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
          show σNat * σNat * 2 ^ p = (σNat * 2 ^ p) * σNat by ring,
          Nat.mul_div_mul_right _ _ hσNat_pos]
      · rfl
    rw [hq, ← hdiv, gridFastSqrt, gridSearch_fastSqrt_eq]

private theorem gridSearch_buildSymmRows_eq {d : ℕ} (f : Fin d → Fin d → ℤ)
    (hsymm : ∀ a b : Fin d, f a b = f b a) (rem : ℕ) (hrem : rem ≤ d)
    (acc : Array (Vector ℤ d)) (hacc : acc.size = d - rem)
    (hinv : ∀ r (hr : r < d - rem) (c : Fin d), acc[r][c] = f ⟨r, by omega⟩ c) :
    gridBuildSymmRows f rem hrem acc hacc =
      Vector.ofFn fun r => Vector.ofFn fun c => f r c := by
  induction rem generalizing acc with
  | zero =>
    rw [gridBuildSymmRows]
    ext r hr c hc
    simp only [Vector.getElem_mk, Vector.getElem_ofFn]
    exact hinv r (by omega) ⟨c, hc⟩
  | succ rem ih =>
    rw [gridBuildSymmRows]
    dsimp only
    apply ih (Nat.le_of_succ_le hrem) (acc.push _) (by simp [hacc]; omega)
    intro r hr c
    rw [Array.getElem_push]
    split_ifs with hlt
    · exact hinv r (hacc ▸ hlt) c
    · have hr_eq : r = d - (rem + 1) := by omega
      subst hr_eq
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      split_ifs with hc
      · simpa [Fin.getElem_fin] using
          (hinv c.val hc ⟨d - (rem + 1), by omega⟩).trans (hsymm c ⟨d - (rem + 1), by omega⟩)
      · rfl

private theorem gridSearch_zero_row_false {r d : ℕ} (rowsA : Vector (Vector ℤ d) r)
    (bNum bDen : Vector ℤ r)
    (loop : ℕ → Vector (Vector ℤ d) d → Vector ℤ d → Bool)
    (stepState : Vector (Vector ℤ d) d → Vector ℤ d → Fin r → Vector (Vector ℤ d) d × Vector ℤ d)
    (hzero : ∀ S' X', loop 0 S' X' = false)
    (hsucc : ∀ rem S' X',
      loop (rem + 1) S' X' =
        match (List.finRange r).find? fun idx =>
            decide (bNum[idx] < bDen[idx] * ∑ j : Fin d, rowsA[idx][j] * X'[j]) with
        | none => true
        | some idx => loop rem (stepState S' X' idx).1 (stepState S' X' idx).2)
    (idx : Fin r) (hrow : ∀ j : Fin d, rowsA[idx][j] = 0) (hlt : bNum[idx] < bDen[idx] * 0) :
    ∀ rem S' X', loop rem S' X' = false := by
  intro rem
  induction rem with
  | zero => intro S' X'; exact hzero S' X'
  | succ rem ih =>
    intro S' X'
    rw [hsucc]
    cases hf : (List.finRange r).find? fun i =>
        decide (bNum[i] < bDen[i] * ∑ j : Fin d, rowsA[i][j] * X'[j]) with
    | none =>
      have hno := (List.find?_eq_none.1 hf) idx (List.mem_finRange idx)
      simp only [hrow, zero_mul, Finset.sum_const_zero, decide_eq_true_eq] at hno
      exact absurd hlt hno
    | some _ => exact ih _ _

/-- Exact integer-grid Khachiyan update of `(S, X)` along cut normal `a` at precision `2⁻ᵖ`. -/
@[expose] def gridStep (p : ℕ) (S : Vector (Vector ℤ k) k) (X a : Vector ℤ k) :
    Vector (Vector ℤ k) k × Vector ℤ k :=
  let v : Fin k → ℤ := fun r => ∑ c : Fin k, S[r][c] * a[c]
  let σ : ℤ := ∑ r : Fin k, a[r] * v r
  (Vector.ofFn fun r => Vector.ofFn fun c => newEntry (k : ℤ) σ (v r) (v c) S[r][c],
   Vector.ofFn fun r => newCenter (2 ^ p) (k : ℤ) σ X[r] (v r))

private theorem gridSearch_step_pair_eq {d : ℕ} (p : ℕ) (a : Vector ℤ d)
    (S : Vector (Vector ℤ d) d) (X : Vector ℤ d) (isSymm : Bool)
    (hsymm : isSymm = true → ∀ i j : Fin d, S[i][j] = S[j][i])
    (hσ : (0 : ℤ) < gridDotRow a (Vector.ofFn fun i => gridDotRow a S[i])) :
    let n : ℤ := (d : ℤ)
    let twoN2 : ℤ := 2 * n * n
    let numScale : ℤ := twoN2 + 3
    let n1 : ℤ := n + 1
    let twoN2N1 : ℤ := twoN2 * n1
    let n1SqNat : ℕ := (d + 1) * (d + 1)
    let v : Vector ℤ d := Vector.ofFn fun i => gridDotRow a S[i]
    let σ : ℤ := gridDotRow a v
    let entryFn : Fin d → Fin d → ℤ := fun i j =>
      gridFastNewEntry twoN2 numScale n1 twoN2N1 σ (n1 * σ) (twoN2 * (n1 * σ))
        v[i] v[j] S[i][j]
    let S' : Vector (Vector ℤ d) d :=
      if isSymm then gridBuildSymmRows entryFn d le_rfl #[] (by simp)
      else Vector.ofFn fun i => Vector.ofFn fun j => entryFn i j
    let X' : Vector ℤ d := Vector.ofFn fun i =>
      gridFastNewCenter p n1SqNat σ.toNat (n1SqNat * σ.toNat) X[i] v[i]
    S' = (gridStep p S X a).1 ∧ X' = (gridStep p S X a).2 := by
  intro n twoN2 numScale n1 twoN2N1 n1SqNat v σ entryFn S' X'
  let vFn : Fin d → ℤ := fun r => ∑ c : Fin d, S[r][c] * a[c]
  let σVal : ℤ := ∑ r : Fin d, a[r] * vFn r
  have hv_apply : ∀ r : Fin d, v[r] = vFn r := fun r => by
    simp only [v, Fin.getElem_fin, Vector.getElem_ofFn, gridSearch_dotRow_eq, vFn]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hσ_eq : σ = σVal := by
    simp only [σ, gridSearch_dotRow_eq, σVal]
    exact Finset.sum_congr rfl fun r _ => by rw [hv_apply r]
  have hσ' : (0 : ℤ) < σVal := hσ_eq ▸ hσ
  have hentry : ∀ r c : Fin d, entryFn r c = newEntry (d : ℤ) σVal (vFn r) (vFn c) S[r][c] :=
    fun r c => by
      simp only [entryFn, hv_apply, hσ_eq]
      exact gridSearch_fastNewEntry_eq d hσ' (vFn r) (vFn c) S[r][c]
  refine ⟨?_, ?_⟩
  · dsimp only [S', gridStep]
    have hmat : (if isSymm then gridBuildSymmRows entryFn d le_rfl #[] (by simp)
        else Vector.ofFn fun i => Vector.ofFn fun j => entryFn i j) =
        Vector.ofFn fun i => Vector.ofFn fun j => entryFn i j := by
      split_ifs with hsy
      · exact gridSearch_buildSymmRows_eq entryFn (fun r c => by
          rw [hentry, hentry, hsymm hsy r c, newEntry_comm]) d le_rfl #[] (by simp)
          (fun _ h => absurd h (by omega))
      · rfl
    rw [hmat]
    ext r hr c hc
    simpa [Vector.getElem_ofFn, vFn, σVal] using hentry ⟨r, hr⟩ ⟨c, hc⟩
  · ext r hr
    simp only [X', gridStep, Vector.getElem_ofFn, hv_apply, hσ_eq]
    exact gridSearch_fastNewCenter_eq p d hσ' X[r] (vFn ⟨r, hr⟩)

private theorem gridSearch_go_eq {r d : ℕ} (p N : ℕ) (rowsA : Vector (Vector ℤ d) r)
    (bNum bDen : Vector ℤ r) (S : Vector (Vector ℤ d) d) (X : Vector ℤ d)
    (loop : ℕ → Vector (Vector ℤ d) d → Vector ℤ d → Bool)
    (stepState : Vector (Vector ℤ d) d → Vector ℤ d → Fin r → Vector (Vector ℤ d) d × Vector ℤ d)
    (hzero : ∀ S' X', loop 0 S' X' = false)
    (hsucc : ∀ rem S' X',
      loop (rem + 1) S' X' =
        match (List.finRange r).find? fun idx =>
            decide (bNum[idx] < bDen[idx] * ∑ j : Fin d, rowsA[idx][j] * X'[j]) with
        | none => true
        | some idx => loop rem (stepState S' X' idx).1 (stepState S' X' idx).2)
    (hstep : ∀ S' X' idx,
      (0 : ℤ) < ∑ a : Fin d, rowsA[idx][a] * ∑ b : Fin d, S'[a][b] * rowsA[idx][b] →
      stepState S' X' idx = gridStep p S' X' rowsA[idx])
    (isSymm : Bool) (hsymm : isSymm = true → ∀ a b : Fin d, S[a][b] = S[b][a]) :
    let n : ℤ := (d : ℤ)
    let twoN2 : ℤ := 2 * n * n
    let numScale : ℤ := twoN2 + 3
    let n1 : ℤ := n + 1
    let twoN2N1 : ℤ := twoN2 * n1
    let n1SqNat : ℕ := (d + 1) * (d + 1)
    gridSearchGo p rowsA bNum bDen twoN2 numScale n1 twoN2N1 n1SqNat loop isSymm N S X =
      loop N S X := by
  intro n twoN2 numScale n1 twoN2N1 n1SqNat
  induction N generalizing S X with
  | zero => exact (hzero S X).symm
  | succ rem ih =>
    rw [gridSearchGo, hsucc, gridSearch_findViolatedAux_eq, Nat.sub_self, List.drop_zero]
    cases hf : (List.finRange r).find? fun idx =>
        decide (bNum[idx] < bDen[idx] * ∑ j : Fin d, rowsA[idx][j] * X[j]) with
    | none => rfl
    | some idx =>
      cases rem with
      | zero => exact (hzero _ _).symm
      | succ rem' =>
        dsimp only
        by_cases hz : gridIsZeroRow rowsA[idx] = true
        · rw [ite_eq_left hz]
          have hrow := (gridSearch_isZeroRow_eq rowsA[idx]).1 hz
          have hlt : bNum[idx] < bDen[idx] * ∑ j : Fin d, rowsA[idx][j] * X[j] := by
            simpa using List.find?_some hf
          simp only [hrow, zero_mul, Finset.sum_const_zero] at hlt
          exact (gridSearch_zero_row_false rowsA bNum bDen loop stepState hzero hsucc idx hrow hlt
            (rem' + 1) _ _).symm
        · rw [ite_eq_right hz]
          by_cases hσ : (0 : ℤ) < gridDotRow rowsA[idx]
              (Vector.ofFn fun i => gridDotRow rowsA[idx] S[i])
          · rw [ite_eq_left hσ]
            obtain ⟨hS', hX'⟩ := gridSearch_step_pair_eq p rowsA[idx] S X isSymm hsymm hσ
            have hσ' : (0 : ℤ) < ∑ a : Fin d,
                rowsA[idx][a] * ∑ b : Fin d, S[a][b] * rowsA[idx][b] := by
              rw [gridSearch_dotRow_eq] at hσ
              refine hσ.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
              simp only [Fin.getElem_fin, Vector.getElem_ofFn, gridSearch_dotRow_eq]
              congr 1
              exact Finset.sum_congr rfl fun b _ => mul_comm _ _
            have hstepEq := hstep S X idx hσ'
            have hS1 : _ = (stepState S X idx).1 := hS'.trans (congrArg Prod.fst hstepEq).symm
            have hX1 : _ = (stepState S X idx).2 := hX'.trans (congrArg Prod.snd hstepEq).symm
            rw [hS1, hX1]
            refine ih _ _ fun hsy a b => ?_
            have hab : S[a.val][b.val] = S[b.val][a.val] := hsymm hsy a b
            rw [hstepEq]
            simp only [gridStep, Fin.getElem_fin, Vector.getElem_ofFn, hab]
            exact newEntry_comm _ _ _ _ _
          · rw [ite_eq_right hσ, hsucc, hf]

/-- `gridSearch` computes the same Boolean result as any abstract fixed-point search loop `loop`
passed as its fallback whose step matches `gridStep` whenever `0 < aᵀ S a`. -/
theorem gridSearch_eq (p N : ℕ) (rowsA : Vector (Vector ℤ k) m)
    (bNum bDen : Vector ℤ m) (S : Vector (Vector ℤ k) k) (X : Vector ℤ k)
    (loop : ℕ → Vector (Vector ℤ k) k → Vector ℤ k → Bool)
    (stepState : Vector (Vector ℤ k) k → Vector ℤ k → Fin m → Vector (Vector ℤ k) k × Vector ℤ k)
    (hzero : ∀ S' X', loop 0 S' X' = false)
    (hsucc : ∀ rem S' X',
      loop (rem + 1) S' X' =
        match (List.finRange m).find? fun idx =>
            decide (bNum[idx] < bDen[idx] * ∑ j : Fin k, rowsA[idx][j] * X'[j]) with
        | none => true
        | some idx => loop rem (stepState S' X' idx).1 (stepState S' X' idx).2)
    (hstep : ∀ S' X' idx,
      (0 : ℤ) < ∑ a : Fin k, rowsA[idx][a] * ∑ b : Fin k, S'[a][b] * rowsA[idx][b] →
      stepState S' X' idx = gridStep p S' X' rowsA[idx]) :
    gridSearch p N rowsA bNum bDen S X loop = loop N S X := by
  cases N with
  | zero => exact (hzero S X).symm
  | succ N' =>
    exact gridSearch_go_eq p (N' + 1) rowsA bNum bDen S X loop stepState
      hzero hsucc hstep (gridCheckSymm S) (gridSearch_checkSymm_eq S).1

private def toRatStored (p : ℕ) (S : Vector (Vector ℤ k) k) (X : Vector ℤ k) : StoredState ℚ k where
  shape := Vector.ofFn fun i => Vector.ofFn fun j => (S[i][j] : ℚ) / 2 ^ p
  center := Vector.ofFn fun i => (X[i] : ℚ) / 2 ^ p

private def isGridRat (p : ℕ) (q : ℚ) : Bool :=
  q.num == 0 || q.den == 1 || (q.den.log2 ≤ p && (1 <<< q.den.log2) == q.den)

private def ratToGrid (p : ℕ) (twoP : ℤ) (q : ℚ) : ℤ :=
  if q.num == 0 then 0
  else if q.den == 1 then q.num * twoP
  else q.num * ((1 <<< (p - q.den.log2) : ℕ) : ℤ)

private def isGridState (p : ℕ) (s : StoredState ℚ k) : Bool :=
  ((List.finRange k).all fun i => (List.finRange k).all fun j => isGridRat p s.shape[i][j]) &&
    (List.finRange k).all fun i => isGridRat p s.center[i]

private def searchFromImpl (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) :
    ℕ → StoredState ℚ k → Bool
  | 0, _ => false
  | N' + 1, s =>
    if isGridState p s then
      let twoP : ℤ := ((1 <<< p : ℕ) : ℤ)
      let S : Vector (Vector ℤ k) k :=
        Vector.ofFn fun i => Vector.ofFn fun j => ratToGrid p twoP s.shape[i][j]
      let X : Vector ℤ k := Vector.ofFn fun i => ratToGrid p twoP s.center[i]
      let rowsA : Vector (Vector ℤ k) m := Vector.ofFn fun i => Vector.ofFn fun j => A i j
      let bVec : Vector ℚ m := Vector.ofFn b
      let bNum : Vector ℤ m := Vector.ofFn fun i => bVec[i].num * twoP
      let bDen : Vector ℤ m := Vector.ofFn fun i => (bVec[i].den : ℤ)
      gridSearch p (N' + 1) rowsA bNum bDen S X
        (fun rem S' X' => searchFrom p A b rem (toRatStored p S' X'))
    else
      let c := s.toState.center
      match violated A b c with
      | none => true
      | some i =>
        match N' with
        | 0 => false
        | _ =>
          searchFromImpl p A b N' (StoredState.ofState (step p s.toState (fun j => (A i j : ℚ))))

private theorem ratToGrid_eq {p : ℕ} {q : ℚ} (h : isGridRat p q = true) :
    (ratToGrid p ((1 <<< p : ℕ) : ℤ) q : ℚ) / 2 ^ p = q := by
  have h2p : (2 : ℚ) ^ p ≠ 0 := by positivity
  have hsh : (((1 <<< p : ℕ) : ℤ) : ℚ) = (2 : ℚ) ^ p := by
    rw [Nat.shiftLeft_eq]
    push_cast
    ring
  unfold isGridRat at h
  unfold ratToGrid
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  split_ifs with h0 h1
  · rw [← Rat.num_div_den q, h0]
    simp
  · rw [Int.cast_mul, hsh, mul_div_cancel_right₀ _ h2p, ← Rat.num_div_den q, h1]
    simp
  · rcases h with (h0' | h1') | ⟨hle, hden⟩
    · exact absurd h0' h0
    · exact absurd h1' h1
    · have hden' : (q.den : ℚ) = (2 : ℚ) ^ q.den.log2 := by
        conv_lhs => rw [← hden]
        rw [Nat.shiftLeft_eq]
        push_cast
        ring
      have hpow : (2 : ℚ) ^ p = (2 : ℚ) ^ (p - q.den.log2) * (2 : ℚ) ^ q.den.log2 := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      conv_rhs => rw [← Rat.num_div_den q, hden']
      rw [Int.cast_mul, Nat.shiftLeft_eq, one_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
        hpow]
      field_simp

private theorem toRatStored_injective {p : ℕ} {S₁ S₂ : Vector (Vector ℤ k) k}
    {X₁ X₂ : Vector ℤ k} (h : toRatStored p S₁ X₁ = toRatStored p S₂ X₂) :
    (S₁, X₁) = (S₂, X₂) := by
  have h2 : (2 : ℚ) ^ p ≠ 0 := by positivity
  simp only [toRatStored, StoredState.mk.injEq] at h
  refine Prod.ext ?_ ?_
  · ext r hr c hc
    have hrc := congrArg (fun v : Vector (Vector ℚ k) k => v[r][c]) h.1
    simp only [Vector.getElem_ofFn] at hrc
    exact_mod_cast (div_left_inj₀ h2).1 hrc
  · ext r hr
    have hr' := congrArg (fun v : Vector ℚ k => v[r]) h.2
    simp only [Vector.getElem_ofFn] at hr'
    exact_mod_cast (div_left_inj₀ h2).1 hr'

private theorem violated_toRatStored (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ)
    (X : Vector ℤ k) :
    ((List.finRange m).find? fun idx =>
      decide ((b idx).num * ((1 <<< p : ℕ) : ℤ) <
        ((b idx).den : ℤ) * ∑ j : Fin k, A idx j * X[j])) =
      violated A b (fun j => (X[j] : ℚ) / 2 ^ p) := by
  unfold violated
  congr 1
  funext idx
  have h2p : ((1 <<< p : ℕ) : ℤ) = (2 : ℤ) ^ p := by
    rw [Nat.shiftLeft_eq]
    push_cast
    ring
  rw [h2p]
  refine decide_eq_decide.2 ?_
  simpa only [Rat.num_div_den] using
    scaled_lt_iff_div_lt_sum p (num := (b idx).num) (b idx).den_pos (A idx) (fun j => X[j])

private theorem ratStep_toRatStored_eq (p : ℕ) (S : Vector (Vector ℤ k) k) (X : Vector ℤ k)
    (a : Vector ℤ k) (hσ : (0 : ℤ) < ∑ r : Fin k, a[r] * ∑ c : Fin k, S[r][c] * a[c]) :
    StoredState.ofState (step p (toRatStored p S X).toState (fun j => ((a[j] : ℤ) : ℚ))) =
      toRatStored p (gridStep p S X a).1 (gridStep p S X a).2 := by
  let SM : Matrix (Fin k) (Fin k) ℤ := of fun r c => S[r][c]
  let aFn : Fin k → ℤ := fun c => a[c]
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk => by subst hk; simp at hσ
  have hvQ : (toRatStored p S X).toState.shape *ᵥ (fun j => ((a[j] : ℤ) : ℚ)) =
      fun r => ((SM *ᵥ aFn) r : ℚ) / 2 ^ p := by
    simpa [toRatStored, StoredState.toState, SM, aFn] using mulVec_div_two_pow p SM aFn
  have hσQ : (fun j => ((a[j] : ℤ) : ℚ)) ⬝ᵥ (fun r => ((SM *ᵥ aFn) r : ℚ) / 2 ^ p) =
      ((aFn ⬝ᵥ (SM *ᵥ aFn) : ℤ) : ℚ) / 2 ^ p := dotProduct_div_two_pow p aFn (SM *ᵥ aFn)
  apply congrArg₂ StoredState.mk
  · ext r hr c hc
    simp only [step, gridStep, shapeQ, map_apply, Matrix.smul_apply, Matrix.sub_apply,
      vecMulVec_apply, smul_eq_mul, Fintype.card_fin, Vector.getElem_ofFn, hvQ, hσQ]
    simpa [toRatStored, StoredState.toState, SM, aFn, mulVec, dotProduct] using
      (newEntry_div_two_pow p hk0 hσ ((SM *ᵥ aFn) ⟨r, hr⟩) ((SM *ᵥ aFn) ⟨c, hc⟩) S[r][c]).symm
  · ext r hr
    simp only [step, gridStep, centerQ, Fintype.card_fin, Vector.getElem_ofFn, hvQ, hσQ]
    simpa [toRatStored, StoredState.toState, SM, aFn, mulVec, dotProduct] using
      (newCenter_div_two_pow p k hσ X[r] ((SM *ᵥ aFn) ⟨r, hr⟩)).symm

private def ratGridStep (p : ℕ) (S : Vector (Vector ℤ k) k) (X : Vector ℤ k) (a : Fin k → ℤ) :
    Vector (Vector ℤ k) k × Vector ℤ k :=
  (Vector.ofFn fun r => Vector.ofFn fun c =>
    ⌊shapeQ (toRatStored p S X).toState.shape (fun j => (a j : ℚ)) r c * 2 ^ p⌋,
   Vector.ofFn fun r =>
    let aQ : Fin k → ℚ := fun j => (a j : ℚ)
    let u := ((toRatStored p S X).toState.shape *ᵥ aQ) r / ((k : ℚ) + 1)
    let t : ℤ := Nat.sqrt ⌊u ^ 2 * 4 ^ p / (aQ ⬝ᵥ ((toRatStored p S X).toState.shape *ᵥ aQ))⌋₊
    if u < 0 then X[r] + t else X[r] - t)

private theorem toRatStored_ratGridStep (p : ℕ) (S : Vector (Vector ℤ k) k) (X : Vector ℤ k)
    (a : Fin k → ℤ) :
    toRatStored p (ratGridStep p S X a).1 (ratGridStep p S X a).2 =
      StoredState.ofState (step p (toRatStored p S X).toState (fun j => (a j : ℚ))) := by
  simp only [toRatStored, ratGridStep, StoredState.ofState, step, StoredState.mk.injEq]
  refine ⟨by ext r hr c hc; simp [Rat.roundDown], ?_⟩
  ext r hr
  simp only [centerQ, Fin.getElem_fin, Vector.getElem_ofFn, Fintype.card_fin, StoredState.toState]
  split_ifs
  · push_cast
    ring
  · push_cast
    ring

private theorem searchFromImpl_eq (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ)
    (N : ℕ) (s : StoredState ℚ k) : searchFromImpl p A b N s = searchFrom p A b N s := by
  induction N generalizing s with
  | zero => rfl
  | succ N' ih =>
    rw [searchFromImpl]
    split_ifs with hg
    · dsimp only
      set twoP : ℤ := ((1 <<< p : ℕ) : ℤ)
      set S : Vector (Vector ℤ k) k :=
        Vector.ofFn fun i => Vector.ofFn fun j => ratToGrid p twoP s.shape[i][j]
      set X : Vector ℤ k := Vector.ofFn fun i => ratToGrid p twoP s.center[i]
      have hs : toRatStored p S X = s := by
        simp only [isGridState, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          forall_true_left] at hg
        cases s with
        | mk sh ce =>
          simp only [toRatStored, StoredState.mk.injEq]
          refine ⟨?_, ?_⟩
          · ext r hr c hc
            simpa [S, twoP, Vector.getElem_ofFn] using ratToGrid_eq (hg.1 ⟨r, hr⟩ ⟨c, hc⟩)
          · ext r hr
            simpa [X, twoP, Vector.getElem_ofFn] using ratToGrid_eq (hg.2 ⟨r, hr⟩)
      set rowsA : Vector (Vector ℤ k) m := Vector.ofFn fun i => Vector.ofFn fun j => A i j
      set bVec : Vector ℚ m := Vector.ofFn b
      set bNum : Vector ℤ m := Vector.ofFn fun i => bVec[i].num * twoP
      set bDen : Vector ℤ m := Vector.ofFn fun i => (bVec[i].den : ℤ)
      refine (gridSearch_eq p (N' + 1) rowsA bNum bDen S X
        (fun rem S' X' => searchFrom p A b rem (toRatStored p S' X'))
        (fun S' X' idx => ratGridStep p S' X' (A idx))
        (fun _ _ => rfl)
        (fun rem S' X' => by
          rw [searchFrom]
          have hvEq : ((List.finRange m).find? fun idx =>
              decide (bNum[idx] < bDen[idx] * ∑ j : Fin k, rowsA[idx][j] * X'[j])) =
              violated A b (toRatStored p S' X').toState.center := by
            simpa [bNum, bDen, bVec, rowsA, twoP, toRatStored, StoredState.toState,
              Fin.getElem_fin] using violated_toRatStored p A b X'
          rw [hvEq]
          cases hv : violated A b (toRatStored p S' X').toState.center with
          | none => simp [hv]
          | some idx => simp [cut, hv, toRatStored_ratGridStep])
        (fun S' X' idx hσ => by
          have ha : (fun j : Fin k => (A idx j : ℚ)) = fun j => ((rowsA[idx][j] : ℤ) : ℚ) := by
            funext j
            simp [rowsA]
          have heq := (toRatStored_ratGridStep p S' X' (A idx)).trans
            (ha ▸ ratStep_toRatStored_eq p S' X' rowsA[idx] hσ)
          exact toRatStored_injective heq)).trans ?_
      rw [hs]
    · rw [searchFrom]
      dsimp only
      cases hv : violated A b s.toState.center with
      | none => simp
      | some i =>
        cases N' with
        | zero => simp [searchFrom]
        | succ N'' =>
          simp only [Option.isNone_some, Bool.false_or, cut, hv]
          exact ih _

@[local csimp]
private theorem searchFrom_eq_searchFromImpl : @searchFrom = @searchFromImpl := by
  funext m k p A b N s
  exact (searchFromImpl_eq p A b N s).symm

-- Direct kernel-evaluation witnesses for `gridFastSqrt` and `searchFromImpl`.
private example : gridFastSqrt (2 ^ 66 + 1) = 2 ^ 33 := by decide +kernel
private example : gridFastSqrt (2 ^ 66 + 2 ^ 34) = 2 ^ 33 := by decide +kernel

private example :
    searchFromImpl 4 !![-1, 0] ![-1] 3 (StoredState.ofState (iterate 4 !![-1, 0] ![-1] 2 0)) =
      true := by decide +kernel

private example :
    searchFromImpl 4 !![-1, 0] ![-1] 1 (StoredState.ofState (iterate 4 !![-1, 0] ![-1] 2 0)) =
      false := by decide +kernel

private example :
    searchFromImpl 4 !![1, 0; -1, 0] ![-1, -1] 4
      (StoredState.ofState (iterate 4 !![1, 0; -1, 0] ![-1, -1] 2 0)) = false := by decide +kernel

private example :
    searchFromImpl 4 !![0, 0] ![-1] 3 (StoredState.ofState (iterate 4 !![0, 0] ![-1] 2 0)) =
      false := by decide +kernel

private example :
    searchFromImpl 4 !![-1, 0] ![-1 / 2] 3
      (StoredState.ofState (iterate 4 !![-1, 0] ![-1 / 2] (4 / 3) 0)) = true := by decide +kernel

private example :
    searchFromImpl 4 !![-1, 0] ![-1 / 2] 2
      (StoredState.ofState (iterate 4 !![-1, 0] ![-1 / 2] (4 / 3) 0)) = false := by decide +kernel

private example :
    gridSearch 4 3 #v[#v[-1, 0]] #v[-16] #v[1] #v[#v[64, 0], #v[0, 64]] #v[0, 0]
      (fun _ _ _ => false) = true := by decide +kernel

private example :
    gridSearch 4 1 #v[#v[-1, 0]] #v[-16] #v[1] #v[#v[64, 0], #v[0, 64]] #v[0, 0]
      (fun _ _ _ => false) = false := by decide +kernel

private example :
    gridSearch 4 3 #v[#v[0, 0]] #v[-16] #v[1] #v[#v[64, 0], #v[0, 64]] #v[0, 0]
      (fun _ _ _ => false) = false := by decide +kernel

/-- Whether one of the first `N` centers of the run solves `∑ j, A i j * x j ≤ b i`. -/
@[expose] def search (p N : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (R : ℚ) : Bool :=
  searchFrom p A b N (StoredState.ofState (iterate p A b R 0))

theorem searchFrom_iterate_eq_true {p : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ}
    (N k : ℕ) : searchFrom p A b N (StoredState.ofState (iterate p A b R k)) = true ↔
      ∃ j < N, violated A b (iterate p A b R (k + j)).center = none := by
  induction N generalizing k with
  | zero => simp [searchFrom]
  | succ N ih =>
    have h := ih (k + 1)
    simp only [iterate] at h
    simp only [searchFrom, StoredState.toState_ofState, Bool.or_eq_true,
      Option.isNone_iff_eq_none, h]
    constructor
    · rintro (h0 | ⟨j, hj, hj'⟩)
      · exact ⟨0, by omega, h0⟩
      · exact ⟨j + 1, by omega, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩
    · rintro ⟨j, hj, hj'⟩
      rcases j with _ | j
      · exact Or.inl hj'
      · exact Or.inr ⟨j, by omega, by rwa [show k + 1 + j = k + (j + 1) by omega]⟩

theorem search_eq_true_iff {p N : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ} :
    search p N A b R = true ↔ ∃ k < N, violated A b (iterate p A b R k).center = none := by
  simpa [search] using searchFrom_iterate_eq_true (R := R) (p := p) (A := A) (b := b) N 0

/-- The cut separates the center from every real solution of the system. -/
theorem cut_dotProduct_lt {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ}
    {y : Fin k → ℝ} (hy : ∀ i, ∑ j, (A i j : ℝ) * y j ≤ b i) (h : violated A b x ≠ none) :
    (fun j => (cut A b x j : ℝ)) ⬝ᵥ y < (fun j => (cut A b x j : ℝ)) ⬝ᵥ fun j => (x j : ℝ) := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  have hlt : ((b i : ℚ) : ℝ) < ∑ j, (A i j : ℝ) * x j := by
    exact_mod_cast lt_of_violated_eq_some hi
  simp only [cut, hi, dotProduct, Rat.cast_intCast]
  linarith [hy i]

/-- A violated row is not zero when every zero row has a nonnegative right-hand side, that is,
when no inequality reads `0 ≤ b i` with `b i < 0`. -/
theorem cut_ne_zero_of_violated {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ}
    (hz : ∀ i, (∀ j, A i j = 0) → 0 ≤ b i) (h : violated A b x ≠ none) : cut A b x ≠ 0 := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  have hlt := lt_of_violated_eq_some hi
  simp only [cut, hi]
  intro h0
  have hrow (j : Fin k) : A i j = 0 := by
    have := congrFun h0 j
    simp only [Pi.zero_apply] at this
    exact_mod_cast this
  simp only [hrow, Int.cast_zero, zero_mul, Finset.sum_const_zero] at hlt
  exact (hz i hrow).not_gt hlt

/-- A system with a real solution has no inequality `0 ≤ b i` with `b i < 0`. -/
private theorem nonneg_of_zero_row {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ}
    {y : Fin k → ℝ} (hy : ∀ i, ∑ j, (A i j : ℝ) * y j ≤ b i) (i : Fin m) (hi : ∀ j, A i j = 0) :
    0 ≤ b i := by
  have := hy i
  simp only [hi, Int.cast_zero, zero_mul, Finset.sum_const_zero] at this
  exact_mod_cast this

variable {p : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ}

/-- If the first `N` cuts are nonzero, then the run is a rounded run of `N` steps. -/
theorem isRoundedRun_iterate (hn : 2 ≤ Fintype.card (Fin k)) (hR : 0 < R) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    (hk : ∀ k < N, cut A b (iterate p A b R k).center ≠ 0) :
    IsRoundedRun (R : ℝ) (2 ^ p)⁻¹ N (fun k => (iterate p A b R k).toReal.shape)
      (fun k => (iterate p A b R k).toReal.center)
      (fun k j => (cut A b (iterate p A b R k).center j : ℝ)) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h0 : (iterate p A b R 0).toReal.shape = ((R : ℝ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [iterate, RatState.toReal, hij]
  induction N with
  | zero => exact ⟨h0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    have hδR' : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2 :=
      le_trans (by gcongr <;> norm_num) hδR
    have hrun := ih hδR' fun k hk' => hk k (by omega)
    refine ⟨h0, fun k hk' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hlt | rfl
    · exact hrun.step k hlt
    · exact isRoundedCut_step p (hrun.posDef hn hR' hδR' le_rfl) (hk k (by omega))

/-- **Completeness of the search.** If the system has a real solution set containing a ball of
radius `r` inside the first ball, and `N` and `p` are large enough, then one of the first `N`
centers solves the system. -/
theorem search_eq_true (hn : 2 ≤ Fintype.card (Fin k)) (hR : 0 < R) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    (hδ1 : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ ≤ 1)
    {r : ℝ} {z : Fin k → ℝ} (hr : 0 < r)
    (hball : ∀ y, (y - z) ⬝ᵥ (y - z) ≤ r ^ 2 → ∀ i, ∑ j, (A i j : ℝ) * y j ≤ b i)
    (hfirst : ∀ y, (y - z) ⬝ᵥ (y - z) ≤ r ^ 2 → y ⬝ᵥ y ≤ (R : ℝ) ^ 2)
    (hN : 5 * (Fintype.card (Fin k) : ℝ) ^ 2 * Real.log (R / r) < N) :
    search p N A b R = true := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  by_contra hfalse
  have hk : ∀ k < N, violated A b (iterate p A b R k).center ≠ none := by
    intro k hk hnone
    exact hfalse (search_eq_true_iff.2 ⟨k, hk, hnone⟩)
  have hz := hball z (by simp [sq_nonneg])
  have hrun := isRoundedRun_iterate hn hR hδR fun k hkN =>
    cut_ne_zero_of_violated (nonneg_of_zero_row hz) (hk k hkN)
  have hK : ellipsoid ((r ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) z ⊆
      ellipsoid (iterate p A b R 0).toReal.shape (iterate p A b R 0).toReal.center := by
    rw [hrun.shape_zero, ellipsoid_sq_smul_one hr.ne', ellipsoid_sq_smul_one hR'.ne']
    intro y hy
    simpa [iterate, RatState.toReal] using hfirst y hy
  obtain ⟨k, hkN, y, hyK, hlt⟩ :=
    hrun.exists_lt_of_ball_subset hn hR' hδR hδ1 hr subset_rfl hK hN
  rw [ellipsoid_sq_smul_one hr.ne'] at hyK
  exact (cut_dotProduct_lt (hball y hyK) (hk k hkN)).not_gt hlt

/-- **Soundness of the search.** A center found by the search solves the system. -/
theorem exists_of_search_eq_true {p N : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ}
    (h : search p N A b R = true) : ∃ x : Fin k → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i := by
  obtain ⟨k, -, hk⟩ := search_eq_true_iff.1 h
  exact ⟨_, violated_eq_none_iff.1 hk⟩

end Algorithm

/-! ### Deciding feasibility -/

section Feasibility

open scoped Nat

variable {m n : ℕ}

/-- The matrix with two zero columns added, so that the dimension is at least `2`. -/
@[expose] def pad (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin (n + 2)) ℤ :=
  of fun i => Fin.append (A i) 0

/-- The largest absolute value of an entry of `A` or `b`. -/
@[expose] def entryBound (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun i => max (Finset.univ.sup fun j => (A i j).natAbs) (b i).natAbs

/-- The bound `m! ((n + 1)(B + 1)² + 1)ᵐ` on a Farkas certificate
(`Matrix.exists_int_farkas_certificate`). -/
@[expose] def certBound (m n B : ℕ) : ℕ := m ! * ((n + 1) * (B + 1) ^ 2 + 1) ^ m

/-- The bound `(2n + m)! (m (B + 1)² + 1)^(2n + m)` on a small solution
(`Matrix.exists_int_mulVec_le`). -/
@[expose] def solBound (m n B : ℕ) : ℕ := (2 * n + m)! * (m * (B + 1) ^ 2 + 1) ^ (2 * n + m)

/-- `1 / ε`, where `ε` is the amount by which the system is loosened. -/
@[expose] def epsInv (m n B : ℕ) : ℕ := m * certBound m n B + 1

/-- The radius `R` of the first ball. -/
@[expose] def radius (m n B : ℕ) : ℕ := n * (solBound m n B + 1)

/-- The ratio `R / r` of the radius of the first ball to that of a ball of solutions. -/
@[expose] def ratio (m n B : ℕ) : ℕ := radius m n B * epsInv m n B * n * (B + 1)

/-- The number of steps, more than `5 n² ln (R / r)`. -/
@[expose] def steps (m n B : ℕ) : ℕ := 5 * n ^ 2 * (Nat.log 2 (ratio m n B) + 1) + 1

/-- The precision: shapes and centers are rounded to the grid `2⁻ᵖ`. -/
@[expose] def precision (m n B : ℕ) : ℕ := 2 * steps m n B + Nat.clog 2 (108 * n ^ 3)

/-- **Khachiyan's algorithm.** Whether `∑ j, A i j * x j ≤ b i` has a rational solution: run the
ellipsoid method with rounding on the system loosened by `ε`, after adding two zero columns. -/
@[expose] def isFeasible (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Bool :=
  search (precision m (n + 2) (entryBound A b)) (steps m (n + 2) (entryBound A b)) (pad A)
    (fun i => b i + 1 / epsInv m (n + 2) (entryBound A b)) (radius m (n + 2) (entryBound A b))

private theorem abs_pad_le (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (i : Fin m)
    (j : Fin (n + 2)) : |pad A i j| ≤ entryBound A b := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have h1 : (A i j).natAbs ≤ Finset.univ.sup fun j => (A i j).natAbs :=
      Finset.le_sup (f := fun j => (A i j).natAbs) (Finset.mem_univ j)
    have h2 := Finset.le_sup (f := fun i => max (Finset.univ.sup fun j => (A i j).natAbs)
      (b i).natAbs) (Finset.mem_univ i)
    have : (A i j).natAbs ≤ entryBound A b := h1.trans ((le_max_left _ _).trans h2)
    simp only [pad, of_apply, Fin.append_left]
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · simp [pad]

private theorem abs_le_entryBound (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (i : Fin m) :
    |b i| ≤ entryBound A b := by
  have h2 := Finset.le_sup (f := fun i => max (Finset.univ.sup fun j => (A i j).natAbs)
    (b i).natAbs) (Finset.mem_univ i)
  have : (b i).natAbs ≤ entryBound A b := (le_max_right _ _).trans h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

private theorem sum_pad {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m)
    (x : Fin (n + 2) → K) :
    ∑ j, (pad A i j : K) * x j = ∑ j, (A i j : K) * x (Fin.castAdd 2 j) := by
  simp [pad, Fin.sum_univ_add]

/-- `ln L < ⌊log₂ L⌋ + 1` for `L ≥ 1`. -/
private theorem log_lt_log_two_add_one {L : ℕ} (hL : 0 < L) : Real.log L < Nat.log 2 L + 1 := by
  have h0 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  have hlt : (L : ℝ) < 2 ^ (Nat.log 2 L + 1) := by exact_mod_cast h0
  have h1 := Real.log_lt_log (by exact_mod_cast hL) hlt
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  nlinarith

/-- The precision is enough for `IsRoundedRun`: `108 n³ 2⁻ᵖ 4ᴺ ≤ 1`. -/
theorem mul_inv_two_pow_precision_le (m d B : ℕ) :
    108 * (d : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ * 4 ^ steps m d B ≤ 1 := by
  have hc : (108 * d ^ 3 : ℕ) ≤ 2 ^ Nat.clog 2 (108 * d ^ 3) := Nat.le_pow_clog (by norm_num) _
  have hp : (2 : ℝ) ^ precision m d B = 4 ^ steps m d B * 2 ^ Nat.clog 2 (108 * d ^ 3) := by
    rw [precision, pow_add, pow_mul]
    norm_num
  rw [hp, mul_inv, show ∀ a b c e : ℝ, a * (b * c) * e = a * c * (b * e) by intros; ring,
    inv_mul_cancel₀ (by positivity), mul_one, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast hc

/-- The radius is positive in positive dimension. -/
theorem radius_pos {m d B : ℕ} (hd : 0 < d) : 0 < radius m d B := by
  simp only [radius]
  positivity

/-- The precision condition of `IsRoundedRun` for `N` steps from the first ball:
`108 d³ 2⁻ᵖ 4ᴺ ≤ R²`. -/
theorem mul_inv_two_pow_precision_le_radius_sq (m d B : ℕ) :
    108 * (d : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ * 4 ^ steps m d B ≤ (radius m d B : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h108 := mul_inv_two_pow_precision_le m d B
  have hR1 : (1 : ℝ) ≤ radius m d B := by exact_mod_cast radius_pos (m := m) (B := B) hd
  nlinarith

/-- The number of steps is more than `5 n² ln (R / r)`. -/
theorem log_ratio_lt_steps (m d B : ℕ) (hd : 0 < d) :
    5 * (d : ℝ) ^ 2 * Real.log (ratio m d B) < steps m d B := by
  have hL : 0 < ratio m d B := by simp only [ratio, radius, epsInv]; positivity
  have h1 := log_lt_log_two_add_one hL
  have h5 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 5 * (d : ℝ) ^ 2)
  have hs : ((steps m d B : ℕ) : ℝ) =
      5 * (d : ℝ) ^ 2 * ((Nat.log 2 (ratio m d B) : ℕ) + 1) + 1 := by
    simp only [steps]
    push_cast
    ring
  rw [hs]
  linarith

/-- Each coordinate of a point in the ball of radius `r` about `z` is within `r` of `z`. -/
private theorem abs_sub_le_of_dotProduct_le {d : ℕ} {y z : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hy : (y - z) ⬝ᵥ (y - z) ≤ r ^ 2) (j : Fin d) : |y j - z j| ≤ r := by
  have h1 : (y j - z j) ^ 2 ≤ (y - z) ⬝ᵥ (y - z) := by
    rw [dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [Pi.sub_apply, sq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact abs_le.2 (abs_le_of_sq_le_sq' (h1.trans hy) hr)

/-- A point within `1` of a point with coordinates at most `S` in each coordinate lies in the ball
of radius `R = d (S + 1)` about `0`. -/
private theorem dotProduct_self_le_radius {m d B : ℕ} (hd : 1 ≤ d) {y z : Fin d → ℝ}
    (hz : ∀ j, |z j| ≤ solBound m d B) (hy : ∀ j, |y j - z j| ≤ 1) :
    y ⬝ᵥ y ≤ (radius m d B : ℝ) ^ 2 := by
  set S : ℝ := (solBound m d B : ℝ)
  have hyj (j) : y j ^ 2 ≤ (S + 1) ^ 2 := by
    have h1 := hy j
    have h2 := hz j
    rw [abs_le] at h1 h2
    exact sq_le_sq' (by linarith) (by linarith)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  calc y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _j : Fin d, (S + 1) ^ 2 := Finset.sum_le_sum fun j _ => hyj j
    _ = d * (S + 1) ^ 2 := by simp
    _ ≤ (d * (S + 1)) ^ 2 := by nlinarith [sq_nonneg (S + 1)]
    _ = (radius m d B : ℝ) ^ 2 := by simp [radius, S]

/-- **Khachiyan's algorithm decides feasibility.** `isFeasible A b` is true exactly when the
integer system `∑ j, A i j * x j ≤ b i` has a rational solution. -/
theorem isFeasible_iff (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    isFeasible A b = true ↔
      ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ) := by
  set B := entryBound A b
  set d := n + 2 with hd
  have hcard : Fintype.card (Fin (n + 2)) = d := Fintype.card_fin _
  have hA := abs_pad_le A b
  have hb := abs_le_entryBound A b
  have hE1 : (1 : ℝ) ≤ epsInv m d B := by exact_mod_cast Nat.le_add_left 1 _
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_of_search_eq_true h
    have hεC : (Fintype.card (Fin m) : ℚ) * ((Fintype.card (Fin m))! *
        ((Fintype.card (Fin (n + 2)) + 1) * (B + 1) ^ 2 + 1) ^ Fintype.card (Fin m) : ℕ) *
        (1 / (epsInv m d B : ℚ)) < 1 := by
      rw [Fintype.card_fin, hcard, epsInv, ← certBound, mul_one_div,
        div_lt_one (by positivity)]
      push_cast
      linarith
    have hloose : ∃ x : Fin (n + 2) → ℚ, (pad A).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (b i : ℚ) + 1 / (epsInv m d B : ℚ) := by
      refine ⟨x, fun i => ?_⟩
      simp only [Matrix.mulVec_apply_eq_sum, map_apply]
      exact hx i
    obtain ⟨y, hy⟩ := (Cslib.ForMathlib.Matrix.exists_mulVec_le_add_iff hA hb
      (by positivity : (0 : ℚ) ≤ 1 / (epsInv m d B : ℚ)) hεC).1 hloose
    refine ⟨fun j => y (Fin.castAdd 2 j), fun i => ?_⟩
    have hi := hy i
    simp only [Matrix.mulVec_apply_eq_sum, map_apply, sum_pad] at hi ⊢
    exact hi
  · rintro ⟨x, hx⟩
    -- a ball of radius `r` of solutions of the loosened system
    set ε : ℝ := 1 / (epsInv m d B : ℝ)
    have hε : 0 < ε := by positivity
    have hsol : ∃ y : Fin (n + 2) → ℝ, (pad A).map (Int.cast : ℤ → ℝ) *ᵥ y ≤
        fun i => (b i : ℝ) := by
      refine ⟨Fin.append (fun j => (x j : ℝ)) 0, fun i => ?_⟩
      have hi := hx i
      simp only [Matrix.mulVec_apply_eq_sum, map_apply] at hi
      simp only [Matrix.mulVec_apply_eq_sum, map_apply, sum_pad, Fin.append_left]
      exact_mod_cast hi
    obtain ⟨z, -, hzS, hbox⟩ :=
      Cslib.ForMathlib.Matrix.exists_box_subset_mulVec_le_add hA hb hsol hε.le
    simp only [hcard, Fintype.card_fin] at hzS hbox
    set r : ℝ := ε / (d * (B + 1))
    have hd1 : (1 : ℝ) ≤ d := by
      rw [hd]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr : 0 < r := by positivity
    have hε1 : ε ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hE1
    have hr1 : r ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B]
    have h108 := mul_inv_two_pow_precision_le m d B
    have h4 : (1 : ℝ) ≤ 4 ^ steps m d B := one_le_pow₀ (by norm_num)
    have hR : (0 : ℚ) < radius m d B := by
      exact_mod_cast radius_pos (m := m) (B := B) (by omega : 0 < d)
    have h108' : (0 : ℝ) ≤ 108 * (d : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ := by positivity
    have hn2 : 2 ≤ Fintype.card (Fin (n + 2)) := by
      rw [hcard]
      omega
    have hδR : 108 * (Fintype.card (Fin (n + 2)) : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ *
        4 ^ steps m d B ≤ ((radius m d B : ℚ) : ℝ) ^ 2 := by
      rw [hcard]
      exact_mod_cast mul_inv_two_pow_precision_le_radius_sq m d B
    have hδ1 : 108 * (Fintype.card (Fin (n + 2)) : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ ≤ 1 := by
      rw [hcard]
      nlinarith
    refine search_eq_true hn2 hR hδR hδ1 hr (z := z) (fun y hy i => ?_) (fun y hy => ?_) ?_
    · have hi := hbox y (fun j => abs_sub_le_of_dotProduct_le hr.le hy j) i
      simp only [Matrix.mulVec_apply_eq_sum, map_apply] at hi
      push_cast
      exact hi
    · push_cast
      exact dotProduct_self_le_radius (by omega) hzS
        fun j => (abs_sub_le_of_dotProduct_le hr.le hy j).trans hr1
    · have hratio : ((radius m d B : ℚ) : ℝ) / r = ratio m d B := by
        simp only [r, ε, ratio]
        push_cast
        field_simp
      rw [hcard, hratio]
      exact log_ratio_lt_steps m d B (by omega)

end Feasibility

end Cslib.Algorithms.Ellipsoid.Khachiyan
