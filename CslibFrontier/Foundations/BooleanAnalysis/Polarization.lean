/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.SortAlong
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarizations (downshifts / two-point rearrangements) on the Boolean cube

For a real function `f : (ι → Bool) → ℝ` and coordinate `i : ι`, the *`i`-polarization*
(also known as compression, downshift, or two-point rearrangement) `f^{σᵢ}` (`BitString.polarize`)
sorts each `i`-edge so that the larger value sits at `x i = false` (sign `+1`) and the smaller
value sits at `x i = true` (sign `-1`) [O'Donnell, Exercise 2.52][ODonnell2014]:
* `polarize i f x = max (f (update x i false)) (f (update x i true))` when `x i = false`,
* `polarize i f x = min (f (update x i false)) (f (update x i true))` when `x i = true`.

Under the library sign convention `signVal false = +1`, `signVal true = -1` (where a Boolean
function `g : (ι → Bool) → Bool` is `Monotone` iff `fun x => signVal (g x)` is `Antitone`, i.e.,
nondecreasing as each coordinate moves from `-1` to `+1`), polarization satisfies all parts of
[O'Donnell, Exercise 2.52][ODonnell2014]:
* **(a)** For every `φ : ℝ → ℝ`, `𝔼[φ ∘ f^{σᵢ}] = 𝔼[φ ∘ f]` (`BitString.expect_comp_polarize`),
  so `𝔼[f^{σᵢ}] = 𝔼[f]` (`BitString.expect_polarize`) and the library `lpNorm` satisfies
  `lpNorm p (polarize i f) = lpNorm p f` for every `p : ℝ` (`BitString.lpNorm_polarize`), and
  `Set.range (polarize i f) = Set.range f` (`BitString.range_polarize`), preserving the `L^∞`
  maximum-absolute-value norm (`BitString.sup'_abs_polarize`).
* **(b)** `Inf_i[f^{σᵢ}] = Inf_i[f]` (`BitString.influence_polarize_self`) and
  `Inf_j[f^{σᵢ}] ≤ Inf_j[f]` for every `j : ι` (`BitString.influence_polarize_le`), hence
  `I[f^{σᵢ}] ≤ I[f]` (`BitString.totalInfluence_polarize_le`).
* **(c)** `Stab_ρ[f] ≤ Stab_ρ[f^{σᵢ}]` for `0 ≤ ρ ≤ 1`
  (`BitString.noiseStability_le_noiseStability_polarize`).
* **(d)** `f^{σᵢ}` is monotone in direction `i` in the `{-1, +1}` order
  (`BitString.polarize_update_true_le_false`), and preserves monotonicity in every direction `j`
  (`BitString.polarize_update_true_le_false_of`).
* **(e)** Iterating over a list containing every coordinate (`BitString.polarizeList`) or all
  coordinates (`BitString.monotonize`) yields a function `f*` that is `Antitone` in the `Bool`
  order (monotone in `{-1, +1}` order, `BitString.antitone_monotonize`) while preserving `𝔼`,
  not increasing any influence, and not decreasing `Stab_ρ` for `0 ≤ ρ ≤ 1` (and, as additional
  consequences of (a), preserving `lpNorm p` for every `p : ℝ` and the `L^∞` norm). For
  Boolean functions `g : (ι → Bool) → Bool`, `BitString.sortAlong` and `BitString.sortList`
  commute with `signVal` (`BitString.signVal_sortAlong`, `BitString.signVal_sortList`), and full
  Boolean monotonization `BitString.monotonizeBool` yields a `Monotone` Boolean function
  (`BitString.monotone_monotonizeBool`).

## Main definitions

* `Cslib.BitString.polarize`: single-coordinate polarization `f^{σᵢ}` of a real function.
* `Cslib.BitString.polarizeList`, `Cslib.BitString.monotonize`: iterated polarization and full
  monotonization `f*` of a real function.
* `Cslib.BitString.monotonizeBool`: full Boolean monotonization built on `BitString.sortList`,
  commuting with `signVal`.

## Main results

* `Cslib.BitString.expect_comp_polarize`, `Cslib.BitString.expect_polarize`,
  `Cslib.BitString.lpNorm_polarize`, `Cslib.BitString.range_polarize`,
  `Cslib.BitString.sup'_abs_polarize`: Exercise 2.52(a).
* `Cslib.BitString.influence_polarize_self`, `Cslib.BitString.influence_polarize_le`,
  `Cslib.BitString.totalInfluence_polarize_le`: Exercise 2.52(b).
* `Cslib.BitString.noiseStability_le_noiseStability_polarize`: Exercise 2.52(c).
* `Cslib.BitString.polarize_update_true_le_false`,
  `Cslib.BitString.polarize_update_true_le_false_of`: Exercise 2.52(d).
* `Cslib.BitString.antitone_polarizeList_of_forall_mem`,
  `Cslib.BitString.antitone_monotonize`, `Cslib.BitString.expect_monotonize`,
  `Cslib.BitString.lpNorm_monotonize`, `Cslib.BitString.sup'_abs_monotonize`,
  `Cslib.BitString.influence_monotonize_le`, `Cslib.BitString.totalInfluence_monotonize_le`,
  `Cslib.BitString.noiseStability_le_noiseStability_monotonize`: Exercise 2.52(e) for real
  functions.
* `Cslib.BitString.signVal_sortAlong`, `Cslib.BitString.signVal_sortList`,
  `Cslib.BitString.signVal_monotonizeBool`, `Cslib.BitString.monotone_monotonizeBool`: Boolean
  specialization via `sortAlong` / `sortList`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Pointwise

variable {ι : Type*} [DecidableEq ι]

/-- The **`i`-polarization** (downshift / two-point rearrangement) `f^{σᵢ}` of a real function
`f : (ι → Bool) → ℝ` [O'Donnell, Exercise 2.52][ODonnell2014]: places `max` at `x i = false`
(sign `+1`) and `min` at `x i = true` (sign `-1`). -/
def polarize (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  if x i then min (f (update x i false)) (f (update x i true))
  else max (f (update x i false)) (f (update x i true))

/-- Defining equation for `polarize`. -/
theorem polarize_apply (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    polarize i f x =
      if x i then min (f (update x i false)) (f (update x i true))
      else max (f (update x i false)) (f (update x i true)) := by
  rfl

/-- At `x i = false` (sign `+1`), `f^{σᵢ}` takes the maximum along the `i`-edge. -/
theorem polarize_update_false (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    polarize i f (update x i false) = max (f (update x i false)) (f (update x i true)) := by
  simp [polarize]

/-- At `x i = true` (sign `-1`), `f^{σᵢ}` takes the minimum along the `i`-edge. -/
theorem polarize_update_true (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    polarize i f (update x i true) = min (f (update x i false)) (f (update x i true)) := by
  simp [polarize]

/-- Polarization preserves the exact image (range) of `f`. -/
theorem range_polarize (i : ι) (f : (ι → Bool) → ℝ) :
    Set.range (polarize i f) = Set.range f := by
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    simp only [polarize]
    split_ifs <;> rcases le_total (f (update x i false)) (f (update x i true)) with h | h
    · exact ⟨update x i false, (min_eq_left h).symm⟩
    · exact ⟨update x i true, (min_eq_right h).symm⟩
    · exact ⟨update x i true, (max_eq_right h).symm⟩
    · exact ⟨update x i false, (max_eq_left h).symm⟩
  · rintro ⟨x, rfl⟩
    have hcases :
        f (update x i false) = f x ∨ f (update x i true) = f x := by
      cases hx : x i
      · exact Or.inl (by rw [← hx, update_eq_self])
      · exact Or.inr (by rw [← hx, update_eq_self])
    rcases le_total (f (update x i false)) (f (update x i true)) with h | h
    · rcases hcases with h0 | h1
      · exact ⟨update x i true, by rw [polarize_update_true, min_eq_left h, h0]⟩
      · exact ⟨update x i false, by rw [polarize_update_false, max_eq_right h, h1]⟩
    · rcases hcases with h0 | h1
      · exact ⟨update x i false, by rw [polarize_update_false, max_eq_left h, h0]⟩
      · exact ⟨update x i true, by rw [polarize_update_true, min_eq_right h, h1]⟩

/-- **Exercise 2.52(d) (monotonicity in direction `i`)**: `f^{σᵢ}` is nondecreasing as bit `i`
moves from `true` (`-1`) to `false` (`+1`) [O'Donnell, Exercise 2.52(d)][ODonnell2014]. -/
theorem polarize_update_true_le_false (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    polarize i f (update x i true) ≤ polarize i f (update x i false) := by
  rw [polarize_update_true, polarize_update_false]
  exact min_le_max

/-- **Exercise 2.52(d) (preservation of monotonicity in direction `j`)**: if `f` is monotone in
direction `j` (nondecreasing from `true` to `false`), then so is `f^{σᵢ}`
[O'Donnell, Exercise 2.52(d)][ODonnell2014]. -/
theorem polarize_update_true_le_false_of (i j : ι) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f (update x j true) ≤ f (update x j false)) (x : ι → Bool) :
    polarize i f (update x j true) ≤ polarize i f (update x j false) := by
  by_cases hij : j = i
  · subst hij
    exact polarize_update_true_le_false j f x
  · have hcomm (b c : Bool) : update (update x j b) i c = update (update x i c) j b :=
      update_comm hij b c x
    simp only [polarize, update_of_ne (Ne.symm hij), hcomm]
    split_ifs
    · exact min_le_min (hf (update x i false)) (hf (update x i true))
    · exact max_le_max (hf (update x i false)) (hf (update x i true))

/-- Iterated polarization along a list of coordinates `l`: `polarizeList [i₁, …, i_k] f` applies
`σ_{i₁}`, then `σ_{i₂}`, …, then `σ_{i_k}`. -/
def polarizeList (l : List ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  l.foldl (fun g i => polarize i g) f

/-- Defining equation for `polarizeList`. -/
theorem polarizeList_apply (l : List ι) (f : (ι → Bool) → ℝ) :
    polarizeList l f = l.foldl (fun g i => polarize i g) f := by
  rfl

/-- Polarizing along the empty list leaves `f` unchanged. -/
@[simp]
theorem polarizeList_nil (f : (ι → Bool) → ℝ) : polarizeList [] f = f := by
  rfl

/-- Polarizing along `i :: l` polarizes along `i` first and then along `l`. -/
theorem polarizeList_cons (i : ι) (l : List ι) (f : (ι → Bool) → ℝ) :
    polarizeList (i :: l) f = polarizeList l (polarize i f) := by
  rfl

/-- Polarizing along `l₁ ++ l₂` polarizes along `l₁` first and then along `l₂`. -/
theorem polarizeList_append (l₁ l₂ : List ι) (f : (ι → Bool) → ℝ) :
    polarizeList (l₁ ++ l₂) f = polarizeList l₂ (polarizeList l₁ f) := by
  exact List.foldl_append

/-- Iterated polarization preserves the exact range of `f`. -/
theorem range_polarizeList (l : List ι) (f : (ι → Bool) → ℝ) :
    Set.range (polarizeList l f) = Set.range f := by
  induction l generalizing f with
  | nil => rfl
  | cons i t ih => exact (ih (polarize i f)).trans (range_polarize i f)

/-- Iterated polarization preserves directional monotonicity along every coordinate. -/
theorem polarizeList_update_true_le_false_of (l : List ι) (j : ι) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f (update x j true) ≤ f (update x j false)) (x : ι → Bool) :
    polarizeList l f (update x j true) ≤ polarizeList l f (update x j false) := by
  induction l generalizing f with
  | nil => exact hf x
  | cons i t ih => exact ih (polarize_update_true_le_false_of i j hf)

/-- After polarizing along a list `l`, the resulting function is monotone in every coordinate
`i ∈ l`. -/
theorem polarizeList_update_true_le_false_of_mem {l : List ι} {i : ι} (hi : i ∈ l)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    polarizeList l f (update x i true) ≤ polarizeList l f (update x i false) := by
  induction l generalizing f with
  | nil => simp at hi
  | cons a t ih =>
    rcases List.mem_cons.1 hi with rfl | ht
    · exact polarizeList_update_true_le_false_of t i (polarize_update_true_le_false i f) x
    · exact ih ht (polarize a f)

/-- Coordinatewise Boolean sorting `BitString.sortAlong` commutes with `signVal` and real
polarization `BitString.polarize`. -/
theorem signVal_sortAlong (i : ι) (g : (ι → Bool) → Bool) (x : ι → Bool) :
    signVal (sortAlong i g x) = polarize i (fun y => signVal (g y)) x := by
  simp only [sortAlong_apply, polarize]
  split_ifs <;> cases g (update x i false) <;> cases g (update x i true) <;> norm_num

/-- Iterated Boolean sorting `BitString.sortList` commutes with `signVal` and `polarizeList`. -/
theorem signVal_sortList (l : List ι) (g : (ι → Bool) → Bool) (x : ι → Bool) :
    signVal (sortList l g x) = polarizeList l (fun y => signVal (g y)) x := by
  induction l generalizing g with
  | nil => simp
  | cons i t ih =>
    simpa only [sortList_cons, polarizeList_cons, funext (signVal_sortAlong i g)] using
      ih (sortAlong i g)

end Pointwise

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Master distribution invariance (Exercise 2.52(a))**: `f^{σᵢ}` has the exact same value
distribution as `f`, so `𝔼[φ ∘ f^{σᵢ}] = 𝔼[φ ∘ f]` for every `φ : ℝ → ℝ`. -/
theorem expect_comp_polarize (i : ι) (f : (ι → Bool) → ℝ) (φ : ℝ → ℝ) :
    𝔼 x, φ (polarize i f x) = 𝔼 x, φ (f x) := by
  have h :
      𝔼 x, (φ (polarize i f (update x i false)) + φ (polarize i f (update x i true))) =
        𝔼 x, (φ (f (update x i false)) + φ (f (update x i true))) := by
    refine expect_congr rfl fun x _ => ?_
    rw [polarize_update_false, polarize_update_true]
    rcases le_total (f (update x i false)) (f (update x i true)) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, add_comm]
    · rw [max_eq_left hle, min_eq_right hle]
  rw [expect_update_false_add_update_true (fun x => φ (polarize i f x)) i,
    expect_update_false_add_update_true (fun x => φ (f x)) i] at h
  linarith

/-- **Exercise 2.52(a) (expectation)**: `𝔼[f^{σᵢ}] = 𝔼[f]`
[O'Donnell, Exercise 2.52(a)][ODonnell2014]. -/
theorem expect_polarize (i : ι) (f : (ι → Bool) → ℝ) :
    𝔼 x, polarize i f x = 𝔼 x, f x :=
  expect_comp_polarize i f id

/-- **Exercise 2.52(a) (`L^p` norm)**: `‖f^{σᵢ}‖_p = ‖f‖_p` for every `p : ℝ`
[O'Donnell, Exercise 2.52(a)][ODonnell2014]. -/
theorem lpNorm_polarize (p : ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    lpNorm p (polarize i f) = lpNorm p f := by
  simp only [lpNorm]
  rw [expect_comp_polarize i f (fun t => |t| ^ p)]

private theorem sup'_abs_eq_of_range_eq {f g : (ι → Bool) → ℝ}
    (h : Set.range g = Set.range f) :
    univ.sup' univ_nonempty (fun x => |g x|) = univ.sup' univ_nonempty (fun x => |f x|) := by
  refine le_antisymm ?_ ?_ <;> refine sup'_le univ_nonempty _ fun x _ => ?_
  · obtain ⟨y, hy⟩ : g x ∈ Set.range f := h ▸ ⟨x, rfl⟩
    exact hy ▸ le_sup' (fun z => |f z|) (mem_univ y)
  · obtain ⟨y, hy⟩ : f x ∈ Set.range g := h.symm ▸ ⟨x, rfl⟩
    exact hy ▸ le_sup' (fun z => |g z|) (mem_univ y)

/-- **Exercise 2.52(a) (`L^∞` norm)**: `max_x |f^{σᵢ}(x)| = max_x |f(x)|`
[O'Donnell, Exercise 2.52(a)][ODonnell2014]. -/
theorem sup'_abs_polarize (i : ι) (f : (ι → Bool) → ℝ) :
    univ.sup' univ_nonempty (fun x => |polarize i f x|) =
      univ.sup' univ_nonempty (fun x => |f x|) :=
  sup'_abs_eq_of_range_eq (range_polarize i f)

/-- **Exercise 2.52(b) (same coordinate)**: `Inf_i[f^{σᵢ}] = Inf_i[f]`
[O'Donnell, Exercise 2.52(b)][ODonnell2014]. -/
theorem influence_polarize_self (i : ι) (f : (ι → Bool) → ℝ) :
    influence i (polarize i f) = influence i f := by
  refine expect_congr rfl fun x _ => ?_
  rw [derivative, derivative, polarize_update_false, polarize_update_true]
  rcases le_total (f (update x i false)) (f (update x i true)) with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

private theorem rearrangement_two (a₀ a₁ b₀ b₁ : ℝ) :
    a₀ * a₁ + b₀ * b₁ ≤ max a₀ b₀ * max a₁ b₁ + min a₀ b₀ * min a₁ b₁ := by
  rcases le_total a₀ b₀ with h0 | h0 <;> rcases le_total a₁ b₁ with h1 | h1
  · rw [max_eq_right h0, min_eq_left h0, max_eq_right h1, min_eq_left h1]
    linarith
  · rw [max_eq_right h0, min_eq_left h0, max_eq_left h1, min_eq_right h1]
    nlinarith
  · rw [max_eq_left h0, min_eq_right h0, max_eq_right h1, min_eq_left h1]
    nlinarith
  · rw [max_eq_left h0, min_eq_right h0, max_eq_left h1, min_eq_right h1]

/-- **Exercise 2.52(b) (all coordinates)**: `Inf_j[f^{σᵢ}] ≤ Inf_j[f]` for every `j : ι`
[O'Donnell, Exercise 2.52(b)][ODonnell2014]. -/
theorem influence_polarize_le (i j : ι) (f : (ι → Bool) → ℝ) :
    influence j (polarize i f) ≤ influence j f := by
  by_cases hij : j = i
  · subst hij
    exact (influence_polarize_self j f).le
  · have hle :
        𝔼 x, ((derivative j (polarize i f) (update x i false)) ^ 2 +
            (derivative j (polarize i f) (update x i true)) ^ 2) ≤
          𝔼 x, ((derivative j f (update x i false)) ^ 2 +
            (derivative j f (update x i true)) ^ 2) := by
      refine expect_le_expect fun x _ => ?_
      have hcomm (b c : Bool) : update (update x i b) j c = update (update x j c) i b :=
        update_comm (Ne.symm hij) b c x
      simp only [derivative, hcomm, polarize_update_false, polarize_update_true]
      set a₀ := f (update (update x j false) i false)
      set a₁ := f (update (update x j true) i false)
      set b₀ := f (update (update x j false) i true)
      set b₁ := f (update (update x j true) i true)
      have hrearr := rearrangement_two a₀ a₁ b₀ b₁
      have hsq (u v : ℝ) : max u v ^ 2 + min u v ^ 2 = u ^ 2 + v ^ 2 := by
        rcases le_total u v with h | h
        · rw [max_eq_right h, min_eq_left h]; ring
        · rw [max_eq_left h, min_eq_right h]
      have hsq0 := hsq a₀ b₀
      have hsq1 := hsq a₁ b₁
      linarith
    rw [expect_update_false_add_update_true (fun x => (derivative j (polarize i f) x) ^ 2) i,
      expect_update_false_add_update_true (fun x => (derivative j f x) ^ 2) i] at hle
    simp only [influence]
    linarith

/-- Polarization does not increase total influence: `I[f^{σᵢ}] ≤ I[f]`. -/
theorem totalInfluence_polarize_le (i : ι) (f : (ι → Bool) → ℝ) :
    totalInfluence (polarize i f) ≤ totalInfluence f :=
  sum_le_sum fun j _ => influence_polarize_le i j f

private theorem two_mul_noiseStability_eq_edge_form (ρ : ℝ) (i : ι) (g : (ι → Bool) → ℝ) :
    2 * noiseStability ρ g =
      𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P =>
        ((1 - ρ) / 2) * ((g (update x i false) + g (update x i true)) *
            (g (update (x + P) i false) + g (update (x + P) i true))) +
          ρ * (g (update x i false) * g (update (x + P) i false) +
            g (update x i true) * g (update (x + P) i true)) := by
  set p : ℝ := (1 - ρ) / 2
  have hupd (x P : ι → Bool) (b c : Bool) :
      update x i b + update P i c = update (x + P) i (b + c) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hstep (x : ι → Bool) :
      g x * noiseOp ρ g x =
        bernoulliAverage p fun P =>
          (1 - p) * (g x * g (x + update P i false)) +
            p * (g x * g (x + update P i true)) := by
    rw [noiseOp, ← bernoulliAverage_const_mul, bernoulliAverage_eq_bernoulliAverage_update p i]
  rw [noiseStability, ← expect_update_false_add_update_true (fun x => g x * noiseOp ρ g x) i]
  refine expect_congr rfl fun x _ => ?_
  rw [hstep, hstep, ← bernoulliAverage_add]
  refine congrArg (bernoulliAverage p) (funext fun P => ?_)
  simp only [hupd, Bool.add_eq_xor, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    show 1 - p = p + ρ by simp only [p]; ring]
  ring

/-- **Exercise 2.52(c)**: for `0 ≤ ρ ≤ 1`, polarization does not decrease noise stability:
`Stab_ρ[f] ≤ Stab_ρ[f^{σᵢ}]` [O'Donnell, Exercise 2.52(c)][ODonnell2014]. -/
theorem noiseStability_le_noiseStability_polarize {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : ι) (f : (ι → Bool) → ℝ) :
    noiseStability ρ f ≤ noiseStability ρ (polarize i f) := by
  have h2 : 2 * noiseStability ρ f ≤ 2 * noiseStability ρ (polarize i f) := by
    rw [two_mul_noiseStability_eq_edge_form ρ i f,
      two_mul_noiseStability_eq_edge_form ρ i (polarize i f)]
    refine expect_le_expect fun x _ => ?_
    refine bernoulliAverage_mono (by linarith) (by linarith) fun P => ?_
    simp only [polarize_update_false, polarize_update_true]
    rw [max_add_min, max_add_min]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (rearrangement_two _ _ _ _) hρ0) _
  linarith

/-! ### Iterated polarization and monotonization (Exercise 2.52(e)) -/

/-- Iterated polarization preserves the value distribution of `f`. -/
theorem expect_comp_polarizeList (l : List ι) (f : (ι → Bool) → ℝ) (φ : ℝ → ℝ) :
    𝔼 x, φ (polarizeList l f x) = 𝔼 x, φ (f x) := by
  induction l generalizing f with
  | nil => rfl
  | cons i t ih => exact (ih (polarize i f)).trans (expect_comp_polarize i f φ)

/-- Iterated polarization preserves expectations. -/
theorem expect_polarizeList (l : List ι) (f : (ι → Bool) → ℝ) :
    𝔼 x, polarizeList l f x = 𝔼 x, f x :=
  expect_comp_polarizeList l f id

/-- Iterated polarization preserves all `L^p` norms. -/
theorem lpNorm_polarizeList (p : ℝ) (l : List ι) (f : (ι → Bool) → ℝ) :
    lpNorm p (polarizeList l f) = lpNorm p f := by
  simp only [lpNorm]
  rw [expect_comp_polarizeList l f (fun t => |t| ^ p)]

/-- Iterated polarization preserves the `L^∞` norm. -/
theorem sup'_abs_polarizeList (l : List ι) (f : (ι → Bool) → ℝ) :
    univ.sup' univ_nonempty (fun x => |polarizeList l f x|) =
      univ.sup' univ_nonempty (fun x => |f x|) :=
  sup'_abs_eq_of_range_eq (range_polarizeList l f)

/-- Iterated polarization does not increase any coordinate influence. -/
theorem influence_polarizeList_le (l : List ι) (j : ι) (f : (ι → Bool) → ℝ) :
    influence j (polarizeList l f) ≤ influence j f := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons i t ih => exact (ih (polarize i f)).trans (influence_polarize_le i j f)

/-- Iterated polarization does not increase total influence. -/
theorem totalInfluence_polarizeList_le (l : List ι) (f : (ι → Bool) → ℝ) :
    totalInfluence (polarizeList l f) ≤ totalInfluence f :=
  sum_le_sum fun j _ => influence_polarizeList_le l j f

/-- Iterated polarization does not decrease noise stability for `0 ≤ ρ ≤ 1`. -/
theorem noiseStability_le_noiseStability_polarizeList {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (l : List ι) (f : (ι → Bool) → ℝ) :
    noiseStability ρ f ≤ noiseStability ρ (polarizeList l f) := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons i t ih =>
    exact (noiseStability_le_noiseStability_polarize hρ0 hρ1 i f).trans (ih (polarize i f))

omit [Fintype ι] in
/-- **Exercise 2.52(e) (monotonicity for any complete coordinate order)**: polarizing along any
list `l` that contains every coordinate of `ι` (for instance `List.finRange n` for the explicit
order `1, …, n` on `Fin n`) yields an `Antitone` function on `ι → Bool` (monotone in O'Donnell's
`{-1, +1}` order `-1 < +1`) [O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem antitone_polarizeList_of_forall_mem [Finite ι] {l : List ι} (hl : ∀ i : ι, i ∈ l)
    (f : (ι → Bool) → ℝ) : Antitone (polarizeList l f) :=
  antitone_iff_forall_update_le.2 fun x i =>
    polarizeList_update_true_le_false_of_mem (hl i) f x

/-- Full **monotonization** `f*` of a real function `f : (ι → Bool) → ℝ`, obtained by polarizing
successively along all coordinates of `ι` in the unspecified enumeration order
`(univ : Finset ι).toList` (different coordinate orders can produce different functions; use
`BitString.polarizeList` with `BitString.antitone_polarizeList_of_forall_mem` for an explicit
order such as `1, …, n`) [O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
noncomputable def monotonize (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  polarizeList (univ : Finset ι).toList f

/-- Defining equation for `monotonize`. -/
theorem monotonize_apply (f : (ι → Bool) → ℝ) :
    monotonize f = polarizeList (univ : Finset ι).toList f := by
  rfl

/-- **Exercise 2.52(e) (monotonicity)**: `f*` is `Antitone` on `ι → Bool` (monotone in O'Donnell's
`{-1, +1}` order `-1 < +1`) [O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem antitone_monotonize (f : (ι → Bool) → ℝ) : Antitone (monotonize f) :=
  antitone_polarizeList_of_forall_mem (fun i => mem_toList.2 (mem_univ i)) f

/-- **Exercise 2.52(e) (distribution invariance)**: `𝔼[φ ∘ f*] = 𝔼[φ ∘ f]` for every `φ : ℝ → ℝ`. -/
theorem expect_comp_monotonize (f : (ι → Bool) → ℝ) (φ : ℝ → ℝ) :
    𝔼 x, φ (monotonize f x) = 𝔼 x, φ (f x) :=
  expect_comp_polarizeList _ f φ

/-- **Exercise 2.52(e) (expectation)**: `𝔼[f*] = 𝔼[f]`
[O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem expect_monotonize (f : (ι → Bool) → ℝ) : 𝔼 x, monotonize f x = 𝔼 x, f x :=
  expect_polarizeList _ f

/-- **Exercise 2.52(e) (`L^p` norm)**: `‖f*‖_p = ‖f‖_p` for every `p : ℝ`
[O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem lpNorm_monotonize (p : ℝ) (f : (ι → Bool) → ℝ) : lpNorm p (monotonize f) = lpNorm p f :=
  lpNorm_polarizeList p _ f

/-- **Exercise 2.52(e) (range preservation)**: `Set.range (monotonize f) = Set.range f`. -/
theorem range_monotonize (f : (ι → Bool) → ℝ) : Set.range (monotonize f) = Set.range f :=
  range_polarizeList _ f

/-- **Exercise 2.52(e) (`L^∞` norm)**: `max_x |f*(x)| = max_x |f(x)|`
[O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem sup'_abs_monotonize (f : (ι → Bool) → ℝ) :
    univ.sup' univ_nonempty (fun x => |monotonize f x|) =
      univ.sup' univ_nonempty (fun x => |f x|) :=
  sup'_abs_polarizeList _ f

/-- **Exercise 2.52(e) (influences)**: `Inf_j[f*] ≤ Inf_j[f]` for every `j : ι`
[O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem influence_monotonize_le (j : ι) (f : (ι → Bool) → ℝ) :
    influence j (monotonize f) ≤ influence j f :=
  influence_polarizeList_le _ j f

/-- **Exercise 2.52(e) (total influence)**: `I[f*] ≤ I[f]`. -/
theorem totalInfluence_monotonize_le (f : (ι → Bool) → ℝ) :
    totalInfluence (monotonize f) ≤ totalInfluence f :=
  totalInfluence_polarizeList_le _ f

/-- **Exercise 2.52(e) (noise stability)**: `Stab_ρ[f] ≤ Stab_ρ[f*]` for `0 ≤ ρ ≤ 1`
[O'Donnell, Exercise 2.52(e)][ODonnell2014]. -/
theorem noiseStability_le_noiseStability_monotonize {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → ℝ) :
    noiseStability ρ f ≤ noiseStability ρ (monotonize f) :=
  noiseStability_le_noiseStability_polarizeList hρ0 hρ1 _ f

/-- Full Boolean monotonization `g* : (ι → Bool) → Bool` via `BitString.sortList` along the
unspecified enumeration `(univ : Finset ι).toList`, commuting with `signVal`. -/
noncomputable def monotonizeBool (g : (ι → Bool) → Bool) : (ι → Bool) → Bool :=
  sortList (univ : Finset ι).toList g

/-- Defining equation for `monotonizeBool`. -/
theorem monotonizeBool_apply (g : (ι → Bool) → Bool) :
    monotonizeBool g = sortList (univ : Finset ι).toList g := by
  rfl

/-- Boolean monotonization commutes with `signVal`. -/
theorem signVal_monotonizeBool (g : (ι → Bool) → Bool) (x : ι → Bool) :
    signVal (monotonizeBool g x) = monotonize (fun y => signVal (g y)) x :=
  signVal_sortList _ g x

/-- **Boolean monotonization produces a `Monotone` Boolean function** (in `Bool`'s `false ≤ true`
order), preserving expectation, not increasing any influence, and not decreasing noise stability on
`[0, 1]` via `signVal_monotonizeBool`. -/
theorem monotone_monotonizeBool (g : (ι → Bool) → Bool) : Monotone (monotonizeBool g) := by
  intro x y hxy
  have hanti := antitone_monotonize (fun z => signVal (g z)) hxy
  rw [← signVal_monotonizeBool, ← signVal_monotonizeBool] at hanti
  cases hx : monotonizeBool g x <;> cases hy : monotonizeBool g y
  · exact le_rfl
  · exact Bool.false_le true
  · rw [hx, hy] at hanti
    norm_num [signVal] at hanti
  · exact le_rfl

end Finite

end Cslib.BitString
