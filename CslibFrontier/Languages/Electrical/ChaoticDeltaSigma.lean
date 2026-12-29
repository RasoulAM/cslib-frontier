/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.InvariantPolyhedronCertificate
public import CslibFrontier.Languages.Electrical.IncrementalDeltaSigma
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# A chaotic second-order delta-sigma modulator that never overloads

A second-order one-bit modulator repeats short patterns for many constant inputs, which gives tones
in its output. One remedy is an expansion `lam > 1` in the first integrator:

`q n = sign (u n + g * v n)`, `u (n + 1) = lam * u n + f n - q n`, `v (n + 1) = v n + u (n + 1)`.

This is the recursion (2.1) of Bandklayder and Ward, who prove that it stays bounded for a range of
parameters. This file shows what follows from boundedness, for all parameters, and proves
boundedness for one modulator with an exact certificate.

## Main definitions

* `IsRun`: the recursion, from the state zero.
* `modulator`: the instance with expansion `51/50`, slope `1/5` and inputs within `3/5` of the
  reference, as a piecewise affine system.

## Main results

* `abs_mean_sub_mean_le`: the mean of the bits is close to the mean of the input, for every bounded
  run, however irregular its bits are.
* `eq_of_bits_eq`: two bounded runs with the same input and the same bits have the same start value
  of `u`. So starts that differ, however little, are told apart by the bits: the expansion makes
  every difference grow.
* `exists_isRun`: a run exists for every input.
* `abs_state_le`: the states of `modulator` stay within `2.618` and `5.948` for ever, for every
  input within its range, which may change in every clock.
* `abs_mean_sub_mean_le_of_modulator`: so the mean of `N` bits is within `2.74 / N` of the mean of
  the input.

## References

* L. Bandklayder, R. Ward, *Stability for second-order chaotic sigma-delta quantization*,
  arXiv:1111.0607. Only the recursion is taken from there; the certificate and the arguments are
  not.
-/

public section

namespace Cslib.Electrical.ChaoticDeltaSigma

open Finset LinearAlgebra Mathlib.Tactic.Matrix
open IncrementalDeltaSigma (Decides)

/-- A run of the modulator with expansion `lam` and slope `g` for the input `f`, from the state
zero: the states `u`, `v` and the bits `q`. At a tie the bit may have either sign. -/
structure IsRun (lam g : ℝ) (f u v q : ℕ → ℝ) : Prop where
  /-- The first state starts at zero. -/
  u_zero : u 0 = 0
  /-- The second state starts at zero. -/
  v_zero : v 0 = 0
  /-- The bit is the sign of `u + g * v`. -/
  bit : ∀ n, Decides 0 (u n + g * v n) (q n)
  /-- The first state expands by `lam` and adds the input minus the bit. -/
  u_succ : ∀ n, u (n + 1) = lam * u n + f n - q n
  /-- The second state adds up the first one. -/
  v_succ : ∀ n, v (n + 1) = v n + u (n + 1)

variable {lam g : ℝ} {f u v q : ℕ → ℝ}

/-- A run exists for every input sequence. -/
theorem exists_isRun (lam g : ℝ) (f : ℕ → ℝ) : ∃ u v q, IsRun lam g f u v q := by
  let bit (s : ℝ × ℝ) : ℝ := if 0 ≤ s.1 + g * s.2 then 1 else -1
  let s : ℕ → ℝ × ℝ := fun n => Nat.rec (0, 0)
    (fun k s => (lam * s.1 + f k - bit s, s.2 + (lam * s.1 + f k - bit s))) n
  refine ⟨fun n => (s n).1, fun n => (s n).2, fun n => bit (s n), rfl, rfl, fun n => ?_,
    fun _ => rfl, fun _ => rfl⟩
  by_cases h : 0 ≤ (s n).1 + g * (s n).2
  · exact Or.inl ⟨ite_eq_left h, by simpa using h⟩
  · exact Or.inr ⟨ite_eq_right h, (not_le.1 h).le⟩

/-- What the bits do not account for is what is left in the two states. -/
private theorem sum_sub_eq (h : IsRun lam g f u v q) (N : ℕ) :
    ∑ n ∈ range (N + 1), (f n - q n) = u (N + 1) - (lam - 1) * v N := by
  induction N with
  | zero => simp [h.u_succ, h.u_zero, h.v_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, h.u_succ (N + 1), h.v_succ N]
    ring

/-- **Accurate although irregular**: if the states stay within `U` and `V`, the mean of `N` bits
differs from the mean of the input by at most `(U + |lam - 1| * V) / N`. -/
theorem abs_mean_sub_mean_le (h : IsRun lam g f u v q) {U V : ℝ} (hU : ∀ n, |u n| ≤ U)
    (hV : ∀ n, |v n| ≤ V) (N : ℕ) :
    |(∑ n ∈ range N, q n) / N - (∑ n ∈ range N, f n) / N| ≤ (U + |lam - 1| * V) / N := by
  obtain _ | N := N
  · simp
  rw [abs_sub_comm, ← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib, sum_sub_eq h]
  gcongr
  refine (abs_sub _ _).trans (add_le_add (hU _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hV N) (abs_nonneg _)

/-- **Differences grow until the bits show them**: two sequences of the first state with the same
input and the same bits, whose distance stays bounded, are equal at the start. -/
theorem eq_of_bits_eq (hlam : 1 < lam) {u' : ℕ → ℝ} (hu : ∀ n, u (n + 1) = lam * u n + f n - q n)
    (hu' : ∀ n, u' (n + 1) = lam * u' n + f n - q n) {B : ℝ} (hB : ∀ n, |u n - u' n| ≤ B) :
    u 0 = u' 0 := by
  have key (n : ℕ) : u n - u' n = lam ^ n * (u 0 - u' 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hu, hu', pow_succ]
      linear_combination lam * ih
  by_contra hne
  have hpos : 0 < |u 0 - u' 0| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / |u 0 - u' 0|) hlam
  have := hB n
  rw [key, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hlam) n)] at this
  exact absurd ((div_lt_iff₀ hpos).1 hn) (not_lt.2 this)

/-! ### One modulator -/

/-- The modulator with expansion `51/50`, slope `1/5` and inputs within `3/5`, with the state
`(u, v)`. It has one mode for each bit. -/
@[expose] def modulator : PiecewiseAffine where
  modes := [⟨[[51/50, 0], [51/50, 1]], [[1], [1]], [-1, -1], [⟨[-1, -1/5], 0⟩]⟩,
    ⟨[[51/50, 0], [51/50, 1]], [[1], [1]], [1, 1], [⟨[1, 1/5], 0⟩]⟩]
  input := [⟨[1], 3/5⟩, ⟨[-1], 3/5⟩]

/-- The certificate: a polygon with 20 sides that the state never leaves. -/
private def polygon : InvariantPolyhedronCert where
  region := [⟨[499/500, -1], 3719/625⟩,
    ⟨[1, -253/500], 38049/10000⟩,
    ⟨[1, 151/1000], 2263/1000⟩,
    ⟨[1, 91/500], 5649/2500⟩,
    ⟨[1, 229/1000], 23469/10000⟩,
    ⟨[1, 38/125], 3253/1250⟩,
    ⟨[1, 449/1000], 32697/10000⟩,
    ⟨[1, 843/1000], 6763/1250⟩,
    ⟨[31/200, 1], 29781/5000⟩,
    ⟨[-106/125, 1], 29497/5000⟩,
    ⟨[-499/500, 1], 3719/625⟩,
    ⟨[-1, 253/500], 38049/10000⟩,
    ⟨[-1, -151/1000], 2263/1000⟩,
    ⟨[-1, -91/500], 5649/2500⟩,
    ⟨[-1, -229/1000], 23469/10000⟩,
    ⟨[-1, -38/125], 3253/1250⟩,
    ⟨[-1, -449/1000], 32697/10000⟩,
    ⟨[-1, -843/1000], 6763/1250⟩,
    ⟨[-31/200, -1], 29781/5000⟩,
    ⟨[106/125, -1], 29497/5000⟩]
  start := [0, 0]
  input := [0]
  mult := [[[124949/149950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25001/29990, 0,
       1/500],
      [75847/149950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277/299900, 247/500],
      [0, 1313851/32850000, 18626353/16425000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 1151/1000],
      [0, 1291/16425000, 9900673/8212500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       591/500],
      [0, 0, 0, 2903491/2350000, 21211/1175000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1229/1000],
      [0, 0, 0, 3677/293750, 193517/146875, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       163/125],
      [0, 0, 0, 0, 956/234375, 5527129/3750000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1449/1000],
      [0, 0, 0, 0, 0, 52857/7250000, 848508/453125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1843/1000],
      [0, 0, 0, 0, 0, 0, 0, 204620/173867, 68617/8693350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       231/200],
      [0, 0, 0, 0, 0, 0, 0, 8/173867, 21732532/21733375, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       19/125],
      [0, 0, 0, 0, 0, 0, 0, 0, 21251/25075, 3824/25075, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/500],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 277/37500, 9349/18750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 247/500],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20951/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662359/599800, 0,
       1151/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7391/149950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 346819/299900, 0,
       591/500],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5429/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 741061/599800, 0,
       1229/1000],
      [2374/74975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102092/74975, 0,
       163/125],
      [38351/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 963041/599800, 0,
       1449/1000],
      [116757/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1360587/599800,
       0, 1843/1000],
      [38219/59980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21761/11996, 0,
       231/200],
      [60562/74975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14413/14995, 0,
       19/125]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21251/25075, 3824/25075, 0, 0, 1/500],
      [9349/18750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277/37500, 0, 247/500],
      [20951/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 662359/599800,
       1151/1000],
      [7391/149950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 346819/299900,
       591/500],
      [5429/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 741061/599800,
       1229/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2374/74975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102092/74975, 163/125],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38351/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 963041/599800,
       1449/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 116757/299900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1360587/599800,
       1843/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38219/59980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21761/11996, 231/200],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60562/74975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14413/14995, 19/125],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124949/149950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25001/29990, 1/500],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75847/149950, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277/299900, 0,
       247/500],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1313851/32850000, 18626353/16425000, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 1151/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1291/16425000, 9900673/8212500, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 591/500],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2903491/2350000, 21211/1175000, 0, 0, 0, 0, 0, 0,
       0, 1229/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3677/293750, 193517/146875, 0, 0, 0, 0, 0, 0, 0,
       163/125],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 956/234375, 5527129/3750000, 0, 0, 0, 0, 0, 0,
       1449/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52857/7250000, 848508/453125, 0, 0, 0, 0, 0,
       1843/1000],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 204620/173867, 68617/8693350, 0, 0, 0,
       231/200],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8/173867, 21732532/21733375, 0, 0, 0,
       19/125]]]

private theorem polygon_check : polygon.check modulator 2 1 = true := by decide +kernel

/-- The state of a run moves by the modes of `modulator`. -/
private theorem step (h : IsRun (51 / 50) (1 / 5) f u v q) (hf : ∀ n, |f n| ≤ 3 / 5) (n : ℕ) :
    modulator.Step 2 1 ![u n, v n] ![u (n + 1), v (n + 1)] := by
  have hw : ![f n] ∈ polyhedron 1 modulator.input := by
    have := abs_le.1 (hf n)
    simp only [polyhedron, modulator, Set.mem_ofPred_eq, List.forall_mem_cons, dotProduct,
      realOfList, ofList_apply, Fin.sum_univ_one]
    norm_num
    constructor <;> linarith
  rcases h.bit n with ⟨hq, hs⟩ | ⟨hq, hs⟩
  · refine ⟨_, List.mem_cons_self .., ?_, _, hw, ?_⟩
    · simp [polyhedron, dotProduct, realOfList, ofList_apply, Fin.sum_univ_two]
      linarith
    · funext i
      fin_cases i <;> simp [AffineMode.next, Matrix.mulVec, dotProduct, realOfRows, realOfList,
        ofLists_apply, ofList_apply, Fin.sum_univ_two, h.u_succ, h.v_succ, hq] <;> ring
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, _, hw, ?_⟩
    · simp [polyhedron, dotProduct, realOfList, ofList_apply, Fin.sum_univ_two]
      linarith
    · funext i
      fin_cases i <;> simp [AffineMode.next, Matrix.mulVec, dotProduct, realOfRows, realOfList,
        ofLists_apply, ofList_apply, Fin.sum_univ_two, h.u_succ, h.v_succ, hq]
      ring

/-- **The modulator never overloads**: with expansion `51/50` and slope `1/5`, for every input that
stays within `3/5` of the reference, `|u| ≤ 2.618` and `|v| ≤ 5.948` for ever. -/
theorem abs_state_le (h : IsRun (51 / 50) (1 / 5) f u v q) (hf : ∀ n, |f n| ≤ 3 / 5) (n : ℕ) :
    |u n| ≤ 1309 / 500 ∧ |v n| ≤ 1487 / 250 := by
  have h0 : ![u 0, v 0] ∈ polyhedron 2 polygon.region := by
    convert InvariantPolyhedronCert.start_mem polygon_check using 1
    funext i
    fin_cases i <;> simp [h.u_zero, h.v_zero, polygon, realOfList, ofList_apply]
  have key := InvariantPolyhedronCert.mem_of_check polygon_check (x := fun n => ![u n, v n]) h0
    (step h hf) n
  have b (w : List ℚ) (c : HalfSpace) (hc : HalfSpace.follows 2 polygon.region w c = true) :=
    HalfSpace.dotProduct_le_of_follows hc key
  have b1 := b [0, 151/657, 506/657] ⟨[1, 0], 1309/500⟩ (by decide +kernel)
  have b2 := b (List.replicate 11 0 ++ [151/657, 506/657]) ⟨[-1, 0], 1309/500⟩ (by decide +kernel)
  have b3 := b (List.replicate 8 0 ++ [848/1003, 155/1003]) ⟨[0, 1], 1487/250⟩ (by decide +kernel)
  have b4 := b (List.replicate 18 0 ++ [848/1003, 155/1003]) ⟨[0, -1], 1487/250⟩
    (by decide +kernel)
  simp only [dotProduct, realOfList, ofList_apply, Fin.sum_univ_two] at b1 b2 b3 b4
  norm_num at b1 b2 b3 b4
  exact ⟨abs_le.2 ⟨by linarith, b1⟩, abs_le.2 ⟨by linarith, b3⟩⟩

/-- **Accuracy of the modulator**: the mean of `N` bits is within `2.74 / N` of the mean of the
input. -/
theorem abs_mean_sub_mean_le_of_modulator (h : IsRun (51 / 50) (1 / 5) f u v q)
    (hf : ∀ n, |f n| ≤ 3 / 5) (N : ℕ) :
    |(∑ n ∈ range N, q n) / N - (∑ n ∈ range N, f n) / N| ≤ 137 / 50 / N := by
  refine (abs_mean_sub_mean_le h (fun n => (abs_state_le h hf n).1)
    (fun n => (abs_state_le h hf n).2) N).trans ?_
  gcongr
  rw [abs_of_pos] <;> norm_num

end Cslib.Electrical.ChaoticDeltaSigma
