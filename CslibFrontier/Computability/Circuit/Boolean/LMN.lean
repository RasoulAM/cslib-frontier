/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Linial–Mansour–Nisan theorem

A function computed by a small circuit of constant depth with unbounded fan-in has almost all of
its Fourier weight on small sets of coordinates [LinialMansourNisan1993],
[O'Donnell, Section 4.5][ODonnell2014]: for a circuit of depth `d` with `g` gates, `s ≥ 2` and
`n ≥ 1`, the weight on the sets of at least `k` coordinates is at most `2 g / 2 ^ s` once
`max 8 (2 s) n ≤ k ⌊n / (16 s + 1) ^ d⌋` (`Unbounded.sum_fourierCoeff_sq_le_of_computes`). For
fixed `d` it is `g 2 ^ (-Ω(k ^ (1 / (d + 1))))`: the exponent is weaker than the `k ^ (1 / d)` of
Linial, Mansour and Nisan, since depth counts every gate on a path, negations included, and each
stage leaves a `1 / (16 s + 1)` fraction of the free bits (as in
`Unbounded.two_pow_le_size_of_computes_parity`).

The proof draws a random set `J` of `ℓ = ⌊n / (16 s + 1) ^ d⌋` coordinates and fixes the others
to a random word `z`, a random restriction (partial assignment)
(`PartialAssignment.sum_card_filter_outside`). A set `U` of at least `k` coordinates meets `J` in at
least `s` of them for at least half of the `J` (`Cslib.two_mul_card_filter_card_inter_lt_le`), so
the weight on such `U` is at most twice the expected weight of the restriction on sets of at least
`s` coordinates (`BitString.expect_sum_fourierCoeff_piecewise_sq`). That is zero when the
restriction has a decision tree of depth below `s` (`DecisionTree.fourierCoeff_eq_zero_of_depth_lt`)
and at most one otherwise (Parseval), and the restriction is deep with probability at most
`g / 2 ^ s` (`Unbounded.two_pow_mul_card_filter_exists_not_shallow_le`).

## Main results

* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_not_shallow`: general LMN Fourier
  tail from a switching-fraction bound on random restrictions leaving `⌊n / q⌋` free bits.
* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes`: the
  Linial–Mansour–Nisan theorem.
* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_of_computes_of_depth_le`: the bound
  above the explicit degree `2 max 8 (2 s) (16 s + 1) ^ d - 1`, for every number of inputs.

## References

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {n : ℕ}

namespace Unbounded

open BitString
open scoped BigOperators

/-- For a fixed set `J` of free coordinates, the weight of a `±1`-valued function on the sets
meeting `J` in at least `s` coordinates is at most the fraction of the words `z` that leave `f`
deep when fixing the coordinates outside `J` to `z`. -/
private theorem sum_fourierCoeff_sq_le_card (f : BooleanFunction n) (J : Finset (Fin n)) (s : ℕ) :
    ∑ U with s ≤ #(U ∩ J), fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
      ((univ.filter fun z : BitString n =>
        ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ) / 2 ^ n := by
  rw [← expect_sum_fourierCoeff_piecewise_sq (fun x => signVal (f x)) J s]
  calc 𝔼 z, ∑ S with s ≤ #S, fourierCoeff (fun x => signVal (f (J.piecewise x z))) S ^ 2
      ≤ 𝔼 z : BitString n, (if Shallow s (PartialAssignment.outside J z) f then 0 else 1 : ℝ) :=
        expect_le_expect fun z _ => by
          simpa only [Shallow, PartialAssignment.fill_outside] using
            DecisionTree.sum_fourierCoeff_sq_le_complexity_indicator
              (fun x => f (J.piecewise x z)) s
    _ = _ := by
        rw [expect_eq_sum_div_card, natCast_card_filter]
        simp [ite_not]

/-- Hypergeometric subsampling lower bound: at least half of all `ℓ`-subsets `J` meet every
`U` of size at least `k` in at least `s` coordinates when `max 8 (2 * s) * n ≤ k * ℓ`. -/
private theorem sum_fourierCoeff_sq_inter_ge {ℓ k s : ℕ} (a : Finset (Fin n) → ℝ)
    (ha : ∀ U, 0 ≤ a U) (hn0 : 0 < n) (hk : max 8 (2 * s) * n ≤ k * ℓ) :
    (n.choose ℓ : ℝ) / 2 * ∑ U with k ≤ #U, a U ≤
      ∑ J ∈ (univ : Finset (Fin n)).powersetCard ℓ, ∑ U with s ≤ #(U ∩ J), a U := by
  set P := (univ : Finset (Fin n)).powersetCard ℓ
  set N := n.choose ℓ
  have hswap : ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U =
      ∑ U, a U * (P.filter fun J => s ≤ #(U ∩ J)).card := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun U _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap, mul_sum, sum_filter]
  refine sum_le_sum fun U _ => ?_
  split_ifs with hU
  · have hcount : 2 * (P.filter fun J => #(U ∩ J) < s).card ≤ N := by
      simpa [P, N] using two_mul_card_filter_card_inter_lt_le (s := univ) (U := U) (ℓ := ℓ)
        (m := s) (subset_univ U) (by simpa using hn0)
        (by simpa using ((Nat.mul_le_mul_right n (le_max_left 8 (2 * s))).trans hk).trans
              (Nat.mul_le_mul_right ℓ hU))
        (by simpa using ((Nat.mul_le_mul_right n (le_max_right 8 (2 * s))).trans hk).trans
              (Nat.mul_le_mul_right ℓ hU))
    have hsplit := card_filter_add_card_filter_not (s := P) (fun J => s ≤ #(U ∩ J))
    have hPcard : P.card = N := by simp [P, N]
    rw [filter_congr fun _ _ => not_le, hPcard] at hsplit
    have h2N : (N : ℝ) ≤ 2 * (P.filter fun J => s ≤ #(U ∩ J)).card := by
      have hnat : N ≤ 2 * (P.filter fun J => s ≤ #(U ∩ J)).card := by omega
      exact_mod_cast hnat
    have hhalf : (N : ℝ) / 2 ≤ (P.filter fun J => s ≤ #(U ∩ J)).card :=
      (div_le_iff₀ two_pos).mpr (by simpa only [mul_comm] using h2N)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hhalf (ha U)
  · exact mul_nonneg (ha U) (Nat.cast_nonneg _)

/-- Core LMN subsampling cancellation: converts a switching-fraction bound on restrictions leaving
`ℓ` free bits into a Fourier tail bound above degree `k`. -/
private theorem sum_fourierCoeff_sq_le_of_not_shallow_aux {f : BooleanFunction n} {s k ℓ G : ℕ}
    (hn0 : 0 < n) (hℓn : ℓ ≤ n) (hk : max 8 (2 * s) * n ≤ k * ℓ)
    (hbad : 2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} ≤
      G * #(PartialAssignment.withFree (Fin n) ℓ)) :
    ∑ U with k ≤ #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤ 2 * G / 2 ^ s := by
  set P := (univ : Finset (Fin n)).powersetCard ℓ
  set N := n.choose ℓ
  set a : Finset (Fin n) → ℝ := fun U => fourierCoeff (fun x => signVal (f x)) U ^ 2
  set bad := (PartialAssignment.withFree (Fin n) ℓ).filter fun ρ => ¬ Shallow s ρ f
  have hupper : ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U ≤ (2 ^ ℓ * bad.card : ℝ) / 2 ^ n :=
    calc ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U
        ≤ ∑ J ∈ P, ((univ.filter fun z : BitString n =>
            ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ) / 2 ^ n :=
          sum_le_sum fun J _ => sum_fourierCoeff_sq_le_card f J s
      _ = (2 ^ ℓ * bad.card : ℝ) / 2 ^ n := by
          rw [← sum_div]
          congr 1
          exact_mod_cast PartialAssignment.sum_card_filter_outside (fun ρ => ¬ Shallow s ρ f) ℓ
  have hW : (N : ℝ) / 2 * (∑ U with k ≤ #U, a U) * 2 ^ n ≤ 2 ^ ℓ * bad.card :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
      ((sum_fourierCoeff_sq_inter_ge a (fun _ => sq_nonneg _) hn0 hk).trans hupper)
  have hbadR : (2 ^ s : ℝ) * bad.card ≤ G * (N * 2 ^ (n - ℓ)) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin] at hbad
    exact_mod_cast hbad
  have h2n : (2 : ℝ) ^ ℓ * 2 ^ (n - ℓ) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hℓn]
  have h4 : (N : ℝ) / 2 * (∑ U with k ≤ #U, a U) * 2 ^ s * 2 ^ n ≤ G * N * 2 ^ n :=
    calc (N : ℝ) / 2 * (∑ U with k ≤ #U, a U) * 2 ^ s * 2 ^ n
        = (N / 2 * (∑ U with k ≤ #U, a U) * 2 ^ n) * 2 ^ s := by ring
      _ ≤ 2 ^ ℓ * bad.card * 2 ^ s := by gcongr
      _ = 2 ^ ℓ * (2 ^ s * bad.card) := by ring
      _ ≤ 2 ^ ℓ * (G * (N * 2 ^ (n - ℓ))) := by gcongr
      _ = G * N * (2 ^ ℓ * 2 ^ (n - ℓ)) := by ring
      _ = G * N * 2 ^ n := by rw [h2n]
  have hcancel : (N : ℝ) / 2 * (∑ U with k ≤ #U, a U) * 2 ^ s ≤ G * N :=
    le_of_mul_le_mul_right h4 (pow_pos two_pos n)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.choose_pos hℓn)
  have hhalf : (N : ℝ) * ((∑ U with k ≤ #U, a U) * 2 ^ s) ≤ (N : ℝ) * (2 * G) := by linarith
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ s)).mpr (le_of_mul_le_mul_left hhalf hNR)

/-- **LMN Fourier tail from a switching bound.** If a random restriction leaving `⌊n / q⌋` free
coordinates leaves `f` not `s`-shallow with probability at most `G / 2 ^ s` whenever `s ≤ ⌊n / q⌋`,
then the Fourier weight of `signVal ∘ f` on sets of more than `t` coordinates is at most
`2 * G / 2 ^ s` whenever `2 * max 8 (2 * s) * q ≤ t + 1`. -/
theorem sum_fourierCoeff_sq_le_of_not_shallow {f : BooleanFunction n} {s q t G : ℕ}
    (hq : 0 < q) (ht : 2 * max 8 (2 * s) * q ≤ t + 1)
    (hbad : s ≤ n / q →
      2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) (n / q) | ¬ Shallow s ρ f} ≤
        G * #(PartialAssignment.withFree (Fin n) (n / q))) :
    ∑ U with t < #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤ 2 * G / 2 ^ s := by
  set M := max 8 (2 * s)
  rcases Nat.lt_or_ge n (t + 1) with hnt | htn
  · rw [sum_eq_zero fun U hU => absurd ((mem_filter.1 hU).2.trans_le (card_le_univ U))
      (by simpa using hnt)]
    positivity
  · have hM8 : 8 ≤ M := le_max_left 8 (2 * s)
    have hqn : q ≤ n := by nlinarith
    have hn0 : 0 < n := hq.trans_le hqn
    set ℓ := n / q
    have hℓ1 : 1 ≤ ℓ := Nat.div_pos hqn hq
    have hk : M * n ≤ (t + 1) * ℓ :=
      calc M * n ≤ M * (q * (ℓ + 1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n hq).le
        _ ≤ M * (q * (2 * ℓ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * M * q * ℓ := by ring
        _ ≤ (t + 1) * ℓ := Nat.mul_le_mul_right _ ht
    have hsℓ : s ≤ ℓ := by
      have h2sn : 2 * s * n ≤ ℓ * n :=
        (Nat.mul_le_mul_right n (le_max_right 8 (2 * s))).trans
          (hk.trans ((Nat.mul_le_mul_right ℓ htn).trans_eq (mul_comm n ℓ)))
      have h2sℓ : 2 * s ≤ ℓ := Nat.le_of_mul_le_mul_right h2sn hn0
      omega
    simpa only [Nat.add_one_le_iff] using
      sum_fourierCoeff_sq_le_of_not_shallow_aux hn0 (Nat.div_le_self n q) hk (hbad hsℓ)

/-- Multi-stage switching bound specialized to the output of a circuit computing `f`. -/
private theorem two_pow_mul_card_filter_not_shallow_le_of_computes {f : BooleanFunction n}
    {C : Circuit signature n 1} (hC : C.Computes interpretation (single f)) {s : ℕ} (hs : 2 ≤ s)
    (hn : s * (16 * s + 1) ^ C.depth ≤ n) :
    2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin n) (n / (16 * s + 1) ^ C.depth) |
        ¬ Shallow s ρ f} ≤
      C.size * #(PartialAssignment.withFree (Fin n) (n / (16 * s + 1) ^ C.depth)) := by
  have h := two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hn C.depth le_rfl
  refine (Nat.mul_le_mul_left _ (card_le_card fun ρ hρ => ?_)).trans
    (h.trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))))
  obtain ⟨hρW, hdeep⟩ := mem_filter.1 hρ
  refine mem_filter.2 ⟨hρW, ?_⟩
  have hf : f = fun x => (C.eval interpretation x) 0 :=
    funext fun x => (congrFun (hC x) 0).symm
  rw [hf] at hdeep
  by_contra! hall
  exact hdeep (shallow_output hs hall)

/-- **The Linial–Mansour–Nisan theorem.** Let `f` be computed by a circuit of negations and
unbounded fan-in conjunctions and disjunctions of depth `d` with `g` gates, let `s ≥ 2` and
`n ≥ 1`, and let `ℓ = ⌊n / (16 s + 1) ^ d⌋`. Then the Fourier weight of `f`, read as `±1`, on the
sets of at least `k` coordinates is at most `2 g / 2 ^ s`, whenever `max 8 (2 s) n ≤ k ℓ`. -/
theorem sum_fourierCoeff_sq_le_of_computes {f : BooleanFunction n} {C : Circuit signature n 1}
    (hC : C.Computes interpretation (single f)) {s : ℕ} (hs : 2 ≤ s) (hn0 : 0 < n) {k : ℕ}
    (hk : max 8 (2 * s) * n ≤ k * (n / (16 * s + 1) ^ C.depth)) :
    ∑ U with k ≤ #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤ 2 * C.size / 2 ^ s := by
  rcases Nat.lt_or_ge n k with hkn | hkn
  · rw [sum_eq_zero fun U hU => absurd ((mem_filter.1 hU).2.trans (card_le_univ U))
      (by simpa using hkn)]
    positivity
  · set ℓ := n / (16 * s + 1) ^ C.depth
    have hsℓ : s ≤ ℓ := by
      have := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_right n (le_max_right 8 (2 * s))).trans
        (hk.trans ((Nat.mul_le_mul_right ℓ hkn).trans_eq (mul_comm n ℓ)))) hn0
      omega
    have hn : s * (16 * s + 1) ^ C.depth ≤ n :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).1 hsℓ
    exact sum_fourierCoeff_sq_le_of_not_shallow_aux hn0 (Nat.div_le_self _ _) hk
      (two_pow_mul_card_filter_not_shallow_le_of_computes hC hs hn)

/-- **The Linial–Mansour–Nisan theorem above an explicit degree.** Let `f` be computed by a
circuit of negations and unbounded fan-in conjunctions and disjunctions of depth at most `d`, and
let `s ≥ 2`. Then the Fourier weight of `f`, read as signs, on the sets of more than `t`
coordinates is at most `2 g / 2 ^ s`, where `g` is the number of gates, whenever
`2 max 8 (2 s) (16 s + 1) ^ d ≤ t + 1`. -/
theorem sum_fourierCoeff_sq_le_of_computes_of_depth_le {f : BooleanFunction n}
    {C : Circuit signature n 1} (hC : C.Computes interpretation (single f)) {s d t : ℕ}
    (hs : 2 ≤ s) (hd : C.depth ≤ d) (ht : 2 * max 8 (2 * s) * (16 * s + 1) ^ d ≤ t + 1) :
    ∑ U with t < #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤ 2 * C.size / 2 ^ s := by
  have hq : 0 < (16 * s + 1) ^ C.depth := by positivity
  have hMq : 2 * max 8 (2 * s) * (16 * s + 1) ^ C.depth ≤ t + 1 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)).trans ht
  exact sum_fourierCoeff_sq_le_of_not_shallow hq hMq fun hsℓ =>
    two_pow_mul_card_filter_not_shallow_le_of_computes hC hs ((Nat.le_div_iff_mul_le hq).1 hsℓ)

end Unbounded

end Cslib.Circuits.Boolean
