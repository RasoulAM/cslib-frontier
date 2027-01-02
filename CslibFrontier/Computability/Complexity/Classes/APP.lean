/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AWPP
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.AWPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The class APP

APP permits a GapP denominator that depends only on a unary padding length `n`. For each
error polynomial `r`, one pair of GapP functions must give error at most `2^(-r(n))` on every
input and at every `n` at least its encoded length. The numerator may read both the input
and the padding. This is Li's padded definition as presented by Fenner.

## Main definitions

* `APP`: decision problems described by uniformly accurate padded GapP ratios.

## Main results

* `AWPP_subset_APP`: rescale to a common denominator at each padding length and amplify.
* `APP_subset_PP`: test the diagonal ratio against `1/2`.

## References

* [S. Fenner, *PP-Lowness and a Simple Definition of AWPP*][Fenner2003], [June 16, 2003 author
  manuscript](https://www.cse.sc.edu/~fenner/papers/awpp.pdf), Definition 1.3 and Corollary 3.6.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- Li's APP (Fenner's Definition 1.3): for every accuracy polynomial `r`, the ratio of
`f (a, n)` to the positive `d n` is in `[0, 1]`, within `2^(-r(n))` of `1` on members
and of `0` on nonmembers, for all `n ≥ (enc a).length`. The numerator uses the delimited input
word followed by unary padding, and the denominator uses only the unary padding. -/
@[expose] def APP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∀ r : Polynomial ℕ, ∃ f ∈ GapP (encProd enc encUnary), ∃ d ∈ GapP encUnary,
    ∀ a n, (enc a).length ≤ n →
      let F := f (a, n)
      let D := d n
      0 < D ∧ (0 ≤ F ∧ F ≤ D) ∧
        (a ∈ A → (2 : ℤ) ^ r.eval n * (D - F) ≤ D) ∧
        (a ∉ A → (2 : ℤ) ^ r.eval n * F ≤ D)}

/-- Fenner's Corollary 3.6. For `n ≥ (enc a).length`, move the AWPP ratio to the denominator
`2 ^ p.eval n` without changing its value, then amplify with error exponent `r.eval n`. -/
theorem AWPP_subset_APP : AWPP enc ⊆ APP enc := by
  rintro A ⟨g, hg, p, hA⟩ r
  let pad : α × ℕ → ℕ := fun x => p.eval x.2 - p.eval (enc x.1).length
  let G : α × ℕ → ℤ := fun x => g x.1 * (2 : ℤ) ^ pad x
  have hscale : ComputableInPolyTime (fun x => 2 ^ pad x) (encProd enc encUnary) encNat := by
    fun_prop
  have hG : G ∈ GapP (encProd enc encUnary) := by
    simpa only [G, Pi.mul_def, Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat] using
      GapP.mul_mem (GapP.comp_mem hg (.fst enc encUnary))
        (SharpP.natCast_mem_GapP (mem_SharpP_of_polyTime hscale))
  have hbase : (fun n => (2 : ℤ) ^ p.eval n) ∈ GapP encUnary := by
    simpa only [encUnary_apply, List.length_replicate] using
      GapP.two_pow_mem (enc := encUnary) p
  have hF := AWPPAmplification.majorityPolynomial_mem hG
    (GapP.comp_mem hbase (.snd enc encUnary))
    (by fun_prop : ComputableInPolyTime (fun x : α × ℕ => 6 * r.eval x.2)
      (encProd enc encUnary) encUnary)
  let D : ℕ → ℤ := fun n => (2 : ℤ) ^ (12 * r * p).eval n
  have hD : D ∈ GapP encUnary := by
    simpa only [D, encUnary_apply, List.length_replicate] using
      GapP.two_pow_mem (enc := encUnary) (12 * r * p)
  refine ⟨_, hF, D, hD, fun a n hlen => ?_⟩
  let s : ℤ := (2 : ℤ) ^ pad (a, n)
  have hs : 0 ≤ s := by
    dsimp only [s]
    positivity
  have hbase_eq : (2 : ℤ) ^ p.eval n = (2 : ℤ) ^ p.eval (enc a).length * s := by
    dsimp only [s, pad]
    rw [← pow_add, Nat.add_sub_of_le (p.eval_mono hlen)]
  have hG_eq : G (a, n) = g a * s := rfl
  obtain ⟨⟨h0, h1⟩, hy, hn⟩ := hA a
  have hb : 0 ≤ G (a, n) ∧ G (a, n) ≤ (2 : ℤ) ^ p.eval n := by
    rw [hG_eq, hbase_eq]
    exact ⟨mul_nonneg h0 hs, mul_le_mul_of_nonneg_right h1 hs⟩
  obtain ⟨h01, hy', hn'⟩ :=
    AWPPAmplification.majorityPolynomial_bounds (e := r.eval n) hb.1 hb.2
  have hD_eq : D n = (2 : ℤ) ^ (2 * (6 * r.eval n) * p.eval n) := by
    dsimp only [D]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    ring
  dsimp only [Function.comp_apply]
  rw [hD_eq]
  refine ⟨by positivity, h01, fun ha => hy' ?_, fun ha => hn' ?_⟩
  · simpa only [hbase_eq, hG_eq, mul_assoc] using mul_le_mul_of_nonneg_right (hy ha) hs
  · simpa only [hbase_eq, hG_eq, mul_assoc] using mul_le_mul_of_nonneg_right (hn ha) hs

/-- APP ratios at `n = (enc a).length` with error at most `1/4` decide by strict majority.
This is a direct containment, not the stronger PP-lowness result Fenner credits to Li. -/
theorem APP_subset_PP : APP enc ⊆ PP enc := by
  intro A hA
  obtain ⟨f, hf, d, hd, h⟩ := hA 2
  have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary := by fun_prop
  have hdiag : ComputableInPolyTime (fun a => (a, (enc a).length)) enc
      (encProd enc encUnary) := ComputableInPolyTime.id'.prod hlen
  have hf' := GapP.comp_mem hf hdiag
  refine mem_PP_iff_exists_GapP.mpr
    ⟨_, GapP.sub_mem' (GapP.add_mem hf' hf') (GapP.comp_mem hd hlen), fun a => ?_⟩
  obtain ⟨hpos, _, hy, hn⟩ := h a (enc a).length le_rfl
  norm_num [Polynomial.eval_ofNat] at hy hn
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
  by_cases ha : a ∈ A
  · exact iff_of_true ha (by linarith only [hpos, hy ha])
  · exact iff_of_false ha (by linarith only [hpos, hn ha])

end Cslib.Complexity
