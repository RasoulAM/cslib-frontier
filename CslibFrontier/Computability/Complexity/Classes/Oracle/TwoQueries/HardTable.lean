/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.MCSP.Basic

/-!
# Hard truth tables and pseudorandom generators

[Fortnow2026, Section 2] uses a pseudorandom generator built from a single hard truth table
(Theorem 3, after Impagliazzo and Wigderson, *P = BPP if E requires exponential circuits*,
Kabanets and van Melkebeek, and Umans, *Pseudo-random generators for all hardnesses*):
if `z*` has `N ^ a` bits and no circuit of size `N ^ (a δ)` computes the function with truth
table `z*`, then `σ ↦ F (z*, σ)`, for polynomial-time `F` and seeds of `b log₂ N` bits, fools
circuits of size `N` on `N` inputs.

The generator is not in the library: its construction composes Nisan–Wigderson with hardness
amplification and derandomized direct products at the parameters of Umans, and
`Cslib.Complexity.CircuitSecurePRG` is the conclusion for the amplified function. The statement is
recorded as a hypothesis, as `Cslib.Complexity.TwoQueries.PNPCollapse` records the theorem of
Buhrman and Fortnow, and the Section 6 assembly step
`Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne_of_pnpCollapse_of_winWin` (together with
`Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_pnpCollapse_of_winWin`) takes it as an assumption.

## Main definitions

* `Cslib.Complexity.TwoQueries.HardTable`: a `2 ^ ℓ`-bit string that is not the truth table of
  any circuit of a given size.
* `Cslib.Complexity.TwoQueries.HardTablePRG`: **Theorem 3** of [Fortnow2026], at `δ = 1 / e`.

## Main results

* `Cslib.Complexity.TwoQueries.exists_seed_of_fooling`: a circuit that accepts at least `3/8` of
  the random strings accepts the output of the generator on some seed.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime Finset

/-- **A hard truth table.** The bit string `z` has length `2 ^ ℓ` and is not the truth table, in
the order of `Cslib.MCSP.truthTable`, of any function on `ℓ` inputs with a circuit of size at most
`t`: the circuit complexity `CC (z)` of [Fortnow2026, Section 2] exceeds `t`. -/
def HardTable (ℓ t : ℕ) (z : Str) : Prop :=
  z.length = 2 ^ ℓ ∧
    ∀ f : BooleanFunction ℓ, complexity interpretation (single f) ≤ t →
      List.ofFn (truthTable ℓ f) ≠ z

/-- **Theorem 3** of [Fortnow2026] (after Impagliazzo and Wigderson, Kabanets and van
Melkebeek, and Umans), for `δ = 1 / e`: there are a positive integer `a`, a natural number `b` and
a polynomial-time function `F` such that, for every large power of two `N = 2 ^ k`, if `z*` has
`N ^ a` bits and no circuit of size `t` with `t ^ e ≤ N ^ a` (that is, of size at most
`(N ^ a) ^ δ`) has the truth table `z*`, then `σ ↦ F (z*, σ)`, on seeds of `b log₂ N` bits, has
`N` bits and every circuit `C` of size at most `N` on `N` inputs accepts it with probability within
`1 / N` of its probability on a uniformly random string.

The display in the source has no absolute value in the text copy we read, but Section 6 uses the
lower bound `3/8 - 1/N` on the acceptance of the generator's outputs, which is the other direction;
the two-sided form is the usual one (a negated circuit has one more gate).

This is recorded as a hypothesis and not proved here: the paper derives it from the constructions
of the authors above. -/
def HardTablePRG : Prop :=
  ∀ e : ℕ, 0 < e → ∃ (a b : ℕ) (F : Str × Str → Str), 0 < a ∧
    ComputableInPolyTime F (encProd encBits encBits) encBits ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ z : Str, z.length = 2 ^ (k * a) →
      (∀ t : ℕ, t ^ e ≤ 2 ^ (k * a) → HardTable (k * a) t z) →
      (∀ σ : Str, σ.length = b * k → (F (z, σ)).length = 2 ^ k) ∧
      ∀ C : BooleanFunction (2 ^ k), complexity interpretation (single C) ≤ 2 ^ k →
        |(#{σ : Fin (b * k) → Bool |
            C (fun i => (F (z, List.ofFn σ)).getD i false) = true} : ℝ) / 2 ^ (b * k) -
          (#{y : BitString (2 ^ k) | C y = true} : ℝ) / 2 ^ (2 ^ k)| ≤ 1 / 2 ^ k

/-- **A fooled circuit accepts some seed.** If a circuit that accepts at least `3/8` of the random
strings is fooled up to `1 / 2 ^ k` by the generator, and `8 ≤ 2 ^ k`, then it accepts the output
of the generator on some seed. -/
theorem exists_seed_of_fooling {k m : ℕ} (hk : 8 ≤ 2 ^ k) {G : Str → Str}
    {C : BooleanFunction (2 ^ k)}
    (hfool : |(#{σ : Fin m → Bool | C (fun i => (G (List.ofFn σ)).getD i false) = true} : ℝ) /
        2 ^ m - (#{y : BitString (2 ^ k) | C y = true} : ℝ) / 2 ^ (2 ^ k)| ≤ 1 / 2 ^ k)
    (hacc : 3 * 2 ^ (2 ^ k) ≤ 8 * #{y : BitString (2 ^ k) | C y = true}) :
    ∃ σ : Fin m → Bool, C (fun i => (G (List.ofFn σ)).getD i false) = true := by
  by_contra hno
  push Not at hno
  have h0 : #{σ : Fin m → Bool | C (fun i => (G (List.ofFn σ)).getD i false) = true} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ => by simpa using hno σ)
  rw [h0] at hfool
  have hpos : (0 : ℝ) < 2 ^ (2 ^ k) := by positivity
  have h8 : (8 : ℝ) ≤ 2 ^ k := by exact_mod_cast hk
  have hacc' : (3 / 8 : ℝ) ≤ (#{y : BitString (2 ^ k) | C y = true} : ℝ) / 2 ^ (2 ^ k) := by
    rw [le_div_iff₀ hpos]
    have : (3 : ℝ) * 2 ^ (2 ^ k) ≤ 8 * #{y : BitString (2 ^ k) | C y = true} := by
      exact_mod_cast hacc
    linarith
  have h1 : (1 : ℝ) / 2 ^ k ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
  rw [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hfool
  linarith

section UnitWitnesses

-- Positive witness: `[true, false]` has length `2 ^ 1` and is not the truth table of any `0`-gate
-- circuit on `1` input (every `0`-gate circuit computes a coordinate projection `x i`, whose truth
-- table on `1` input is `[false, true]`).
private example : HardTable 1 0 [true, false] := by
  refine ⟨rfl, fun f hf htab => ?_⟩
  have hproj : ∃ i : Fin 1, f = fun x => x i := by
    by_contra hnone
    push Not at hnone
    have h1 : 1 ≤ complexity interpretation (single f) := one_le_complexity_single hnone
    omega
  obtain ⟨i, rfl⟩ := hproj
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have htab' : List.ofFn (truthTable 1 fun x : BitString 1 => x 0) = [false, true] := by decide
  rw [htab'] at htab
  exact absurd htab (by decide)

-- Negative same-length witness: `[false, true]` has length `2 ^ 1` and is realized by the `0`-gate
-- identity projection `fun x : BitString 1 => x 0`.
private example : ¬ HardTable 1 0 [false, true] := by
  intro h
  exact h.2 (fun x => x 0) (by simp) (by decide)

-- Negative wrong-length boundary witnesses: strings whose length is not `2 ^ ℓ` fail `HardTable`
-- regardless of threshold `t`.
private example (ℓ t : ℕ) : ¬ HardTable 2 100 [false, false] ∧ ¬ HardTable ℓ t [] :=
  ⟨fun h => absurd h.1 (by decide), fun h => Nat.ne_of_gt (Nat.two_pow_pos ℓ) h.1.symm⟩

end UnitWitnesses

end Cslib.Complexity.TwoQueries
