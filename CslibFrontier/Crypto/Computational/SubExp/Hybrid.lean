/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Game.Hybrid

/-!
# Finite and exponential hybrid arguments for circuit indistinguishability

Provides concrete multi-step hybrid inequalities for `Cslib.Crypto.CircuitIndistinguishableAt`,
reusing `Cslib.Crypto.Game.advantage_hybrid_le_sum` and `Cslib.Crypto.Game.advantage_hybrid_le`
with explicit circuit-size overhead tracking across deterministic and randomized reduction wrappers
and `2 ^ n`-step hybrids indexed by `ℕ` or `BitString n`.

## Main results

* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid_sum`: finite-sequence hybrid bound summing
  per-hop errors.
* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid`: uniform per-hop finite-sequence hybrid bound.
* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid_pow_two`: `2 ^ n`-step hybrid triangle
  inequality with explicit `((2 : ℝ≥0) ^ n) * ε` loss.
* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid_of_reduction`: finite hybrid argument with
  per-hop deterministic reduction circuits of size at most `redSize`.
* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid_of_bind_reduction`: finite hybrid argument with
  per-hop randomized auxiliary samples and reduction circuits of size at most `redSize`.
* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid_pow_two_of_bind_reduction`: `2 ^ n`-step hybrid
  combining randomized auxiliary sampling and reduction circuits of size at most `redSize`.
* `Cslib.Crypto.CircuitIndistinguishableAt.hybrid_bitString`: `2 ^ n`-step hybrid whose adjacent
  hops are indexed over `x : BitString n` via `Cslib.BitString.equivFin`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 3.2.
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean
open scoped NNReal

namespace CircuitIndistinguishableAt

private theorem support_end_of_steps {w sizeBound : ℕ} (H : ℕ → PMF (List Bool)) (hops : ℕ)
    (err : ℕ → ℝ≥0) (hH0 : ∀ bs ∈ (H 0).support, bs.length ≤ w)
    (hstep : ∀ i < hops, CircuitIndistinguishableAt w sizeBound (err i) (H i) (H (i + 1))) :
    ∀ bs ∈ (H hops).support, bs.length ≤ w := by
  cases hops with
  | zero => exact hH0
  | succ k =>
    obtain ⟨-, hEnd, -⟩ := hstep k (Nat.lt_succ_self k)
    exact hEnd

/-- Finite-sequence hybrid triangle inequality summing per-hop error bounds
(reusing `Cslib.Crypto.Game.advantage_hybrid_le_sum`). -/
theorem hybrid_sum {w sizeBound : ℕ} (H : ℕ → PMF (List Bool)) (hops : ℕ) (err : ℕ → ℝ≥0)
    (hH0 : ∀ bs ∈ (H 0).support, bs.length ≤ w)
    (hstep : ∀ i < hops, CircuitIndistinguishableAt w sizeBound (err i) (H i) (H (i + 1))) :
    CircuitIndistinguishableAt w sizeBound (∑ i ∈ Finset.range hops, err i) (H 0) (H hops) := by
  refine ⟨hH0, support_end_of_steps H hops err hH0 hstep, fun D hD => ?_⟩
  refine (Game.advantage_hybrid_le_sum
    (fun i => (H i).map fun bs => D.eval interpretation (toFixedBitString w bs) 0) hops).trans ?_
  exact Finset.sum_le_sum fun i hi => by
    obtain ⟨-, -, hsec⟩ := hstep i (Finset.mem_range.mp hi)
    exact hsec D hD

/-- Uniform per-hop finite-sequence hybrid triangle inequality
(reusing `Cslib.Crypto.Game.advantage_hybrid_le`). -/
theorem hybrid {w sizeBound : ℕ} (H : ℕ → PMF (List Bool)) (hops : ℕ) (ε : ℝ≥0)
    (hH0 : ∀ bs ∈ (H 0).support, bs.length ≤ w)
    (hstep : ∀ i < hops, CircuitIndistinguishableAt w sizeBound ε (H i) (H (i + 1))) :
    CircuitIndistinguishableAt w sizeBound (hops * ε) (H 0) (H hops) := by
  refine ⟨hH0, support_end_of_steps H hops (fun _ => ε) hH0 hstep, fun D hD => ?_⟩
  exact Game.advantage_hybrid_le
    (fun i => (H i).map fun bs => D.eval interpretation (toFixedBitString w bs) 0) hops ε
    fun i hi => by
      obtain ⟨-, -, hsec⟩ := hstep i hi
      exact hsec D hD

/-- Exponential `2 ^ n`-step hybrid triangle inequality for `CircuitIndistinguishableAt`. -/
theorem hybrid_pow_two {w sizeBound : ℕ} (H : ℕ → PMF (List Bool)) (n : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i < 2 ^ n, CircuitIndistinguishableAt w sizeBound ε (H i) (H (i + 1))) :
    CircuitIndistinguishableAt w sizeBound (((2 : ℝ≥0) ^ n) * ε) (H 0) (H (2 ^ n)) := by
  obtain ⟨hH0, -, -⟩ := hstep 0 (Nat.pow_pos (by omega))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hybrid H (2 ^ n) ε hH0 hstep

/-- Finite hybrid argument with explicit per-hop deterministic reduction circuits: if each hop
`i < hops` maps an inner pair `(A i, B i)` of width `wA i` through a function `f i` (whose outputs
on both supports have length at most `w`) realized on framed inputs by a circuit `R i` of size at
most `redSize`, then inner security at circuit size `sizeBound + redSize` yields outer security at
size `sizeBound` with loss `hops * ε`. -/
theorem hybrid_of_reduction {w sizeBound redSize : ℕ} {ε : ℝ≥0}
    (H : ℕ → PMF (List Bool)) (hops : ℕ) (wA : ℕ → ℕ) (A B : ℕ → PMF (List Bool))
    (f : ℕ → List Bool → List Bool)
    (hH0 : ∀ bs ∈ (H 0).support, bs.length ≤ w)
    (hH : ∀ i < hops, H i = (A i).map (f i) ∧ H (i + 1) = (B i).map (f i))
    (hf : ∀ i < hops,
      (∀ bs ∈ (A i).support, (f i bs).length ≤ w) ∧
      (∀ bs ∈ (B i).support, (f i bs).length ≤ w))
    (hR : ∀ i < hops, ∃ R : Circuit signature (2 * wA i + 1) (2 * w + 1),
      R.size ≤ redSize ∧
      (∀ bs ∈ (A i).support,
        R.eval interpretation (toFixedBitString (wA i) bs) = toFixedBitString w (f i bs)) ∧
      (∀ bs ∈ (B i).support,
        R.eval interpretation (toFixedBitString (wA i) bs) = toFixedBitString w (f i bs)))
    (hinner : ∀ i < hops, CircuitIndistinguishableAt (wA i) (sizeBound + redSize) ε (A i) (B i)) :
    CircuitIndistinguishableAt w sizeBound (hops * ε) (H 0) (H hops) := by
  refine hybrid H hops ε hH0 fun i hi => ?_
  obtain ⟨hHi, hHi1⟩ := hH i hi
  obtain ⟨hfA, hfB⟩ := hf i hi
  obtain ⟨R, hRsize, hRA, hRB⟩ := hR i hi
  rw [hHi, hHi1]
  exact map_circuit R hRsize hfA hfB hRA hRB (hinner i hi)

/-- Finite hybrid argument with randomized auxiliary sampling and per-hop reduction circuits: at
each hop `i < hops`, an auxiliary sample `a ← μ i` parameterizes the inner distributions
`(A i a, B i a)`, output-width-bounded map `f i a`, and reduction circuit `R` of size at most
`redSize`. -/
theorem hybrid_of_bind_reduction {α : Type*} {w sizeBound redSize : ℕ} {ε : ℝ≥0}
    (H : ℕ → PMF (List Bool)) (hops : ℕ) (wA : ℕ → ℕ)
    (μ : ℕ → PMF α) (A B : ℕ → α → PMF (List Bool))
    (f : ℕ → α → List Bool → List Bool)
    (hH0 : ∀ bs ∈ (H 0).support, bs.length ≤ w)
    (hH : ∀ i < hops,
      H i = (μ i).bind (fun a => (A i a).map (f i a)) ∧
      H (i + 1) = (μ i).bind (fun a => (B i a).map (f i a)))
    (hf : ∀ i < hops, ∀ a ∈ (μ i).support,
      (∀ bs ∈ (A i a).support, (f i a bs).length ≤ w) ∧
      (∀ bs ∈ (B i a).support, (f i a bs).length ≤ w))
    (hR : ∀ i < hops, ∀ a ∈ (μ i).support,
      ∃ R : Circuit signature (2 * wA i + 1) (2 * w + 1),
        R.size ≤ redSize ∧
        (∀ bs ∈ (A i a).support,
          R.eval interpretation (toFixedBitString (wA i) bs) = toFixedBitString w (f i a bs)) ∧
        (∀ bs ∈ (B i a).support,
          R.eval interpretation (toFixedBitString (wA i) bs) = toFixedBitString w (f i a bs)))
    (hinner : ∀ i < hops, ∀ a ∈ (μ i).support,
      CircuitIndistinguishableAt (wA i) (sizeBound + redSize) ε (A i a) (B i a)) :
    CircuitIndistinguishableAt w sizeBound (hops * ε) (H 0) (H hops) := by
  refine hybrid H hops ε hH0 fun i hi => ?_
  obtain ⟨hHi, hHi1⟩ := hH i hi
  rw [hHi, hHi1]
  refine bind_of_support (μ i) _ _ fun a ha => ?_
  obtain ⟨hfA, hfB⟩ := hf i hi a ha
  obtain ⟨R, hRsize, hRA, hRB⟩ := hR i hi a ha
  exact map_circuit R hRsize hfA hfB hRA hRB (hinner i hi a ha)

/-- `2 ^ n`-step hybrid with randomized auxiliary sampling and per-hop reduction circuits of size
at most `redSize`, yielding explicit error `((2 : ℝ≥0) ^ n) * ε`. -/
theorem hybrid_pow_two_of_bind_reduction {α : Type*} {w sizeBound redSize : ℕ} {ε : ℝ≥0}
    (H : ℕ → PMF (List Bool)) (n : ℕ) (wA : ℕ → ℕ)
    (μ : ℕ → PMF α) (A B : ℕ → α → PMF (List Bool))
    (f : ℕ → α → List Bool → List Bool)
    (hH : ∀ i < 2 ^ n,
      H i = (μ i).bind (fun a => (A i a).map (f i a)) ∧
      H (i + 1) = (μ i).bind (fun a => (B i a).map (f i a)))
    (hf : ∀ i < 2 ^ n, ∀ a ∈ (μ i).support,
      (∀ bs ∈ (A i a).support, (f i a bs).length ≤ w) ∧
      (∀ bs ∈ (B i a).support, (f i a bs).length ≤ w))
    (hR : ∀ i < 2 ^ n, ∀ a ∈ (μ i).support,
      ∃ R : Circuit signature (2 * wA i + 1) (2 * w + 1),
        R.size ≤ redSize ∧
        (∀ bs ∈ (A i a).support,
          R.eval interpretation (toFixedBitString (wA i) bs) = toFixedBitString w (f i a bs)) ∧
        (∀ bs ∈ (B i a).support,
          R.eval interpretation (toFixedBitString (wA i) bs) = toFixedBitString w (f i a bs)))
    (hinner : ∀ i < 2 ^ n, ∀ a ∈ (μ i).support,
      CircuitIndistinguishableAt (wA i) (sizeBound + redSize) ε (A i a) (B i a)) :
    CircuitIndistinguishableAt w sizeBound (((2 : ℝ≥0) ^ n) * ε) (H 0) (H (2 ^ n)) := by
  have hH0 : ∀ bs ∈ (H 0).support, bs.length ≤ w := by
    have h0 : 0 < 2 ^ n := Nat.pow_pos (by omega)
    obtain ⟨hEq, -⟩ := hH 0 h0
    intro bs hbs
    rw [hEq] at hbs
    obtain ⟨a, ha, hba⟩ := (PMF.mem_support_bind_iff _ _ _).mp hbs
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hba
    obtain ⟨hfA, -⟩ := hf 0 h0 a ha
    exact hfA x hx
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    hybrid_of_bind_reduction H (2 ^ n) wA μ A B f hH0 hH hf hR hinner

/-- `2 ^ n`-step hybrid whose adjacent hops are verified per input `x : BitString n` (via the
standard numbering `BitString.equivFin n`). -/
theorem hybrid_bitString {w sizeBound : ℕ} (H : ℕ → PMF (List Bool)) (n : ℕ) (ε : ℝ≥0)
    (hstep : ∀ x : BitString n,
      CircuitIndistinguishableAt w sizeBound ε
        (H (BitString.equivFin n x).val) (H ((BitString.equivFin n x).val + 1))) :
    CircuitIndistinguishableAt w sizeBound (((2 : ℝ≥0) ^ n) * ε) (H 0) (H (2 ^ n)) := by
  refine hybrid_pow_two H n ε fun i hi => ?_
  have h := hstep ((BitString.equivFin n).symm ⟨i, hi⟩)
  simpa only [Equiv.apply_symm_apply] using h

end CircuitIndistinguishableAt

end Cslib.Crypto
