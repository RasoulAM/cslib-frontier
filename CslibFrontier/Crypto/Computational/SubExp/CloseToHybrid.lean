/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# Statistical closeness and polynomial-time hybrid bridges for sub-exponential circuit security

Provides generic domain-independent combinators lifting statistical (`CloseTo`) bounds and
polynomial-time multi-step hybrid reductions into `Cslib.Crypto.CircuitIndistinguishableAt` and
`Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`.

## Main results

* `Cslib.Crypto.SubExp.circuitIndistinguishableAt_of_closeTo`: any two bounded-length word
  distributions within statistical distance `ε` are `CircuitIndistinguishableAt w sizeBound ε`
  for every circuit size bound.
* `Cslib.Crypto.SubExp.subExp_of_polyHybrid`: lifts a polynomial-length hybrid argument whose
  adjacent hops reduce via a randomized auxiliary sample and a deterministic `ComputableInPolyTime`
  word transform into `SubExpCircuitIndistinguishableWithExp (d + 1)`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 3.2.
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
-/

public section

namespace Cslib.Crypto.SubExp

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding
open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped NNReal

/-- Any two distributions within statistical (`CloseTo`) distance `ε` and supported on words of
length at most `w` are `CircuitIndistinguishableAt w sizeBound ε` for every circuit size bound. -/
theorem circuitIndistinguishableAt_of_closeTo {w sizeBound : ℕ} {ε : ℝ≥0}
    {X Y : PMF (List Bool)}
    (hX : ∀ bs ∈ X.support, bs.length ≤ w)
    (hY : ∀ bs ∈ Y.support, bs.length ≤ w)
    (hclose : CloseTo X Y ε) :
    CircuitIndistinguishableAt w sizeBound ε X Y :=
  ⟨hX, hY, fun _ _ => Game.advantage_map_le_of_closeTo hclose _⟩

private theorem exists_framed_circuit_of_computableInPolyTime_aux
    {α : Type*} {encAux : α ↪ List Bool} {F : α × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encAux encBits) encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (aux : α) (wIn wOut : ℕ),
        ∃ R : Circuit signature (2 * wIn + 1) (2 * wOut + 1),
          R.size ≤ p ((encAux aux).length + (2 * wIn + 1) + (2 * wOut + 1)) ∧
          ∀ bs : List Bool, bs.length ≤ wIn →
            R.eval interpretation (toFixedBitString wIn bs) =
              toFixedBitString wOut (F (aux, bs)) := by
  have hFframed : ComputableInPolyTime
      (fun p : α × List Bool => delimit (F (p.1, undelimit p.2)))
      (encProd encAux encBits) encBits :=
    ComputableInPolyTime.delimit.comp
      (hF.comp ((ComputableInPolyTime.fst encAux encBits).prod
        (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encAux encBits))))
  obtain ⟨p, hpPoly, hpMono, hp⟩ := exists_multiOutput_circuit_of_computableInPolyTime_aux hFframed
  refine ⟨p, hpPoly, hpMono, fun aux wIn wOut => ?_⟩
  obtain ⟨R, hRsize, hReval⟩ := hp aux (2 * wIn + 1) (2 * wOut + 1)
  refine ⟨R, hRsize, fun bs hbs => ?_⟩
  rw [hReval (toFixedBitString wIn bs), undelimit_ofFn_toFixedBitString hbs]
  rfl

/-- Polynomial-time hybrid lifting for sub-exponential circuit indistinguishability:
if a polynomial-length hybrid `H κ 0, ..., H κ (hops κ)` reduces each hop `j < hops κ` via a
randomized auxiliary sample `a ← μ κ j` (of polynomially bounded encoding length) and a single
deterministic `ComputableInPolyTime` transform `F (a, ·)` to an inner pair `(A κ, B κ)` satisfying
`SubExpCircuitIndistinguishableWithExp d wIn A B`, then `(H κ 0, H κ (hops κ))` satisfies
`SubExpCircuitIndistinguishableWithExp (d + 1) wOut`. -/
theorem subExp_of_polyHybrid
    {α : Type*} {encAux : α ↪ List Bool} {d : ℕ}
    {wIn wOut hops auxMaxLen : ℕ → ℕ}
    {A B : ℕ → PMF (List Bool)}
    (H : ℕ → ℕ → PMF (List Bool)) (μ : ℕ → ℕ → PMF α)
    (F : α × List Bool → List Bool)
    (hF : ComputableInPolyTime F (encProd encAux encBits) encBits)
    (hinner : SubExpCircuitIndistinguishableWithExp d wIn A B)
    (hwIn : PolynomiallyBounded wIn) (hwOut : PolynomiallyBounded wOut)
    (hhops : PolynomiallyBounded hops) (hauxPoly : PolynomiallyBounded auxMaxLen)
    (hH0 : ∀ κ, ∀ bs ∈ (H κ 0).support, bs.length ≤ wOut κ)
    (hauxLen : ∀ κ, ∀ j < hops κ, ∀ a ∈ (μ κ j).support, (encAux a).length ≤ auxMaxLen κ)
    (hH : ∀ κ, ∀ j < hops κ,
      H κ j = (μ κ j).bind (fun a => (A κ).map fun bs => F (a, bs)) ∧
      H κ (j + 1) = (μ κ j).bind (fun a => (B κ).map fun bs => F (a, bs)))
    (hFlen : ∀ κ, ∀ j < hops κ, ∀ a ∈ (μ κ j).support,
      (∀ bs ∈ (A κ).support, (F (a, bs)).length ≤ wOut κ) ∧
      (∀ bs ∈ (B κ).support, (F (a, bs)).length ≤ wOut κ)) :
    SubExpCircuitIndistinguishableWithExp (d + 1) wOut
      (fun κ => H κ 0) (fun κ => H κ (hops κ)) := by
  obtain ⟨_, hAlen, hBlen, hsec⟩ := hinner
  obtain ⟨p, hpPoly, hpMono, hcirc⟩ := exists_framed_circuit_of_computableInPolyTime_aux hF
  have hHend : ∀ κ, ∀ bs ∈ (H κ (hops κ)).support, bs.length ≤ wOut κ := fun κ bs hbs => by
    cases hhop : hops κ with
    | zero => rw [hhop] at hbs; exact hH0 κ bs hbs
    | succ j =>
      have hj : j < hops κ := by omega
      rw [hhop, (hH κ j hj).2] at hbs
      obtain ⟨a, ha, hbs1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hbs
      obtain ⟨bs', hbs2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs1
      exact (hFlen κ j hj a ha).2 bs' hbs2
  let redSize (κ : ℕ) : ℕ := p (auxMaxLen κ + (2 * wIn κ + 1) + (2 * wOut κ + 1))
  have hredPoly : PolynomiallyBounded redSize :=
    hpPoly.comp (by fun_prop : PolynomiallyBounded
      fun κ => auxMaxLen κ + (2 * wIn κ + 1) + (2 * wOut κ + 1))
  obtain ⟨C₁, K₁, hredBound⟩ := polynomiallyBounded_iff_le.mp hredPoly
  obtain ⟨C₂, K₂, hhopsBound⟩ := polynomiallyBounded_iff_le.mp hhops
  refine ⟨Nat.succ_pos d, hH0, hHend, ?_⟩
  filter_upwards [hsec,
    Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 2 1,
    Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos d) C₁ K₁,
    Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos d) C₂ K₂]
    with κ hκ hshift hredLe hhopsLe m hm
  set r := Nat.nthRoot (d + 1) κ
  have hmr : m ≤ r := (Nat.le_nthRoot_iff d.succ_ne_zero).2 hm
  have hM : (2 * r + 1) ^ d ≤ κ := hshift r (Nat.pow_nthRoot_le (Or.inl d.succ_ne_zero))
  have hsz : 2 ^ m + redSize κ ≤ 2 ^ (2 * r + 1) := by
    have h2m : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hmr
    calc 2 ^ m + redSize κ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add h2m ((hredBound κ).trans hredLe)
      _ = 2 ^ (r + 1) := by rw [pow_succ', two_mul]
      _ ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hR : ∀ j < hops κ, ∀ a ∈ (μ κ j).support,
      ∃ R : Circuit signature (2 * wIn κ + 1) (2 * wOut κ + 1),
        R.size ≤ redSize κ ∧
        (∀ bs ∈ (A κ).support,
          R.eval interpretation (toFixedBitString (wIn κ) bs) =
            toFixedBitString (wOut κ) (F (a, bs))) ∧
        (∀ bs ∈ (B κ).support,
          R.eval interpretation (toFixedBitString (wIn κ) bs) =
            toFixedBitString (wOut κ) (F (a, bs))) := by
    intro j hj a ha
    obtain ⟨R, hRs, hRe⟩ := hcirc a (wIn κ) (wOut κ)
    refine ⟨R, hRs.trans (hpMono (by have := hauxLen κ j hj a ha; omega)),
      fun bs hbs => hRe bs (hAlen κ bs hbs), fun bs hbs => hRe bs (hBlen κ bs hbs)⟩
  have hhyb := CircuitIndistinguishableAt.hybrid_of_bind_reduction (H κ) (hops κ)
    (fun _ => wIn κ) (μ κ) (fun _ _ => A κ) (fun _ _ => B κ) (fun _ a bs => F (a, bs))
    (hH0 κ) (hH κ) (hFlen κ) hR (fun _ _ _ _ => (hκ (2 * r + 1) hM).mono hsz le_rfl)
  refine hhyb.mono le_rfl ?_
  have hhopsR : (hops κ : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by exact_mod_cast (hhopsBound κ).trans hhopsLe
  have h2m : ((2 : ℝ≥0) ^ (r + 1))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
  have hsplit : (2 : ℝ≥0) ^ (2 * r + 1) = (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ (r + 1) := by
    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega]
  calc (hops κ : ℝ≥0) * ((2 : ℝ≥0) ^ (2 * r + 1))⁻¹
      ≤ (2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ (2 * r + 1))⁻¹ := by gcongr
    _ = ((2 : ℝ≥0) ^ (r + 1))⁻¹ := by
        rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := h2m

end Cslib.Crypto.SubExp
