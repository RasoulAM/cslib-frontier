/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Tactic.Ring

/-!
# Explicit `B₂` (XOR-linear) circuits for polynomial Taylor shift over `ZMod 2`

Constructs pure-XOR Boolean circuits over `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`) computing the univariate polynomial Taylor shift
`p(X) ↦ p(X + 1)` over `ZMod 2`:

* **Power-of-two degrees `N = 2 ^ k` (`taylorShiftB2`):** recursive butterfly using exact size
  `k * 2 ^ (k - 1)` (`2 * size = N * log₂ N`), depth `≤ k`, pure-XOR cost `binaryB2Cost = size`,
  and exact self-inverse involution.
* **Arbitrary degrees `n : ℕ` (`taylorShiftGeneralB2`):** recursive split at the largest power of
  two `m = 2 ^ Nat.log 2 (n - 1) < n` with zero padding or constant gates, achieving exact gate
  count `∑_{j < n} popcount(j) ≤ n * Nat.log 2 n` and depth `≤ Nat.clog 2 n`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.taylorShiftB2`: divide-and-conquer power-of-two `B₂`
  Taylor-shift circuit.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.taylorShiftGeneralB2`: arbitrary-degree `B₂`
  Taylor-shift circuit without padding.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_taylorShiftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_taylorShiftB2_involutive`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_taylorShiftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_taylorShiftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_taylorShiftB2`: correctness,
  involutivity, exact size, depth bound, and pure-XOR cost for power-of-two Taylor shift
  ([GaoMateer2010], [vonZurGathenGerhard2013]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_taylorShiftGeneralB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_taylorShiftGeneralB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_taylorShiftGeneralB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_taylorShiftGeneralB2`: correctness,
  size bound, depth bound, and pure-XOR cost for arbitrary-degree Taylor shift.

## Implementation notes

* Over `ZMod 2`, Frobenius gives `(X + 1) ^ 2 ^ r = X ^ 2 ^ r + 1`, so splitting
  `p(X) = p₀(X) + X ^ m * p₁(X)` at a power of two `m = 2 ^ r` reduces shifting `p` to XORing
  `p₁` into `p₀` followed by two independent recursive shifts on `p₀ + p₁` and `p₁`.
* For arbitrary `n`, choosing `m = 2 ^ Nat.log 2 (n - 1)` ensures `n - m ≤ m` and yields the exact
  gate count `∑_{j < n} bitPopCount j`, from which `size ≤ n * Nat.log 2 n` follows directly.

## References

* [GaoMateer2010]
* [vonZurGathenGerhard2013]
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

private theorem X_add_one_pow_two_pow (r : ℕ) :
    (Polynomial.X + 1 : (ZMod 2)[X]) ^ 2 ^ r = Polynomial.X ^ 2 ^ r + 1 := by
  have h := add_pow_char_pow (R := (ZMod 2)[X]) (p := 2) r Polynomial.X 1
  simpa only [one_pow] using h

private theorem comp_X_add_one_involutive (p : (ZMod 2)[X]) :
    (p.comp (Polynomial.X + 1)).comp (Polynomial.X + 1) = p := by
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    add_assoc, CharTwo.add_self_eq_zero, add_zero, Polynomial.comp_X]

/-! ### 1. Power-of-two Taylor shift `taylorShiftB2` -/

/-- One butterfly stage of the power-of-two Taylor shift: maps `(a₀, a₁)` to `(a₀ ⊕ a₁, a₁)`
using `2 ^ k` pure XOR gates and depth `≤ 1`. -/
private def taylorShiftStepB2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ (k + 1)) :=
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  let lo : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.pi fun j : Fin (2 ^ k) =>
      xorGate (Fin.cast h2 (Fin.castAdd (2 ^ k) j)) (Fin.cast h2 (Fin.natAdd (2 ^ k) j))
  let hi : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin (2 ^ k) =>
      Fin.cast h2 (Fin.natAdd (2 ^ k) j)
  (Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)).comp (lo.append hi)

/-- Explicit pure-XOR `B₂` circuit computing the polynomial Taylor shift `p(X) ↦ p(X + 1)` over
`ZMod 2` for polynomials of degree `< 2 ^ k`, using `k * 2 ^ (k - 1)` XOR gates and depth `≤ k`. -/
def taylorShiftB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)
    mergeOut.comp ((((taylorShiftB2 k).parallel (taylorShiftB2 k)).comp splitIn).comp
      (taylorShiftStepB2 k))

private theorem eval_taylorShiftStepB2_lo (k : ℕ) (a : BitString (2 ^ (k + 1))) (j : Fin (2 ^ k)) :
    (taylorShiftStepB2 k).eval fullInterpretation a (finLo j) = (a (finLo j) ^^ a (finHi j)) := by
  unfold taylorShiftStepB2
  simp only [circuit_simps, finCast_finLo, Fin.append_left, eval_xorGate]
  rfl

private theorem eval_taylorShiftStepB2_hi (k : ℕ) (a : BitString (2 ^ (k + 1))) (j : Fin (2 ^ k)) :
    (taylorShiftStepB2 k).eval fullInterpretation a (finHi j) = a (finHi j) := by
  unfold taylorShiftStepB2
  simp only [circuit_simps, finCast_finHi, Fin.append_right]
  rfl

private theorem size_taylorShiftStepB2 (k : ℕ) : (taylorShiftStepB2 k).size = 2 ^ k := by
  simp [taylorShiftStepB2, circuit_simps]

private theorem depth_taylorShiftStepB2_le (k : ℕ) : (taylorShiftStepB2 k).depth ≤ 1 := by
  circuit_bound [taylorShiftStepB2, depth_xorGate]

private theorem cost_binaryB2Cost_taylorShiftStepB2 (k : ℕ) :
    (taylorShiftStepB2 k).program.cost binaryB2Cost = 2 ^ k := by
  simp only [taylorShiftStepB2, circuit_simps, cost_binaryB2Cost_xorGate, Nat.add_zero,
    Nat.mul_one]

/-- **Correctness of `taylorShiftB2`:** `taylorShiftB2 k` computes `p(X) ↦ p(X + 1)` in
`(ZMod 2)[X]` ([GaoMateer2010], [vonZurGathenGerhard2013]). -/
theorem eval_taylorShiftB2 (k : ℕ) (a : BitString (2 ^ k)) :
    polyOfBitsFin ((taylorShiftB2 k).eval fullInterpretation a) =
      (polyOfBitsFin a).comp (Polynomial.X + 1) := by
  induction k with
  | zero =>
    simp only [taylorShiftB2, circuit_simps, Function.comp_id, polyOfBitsFin]
    have h1 : (1 : ℕ) = 2 ^ 0 := rfl
    rw [← Fin.sum_congr' _ h1, Fin.sum_univ_one]
    simp
  | succ k ih =>
    -- Identify the lower and upper halves of the recursive output.
    let out := (taylorShiftB2 (k + 1)).eval fullInterpretation a
    have hout0 : out ∘ finLo =
        (taylorShiftB2 k).eval fullInterpretation (fun i => (a ∘ finLo) i ^^ (a ∘ finHi) i) := by
      funext j
      simp only [Function.comp_apply, out, taylorShiftB2, circuit_simps, Circuit.eval_parallel]
      rw [finCast_finLo, Fin.append_left]
      congr 1
      funext i
      exact eval_taylorShiftStepB2_lo k a i
    have hout1 : out ∘ finHi = (taylorShiftB2 k).eval fullInterpretation (a ∘ finHi) := by
      funext j
      simp only [Function.comp_apply, out, taylorShiftB2, circuit_simps, Circuit.eval_parallel]
      rw [finCast_finHi, Fin.append_right]
      congr 1
      funext i
      exact eval_taylorShiftStepB2_hi k a i
    -- Reassemble via Frobenius `(X + 1) ^ 2 ^ k = X ^ 2 ^ k + 1`.
    change polyOfBitsFin out = _
    rw [polyOfBitsFin_two_pow_split out, polyOfBitsFin_two_pow_split a, hout0, hout1, ih, ih,
      polyOfBitsFin_xor, Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, X_add_one_pow_two_pow]
    ring

/-- **Involutivity of `taylorShiftB2`:** applying `taylorShiftB2 k` twice recovers the input. -/
theorem eval_taylorShiftB2_involutive (k : ℕ) (a : BitString (2 ^ k)) :
    (taylorShiftB2 k).eval fullInterpretation
      ((taylorShiftB2 k).eval fullInterpretation a) = a := by
  apply polyOfBitsFin_injective
  rw [eval_taylorShiftB2, eval_taylorShiftB2, comp_X_add_one_involutive]

/-- **Exact gate count of `taylorShiftB2`:** `k * 2 ^ (k - 1)` XOR gates. -/
theorem size_taylorShiftB2 (k : ℕ) : (taylorShiftB2 k).size = k * 2 ^ (k - 1) := by
  fun_induction taylorShiftB2 k with
  | case1 => simp
  | case2 k _ splitIn mergeOut ih =>
    simp only [splitIn, mergeOut, circuit_simps, Circuit.size_parallel, size_taylorShiftStepB2]
    rw [ih, Nat.add_zero, Nat.zero_add, Nat.succ_eq_add_one]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Depth bound of `taylorShiftB2`:** at most `k = Nat.log 2 (2 ^ k)`. -/
theorem depth_taylorShiftB2_le (k : ℕ) : (taylorShiftB2 k).depth ≤ k := by
  fun_induction taylorShiftB2 k with
  | case1 => simp
  | case2 k _ _ _ ih =>
    exact depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ih ih (depth_taylorShiftStepB2_le k)

/-- **Pure binary-XOR cost of `taylorShiftB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_taylorShiftB2 (k : ℕ) :
    (taylorShiftB2 k).program.cost binaryB2Cost = (taylorShiftB2 k).size := by
  fun_induction taylorShiftB2 k with
  | case1 => simp [circuit_simps]
  | case2 k _ splitIn mergeOut ih =>
    simp only [splitIn, mergeOut, circuit_simps, Circuit.cost_program_parallel,
      Circuit.size_parallel]
    rw [cost_binaryB2Cost_taylorShiftStepB2, size_taylorShiftStepB2, ih, Nat.zero_add,
      Nat.add_zero]

/-! ### 2. Arbitrary-degree Taylor shift `taylorShiftGeneralB2` -/

/-- One split stage of the arbitrary-degree Taylor shift at `m` (`1 ≤ m < n ≤ 2 * m`): XORs the
upper `n - m` coefficients into the first `n - m` lower coefficients using `n - m` XOR gates and
depth `≤ 1`. -/
private def taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) :
    Circuit (fullSignature 2 Bool) n (m + (n - m)) :=
  let lo : Circuit (fullSignature 2 Bool) n m :=
    Circuit.pi fun j : Fin m =>
      if hj : j.val < n - m then
        xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩
      else
        Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩
  let hi : Circuit (fullSignature 2 Bool) n (n - m) :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin (n - m) => ⟨m + j.val, by omega⟩
  lo.append hi

/-- Explicit pure-XOR `B₂` circuit computing the polynomial Taylor shift `p(X) ↦ p(X + 1)` over
`ZMod 2` for arbitrary degree bound `n : ℕ`, with size `≤ n * Nat.log 2 n` and depth
`≤ Nat.clog 2 n`. -/
def taylorShiftGeneralB2 (n : ℕ) : Circuit (fullSignature 2 Bool) n n :=
  if hn : n ≤ 1 then
    Circuit.wiring (fullSignature 2 Bool) id
  else
    let m := 2 ^ Nat.log 2 (n - 1)
    have hpos : n - 1 ≠ 0 := by omega
    have hm1 : m < n := by
      have hle : m ≤ n - 1 := Nat.pow_log_le_self 2 hpos
      omega
    have hlt2 : n - m < n := by
      have hmp : 0 < m := Nat.two_pow_pos (Nat.log 2 (n - 1))
      omega
    have hnm : m + (n - m) = n := by omega
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hnm.symm)
    mergeOut.comp
      (((taylorShiftGeneralB2 m).parallel (taylorShiftGeneralB2 (n - m))).comp
        (taylorShiftGeneralStepB2 n m hm1))
termination_by n

private theorem eval_taylorShiftGeneralStepB2_lo (n m : ℕ) (hm1 : m < n) (a : BitString n)
    (j : Fin m) :
    (taylorShiftGeneralStepB2 n m hm1).eval fullInterpretation a (Fin.castAdd (n - m) j) =
      if hj : j.val < n - m then
        (a ⟨j.val, lt_trans j.isLt hm1⟩ ^^ a ⟨m + j.val, by omega⟩)
      else
        a ⟨j.val, lt_trans j.isLt hm1⟩ := by
  simp only [taylorShiftGeneralStepB2, circuit_simps]
  split_ifs with hj
  · rw [eval_xorGate]
  · simp [circuit_simps]

private theorem eval_taylorShiftGeneralStepB2_hi (n m : ℕ) (hm1 : m < n) (a : BitString n)
    (j : Fin (n - m)) :
    (taylorShiftGeneralStepB2 n m hm1).eval fullInterpretation a (Fin.natAdd m j) =
      a ⟨m + j.val, by omega⟩ := by
  simp only [taylorShiftGeneralStepB2, circuit_simps]

private theorem size_taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) (hm2 : n - m ≤ m) :
    (taylorShiftGeneralStepB2 n m hm1).size = n - m := by
  simp only [taylorShiftGeneralStepB2, circuit_simps, Nat.add_zero]
  have hsum : (∑ j : Fin m,
      (if hj : j.val < n - m then
          xorGate ⟨j.val, lt_trans j.isLt hm1⟩ ⟨m + j.val, by omega⟩
        else
          Circuit.wiring (fullSignature 2 Bool) fun _ => ⟨j.val, lt_trans j.isLt hm1⟩).size) =
      ∑ j : Fin m, if j.val < n - m then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact size_xorGate _ _
    · exact Circuit.size_wiring _
  rw [hsum, Finset.sum_boole, Nat.cast_id, ← Finset.card_range (n - m)]
  refine Finset.card_bij (fun (j : Fin m) _ => j.val) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_range] at hj
    exact Finset.mem_range.mpr hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, lt_of_lt_of_le hk hm2⟩, by simp [hk], rfl⟩

private theorem depth_taylorShiftGeneralStepB2_le (n m : ℕ) (hm1 : m < n) :
    (taylorShiftGeneralStepB2 n m hm1).depth ≤ 1 := by
  circuit_bound [taylorShiftGeneralStepB2, depth_xorGate]

private theorem cost_binaryB2Cost_taylorShiftGeneralStepB2 (n m : ℕ) (hm1 : m < n) :
    (taylorShiftGeneralStepB2 n m hm1).program.cost binaryB2Cost =
      (taylorShiftGeneralStepB2 n m hm1).size := by
  simp only [taylorShiftGeneralStepB2, circuit_simps, Nat.add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < n - m
  · rw [dite_eq_left hj, cost_binaryB2Cost_xorGate, size_xorGate]
  · rw [dite_eq_right hj]
    simp only [circuit_simps]

private theorem pow_log_pred_bounds {n : ℕ} (hn : ¬ n ≤ 1) :
    2 ^ Nat.log 2 (n - 1) < n ∧
      n - 2 ^ Nat.log 2 (n - 1) ≤ 2 ^ Nat.log 2 (n - 1) ∧
      n - 2 ^ Nat.log 2 (n - 1) < n ∧
      2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1)) = n := by
  have hpos : n - 1 ≠ 0 := by omega
  have hle : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 hpos
  have hlt : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two (n - 1)
  have hpow := two_pow_succ_eq (Nat.log 2 (n - 1))
  have hmp : 0 < 2 ^ Nat.log 2 (n - 1) := Nat.two_pow_pos _
  omega

private theorem polyOfBitsFin_padRight {m r : ℕ} (hr : r ≤ m) (b : BitString r) :
    polyOfBitsFin (fun j : Fin m => if hj : j.val < r then b ⟨j.val, hj⟩ else false) =
      polyOfBitsFin b := by
  ext j
  simp only [coeff_polyOfBitsFin]
  by_cases hj1 : j < r
  · have hj2 : j < m := lt_of_lt_of_le hj1 hr
    simp [hj1, hj2]
  · by_cases hj2 : j < m <;> simp [hj1, hj2]

private theorem finCast_split_lo {n m : ℕ} (hm1 : m < n) (hnm : m + (n - m) = n) (j : Fin m) :
    Fin.cast hnm.symm ⟨j.val, lt_trans j.isLt hm1⟩ = Fin.castAdd (n - m) j :=
  Fin.ext rfl

private theorem finCast_split_hi {n m : ℕ} (hnm : m + (n - m) = n) (j : Fin (n - m)) :
    Fin.cast hnm.symm ⟨m + j.val, by omega⟩ = Fin.natAdd m j :=
  Fin.ext rfl

/-- **Correctness of `taylorShiftGeneralB2`:** computes `p(X) ↦ p(X + 1)` for every `n : ℕ`. -/
theorem eval_taylorShiftGeneralB2 (n : ℕ) (a : BitString n) :
    polyOfBitsFin ((taylorShiftGeneralB2 n).eval fullInterpretation a) =
      (polyOfBitsFin a).comp (Polynomial.X + 1) := by
  revert a
  fun_induction taylorShiftGeneralB2 n with
  | case1 n hn =>
    intro a
    rcases n with _ | _ | n'
    · simp [polyOfBitsFin]
    · simp [polyOfBitsFin]
    · omega
  | case2 n hn m hpos hm1 hlt2 hnm mergeOut ihL ihR =>
    intro a
    obtain ⟨_, hm2, _, _⟩ := pow_log_pred_bounds hn
    let a0 : BitString m := fun j => a ⟨j.val, lt_trans j.isLt hm1⟩
    let a1 : BitString (n - m) := fun j => a ⟨m + j.val, by omega⟩
    let a1pad : BitString m := fun j => if hj : j.val < n - m then a1 ⟨j.val, hj⟩ else false
    let out := (mergeOut.comp
      (((taylorShiftGeneralB2 m).parallel (taylorShiftGeneralB2 (n - m))).comp
        (taylorShiftGeneralStepB2 n m hm1))).eval fullInterpretation a
    -- Identify the lower `m` and upper `n - m` output slices.
    have hout0 : (fun j : Fin m => out ⟨j.val, lt_trans j.isLt hm1⟩) =
        (taylorShiftGeneralB2 m).eval fullInterpretation (fun j => a0 j ^^ a1pad j) := by
      funext j
      simp only [out, mergeOut, circuit_simps, Circuit.eval_parallel, finCast_split_lo hm1 hnm,
        Fin.append_left]
      congr 1
      funext i
      simp only [Function.comp_apply, eval_taylorShiftGeneralStepB2_lo n m hm1 a i, a0, a1pad, a1]
      split_ifs <;> simp
    have hout1 : (fun j : Fin (n - m) => out ⟨m + j.val, by omega⟩) =
        (taylorShiftGeneralB2 (n - m)).eval fullInterpretation a1 := by
      funext j
      simp only [out, mergeOut, circuit_simps, Circuit.eval_parallel, finCast_split_hi hnm,
        Fin.append_right]
      congr 1
      funext i
      exact eval_taylorShiftGeneralStepB2_hi n m hm1 a i
    -- Combine the two recursive Taylor shifts via `(X + 1) ^ m = X ^ m + 1`.
    change polyOfBitsFin out = _
    rw [polyOfBitsFin_split (le_of_lt hm1), hout0, hout1, ihL, ihR, polyOfBitsFin_xor,
      polyOfBitsFin_padRight hm2 a1, Polynomial.add_comp, polyOfBitsFin_split (le_of_lt hm1) a]
    change (polyOfBitsFin a0).comp (Polynomial.X + 1) +
        (polyOfBitsFin a1).comp (Polynomial.X + 1) +
        Polynomial.X ^ m * (polyOfBitsFin a1).comp (Polynomial.X + 1) =
      (polyOfBitsFin a0 + Polynomial.X ^ m * polyOfBitsFin a1).comp (Polynomial.X + 1)
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      X_add_one_pow_two_pow]
    ring

/-! ### 3. Binary popcount characterization and complexity bounds for `taylorShiftGeneralB2` -/

private def bitPopCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitPopCount ((n + 1) / 2)

private theorem bitPopCount_two_pow (r : ℕ) : bitPopCount (2 ^ r) = 1 := by
  induction r with
  | zero =>
    change bitPopCount (0 + 1) = 1
    simp [bitPopCount]
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) := Nat.two_pow_pos (r + 1)
    rw [← Nat.sub_add_cancel hpos, bitPopCount, Nat.sub_add_cancel hpos, pow_succ',
      Nat.mul_mod_right, zero_add, Nat.mul_div_right _ two_pos, ih]

private theorem bitPopCount_two_pow_add {r t : ℕ} (ht : t < 2 ^ r) :
    bitPopCount (2 ^ r + t) = 1 + bitPopCount t := by
  induction r generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    rw [add_zero, bitPopCount_two_pow, bitPopCount, add_zero]
  | succ r ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · rw [add_zero, bitPopCount_two_pow, bitPopCount, add_zero]
    · have hsum_pos : 0 < 2 ^ (r + 1) + t := by omega
      have hdiv : (2 ^ (r + 1) + t) / 2 = 2 ^ r + t / 2 := by
        rw [pow_succ', Nat.mul_add_div two_pos]
      have hmod : (2 ^ (r + 1) + t) % 2 = t % 2 := by
        rw [pow_succ', Nat.mul_add_mod]
      have ht_div : t / 2 < 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        omega
      rw [← Nat.sub_add_cancel hsum_pos, bitPopCount, Nat.sub_add_cancel hsum_pos, hmod, hdiv,
        ih ht_div]
      rw [← Nat.sub_add_cancel htpos, bitPopCount, Nat.sub_add_cancel htpos]
      omega

private theorem bitPopCount_le_of_lt_two_pow {r j : ℕ} (hj : j < 2 ^ r) :
    bitPopCount j ≤ r := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [bitPopCount]
  | succ r ih =>
    rcases j with _ | j'
    · rw [bitPopCount]
      exact Nat.zero_le _
    · rw [bitPopCount]
      have hdiv : (j' + 1) / 2 < 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        omega
      have := ih hdiv
      omega

private theorem bitPopCount_le_of_succ_lt_two_pow {r j : ℕ} (hj : j + 1 < 2 ^ (r + 1)) :
    bitPopCount j ≤ r := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [bitPopCount]
  | succ r ih =>
    rcases j with _ | j'
    · rw [bitPopCount]
      exact Nat.zero_le _
    · rw [bitPopCount]
      by_cases hpar : (j' + 1) % 2 = 0
      · rw [hpar, zero_add]
        have hdiv : (j' + 1) / 2 < 2 ^ (r + 1) := by
          have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
          omega
        exact bitPopCount_le_of_lt_two_pow hdiv
      · have hmod : (j' + 1) % 2 = 1 := by omega
        rw [hmod]
        have hdiv : (j' + 1) / 2 + 1 < 2 ^ (r + 1) := by
          have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
          omega
        have := ih hdiv
        omega

private theorem size_taylorShiftGeneralB2_eq_sum_bitPopCount (n : ℕ) :
    (taylorShiftGeneralB2 n).size = ∑ j ∈ Finset.range n, bitPopCount j := by
  fun_induction taylorShiftGeneralB2 n with
  | case1 n hn =>
    rcases n with _ | _ | n'
    · simp
    · simp [bitPopCount]
    · omega
  | case2 n hn m hpos hm1 hlt2 hnm mergeOut ihL ihR =>
    obtain ⟨_, hm2, _, _⟩ := pow_log_pred_bounds hn
    simp only [mergeOut, circuit_simps, Circuit.size_parallel, ihL, ihR]
    rw [size_taylorShiftGeneralStepB2 n m hm1 hm2]
    conv_rhs => rw [← hnm, Finset.sum_range_add]
    have htail : ∑ t ∈ Finset.range (n - m), bitPopCount (m + t) =
        (n - m) + ∑ t ∈ Finset.range (n - m), bitPopCount t := by
      calc ∑ t ∈ Finset.range (n - m), bitPopCount (m + t)
          = ∑ t ∈ Finset.range (n - m), (1 + bitPopCount t) :=
            Finset.sum_congr rfl fun t ht =>
              bitPopCount_two_pow_add (lt_of_lt_of_le (Finset.mem_range.mp ht) hm2)
        _ = (n - m) + ∑ t ∈ Finset.range (n - m), bitPopCount t := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [htail]
    omega

/-- **Gate count of `taylorShiftGeneralB2`:** at most `n * Nat.log 2 n` XOR gates for all `n`. -/
theorem size_taylorShiftGeneralB2_le (n : ℕ) :
    (taylorShiftGeneralB2 n).size ≤ n * Nat.log 2 n := by
  rw [size_taylorShiftGeneralB2_eq_sum_bitPopCount]
  calc ∑ j ∈ Finset.range n, bitPopCount j
      ≤ ∑ _j ∈ Finset.range n, Nat.log 2 n := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
        exact bitPopCount_le_of_succ_lt_two_pow (by omega)
    _ = n * Nat.log 2 n := by simp

/-- **Depth bound of `taylorShiftGeneralB2`:** at most `Nat.clog 2 n` for all `n`. -/
theorem depth_taylorShiftGeneralB2_le (n : ℕ) :
    (taylorShiftGeneralB2 n).depth ≤ Nat.clog 2 n := by
  fun_induction taylorShiftGeneralB2 n with
  | case1 => simp
  | case2 n hn m hpos hm1 hlt2 hnm mergeOut ihL ihR =>
    obtain ⟨_, hm2, _, _⟩ := pow_log_pred_bounds hn
    have hstep := depth_taylorShiftGeneralStepB2_le n m hm1
    have hL : (taylorShiftGeneralB2 m).depth ≤ Nat.log 2 (n - 1) :=
      ihL.trans (by simp [m, Nat.clog_pow _ _ one_lt_two])
    have hR : (taylorShiftGeneralB2 (n - m)).depth ≤ Nat.log 2 (n - 1) :=
      ihR.trans ((Nat.clog_mono_right 2 hm2).trans (by simp [Nat.clog_pow _ _ one_lt_two]))
    have hclog : Nat.log 2 (n - 1) + 1 ≤ Nat.clog 2 n := by
      by_contra hlt
      have hle : Nat.clog 2 n ≤ Nat.log 2 (n - 1) := by omega
      have hnle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
      have hpowle : 2 ^ Nat.clog 2 n ≤ m := Nat.pow_le_pow_right two_pos hle
      omega
    circuit_bound [Circuit.parallel, mergeOut]

/-- **Pure binary-XOR cost of `taylorShiftGeneralB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_taylorShiftGeneralB2 (n : ℕ) :
    (taylorShiftGeneralB2 n).program.cost binaryB2Cost = (taylorShiftGeneralB2 n).size := by
  fun_induction taylorShiftGeneralB2 n with
  | case1 => simp [circuit_simps]
  | case2 n hn m hpos hm1 hlt2 hnm mergeOut ihL ihR =>
    simp only [mergeOut, circuit_simps, Circuit.cost_program_parallel, Circuit.size_parallel]
    rw [cost_binaryB2Cost_taylorShiftGeneralStepB2, ihL, ihR]

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
