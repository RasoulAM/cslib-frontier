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
# Gao–Mateer base-`(X² + X)` splitting and Cantor basis conversion in `B₂`

Constructs pure-XOR Boolean circuits over `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`) for:

* **Gao–Mateer base-`(X² + X)` Taylor splitting (`gaoMateerSplitB2`):** decomposes
  `p(X) = p₀(X² + X) + X * p₁(X² + X)` over `ZMod 2` for `deg p < 2 ^ (k + 1)` in exact size
  `k * 2 ^ k = (N / 2) * (log₂ N - 1)` and depth `≤ 2 * k`.
* **Monomial-to-Cantor-basis conversion (`monomialToCantorB2`):** recursively applies
  `gaoMateerSplitB2` to rewrite `p(X) = ∑ a_i X^i` into Cantor's subspace-vanishing polynomial
  basis `cantorBasisPoly k` (`s₀(X) = X`, `s_{j+1}(X) = s_j(X)² + s_j(X)`) in exact size
  `4 * size = k * (k - 1) * 2 ^ k` and depth `≤ k * (k - 1)`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cantorSubspacePoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cantorBasisPoly`: iterated Artin–Schreier subspace
  polynomials and Cantor polynomial basis over `ZMod 2`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.gaoMateerSplitB2`: divide-and-conquer `B₂` circuit
  for single-step base-`(X² + X)` Taylor splitting.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.monomialToCantorB2`: full `B₂` monomial-to-Cantor
  basis conversion circuit.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_gaoMateerSplitB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_gaoMateerSplitB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_gaoMateerSplitB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_gaoMateerSplitB2`: correctness,
  exact gate count `k * 2 ^ k`, depth `≤ 2 * k`, and pure-XOR cost for base-`(X² + X)` splitting
  ([GaoMateer2010]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_monomialToCantorB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_monomialToCantorB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_monomialToCantorB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_monomialToCantorB2`: correctness,
  exact gate count `4 * size = k * (k - 1) * 2 ^ k`, depth `≤ k * (k - 1)`, and pure-XOR cost for
  Cantor basis conversion ([Cantor1989], [GaoMateer2010]).

## Implementation notes

* Quarter-block indexing on `Fin (2 ^ (k + 2))` is expressed via iterated `finLo`/`finHi` (`q0`,
  `q1`, `q2`, `q3`), matching the recursive `polyOfBitsFin_two_pow_split` normal form without
  inline `Fin` casts.
* `gaoMateerReduceStepB2` factors the characteristic-2 identity
  `A₀ + X^s A₁ + X^{2s} A₂ + X^{3s} A₃ = (A₀ + X^s(A₁ + A₂ + A₃)) + (X² + X)^s (A₂ + A₃ + X^s A₃)`
  into two depth-1 XOR layers (`gaoMateerStage1B2` and `gaoMateerStage2B2`).

## References

* [Cantor1989]
* [GaoMateer2010]
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

/-! ### 1. Cantor subspace-vanishing polynomials and basis over `ZMod 2` -/

/-- Iterated Artin–Schreier / Cantor subspace-vanishing polynomials over `ZMod 2`:
`s₀(X) = X`, `s_{j+1}(X) = s_j(X)² + s_j(X)`. -/
@[expose] noncomputable def cantorSubspacePoly : ℕ → (ZMod 2)[X]
  | 0 => Polynomial.X
  | j + 1 => cantorSubspacePoly j ^ 2 + cantorSubspacePoly j

/-- The Cantor subspace-vanishing polynomial basis of degree `< 2 ^ k` over `ZMod 2`:
`B_i(X) = ∏_{j < k, bit_j(i) = 1} cantorSubspacePoly j`. -/
@[expose] noncomputable def cantorBasisPoly (k : ℕ) (i : Fin (2 ^ k)) : (ZMod 2)[X] :=
  ∏ j : Fin k, if i.val.testBit j.val then cantorSubspacePoly j.val else 1

/-! ### 2. Gao–Mateer base-`(X² + X)` splitting circuit -/

private abbrev q0 {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 2)) := finLo (finLo j)
private abbrev q1 {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 2)) := finLo (finHi j)
private abbrev q2 {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 2)) := finHi (finLo j)
private abbrev q3 {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 2)) := finHi (finHi j)

private abbrev stageWire0 {k : ℕ} (j : Fin (2 ^ k)) : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) :=
  Fin.castAdd (2 ^ k + 2 ^ k) (Fin.castAdd (2 ^ k) j)

private abbrev stageWire1 {k : ℕ} (j : Fin (2 ^ k)) : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) :=
  Fin.castAdd (2 ^ k + 2 ^ k) (Fin.natAdd (2 ^ k) j)

private abbrev stageWire2 {k : ℕ} (j : Fin (2 ^ k)) : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) :=
  Fin.natAdd (2 ^ k + 2 ^ k) (Fin.castAdd (2 ^ k) j)

private abbrev stageWire3 {k : ℕ} (j : Fin (2 ^ k)) : Fin ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) :=
  Fin.natAdd (2 ^ k + 2 ^ k) (Fin.natAdd (2 ^ k) j)

private def gaoMateerStage1B2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) :=
  let a0Wire : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) q0
  let a1Wire : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) q1
  let h0Layer : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) (2 ^ k) :=
    Circuit.pi fun j : Fin (2 ^ k) => xorGate (q2 j) (q3 j)
  let a3Wire : Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) q3
  (a0Wire.append a1Wire).append (h0Layer.append a3Wire)

private def gaoMateerStage2B2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k))
      (2 ^ (k + 1) + 2 ^ (k + 1)) :=
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  let outA0 : Circuit (fullSignature 2 Bool) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) stageWire0
  let outL1 : Circuit (fullSignature 2 Bool) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) (2 ^ k) :=
    Circuit.pi fun j : Fin (2 ^ k) => xorGate (stageWire1 j) (stageWire2 j)
  let outH0 : Circuit (fullSignature 2 Bool) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) stageWire2
  let outA3 : Circuit (fullSignature 2 Bool) ((2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) stageWire3
  let castHalf := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)
  (castHalf.parallel castHalf).comp ((outA0.append outL1).append (outH0.append outA3))

/-- One reduction step of Gao–Mateer base-`(X² + X)` Taylor splitting at block size `s = 2 ^ k`:
maps `(A₀, A₁, A₂, A₃)` (length `4 * s = 2 ^ (k + 2)`) to `(A₀, A₁ ⊕ A₂ ⊕ A₃, A₂ ⊕ A₃, A₃)` in
two depth-1 XOR layers (`2 * s = 2 ^ (k + 1)` gates total). -/
private def gaoMateerReduceStepB2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 2)) (2 ^ (k + 1) + 2 ^ (k + 1)) :=
  (gaoMateerStage2B2 k).comp (gaoMateerStage1B2 k)

/-- Wiring map interleaving `(L_even, L_odd, H_even, H_odd)` into `(L_even, H_even, L_odd, H_odd)`.
-/
private def recombineIdx (k : ℕ) (j : Fin (2 ^ (k + 2))) : Fin (2 ^ (k + 1) + 2 ^ (k + 1)) :=
  let s := 2 ^ k
  have h4 : 4 * s = 2 ^ (k + 2) := by
    simp only [s]
    ring
  if h1 : j.val < s then
    Fin.castAdd (2 ^ (k + 1)) (finLo ⟨j.val, h1⟩)
  else if h2 : j.val < 2 * s then
    Fin.natAdd (2 ^ (k + 1)) (finLo ⟨j.val - s, by omega⟩)
  else if h3 : j.val < 3 * s then
    Fin.castAdd (2 ^ (k + 1)) (finHi ⟨j.val - 2 * s, by omega⟩)
  else
    Fin.natAdd (2 ^ (k + 1)) (finHi ⟨j.val - 3 * s, by omega⟩)

/-- Explicit pure-XOR `B₂` circuit computing the Gao–Mateer base-`(X² + X)` Taylor split
`p(X) = p₀(X² + X) + X * p₁(X² + X)` over `ZMod 2` for `deg p < 2 ^ (k + 1)`, returning
`(p₀, p₁)` in `k * 2 ^ k` XOR gates and depth `≤ 2 * k`. -/
def gaoMateerSplitB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ (k + 1))
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    let recombine := Circuit.wiring (fullSignature 2 Bool) (recombineIdx k)
    recombine.comp (((gaoMateerSplitB2 k).parallel (gaoMateerSplitB2 k)).comp
      (gaoMateerReduceStepB2 k))

/-- Explicit pure-XOR `B₂` circuit converting standard monomial coefficients of `p ∈ (ZMod 2)[X]`
(`deg p < 2 ^ k`) into Cantor subspace-vanishing basis coefficients `c` satisfying
`∑ i, C (c i) * cantorBasisPoly k i = p`. -/
def monomialToCantorB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2)
    -- Interleave even indices `(c₀ j)` at `2 * j` and odd indices `(c₁ j)` at `2 * j + 1`.
    let interleave : Circuit (fullSignature 2 Bool) (2 ^ k + 2 ^ k) (2 ^ (k + 1)) :=
      Circuit.wiring (fullSignature 2 Bool) fun i : Fin (2 ^ (k + 1)) =>
        if i.val % 2 = 0 then Fin.castAdd (2 ^ k) ⟨i.val / 2, by omega⟩
        else Fin.natAdd (2 ^ k) ⟨i.val / 2, by omega⟩
    interleave.comp ((((monomialToCantorB2 k).parallel (monomialToCantorB2 k)).comp splitIn).comp
      (gaoMateerSplitB2 k))

/-! ### 3. Correctness and complexity of `gaoMateerSplitB2` -/

private theorem X_sq_add_X_pow_two_pow (k : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]) ^ 2 ^ k =
      Polynomial.X ^ (2 * 2 ^ k) + Polynomial.X ^ 2 ^ k := by
  rw [add_pow_char_pow (R := (ZMod 2)[X]) (p := 2) k (Polynomial.X ^ 2) Polynomial.X, ← pow_mul]

private theorem eval_gaoMateerStage1B2_0 (k : ℕ) (a : BitString (2 ^ (k + 2))) (j : Fin (2 ^ k)) :
    (gaoMateerStage1B2 k).eval fullInterpretation a (stageWire0 j) = a (q0 j) := by
  simp only [gaoMateerStage1B2, circuit_simps, Fin.append_left]

private theorem eval_gaoMateerStage1B2_1 (k : ℕ) (a : BitString (2 ^ (k + 2))) (j : Fin (2 ^ k)) :
    (gaoMateerStage1B2 k).eval fullInterpretation a (stageWire1 j) = a (q1 j) := by
  simp only [gaoMateerStage1B2, circuit_simps, Fin.append_left, Fin.append_right]

private theorem eval_gaoMateerStage1B2_2 (k : ℕ) (a : BitString (2 ^ (k + 2))) (j : Fin (2 ^ k)) :
    (gaoMateerStage1B2 k).eval fullInterpretation a (stageWire2 j) = (a (q2 j) ^^ a (q3 j)) := by
  simp only [gaoMateerStage1B2, circuit_simps, Fin.append_right, Fin.append_left, eval_xorGate]

private theorem eval_gaoMateerStage1B2_3 (k : ℕ) (a : BitString (2 ^ (k + 2))) (j : Fin (2 ^ k)) :
    (gaoMateerStage1B2 k).eval fullInterpretation a (stageWire3 j) = a (q3 j) := by
  simp only [gaoMateerStage1B2, circuit_simps, Fin.append_right]

private theorem eval_gaoMateerReduceStepB2_lo_lo (k : ℕ) (a : BitString (2 ^ (k + 2)))
    (j : Fin (2 ^ k)) :
    (gaoMateerReduceStepB2 k).eval fullInterpretation a (Fin.castAdd (2 ^ (k + 1)) (finLo j)) =
      a (q0 j) := by
  unfold gaoMateerReduceStepB2 gaoMateerStage2B2
  simp only [circuit_simps, Circuit.eval_parallel, finCast_finLo, Fin.append_left]
  exact eval_gaoMateerStage1B2_0 k a j

private theorem eval_gaoMateerReduceStepB2_lo_hi (k : ℕ) (a : BitString (2 ^ (k + 2)))
    (j : Fin (2 ^ k)) :
    (gaoMateerReduceStepB2 k).eval fullInterpretation a (Fin.castAdd (2 ^ (k + 1)) (finHi j)) =
      (a (q1 j) ^^ (a (q2 j) ^^ a (q3 j))) := by
  unfold gaoMateerReduceStepB2 gaoMateerStage2B2
  simp only [circuit_simps, Circuit.eval_parallel, finCast_finHi, Fin.append_left, Fin.append_right]
  rw [eval_xorGate, eval_gaoMateerStage1B2_1, eval_gaoMateerStage1B2_2]

private theorem eval_gaoMateerReduceStepB2_hi_lo (k : ℕ) (a : BitString (2 ^ (k + 2)))
    (j : Fin (2 ^ k)) :
    (gaoMateerReduceStepB2 k).eval fullInterpretation a (Fin.natAdd (2 ^ (k + 1)) (finLo j)) =
      (a (q2 j) ^^ a (q3 j)) := by
  unfold gaoMateerReduceStepB2 gaoMateerStage2B2
  simp only [circuit_simps, Circuit.eval_parallel, finCast_finLo, Fin.append_right, Fin.append_left]
  exact eval_gaoMateerStage1B2_2 k a j

private theorem eval_gaoMateerReduceStepB2_hi_hi (k : ℕ) (a : BitString (2 ^ (k + 2)))
    (j : Fin (2 ^ k)) :
    (gaoMateerReduceStepB2 k).eval fullInterpretation a (Fin.natAdd (2 ^ (k + 1)) (finHi j)) =
      a (q3 j) := by
  unfold gaoMateerReduceStepB2 gaoMateerStage2B2
  simp only [circuit_simps, Circuit.eval_parallel, finCast_finHi, Fin.append_right]
  exact eval_gaoMateerStage1B2_3 k a j

private theorem size_gaoMateerReduceStepB2 (k : ℕ) :
    (gaoMateerReduceStepB2 k).size = 2 ^ (k + 1) := by
  unfold gaoMateerReduceStepB2 gaoMateerStage1B2 gaoMateerStage2B2
  simp only [circuit_simps, Circuit.size_parallel, size_xorGate]
  ring

private theorem depth_gaoMateerReduceStepB2_le (k : ℕ) :
    (gaoMateerReduceStepB2 k).depth ≤ 2 := by
  circuit_bound [gaoMateerReduceStepB2, gaoMateerStage1B2, gaoMateerStage2B2, Circuit.parallel,
    depth_xorGate]

private theorem cost_binaryB2Cost_gaoMateerReduceStepB2 (k : ℕ) :
    (gaoMateerReduceStepB2 k).program.cost binaryB2Cost = (gaoMateerReduceStepB2 k).size := by
  unfold gaoMateerReduceStepB2 gaoMateerStage1B2 gaoMateerStage2B2
  simp only [circuit_simps, Circuit.cost_program_parallel, Circuit.size_parallel]
  simp only [cost_binaryB2Cost_xorGate, size_xorGate]

private theorem polyOfBitsFin_quarter_split (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    polyOfBitsFin a =
      polyOfBitsFin (a ∘ q0) +
        Polynomial.X ^ 2 ^ k * polyOfBitsFin (a ∘ q1) +
        Polynomial.X ^ (2 * 2 ^ k) * polyOfBitsFin (a ∘ q2) +
        Polynomial.X ^ (3 * 2 ^ k) * polyOfBitsFin (a ∘ q3) := by
  rw [polyOfBitsFin_two_pow_split (k := k + 1) a, polyOfBitsFin_two_pow_split (k := k),
    polyOfBitsFin_two_pow_split (k := k)]
  have hpow2 : (Polynomial.X : (ZMod 2)[X]) ^ 2 ^ (k + 1) = Polynomial.X ^ (2 * 2 ^ k) := by
    rw [pow_succ']
  have hpow3 : (Polynomial.X : (ZMod 2)[X]) ^ (2 * 2 ^ k) * Polynomial.X ^ 2 ^ k =
      Polynomial.X ^ (3 * 2 ^ k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow2, mul_add, ← mul_assoc, hpow3]
  change polyOfBitsFin (a ∘ q0) + Polynomial.X ^ 2 ^ k * polyOfBitsFin (a ∘ q1) +
      (Polynomial.X ^ (2 * 2 ^ k) * polyOfBitsFin (a ∘ q2) +
        Polynomial.X ^ (3 * 2 ^ k) * polyOfBitsFin (a ∘ q3)) = _
  ring

private theorem gaoMateer_charTwo_alg (s : ℕ) (p0 p1 p2 p3 : (ZMod 2)[X]) :
    p0 + Polynomial.X ^ s * p1 + Polynomial.X ^ (2 * s) * p2 + Polynomial.X ^ (3 * s) * p3 =
      (p0 + Polynomial.X ^ s * (p1 + p2 + p3)) +
        (Polynomial.X ^ (2 * s) + Polynomial.X ^ s) * (p2 + p3 + Polynomial.X ^ s * p3) := by
  have h2zero : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hpow3 : (Polynomial.X : (ZMod 2)[X]) ^ (2 * s) * Polynomial.X ^ s =
      Polynomial.X ^ (3 * s) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (Polynomial.X : (ZMod 2)[X]) ^ s * Polynomial.X ^ s =
      Polynomial.X ^ (2 * s) := by
    rw [← pow_add]
    congr 1
    omega
  calc p0 + Polynomial.X ^ s * p1 + Polynomial.X ^ (2 * s) * p2 + Polynomial.X ^ (3 * s) * p3
      = p0 + Polynomial.X ^ s * p1 + Polynomial.X ^ (2 * s) * p2 + Polynomial.X ^ (3 * s) * p3 +
        2 * (Polynomial.X ^ s * (p2 + p3) + Polynomial.X ^ (2 * s) * p3) := by
        rw [h2zero, zero_mul, add_zero]
    _ = (p0 + Polynomial.X ^ s * (p1 + p2 + p3)) +
        (Polynomial.X ^ (2 * s) + Polynomial.X ^ s) * (p2 + p3 + Polynomial.X ^ s * p3) := by
        linear_combination p3 * hpow3 + p3 * hpow2

private theorem eval_gaoMateerReduceStepB2_poly (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    polyOfBitsFin a =
      polyOfBitsFin ((gaoMateerReduceStepB2 k).eval fullInterpretation a ∘
          Fin.castAdd (2 ^ (k + 1))) +
        (Polynomial.X ^ 2 + Polynomial.X) ^ 2 ^ k *
          polyOfBitsFin ((gaoMateerReduceStepB2 k).eval fullInterpretation a ∘
            Fin.natAdd (2 ^ (k + 1))) := by
  let mid := (gaoMateerReduceStepB2 k).eval fullInterpretation a
  let L : BitString (2 ^ (k + 1)) := mid ∘ Fin.castAdd (2 ^ (k + 1))
  let H : BitString (2 ^ (k + 1)) := mid ∘ Fin.natAdd (2 ^ (k + 1))
  -- Expand the lower half `L` and upper half `H` in terms of the four input quarters.
  have hLpoly : polyOfBitsFin L =
      polyOfBitsFin (a ∘ q0) + Polynomial.X ^ 2 ^ k *
        (polyOfBitsFin (a ∘ q1) + polyOfBitsFin (a ∘ q2) + polyOfBitsFin (a ∘ q3)) := by
    rw [polyOfBitsFin_two_pow_split L]
    congr 1
    · exact congrArg polyOfBitsFin (funext fun j => eval_gaoMateerReduceStepB2_lo_lo k a j)
    · congr 1
      have hfun : L ∘ finHi = fun j => (a ∘ q1) j ^^ ((a ∘ q2) j ^^ (a ∘ q3) j) :=
        funext fun j => eval_gaoMateerReduceStepB2_lo_hi k a j
      rw [hfun, polyOfBitsFin_xor, polyOfBitsFin_xor, add_assoc]
  have hHpoly : polyOfBitsFin H =
      (polyOfBitsFin (a ∘ q2) + polyOfBitsFin (a ∘ q3)) +
        Polynomial.X ^ 2 ^ k * polyOfBitsFin (a ∘ q3) := by
    rw [polyOfBitsFin_two_pow_split H]
    congr 1
    · rw [← polyOfBitsFin_xor]
      exact congrArg polyOfBitsFin (funext fun j => eval_gaoMateerReduceStepB2_hi_lo k a j)
    · congr 1
      exact congrArg polyOfBitsFin (funext fun j => eval_gaoMateerReduceStepB2_hi_hi k a j)
  -- Close with the characteristic-2 algebraic splitting identity.
  change polyOfBitsFin a = polyOfBitsFin L + (Polynomial.X ^ 2 + Polynomial.X) ^ 2 ^ k *
    polyOfBitsFin H
  rw [polyOfBitsFin_quarter_split k a, hLpoly, hHpoly, X_sq_add_X_pow_two_pow k]
  exact gaoMateer_charTwo_alg (2 ^ k) _ _ _ _

private theorem recombineIdx_q0 {k : ℕ} (j : Fin (2 ^ k)) :
    recombineIdx k (q0 j) = Fin.castAdd (2 ^ (k + 1)) (finLo j) := by
  simp only [recombineIdx, j.isLt, ↓reduceDIte]

private theorem recombineIdx_q1 {k : ℕ} (j : Fin (2 ^ k)) :
    recombineIdx k (q1 j) = Fin.natAdd (2 ^ (k + 1)) (finLo j) := by
  have h1 : ¬ 2 ^ k + j.val < 2 ^ k := by omega
  have h2 : 2 ^ k + j.val < 2 * 2 ^ k := by omega
  simp only [recombineIdx, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem recombineIdx_q2 {k : ℕ} (j : Fin (2 ^ k)) :
    recombineIdx k (q2 j) = Fin.castAdd (2 ^ (k + 1)) (finHi j) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h1 : ¬ 2 ^ (k + 1) + j.val < 2 ^ k := by omega
  have h2 : ¬ 2 ^ (k + 1) + j.val < 2 * 2 ^ k := by omega
  have h3 : 2 ^ (k + 1) + j.val < 3 * 2 ^ k := by omega
  simp only [recombineIdx, h1, h2, h3, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem recombineIdx_q3 {k : ℕ} (j : Fin (2 ^ k)) :
    recombineIdx k (q3 j) = Fin.natAdd (2 ^ (k + 1)) (finHi j) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h1 : ¬ 2 ^ (k + 1) + (2 ^ k + j.val) < 2 ^ k := by omega
  have h2 : ¬ 2 ^ (k + 1) + (2 ^ k + j.val) < 2 * 2 ^ k := by omega
  have h3 : ¬ 2 ^ (k + 1) + (2 ^ k + j.val) < 3 * 2 ^ k := by omega
  simp only [recombineIdx, h1, h2, h3, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem eval_gaoMateerSplitB2_recombine_lo (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    polyOfBitsFin ((gaoMateerSplitB2 (k + 1)).eval fullInterpretation a ∘ finLo) =
      polyOfBitsFin ((gaoMateerSplitB2 k).eval fullInterpretation
          ((gaoMateerReduceStepB2 k).eval fullInterpretation a ∘ Fin.castAdd (2 ^ (k + 1))) ∘
            finLo) +
        Polynomial.X ^ 2 ^ k *
          polyOfBitsFin ((gaoMateerSplitB2 k).eval fullInterpretation
            ((gaoMateerReduceStepB2 k).eval fullInterpretation a ∘ Fin.natAdd (2 ^ (k + 1))) ∘
              finLo) := by
  rw [polyOfBitsFin_two_pow_split]
  congr 1
  · refine congrArg polyOfBitsFin (funext fun j => ?_)
    simp only [Function.comp_apply, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel]
    rw [recombineIdx_q0, Fin.append_left]
  · congr 1
    refine congrArg polyOfBitsFin (funext fun j => ?_)
    simp only [Function.comp_apply, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel]
    rw [recombineIdx_q1, Fin.append_right]

private theorem eval_gaoMateerSplitB2_recombine_hi (k : ℕ) (a : BitString (2 ^ (k + 2))) :
    polyOfBitsFin ((gaoMateerSplitB2 (k + 1)).eval fullInterpretation a ∘ finHi) =
      polyOfBitsFin ((gaoMateerSplitB2 k).eval fullInterpretation
          ((gaoMateerReduceStepB2 k).eval fullInterpretation a ∘ Fin.castAdd (2 ^ (k + 1))) ∘
            finHi) +
        Polynomial.X ^ 2 ^ k *
          polyOfBitsFin ((gaoMateerSplitB2 k).eval fullInterpretation
            ((gaoMateerReduceStepB2 k).eval fullInterpretation a ∘ Fin.natAdd (2 ^ (k + 1))) ∘
              finHi) := by
  rw [polyOfBitsFin_two_pow_split]
  congr 1
  · refine congrArg polyOfBitsFin (funext fun j => ?_)
    simp only [Function.comp_apply, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel]
    rw [recombineIdx_q2, Fin.append_left]
  · congr 1
    refine congrArg polyOfBitsFin (funext fun j => ?_)
    simp only [Function.comp_apply, gaoMateerSplitB2, circuit_simps, Circuit.eval_parallel]
    rw [recombineIdx_q3, Fin.append_right]

/-- **Correctness of `gaoMateerSplitB2`:** decomposes `p(X) = p₀(X² + X) + X * p₁(X² + X)` in
`(ZMod 2)[X]` ([GaoMateer2010]). -/
theorem eval_gaoMateerSplitB2 (k : ℕ) (a : BitString (2 ^ (k + 1))) :
    polyOfBitsFin a =
      (polyOfBitsFin ((gaoMateerSplitB2 k).eval fullInterpretation a ∘ finLo)).comp
        (Polynomial.X ^ 2 + Polynomial.X) +
      Polynomial.X *
        (polyOfBitsFin ((gaoMateerSplitB2 k).eval fullInterpretation a ∘ finHi)).comp
          (Polynomial.X ^ 2 + Polynomial.X) := by
  induction k with
  | zero =>
    simp only [gaoMateerSplitB2, circuit_simps, Function.comp_id, polyOfBitsFin]
    have h2 : (2 : ℕ) = 2 ^ (0 + 1) := rfl
    have h1 : (1 : ℕ) = 2 ^ 0 := rfl
    rw [← Fin.sum_congr' _ h2, ← Fin.sum_congr' _ h1, ← Fin.sum_congr' _ h1,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_cast, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      Polynomial.C_comp]
    change Polynomial.C (bitEquiv.symm (a ⟨0, by decide⟩)) +
        Polynomial.C (bitEquiv.symm (a ⟨1, by decide⟩)) * Polynomial.X =
      Polynomial.C (bitEquiv.symm (a ⟨0, by decide⟩)) +
        Polynomial.X * Polynomial.C (bitEquiv.symm (a ⟨1, by decide⟩))
    ring
  | succ k ih =>
    let mid := (gaoMateerReduceStepB2 k).eval fullInterpretation a
    have hkey := eval_gaoMateerReduceStepB2_poly k a
    have hout0 := eval_gaoMateerSplitB2_recombine_lo k a
    have hout1 := eval_gaoMateerSplitB2_recombine_hi k a
    have ihL := ih (mid ∘ Fin.castAdd (2 ^ (k + 1)))
    have ihH := ih (mid ∘ Fin.natAdd (2 ^ (k + 1)))
    rw [hout0, hout1, Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hkey, ihL, ihH]
    ring

/-- **Exact gate count of `gaoMateerSplitB2`:** `k * 2 ^ k` XOR gates. -/
theorem size_gaoMateerSplitB2 (k : ℕ) : (gaoMateerSplitB2 k).size = k * 2 ^ k := by
  fun_induction gaoMateerSplitB2 k with
  | case1 => simp
  | case2 k recombine ih =>
    simp only [recombine, circuit_simps, Circuit.size_parallel, size_gaoMateerReduceStepB2]
    rw [ih, Nat.add_zero, Nat.succ_eq_add_one]
    ring

/-- **Depth bound of `gaoMateerSplitB2`:** at most `2 * k`. -/
theorem depth_gaoMateerSplitB2_le (k : ℕ) : (gaoMateerSplitB2 k).depth ≤ 2 * k := by
  fun_induction gaoMateerSplitB2 k with
  | case1 => simp
  | case2 k recombine ih =>
    have := depth_gaoMateerReduceStepB2_le k
    circuit_bound [Circuit.parallel, recombine]

/-- **Pure binary-XOR cost of `gaoMateerSplitB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_gaoMateerSplitB2 (k : ℕ) :
    (gaoMateerSplitB2 k).program.cost binaryB2Cost = (gaoMateerSplitB2 k).size := by
  fun_induction gaoMateerSplitB2 k with
  | case1 => simp [circuit_simps]
  | case2 k recombine ih =>
    simp only [recombine, circuit_simps, Circuit.cost_program_parallel, Circuit.size_parallel]
    rw [cost_binaryB2Cost_gaoMateerReduceStepB2, ih, Nat.add_zero]

/-! ### 4. Correctness and complexity of `monomialToCantorB2` -/

private theorem cantorSubspacePoly_comp_X_sq_add_X (j : ℕ) :
    (cantorSubspacePoly j).comp (Polynomial.X ^ 2 + Polynomial.X) = cantorSubspacePoly (j + 1) := by
  fun_induction cantorSubspacePoly j with
  | case1 => simp [cantorSubspacePoly]
  | case2 j ih => simp only [cantorSubspacePoly, Polynomial.add_comp, Polynomial.pow_comp, ih]

private abbrev evenIdx {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * j.val, by
    have := j.isLt
    have := two_pow_succ_eq k
    omega⟩

private abbrev oddIdx {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * j.val + 1, by
    have := j.isLt
    have := two_pow_succ_eq k
    omega⟩

private theorem cantorBasisPoly_comp_X_sq_add_X_even (k : ℕ) (j : Fin (2 ^ k)) :
    (cantorBasisPoly k j).comp (Polynomial.X ^ 2 + Polynomial.X) =
      cantorBasisPoly (k + 1) (evenIdx j) := by
  simp only [cantorBasisPoly, Polynomial.prod_comp, Fin.prod_univ_succ]
  have hbit0 : (2 * j.val).testBit 0 = false := by
    simp [Nat.testBit_zero]
  simp only [Fin.val_zero, hbit0, Bool.false_eq_true, ↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hbit : (2 * j.val).testBit (r.val + 1) = j.val.testBit r.val := by
    rw [Nat.testBit_succ, Nat.mul_div_right _ two_pos]
  simp only [Fin.val_succ, hbit]
  cases j.val.testBit r.val
  · simp
  · simp [cantorSubspacePoly_comp_X_sq_add_X]

private theorem cantorBasisPoly_comp_X_sq_add_X_odd (k : ℕ) (j : Fin (2 ^ k)) :
    Polynomial.X * (cantorBasisPoly k j).comp (Polynomial.X ^ 2 + Polynomial.X) =
      cantorBasisPoly (k + 1) (oddIdx j) := by
  simp only [cantorBasisPoly, Polynomial.prod_comp, Fin.prod_univ_succ]
  have hbit0 : (2 * j.val + 1).testBit 0 = true := by
    simp [Nat.testBit_zero]
  simp only [Fin.val_zero, hbit0, ↓reduceIte, cantorSubspacePoly]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  have hbit : (2 * j.val + 1).testBit (r.val + 1) = j.val.testBit r.val := by
    rw [Nat.testBit_succ, hdiv]
  simp only [Fin.val_succ, hbit]
  cases j.val.testBit r.val
  · simp
  · simp [cantorSubspacePoly_comp_X_sq_add_X]

private def evenOddEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun := Sum.elim evenIdx oddIdx
  invFun i :=
    if i.val % 2 = 0 then
      Sum.inl ⟨i.val / 2, by
        have := i.isLt
        have := two_pow_succ_eq k
        omega⟩
    else
      Sum.inr ⟨i.val / 2, by
        have := i.isLt
        have := two_pow_succ_eq k
        omega⟩
  left_inv s := by
    cases s with
    | inl j => simp
    | inr j =>
      have hmod : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, hmod, ↓reduceIte, Sum.inr.injEq]
      apply Fin.ext
      dsimp only
      omega
  right_inv i := by
    by_cases hm : i.val % 2 = 0
    · simp only [hm, ↓reduceIte, Sum.elim_inl]
      apply Fin.ext
      dsimp only
      omega
    · simp only [hm, ↓reduceIte, Sum.elim_inr]
      apply Fin.ext
      dsimp only
      omega

/-- **Correctness of `monomialToCantorB2`:** expands `polyOfBitsFin a` in `cantorBasisPoly k`
([Cantor1989], [GaoMateer2010]). -/
theorem eval_monomialToCantorB2 (k : ℕ) (a : BitString (2 ^ k)) :
    ∑ i : Fin (2 ^ k),
        Polynomial.C (bitEquiv.symm ((monomialToCantorB2 k).eval fullInterpretation a i)) *
          cantorBasisPoly k i =
      polyOfBitsFin a := by
  induction k with
  | zero =>
    simp [monomialToCantorB2, cantorBasisPoly, polyOfBitsFin]
  | succ k ih =>
    let splitOut := (gaoMateerSplitB2 k).eval fullInterpretation a
    -- Identify the even and odd output coordinates of `monomialToCantorB2 (k + 1)`.
    have hev : ∀ j : Fin (2 ^ k),
        (monomialToCantorB2 (k + 1)).eval fullInterpretation a (evenIdx j) =
          (monomialToCantorB2 k).eval fullInterpretation (splitOut ∘ finLo) j := by
      intro j
      simp only [monomialToCantorB2, circuit_simps, Circuit.eval_parallel,
        Nat.mul_mod_right, ↓reduceIte, Fin.append_left]
      congr 1
      exact Fin.ext (by simp)
    have hodd : ∀ j : Fin (2 ^ k),
        (monomialToCantorB2 (k + 1)).eval fullInterpretation a (oddIdx j) =
          (monomialToCantorB2 k).eval fullInterpretation (splitOut ∘ finHi) j := by
      intro j
      have hmod : ¬ (2 * j.val + 1) % 2 = 0 := by omega
      simp only [monomialToCantorB2, circuit_simps, Circuit.eval_parallel, hmod, ↓reduceIte,
        Fin.append_right]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    -- Split the Cantor-basis sum into even and odd indices via `evenOddEquiv k`.
    rw [← Equiv.sum_comp (evenOddEquiv k), Fintype.sum_sum_type]
    have hsum0 :
        ∑ j : Fin (2 ^ k),
          Polynomial.C (bitEquiv.symm ((monomialToCantorB2 (k + 1)).eval fullInterpretation a
            (evenIdx j))) * cantorBasisPoly (k + 1) (evenIdx j) =
          (polyOfBitsFin (splitOut ∘ finLo)).comp (Polynomial.X ^ 2 + Polynomial.X) := by
      rw [← ih (splitOut ∘ finLo), Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hev j, Polynomial.mul_comp, Polynomial.C_comp, cantorBasisPoly_comp_X_sq_add_X_even]
    have hsum1 :
        ∑ j : Fin (2 ^ k),
          Polynomial.C (bitEquiv.symm ((monomialToCantorB2 (k + 1)).eval fullInterpretation a
            (oddIdx j))) * cantorBasisPoly (k + 1) (oddIdx j) =
          Polynomial.X *
            (polyOfBitsFin (splitOut ∘ finHi)).comp (Polynomial.X ^ 2 + Polynomial.X) := by
      rw [← ih (splitOut ∘ finHi), Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hodd j, Polynomial.mul_comp, Polynomial.C_comp, ← cantorBasisPoly_comp_X_sq_add_X_odd]
      ring
    -- Reassemble with `eval_gaoMateerSplitB2`.
    exact (congrArg₂ (· + ·) hsum0 hsum1).trans (eval_gaoMateerSplitB2 k a).symm

/-- **Exact gate count of `monomialToCantorB2`:** `4 * size = k * (k - 1) * 2 ^ k`. -/
theorem size_monomialToCantorB2 (k : ℕ) :
    4 * (monomialToCantorB2 k).size = k * (k - 1) * 2 ^ k := by
  fun_induction monomialToCantorB2 k with
  | case1 => simp
  | case2 k _ splitIn interleave ih =>
    simp only [splitIn, interleave, circuit_simps, Circuit.size_parallel, size_gaoMateerSplitB2]
    rw [Nat.add_zero, Nat.zero_add, Nat.succ_eq_add_one]
    have hmul : 4 * (k * 2 ^ k + ((monomialToCantorB2 k).size + (monomialToCantorB2 k).size)) =
        4 * (k * 2 ^ k) + 2 * (4 * (monomialToCantorB2 k).size) := by ring
    rw [hmul, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Depth bound of `monomialToCantorB2`:** at most `k * (k - 1)`. -/
theorem depth_monomialToCantorB2_le (k : ℕ) :
    (monomialToCantorB2 k).depth ≤ k * (k - 1) := by
  fun_induction monomialToCantorB2 k with
  | case1 => simp
  | case2 k _ _ _ ih =>
    refine (depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ih ih
      (depth_gaoMateerSplitB2_le k)).trans ?_
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      nlinarith

/-- **Pure binary-XOR cost of `monomialToCantorB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_monomialToCantorB2 (k : ℕ) :
    (monomialToCantorB2 k).program.cost binaryB2Cost = (monomialToCantorB2 k).size := by
  fun_induction monomialToCantorB2 k with
  | case1 => simp [circuit_simps]
  | case2 k _ splitIn interleave ih =>
    simp only [splitIn, interleave, circuit_simps, Circuit.cost_program_parallel,
      Circuit.size_parallel]
    rw [cost_binaryB2Cost_gaoMateerSplitB2, ih, Nat.add_zero, Nat.zero_add]

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
