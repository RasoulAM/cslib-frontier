/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.GaussianInt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.GaussianInt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.SqrtRatio
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Exact `GaussianInt / (√2) ^ h` Matrix Entries and Rounding for `QIP`

Lower-layer shared module providing the exact `GaussianInt / (√2) ^ h` amplitude representation,
its guarded polynomial-space `2 ^ (-p)` floor rounding, and the exact path-sum matrix-entry
interface for uniform `Cslib.Quantum.PhaseGateCode` circuits. Both the bounded-message oracle
(`CslibFrontier.Computability.Complexity.Classes.QIP.UniformOracle`) and the round-compression
lift and assembly
(`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.CompressOracle`,
`CslibFrontier.Computability.Complexity.Classes.QIP.PSPACE`) import this module rather than
importing across solver layers.

## Main definitions

* `Cslib.Quantum.QIPSqrt2Entry`, `Cslib.Quantum.encQIPSqrt2Entry`,
  `Cslib.Quantum.QIPSqrt2Entry.toComplex`, `Cslib.Quantum.QIPSqrt2Entry.roundToFp`: exact
  amplitudes `num / (√2) ^ sqrt2Exp` and their guarded `2 ^ (-p)` componentwise floor rounding.
* `Cslib.Quantum.PhaseGateCode.entryNum`, `Cslib.Quantum.PhaseGateCode.entrySqrt2Exp`: exact
  Gaussian-integer numerator and `√2` denominator exponent of a single matrix entry of
  `Circuit.ofPhaseCodes m gs`.

## Main results

* `Cslib.Quantum.QIPSqrt2Entry.roundToFp_eq`,
  `Cslib.Quantum.QIPSqrt2Entry.computableInPolySpace_roundToFp`: `roundToFp p e` computes the exact
  componentwise floor `⟨⌊e.toComplex.re * 2 ^ p⌋, ⌊e.toComplex.im * 2 ^ p⌋⟩` in polynomial space,
  with no polynomial value bound required on `sqrt2Exp` (exponents at least the bit length of
  `(x.natAbs * 2 ^ p) ^ 2` are clamped to `0` and collapse directly to `0` or `-1`).
* `Cslib.Quantum.PhaseGateCode.matrix_apply_eq_entryNum`,
  `Cslib.Quantum.PhaseGateCode.computableInPolySpace_entryNum`,
  `Cslib.Quantum.PhaseGateCode.computableInPolySpace_entrySqrt2Exp`,
  `Cslib.Quantum.PhaseGateCode.computableInPolySpace_exactEntry`: exactness and polynomial-space
  computability of `PhaseGateCode.entryNum`, `PhaseGateCode.entrySqrt2Exp`, and the combined
  `QIPSqrt2Entry`.

## References

* [D. Aharonov, *A Simple Proof that Toffoli and Hadamard are Quantum Universal*][Aharonov2003]
* [L. Fortnow, J. Rogers, *Complexity Limitations on Quantum Computation*][FortnowRogers1999]
* [R. Jain, Z. Ji, S. Upadhyay, J. Watrous, *QIP = PSPACE*][JainJiUpadhyayWatrous2011]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset _root_.Matrix Turing.MultiTapeTM

/-! ### Guarded Exact Floor Rounding of `x / (√2) ^ h * 2 ^ p` -/

/-- Guarded integer-square-root rounding step for `floorMulTwoPowDivSqrt2`, taking the squared
scaled numerator `n = (x.natAbs * 2 ^ p) ^ 2`, exponent `h`, and pre-clamped denominator
`d = 2 ^ (if n.size ≤ h then 0 else h)`. When `n.size ≤ h`, the output collapses immediately to
`-1` (for `x < 0`) or `0` without inspecting `d`. -/
private def floorSqrt2Core (x : ℤ) (n h d : ℕ) : ℤ :=
  if n.size ≤ h then
    if x < 0 then -1 else 0
  else
    let q := Nat.sqrt (n / d)
    if x < 0 then
      if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)
    else
      (q : ℤ)

/-- Exact integer floor `⌊(x : ℝ) / (√2) ^ h * 2 ^ p⌋`, computed uniformly for even and odd `h`
with the exponent clamped to `0` whenever `((x.natAbs * 2 ^ p) ^ 2).size ≤ h` so `2 ^ h` is never
computed for out-of-range `h`. -/
private def floorMulTwoPowDivSqrt2 (x : ℤ) (p h : ℕ) : ℤ :=
  let s := x.natAbs * 2 ^ p
  let n := s * s
  floorSqrt2Core x n h (2 ^ (if n.size ≤ h then 0 else h))

private theorem sqrt_div_two_pow_bounds (a p h : ℕ) :
    let n := (a * 2 ^ p) * (a * 2 ^ p)
    let d := 2 ^ h
    let q := Nat.sqrt (n / d)
    let r : ℝ := (a : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p
    (q : ℝ) ≤ r ∧ r < (q : ℝ) + 1 ∧ (q * q * d = n → (q : ℝ) = r) ∧
      (q * q * d ≠ n → (q : ℝ) < r) := by
  intro n d q r
  have hd_pos : 0 < d := Nat.two_pow_pos h
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hr0 : 0 ≤ r := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsq2 : ((Real.sqrt 2) ^ h) ^ 2 = (d : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
    simp [d]
  have hsqrt_pow : Real.sqrt (d : ℝ) = (Real.sqrt 2) ^ h :=
    (Real.sqrt_eq_iff_eq_sq hdR.le (by positivity)).mpr hsq2.symm
  have hq_floor : q = ⌊r⌋₊ := by
    have hbridge := Cslib.ForMathlib.Nat.sqrt_div_eq_floor_div_sqrt (a * 2 ^ p) d
    rw [sq] at hbridge
    refine hbridge.trans ?_
    congr 1
    rw [hsqrt_pow]
    push_cast
    ring
  obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff hr0).mp hq_floor.symm
  have hrsq : r ^ 2 = (n : ℝ) / (d : ℝ) := by
    have hpow : r ^ 2 = ((a : ℝ) * (2 : ℝ) ^ p) ^ 2 / ((Real.sqrt 2) ^ h) ^ 2 := by
      dsimp only [r]
      ring
    rw [hpow, hsq2]
    congr 1
    simp [n, sq]
  refine ⟨hlo, hhi, fun heq => ?_, fun hne => lt_of_le_of_ne hlo fun hqr => hne ?_⟩
  · have hsq : (q : ℝ) ^ 2 = r ^ 2 := by
      rw [hrsq, eq_div_iff hdR.ne']
      exact_mod_cast (show q ^ 2 * d = n by simpa only [sq] using heq)
    nlinarith
  · have hsq : (q : ℝ) ^ 2 * (d : ℝ) = (n : ℝ) := by
      rw [← eq_div_iff hdR.ne', ← hrsq, hqr]
    have hnat : q ^ 2 * d = n := by exact_mod_cast hsq
    simpa only [sq] using hnat

private theorem floorMulTwoPowDivSqrt2_eq_floor (x : ℤ) (p h : ℕ) :
    floorMulTwoPowDivSqrt2 x p h = ⌊(x : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p⌋ := by
  set n := (x.natAbs * 2 ^ p) * (x.natAbs * 2 ^ p)
  set d := 2 ^ h
  set q := Nat.sqrt (n / d)
  set r : ℝ := (x.natAbs : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p
  obtain ⟨hlo, hhi, heq_imp, hne_imp⟩ := sqrt_div_two_pow_bounds x.natAbs p h
  have hdef : floorMulTwoPowDivSqrt2 x p h =
      if x < 0 then (if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)) else (q : ℤ) := by
    change (if n.size ≤ h then (if x < 0 then -1 else 0) else
      let q' := Nat.sqrt (n / 2 ^ (if n.size ≤ h then 0 else h))
      if x < 0 then (if q' * q' * 2 ^ (if n.size ≤ h then 0 else h) = n then -(q' : ℤ)
        else -((q' + 1 : ℕ) : ℤ)) else (q' : ℤ)) = _
    by_cases hle : n.size ≤ h
    · have hlt : n < d :=
        (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
      have hq0 : q = 0 := by simp [q, Nat.div_eq_of_lt hlt]
      by_cases hx : x < 0
      · have hs : 0 < x.natAbs * 2 ^ p :=
          Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_lt hx)) (Nat.two_pow_pos p)
        have hn : 0 ≠ n := (Nat.mul_pos hs hs).ne
        simp [hle, hx, hq0, hn]
      · simp [hle, hx, hq0]
    · simp only [hle, ↓reduceIte, d, q]
  rw [hdef, eq_comm, Int.floor_eq_iff]
  by_cases hx : x < 0
  · have hxR : (x : ℝ) = -(x.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hx, Int.cast_neg, neg_neg]
    have hval : (x : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p = -r := by
      simp only [hxR, r, neg_div, neg_mul]
    rw [hval, ite_eq_left hx]
    by_cases heq : q * q * d = n
    · have hqr : (q : ℝ) = r := heq_imp heq
      rw [ite_eq_left heq, Int.cast_neg, Int.cast_natCast]
      constructor <;> linarith
    · have hqr : (q : ℝ) < r := hne_imp heq
      rw [ite_eq_right heq, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  · have hxR : (x : ℝ) = (x.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hx)]
    rw [hxR, ite_eq_right hx, Int.cast_natCast]
    exact ⟨hlo, hhi⟩

/-! ### Exact `GaussianInt / (√2) ^ h` Amplitudes and Rounding -/

/-- Exact complex amplitude `num / (√2) ^ sqrt2Exp` with Gaussian-integer numerator and natural
power-of-`√2` denominator. -/
structure QIPSqrt2Entry where
  /-- Gaussian-integer numerator. -/
  num : GaussianInt
  /-- Exponent `h` in the denominator `(√2) ^ h`. -/
  sqrt2Exp : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- Right-nested framed binary encoding of `QIPSqrt2Entry`: `num` via `encGaussianInt`, then
`sqrt2Exp` via `encNat`. -/
enc_structure encQIPSqrt2Entry : QIPSqrt2Entry where
  num : encGaussianInt, sqrt2Exp : encNat

/-- Exact complex value `num / (√2) ^ sqrt2Exp` represented by `e`. -/
@[expose] noncomputable def QIPSqrt2Entry.toComplex (e : QIPSqrt2Entry) : ℂ :=
  (e.num : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ^ e.sqrt2Exp

/-- Exact componentwise `2 ^ (-p)` floor rounding of `e.toComplex`, matching the entrywise formula
of `Cslib.Matrix.GaussianDyadic.fpRoundMatrix`. -/
def QIPSqrt2Entry.roundToFp (p : ℕ) (e : QIPSqrt2Entry) : GaussianInt :=
  ⟨floorMulTwoPowDivSqrt2 e.num.re p e.sqrt2Exp,
    floorMulTwoPowDivSqrt2 e.num.im p e.sqrt2Exp⟩

/-- `QIPSqrt2Entry.roundToFp` computes the exact componentwise floor of `e.toComplex * 2 ^ p`. -/
theorem QIPSqrt2Entry.roundToFp_eq (p : ℕ) (e : QIPSqrt2Entry) :
    e.roundToFp p = ⟨⌊e.toComplex.re * (2 : ℝ) ^ p⌋, ⌊e.toComplex.im * (2 : ℝ) ^ p⌋⟩ := by
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ^ e.sqrt2Exp = (((Real.sqrt 2) ^ e.sqrt2Exp : ℝ) : ℂ) :=
    (Complex.ofReal_pow _ _).symm
  have hre : e.toComplex.re = (e.num.re : ℝ) / (Real.sqrt 2) ^ e.sqrt2Exp := by
    rw [QIPSqrt2Entry.toComplex, hden, Complex.div_ofReal_re, GaussianInt.re_toComplex]
  have him : e.toComplex.im = (e.num.im : ℝ) / (Real.sqrt 2) ^ e.sqrt2Exp := by
    rw [QIPSqrt2Entry.toComplex, hden, Complex.div_ofReal_im, GaussianInt.im_toComplex]
  rw [QIPSqrt2Entry.roundToFp, hre, him, floorMulTwoPowDivSqrt2_eq_floor,
    floorMulTwoPowDivSqrt2_eq_floor]

private structure FloorIn where
  x : ℤ
  n : ℕ
  h : ℕ

private enc_structure encFloorIn : FloorIn where
  x : encIntBin, n : encNat, h : encNat

private theorem floorIn_n_size_le (u : FloorIn) : u.n.size ≤ (encFloorIn u).length := by
  enc_len [encFloorIn_apply, encFloorInFields, length_encNat_eq_size]

section RoundingCertificates

open ComputableInPolyTime

attribute [local irreducible] encGaussianInt encNat encIntBin encFloorIn

private theorem floorSqrt2_ps :
    ComputableInPolySpace
      (fun u : FloorIn => floorSqrt2Core u.x u.n u.h (2 ^ (if u.n.size ≤ u.h then 0 else u.h)))
      encFloorIn encIntBin := by
  have hsz : ComputableInPolyTime (fun u : FloorIn => u.n.size) encFloorIn encNat :=
    unary_to_binary.comp (binary_size.comp (by polytime))
  have hclamp : ComputableInPolyTime
      (fun u : FloorIn => if u.n.size ≤ u.h then 0 else u.h) encFloorIn encNat :=
    (binary_le' hsz (encFloorIn_h_polyTime .id')).ite_decide (const 0) (encFloorIn_h_polyTime .id')
  have hnsz : PolyBounded (fun u : FloorIn => (encFloorIn u).length)
      (fun u : FloorIn => u.n.size) := by
    growth_poly [floorIn_n_size_le]
  have hclamp_bd : PolyBounded (fun u : FloorIn => (encFloorIn u).length)
      (fun u : FloorIn => if u.n.size ≤ u.h then 0 else u.h) :=
    hnsz.mono fun u => by split_ifs <;> omega
  have hd := ComputableInPolySpace.twoPow (.of_polyTime hclamp) hclamp_bd
  have hcore : ComputableInPolyTime
      (fun p : FloorIn × ℕ => floorSqrt2Core p.1.x p.1.n p.1.h p.2)
      (encProd encFloorIn encNat) encIntBin := by
    have hu := fst encFloorIn encNat
    have hd' := snd encFloorIn encNat
    have hx := encFloorIn_x_polyTime hu
    have hn := encFloorIn_n_polyTime hu
    have hneg := intBin_isNeg.comp hx
    have hq := binary_sqrt' (binary_div' hn hd')
    have hqZ := intBin_natCast.comp hq
    have hq1Z := intBin_natCast.comp (binary_add' hq (const 1))
    have heq := decide_eq' (binary_mul' (binary_mul' hq hq) hd') hn
    exact (binary_le' (hsz.comp hu) (encFloorIn_h_polyTime hu)).ite_decide
      (hneg.ite_decide (const (-1)) (const 0))
      (hneg.ite_decide (heq.ite_decide (intBin_neg.comp hqZ) (intBin_neg.comp hq1Z)) hqZ)
  exact (ComputableInPolySpace.of_polyTime hcore).comp (ComputableInPolySpace.id'.prod hd)

private theorem floorMulTwoPowDivSqrt2_ps {α : Type} {enc : α ↪ List Bool}
    {x : α → ℤ} {p h : α → ℕ}
    (hx : ComputableInPolySpace x enc encIntBin)
    (htwoP : ComputableInPolySpace (fun a => 2 ^ p a) enc encNat)
    (hh : ComputableInPolySpace h enc encNat) :
    ComputableInPolySpace (fun a => floorMulTwoPowDivSqrt2 (x a) (p a) (h a)) enc encIntBin := by
  have hn_pt : ComputableInPolyTime (fun q : ℤ × ℕ => q.1.natAbs * q.2 * (q.1.natAbs * q.2))
      (encProd encIntBin encNat) encNat := by
    have hs := binary_mul' (intBin_natAbs.comp (fst encIntBin encNat)) (snd encIntBin encNat)
    exact binary_mul' hs hs
  have hn := (ComputableInPolySpace.of_polyTime hn_pt).comp (hx.prod htwoP)
  have hpack : ComputableInPolyTime
      (fun (a, b, c) => FloorIn.mk a b c)
      (encProd encIntBin (encProd encNat encNat)) encFloorIn := by
    polytime
  have hin := (ComputableInPolySpace.of_polyTime hpack).comp (hx.prod (hn.prod hh))
  exact floorSqrt2_ps.comp hin

/-- **Polynomial-space computability of `QIPSqrt2Entry.roundToFp`** for a polynomial-space exact
entry `e` and binary scale `2 ^ p`, with no polynomial value bound on the exponent `sqrt2Exp`. -/
theorem QIPSqrt2Entry.computableInPolySpace_roundToFp {α : Type} {enc : α ↪ List Bool}
    {e : α → QIPSqrt2Entry} {p : α → ℕ}
    (he : ComputableInPolySpace e enc encQIPSqrt2Entry)
    (htwoP : ComputableInPolySpace (fun a => 2 ^ p a) enc encNat) :
    ComputableInPolySpace (fun a => (e a).roundToFp (p a)) enc encGaussianInt := by
  have hnum := (ComputableInPolySpace.of_polyTime (encQIPSqrt2Entry_num_polyTime .id')).comp he
  have hh := (ComputableInPolySpace.of_polyTime (encQIPSqrt2Entry_sqrt2Exp_polyTime .id')).comp he
  have hre := floorMulTwoPowDivSqrt2_ps
    ((ComputableInPolySpace.of_polyTime gaussianInt_re).comp hnum) htwoP hh
  have him := floorMulTwoPowDivSqrt2_ps
    ((ComputableInPolySpace.of_polyTime gaussianInt_im).comp hnum) htwoP hh
  exact (ComputableInPolySpace.of_polyTime
    (gaussianInt_mk (fst encIntBin encIntBin) (snd encIntBin encIntBin))).comp (hre.prod him)

end RoundingCertificates

/-! ### Exact Matrix Entries of `PhaseGateCode` Circuits -/

/-- Exact Gaussian-integer numerator of the `(row, col)` entry of `Circuit.ofPhaseCodes m gs` over
`(√2) ^ PhaseGateCode.entrySqrt2Exp m gs`, obtained by applying `PhaseGateCode.toRealCodes` on
encoding qubit `m` and taking `pathGap` for the real and imaginary branches. -/
@[expose] def PhaseGateCode.entryNum (m : ℕ) (gs : List PhaseGateCode)
    (row col : List Bool) : GaussianInt :=
  let rgs := PhaseGateCode.toRealCodes m gs
  ⟨pathGap rgs (col ++ [false]) (row ++ [false]),
   pathGap rgs (col ++ [false]) (row ++ [true])⟩

/-- Exponent `h` in the exact `(√2) ^ h` denominator of `Circuit.ofPhaseCodes m gs` matrix entries
produced by `PhaseGateCode.toRealCodes` on encoding qubit `m`. -/
@[expose] def PhaseGateCode.entrySqrt2Exp (m : ℕ) (gs : List PhaseGateCode) : ℕ :=
  hadamardCount (PhaseGateCode.toRealCodes m gs)

private theorem ofFn_snoc {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    List.ofFn (Fin.snoc x b) = List.ofFn x ++ [b] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Exactness of `PhaseGateCode.entryNum` and `PhaseGateCode.entrySqrt2Exp`**: for well-formed
phase-gate codes on `m` qubits, every matrix entry of `Circuit.ofPhaseCodes m gs` equals
`entryNum / (√2) ^ entrySqrt2Exp`. -/
theorem PhaseGateCode.matrix_apply_eq_entryNum {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) (row col : Fin m → Bool) :
    ((Circuit.ofPhaseCodes m gs).matrix : Matrix _ _ ℂ) row col =
      (PhaseGateCode.entryNum m gs (List.ofFn row) (List.ofFn col) : ℂ) /
        ((Real.sqrt 2 : ℝ) : ℂ) ^ PhaseGateCode.entrySqrt2Exp m gs := by
  set rgs := PhaseGateCode.toRealCodes m gs
  set z : ℂ := ((Circuit.ofPhaseCodes m gs).matrix : Matrix _ _ ℂ) row col
  have hpart (b : Bool) :
      (if b then z.im else z.re) =
        (pathGap rgs (List.ofFn col ++ [false]) (List.ofFn row ++ [b]) : ℝ) /
          Real.sqrt 2 ^ hadamardCount rgs := by
    have hsim := congrArg (fun ψ : Qubits (m + 1) => ψ.ofLp (Fin.snoc row b))
      ((PhaseGateCode.realSimulates_toRealCodes hgs).run_snoc_false col)
    have hcol_eq : ((Circuit.ofPhaseCodes m gs).run col).ofLp row = z :=
      Circuit.eval_ket_apply _ col row
    rw [realEncode_apply_snoc, hcol_eq] at hsim
    have hrun := run_ofCodes_apply rgs (PhaseGateCode.wellFormed_toRealCodes hgs)
      (Fin.snoc col false) (Fin.snoc row b)
    rw [ofFn_snoc, ofFn_snoc] at hrun
    have hre := congrArg Complex.re (hsim.symm.trans hrun)
    have hlhs : (if b then (z.im : ℂ) else (z.re : ℂ)).re = if b then z.im else z.re := by
      cases b <;> simp
    have hrhs :
        ((pathGap rgs (List.ofFn col ++ [false]) (List.ofFn row ++ [b]) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hadamardCount rgs).re =
        (pathGap rgs (List.ofFn col ++ [false]) (List.ofFn row ++ [b]) : ℝ) *
          (Real.sqrt 2)⁻¹ ^ hadamardCount rgs := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    rw [hre, inv_pow, div_eq_mul_inv]
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ^ PhaseGateCode.entrySqrt2Exp m gs =
      ((Real.sqrt 2 ^ hadamardCount rgs : ℝ) : ℂ) :=
    (Complex.ofReal_pow _ _).symm
  apply Complex.ext
  · rw [hden, Complex.div_ofReal_re, GaussianInt.re_toComplex]
    simpa [PhaseGateCode.entryNum, rgs] using hpart false
  · rw [hden, Complex.div_ofReal_im, GaussianInt.im_toComplex]
    simpa [PhaseGateCode.entryNum, rgs] using hpart true

/-- **Polynomial-space computability of `PhaseGateCode.entryNum`**: when the unary width `m`, gate
list `gs`, and basis words `row`, `col` are computable in polynomial space, `entryNum` is computable
in polynomial space. -/
theorem PhaseGateCode.computableInPolySpace_entryNum {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {gs : α → List PhaseGateCode} {row col : α → List Bool}
    (hm : ComputableInPolySpace m enc encUnary)
    (hgs : ComputableInPolySpace gs enc (encList encPhaseGateCode))
    (hrow : ComputableInPolySpace row enc encBits)
    (hcol : ComputableInPolySpace col enc encBits) :
    ComputableInPolySpace
      (fun a => PhaseGateCode.entryNum (m a) (gs a) (row a) (col a))
      enc encGaussianInt := by
  have hrgs : ComputableInPolySpace (fun a => PhaseGateCode.toRealCodes (m a) (gs a))
      enc (encList encGateCode) :=
    (ComputableInPolySpace.of_polyTime
      (PhaseGateCode.computableInPolyTime_toRealCodes (.fst _ _) (.snd _ _))).comp (hm.prod hgs)
  have hsnoc (b : Bool) : ComputableInPolySpace (fun w : List Bool => w ++ [b]) encBits encBits :=
    .of_polyTime (by polytime)
  have hgap : ComputableInPolySpace
      (fun t : List GateCode × List Bool × List Bool => pathGap t.1 t.2.1 t.2.2)
      (encProd (encList encGateCode) (encProd encBits encBits)) encIntBin :=
    Cslib.Complexity.GapP.computableInPolySpace
      (Cslib.Complexity.pathGap_mem_GapP (by polytime) (by polytime) (by polytime))
  have hcolF := (hsnoc false).comp hcol
  have hcoord (b : Bool) := hgap.comp (hrgs.prod (hcolF.prod ((hsnoc b).comp hrow)))
  have hmk : ComputableInPolySpace (fun z : ℤ × ℤ => (⟨z.1, z.2⟩ : GaussianInt))
      (encProd encIntBin encIntBin) encGaussianInt :=
    .of_polyTime (by polytime)
  exact (hmk.comp ((hcoord false).prod (hcoord true))).congr fun _ => rfl

/-- **Polynomial-space computability of `PhaseGateCode.entrySqrt2Exp`** in unary, for
polynomial-space unary width `m` and gate list `gs`. -/
theorem PhaseGateCode.computableInPolySpace_entrySqrt2Exp {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {gs : α → List PhaseGateCode}
    (hm : ComputableInPolySpace m enc encUnary)
    (hgs : ComputableInPolySpace gs enc (encList encPhaseGateCode)) :
    ComputableInPolySpace
      (fun a => PhaseGateCode.entrySqrt2Exp (m a) (gs a))
      enc encUnary := by
  have hrgs : ComputableInPolySpace (fun a => PhaseGateCode.toRealCodes (m a) (gs a))
      enc (encList encGateCode) :=
    (ComputableInPolySpace.of_polyTime
      (PhaseGateCode.computableInPolyTime_toRealCodes (.fst _ _) (.snd _ _))).comp (hm.prod hgs)
  have hcnt : ComputableInPolyTime (fun l : List GateCode => hadamardCount l)
      (encList encGateCode) encUnary := by
    simp only [hadamardCount_eq_countP]
    polytime
  exact (ComputableInPolySpace.of_polyTime hcnt).comp hrgs

section ExactEntry

attribute [local irreducible] encGaussianInt encNat encIntBin

/-- **Polynomial-space computability of the exact entry** with numerator `PhaseGateCode.entryNum`
and denominator exponent `PhaseGateCode.entrySqrt2Exp`, in the binary encoding of
`QIPSqrt2Entry`. -/
theorem PhaseGateCode.computableInPolySpace_exactEntry {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {gs : α → List PhaseGateCode} {row col : α → List Bool}
    (hm : ComputableInPolySpace m enc encUnary)
    (hgs : ComputableInPolySpace gs enc (encList encPhaseGateCode))
    (hrow : ComputableInPolySpace row enc encBits)
    (hcol : ComputableInPolySpace col enc encBits) :
    ComputableInPolySpace
      (fun a => QIPSqrt2Entry.mk (PhaseGateCode.entryNum (m a) (gs a) (row a) (col a))
        (PhaseGateCode.entrySqrt2Exp (m a) (gs a)))
      enc encQIPSqrt2Entry := by
  have hexp := (ComputableInPolySpace.of_polyTime ComputableInPolyTime.unary_to_binary).comp
    (PhaseGateCode.computableInPolySpace_entrySqrt2Exp hm hgs)
  have hmk : ComputableInPolyTime (fun p : GaussianInt × ℕ => QIPSqrt2Entry.mk p.1 p.2)
      (encProd encGaussianInt encNat) encQIPSqrt2Entry := by
    polytime
  exact (ComputableInPolySpace.of_polyTime hmk).comp
    ((PhaseGateCode.computableInPolySpace_entryNum hm hgs hrow hcol).prod hexp)

end ExactEntry

/-! ### Inline Boundary Witnesses for Guarded Rounding -/

/-- Exact, odd-exponent, guard-brushing (`x = ±1, p = 0, h = 1`), in-range inexact/exact
(`x = -2, p = 0, h ∈ {1, 2}`), and direct `n.size ≤ h` floor-clamp evaluations. -/
private example :
    floorMulTwoPowDivSqrt2 3 1 2 = 3 ∧
    floorMulTwoPowDivSqrt2 (-1) 1 2 = -1 ∧
    floorMulTwoPowDivSqrt2 3 2 3 = 4 ∧
    floorMulTwoPowDivSqrt2 (-3) 2 3 = -5 ∧
    floorMulTwoPowDivSqrt2 1 4 1 = 11 ∧
    floorMulTwoPowDivSqrt2 (-1) 4 1 = -12 ∧
    floorMulTwoPowDivSqrt2 1 0 1 = 0 ∧
    floorMulTwoPowDivSqrt2 (-1) 0 1 = -1 ∧
    floorMulTwoPowDivSqrt2 (-2) 0 1 = -2 ∧
    floorMulTwoPowDivSqrt2 (-2) 0 2 = -1 ∧
    floorMulTwoPowDivSqrt2 0 3 0 = 0 ∧
    floorMulTwoPowDivSqrt2 1 2 20 = 0 ∧
    floorMulTwoPowDivSqrt2 (-1) 2 20 = -1 ∧
    floorSqrt2Core 1 1 1 999 = 0 ∧
    floorSqrt2Core (-1) 1 1 0 = -1 ∧
    floorSqrt2Core 0 0 0 42 = 0 := by
  have hsq (n q : ℕ) (h1 : q * q ≤ n) (h2 : n < (q + 1) * (q + 1)) : Nat.sqrt n = q :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)
  have h0 : Nat.sqrt 0 = 0 := hsq 0 0 (by decide) (by decide)
  have h1 : Nat.sqrt 1 = 1 := hsq 1 1 (by decide) (by decide)
  have h2 : Nat.sqrt 2 = 1 := hsq 2 1 (by decide) (by decide)
  have h9 : Nat.sqrt 9 = 3 := hsq 9 3 (by decide) (by decide)
  have h18 : Nat.sqrt 18 = 4 := hsq 18 4 (by decide) (by decide)
  have h128 : Nat.sqrt 128 = 11 := hsq 128 11 (by decide) (by decide)
  simp only [floorMulTwoPowDivSqrt2, floorSqrt2Core]
  have hs0 : (0 : ℕ).size = 0 := by decide
  have hs1 : (1 : ℕ).size = 1 := by decide
  have hs4 : (4 : ℕ).size = 3 := by decide
  have hs16 : (16 : ℕ).size = 5 := by decide
  have hs36 : (36 : ℕ).size = 6 := by decide
  have hs144 : (144 : ℕ).size = 8 := by decide
  have hs256 : (256 : ℕ).size = 9 := by decide
  norm_num [h0, h1, h2, h9, h18, h128, hs0, hs1, hs4, hs16, hs36, hs144, hs256]

/-- Even, odd, negative (exact and inexact), zero, and large-exponent `roundToFp` evaluations via
`QIPSqrt2Entry.roundToFp_eq`. -/
private example :
    (QIPSqrt2Entry.mk ⟨3, -1⟩ 2).roundToFp 1 = ⟨3, -1⟩ ∧
    (QIPSqrt2Entry.mk ⟨-1, 0⟩ 2).roundToFp 0 = ⟨-1, 0⟩ ∧
    (QIPSqrt2Entry.mk ⟨3, -3⟩ 3).roundToFp 2 = ⟨4, -5⟩ ∧
    (QIPSqrt2Entry.mk ⟨1, -1⟩ 1).roundToFp 4 = ⟨11, -12⟩ ∧
    (QIPSqrt2Entry.mk ⟨1, -1⟩ 20).roundToFp 2 = ⟨0, -1⟩ := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3_lo : (4 : ℝ) < 3 * Real.sqrt 2 := by
    linarith [Real.lt_sqrt_of_sq_lt (show ((4 / 3 : ℝ) ^ 2) < 2 by norm_num)]
  have h3_hi : 3 * Real.sqrt 2 < 5 := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (5 / 3) ^ 2)]
  have h8_lo : (11 : ℝ) < 8 * Real.sqrt 2 := by
    linarith [Real.lt_sqrt_of_sq_lt (show ((11 / 8 : ℝ) ^ 2) < 2 by norm_num)]
  have h8_hi : 8 * Real.sqrt 2 < 12 := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (12 / 8) ^ 2)]
  have hcube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq]
  have h20 : (Real.sqrt 2) ^ 20 = 1024 := by
    rw [show (Real.sqrt 2) ^ 20 = ((Real.sqrt 2) ^ 2) ^ 10 by ring, hsq]
    norm_num
  have h3_val : (3 : ℝ) * 2 ^ 2 / (Real.sqrt 2) ^ 3 = 3 * Real.sqrt 2 := by
    rw [hcube]
    field_simp
    exact hsq.symm
  have h1_val : (1 : ℝ) * 2 ^ 4 / (Real.sqrt 2) ^ 1 = 8 * Real.sqrt 2 := by
    rw [pow_one]
    field_simp
    rw [hsq]
    norm_num
  have hre_im (a b : ℤ) (h p : ℕ) :
      (QIPSqrt2Entry.mk ⟨a, b⟩ h).roundToFp p =
        ⟨⌊(a : ℝ) * (2 : ℝ) ^ p / (Real.sqrt 2) ^ h⌋,
         ⌊(b : ℝ) * (2 : ℝ) ^ p / (Real.sqrt 2) ^ h⌋⟩ := by
    rw [QIPSqrt2Entry.roundToFp_eq, QIPSqrt2Entry.toComplex, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.div_ofReal_im, GaussianInt.re_toComplex,
      GaussianInt.im_toComplex, div_mul_eq_mul_div, div_mul_eq_mul_div]
  simp only [hre_im]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> rw [Int.floor_eq_iff] <;> push_cast
  · rw [hsq]
    norm_num
  · rw [hsq]
    norm_num
  · rw [hsq]
    norm_num
  · rw [hsq]
    norm_num
  · rw [h3_val]
    constructor <;> linarith
  · rw [show (-3 : ℝ) * 2 ^ 2 / (Real.sqrt 2) ^ 3 = -(3 * Real.sqrt 2) by
      rw [← h3_val]
      ring]
    constructor <;> linarith
  · rw [h1_val]
    constructor <;> linarith
  · rw [show (-1 : ℝ) * 2 ^ 4 / (Real.sqrt 2) ^ 1 = -(8 * Real.sqrt 2) by
      rw [← h1_val]
      ring]
    constructor <;> linarith
  · rw [h20]
    norm_num
  · rw [h20]
    norm_num

end Cslib.Quantum
