/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.BooleanAnalysis.SparseEquations
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.Jet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Univariate integer polynomial and 1D `z`-jet primitives in polynomial time

Executable univariate polynomial and truncated 1D `z`-jet operations over low-first integer
coefficient lists (`Cslib.polyAdd`, `Cslib.cauchyCoeff`, `Cslib.mulZJet`, `Cslib.polyMul`,
`Cslib.truncZJet`, `Cslib.powZJet`, `Cslib.divModByH`), together with coefficient `ℓ₁`-norm bounds
(`Cslib.polyNorm1`), shared `encList encIntBin` encoding-length bounds, and compositional
`@[fun_prop]` multi-tape `ComputableInPolyTime` certificates.

## Main definitions

* `Cslib.polyNorm1`: `ℓ₁`-norm `∑ |c_i|` of an integer coefficient list.
* `Cslib.DivModByHResult`, `Cslib.encDivModByHResult`: monic-division result/state record for
  division by `Y^2 - Y` and its `enc_structure` binary-integer encoding.
* `Cslib.polyAdd`, `Cslib.cauchyCoeff`, `Cslib.mulZJet`, `Cslib.polyMul`, `Cslib.truncZJet`,
  `Cslib.powZJet`, `Cslib.divModByH`: executable univariate polynomial and 1D `z`-jet operations.
* `Cslib.mulZJetImpl`, `Cslib.powZJetImpl`: array-backed `O(J^2)` and repeated-squaring
  `O(J^2 log (s + 1))` compiler implementations of `mulZJet` and `powZJet`.

## Main results

* `Cslib.ofCoeffList_polyAdd`, `Cslib.ofCoeffList_polyMul`, `Cslib.getD_mulZJet_of_lt`,
  `Cslib.getD_powZJet_of_lt`, `Cslib.divByMonic_and_modByMonic_hPoly_ofCoeffList`: exact bridges
  to `Polynomial.ofCoeffList` and monic division by `Polynomial.hPoly = X ^ 2 - X`.
* `Cslib.polyNorm1_polyAdd_le`, `Cslib.polyNorm1_mulZJet_le`, `Cslib.polyNorm1_polyMul_le`,
  `Cslib.polyNorm1_powZJet_le`, `Cslib.polyNorm1_divModByH_quot_le`: `ℓ₁`-norm bounds.
* `Cslib.length_encList_encIntBin_le_of_natAbs_le`,
  `Cslib.length_encList_encIntBin_le_of_polyNorm1_le`,
  `Cslib.polyNorm1_take_reverse_le_two_pow_encList`:
  shared encoding-length bounds reused by `ParityFactorEval` and `SparseMonomialJet`.
* `Cslib.computableInPolyTime_polyAdd`, `Cslib.computableInPolyTime_cauchyCoeff`,
  `Cslib.computableInPolyTime_mulZJet`, `Cslib.computableInPolyTime_polyMul`,
  `Cslib.computableInPolyTime_divModByH`, `Cslib.computableInPolyTime_truncZJet`,
  `Cslib.computableInPolyTime_powZJet`, `Cslib.singleton_intBin_polytime`: plain polynomial-time
  certificates.
* `Cslib.mulZJet_eq_mulZJetImpl`, `Cslib.powZJet_eq_powZJetImpl`: proved `@[csimp]` compiler
  replacements for `mulZJet` and `powZJet`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix B.1–B.2.
-/

public section

namespace Cslib

open Polynomial Turing.MultiTapeTM
open ForMathlib.Polynomial.CoeffList (mulJet truncJet)

/-! ### Coefficient `ℓ₁`-norms and shared encoding-length bounds -/

/-- The `ℓ₁`-norm `∑_i |c_i|` of an integer coefficient list. -/
@[expose] def polyNorm1 (p : List ℤ) : ℕ := (p.map Int.natAbs).sum

/-- `polyNorm1` of the empty coefficient list is `0`. -/
@[simp] theorem polyNorm1_nil : polyNorm1 [] = 0 := rfl

/-- `polyNorm1` of `c :: p` adds `c.natAbs` to `polyNorm1 p`. -/
@[simp] theorem polyNorm1_cons (c : ℤ) (p : List ℤ) :
    polyNorm1 (c :: p) = c.natAbs + polyNorm1 p := rfl

/-- `polyNorm1` is additive across list concatenation. -/
@[simp] theorem polyNorm1_append (p q : List ℤ) :
    polyNorm1 (p ++ q) = polyNorm1 p + polyNorm1 q := by
  simp only [polyNorm1, List.map_append, List.sum_append]

/-- Reversing a coefficient list preserves `polyNorm1`. -/
theorem polyNorm1_reverse (p : List ℤ) : polyNorm1 p.reverse = polyNorm1 p := by
  simp only [polyNorm1, List.map_reverse, List.sum_reverse]

/-- Taking a prefix does not increase `polyNorm1`. -/
theorem polyNorm1_take_le (p : List ℤ) (n : ℕ) : polyNorm1 (p.take n) ≤ polyNorm1 p := by
  rw [polyNorm1, polyNorm1, List.map_take]
  have h := List.monotone_sum_take (p.map Int.natAbs) (le_max_left n (p.map Int.natAbs).length)
  dsimp only at h
  rwa [List.take_of_length_le (le_max_right n _)] at h

/-- Every coefficient `z ∈ p` has `z.natAbs ≤ polyNorm1 p`. -/
theorem natAbs_mem_le_polyNorm1 {p : List ℤ} {z : ℤ} (hz : z ∈ p) : z.natAbs ≤ polyNorm1 p :=
  List.le_sum_of_mem (List.mem_map_of_mem hz)

/-- The magnitude of a list sum is bounded by `polyNorm1`. -/
theorem natAbs_sum_le_polyNorm1 (p : List ℤ) : p.sum.natAbs ≤ polyNorm1 p :=
  List.le_sum_of_subadditive Int.natAbs Int.natAbs_zero.le Int.natAbs_add_le p

/-- Uniform entrywise magnitude bound `B` implies `polyNorm1 p ≤ p.length * B`. -/
theorem polyNorm1_le_length_mul {p : List ℤ} {B : ℕ} (h : ∀ z ∈ p, z.natAbs ≤ B) :
    polyNorm1 p ≤ p.length * B := by
  have hmem : ∀ x ∈ p.map Int.natAbs, x ≤ B := fun _ hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact h z hz
  simpa only [polyNorm1, List.length_map, smul_eq_mul] using
    List.sum_le_length_nsmul (p.map Int.natAbs) B hmem

/-- `polyNorm1 l` is bounded exponentially in `(encList encIntBin l).length`. -/
theorem polyNorm1_le_two_pow_encList (l : List ℤ) :
    polyNorm1 l ≤ 2 ^ (2 * (encList encIntBin l).length) := by
  set L := (encList encIntBin l).length
  have helem (z : ℤ) (hz : z ∈ l) : z.natAbs ≤ 2 ^ L := by
    have hmem := length_le_encList_of_mem encIntBin hz
    rw [length_encIntBin] at hmem
    exact (Nat.size_le.mp (by omega : z.natAbs.size ≤ L)).le
  calc polyNorm1 l ≤ l.length * 2 ^ L := polyNorm1_le_length_mul helem
    _ ≤ L * 2 ^ L := Nat.mul_le_mul_right _ (length_le_length_encList encIntBin l)
    _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * L) := by
      rw [← pow_add]
      congr 1
      omega

/-- Entrywise magnitude bound `z.natAbs ≤ 2 ^ e` bounds `(encList encIntBin l).length`. -/
theorem length_encList_encIntBin_le_of_natAbs_le {l : List ℤ} {e : ℕ}
    (h : ∀ z ∈ l, z.natAbs ≤ 2 ^ e) :
    (encList encIntBin l).length ≤ l.length * (2 * (e + 2) + 1) :=
  length_encList_le encIntBin l fun z hz => length_encIntBin_le_of_natAbs_le (h z hz)

/-- Norm bound `polyNorm1 l ≤ 2 ^ e` bounds `(encList encIntBin l).length`. -/
theorem length_encList_encIntBin_le_of_polyNorm1_le {l : List ℤ} {e : ℕ}
    (h : polyNorm1 l ≤ 2 ^ e) :
    (encList encIntBin l).length ≤ l.length * (2 * (e + 2) + 1) :=
  length_encList_encIntBin_le_of_natAbs_le fun _ hz => (natAbs_mem_le_polyNorm1 hz).trans h

/-- Any prefix of `l.reverse` has `polyNorm1` at most `2 ^ (2 * (encList encIntBin l).length)`. -/
theorem polyNorm1_take_reverse_le_two_pow_encList (l : List ℤ) (i : ℕ) :
    polyNorm1 (l.reverse.take i) ≤ 2 ^ (2 * (encList encIntBin l).length) :=
  ((polyNorm1_take_le l.reverse i).trans_eq (polyNorm1_reverse l)).trans
    (polyNorm1_le_two_pow_encList l)

/-! ### Univariate polynomial and 1D `z`-jet primitives -/

/-- Addition of univariate integer polynomials represented by low-first coefficient lists. -/
@[expose] def polyAdd (p q : List ℤ) : List ℤ :=
  (List.range (max p.length q.length)).map fun i => p.getD i 0 + q.getD i 0

/-- The `k`-th Cauchy-product coefficient `∑_{i ≤ k} p_i q_{k - i}`. -/
@[expose] def cauchyCoeff (p q : List ℤ) (k : ℕ) : ℤ :=
  ForMathlib.Polynomial.CoeffList.cauchyCoeff p q k

/-- 1D truncated `z`-jet Cauchy product `(u · v) mod z^J` of length `J`. -/
@[expose] def mulZJet (J : ℕ) (u v : List ℤ) : List ℤ := mulJet J u v

private def cauchyArrLoop (ua va : Array ℤ) (k hi : ℕ) (hhiU : hi ≤ ua.size)
    (hhiK : hi ≤ k + 1) (i : ℕ) (hiLo : k + 1 - va.size ≤ i) (acc : ℤ) : ℤ :=
  if h : i < hi then
    cauchyArrLoop ua va k hi hhiU hhiK (i + 1) (by omega)
      (acc + ua[i]'(by omega) * va[k - i]'(by omega))
  else
    acc
termination_by hi - i

private def cauchyArr (ua va : Array ℤ) (k : ℕ) : ℤ :=
  cauchyArrLoop ua va k (min (k + 1) ua.size) (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    (k + 1 - va.size) le_rfl 0

private def mulZJetArrLoop (J : ℕ) (ua va : Array ℤ) (k : ℕ) (acc : Array ℤ) : Array ℤ :=
  if k < J then
    mulZJetArrLoop J ua va (k + 1) (acc.push (cauchyArr ua va k))
  else
    acc
termination_by J - k

private def mulZJetArr (J : ℕ) (ua va : Array ℤ) : Array ℤ :=
  mulZJetArrLoop J ua va 0 (Array.emptyWithCapacity J)

/-- `O(J^2)` array-backed compiler implementation of `mulZJet`. -/
def mulZJetImpl (J : ℕ) (u v : List ℤ) : List ℤ :=
  if J = 0 then [] else (mulZJetArr J (u.take J).toArray (v.take J).toArray).toList

private lemma cauchyArrLoop_eq (ua va : Array ℤ) (k hi : ℕ) (hhiU : hi ≤ ua.size)
    (hhiK : hi ≤ k + 1) (i : ℕ) (hiLo : k + 1 - va.size ≤ i) (acc : ℤ) :
    cauchyArrLoop ua va k hi hhiU hhiK i hiLo acc =
      acc + ((List.range' i (hi - i)).map fun j =>
        ua.toList.getD j 0 * va.toList.getD (k - j) 0).sum := by
  unfold cauchyArrLoop
  split_ifs with h
  · have hsub : hi - i = (hi - (i + 1)) + 1 := by omega
    have hu : ua[i]'(by omega) = ua.toList.getD i 0 := by
      rw [← Array.getElem_toList,
        ← List.getD_eq_getElem _ _ (by simp only [Array.length_toList]; omega)]
    have hv : va[k - i]'(by omega) = va.toList.getD (k - i) 0 := by
      rw [← Array.getElem_toList,
        ← List.getD_eq_getElem _ _ (by simp only [Array.length_toList]; omega)]
    rw [cauchyArrLoop_eq ua va k hi hhiU hhiK (i + 1) (by omega), hsub, List.range'_succ,
      List.map_cons, List.sum_cons, hu, hv, add_assoc]
  · have hsub : hi - i = 0 := by omega
    simp only [hsub, List.range'_zero, List.map_nil, List.sum_nil, add_zero]
termination_by hi - i

private lemma cauchyArr_eq_cauchyCoeff (ua va : Array ℤ) (k : ℕ) :
    cauchyArr ua va k = ForMathlib.Polynomial.CoeffList.cauchyCoeff ua.toList va.toList k := by
  set lo := k + 1 - va.size
  set hi := min (k + 1) ua.size
  set f : ℕ → ℤ := fun j => ua.toList.getD j 0 * va.toList.getD (k - j) 0
  have hzero_lo : ((List.range' 0 (min lo hi)).map f).sum = 0 := by
    apply List.sum_eq_zero
    intro _ hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'] at hj
    have hv : va.toList.getD (k - j) 0 = 0 :=
      List.getD_eq_default _ _ (by simp only [Array.length_toList]; omega)
    simp only [f, hv, mul_zero]
  have hzero_hi : ((List.range' hi (k + 1 - hi)).map f).sum = 0 := by
    apply List.sum_eq_zero
    intro _ hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'] at hj
    have hu : ua.toList.getD j 0 = 0 :=
      List.getD_eq_default _ _ (by simp only [Array.length_toList]; omega)
    simp only [f, hu, zero_mul]
  have hmid : List.range' (min lo hi) (hi - min lo hi) = List.range' lo (hi - lo) := by
    by_cases hle : lo ≤ hi
    · rw [Nat.min_eq_left hle]
    · simp only [Nat.min_eq_right (Nat.le_of_not_le hle), Nat.sub_self,
        show hi - lo = 0 by omega, List.range'_zero]
  have hsplit : List.range (k + 1) =
      List.range' 0 (min lo hi) ++ List.range' lo (hi - lo) ++ List.range' hi (k + 1 - hi) := by
    rw [List.range_eq_range',
      show k + 1 = (min lo hi + (hi - min lo hi)) + (k + 1 - hi) by omega,
      ← List.range'_append_1, ← List.range'_append_1, Nat.zero_add, Nat.zero_add,
      show min lo hi + (hi - min lo hi) = hi by omega, Nat.add_sub_cancel_left, hmid]
  rw [cauchyArr, cauchyArrLoop_eq, zero_add, ForMathlib.Polynomial.CoeffList.cauchyCoeff, hsplit]
  simp only [List.map_append, List.sum_append, hzero_lo, hzero_hi, zero_add, add_zero, f, lo, hi]

private lemma toList_mulZJetArrLoop (J : ℕ) (ua va : Array ℤ) (k : ℕ) (acc : Array ℤ) :
    (mulZJetArrLoop J ua va k acc).toList =
      acc.toList ++
        (List.range' k (J - k)).map
          (ForMathlib.Polynomial.CoeffList.cauchyCoeff ua.toList va.toList) := by
  unfold mulZJetArrLoop
  split_ifs with h
  · have hsub : J - k = (J - (k + 1)) + 1 := by omega
    rw [toList_mulZJetArrLoop J ua va (k + 1), Array.toList_push, cauchyArr_eq_cauchyCoeff, hsub,
      List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append]
  · have hsub : J - k = 0 := by omega
    simp only [hsub, List.range'_zero, List.map_nil, List.append_nil]
termination_by J - k

private lemma toList_mulZJetArr (J : ℕ) (ua va : Array ℤ) :
    (mulZJetArr J ua va).toList = mulZJet J ua.toList va.toList := by
  rw [mulZJetArr, toList_mulZJetArrLoop, Array.emptyWithCapacity_eq, Array.toList_empty,
    List.nil_append, Nat.sub_zero, ← List.range_eq_range', mulZJet, mulJet]

/-- Proved compiler replacement of `mulZJet` by the `O(J^2)` array-backed `mulZJetImpl`. -/
@[csimp] theorem mulZJet_eq_mulZJetImpl : @mulZJet = @mulZJetImpl := by
  funext J u v
  rw [mulZJetImpl]
  by_cases hJ : J = 0
  · subst hJ
    simp only [↓reduceIte, mulZJet, mulJet, List.range_zero, List.map_nil]
  · rw [ite_eq_right hJ, toList_mulZJetArr, List.toList_toArray, List.toList_toArray,
      mulZJet, mulJet]
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [ForMathlib.Polynomial.CoeffList.cauchyCoeff]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hu : (u.take J).getD i 0 = u.getD i 0 := by
      simpa only [List.drop_zero, zero_add] using List.getD_take_drop u 0 (by omega) 0
    have hv : (v.take J).getD (k - i) 0 = v.getD (k - i) 0 := by
      simpa only [List.drop_zero, zero_add] using List.getD_take_drop v 0 (by omega) 0
    rw [hu, hv]

/-- Multiplication of univariate integer polynomials represented by low-first coefficient lists. -/
@[expose] def polyMul (p q : List ℤ) : List ℤ := mulZJet (p.length + q.length) p q

/-- Truncate or zero-pad a 1D integer `z`-jet to length `J`. -/
@[expose] def truncZJet (J : ℕ) (u : List ℤ) : List ℤ := truncJet J u

/-- 1D truncated `z`-jet power `u^s mod z^J` of length `J`. -/
@[expose] def powZJet (J : ℕ) (u : List ℤ) (s : ℕ) : List ℤ := (mulZJet J u)^[s] (truncZJet J [1])

/-- Result (and Horner fold state) of monic division of a univariate integer polynomial by
`h(Y) = Y^2 - Y`: low-first quotient coefficient list `quot` together with the constant term
`remConst` and linear coefficient `remLin` of the linear remainder `remConst + remLin * Y`. -/
@[ext]
structure DivModByHResult : Type where
  /-- Low-first integer coefficient list of the quotient polynomial. -/
  quot : List ℤ
  /-- Constant term `a` of the linear remainder `a + b Y`. -/
  remConst : ℤ
  /-- Linear coefficient `b` of the linear remainder `a + b Y`. -/
  remLin : ℤ

@[expose] section

deriving instance DecidableEq for DivModByHResult

end

/-- Binary-integer encoding of `DivModByHResult`: `quot`, `remConst`, and `remLin` in declaration
order under `encList encIntBin`, `encIntBin`, and `encIntBin`, with `quot` and `remConst` framed. -/
enc_structure encDivModByHResult : DivModByHResult where
  quot : (encList encIntBin),
  remConst : encIntBin,
  remLin : encIntBin

/-- Single Horner-division step for monic division by `Y^2 - Y`. -/
@[expose] def ParityFactorEval.divModByHStep (state : DivModByHResult) (c : ℤ) :
    DivModByHResult :=
  { quot := state.remLin :: state.quot
    remConst := c
    remLin := state.remConst + state.remLin }

/-- Monic division of `p` by `h(Y) = Y^2 - Y` returning the quotient coefficient list and linear
remainder `remConst + remLin * Y`. -/
@[expose] def divModByH (p : List ℤ) : DivModByHResult :=
  p.reverse.foldl ParityFactorEval.divModByHStep { quot := [], remConst := 0, remLin := 0 }

/-- Indexing into `truncZJet J u` below `J` agrees with `u.getD j 0`. -/
theorem getD_truncZJet_of_lt {J j : ℕ} (hj : j < J) (u : List ℤ) :
    (truncZJet J u).getD j 0 = u.getD j 0 :=
  List.getD_map_range _ 0 hj

/-- Entrywise `getD` specification of `polyAdd`. -/
theorem getD_polyAdd (p q : List ℤ) (i : ℕ) :
    (polyAdd p q).getD i 0 = p.getD i 0 + q.getD i 0 := by
  by_cases hi : i < max p.length q.length
  · exact List.getD_map_range _ 0 hi
  · have hlen : (polyAdd p q).length ≤ i := by
      simp only [polyAdd, List.length_map, List.length_range]
      omega
    rw [List.getD_eq_default _ _ hlen, List.getD_eq_default p _ (by omega),
      List.getD_eq_default q _ (by omega), add_zero]

/-- `polyAdd` represents polynomial addition under `Polynomial.ofCoeffList`. -/
theorem ofCoeffList_polyAdd (p q : List ℤ) :
    ofCoeffList (polyAdd p q) = ofCoeffList p + ofCoeffList q := by
  ext i
  simp only [coeff_ofCoeffList, coeff_add, getD_polyAdd]

/-- Triangle inequality for `polyNorm1` of `polyAdd`. -/
theorem polyNorm1_polyAdd_le (p q : List ℤ) :
    polyNorm1 (polyAdd p q) ≤ polyNorm1 p + polyNorm1 q := by
  simp only [polyNorm1, ← Polynomial.coeffNorm1_ofCoeffList, ofCoeffList_polyAdd]
  exact coeffNorm1_add_le _ _

/-- `mulZJet J u v` has length `J`. -/
@[simp] theorem length_mulZJet (J : ℕ) (u v : List ℤ) : (mulZJet J u v).length = J :=
  ForMathlib.Polynomial.CoeffList.length_mulJet J u v

/-- `truncZJet J u` has length `J`. -/
@[simp] theorem length_truncZJet (J : ℕ) (u : List ℤ) : (truncZJet J u).length = J :=
  ForMathlib.Polynomial.CoeffList.length_truncJet J u

/-- `powZJet J u s` has length `J`. -/
@[simp] theorem length_powZJet (J : ℕ) (u : List ℤ) (s : ℕ) : (powZJet J u s).length = J := by
  induction s with
  | zero => simp only [powZJet, Function.iterate_zero, id_eq, length_truncZJet]
  | succ s _ => simp only [powZJet, Function.iterate_succ_apply', length_mulZJet]

/-- Below `J`, `ofCoeffList (mulZJet J u v)` has the same coefficients as
`ofCoeffList u * ofCoeffList v`. -/
theorem coeff_ofCoeffList_mulZJet {J j : ℕ} (hj : j < J) (u v : List ℤ) :
    (ofCoeffList (mulZJet J u v)).coeff j = (ofCoeffList u * ofCoeffList v).coeff j := by
  rw [coeff_ofCoeffList, mulZJet, mulJet, List.getD_map_range _ 0 hj,
    ForMathlib.Polynomial.CoeffList.cauchyCoeff_eq]

/-- Coefficient specification of `mulZJet` on degree-`< J` prefixes. -/
theorem getD_mulZJet_of_lt {J j : ℕ} (hj : j < J) (u v : List ℤ) :
    (mulZJet J u v).getD j 0 = (ofCoeffList (u.take J) * ofCoeffList (v.take J)).coeff j := by
  rw [← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet hj, Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have := Finset.mem_antidiagonal.mp hkl
  simp only [coeff_ofCoeffList]
  have hu : (u.take J).getD kl.1 0 = u.getD kl.1 0 := by
    simpa only [List.drop_zero, zero_add] using List.getD_take_drop u 0 (by omega) 0
  have hv : (v.take J).getD kl.2 0 = v.getD kl.2 0 := by
    simpa only [List.drop_zero, zero_add] using List.getD_take_drop v 0 (by omega) 0
  rw [hu, hv]

/-- `polyMul` represents polynomial multiplication under `Polynomial.ofCoeffList`. -/
theorem ofCoeffList_polyMul (p q : List ℤ) :
    ofCoeffList (polyMul p q) = ofCoeffList p * ofCoeffList q := by
  by_cases h : p.length + q.length = 0
  · obtain ⟨rfl, rfl⟩ : p = [] ∧ q = [] := by simpa using h
    simp [polyMul, mulZJet, mulJet]
  refine ForMathlib.Polynomial.CoeffList.ofCoeffList_mulJet (J := p.length + q.length)
    rfl rfl (natDegree_mul_le.trans_lt ?_)
  have := natDegree_ofCoeffList_le p
  have := natDegree_ofCoeffList_le q
  omega

/-- Submultiplicativity of `polyNorm1` under truncated `z`-jet multiplication `mulZJet`. -/
theorem polyNorm1_mulZJet_le (J : ℕ) (u v : List ℤ) :
    polyNorm1 (mulZJet J u v) ≤ polyNorm1 (u.take J) * polyNorm1 (v.take J) := by
  rw [polyNorm1, ← List.sum_range_getD_eq_sum_map _ 0 Int.natAbs, length_mulZJet, polyNorm1,
    polyNorm1, ← Polynomial.coeffNorm1_ofCoeffList (u.take J),
    ← Polynomial.coeffNorm1_ofCoeffList (v.take J)]
  refine le_trans (Finset.sum_congr rfl (fun j hj =>
    congrArg Int.natAbs (getD_mulZJet_of_lt (Finset.mem_range.mp hj) u v))).le ?_
  exact (sum_natAbs_coeff_le_coeffNorm1 _ _).trans (coeffNorm1_mul_le _ _)

/-- Submultiplicativity of `polyNorm1` under `polyMul`. -/
theorem polyNorm1_polyMul_le (p q : List ℤ) :
    polyNorm1 (polyMul p q) ≤ polyNorm1 p * polyNorm1 q :=
  (polyNorm1_mulZJet_le _ p q).trans
    (Nat.mul_le_mul (polyNorm1_take_le p _) (polyNorm1_take_le q _))

/-- `truncZJet J u` represents `u.take J` under `Polynomial.ofCoeffList`. -/
theorem ofCoeffList_truncZJet (J : ℕ) (u : List ℤ) :
    ofCoeffList (truncZJet J u) = ofCoeffList (u.take J) := by
  ext k
  rw [coeff_ofCoeffList, coeff_ofCoeffList]
  by_cases hk : k < J
  · rw [getD_truncZJet_of_lt hk]
    simpa only [List.drop_zero, zero_add] using (List.getD_take_drop u 0 hk 0).symm
  · rw [List.getD_eq_default (truncZJet J u) _ (by rw [length_truncZJet]; omega),
      List.getD_eq_default (u.take J) _ (by simp only [List.length_take]; omega)]

/-- Polynomial multiplication preserves coefficient equality below degree `J`. -/
theorem coeff_eq_below_mul {P₁ P₂ Q₁ Q₂ : ℤ[X]} {J : ℕ}
    (h1 : ∀ i < J, P₁.coeff i = Q₁.coeff i) (h2 : ∀ i < J, P₂.coeff i = Q₂.coeff i) :
    ∀ j < J, (P₁ * P₂).coeff j = (Q₁ * Q₂).coeff j := by
  intro j hj
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have := Finset.mem_antidiagonal.mp hkl
  rw [h1 kl.1 (by omega), h2 kl.2 (by omega)]

/-- Coefficient specification of `powZJet` on degree-`< J` prefixes. -/
theorem getD_powZJet_of_lt {J j : ℕ} (hj : j < J) (u : List ℤ) (s : ℕ) :
    (powZJet J u s).getD j 0 = (ofCoeffList (u.take J) ^ s).coeff j := by
  revert j
  induction s with
  | zero =>
    intro j hj
    have h1 : ofCoeffList ([1] : List ℤ) = 1 := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one]
    have htake : ([1] : List ℤ).take J = [1] :=
      List.take_of_length_le (by simp only [List.length_singleton]; omega)
    simpa only [powZJet, Function.iterate_zero, id_eq, pow_zero, ← coeff_ofCoeffList,
      ofCoeffList_truncZJet, htake] using congrArg (fun P => P.coeff j) h1
  | succ s ih =>
    intro j hj
    rw [show powZJet J u (s + 1) = mulZJet J u (powZJet J u s) from
      Function.iterate_succ_apply' (mulZJet J u) s (truncZJet J [1]), getD_mulZJet_of_lt hj,
      List.take_of_length_le (l := powZJet J u s) (by rw [length_powZJet]), pow_succ']
    exact coeff_eq_below_mul (fun _ _ => rfl) (fun i hi => by rw [coeff_ofCoeffList, ih hi]) j hj

/-- `truncZJet` preserves the prefix `ℓ₁`-norm. -/
theorem polyNorm1_truncZJet (J : ℕ) (u : List ℤ) :
    polyNorm1 (truncZJet J u) = polyNorm1 (u.take J) := by
  rw [polyNorm1, polyNorm1, ← Polynomial.coeffNorm1_ofCoeffList, ofCoeffList_truncZJet,
    Polynomial.coeffNorm1_ofCoeffList]

/-- Powering bound for `powZJet` under `polyNorm1`. -/
theorem polyNorm1_powZJet_le (J : ℕ) (u : List ℤ) (s : ℕ) :
    polyNorm1 (powZJet J u s) ≤ (polyNorm1 (u.take J)) ^ s := by
  induction s with
  | zero =>
    rw [powZJet, Function.iterate_zero, id_eq, polyNorm1_truncZJet, pow_zero]
    exact (polyNorm1_take_le [1] J).trans (by simp)
  | succ s ih =>
    simp only [powZJet, Function.iterate_succ_apply'] at ih ⊢
    exact (polyNorm1_mulZJet_le _ _ _).trans
      ((Nat.mul_le_mul_left _ ((polyNorm1_take_le _ J).trans ih)).trans_eq (pow_succ' _ s).symm)

/-- Polynomial division identity for `divModByH` dividing by `X^2 - X`. -/
theorem ofCoeffList_divModByH (p : List ℤ) :
    ofCoeffList p =
      ofCoeffList (divModByH p).quot * (X ^ 2 - X) +
        (C (divModByH p).remConst + C (divModByH p).remLin * X) := by
  induction p with
  | nil => simp only [divModByH, List.reverse_nil, List.foldl_nil, ofCoeffList_nil, zero_mul,
      map_zero, add_zero]
  | cons c rest ih =>
    have hcons : divModByH (c :: rest) = ParityFactorEval.divModByHStep (divModByH rest) c := by
      simp only [divModByH, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ofCoeffList_cons, hcons, ParityFactorEval.divModByHStep, ofCoeffList_cons, ih]
    simp only [map_add]
    ring

private lemma foldl_divModByHStep_bounds (w : List ℤ) :
    let s := w.foldl ParityFactorEval.divModByHStep { quot := [], remConst := 0, remLin := 0 }
    s.quot.length = w.length ∧ s.remConst.natAbs + s.remLin.natAbs ≤ polyNorm1 w ∧
      ∀ z ∈ s.quot, z.natAbs ≤ polyNorm1 w := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Int.natAbs_zero, add_zero, polyNorm1_nil, le_rfl,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self]
  | append_singleton u c ih =>
    rcases ih with ⟨hlen, hrem, hq⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ParityFactorEval.divModByHStep,
      List.length_cons, List.length_append, List.length_nil, polyNorm1_append, polyNorm1_cons,
      polyNorm1_nil, add_zero]
    have hadd := Int.natAbs_add_le
      (u.foldl ParityFactorEval.divModByHStep { quot := [], remConst := 0, remLin := 0 }).remConst
      (u.foldl ParityFactorEval.divModByHStep { quot := [], remConst := 0, remLin := 0 }).remLin
    refine ⟨by omega, by omega, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hmem
    · omega
    · have := hq z hmem
      omega

/-- Quotient length invariant of `divModByH`. -/
@[simp] theorem length_divModByH_quot (p : List ℤ) : (divModByH p).quot.length = p.length := by
  simpa only [divModByH, List.length_reverse] using (foldl_divModByHStep_bounds p.reverse).1

/-- Linear remainder magnitude bound for `divModByH` ([OpenAI2026ETH], Lemma B.1). -/
theorem natAbs_divModByH_rem_le (p : List ℤ) :
    (divModByH p).remConst.natAbs ≤ polyNorm1 p ∧
      (divModByH p).remLin.natAbs ≤ polyNorm1 p := by
  have h := (foldl_divModByHStep_bounds p.reverse).2.1
  rw [polyNorm1_reverse] at h
  change (divModByH p).remConst.natAbs + (divModByH p).remLin.natAbs ≤ polyNorm1 p at h
  omega

/-- Quotient `ℓ₁`-norm bound for `divModByH` ([OpenAI2026ETH], Lemma B.1). -/
theorem polyNorm1_divModByH_quot_le (p : List ℤ) :
    polyNorm1 (divModByH p).quot ≤ p.length * polyNorm1 p := by
  have hmem : ∀ z ∈ (divModByH p).quot, z.natAbs ≤ polyNorm1 p := fun z hz => by
    have h := (foldl_divModByHStep_bounds p.reverse).2.2 z hz
    rwa [polyNorm1_reverse] at h
  simpa only [length_divModByH_quot] using polyNorm1_le_length_mul hmem

/-- `divModByH` computes the exact monic quotient and remainder on division by
`Polynomial.hPoly = X ^ 2 - X`. -/
theorem divByMonic_and_modByMonic_hPoly_ofCoeffList (p : List ℤ) :
    ofCoeffList p /ₘ hPoly = ofCoeffList (divModByH p).quot ∧
      ofCoeffList p %ₘ hPoly =
        C (divModByH p).remConst + C (divModByH p).remLin * X := by
  refine div_modByMonic_unique _ _ monic_hPoly ⟨?_, ?_⟩
  · rw [hPoly, ofCoeffList_divModByH p]
    ring
  · have hr : C (divModByH p).remConst + C (divModByH p).remLin * X =
        ofCoeffList [(divModByH p).remConst, (divModByH p).remLin] := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero]
      ring
    rw [hr]
    refine degree_le_natDegree.trans_lt ?_
    rw [degree_eq_natDegree monic_hPoly.ne_zero, Nat.cast_lt, natDegree_hPoly]
    exact (natDegree_ofCoeffList_le _).trans_lt
      (by simp only [List.length_cons, List.length_nil]; omega)

/-! ### Plain polynomial-time certificates for univariate and 1D `z`-jet operations -/

section PolyTime

open Turing MultiTapeTM MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] encIntBin encNat encUnary

variable {α : Type} {encIn : α ↪ List Bool}

attribute [local fun_prop] length_list'

/-- Wrapping a binary integer into a singleton list is polynomial-time. -/
@[fun_prop] theorem singleton_intBin_polytime {z : α → ℤ}
    (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun x => [z x]) encIn (encList encIntBin) :=
  cons' hz (const [])

/-- Polynomial-time certificate for `polyAdd`. -/
@[fun_prop] theorem computableInPolyTime_polyAdd {p q : α → List ℤ}
    (hp : ComputableInPolyTime p encIn (encList encIntBin))
    (hq : ComputableInPolyTime q encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => polyAdd (p x) (q x)) encIn (encList encIntBin) := by
  fun_prop [polyAdd]

/-- Polynomial-time certificate for `cauchyCoeff`. -/
@[fun_prop] theorem computableInPolyTime_cauchyCoeff {p q : α → List ℤ} {k : α → ℕ}
    (hp : ComputableInPolyTime p encIn (encList encIntBin))
    (hq : ComputableInPolyTime q encIn (encList encIntBin))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => cauchyCoeff (p x) (q x) (k x)) encIn encIntBin := by
  fun_prop [cauchyCoeff, ForMathlib.Polynomial.CoeffList.cauchyCoeff]

/-- Compositional plain polynomial-time certificate for `mulZJet`. -/
@[fun_prop] theorem computableInPolyTime_mulZJet {J : α → ℕ} {u v : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encIntBin))
    (hv : ComputableInPolyTime v encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => mulZJet (J x) (u x) (v x)) encIn (encList encIntBin) :=
  mapWithInput (range.comp' hJ)
    (computableInPolyTime_cauchyCoeff (hu.comp' (fst _ _)) (hv.comp' (fst _ _)) (snd _ _))

/-- Polynomial-time certificate for `polyMul`. -/
@[fun_prop] theorem computableInPolyTime_polyMul {p q : α → List ℤ}
    (hp : ComputableInPolyTime p encIn (encList encIntBin))
    (hq : ComputableInPolyTime q encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => polyMul (p x) (q x)) encIn (encList encIntBin) :=
  computableInPolyTime_mulZJet (unary_add' hp.length_list' hq.length_list') hp hq

/-- Compositional polynomial-time certificate for `truncZJet`. -/
@[fun_prop] theorem computableInPolyTime_truncZJet {J : α → ℕ} {u : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => truncZJet (J x) (u x)) encIn (encList encIntBin) :=
  mapWithInput (range.comp' hJ) (listGetDWithInput (hu.comp' (fst _ _)) (snd _ _) 0)

/-- Compositional plain polynomial-time certificate for `powZJet`. -/
@[fun_prop] theorem computableInPolyTime_powZJet {J s : α → ℕ} {u : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encIntBin))
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => powZJet (J x) (u x) (s x)) encIn (encList encIntBin) := by
  let bElem (Lu k : ℕ) : ℕ := 2 * Lu * k + 2
  let bound (n Lu k : ℕ) : ℕ := n * (2 * bElem Lu k + 1)
  have hpb_bound : PolyBounded (fun x => (encIn x).length)
      (fun x => bound (J x) (encList encIntBin (u x)).length (s x)) := by growth_poly
  refine iterateWith (par := fun x => (J x, u x)) (count := s)
    (init := fun x => truncZJet (J x) [1]) (step := fun par acc => mulZJet par.1 par.2 acc)
    (hJ.prod hu) hs (computableInPolyTime_truncZJet hJ (const [1]))
    (computableInPolyTime_mulZJet (fst _ _).fst' (fst _ _).snd' (snd _ _)) hpb_bound
    fun x i hi => ?_
  change (encList encIntBin (powZJet (J x) (u x) i)).length ≤
    bound (J x) (encList encIntBin (u x)).length (s x)
  set Lu := (encList encIntBin (u x)).length
  have hnorm : polyNorm1 (powZJet (J x) (u x) i) ≤ 2 ^ (2 * Lu * s x) :=
    (polyNorm1_powZJet_le _ _ _).trans
      (((Nat.pow_le_pow_left ((polyNorm1_take_le _ _).trans (polyNorm1_le_two_pow_encList (u x)))
        i).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hi)).trans_eq
        (pow_mul 2 (2 * Lu) (s x)).symm)
  simpa only [length_powZJet] using length_encList_encIntBin_le_of_polyNorm1_le hnorm

/-- Polynomial-time certificate for monic division by `Y^2 - Y` (`divModByH`). -/
@[fun_prop] theorem computableInPolyTime_divModByH {p : α → List ℤ}
    (hp : ComputableInPolyTime p encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => divModByH (p x)) encIn encDivModByHResult := by
  have hrev : ComputableInPolyTime (fun x => (p x).reverse) encIn (encList encIntBin) :=
    ComputableInPolyTime.listReverseWithInput hp
  have hstep : ComputableInPolyTime
      (fun p : DivModByHResult × ℤ => ParityFactorEval.divModByHStep p.1 p.2)
      (encProd encDivModByHResult encIntBin) encDivModByHResult := by
    fun_prop [ParityFactorEval.divModByHStep]
  let bound (L : ℕ) : ℕ := 2 * (L * (4 * L + 5)) + 6 * L + 8
  have hpoly : PolyBounded (fun x => (encIn x).length)
      (fun x => bound (encList encIntBin (p x)).length) := by growth_poly
  refine (foldl' hrev (const { quot := [], remConst := 0, remLin := 0 }) hstep hpoly
    fun x i _ => ?_).of_enc_eq fun _ => rfl
  set L := (encList encIntBin (p x)).length
  set w := (p x).reverse.take i
  obtain ⟨hlen_st, hrem_st, hmem_st⟩ := foldl_divModByHStep_bounds w
  set st := w.foldl ParityFactorEval.divModByHStep { quot := [], remConst := 0, remLin := 0 }
  change st.remConst.natAbs + st.remLin.natAbs ≤ polyNorm1 w at hrem_st
  have hw_len : w.length ≤ L :=
    (List.length_take_le' i (p x).reverse).trans
      (List.length_reverse.trans_le (length_le_length_encList encIntBin (p x)))
  have hw_norm : polyNorm1 w ≤ 2 ^ (2 * L) := polyNorm1_take_reverse_le_two_pow_encList (p x) i
  have hq_enc : (encList encIntBin st.quot).length ≤ L * (4 * L + 5) :=
    (length_encList_encIntBin_le_of_natAbs_le fun z hz => (hmem_st z hz).trans hw_norm).trans
      (by
        rw [hlen_st, show 2 * (2 * L + 2) + 1 = 4 * L + 5 by omega]
        exact Nat.mul_le_mul_right _ hw_len)
  have ha_enc := length_encIntBin_le_of_natAbs_le (by omega : st.remConst.natAbs ≤ 2 ^ (2 * L))
  have hb_enc := length_encIntBin_le_of_natAbs_le (by omega : st.remLin.natAbs ≤ 2 ^ (2 * L))
  rw [encDivModByHResult_apply, encDivModByHResultFields, length_encProd, length_encProd]
  dsimp only [bound]
  omega

end PolyTime

/-! ### Repeated-squaring `@[csimp]` implementation of `powZJet` -/

private def oneJetArr : ℕ → Array ℤ
  | 0 => #[]
  | J + 1 => (Array.replicate (J + 1) (0 : ℤ)).set 0 1 (by rw [Array.size_replicate]; omega)

private def powZJetArrLoop (J : ℕ) (base acc : Array ℤ) : ℕ → Array ℤ
  | 0 => acc
  | s + 1 =>
    let s' := s + 1
    let acc' := if s' % 2 = 1 then mulZJetArr J base acc else acc
    if s' / 2 = 0 then
      acc'
    else
      powZJetArrLoop J (mulZJetArr J base base) acc' (s' / 2)
termination_by s => s

/-- `O(J^2 log (s + 1))` repeated-squaring compiler implementation of `powZJet`. -/
def powZJetImpl (J : ℕ) (u : List ℤ) (s : ℕ) : List ℤ :=
  if J = 0 then [] else (powZJetArrLoop J (u.take J).toArray (oneJetArr J) s).toList

private lemma coeff_pow_eq_below {P Q : ℤ[X]} {J : ℕ}
    (h : ∀ i < J, P.coeff i = Q.coeff i) (n : ℕ) :
    ∀ j < J, (P ^ n).coeff j = (Q ^ n).coeff j := by
  induction n with
  | zero =>
    intro _ _
    simp only [pow_zero]
  | succ n ih =>
    intro j hj
    rw [pow_succ', pow_succ']
    exact coeff_eq_below_mul h ih j hj

private lemma size_and_coeff_powZJetArrLoop (J : ℕ) (base acc : Array ℤ)
    (hacc : acc.size = J) (s : ℕ) :
    (powZJetArrLoop J base acc s).size = J ∧
      ∀ j < J, (ofCoeffList (powZJetArrLoop J base acc s).toList).coeff j =
        (ofCoeffList base.toList ^ s * ofCoeffList acc.toList).coeff j := by
  match s with
  | 0 =>
    rw [powZJetArrLoop]
    refine ⟨hacc, fun _ _ => ?_⟩
    simp only [pow_zero, one_mul]
  | s + 1 =>
    set s' := s + 1
    set acc' := if s' % 2 = 1 then mulZJetArr J base acc else acc
    have hacc'_size : acc'.size = J := by
      dsimp only [acc']
      split_ifs
      · rw [← Array.length_toList, toList_mulZJetArr, length_mulZJet]
      · exact hacc
    have hacc'_coeff : ∀ j < J, (ofCoeffList acc'.toList).coeff j =
        (ofCoeffList base.toList ^ (s' % 2) * ofCoeffList acc.toList).coeff j := by
      intro j hj
      dsimp only [acc']
      split_ifs with hodd
      · rw [toList_mulZJetArr, coeff_ofCoeffList_mulZJet hj, hodd, pow_one]
      · have heven : s' % 2 = 0 := by omega
        rw [heven, pow_zero, one_mul]
    rw [powZJetArrLoop]
    dsimp only
    by_cases hdiv : s' / 2 = 0
    · rw [ite_eq_left hdiv]
      have hs1 : s' % 2 = 1 := by omega
      have hs_eq : s' = 1 := by omega
      refine ⟨hacc'_size, fun j hj => ?_⟩
      have h := hacc'_coeff j hj
      rw [hs1, pow_one] at h
      rw [hs_eq, pow_one]
      exact h
    · rw [ite_eq_right hdiv]
      obtain ⟨hsz, hcf⟩ := size_and_coeff_powZJetArrLoop J (mulZJetArr J base base) acc'
        hacc'_size (s' / 2)
      refine ⟨hsz, fun j hj => ?_⟩
      rw [hcf j hj]
      have hsq : ∀ i < J, (ofCoeffList (mulZJetArr J base base).toList).coeff i =
          (ofCoeffList base.toList ^ 2).coeff i := fun i hi => by
        rw [toList_mulZJetArr, coeff_ofCoeffList_mulZJet hi, pow_two]
      have hmul := coeff_eq_below_mul (coeff_pow_eq_below hsq (s' / 2)) hacc'_coeff j hj
      rw [hmul, ← pow_mul, ← mul_assoc, ← pow_add, Nat.div_add_mod s' 2]
termination_by s

private lemma ofCoeffList_oneJetArr_succ (J : ℕ) :
    ofCoeffList (oneJetArr (J + 1)).toList = 1 := by
  rw [oneJetArr, Array.toList_set, Array.toList_replicate, List.replicate_succ, List.set_cons_zero,
    ofCoeffList_cons, ofCoeffList_replicate_zero, mul_zero, add_zero, map_one]

/-- Proved compiler replacement of `powZJet` by repeated squaring `powZJetImpl`. -/
@[csimp] theorem powZJet_eq_powZJetImpl : @powZJet = @powZJetImpl := by
  funext J u s
  rw [powZJetImpl]
  cases J with
  | zero =>
    simp only [↓reduceIte]
    exact List.eq_nil_of_length_eq_zero (length_powZJet 0 u s)
  | succ J =>
    rw [ite_eq_right (Nat.succ_ne_zero J)]
    have hone_size : (oneJetArr (J + 1)).size = J + 1 := by
      simp only [oneJetArr, Array.size_set, Array.size_replicate]
    obtain ⟨hsz, hcf⟩ := size_and_coeff_powZJetArrLoop (J + 1) (u.take (J + 1)).toArray
      (oneJetArr (J + 1)) hone_size s
    refine List.ext_getElem (by rw [length_powZJet, Array.length_toList, hsz]) fun j hj _ => ?_
    rw [length_powZJet] at hj
    rw [← List.getD_eq_getElem _ 0 (by rw [length_powZJet]; exact hj),
      ← List.getD_eq_getElem _ 0 (by rw [Array.length_toList, hsz]; exact hj),
      getD_powZJet_of_lt hj, ← coeff_ofCoeffList, hcf j hj, List.toList_toArray,
      ofCoeffList_oneJetArr_succ, mul_one]

end Cslib
