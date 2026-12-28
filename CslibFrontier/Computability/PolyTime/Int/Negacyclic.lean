/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.ParityFactorEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Native negacyclic multiplication of coefficient lists

The existing truncated integer polynomial product supplies the coefficients below `2*n`.
Subtracting its upper half from its lower half reduces modulo `X^n + 1`. Inputs are
truncated to `n` coefficients and missing entries are zero. The output always has length `n`.
At modulus zero, signed remainder followed by `toNat` truncates each integer result at zero;
canonical modular semantics require positive modulus.

## Main definitions

* `negacyclicMulResidues`: total multiplication of binary-natural coefficient lists.
* `negacyclicMulIntResidues`: total exact integer multiplication of signed binary coefficient lists.

## Main results

* `getD_negacyclicMulResidues`, `mem_negacyclicMulResidues_lt`: indexed coefficient formula and
  canonical range bound for positive moduli.
* `computableInPolyTime_negacyclicMulResidues`, `computableInPolyTime_negacyclicMulResidues'`,
  `computableInPolyTime_negacyclicMulIntResidues`:
  plain certificates for all unary dimensions, binary moduli, and framed binary coefficient lists.
-/

public section

namespace Cslib

open Turing.MultiTapeTM

/-- Multiply the first `n` coefficients modulo `X^n + 1` and then reduce modulo `q`.
Short lists are zero-padded; excess coefficients are ignored. -/
@[expose] def negacyclicMulResidues (n q : ℕ) (a b : List ℕ) : List ℕ :=
  let c := mulZJet (2 * n) ((a.take n).map Int.ofNat) ((b.take n).map Int.ofNat)
  (List.range n).map fun i => ((c.getD i 0 - c.getD (n + i) 0) % (q : ℤ)).toNat

/-- Exact integer negacyclic polynomial multiplication modulo `X ^ d + 1`, reusing `mulZJet`.
Short lists are zero-padded and entries beyond index `d - 1` are ignored. -/
@[expose] def negacyclicMulIntResidues (d : ℕ) (a b : List ℤ) : List ℤ :=
  let c := mulZJet (2 * d) (a.take d) (b.take d)
  (List.range d).map fun i => c.getD i 0 - c.getD (d + i) 0

/-- Output length is the requested dimension, including the empty dimension. -/
@[simp] theorem length_negacyclicMulResidues (n q : ℕ) (a b : List ℕ) :
    (negacyclicMulResidues n q a b).length = n := by
  simp [negacyclicMulResidues]

/-- Coefficient `i` of `negacyclicMulResidues n q a b`, defaulting to `0` for `i ≥ n`. -/
theorem getD_negacyclicMulResidues (n q : ℕ) (a b : List ℕ) (i : ℕ) :
    (negacyclicMulResidues n q a b).getD i 0 =
      if i < n then
        let c := mulZJet (2 * n) ((a.take n).map Int.ofNat) ((b.take n).map Int.ofNat)
        ((c.getD i 0 - c.getD (n + i) 0) % (q : ℤ)).toNat
      else 0 := by
  by_cases hi : i < n
  · simp [negacyclicMulResidues, List.getD, hi]
  · rw [List.getD, List.getElem?_eq_none (by simp; omega)]
    simp [hi]

/-- For positive modulus `q`, every output coefficient of `negacyclicMulResidues n q a b` is
strictly less than `q`. -/
theorem mem_negacyclicMulResidues_lt {n q : ℕ} (hq : 0 < q) {a b : List ℕ} {x : ℕ}
    (hx : x ∈ negacyclicMulResidues n q a b) : x < q := by
  simp only [negacyclicMulResidues, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  have hlt := Int.emod_lt_of_pos
    ((mulZJet (2 * n) ((a.take n).map Int.ofNat) ((b.take n).map Int.ofNat)).getD i 0 -
      (mulZJet (2 * n) ((a.take n).map Int.ofNat) ((b.take n).map Int.ofNat)).getD (n + i) 0)
    (Int.natCast_pos.mpr hq)
  omega

/-- The dimension is unary, while the modulus and all coefficients are binary. The bound
charges the complete input lists, including coefficients beyond the requested dimension. -/
@[fun_prop] theorem computableInPolyTime_negacyclicMulResidues :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List ℕ × List ℕ => negacyclicMulResidues x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
      (encList encNat) := by
  have _ : ComputableInPolyTime Int.ofNat encNat encIntBin := ComputableInPolyTime.intBin_natCast
  have _ : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List ℕ × List ℕ =>
        mulZJet (2 * x.1.1) ((x.2.1.take x.1.1).map Int.ofNat)
          ((x.2.2.take x.1.1).map Int.ofNat))
      (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
      (encList encIntBin) :=
    computableInPolyTime_mulZJet (by polytime) (by polytime) (by polytime)
  unfold negacyclicMulResidues
  fun_prop

/-- Negacyclic multiplication of computed binary coefficient lists with a computed unary
dimension and binary modulus is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_negacyclicMulResidues' {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {a b : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicMulResidues (n x) (q x) (a x) (b x))
      enc (encList encNat) := by
  simpa only [Function.comp_def] using
    computableInPolyTime_negacyclicMulResidues.comp ((hn.prod hq).prod (ha.prod hb))

/-- `negacyclicMulIntResidues` is computable in uniform polynomial time with unary `d` and signed
binary integer coefficient lists. -/
@[fun_prop] theorem computableInPolyTime_negacyclicMulIntResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {a b : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encIntBin))
    (hb : ComputableInPolyTime b enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => negacyclicMulIntResidues (d x) (a x) (b x))
      enc (encList encIntBin) := by
  have _ : ComputableInPolyTime
      (fun x => mulZJet (2 * d x) ((a x).take (d x)) ((b x).take (d x)))
      enc (encList encIntBin) :=
    computableInPolyTime_mulZJet (by polytime) (by polytime) (by polytime)
  unfold negacyclicMulIntResidues
  fun_prop

end Cslib
