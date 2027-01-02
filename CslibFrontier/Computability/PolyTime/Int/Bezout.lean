/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial-time extended integer Bézout and primitive vector normalization

Constructive polynomial-time arithmetic primitives on signed-binary integers and integer vectors:
an extended integer Bézout solver (`Cslib.intBezout`) with explicit linear coefficient bounds,
entrywise GCD (`Cslib.vecGcd`), and primitive vector normalization (`Cslib.primitiveVec`).

## Main definitions

* `Cslib.BezoutResult`, `Cslib.intBezout`: polynomial-time extended integer Bézout solver built
  atop `Turing.MultiTapeTM.BinaryGcd.modInv`.
* `Cslib.vecGcd`, `Cslib.primitiveVec`: entrywise GCD and primitive vector normalization on
  `List ℤ`.

## Main results

* `Cslib.intBezout_gcd`, `Cslib.intBezout_eq`, `Cslib.abs_intBezout_coeffA_le`,
  `Cslib.abs_intBezout_coeffB_le`, `Cslib.computableInPolyTime_intBezout`: extended integer
  Bézout identity, coefficient bounds, and polynomial-time certificate.
* `Cslib.vecGcd_dvd_of_mem`, `Cslib.vecGcd_eq_zero_iff`, `Cslib.computableInPolyTime_vecGcd`:
  divisibility, zero characterization, and polynomial-time certificate for `vecGcd`.
* `Cslib.getD_eq_vecGcd_mul_primitiveVec`, `Cslib.vecGcd_primitiveVec`,
  `Cslib.abs_getD_primitiveVec_le`, `Cslib.computableInPolyTime_primitiveVec`: reconstruction,
  primitivity, magnitude bound, and polynomial-time certificate for `primitiveVec`.

## References

* Reuses `Turing.MultiTapeTM.BinaryGcd.modInv` (OpenAI, Samuel Schlesinger, Karn Seth,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Gcd.lean`),
  signed Euclidean division (Anton Kovsharov,
  `CslibFrontier/Computability/PolyTime/Int/ExactDiv.lean`),
  signed-binary encodings (Samuel Schlesinger, Karn Seth,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/IntBinary.lean`), and
  list/structure encodings, lookup lemmas, and `foldl_inv` (Christian Reitwiessner, Samuel
  Schlesinger, `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`,
  `CslibFrontier/Foundations/Data/List/Lookup.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/FoldBounds.lean`).
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 4.1.
-/

public section

namespace Cslib

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] encIntBin encNat

/-! ### Extended integer Bézout -/

/-- Extended Euclidean output `(coeffA, coeffB, gcd)` with `coeffA * a + coeffB * b = gcd`. -/
@[ext] structure BezoutResult where
  /-- Bézout coefficient multiplying `a`. -/
  coeffA : ℤ
  /-- Bézout coefficient multiplying `b`. -/
  coeffB : ℤ
  /-- Greatest common divisor `Nat.gcd a.natAbs b.natAbs`. -/
  gcd : ℕ
  deriving DecidableEq, Repr

namespace BezoutResult
/-- Signed-binary / binary-natural multi-tape encoding of `BezoutResult`. -/
enc_structure enc : BezoutResult where coeffA : encIntBin, coeffB : encIntBin, gcd : encNat
end BezoutResult

open scoped BezoutResult
attribute [local irreducible] BezoutResult.enc

/-- Extended integer Bézout solver atop `BinaryGcd.modInv`: computes `(u, v, g)` with
`u * a + v * b = g = Nat.gcd a.natAbs b.natAbs`, `|u| ≤ max 1 |b|`, and `|v| ≤ max 1 |a|`. -/
def intBezout (a b : ℤ) : BezoutResult :=
  if b = 0 then ⟨a.sign, 0, a.natAbs⟩
  else if a = 0 then ⟨0, b.sign, b.natAbs⟩
  else
    let g := Nat.gcd a.natAbs b.natAbs
    let t := BinaryGcd.modInv a.natAbs b.natAbs
    ⟨a.sign * (t : ℤ), b.sign * (((g : ℤ) - (a.natAbs : ℤ) * (t : ℤ)) / (b.natAbs : ℤ)), g⟩

/-- The `gcd` field of `intBezout a b` is `Nat.gcd a.natAbs b.natAbs`. -/
@[simp, scoped grind =] theorem intBezout_gcd (a b : ℤ) :
    (intBezout a b).gcd = Nat.gcd a.natAbs b.natAbs := by
  unfold intBezout
  split_ifs <;> simp [*]

private theorem abs_sign_le_one (z : ℤ) : |z.sign| ≤ 1 := by rcases z with (_ | n) | n <;> simp

private theorem mul_ediv_bezout_aux {n m : ℕ} (hm : 0 < m) :
    (m : ℤ) * (((Nat.gcd n m : ℤ) - (n : ℤ) * (BinaryGcd.modInv n m : ℤ)) / (m : ℤ)) =
      (Nat.gcd n m : ℤ) - (n : ℤ) * (BinaryGcd.modInv n m : ℤ) :=
  Int.mul_ediv_cancel' <| by
    have hmod : n * BinaryGcd.modInv n m ≡ Nat.gcd n m [MOD m] := by
      simpa only [Nat.gcd_comm] using BinaryGcd.mul_modInv_modEq_gcd n hm
    simpa only [Nat.cast_mul] using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)

/-- **Bézout identity:** `(intBezout a b).coeffA * a + (intBezout a b).coeffB * b = gcd`. -/
theorem intBezout_eq (a b : ℤ) :
    (intBezout a b).coeffA * a + (intBezout a b).coeffB * b = ((intBezout a b).gcd : ℤ) := by
  unfold intBezout
  split_ifs with hb ha
  · simp [hb]
  · simp [ha]
  · dsimp only
    have hdiv := mul_ediv_bezout_aux (n := a.natAbs) (Int.natAbs_pos.mpr hb)
    set t := (BinaryGcd.modInv a.natAbs b.natAbs : ℤ)
    set q := ((Nat.gcd a.natAbs b.natAbs : ℤ) - (a.natAbs : ℤ) * t) / (b.natAbs : ℤ)
    linear_combination t * Int.sign_mul_self a + q * Int.sign_mul_self b + hdiv

/-- First Bézout coefficient magnitude bound `|(intBezout a b).coeffA| ≤ max 1 |b|`. -/
theorem abs_intBezout_coeffA_le (a b : ℤ) : |(intBezout a b).coeffA| ≤ max 1 |b| := by
  unfold intBezout
  split_ifs with hb ha
  · exact (abs_sign_le_one a).trans (le_max_left _ _)
  · simp
  · dsimp only
    have ht : (BinaryGcd.modInv a.natAbs b.natAbs : ℤ) ≤ |b| :=
      Int.abs_eq_natAbs b ▸ Int.ofNat_le.mpr (BinaryGcd.modInv_lt (Int.natAbs_pos.mpr hb)).le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (BinaryGcd.modInv a.natAbs b.natAbs))]
    nlinarith [abs_sign_le_one a, le_max_right (1 : ℤ) |b|,
      Nat.cast_nonneg (α := ℤ) (BinaryGcd.modInv a.natAbs b.natAbs)]
scoped grind_pattern abs_intBezout_coeffA_le => (intBezout a b).coeffA

/-- Second Bézout coefficient magnitude bound `|(intBezout a b).coeffB| ≤ max 1 |a|`. -/
theorem abs_intBezout_coeffB_le (a b : ℤ) : |(intBezout a b).coeffB| ≤ max 1 |a| := by
  unfold intBezout
  split_ifs with hb ha
  · simp
  · exact (abs_sign_le_one b).trans (le_max_left _ _)
  · dsimp only
    have hbp := Int.natAbs_pos.mpr hb
    have hm : (0 : ℤ) < b.natAbs := Int.natCast_pos.mpr hbp
    have hmv := mul_ediv_bezout_aux (n := a.natAbs) hbp
    have hv₀ : |((Nat.gcd a.natAbs b.natAbs : ℤ) -
        (a.natAbs : ℤ) * (BinaryGcd.modInv a.natAbs b.natAbs : ℤ)) / (b.natAbs : ℤ)| ≤ |a| :=
      (abs_le.mpr ⟨by nlinarith [Int.ofNat_le.mpr (BinaryGcd.modInv_lt (a := a.natAbs) hbp).le,
            Nat.cast_nonneg (α := ℤ) (Nat.gcd a.natAbs b.natAbs)],
        by nlinarith [Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha),
            Int.ofNat_le.mpr (Nat.gcd_le_right a.natAbs hbp),
            Nat.cast_nonneg (α := ℤ) (BinaryGcd.modInv a.natAbs b.natAbs)]⟩).trans_eq
        (Int.abs_eq_natAbs a).symm
    rw [abs_mul]
    exact (one_mul |a| ▸ mul_le_mul (abs_sign_le_one b) hv₀ (abs_nonneg _) zero_le_one).trans
      (le_max_right _ _)
scoped grind_pattern abs_intBezout_coeffB_le => (intBezout a b).coeffB

/-- Extended integer Bézout is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_intBezout : ComputableInPolyTime
    (fun p : ℤ × ℤ => intBezout p.1 p.2) (encProd encIntBin encIntBin) BezoutResult.enc := by
  polytime [intBezout]

/-! ### Entrywise GCD and primitive vector normalization -/

/-- Greatest common divisor of the absolute values of all entries of an integer list. -/
def vecGcd (w : List ℤ) : ℕ := w.foldl (fun acc z => Nat.gcd acc z.natAbs) 0

private theorem foldl_gcd_eq (w : List ℤ) (init : ℕ) :
    w.foldl (fun acc z => Nat.gcd acc z.natAbs) init = Nat.gcd init (vecGcd w) := by
  induction w generalizing init with
  | nil => simp [vecGcd]
  | cons a ws ih =>
    simp only [List.foldl_cons, vecGcd, Nat.gcd_zero_left] at ih ⊢
    rw [ih (Nat.gcd init a.natAbs), ih a.natAbs, Nat.gcd_assoc]

/-- The entrywise GCD of the empty vector is `0`. -/
@[simp, scoped grind =] theorem vecGcd_nil : vecGcd [] = 0 := by rfl

/-- Recursive decomposition of `vecGcd` on `a :: ws`. -/
@[simp, scoped grind =] theorem vecGcd_cons (a : ℤ) (ws : List ℤ) :
    vecGcd (a :: ws) = Nat.gcd a.natAbs (vecGcd ws) := by
  simpa only [vecGcd, List.foldl_cons, Nat.gcd_zero_left] using foldl_gcd_eq ws a.natAbs

/-- Append decomposition of `vecGcd`. -/
theorem vecGcd_append (u v : List ℤ) : vecGcd (u ++ v) = Nat.gcd (vecGcd u) (vecGcd v) := by
  induction u with
  | nil => simp
  | cons a us ih => simp only [List.cons_append, vecGcd_cons, ih, Nat.gcd_assoc]

/-- `vecGcd w` divides every entry of `w` in `ℤ`. -/
theorem vecGcd_dvd_of_mem {w : List ℤ} {z : ℤ} (hz : z ∈ w) : (vecGcd w : ℤ) ∣ z := by
  induction w with
  | nil => cases hz
  | cons a ws ih =>
    rw [vecGcd_cons]
    exact (List.mem_cons.mp hz).elim (fun h => h ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
      fun h => (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (ih h)

/-- `vecGcd w = 0` iff every entry of `w` is `0`. -/
theorem vecGcd_eq_zero_iff (w : List ℤ) : vecGcd w = 0 ↔ ∀ z ∈ w, z = 0 := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    simp only [vecGcd_cons, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, List.mem_cons,
      forall_eq_or_imp, ih]

/-- Computing `vecGcd` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_vecGcd :
    ComputableInPolyTime vecGcd (encList encIntBin) encNat := by
  unfold vecGcd
  refine foldl_inv (encL := encList encIntBin) (list := id) (init := fun _ => 0)
    (step := fun acc z => Nat.gcd acc z.natAbs) (by polytime) (by polytime) (by polytime)
    (inv := fun w acc => acc < 2 ^ (encList encIntBin w).length)
    (fun w => Nat.two_pow_pos _) (fun w acc z hz hacc => ?_) PolyBounded.self
    fun _ _ hacc => by simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hacc
  rcases eq_or_ne acc 0 with rfl | hne
  · rw [Nat.gcd_zero_left]
    have hlen : z.natAbs.size + 1 ≤ (encList encIntBin w).length :=
      length_encIntBin z ▸ length_le_encList_of_mem encIntBin hz
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hne)).trans_lt hacc

/-- Normalize an integer list to a primitive vector by dividing every entry by `vecGcd w`. -/
def primitiveVec (w : List ℤ) : List ℤ :=
  if vecGcd w = 0 then w else w.map fun z => z / (vecGcd w : ℤ)

/-- Defining equation for `primitiveVec`. -/
theorem primitiveVec_eq (w : List ℤ) :
    primitiveVec w = if vecGcd w = 0 then w else w.map fun z => z / (vecGcd w : ℤ) := by rfl

/-- `primitiveVec` preserves list length. -/
@[simp, scoped grind =] theorem length_primitiveVec (w : List ℤ) :
    (primitiveVec w).length = w.length := by
  rw [primitiveVec_eq]
  split_ifs <;> simp

/-- Entry lookup of `primitiveVec w`. -/
@[scoped grind =] theorem getD_primitiveVec (w : List ℤ) (i : ℕ) :
    (primitiveVec w).getD i 0 =
      if vecGcd w = 0 then w.getD i 0 else w.getD i 0 / (vecGcd w : ℤ) := by
  rw [primitiveVec_eq]
  split_ifs
  · rfl
  · cases h : w[i]? <;> simp [List.getD_eq_getElem?_getD, h]

/-- Reconstruct `w` from `vecGcd w` and `primitiveVec w`. -/
theorem getD_eq_vecGcd_mul_primitiveVec (w : List ℤ) (i : ℕ) :
    w.getD i 0 = (vecGcd w : ℤ) * (primitiveVec w).getD i 0 := by
  rw [getD_primitiveVec]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact (List.getD_mem_or w i 0).elim ((vecGcd_eq_zero_iff w).mp h0 _) id
  · exact (List.getD_mem_or w i 0).elim
      (fun hm => (Int.mul_ediv_cancel' (vecGcd_dvd_of_mem hm)).symm)
      fun hz => by rw [hz, Int.zero_ediv, mul_zero]

private theorem vecGcd_map_mul (g : ℕ) (u : List ℤ) :
    vecGcd (u.map fun z => (g : ℤ) * z) = g * vecGcd u := by
  induction u with
  | nil => simp
  | cons a us ih =>
    simp only [List.map_cons, vecGcd_cons, ih, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

/-- Every nonzero integer vector normalizes to a primitive vector (`vecGcd = 1`). -/
theorem vecGcd_primitiveVec {w : List ℤ} (hw : vecGcd w ≠ 0) : vecGcd (primitiveVec w) = 1 := by
  have hmap : (primitiveVec w).map (fun z => (vecGcd w : ℤ) * z) = w :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem _ 0 (by simpa using hi),
        ← List.getD_eq_getElem w 0 (by simpa using hi)]
      exact (getD_eq_vecGcd_mul_primitiveVec w i).symm
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hw) (by rw [← vecGcd_map_mul, hmap, mul_one])

/-- Primitive normalization never increases any entry's absolute value. -/
theorem abs_getD_primitiveVec_le (w : List ℤ) (i : ℕ) :
    |(primitiveVec w).getD i 0| ≤ |w.getD i 0| := by
  rw [getD_primitiveVec]
  split_ifs
  · exact le_rfl
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast Int.natAbs_ediv_le_natAbs _ _
scoped grind_pattern abs_getD_primitiveVec_le => (primitiveVec w).getD i 0

/-- Primitive normalization is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_primitiveVec :
    ComputableInPolyTime primitiveVec (encList encIntBin) (encList encIntBin) := by
  polytime [primitiveVec]

/-! ### Non-vacuity and boundary witnesses -/

/-- Concrete extended Bézout witnesses on mixed-sign and zero inputs. -/
private example :
    let bz := intBezout 6 (-10)
    bz.gcd = 2 ∧ bz.coeffA * 6 + bz.coeffB * (-10) = 2 ∧ |bz.coeffA| ≤ 10 ∧ |bz.coeffB| ≤ 6 ∧
      intBezout 0 (-5) = ⟨0, -1, 5⟩ ∧ intBezout (-7) 0 = ⟨-1, 0, 7⟩ ∧
      intBezout 0 0 = ⟨0, 0, 0⟩ :=
  ⟨by simp [intBezout_gcd], by simpa [intBezout_gcd] using intBezout_eq 6 (-10),
   by simpa using abs_intBezout_coeffA_le 6 (-10), by simpa using abs_intBezout_coeffB_le 6 (-10),
   by decide, by decide, by decide⟩

/-- Concrete primitive vector normalization witnesses including zero and empty vectors. -/
private example :
    primitiveVec [6, -10, 4] = [3, -5, 2] ∧ primitiveVec [0, 0] = [0, 0] ∧
      vecGcd [] = 0 ∧ vecGcd [3, -5, 2] = 1 := by decide

end Cslib
