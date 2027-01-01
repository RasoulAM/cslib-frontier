/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Polynomial.Coefficients
public import CslibFrontier.Computability.PolyTime.Int.Negacyclic
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native coefficient arithmetic for the existing Module-SIS ring

Polynomials of `ℤ_q[X] / (X^n + 1)` in coefficient form `Fin n → ZMod q` are represented natively
by the list of their canonical residues (`polyResidues`), and vectors of polynomials by lists of
such lists (`polyVecResidues`). The total list operations `negacyclicMulResidues`, `addResidues`
and `negacyclicInnerResidues` are identified with `negacyclicMul`, polynomial addition and
`innerPoly`, including degree zero and positive composite coefficient moduli, and have plain
polynomial-time certificates with a unary degree and a binary modulus. This is original supporting
representation algebra; it supplies neither a new encryption algorithm nor a security claim.

## Main definitions

* `Cslib.Crypto.polyResidues`, `Cslib.Crypto.decodePolyResidues`, `Cslib.Crypto.polyVecResidues`:
  residue lists of a polynomial, total decoding back to `Negacyclic (ZMod q) d`, residue lists of a
  vector of polynomials, and `Cslib.Crypto.encPolyVecResidues`, the words of the latter.
* `Cslib.Crypto.addResidues`, `Cslib.Crypto.subResidues`, `Cslib.Crypto.scaleResidues`,
  `Cslib.Crypto.padResidues`, `Cslib.Crypto.negacyclicInnerResidues`,
  `Cslib.Crypto.valMinAbsResidue`: coefficientwise addition, subtraction, scaling, padding to `d`
  canonical residues, inner product `∑ⱼ aⱼ · rⱼ`, and centered representative on residue lists.

## Main results

* `negacyclicMulResidues_ofFn`, `negacyclicMulIntResidues_ofFn`: exact canonical coefficients for
  positive moduli and exact integer negacyclic products for all dimensions.
* `addResidues_polyResidues`, `addResidues_replicate_zero`, `foldl_addResidues_replicate_zero`,
  `scaleResidues_polyResidues`,
  `padResidues_eq_polyResidues`, `padResidues_eq_self`, `polyResidues_decodePolyResidues_eq_self`,
  `length_foldl_addResidues`, `addResidues_bounds`,
  `negacyclicInnerResidues_bounds`,
  `negacyclicInnerResidues_polyVecResidues`, `valMinAbsResidue_eq`, `valMinAbsResidue_val`,
  `valMinAbsResidue_zero`: the
  list and centered-residue operations match algebraic operations and preserve lengths.
* `negacyclicMulResidues_zero_of_or`, `padResidues_eq_replicate_zero`,
  `subResidues_replicate_zero`, `subResidues_polyResidues_replicate_zero`,
  `negacyclicInnerResidues_zero_left`: all-zero input collapse lemmas.
* `Turing.MultiTapeTM.ComputableInPolyTime.addResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.scaleResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.padResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.intListToRes`,
  `Turing.MultiTapeTM.ComputableInPolyTime.negacyclicInnerResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.valMinAbsResidue`: their certificates.
-/

public section

namespace Cslib.Crypto

open Polynomial Turing.MultiTapeTM

/-- The native list product returns precisely the canonical coefficients of the existing
negacyclic multiplication. Positive composite moduli and modulus one are allowed. -/
theorem negacyclicMulResidues_ofFn {n q : ℕ} (hq : 0 < q)
    (a b : Fin n → ZMod q) :
    negacyclicMulResidues n q (List.ofFn fun i => (a i).val)
      (List.ofFn fun i => (b i).val) =
        List.ofFn fun i => (negacyclicMul a b i).val := by
  let : NeZero q := ⟨by omega⟩
  let ai : Fin n → ℤ := fun i => (a i).val
  let bi : Fin n → ℤ := fun i => (b i).val
  have hcast (i : Fin n) : ((negacyclicMul ai bi i : ℤ) : ZMod q) = negacyclicMul a b i := by
    simpa [ai, bi, Function.comp_def] using
      congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) ai bi) i
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  have hget := getD_negacyclicMulResidues n q (List.ofFn fun i => (a i).val)
    (List.ofFn fun i => (b i).val) i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    ite_eq_left hin] at hget
  rw [hget]
  simp only [List.take_of_length_le List.length_ofFn.le, List.map_ofFn, List.getElem_ofFn]
  change (((mulZJet (2 * n) (List.ofFn ai) (List.ofFn bi)).getD i 0 -
    (mulZJet (2 * n) (List.ofFn ai) (List.ofFn bi)).getD (n + i) 0) % (q : ℤ)).toNat = _
  rw [← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← negacyclicMul_eq_coeff_mul ai bi ⟨i, hin⟩, ← ZMod.val_intCast]
  simpa only [Int.toNat_natCast] using congrArg ZMod.val (hcast ⟨i, hin⟩)

/-- `negacyclicMulIntResidues` agrees with `negacyclicMul` on `Fin d → ℤ` for all `d : ℕ`. -/
theorem negacyclicMulIntResidues_ofFn {d : ℕ} (a b : Fin d → ℤ) :
    negacyclicMulIntResidues d (List.ofFn a) (List.ofFn b) =
      List.ofFn (negacyclicMul a b) := by
  refine List.ext_getElem (by simp [negacyclicMulIntResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [negacyclicMulIntResidues] using hi
  simp only [negacyclicMulIntResidues, List.take_of_length_le List.length_ofFn.le,
    List.getElem_map, List.getElem_range, List.getElem_ofFn, ← coeff_ofCoeffList,
    coeff_ofCoeffList_mulZJet (by omega : i < 2 * d),
    coeff_ofCoeffList_mulZJet (by omega : d + i < 2 * d),
    ← negacyclicMul_eq_coeff_mul a b ⟨i, hid⟩]

/-- The canonical residues `f₀.val, …, f_{n-1}.val` of a polynomial in coefficient form. -/
@[expose] def polyResidues {n m : ℕ} (f : Fin n → ZMod m) : List ℕ :=
  List.ofFn fun i => (f i).val

/-- Canonical residue lists determine a polynomial in coefficient form when `m ≠ 0`. -/
theorem polyResidues_injective {n m : ℕ} [NeZero m] :
    Function.Injective (polyResidues (n := n) (m := m)) := by
  intro f g h
  funext i
  exact ZMod.val_injective m (congrFun (List.ofFn_inj.mp h) i)

/-- Total reading of a residue list as a polynomial in `Negacyclic (ZMod q) d`, reducing each entry
modulo `q` and padding missing entries with `0`. -/
@[expose] def decodePolyResidues (d q : ℕ) (l : List ℕ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun i => (l.getD i.val 0 : ZMod q)

/-- Reading back the canonical residues of `v` recovers `Negacyclic.ofCoeffs v` when `q ≠ 0`. -/
theorem decodePolyResidues_polyResidues {d q : ℕ} [NeZero q] (v : Fin d → ZMod q) :
    decodePolyResidues d q (polyResidues v) = Negacyclic.ofCoeffs v := by
  ext i
  simp [decodePolyResidues, polyResidues, List.getD_eq_getElem?_getD]

/-- Decoding the empty residue list yields the zero polynomial. -/
theorem decodePolyResidues_nil (d q : ℕ) : decodePolyResidues d q [] = 0 := by
  ext i
  simp [decodePolyResidues]

/-- The residue lists of the polynomials of a vector, in order. -/
@[expose] def polyVecResidues {k n m : ℕ} (v : Fin k → Fin n → ZMod m) : List (List ℕ) :=
  List.ofFn fun j => polyResidues (v j)

/-- The words of residue lists of polynomial vectors: the framed list of the framed residue lists
of the polynomials, each residue in binary. -/
abbrev encPolyVecResidues : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Coefficientwise addition modulo `q` of two residue lists, truncated to the shorter one. -/
@[expose] def addResidues (q : ℕ) (a b : List ℕ) : List ℕ :=
  (a.zip b).map fun x => (x.1 + x.2) % q

/-- Coefficientwise subtraction modulo `q` of two residue lists, truncated to the shorter one. -/
@[expose] def subResidues (q : ℕ) (a b : List ℕ) : List ℕ :=
  (a.zip b).map fun x => (((x.1 : ℤ) - x.2) % (q : ℤ)).toNat

/-- Coefficientwise multiplication by `c` modulo `q` of a residue list. -/
@[expose] def scaleResidues (q c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => c * x % q

/-- The first `d` entries of a residue list reduced modulo `q`, missing entries read as `0`: the
canonical residues of `decodePolyResidues d q l` (`padResidues_eq_polyResidues`). -/
@[expose] def padResidues (d q : ℕ) (l : List ℕ) : List ℕ :=
  (List.range d).map fun i => l.getD i 0 % q

/-- Centered representative of a natural number `r` modulo `m`, returning `r` when `m = 0` and the
unique value in `(-m/2, m/2]` congruent to `r` modulo `m` when `m > 0`. Matches `ZMod.valMinAbs`
for every `m : ℕ` (`valMinAbsResidue_eq`). -/
@[expose] def valMinAbsResidue (m r : ℕ) : ℤ :=
  if m = 0 then (r : ℤ)
  else
    let x := r % m
    if x ≤ m / 2 then (x : ℤ) else (x : ℤ) - (m : ℤ)

/-- `valMinAbsResidue` computes `ZMod.valMinAbs` for every modulus `m` (including `m = 0`). -/
theorem valMinAbsResidue_eq (m r : ℕ) :
    valMinAbsResidue m r = ((r : ℤ) : ZMod m).valMinAbs := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [valMinAbsResidue, Nat.succ_ne_zero, ↓reduceIte, Int.cast_natCast,
      ZMod.valMinAbs_def_pos, ZMod.val_natCast]

/-- Centered representative of `0` is `0` for every modulus `m` (including `m = 0`). -/
theorem valMinAbsResidue_zero (m : ℕ) : valMinAbsResidue m 0 = 0 := by
  cases m with
  | zero => rfl
  | succ m => simp [valMinAbsResidue]

/-- `valMinAbsResidue` computes `z.valMinAbs` from the canonical residue `z.val` when `q ≠ 0`. -/
theorem valMinAbsResidue_val {q : ℕ} [NeZero q] (z : ZMod q) :
    valMinAbsResidue q z.val = z.valMinAbs := by
  rw [valMinAbsResidue_eq, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The inner product `∑ⱼ aⱼ · rⱼ` in `ℤ_q[X] / (X^n + 1)` of two vectors of residue lists, with
`n` output coefficients. Products are taken over the shorter vector. -/
@[expose] def negacyclicInnerResidues (n q : ℕ) (a r : List (List ℕ)) : List ℕ :=
  let products := (a.zip r).map fun x => negacyclicMulResidues n q x.1 x.2
  (List.range n).map fun i => (products.map fun p => p.getD i 0).sum % q

/-- Native addition computes polynomial addition. -/
theorem addResidues_polyResidues {n q : ℕ} [NeZero q] (f g : Fin n → ZMod q) :
    addResidues q (polyResidues f) (polyResidues g) = polyResidues (f + g) := by
  apply List.ext_getElem (by simp [addResidues, polyResidues])
  intro i h₁ h₂
  simp [addResidues, polyResidues, ZMod.val_add]

/-- Adding two all-zero residue lists of length `d` yields `List.replicate d 0` for all
`d, q : ℕ` (including `d = 0` and `q = 0`). -/
theorem addResidues_replicate_zero (d q : ℕ) :
    addResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
  List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues]

/-- Folding `addResidues q` from `List.replicate d 0` over a list whose entries all equal
`List.replicate d 0` yields `List.replicate d 0` for all `d, q : ℕ`. -/
theorem foldl_addResidues_replicate_zero (d q : ℕ) (l : List (List ℕ))
    (hl : ∀ x ∈ l, x = List.replicate d 0) :
    l.foldl (addResidues q) (List.replicate d 0) = List.replicate d 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hl x (by simp), addResidues_replicate_zero]
    exact ih fun y hy => hl y (by simp [hy])

/-- Subtracting two all-zero residue lists of length `d` yields `List.replicate d 0` for all
`d, q : ℕ` (including `d = 0` and `q = 0`). -/
theorem subResidues_replicate_zero (d q : ℕ) :
    subResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
  List.ext_getElem (by simp [subResidues]) fun _ _ _ => by simp [subResidues]

/-- Subtracting `List.replicate d 0` from canonical residues `polyResidues f` returns
`polyResidues f` for all `d, q : ℕ` (including `d = 0` and `q = 0`). -/
theorem subResidues_polyResidues_replicate_zero {d q : ℕ} (f : Fin d → ZMod q) :
    subResidues q (polyResidues f) (List.replicate d 0) = polyResidues f := by
  refine List.ext_getElem (by simp [subResidues, polyResidues]) fun i _ _ => ?_
  simp only [subResidues, List.getElem_map, List.getElem_zip, List.getElem_replicate, polyResidues,
    List.getElem_ofFn, Nat.cast_zero, sub_zero]
  cases q with
  | zero => simp
  | succ q' =>
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt _)),
      Int.toNat_natCast]

/-- Native addition has length `min a.length b.length`. -/
theorem length_addResidues (q : ℕ) (a b : List ℕ) :
    (addResidues q a b).length = min a.length b.length := by
  simp [addResidues]

/-- Native subtraction has length `min a.length b.length`. -/
theorem length_subResidues (q : ℕ) (a b : List ℕ) :
    (subResidues q a b).length = min a.length b.length := by
  simp [subResidues]

/-- Folding `addResidues q` from a length-`d` list over length-`d` lists preserves length `d`. -/
theorem length_foldl_addResidues (q d : ℕ) (xs : List (List ℕ)) (init : List ℕ)
    (hinit : init.length = d) (hxs : ∀ x ∈ xs, x.length = d) :
    (xs.foldl (addResidues q) init).length = d := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    exact ih _ (by rw [length_addResidues, hinit, hxs x (by simp), min_self])
      fun y hy => hxs y (by simp [hy])

/-- `addResidues q p₁ p₂` has length at most `d` and entries strictly below `q` whenever
`p₁.length ≤ d` and `d ≠ 0 → q ≠ 0`. -/
theorem addResidues_bounds (d q : ℕ) (hq : d ≠ 0 → q ≠ 0) (p₁ p₂ : List ℕ)
    (h₁ : p₁.length ≤ d) :
    (addResidues q p₁ p₂).length ≤ d ∧ ∀ r ∈ addResidues q p₁ p₂, r < q := by
  by_cases hd : d = 0
  · subst hd
    simp [addResidues, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₁)]
  have hpos : 0 < q := Nat.pos_of_ne_zero (hq hd)
  refine ⟨(length_addResidues q p₁ p₂).symm ▸ (Nat.min_le_left _ _).trans h₁, fun r hr => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
  exact Nat.mod_lt _ hpos

/-- `negacyclicInnerResidues d q a r` has length at most `d` and entries strictly below `q`
whenever `d ≠ 0 → q ≠ 0`. -/
theorem negacyclicInnerResidues_bounds (d q : ℕ) (hq : d ≠ 0 → q ≠ 0) (a r : List (List ℕ)) :
    (negacyclicInnerResidues d q a r).length ≤ d ∧
      ∀ x ∈ negacyclicInnerResidues d q a r, x < q := by
  refine ⟨by simp [negacyclicInnerResidues], fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (hq (Nat.ne_zero_of_lt (List.mem_range.mp hi))))

/-- Native subtraction computes polynomial subtraction. -/
theorem subResidues_polyResidues {n q : ℕ} [NeZero q] (f g : Fin n → ZMod q) :
    subResidues q (polyResidues f) (polyResidues g) = polyResidues (f - g) := by
  apply List.ext_getElem (by simp [subResidues, polyResidues])
  intro i h₁ h₂
  simp only [subResidues, polyResidues, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    Pi.sub_apply]
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  push_cast
  simp

/-- Native scaling by `c` computes multiplication by `(c : ZMod q)`. -/
theorem scaleResidues_polyResidues {n q : ℕ} (c : ℕ) (f : Fin n → ZMod q) :
    scaleResidues q c (polyResidues f) = polyResidues ((c : ZMod q) • f) :=
  List.ext_getElem (by simp [scaleResidues, polyResidues]) fun i _ _ => by
    simp [scaleResidues, polyResidues, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod]

/-- Padding a residue list gives the canonical residues of its total decoding. -/
theorem padResidues_eq_polyResidues {d q : ℕ} (l : List ℕ) :
    padResidues d q l = polyResidues (decodePolyResidues d q l).coeffs :=
  List.ext_getElem (by simp [padResidues, polyResidues]) fun i _ _ => by
    simp [padResidues, polyResidues, decodePolyResidues, ZMod.val_natCast]

/-- A length-`d` list whose entries are already reduced modulo `q` is fixed by `padResidues`. -/
theorem padResidues_eq_self {d q : ℕ} {l : List ℕ} (hl : l.length = d)
    (hb : ∀ r ∈ l, r % q = r) : padResidues d q l = l := by
  refine List.ext_getElem (by simp [padResidues, hl]) fun i hi _ => ?_
  have hlt : i < l.length := by simpa [padResidues, hl] using hi
  simp only [padResidues, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hb _ (List.getElem_mem hlt)

/-- Canonical residues of `decodePolyResidues d q l` recover `l` when `l.length = d` and every
entry of `l` is already reduced modulo `q` (including `q = 0`). -/
theorem polyResidues_decodePolyResidues_eq_self {d q : ℕ} {l : List ℕ} (hl : l.length = d)
    (hb : ∀ r ∈ l, r % q = r) :
    polyResidues (decodePolyResidues d q l).coeffs = l :=
  (padResidues_eq_polyResidues l).symm.trans (padResidues_eq_self hl hb)

/-- `negacyclicMulResidues d q a b` returns `List.replicate d 0` whenever every entry of `a` or
every entry of `b` is `0`. -/
theorem negacyclicMulResidues_zero_of_or (d q : ℕ) (a b : List ℕ)
    (h : (∀ x ∈ a, x = 0) ∨ (∀ x ∈ b, x = 0)) :
    negacyclicMulResidues d q a b = List.replicate d 0 := by
  have hzero (l : List ℕ) (hl : ∀ x ∈ l, x = 0) :
      Polynomial.ofCoeffList ((l.take d).map Int.ofNat) = 0 := by
    ext k
    rw [Polynomial.coeff_zero, Polynomial.coeff_ofCoeffList]
    cases hk : ((l.take d).map Int.ofNat)[k]? with
    | none =>
      rw [List.getD_eq_getElem?_getD, hk]
      rfl
    | some z =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
      rw [List.getD_eq_getElem?_getD, hk]
      simp [hl x (List.mem_of_mem_take hx)]
  simp only [negacyclicMulResidues, List.eq_replicate_iff, List.length_map, List.length_range,
    true_and]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hlt : i < d := List.mem_range.mp hi
  rw [← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega)]
  rcases h with ha | hb
  · rw [hzero a ha]
    simp
  · rw [hzero b hb]
    simp

/-- `padResidues d q l` returns `List.replicate d 0` whenever every entry of `l` is `0`. -/
theorem padResidues_eq_replicate_zero (d q : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x = 0) :
    padResidues d q l = List.replicate d 0 := by
  simp only [padResidues, List.eq_replicate_iff, List.length_map, List.length_range, true_and]
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have h0 : l.getD i 0 = 0 := (List.getD_mem_or l i 0).elim (hl _) id
  rw [h0, Nat.zero_mod]

/-- `negacyclicInnerResidues d q a r` returns `List.replicate d 0` whenever every entry of every
polynomial in `a` is `0`. -/
theorem negacyclicInnerResidues_zero_left (d q : ℕ) (a r : List (List ℕ))
    (ha : ∀ p ∈ a, ∀ x ∈ p, x = 0) :
    negacyclicInnerResidues d q a r = List.replicate d 0 := by
  simp only [negacyclicInnerResidues, List.eq_replicate_iff, List.length_map, List.length_range,
    true_and]
  intro _ hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have hsum : (((a.zip r).map fun x => negacyclicMulResidues d q x.1 x.2).map fun p =>
      p.getD i 0).sum = 0 := by
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    rw [negacyclicMulResidues_zero_of_or d q p.1 p.2 (Or.inl (ha p.1 (List.of_mem_zip hp).1)),
      List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  rw [hsum, Nat.zero_mod]

/-- The native inner product computes `innerPoly`. -/
theorem negacyclicInnerResidues_polyVecResidues {k n q : ℕ} [NeZero q]
    (a r : Fin k → Fin n → ZMod q) :
    negacyclicInnerResidues n q (polyVecResidues a) (polyVecResidues r) =
      polyResidues (innerPoly a r) := by
  have hproducts : ((polyVecResidues a).zip (polyVecResidues r)).map
      (fun x => negacyclicMulResidues n q x.1 x.2) =
      List.ofFn fun j => polyResidues (negacyclicMul (a j) (r j)) := by
    apply List.ext_getElem (by simp [polyVecResidues]) fun j _ _ => ?_
    simpa only [polyVecResidues, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      polyResidues] using negacyclicMulResidues_ofFn (NeZero.pos q) _ _
  rw [negacyclicInnerResidues, hproducts]
  apply List.ext_getElem (by simp [polyResidues]) fun i h₁ _ => ?_
  have hi : i < n := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn, innerPoly,
    Finset.sum_apply, List.map_ofFn, Function.comp_def, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, List.sum_ofFn, ← ZMod.val_natCast, Nat.cast_sum]
  exact congrArg ZMod.val (Finset.sum_congr rfl fun _ _ => by simp [hi])

end Cslib.Crypto

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Coefficientwise addition of computed residue lists modulo a computed binary modulus. -/
@[fun_prop]
theorem addResidues {q : α → ℕ} {a b : α → List ℕ} (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hb : ComputableInPolyTime b input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.addResidues (q x) (a x) (b x)) input
      (encList encNat) := by
  realize_ppt [Cslib.Crypto.addResidues]

/-- Coefficientwise subtraction of computed residue lists modulo a computed binary modulus. -/
@[fun_prop]
theorem subResidues {q : α → ℕ} {a b : α → List ℕ} (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hb : ComputableInPolyTime b input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.subResidues (q x) (a x) (b x)) input
      (encList encNat) := by
  fun_prop [Cslib.Crypto.subResidues]

/-- Coefficientwise scaling of a computed residue list by a computed factor modulo a computed binary
modulus. -/
@[fun_prop]
theorem scaleResidues {q c : α → ℕ} {a : α → List ℕ} (hq : ComputableInPolyTime q input encNat)
    (hc : ComputableInPolyTime c input encNat)
    (ha : ComputableInPolyTime a input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.scaleResidues (q x) (c x) (a x)) input
      (encList encNat) := by
  realize_ppt [Cslib.Crypto.scaleResidues]

/-- Padding a computed residue list to a computed unary length modulo a computed binary modulus. -/
@[fun_prop]
theorem padResidues {d q : α → ℕ} {l : α → List ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.padResidues (d x) (q x) (l x)) input
      (encList encNat) := by
  realize_ppt [Cslib.Crypto.padResidues]

/-- Converts a list of signed integer coefficients to `d` canonical residues modulo `q`, padding
with zeros when shorter than `d`. -/
@[fun_prop]
theorem intListToRes {d q : α → ℕ} {l : α → List ℤ} (hd : ComputableInPolyTime d input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hl : ComputableInPolyTime l input (encList encIntBin)) :
    ComputableInPolyTime (fun x => (l x).map (fun c => (c % (q x : ℤ)).toNat) ++
      List.replicate (d x - (l x).length) 0) input (encList encNat) := by
  have hmod : ComputableInPolyTime (fun p : α × ℤ => (p.2 % (q p.1 : ℤ)).toNat)
      (encProd input encIntBin) encNat :=
    .comp .intBin_toNat (.intBin_emod' (.snd ..) (by realize_ppt))
  have hmap := ComputableInPolyTime.mapWith hmod .id' hl
  realize_ppt

/-- The native inner product with a computed unary degree and binary modulus. -/
@[fun_prop]
theorem negacyclicInnerResidues {n q : α → ℕ} {a r : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input Cslib.Crypto.encPolyVecResidues)
    (hr : ComputableInPolyTime r input Cslib.Crypto.encPolyVecResidues) :
    ComputableInPolyTime (fun x => Cslib.Crypto.negacyclicInnerResidues (n x) (q x) (a x) (r x))
      input (encList encNat) := by
  realize_ppt [Cslib.Crypto.negacyclicInnerResidues]

/-- Centered reduction modulo a computed binary modulus is polynomial-time. -/
@[fun_prop]
theorem valMinAbsResidue {m r : α → ℕ} (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => Cslib.Crypto.valMinAbsResidue (m x) (r x)) input encIntBin := by
  realize_ppt [Cslib.Crypto.valMinAbsResidue]

end Turing.MultiTapeTM.ComputableInPolyTime
