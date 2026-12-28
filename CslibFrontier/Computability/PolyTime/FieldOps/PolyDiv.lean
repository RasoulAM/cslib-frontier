/-
Copyright (c) 2026 Christian Reitwiessner, Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.PolyTime.FieldOps
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Last
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable polynomial-time univariate polynomial division, GCD, modular powers, and trace

This module lifts the little-endian coefficient-list polynomial arithmetic, Euclidean division,
modular exponentiation, Euclidean GCD, and characteristic-2 Frobenius trace polynomial
(`Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod`) of
`CslibFrontier/Foundations/Data/Polynomial/CoeffList/Arith.lean` and
`CslibFrontier/Foundations/Data/Polynomial/CoeffList/DivMod.lean` (Christian Reitwiessner,
Edward Lockhart, Samuel Schlesinger) to executable represented-field operations over
`Cslib.FieldOps`.

All polynomial outputs normalize coefficients via `ops.norm` and strip trailing zeros via
`Cslib.FieldOps.ptrim`. Both `ppowMod` (binary exponent `encNat`) and `tracePolyMod` (unary
degree `r`) guard `(ops.ptrim m).length ≤ 1` to return `[]` immediately and clamp intermediate
remainders to `(ops.ptrim m).length - 1`, ensuring unconditional `ComputableInPolyTime`
certificates without requiring `FieldOps.Lawful` while remaining identical to the mathematical
operations on every nonzero modulus under `FieldOps.Lawful`.

## Main definitions

* `Cslib.FieldOps.ptrim`, `Cslib.FieldOps.psub`, `Cslib.FieldOps.pshift`,
  `Cslib.FieldOps.pcauchyCoeff`, `Cslib.FieldOps.pmul`: trimmed subtraction, monomial shift, and
  Cauchy-product multiplication over `FieldOps`.
* `Cslib.FieldOps.pdivModStep`, `Cslib.FieldOps.pdivMod`, `Cslib.FieldOps.pdiv`,
  `Cslib.FieldOps.pmod`: iterative Euclidean polynomial long division over `FieldOps`.
* `Cslib.FieldOps.ppowModStep`, `Cslib.FieldOps.ppowMod`: binary modular polynomial
  exponentiation with constant/zero-modulus guard.
* `Cslib.FieldOps.pgcdStep`, `Cslib.FieldOps.pgcd`: iterative Euclidean polynomial GCD over
  `FieldOps`.
* `Cslib.FieldOps.tracePolyModStep`, `Cslib.FieldOps.tracePolyMod`: Frobenius trace polynomial
  modulo a polynomial over `FieldOps`.

## Main results

* `Cslib.FieldOps.RingLawful.toRing_pcauchyCoeff`, `.ofCoeffList_ptrim`, `.ofCoeffList_psub`,
  `.ofCoeffList_pshift`, `.ofCoeffList_pmul`: polynomial-ring correspondence in `R[X]` over any
  commutative ring `R`.
* `Cslib.FieldOps.Lawful.ptrim_map`, `.psub_map`, `.pshift_map`, `.pmul_map`, `.pdivMod_map`,
  `.pdiv_map`, `.pmod_map`, `.ppowMod_map`, `.pgcd_map`, `.tracePolyMod_map`: exact list-level
  correspondence with `Polynomial.CoeffList` and
  `Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod` under `FieldOps.Lawful`.
* `Cslib.FieldOps.Lawful.ofCoeffList_pdiv`, `.ofCoeffList_pmod`, `.ofCoeffList_ppowMod`,
  `.ofCoeffList_pgcd`, `.ofCoeffList_tracePolyMod`: field-level polynomial correspondence in `F[X]`.
* `Cslib.FieldOps.IsPolyTime.ptrim`, `.psub`, `.pshift`, `.pmul`, `.pdivMod`, `.pdiv`, `.pmod`,
  `.ppowMod`, `.pgcd`, `.tracePolyMod`: unconditional compositional
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates (binary `encNat` exponent for `ppowMod`,
  unary `r` for `tracePolyMod`).

## References

* [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013],
  Chapter 14 (§§14.3, 14.5 and Exercise 14.16)
-/

public section

namespace Cslib.FieldOps

open Polynomial Polynomial.CoeffList Turing.MultiTapeTM

/-! ### Executable univariate polynomial operations over `FieldOps` -/

section Defs

variable {α : Type}

/-- Strip trailing zero coefficients (modulo `ops.norm`) from a little-endian coefficient list and
normalize all remaining coefficients with `ops.norm`. -/
@[expose] def ptrim (ops : FieldOps α) [DecidableEq α] (p : List α) : List α :=
  let z0 := ops.norm ops.zero
  ((List.range p.length).find? fun i =>
    !decide (ops.norm (p.getD (p.length - 1 - i) ops.zero) = z0)).elim [] fun i =>
      (p.take (p.length - i)).map ops.norm

/-- Trimmed coefficientwise difference of two little-endian polynomial coefficient lists over
`ops`. -/
@[expose] def psub (ops : FieldOps α) [DecidableEq α] (P Q : List α) : List α :=
  ops.ptrim ((List.range (max P.length Q.length)).map fun k =>
    ops.sub (P.getD k ops.zero) (Q.getD k ops.zero))

/-- Trimmed monomial shift `X ^ k * P` by prepending `k` copies of `ops.zero` and trimming. -/
@[expose] def pshift (ops : FieldOps α) [DecidableEq α] (k : ℕ) (P : List α) : List α :=
  ops.ptrim (List.replicate k ops.zero ++ P)

/-- Degree-`k` coefficient of the Cauchy product of `P` and `Q` over `ops`. -/
@[expose] def pcauchyCoeff (ops : FieldOps α) (P Q : List α) (k : ℕ) : α :=
  (List.range (k + 1)).foldl
    (fun acc i => ops.add acc (ops.mul (P.getD i ops.zero) (Q.getD (k - i) ops.zero)))
    ops.zero

/-- Trimmed Cauchy-product multiplication of two little-endian polynomial coefficient lists over
`ops`. -/
@[expose] def pmul (ops : FieldOps α) [DecidableEq α] (P Q : List α) : List α :=
  if P.isEmpty || Q.isEmpty then []
  else ops.ptrim ((List.range (P.length + Q.length - 1)).map (ops.pcauchyCoeff P Q))

/-- One step of Euclidean polynomial long division of `(quotient, remainder)` by `b` over `ops`. -/
@[expose] def pdivModStep (ops : FieldOps α) [DecidableEq α]
    (b : List α) (st : List α × List α) : List α × List α :=
  let r := ops.ptrim st.2
  if r.length < b.length || b.isEmpty then (ops.ptrim st.1, r)
  else
    let d := r.length - b.length
    let c := ops.mul (r.getD (r.length - 1) ops.zero) (ops.inv (b.getD (b.length - 1) ops.zero))
    (ops.ptrim (ops.padd st.1 (ops.pshift d [c])),
     ops.psub r (ops.psmul c (ops.pshift d b)))

/-- Computable Euclidean `(quotient, remainder)` of `a` divided by `b` over `ops`. -/
@[expose] def pdivMod (ops : FieldOps α) [DecidableEq α] (a b : List α) : List α × List α :=
  (ops.pdivModStep (ops.ptrim b))^[a.length] ([], ops.ptrim a)

/-- Computable Euclidean quotient of `a` divided by `b` over `ops`, trimmed and normalized. -/
@[expose] def pdiv (ops : FieldOps α) [DecidableEq α] (a b : List α) : List α :=
  (ops.pdivMod a b).1

/-- Computable Euclidean remainder of `a` modulo `b` over `ops`, trimmed and normalized. -/
@[expose] def pmod (ops : FieldOps α) [DecidableEq α] (a b : List α) : List α :=
  (ops.pdivMod a b).2

/-- One binary square-and-multiply step modulo `m'` for `ppowMod`, clamping output length to
`m'.length - 1` so encoded intermediate sizes stay bounded even without `Lawful`. -/
@[expose] def ppowModStep (ops : FieldOps α) [DecidableEq α]
    (base m' acc : List α) (bit : Bool) : List α :=
  let sq := (ops.pmod (ops.pmul acc acc) m').take (m'.length - 1)
  if bit then (ops.pmod (ops.pmul sq base) m').take (m'.length - 1) else sq

/-- Binary modular polynomial exponentiation `base ^ e mod m` over `ops`. Returns `[]`
immediately whenever `(ops.ptrim m).length ≤ 1` (covering both constant moduli, where every
remainder is `0`, and the zero modulus, preventing exponential degree blowup in `log e`). -/
@[expose] def ppowMod (ops : FieldOps α) [DecidableEq α]
    (base : List α) (e : ℕ) (m : List α) : List α :=
  let m' := ops.ptrim m
  if m'.length ≤ 1 then []
  else
    let base' := (ops.pmod base m').take (m'.length - 1)
    e.bits.reverse.foldl (ops.ppowModStep base' m') [ops.norm ops.one]

/-- One step of the Euclidean polynomial GCD algorithm on `(x, y)` over `ops`. -/
@[expose] def pgcdStep (ops : FieldOps α) [DecidableEq α]
    (st : List α × List α) : List α × List α :=
  if st.2.isEmpty then st else (st.2, ops.pmod st.1 st.2)

/-- Computable Euclidean polynomial GCD of `a` and `b` over `ops`, trimmed and normalized. -/
@[expose] def pgcd (ops : FieldOps α) [DecidableEq α] (a b : List α) : List α :=
  (ops.pgcdStep^[a.length + b.length + 1] (ops.ptrim a, ops.ptrim b)).1

/-- One squaring-and-accumulating step of `tracePolyMod` modulo `g'`, clamping both components
to length at most `g'.length - 1` so encoded intermediate sizes stay bounded even without
`Lawful`. -/
@[expose] def tracePolyModStep (ops : FieldOps α) [DecidableEq α]
    (g' : List α) (st : List α × List α) : List α × List α :=
  ((ops.ptrim (ops.padd st.1 st.2)).take (g'.length - 1),
   (ops.pmod (ops.pmul st.2 st.2) g').take (g'.length - 1))

/-- Frobenius trace polynomial `∑_{k=0}^{r-1} (a * X)^(2^k) mod g` over `ops` with unary `r`.
Returns `[]` immediately whenever `(ops.ptrim g).length ≤ 1` (covering both constant moduli,
where every residue is `0`, and the zero modulus, preventing exponential degree blowup in `r`). -/
@[expose] def tracePolyMod (ops : FieldOps α) [DecidableEq α]
    (r : ℕ) (a : α) (g : List α) : List α :=
  let g' := ops.ptrim g
  if g'.length ≤ 1 then []
  else
    ((ops.tracePolyModStep g')^[r]
      ([], (ops.pmod [ops.zero, a] g').take (g'.length - 1))).1

end Defs

/-! ### Unconditional structural bounds and normalization closure -/

section Structural

variable {α : Type} [DecidableEq α]

/-- Trimming the empty list yields `[]`. -/
@[simp, scoped grind =]
theorem ptrim_nil (ops : FieldOps α) : ops.ptrim [] = [] := rfl

/-- Trimming never increases list length. -/
theorem length_ptrim_le (ops : FieldOps α) (p : List α) : (ops.ptrim p).length ≤ p.length := by
  dsimp only [ptrim]
  cases (List.range p.length).find? _ with
  | none => simp
  | some i =>
    simp only [Option.elim_some, List.length_map, List.length_take]
    omega

scoped grind_pattern length_ptrim_le => (ops.ptrim p).length

/-- Every entry of `ops.ptrim p` satisfies any predicate satisfied by every `ops.norm` output. -/
theorem mem_ptrim_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (p : List α) {v : α} (hv : v ∈ ops.ptrim p) : P v := by
  dsimp only [ptrim] at hv
  cases h : (List.range p.length).find? _ with
  | none =>
    rw [h, Option.elim_none] at hv
    exact nomatch hv
  | some i =>
    rw [h, Option.elim_some] at hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hv
    exact hnorm a

/-- Length bound on `ops.psub`. -/
theorem length_psub_le (ops : FieldOps α) (P Q : List α) :
    (ops.psub P Q).length ≤ max P.length Q.length :=
  (ops.length_ptrim_le _).trans (by simp)

scoped grind_pattern length_psub_le => (ops.psub P Q).length

/-- Every entry of `ops.psub P Q` satisfies any predicate closed under `ops.norm`. -/
theorem mem_psub_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (p q : List α) {v : α} (hv : v ∈ ops.psub p q) : P v :=
  ops.mem_ptrim_closed hnorm _ hv

/-- Shifting the empty list always returns `[]`. -/
@[simp, scoped grind =]
theorem pshift_nil (ops : FieldOps α) (k : ℕ) : ops.pshift k [] = [] := by
  dsimp only [pshift, ptrim]
  rw [List.append_nil, List.find?_range_eq_none.2]
  · rfl
  · intro i hi
    simp only [List.length_replicate] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    simp

/-- Length bound on `ops.pshift`. -/
theorem length_pshift_le (ops : FieldOps α) (k : ℕ) (P : List α) :
    (ops.pshift k P).length ≤ k + P.length :=
  (ops.length_ptrim_le _).trans (by simp)

scoped grind_pattern length_pshift_le => (ops.pshift k P).length

/-- Every entry of `ops.pshift k P` satisfies any predicate closed under `ops.norm`. -/
theorem mem_pshift_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (k : ℕ) (p : List α) {v : α} (hv : v ∈ ops.pshift k p) : P v :=
  ops.mem_ptrim_closed hnorm _ hv

/-- Multiplying `[]` on the left yields `[]`. -/
@[simp, scoped grind =]
theorem pmul_nil_left (ops : FieldOps α) (Q : List α) : ops.pmul [] Q = [] := by
  simp [pmul]

/-- Multiplying `[]` on the right yields `[]`. -/
@[simp, scoped grind =]
theorem pmul_nil_right (ops : FieldOps α) (P : List α) : ops.pmul P [] = [] := by
  simp [pmul]

/-- Length bound on `ops.pmul`. -/
theorem length_pmul_le (ops : FieldOps α) (P Q : List α) :
    (ops.pmul P Q).length ≤ P.length + Q.length - 1 := by
  dsimp only [pmul]
  split_ifs
  · exact Nat.zero_le _
  · exact (ops.length_ptrim_le _).trans (by simp)

scoped grind_pattern length_pmul_le => (ops.pmul P Q).length

/-- Every entry of `ops.pmul P Q` satisfies any predicate closed under `ops.norm`. -/
theorem mem_pmul_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (p q : List α) {v : α} (hv : v ∈ ops.pmul p q) : P v := by
  dsimp only [pmul] at hv
  split_ifs at hv
  · exact nomatch hv
  · exact ops.mem_ptrim_closed hnorm _ hv

private theorem pdivModStep_inv (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (b : List α) {n : ℕ} {st : List α × List α}
    (h1 : st.1.length ≤ n) (h2 : st.2.length ≤ n) :
    let st' := ops.pdivModStep b st
    st'.1.length ≤ n ∧ st'.2.length ≤ n ∧ (∀ v ∈ st'.1, P v) ∧ (∀ v ∈ st'.2, P v) := by
  dsimp only [pdivModStep]
  have hr : (ops.ptrim st.2).length ≤ n := (ops.length_ptrim_le st.2).trans h2
  split_ifs with h
  · exact ⟨(ops.length_ptrim_le st.1).trans h1, hr,
      fun _ hv => ops.mem_ptrim_closed hnorm _ hv, fun _ hv => ops.mem_ptrim_closed hnorm _ hv⟩
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
      List.isEmpty_eq_false_iff] at h
    have hbpos : 0 < b.length := List.length_pos_of_ne_nil h.2
    refine ⟨(ops.length_ptrim_le _).trans ?_, (ops.length_psub_le _ _).trans ?_,
      fun _ hv => ops.mem_ptrim_closed hnorm _ hv, fun _ hv => ops.mem_psub_closed hnorm _ _ hv⟩
    · rw [length_padd]
      have hsh := ops.length_pshift_le ((ops.ptrim st.2).length - b.length)
        [ops.mul ((ops.ptrim st.2).getD ((ops.ptrim st.2).length - 1) ops.zero)
          (ops.inv (b.getD (b.length - 1) ops.zero))]
      simp only [List.length_singleton] at hsh
      exact max_le h1 (by omega)
    · have hsh := ops.length_pshift_le ((ops.ptrim st.2).length - b.length) b
      rw [length_psmul]
      exact max_le hr (by omega)

private theorem pdivMod_iterate_inv (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (a b : List α) (k : ℕ) :
    let st := (ops.pdivModStep b)^[k] ([], ops.ptrim a)
    st.1.length ≤ a.length ∧ st.2.length ≤ a.length ∧
      (∀ v ∈ st.1, P v) ∧ (∀ v ∈ st.2, P v) := by
  induction k with
  | zero =>
    exact ⟨by simp, ops.length_ptrim_le a, by simp, fun _ hv => ops.mem_ptrim_closed hnorm _ hv⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact pdivModStep_inv ops hnorm b ih.1 ih.2.1

/-- Unconditional length bound `(ops.pdiv a b).length ≤ a.length`. -/
theorem length_pdiv_le (ops : FieldOps α) (a b : List α) : (ops.pdiv a b).length ≤ a.length :=
  (pdivMod_iterate_inv ops (P := fun _ => True) (fun _ => trivial) a (ops.ptrim b) a.length).1

scoped grind_pattern length_pdiv_le => (ops.pdiv a b).length

/-- Unconditional length bound `(ops.pmod a b).length ≤ a.length`. -/
theorem length_pmod_le (ops : FieldOps α) (a b : List α) : (ops.pmod a b).length ≤ a.length :=
  (pdivMod_iterate_inv ops (P := fun _ => True) (fun _ => trivial) a (ops.ptrim b) a.length).2.1

scoped grind_pattern length_pmod_le => (ops.pmod a b).length

/-- Every entry of `ops.pdiv a b` satisfies any predicate closed under `ops.norm`. -/
theorem mem_pdiv_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (a b : List α) {v : α} (hv : v ∈ ops.pdiv a b) : P v :=
  (pdivMod_iterate_inv ops hnorm a (ops.ptrim b) a.length).2.2.1 v hv

/-- Every entry of `ops.pmod a b` satisfies any predicate closed under `ops.norm`. -/
theorem mem_pmod_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (a b : List α) {v : α} (hv : v ∈ ops.pmod a b) : P v :=
  (pdivMod_iterate_inv ops hnorm a (ops.ptrim b) a.length).2.2.2 v hv

/-- Constant or zero modulus guard for `ppowMod`: returns `[]` whenever `(ops.ptrim m).length ≤ 1`.
-/
theorem ppowMod_of_length_ptrim_le_one (ops : FieldOps α) (base : List α) (e : ℕ) {m : List α}
    (hm : (ops.ptrim m).length ≤ 1) : ops.ppowMod base e m = [] := by
  simp [ppowMod, hm]

/-- Zero modulus returns `[]` for `ppowMod`. -/
@[simp, scoped grind =]
theorem ppowMod_nil (ops : FieldOps α) (base : List α) (e : ℕ) : ops.ppowMod base e [] = [] :=
  ops.ppowMod_of_length_ptrim_le_one base e (by simp)

private theorem ppowModStep_inv (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (base m' acc : List α) (bit : Bool) :
    (ops.ppowModStep base m' acc bit).length ≤ m'.length - 1 ∧
      ∀ v ∈ ops.ppowModStep base m' acc bit, P v := by
  dsimp only [ppowModStep]
  split_ifs <;> exact ⟨List.length_take_le _ _,
    fun _ hv => ops.mem_pmod_closed hnorm _ _ (List.mem_of_mem_take hv)⟩

/-- Unconditional length bound `(ops.ppowMod base e m).length ≤ (ops.ptrim m).length - 1`. -/
theorem length_ppowMod_le (ops : FieldOps α) (base : List α) (e : ℕ) (m : List α) :
    (ops.ppowMod base e m).length ≤ (ops.ptrim m).length - 1 := by
  dsimp only [ppowMod]
  split_ifs with hm
  · exact Nat.zero_le _
  · have hstep : ∀ (w : List Bool) (acc : List α), acc.length ≤ (ops.ptrim m).length - 1 →
        (w.foldl (ops.ppowModStep ((ops.pmod base (ops.ptrim m)).take ((ops.ptrim m).length - 1))
          (ops.ptrim m)) acc).length ≤ (ops.ptrim m).length - 1 := fun w => by
      induction w with
      | nil => exact fun _ h => h
      | cons b ws ih =>
        intro acc _
        exact ih _ (ppowModStep_inv ops (P := fun _ => True) (fun _ => trivial) _ _ _ _).1
    exact hstep _ _ (by simp; omega)

scoped grind_pattern length_ppowMod_le => (ops.ppowMod base e m).length

/-- Every entry of `ops.ppowMod base e m` satisfies any predicate closed under `ops.norm`. -/
theorem mem_ppowMod_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (base : List α) (e : ℕ) (m : List α) {v : α}
    (hv : v ∈ ops.ppowMod base e m) : P v := by
  dsimp only [ppowMod] at hv
  split_ifs at hv
  · exact nomatch hv
  · have hfold : ∀ (w : List Bool) (acc : List α), (∀ u ∈ acc, P u) →
        ∀ u ∈ w.foldl (ops.ppowModStep ((ops.pmod base (ops.ptrim m)).take
          ((ops.ptrim m).length - 1)) (ops.ptrim m)) acc, P u := fun w => by
      induction w with
      | nil => exact fun _ h => h
      | cons b ws ih =>
        intro acc _
        exact ih _ (ppowModStep_inv ops hnorm _ _ _ _).2
    exact hfold _ _ (fun u hu => by simpa [List.mem_singleton.1 hu] using hnorm ops.one) v hv

private theorem pgcd_iterate_inv (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (a b : List α) (k : ℕ) :
    let st := ops.pgcdStep^[k] (ops.ptrim a, ops.ptrim b)
    st.1.length ≤ max a.length b.length ∧ st.2.length ≤ max a.length b.length ∧
      (∀ v ∈ st.1, P v) ∧ (∀ v ∈ st.2, P v) := by
  induction k with
  | zero =>
    exact ⟨(ops.length_ptrim_le a).trans (le_max_left _ _),
      (ops.length_ptrim_le b).trans (le_max_right _ _),
      fun _ hv => ops.mem_ptrim_closed hnorm _ hv, fun _ hv => ops.mem_ptrim_closed hnorm _ hv⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [pgcdStep]
    split_ifs
    · exact ih
    · exact ⟨ih.2.1, (ops.length_pmod_le _ _).trans ih.1, ih.2.2.2,
        fun _ hv => ops.mem_pmod_closed hnorm _ _ hv⟩

/-- Unconditional length bound `(ops.pgcd a b).length ≤ max a.length b.length`. -/
theorem length_pgcd_le (ops : FieldOps α) (a b : List α) :
    (ops.pgcd a b).length ≤ max a.length b.length :=
  (pgcd_iterate_inv ops (P := fun _ => True) (fun _ => trivial) a b (a.length + b.length + 1)).1

scoped grind_pattern length_pgcd_le => (ops.pgcd a b).length

/-- Every entry of `ops.pgcd a b` satisfies any predicate closed under `ops.norm`. -/
theorem mem_pgcd_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (a b : List α) {v : α} (hv : v ∈ ops.pgcd a b) : P v :=
  (pgcd_iterate_inv ops hnorm a b (a.length + b.length + 1)).2.2.1 v hv

/-- Constant or zero modulus guard for `tracePolyMod`: returns `[]` whenever
`(ops.ptrim g).length ≤ 1`. -/
theorem tracePolyMod_of_length_ptrim_le_one (ops : FieldOps α) (r : ℕ) (a : α) {g : List α}
    (hg : (ops.ptrim g).length ≤ 1) : ops.tracePolyMod r a g = [] := by
  simp [tracePolyMod, hg]

/-- Zero modulus returns `[]` for `tracePolyMod`. -/
@[simp, scoped grind =]
theorem tracePolyMod_nil (ops : FieldOps α) (r : ℕ) (a : α) : ops.tracePolyMod r a [] = [] :=
  ops.tracePolyMod_of_length_ptrim_le_one r a (by simp)

/-- Zero degree `r = 0` returns `[]` for `tracePolyMod`. -/
@[simp, scoped grind =]
theorem tracePolyMod_zero (ops : FieldOps α) (a : α) (g : List α) :
    ops.tracePolyMod 0 a g = [] := by
  simp [tracePolyMod]

private theorem tracePolyMod_iterate_inv (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (a : α) (g' : List α) (k : ℕ) :
    let st := (ops.tracePolyModStep g')^[k] ([], (ops.pmod [ops.zero, a] g').take (g'.length - 1))
    st.1.length ≤ g'.length - 1 ∧ st.2.length ≤ g'.length - 1 ∧
      (∀ v ∈ st.1, P v) ∧ (∀ v ∈ st.2, P v) := by
  induction k with
  | zero =>
    exact ⟨Nat.zero_le _, List.length_take_le _ _, by simp,
      fun _ hv => ops.mem_pmod_closed hnorm _ _ (List.mem_of_mem_take hv)⟩
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    dsimp only [tracePolyModStep]
    exact ⟨List.length_take_le _ _, List.length_take_le _ _,
      fun _ hv => ops.mem_ptrim_closed hnorm _ (List.mem_of_mem_take hv),
      fun _ hv => ops.mem_pmod_closed hnorm _ _ (List.mem_of_mem_take hv)⟩

/-- Unconditional length bound `(ops.tracePolyMod r a g).length ≤ (ops.ptrim g).length - 1`. -/
theorem length_tracePolyMod_le (ops : FieldOps α) (r : ℕ) (a : α) (g : List α) :
    (ops.tracePolyMod r a g).length ≤ (ops.ptrim g).length - 1 := by
  dsimp only [tracePolyMod]
  split_ifs
  · exact Nat.zero_le _
  · exact (tracePolyMod_iterate_inv ops (P := fun _ => True) (fun _ => trivial)
      a (ops.ptrim g) r).1

scoped grind_pattern length_tracePolyMod_le => (ops.tracePolyMod r a g).length

/-- Every entry of `ops.tracePolyMod r a g` satisfies any predicate closed under `ops.norm`. -/
theorem mem_tracePolyMod_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (r : ℕ) (a : α) (g : List α) {v : α}
    (hv : v ∈ ops.tracePolyMod r a g) : P v := by
  dsimp only [tracePolyMod] at hv
  split_ifs at hv
  · exact nomatch hv
  · exact (tracePolyMod_iterate_inv ops hnorm a (ops.ptrim g) r).2.2.1 v hv

end Structural

/-! ### Algebraic correspondence under `FieldOps.RingLawful` and `FieldOps.Lawful` -/

namespace RingLawful

variable {α : Type} {R : Type*} [CommRing R] {ops : FieldOps α} {toRing : α → R}

/-- `ops.pcauchyCoeff P Q k` represents the degree-`k` Cauchy-product coefficient of `P` and `Q`. -/
theorem toRing_pcauchyCoeff (h : ops.RingLawful toRing) (P Q : List α) (k : ℕ) :
    toRing (ops.pcauchyCoeff P Q k) =
      Cslib.ForMathlib.Polynomial.CoeffList.cauchyCoeff (P.map toRing) (Q.map toRing) k := by
  have hfold : ∀ m, toRing ((List.range m).foldl
      (fun acc i => ops.add acc (ops.mul (P.getD i ops.zero) (Q.getD (k - i) ops.zero))) ops.zero) =
      ((List.range m).map fun i => (P.map toRing).getD i 0 * (Q.map toRing).getD (k - i) 0).sum :=
    fun m => by
      induction m with
      | zero => simp [h.toRing_zero]
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          h.toRing_add, h.toRing_mul, ih, ← h.toRing_zero, List.getD_map, List.getD_map]
  exact hfold (k + 1)

/-- `ops.ptrim` preserves the represented polynomial in `R[X]`. -/
theorem ofCoeffList_ptrim [DecidableEq α] (h : ops.RingLawful toRing) (p : List α) :
    ofCoeffList ((ops.ptrim p).map toRing) = ofCoeffList (p.map toRing) := by
  have hzero_of : ∀ {a}, ops.norm a = ops.norm ops.zero → toRing a = 0 := fun ha => by
    have := congrArg toRing ha
    rwa [h.toRing_norm, h.toRing_norm, h.toRing_zero] at this
  dsimp only [ptrim]
  cases hfind : (List.range p.length).find? (fun i =>
      !decide (ops.norm (p.getD (p.length - 1 - i) ops.zero) = ops.norm ops.zero)) with
  | none =>
    rw [Option.elim_none, List.map_nil, ofCoeffList_nil]
    symm
    ext k
    rw [coeff_ofCoeffList, coeff_zero]
    by_cases hk : k < p.length
    · have h0 := List.find?_range_eq_none.1 hfind (p.length - 1 - k) (by omega)
      simp only [Bool.not_not, decide_eq_true_eq] at h0
      rw [show p.length - 1 - (p.length - 1 - k) = k by omega] at h0
      rw [← h.toRing_zero, List.getD_map, h.toRing_zero]
      exact hzero_of h0
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  | some i =>
    obtain ⟨_, hi_mem, hi_prev⟩ := List.find?_range_eq_some.1 hfind
    have hilt : i < p.length := List.mem_range.1 hi_mem
    rw [Option.elim_some, List.map_map,
      show toRing ∘ ops.norm = toRing from funext h.toRing_norm]
    ext k
    rw [coeff_ofCoeffList, coeff_ofCoeffList]
    by_cases hk : k < p.length - i
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_map, List.getElem_map, List.getElem_take]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      by_cases hkp : k < p.length
      · have h0 := hi_prev (p.length - 1 - k) (by omega)
        simp only [Bool.not_not, decide_eq_true_eq] at h0
        rw [show p.length - 1 - (p.length - 1 - k) = k by omega,
          List.getD_eq_getElem _ _ hkp] at h0
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
        exact (hzero_of h0).symm
      · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- `ops.psub` represents polynomial subtraction in `R[X]`. -/
theorem ofCoeffList_psub [DecidableEq α] (h : ops.RingLawful toRing) (P Q : List α) :
    ofCoeffList ((ops.psub P Q).map toRing) =
      ofCoeffList (P.map toRing) - ofCoeffList (Q.map toRing) := by
  rw [psub, h.ofCoeffList_ptrim]
  ext k
  rw [coeff_ofCoeffList, coeff_sub, coeff_ofCoeffList, coeff_ofCoeffList]
  by_cases hk : k < max P.length Q.length
  · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_map,
      List.getElem_range, h.toRing_sub, ← h.toRing_zero, List.getD_map, List.getD_map]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega), sub_self]

/-- `ops.pshift` represents monomial multiplication `X ^ k * ·` in `R[X]`. -/
theorem ofCoeffList_pshift [DecidableEq α] (h : ops.RingLawful toRing) (k : ℕ) (P : List α) :
    ofCoeffList ((ops.pshift k P).map toRing) = X ^ k * ofCoeffList (P.map toRing) := by
  rw [pshift, h.ofCoeffList_ptrim, List.map_append, List.map_replicate, h.toRing_zero,
    ofCoeffList_replicate_append]

/-- `ops.pmul` represents polynomial multiplication in `R[X]`. -/
theorem ofCoeffList_pmul [DecidableEq α] (h : ops.RingLawful toRing) (P Q : List α) :
    ofCoeffList ((ops.pmul P Q).map toRing) =
      ofCoeffList (P.map toRing) * ofCoeffList (Q.map toRing) := by
  dsimp only [pmul]
  split_ifs with hemp
  · rcases (by simpa [List.isEmpty_iff] using hemp : P = [] ∨ Q = []) with rfl | rfl <;> simp
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, List.isEmpty_eq_false_iff] at hemp
    have hPpos := List.length_pos_of_ne_nil hemp.1
    have hQpos := List.length_pos_of_ne_nil hemp.2
    rw [h.ofCoeffList_ptrim, List.map_map]
    have hmul : (List.range (P.length + Q.length - 1)).map (toRing ∘ ops.pcauchyCoeff P Q) =
        Cslib.ForMathlib.Polynomial.CoeffList.mulJet (P.length + Q.length - 1)
          (P.map toRing) (Q.map toRing) :=
      List.map_congr_left fun k _ => h.toRing_pcauchyCoeff P Q k
    rw [hmul]
    refine Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_mulJet rfl rfl
      (natDegree_mul_le.trans_lt ?_)
    have hPdeg := natDegree_ofCoeffList_le (P.map toRing)
    have hQdeg := natDegree_ofCoeffList_le (Q.map toRing)
    simp only [List.length_map] at hPdeg hQdeg
    omega

end RingLawful

namespace Lawful

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
variable {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- `(ops.ptrim p).map toField` is always trimmed. -/
theorem isTrimmed_map_ptrim (h : ops.Lawful toField q) (p : List α) :
    CoeffList.IsTrimmed ((ops.ptrim p).map toField) := by
  dsimp only [ptrim]
  cases hfind : (List.range p.length).find? (fun i =>
      !decide (ops.norm (p.getD (p.length - 1 - i) ops.zero) = ops.norm ops.zero)) with
  | none =>
    rw [Option.elim_none, List.map_nil]
    exact isTrimmed_nil
  | some i =>
    obtain ⟨hi_pred, hi_mem, _⟩ := List.find?_range_eq_some.1 hfind
    have hilt : i < p.length := List.mem_range.1 hi_mem
    have hidx : p.length - 1 - i < p.length := by omega
    rw [Option.elim_some, List.map_map,
      show toField ∘ ops.norm = toField from funext h.toRing_norm]
    have hsplit : p.take (p.length - i) = p.take (p.length - 1 - i) ++ [p[p.length - 1 - i]] := by
      rw [show p.length - i = (p.length - 1 - i) + 1 by omega]
      exact List.take_succ_eq_append_getElem hidx
    rw [hsplit, List.map_append, List.map_singleton]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, h.norm_eq_iff, h.toRing_zero,
      List.getD_eq_getElem _ _ hidx] at hi_pred
    exact isTrimmed_append_singleton _ hi_pred

/-- Exact correspondence between `ops.ptrim` and `Polynomial.CoeffList.trim`. -/
theorem ptrim_map [DecidableEq F] (h : ops.Lawful toField q) (p : List α) :
    (ops.ptrim p).map toField = CoeffList.trim (p.map toField) :=
  (h.isTrimmed_map_ptrim p).eq_of_ofCoeffList_eq (isTrimmed_trim _)
    (by rw [h.toRingLawful.ofCoeffList_ptrim, ofCoeffList_trim])

private theorem ptrim_padd_map [DecidableEq F] (h : ops.Lawful toField q) (P Q : List α) :
    (ops.ptrim (ops.padd P Q)).map toField = CoeffList.add (P.map toField) (Q.map toField) := by
  rw [h.ptrim_map]
  exact (isTrimmed_trim _).eq_of_ofCoeffList_eq (isTrimmed_add _ _) (by
    rw [ofCoeffList_trim, h.toRingLawful.ofCoeffList_padd, ofCoeffList_add])

/-- Exact correspondence between `ops.psub` and `Polynomial.CoeffList.sub`. -/
theorem psub_map [DecidableEq F] (h : ops.Lawful toField q) (P Q : List α) :
    (ops.psub P Q).map toField = CoeffList.sub (P.map toField) (Q.map toField) := by
  have htrim : CoeffList.IsTrimmed ((ops.psub P Q).map toField) := h.isTrimmed_map_ptrim _
  exact htrim.eq_of_ofCoeffList_eq (isTrimmed_sub _ _)
    (by rw [h.toRingLawful.ofCoeffList_psub, ofCoeffList_sub])

/-- Exact correspondence between `ops.pshift` and `Polynomial.CoeffList.shift`. -/
theorem pshift_map [DecidableEq F] (h : ops.Lawful toField q) (k : ℕ) (P : List α) :
    (ops.pshift k P).map toField = CoeffList.shift k (P.map toField) := by
  rw [pshift, h.ptrim_map, CoeffList.shift, List.map_append, List.map_replicate, h.toRing_zero]

/-- Exact correspondence between `ops.pmul` and `Polynomial.CoeffList.mul`. -/
theorem pmul_map [DecidableEq F] (h : ops.Lawful toField q) (P Q : List α) :
    (ops.pmul P Q).map toField = CoeffList.mul (P.map toField) (Q.map toField) := by
  dsimp only [pmul, CoeffList.mul]
  simp only [List.isEmpty_map]
  split_ifs
  · rfl
  · rw [h.ptrim_map, List.map_map, List.length_map, List.length_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    exact h.toRingLawful.toRing_pcauchyCoeff P Q k

private theorem pdivModStep_map [DecidableEq F] (h : ops.Lawful toField q) {b : List α}
    (hb : CoeffList.IsTrimmed (b.map toField)) (st : List α × List α) :
    ((ops.pdivModStep b st).1.map toField, (ops.pdivModStep b st).2.map toField) =
      CoeffList.divModStep (b.map toField) (st.1.map toField, st.2.map toField) := by
  dsimp only [pdivModStep, CoeffList.divModStep]
  have hr : (ops.ptrim st.2).map toField = CoeffList.trim (st.2.map toField) := h.ptrim_map st.2
  have hlen_r : (ops.ptrim st.2).length = (CoeffList.trim (st.2.map toField)).length := by
    rw [← hr, List.length_map]
  have hlen_b : b.length = (b.map toField).length := (List.length_map ..).symm
  have hcond_eq :
      ((ops.ptrim st.2).length < b.length || b.isEmpty) =
        ((CoeffList.trim (st.2.map toField)).length < (b.map toField).length ||
          (b.map toField).isEmpty) := by
    rw [hlen_r, hlen_b, List.isEmpty_map]
  rw [hcond_eq]
  split_ifs with hcond
  · exact Prod.ext (h.ptrim_map st.1) hr
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt,
      List.isEmpty_eq_false_iff] at hcond
    have hbne : b.map toField ≠ [] := hcond.2
    have hbpos : 0 < b.length := by simpa using List.length_pos_of_ne_nil hbne
    have hrne : (ops.ptrim st.2).map toField ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_map, List.length_nil] at this
      omega
    have hlc_ne : (b.map toField).getLastD 0 ≠ 0 := hb.leadingCoeff_ofCoeffList ▸
      leadingCoeff_ne_zero.mpr (hb.ofCoeffList_ne_zero hbne)
    have hlast_b : toField (b.getD (b.length - 1) ops.zero) = (b.map toField).getLastD 0 := by
      rw [List.getLastD_eq_getElem _ _ hbne, List.getD_eq_getElem _ _ (by omega)]
      simp only [List.length_map, List.getElem_map]
    have hlast_r : toField ((ops.ptrim st.2).getD ((ops.ptrim st.2).length - 1) ops.zero) =
        (CoeffList.trim (st.2.map toField)).getLastD 0 := by
      rw [← hr, List.getLastD_eq_getElem _ _ hrne, List.getD_eq_getElem _ _ (by omega)]
      simp only [List.length_map, List.getElem_map]
    have hc : toField (ops.mul ((ops.ptrim st.2).getD ((ops.ptrim st.2).length - 1) ops.zero)
        (ops.inv (b.getD (b.length - 1) ops.zero))) =
        (CoeffList.trim (st.2.map toField)).getLastD 0 / (b.map toField).getLastD 0 := by
      rw [h.toRing_mul, hlast_r, h.toField_inv (hlast_b ▸ hlc_ne), hlast_b, div_eq_mul_inv]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [h.ptrim_padd_map, h.pshift_map, List.map_singleton, hc, hlen_r, hlen_b]
    · dsimp only
      rw [h.psub_map, hr]
      refine (isTrimmed_sub _ _).eq_of_ofCoeffList_eq (isTrimmed_sub _ _) ?_
      rw [ofCoeffList_sub, ofCoeffList_sub, h.toRingLawful.ofCoeffList_psmul,
        h.toRingLawful.ofCoeffList_pshift, ofCoeffList_smul, ofCoeffList_shift, hc, hlen_r,
        hlen_b]

/-- Exact correspondence between `ops.pdivMod` and `Polynomial.CoeffList.divMod`. -/
theorem pdivMod_map [DecidableEq F] (h : ops.Lawful toField q) (a b : List α) :
    ((ops.pdivMod a b).1.map toField, (ops.pdivMod a b).2.map toField) =
      CoeffList.divMod (a.map toField) (b.map toField) := by
  have hiter : ∀ k,
      let st := (ops.pdivModStep (ops.ptrim b))^[k] ([], ops.ptrim a)
      (st.1.map toField, st.2.map toField) =
        (CoeffList.divModStep (CoeffList.trim (b.map toField)))^[k]
          ([], CoeffList.trim (a.map toField)) := fun k => by
    induction k with
    | zero => exact Prod.ext rfl (h.ptrim_map a)
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rw [h.pdivModStep_map (h.isTrimmed_map_ptrim b), h.ptrim_map b, ih]
  simpa only [pdivMod, CoeffList.divMod, List.length_map] using hiter a.length

/-- Exact correspondence between `ops.pdiv` and `Polynomial.CoeffList.div`. -/
theorem pdiv_map [DecidableEq F] (h : ops.Lawful toField q) (a b : List α) :
    (ops.pdiv a b).map toField = CoeffList.div (a.map toField) (b.map toField) :=
  congrArg Prod.fst (h.pdivMod_map a b)

/-- Exact correspondence between `ops.pmod` and `Polynomial.CoeffList.mod`. -/
theorem pmod_map [DecidableEq F] (h : ops.Lawful toField q) (a b : List α) :
    (ops.pmod a b).map toField = CoeffList.mod (a.map toField) (b.map toField) :=
  congrArg Prod.snd (h.pdivMod_map a b)

/-- `ops.pdiv` represents Euclidean polynomial quotient in `F[X]`. -/
theorem ofCoeffList_pdiv (h : ops.Lawful toField q) (a b : List α) :
    ofCoeffList ((ops.pdiv a b).map toField) =
      ofCoeffList (a.map toField) / ofCoeffList (b.map toField) := by
  classical
  rw [h.pdiv_map, ofCoeffList_div]

/-- `ops.pmod` represents Euclidean polynomial remainder in `F[X]`. -/
theorem ofCoeffList_pmod (h : ops.Lawful toField q) (a b : List α) :
    ofCoeffList ((ops.pmod a b).map toField) =
      ofCoeffList (a.map toField) % ofCoeffList (b.map toField) := by
  classical
  rw [h.pmod_map, ofCoeffList_mod]

/-- `(ops.pdiv a b).map toField` is trimmed. -/
theorem isTrimmed_map_pdiv (h : ops.Lawful toField q) (a b : List α) :
    CoeffList.IsTrimmed ((ops.pdiv a b).map toField) := by
  classical
  rw [h.pdiv_map]
  exact isTrimmed_div _ _

/-- `(ops.pmod a b).map toField` is trimmed. -/
theorem isTrimmed_map_pmod (h : ops.Lawful toField q) (a b : List α) :
    CoeffList.IsTrimmed ((ops.pmod a b).map toField) := by
  classical
  rw [h.pmod_map]
  exact isTrimmed_mod _ _

/-- When `ofCoeffList (b.map toField) ≠ 0`, `ops.pmod a b` is strictly shorter than `ops.ptrim b`.
-/
theorem length_pmod_lt (h : ops.Lawful toField q) {a b : List α}
    (hb : ofCoeffList (b.map toField) ≠ 0) :
    (ops.pmod a b).length < (ops.ptrim b).length := by
  classical
  have h1 : (ops.pmod a b).length = (CoeffList.mod (a.map toField) (b.map toField)).length := by
    rw [← h.pmod_map, List.length_map]
  have h2 : (ops.ptrim b).length = (CoeffList.trim (b.map toField)).length := by
    rw [← h.ptrim_map, List.length_map]
  rw [h1, h2]
  exact length_mod_lt hb

/-- Exact division over `FieldOps`: when `ofCoeffList (b.map toField)` divides
`ofCoeffList (a.map toField)`, `ops.pdiv a b` is the exact cofactor. -/
theorem ofCoeffList_pdiv_mul_of_dvd (h : ops.Lawful toField q) {a b : List α}
    (hdvd : ofCoeffList (b.map toField) ∣ ofCoeffList (a.map toField)) :
    ofCoeffList ((ops.pdiv a b).map toField) * ofCoeffList (b.map toField) =
      ofCoeffList (a.map toField) := by
  classical
  rw [h.pdiv_map]
  exact ofCoeffList_div_mul_of_dvd hdvd

private theorem pmod_take_eq_self (h : ops.Lawful toField q) {x m : List α}
    (hm : ofCoeffList (m.map toField) ≠ 0) :
    (ops.pmod x (ops.ptrim m)).take ((ops.ptrim m).length - 1) = ops.pmod x (ops.ptrim m) := by
  have hm' : ofCoeffList ((ops.ptrim m).map toField) ≠ 0 := by
    rwa [h.toRingLawful.ofCoeffList_ptrim]
  have hlt := h.length_pmod_lt (a := x) hm'
  have hlen : (ops.ptrim (ops.ptrim m)).length = (ops.ptrim m).length := by
    classical
    rw [← List.length_map (f := toField), h.ptrim_map, h.ptrim_map, trim_trim,
      ← h.ptrim_map, List.length_map]
  rw [hlen] at hlt
  exact List.take_of_length_le (by omega)

private theorem one_mod_of_two_le_ptrim (h : ops.Lawful toField q) {m : List α}
    (hm2 : 2 ≤ (ops.ptrim m).length) :
    ofCoeffList (m.map toField) ≠ 0 ∧ (1 : F[X]) % ofCoeffList (m.map toField) = 1 := by
  classical
  have hm'_ne : (ops.ptrim m).map toField ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_map, List.length_nil] at this
    omega
  have hmne : ofCoeffList (m.map toField) ≠ 0 := by
    rw [← h.toRingLawful.ofCoeffList_ptrim m]
    exact (h.isTrimmed_map_ptrim m).ofCoeffList_ne_zero hm'_ne
  have hdeg_m : 1 ≤ (ofCoeffList (m.map toField)).natDegree := by
    rw [← h.toRingLawful.ofCoeffList_ptrim m,
      (h.isTrimmed_map_ptrim m).natDegree_ofCoeffList hm'_ne, List.length_map]
    omega
  have hdeg_lt : (1 : F[X]).degree < (ofCoeffList (m.map toField)).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmne]
    exact WithBot.coe_lt_coe.2 (show (0 : ℕ) < (ofCoeffList (m.map toField)).natDegree by omega)
  exact ⟨hmne, (Polynomial.mod_eq_self_iff hmne).2 hdeg_lt⟩

private theorem ofCoeffList_ppowMod_foldl (h : ops.Lawful toField q) (base : List α) {m : List α}
    (hm2 : 2 ≤ (ops.ptrim m).length) (w : List Bool) :
    let m' := ops.ptrim m
    let base' := (ops.pmod base m').take (m'.length - 1)
    let out := w.foldl (ops.ppowModStep base' m') [ops.norm ops.one]
    CoeffList.IsTrimmed (out.map toField) ∧
      ofCoeffList (out.map toField) =
        (ofCoeffList (base.map toField)) ^ Cslib.BitString.binaryValue w %
          ofCoeffList (m.map toField) := by
  obtain ⟨hmne, h1mod⟩ := h.one_mod_of_two_le_ptrim hm2
  set m' := ops.ptrim m
  have hm'_eq : ofCoeffList (m'.map toField) = ofCoeffList (m.map toField) :=
    h.toRingLawful.ofCoeffList_ptrim m
  have htake : ∀ x, (ops.pmod x m').take (m'.length - 1) = ops.pmod x m' :=
    fun x => h.pmod_take_eq_self hmne
  have hbase' : ofCoeffList (((ops.pmod base m').take (m'.length - 1)).map toField) =
      ofCoeffList (base.map toField) % ofCoeffList (m.map toField) := by
    rw [htake base, h.ofCoeffList_pmod, hm'_eq]
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_nil, List.map_singleton, h.toRing_norm, h.toRing_one]
      exact isTrimmed_append_singleton [] one_ne_zero
    · simp only [List.foldl_nil, List.map_singleton, h.toRing_norm, h.toRing_one,
        ofCoeffList_singleton, map_one, Cslib.BitString.binaryValue, pow_zero, h1mod]
  | append_singleton w bit ih =>
    obtain ⟨_, ih_poly⟩ := ih
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Cslib.BitString.binaryValue_snoc]
    dsimp only [ppowModStep]
    rw [htake, htake]
    set acc := w.foldl (ops.ppowModStep ((ops.pmod base m').take (m'.length - 1)) m')
      [ops.norm ops.one]
    have hsq : ofCoeffList ((ops.pmod (ops.pmul acc acc) m').map toField) =
        (ofCoeffList (base.map toField)) ^ (2 * Cslib.BitString.binaryValue w) %
          ofCoeffList (m.map toField) := by
      rw [h.ofCoeffList_pmod, h.toRingLawful.ofCoeffList_pmul, hm'_eq, ih_poly,
        ← Polynomial.mul_mod, ← pow_add, two_mul]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
      exact ⟨h.isTrimmed_map_pmod _ _, hsq⟩
    · simp only [↓reduceIte, Bool.toNat_true]
      refine ⟨h.isTrimmed_map_pmod _ _, ?_⟩
      rw [h.ofCoeffList_pmod, h.toRingLawful.ofCoeffList_pmul, hm'_eq, hsq, hbase',
        ← Polynomial.mul_mod, ← pow_succ]

/-- `(ops.ppowMod base e m).map toField` is always trimmed under `Lawful`. -/
theorem isTrimmed_map_ppowMod (h : ops.Lawful toField q) (base : List α) (e : ℕ) (m : List α) :
    CoeffList.IsTrimmed ((ops.ppowMod base e m).map toField) := by
  dsimp only [ppowMod]
  split_ifs with hm
  · exact isTrimmed_nil
  · exact (h.ofCoeffList_ppowMod_foldl base (by omega) e.bits.reverse).1

/-- `ops.ppowMod base e m` represents
`(ofCoeffList (base.map toField)) ^ e % ofCoeffList (m.map toField)` whenever
`ofCoeffList (m.map toField) ≠ 0`. -/
theorem ofCoeffList_ppowMod (h : ops.Lawful toField q) (base : List α) (e : ℕ) {m : List α}
    (hm : ofCoeffList (m.map toField) ≠ 0) :
    ofCoeffList ((ops.ppowMod base e m).map toField) =
      (ofCoeffList (base.map toField)) ^ e % ofCoeffList (m.map toField) := by
  classical
  dsimp only [ppowMod]
  split_ifs with hlen
  · have hm'_ne : (ops.ptrim m).map toField ≠ [] := by
      rw [h.ptrim_map]
      exact mt (trim_eq_nil_iff _).1 hm
    have hdeg0 : (ofCoeffList (m.map toField)).natDegree = 0 := by
      rw [← h.toRingLawful.ofCoeffList_ptrim m,
        (h.isTrimmed_map_ptrim m).natDegree_ofCoeffList hm'_ne, List.length_map]
      omega
    have hC : ofCoeffList (m.map toField) = C ((ofCoeffList (m.map toField)).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : (ofCoeffList (m.map toField)).coeff 0 ≠ 0 := fun hc => hm (by rw [hC, hc, map_zero])
    rw [List.map_nil, ofCoeffList_nil, hC,
      EuclideanDomain.mod_eq_zero.2 (Polynomial.isUnit_C.2 hc0.isUnit).dvd]
  · simpa only [Cslib.BitString.binaryValue_reverse_bits] using
      (h.ofCoeffList_ppowMod_foldl base (by omega) e.bits.reverse).2

/-- Exact correspondence between `ops.ppowMod` and `Polynomial.CoeffList.powMod` for every nonzero
modulus `m`. -/
theorem ppowMod_map [DecidableEq F] (h : ops.Lawful toField q) (base : List α) (e : ℕ) {m : List α}
    (hm : ofCoeffList (m.map toField) ≠ 0) :
    (ops.ppowMod base e m).map toField = CoeffList.powMod (base.map toField) e (m.map toField) :=
  (h.isTrimmed_map_ppowMod base e m).eq_of_ofCoeffList_eq
    (Cslib.ForMathlib.Polynomial.CoeffList.isTrimmed_powMod _ _ _)
    ((h.ofCoeffList_ppowMod base e hm).trans (ofCoeffList_powMod _ _ _).symm)

private theorem pgcdStep_map [DecidableEq F] (h : ops.Lawful toField q) (st : List α × List α) :
    ((ops.pgcdStep st).1.map toField, (ops.pgcdStep st).2.map toField) =
      CoeffList.gcdStep (st.1.map toField, st.2.map toField) := by
  dsimp only [pgcdStep, CoeffList.gcdStep]
  simp only [List.isEmpty_map]
  split_ifs
  · rfl
  · exact Prod.ext rfl (h.pmod_map st.1 st.2)

/-- Exact correspondence between `ops.pgcd` and `Polynomial.CoeffList.gcd`. -/
theorem pgcd_map [DecidableEq F] (h : ops.Lawful toField q) (a b : List α) :
    (ops.pgcd a b).map toField = CoeffList.gcd (a.map toField) (b.map toField) := by
  have hiter : ∀ k,
      let st := ops.pgcdStep^[k] (ops.ptrim a, ops.ptrim b)
      (st.1.map toField, st.2.map toField) =
        CoeffList.gcdStep^[k] (CoeffList.trim (a.map toField), CoeffList.trim (b.map toField)) :=
    fun k => by
      induction k with
      | zero => exact Prod.ext (h.ptrim_map a) (h.ptrim_map b)
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        rw [h.pgcdStep_map, ih]
  have := congrArg Prod.fst (hiter (a.length + b.length + 1))
  simpa only [pgcd, CoeffList.gcd, List.length_map] using this

/-- `ops.pgcd a b` represents
`EuclideanDomain.gcd (ofCoeffList (b.map toField)) (ofCoeffList (a.map toField))`. -/
theorem ofCoeffList_pgcd [DecidableEq F] (h : ops.Lawful toField q) (a b : List α) :
    ofCoeffList ((ops.pgcd a b).map toField) =
      EuclideanDomain.gcd (ofCoeffList (b.map toField)) (ofCoeffList (a.map toField)) := by
  rw [h.pgcd_map, ofCoeffList_gcd]

/-- `(ops.pgcd a b).map toField` is trimmed. -/
theorem isTrimmed_map_pgcd (h : ops.Lawful toField q) (a b : List α) :
    CoeffList.IsTrimmed ((ops.pgcd a b).map toField) := by
  classical
  rw [h.pgcd_map]
  exact isTrimmed_gcd _ _

/-- `ofCoeffList ((ops.pgcd a b).map toField)` divides `ofCoeffList (a.map toField)`. -/
theorem ofCoeffList_pgcd_dvd_left (h : ops.Lawful toField q) (a b : List α) :
    ofCoeffList ((ops.pgcd a b).map toField) ∣ ofCoeffList (a.map toField) := by
  classical
  rw [h.pgcd_map]
  exact ofCoeffList_gcd_dvd_left _ _

/-- `ofCoeffList ((ops.pgcd a b).map toField)` divides `ofCoeffList (b.map toField)`. -/
theorem ofCoeffList_pgcd_dvd_right (h : ops.Lawful toField q) (a b : List α) :
    ofCoeffList ((ops.pgcd a b).map toField) ∣ ofCoeffList (b.map toField) := by
  classical
  rw [h.pgcd_map]
  exact ofCoeffList_gcd_dvd_right _ _

/-- Every common divisor of `a` and `b` divides `ops.pgcd a b`. -/
theorem dvd_ofCoeffList_pgcd (h : ops.Lawful toField q) {a b : List α} {u : F[X]}
    (ha : u ∣ ofCoeffList (a.map toField)) (hb : u ∣ ofCoeffList (b.map toField)) :
    u ∣ ofCoeffList ((ops.pgcd a b).map toField) := by
  classical
  rw [h.pgcd_map]
  exact dvd_ofCoeffList_gcd ha hb

/-- Exact correspondence between `ops.tracePolyMod` and
`Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod` for every nonzero modulus `g`. -/
theorem tracePolyMod_map [DecidableEq F] (h : ops.Lawful toField q) (r : ℕ) (a : α) {g : List α}
    (hg : ofCoeffList (g.map toField) ≠ 0) :
    (ops.tracePolyMod r a g).map toField =
      Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod r (toField a) (g.map toField) := by
  dsimp only [tracePolyMod]
  set g' := ops.ptrim g
  have hg'_eq : ofCoeffList (g'.map toField) = ofCoeffList (g.map toField) :=
    h.toRingLawful.ofCoeffList_ptrim g
  have hgt_len : g'.length = (CoeffList.trim (g.map toField)).length := by
    rw [← List.length_map (f := toField), h.ptrim_map]
  split_ifs with hlen
  · have hlt := Cslib.ForMathlib.Polynomial.CoeffList.length_tracePolyMod_lt r (toField a) hg
    have hzero :
        (Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod r (toField a) (g.map toField)).length =
          0 := by
      omega
    exact (List.eq_nil_of_length_eq_zero hzero).symm
  · have htake_mod : ∀ x, (ops.pmod x g').take (g'.length - 1) = ops.pmod x g' :=
      fun x => h.pmod_take_eq_self hg
    have hiter : ∀ k,
        let st := (ops.tracePolyModStep g')^[k]
          ([], (ops.pmod [ops.zero, a] g').take (g'.length - 1))
        (st.1.map toField, st.2.map toField) =
          (Cslib.ForMathlib.Polynomial.CoeffList.tracePolyModStep (g.map toField))^[k]
            ([], CoeffList.mod [0, toField a] (g.map toField)) := fun k => by
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        refine Prod.ext rfl ?_
        rw [htake_mod, h.pmod_map]
        exact (isTrimmed_mod _ _).eq_of_ofCoeffList_eq (isTrimmed_mod _ _) (by
          simp [hg'_eq, h.toRing_zero])
      | succ k ih =>
        have hspec :=
          (Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod_iterate_spec (toField a)
            (g.map toField) k).2.2.2 hg
        dsimp only at ih ⊢
        simp only [Function.iterate_succ_apply']
        dsimp only [tracePolyModStep, Cslib.ForMathlib.Polynomial.CoeffList.tracePolyModStep]
        have hst1 := congrArg Prod.fst ih
        have hst2 := congrArg Prod.snd ih
        dsimp only at hst1 hst2
        have hadd_len : (ops.ptrim (ops.padd
            ((ops.tracePolyModStep g')^[k] ([], (ops.pmod [ops.zero, a] g').take
              (g'.length - 1))).1
            ((ops.tracePolyModStep g')^[k] ([], (ops.pmod [ops.zero, a] g').take
              (g'.length - 1))).2)).length ≤ g'.length - 1 := by
          rw [← List.length_map (f := toField), h.ptrim_padd_map, hst1, hst2]
          have := (length_add_le _ _).trans_lt (max_lt hspec.1 hspec.2)
          omega
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [List.take_of_length_le hadd_len, h.ptrim_padd_map, hst1, hst2]
        · dsimp only
          rw [htake_mod, h.pmod_map, h.pmul_map, hst2]
          exact (isTrimmed_mod _ _).eq_of_ofCoeffList_eq (isTrimmed_mod _ _) (by
            simp [hg'_eq])
    exact congrArg Prod.fst (hiter r)

/-- `(ops.tracePolyMod r a g).map toField` is always trimmed under `Lawful`. -/
theorem isTrimmed_map_tracePolyMod (h : ops.Lawful toField q) (r : ℕ) (a : α) (g : List α) :
    CoeffList.IsTrimmed ((ops.tracePolyMod r a g).map toField) := by
  classical
  by_cases hg : ofCoeffList (g.map toField) = 0
  · have hlen : (ops.ptrim g).length = 0 := by
      have := h.ptrim_map g
      rw [(trim_eq_nil_iff _).2 hg] at this
      simpa using congrArg List.length this
    rw [ops.tracePolyMod_of_length_ptrim_le_one r a (by omega)]
    exact isTrimmed_nil
  · rw [h.tracePolyMod_map r a hg]
    exact Cslib.ForMathlib.Polynomial.CoeffList.isTrimmed_tracePolyMod r (toField a) (g.map toField)

/-- `ops.tracePolyMod r a g` represents
`(∑ k ∈ Finset.range r, (C (toField a) * X) ^ (2 ^ k)) % ofCoeffList (g.map toField)`
whenever `ofCoeffList (g.map toField) ≠ 0`. -/
theorem ofCoeffList_tracePolyMod (h : ops.Lawful toField q) (r : ℕ) (a : α) {g : List α}
    (hg : ofCoeffList (g.map toField) ≠ 0) :
    ofCoeffList ((ops.tracePolyMod r a g).map toField) =
      (∑ k ∈ Finset.range r, (C (toField a) * X) ^ (2 ^ k)) % ofCoeffList (g.map toField) := by
  classical
  rw [h.tracePolyMod_map r a hg, Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_tracePolyMod]

end Lawful

/-! ### Compositional polynomial-time certificates -/

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α}
variable {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn zero one norm inv add sub mul padd psmul

/-- Compositional polynomial-time certificate for `FieldOps.ptrim`. -/
@[fun_prop]
theorem ptrim [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {p : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ) (hp : ComputableInPolyTime p encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).ptrim (p x)) encIn (encList encα) := by
  unfold FieldOps.ptrim
  refine optionElimWithInput
    (findWithInput (range.comp hp.length_list')
      (decide_ne_norm_zero h (hs.comp (fst encIn encUnary)) (by polytime)))
    (const []) ?_
  polytime

/-- Compositional polynomial-time certificate for `FieldOps.psub`. -/
@[fun_prop]
theorem psub [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {P Q : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).psub (P x) (Q x)) encIn (encList encα) := by
  have hmax : ComputableInPolyTime (fun x => max (P x).length (Q x).length) encIn encUnary :=
    unary_max.comp (hP.length_list'.prod hQ.length_list')
  exact h.ptrim hs (listTabulate hmax (by polytime))

/-- Compositional polynomial-time certificate for `FieldOps.pshift` with unary shift `k`. -/
@[fun_prop]
theorem pshift [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {k : γ → ℕ}
    {P : γ → List α} (hs : ComputableInPolyTime s encIn encπ)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pshift (k x) (P x)) encIn (encList encα) := by
  unfold FieldOps.pshift
  polytime

private theorem pcauchyCoeff_pt (h : IsPolyTime ops encπ encα) {s : γ → π}
    {P Q : γ → List α} {k : γ → ℕ} (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encList encα))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).pcauchyCoeff (P x) (Q x) (k x)) encIn encα := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  unfold FieldOps.pcauchyCoeff
  exact foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun x acc i => (ops (s x)).add acc
      ((ops (s x)).mul ((P x).getD i (ops (s x)).zero) ((Q x).getD (k x - i) (ops (s x)).zero)))
    (by polytime) ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length, fun x _ _ _ => (hadd_le (s x) _ _).trans (Nat.le_add_left _ _)⟩

attribute [local fun_prop] pcauchyCoeff_pt

/-- Compositional polynomial-time certificate for `FieldOps.pmul`. -/
@[fun_prop]
theorem pmul [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {P Q : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pmul (P x) (Q x)) encIn (encList encα) := by
  unfold FieldOps.pmul
  polytime

private theorem pdivModStep_pt [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π}
    {b : γ → List α} {st : γ → List α × List α} (hs : ComputableInPolyTime s encIn encπ)
    (hb : ComputableInPolyTime b encIn (encList encα))
    (hst : ComputableInPolyTime st encIn (encProd (encList encα) (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).pdivModStep (b x) (st x)) encIn
      (encProd (encList encα) (encList encα)) := by
  unfold FieldOps.pdivModStep
  polytime

attribute [local fun_prop] pdivModStep_pt

/-- Compositional polynomial-time certificate for `FieldOps.pdivMod`. -/
@[fun_prop]
theorem pdivMod [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn (encList encα))
    (hb : ComputableInPolyTime b encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pdivMod (a x) (b x)) encIn
      (encProd (encList encα) (encList encα)) := by
  obtain ⟨B, hB, hnorm_le, _, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  have haLen : PolyBounded (fun x => (encIn x).length) (fun x => (a x).length) :=
    ha.length_list'.polyBounded
  unfold FieldOps.pdivMod
  refine (iterateWith_spec (encPar := encProd encπ (encList encα))
    (encState := encProd (encList encα) (encList encα))
    (par := fun x => (s x, (ops (s x)).ptrim (b x))) (count := fun x => (a x).length)
    (init := fun x => ([], (ops (s x)).ptrim (a x)))
    (step := fun sb st => (ops sb.1).pdivModStep sb.2 st)
    (by polytime) ha.length_list' (by polytime) (by polytime)
    (fun x _ st => st.1.length ≤ (a x).length ∧ st.2.length ≤ (a x).length ∧
      (∀ v ∈ st.1, (encα v).length ≤ B (s x)) ∧ (∀ v ∈ st.2, (encα v).length ≤ B (s x)))
    (fun x => ⟨Nat.zero_le _, (ops (s x)).length_ptrim_le _, by simp,
      fun _ hv => (ops (s x)).mem_ptrim_closed (P := fun v => (encα v).length ≤ B (s x))
        (hnorm_le (s x)) _ hv⟩)
    (fun x _ _ _ hst => pdivModStep_inv (ops (s x)) (P := fun v => (encα v).length ≤ B (s x))
      (hnorm_le (s x)) _ hst.1 hst.2.1)
    (size := fun x => 3 * ((a x).length * (2 * B (s x) + 1)) + 1) (by growth_poly)
    (fun x _ st _ hst => by
      obtain ⟨hl1, hl2, hm1, hm2⟩ := hst
      have h1 := length_encList_le_mul encα hl1 hm1
      have h2 := length_encList_le_mul encα hl2 hm2
      enc_len)).1

/-- Compositional polynomial-time certificate for `FieldOps.pdiv`. -/
@[fun_prop]
theorem pdiv [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn (encList encα))
    (hb : ComputableInPolyTime b encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pdiv (a x) (b x)) encIn (encList encα) :=
  (fst (encList encα) (encList encα)).comp (h.pdivMod hs ha hb)

/-- Compositional polynomial-time certificate for `FieldOps.pmod`. -/
@[fun_prop]
theorem pmod [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn (encList encα))
    (hb : ComputableInPolyTime b encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pmod (a x) (b x)) encIn (encList encα) :=
  (snd (encList encα) (encList encα)).comp (h.pdivMod hs ha hb)

private theorem ppowModStep_pt [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π}
    {base m' acc : γ → List α} {bit : γ → Bool}
    (hs : ComputableInPolyTime s encIn encπ)
    (hbase : ComputableInPolyTime base encIn (encList encα))
    (hm' : ComputableInPolyTime m' encIn (encList encα))
    (hacc : ComputableInPolyTime acc encIn (encList encα))
    (hbit : ComputableInPolyTime bit encIn encBool) :
    ComputableInPolyTime (fun x => (ops (s x)).ppowModStep (base x) (m' x) (acc x) (bit x))
      encIn (encList encα) := by
  unfold FieldOps.ppowModStep
  polytime

attribute [local fun_prop] ppowModStep_pt

/-- Compositional polynomial-time certificate for `FieldOps.ppowMod` with binary exponent
`encNat` (unconditional: requires no `FieldOps.Lawful` hypothesis). -/
@[fun_prop]
theorem ppowMod [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π}
    {base m : γ → List α} {e : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hbase : ComputableInPolyTime base encIn (encList encα))
    (he : ComputableInPolyTime e encIn encNat)
    (hm : ComputableInPolyTime m encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).ppowMod (base x) (e x) (m x))
      encIn (encList encα) := by
  obtain ⟨B, hB, hnorm_le, _, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  have hmLen : PolyBounded (fun x => (encIn x).length) (fun x => (m x).length) :=
    hm.length_list'.polyBounded
  have hbits : ComputableInPolyTime (fun x => (e x).bits.reverse) encIn encBits :=
    bitsReverse.comp (he.of_enc_eq fun _ => rfl)
  have hpar : ComputableInPolyTime
      (fun x => ((s x, (ops (s x)).ptrim (m x)),
        ((ops (s x)).pmod (base x) ((ops (s x)).ptrim (m x))).take
          (((ops (s x)).ptrim (m x)).length - 1)))
      encIn (encProd (encProd encπ (encList encα)) (encList encα)) := by
    polytime
  have hfold : ComputableInPolyTime
      (fun x => (e x).bits.reverse.foldl
        ((ops (s x)).ppowModStep
          (((ops (s x)).pmod (base x) ((ops (s x)).ptrim (m x))).take
            (((ops (s x)).ptrim (m x)).length - 1))
          ((ops (s x)).ptrim (m x)))
        [(ops (s x)).norm (ops (s x)).one])
      encIn (encList encα) :=
    foldlWith_inv (encA := encBool) (encL := encBits) (encB := encList encα)
      (encP := encProd (encProd encπ (encList encα)) (encList encα))
      (step := fun ((p, m'), base') acc bit => (ops p).ppowModStep base' m' acc bit)
      hpar hbits (by polytime) (by polytime)
      (fun x acc => acc.length ≤ (m x).length + 1 ∧ ∀ v ∈ acc, (encα v).length ≤ B (s x))
      (fun x => ⟨by simp, fun v hv => by simpa [List.mem_singleton.1 hv] using hnorm_le (s x) _⟩)
      (fun x acc bit _ _ => by
        dsimp only
        have hstep := ppowModStep_inv (ops (s x)) (P := fun v => (encα v).length ≤ B (s x))
          (hnorm_le (s x))
          (((ops (s x)).pmod (base x) ((ops (s x)).ptrim (m x))).take
            (((ops (s x)).ptrim (m x)).length - 1))
          ((ops (s x)).ptrim (m x)) acc bit
        have hm' := (ops (s x)).length_ptrim_le (m x)
        exact ⟨by omega, hstep.2⟩)
      (size := fun x => ((m x).length + 1) * (2 * B (s x) + 1)) (by growth_poly)
      (fun _ _ hacc => length_encList_le_mul encα hacc.1 hacc.2)
  exact ((unary_le' (h.ptrim hs hm).length_list' (const 1)).ite (const []) hfold).of_enc_eq fun x =>
    congrArg (encList encα) (by simp only [FieldOps.ppowMod, decide_eq_true_eq])

private theorem pgcdStep_pt [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π}
    {st : γ → List α × List α} (hs : ComputableInPolyTime s encIn encπ)
    (hst : ComputableInPolyTime st encIn (encProd (encList encα) (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).pgcdStep (st x)) encIn
      (encProd (encList encα) (encList encα)) := by
  unfold FieldOps.pgcdStep
  polytime

attribute [local fun_prop] pgcdStep_pt

/-- Compositional polynomial-time certificate for `FieldOps.pgcd`. -/
@[fun_prop]
theorem pgcd [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn (encList encα))
    (hb : ComputableInPolyTime b encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pgcd (a x) (b x)) encIn (encList encα) := by
  obtain ⟨B, hB, hnorm_le, _, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  have haLen : PolyBounded (fun x => (encIn x).length) (fun x => (a x).length) :=
    ha.length_list'.polyBounded
  have hbLen : PolyBounded (fun x => (encIn x).length) (fun x => (b x).length) :=
    hb.length_list'.polyBounded
  have hiter := (iterateWith_spec (encPar := encπ)
    (encState := encProd (encList encα) (encList encα))
    (par := s) (count := fun x => (a x).length + (b x).length + 1)
    (init := fun x => ((ops (s x)).ptrim (a x), (ops (s x)).ptrim (b x)))
    (step := fun p st => (ops p).pgcdStep st)
    hs (by polytime) (by polytime) (by polytime)
    (fun x _ st => st.1.length ≤ (a x).length + (b x).length ∧
      st.2.length ≤ (a x).length + (b x).length ∧
      (∀ v ∈ st.1, (encα v).length ≤ B (s x)) ∧ (∀ v ∈ st.2, (encα v).length ≤ B (s x)))
    (fun x => ⟨((ops (s x)).length_ptrim_le _).trans (Nat.le_add_right _ _),
      ((ops (s x)).length_ptrim_le _).trans (Nat.le_add_left _ _),
      fun _ hv => (ops (s x)).mem_ptrim_closed (P := fun v => (encα v).length ≤ B (s x))
        (hnorm_le (s x)) _ hv,
      fun _ hv => (ops (s x)).mem_ptrim_closed (P := fun v => (encα v).length ≤ B (s x))
        (hnorm_le (s x)) _ hv⟩)
    (fun x _ st _ hst => by
      obtain ⟨hl1, hl2, hm1, hm2⟩ := hst
      dsimp only [FieldOps.pgcdStep]
      split_ifs
      · exact ⟨hl1, hl2, hm1, hm2⟩
      · exact ⟨hl2, ((ops (s x)).length_pmod_le _ _).trans hl1, hm2,
          fun _ hv => (ops (s x)).mem_pmod_closed (P := fun v => (encα v).length ≤ B (s x))
            (hnorm_le (s x)) _ _ hv⟩)
    (size := fun x => 3 * (((a x).length + (b x).length) * (2 * B (s x) + 1)) + 1)
    (by growth_poly)
    (fun x _ st _ hst => by
      obtain ⟨hl1, hl2, hm1, hm2⟩ := hst
      have h1 := length_encList_le_mul encα hl1 hm1
      have h2 := length_encList_le_mul encα hl2 hm2
      enc_len)).1
  exact (fst (encList encα) (encList encα)).comp hiter

private theorem tracePolyModStep_pt [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π}
    {g' : γ → List α} {st : γ → List α × List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hg' : ComputableInPolyTime g' encIn (encList encα))
    (hst : ComputableInPolyTime st encIn (encProd (encList encα) (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).tracePolyModStep (g' x) (st x)) encIn
      (encProd (encList encα) (encList encα)) := by
  unfold FieldOps.tracePolyModStep
  polytime

attribute [local fun_prop] tracePolyModStep_pt

/-- Compositional polynomial-time certificate for `FieldOps.tracePolyMod` with unary `r`
(unconditional: requires no `FieldOps.Lawful` hypothesis). -/
@[fun_prop]
theorem tracePolyMod [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {r : γ → ℕ}
    {a : γ → α} {g : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hr : ComputableInPolyTime r encIn encUnary)
    (ha : ComputableInPolyTime a encIn encα)
    (hg : ComputableInPolyTime g encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).tracePolyMod (r x) (a x) (g x))
      encIn (encList encα) := by
  obtain ⟨B, hB, hnorm_le, _, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  have hgLen : PolyBounded (fun x => (encIn x).length) (fun x => (g x).length) :=
    hg.length_list'.polyBounded
  have hiter := (iterateWith_spec (encPar := encProd encπ (encList encα))
    (encState := encProd (encList encα) (encList encα))
    (par := fun x => (s x, (ops (s x)).ptrim (g x))) (count := r)
    (init := fun x => ([], ((ops (s x)).pmod [(ops (s x)).zero, a x]
      ((ops (s x)).ptrim (g x))).take (((ops (s x)).ptrim (g x)).length - 1)))
    (step := fun sg st => (ops sg.1).tracePolyModStep sg.2 st)
    (by polytime) hr (by polytime) (by polytime)
    (fun x _ st => st.1.length ≤ (g x).length ∧ st.2.length ≤ (g x).length ∧
      (∀ v ∈ st.1, (encα v).length ≤ B (s x)) ∧ (∀ v ∈ st.2, (encα v).length ≤ B (s x)))
    (fun x => by
      have hg' := (ops (s x)).length_ptrim_le (g x)
      exact ⟨Nat.zero_le _, (List.length_take_le _ _).trans (by omega), by simp,
        fun _ hv => (ops (s x)).mem_pmod_closed (P := fun v => (encα v).length ≤ B (s x))
          (hnorm_le (s x)) _ _ (List.mem_of_mem_take hv)⟩)
    (fun x _ st _ _ => by
      have hg' := (ops (s x)).length_ptrim_le (g x)
      dsimp only [FieldOps.tracePolyModStep]
      exact ⟨(List.length_take_le _ _).trans (by omega),
        (List.length_take_le _ _).trans (by omega),
        fun _ hv => (ops (s x)).mem_ptrim_closed (P := fun v => (encα v).length ≤ B (s x))
          (hnorm_le (s x)) _ (List.mem_of_mem_take hv),
        fun _ hv => (ops (s x)).mem_pmod_closed (P := fun v => (encα v).length ≤ B (s x))
          (hnorm_le (s x)) _ _ (List.mem_of_mem_take hv)⟩)
    (size := fun x => 3 * ((g x).length * (2 * B (s x) + 1)) + 1) (by growth_poly)
    (fun x _ st _ hst => by
      obtain ⟨hl1, hl2, hm1, hm2⟩ := hst
      have h1 := length_encList_le_mul encα hl1 hm1
      have h2 := length_encList_le_mul encα hl2 hm2
      enc_len)).1
  exact ((unary_le' (h.ptrim hs hg).length_list' (const 1)).ite (const [])
    ((fst (encList encα) (encList encα)).comp hiter)).of_enc_eq fun x =>
      congrArg (encList encα) (by simp only [FieldOps.tracePolyMod, Function.comp_apply,
        decide_eq_true_eq])

end IsPolyTime

end Cslib.FieldOps
