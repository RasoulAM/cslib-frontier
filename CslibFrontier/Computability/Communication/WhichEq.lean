/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.RandomizedEquality.PublicCoin
import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RectangleRank
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum

/-!
# Which-Eq: zero error with abstention versus parity of rectangle hits

The parties each hold two `m`-bit blocks, with exactly one matching block. The task is to
identify that block. An equality hash can certify a mismatch but cannot certify a match.
The promise makes one certified mismatch sufficient: the other block matches.

A family of rectangles gives a parity on every input, including those outside the promise.
No choice of these extra bits avoids a large identity or complement-of-identity submatrix:
take the majority label on the diagonal, then fix one block with many occurrences of that
label. The promise forces the opposite label at every off-diagonal entry in that slice.

## Main definitions

* `Cslib.Communication.WhichEq.Input`, `Cslib.Communication.WhichEq.Rel`: the two-block inputs
  and the graph of the promised answer.
* `Cslib.Communication.WhichEq.HasParity`: correctness of some indexed rectangle family.

## Main results

* `Cslib.Communication.WhichEq.exists_publicCoin`: depth at most six, no wrong answer,
  and abstention probability at most one quarter.
* `Cslib.Communication.WhichEq.parity_lower`, `Cslib.Communication.WhichEq.parity_upper`:
  the least parity witness length lies between `m - 1` and `m`.

These are finite bounds on `2m`-bit inputs. They give the witness behind the source's
separation of partial-function classes; the class non-inclusion is not separately formalized.

## References

* [M. Göös, T. Pitassi, T. Watson, *The Landscape of Communication Complexity
  Classes*][GoosPitassiWatson2018Landscape], §7, Observation 7.3 and Definitions B.8 and B.32
  ([NSF copy](https://par.nsf.gov/servlets/purl/10090758), pp. 35–36, 46 and 52).
-/

public section

namespace Cslib.Communication.WhichEq

open Finset Probability

/-- One party's two `m`-bit blocks, in the order used to number the answers. -/
structure Input (m : ℕ) where
  /-- The block selected by answer `false`. -/
  first : BitString m
  /-- The block selected by answer `true`. -/
  second : BitString m
  deriving DecidableEq, Fintype

variable {m : ℕ}

/-- The selected block matches and the other does not. Thus no bit is related to
an input pair when both blocks match or both differ. -/
@[expose] def Rel (x y : Input m) (b : Bool) : Prop :=
  if b then x.second = y.second ∧ x.first ≠ y.first
  else x.first = y.first ∧ x.second ≠ y.second

private def other (b : Bool) (x : Input m) : BitString m :=
  if b then x.first else x.second

private def selected (b : Bool) (x : Input m) : BitString m :=
  if b then x.second else x.first

private def combine (p : Protocol (BitString m) (BitString m) Bool) :
    Protocol (Input m) (Input m) (Option Bool) :=
  (p.comap Input.first Input.first).bind fun a =>
    (p.comap Input.second Input.second).map fun b => if a = b then none else some b

private theorem run_combine (p : Protocol (BitString m) (BitString m) Bool) (x y : Input m) :
    (combine p).run x y =
      if p.run x.first y.first = p.run x.second y.second then none
      else some (p.run x.second y.second) := by
  simp only [combine, Protocol.run_bind, Protocol.run_comap, Protocol.run_map]

private theorem run_combine_of_match {x y : Input m} {b : Bool}
    {p : Protocol (BitString m) (BitString m) Bool}
    (h : p.run (selected b x) (selected b y) = true) :
    (combine p).run x y = if p.run (other b x) (other b y) then none else some b := by
  rw [run_combine]
  cases b with
  | false =>
    change p.run x.first y.first = true at h
    rw [h]
    change (if true = p.run x.second y.second then none else some (p.run x.second y.second)) =
      if p.run x.second y.second then none else some false
    cases p.run x.second y.second <;> rfl
  | true =>
    change p.run x.second y.second = true at h
    rw [h]
    rfl

private theorem hash_run_self_of_mem_support {p : Protocol (BitString m) (BitString m) Bool}
    (hp : p ∈ (eqHashPublicCoin (BitString m) 2).support) (x : BitString m) :
    p.run x x = true := by
  have h := eqHashPublicCoin_errorProb_self 2 x
  rw [PublicCoin.errorProb, PMF.errorProb, ENNReal.toReal_eq_zero_iff,
    or_iff_left (PMF.toOuterMeasure_ne_top _ _), PMF.toOuterMeasure_apply_eq_zero_iff] at h
  have hn := Set.disjoint_left.mp h hp
  simpa [equality] using hn

/-- Two equality hashes per block give a six-bit public-coin protocol. On every promised input
it never gives the wrong bit and gives the correct bit with probability at least `3/4`.
The same randomly drawn hashes can be used on both blocks because only one block differs. -/
theorem exists_publicCoin (m : ℕ) :
    ∃ μ : PublicCoin (Input m) (Input m) (Option Bool), μ.depth ≤ 6 ∧
      ∀ x y b, Rel x y b →
        μ.errorProb (fun _ _ z => z = none ∨ z = some b) x y = 0 ∧
        μ.errorProb (fun _ _ z => z = some b) x y ≤ 1 / 4 := by
  let μ := eqHashPublicCoin (BitString m) 2
  refine ⟨μ.map combine, ?_, ?_⟩
  · apply PMF.maxCost_map_le_of_le Protocol.depth
    intro p hp
    have hd : p.depth ≤ 3 := Nat.cast_le.mp
      ((PublicCoin.depth_le_depth hp).trans (eqHashPublicCoin_depth_le 2))
    have h := Protocol.depth_bind_le (p := p.comap Input.first Input.first) (d := 3)
      (q := fun a => (p.comap Input.second Input.second).map fun b =>
        if a = b then (none : Option Bool) else some b)
      (fun _ => by simpa only [Protocol.depth_map, Protocol.depth_comap] using hd)
    have hcombine : (combine p).depth ≤ p.depth + 3 := by
      simpa only [combine, Protocol.depth_comap] using h
    exact hcombine.trans (Nat.add_le_add_right hd 3)
  · intro x y b hr
    have hs : selected b x = selected b y := by
      cases b
      · exact hr.1
      · exact hr.1
    have hn : other b x ≠ other b y := by
      cases b
      · exact hr.2
      · exact hr.2
    have hrun (p : Protocol (BitString m) (BitString m) Bool) (hp : p ∈ μ.support) :
        (combine p).run x y = if p.run (other b x) (other b y) then none else some b :=
      run_combine_of_match (hs ▸ hash_run_self_of_mem_support hp (selected b x))
    constructor
    · rw [PublicCoin.errorProb, PMF.errorProb_map, PMF.errorProb, ENNReal.toReal_eq_zero_iff]
      left
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro p hp
      simp only [Set.mem_ofPred_eq, hrun p hp, not_not]
      split <;> simp
    · have hevent : {p : Protocol (BitString m) (BitString m) Bool |
            (combine p).run x y ≠ some b} ∩ μ.support =
          {p : Protocol (BitString m) (BitString m) Bool |
            ¬equality (other b x) (other b y) = p.run (other b x) (other b y)} ∩ μ.support := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine and_congr_left fun hp => ?_
        simp only [hrun p hp, equality, hn, decide_false]
        cases p.run (other b x) (other b y) <;> simp
      have he := eqHashPublicCoin_solves (X := BitString m) 2
        (other b x) (Set.mem_univ _) (other b y) (Set.mem_univ _)
      rw [PublicCoin.errorProb, PMF.errorProb] at he
      rw [PublicCoin.errorProb, PMF.errorProb_map, PMF.errorProb,
        μ.toOuterMeasure_apply_eq_of_inter_support_eq hevent]
      norm_num at he ⊢
      exact he

open Classical in
/-- `k` witness bits index `2^k` rectangles. Each index counts separately, and the parity of the
hits has to give the correct bit only on the promise. -/
@[expose] def HasParity (m k : ℕ) : Prop :=
  ∃ C : BitString k → Set (Input m) × Set (Input m),
    ∀ x y b, Rel x y b →
      (Odd (#{w | x ∈ (C w).1 ∧ y ∈ (C w).2}) ↔ b = true)

private theorem exists_diagonal_fiber (hm : 0 < m) (d : BitString m × BitString m → Bool) :
    ∃ (b : Bool) (a : BitString m) (s : Finset (BitString m × BitString m)),
      2 ^ (m - 1) ≤ s.card ∧
      ∀ z ∈ s, d z = b ∧ (if b then z.1 else z.2) = a := by
  classical
  have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp [pow_succ, Nat.mul_comm]
  have hcard : Fintype.card (Bool × BitString m) * 2 ^ (m - 1) ≤
      Fintype.card (BitString m × BitString m) := by
    simp only [Fintype.card_bool, Fintype.card_prod, BitString.card]
    calc
      (2 * 2 ^ m) * 2 ^ (m - 1) = 2 ^ m * (2 * 2 ^ (m - 1)) := by ac_rfl
      _ ≤ 2 ^ m * 2 ^ m := by rw [hpow]
  let classify (z : BitString m × BitString m) := (d z, if d z then z.1 else z.2)
  obtain ⟨⟨b, a⟩, hs⟩ := Fintype.exists_le_card_fiber_of_mul_le_card classify hcard
  refine ⟨b, a, univ.filter (fun z => classify z = (b, a)), hs, fun z hz => ?_⟩
  have he := (mem_filter.mp hz).2
  have hb : d z = b := congrArg Prod.fst he
  exact ⟨hb, by simpa only [classify, hb] using congrArg Prod.snd he⟩

open Cslib.ForMathlib.Matrix in
private theorem rank_completion_ge (hm : 0 < m) (f : Input m → Input m → Bool)
    (hf : ∀ x y b, Rel x y b → f x y = b) :
    2 ^ (m - 1) ≤ (communicationMatrix (ZMod 2) f).rank + 1 := by
  classical
  let d (z : BitString m × BitString m) := f ⟨z.1, z.2⟩ ⟨z.1, z.2⟩
  obtain ⟨b, a, s, hs, hdiag⟩ := exists_diagonal_fiber hm d
  let e (z : s) : Input m := ⟨z.val.1, z.val.2⟩
  have hminor (i j : s) : f (e i) (e j) = if i = j then b else !b := by
    by_cases hij : i = j
    · rw [ite_eq_left hij, ← hij]
      exact (hdiag i.val i.property).1
    have hfix := (hdiag i.val i.property).2.trans (hdiag j.val j.property).2.symm
    rw [ite_eq_right hij]
    cases b with
    | false =>
      have he : i.val.2 = j.val.2 := hfix
      exact hf _ _ true ⟨he, fun h => hij (Subtype.ext (Prod.ext h he))⟩
    | true =>
      have he : i.val.1 = j.val.1 := hfix
      exact hf _ _ false ⟨he, fun h => hij (Subtype.ext (Prod.ext he h))⟩
  let M := (communicationMatrix (ZMod 2) f).submatrix e e
  have hM : M.rank ≤ (communicationMatrix (ZMod 2) f).rank :=
    Matrix.rank_submatrix_le_of_finite_width _ e e
  have hsize : 2 ^ (m - 1) ≤ Fintype.card s := by simpa only [Fintype.card_coe] using hs
  by_cases hb : b = true
  · have hI : M = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [M, hminor, hb, hij, Matrix.one_apply]
    rw [hI, Matrix.rank_one] at hM
    omega
  · have hb' := Bool.eq_false_of_not_eq_true hb
    let J : Matrix s s (ZMod 2) := Matrix.vecMulVec (fun _ => 1) (fun _ => 1)
    have hI : J - M = 1 := by
      ext i j
      by_cases hij : i = j <;>
        simp [J, M, hminor, hb', hij, Matrix.one_apply, Matrix.vecMulVec_apply]
    have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have h := Matrix.rank_sub_le J M
    rw [hI, Matrix.rank_one] at h
    omega

open Cslib.ForMathlib.Matrix in
private theorem card_lower {k : ℕ} (hm : 0 < m) (h : HasParity m k) :
    2 ^ (m - 1) ≤ 2 ^ k + 1 := by
  classical
  obtain ⟨C, hC⟩ := h
  let hits (x y : Input m) := #{w | x ∈ (C w).1 ∧ y ∈ (C w).2}
  let f (x y : Input m) := decide (Odd (hits x y))
  have hf : ∀ x y b, Rel x y b → f x y = b := by
    intro x y b hr
    have hbit : Odd (hits x y) ↔ b = true := hC x y b hr
    cases b <;> simpa [f] using hbit
  have hrect (x y : Input m) : communicationMatrix (ZMod 2) f x y =
      ∑ w : BitString k, if x ∈ (C w).1 ∧ y ∈ (C w).2 then (1 : ZMod 2) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    change (if decide (Odd (hits x y)) then 1 else 0 : ZMod 2) = (hits x y : ZMod 2)
    rw [← ZMod.natCast_mod (hits x y) 2]
    rcases Nat.mod_two_eq_zero_or_one (hits x y) with he | he <;> simp [Nat.odd_iff, he]
  have hRank : (communicationMatrix (ZMod 2) f).rank ≤ 2 ^ k := by
    simpa only [card_univ, BitString.card] using
      (rank_le_card_weightedRectangleSupport (D := univ) (rect := C)
        (w := fun _ => (1 : ZMod 2)) hrect).trans
        (card_weightedRectangleSupport_le univ C (fun _ => (1 : ZMod 2)))
  exact (rank_completion_ge hm f hf).trans (Nat.add_le_add_right hRank 1)

/-- At least `m - 1` witness bits are necessary for Which-Eq on `m`-bit blocks.
At width two the rank bound still allows a single rectangle, so we rule it out by crossing two
required hits. -/
theorem parity_lower {k : ℕ} (h : HasParity m k) : m - 1 ≤ k := by
  by_contra! hlt
  by_cases hm : 3 ≤ m
  · have hcard := card_lower (show 0 < m by omega) h
    have hle : (2 : ℕ) ^ k ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 < (2 : ℕ) ^ (m - 2) := Nat.one_lt_pow (by omega) Nat.one_lt_two
    have hexp : m - 1 = (m - 2) + 1 := by omega
    rw [hexp, pow_succ] at hcard
    omega
  · obtain ⟨rfl, rfl⟩ : m = 2 ∧ k = 0 := by omega
    classical
    obtain ⟨C, hC⟩ := h
    have hw : (univ : Finset (BitString 0)) = {default} :=
      univ_eq_singleton_of_card_one _ (by simp)
    have hit (x y : Input 2) (b : Bool) (hr : Rel x y b) :
        (x ∈ (C default).1 ∧ y ∈ (C default).2) ↔ b = true := by
      have hp := hC x y b hr
      rw [hw, filter_singleton] at hp
      refine Iff.trans ?_ hp
      split <;> rename_i hxy
      · exact iff_of_true hxy (by simp)
      · exact iff_of_false hxy (by simp)
    let z₀ : BitString 2 := fun _ => false
    let z₁ : BitString 2 := fun _ => true
    have hne : z₀ ≠ z₁ := fun he => Bool.false_ne_true (congrFun he 0)
    have hx := (hit ⟨z₀, z₀⟩ ⟨z₁, z₀⟩ true ⟨rfl, hne⟩).mpr rfl
    have hy := (hit ⟨z₁, z₁⟩ ⟨z₀, z₁⟩ true ⟨rfl, hne.symm⟩).mpr rfl
    exact Bool.false_ne_true ((hit ⟨z₀, z₀⟩ ⟨z₀, z₁⟩ false ⟨rfl, hne⟩).mp ⟨hx.1, hy.2⟩)

/-- One rectangle per second-block word computes equality of that block. On the promise,
this is precisely the required parity bit. -/
theorem parity_upper (m : ℕ) : HasParity m m := by
  classical
  refine ⟨fun w => ({x | w = x.second}, {y | w = y.second}), ?_⟩
  intro x y b hr
  simp only [Set.mem_ofPred_eq]
  have hsecond : x.second = y.second ↔ b = true := by
    cases b with
    | false => simp [show x.second ≠ y.second from hr.2]
    | true => simp [show x.second = y.second from hr.1]
  rw [← hsecond]
  by_cases he : x.second = y.second
  · have hs : (univ.filter (fun w => w = x.second ∧ w = y.second)) = {x.second} := by
      ext w
      simp [← he]
    rw [hs, card_singleton]
    simp [he]
  · have hs : (univ.filter (fun w => w = x.second ∧ w = y.second)) = ∅ := by
      ext w
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun ⟨hx, hy⟩ => he (hx.symm.trans hy)
    simp [hs, he, Nat.odd_iff]

private example :
    let zero : BitString 1 := fun _ => false
    let one : BitString 1 := fun _ => true
    Rel ⟨zero, zero⟩ ⟨zero, one⟩ false ∧
      Rel ⟨zero, zero⟩ ⟨one, zero⟩ true ∧
      (∀ b, ¬Rel ⟨zero, zero⟩ ⟨zero, zero⟩ b) ∧
      (∀ b, ¬Rel ⟨zero, zero⟩ ⟨one, one⟩ b) := by
  dsimp only
  have h : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) :=
    fun he => Bool.false_ne_true (congrFun he 0)
  refine ⟨?_, ?_, fun b => ?_, fun b => ?_⟩
  · simp [Rel, h]
  · simp [Rel, h]
  · cases b <;> simp [Rel]
  · cases b <;> simp [Rel, h]

private example (x y : Input 0) (b : Bool) : ¬Rel x y b := by
  cases b <;> intro h <;> exact h.2 (funext fun i => Fin.elim0 i)

private example : ¬HasParity 2 0 := by
  intro h
  have := parity_lower h
  omega

private example : ¬HasParity 3 1 := by
  intro h
  have := parity_lower h
  omega

end Cslib.Communication.WhichEq
