/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Probability.SmallBias.BCH
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Uniform polynomial-time `k`-wise and `(ε, k)`-wise independent constructions

This module constructs executable BCH parity-check matrices over explicit binary fields
(`Cslib.BinaryField.fieldTable`) and combines them with the uniform small-bias powering family
(`Cslib.BitString.poweringMasks`) to certify two deterministic constructions from
[O'Donnell, §6.3][ODonnell2014]:

* **Corollary 6.33** (`bchSubspace`, pp. 154–155): enumerating the deduplicated row space
  `A ≤ 𝔽₂^n` of the `((k - 1) ℓ + 1) × n` BCH matrix over `𝔽_{2^ℓ}` (`ℓ = ⌈log₂(max 2 n)⌉`)
  yields a `k`-wise independent linear subspace of cardinality at most `2 ^ k * n ^ (k - 1)` for
  `1 ≤ n`, `1 ≤ k`, computed by a single uniform deterministic multi-tape Turing machine on bare
  unary `(n, k)` in time and space `O((n ^ k) ^ (3 * D))` (uniform `poly(n ^ k)`) whenever
  `1 ≤ k ≤ n`.
* **Theorem 6.35** (`kWiseSmallBiasMasks`, p. 155): pushing `poweringMasks m ⌈1 / ε⌉₊` through the
  same `m × n` BCH parity-check matrix yields, in uniform deterministic multi-tape TM polynomial
  time on unary `(n, k, r)` (input length `O(n / ε)` for `1 ≤ k ≤ n`, `0 < ε ≤ 2`, and
  `r = ⌈1 / ε⌉₊`), a power-of-two multiset of `n`-bit strings of cardinality at most
  `64 * (k * log₂(n) / ε) ^ 2` (for `2 ≤ n`, `1 ≤ k`, `0 < ε ≤ 2`) whose uniform distribution is
  `(ε, k)`-wise independent.

## Main definitions

* `Cslib.BitString.bchFieldDegree`, `Cslib.BitString.bchRowCount`: explicit BCH field degree
  `ℓ = ⌈log₂(max 2 n)⌉` and row count `m = (k - 1) * ℓ + 1`.
* `Cslib.BitString.bchColWords`, `Cslib.BitString.bchColVec`: the `n` executable columns of the
  `m × n` binary BCH matrix.
* `Cslib.BitString.bchSubspace`: deduplicated enumeration of the BCH row space `A ≤ 𝔽₂^n`.
* `Cslib.BitString.kWiseSmallBiasMasks`: explicit `(1 / r, k)`-wise independent multiset.

## Main results

* `Cslib.BitString.bchColWords_polyTime`, `Cslib.BitString.sum_bchColVec_ne_zero`: uniform
  polynomial-time construction and `k`-wise linear independence of the executable BCH columns.
* `Cslib.BitString.bchSubspace_spec`, `Cslib.BitString.bchSubspace_length_le`,
  `Cslib.BitString.isKWiseSmallBias_bchSubspace`,
  `Cslib.BitString.exists_bchSubspace_computableInO`: Corollary 6.33.
* `Cslib.BitString.kWiseSmallBiasMasks_size`, `Cslib.BitString.kWiseSmallBiasMasks_polyTime`,
  `Cslib.BitString.kWiseSmallBiasMasks_ceil_length_le`,
  `Cslib.BitString.isKWiseSmallBias_kWiseSmallBiasMasks`,
  `Cslib.BitString.isKWiseSmallBias_kWiseSmallBiasMasks_ceil`: Theorem 6.35.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.3, Corollary 6.33 and Theorem 6.35,
  pp. 154–155][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Cslib.BinaryField Turing.MultiTapeTM ComputableInPolyTime
open Finset Probability
open scoped BigOperators

/-! ### Executable BCH parity-check matrix -/

/-- The positive binary-field degree `ℓ = ⌈log₂(max 2 n)⌉` so `n ≤ 2 ^ ℓ ≤ 2 * n` for `n ≥ 1`. -/
@[expose] def bchFieldDegree (n : ℕ) : ℕ := Nat.clog 2 (max 2 n)

/-- The row count `m = (k - 1) * ℓ + 1` of the binary BCH parity-check matrix for width `n`. -/
@[expose] def bchRowCount (n k : ℕ) : ℕ := (k - 1) * bchFieldDegree n + 1

private theorem bchFieldDegree_pos (n : ℕ) : 1 ≤ bchFieldDegree n :=
  Nat.clog_pos one_lt_two (by omega)

private theorem le_two_pow_bchFieldDegree (n : ℕ) : n ≤ 2 ^ bchFieldDegree n :=
  (le_max_right 2 n).trans (Nat.le_pow_clog one_lt_two (max 2 n))

private theorem two_pow_bchFieldDegree_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ bchFieldDegree n ≤ 2 * n := by
  unfold bchFieldDegree
  by_cases h2 : n ≤ 2
  · have hm : max 2 n = 2 := by omega
    rw [hm]
    have hc : Nat.clog 2 2 = 1 := by decide
    rw [hc]
    omega
  · have hm : max 2 n = n := by omega
    rw [hm]
    exact Nat.pow_clog_le_mul one_lt_two (by omega)

private theorem two_pow_bchFieldDegree_le_add (n : ℕ) : 2 ^ bchFieldDegree n ≤ 2 * n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact (two_pow_bchFieldDegree_le hn).trans (by omega)

private theorem two_pow_bchRowCount_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 ^ bchRowCount n k ≤ 2 ^ k * n ^ (k - 1) := by
  rw [bchRowCount, pow_succ', mul_comm (k - 1), pow_mul]
  calc 2 * (2 ^ bchFieldDegree n) ^ (k - 1)
      ≤ 2 * (2 * n) ^ (k - 1) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (two_pow_bchFieldDegree_le hn) (k - 1))
    _ = (2 * 2 ^ (k - 1)) * n ^ (k - 1) := by rw [mul_pow]; ring
    _ = 2 ^ k * n ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]

private theorem two_pow_bchRowCount_le_two_mul_sq_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 ^ bchRowCount n k ≤ 2 * (n ^ k) ^ 2 := by
  have hn : 1 ≤ n := hk.trans hkn
  refine (two_pow_bchRowCount_le hn hk).trans ?_
  rcases eq_or_lt_of_le hn with rfl | h2
  · have hk1 : k = 1 := by omega
    subst hk1
    norm_num
  · have h2k : 2 ^ k ≤ n ^ k := Nat.pow_le_pow_left h2 k
    have hnk : n ^ (k - 1) ≤ n ^ k := Nat.pow_le_pow_right hn (Nat.sub_le k 1)
    calc 2 ^ k * n ^ (k - 1) ≤ n ^ k * n ^ k := Nat.mul_le_mul h2k hnk
      _ = (n ^ k) ^ 2 := (sq _).symm
      _ ≤ 2 * (n ^ k) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)

private theorem bchRowCount_pos (n k : ℕ) : 1 ≤ bchRowCount n k := by
  unfold bchRowCount
  omega

private theorem bchFieldDegree_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (bchFieldDegree n : ℝ) ≤ 2 * Real.logb 2 n := by
  unfold bchFieldDegree
  have hm : max 2 n = n := by omega
  rw [hm]
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have hlt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega)
  have hlog1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 n := by
    have hlt' := Real.logb_lt_logb one_lt_two (by positivity) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlt'
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hn)
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

private theorem bchRowCount_le_two_mul_logb {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (bchRowCount n k : ℝ) ≤ 2 * (k : ℝ) * Real.logb 2 n := by
  have h1 : bchRowCount n k ≤ k * bchFieldDegree n := by
    have hℓ := bchFieldDegree_pos n
    have hmul : (k - 1) * bchFieldDegree n + bchFieldDegree n = k * bchFieldDegree n := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
    unfold bchRowCount
    omega
  have h1R : (bchRowCount n k : ℝ) ≤ (k : ℝ) * (bchFieldDegree n : ℝ) := by exact_mod_cast h1
  calc (bchRowCount n k : ℝ) ≤ (k : ℝ) * (bchFieldDegree n : ℝ) := h1R
    _ ≤ (k : ℝ) * (2 * Real.logb 2 n) := by gcongr; exact bchFieldDegree_le_two_mul_logb hn
    _ = 2 * (k : ℝ) * Real.logb 2 n := by ring

/-- The `n` columns of the executable `((k - 1) ℓ + 1) × n` binary BCH parity-check matrix
over `BinaryField (bchFieldDegree n)` [O'Donnell, Theorem 6.32][ODonnell2014]. -/
@[expose] def bchColWords (n k : ℕ) : List (List Bool) :=
  let ℓ := bchFieldDegree n
  let tab := fieldTable ℓ
  ((enumList ℓ).take n).map fun x =>
    true :: ((List.range (k - 1)).flatMap fun i => listRow ℓ 0 (powerWord tab x (i + 1)))

/-- The `j`-th column of `bchColWords n k` as a fixed-width bit vector. -/
@[expose] def bchColVec (n k : ℕ) (j : Fin n) : BitString (bchRowCount n k) :=
  ofList (bchRowCount n k) ((bchColWords n k).getD j [])

@[simp] theorem length_bchColWords (n k : ℕ) : (bchColWords n k).length = n := by
  simp only [bchColWords, List.length_map, List.length_take, length_enumList]
  exact Nat.min_eq_left (le_two_pow_bchFieldDegree n)

private theorem length_mem_bchColWords {n k : ℕ} {col : List Bool}
    (hcol : col ∈ bchColWords n k) : col.length = bchRowCount n k := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcol
  simp only [bchRowCount, List.length_cons, List.length_flatMap, length_listRow,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

/-- Uniform deterministic polynomial-time construction of the binary BCH parity-check columns on
unary `(n, k)`. -/
theorem bchColWords_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => bchColWords p.1 p.2)
      (encProd encUnary encUnary) (encList encBits) := by
  let enc := encProd encUnary encUnary
  have hℓ : ComputableInPolyTime (fun p : ℕ × ℕ => bchFieldDegree p.1) enc encUnary := by
    polytime [bchFieldDegree]
  have hsize : PolyBounded (fun p : ℕ × ℕ => (enc p).length) (fun p => 2 ^ bchFieldDegree p.1) := by
    growth_poly [fun p : ℕ × ℕ => two_pow_bchFieldDegree_le_add p.1]
  have htab := computableInPolyTime_fieldTable hℓ hsize
  have hseeds := bitsEnumList_of_polyBounded hℓ hsize
  have htake : ComputableInPolyTime (fun p : ℕ × ℕ => (enumList (bchFieldDegree p.1)).take p.1)
      enc (encList encBits) :=
    (takeUnary encBits).comp (hseeds.prod (fst encUnary encUnary))
  let enc2 := encProd enc encBits
  let enc3 := encProd enc2 encUnary
  have hℓ3 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List Bool) × ℕ => bchFieldDegree r.1.1.1)
      enc3 encUnary := hℓ.comp ((fst enc encBits).comp (fst enc2 encUnary))
  have htab3 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List Bool) × ℕ => fieldTable (bchFieldDegree r.1.1.1))
      enc3 encTable := htab.comp ((fst enc encBits).comp (fst enc2 encUnary))
  have hx3 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List Bool) × ℕ => r.1.2) enc3 encBits :=
    (snd enc encBits).comp (fst enc2 encUnary)
  have hi3 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List Bool) × ℕ => r.2 + 1) enc3 encUnary :=
    unary_succ.comp (snd enc2 encUnary)
  have hpow := bitsRowWithInput hℓ3 (const 0) (powerWord_polyTime htab3 hx3 hi3)
  have hrange : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => List.range (q.1.2 - 1))
      enc2 (encList encUnary) := by
    polytime
  have hflat : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => (List.range (q.1.2 - 1)).flatMap fun i =>
        listRow (bchFieldDegree q.1.1) 0
          (powerWord (fieldTable (bchFieldDegree q.1.1)) q.2 (i + 1)))
      enc2 encBits :=
    flatMapToBitsWithInput hrange hpow
  exact mapWithInput htake (bitsAppend (const [true]) hflat)

private theorem bchColVec_eq_bchCols (n k : ℕ) (j : Fin n) :
    let ℓ := bchFieldDegree n
    have hℓ : ℓ ≠ 0 := Nat.pos_iff_ne_zero.mp (bchFieldDegree_pos n)
    let α : BinaryField ℓ :=
      (equivBits hℓ).symm ((equivFin ℓ).symm
        ⟨j.val, lt_of_lt_of_le j.isLt (le_two_pow_bchFieldDegree n)⟩)
    bchColVec n k j ⟨0, bchRowCount_pos n k⟩ = bchCols (equivBits hℓ) k α (Sum.inl ()) ∧
      ∀ (i : Fin (k - 1)) (r : Fin ℓ),
        bchColVec n k j ⟨i.val * ℓ + r.val + 1, by
          unfold bchRowCount
          have := Nat.mul_le_mul_right ℓ (Nat.le_pred_of_lt i.isLt)
          nlinarith [i.isLt, r.isLt]⟩ =
          bchCols (equivBits hℓ) k α (Sum.inr (i, r)) := by
  intro ℓ hℓ α
  have hjlt : j.val < 2 ^ ℓ := lt_of_lt_of_le j.isLt (le_two_pow_bchFieldDegree n)
  let xBits : BitString ℓ := (equivFin ℓ).symm ⟨j.val, hjlt⟩
  have htake_len : ((enumList ℓ).take n).length = n := by
    simp only [List.length_take, length_enumList]
    exact Nat.min_eq_left (le_two_pow_bchFieldDegree n)
  have hx : ((enumList ℓ).take n).getD j.val [] = List.ofFn xBits := by
    rw [List.getD_eq_getElem _ [] (by rw [htake_len]; exact j.isLt), List.getElem_take,
      ← List.getD_eq_getElem _ [] (by simp [hjlt]),
      enumList_eq_ofFn, List.getD_ofFn_of_lt _ hjlt []]
  have hcol : (bchColWords n k).getD j.val [] =
      true :: ((List.range (k - 1)).flatMap fun i =>
        listRow ℓ 0 (powerWord (fieldTable ℓ) (List.ofFn xBits) (i + 1))) := by
    rw [bchColWords, List.getD_map_of_lt _ _ [] [] (by rw [htake_len]; exact j.isLt), hx]
  refine ⟨by
    change ((bchColWords n k).getD j.val []).getD 0 false = true
    rw [hcol]
    rfl, fun i r => ?_⟩
  change ((bchColWords n k).getD j.val []).getD (i.val * ℓ + r.val + 1) false = _
  rw [hcol, List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add _ _ ℓ (fun _ _ => length_listRow _ _ _) (by simp) r.isLt,
    List.getElem_range, ← List.getD_eq_getElem?_getD]
  have h := congrFun (congrArg (equivBits hℓ)
    (fieldOfBits_powerWord hℓ (List.ofFn xBits) (i.val + 1))) r
  rw [equivBits_fieldOfBits, fieldOfBits_ofFn, ← getD_listRow_zero ℓ _ _ r.isLt] at h
  exact h

/-- Any nonempty sum of at most `k` executable BCH columns `bchColVec n k` is nonzero. -/
theorem sum_bchColVec_ne_zero (n k : ℕ) {T : Finset (Fin n)} (hT : T.Nonempty) (hTk : #T ≤ k) :
    ∑ j ∈ T, bchColVec n k j ≠ 0 := by
  let ℓ := bchFieldDegree n
  have hℓ : ℓ ≠ 0 := Nat.pos_iff_ne_zero.mp (bchFieldDegree_pos n)
  let α : Fin n → BinaryField ℓ := fun j =>
    (equivBits hℓ).symm ((equivFin ℓ).symm
      ⟨j.val, lt_of_lt_of_le j.isLt (le_two_pow_bchFieldDegree n)⟩)
  have hα_inj : Function.Injective α := fun j₁ j₂ h => by
    have h1 := (equivFin ℓ).symm.injective ((equivBits hℓ).symm.injective h)
    exact Fin.ext (Fin.mk.inj h1)
  intro hsum
  apply sum_bchCols_ne_zero (equivBits hℓ) (T := T.map ⟨α, hα_inj⟩) hT.map (by simpa using hTk)
  ext p
  rw [Finset.sum_apply, Finset.sum_map, Pi.zero_apply]
  cases p with
  | inl u =>
    have h0 := congrFun hsum ⟨0, bchRowCount_pos n k⟩
    simp only [Finset.sum_apply, Pi.zero_apply] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => (bchColVec_eq_bchCols n k j).1.symm
  | inr ir =>
    let idx : Fin (bchRowCount n k) := ⟨ir.1.val * ℓ + ir.2.val + 1, by
      unfold bchRowCount
      have := Nat.mul_le_mul_right ℓ (Nat.le_pred_of_lt ir.1.isLt)
      nlinarith [ir.1.isLt, ir.2.isLt]⟩
    have hi := congrFun hsum idx
    simp only [Finset.sum_apply, Pi.zero_apply] at hi
    rw [← hi]
    exact Finset.sum_congr rfl fun j _ => ((bchColVec_eq_bchCols n k j).2 ir.1 ir.2).symm

/-! ### Corollary 6.33: Explicit deterministic `k`-wise independent subspace -/

/-- Enumerate the `𝔽₂`-linear subspace `A ≤ 𝔽₂^n` spanned by the rows of the binary BCH
parity-check matrix, deduplicated so each element appears once
[O'Donnell, Corollary 6.33][ODonnell2014]. -/
@[expose] def bchSubspace (n k : ℕ) : List (List Bool) :=
  let m := bchRowCount n k
  let cols := bchColWords n k
  ((enumList m).map fun y => cols.map fun col => listDot y col).dedup

private theorem row_bchSubspace_eq (n k : ℕ) (y : BitString (bchRowCount n k)) :
    ofList n ((bchColWords n k).map fun col => listDot (List.ofFn y) col) =
      fun j : Fin n => bchColVec n k j ⬝ᵥ y := by
  funext j
  change ((bchColWords n k).map fun col => listDot (List.ofFn y) col).getD j.val false = _
  rw [List.getD_map_of_lt _ _ [] false (by simp [j.isLt]), bchColVec]
  have hcol_len : ((bchColWords n k).getD j.val []).length = bchRowCount n k :=
    length_mem_bchColWords (List.getD_mem [] (by simp [j.isLt]))
  conv_lhs => rw [← ofFn_ofList hcol_len]
  rw [listDot_ofFn, dotProduct_comm]

/-- `bchSubspace n k` is duplicate-free, every entry has length `n`, and its entries are precisely
the `𝔽₂`-linear subspace `rowSpace (bchColVec n k)` [O'Donnell, Corollary 6.33][ODonnell2014]. -/
theorem bchSubspace_spec (n k : ℕ) :
    (bchSubspace n k).Nodup ∧
      (∀ row ∈ bchSubspace n k, row.length = n) ∧
      ((bchSubspace n k).map (ofList n)).toFinset = rowSpace (bchColVec n k) := by
  refine ⟨List.nodup_dedup _, ?_, ?_⟩
  · intro row hrow
    rw [bchSubspace, List.mem_dedup] at hrow
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hrow
    simp
  · ext v
    simp only [List.mem_toFinset, List.mem_map, bchSubspace, List.mem_dedup, rowSpace,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hylen : y.length = bchRowCount n k := length_of_mem_enumList hy
      refine ⟨ofList (bchRowCount n k) y, ?_⟩
      simpa only [ofFn_ofList hylen] using
        (row_bchSubspace_eq n k (ofList (bchRowCount n k) y)).symm
    · rintro ⟨y, rfl⟩
      refine ⟨(bchColWords n k).map fun col => listDot (List.ofFn y) col,
        ⟨List.ofFn y, mem_enumList.mpr (List.length_ofFn), rfl⟩, row_bchSubspace_eq n k y⟩

instance (n k : ℕ) : NeZero (bchSubspace n k).length := by
  refine ⟨fun h => ?_⟩
  have hnil : bchSubspace n k = [] := List.eq_nil_of_length_eq_zero h
  have hmem := (bchSubspace_spec n k).2.2
  rw [hnil, List.map_nil, List.toFinset_nil] at hmem
  exact (rowSpace_nonempty (bchColVec n k)).ne_empty hmem.symm

/-- For `1 ≤ n` and `1 ≤ k`, the explicit `k`-wise independent subspace `bchSubspace n k` has
cardinality at most `2 ^ k * n ^ (k - 1)` [O'Donnell, Corollary 6.33][ODonnell2014]. -/
theorem bchSubspace_length_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (bchSubspace n k).length ≤ 2 ^ k * n ^ (k - 1) := by
  calc (bchSubspace n k).length
      ≤ (((enumList (bchRowCount n k)).map fun y =>
          (bchColWords n k).map fun col => listDot y col)).length :=
        List.Sublist.length_le (List.dedup_sublist _)
    _ = 2 ^ bchRowCount n k := by simp
    _ ≤ 2 ^ k * n ^ (k - 1) := two_pow_bchRowCount_le hn hk

/-- The uniform distribution on the explicit BCH subspace `bchSubspace n k` is `k`-wise
independent [O'Donnell, Corollary 6.33][ODonnell2014]. -/
theorem isKWiseSmallBias_bchSubspace (n k : ℕ) :
    IsKWiseSmallBias k (0 : ℝ)
      ((PMF.uniformOfFintype (Fin (bchSubspace n k).length)).map
        fun i : Fin (bchSubspace n k).length => ofList n ((bchSubspace n k).getD i [])) := by
  obtain ⟨hnodup, hlen, hset⟩ := bchSubspace_spec n k
  have hmap_nodup : ((bchSubspace n k).map (ofList n)).Nodup := by
    refine List.Nodup.map_on ?_ hnodup
    intro a ha b hb hab
    rw [← ofFn_ofList (hlen a ha), ← ofFn_ofList (hlen b hb), hab]
  have hcard : (bchSubspace n k).length = #(rowSpace (bchColVec n k)) := by
    rw [← hset, List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  have hbij : Function.Bijective (fun i : Fin (bchSubspace n k).length =>
      (⟨ofList n ((bchSubspace n k).getD i []), by
        rw [← hset, List.mem_toFinset]
        exact List.mem_map_of_mem (List.getD_mem [] i.isLt)⟩ : rowSpace (bchColVec n k))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ h => ?_, by simp [hcard]⟩
    have hv : ofList n ((bchSubspace n k).getD i₁ []) =
        ofList n ((bchSubspace n k).getD i₂ []) := congrArg Subtype.val h
    have hrow : (bchSubspace n k)[i₁.val] = (bchSubspace n k)[i₂.val] := by
      rw [← ofFn_ofList (hlen _ (List.getElem_mem i₁.isLt)),
        ← ofFn_ofList (hlen _ (List.getElem_mem i₂.isLt))]
      simpa only [List.getD_eq_getElem _ [] i₁.isLt, List.getD_eq_getElem _ [] i₂.isLt] using
        congrArg List.ofFn hv
    exact (List.nodup_iff_injective_getElem.mp hnodup) hrow
  have : Nonempty (rowSpace (bchColVec n k)) := (rowSpace_nonempty _).to_subtype
  let e : Fin (bchSubspace n k).length ≃ rowSpace (bchColVec n k) := Equiv.ofBijective _ hbij
  have hlaw : (PMF.uniformOfFintype (Fin (bchSubspace n k).length)).map
      (fun i : Fin (bchSubspace n k).length => ofList n ((bchSubspace n k).getD i [])) =
      PMF.uniformOfFinset (rowSpace (bchColVec n k)) (rowSpace_nonempty _) := by
    have h1 : (fun i : Fin (bchSubspace n k).length => ofList n ((bchSubspace n k).getD i [])) =
        Subtype.val ∘ e := rfl
    rw [h1, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
    exact Probability.PMF.uniformOfFintype_finset_map_val (rowSpace (bchColVec n k))
  rw [hlaw, isKWiseSmallBias_uniformOfFinset_rowSpace_iff]
  intro T hT hTk
  exact sum_bchColVec_ne_zero n k hT hTk

private theorem mapDotCols_polyTime {α : Type} {encIn : α ↪ List Bool}
    {masks cols : α → List (List Bool)}
    (hmasks : ComputableInPolyTime masks encIn (encList encBits))
    (hcols : ComputableInPolyTime cols encIn (encList encBits)) :
    ComputableInPolyTime
      (fun a => (masks a).map fun y => (cols a).map fun col => listDot y col)
      encIn (encList encBits) :=
  mapWithInput hmasks (mapToBitsWithInput (hcols.comp (fst encIn encBits))
    (bitsListDot ((snd encIn encBits).comp (fst _ _)) (snd _ _)))

private def bchSubspaceCapped (p : (ℕ × ℕ) × ℕ) : List (List Bool) :=
  let m := min (bchRowCount p.1.1 p.1.2) (Nat.log 2 (max 1 p.2))
  let cols := bchColWords p.1.1 p.1.2
  ((enumList m).map fun y => cols.map fun col => listDot y col).dedup

private theorem bchSubspaceCapped_eq (p : ℕ × ℕ) :
    bchSubspaceCapped (p, 2 ^ bchRowCount p.1 p.2) = bchSubspace p.1 p.2 := by
  unfold bchSubspaceCapped bchSubspace
  have hmax : max 1 (2 ^ bchRowCount p.1 p.2) = 2 ^ bchRowCount p.1 p.2 :=
    Nat.max_eq_right Nat.one_le_two_pow
  rw [hmax, Nat.log_pow one_lt_two, min_self]

private theorem bchSubspaceCapped_polyTime :
    ComputableInPolyTime bchSubspaceCapped
      (encProd (encProd encUnary encUnary) encUnary) (encList encBits) := by
  let enc := encProd (encProd encUnary encUnary) encUnary
  have hm : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => min (bchRowCount p.1.1 p.1.2) (Nat.log 2 (max 1 p.2)))
      enc encUnary := by
    polytime [bchRowCount, bchFieldDegree]
  have hsize : PolyBounded (fun p : (ℕ × ℕ) × ℕ => (enc p).length)
      (fun p => 2 ^ min (bchRowCount p.1.1 p.1.2) (Nat.log 2 (max 1 p.2))) := by
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have hpow : 2 ^ min (bchRowCount p.1.1 p.1.2) (Nat.log 2 (max 1 p.2)) ≤ max 1 p.2 :=
      (Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hlen : p.2 ≤ (enc p).length := by
      simp only [enc, length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hmax : max 1 p.2 ≤ (enc p).length + 1 := by omega
    simpa only [one_mul, pow_one] using hpow.trans hmax
  have hseeds := bitsEnumList_of_polyBounded hm hsize
  have hcols : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => bchColWords p.1.1 p.1.2) enc (encList encBits) := by
    simpa only [Function.comp_def] using bchColWords_polyTime.comp (fst _ _)
  unfold bchSubspaceCapped
  exact ComputableInPolyTime.dedup (mapDotCols_polyTime hseeds hcols)

/-- **Uniform `poly(n ^ k)` enumeration for Corollary 6.33** [O'Donnell, Corollary 6.33,
pp. 154–155][ODonnell2014]: a single uniform deterministic multi-tape Turing machine computes
`bchSubspace n k` on bare unary `(n, k)` in time and space
`C * (2 ^ bchRowCount n k * (n + k + 1)) ^ D`, which is at most `(C * 6 ^ D) * (n ^ k) ^ (3 * D)`
(uniform `poly(n ^ k)`) whenever `1 ≤ k ≤ n`. -/
theorem exists_bchSubspace_computableInO :
    ∃ C D : ℕ,
      ComputableInOWithOutput (fun p : ℕ × ℕ => bchSubspace p.1 p.2)
        (encProd encUnary encUnary) (encList encBits)
        (fun p => C * (2 ^ bchRowCount p.1 p.2 * (p.1 + p.2 + 1)) ^ D)
        (fun p => C * (2 ^ bchRowCount p.1 p.2 * (p.1 + p.2 + 1)) ^ D) ∧
      ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
        C * (2 ^ bchRowCount n k * (n + k + 1)) ^ D ≤ (C * 6 ^ D) * (n ^ k) ^ (3 * D) := by
  have hν : ComputableInPolyTime (fun p : ℕ × ℕ => bchRowCount p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    polytime [bchRowCount, bchFieldDegree]
  obtain ⟨C, D, hM⟩ := bchSubspaceCapped_polyTime.exists_computableInO_pad hν
  have hM' : ComputableInOWithOutput (fun p : ℕ × ℕ => bchSubspace p.1 p.2)
      (encProd encUnary encUnary) (encList encBits)
      (fun p => (C * 2 ^ D) * (2 ^ bchRowCount p.1 p.2 * (p.1 + p.2 + 1)) ^ D)
      (fun p => (C * 2 ^ D) * (2 ^ bchRowCount p.1 p.2 * (p.1 + p.2 + 1)) ^ D) := by
    have hstep (p : ℕ × ℕ) :
        C * 2 ^ (D * bchRowCount p.1 p.2) * ((encProd encUnary encUnary p).length + 1) ^ D ≤
          (C * 2 ^ D) * (2 ^ bchRowCount p.1 p.2 * (p.1 + p.2 + 1)) ^ D := by
      have hlen : (encProd encUnary encUnary p).length + 1 ≤ 2 * (p.1 + p.2 + 1) := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        omega
      calc C * 2 ^ (D * bchRowCount p.1 p.2) * ((encProd encUnary encUnary p).length + 1) ^ D
          ≤ C * 2 ^ (D * bchRowCount p.1 p.2) * (2 * (p.1 + p.2 + 1)) ^ D := by gcongr
        _ = (C * 2 ^ D) * (2 ^ bchRowCount p.1 p.2 * (p.1 + p.2 + 1)) ^ D := by
            rw [mul_comm D, pow_mul, mul_pow, mul_pow]; ring
    have heq : (fun p : ℕ × ℕ => bchSubspaceCapped (p, 2 ^ bchRowCount p.1 p.2)) =
        fun p => bchSubspace p.1 p.2 := funext bchSubspaceCapped_eq
    rw [heq] at hM
    exact hM.mono_le hstep hstep
  refine ⟨C * 2 ^ D, D, hM', fun {n k} hk hkn => ?_⟩
  have hnk_ge_n : n ≤ n ^ k := by
    conv_lhs => rw [← pow_one n]
    exact Nat.pow_le_pow_right (hk.trans hkn) hk
  have hsum : n + k + 1 ≤ 3 * n ^ k := by omega
  have hprod : 2 ^ bchRowCount n k * (n + k + 1) ≤ 6 * (n ^ k) ^ 3 := by
    calc 2 ^ bchRowCount n k * (n + k + 1)
        ≤ (2 * (n ^ k) ^ 2) * (3 * n ^ k) :=
          Nat.mul_le_mul (two_pow_bchRowCount_le_two_mul_sq_pow hk hkn) hsum
      _ = 6 * (n ^ k) ^ 3 := by ring
  calc (C * 2 ^ D) * (2 ^ bchRowCount n k * (n + k + 1)) ^ D
      ≤ (C * 2 ^ D) * (6 * (n ^ k) ^ 3) ^ D := by gcongr
    _ = ((C * 2 ^ D) * 6 ^ D) * (n ^ k) ^ (3 * D) := by rw [mul_pow, ← pow_mul]; ring

/-! ### Theorem 6.35: Explicit `(ε, k)`-wise independent multiset in `poly(n / ε)` time -/

/-- Explicit `(1 / r, k)`-wise independent multiset of `n`-bit strings obtained by mapping the
`1 / r`-biased powering family `poweringMasks (bchRowCount n k) r` through the BCH parity-check
matrix `bchColWords n k` [O'Donnell, Theorem 6.35][ODonnell2014]. -/
@[expose] def kWiseSmallBiasMasks (n k r : ℕ) : List (List Bool) :=
  let m := bchRowCount n k
  let cols := bchColWords n k
  (poweringMasks m r).map fun y => cols.map fun col => listDot y col

/-- `kWiseSmallBiasMasks n k r` has power-of-two cardinality `(2 ^ smallBiasDegree m r) ^ 2`
and every row has length `n`. -/
theorem kWiseSmallBiasMasks_size (n k r : ℕ) :
    (kWiseSmallBiasMasks n k r).length = (2 ^ smallBiasDegree (bchRowCount n k) r) ^ 2 ∧
      ∀ row ∈ kWiseSmallBiasMasks n k r, row.length = n := by
  refine ⟨by simp [kWiseSmallBiasMasks, (poweringMasks_size _ _).1], ?_⟩
  intro row hrow
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hrow
  simp

instance (n k r : ℕ) : NeZero (kWiseSmallBiasMasks n k r).length :=
  ⟨by rw [(kWiseSmallBiasMasks_size n k r).1]; positivity⟩

/-- Uniform deterministic polynomial-time generation of `kWiseSmallBiasMasks n k r` on unary
`(n, k, r)` — in particular, `poly(n / ε)` time for `1 ≤ k ≤ n`, `0 < ε ≤ 2`, and `r = ⌈1 / ε⌉₊`
[O'Donnell, Theorem 6.35][ODonnell2014]. -/
theorem kWiseSmallBiasMasks_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => kWiseSmallBiasMasks p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) (encList encBits) := by
  let enc := encProd encUnary (encProd encUnary encUnary)
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => bchRowCount p.1 p.2.1) enc encUnary := by
    polytime [bchRowCount, bchFieldDegree]
  have hmasks : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => poweringMasks (bchRowCount p.1 p.2.1) p.2.2)
      enc (encList encBits) := by
    simpa only [Function.comp_def] using
      poweringMasks_polyTime.comp (hm.prod ((snd encUnary encUnary).comp (snd _ _)))
  have hcols : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => bchColWords p.1 p.2.1) enc (encList encBits) := by
    simpa only [Function.comp_def] using
      bchColWords_polyTime.comp ((fst _ _).prod ((fst encUnary encUnary).comp (snd _ _)))
  exact mapDotCols_polyTime hmasks hcols

/-- For `2 ≤ n`, `1 ≤ k`, and `0 < ε ≤ 2`, the explicit power-of-two multiset
`kWiseSmallBiasMasks n k ⌈1 / ε⌉₊` has cardinality at most `64 * (k * log₂(n) / ε) ^ 2`
[O'Donnell, Theorem 6.35][ODonnell2014]. -/
theorem kWiseSmallBiasMasks_ceil_length_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    ((kWiseSmallBiasMasks n k ⌈1 / ε⌉₊).length : ℝ) ≤ 64 * (k * Real.logb 2 n / ε) ^ 2 := by
  have hlen : (kWiseSmallBiasMasks n k ⌈1 / ε⌉₊).length =
      (poweringMasks (bchRowCount n k) ⌈1 / ε⌉₊).length := by
    simp [kWiseSmallBiasMasks]
  rw [hlen]
  have hrow := bchRowCount_le_two_mul_logb hn hk
  calc ((poweringMasks (bchRowCount n k) ⌈1 / ε⌉₊).length : ℝ)
      ≤ 16 * ((bchRowCount n k : ℝ) / ε) ^ 2 :=
        poweringMasks_ceil_length_le (bchRowCount_pos n k) hε0 hε2
    _ ≤ 16 * ((2 * (k : ℝ) * Real.logb 2 n) / ε) ^ 2 := by gcongr
    _ = 64 * ((k : ℝ) * Real.logb 2 n / ε) ^ 2 := by ring

/-- The uniform distribution on the entries of `kWiseSmallBiasMasks n k r` is `(1 / r, k)`-wise
independent [O'Donnell, Theorem 6.35][ODonnell2014]. -/
theorem isKWiseSmallBias_kWiseSmallBiasMasks (n k : ℕ) {r : ℕ} (hr : 0 < r) :
    IsKWiseSmallBias k (1 / (r : ℝ))
      ((PMF.uniformOfFintype (Fin (kWiseSmallBiasMasks n k r).length)).map
        fun i : Fin (kWiseSmallBiasMasks n k r).length =>
        ofList n ((kWiseSmallBiasMasks n k r).getD i [])) := by
  let m := bchRowCount n k
  have hlen : (kWiseSmallBiasMasks n k r).length = (poweringMasks m r).length := by
    simp [kWiseSmallBiasMasks, m]
  have hstep : ((PMF.uniformOfFintype (Fin (kWiseSmallBiasMasks n k r).length)).map
      fun i : Fin (kWiseSmallBiasMasks n k r).length =>
        ofList n ((kWiseSmallBiasMasks n k r).getD i [])) =
      ((PMF.uniformOfFintype (Fin (poweringMasks m r).length)).map
        fun i : Fin (poweringMasks m r).length =>
          ofList m ((poweringMasks m r).getD i [])).map
        (fun y j => bchColVec n k j ⬝ᵥ y) := by
    rw [PMF.map_comp]
    have heq := PMF.uniformOfFintype_map_equiv (finCongr hlen)
    rw [← heq, PMF.map_comp]
    congr 1
    funext i
    simp only [Function.comp_apply, finCongr_apply, Fin.val_cast]
    have hi : (i : ℕ) < (poweringMasks m r).length := hlen ▸ i.isLt
    have hrow : (kWiseSmallBiasMasks n k r).getD (i : ℕ) [] =
        (bchColWords n k).map fun col => listDot ((poweringMasks m r).getD (i : ℕ) []) col := by
      unfold kWiseSmallBiasMasks
      exact List.getD_map_of_lt _ _ [] [] hi
    have hylen : ((poweringMasks m r).getD (i : ℕ) []).length = m :=
      (poweringMasks_size m r).2.2 _ (List.getD_mem [] hi)
    rw [hrow]
    have hrow_eq := row_bchSubspace_eq n k (ofList m ((poweringMasks m r).getD (i : ℕ) []))
    rwa [ofFn_ofList hylen] at hrow_eq
  rw [hstep]
  exact (isSmallBias_poweringMasks m hr).isKWiseSmallBias_map_dotProduct
    (fun T hT hTk => sum_bchColVec_ne_zero n k hT hTk)

/-- For every `n, k : ℕ` and `0 < ε`, the uniform distribution on the entries of
`kWiseSmallBiasMasks n k ⌈1 / ε⌉₊` is `(ε, k)`-wise independent
[O'Donnell, Theorem 6.35][ODonnell2014]. -/
theorem isKWiseSmallBias_kWiseSmallBiasMasks_ceil (n k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsKWiseSmallBias k ε
      ((PMF.uniformOfFintype (Fin (kWiseSmallBiasMasks n k ⌈1 / ε⌉₊).length)).map
        fun i : Fin (kWiseSmallBiasMasks n k ⌈1 / ε⌉₊).length =>
        ofList n ((kWiseSmallBiasMasks n k ⌈1 / ε⌉₊).getD i [])) := by
  have hr : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hinv : 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hr), mul_comm]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
  intro S hS hSk
  exact (isKWiseSmallBias_kWiseSmallBiasMasks n k hr S hS hSk).trans hinv

end Cslib.BitString
