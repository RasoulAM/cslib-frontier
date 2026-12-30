/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Probability.SmallBias.Powering
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform polynomial-time construction of small-bias families

This is a construction milestone for the amplifying reduction in
[Goldreich2007DraftR5, Exercise 10.6],
not the gap-hardness result. The quadratic-system reduction and its violation-gap proof are
separate objectives.

Given a width `n` and a positive reciprocal-error parameter `k`, use the explicit binary field
of degree `w = floor(log₂(max 1 (n*k))) + 1`. Its size exceeds `n*k` and is at most
`2*(n*k+1)`. Enumerating all pairs of field elements and applying the AGHP powering construction
gives at most `4*(n*k+1)^2` masks, each of width `n`, with bias at most `1/k`.

The constructor includes trial-division search for the irreducible modulus, construction of its
multiplication table and every coordinate multiplication. Its inputs `n,k` are unary; the
polynomial-time certificate is uniform in both parameters. There is no advice table or
caller-supplied field operation.

## Main definitions

* `Cslib.BitString.poweringMasks`: the list of masks, including repeated masks.
* `Cslib.BitString.poweringWord`: the powering evaluator in field coordinates.
* `Cslib.BitString.poweringBit`: single-bit powering evaluator at a binary index `i`.

## Main results

* `Cslib.BitString.poweringMasks_polyTime`: uniform polynomial-time construction on unary inputs.
* `Cslib.BitString.poweringMasks_size`: the number and width of the masks.
* `Cslib.BitString.isSmallBias_poweringMasks`: bias of the uniform distribution on list entries.
* `Cslib.BitString.poweringMasks_ceil_length_le`, `Cslib.BitString.isSmallBias_poweringMasks_ceil`:
  explicit `ε`-biased multiset of size at most `16 (n / ε) ^ 2` for `n ≥ 1` and `0 < ε ≤ 2`
  ([ODonnell2014, §6.3, Theorem 6.30, p. 153]).
* `Cslib.BitString.poweringBit_eq_of_isMulTable`, `Cslib.BitString.poweringBit_powerMulTable`,
  `Cslib.BitString.poweringBit_eq_getD_poweringWord`, `Cslib.BitString.poweringBit_polyTime`,
  `Cslib.BitString.poweringBit_powerMulTable_polyTime`: single-bit evaluation in deterministic
  `poly(ℓ, log i)` time from a binary modulus or multiplication table
  ([ODonnell2014, Exercise 6.22, p. 166]).

## References

* [Alon, Goldreich, Håstad and Peralta][AlonGoldreichHastadPeralta1992],
  author-hosted June 14, 1992 version, §5, Construction 3 and Proposition 3, printed/PDF p. 10.
* [Goldreich][Goldreich2007DraftR5], Exercise 10.6.
* [O'Donnell][ODonnell2014], §6.3, Theorem 6.30, p. 153, and Exercise 6.22, p. 166.
-/

public section

namespace Cslib.BitString

open Cslib.BinaryField Turing.MultiTapeTM ComputableInPolyTime
open Probability
open scoped BigOperators

/-- Evaluate the powering construction using a multiplication table. Coordinates are padded to
its degree before taking the inner product. -/
@[expose] def poweringWord (tab : List (List (List Bool))) (n : ℕ) (x y : List Bool) : List Bool :=
  (List.range n).map fun i => listDot (listRow tab.length 0 (powerWord tab x i)) y

@[simp] theorem length_poweringWord (tab : List (List (List Bool))) (n : ℕ) (x y : List Bool) :
    (poweringWord tab n x y).length = n := by simp [poweringWord]

/-- The executable evaluator agrees with the abstract powering map on every seed. -/
theorem poweringWord_eq {w : ℕ} (hw : w ≠ 0) (n : ℕ) (x y : BitString w) :
    ofList n (poweringWord (fieldTable w) n (List.ofFn x) (List.ofFn y)) =
      powering (equivBits hw) n ((equivBits hw).symm x, (equivBits hw).symm y) := by
  have ht := (isMulTable_fieldTable hw).1
  funext i
  have hp : listRow (fieldTable w).length 0 (powerWord (fieldTable w) (List.ofFn x) i) =
      List.ofFn (equivBits hw ((equivBits hw).symm x ^ (i : ℕ))) := by
    apply List.ext_getElem (by simp [ht])
    intro j hj hj'
    have hjw : j < w := by simpa [ht] using hj
    have h := congrFun (congrArg (equivBits hw)
      (fieldOfBits_powerWord hw (List.ofFn x) i)) ⟨j, hjw⟩
    rw [equivBits_fieldOfBits] at h
    rw [fieldOfBits_ofFn] at h
    rw [← getD_listRow_zero w _ _ hjw] at h
    rw [List.getD_eq_getElem (listRow w 0 (powerWord (fieldTable w) (List.ofFn x) i)) false
      (by simpa using hjw)] at h
    simpa only [ht, List.getElem_ofFn] using h
  change (poweringWord (fieldTable w) n (List.ofFn x) (List.ofFn y)).getD i false = _
  rw [poweringWord, List.getD_map_range _ false i.isLt, hp, listDot_ofFn]
  simp [powering]

/-- The positive field degree used for width `n` and reciprocal error `k`. -/
@[expose] def smallBiasDegree (n k : ℕ) : ℕ := Nat.log 2 (max 1 (n * k)) + 1

private theorem degree_ne_zero (n k : ℕ) : smallBiasDegree n k ≠ 0 := by
  unfold smallBiasDegree
  omega

private theorem fieldSize_bounds (n k : ℕ) :
    n * k < 2 ^ smallBiasDegree n k ∧ 2 ^ smallBiasDegree n k ≤ 2 * (n * k + 1) := by
  unfold smallBiasDegree
  exact ⟨by nat_log, by nat_log⟩

/-- Enumerate the powering masks in binary seed order; repetitions are retained. -/
@[expose] def poweringMasks (n k : ℕ) : List (List Bool) :=
  let w := smallBiasDegree n k
  let tab := fieldTable w
  (enumList w).flatMap fun x => (enumList w).map fun y => poweringWord tab n x y

/-- The table has polynomial size and every mask has the requested width. -/
theorem poweringMasks_size (n k : ℕ) :
    (poweringMasks n k).length = (2 ^ smallBiasDegree n k) ^ 2 ∧
      (poweringMasks n k).length ≤ 4 * (n * k + 1) ^ 2 ∧
      ∀ row ∈ poweringMasks n k, row.length = n := by
  have hlen : (poweringMasks n k).length = (2 ^ smallBiasDegree n k) ^ 2 := by
    simp [poweringMasks, List.length_flatMap, sq]
  refine ⟨hlen, ?_, ?_⟩
  · rw [hlen]
    calc (2 ^ smallBiasDegree n k) ^ 2 ≤ (2 * (n * k + 1)) ^ 2 :=
           Nat.pow_le_pow_left (fieldSize_bounds n k).2 2
         _ = 4 * (n * k + 1) ^ 2 := by ring
  · intro row hrow
    obtain ⟨x, _, hrow⟩ := List.mem_flatMap.mp hrow
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hrow
    simp

/-- The coordinate evaluator is polynomial-time, uniformly in the table and all inputs. -/
theorem poweringWord_polyTime {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {n : α → ℕ} {x y : α → List Bool}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => poweringWord (tab a) (n a) (x a) (y a)) encIn encBits := by
  polytime [poweringWord]

/-- The entire mask table is constructed in uniform polynomial time on unary `(n,k)`. The
certificate includes the exhaustive modulus search, its trial divisions, the multiplication
table and all powering evaluations. -/
theorem poweringMasks_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => poweringMasks p.1 p.2)
      (encProd encUnary encUnary) (encList encBits) := by
  let enc := encProd encUnary encUnary
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => smallBiasDegree p.1 p.2) enc encUnary := by
    unfold smallBiasDegree
    fun_prop
  have hsize : PolyBounded (fun p : ℕ × ℕ => (enc p).length)
      (fun p => 2 ^ smallBiasDegree p.1 p.2) := by
    growth_poly [fun p : ℕ × ℕ => (fieldSize_bounds p.1 p.2).2]
  have htab := computableInPolyTime_fieldTable hw hsize
  have hseeds := bitsEnumList_of_polyBounded hw hsize
  unfold poweringMasks
  exact flatMapWithInput hseeds (mapWithInput (by polytime)
    (poweringWord_polyTime (htab.comp (by polytime)) (by polytime) (by polytime) (by polytime)))

private theorem poweringMasks_eq_ofFn (n k : ℕ) :
    let w := smallBiasDegree n k
    poweringMasks n k = List.ofFn fun j : Fin (2 ^ w * 2 ^ w) =>
      poweringWord (fieldTable w) n
        (List.ofFn ((equivFin w).symm (finProdFinEquiv.symm j).1))
        (List.ofFn ((equivFin w).symm (finProdFinEquiv.symm j).2)) := by
  dsimp only
  rw [List.ofFn_mul]
  simp only [poweringMasks, enumList_eq_ofFn, List.flatMap, List.map_ofFn, Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hpair : (⟨i * 2 ^ smallBiasDegree n k + j, by nlinarith [i.isLt, j.isLt]⟩ :
      Fin (2 ^ smallBiasDegree n k * 2 ^ smallBiasDegree n k)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    change (i : ℕ) * 2 ^ smallBiasDegree n k + j = j + 2 ^ smallBiasDegree n k * i
    ring
  rw [hpair, Equiv.symm_apply_apply]

/-- Under a uniform seed pair, the explicitly evaluated family is `1/k`-biased. The uniform
seed order is exactly the double enumeration used by `poweringMasks`. -/
theorem isSmallBias_poweringWord (n : ℕ) {k : ℕ} (hk : 0 < k) :
    let w := smallBiasDegree n k
    IsSmallBias (1 / (k : ℝ))
      ((PMF.uniformOfFintype (BitString w × BitString w)).map fun s =>
        ofList n (poweringWord (fieldTable w) n (List.ofFn s.1) (List.ofFn s.2))) := by
  let w := smallBiasDegree n k
  have hw := degree_ne_zero n k
  let e := Equiv.prodCongr (equivBits hw).toEquiv (equivBits hw).toEquiv
  have hb := isSmallBias_powering (equivBits hw) (n := n)
  have hbound : ((n - 1 : ℕ) / Fintype.card (BinaryField w) : ℝ) ≤ 1 / k := by
    rw [BinaryField.card hw]
    have hpos : (0 : ℝ) < (2 ^ smallBiasDegree n k : ℕ) := by positivity
    rw [div_le_div_iff₀ hpos (by exact_mod_cast hk)]
    have hn : n - 1 ≤ n := Nat.sub_le _ _
    have hsize := (fieldSize_bounds n k).1.le
    norm_cast
    simpa only [one_mul] using (Nat.mul_le_mul_right k hn).trans hsize
  dsimp only
  intro S hS
  have h := hb.mono hbound S hS
  rw [bias_uniformOfFintype_map] at h ⊢
  have he := Fintype.expect_equiv e
    (fun s => chi ℝ S (powering (equivBits hw) n s))
    (fun s => chi ℝ S (ofList n
      (poweringWord (fieldTable w) n (List.ofFn s.1) (List.ofFn s.2)))) (fun s => by
        rw [poweringWord_eq hw]
        simp [e])
  rwa [he] at h

instance (n k : ℕ) : NeZero (poweringMasks n k).length :=
  ⟨by rw [(poweringMasks_size n k).1]; positivity⟩

/-- The uniform distribution on the entries of the constructed mask list is `1/k`-biased.
Repeated masks are counted with their multiplicities. -/
theorem isSmallBias_poweringMasks (n : ℕ) {k : ℕ} (hk : 0 < k) :
    IsSmallBias (ι := Fin n) (1 / (k : ℝ))
      ((PMF.uniformOfFintype (Fin (poweringMasks n k).length)).map
        fun i : Fin (poweringMasks n k).length =>
        ofList n ((poweringMasks n k).getD i [])) := by
  let w := smallBiasDegree n k
  have hlen : (poweringMasks n k).length = 2 ^ w * 2 ^ w := by
    simpa only [sq] using (poweringMasks_size n k).1
  let e : Fin (poweringMasks n k).length ≃ BitString w × BitString w :=
    (finCongr hlen).trans (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (equivFin w).symm (equivFin w).symm))
  intro S hS
  have h := isSmallBias_poweringWord n hk S hS
  rw [bias_uniformOfFintype_map] at h ⊢
  have he := Fintype.expect_equiv e
    (fun i => chi ℝ S (ofList n ((poweringMasks n k).getD i [])))
    (fun s => chi ℝ S (ofList n
      (poweringWord (fieldTable w) n (List.ofFn s.1) (List.ofFn s.2)))) (fun i => by
        have hi : (i : ℕ) < 2 ^ w * 2 ^ w := hlen ▸ i.isLt
        have hrow := congrArg (fun rows : List (List Bool) => rows.getD (i : ℕ) [])
          (poweringMasks_eq_ofFn n k)
        rw [hrow]
        rw [List.getD_ofFn_of_lt _ hi []]
        rfl)
  rwa [he]

/-- For `n ≥ 1` and `0 < ε ≤ 2`, the explicit multiset `poweringMasks n ⌈1 / ε⌉₊` has
cardinality at most `16 * (n / ε) ^ 2` [ODonnell2014, §6.3, Theorem 6.30, p. 153]. -/
theorem poweringMasks_ceil_length_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    ((poweringMasks n ⌈1 / ε⌉₊).length : ℝ) ≤ 16 * (n / ε) ^ 2 := by
  set k := ⌈1 / ε⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hdeg : 2 ^ smallBiasDegree n k ≤ 2 * (n * k) := by
    have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
    rw [smallBiasDegree, max_eq_right hnk, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hlen : (poweringMasks n k).length ≤ 4 * (n * k) ^ 2 := by
    rw [(poweringMasks_size n k).1]
    calc (2 ^ smallBiasDegree n k) ^ 2 ≤ (2 * (n * k)) ^ 2 := Nat.pow_le_pow_left hdeg 2
      _ = 4 * (n * k) ^ 2 := by ring
  have hk_le : (k : ℝ) ≤ 2 / ε := by
    by_cases hε1 : ε ≤ 1
    · have h1 : (1 : ℝ) ≤ 1 / ε := one_le_one_div hε0 hε1
      have h2 : (k : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith [show (2 : ℝ) / ε = 1 / ε + 1 / ε by ring]
    · have hle1 : 1 / ε ≤ 1 := (div_le_one hε0).mpr (le_of_not_ge hε1)
      have hk1 : k ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hle1)
      have h1le : (1 : ℝ) ≤ 2 / ε := (one_le_div hε0).mpr hε2
      linarith [show (k : ℝ) ≤ 1 by exact_mod_cast hk1]
  calc ((poweringMasks n k).length : ℝ) ≤ 4 * ((n : ℝ) * (k : ℝ)) ^ 2 := by exact_mod_cast hlen
    _ ≤ 4 * ((n : ℝ) * (2 / ε)) ^ 2 := by gcongr
    _ = 16 * ((n : ℝ) / ε) ^ 2 := by ring

/-- For every `n : ℕ` and `0 < ε`, the uniform distribution on the entries of
`poweringMasks n ⌈1 / ε⌉₊` is `ε`-biased [ODonnell2014, §6.3, Theorem 6.30, p. 153]. -/
theorem isSmallBias_poweringMasks_ceil (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsSmallBias (ι := Fin n) ε
      ((PMF.uniformOfFintype (Fin (poweringMasks n ⌈1 / ε⌉₊).length)).map
        fun i : Fin (poweringMasks n ⌈1 / ε⌉₊).length =>
        ofList n ((poweringMasks n ⌈1 / ε⌉₊).getD i [])) := by
  have hk : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hinv : 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
  exact (isSmallBias_poweringMasks n hk).mono hinv

/-! ### Single-bit evaluation in `poly(ℓ, log i)` time -/

/-- Evaluate a single bit of the powering construction at binary index `i` using
square-and-multiply against a multiplication table `tab`. -/
@[expose] def poweringBit (tab : List (List (List Bool))) (x y : List Bool) (i : ℕ) : Bool :=
  listDot (listRow tab.length 0 (powerWordBinary tab x i)) y

private theorem fieldOfBits_listRow_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) (word : List Bool) :
    fieldOfBits B (listRow w 0 word) = fieldOfBits B word := by
  rw [listRow_zero, fieldOfBits_ofFn_eq_basisEquivBits_symm, fieldOfBits,
    basisEquivBits_symm_apply]
  rfl

/-- For any multiplication table of a basis `B` in which `[true]` represents `1`,
`poweringBit tab (List.ofFn x) (List.ofFn y) i` computes `⟨enc (r ^ i), enc s⟩` for every
index `i : ℕ`. -/
theorem poweringBit_eq_of_isMulTable {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    {B : Module.Basis (Fin w) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) (hone : fieldOfBits B [true] = 1)
    (x y : BitString w) (i : ℕ) :
    poweringBit tab (List.ofFn x) (List.ofFn y) i =
      basisEquivBits B ((basisEquivBits B).symm x ^ i) ⬝ᵥ y := by
  have hrow : listRow tab.length 0 (powerWordBinary tab (List.ofFn x) i) =
      List.ofFn (basisEquivBits B ((basisEquivBits B).symm x ^ i)) := by
    rw [htab.1, ← fieldBits_fieldOfBits_of_length B (length_listRow w 0 _),
      fieldOfBits_listRow_zero, fieldOfBits_powerWordBinary_of_isMulTable htab hone,
      fieldOfBits_ofFn_eq_basisEquivBits_symm]
    rfl
  rw [poweringBit, hrow, listDot_ofFn]

/-- For any monic irreducible binary modulus `l ++ [true]` of degree `ℓ = l.length`,
`poweringBit (powerMulTable (l ++ [true]))` computes `⟨enc (r ^ i), enc s⟩` in the quotient
field `𝔽_{2 ^ ℓ}` for every index `i : ℕ`. -/
theorem poweringBit_powerMulTable {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))]
    (x y : BitString l.length) (i : ℕ) :
    poweringBit (powerMulTable (l ++ [true])) (List.ofFn x) (List.ofFn y) i =
      basisEquivBits (modulusBasis l) ((basisEquivBits (modulusBasis l)).symm x ^ i) ⬝ᵥ y :=
  poweringBit_eq_of_isMulTable (isMulTable_modulusBasis l) (fieldOfBits_modulusBasis_one l) x y i

/-- For any multiplication table of a basis `B` in which `[true]` represents `1`, single-bit
evaluation agrees with the `i`-th bit of `poweringWord tab n x y` for every `i < n` and
arbitrary words `x, y`. -/
theorem poweringBit_eq_getD_poweringWord {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    {B : Module.Basis (Fin w) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) (hone : fieldOfBits B [true] = 1)
    (n : ℕ) (x y : List Bool) {i : ℕ} (hi : i < n) :
    poweringBit tab x y i = (poweringWord tab n x y).getD i false := by
  have hrow : listRow tab.length 0 (powerWordBinary tab x i) =
      listRow tab.length 0 (powerWord tab x i) := by
    rw [htab.1, ← fieldOfBits_eq_iff_of_length B (length_listRow w 0 _)
      (length_listRow w 0 _), fieldOfBits_listRow_zero, fieldOfBits_listRow_zero,
      fieldOfBits_powerWordBinary_of_isMulTable htab hone,
      fieldOfBits_powerWord_of_isMulTable htab hone]
  rw [poweringBit, poweringWord, List.getD_map_range _ false hi, hrow]

/-- Evaluating a single bit of the powering construction is polynomial time in the
multiplication table, seed words, and binary index `i`. -/
@[fun_prop]
theorem poweringBit_polyTime {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {x y : α → List Bool} {i : α → ℕ}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => poweringBit (tab a) (x a) (y a) (i a)) encIn encBool := by
  polytime [poweringBit]

/-- Evaluating a single bit of the powering construction from a supplied binary modulus `g`,
seeds `x, y`, and binary index `i` runs in deterministic polynomial time in
`(|g|, |x|, |y|, log i)` — in particular, deterministic `poly(ℓ)` time for a degree-`ℓ`
modulus, `ℓ`-bit seeds, and `i < 2 ^ ℓ` [ODonnell2014, Exercise 6.22, p. 166]. -/
theorem poweringBit_powerMulTable_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × ℕ =>
        poweringBit (powerMulTable p.1) p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBits (encProd encBits (encProd encBits encNat))) encBool := by
  polytime

end Cslib.BitString
