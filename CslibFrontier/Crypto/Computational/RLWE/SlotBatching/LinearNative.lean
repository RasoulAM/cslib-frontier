/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Packed BFV/BGV Linear Transforms

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the packed BFV/BGV
`rowSum`, `totalSum`, and `fullLinear` operations in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean` and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [SmartVercauteren2014]):

1. **Row sum (`totalSumsCtResidues_rowSum_eq`)**: `rowSum` is realized directly by
   `Cslib.Crypto.RLWE.totalSumsCtResidues` via `foldl_rowSum_eq_totalSumsCt` (no wrapper
   definition), agreeing under `1 < m → 0 < q`.
2. **Total sum (`totalSumResidues`)**: applies `totalSumsCtResidues` followed by `ctAddResidues`
   with one row-swap `automorphKeySwitchResidues` at `2 * d - 1`, agreeing with `totalSum` under
   `0 < q`.
3. **Full `2h × 2h` linear transform (`fullLinearResidues`)**: adds same-row `bsgsDiagResidues`
   and swapped-row `bsgsDiagResidues` (after `automorphKeySwitchResidues` at `2 * d - 1`),
   agreeing with `fullLinear` under `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses reusing `encCtResidues`, `encKeySwitchKeyResidues`, and `encIntPolyList`. Only ring
degree `d` uses unary `encUnary`; `q`, `b`, `ℓ`, keys, diagonals, and ciphertexts all use binary
encodings (with `m - 1`, `n₁`, and `n₂` derived from list lengths). Noise bounds, CRT slot
decoding/encoding, hoisting, and computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.totalSumResidues`: native residue-list realization of
  `totalSum`.
* `Cslib.Crypto.RLWE.SlotBatching.fullLinearResidues`: native residue-list realization of
  `fullLinear`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.totalSumsCtResidues_rowSum_eq`: agreement of
  `totalSumsCtResidues` with `rowSum` under `1 < m → 0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.totalSumResidues_eq`: agreement of `totalSumResidues` with
  `totalSum` under `0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.fullLinearResidues_zero`: zero-collapse lemma for
  `fullLinearResidues` for arbitrary `d, q, b, ℓ : ℕ` whenever `babyKeys = [] ∨ giantKeys = []`.
* `Cslib.Crypto.RLWE.SlotBatching.fullLinearResidues_len`: output component lengths equal `d` for
  arbitrary `d, q, b, ℓ : ℕ` (including `q = 0`).
* `Cslib.Crypto.RLWE.SlotBatching.fullLinearResidues_zero_ct`: zero-ciphertext preservation lemma
  for `fullLinearResidues` for arbitrary `d, q, b, ℓ, l₁, l₂ : ℕ` (including `q = 0`).
* `Cslib.Crypto.RLWE.SlotBatching.fullLinearResidues_eq`: agreement of `fullLinearResidues` with
  `fullLinear` under `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_totalSumResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_fullLinearResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses (only `d` is unary `encUnary`).

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Packed Linear Operations -/

/-- Native residue-list realization of `totalSum`: applies `totalSumsCtResidues` and adds one
row-swap `automorphKeySwitchResidues` at exponent `2 * d - 1`. -/
@[expose] def totalSumResidues (d q b ℓ : ℕ)
    (rotPow2 : List (List (List ℕ × List ℕ))) (swapKey : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let s := totalSumsCtResidues d q b ℓ rotPow2 ct
  ctAddResidues q s (automorphKeySwitchResidues d q b ℓ (2 * d - 1) swapKey s)

/-- Native residue-list realization of `fullLinear`: sums same-row `bsgsDiagResidues` and
swapped-row `bsgsDiagResidues` applied after `automorphKeySwitchResidues` at `2 * d - 1`. -/
@[expose] def fullLinearResidues (d q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let same := bsgsDiagResidues d q b ℓ babyKeys giantKeys diagSame ct
  let swapped := automorphKeySwitchResidues d q b ℓ (2 * d - 1) swapKey ct
  let cross := bsgsDiagResidues d q b ℓ babyKeys giantKeys diagCross swapped
  ctAddResidues q same cross

/-! ### 2. Exact Semantic Equivalences -/

/-- `totalSumsCtResidues` agrees directly with `rowSum` on canonical residue projections whenever
`1 < m → 0 < q` (at `m ≤ 1`, both sides return `ct` even at `q = 0`). -/
theorem totalSumsCtResidues_rowSum_eq {m q ℓ : ℕ} (b : ℕ) (hq : 1 < m → 0 < q)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    totalSumsCtResidues (2 ^ m) q b ℓ
        (kskFamilyResidues rotPow2) (ctResidues ct) =
      ctResidues (rowSum b ℓ rotPow2 ct) := by
  rw [rowSum, foldl_rowSum_eq_totalSumsCt]
  exact totalSumsCtResidues_eq b (fun h => hq (by omega)) rotPow2 ct

/-- `totalSumResidues` agrees with `totalSum` on canonical residue projections whenever `0 < q`
(for all `m, b, ℓ : ℕ`). -/
theorem totalSumResidues_eq {m q ℓ : ℕ} (b : ℕ) (hq : 0 < q)
    (rotPow2 : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    totalSumResidues (2 ^ m) q b ℓ
        (kskFamilyResidues rotPow2) (kskResidues swapKey) (ctResidues ct) =
      ctResidues (totalSum b ℓ rotPow2 swapKey ct) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [totalSumResidues, totalSum]
  dsimp only
  rw [totalSumsCtResidues_rowSum_eq b (fun _ => hq) rotPow2 ct,
    automorphKeySwitchResidues_eq b _ (odd_two_mul_two_pow_sub_one m) swapKey,
    ctAddResidues_eq]

/-- `fullLinearResidues` outputs the canonical all-zero residue pair for any `d, q, b, ℓ : ℕ`
(including `d = 0` and `q = 0`) whenever `babyKeys = [] ∨ giantKeys = []`. -/
theorem fullLinearResidues_zero {d q b ℓ : ℕ}
    {babyKeys giantKeys : List (List (List ℕ × List ℕ))}
    (h0 : babyKeys = [] ∨ giantKeys = [])
    (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) :
    fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct =
      (List.replicate d 0, List.replicate d 0) := by
  have hzero (diag : List (List (List ℤ))) (c : List ℕ × List ℕ) :
      bsgsDiagResidues d q b ℓ babyKeys giantKeys diag c =
        (List.replicate d 0, List.replicate d 0) := by
    rcases h0 with rfl | rfl
    · simp only [bsgsDiagResidues, List.length_nil, List.range_zero, List.map_nil, List.foldl_nil,
        List.map_map]
      exact Prod.ext
        (foldl_addResidues_replicate_zero d q _ fun x hx => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          simp [rotStepResidues])
        (foldl_addResidues_replicate_zero d q _ fun x hx => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          simp [rotStepResidues])
    · simp [bsgsDiagResidues]
  rw [fullLinearResidues]
  dsimp only
  rw [hzero diagSame ct, hzero diagCross, ctAddResidues, addResidues_replicate_zero]

/-- Both output polynomial lists of `fullLinearResidues` have length `d` for all `d, q, b, ℓ : ℕ`
(including `q = 0`). -/
theorem fullLinearResidues_len {d q b ℓ : ℕ}
    (babyKeys giantKeys : List (List (List ℕ × List ℕ))) (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ))) (ct : List ℕ × List ℕ) :
    (fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct).1.length = d ∧
    (fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct).2.length = d := by
  have hrot r k {p₁ p₂ : List ℕ} (h1 : p₁.length = d) (h2 : p₂.length = d) :
      (rotStepResidues d q b ℓ r k (p₁, p₂)).1.length = d ∧
      (rotStepResidues d q b ℓ r k (p₁, p₂)).2.length = d := by
    by_cases h0 : r = 0 <;> simp [rotStepResidues, h0, h1, h2, automorphKeySwitchResidues,
      keySwitchResidues, keySwitchWithResidues, negacyclicInnerResidues, subResidues, padResidues]
  have hm (n : ℕ) (f : ℕ → List ℕ × List ℕ) (g : List ℕ × List ℕ → List ℕ)
      (hg : ∀ i, (g (f i)).length = d) :
      ((((List.range n).map f).map g).foldl (addResidues q) (List.replicate d 0)).length = d :=
    length_foldl_addResidues q d _ (List.replicate d 0) (by simp) fun _ h => by
      rcases List.mem_map.mp h with ⟨_, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
      exact hg i
  have hb ds x : (bsgsDiagResidues d q b ℓ babyKeys giantKeys ds x).1.length = d ∧
      (bsgsDiagResidues d q b ℓ babyKeys giantKeys ds x).2.length = d :=
    have h i := hrot (i * babyKeys.length) (giantKeys.getD i [])
      (hm babyKeys.length _ Prod.fst fun _ => by simp [ctMulConstResidues, negacyclicMulResidues])
      (hm babyKeys.length _ Prod.snd fun _ => by simp [ctMulConstResidues, negacyclicMulResidues])
    ⟨hm giantKeys.length _ Prod.fst fun i => (h i).1,
     hm giantKeys.length _ Prod.snd fun i => (h i).2⟩
  exact ⟨by simp [fullLinearResidues, ctAddResidues, addResidues, (hb diagSame ct).1,
      (hb diagCross _).1],
    by simp [fullLinearResidues, ctAddResidues, addResidues, (hb diagSame ct).2,
      (hb diagCross _).2]⟩

private theorem automorphKeySwitchResidues_zero_ct (d q b ℓ k l₁ l₂ : ℕ)
    (ksk : List (List ℕ × List ℕ)) :
    automorphKeySwitchResidues d q b ℓ k ksk (List.replicate l₁ 0, List.replicate l₂ 0) =
      (List.replicate d 0, List.replicate d 0) := by
  have hgal (k' n : ℕ) :
      ∀ x ∈ galoisAutomorphResidues d q k' (List.replicate n 0), x = 0 :=
    galoisAutomorphResidues_zero d q k' _ fun _ hx => List.eq_of_mem_replicate hx
  have hdec (k' n : ℕ) :
      ∀ p ∈ polyDecompResidues d q b n (galoisAutomorphResidues d q k' (List.replicate l₁ 0)),
        ∀ x ∈ p, x = 0 := fun _ hp _ hx => by
    rw [polyDecompResidues_eq_replicate_zero d q b n _ (Or.inr (Or.inr (hgal k' l₁)))] at hp
    exact List.eq_of_mem_replicate (List.eq_of_mem_replicate hp ▸ hx)
  dsimp only [automorphKeySwitchResidues, keySwitchResidues, keySwitchWithResidues]
  rw [padResidues_eq_replicate_zero d q _ (hgal _ l₂),
    negacyclicInnerResidues_zero_left d q _ _ (hdec _ _),
    negacyclicInnerResidues_zero_left d q _ _ (hdec _ _), subResidues_replicate_zero]

/-- `fullLinearResidues` maps any all-zero residue pair (of arbitrary component lengths `l₁, l₂`)
to the canonical length-`d` zero pair for every modulus `q` (including `q = 0`). -/
theorem fullLinearResidues_zero_ct (d q b ℓ l₁ l₂ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ)) (diagSame diagCross : List (List (List ℤ))) :
    fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross
        (List.replicate l₁ 0, List.replicate l₂ 0) =
      (List.replicate d 0, List.replicate d 0) := by
  have hfproj (xs : List (List ℕ × List ℕ))
      (hxs : ∀ p ∈ xs, p = (List.replicate d 0, List.replicate d 0)) :
      ((xs.map Prod.fst).foldl (addResidues q) (List.replicate d 0),
       (xs.map Prod.snd).foldl (addResidues q) (List.replicate d 0)) =
        (List.replicate d 0, List.replicate d 0) :=
    Prod.ext
      (foldl_addResidues_replicate_zero d q _ fun _ hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp [hxs p hp])
      (foldl_addResidues_replicate_zero d q _ fun _ hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp [hxs p hp])
  have hrot (j n₁ n₂ : ℕ) (k : List (List ℕ × List ℕ)) :
      rotStepResidues d q b ℓ j k (List.replicate n₁ 0, List.replicate n₂ 0) =
        (if j = 0 then (List.replicate n₁ 0, List.replicate n₂ 0)
         else (List.replicate d 0, List.replicate d 0)) := by
    by_cases hj : j = 0 <;> simp [rotStepResidues, hj, automorphKeySwitchResidues_zero_ct]
  have hbsgs (diag : List (List (List ℤ))) (n₁ n₂ : ℕ) :
      bsgsDiagResidues d q b ℓ babyKeys giantKeys diag (List.replicate n₁ 0, List.replicate n₂ 0) =
        (List.replicate d 0, List.replicate d 0) :=
    hfproj _ fun _ hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      dsimp only
      rw [hfproj _ fun _ hy => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        rw [List.getD_eq_getElem?_getD (l := List.map _ _),
          List.getElem?_eq_getElem (by simpa using List.mem_range.mp hj), Option.getD_some,
          List.getElem_map, List.getElem_range, hrot]
        simp only [ctMulConstResidues]
        split_ifs <;>
          exact Prod.ext
            (negacyclicMulResidues_zero_of_or _ _ _ _
              (Or.inr fun _ hx => List.eq_of_mem_replicate hx))
            (negacyclicMulResidues_zero_of_or _ _ _ _
              (Or.inr fun _ hx => List.eq_of_mem_replicate hx))]
      simp [hrot]
  simp [fullLinearResidues, hbsgs, automorphKeySwitchResidues_zero_ct, ctAddResidues,
    addResidues_replicate_zero]

/-- `fullLinearResidues` agrees with `fullLinear` on canonical residue projections whenever
`n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (when `n₁ = 0` or `n₂ = 0`, both sides equal the zero ciphertext
residue pair even at `q = 0`). -/
theorem fullLinearResidues_eq {m q ℓ n₁ n₂ : ℕ} (b : ℕ) (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    fullLinearResidues (2 ^ m) q b ℓ
        (kskFamilyResidues babyKeys)
        (kskFamilyResidues giantKeys)
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSame i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCross i j).coeffs)
        (ctResidues ct) =
      ctResidues (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin : fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct =
        (⟨0, 0⟩ : Ciphertext (2 ^ m) q) := by
      rcases h0 with rfl | rfl <;> apply Ciphertext.ext <;> simp [fullLinear, bsgsDiag]
    rw [fullLinearResidues_zero (by rcases h0 with rfl | rfl <;> simp [kskFamilyResidues]),
      hlin, ctResidues]
    exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    let : NeZero q := ⟨(hq hn₁ hn₂).ne'⟩
    rw [fullLinearResidues, fullLinear]
    dsimp only
    rw [bsgsDiagResidues_eq b hq,
      automorphKeySwitchResidues_eq b _ (odd_two_mul_two_pow_sub_one m) swapKey,
      bsgsDiagResidues_eq b hq, ctAddResidues_eq]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `totalSumResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
`rotPow2`, `swapKey`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_totalSumResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {rotPow2 : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPow2 enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => totalSumResidues (d x) (q x) (b x) (ℓ x) (rotPow2 x) (swapKey x) (ct x))
      enc encCtResidues := by
  realize_ppt [totalSumResidues]

/-- `fullLinearResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
`babyKeys`, `giantKeys`, `swapKey`, `diagSame`, `diagCross`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_fullLinearResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSame diagCross : α → List (List (List ℤ))}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsame : ComputableInPolyTime diagSame enc (encList encIntPolyList))
    (hcross : ComputableInPolyTime diagCross enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => fullLinearResidues (d x) (q x) (b x) (ℓ x) (babyKeys x) (giantKeys x)
        (swapKey x) (diagSame x) (diagCross x) (ct x))
      enc encCtResidues := by
  realize_ppt [fullLinearResidues]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

-- Active `m = 2` (`d = 4, q = 17, b = 3, ℓ = 2, n₁ = 2, n₂ = 1`) witness pinning computed residue
-- outputs for `rowSum`, `totalSum`, and `fullLinear` with nonzero keys, signed diagonals, and ct.
private example :
    let p (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let z (a b c e : ℤ) : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let k5 : KeySwitchKey (2 ^ 2) 17 2 := ⟨![⟨p 1 2 0 3, p 4 1 2 0⟩, ⟨p 5 0 1 2, p 3 6 0 1⟩]⟩
    let k7 : KeySwitchKey (2 ^ 2) 17 2 := ⟨![⟨p 2 3 1 0, p 6 2 0 4⟩, ⟨p 1 4 2 3, p 0 5 3 2⟩]⟩
    let g0 : KeySwitchKey (2 ^ 2) 17 2 := ⟨![⟨p 3 1 4 2, p 2 5 1 6⟩, ⟨p 0 2 3 1, p 4 0 5 3⟩]⟩
    let ct : Ciphertext (2 ^ 2) 17 := ⟨p 3 5 7 11, p 2 13 1 6⟩
    let dS : Fin 1 → Fin 2 → Negacyclic ℤ (2 ^ 2) := ![![z 1 (-2) 3 0, z 2 1 (-1) 4]]
    let dC : Fin 1 → Fin 2 → Negacyclic ℤ (2 ^ 2) := ![![z (-3) 1 0 2, z 4 (-1) 2 (-3)]]
    let k5L := [([1, 2, 0, 3], [4, 1, 2, 0]), ([5, 0, 1, 2], [3, 6, 0, 1])]
    let k7L := [([2, 3, 1, 0], [6, 2, 0, 4]), ([1, 4, 2, 3], [0, 5, 3, 2])]
    let g0L := [([3, 1, 4, 2], [2, 5, 1, 6]), ([0, 2, 3, 1], [4, 0, 5, 3])]
    let dSL := [[[1, -2, 3, 0], [2, 1, -1, 4]]]
    let dCL := [[[-3, 1, 0, 2], [4, -1, 2, -3]]]
    let ctL := ([3, 5, 7, 11], [2, 13, 1, 6])
    totalSumsCtResidues 4 17 3 2 [k5L] ctL = ([9, 11, 10, 15], [13, 7, 9, 12]) ∧
    totalSumResidues 4 17 3 2 [k5L] k7L ctL = ([14, 6, 4, 11], [6, 4, 9, 0]) ∧
    fullLinearResidues 4 17 3 2 [k5L, k7L] [g0L] k7L dSL dCL ctL =
      ([9, 12, 12, 2], [7, 10, 6, 10]) ∧
    totalSumsCtResidues 4 17 3 2 [k5L] ctL = ctResidues (rowSum (m := 2) 3 2 ![k5] ct) ∧
    totalSumResidues 4 17 3 2 [k5L] k7L ctL = ctResidues (totalSum (m := 2) 3 2 ![k5] k7 ct) ∧
    fullLinearResidues 4 17 3 2 [k5L, k7L] [g0L] k7L dSL dCL ctL =
      ctResidues (fullLinear (m := 2) 3 2 2 1 ![k5, k7] ![g0] k7 dS dC ct) := by
  intro p z k5 k7 g0 ct dS dC k5L k7L g0L dSL dCL ctL
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have h := totalSumsCtResidues_rowSum_eq (m := 2) 3 (fun _ => by decide) ![k5] ct
    rw [show kskFamilyResidues ![k5] = [k5L] by decide,
      show ctResidues ct = ctL by decide] at h
    exact h
  · have h := totalSumResidues_eq (m := 2) 3 (by decide) ![k5] k7 ct
    rw [show kskFamilyResidues ![k5] = [k5L] by decide,
      show kskResidues k7 = k7L by decide, show ctResidues ct = ctL by decide] at h
    exact h
  · have h := fullLinearResidues_eq (m := 2) 3 (fun _ _ => by decide) ![k5, k7] ![g0] k7 dS dC ct
    rw [show kskFamilyResidues ![k5, k7] = [k5L, k7L] by decide,
      show kskFamilyResidues ![g0] = [g0L] by decide,
      show kskResidues k7 = k7L by decide,
      show (List.ofFn fun i => List.ofFn fun j => List.ofFn (dS i j).coeffs) = dSL by decide,
      show (List.ofFn fun i => List.ofFn fun j => List.ofFn (dC i j).coeffs) = dCL by decide,
      show ctResidues ct = ctL by decide] at h
    exact h

-- Closed `0`-binder boundaries (`m = 0, 1` at `q = 0`, `q = 1`, `n₁ = 0`, `n₂ = 0`) and concrete
-- `≠` separations for every kept `0 < q` guard.
private example :
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct1 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
    let ct2 : Ciphertext (2 ^ 2) 0 := ⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩
    let e0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let u0 : KeySwitchKey (2 ^ 0) 0 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩]⟩
    let u2 : KeySwitchKey (2 ^ 2) 0 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩]⟩
    let nD : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => Negacyclic.ofCoeffs ![-1]
    totalSumsCtResidues 1 0 0 0 [] ([1], [0]) =
      ctResidues (rowSum (m := 0) 0 0 Fin.elim0 ct0) ∧
    totalSumsCtResidues 2 0 0 0 [] ([1, 0], [0, 1]) =
      ctResidues (rowSum (m := 1) 0 0 Fin.elim0
        (⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]⟩ : Ciphertext (2 ^ 1) 0)) ∧
    totalSumResidues 1 1 0 0 [] [] ([0], [0]) = ([0], [0]) ∧
    fullLinearResidues 1 0 0 0 [] [[]] [] [] [] ([1], [0]) =
      ctResidues (fullLinear (m := 0) 0 0 0 1 Fin.elim0 ![e0] e0
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) ct0) ∧
    fullLinearResidues 1 0 0 0 [[]] [] [] [] [] ([1], [0]) =
      ctResidues (fullLinear (m := 0) 0 0 1 0 ![e0] Fin.elim0 e0 Fin.elim0 Fin.elim0 ct0) ∧
    totalSumsCtResidues 4 0 2 1 [[([1, 0, 0, 0], [0, 0, 0, 0])]] ([1, 0, 0, 0], [0, 0, 0, 0]) ≠
      ctResidues (rowSum (m := 2) 2 1 ![u2] ct2) ∧
    totalSumResidues 1 0 2 1 [] [([1], [0])] ([1], [0]) ≠
      ctResidues (totalSum (m := 0) 2 1 Fin.elim0 u0 ct0) ∧
    fullLinearResidues 1 0 2 0 [[]] [[]] [] [[[-1]]] [[[0]]] ([0], [1]) ≠
      ctResidues (fullLinear (m := 0) 2 0 1 1 ![e0] ![e0] e0 nD (fun _ _ => 0) ct1) := by
  intro ct0 ct1 ct2 e0 u0 u2 nD
  refine ⟨totalSumsCtResidues_rowSum_eq (m := 0) 0 (by simp) Fin.elim0 ct0,
    by
      have h := totalSumsCtResidues_rowSum_eq (m := 1) (q := 0) (ℓ := 0) 0 (by simp) Fin.elim0
        (⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]⟩ : Ciphertext (2 ^ 1) 0)
      simpa [kskFamilyResidues, ctResidues, polyResidues] using h,
    by decide,
    fullLinearResidues_eq 0 (fun h => absurd rfl h) Fin.elim0 ![e0] e0 (fun _ => Fin.elim0)
      (fun _ => Fin.elim0) ct0,
    fullLinearResidues_eq 0 (fun _ h => absurd rfl h) ![e0] Fin.elim0 e0 Fin.elim0 Fin.elim0 ct0,
    ?_, ?_, ?_⟩
  · intro h
    have hm := congrArg Prod.fst h
    have hl : (totalSumsCtResidues 4 0 2 1 [[([1, 0, 0, 0], [0, 0, 0, 0])]]
        ([1, 0, 0, 0], [0, 0, 0, 0])).1 = [1, 0, 0, 0] := rfl
    have hr : (ctResidues (rowSum (m := 2) 2 1 ![u2] ct2)).1 = [0, 0, 0, 0] := by
      simp only [Nat.reducePow]
      decide
    rw [hl, hr] at hm
    exact absurd hm (by decide)
  · intro h
    have hm := congrArg Prod.fst h
    have hl : (totalSumResidues 1 0 2 1 [] [([1], [0])] ([1], [0])).1 = [1] := by decide
    have hr : (ctResidues (totalSum (m := 0) 2 1 Fin.elim0 u0 ct0)).1 = [0] := by
      simp only [Nat.pow_zero]
      decide
    rw [hl, hr] at hm
    exact absurd hm (by decide)
  · intro h
    have hb := congrArg Prod.snd h
    have hl : (fullLinearResidues 1 0 2 0 [[]] [[]] [] [[[-1]]] [[[0]]] ([0], [1])).2 = [0] := by
      decide
    have hr : (ctResidues (fullLinear (m := 0) 2 0 1 1 ![e0] ![e0] e0 nD (fun _ _ => 0) ct1)).2 =
        [1] := by
      simp only [Nat.pow_zero]
      decide
    rw [hl, hr] at hb
    exact absurd hb (by decide)

end Cslib.Crypto.RLWE.SlotBatching
