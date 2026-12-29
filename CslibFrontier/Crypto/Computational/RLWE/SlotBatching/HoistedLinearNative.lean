/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.HybridNative
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.HoistedLinear

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Foundations.Data.Fin.FoldSum
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Hoisted and Double-Hoisted Hybrid BSGS

Full-input native residue-list realizations, exact semantic equivalence theorems, and uniform
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the four computable
homomorphic evaluation routines in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/HoistedLinear.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/HybridNative.lean`:

1. **Single-hoisted BSGS (`hoistedBsgsDiagResidues`)**: decomposes `ct.1` once via
   `polyDecompResidues d q b (min ℓCap ℓ) ct.1` (capping at `ℓCap := (invBabyKeys.getD 1 []).length`
   so `ℓ` stays binary), evaluates each nonzero baby step via `keySwitchWithResidues` and
   `galoisAutomorphResidues` at `powMod (2 * d) 5 j`, sums inner terms via `foldl (addResidues q)`,
   and applies giant-step `rotStepResidues`. Agrees with `hoistedBsgsDiag` under
   `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`.
2. **Hybrid rotation step (`hybridRotStepResidues`)**: returns `ct` unchanged when `g = 0` and
   otherwise applies `galoisAutomorphResidues` at `powMod (2 * d) 5 g` followed by
   `hybridKeySwitchResidues`. Agrees with `hybridRotStep` under `g ≠ 0 → 0 < Q` and
   `g ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P`.
3. **Deferred baby-step `ModDown` (`doubleHoistedBabyModDownResidues`)**: returns zero residue
   lists when `babyExt.length ≤ 1 ∨ P = 0`, and otherwise sums `j ≠ 0` terms modulo `Q * P` via
   `ctMulConstResidues` before applying `modDownPolyResidues d t P Q`. Agrees with
   `doubleHoistedBabyModDown` under `1 < n₁ → P ≠ 0 → 0 < Q` and
   `1 < n₁ → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P`.
4. **Double-hoisted hybrid BSGS (`doubleHoistedHybridBsgsDiagResidues`)**: hoists both the single
   `polyDecompResidues` call and the deferred `ModDown` over `Q * P` (short-circuiting the
   extended baby-step list to `[]` when `P = 0 ∨ ℓ = 0 ∨ b = 0`), reusing
   `doubleHoistedBabyModDownResidues` and `hybridRotStepResidues`. Agrees with
   `doubleHoistedHybridBsgsDiag` under `n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q` and
   `n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t →
   Nat.Coprime t P`.

## Scope

All operations reuse `encCtResidues`, `encKeySwitchKeyResidues`, and `polyResidues_zero` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` together with
`foldl_addResidues_eq`, `intResidues_castPoly`, `foldl_addResidues_ctOfFn`, and
`computableInPolyTime_foldl_addResidues` from
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`. Only the ring degree `d` uses unary
`encUnary`; all moduli `q, Q, P`, plaintext modulus `t`, gadget parameters `b, ℓ`, rotation shift
`g`, keys, diagonals, and residues use binary `encNat` / `encIntBin`. Step counts `n₁` and `n₂` are
derived from the explicit key-list lengths, and missing `diagPts` entries default to zero. Noise
bounds, CRT slot batching, RNS `ModUp`, and security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.encIntPolyList`: binary encoding for a list of signed integer
  polynomial coefficient lists (`encList (encList encIntBin)`).
* `Cslib.Crypto.RLWE.SlotBatching.hoistedBsgsDiagResidues`: native single-hoisted BSGS linear
  transform realizing `hoistedBsgsDiag`.
* `Cslib.Crypto.RLWE.SlotBatching.hybridRotStepResidues`: native hybrid automorphism rotation step
  realizing `hybridRotStep`.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedBabyModDownResidues`: native deferred baby-step
  `ModDown` realizing `doubleHoistedBabyModDown`.
* `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedHybridBsgsDiagResidues`: native double-hoisted
  hybrid BSGS linear transform realizing `doubleHoistedHybridBsgsDiag`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.hoistedBsgsDiagResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.hybridRotStepResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedBabyModDownResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.doubleHoistedHybridBsgsDiagResidues_eq`: exact semantic
  equivalence theorems on canonical residue projections.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_hoistedBsgsDiagResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_hybridRotStepResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_doubleHoistedBabyModDownResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_doubleHoistedHybridBsgsDiagResidues`:
  uniform `@[fun_prop]` polynomial-time Turing machine certificates (only `d` is unary `encUnary`).

## References

Background references only.

* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping for
  Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], Advances in Cryptology – EUROCRYPT 2021,
  Part I, Lecture Notes in Computer Science, vol. 12696, pp. 587–617, Springer, 2021.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in
  Computer Science, vol. 7237, pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, Lecture Notes in
  Computer Science, vol. 7417, pp. 850–867, Springer, 2012.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], Advances in Cryptology – CRYPTO 2018, Part I, Lecture Notes in
  Computer Science, vol. 10991, pp. 93–120, Springer, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Hoisted and Double-Hoisted Hybrid BSGS Operations -/

/-- Binary encoding for a list of signed integer polynomial coefficient lists. -/
abbrev encIntPolyList : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Native residue-list realization of `hoistedBsgsDiag`: decomposes `ct.1` once (capping digit
count at `(invBabyKeys.getD 1 []).length` so `ℓ` stays binary), applies nonzero baby-step key
switches and automorphisms, sums diagonal products per giant step, and finishes with
`rotStepResidues`. -/
@[expose] def hoistedBsgsDiagResidues (d q b ℓ : ℕ)
    (invBabyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (diagPts : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n₁ := invBabyKeys.length
  let n₂ := giantKeys.length
  let zero := List.replicate d 0
  if n₂ = 0 ∨ n₁ = 0 then (zero, zero)
  else
    let ℓCap := (invBabyKeys.getD 1 []).length
    let digits := polyDecompResidues d q b (min ℓCap ℓ) ct.1
    let baby := (List.range n₁).map fun j =>
      if j = 0 then ct
      else
        let g := if d = 0 then 0 else powMod (2 * d) 5 j
        let sw := keySwitchWithResidues d q digits (invBabyKeys.getD j []) ct
        (galoisAutomorphResidues d q g sw.1, galoisAutomorphResidues d q g sw.2)
    let giants := (List.range n₂).map fun i =>
      let row := diagPts.getD i []
      let terms := (List.range n₁).map fun j =>
        let c_ij := (row.getD j []).map fun c => (c % (q : ℤ)).toNat
        ctMulConstResidues d q c_ij (baby.getD j ([], []))
      let inner := ((terms.map Prod.fst).foldl (addResidues q) zero,
        (terms.map Prod.snd).foldl (addResidues q) zero)
      rotStepResidues d q b ℓ (i * n₁) (giantKeys.getD i []) inner
    ((giants.map Prod.fst).foldl (addResidues q) zero,
      (giants.map Prod.snd).foldl (addResidues q) zero)

/-- Native residue-list realization of `hybridRotStep`: returns `ct` unchanged when `g = 0` and
otherwise applies `galoisAutomorphResidues` at `powMod (2 * d) 5 g` (or `0` when `d = 0`) followed
by `hybridKeySwitchResidues`. -/
@[expose] def hybridRotStepResidues (d t b ℓ P Q g : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if g = 0 then ct
  else
    let exp := if d = 0 then 0 else powMod (2 * d) 5 g
    let rot := (galoisAutomorphResidues d Q exp ct.1, galoisAutomorphResidues d Q exp ct.2)
    hybridKeySwitchResidues d t b ℓ P Q ksk rot

/-- Native residue-list realization of `doubleHoistedBabyModDown`: returns zero residue lists when
`babyExt.length ≤ 1 ∨ P = 0`, and otherwise sums the `j ≠ 0` diagonal products modulo `Q * P`
before lowering both components with `modDownPolyResidues d t P Q`. -/
@[expose] def doubleHoistedBabyModDownResidues (d t P Q : ℕ)
    (babyExt : List (List ℕ × List ℕ)) (di : List (List ℤ)) : List ℕ × List ℕ :=
  let n₁ := babyExt.length
  let zero := List.replicate d 0
  if n₁ ≤ 1 ∨ P = 0 then (zero, zero)
  else
    let qp := Q * P
    let terms := (List.range n₁).map fun j =>
      if j = 0 then (zero, zero)
      else
        let c := (di.getD j []).map fun x => (x % (qp : ℤ)).toNat
        ctMulConstResidues d qp c (babyExt.getD j ([], []))
    let acc := ((terms.map Prod.fst).foldl (addResidues qp) zero,
      (terms.map Prod.snd).foldl (addResidues qp) zero)
    (modDownPolyResidues d t P Q acc.1, modDownPolyResidues d t P Q acc.2)

/-- Native residue-list realization of `doubleHoistedHybridBsgsDiag`: hoists a single
`polyDecompResidues` of `ct.1` and deferred `doubleHoistedBabyModDownResidues` over `Q * P`
(short-circuiting the extended baby list to `[]` when `P = 0 ∨ ℓ = 0 ∨ b = 0`), finishing each
giant step with `hybridRotStepResidues`. -/
@[expose] def doubleHoistedHybridBsgsDiagResidues (d t b ℓ P Q : ℕ)
    (invBabyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (diagPts : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n₁ := invBabyKeys.length
  let n₂ := giantKeys.length
  let zero := List.replicate d 0
  if n₂ = 0 ∨ n₁ = 0 then (zero, zero)
  else
    let ℓCap := (invBabyKeys.getD 1 []).length
    let digits := polyDecompResidues d Q b (min ℓCap ℓ) ct.1
    let qp := Q * P
    let babyExt :=
      if P = 0 ∨ ℓ = 0 ∨ b = 0 then []
      else (List.range n₁).map fun j =>
        if j = 0 then (zero, zero)
        else
          let g := if d = 0 then 0 else powMod (2 * d) 5 j
          let sw := keySwitchWithResidues d qp digits (invBabyKeys.getD j []) (zero, zero)
          (galoisAutomorphResidues d qp g sw.1, galoisAutomorphResidues d qp g sw.2)
    let bodyRot := (List.range n₁).map fun j =>
      if j = 0 then ct.2
      else galoisAutomorphResidues d Q (if d = 0 then 0 else powMod (2 * d) 5 j) ct.2
    let giants := (List.range n₂).map fun i =>
      let row := diagPts.getD i []
      let md := doubleHoistedBabyModDownResidues d t P Q babyExt row
      let bodyTerms := (List.range n₁).map fun j =>
        let c := (row.getD j []).map fun x => (x % (Q : ℤ)).toNat
        negacyclicMulResidues d Q c (bodyRot.getD j [])
      let innerBody := bodyTerms.foldl (addResidues Q) zero
      let c0 := (row.getD 0 []).map fun x => (x % (Q : ℤ)).toNat
      let mask0 := negacyclicMulResidues d Q c0 ct.1
      let inner := ctAddResidues Q (mask0, innerBody) md
      hybridRotStepResidues d t b ℓ P Q (i * n₁) (giantKeys.getD i []) inner
    ((giants.map Prod.fst).foldl (addResidues Q) zero,
      (giants.map Prod.snd).foldl (addResidues Q) zero)

/-! ### 2. Exact Semantic Equivalences -/

private theorem getD_ofFn_eq {α : Type} {n : ℕ} (f : Fin n → α) (dflt : α) (j : ℕ) (hj : j < n) :
    (List.ofFn f).getD j dflt = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]

private theorem polyDecompResidues_cast_eq {d Q P b ℓ : ℕ} [NeZero Q] (hP : P ≠ 0)
    (a : Negacyclic (ZMod Q) d) :
    polyDecompResidues d Q b ℓ (polyResidues a.coeffs) =
      polyVecResidues fun j => (castPoly (q := Q * P) (polyDecomp b ℓ a j)).coeffs := by
  rw [polyDecompResidues_eq]
  refine List.ext_getElem (by simp [polyVecResidues]) fun j _ _ =>
    List.ext_getElem (by simp [polyVecResidues, polyResidues]) fun i hi _ => ?_
  have hlt := ((Nat.mod_le _ (2 ^ b)).trans (Nat.div_le_self _ (2 ^ (j * b)))).trans_lt
    (ZMod.val_lt (a.coeffs ⟨i, by simpa [polyVecResidues, polyResidues] using hi⟩))
  simp only [polyVecResidues, polyResidues, List.getElem_ofFn, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_polyDecomp, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt
      hlt, Nat.mod_eq_of_lt (hlt.trans_le (Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero hP)))]

private theorem hoisted_baby_eq {m q_ext ℓ n₁ : ℕ} [NeZero q_ext]
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q_ext ℓ)
    (u : Fin ℓ → Negacyclic ℤ (2 ^ m)) (digits : List (List ℕ))
    (hdig : 1 < n₁ → digits = polyVecResidues fun k => (castPoly (q := q_ext) (u k)).coeffs)
    (tgt : Ciphertext (2 ^ m) q_ext) :
    let ibkL := List.ofFn fun j => kskResidues (invBabyKeys j)
    let babyFn (j : Fin n₁) : Ciphertext (2 ^ m) q_ext :=
      if j.val = 0 then tgt
      else materializeCiphertext ((keySwitchWith (invBabyKeys j)
        (Vector.ofFn fun k => materializePoly (u k)).get tgt).mapAut
        (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val))
    ((List.range n₁).map fun j =>
      if j = 0 then ctResidues tgt
      else
        let g := if 2 ^ m = 0 then 0 else powMod (2 * 2 ^ m) 5 j
        let sw := keySwitchWithResidues (2 ^ m) q_ext digits (ibkL.getD j []) (ctResidues tgt)
        (galoisAutomorphResidues (2 ^ m) q_ext g sw.1,
         galoisAutomorphResidues (2 ^ m) q_ext g sw.2)) =
      List.ofFn fun j => ctResidues (babyFn j) := by
  intro ibkL babyFn
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjn : j < n₁ := by simpa using hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, babyFn]
  by_cases hj0 : j = 0
  · simp [hj0]
  · have hpow : powMod (2 * 2 ^ m) 5 j = Nat.powMod 5 j (2 * 2 ^ m) := by
      rw [powMod_of_ne_zero (by positivity), Nat.powMod_def]
    have hsw : keySwitchWithResidues (2 ^ m) q_ext digits (ibkL.getD j []) (ctResidues tgt) =
        ctResidues (keySwitchWith (invBabyKeys ⟨j, hjn⟩) u tgt) := by
      rw [hdig (by omega), show ibkL.getD j [] = kskResidues (invBabyKeys ⟨j, hjn⟩) from
        getD_ofFn_eq (fun r => kskResidues (invBabyKeys r)) [] j hjn]
      exact keySwitchWithResidues_eq _ _ _
    rw [ite_eq_right hj0, ite_eq_right (Nat.two_pow_pos m).ne', hpow, hsw]
    simp only [hj0, ↓reduceIte, materializeCiphertext_eq, ctResidues,
      galoisAutomorphResidues_polyResidues _ (odd_powMod_five m j), Ciphertext.mapAut,
      show (Vector.ofFn fun k => materializePoly (u k)).get = u from
        funext fun k => by rw [Vector.get_ofFn, materializePoly_eq]]

/-- `hoistedBsgsDiagResidues` agrees with `hoistedBsgsDiag` on canonical residue projections under
`n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (holding unconditionally when `n₁ = 0` or `n₂ = 0`, including
`q = 0`). -/
theorem hoistedBsgsDiagResidues_eq {m q ℓ n₁ n₂ : ℕ} (b : ℕ) (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    hoistedBsgsDiagResidues (2 ^ m) q b ℓ
        (List.ofFn fun j => kskResidues (invBabyKeys j))
        (List.ofFn fun i => kskResidues (giantKeys i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) =
      ctResidues (hoistedBsgsDiag b ℓ n₁ n₂ invBabyKeys giantKeys diagPt ct) := by
  by_cases h0 : n₂ = 0 ∨ n₁ = 0
  · rcases h0 with rfl | rfl <;>
      simp [hoistedBsgsDiagResidues, hoistedBsgsDiag, ctResidues, ← polyResidues_zero (q := q)]
  obtain ⟨hn2, hn1⟩ := not_or.mp h0
  have : NeZero q := ⟨(hq hn1 hn2).ne'⟩
  let ibkL := List.ofFn fun j => kskResidues (invBabyKeys j)
  let gkL := List.ofFn fun i => kskResidues (giantKeys i)
  let dpL := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs
  let babyFn (j : Fin n₁) : Ciphertext (2 ^ m) q :=
    if j.val = 0 then ct
    else materializeCiphertext ((keySwitchWith (invBabyKeys j)
      (Vector.ofFn fun k => materializePoly (polyDecomp b ℓ ct.mask k)).get ct).mapAut
      (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val))
  have hbaby := hoisted_baby_eq invBabyKeys (polyDecomp b ℓ ct.mask)
    (polyDecompResidues (2 ^ m) q b (min (ibkL.getD 1 []).length ℓ) (ctResidues ct).1)
    (fun h1lt => by
      have hcap : (ibkL.getD 1 []).length = ℓ := by
        rw [show ibkL.getD 1 [] = kskResidues (invBabyKeys ⟨1, h1lt⟩) from
          getD_ofFn_eq (fun r => kskResidues (invBabyKeys r)) [] 1 h1lt]
        simp [kskResidues]
      rw [hcap, Nat.min_self, ctResidues, polyDecompResidues_eq]) ct
  have hgiants : ((List.range n₂).map fun i =>
      let row := dpL.getD i []
      let terms := (List.range n₁).map fun j =>
        ctMulConstResidues (2 ^ m) q ((row.getD j []).map fun c => (c % (q : ℤ)).toNat)
          ((List.ofFn fun j => ctResidues (babyFn j)).getD j ([], []))
      rotStepResidues (2 ^ m) q b ℓ (i * n₁) (gkL.getD i [])
        ((terms.map Prod.fst).foldl (addResidues q) (List.replicate (2 ^ m) 0),
         (terms.map Prod.snd).foldl (addResidues q) (List.replicate (2 ^ m) 0))) =
      List.ofFn fun i => ctResidues (rotStep b ℓ (i.val * n₁) (giantKeys i)
        (Fin.foldl n₁ (fun e j => materializeCiphertext (e +
          ((Vector.ofFn babyFn).get j).mulConst (castPoly (diagPt i j)))) 0)) :=
    List.ext_getElem (by simp) fun i hi _ => by
      have hin : i < n₂ := by simpa using hi
      have hterms : ((List.range n₁).map fun j =>
          ctMulConstResidues (2 ^ m) q
            (((dpL.getD i []).getD j []).map fun c => (c % (q : ℤ)).toNat)
            ((List.ofFn fun j => ctResidues (babyFn j)).getD j ([], []))) =
          List.ofFn fun j => ctResidues ((babyFn j).mulConst (castPoly (diagPt ⟨i, hin⟩ j))) :=
        List.ext_getElem (by simp) fun j hj _ => by
          have hjn : j < n₁ := by simpa using hj
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, dpL,
            getD_ofFn_eq _ [] i hin, getD_ofFn_eq _ [] j hjn, getD_ofFn_eq _ ([], []) j hjn]
          rw [intResidues_castPoly (fun _ => hq hn1 hn2), ctMulConstResidues_eq]
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hterms,
        foldl_addResidues_ctOfFn (fun _ _ => hq hn1 hn2), gkL, getD_ofFn_eq _ [] i hin,
        foldl_materializeCt_add, Vector.get_ofFn]
      exact rotStepResidues_eq b (i * n₁) (fun _ => hq hn1 hn2) (giantKeys ⟨i, hin⟩) _
  rw [hoistedBsgsDiagResidues]
  dsimp only
  simp only [List.length_ofFn, hn2, hn1, or_self, ↓reduceIte]
  rw [hbaby, hgiants, foldl_addResidues_ctOfFn (fun _ _ => hq hn1 hn2), hoistedBsgsDiag,
    ite_eq_right (by omega : ¬ (n₂ = 0 ∨ n₁ = 0))]
  exact congrArg ctResidues (by rw [foldl_materializeCt_add])

/-- `hybridRotStepResidues` agrees with `hybridRotStep` on canonical residue projections under
`g ≠ 0 → 0 < Q` and `g ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P`. -/
theorem hybridRotStepResidues_eq {m Q t b ℓ P g : ℕ}
    (hQ : g ≠ 0 → 0 < Q)
    (hcop_t : g ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P)
    (ksk : KeySwitchKey (2 ^ m) (Q * P) ℓ) (ct : Ciphertext (2 ^ m) Q) :
    hybridRotStepResidues (2 ^ m) t b ℓ P Q g (kskResidues ksk) (ctResidues ct) =
      ctResidues (hybridRotStep t b ℓ P g ksk ct) := by
  by_cases hg : g = 0
  · subst hg
    simp [hybridRotStepResidues, hybridRotStep]
  · have : NeZero Q := ⟨(hQ hg).ne'⟩
    have hpow : powMod (2 * 2 ^ m) 5 g = Nat.powMod 5 g (2 * 2 ^ m) := by
      rw [powMod_of_ne_zero (by positivity), Nat.powMod_def]
    simp only [hybridRotStepResidues, hybridRotStep, hg, (Nat.two_pow_pos m).ne', ↓reduceIte,
      hpow, materializeCiphertext_eq, ctResidues,
      galoisAutomorphResidues_polyResidues _ (odd_powMod_five m g), Ciphertext.mapAut]
    exact hybridKeySwitchResidues_eq
      (fun _ hQ1 hP hℓ hb hnd => hcop_t hg hQ1 hP hℓ hb hnd) ksk (ct.mapAut _ (odd_powMod_five m g))

private theorem doubleHoistedBabyModDown_eq_zero {m Q t P n₁ : ℕ}
    (babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁)
    (di : Fin n₁ → Negacyclic ℤ (2 ^ m))
    (h : P = 0 ∨ ∀ j : Fin n₁, j.val ≠ 0 → babyExt.get j = 0) :
    doubleHoistedBabyModDown t P n₁ babyExt di = 0 := by
  by_cases h1 : n₁ ≤ 1
  · simp [doubleHoistedBabyModDown, h1]
  rw [doubleHoistedBabyModDown, ite_eq_right h1]
  let z0 : Negacyclic ℤ (2 ^ m) := ⟨fun _ => 0⟩
  have hz : (⟨castPoly z0, castPoly z0⟩ : Ciphertext (2 ^ m) Q) = 0 :=
    Ciphertext.ext (Negacyclic.ext (funext fun _ => Int.cast_zero))
      (Negacyclic.ext (funext fun _ => Int.cast_zero))
  rcases h with rfl | hb
  · simpa only [modDownPoly, bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta,
      Nat.cast_zero, Int.ediv_zero, mul_zero, add_zero, materializePoly_eq] using hz
  · have hfold : Fin.foldl n₁ (fun e j => if j.val = 0 then e
        else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0 = 0 := by
      rw [show Fin.foldl n₁ (fun e j => if j.val = 0 then e
            else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0 =
          Fin.foldl n₁ (fun e _ => materializeCiphertext (e + 0)) 0 from
        congrArg (Fin.foldl n₁ · 0) (funext fun e => funext fun j => by
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceIte, materializeCiphertext_eq]
            exact Ciphertext.ext (add_zero _).symm (add_zero _).symm
          · simp only [hj, hb j hj, ↓reduceIte, Ciphertext.mulConst, Ciphertext.mask_zero,
              Ciphertext.body_zero, mul_zero, materializeCiphertext_eq]
            rfl),
        foldl_materializeCt_add]
      simp [Ciphertext.ext_iff]
    rw [hfold]
    simpa only [materializePoly_eq, modDownPoly, bgvRNSModDownPolyInt, bgvRNSModDownInt,
      bgvRNSModDownDelta, Ciphertext.mask_zero, Ciphertext.body_zero, Negacyclic.coeffs_zero,
      coeffs_centerLiftPoly, Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero, neg_zero,
      zero_mul, mul_zero, add_zero, Int.zero_ediv] using hz

/-- `doubleHoistedBabyModDownResidues` agrees with `doubleHoistedBabyModDown` on canonical residue
projections under `1 < n₁ → P ≠ 0 → 0 < Q` and
`1 < n₁ → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P`. -/
theorem doubleHoistedBabyModDownResidues_eq {m Q t P n₁ : ℕ}
    (hQ : 1 < n₁ → P ≠ 0 → 0 < Q)
    (hcop_t : 1 < n₁ → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P)
    (babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁)
    (di : Fin n₁ → Negacyclic ℤ (2 ^ m)) :
    doubleHoistedBabyModDownResidues (2 ^ m) t P Q
        (List.ofFn fun j => ctResidues (babyExt.get j))
        (List.ofFn fun j => List.ofFn (di j).coeffs) =
      ctResidues (doubleHoistedBabyModDown t P n₁ babyExt di) := by
  by_cases hn1 : n₁ ≤ 1
  · simp [doubleHoistedBabyModDownResidues, doubleHoistedBabyModDown, hn1, ctResidues,
      ← polyResidues_zero (q := Q)]
  by_cases hP : P = 0
  · simp [doubleHoistedBabyModDownResidues, doubleHoistedBabyModDown_eq_zero _ _ (Or.inl hP), hP,
      ctResidues, ← polyResidues_zero (q := Q)]
  have hgt : 1 < n₁ := by omega
  have : NeZero Q := ⟨(hQ hgt hP).ne'⟩
  have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hP⟩
  let f (j : Fin n₁) : Ciphertext (2 ^ m) (Q * P) :=
    if j.val = 0 then 0 else (babyExt.get j).mulConst (castPoly (di j))
  have hterms : ((List.range n₁).map fun j =>
      if j = 0 then (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
      else ctMulConstResidues (2 ^ m) (Q * P)
        (((List.ofFn fun j => List.ofFn (di j).coeffs).getD j []).map fun x =>
          (x % ((Q * P : ℕ) : ℤ)).toNat)
        ((List.ofFn fun j => ctResidues (babyExt.get j)).getD j ([], []))) =
      List.ofFn fun j => ctResidues (f j) :=
    List.ext_getElem (by simp) fun j hj _ => by
      have hjn : j < n₁ := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, f]
      by_cases hj0 : j = 0
      · simp [hj0, ctResidues, ← polyResidues_zero (q := Q * P)]
      · simp only [hj0, ↓reduceIte, getD_ofFn_eq _ [] j hjn, getD_ofFn_eq _ ([], []) j hjn]
        rw [intResidues_castPoly (fun _ => Nat.mul_pos (hQ hgt hP) (Nat.pos_of_ne_zero hP)),
          ctMulConstResidues_eq]
  have hfold : Fin.foldl n₁ (fun e j => if j.val = 0 then e
      else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0 =
      ⟨∑ j : Fin n₁, (f j).mask, ∑ j : Fin n₁, (f j).body⟩ := by
    rw [show Fin.foldl n₁ (fun e j => if j.val = 0 then e
          else materializeCiphertext (e + (babyExt.get j).mulConst (castPoly (di j)))) 0 =
        Fin.foldl n₁ (fun e j => materializeCiphertext (e + f j)) 0 from
      congrArg (Fin.foldl n₁ · 0) (funext fun e => funext fun j => by
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceIte, f, materializeCiphertext_eq]
          exact Ciphertext.ext (add_zero _).symm (add_zero _).symm
        · simp [hj, f, materializeCiphertext_eq]),
      foldl_materializeCt_add]
  have hacc := foldl_addResidues_ctOfFn
    (fun _ _ => Nat.mul_pos (hQ hgt hP) (Nat.pos_of_ne_zero hP)) f
  simp only [doubleHoistedBabyModDownResidues, List.length_ofFn, hn1, hP, or_self, ↓reduceIte,
    doubleHoistedBabyModDown, hfold, materializePoly_eq]
  rw [hterms, show ((List.ofFn fun j => ctResidues (f j)).map Prod.fst).foldl (addResidues (Q * P))
        (List.replicate (2 ^ m) 0) = polyResidues (∑ j : Fin n₁, (f j).mask).coeffs from
        congrArg Prod.fst hacc,
      show ((List.ofFn fun j => ctResidues (f j)).map Prod.snd).foldl (addResidues (Q * P))
        (List.replicate (2 ^ m) 0) = polyResidues (∑ j : Fin n₁, (f j).body).coeffs from
        congrArg Prod.snd hacc]
  exact Prod.ext
    (modDownPolyResidues_eq (fun _ hQ1 hP' ht => hcop_t hgt hQ1 hP' ht) _)
    (modDownPolyResidues_eq (fun _ hQ1 hP' ht => hcop_t hgt hQ1 hP' ht) _)

private theorem doubleHoisted_giant_eq {m Q t b ℓ P n₁ n₂ : ℕ} [NeZero Q]
    (hQ : 0 < Q) (hn1p : 0 < n₁)
    (hcop_t : (1 < n₁ ∨ 1 < n₂) → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 →
      ¬ Q * P ∣ t → Nat.Coprime t P)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (babyExt : Vector (Ciphertext (2 ^ m) (Q * P)) n₁) (babyExtL : List (List ℕ × List ℕ))
    (bodyRotFn : Fin n₁ → Negacyclic (ZMod Q) (2 ^ m))
    (ct : Ciphertext (2 ^ m) Q) (i : ℕ) (hin : i < n₂)
    (hmd : doubleHoistedBabyModDownResidues (2 ^ m) t P Q babyExtL
        ((List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs).getD i []) =
      ctResidues (doubleHoistedBabyModDown t P n₁ babyExt (diagPt ⟨i, hin⟩))) :
    let dpL := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs
    let gkL := List.ofFn fun i => kskResidues (giantKeys i)
    let row := dpL.getD i []
    let bodyTerms := (List.range n₁).map fun j =>
      negacyclicMulResidues (2 ^ m) Q ((row.getD j []).map fun x => (x % (Q : ℤ)).toNat)
        ((List.ofFn fun j => polyResidues (bodyRotFn j).coeffs).getD j [])
    let innerBody := bodyTerms.foldl (addResidues Q) (List.replicate (2 ^ m) 0)
    let mask0 := negacyclicMulResidues (2 ^ m) Q
      ((row.getD 0 []).map fun x => (x % (Q : ℤ)).toNat) (ctResidues ct).1
    hybridRotStepResidues (2 ^ m) t b ℓ P Q (i * n₁) (gkL.getD i [])
      (ctAddResidues Q (mask0, innerBody)
        (doubleHoistedBabyModDownResidues (2 ^ m) t P Q babyExtL row)) =
    ctResidues (hybridRotStep t b ℓ P (i * n₁) (giantKeys ⟨i, hin⟩)
      (materializeCiphertext
        ⟨castPoly (diagPt ⟨i, hin⟩ ⟨0, hn1p⟩) * ct.mask +
            (doubleHoistedBabyModDown t P n₁ babyExt (diagPt ⟨i, hin⟩)).mask,
         Fin.foldl n₁ (fun br j => materializePoly (br + castPoly (diagPt ⟨i, hin⟩ j) *
            (Vector.ofFn bodyRotFn).get j)) 0 +
            (doubleHoistedBabyModDown t P n₁ babyExt (diagPt ⟨i, hin⟩)).body⟩)) := by
  intro dpL gkL row bodyTerms innerBody mask0
  have hmul (j : ℕ) (hjn : j < n₁) (p : Negacyclic (ZMod Q) (2 ^ m)) : negacyclicMulResidues
      (2 ^ m) Q ((row.getD j []).map fun x => (x % (Q : ℤ)).toNat) (polyResidues p.coeffs) =
      polyResidues (castPoly (diagPt ⟨i, hin⟩ ⟨j, hjn⟩) * p).coeffs := by
    simpa only [row, dpL, getD_ofFn_eq _ [] i hin, getD_ofFn_eq _ [] j hjn, polyResidues,
      intResidues_castPoly (fun _ => hQ), Negacyclic.coeffs_mul] using negacyclicMulResidues_ofFn hQ
      _ _
  have hinb : innerBody = polyResidues (∑ j, castPoly (diagPt ⟨i, hin⟩ j) * bodyRotFn j).coeffs :=
    by rw [show innerBody = bodyTerms.foldl (addResidues Q) (List.replicate (2 ^ m) 0) from rfl,
      show bodyTerms = (List.ofFn fun j => castPoly (diagPt ⟨i, hin⟩ j) * bodyRotFn j).map
        fun p => polyResidues p.coeffs from List.ext_getElem (by simp [bodyTerms]) fun j hj _ => by
        have hjn : j < n₁ := by simpa [bodyTerms] using hj
        simpa only [bodyTerms, List.getElem_map, List.getElem_range, List.getElem_ofFn,
          getD_ofFn_eq _ [] j hjn] using hmul j hjn (bodyRotFn ⟨j, hjn⟩),
      ← polyResidues_zero (q := Q), ← Negacyclic.coeffs_zero,
      foldl_addResidues_eq _ (fun _ _ => hQ), zero_add, List.sum_ofFn]
  rw [hmd, show (mask0, innerBody) = ctResidues ⟨_, _⟩ from Prod.ext
      (by simpa only [mask0, ctResidues] using hmul 0 hn1p ct.mask) hinb, ctAddResidues_eq,
    show Fin.foldl n₁ (fun br j => materializePoly (br + castPoly (diagPt ⟨i, hin⟩ j) *
      (Vector.ofFn bodyRotFn).get j)) 0 = _ from by simpa only [materializePoly_eq,
      Vector.get_ofFn] using (Cslib.ForMathlib.Fin.foldl_add (fun j : Fin n₁ =>
        castPoly (diagPt ⟨i, hin⟩ j) * bodyRotFn j) 0).trans (zero_add _),
    show gkL.getD i [] = kskResidues (giantKeys ⟨i, hin⟩) from
      getD_ofFn_eq (fun r => kskResidues (giantKeys r)) [] i hin, materializeCiphertext_eq]
  exact hybridRotStepResidues_eq (fun _ => hQ) (fun hgin hQ1 hP hℓ hb ht => hcop_t (Or.inr
    ((Nat.succ_le_of_lt (Nat.pos_of_ne_zero (left_ne_zero_of_mul hgin))).trans_lt hin))
    hQ1 hP hℓ hb ht) (giantKeys ⟨i, hin⟩) _

/-- `doubleHoistedHybridBsgsDiagResidues` agrees with `doubleHoistedHybridBsgsDiag` on canonical
residue projections under `n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q` and
`n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t →
Nat.Coprime t P`. -/
theorem doubleHoistedHybridBsgsDiagResidues_eq {m Q t b ℓ P n₁ n₂ : ℕ}
    (hQ : n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q)
    (hcop_t : n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 →
      ¬ Q * P ∣ t → Nat.Coprime t P)
    (invBabyKeys : Fin n₁ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) (Q * P) ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) Q) :
    doubleHoistedHybridBsgsDiagResidues (2 ^ m) t b ℓ P Q
        (List.ofFn fun j => kskResidues (invBabyKeys j))
        (List.ofFn fun i => kskResidues (giantKeys i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) =
      ctResidues (doubleHoistedHybridBsgsDiag t b ℓ P n₁ n₂ invBabyKeys giantKeys diagPt ct) := by
  by_cases h0 : n₂ = 0 ∨ n₁ = 0
  · rcases h0 with rfl | rfl <;> simp [doubleHoistedHybridBsgsDiagResidues,
      doubleHoistedHybridBsgsDiag, ctResidues, ← polyResidues_zero (q := Q)]
  obtain ⟨hn2, hn1⟩ := not_or.mp h0
  have hn1p : 0 < n₁ := Nat.pos_of_ne_zero hn1
  have : NeZero Q := ⟨(hQ hn1 hn2).ne'⟩
  let babyExtFn (j : Fin n₁) : Ciphertext (2 ^ m) (Q * P) := if j.val = 0 then 0 else
    materializeCiphertext ((keySwitchWith (invBabyKeys j) (Vector.ofFn fun k => materializePoly
      (polyDecomp b ℓ ct.mask k)).get 0).mapAut _ (odd_powMod_five m j.val))
  let bodyRotFn (j : Fin n₁) : Negacyclic (ZMod Q) (2 ^ m) := if j.val = 0 then ct.body else
    materializePoly (galoisAutomorph _ (odd_powMod_five m j.val) ct.body)
  let babyExtL := if P = 0 ∨ ℓ = 0 ∨ b = 0 then [] else List.ofFn fun j => ctResidues (babyExtFn j)
  let dpL := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs
  simp only [doubleHoistedHybridBsgsDiagResidues, List.length_ofFn, hn2, hn1, or_self, ↓reduceIte]
  rw [show (List.range n₁).map (fun j => if j = 0 then (ctResidues ct).2 else
      galoisAutomorphResidues (2 ^ m) Q (if 2 ^ m = 0 then 0 else powMod (2 * 2 ^ m) 5 j)
        (ctResidues ct).2) = List.ofFn fun j => polyResidues (bodyRotFn j).coeffs from
    List.ext_getElem (by simp) fun j _ _ => by by_cases hj0 : j = 0 <;> simp [hj0, bodyRotFn,
      ctResidues, materializePoly_eq, powMod_of_ne_zero (by positivity : 2 * 2 ^ m ≠ 0),
      ← Nat.powMod_def, galoisAutomorphResidues_polyResidues _ (odd_powMod_five m j)],
    ite_congr rfl (fun _ => rfl) fun h0p => by
      push Not at h0p
      have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) h0p.1⟩
      simp only [show (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) = ctResidues
        (0 : Ciphertext (2 ^ m) (Q * P)) by simp [ctResidues, ← polyResidues_zero (q := Q * P)]]
      exact hoisted_baby_eq invBabyKeys (polyDecomp b ℓ ct.mask) _ (fun h1lt => by
        simpa [h1lt, kskResidues, ctResidues] using polyDecompResidues_cast_eq h0p.1 ct.mask) 0]
  have hmd (i : ℕ) (hin : i < n₂) : doubleHoistedBabyModDownResidues (2 ^ m) t P Q babyExtL
      (dpL.getD i []) = ctResidues (doubleHoistedBabyModDown t P n₁ (Vector.ofFn babyExtFn)
        (diagPt ⟨i, hin⟩)) := by
    by_cases h0p : P = 0 ∨ ℓ = 0 ∨ b = 0
    · simp only [h0p, ↓reduceIte, babyExtL, doubleHoistedBabyModDownResidues, ctResidues,
        ← polyResidues_zero (q := Q), doubleHoistedBabyModDown_eq_zero (t := t)
          (Vector.ofFn babyExtFn) (diagPt ⟨i, hin⟩) (h0p.imp_right fun hℓb j hj => by
            have hpd (k : Fin ℓ) : castPoly (polyDecomp b ℓ ct.mask k) =
                (0 : Negacyclic (ZMod (Q * P)) _) := hℓb.elim (fun h => (h ▸ k).elim0)
              fun h => Negacyclic.ext (funext fun _ => by simp [h, castPoly, coeffs_polyDecomp])
            simp [babyExtFn, hj, materializeCiphertext_eq, keySwitchWith, materializePoly_eq,
              hpd, Ciphertext.mapAut, Ciphertext.ext_iff]), Ciphertext.mask_zero,
        Ciphertext.body_zero, Negacyclic.coeffs_zero, List.length_nil, Nat.zero_le, true_or]
    · push Not at h0p
      simpa only [babyExtL, dpL, h0p.1, h0p.2.1, h0p.2.2, or_self, ↓reduceIte, Vector.get_ofFn,
        getD_ofFn_eq _ [] i hin] using doubleHoistedBabyModDownResidues_eq (fun _ _ => hQ hn1 hn2)
        (fun hgt hQ1 hP' ht => hcop_t hn1 hn2 (Or.inl hgt) hQ1 hP' h0p.2.1 h0p.2.2 ht)
        (Vector.ofFn babyExtFn) (diagPt ⟨i, hin⟩)
  rw [doubleHoistedHybridBsgsDiag, ite_eq_right h0, foldl_materializeCt_add,
    ← foldl_addResidues_ctOfFn (fun _ _ => hQ hn1 hn2)]
  refine Prod.ext (congrArg (List.foldl (addResidues Q) _) (congrArg (List.map Prod.fst) ?h))
    (congrArg (List.foldl (addResidues Q) _) (congrArg (List.map Prod.snd) ?h))
  refine List.ext_getElem (by simp) fun i hi _ => by
    simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hn1p, ↓reduceDIte,
      babyExtFn, bodyRotFn] using doubleHoisted_giant_eq (hQ hn1 hn2) hn1p (hcop_t hn1 hn2)
      giantKeys diagPt (Vector.ofFn babyExtFn) babyExtL bodyRotFn ct i (by simpa using hi)
      (hmd i (by simpa using hi))

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem computableInPolyTime_cappedPowMod {α : Type} {enc : α ↪ List Bool}
    {d j : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun x => if d x = 0 then 0 else powMod (2 * d x) 5 (j x))
      enc encUnary := by
  have hpow : ComputableInPolyTime (fun x => powMod (2 * d x) 5 (j x)) enc encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) hj
  have h2d : ComputableInPolyTime (fun x => 2 * d x) enc encUnary := by realize_ppt
  have heq : (fun x => if d x = 0 then 0 else powMod (2 * d x) 5 (j x)) =
      fun x => min (2 * d x) (powMod (2 * d x) 5 (j x)) := by
    funext x
    by_cases hdx : d x = 0
    · simp [hdx]
    · rw [ite_eq_right hdx]
      exact (Nat.min_eq_right (by
        rw [powMod_of_ne_zero (by omega)]
        exact (Nat.mod_lt _ (by omega)).le)).symm
  rw [heq]
  exact ComputableInPolyTime.binary_min_unary' h2d hpow

private theorem computableInPolyTime_intListModNat {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {l : α → List ℤ}
    (hq : ComputableInPolyTime q enc encNat)
    (hl : ComputableInPolyTime l enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => (l x).map fun c => (c % (q x : ℤ)).toNat)
      enc (encList encNat) := by
  have _ := @ComputableInPolyTime.intBin_emodNat'
  realize_ppt

private theorem computableInPolyTime_hoistedDigits {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {keys : α → List (List (List ℕ × List ℕ))}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => polyDecompResidues (d x) (q x) (b x)
        (min ((keys x).getD 1 []).length (ℓ x)) (ct x).1)
      enc encPolyVecResidues := by
  have hcap : ComputableInPolyTime (fun x => ((keys x).getD 1 []).length) enc encUnary := by
    realize_ppt
  exact computableInPolyTime_polyDecompResidues hd hq hb
    (ComputableInPolyTime.binary_min_unary' hcap hℓ) (by realize_ppt)

private theorem computableInPolyTime_hoistedBabyMap {α : Type} {enc : α ↪ List Bool}
    {d qExt : α → ℕ} {digits : α → List (List ℕ)}
    {keys : α → List (List (List ℕ × List ℕ))} {tgt : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime qExt enc encNat)
    (hdig : ComputableInPolyTime digits enc encPolyVecResidues)
    (hkeys : ComputableInPolyTime keys enc (encList encKeySwitchKeyResidues))
    (htgt : ComputableInPolyTime tgt enc encCtResidues) :
    ComputableInPolyTime (fun x => (List.range (keys x).length).map fun j =>
      if j = 0 then tgt x
      else let g := if d x = 0 then 0 else powMod (2 * d x) 5 j
           let sw := keySwitchWithResidues (d x) (qExt x) (digits x) ((keys x).getD j []) (tgt x)
           (galoisAutomorphResidues (d x) (qExt x) g sw.1,
            galoisAutomorphResidues (d x) (qExt x) g sw.2))
      enc (encList encCtResidues) := by
  let eD := encProd enc encPolyVecResidues
  let eDU := encProd eD encUnary
  let f1 := (ComputableInPolyTime.fst enc encPolyVecResidues).comp
    (ComputableInPolyTime.fst eD encUnary)
  let f2 := (ComputableInPolyTime.snd enc encPolyVecResidues).comp
    (ComputableInPolyTime.fst eD encUnary)
  let hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd eD encUnary)
  have hg := computableInPolyTime_cappedPowMod (hd.comp f1) hj
  have hsw := computableInPolyTime_keySwitchWithResidues (hd.comp f1) (hq.comp f1) f2
    (ComputableInPolyTime.listGetD_binary [] (hkeys.comp f1) hj) (htgt.comp f1)
  have hrot := (computableInPolyTime_galoisAutomorphResidues (hd.comp f1) (hq.comp f1) hg
      ((ComputableInPolyTime.fst _ _).comp hsw)).prod
    (computableInPolyTime_galoisAutomorphResidues (hd.comp f1) (hq.comp f1) hg
      ((ComputableInPolyTime.snd _ _).comp hsw))
  have hstep := ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun p : _ × ℕ => decide (p.2 = 0)) eDU encBool)
    (htgt.comp f1) hrot
  refine ((ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun p : α × List (List ℕ) =>
      List.range (keys p.1).length) eD (encList encUnary))).comp
    (ComputableInPolyTime.id'.prod hdig)).of_enc_eq fun x => by simp [decide_eq_true_eq]

/-- `hoistedBsgsDiagResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, keys, diagonals, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_hoistedBsgsDiagResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {invBabyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime invBabyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => hoistedBsgsDiagResidues (d x) (q x) (b x) (ℓ x) (invBabyKeys x) (giantKeys x)
        (diagPts x) (ct x))
      enc encCtResidues := by
  have hbabyFn := computableInPolyTime_hoistedBabyMap hd hq
    (computableInPolyTime_hoistedDigits hd hq hb hℓ hbaby hct) hbaby hct
  let eT := encProd enc (encList encCtResidues)
  let eTU := encProd eT encUnary
  let fT := (ComputableInPolyTime.fst enc _).comp (ComputableInPolyTime.fst eT encUnary)
  let fb := (ComputableInPolyTime.snd enc _).comp (ComputableInPolyTime.fst eT encUnary)
  let f1 := ComputableInPolyTime.fst eTU encUnary
  let hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd eT encUnary)
  let hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd eTU encUnary)
  have hrow := ComputableInPolyTime.listGetD_binary (encA := encList (encList encIntBin)) []
    (hdiag.comp fT) hi
  have hc := computableInPolyTime_intListModNat ((hq.comp fT).comp f1)
    (ComputableInPolyTime.listGetD_binary (encA := encList encIntBin) [] (hrow.comp f1) hj)
  have hterm := computableInPolyTime_ctMulConstResidues ((hd.comp fT).comp f1)
    ((hq.comp fT).comp f1) hc (ComputableInPolyTime.listGetD_binary ([], []) (fb.comp f1) hj)
  have hterms := ComputableInPolyTime.mapWith hterm ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun p : _ × ℕ =>
      List.range (invBabyKeys p.1.1).length) eTU (encList encUnary))
  have hinner := (computableInPolyTime_foldl_addResidues (hd.comp fT) (hq.comp fT)
      ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hterms)).prod
    (computableInPolyTime_foldl_addResidues (hd.comp fT) (hq.comp fT)
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hterms))
  have hrot := computableInPolyTime_rotStepResidues (hd.comp fT) (hq.comp fT) (hb.comp fT)
    (hℓ.comp fT) (by realize_ppt : ComputableInPolyTime (fun p : _ × ℕ =>
      p.2 * (invBabyKeys p.1.1).length) eTU encNat)
    (ComputableInPolyTime.listGetD_binary [] (hgiant.comp fT) hi) hinner
  have hgiants := (ComputableInPolyTime.mapWith hrot ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun t : _ × _ =>
      List.range (giantKeys t.1).length) eT (encList encUnary))).comp
    (ComputableInPolyTime.id'.prod hbabyFn)
  have hres := (computableInPolyTime_foldl_addResidues hd hq
      ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hgiants)).prod
    (computableInPolyTime_foldl_addResidues hd hq
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hgiants))
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x =>
      decide ((giantKeys x).length = 0 ∨ (invBabyKeys x).length = 0)) enc encBool)
    (by realize_ppt : ComputableInPolyTime (fun x =>
      (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues) hres).of_enc_eq
    fun x => by by_cases hx : (giantKeys x).length = 0 ∨ (invBabyKeys x).length = 0 <;>
      simp [hoistedBsgsDiagResidues]

/-- `hybridRotStepResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`b`, `ℓ`, `P`, `Q`, `g`, key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_hybridRotStepResidues {α : Type} {enc : α ↪ List Bool}
    {d t b ℓ P Q g : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hg : ComputableInPolyTime g enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => hybridRotStepResidues (d x) (t x) (b x) (ℓ x) (P x) (Q x) (g x) (ksk x) (ct x))
      enc encCtResidues := by
  have _ := computableInPolyTime_cappedPowMod hd hg
  unfold hybridRotStepResidues
  realize_ppt

/-- `doubleHoistedBabyModDownResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `P`, `Q`, extended baby steps, and diagonal row. -/
@[fun_prop]
theorem computableInPolyTime_doubleHoistedBabyModDownResidues {α : Type} {enc : α ↪ List Bool}
    {d t P Q : α → ℕ} {babyExt : α → List (List ℕ × List ℕ)} {di : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hbaby : ComputableInPolyTime babyExt enc (encList encCtResidues))
    (hdi : ComputableInPolyTime di enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => doubleHoistedBabyModDownResidues (d x) (t x) (P x) (Q x) (babyExt x) (di x))
      enc encCtResidues := by
  have hqp : ComputableInPolyTime (fun x => Q x * P x) enc encNat := by realize_ppt
  let eU := encProd enc encUnary
  have hf1 : ComputableInPolyTime (fun p : α × ℕ => p.1) eU enc :=
    ComputableInPolyTime.fst enc encUnary
  have hj : ComputableInPolyTime (fun p : α × ℕ => p.2) eU encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
  have hc := computableInPolyTime_intListModNat (hqp.comp hf1)
    (ComputableInPolyTime.listGetD_binary [] (hdi.comp hf1) hj)
  have hmul := computableInPolyTime_ctMulConstResidues (hd.comp hf1) (hqp.comp hf1) hc
    (ComputableInPolyTime.listGetD_binary ([], []) (hbaby.comp hf1) hj)
  have hstep := ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = 0)) eU encBool)
    (by realize_ppt : ComputableInPolyTime
      (fun p : α × ℕ => (List.replicate (d p.1) 0, List.replicate (d p.1) 0)) eU encCtResidues)
    hmul
  have hterms := ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun x => List.range (babyExt x).length)
      enc (encList encUnary))
  have hacc1 := computableInPolyTime_foldl_addResidues hd hqp
    ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hterms)
  have hacc2 := computableInPolyTime_foldl_addResidues hd hqp
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hterms)
  have hmd := (computableInPolyTime_modDownPolyResidues hd ht hP hQ hacc1).prod
    (computableInPolyTime_modDownPolyResidues hd ht hP hQ hacc2)
  have hcond : ComputableInPolyTime
      (fun x => decide ((babyExt x).length ≤ 1 ∨ P x = 0)) enc encBool := by realize_ppt
  have hzero : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues := by
    realize_ppt
  refine (ComputableInPolyTime.ite hcond hzero hmd).of_enc_eq fun x => by
    by_cases hx : (babyExt x).length ≤ 1 ∨ P x = 0 <;>
      simp [doubleHoistedBabyModDownResidues, hx]

/-- `doubleHoistedHybridBsgsDiagResidues` is computable in uniform polynomial time with unary `d`
and binary `t`, `b`, `ℓ`, `P`, `Q`, keys, diagonals, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_doubleHoistedHybridBsgsDiagResidues {α : Type} {enc : α ↪ List Bool}
    {d t b ℓ P Q : α → ℕ} {invBabyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hP : ComputableInPolyTime P enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hbaby : ComputableInPolyTime invBabyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => doubleHoistedHybridBsgsDiagResidues (d x) (t x) (b x) (ℓ x) (P x) (Q x)
        (invBabyKeys x) (giantKeys x) (diagPts x) (ct x))
      enc encCtResidues := by
  have hzero : ComputableInPolyTime (fun x =>
      (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues := by realize_ppt
  have hbabyExt := ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x =>
      decide (P x = 0 ∨ ℓ x = 0 ∨ b x = 0)) enc encBool)
    (ComputableInPolyTime.const (encIn := enc) (encOut := encList encCtResidues) [])
    (computableInPolyTime_hoistedBabyMap hd (ComputableInPolyTime.binary_mul' hQ hP)
      (computableInPolyTime_hoistedDigits hd hQ hb hℓ hbaby hct) hbaby hzero)
  let eB := encProd enc (encProd (encList encCtResidues) (encList (encList encNat)))
  let eBU := encProd eB encUnary
  let fB := (ComputableInPolyTime.fst enc _).comp (ComputableInPolyTime.fst eB encUnary)
  let f2 := (ComputableInPolyTime.snd enc _).comp (ComputableInPolyTime.fst eB encUnary)
  let fBE := (ComputableInPolyTime.fst _ _).comp f2
  let fBR := (ComputableInPolyTime.snd _ _).comp f2
  let hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd eB encUnary)
  let f1 := ComputableInPolyTime.fst eBU encUnary
  let hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd eBU encUnary)
  let fa := ComputableInPolyTime.fst enc encUnary
  let hctS := (ComputableInPolyTime.snd _ _).comp (hct.comp fa)
  have hbodyRot := ComputableInPolyTime.mapWith (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = 0)) _ encBool) hctS
    (computableInPolyTime_galoisAutomorphResidues (hd.comp fa) (hQ.comp fa)
      (computableInPolyTime_cappedPowMod (hd.comp fa)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary))) hctS))
    ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime
      (fun x => List.range (invBabyKeys x).length) enc (encList encUnary))
  have hrow := ComputableInPolyTime.listGetD_binary (encA := encList (encList encIntBin)) []
    (hdiag.comp fB) hi
  have hcJ := computableInPolyTime_intListModNat ((hQ.comp fB).comp f1)
    (ComputableInPolyTime.listGetD_binary (encA := encList encIntBin) [] (hrow.comp f1) hj)
  have hbt := ComputableInPolyTime.mapWith (computableInPolyTime_negacyclicMulResidues.comp
    ((((hd.comp fB).comp f1).prod ((hQ.comp fB).comp f1)).prod
      (hcJ.prod (ComputableInPolyTime.listGetD_binary [] (fBR.comp f1) hj))))
    ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime
      (fun p : _ × ℕ => List.range (invBabyKeys p.1.1).length) eBU (encList encUnary))
  have hmask0 := computableInPolyTime_negacyclicMulResidues.comp
    (((hd.comp fB).prod (hQ.comp fB)).prod ((computableInPolyTime_intListModNat (hQ.comp fB)
      (ComputableInPolyTime.listGetD_binary (encA := encList encIntBin) [] hrow
        (ComputableInPolyTime.const 0))).prod ((ComputableInPolyTime.fst _ _).comp (hct.comp fB))))
  have hinner := computableInPolyTime_ctAddResidues (hQ.comp fB)
    (hmask0.prod (computableInPolyTime_foldl_addResidues (hd.comp fB) (hQ.comp fB) hbt))
    (computableInPolyTime_doubleHoistedBabyModDownResidues (hd.comp fB) (ht.comp fB)
      (hP.comp fB) (hQ.comp fB) fBE hrow)
  have hgiants := (ComputableInPolyTime.mapWith (computableInPolyTime_hybridRotStepResidues
      (hd.comp fB) (ht.comp fB) (hb.comp fB) (hℓ.comp fB) (hP.comp fB) (hQ.comp fB)
      (by realize_ppt : ComputableInPolyTime (fun p : _ × ℕ => p.2 * (invBabyKeys p.1.1).length)
        eBU encNat) (ComputableInPolyTime.listGetD_binary [] (hgiant.comp fB) hi) hinner)
    ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime (fun t : _ × _ =>
      List.range (giantKeys t.1).length) eB (encList encUnary))).comp
    (ComputableInPolyTime.id'.prod (hbabyExt.prod hbodyRot))
  have hres := (computableInPolyTime_foldl_addResidues hd hQ
    ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hgiants)).prod
    (computableInPolyTime_foldl_addResidues hd hQ
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hgiants))
  refine (ComputableInPolyTime.ite (by realize_ppt : ComputableInPolyTime (fun x => decide
      ((giantKeys x).length = 0 ∨ (invBabyKeys x).length = 0)) enc encBool) hzero hres).of_enc_eq
    fun x => by by_cases hp : P x = 0 ∨ ℓ x = 0 ∨ b x = 0 <;>
      simp [doubleHoistedHybridBsgsDiagResidues, hp]

/-! ### 4. Closed Non-Degenerate, Boundary, and Separation Witnesses -/

-- Active non-degenerate `m = 2, d = 4, Q = 17, P = 5, Q * P = 85, t = 3, b = 3, ℓ = 2,
-- n₁ = 2, n₂ = 2` witness exercising all four operations with nonzero keys, diagonals, and
-- ciphertexts, proving all four agreement theorems and pinning exact outputs via `decide +kernel`.
private example :
    let ct : Ciphertext (2 ^ 2) 17 :=
      ⟨Negacyclic.ofCoeffs ![3, 5, 7, 11], Negacyclic.ofCoeffs ![2, 13, 1, 6]⟩
    let mkQ (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let mkQP (a b c e : ℕ) : Negacyclic (ZMod (17 * 5)) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let ibkQ : Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
      ![⟨![⟨mkQ 1 2 0 3, mkQ 4 1 2 0⟩, ⟨mkQ 5 0 1 2, mkQ 3 6 0 1⟩]⟩,
        ⟨![⟨mkQ 2 3 1 0, mkQ 6 2 0 4⟩, ⟨mkQ 1 4 2 3, mkQ 0 5 3 2⟩]⟩]
    let gkQ : Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
      ![⟨![⟨mkQ 3 1 4 2, mkQ 2 5 1 6⟩, ⟨mkQ 0 2 3 1, mkQ 4 0 5 3⟩]⟩,
        ⟨![⟨mkQ 4 2 0 1, mkQ 1 3 4 2⟩, ⟨mkQ 2 1 5 0, mkQ 3 2 1 5⟩]⟩]
    let ibkQP : Fin 2 → KeySwitchKey (2 ^ 2) (17 * 5) 2 :=
      ![⟨![⟨mkQP 1 2 0 3, mkQP 4 1 2 0⟩, ⟨mkQP 5 0 1 2, mkQP 3 6 0 1⟩]⟩,
        ⟨![⟨mkQP 2 3 1 0, mkQP 6 2 0 4⟩, ⟨mkQP 1 4 2 3, mkQP 0 5 3 2⟩]⟩]
    let gkQP : Fin 2 → KeySwitchKey (2 ^ 2) (17 * 5) 2 :=
      ![⟨![⟨mkQP 3 1 4 2, mkQP 2 5 1 6⟩, ⟨mkQP 0 2 3 1, mkQP 4 0 5 3⟩]⟩,
        ⟨![⟨mkQP 4 2 0 1, mkQP 1 3 4 2⟩, ⟨mkQP 2 1 5 0, mkQP 3 2 1 5⟩]⟩]
    let dp : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      ![![Negacyclic.ofCoeffs ![1, -2, 3, 0], Negacyclic.ofCoeffs ![2, 1, -1, 4]],
        ![Negacyclic.ofCoeffs ![-3, 1, 0, 2], Negacyclic.ofCoeffs ![4, -1, 2, -3]]]
    let ibkQr := List.ofFn fun j => kskResidues (ibkQ j)
    let gkQr := List.ofFn fun i => kskResidues (gkQ i)
    let ibkQPr := List.ofFn fun j => kskResidues (ibkQP j)
    let gkQPr := List.ofFn fun i => kskResidues (gkQP i)
    let dpr := List.ofFn fun i => List.ofFn fun j => List.ofFn (dp i j).coeffs
    let bext : Vector (Ciphertext (2 ^ 2) (17 * 5)) 2 :=
      Vector.ofFn fun j =>
        if j.val = 0 then 0
        else materializeCiphertext
          ((keySwitchWith (ibkQP j) (polyDecomp 3 2 ct.mask) 0).mapAut
            (Nat.powMod 5 j.val (2 * 2 ^ 2)) (odd_powMod_five 2 j.val))
    let bextr := List.ofFn fun j => ctResidues (bext.get j)
    hoistedBsgsDiagResidues 4 17 3 2 ibkQr gkQr dpr (ctResidues ct) =
        ctResidues (hoistedBsgsDiag 3 2 2 2 ibkQ gkQ dp ct) ∧
      hoistedBsgsDiagResidues 4 17 3 2 ibkQr gkQr dpr (ctResidues ct) =
        ([15, 12, 8, 0], [4, 8, 12, 2]) ∧
      hybridRotStepResidues 4 3 3 2 5 17 2 (kskResidues (gkQP 1)) (ctResidues ct) =
        ctResidues (hybridRotStep 3 3 2 5 2 (gkQP 1) ct) ∧
      hybridRotStepResidues 4 3 3 2 5 17 2 (kskResidues (gkQP 1)) (ctResidues ct) =
        ([0, 13, 10, 12], [10, 15, 14, 13]) ∧
      doubleHoistedBabyModDownResidues 4 3 5 17 bextr (dpr.getD 0 []) =
        ctResidues (doubleHoistedBabyModDown 3 5 2 bext (dp 0)) ∧
      doubleHoistedBabyModDownResidues 4 3 5 17 bextr (dpr.getD 0 []) =
        ([16, 3, 13, 0], [3, 11, 16, 3]) ∧
      doubleHoistedHybridBsgsDiagResidues 4 3 3 2 5 17 ibkQPr gkQPr dpr (ctResidues ct) =
        ctResidues (doubleHoistedHybridBsgsDiag 3 3 2 5 2 2 ibkQP gkQP dp ct) ∧
      doubleHoistedHybridBsgsDiagResidues 4 3 3 2 5 17 ibkQPr gkQPr dpr (ctResidues ct) =
        ([4, 0, 13, 7], [10, 7, 6, 14]) := by
  intro ct mkQ mkQP ibkQ gkQ ibkQP gkQP dp ibkQr gkQr ibkQPr gkQPr dpr bext bextr
  have hbe : bextr = [([0, 0, 0, 0], [0, 0, 0, 0]),
      ([14, 14, 56, 33], [13, 5, 47, 44])] := by decide +kernel
  refine ⟨hoistedBsgsDiagResidues_eq 3 (fun _ _ => by decide) ibkQ gkQ dp ct,
    by decide +kernel,
    hybridRotStepResidues_eq (fun _ => by decide) (fun _ _ _ _ _ _ => by decide) (gkQP 1) ct,
    by decide +kernel,
    by
      rw [show dpr.getD 0 [] = List.ofFn fun j => List.ofFn (dp 0 j).coeffs by decide]
      exact doubleHoistedBabyModDownResidues_eq (fun _ _ => by decide) (fun _ _ _ _ => by decide)
        bext (dp 0),
    by
      rw [hbe]
      decide +kernel,
    doubleHoistedHybridBsgsDiagResidues_eq (fun _ _ => by decide)
      (fun _ _ _ _ _ _ _ _ => by decide) ibkQP gkQP dp ct,
    by decide +kernel⟩

-- Boundary witnesses (`n₁ = 0`, `n₂ = 0`, `g = 0`, `n₁ = 1`, `P = 0`, `Q = 1`, `ℓ = 0`, `b = 0`,
-- `Q * P ∣ t`).
private example :
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct1 : Ciphertext (2 ^ 0) 1 := ⟨0, 0⟩
    let ct2 : Ciphertext (2 ^ 0) 2 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let k0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let k1 : KeySwitchKey (2 ^ 0) (1 * 2) 0 := ⟨Fin.elim0⟩
    let k20 : KeySwitchKey (2 ^ 0) (2 * 0) 1 := ⟨![⟨0, 0⟩]⟩
    let k21 : KeySwitchKey (2 ^ 0) (2 * 6) 1 := ⟨![⟨Negacyclic.ofCoeffs ![1], 0⟩]⟩
    let bext1 : Vector (Ciphertext (2 ^ 0) (2 * 6)) 1 := Vector.ofFn fun _ => 0
    let bext2_0 : Vector (Ciphertext (2 ^ 0) (2 * 0)) 2 := Vector.ofFn fun _ => 0
    let dp1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => 0
    let k2_0ℓ : KeySwitchKey (2 ^ 0) (2 * 6) 0 := ⟨Fin.elim0⟩
    hoistedBsgsDiagResidues 1 0 0 0 [] [[]] [] (ctResidues ct0) =
        ctResidues (hoistedBsgsDiag 0 0 0 1 Fin.elim0 (fun _ => k0) (fun _ => Fin.elim0) ct0) ∧
      hoistedBsgsDiagResidues 1 0 0 0 [[]] [] [] (ctResidues ct0) =
        ctResidues (hoistedBsgsDiag 0 0 1 0 (fun _ => k0) Fin.elim0 Fin.elim0 ct0) ∧
      hybridRotStepResidues 1 2 1 1 6 2 0 (kskResidues k21) (ctResidues ct2) =
        ctResidues (hybridRotStep 2 1 1 6 0 k21 ct2) ∧
      hybridRotStepResidues 1 2 1 0 2 1 1 (kskResidues k1) (ctResidues ct1) =
        ctResidues (hybridRotStep 2 1 0 2 1 k1 ct1) ∧
      hybridRotStepResidues 1 2 0 1 6 2 1 (kskResidues k21) (ctResidues ct2) =
        ctResidues (hybridRotStep 2 0 1 6 1 k21 ct2) ∧
      hybridRotStepResidues 1 12 1 1 6 2 1 (kskResidues k21) (ctResidues ct2) =
        ctResidues (hybridRotStep 12 1 1 6 1 k21 ct2) ∧
      doubleHoistedBabyModDownResidues 1 2 6 2 (List.ofFn fun j => ctResidues (bext1.get j))
          (List.ofFn fun _ : Fin 1 => [0]) =
        ctResidues (doubleHoistedBabyModDown 2 6 1 bext1 (fun _ => 0)) ∧
      doubleHoistedBabyModDownResidues 1 2 0 2 (List.ofFn fun j => ctResidues (bext2_0.get j))
          (List.ofFn fun _ : Fin 2 => [0]) =
        ctResidues (doubleHoistedBabyModDown 2 0 2 bext2_0 (fun _ => 0)) ∧
      doubleHoistedHybridBsgsDiagResidues 1 2 1 0 6 2 (List.ofFn fun _ : Fin 2 => kskResidues k2_0ℓ)
          (List.ofFn fun _ : Fin 1 => kskResidues k2_0ℓ)
          (List.ofFn fun _ : Fin 1 => List.ofFn fun _ : Fin 2 => [0]) (ctResidues ct2) =
        ctResidues (doubleHoistedHybridBsgsDiag 2 1 0 6 2 1 (fun _ => k2_0ℓ) (fun _ => k2_0ℓ)
          (fun _ _ => 0) ct2) ∧
      doubleHoistedHybridBsgsDiagResidues 1 2 1 1 0 2 (List.ofFn fun _ : Fin 1 => kskResidues k20)
          (List.ofFn fun _ : Fin 1 => kskResidues k20)
          (List.ofFn fun _ : Fin 1 => List.ofFn fun _ : Fin 1 => [0]) (ctResidues ct2) =
        ctResidues (doubleHoistedHybridBsgsDiag 2 1 1 0 1 1 (fun _ => k20) (fun _ => k20)
          dp1 ct2) := by
  intro ct0 ct1 ct2 k0 k1 k20 k21 bext1 bext2_0 dp1 k2_0ℓ
  exact ⟨hoistedBsgsDiagResidues_eq 0 (by simp) Fin.elim0 (fun _ : Fin 1 => k0)
      (fun _ : Fin 1 => Fin.elim0) ct0,
    hoistedBsgsDiagResidues_eq 0 (by simp) (fun _ => k0) Fin.elim0 Fin.elim0 ct0,
    hybridRotStepResidues_eq (by simp) (by simp) k21 ct2,
    hybridRotStepResidues_eq (fun _ => by decide) (fun _ h => absurd rfl h) k1 ct1,
    hybridRotStepResidues_eq (fun _ => by decide) (fun _ _ _ _ h => absurd rfl h) k21 ct2,
    hybridRotStepResidues_eq (fun _ => by decide) (fun _ _ _ _ _ h => absurd (by decide) h) k21 ct2,
    doubleHoistedBabyModDownResidues_eq (by simp) (by simp) bext1 (fun _ => 0),
    doubleHoistedBabyModDownResidues_eq (fun _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
      bext2_0 (fun _ => 0),
    doubleHoistedHybridBsgsDiagResidues_eq (fun _ _ => by decide)
      (fun _ _ _ _ _ h => absurd rfl h) (fun _ => k2_0ℓ) (fun _ => k2_0ℓ) (fun _ _ => 0) ct2,
    doubleHoistedHybridBsgsDiagResidues_eq (fun _ _ => by decide)
      (fun _ _ _ _ h => absurd rfl h) (fun _ => k20) (fun _ => k20) dp1 ct2⟩

-- Concrete `≠` separations backing the `0 < q` and `0 < Q` guards on all four `*_eq` theorems.
private example :
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
    let ct10 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let k0 : Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let k01 : KeySwitchKey (2 ^ 0) (0 * 1) 1 := ⟨![⟨Negacyclic.ofCoeffs ![1], 0⟩]⟩
    let dpNeg : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => Negacyclic.ofCoeffs ![-1]
    let bext0 : Vector (Ciphertext (2 ^ 0) (0 * 1)) 2 :=
      Vector.ofFn fun j => if j.val = 0 then 0 else ⟨Negacyclic.ofCoeffs ![1], 0⟩
    hoistedBsgsDiagResidues 1 0 0 0 [[]] [[]] [[[-1]]] (ctResidues ct0) ≠
        ctResidues (hoistedBsgsDiag 0 0 1 1 k0 k0 dpNeg ct0) ∧
      hybridRotStepResidues 1 1 1 1 1 0 1 (kskResidues k01) (ctResidues ct10) ≠
        ctResidues (hybridRotStep 1 1 1 1 1 k01 ct10) ∧
      doubleHoistedBabyModDownResidues 1 1 1 0 (List.ofFn fun j => ctResidues (bext0.get j))
          [[0], [-1]] ≠
        ctResidues (doubleHoistedBabyModDown 1 1 2 bext0 ![0, Negacyclic.ofCoeffs ![-1]]) ∧
      doubleHoistedHybridBsgsDiagResidues 1 1 0 0 0 0 [[]] [[]] [[[-1]]] (ctResidues ct0) ≠
        ctResidues (doubleHoistedHybridBsgsDiag 1 0 0 0 1 1 k0 k0 dpNeg ct0) := by
  decide +kernel

private theorem negacyclic_mul_coeffs_zero_d1 {R : Type} [Ring R] (a b : Negacyclic R (2 ^ 0)) :
    (a * b).coeffs 0 = a.coeffs 0 * b.coeffs 0 := by
  simp [Negacyclic.coeffs_mul, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]

private theorem modDown332_coeffs_zero (p : Negacyclic (ZMod (2 * 3)) (2 ^ 0))
    (hp : p.coeffs 0 = 1) : (modDownPoly 3 3 2 p).coeffs 0 = 0 := by
  have hdelta3 (c : ZMod 3) : bgvRNSModDownDelta 3 3 c = 0 := by
    rw [bgvRNSModDownDelta, ZMod.natCast_self, ZMod.inv_zero, mul_zero, ZMod.valMinAbs_zero]
  simp only [modDownPoly, castPoly, coeffs_mapPoly, Int.coe_castRingHom, bgvRNSModDownPolyInt,
    bgvRNSModDownInt, hdelta3, mul_zero, add_zero, coeffs_centerLiftPoly, hp]
  rw [show (1 : ZMod (2 * 3)).valMinAbs = 1 by decide]
  decide

-- Concrete `≠` separations backing the `Nat.Coprime t P` guard on `hybridRotStepResidues_eq` and
-- `doubleHoistedBabyModDownResidues_eq` (`Q = 2, P = 3, t = 3`: `¬ 6 ∣ 3`, `¬ Nat.Coprime 3 3`,
-- `BinaryGcd.modInv 3 3 = 1`).
private example :
    let ct2 : Ciphertext (2 ^ 0) 2 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let k23 : KeySwitchKey (2 ^ 0) (2 * 3) 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![5], (0 : Negacyclic (ZMod (2 * 3)) (2 ^ 0))⟩]⟩
    let bext2 : Vector (Ciphertext (2 ^ 0) (2 * 3)) 2 :=
      Vector.ofFn fun j => if j.val = 0 then 0 else ⟨Negacyclic.ofCoeffs ![1], 0⟩
    hybridRotStepResidues 1 3 1 1 3 2 1 (kskResidues k23) (ctResidues ct2) ≠
        ctResidues (hybridRotStep 3 1 1 3 1 k23 ct2) ∧
      doubleHoistedBabyModDownResidues 1 3 3 2 (List.ofFn fun j => ctResidues (bext2.get j))
          [[0], [1]] ≠
        ctResidues (doubleHoistedBabyModDown 3 3 2 bext2 ![0, Negacyclic.ofCoeffs ![1]]) := by
  intro ct2 k23 bext2
  have hmd_eq0 (p : Negacyclic (ZMod (2 * 3)) (2 ^ 0)) (hp : p.coeffs 0 = 1) :
      (ctResidues (⟨modDownPoly 3 3 2 p, 0⟩ : Ciphertext (2 ^ 0) 2)).1 = [0] := by
    simp only [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      modDown332_coeffs_zero p hp, ZMod.val_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hr : (ctResidues (hybridRotStep 3 1 1 3 1 k23 ct2)).1 = [0] := hmd_eq0 _ (by
      have hpd : (polyDecomp 1 1 (galoisAutomorph (Nat.powMod 5 1 (2 * 2 ^ 0))
          (odd_powMod_five 0 1) ct2.mask) 0).coeffs 0 = 1 := by
        rw [coeffs_polyDecomp, coeffs_galoisAutomorph_eq_sum]
        simp [ct2, ZMod.val_one]
      simp only [materializeCiphertext_eq, keySwitchWith, k23, Ciphertext.mapAut, Fin.sum_univ_one,
        Negacyclic.coeffs_neg, Pi.neg_apply, negacyclic_mul_coeffs_zero_d1, coeffs_mapPoly,
        Int.coe_castRingHom, Matrix.cons_val_zero, hpd]
      decide)
    exact absurd ((by decide +kernel : (hybridRotStepResidues 1 3 1 1 3 2 1 (kskResidues k23)
      (ctResidues ct2)).1 = [1]).symm.trans ((congrArg Prod.fst h).trans hr)) (by decide)
  · have hr : (ctResidues (doubleHoistedBabyModDown 3 3 2 bext2
        ![0, Negacyclic.ofCoeffs ![1]])).1 = [0] := hmd_eq0 _ (by
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
      simp only [Fin.val_last, Fin.val_castSucc, one_ne_zero, ↓reduceIte, materializeCiphertext_eq,
        Ciphertext.mask_add, Ciphertext.mask_zero, zero_add, Ciphertext.mulConst,
        negacyclic_mul_coeffs_zero_d1, castPoly, bext2, Vector.get_ofFn]
      decide)
    exact absurd ((by decide +kernel : (doubleHoistedBabyModDownResidues 1 3 3 2
      (List.ofFn fun j => ctResidues (bext2.get j)) [[0], [1]]).1 = [1]).symm.trans
      ((congrArg Prod.fst h).trans hr)) (by decide)

-- Concrete `≠` separation backing the `Nat.Coprime t P` guard on
-- `doubleHoistedHybridBsgsDiagResidues_eq` (`Q = 2, P = 3, t = 3`).
private example :
    let ct2 : Ciphertext (2 ^ 0) 2 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let k23 : KeySwitchKey (2 ^ 0) (2 * 3) 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![5], (0 : Negacyclic (ZMod (2 * 3)) (2 ^ 0))⟩]⟩
    let ibk23 : Fin 2 → KeySwitchKey (2 ^ 0) (2 * 3) 1 := fun _ => k23
    let gk23 : Fin 1 → KeySwitchKey (2 ^ 0) (2 * 3) 1 := fun _ => k23
    let dpDH : Fin 1 → Fin 2 → Negacyclic ℤ (2 ^ 0) :=
      ![![(0 : Negacyclic ℤ (2 ^ 0)), Negacyclic.ofCoeffs ![1]]]
    doubleHoistedHybridBsgsDiagResidues 1 3 1 1 3 2
        (List.ofFn fun j => kskResidues (ibk23 j))
        (List.ofFn fun i => kskResidues (gk23 i))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (dpDH i j).coeffs) (ctResidues ct2) ≠
      ctResidues (doubleHoistedHybridBsgsDiag 3 1 1 3 2 1 ibk23 gk23 dpDH ct2) := by
  intro ct2 k23 ibk23 gk23 dpDH h
  have hrot_id {R : Type} [CommRing R] (p : Negacyclic R (2 ^ 0)) (k : ℕ) (hk : Odd k) :
      (galoisAutomorph k hk p).coeffs 0 = p.coeffs 0 := by
    rw [coeffs_galoisAutomorph_eq_sum]
    simp
  have hdh : (doubleHoistedHybridBsgsDiag 3 1 1 3 2 1 ibk23 gk23 dpDH ct2).mask = 0 := by
    simp only [doubleHoistedHybridBsgsDiag, show ¬ (1 = 0 ∨ 2 = 0) by decide, ↓reduceIte,
      show (0 : ℕ) < 2 by decide, ↓reduceDIte, Fin.foldl_succ_last, Fin.foldl_zero,
      Fin.val_last, zero_mul, hybridRotStep, materializeCiphertext_eq, Ciphertext.mask_add,
      Ciphertext.mask_zero, zero_add]
    rw [show (Fin.last 0 : Fin 1) = 0 from rfl, show dpDH 0 ⟨0, by decide⟩ = 0 from rfl,
      show castPoly (q := 2) (0 : Negacyclic ℤ (2 ^ 0)) = 0 from map_zero _, zero_mul, zero_add,
      doubleHoistedBabyModDown, ite_eq_right (show ¬ (2 : ℕ) ≤ 1 by decide)]
    dsimp only
    rw [materializePoly_eq]
    ext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    refine modDown332_coeffs_zero _ ?_
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    simp only [Fin.val_last, Fin.val_castSucc, one_ne_zero, ↓reduceIte, materializeCiphertext_eq,
      Ciphertext.mask_add, Ciphertext.mask_zero, zero_add, Ciphertext.mulConst,
      negacyclic_mul_coeffs_zero_d1, Ciphertext.mapAut, hrot_id, keySwitchWith, Vector.get_ofFn,
      materializePoly_eq, Fin.sum_univ_one, ibk23, k23, Negacyclic.coeffs_neg, Pi.neg_apply,
      coeffs_mapPoly, Int.coe_castRingHom]
    rw [show (Fin.last 1 : Fin 2) = 1 from rfl,
      show (polyDecomp 1 1 ct2.mask 0).coeffs 0 = 1 by simp [coeffs_polyDecomp, ct2, ZMod.val_one]]
    decide
  have hl : (doubleHoistedHybridBsgsDiagResidues 1 3 1 1 3 2
      (List.ofFn fun j => kskResidues (ibk23 j)) (List.ofFn fun i => kskResidues (gk23 i))
      (List.ofFn fun i => List.ofFn fun j => List.ofFn (dpDH i j).coeffs)
      (ctResidues ct2)).1 = [1] := by decide +kernel
  have hr : (ctResidues (doubleHoistedHybridBsgsDiag 3 1 1 3 2 1 ibk23 gk23 dpDH ct2)).1 = [0] :=
    by simp [ctResidues, polyResidues, hdh]
  exact absurd (hl.symm.trans ((congrArg Prod.fst h).trans hr)) (by decide)

end Cslib.Crypto.RLWE.SlotBatching
