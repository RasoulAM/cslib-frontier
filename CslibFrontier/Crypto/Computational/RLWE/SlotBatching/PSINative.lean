/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.PSI

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
import CslibFrontier.Crypto.Computational.RLWE.BSGS.PolyEvalNative
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Native Residue Arithmetic for Packed BGV/BFV Private Set Intersection

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the matching
polynomial expansion, centered CRT plaintext packing, slot-varying baby-step/giant-step (BSGS)
polynomial evaluators, and single-chunk / partitioned `α`-chunk packed BGV and BFV private set
intersection (PSI) evaluators in `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/PSI.lean`
(background: [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [GentryHaleviSmart2012],
[SmartVercauteren2014]):

1. **Matching polynomial coefficients (`psiBinCoeffsResidues`) and centered slot packing
   (`psiSlotPlaintextResidues`)**: expands `r * ∏_{y ∈ bin} (X - y)` modulo `t` by folding over
   `bin.reverse`, and encodes each coefficient degree across the `2 × (2 ^ m / 2)` SIMD slots via
   `slotEncodeResidues` and `valMinAbsResidue`.
2. **Slot-varying BSGS evaluators (`slotPolyEvalBGVResidues`, `slotPolyEvalBFVResidues`)**:
   instantiate a shared private `slotBSGSWithResidues` core reusing `babyPowersWithResidues`,
   `mulRelinResidues`, `BFV.bfvMulResidues`, `ctMulConstResidues`, and `ctAddResidues`.
3. **Single-chunk and partitioned `α`-chunk packed PSI (`slotPSIBGVResidues`, `slotPSIBFVResidues`,
   `slotPSIPartitionedBGVResidues`, `slotPSIPartitionedBFVResidues`)**: compute each slot's
   matching polynomial once via `psiBinCoeffsResidues`, encode degrees `0, …, k * r - 1`, derive
   `d := 2 * masks.1.length`, and evaluate the shared BSGS core per chunk.

## Scope

All operations reuse `encCtResidues`, `encKeySwitchKeyResidues`, `encIntPolyList`, and
`encSlotMatrixResidues`, adding `encSlotBinsResidues` for the two-row bin matrix. Only `d` (on
standalone `slotPolyEvalBGVResidues` and `slotPolyEvalBFVResidues`), `k`, and `r` use unary
`encUnary`; `t`, `ζ`, `q`, `b`, `ℓ`, `masks`, `bins`, `chunks`, `rlk`, `cs`, and `ct` are binary.
The PSI evaluators derive `d := 2 * masks.1.length` from the binary slot matrix. Exact agreement
theorems state tight zero-collapse guards (`r ≠ 0 → (∃ y ∈ bin, y ≠ 0) → 0 < t` for
`psiBinCoeffsResidues_eq`, `d ≠ 0 → k ≠ 0 → r ≠ 0 → 0 < q` / `k ≠ 0 → r ≠ 0 → 0 < q` for BGV,
`d ≠ 0 → 1 < k → r ≠ 0 → 0 < q` / `1 < k → r ≠ 0 → 0 < q` for BFV, and `α ≠ 0 →` for partitioned
variants). Noise bounds, sender privacy, and computational security reductions live in separate
modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.encSlotBinsResidues`: binary encoding of a two-row slot bin
  matrix `List (List ℕ) × List (List ℕ)`.
* `Cslib.Crypto.RLWE.SlotBatching.psiBinCoeffsResidues`: native modulo-`t` expansion of
  `r * ∏_{y ∈ bin} (X - y)`.
* `Cslib.Crypto.RLWE.SlotBatching.psiSlotPlaintextResidues`: native centered CRT plaintext packing
  for degree `idx`.
* `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBFVResidues`: native slot-varying BSGS evaluators
  for BGV and BFV.
* `Cslib.Crypto.RLWE.SlotBatching.slotPSIBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIBFVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBFVResidues`: native single-chunk and
  partitioned `α`-chunk packed PSI evaluators.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.psiBinCoeffsResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.psiSlotPlaintextResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBGVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPolyEvalBFVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIBGVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIBFVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBGVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotPSIPartitionedBFVResidues_eq`: exact semantic equivalences
  on canonical residue projections under tight zero-collapse guards.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_psiBinCoeffsResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_psiSlotPlaintextResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotPolyEvalBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotPolyEvalBFVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotPSIBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotPSIBFVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotPSIPartitionedBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotPSIPartitionedBFVResidues`:
  unconditional `@[fun_prop]` uniform polynomial-time Turing machine certificates.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014 (conf. ITCS 2012, pp. 309–325).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Matching Polynomials and Centered CRT Slot Packing -/

/-- Binary encoding of a two-row slot bin matrix: the product of the two framed lists of framed
lists of binary natural residues. -/
abbrev encSlotBinsResidues : (List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))

/-- Native little-endian modulo-`t` coefficient list of `r * ∏_{y ∈ bin} (X - y)`. -/
@[expose] def psiBinCoeffsResidues (t r : ℕ) (bin : List ℕ) : List ℕ :=
  bin.reverse.foldl (fun cs y =>
    List.zipWith (fun a b => (a + b) % t) (0 :: cs)
      (cs.map (fun c => ((t - y % t) * c) % t) ++ [0])) [r % t]

/-- Native centered CRT plaintext polynomial encoding the degree-`idx` coefficient of every SIMD
slot's matching polynomial via `psiBinCoeffsResidues`, `slotEncodeResidues`, and `valMinAbsResidue`
(pairing each row with `List.zip`, so a short `bins` row truncates). -/
@[expose] def psiSlotPlaintextResidues (t ζ : ℕ) (masks : List ℕ × List ℕ)
    (bins : List (List ℕ) × List (List ℕ)) (idx : ℕ) : List ℤ :=
  let row0 := (masks.1.zip bins.1).map fun p => (psiBinCoeffsResidues t p.1 p.2).getD idx 0
  let row1 := (masks.2.zip bins.2).map fun p => (psiBinCoeffsResidues t p.1 p.2).getD idx 0
  (slotEncodeResidues t ζ (row0, row1)).map (valMinAbsResidue t)

private def psiListMulXSubResidues (t y : ℕ) (cs : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + b) % t) (0 :: cs)
    (cs.map (fun c => ((t - y % t) * c) % t) ++ [0])

private def slotPSICoeffsResidues (t ζ k r : ℕ) (masks : List ℕ × List ℕ)
    (bins : List (List ℕ) × List (List ℕ)) : List (List ℤ) :=
  let c0 := (masks.1.zip bins.1).map fun p => psiBinCoeffsResidues t p.1 p.2
  let c1 := (masks.2.zip bins.2).map fun p => psiBinCoeffsResidues t p.1 p.2
  (List.range (k * r)).map fun idx =>
    (slotEncodeResidues t ζ (c0.map fun p => p.getD idx 0, c1.map fun p => p.getD idx 0)).map
      (valMinAbsResidue t)

/-! ### 2. Native Slot-Varying BSGS and Packed PSI Evaluators -/

private def slotChunkStep (d q base : ℕ) (cs : List (List ℤ))
    (baby : List (List ℕ × List ℕ)) (acc : List ℕ × List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then (List.replicate d 0, List.replicate d 0)
  else ctAddResidues q acc (ctMulConstResidues d q
    ((cs.getD (base + i) []).map fun c => (c % (q : ℤ)).toNat)
    (baby.getD i (List.replicate d 0, List.replicate d 0)))

private def slotChunkResidues (d q k base : ℕ) (cs : List (List ℤ))
    (baby : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  (List.range k).foldl (slotChunkStep d q base cs baby) (List.replicate d 0, List.replicate d 0)

private def slotBSGSWithResidues (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (oneConst d q k r : ℕ) (cs : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  if d = 0 || q = 0 || k = 0 || r = 0 then zero
  else if r = 1 then
    slotChunkResidues d q k 0 cs
      (babyPowersWithResidues mulRes oneConst d q (k - 1) ct).reverse
  else
    let baby := (babyPowersWithResidues mulRes oneConst d q k ct).reverse
    let giant := (babyPowersWithResidues mulRes oneConst d q (r - 1) (baby.getD k zero)).reverse
    (List.range (r - 1)).foldl (fun acc j =>
      ctAddResidues q acc (mulRes (giant.getD (j + 1) zero)
        (slotChunkResidues d q k ((j + 1) * k) cs baby)))
      (slotChunkResidues d q k 0 cs baby)

/-- Native residue-list slot-varying BSGS polynomial evaluator over BGV ciphertexts. -/
def slotPolyEvalBGVResidues (d q b ℓ k r : ℕ) (rlk : List (List ℕ × List ℕ))
    (cs : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotBSGSWithResidues (mulRelinResidues d q b ℓ rlk) 1 d q k r cs ct

/-- Native residue-list slot-varying BSGS polynomial evaluator over BFV ciphertexts. -/
def slotPolyEvalBFVResidues (d t q b ℓ k r : ℕ) (rlk : List (List ℕ × List ℕ))
    (cs : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotBSGSWithResidues (BFV.bfvMulResidues d t q b ℓ rlk) (q / t * (1 % t)) d q k r cs ct

/-- Native single-chunk packed BGV PSI evaluator, deriving `d := 2 * masks.1.length` and computing
each slot's matching polynomial once before encoding degree slices `0, …, k * r - 1`. -/
def slotPSIBGVResidues (t ζ q b ℓ k r : ℕ) (rlk : List (List ℕ × List ℕ))
    (masks : List ℕ × List ℕ) (bins : List (List ℕ) × List (List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotPolyEvalBGVResidues (2 * masks.1.length) q b ℓ k r rlk
    (slotPSICoeffsResidues t ζ k r masks bins) ct

/-- Native single-chunk packed BFV PSI evaluator, deriving `d := 2 * masks.1.length` and computing
each slot's matching polynomial once before encoding degree slices `0, …, k * r - 1`. -/
def slotPSIBFVResidues (t ζ q b ℓ k r : ℕ) (rlk : List (List ℕ × List ℕ))
    (masks : List ℕ × List ℕ) (bins : List (List ℕ) × List (List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotPolyEvalBFVResidues (2 * masks.1.length) t q b ℓ k r rlk
    (slotPSICoeffsResidues t ζ k r masks bins) ct

/-- Native partitioned `α`-chunk packed BGV PSI evaluator mapping across `masksList.zip chunksList`.
-/
def slotPSIPartitionedBGVResidues (t ζ q b ℓ k r : ℕ) (rlk : List (List ℕ × List ℕ))
    (masksList : List (List ℕ × List ℕ)) (chunksList : List (List (List ℕ) × List (List ℕ)))
    (ct : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  (masksList.zip chunksList).map fun p => slotPSIBGVResidues t ζ q b ℓ k r rlk p.1 p.2 ct

/-- Native partitioned `α`-chunk packed BFV PSI evaluator mapping across `masksList.zip chunksList`.
-/
def slotPSIPartitionedBFVResidues (t ζ q b ℓ k r : ℕ) (rlk : List (List ℕ × List ℕ))
    (masksList : List (List ℕ × List ℕ)) (chunksList : List (List (List ℕ) × List (List ℕ)))
    (ct : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  (masksList.zip chunksList).map fun p => slotPSIBFVResidues t ζ q b ℓ k r rlk p.1 p.2 ct

/-! ### 3. Exact Semantic Equivalences -/

private theorem psiListMulXSubResidues_eq {t : ℕ} (ht : 0 < t) (y : ℕ) (cs : List (ZMod t))
    (hcs : cs ≠ []) :
    psiListMulXSubResidues t y (cs.map ZMod.val) =
      (psiListMulXSub (y : ZMod t) cs).map ZMod.val := by
  have : NeZero t := ⟨ht.ne'⟩
  have hz : ∀ (d : ZMod t) (xs : List (ZMod t)),
      List.zipWith (fun a b => (a + b) % t) (d.val :: xs.map ZMod.val)
        (xs.map (fun c => ((t - y % t) * c.val) % t) ++ [0]) =
      (List.zipWith (· + ·) (d :: xs) (xs.map (-(y : ZMod t) * ·) ++ [0])).map ZMod.val := by
    intro d xs
    induction xs generalizing d with
    | nil => simp [Nat.mod_eq_of_lt (ZMod.val_lt d)]
    | cons x xs ih =>
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons]
      refine congrArg₂ List.cons ?_ (ih x)
      rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ ht)]
      exact congrArg ZMod.val (by
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_mul,
          Nat.cast_sub (Nat.mod_lt y ht).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
          ZMod.natCast_zmod_val])
  cases cs with
  | nil => exact absurd rfl hcs
  | cons c rest =>
    simpa [psiListMulXSubResidues, psiListMulXSub, List.map_map, Function.comp_def] using
      hz 0 (c :: rest)

/-- `psiBinCoeffsResidues t r bin` agrees with `(psiBinCoeffs (r : ZMod t) (bin.map Nat.cast)).map
ZMod.val` for all `t, r : ℕ` and `bin : List ℕ` with `r ≠ 0 → (∃ y ∈ bin, y ≠ 0) → 0 < t`. -/
theorem psiBinCoeffsResidues_eq {t : ℕ} (r : ℕ) (bin : List ℕ)
    (ht : r ≠ 0 → (∃ y ∈ bin, y ≠ 0) → 0 < t) :
    psiBinCoeffsResidues t r bin =
      (psiBinCoeffs (r : ZMod t) (bin.map (Nat.cast : ℕ → ZMod t))).map ZMod.val := by
  change bin.reverse.foldl (fun cs y => psiListMulXSubResidues t y cs) [r % t] = _
  have hz0 {β : Type} [AddZeroClass β] (l : List β) :
      List.zipWith (· + ·) l (List.replicate l.length 0) = l := by
    induction l <;> simp_all [List.replicate_succ]
  have hz {β : Type} [AddZeroClass β] (l : List β) (f : β → β) (hf : ∀ x ∈ l, f x = 0) :
      List.zipWith (· + ·) (0 :: l) (l.map f ++ [0]) = 0 :: l := by
    rw [List.map_eq_replicate_iff.mpr hf, ← List.replicate_succ']
    simpa only [List.length_cons, List.length_replicate] using hz0 (0 :: l)
  have hfr : ∀ ys : List ℕ, psiBinCoeffs (r : ZMod t) (ys.map (Nat.cast : ℕ → ZMod t)) =
      ys.foldr (fun y cs => psiListMulXSub (Nat.cast (R := ZMod t) y) cs) [(r : ZMod t)] := by
    intro ys
    induction ys <;> simp_all [psiBinCoeffs]
  have hfold : ∀ (ys : List ℕ), (∀ y ∈ ys, y ∈ bin.reverse) →
      ∀ (acc : List (ZMod t)), acc ≠ [] → (r = 0 → ∀ v ∈ acc, v = 0) →
        ys.foldl (fun cs y => psiListMulXSubResidues t y cs) (acc.map ZMod.val) =
          (ys.foldl (fun cs y => psiListMulXSub (Nat.cast (R := ZMod t) y) cs) acc).map
            ZMod.val := fun ys => by
    induction ys with
    | nil => exact fun _ _ _ _ => rfl
    | cons y ys ih =>
      intro hsub acc hne hacc0
      obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hstep : psiListMulXSubResidues t y ((c :: rest).map ZMod.val) =
          (psiListMulXSub (Nat.cast (R := ZMod t) y) (c :: rest)).map ZMod.val := by
        by_cases ht0 : t = 0
        · subst ht0
          have hvy : ∀ v ∈ c :: rest, y = 0 ∨ v = 0 := fun v hv => by
            by_cases hr0 : r = 0
            · exact Or.inr (hacc0 hr0 v hv)
            · exact Or.inl (by_contra fun h =>
                (ht hr0 ⟨y, List.mem_reverse.mp (hsub y List.mem_cons_self), h⟩).false)
          have hR := hz ((c :: rest).map ZMod.val) (fun a => ((0 - y % 0) * a) % 0) fun _ ha => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
            rcases hvy v hv with rfl | rfl <;> simp
          have hS := hz (c :: rest) (fun a => -(y : ZMod 0) * a) fun v hv => by
            rcases hvy v hv with rfl | rfl <;> simp
          change List.zipWith (fun a b => (a + b) % 0) (0 :: (c :: rest).map ZMod.val) _ =
            (List.zipWith (· + ·) (0 :: c :: rest) _).map ZMod.val
          simp only [Nat.mod_zero] at hR ⊢
          rw [hR, hS]
          rfl
        · exact psiListMulXSubResidues_eq (Nat.pos_of_ne_zero ht0) y (c :: rest) (by simp)
      rw [List.foldl_cons, List.foldl_cons, hstep]
      refine ih (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) _ (by simp [psiListMulXSub])
        fun hr0 v hv => ?_
      rw [show psiListMulXSub (Nat.cast (R := ZMod t) y) (c :: rest) = 0 :: c :: rest from
        hz (c :: rest) _ fun w hw => by simp [hacc0 hr0 w hw]] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · exact hacc0 hr0 v hv
  rw [show [r % t] = [(r : ZMod t)].map ZMod.val by simp [ZMod.val_natCast],
    hfold bin.reverse (fun _ h => h) [(r : ZMod t)] (by simp)
      (fun hr0 _ hv => by simp [hr0, List.mem_singleton.mp hv]), List.foldl_reverse, hfr]

/-- `psiSlotPlaintextResidues` agrees with `List.ofFn (psiSlotPlaintext hm ζ hprim masks bins
idx).coeffs` for all `idx : ℕ` (no extra hypotheses beyond `[Fact t.Prime]`, `hm`, `hprim`). -/
theorem psiSlotPlaintextResidues_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (idx : ℕ) :
    psiSlotPlaintextResidues t ζ.val (slotMatrixResidues masks)
      (List.ofFn fun col => (bins 0 col).map ZMod.val,
        List.ofFn fun col => (bins 1 col).map ZMod.val) idx =
      List.ofFn (psiSlotPlaintext hm ζ hprim masks bins idx).coeffs := by
  have htpos : 0 < t := (Fact.out : t.Prime).pos
  have : NeZero t := ⟨htpos.ne'⟩
  have hrow (row : Fin 2) :
      (((List.ofFn fun c : Fin (2 ^ m / 2) => (masks row c).val).zip
          (List.ofFn fun c : Fin (2 ^ m / 2) => (bins row c).map ZMod.val)).map fun p =>
        (psiBinCoeffsResidues t p.1 p.2).getD idx 0) =
      List.ofFn fun col : Fin (2 ^ m / 2) =>
        ((psiBinCoeffs (masks row col) (bins row col)).getD idx 0).val := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun col => ?_
    simpa only [Function.comp_apply, psiBinCoeffsResidues_eq _ _ (fun _ _ => htpos),
      ZMod.natCast_zmod_val, List.map_map, Function.comp_def, List.map_id', ZMod.val_zero] using
      (List.getD_map (psiBinCoeffs (masks row col) (bins row col)) 0 ZMod.val (n := idx))
  dsimp only [psiSlotPlaintextResidues, slotMatrixResidues, psiSlotPlaintext]
  simp only [hrow 0, hrow 1]
  have hmat :
      (List.ofFn fun col : Fin (2 ^ m / 2) =>
          ((psiBinCoeffs (masks 0 col) (bins 0 col)).getD idx 0).val,
        List.ofFn fun col : Fin (2 ^ m / 2) =>
          ((psiBinCoeffs (masks 1 col) (bins 1 col)).getD idx 0).val) =
        slotMatrixResidues fun row col =>
          (psiBinCoeffs (masks row col) (bins row col)).getD idx 0 := rfl
  rw [hmat, slotEncodeResidues_eq hm ζ hprim, polyResidues, List.map_ofFn]
  exact congrArg List.ofFn <| funext fun i => by
    simp only [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly]

private theorem ctResidues_one_bgv {d q : ℕ} (hd : d ≠ 0) :
    ctResidues (⟨0, 1⟩ : Ciphertext d q) =
      (List.replicate d 0, (1 % q) :: List.replicate (d - 1) 0) := by
  refine Prod.ext polyResidues_zero ?_
  cases d with
  | zero => exact absurd rfl hd
  | succ d =>
    refine List.ext_getElem (by simp [ctResidues, polyResidues]) fun i _ _ => ?_
    cases i <;> simp [ctResidues, polyResidues, Negacyclic.coeffs_one, ZMod.val_one_eq_one_mod]

private theorem ctResidues_trivialCt_one_bfv {d t q : ℕ} (hd : d ≠ 0) :
    ctResidues (BFV.trivialCt t (q := q) (BFV.plainLift (1 : Negacyclic (ZMod t) d))) =
      (List.replicate d 0, (q / t * (1 % t) % q) :: List.replicate (d - 1) 0) := by
  cases d with
  | zero => exact absurd rfl hd
  | succ d =>
    have hpl : List.ofFn (BFV.plainLift (1 : Negacyclic (ZMod t) (d + 1))).coeffs =
        ((1 % t : ℕ) : ℤ) :: List.replicate d (0 : ℤ) :=
      List.ext_getElem (by simp) fun i _ _ => by
        cases i <;> simp [BFV.coeffs_plainLift, Negacyclic.coeffs_one, ZMod.val_one_eq_one_mod]
    rw [← BFV.bfvTrivialCtResidues_eq, hpl]
    refine Prod.ext rfl (List.ext_getElem (by simp [BFV.bfvTrivialCtResidues]) fun i _ _ => ?_)
    cases i with
    | zero =>
      simp only [BFV.bfvTrivialCtResidues, List.getElem_map, List.getElem_range,
        List.getElem_cons_zero, List.getD_cons_zero]
      rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
    | succ i =>
      simp [BFV.bfvTrivialCtResidues, List.getD_eq_getElem?_getD,
        List.getElem?_getD_replicate_default_eq]

private theorem babyOf_eq_powTableVec_reverse {α : Type*} (mul : α → α → α) (one x : α) :
    ∀ n, Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith.babyOf mul one x n =
      (powTableVec mul one x n).toList.reverse
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := babyOf_eq_powTableVec_reverse mul one x (n + 1)
    set p := powTableVec mul one x (n + 1)
    have hget (j : ℕ) (hj : j ≤ n + 1) :
        (Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith.babyOf mul one x (n + 1)).getD
          (n + 1 - j) one = p[j]'(by omega) := by
      have hlt : n + 1 - j < p.toList.reverse.length := by
        simp only [List.length_reverse, p.length_toList]
        omega
      rw [ih, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [List.getElem_reverse, p.length_toList, Vector.getElem_toList, Nat.add_sub_cancel,
        Nat.sub_sub_self hj]
    change mul
        ((Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith.babyOf mul one x (n + 1)).getD
          (n + 1 - (n + 2) / 2) one)
        ((Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith.babyOf mul one x (n + 1)).getD
          (n + 1 - (n + 2 - (n + 2) / 2)) one) ::
      Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith.babyOf mul one x (n + 1) =
      (p.push _).toList.reverse
    rw [Vector.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
      hget _ (by omega), hget _ (by omega), ih]

private theorem slotChunkResidues_eq {d q m k base : ℕ} (hd : d ≠ 0) (hq : 0 < q) (hkm : k ≤ m)
    (cs : ℕ → Negacyclic ℤ d) (csRes : List (List ℤ))
    (hcs : ∀ i < k, csRes.getD (base + i) [] = List.ofFn (cs (base + i)).coeffs)
    (baby : Vector (Ciphertext d q) m) :
    slotChunkResidues d q k base csRes (baby.toList.map ctResidues) =
      ctResidues (Fin.foldl k (fun acc i => materializeCiphertext
        (acc + slotPlainMul (cs (base + i.val)) (baby[i.val]'(by omega)))) 0) := by
  have : NeZero q := ⟨hq.ne'⟩
  suffices hs : ∀ n (hn : n ≤ k),
      (List.range n).foldl (slotChunkStep d q base csRes (baby.toList.map ctResidues))
        (ctResidues (0 : Ciphertext d q)) =
      ctResidues (Fin.foldl n (fun acc i => materializeCiphertext
        (acc + slotPlainMul (cs (base + i.val)) (baby[i.val]'(by omega)))) 0) by
    simpa only [slotChunkResidues, ctResidues_zero] using hs k le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : (baby.toList.map ctResidues).getD n (List.replicate d 0, List.replicate d 0) =
        ctResidues (baby[n]'(by omega)) := by
      have hn' : n < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hn.trans hkm)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa [baby.length_toList] using hn'),
        Option.getD_some, List.getElem_map, Vector.getElem_toList]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      Fin.foldl_succ_last]
    simp only [slotChunkStep, hd, hq.ne', decide_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hcs n (by omega), intResidues_castPoly (fun _ => hq), hb, ctMulConstResidues_eq,
      ctAddResidues_eq, materializeCiphertext_eq, slotPlainMul, Ciphertext.mulConst,
      Fin.val_last, Fin.val_castSucc]

private theorem slotBSGSWithResidues_eq {d q k r : ℕ} (hd : d ≠ 0) (hq : 0 < q)
    (hk : k ≠ 0) (hr : r ≠ 0) (mul : Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (mulRes : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hmul : ∀ x y, mulRes (ctResidues x) (ctResidues y) = ctResidues (mul x y))
    (one : Ciphertext d q) (oneConst : ℕ)
    (hone : ctResidues one = (List.replicate d 0, (oneConst % q) :: List.replicate (d - 1) 0))
    (cs : ℕ → Negacyclic ℤ d) (ct : Ciphertext d q) :
    slotBSGSWithResidues mulRes oneConst d q k r
      (List.ofFn fun idx : Fin (k * r) => List.ofFn (cs idx).coeffs) (ctResidues ct) =
      ctResidues (slotBSGSWith (fun x y => materializeCiphertext (x + y))
        (fun x y => materializeCiphertext (mul x y)) slotPlainMul 0 one k r cs ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  set csRes := List.ofFn fun idx : Fin (k * r) => List.ofFn (cs idx).coeffs
  set mulM := fun x y : Ciphertext d q => materializeCiphertext (mul x y)
  have hrev (c : Ciphertext d q) (n : ℕ) :
      (babyPowersWithResidues mulRes oneConst d q n (ctResidues c)).reverse =
        (powTableVec mulM one c n).toList.map ctResidues := by
    rw [babyPowersWithResidues_eq (fun _ => hq) mul mulRes (fun _ _ => hmul)
      one oneConst (fun _ => hone) c n, ← List.map_reverse, babyOf_eq_powTableVec_reverse,
      List.reverse_reverse]
  have hcs (base : ℕ) (hb : base + k ≤ k * r) (i : ℕ) (hi : i < k) :
      csRes.getD (base + i) [] = List.ofFn (cs (base + i)).coeffs :=
    List.getD_ofFn_of_lt (fun idx : Fin (k * r) => List.ofFn (cs idx).coeffs) (by omega) []
  have hget {n : ℕ} (v : Vector (Ciphertext d q) (n + 1)) (j : ℕ) (hj : j ≤ n) :
      (v.toList.map ctResidues).getD j (List.replicate d 0, List.replicate d 0) =
        ctResidues (v[j]'(Nat.lt_succ_of_le hj)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hj) (by simp [v.length_toList])),
      Option.getD_some, List.getElem_map, Vector.getElem_toList]
  rw [slotBSGSWithResidues, ite_eq_right (by simp [hd, hq.ne', hk, hr])]
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [↓reduceIte, slotBSGSWith, Nat.succ_ne_zero, or_self, Nat.succ_sub_one, ↓reduceDIte]
    rw [hrev ct k']
    simpa only [zero_add] using
      slotChunkResidues_eq hd hq le_rfl cs csRes (hcs 0 (by omega)) (powTableVec mulM one ct k')
  · simp only [hr1, ↓reduceIte, slotBSGSWith, hk, hr, or_self, ↓reduceDIte]
    set baby := powTableVec mulM one ct k
    set giant := powTableVec mulM one baby[k] (r - 1)
    rw [hrev ct k, hget baby k le_rfl, hrev baby[k] (r - 1)]
    suffices hfold : ∀ m (hm : m ≤ r - 1), (List.range m).foldl (fun acc j => ctAddResidues q acc
      (mulRes ((giant.toList.map ctResidues).getD (j + 1) (List.replicate d 0, List.replicate d 0))
        (slotChunkResidues d q k ((j + 1) * k) csRes (baby.toList.map ctResidues))))
      (slotChunkResidues d q k 0 csRes (baby.toList.map ctResidues)) =
      ctResidues (Fin.foldl m (fun acc j => materializeCiphertext (acc + mulM
        (giant[j.val + 1]'(by omega)) (Fin.foldl k (fun a i => materializeCiphertext
          (a + slotPlainMul (cs ((j.val + 1) * k + i.val)) (baby[i.val]'(by omega)))) 0)))
        (Fin.foldl k (fun a i => materializeCiphertext
          (a + slotPlainMul (cs (0 * k + i.val)) (baby[i.val]'(by omega)))) 0)) from
      hfold (r - 1) le_rfl
    intro m hm
    induction m with
    | zero =>
      simpa [zero_mul] using slotChunkResidues_eq hd hq (Nat.le_succ k) cs csRes
        (hcs 0 (by simpa using Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hr))) baby
    | succ m ih =>
      have hm_le : (m + 1) * k + k ≤ k * r := calc
        (m + 1) * k + k = k * (m + 2) := by ring
        _ ≤ k * r := Nat.mul_le_mul_left k (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        Fin.foldl_succ_last, hget giant (m + 1) (by omega),
        slotChunkResidues_eq hd hq (Nat.le_succ k) cs csRes (hcs ((m + 1) * k) hm_le) baby,
        hmul, ctAddResidues_eq, materializeCiphertext_eq]
      simp only [Fin.val_castSucc, Fin.val_last, mulM, materializeCiphertext_eq]

/-- `slotPolyEvalBGVResidues` agrees with `ctResidues (slotPolyEvalBGV ...)` for all
`d, q, b, ℓ, k, r : ℕ` with `d ≠ 0 → k ≠ 0 → r ≠ 0 → 0 < q`. -/
theorem slotPolyEvalBGVResidues_eq {d q ℓ : ℕ} (b k r : ℕ)
    (hq : d ≠ 0 → k ≠ 0 → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (cs : ℕ → Negacyclic ℤ d) (ct : Ciphertext d q) :
    slotPolyEvalBGVResidues d q b ℓ k r (kskResidues rlk)
      (List.ofFn fun idx : Fin (k * r) => List.ofFn (cs idx).coeffs) (ctResidues ct) =
      ctResidues (slotPolyEvalBGV b ℓ rlk k r cs ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [slotPolyEvalBGVResidues, slotBSGSWithResidues, ctResidues, polyResidues]
  by_cases hkr : k = 0 ∨ r = 0
  · rcases hkr with rfl | rfl <;>
      simp [slotPolyEvalBGVResidues, slotBSGSWithResidues, slotPolyEvalBGV, slotBSGSWith,
        ctResidues_zero]
  push Not at hkr
  have : NeZero q := ⟨(hq hd hkr.1 hkr.2).ne'⟩
  exact slotBSGSWithResidues_eq hd (hq hd hkr.1 hkr.2) hkr.1 hkr.2 (mulRelin b ℓ rlk)
    (mulRelinResidues d q b ℓ (kskResidues rlk)) (mulRelinResidues_eq b rlk)
    ⟨0, 1⟩ 1 (ctResidues_one_bgv hd) cs ct

private theorem bfvMul_zero_q0 {d t b ℓ : ℕ} (rlk : KeySwitchKey d 0 ℓ) (x y : Ciphertext d 0) :
    BFV.mul t b ℓ rlk x y = 0 := by
  have h0 (p : Negacyclic ℤ d) : castPoly (q := 0) (roundScalePoly t 0 p) = 0 :=
    Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
  have hpd (j : Fin ℓ) : polyDecomp b ℓ (0 : Negacyclic (ZMod 0) d) j = 0 :=
    Negacyclic.ext <| funext fun _ => by simp [polyDecomp]
  ext i <;> simp [BFV.mul, BFV.tensorMul, BFV.tensorMulInt, QuadCiphertext.map, relin, keySwitch,
    keySwitchWith, h0, hpd]

private theorem slotPolyEvalBFV_k1_q0 {d t b ℓ r : ℕ} (hr : r ≠ 0)
    (rlk : KeySwitchKey d 0 ℓ) (cs : ℕ → Negacyclic ℤ d) (ct : Ciphertext d 0) :
    slotPolyEvalBFVResidues d t 0 b ℓ 1 r (kskResidues rlk)
      (List.ofFn fun idx : Fin (1 * r) => List.ofFn (cs idx).coeffs) (ctResidues ct) =
      ctResidues (slotPolyEvalBFV t b ℓ rlk 1 r cs ct) := by
  have hz0 : BFV.trivialCt t (q := 0) (0 : Negacyclic ℤ d) = 0 := by ext i <;> simp [BFV.trivialCt]
  have hz1 : BFV.trivialCt t (q := 0) (BFV.plainLift (1 : Negacyclic (ZMod t) d)) = 0 := by
    ext i <;> simp [BFV.trivialCt, BFV.delta]
  have hpm0 (p : Negacyclic ℤ d) : slotPlainMul p (0 : Ciphertext d 0) = 0 := by
    ext i <;> simp [slotPlainMul, materializeCiphertext_eq]
  rw [show slotPolyEvalBFVResidues d t 0 b ℓ 1 r (kskResidues rlk) _ (ctResidues ct) =
      ctResidues (0 : Ciphertext d 0) by
        simp [slotPolyEvalBFVResidues, slotBSGSWithResidues, ctResidues_zero],
    slotPolyEvalBFV, slotBSGSWith, hz0, hz1]
  refine congrArg ctResidues (Eq.symm ?_)
  by_cases hr1 : r = 1
  · subst hr1
    simp only [one_ne_zero, or_self, ↓reduceDIte, Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last,
      materializeCiphertext_eq]
    rw [show (powTableVec (fun x y => BFV.mul t b ℓ rlk x y) 0 ct (1 - 1))[0] = 0 from rfl, hpm0]
    exact Ciphertext.ext (add_zero _) (add_zero _)
  · simp only [one_ne_zero, hr, or_self, hr1, ↓reduceDIte, materializeCiphertext_eq]
    set baby := powTableVec (fun x y => BFV.mul t b ℓ rlk x y) 0 ct 1
    have hch (j : ℕ) : Fin.foldl 1 (fun a i =>
        a + slotPlainMul (cs (j * 1 + i.val)) (baby[i.val]'(by omega))) 0 = 0 := by
      rw [Fin.foldl_succ_last, Fin.foldl_zero]
      simp only [Fin.val_last, show baby[0] = 0 from rfl, hpm0]
      exact Ciphertext.ext (add_zero _) (add_zero _)
    suffices hfold : ∀ m (hm : m ≤ r - 1),
        Fin.foldl m (fun acc j => acc + BFV.mul t b ℓ rlk
          ((powTableVec (fun x y => BFV.mul t b ℓ rlk x y) 0 baby[1] (r - 1))[j.val + 1]'(by
            omega))
          (Fin.foldl 1 (fun a i => a + slotPlainMul (cs ((j.val + 1) * 1 + i.val))
            (baby[i.val]'(by omega))) 0)) 0 = 0 by
      rw [hch 0]
      exact hfold (r - 1) le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), bfvMul_zero_q0]
      exact Ciphertext.ext (add_zero _) (add_zero _)

/-- `slotPolyEvalBFVResidues` agrees with `ctResidues (slotPolyEvalBFV ...)` for all
`d, t, q, b, ℓ, k, r : ℕ` with `d ≠ 0 → 1 < k → r ≠ 0 → 0 < q` (at `k = 1, q = 0`, BFV's unit
ciphertext and multiplication both collapse to zero). -/
theorem slotPolyEvalBFVResidues_eq {d t q ℓ : ℕ} (b k r : ℕ)
    (hq : d ≠ 0 → 1 < k → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey d q ℓ) (cs : ℕ → Negacyclic ℤ d) (ct : Ciphertext d q) :
    slotPolyEvalBFVResidues d t q b ℓ k r (kskResidues rlk)
      (List.ofFn fun idx : Fin (k * r) => List.ofFn (cs idx).coeffs) (ctResidues ct) =
      ctResidues (slotPolyEvalBFV t b ℓ rlk k r cs ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [slotPolyEvalBFVResidues, slotBSGSWithResidues, ctResidues, polyResidues]
  have hz0 : BFV.trivialCt t (q := q) (0 : Negacyclic ℤ d) = 0 := by ext i <;> simp [BFV.trivialCt]
  by_cases hkr : k = 0 ∨ r = 0
  · rcases hkr with rfl | rfl <;>
      simp [slotPolyEvalBFVResidues, slotBSGSWithResidues, slotPolyEvalBFV, slotBSGSWith, hz0,
        ctResidues_zero]
  push Not at hkr
  by_cases h10 : k = 1 ∧ q = 0
  · rcases h10 with ⟨rfl, rfl⟩
    exact slotPolyEvalBFV_k1_q0 hkr.2 rlk cs ct
  have hqpos : 0 < q := by
    by_cases hk1 : k = 1
    · exact Nat.pos_of_ne_zero fun hq0 => h10 ⟨hk1, hq0⟩
    · exact hq hd (by omega) hkr.2
  rw [slotPolyEvalBFV, hz0]
  exact slotBSGSWithResidues_eq hd hqpos hkr.1 hkr.2 (BFV.mul t b ℓ rlk)
    (BFV.bfvMulResidues d t q b ℓ (kskResidues rlk)) (BFV.bfvMulResidues_eq rlk)
    (BFV.trivialCt t (q := q) (BFV.plainLift (1 : Negacyclic (ZMod t) d))) (q / t * (1 % t))
    (ctResidues_trivialCt_one_bfv hd) cs ct

private theorem slotPSICoeffsResidues_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (k r : ℕ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t)) :
    slotPSICoeffsResidues t ζ.val k r (slotMatrixResidues masks)
      (List.ofFn fun col => (bins 0 col).map ZMod.val,
        List.ofFn fun col => (bins 1 col).map ZMod.val) =
      List.ofFn fun idx : Fin (k * r) =>
        List.ofFn (psiSlotPlaintext hm ζ hprim masks bins idx).coeffs := by
  dsimp only [slotPSICoeffsResidues]
  simp only [slotMatrixResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun idx => ?_
  rw [← psiSlotPlaintextResidues_eq hm ζ hprim masks bins idx.val]
  simp only [psiSlotPlaintextResidues, slotMatrixResidues, List.map_map, Function.comp_def]

/-- `slotPSIBGVResidues` agrees with `ctResidues (slotPSIBGV ...)` whenever `k ≠ 0 → r ≠ 0 → 0 < q`.
-/
theorem slotPSIBGVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b k r : ℕ) (hq : k ≠ 0 → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) :
    slotPSIBGVResidues t ζ.val q b ℓ k r (kskResidues rlk) (slotMatrixResidues masks)
      (List.ofFn fun col => (bins 0 col).map ZMod.val,
        List.ofFn fun col => (bins 1 col).map ZMod.val) (ctResidues ct) =
      ctResidues (slotPSIBGV hm ζ hprim b ℓ rlk k r masks bins ct) := by
  dsimp only [slotPSIBGVResidues, slotPSIBGV]
  rw [show 2 * (slotMatrixResidues masks).1.length = 2 ^ m by
        simp [slotMatrixResidues,
          Nat.mul_div_cancel' (dvd_pow_self 2 (Nat.zero_lt_of_lt hm).ne')],
    slotPSICoeffsResidues_eq hm ζ hprim k r masks bins]
  exact slotPolyEvalBGVResidues_eq b k r (fun _ hk hr => hq hk hr) rlk _ ct

/-- `slotPSIBFVResidues` agrees with `ctResidues (slotPSIBFV ...)` whenever `1 < k → r ≠ 0 → 0 < q`.
-/
theorem slotPSIBFVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b k r : ℕ) (hq : 1 < k → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (masks : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (bins : Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) :
    slotPSIBFVResidues t ζ.val q b ℓ k r (kskResidues rlk) (slotMatrixResidues masks)
      (List.ofFn fun col => (bins 0 col).map ZMod.val,
        List.ofFn fun col => (bins 1 col).map ZMod.val) (ctResidues ct) =
      ctResidues (slotPSIBFV hm ζ hprim b ℓ rlk k r masks bins ct) := by
  dsimp only [slotPSIBFVResidues, slotPSIBFV]
  rw [show 2 * (slotMatrixResidues masks).1.length = 2 ^ m by
        simp [slotMatrixResidues,
          Nat.mul_div_cancel' (dvd_pow_self 2 (Nat.zero_lt_of_lt hm).ne')],
    slotPSICoeffsResidues_eq hm ζ hprim k r masks bins]
  exact slotPolyEvalBFVResidues_eq b k r (fun _ hk hr => hq hk hr) rlk _ ct

private theorem slotPSIPartitioned_eq {m t q α : ℕ}
    (fRes : List ℕ × List ℕ → List (List ℕ) × List (List ℕ) → List ℕ × List ℕ → List ℕ × List ℕ)
    (f : (Fin 2 → Fin (2 ^ m / 2) → ZMod t) → (Fin 2 → Fin (2 ^ m / 2) → List (ZMod t)) →
      Ciphertext (2 ^ m) q → Ciphertext (2 ^ m) q)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q)
    (hf : ∀ c : Fin α, fRes (slotMatrixResidues (masks c))
        (List.ofFn fun col => (chunks c 0 col).map ZMod.val,
          List.ofFn fun col => (chunks c 1 col).map ZMod.val) (ctResidues ct) =
      ctResidues (f (masks c) (chunks c) ct)) :
    ((List.ofFn fun c => slotMatrixResidues (masks c)).zip
      (List.ofFn fun c => (List.ofFn fun col => (chunks c 0 col).map ZMod.val,
        List.ofFn fun col => (chunks c 1 col).map ZMod.val))).map
      (fun p => fRes p.1 p.2 (ctResidues ct)) =
    (Vector.ofFn fun c => f (masks c) (chunks c) ct).toList.map ctResidues := by
  rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Vector.toList_ofFn, List.map_ofFn]
  exact congrArg List.ofFn <| funext hf

/-- `slotPSIPartitionedBGVResidues` agrees with `(slotPSIPartitionedBGV ...).toList.map ctResidues`
whenever `α ≠ 0 → k ≠ 0 → r ≠ 0 → 0 < q`. -/
theorem slotPSIPartitionedBGVResidues_eq {m t q α ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b k r : ℕ)
    (hq : α ≠ 0 → k ≠ 0 → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) :
    slotPSIPartitionedBGVResidues t ζ.val q b ℓ k r (kskResidues rlk)
      (List.ofFn fun c => slotMatrixResidues (masks c))
      (List.ofFn fun c => (List.ofFn fun col => (chunks c 0 col).map ZMod.val,
        List.ofFn fun col => (chunks c 1 col).map ZMod.val))
      (ctResidues ct) =
      (slotPSIPartitionedBGV hm ζ hprim b ℓ rlk k r masks chunks ct).toList.map ctResidues :=
  slotPSIPartitioned_eq _ _ masks chunks ct fun c =>
    slotPSIBGVResidues_eq hm ζ hprim b k r (hq (Nat.zero_lt_of_lt c.isLt).ne') rlk _ _ ct

/-- `slotPSIPartitionedBFVResidues` agrees with `(slotPSIPartitionedBFV ...).toList.map ctResidues`
whenever `α ≠ 0 → 1 < k → r ≠ 0 → 0 < q`. -/
theorem slotPSIPartitionedBFVResidues_eq {m t q α ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b k r : ℕ)
    (hq : α ≠ 0 → 1 < k → r ≠ 0 → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (masks : Fin α → Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (chunks : Fin α → Fin 2 → Fin (2 ^ m / 2) → List (ZMod t))
    (ct : Ciphertext (2 ^ m) q) :
    slotPSIPartitionedBFVResidues t ζ.val q b ℓ k r (kskResidues rlk)
      (List.ofFn fun c => slotMatrixResidues (masks c))
      (List.ofFn fun c => (List.ofFn fun col => (chunks c 0 col).map ZMod.val,
        List.ofFn fun col => (chunks c 1 col).map ZMod.val))
      (ctResidues ct) =
      (slotPSIPartitionedBFV hm ζ hprim b ℓ rlk k r masks chunks ct).toList.map ctResidues :=
  slotPSIPartitioned_eq _ _ masks chunks ct fun c =>
    slotPSIBFVResidues_eq hm ζ hprim b k r (hq (Nat.zero_lt_of_lt c.isLt).ne') rlk _ _ ct

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem slotChunk_bd {d q k base : ℕ} {cs : List (List ℤ)}
    {baby : List (List ℕ × List ℕ)} :
    (d = 0 ∨ q = 0 → slotChunkResidues d q k base cs baby =
        (List.replicate d 0, List.replicate d 0)) ∧
      (d ≠ 0 → q ≠ 0 → let c := slotChunkResidues d q k base cs baby
        c.1.length ≤ d ∧ c.2.length ≤ d ∧ (∀ v ∈ c.1, v < q) ∧ (∀ v ∈ c.2, v < q)) :=
  ⟨fun hg => List.foldlRecOn (motive := fun c => c = (List.replicate d 0, List.replicate d 0))
      (List.range k) (slotChunkStep d q base cs baby) rfl
      fun _ _ _ _ => by rcases hg with rfl | rfl <;> simp [slotChunkStep],
    fun hd hq => List.foldlRecOn
      (motive := fun c => c.1.length ≤ d ∧ c.2.length ≤ d ∧
        (∀ v ∈ c.1, v < q) ∧ (∀ v ∈ c.2, v < q))
      (List.range k) (slotChunkStep d q base cs baby)
      ⟨by simp, by simp, fun _ hv => by simp [List.eq_of_mem_replicate hv, Nat.pos_of_ne_zero hq],
        fun _ hv => by simp [List.eq_of_mem_replicate hv, Nat.pos_of_ne_zero hq]⟩
      fun _ ha _ _ => by
        simpa [slotChunkStep, hd, hq] using
          ctAddResidues_bounds d q (fun _ => hq) _ _ ⟨ha.1, ha.2.1⟩⟩

private theorem psiListMulXSubResidues_bd {t y B : ℕ} {cs : List ℕ}
    (hB : t ≤ B) (hcs : ∀ v ∈ cs, v ≤ B) :
    ∀ v ∈ psiListMulXSubResidues t y cs, v ≤ B := by
  have hz : ∀ (d : ℕ) (xs : List ℕ), d ≤ B → (∀ v ∈ xs, v ≤ B) →
      ∀ v ∈ List.zipWith (fun a b => (a + b) % t) (d :: xs)
        (xs.map (fun c => ((t - y % t) * c) % t) ++ [0]), v ≤ B := by
    intro d xs
    induction xs generalizing d with
    | nil =>
      intro hd _ v hv
      simp only [List.map_nil, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.mem_singleton, add_zero] at hv
      exact hv ▸ (Nat.mod_le d t).trans hd
    | cons x xs ih =>
      intro hd hxs v hv
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · cases t with
        | zero => simpa using hd
        | succ t => exact (Nat.mod_lt _ (Nat.succ_pos t)).le.trans hB
      · exact ih x (hxs x List.mem_cons_self) (fun w hw => hxs w (List.mem_cons_of_mem x hw)) v hv
  cases cs with
  | nil => simp [psiListMulXSubResidues]
  | cons c rest =>
    exact hz 0 (c :: rest) (Nat.zero_le B) hcs

private theorem computableInPolyTime_psiListMulXSubStep {α : Type} {enc : α ↪ List Bool}
    {t y : α → ℕ} {cs : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hcs : ComputableInPolyTime cs enc (encList encNat)) :
    ComputableInPolyTime (fun x => psiListMulXSubResidues (t x) (y x) (cs x))
      enc (encList encNat) := by
  have hzip : ComputableInPolyTime (fun x => ((0 : ℕ) :: cs x).zip
      ((cs x).map (fun c => ((t x - y x % t x) * c) % t x) ++ [0]))
      enc (encList (encProd encNat encNat)) := by realize_ppt
  have hbody := ComputableInPolyTime.mapWith
    (show ComputableInPolyTime (fun p : α × (ℕ × ℕ) => (p.2.1 + p.2.2) % t p.1)
      (encProd enc (encProd encNat encNat)) encNat by realize_ppt)
    ComputableInPolyTime.id' hzip
  exact hbody.of_enc_eq fun x => congrArg (encList encNat) <| by
    simp [psiListMulXSubResidues, ← List.map_uncurry_zip_eq_zipWith, Function.uncurry]

/-- `psiBinCoeffsResidues` is computable in uniform polynomial time with all arguments binary. -/
@[fun_prop]
theorem computableInPolyTime_psiBinCoeffsResidues {α : Type} {enc : α ↪ List Bool}
    {t r : α → ℕ} {bin : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hbin : ComputableInPolyTime bin enc (encList encNat)) :
    ComputableInPolyTime (fun x => psiBinCoeffsResidues (t x) (r x) (bin x))
      enc (encList encNat) := by
  have hstep := computableInPolyTime_psiListMulXSubStep
    (ht.comp ((ComputableInPolyTime.fst enc (encList encNat)).comp
      (ComputableInPolyTime.fst _ encNat)))
    (ComputableInPolyTime.snd _ encNat)
    ((ComputableInPolyTime.snd enc (encList encNat)).comp (ComputableInPolyTime.fst _ encNat))
  have hb : PolyBounded (fun x => (enc x).length) (fun x => (bin x).length) := by
    simpa [encUnary_apply] using
      (show ComputableInPolyTime (fun x => (bin x).length) enc encUnary by
        realize_ppt).polyBounded_length
  have hrm := hr.polyBounded_length
  have htm := ht.polyBounded_length
  exact ((ComputableInPolyTime.foldlWith_spec ComputableInPolyTime.id'
    ((ComputableInPolyTime.listReverse encNat).comp hbin)
    (show ComputableInPolyTime (fun x => [r x % t x]) enc (encList encNat) by realize_ppt) hstep
    (fun x pre cs => cs.length = pre.length + 1 ∧ ∀ v ∈ cs, v ≤ max (r x) (t x))
    (fun x => ⟨by simp, fun v hv =>
      (List.mem_singleton.mp hv) ▸ (Nat.mod_le _ _).trans (le_max_left _ _)⟩)
    (fun x pre cs y _ hinv =>
      ⟨by
          have h0 : cs.length = pre.length + 1 := hinv.1
          simp only [psiListMulXSubResidues, List.length_zipWith, List.length_cons,
            List.length_append, List.length_map, List.length_nil]
          omega,
        psiListMulXSubResidues_bd (le_max_right _ _) hinv.2⟩)
    (size := fun x =>
      ((bin x).length + 1) * (2 * ((encNat (r x)).length + (encNat (t x)).length) + 1))
    (by growth_poly)
    (fun x pre cs hpre ⟨hl, hv⟩ =>
      length_encList_le_mul encNat
        (hl ▸ Nat.succ_le_succ (by simpa [List.length_reverse] using hpre.length_le))
        fun v hvm => by
          have hm := hv v hvm
          by_cases hrt : r x ≤ t x
          · exact (length_encNat_mono (hm.trans (max_eq_right hrt).le)).trans (Nat.le_add_left _ _)
          · exact (length_encNat_mono (hm.trans (max_eq_left (by omega)).le)).trans
              (Nat.le_add_right _ _))).1).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_zipMapBins {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {ms : α → List ℕ} {bs : α → List (List ℕ)}
    {g : α → ℕ → List ℕ → β}
    (hms : ComputableInPolyTime ms enc (encList encNat))
    (hbs : ComputableInPolyTime bs enc (encList (encList encNat)))
    (hg : ComputableInPolyTime (fun p : α × (ℕ × List ℕ) => g p.1 p.2.1 p.2.2)
      (encProd enc (encProd encNat (encList encNat))) encB) :
    ComputableInPolyTime (fun x => ((ms x).zip (bs x)).map fun p => g x p.1 p.2)
      enc (encList encB) :=
  ComputableInPolyTime.mapWith hg ComputableInPolyTime.id'
    ((ComputableInPolyTime.zip encNat (encList encNat)).comp (hms.prod hbs))

/-- `psiSlotPlaintextResidues` is computable in uniform polynomial time with all arguments binary.
-/
@[fun_prop]
theorem computableInPolyTime_psiSlotPlaintextResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ idx : α → ℕ} {masks : α → List ℕ × List ℕ} {bins : α → List (List ℕ) × List (List ℕ)}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hmasks : ComputableInPolyTime masks enc encSlotMatrixResidues)
    (hbins : ComputableInPolyTime bins enc encSlotBinsResidues)
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun x => psiSlotPlaintextResidues (t x) (ζ x) (masks x) (bins x) (idx x))
      enc (encList encIntBin) := by
  let encP := encProd encNat (encList encNat)
  have hbody := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (computableInPolyTime_psiBinCoeffsResidues (ht.comp (ComputableInPolyTime.fst enc encP))
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd enc encP))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd enc encP)))
    (hidx.comp (ComputableInPolyTime.fst enc encP))
  have _ := computableInPolyTime_zipMapBins
    (g := fun x m b => (psiBinCoeffsResidues (t x) m b).getD (idx x) 0)
    ((ComputableInPolyTime.fst _ _).comp hmasks) ((ComputableInPolyTime.fst _ _).comp hbins) hbody
  have _ := computableInPolyTime_zipMapBins
    (g := fun x m b => (psiBinCoeffsResidues (t x) m b).getD (idx x) 0)
    ((ComputableInPolyTime.snd _ _).comp hmasks) ((ComputableInPolyTime.snd _ _).comp hbins) hbody
  realize_ppt [psiSlotPlaintextResidues]

private theorem computableInPolyTime_slotPSICoeffsResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ k r : α → ℕ} {masks : α → List ℕ × List ℕ} {bins : α → List (List ℕ) × List (List ℕ)}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hmasks : ComputableInPolyTime masks enc encSlotMatrixResidues)
    (hbins : ComputableInPolyTime bins enc encSlotBinsResidues) :
    ComputableInPolyTime (fun x => slotPSICoeffsResidues (t x) (ζ x) (k x) (r x) (masks x) (bins x))
      enc encIntPolyList := by
  let encP := encProd encNat (encList encNat)
  have hbody := computableInPolyTime_psiBinCoeffsResidues
    (ht.comp (ComputableInPolyTime.fst enc encP))
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd enc encP))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd enc encP))
  have _ : ComputableInPolyTime (fun x => k x * r x) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp (hk.prod hr)
  have _ := computableInPolyTime_zipMapBins
    (g := fun x m b => psiBinCoeffsResidues (t x) m b)
    ((ComputableInPolyTime.fst _ _).comp hmasks) ((ComputableInPolyTime.fst _ _).comp hbins) hbody
  have _ := computableInPolyTime_zipMapBins
    (g := fun x m b => psiBinCoeffsResidues (t x) m b)
    ((ComputableInPolyTime.snd _ _).comp hmasks) ((ComputableInPolyTime.snd _ _).comp hbins) hbody
  realize_ppt [slotPSICoeffsResidues]

private theorem ctAddFoldl_ppt {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {init : α → List ℕ × List ℕ}
    {rhs : α → List ℕ × List ℕ → ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) (hinit : ComputableInPolyTime init enc encCtResidues)
    (hinit_bd : ∀ x,
      (d x = 0 ∨ q x = 0 → init x = (List.replicate (d x) 0, List.replicate (d x) 0)) ∧
        (d x ≠ 0 → q x ≠ 0 → (init x).1.length ≤ d x ∧ (init x).2.length ≤ d x ∧
          (∀ v ∈ (init x).1, v < q x) ∧ (∀ v ∈ (init x).2, v < q x)))
    (hrhs : ComputableInPolyTime (fun p : (α × (List ℕ × List ℕ)) × ℕ => rhs p.1.1 p.1.2 p.2)
      (encProd (encProd enc encCtResidues) encUnary) encCtResidues) :
    let z (x : α) := (List.replicate (d x) 0, List.replicate (d x) 0)
    ComputableInPolyTime (fun x => (List.range (n x)).foldl
      (fun acc i => if d x = 0 || q x = 0 then z x else ctAddResidues (q x) acc (rhs x acc i))
      (init x)) enc encCtResidues := by
  let z (x : α) := (List.replicate (d x) 0, List.replicate (d x) 0)
  have hz : ComputableInPolyTime z enc encCtResidues := by realize_ppt [z]
  let encS := encProd (encProd enc encCtResidues) encUnary
  let pfx := (ComputableInPolyTime.fst enc encCtResidues).comp (ComputableInPolyTime.fst _ encUnary)
  have hstep := (show ComputableInPolyTime (fun p : (α × (List ℕ × List ℕ)) × ℕ =>
      decide (d p.1.1 = 0) || decide (q p.1.1 = 0)) encS encBool by realize_ppt).ite'
    (hz.comp pfx) (computableInPolyTime_ctAddResidues (hq.comp pfx)
      ((ComputableInPolyTime.snd enc encCtResidues).comp (ComputableInPolyTime.fst _ encUnary))
      hrhs)
  have hdn : PolyBounded (fun x => (enc x).length) d := by
    simpa [encUnary_apply] using hd.polyBounded_length
  have hqm := hq.polyBounded_length
  have hzm := hz.polyBounded_length
  exact ComputableInPolyTime.foldlWith_inv ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' hn) hinit hstep
    (fun x acc => (d x = 0 ∨ q x = 0 → acc = z x) ∧
      (d x ≠ 0 → q x ≠ 0 → acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
        (∀ v ∈ acc.1, v < q x) ∧ (∀ v ∈ acc.2, v < q x)))
    hinit_bd
    (fun x _ _ _ hacc =>
      ⟨fun hg => by rcases hg with h | h <;> simp [h, z],
        fun hd0 hq0 => by
          simp only [hd0, hq0, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact ctAddResidues_bounds (d x) (q x) (fun _ => hq0) _ _
            ⟨(hacc.2 hd0 hq0).1, (hacc.2 hd0 hq0).2.1⟩⟩)
    (size := fun x => (encCtResidues (z x)).length +
      (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1))
    (by growth_poly)
    (fun x _ hacc => by
      by_cases hg : d x = 0 ∨ q x = 0
      · rw [hacc.1 hg]
        exact Nat.le_add_right _ _
      · push Not at hg
        exact (encCtResidues_length_le_of_bounds (d x) (q x) _ (hacc.2 hg.1 hg.2)).trans
          (Nat.le_add_left _ _))

private theorem computableInPolyTime_slotChunkResidues {α : Type} {enc : α ↪ List Bool}
    {d q k base : α → ℕ} {cs : α → List (List ℤ)} {baby : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hbase : ComputableInPolyTime base enc encNat)
    (hcs : ComputableInPolyTime cs enc encIntPolyList)
    (hbaby : ComputableInPolyTime baby enc (encList encCtResidues)) :
    ComputableInPolyTime (fun x => slotChunkResidues (d x) (q x) (k x) (base x) (cs x) (baby x))
      enc encCtResidues := by
  let encS := encProd (encProd enc encCtResidues) encUnary
  let pfx := (ComputableInPolyTime.fst enc encCtResidues).comp (ComputableInPolyTime.fst _ encUnary)
  have _ := ComputableInPolyTime.listGetD_binary (encA := encList encIntBin) []
    (hcs.comp pfx) (by realize_ppt : ComputableInPolyTime
      (fun p : (α × (List ℕ × List ℕ)) × ℕ => base p.1.1 + p.2) encS encNat)
  have _ := ComputableInPolyTime.listGetD_dyn (hbaby.comp pfx)
    (ComputableInPolyTime.snd _ encUnary)
    (by realize_ppt : ComputableInPolyTime (fun p : (α × (List ℕ × List ℕ)) × ℕ =>
      (List.replicate (d p.1.1) 0, List.replicate (d p.1.1) 0)) encS encCtResidues)
  exact (ctAddFoldl_ppt (rhs := fun x _ i => ctMulConstResidues (d x) (q x)
      (((cs x).getD (base x + i) []).map fun c => (c % (q x : ℤ)).toNat)
      ((baby x).getD i (List.replicate (d x) 0, List.replicate (d x) 0)))
    hd hq hk
    (by realize_ppt : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues)
    (fun x => ⟨fun _ => rfl, fun _ hq0 => ⟨by simp, by simp,
      fun _ hv => by simp [List.eq_of_mem_replicate hv, Nat.pos_of_ne_zero hq0],
      fun _ hv => by simp [List.eq_of_mem_replicate hv, Nat.pos_of_ne_zero hq0]⟩⟩)
    (by realize_ppt)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_slotBSGSFold {α : Type} {enc : α ↪ List Bool}
    {d q k r : α → ℕ} {cs : α → List (List ℤ)} {baby giant : α → List (List ℕ × List ℕ)}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hcs : ComputableInPolyTime cs enc encIntPolyList)
    (hbaby : ComputableInPolyTime baby enc (encList encCtResidues))
    (hgiant : ComputableInPolyTime giant enc (encList encCtResidues))
    (hmul_ppt : ∀ {γ : Type} {encG : γ ↪ List Bool} {f : γ → α} {c₁ c₂ : γ → List ℕ × List ℕ},
      ComputableInPolyTime f encG enc → ComputableInPolyTime c₁ encG encCtResidues →
      ComputableInPolyTime c₂ encG encCtResidues →
      ComputableInPolyTime (fun z => mulRes (f z) (c₁ z) (c₂ z)) encG encCtResidues) :
    let z (x : α) := (List.replicate (d x) 0, List.replicate (d x) 0)
    ComputableInPolyTime (fun x => (List.range (r x - 1)).foldl (fun acc j =>
      if d x = 0 || q x = 0 then z x else ctAddResidues (q x) acc (mulRes x
        ((giant x).getD (j + 1) (z x))
        (slotChunkResidues (d x) (q x) (k x) ((j + 1) * k x) (cs x) (baby x))))
      (slotChunkResidues (d x) (q x) (k x) 0 (cs x) (baby x))) enc encCtResidues := by
  let pfx := (ComputableInPolyTime.fst enc encCtResidues).comp (ComputableInPolyTime.fst _ encUnary)
  exact ctAddFoldl_ppt hd hq (by realize_ppt)
    (computableInPolyTime_slotChunkResidues hd hq hk (ComputableInPolyTime.const 0) hcs hbaby)
    (fun _ => slotChunk_bd)
    (hmul_ppt pfx (ComputableInPolyTime.listGetD_dyn (hgiant.comp pfx) (by realize_ppt)
        (by realize_ppt))
      (computableInPolyTime_slotChunkResidues (hd.comp pfx) (hq.comp pfx) (hk.comp pfx)
        (by realize_ppt) (hcs.comp pfx) (hbaby.comp pfx)))

private theorem computableInPolyTime_slotBSGSWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q k r oneConst : α → ℕ} {ct : α → List ℕ × List ℕ} {cs : α → List (List ℤ)}
    {mulRes : α → List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (honeC : ComputableInPolyTime oneConst enc encNat)
    (hcs : ComputableInPolyTime cs enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hmul_ppt : ∀ {γ : Type} {encG : γ ↪ List Bool} {f : γ → α} {c₁ c₂ : γ → List ℕ × List ℕ},
      ComputableInPolyTime f encG enc → ComputableInPolyTime c₁ encG encCtResidues →
      ComputableInPolyTime c₂ encG encCtResidues →
      ComputableInPolyTime (fun z => mulRes (f z) (c₁ z) (c₂ z)) encG encCtResidues)
    (hmul_bd : ∀ x c₁ c₂, d x ≠ 0 → q x ≠ 0 →
      (mulRes x c₁ c₂).1.length ≤ d x ∧ (mulRes x c₁ c₂).2.length ≤ d x ∧
        (∀ v ∈ (mulRes x c₁ c₂).1, v < q x) ∧ (∀ v ∈ (mulRes x c₁ c₂).2, v < q x)) :
    ComputableInPolyTime
      (fun x => slotBSGSWithResidues (mulRes x) (oneConst x) (d x) (q x) (k x) (r x) (cs x) (ct x))
      enc encCtResidues := by
  let z (x : α) := (List.replicate (d x) 0, List.replicate (d x) 0)
  have hz : ComputableInPolyTime z enc encCtResidues := by realize_ppt [z]
  have hrev := ComputableInPolyTime.listReverse encCtResidues
  have hbaby := hrev.comp (computableInPolyTime_babyPowersWithResidues
    hd hq hk honeC hct hmul_ppt hmul_bd)
  exact ((by realize_ppt : ComputableInPolyTime (fun x =>
      decide (d x = 0) || decide (q x = 0) || decide (k x = 0) || decide (r x = 0))
      enc encBool).ite' hz
    ((by realize_ppt : ComputableInPolyTime (fun x => decide (r x = 1)) enc encBool).ite'
      (computableInPolyTime_slotChunkResidues hd hq hk (ComputableInPolyTime.const 0) hcs
        (hrev.comp (computableInPolyTime_babyPowersWithResidues (n := fun x => k x - 1)
          hd hq (by realize_ppt) honeC hct hmul_ppt hmul_bd)))
      (computableInPolyTime_slotBSGSFold hd hq hk hr hcs hbaby
        (hrev.comp (computableInPolyTime_babyPowersWithResidues (n := fun x => r x - 1)
          hd hq (by realize_ppt) honeC (ComputableInPolyTime.listGetD_dyn hbaby hk hz)
          hmul_ppt hmul_bd))
        hmul_ppt))).of_enc_eq fun x => congrArg encCtResidues <| by
      by_cases h1 : d x = 0 ∨ q x = 0 ∨ k x = 0 ∨ r x = 0
      · rcases h1 with h | h | h | h <;> simp [slotBSGSWithResidues, h, z]
      · push Not at h1
        rcases h1 with ⟨hd0, hq0, hk0, hr0⟩
        by_cases hr1 : r x = 1 <;> simp [slotBSGSWithResidues, hd0, hq0, hk0, hr0, hr1, z]

/-- `slotPolyEvalBGVResidues` is computable in uniform polynomial time with unary `d`, `k`, `r`
and binary `q`, `b`, `ℓ`, `rlk`, `cs`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotPolyEvalBGVResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ k r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {cs : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hcs : ComputableInPolyTime cs enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotPolyEvalBGVResidues (d x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x) (cs x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotBSGSWithResidues
    (mulRes := fun x c₁ c₂ => mulRelinResidues (d x) (q x) (b x) (ℓ x) (rlk x) c₁ c₂)
    hd hq hk hr (by realize_ppt) hcs hct
    (fun hf h1 h2 => computableInPolyTime_mulRelinResidues (hd.comp hf) (hq.comp hf) (hb.comp hf)
      (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq0 => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq0) (rlk x) _)

/-- `slotPolyEvalBFVResidues` is computable in uniform polynomial time with unary `d`, `k`, `r`
and binary `t`, `q`, `b`, `ℓ`, `rlk`, `cs`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotPolyEvalBFVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ k r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {cs : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hcs : ComputableInPolyTime cs enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotPolyEvalBFVResidues (d x) (t x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x)
        (cs x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotBSGSWithResidues
    (mulRes := fun x c₁ c₂ => BFV.bfvMulResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x) c₁ c₂)
    hd hq hk hr (by realize_ppt) hcs hct
    (fun hf h1 h2 => BFV.computableInPolyTime_bfvMulResidues (hd.comp hf) (ht.comp hf) (hq.comp hf)
      (hb.comp hf) (hℓ.comp hf) (hrlk.comp hf) h1 h2)
    (fun x _ _ _ hq0 => relinResidues_bounds (d x) (q x) (b x) (ℓ x) (fun _ => hq0) (rlk x) _)

/-- `slotPSIBGVResidues` is computable in uniform polynomial time with unary `k`, `r` and binary
`t`, `ζ`, `q`, `b`, `ℓ`, `rlk`, `masks`, `bins`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotPSIBGVResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ q b ℓ k r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {masks : α → List ℕ × List ℕ} {bins : α → List (List ℕ) × List (List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hmasks : ComputableInPolyTime masks enc encSlotMatrixResidues)
    (hbins : ComputableInPolyTime bins enc encSlotBinsResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotPSIBGVResidues (t x) (ζ x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x)
        (masks x) (bins x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotPolyEvalBGVResidues (by realize_ppt) hq hb hℓ hk hr hrlk
    (computableInPolyTime_slotPSICoeffsResidues ht hζ hk hr hmasks hbins) hct

/-- `slotPSIBFVResidues` is computable in uniform polynomial time with unary `k`, `r` and binary
`t`, `ζ`, `q`, `b`, `ℓ`, `rlk`, `masks`, `bins`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotPSIBFVResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ q b ℓ k r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {masks : α → List ℕ × List ℕ} {bins : α → List (List ℕ) × List (List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hmasks : ComputableInPolyTime masks enc encSlotMatrixResidues)
    (hbins : ComputableInPolyTime bins enc encSlotBinsResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotPSIBFVResidues (t x) (ζ x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x)
        (masks x) (bins x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotPolyEvalBFVResidues (by realize_ppt) ht hq hb hℓ hk hr hrlk
    (computableInPolyTime_slotPSICoeffsResidues ht hζ hk hr hmasks hbins) hct

private theorem computableInPolyTime_slotPSIPartitioned {α : Type} {enc : α ↪ List Bool}
    {t ζ q b ℓ k r : α → ℕ} {rlk masksList : α → List (List ℕ × List ℕ)}
    {chunksList : α → List (List (List ℕ) × List (List ℕ))} {ct : α → List ℕ × List ℕ}
    {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ × List ℕ) →
      List ℕ × List ℕ → List (List ℕ) × List (List ℕ) → List ℕ × List ℕ → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hmasks : ComputableInPolyTime masksList enc (encList encSlotMatrixResidues))
    (hchunks : ComputableInPolyTime chunksList enc (encList encSlotBinsResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hf : ∀ {γ : Type} {encG : γ ↪ List Bool} {t' ζ' q' b' ℓ' k' r' : γ → ℕ}
      {rlk' : γ → List (List ℕ × List ℕ)} {m' ct' : γ → List ℕ × List ℕ}
      {bn' : γ → List (List ℕ) × List (List ℕ)},
      ComputableInPolyTime t' encG encNat → ComputableInPolyTime ζ' encG encNat →
      ComputableInPolyTime q' encG encNat → ComputableInPolyTime b' encG encNat →
      ComputableInPolyTime ℓ' encG encNat → ComputableInPolyTime k' encG encUnary →
      ComputableInPolyTime r' encG encUnary →
      ComputableInPolyTime rlk' encG encKeySwitchKeyResidues →
      ComputableInPolyTime m' encG encSlotMatrixResidues →
      ComputableInPolyTime bn' encG encSlotBinsResidues →
      ComputableInPolyTime ct' encG encCtResidues →
      ComputableInPolyTime (fun z => f (t' z) (ζ' z) (q' z) (b' z) (ℓ' z) (k' z) (r' z) (rlk' z)
        (m' z) (bn' z) (ct' z)) encG encCtResidues) :
    ComputableInPolyTime (fun x => ((masksList x).zip (chunksList x)).map fun p =>
      f (t x) (ζ x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x) p.1 p.2 (ct x))
      enc (encList encCtResidues) :=
  let ep := encProd encSlotMatrixResidues encSlotBinsResidues
  let pf := ComputableInPolyTime.fst enc ep
  let ps := ComputableInPolyTime.snd enc ep
  ComputableInPolyTime.mapWith (hf (ht.comp pf) (hζ.comp pf) (hq.comp pf) (hb.comp pf) (hℓ.comp pf)
    (hk.comp pf) (hr.comp pf) (hrlk.comp pf) ((ComputableInPolyTime.fst _ _).comp ps)
    ((ComputableInPolyTime.snd _ _).comp ps) (hct.comp pf)) ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun x => (masksList x).zip (chunksList x)) enc
      (encList ep))

/-- `slotPSIPartitionedBGVResidues` is computable in uniform polynomial time with unary `k`, `r`
and binary `t`, `ζ`, `q`, `b`, `ℓ`, `rlk`, `masksList`, `chunksList`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotPSIPartitionedBGVResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ q b ℓ k r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {masksList : α → List (List ℕ × List ℕ)}
    {chunksList : α → List (List (List ℕ) × List (List ℕ))}
    {ct : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hmasks : ComputableInPolyTime masksList enc (encList encSlotMatrixResidues))
    (hchunks : ComputableInPolyTime chunksList enc (encList encSlotBinsResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotPSIPartitionedBGVResidues (t x) (ζ x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x)
        (masksList x) (chunksList x) (ct x))
      enc (encList encCtResidues) :=
  computableInPolyTime_slotPSIPartitioned ht hζ hq hb hℓ hk hr hrlk hmasks hchunks hct
    computableInPolyTime_slotPSIBGVResidues

/-- `slotPSIPartitionedBFVResidues` is computable in uniform polynomial time with unary `k`, `r`
and binary `t`, `ζ`, `q`, `b`, `ℓ`, `rlk`, `masksList`, `chunksList`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotPSIPartitionedBFVResidues {α : Type} {enc : α ↪ List Bool}
    {t ζ q b ℓ k r : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {masksList : α → List (List ℕ × List ℕ)}
    {chunksList : α → List (List (List ℕ) × List (List ℕ))}
    {ct : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hmasks : ComputableInPolyTime masksList enc (encList encSlotMatrixResidues))
    (hchunks : ComputableInPolyTime chunksList enc (encList encSlotBinsResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotPSIPartitionedBFVResidues (t x) (ζ x) (q x) (b x) (ℓ x) (k x) (r x) (rlk x)
        (masksList x) (chunksList x) (ct x))
      enc (encList encCtResidues) :=
  computableInPolyTime_slotPSIPartitioned ht hζ hq hb hℓ hk hr hrlk hmasks hchunks hct
    computableInPolyTime_slotPSIBFVResidues

/-! ### 5. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def psiWitRlkRes : List (List ℕ × List ℕ) :=
  [([1, 2, 3, 4], [5, 7, 11, 13]), ([2, 5, 8, 11], [3, 6, 9, 12]), ([4, 1, 6, 3], [7, 2, 5, 8])]

private def psiWitCtRes : List ℕ × List ℕ := ([2, 3, 5, 7], [11, 13, 17, 19])
private def psiWitMasksRes : List ℕ × List ℕ := ([5, 3], [11, 6])
private def psiWitBinsRes : List (List ℕ) × List (List ℕ) :=
  ([[3, 7, 11], [1, 4]], [[2, 5, 9], [8]])
private def psiWitMasks2Res : List (List ℕ × List ℕ) := [psiWitMasksRes, ([2, 7], [4, 9])]
private def psiWitChunks2Res : List (List (List ℕ) × List (List ℕ)) :=
  [([[3, 4], [1, 5]], [[7, 8], [2, 9]]), ([[6, 10], [3, 12]], [[1, 11], [5, 13]])]
private def psiWitCsRes : List (List ℤ) :=
  [[1, -2, 3, -4], [2, 1, -1, 5], [-3, 2, 0, 1], [4, -1, 2, -2]]
private def psiWitZeroRes : List ℕ × List ℕ := ([0, 0, 0, 0], [0, 0, 0, 0])
private def psiWitPtsPsi : List (List ℤ) :=
  [[3, 0, -3, 7], [1, -1, 1, -2], [7, -8, 6, 8], [4, 6, -6, -4]]
private def psiWitPtsC0 : List (List ℤ) :=
  [[0, 1, -3, 6], [-3, -6, 8, 7], [2, 8, 8, -7], [0, 0, 0, 0]]
private def psiWitPtsC1 : List (List ℤ) :=
  [[8, -4, -2, -2], [-6, 4, 5, 4], [-3, -1, -4, 1], [0, 0, 0, 0]]

private def psiWitPoly4 (q : ℕ) (xs : List ℕ) : Negacyclic (ZMod q) 4 :=
  Negacyclic.ofCoeffs fun i => (xs.getD i.val 0 : ZMod q)
private def psiWitCtSpec (q : ℕ) : Ciphertext 4 q :=
  ⟨psiWitPoly4 q psiWitCtRes.1, psiWitPoly4 q psiWitCtRes.2⟩
private def psiWitRlkSpec (q : ℕ) : KeySwitchKey 4 q 3 :=
  ⟨fun j =>
    let p := psiWitRlkRes.getD j.val ([], [])
    ⟨psiWitPoly4 q p.1, psiWitPoly4 q p.2⟩⟩
private def psiWitCsSpec (idx : ℕ) : Negacyclic ℤ 4 :=
  Negacyclic.ofCoeffs fun i => (psiWitCsRes.getD idx []).getD i.val 0

private theorem psiWitRlkSpec_res :
    kskResidues (psiWitRlkSpec 37) = psiWitRlkRes := by decide +kernel
private theorem psiWitCtSpec_res : ctResidues (psiWitCtSpec 37) = psiWitCtRes := by decide +kernel

private theorem psiWitHprim :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)

private theorem psiWitEncode_eq
    (hprim : letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2))
    (a0 a1 a2 a3 : ZMod 17) (r0 r1 : List ℕ)
    (h0 : (∑ x : Fin 4, (![a0, a1, a2, a3] : Fin 4 → ZMod 17) x *
        ((9 : ZMod 17) ^ 1) ^ x.val).val = r0.getD 0 0)
    (h1 : (∑ x : Fin 4, (![a0, a1, a2, a3] : Fin 4 → ZMod 17) x *
        ((9 : ZMod 17) ^ 5) ^ x.val).val = r0.getD 1 0)
    (h2 : (∑ x : Fin 4, (![a0, a1, a2, a3] : Fin 4 → ZMod 17) x *
        ((9 : ZMod 17) ^ 7) ^ x.val).val = r1.getD 0 0)
    (h3 : (∑ x : Fin 4, (![a0, a1, a2, a3] : Fin 4 → ZMod 17) x *
        ((9 : ZMod 17) ^ 3) ^ x.val).val = r1.getD 1 0)
    (hl0 : r0.length = 2) (hl1 : r1.length = 2) :
    slotEncodeResidues 17 9 (r0, r1) = [a0.val, a1.val, a2.val, a3.val] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let a : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![a0, a1, a2, a3]
  have ha : polyResidues a.coeffs = [a0.val, a1.val, a2.val, a3.val] := by
    simp [a, polyResidues, List.ofFn_succ]
  have hdec : slotDecodeResidues 17 9 (polyResidues a.coeffs) = (r0, r1) := by
    change slotDecodeResidues 17 (9 : ZMod 17).val (polyResidues a.coeffs) = (r0, r1)
    rw [slotDecodeResidues_eq (m := 2) (by decide) (9 : ZMod 17) hprim a]
    let hfin (g : Fin (2 ^ 2 / 2) → ℕ) (xs : List ℕ) (hxs : xs.length = 2)
        (hg0 : g ⟨0, by decide⟩ = xs.getD 0 0) (hg1 : g ⟨1, by decide⟩ = xs.getD 1 0) :
        List.ofFn g = xs :=
      List.ext_getElem (by simp [hxs]) fun i hi _ => by
        simp only [List.length_ofFn] at hi
        match i, hi with
        | 0, _ =>
          rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 (by omega)]
          exact hg0
        | 1, _ =>
          rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 (by omega)]
          exact hg1
    have hcell (row : Fin 2) (col : Fin (2 ^ 2 / 2)) :
        (batchEquiv (by decide : 1 ≤ 2) (9 : ZMod 17) hprim a row col).val =
          (∑ x : Fin (2 ^ 2), a.coeffs x *
            ((9 : ZMod 17) ^ (2 * (slotIndex 2 row col).val + 1)) ^ x.val).val := by
      simp only [batchEquiv_apply, negacyclicCRTEquiv_apply]
    dsimp only [slotMatrixResidues]
    refine Prod.ext (by
      dsimp only
      refine hfin _ r0 hl0 ?_ ?_
      · rw [hcell 0 ⟨0, by decide⟩, slotIndex_val]
        exact h0
      · rw [hcell 0 ⟨1, by decide⟩, slotIndex_val]
        exact h1) (by
      dsimp only
      refine hfin _ r1 hl1 ?_ ?_
      · rw [hcell 1 ⟨0, by decide⟩, slotIndex_val]
        exact h2
      · rw [hcell 1 ⟨1, by decide⟩, slotIndex_val]
        exact h3)
  rw [← ha, ← hdec]
  exact slotEncodeResidues_slotDecodeResidues (m := 2) (by decide) (9 : ZMod 17) hprim a

private theorem psiWitCoeffs_psi
    (hprim : letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2)) :
    slotPSICoeffsResidues 17 9 2 2 psiWitMasksRes psiWitBinsRes = psiWitPtsPsi := by
  have hb00 : psiBinCoeffsResidues 17 5 [3, 7, 11] = [1, 9, 14, 5] := by decide +kernel
  have hb01 : psiBinCoeffsResidues 17 3 [1, 4] = [12, 2, 3] := by decide +kernel
  have hb10 : psiBinCoeffsResidues 17 11 [2, 5, 9] = [13, 4, 11, 11] := by decide +kernel
  have hb11 : psiBinCoeffsResidues 17 6 [8] = [3, 6] := by decide +kernel
  have he0 := psiWitEncode_eq hprim 3 0 14 7 [1, 12] [13, 3]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he1 := psiWitEncode_eq hprim 1 16 1 15 [9, 2] [4, 6]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he2 := psiWitEncode_eq hprim 7 9 6 8 [14, 3] [11, 0]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he3 := psiWitEncode_eq hprim 4 6 11 13 [5, 0] [11, 0]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  simp only [slotPSICoeffsResidues, psiWitMasksRes, psiWitBinsRes, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, hb00, hb01, hb10, hb11,
    show List.range (2 * 2) = [0, 1, 2, 3] from rfl, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, he0, he1, he2, he3]
  decide +kernel

private theorem psiWitCoeffs_c0
    (hprim : letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2)) :
    slotPSICoeffsResidues 17 9 2 2 psiWitMasksRes (psiWitChunks2Res.getD 0 ([], [])) =
      psiWitPtsC0 := by
  have hb00 : psiBinCoeffsResidues 17 5 [3, 4] = [9, 16, 5] := by decide +kernel
  have hb01 : psiBinCoeffsResidues 17 3 [1, 5] = [15, 16, 3] := by decide +kernel
  have hb10 : psiBinCoeffsResidues 17 11 [7, 8] = [4, 5, 11] := by decide +kernel
  have hb11 : psiBinCoeffsResidues 17 6 [2, 9] = [6, 2, 6] := by decide +kernel
  have he0 := psiWitEncode_eq hprim 0 1 14 6 [9, 15] [4, 6]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he1 := psiWitEncode_eq hprim 14 11 8 7 [16, 16] [5, 2]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he2 := psiWitEncode_eq hprim 2 8 8 10 [5, 3] [11, 6]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he3 := psiWitEncode_eq hprim 0 0 0 0 [0, 0] [0, 0]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  simp only [slotPSICoeffsResidues, psiWitMasksRes, psiWitChunks2Res, List.getD_cons_zero,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, hb00, hb01, hb10, hb11,
    show List.range (2 * 2) = [0, 1, 2, 3] from rfl, List.getD_cons_succ, List.getD_nil,
    he0, he1, he2, he3]
  decide +kernel

private theorem psiWitCoeffs_c1
    (hprim : letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2)) :
    slotPSICoeffsResidues 17 9 2 2 (psiWitMasks2Res.getD 1 ([], []))
      (psiWitChunks2Res.getD 1 ([], [])) = psiWitPtsC1 := by
  have hb00 : psiBinCoeffsResidues 17 2 [6, 10] = [1, 2, 2] := by decide +kernel
  have hb01 : psiBinCoeffsResidues 17 7 [3, 12] = [14, 14, 7] := by decide +kernel
  have hb10 : psiBinCoeffsResidues 17 4 [1, 11] = [10, 3, 4] := by decide +kernel
  have hb11 : psiBinCoeffsResidues 17 9 [5, 13] = [7, 8, 9] := by decide +kernel
  have he0 := psiWitEncode_eq hprim 8 13 15 15 [1, 14] [10, 7]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he1 := psiWitEncode_eq hprim 11 4 5 4 [2, 14] [3, 8]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he2 := psiWitEncode_eq hprim 14 16 13 1 [2, 7] [4, 9]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he3 := psiWitEncode_eq hprim 0 0 0 0 [0, 0] [0, 0]
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  simp only [slotPSICoeffsResidues, psiWitMasks2Res, psiWitChunks2Res, List.getD_cons_zero,
    List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    hb00, hb01, hb10, hb11, show List.range (2 * 2) = [0, 1, 2, 3] from rfl, List.getD_nil,
    he0, he1, he2, he3]
  decide +kernel

-- Witness 1: Active degree-3 matching polynomial and centered CRT slot packing at
-- `m = 2, t = 17, ζ = 9` (`9^4 ≡ -1 mod 17`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![5, 3], ![11, 6]]
    let bins : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) :=
      ![![[3, 7, 11], [1, 4]], ![[2, 5, 9], [8]]]
    psiBinCoeffsResidues 17 5 [3, 7, 11] = [1, 9, 14, 5] ∧
    (psiBinCoeffs (5 : ZMod 17) [3, 7, 11]).map ZMod.val = [1, 9, 14, 5] ∧
    psiSlotPlaintextResidues 17 9 psiWitMasksRes psiWitBinsRes 1 = [1, -1, 1, -2] ∧
    List.ofFn (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim masks bins 1).coeffs =
      [1, -1, 1, -2] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hb : psiBinCoeffsResidues 17 5 [3, 7, 11] = [1, 9, 14, 5] := by decide +kernel
  have hpt : psiSlotPlaintextResidues 17 9 psiWitMasksRes psiWitBinsRes 1 = [1, -1, 1, -2] := by
    have := congrArg (fun l => l.getD 1 []) (psiWitCoeffs_psi psiWitHprim)
    simpa only [slotPSICoeffsResidues, psiSlotPlaintextResidues, psiWitPtsPsi,
      show List.range (2 * 2) = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.map_map, Function.comp_def] using this
  refine ⟨hb, ?_, hpt, ?_⟩
  · simpa only [Nat.cast_ofNat, List.map_cons, List.map_nil] using
      (psiBinCoeffsResidues_eq (t := 17) 5 [3, 7, 11] (fun _ _ => by decide)).symm.trans hb
  · rw [← psiSlotPlaintextResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim _ _ 1]
    exact hpt

-- Witness 2: Active standalone `slotPolyEvalBGV` and `slotPolyEvalBFV` at
-- `d = 4, t = 17, q = 37, b = 2, ℓ = 3, k = 2, r = 2` (`2^(3*2) = 64 ≥ 37`).
private example :
    let outBGV := slotPolyEvalBGVResidues 4 37 2 3 2 2 psiWitRlkRes psiWitCsRes psiWitCtRes
    let outBFV := slotPolyEvalBFVResidues 4 17 37 2 3 2 2 psiWitRlkRes psiWitCsRes psiWitCtRes
    outBGV = ([9, 16, 33, 30], [36, 9, 14, 19]) ∧ outBGV ≠ psiWitZeroRes ∧
    outBGV ≠ psiWitCtRes ∧
    ctResidues (slotPolyEvalBGV 2 3 (psiWitRlkSpec 37) 2 2 psiWitCsSpec (psiWitCtSpec 37)) =
      ([9, 16, 33, 30], [36, 9, 14, 19]) ∧
    outBFV = ([15, 10, 18, 4], [20, 17, 28, 25]) ∧ outBFV ≠ psiWitZeroRes ∧
    outBFV ≠ psiWitCtRes ∧
    ctResidues (slotPolyEvalBFV 17 2 3 (psiWitRlkSpec 37) 2 2 psiWitCsSpec (psiWitCtSpec 37)) =
      ([15, 10, 18, 4], [20, 17, 28, 25]) := by
  have hg : slotPolyEvalBGVResidues 4 37 2 3 2 2 psiWitRlkRes psiWitCsRes psiWitCtRes =
      ([9, 16, 33, 30], [36, 9, 14, 19]) := by decide +kernel
  have hf : slotPolyEvalBFVResidues 4 17 37 2 3 2 2 psiWitRlkRes psiWitCsRes psiWitCtRes =
      ([15, 10, 18, 4], [20, 17, 28, 25]) := by decide +kernel
  have hcs : (List.ofFn fun idx : Fin (2 * 2) => List.ofFn (psiWitCsSpec idx).coeffs) =
      psiWitCsRes := by decide +kernel
  refine ⟨hg, fun h => absurd (hg.symm.trans h) (by decide),
    fun h => absurd (hg.symm.trans h) (by decide), ?_,
    hf, fun h => absurd (hf.symm.trans h) (by decide),
    fun h => absurd (hf.symm.trans h) (by decide), ?_⟩
  · rw [← slotPolyEvalBGVResidues_eq 2 2 2 (fun _ _ _ => by decide),
      psiWitRlkSpec_res, hcs, psiWitCtSpec_res, hg]
  · rw [← slotPolyEvalBFVResidues_eq 2 2 2 (fun _ _ _ => by decide),
      psiWitRlkSpec_res, hcs, psiWitCtSpec_res, hf]

-- Witness 3: Active packed `slotPSIBGV` and `slotPSIBFV` at
-- `m = 2, d = 4, t = 17, ζ = 9, q = 37, b = 2, ℓ = 3, k = 2, r = 2`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![5, 3], ![11, 6]]
    let bins : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) :=
      ![![[3, 7, 11], [1, 4]], ![[2, 5, 9], [8]]]
    let outBGV := slotPSIBGVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasksRes psiWitBinsRes psiWitCtRes
    let outBFV := slotPSIBFVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasksRes psiWitBinsRes psiWitCtRes
    outBGV = ([2, 8, 14, 29], [18, 25, 26, 22]) ∧ outBGV ≠ psiWitZeroRes ∧
    ctResidues (slotPSIBGV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 3
      (psiWitRlkSpec 37) 2 2 masks bins (psiWitCtSpec 37)) =
      ([2, 8, 14, 29], [18, 25, 26, 22]) ∧
    outBFV = ([15, 4, 3, 11], [17, 21, 35, 19]) ∧ outBFV ≠ psiWitZeroRes ∧
    ctResidues (slotPSIBFV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 3
      (psiWitRlkSpec 37) 2 2 masks bins (psiWitCtSpec 37)) =
      ([15, 4, 3, 11], [17, 21, 35, 19]) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hg : slotPSIBGVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasksRes psiWitBinsRes psiWitCtRes = ([2, 8, 14, 29], [18, 25, 26, 22]) := by
    rw [slotPSIBGVResidues, psiWitCoeffs_psi psiWitHprim]
    decide +kernel
  have hf : slotPSIBFVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasksRes psiWitBinsRes psiWitCtRes = ([15, 4, 3, 11], [17, 21, 35, 19]) := by
    rw [slotPSIBFVResidues, psiWitCoeffs_psi psiWitHprim]
    decide +kernel
  refine ⟨hg, fun h => absurd (hg.symm.trans h) (by decide), ?_,
    hf, fun h => absurd (hf.symm.trans h) (by decide), ?_⟩
  · rw [← slotPSIBGVResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 2 2
      (fun _ _ => by decide), psiWitRlkSpec_res, psiWitCtSpec_res]
    exact hg
  · rw [← slotPSIBFVResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 2 2
      (fun _ _ => by decide), psiWitRlkSpec_res, psiWitCtSpec_res]
    exact hf

-- Witness 4: Active partitioned `α = 2` packed BGV and BFV PSI at
-- `m = 2, d = 4, t = 17, ζ = 9, q = 37, b = 2, ℓ = 3, k = 2, r = 2`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let masks : Fin 2 → Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 :=
      ![![![5, 3], ![11, 6]], ![![2, 7], ![4, 9]]]
    let chunks : Fin 2 → Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) :=
      ![![![[3, 4], [1, 5]], ![[7, 8], [2, 9]]],
        ![![[6, 10], [3, 12]], ![[1, 11], [5, 13]]]]
    let expG := [([2, 30, 11, 14], [35, 26, 27, 0]), ([31, 27, 17, 23], [21, 28, 13, 32])]
    let expF := [([19, 4, 4, 30], [28, 2, 34, 25]), ([2, 21, 18, 14], [24, 8, 35, 10])]
    slotPSIPartitionedBGVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasks2Res psiWitChunks2Res psiWitCtRes = expG ∧
    (slotPSIPartitionedBGV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 3
      (psiWitRlkSpec 37) 2 2 masks chunks (psiWitCtSpec 37)).toList.map ctResidues = expG ∧
    slotPSIPartitionedBFVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasks2Res psiWitChunks2Res psiWitCtRes = expF ∧
    (slotPSIPartitionedBFV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 3
      (psiWitRlkSpec 37) 2 2 masks chunks (psiWitCtSpec 37)).toList.map ctResidues = expF := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hc0 : slotPSICoeffsResidues 17 9 2 2 psiWitMasksRes
      ([[3, 4], [1, 5]], [[7, 8], [2, 9]]) = psiWitPtsC0 := psiWitCoeffs_c0 psiWitHprim
  have hc1 : slotPSICoeffsResidues 17 9 2 2 ([2, 7], [4, 9])
      ([[6, 10], [3, 12]], [[1, 11], [5, 13]]) = psiWitPtsC1 := psiWitCoeffs_c1 psiWitHprim
  have hg : slotPSIPartitionedBGVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasks2Res psiWitChunks2Res psiWitCtRes =
      [([2, 30, 11, 14], [35, 26, 27, 0]), ([31, 27, 17, 23], [21, 28, 13, 32])] := by
    simp only [slotPSIPartitionedBGVResidues, slotPSIBGVResidues, psiWitMasks2Res, psiWitChunks2Res,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, hc0, hc1]
    decide +kernel
  have hf : slotPSIPartitionedBFVResidues 17 9 37 2 3 2 2 psiWitRlkRes
      psiWitMasks2Res psiWitChunks2Res psiWitCtRes =
      [([19, 4, 4, 30], [28, 2, 34, 25]), ([2, 21, 18, 14], [24, 8, 35, 10])] := by
    simp only [slotPSIPartitionedBFVResidues, slotPSIBFVResidues, psiWitMasks2Res, psiWitChunks2Res,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, hc0, hc1]
    decide +kernel
  refine ⟨hg, ?_, hf, ?_⟩
  · rw [← slotPSIPartitionedBGVResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 2 2
      (fun _ _ _ => by decide), psiWitRlkSpec_res, psiWitCtSpec_res]
    exact hg
  · rw [← slotPSIPartitionedBFVResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 2 2
      (fun _ _ _ => by decide), psiWitRlkSpec_res, psiWitCtSpec_res]
    exact hf

-- Witness 5a: Boundary corners (`r = 0`, `bin = []`, and `r = 1, bin = [0]` at `t = 0`; `k = 0`,
-- `r = 0`, `r = 1`, BFV `k = 1, q = 0`, `d = 0, q = 0`, and `q = 1`).
private example :
    psiBinCoeffsResidues 0 0 [1, 2] = [0, 0, 0] ∧ psiBinCoeffsResidues 0 5 [] = [5] ∧
    psiBinCoeffsResidues 0 1 [0] = [0, 1] ∧
    psiBinCoeffsResidues 0 1 [0] = (psiBinCoeffs (1 : ZMod 0) [(0 : ZMod 0)]).map ZMod.val ∧
    slotPolyEvalBGVResidues 4 0 2 3 0 2 psiWitRlkRes [] psiWitCtRes = psiWitZeroRes ∧
    slotPolyEvalBGVResidues 4 0 2 3 2 0 psiWitRlkRes [] psiWitCtRes = psiWitZeroRes ∧
    slotPolyEvalBGVResidues 4 37 2 3 1 1 psiWitRlkRes psiWitCsRes psiWitCtRes =
      ([0, 0, 0, 0], [1, 35, 3, 33]) ∧
    slotPolyEvalBFVResidues 4 17 0 2 3 1 2 psiWitRlkRes psiWitCsRes psiWitCtRes = psiWitZeroRes ∧
    slotPolyEvalBFVResidues 4 17 37 2 3 2 1 psiWitRlkRes psiWitCsRes psiWitCtRes =
      ([24, 27, 13, 26], [31, 4, 21, 15]) ∧
    slotPolyEvalBGVResidues 0 0 2 3 2 2 [] [] ([], []) = ([], []) ∧
    slotPolyEvalBFVResidues 0 17 0 2 3 2 2 [] [] ([], []) = ([], []) ∧
    slotPolyEvalBGVResidues 4 1 2 3 2 2 psiWitRlkRes psiWitCsRes psiWitCtRes = psiWitZeroRes := by
  decide +kernel

-- Witness 5b: Exact-agreement boundary checks at `α = 0, q = 0` and BFV `k = 1, q = 0`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    slotPSIPartitionedBGVResidues 17 9 0 2 3 2 2 psiWitRlkRes [] [] psiWitCtRes = [] ∧
    slotPSIPartitionedBFVResidues 17 9 0 2 3 2 2 psiWitRlkRes [] [] psiWitCtRes = [] ∧
    ctResidues (slotPolyEvalBFV 17 2 3 (psiWitRlkSpec 0) 1 2 psiWitCsSpec (psiWitCtSpec 0)) =
      psiWitZeroRes ∧
    (slotPSIPartitionedBGV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 3
      (psiWitRlkSpec 0) 2 2 Fin.elim0 Fin.elim0 (psiWitCtSpec 0)).toList.map ctResidues = [] ∧
    (slotPSIPartitionedBFV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 3
      (psiWitRlkSpec 0) 2 2 Fin.elim0 Fin.elim0 (psiWitCtSpec 0)).toList.map ctResidues = [] := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [← slotPolyEvalBFVResidues_eq 2 1 2 (fun _ h _ => by omega)]
    decide +kernel
  · rw [← slotPSIPartitionedBGVResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 2 2
      (fun h _ _ => absurd rfl h)]
    rfl
  · rw [← slotPSIPartitionedBFVResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 2 2
      (fun h _ _ => absurd rfl h)]
    rfl

-- Witness 6a: Guard separation for `psiBinCoeffsResidues_eq` (`r = 1, bin = [1], t = 0`).
private example :
    psiBinCoeffsResidues 0 1 [1] = [0, 1] ∧
    (psiBinCoeffs (1 : ZMod 0) [(1 : ZMod 0)]).map ZMod.val = [1, 1] ∧
    psiBinCoeffsResidues 0 1 [1] ≠ (psiBinCoeffs (1 : ZMod 0) [(1 : ZMod 0)]).map ZMod.val := by
  have h1 : psiBinCoeffsResidues 0 1 [1] = [0, 1] := by decide +kernel
  have h2 : (psiBinCoeffs (1 : ZMod 0) [(1 : ZMod 0)]).map ZMod.val = [1, 1] := by decide +kernel
  exact ⟨h1, h2, fun heq => absurd (h1.symm.trans (heq.trans h2)) (by decide)⟩

private theorem psiWitSepPt_eq
    (hprim : letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2))
    (bins : Fin 2 → Fin 2 → List (ZMod 17)) (idx : ℕ)
    (he : slotEncodeResidues 17 9 ([1, 0], [0, 0]) = [13, 9, 1, 2])
    (hb : ∀ (row col : Fin 2),
      (psiBinCoeffsResidues 17 ((![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ZMod 17) row col).val
        ((bins row col).map ZMod.val)).getD idx 0 =
      if row.val = 0 ∧ col.val = 0 then 1 else 0) :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17) hprim
      (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ZMod 17) bins idx).coeffs 0 = -4 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 0], ![0, 0]]
  have hres : psiSlotPlaintextResidues 17 9 (slotMatrixResidues masks)
      (List.ofFn fun col => (bins 0 col).map ZMod.val,
        List.ofFn fun col => (bins 1 col).map ZMod.val) idx = [-4, -8, 1, 2] := by
    have h00 : (psiBinCoeffsResidues 17 (masks 0 (Fin.cast rfl (0 : Fin 2))).val
        ((bins 0 0).map ZMod.val)).getD idx 0 = 1 := by simpa [masks] using hb 0 0
    have h01 : (psiBinCoeffsResidues 17 (masks 0 (Fin.cast rfl (1 : Fin 2))).val
        ((bins 0 1).map ZMod.val)).getD idx 0 = 0 := by simpa [masks] using hb 0 1
    have h10 : (psiBinCoeffsResidues 17 (masks 1 (Fin.cast rfl (0 : Fin 2))).val
        ((bins 1 0).map ZMod.val)).getD idx 0 = 0 := by simpa [masks] using hb 1 0
    have h11 : (psiBinCoeffsResidues 17 (masks 1 (Fin.cast rfl (1 : Fin 2))).val
        ((bins 1 1).map ZMod.val)).getD idx 0 = 0 := by simpa [masks] using hb 1 1
    simp only [psiSlotPlaintextResidues, slotMatrixResidues,
      show (2 ^ 2 / 2 : ℕ) = 2 from rfl, List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons,
      List.zip_nil_right, List.map_cons, List.map_nil]
    rw [show (Fin.succ 0 : Fin 2) = (1 : Fin 2) from rfl, h00, h01, h10, h11, he]
    exact show [13, 9, 1, 2].map (valMinAbsResidue 17) = [-4, -8, 1, 2] by decide +kernel
  exact congrArg (fun l => l.getD 0 0)
    ((psiSlotPlaintextResidues_eq (by decide : 1 ≤ 2) (9 : ZMod 17) hprim masks bins idx).symm.trans
      hres)

-- Witness 6b: Guard separations for BGV `q = 0` guards (`slotPolyEvalBGV`, `slotPSIBGV`,
-- `slotPSIPartitionedBGV`) at `m = 2, d = 4, t = 17, ζ = 9, k = 1, r = 1, α = 1`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let rlk : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
    let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 0], ![0, 0]]
    let bins : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) := ![![[], []], ![[], []]]
    let ct1 : Ciphertext 4 0 := ⟨0, 1⟩
    slotPolyEvalBGVResidues 4 0 2 0 1 1 [] (List.ofFn fun _ : Fin 1 => [1, 0, 0, 0])
      (ctResidues ct1) ≠ ctResidues (slotPolyEvalBGV 2 0 rlk 1 1 (fun _ => 1) ct1) ∧
    slotPSIBGVResidues 17 9 0 2 0 1 1 [] ([1, 0], [0, 0]) ([[], []], [[], []]) (ctResidues ct1) ≠
      ctResidues (slotPSIBGV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim
        2 0 rlk 1 1 masks bins ct1) ∧
    slotPSIPartitionedBGVResidues 17 9 0 2 0 1 1 [] [([1, 0], [0, 0])] [([[], []], [[], []])]
        (ctResidues ct1) ≠
      (slotPSIPartitionedBGV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 0 rlk 1 1
        (fun _ : Fin 1 => masks) (fun _ : Fin 1 => bins) ct1).toList.map ctResidues := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let rlk : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
  let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 0], ![0, 0]]
  let bins : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) := ![![[], []], ![[], []]]
  let ct1 : Ciphertext 4 0 := ⟨0, 1⟩
  have hpt0 := psiWitSepPt_eq psiWitHprim bins 0
    (psiWitEncode_eq psiWitHprim 13 9 1 2 [1, 0] [0, 0]
      (by decide) (by decide) (by decide) (by decide) rfl rfl)
    fun row col => by fin_cases row <;> fin_cases col <;> decide +kernel
  have hpsi_ne :
      slotPSIBGVResidues 17 9 0 2 0 1 1 [] ([1, 0], [0, 0]) ([[], []], [[], []]) (ctResidues ct1) ≠
      ctResidues (slotPSIBGV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim
        2 0 rlk 1 1 masks bins ct1) :=
    fun h => by
      have h0 := congrArg (fun p => p.2.getD 0 0) h
      simp only [slotPSIBGVResidues, slotPolyEvalBGVResidues, slotBSGSWithResidues, slotPSIBGV,
        slotPolyEvalBGV, slotBSGSWith, ctResidues, polyResidues, decide_true, Bool.or_true,
        Bool.true_or, ↓reduceIte, one_ne_zero, or_self, ↓reduceDIte, Fin.foldl_succ_last,
        Fin.foldl_zero, Fin.val_last, slotPlainMul, materializeCiphertext_eq,
        List.getD_eq_getElem?_getD, List.getElem?_replicate,
        show 0 < 2 * ([1, 0] : List ℕ).length by decide, Option.getD_some,
        Ciphertext.body_add, Ciphertext.body_zero, zero_add] at h0
      change (0 : ℕ) = ((castPoly (q := 0) (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17)
        psiWitHprim masks bins 0) * (1 : Negacyclic (ZMod 0) (2 ^ 2))).coeffs 0).val at h0
      rw [mul_one, show (castPoly (q := 0) (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17)
          psiWitHprim masks bins 0)).coeffs 0 = (-4 : ZMod 0) from
            congrArg (Int.cast : ℤ → ZMod 0) hpt0] at h0
      exact (by decide : ((-4 : ℤ) : ZMod 0) ≠ 0) (by simpa [ZMod.val_zero] using h0.symm)
  refine ⟨fun h => ?_, hpsi_ne, fun h => hpsi_ne (by
    simpa [slotPSIPartitionedBGVResidues, slotPSIPartitionedBGV] using
      congrArg (fun l => l.getD 0 ([], [])) h)⟩
  have h0 := congrArg (fun p => p.2.getD 0 0) h
  simp only [slotPolyEvalBGVResidues, slotBSGSWithResidues, slotPolyEvalBGV, slotBSGSWith,
    ctResidues, polyResidues, decide_true, Bool.or_true, ↓reduceIte, one_ne_zero, or_self,
    ↓reduceDIte, Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_last, slotPlainMul,
    materializeCiphertext_eq, castPoly, Negacyclic.coeffs_one] at h0
  rw [show (powTableVec (fun x y => mulRelin 2 0 { entries := Fin.elim0 } x y)
      (⟨0, 1⟩ : Ciphertext 4 0) ⟨0, 1⟩ (1 - 1))[0] = ⟨0, 1⟩ from rfl] at h0
  norm_num at h0

-- Witness 6c: Guard separation for BFV `q = 0` guards (`slotPolyEvalBFV`, `slotPSIBFV`,
-- `slotPSIPartitionedBFV`) at `m = 2, d = 4, t = 17, ζ = 9, k = 2, r = 1, α = 1`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let rlk : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
    let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 0], ![0, 0]]
    let bins : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) := ![![[0], []], ![[], []]]
    let ct1 : Ciphertext 4 0 := ⟨0, 1⟩
    slotPolyEvalBFVResidues 4 17 0 2 0 2 1 [] [[0, 0, 0, 0], [1, 0, 0, 0]] (ctResidues ct1) ≠
      ctResidues (slotPolyEvalBFV 17 2 0 rlk 2 1 (fun i => if i = 1 then 1 else 0) ct1) ∧
    slotPSIBFVResidues 17 9 0 2 0 2 1 [] ([1, 0], [0, 0]) ([[0], []], [[], []]) (ctResidues ct1) ≠
      ctResidues (slotPSIBFV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim
        2 0 rlk 2 1 masks bins ct1) ∧
    slotPSIPartitionedBFVResidues 17 9 0 2 0 2 1 [] [([1, 0], [0, 0])] [([[0], []], [[], []])]
        (ctResidues ct1) ≠
      (slotPSIPartitionedBFV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim 2 0 rlk 2 1
        (fun _ : Fin 1 => masks) (fun _ : Fin 1 => bins) ct1).toList.map ctResidues := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let rlk : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
  let masks : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![1, 0], ![0, 0]]
  let bins : Fin 2 → Fin (2 ^ 2 / 2) → List (ZMod 17) := ![![[0], []], ![[], []]]
  let ct1 : Ciphertext 4 0 := ⟨0, 1⟩
  have hz0 : BFV.trivialCt 17 (q := 0) (0 : Negacyclic ℤ 4) = 0 := by ext i <;> simp [BFV.trivialCt]
  have hz1 : BFV.trivialCt 17 (q := 0) (BFV.plainLift (1 : Negacyclic (ZMod 17) 4)) = 0 := by
    ext i <;> simp [BFV.trivialCt, BFV.delta]
  have hpt1 := psiWitSepPt_eq psiWitHprim bins 1 (psiWitEncode_eq psiWitHprim 13 9 1 2 [1, 0] [0, 0]
    (by decide) (by decide) (by decide) (by decide) rfl rfl)
    fun row col => by fin_cases row <;> fin_cases col <;> decide +kernel
  have hpsi_ne :
      slotPSIBFVResidues 17 9 0 2 0 2 1 [] ([1, 0], [0, 0]) ([[0], []], [[], []]) (ctResidues ct1) ≠
      ctResidues (slotPSIBFV (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim
        2 0 rlk 2 1 masks bins ct1) := fun h => by
    have h0 := congrArg (fun p => p.2.getD 0 0) h
    simp only [slotPSIBFVResidues, slotPolyEvalBFVResidues, slotBSGSWithResidues, slotPSIBFV,
      slotPolyEvalBFV, slotBSGSWith, hz0, hz1, ctResidues, polyResidues, decide_true, Bool.or_true,
      Bool.true_or, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, or_self, ↓reduceDIte,
      Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_castSucc, Fin.val_last, slotPlainMul,
      materializeCiphertext_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      show 0 < 2 * ([1, 0] : List ℕ).length by decide, Option.getD_some,
      Ciphertext.body_add, Ciphertext.body_zero, zero_add, Negacyclic.coeffs_add,
      Pi.add_apply] at h0
    change (0 : ℕ) = ((castPoly (q := 0) (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17)
      psiWitHprim masks bins 0) * (0 : Negacyclic (ZMod 0) (2 ^ 2))).coeffs 0 +
      (castPoly (q := 0) (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim
        masks bins 1) * (1 : Negacyclic (ZMod 0) (2 ^ 2))).coeffs 0).val at h0
    simp only [mul_zero, Negacyclic.coeffs_zero, Pi.zero_apply, zero_add, mul_one] at h0
    rw [show (castPoly (q := 0) (psiSlotPlaintext (by decide : 1 ≤ 2) (9 : ZMod 17) psiWitHprim
        masks bins 1)).coeffs 0 = (-4 : ZMod 0) from congrArg (Int.cast : ℤ → ZMod 0) hpt1] at h0
    exact (by decide : ((-4 : ℤ) : ZMod 0) ≠ 0) (by simpa [ZMod.val_zero] using h0.symm)
  refine ⟨fun h => ?_, hpsi_ne, fun h => hpsi_ne (by
    simpa [slotPSIPartitionedBFVResidues, slotPSIPartitionedBFV] using
      congrArg (fun l => l.getD 0 ([], [])) h)⟩
  have h0 := congrArg (fun p => p.2.getD 0 0) h
  simp only [slotPolyEvalBFVResidues, slotBSGSWithResidues, slotPolyEvalBFV, slotBSGSWith, hz0, hz1,
    ctResidues, polyResidues, decide_true, Bool.or_true, ↓reduceIte, OfNat.ofNat_ne_zero,
    one_ne_zero, or_self, ↓reduceDIte, Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_castSucc,
    Fin.val_last, slotPlainMul, materializeCiphertext_eq, castPoly, Negacyclic.coeffs_one] at h0
  rw [show (powTableVec (fun x y => BFV.mul 17 2 0 { entries := Fin.elim0 } x y) 0
      (⟨0, 1⟩ : Ciphertext 4 0) (2 - 1))[1] = ⟨0, 1⟩ from rfl] at h0
  norm_num at h0

end Cslib.Crypto.RLWE.SlotBatching
