/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTimeCore
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTime
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Probabilistic Security Games and CRHF Reductions for SCITT-Inspired MMR Receipts

This module lifts the deterministic collision extractors of
`CslibFrontier.Crypto.Protocols.Transparency.SCITT` (with their polynomial-time certificates from
`CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTime`) to canonical probabilistic security
games (`Cslib.Crypto.Game`) over a parameter-indexed digest family `Digest : Param → Type` with
zero-loss, uniform strict-PPT reductions to setup-parameterized collision resistance
(`Cslib.Crypto.CollisionResistantForOn`):

1. **SCITT MMR inclusion receipt soundness (`mmrInclusionForgeryGame`, `MMRInclusionSound`):**
   the adversary outputs `(leaves, index, forgedLeaf, receipt)` and wins iff
   `index < leaves.length`, `forgedLeaf ≠ leaves[index]`, and `verifyMMRInclusion` accepts
   `forgedLeaf` against `mmrRoot`.
   The explicit reduction `mmrInclusionForgerToCollisionFinder` invokes
   `extractMMRInclusionCollision`, achieves zero probability loss
   (`succProbability_mmrInclusionForgeryGame_le_collisionGameFor`), is certified uniform strict PPT
   (`isPPTOn_mmrInclusionForgerToCollisionFinder`), and transfers `CollisionResistantForOn` to
   `MMRInclusionSound` (`mmrInclusionSound_of_collisionResistantForOn`).
2. **SCITT MMR consistency receipt soundness (`mmrConsistencyEquivocationGame`,
   `MMRConsistencySound`):** the adversary outputs `(firstLeaves, secondLeaves, receipt)` and wins
   iff `firstLeaves ≠ secondLeaves.take firstLeaves.length` and `verifyMMRConsistency` accepts
   `receipt` between `mmrRoot firstLeaves` and `mmrRoot secondLeaves`. The explicit reduction
   `mmrConsistencyEquivocatorToCollisionFinder` invokes `extractMMRConsistencyCollision`, achieves
   zero probability loss (`succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor`), is
   certified uniform strict PPT (`isPPTOn_mmrConsistencyEquivocatorToCollisionFinder`), and
   transfers `CollisionResistantForOn` to `MMRConsistencySound`
   (`mmrConsistencySound_of_collisionResistantForOn`).

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.MMRInclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.Transparency.encMMRInclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.Transparency.MMRInclusionForger`,
  `Cslib.Crypto.Protocols.Transparency.isMMRInclusionForgery`,
  `Cslib.Crypto.Protocols.Transparency.mmrInclusionForgeryGame`,
  `Cslib.Crypto.Protocols.Transparency.MMRInclusionSound`,
  `Cslib.Crypto.Protocols.Transparency.mmrInclusionForgerToCollisionFinder`: SCITT MMR inclusion
  receipt security game and explicit collision reduction.
* `Cslib.Crypto.Protocols.Transparency.MMRConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.encMMRConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.MMRConsistencyEquivocator`,
  `Cslib.Crypto.Protocols.Transparency.isMMRConsistencyEquivocation`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencyEquivocationGame`,
  `Cslib.Crypto.Protocols.Transparency.MMRConsistencySound`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencyEquivocatorToCollisionFinder`: SCITT MMR
  consistency receipt security game and explicit collision reduction.

## Main results

* `Cslib.Crypto.Protocols.Transparency.succProbability_mmrInclusionForgeryGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_mmrInclusionForgerToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.mmrInclusionSound_of_collisionResistantForOn`: zero-loss,
  certified strict-PPT inclusion soundness reduction from `CollisionResistantForOn`.
* `succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_mmrConsistencyEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencySound_of_collisionResistantForOn`: zero-loss,
  certified strict-PPT consistency soundness reduction from `CollisionResistantForOn`.

## References

* H. Birkholz, A. Delignat-Lavaud, C. Fournet, Y. Deshpande, S. Lasker, *An Architecture for
  Trustworthy and Transparent Digital Supply Chains*, RFC 9943 (June 2026), Sections 5.1.3 and 7.
* O. Steele, H. Birkholz, A. Delignat-Lavaud, C. Fournet, *CBOR Object Signing and Encryption
  (COSE) Receipts*, RFC 9942 (June 2026), Sections 4-5 (COSE receipt framework and
  `RFC9162_SHA256` profile; does not specify an MMR profile).
* R. Bryce, J. Geater, *COSE Receipts for MMRs*, Internet-Draft
  `draft-bryce-cose-receipts-mmr-profile-05` (November 2026), Sections 3-7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1-8.1.1 (Attack Game 8.1 and Definitions 8.1-8.2,
  printed pp. 290-291).
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Digest-serialization transport helpers for SCITT MMR verification and receipts -/

private def mapMMRPeak {D₁ D₂ : Type} (f : D₁ → D₂) (pk : MMRPeak D₁) : MMRPeak D₂ :=
  ⟨pk.height, f pk.digest⟩

private def mapMMRPeakAscent {D₁ D₂ : Type} (f : D₁ → D₂) (asc : MMRPeakAscent D₁) :
    MMRPeakAscent D₂ :=
  ⟨asc.targetPeakIndex, asc.path.map f⟩

private def mapMMRInclusionReceipt {D₁ D₂ : Type} (f : D₁ → D₂) (r : MMRInclusionReceipt D₁) :
    MMRInclusionReceipt D₂ :=
  ⟨r.peakIndex, r.mountainPath.map f, r.peaks.map (mapMMRPeak f)⟩

private def mapMMRConsistencyReceipt {D₁ D₂ : Type} (f : D₁ → D₂)
    (r : MMRConsistencyReceipt D₁) : MMRConsistencyReceipt D₂ :=
  ⟨r.oldPeaks.map (mapMMRPeak f), r.newPeaks.map (mapMMRPeak f),
    r.ascentPaths.map (mapMMRPeakAscent f)⟩

private theorem mapMMRPeak_injective {D₁ D₂ : Type} {f : D₁ → D₂} (hf : Function.Injective f) :
    Function.Injective (mapMMRPeak f) := fun a b h => by
  cases a
  cases b
  simp only [mapMMRPeak, MMRPeak.mk.injEq] at h
  exact congrArg₂ MMRPeak.mk h.1 (hf h.2)

private theorem mmrPeakOffset_map {D₁ D₂ : Type} (f : D₁ → D₂) (peaks : List (MMRPeak D₁))
    (j : ℕ) : mmrPeakOffset (peaks.map (mapMMRPeak f)) j = mmrPeakOffset peaks j := by
  unfold mmrPeakOffset mmrPeakSize
  rw [← List.map_take, List.foldl_map]
  rfl

private theorem mmrPerfectRoot_toBytes {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (h : ℕ) (xs : List (List UInt8)),
      mmrPerfectRoot (fun xs => toBytes (H xs)) id h xs = toBytes (mmrPerfectRoot H toBytes h xs)
  | 0, _ => rfl
  | h + 1, xs => by
    simp only [mmrPerfectRoot, mmrPerfectRoot_toBytes H toBytes h, mmrNodeHash, mmrNodeInput, id_eq]

private theorem mmrPerfectSubtreePath_toBytes {D : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (peakH targetH subIdx : ℕ) (xs : List (List UInt8)),
      mmrPerfectSubtreePath (fun xs => toBytes (H xs)) id peakH targetH subIdx xs =
        (mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs).map toBytes
  | 0, _, _, _ => rfl
  | peakH + 1, targetH, subIdx, xs => by
    unfold mmrPerfectSubtreePath
    dsimp only
    split_ifs <;>
      simp [mmrPerfectSubtreePath_toBytes H toBytes peakH, mmrPerfectRoot_toBytes]

private theorem mmrBagPeaks_toBytes {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (peaks : List (MMRPeak D)),
      mmrBagPeaks (fun xs => toBytes (H xs)) id (peaks.map (mapMMRPeak toBytes)) =
        toBytes (mmrBagPeaks H toBytes peaks)
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    change mmrBagNodeHash (fun xs => toBytes (H xs)) id p.height (toBytes p.digest)
      (mmrBagPeaks (fun xs => toBytes (H xs)) id ((q :: rest).map (mapMMRPeak toBytes))) = _
    rw [mmrBagPeaks_toBytes H toBytes (q :: rest)]
    rfl

private theorem mmrPeaks_toBytes {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) :
    mmrPeaks (fun xs => toBytes (H xs)) id leaves =
      (mmrPeaks H toBytes leaves).map (mapMMRPeak toBytes) := by
  have hmerge : ∀ (stack : List (MMRPeak D)) (p : MMRPeak D),
      mmrMerge (fun xs => toBytes (H xs)) id (stack.map (mapMMRPeak toBytes))
        (mapMMRPeak toBytes p) = (mmrMerge H toBytes stack p).map (mapMMRPeak toBytes) := by
    intro stack
    induction stack with
    | nil =>
      intro _
      rfl
    | cons top rest ih =>
      intro p
      simp only [List.map_cons, mmrMerge, mapMMRPeak]
      split_ifs
      · exact ih ⟨p.height + 1, mmrNodeHash H toBytes (p.height + 1) top.digest p.digest⟩
      · rfl
  have hfold : ∀ (ls : List (List UInt8)) (acc : List (MMRPeak D)),
      ls.foldl (fun a x => mmrMerge (fun xs => toBytes (H xs)) id a
        ⟨0, leafHash (fun xs => toBytes (H xs)) x⟩) (acc.map (mapMMRPeak toBytes)) =
      (ls.foldl (fun a x => mmrMerge H toBytes a ⟨0, leafHash H x⟩) acc).map
        (mapMMRPeak toBytes) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      rfl
    | cons x tl ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [show (⟨0, leafHash (fun xs => toBytes (H xs)) x⟩ : MMRPeak (List UInt8)) =
        mapMMRPeak toBytes ⟨0, leafHash H x⟩ from rfl, hmerge, ih]
  unfold mmrPeaks mmrPeaksRev
  have hrev := hfold leaves []
  simp only [List.map_nil] at hrev
  rw [hrev, ← List.map_reverse]

private theorem extractMMRBagCollision_toBytes {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes) :
    ∀ (peaks₁ peaks₂ : List (MMRPeak D)),
      extractMMRBagCollision (fun xs => toBytes (H xs)) id
          (peaks₁.map (mapMMRPeak toBytes)) (peaks₂.map (mapMMRPeak toBytes)) =
        extractMMRBagCollision H toBytes peaks₁ peaks₂
  | peaks₁, peaks₂ => by
    have hbagIn : ∀ ps : List (MMRPeak D),
        mmrBagInput (fun xs => toBytes (H xs)) id (ps.map (mapMMRPeak toBytes)) =
          mmrBagInput H toBytes ps := fun ps => by
      match ps with
      | [] => rfl
      | [_] => rfl
      | p :: q :: rest =>
        change mmrBagNodeInput id p.height (toBytes p.digest)
          (mmrBagPeaks (fun xs => toBytes (H xs)) id ((q :: rest).map (mapMMRPeak toBytes))) = _
        rw [mmrBagPeaks_toBytes]
        rfl
    unfold extractMMRBagCollision
    simp only [mmrBagPeaks_toBytes, hinj.ne_iff, hbagIn]
    by_cases hne : mmrBagPeaks H toBytes peaks₁ ≠ mmrBagPeaks H toBytes peaks₂
    · rw [ite_eq_left hne, ite_eq_left hne]
    · rw [ite_eq_right hne, ite_eq_right hne]
      by_cases huv : mmrBagInput H toBytes peaks₁ ≠ mmrBagInput H toBytes peaks₂
      · rw [ite_eq_left huv, ite_eq_left huv]
      · rw [ite_eq_right huv, ite_eq_right huv]
        match peaks₁, peaks₂ with
        | _ :: q₁ :: r₁, _ :: q₂ :: r₂ =>
          exact extractMMRBagCollision_toBytes hinj (q₁ :: r₁) (q₂ :: r₂)
        | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] => rfl

private theorem extractMMRAscentCollision_toBytes {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (startH idx : ℕ) (d₁ d₂ : D) (path₁ path₂ : List D) :
    extractMMRAscentCollision (fun xs => toBytes (H xs)) id startH idx
        (toBytes d₁) (toBytes d₂) (path₁.map toBytes) (path₂.map toBytes) =
      extractMMRAscentCollision H toBytes startH idx d₁ d₂ path₁ path₂ := by
  have hfold : ∀ (pairs : List (D × D)) (st : MMRAscentColState D),
      ((pairs.map (Prod.map toBytes toBytes)).foldl
        (mmrAscentColStep (fun xs => toBytes (H xs)) id)
        ⟨st.height, st.idx, toBytes st.d₁, toBytes st.d₂, st.found⟩).found =
      (pairs.foldl (mmrAscentColStep H toBytes) st).found := by
    intro pairs
    induction pairs with
    | nil =>
      intro _
      rfl
    | cons p rest ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons, mmrAscentColStep]
      by_cases hfound : st.found.isSome = true
      · rw [ite_eq_left hfound, ite_eq_left hfound]
        exact ih st
      · rw [ite_eq_right hfound, ite_eq_right hfound]
        simp only [mmrNodeInput, id_eq, hinj.eq_iff]
        exact ih ⟨st.height + 1, st.idx / 2, _, _, _⟩
  unfold extractMMRAscentCollision
  rw [List.zip_map]
  exact hfold (path₁.zip path₂) ⟨startH, idx, d₁, d₂, none⟩

private theorem extractMMRPerfectLeafCollision_toBytes {D : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hinj : Function.Injective toBytes) :
    ∀ (h : ℕ) (xs ys : List (List UInt8)),
      extractMMRPerfectLeafCollision (fun xs => toBytes (H xs)) id h xs ys =
        extractMMRPerfectLeafCollision H toBytes h xs ys
  | 0, _, _ =>
    ite_congr (by simp only [hinj.eq_iff]) (fun _ => rfl) (fun _ => rfl)
  | h + 1, xs, ys => by
    unfold extractMMRPerfectLeafCollision
    simp only [mmrPerfectRoot_toBytes, mmrNodeInput, id_eq,
      extractMMRPerfectLeafCollision_toBytes hinj h]
    exact ite_congr rfl
      (fun _ => ite_congr (by simp only [hinj.eq_iff]) (fun _ => rfl) (fun _ => rfl))
      (fun _ => rfl)

private theorem extractMMRInclusionCollision_toBytes {D : Type} [DecidableEq D] [Inhabited D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (leaves : List (List UInt8)) (index : ℕ) (forgedLeaf : List UInt8)
    (receipt : MMRInclusionReceipt D) :
    extractMMRInclusionCollision (fun xs => toBytes (H xs)) id leaves index forgedLeaf
        (mapMMRInclusionReceipt toBytes receipt) =
      extractMMRInclusionCollision H toBytes leaves index forgedLeaf receipt := by
  unfold extractMMRInclusionCollision
  simp only [mapMMRInclusionReceipt, mmrPeaks_toBytes,
    (List.map_injective_iff.mpr (mapMMRPeak_injective hinj)).ne_iff, List.length_map]
  refine ite_congr rfl (fun _ => extractMMRBagCollision_toBytes hinj _ _) fun _ =>
    ite_congr rfl (fun hp => ?_) (fun _ => rfl)
  simp only [List.getD_map_of_lt (mapMMRPeak toBytes) _ default default hp, mmrPeakOffset_map,
    mapMMRPeak]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine ite_congr (by simp only [hinj.eq_iff]) (fun _ => rfl) fun _ => ?_
  rw [mmrPerfectSubtreePath_toBytes]
  exact extractMMRAscentCollision_toBytes hinj 0 _ _ _ _ _

private theorem extractMMRConsistencyCollision_toBytes {D : Type} [DecidableEq D] [Inhabited D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (L₁ L₂ : List (List UInt8)) (receipt : MMRConsistencyReceipt D) :
    extractMMRConsistencyCollision (fun xs => toBytes (H xs)) id L₁ L₂
        (mapMMRConsistencyReceipt toBytes receipt) =
      extractMMRConsistencyCollision H toBytes L₁ L₂ receipt := by
  unfold extractMMRConsistencyCollision
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [mapMMRConsistencyReceipt, mmrPeaks_toBytes,
    (List.map_injective_iff.mpr (mapMMRPeak_injective hinj)).ne_iff]
  refine ite_congr rfl (fun _ => extractMMRBagCollision_toBytes hinj _ _) fun _ =>
    ite_congr rfl (fun _ => extractMMRBagCollision_toBytes hinj _ _) fun _ => ?_
  rw [List.length_map]
  have hfind : ∀ (l : List ℕ) (f g : ℕ → Option (List UInt8 × List UInt8)),
      (∀ j ∈ l, f j = g j) → l.findSome? f = l.findSome? g := fun l f g hfg => by
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.findSome?_cons, hfg a (by simp)]
      cases g a
      · exact ih fun j hj => hfg j (List.mem_cons_of_mem a hj)
      · rfl
  refine hfind _ _ _ fun j hj => ?_
  unfold mmrConsistencyPeakCheck
  have hasc : (receipt.ascentPaths.map (mapMMRPeakAscent toBytes)).getD j default =
      mapMMRPeakAscent toBytes (receipt.ascentPaths.getD j default) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases receipt.ascentPaths[j]? <;> rfl
  simp only [List.getD_map_of_lt (mapMMRPeak toBytes) _ default default (List.mem_range.mp hj),
    mmrPeakOffset_map, mapMMRPeak, mmrPerfectRoot_toBytes, hinj.eq_iff, hasc, mapMMRPeakAscent,
    List.length_map]
  refine ite_congr rfl (fun _ => rfl) fun _ =>
    ite_congr rfl (fun _ => extractMMRPerfectLeafCollision_toBytes hinj _ _ _) fun _ =>
      ite_congr rfl (fun ht => ?_) (fun _ => rfl)
  simp only [List.getD_map_of_lt (mapMMRPeak toBytes) _ default default ht, mapMMRPeak]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  rw [mmrPerfectSubtreePath_toBytes]
  exact extractMMRAscentCollision_toBytes hinj _ _ _ _ _ _

private theorem computableInPolyTime_mmrPeaksToBytes {γ Param : Type} {Digest : Param → Type}
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool}
    {encDigest : (d : Param) → Digest d ↪ List Bool}
    {toBytes : (d : Param) → Digest d → List UInt8}
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {d : γ → Param} {xs : γ → List (MMRPeak (List Bool))}
    {ys : ∀ x, List (MMRPeak (Digest (d x)))}
    (hd : ComputableInPolyTime d encIn encParam)
    (hxs : ComputableInPolyTime xs encIn (encList (encMMRPeak (List Bool) encBits)))
    (heq : ∀ x, xs x = (ys x).map (mapMMRPeak (encDigest (d x)))) :
    ComputableInPolyTime (fun x => (ys x).map (mapMMRPeak (toBytes (d x))))
      encIn (encList (encMMRPeak (List UInt8) encUInt8List)) := by
  have hpkStep : ComputableInPolyTime
      (fun p : Param × MMRPeak (List Bool) => (p.2.height, (p.1, p.2.digest)))
      (encProd encParam (encMMRPeak (List Bool) encBits))
      (encProd encUnary (encProd encParam encBits)) := by
    realize_ppt
  have hpkBytes : ComputableInPolyTime
      (fun pk : MMRPeak (Σ d : Param, Digest d) =>
        mapMMRPeak (fun p : Σ d : Param, Digest d => toBytes p.1 p.2) pk)
      (encMMRPeak (Σ d : Param, Digest d) (Cslib.Encoding.encSigma encParam encDigest))
      (encMMRPeak (List UInt8) encUInt8List) :=
    encMMRPeak_mk_polyTime (List UInt8) encUInt8List
      (encMMRPeak_height_polyTime _ _ .id') (htoBytes.comp (encMMRPeak_digest_polyTime _ _ .id'))
  exact ((ComputableInPolyTime.map hpkBytes).comp
    ((ComputableInPolyTime.mapWith hpkStep hd hxs).of_enc_eq
      (encD := encList (encMMRPeak (Σ d : Param, Digest d)
        (Cslib.Encoding.encSigma encParam encDigest)))
      (g := fun x => (ys x).map (mapMMRPeak (Sigma.mk (d x)))) fun x => by
        rw [heq x, encList_eq_encList_bits_map (encMMRPeak (Σ d : Param, Digest d)
            (Cslib.Encoding.encSigma encParam encDigest)),
          encList_eq_encList_bits_map (encProd encUnary (encProd encParam encBits))]
        simp only [List.map_map]
        rfl)).of_enc_eq fun _ => by
    simp [mapMMRPeak, List.map_map, Function.comp_def]

/-! ### SCITT MMR inclusion receipt soundness game and reduction -/

/-- Output of a SCITT MMR inclusion-forgery adversary. -/
@[ext]
structure MMRInclusionForgeryOutput (D : Type) where
  /-- Honest MMR leaf sequence. -/
  leaves : List (List UInt8)
  /-- Target leaf index (encoded in unary). -/
  index : ℕ
  /-- Claimed forged leaf payload differing from `leaves[index]`. -/
  forgedLeaf : List UInt8
  /-- Claimed SCITT MMR inclusion receipt. -/
  receipt : MMRInclusionReceipt D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MMRInclusionForgeryOutput D`. -/
enc_structure encMMRInclusionForgeryOutput (D : Type) (encD : D ↪ List Bool) :
    MMRInclusionForgeryOutput D where
  leaves : (encList encUInt8List), index : encUnary, forgedLeaf : encUInt8List,
  receipt : (encMMRInclusionReceipt D encD)

/-- A SCITT MMR inclusion-forgery adversary receives `(n, d)` and outputs an
`MMRInclusionForgeryOutput (Digest d)`. -/
abbrev MMRInclusionForger (Param : Type) (Digest : Param → Type) :=
  (n : ℕ) → (d : Param) → ProbComp (MMRInclusionForgeryOutput (Digest d))

/-- Winning condition for the SCITT MMR inclusion-forgery game. -/
@[expose] def isMMRInclusionForgery {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : MMRInclusionForgeryOutput D) : Bool :=
  if h : out.index < out.leaves.length then
    decide (out.forgedLeaf ≠ out.leaves[out.index]) &&
      verifyMMRInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.receipt
        (mmrRoot H toBytes out.leaves)
  else false

/-- Propositional characterization of `isMMRInclusionForgery`. -/
@[simp, scoped grind =]
theorem isMMRInclusionForgery_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : MMRInclusionForgeryOutput D} :
    isMMRInclusionForgery H toBytes out = true ↔
      ∃ hi : out.index < out.leaves.length,
        out.forgedLeaf ≠ out.leaves[out.index] ∧
        verifyMMRInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.receipt
          (mmrRoot H toBytes out.leaves) = true := by
  unfold isMMRInclusionForgery
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hne, hv⟩ => ⟨h, hne, hv⟩, fun ⟨_, hne, hv⟩ => ⟨hne, hv⟩⟩
  · simp [h]

/-- **SCITT MMR inclusion-forgery game**: draw `d ← setup n`, run `adversary n d`, and accept when
its output satisfies `isMMRInclusionForgery` under `fun xs => H d (encUInt8List xs)`. -/
@[expose] noncomputable def mmrInclusionForgeryGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : MMRInclusionForger Param Digest) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isMMRInclusionForgery (fun xs => H d (encUInt8List xs)) (toBytes d) out

/-- Asymptotic soundness of SCITT MMR inclusion receipts for a parameter-indexed digest family
`Digest : Param → Type`: every uniform strict PPT `MMRInclusionForger` wins
`mmrInclusionForgeryGame` with negligible probability. -/
abbrev MMRInclusionSound {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8) : Prop :=
  Game.Indistinguishable
    (mmrInclusionForgeryGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam)
        (Cslib.Encoding.encSigma encParam fun d =>
          encMMRInclusionForgeryOutput (Digest d) (encDigest d))
        (fun p => Sigma.mk p.2 <$> adversary p.1 p.2))

/-- Explicit collision-finding reduction from an `MMRInclusionForger`: run `adversary n d`,
serialize digests via `toBytes d`, and invoke `extractMMRInclusionCollision`. -/
def mmrInclusionForgerToCollisionFinder {Param : Type} {Digest : Param → Type}
    (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : MMRInclusionForger Param Digest) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractMMRInclusionCollision
      (fun xs => toBytes d (H d (encUInt8List xs))) id
      out.leaves out.index out.forgedLeaf (mapMMRInclusionReceipt (toBytes d) out.receipt))

/-- **Zero-loss SCITT MMR inclusion-soundness reduction**: for every security parameter `n` and
adversary, the MMR inclusion-forgery probability is at most the `collisionGameFor` probability of
`mmrInclusionForgerToCollisionFinder`. -/
theorem succProbability_mmrInclusionForgeryGame_le_collisionGameFor
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (adversary : MMRInclusionForger Param Digest) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (mmrInclusionForgeryGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor setup H valid
        (mmrInclusionForgerToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [mmrInclusionForgeryGame, collisionGameFor, Game.withSetup, collisionExperiment,
    mmrInclusionForgerToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isMMRInclusionForgery (fun xs => H d (encUInt8List xs)) (toBytes d) out
  · simp
  · obtain ⟨hi, hne, hver⟩ := isMMRInclusionForgery_eq_true_iff.mp hwin
    let : Inhabited (Digest d) := ⟨H d []⟩
    obtain ⟨u, v, hcol, huv, hHeq⟩ := extractMMRInclusionCollision_spec (hpair d) hi hver hne
    rw [← extractMMRInclusionCollision_toBytes
      (injective_toBytes_of_digestPairInjective (hpair d))] at hcol
    simp [hcol, unwrapCollisionPair, isCollisionFor, hvalid d hd,
      encUInt8List.injective.ne huv, hHeq]

/-- **PPT efficiency witness for `mmrInclusionForgerToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_mmrInclusionForgerToCollisionFinder {Param : Type} {Digest : Param → Type}
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {adversary : MMRInclusionForger Param Digest}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (Cslib.Encoding.encSigma encParam fun d =>
        encMMRInclusionForgeryOutput (Digest d) (encDigest d))
      (fun p => Sigma.mk p.2 <$> adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => mmrInclusionForgerToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hHBytes :=
    computableInPolyTime_depDigest_toBytes htoBytes (.fst encParam encBits) hH fun _ => rfl
  have hDlenBytes := exists_poly_length_depToBytes_hash hDlen htoBytes
  let encOut := Cslib.Encoding.encSigma encParam fun d =>
    encMMRInclusionForgeryOutput (Digest d) (encDigest d)
  let encP := encProd (encProd encUnary encParam) encOut
  have hview : ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, MMRInclusionForgeryOutput (Digest d)) =>
        (q.2.1, (⟨q.2.2.leaves, q.2.2.index, q.2.2.forgedLeaf,
          mapMMRInclusionReceipt (encDigest q.2.1) q.2.2.receipt⟩ :
          MMRInclusionForgeryOutput (List Bool))))
      encP (encProd encParam (encMMRInclusionForgeryOutput (List Bool) encBits)) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun q => by
      simp only [encOut, Cslib.Encoding.encSigma_apply, encProd_apply,
        encMMRInclusionForgeryOutput_apply, encMMRInclusionForgeryOutputFields,
        encMMRInclusionReceipt_apply, encMMRInclusionReceiptFields, mapMMRInclusionReceipt]
      rw [encList_eq_encList_bits_map (encDigest q.2.1),
        encList_eq_encList_bits_map (encMMRPeak (Digest q.2.1) (encDigest q.2.1)),
        encList_eq_encList_bits_map (encMMRPeak (List Bool) encBits), List.map_map]
      rfl
  have hd := hview.fst'
  have hrcpt := encMMRInclusionForgeryOutput_receipt_polyTime (List Bool) encBits hview.snd'
  have hmpath := computableInPolyTime_depDigestList_toBytes htoBytes hd
    (encMMRInclusionReceipt_mountainPath_polyTime (List Bool) encBits hrcpt) fun _ => rfl
  have hrcptBytes := encMMRInclusionReceipt_mk_polyTime (List UInt8) encUInt8List
    (encMMRInclusionReceipt_peakIndex_polyTime (List Bool) encBits hrcpt) hmpath
    (computableInPolyTime_mmrPeaksToBytes htoBytes hd
      (encMMRInclusionReceipt_peaks_polyTime (List Bool) encBits hrcpt) fun _ => rfl)
  have hstep := computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractMMRInclusionCollision (encIn := encP) hHBytes hDlenBytes .id' hd
      (encMMRInclusionForgeryOutput_leaves_polyTime (List Bool) encBits hview.snd')
      (encMMRInclusionForgeryOutput_index_polyTime (List Bool) encBits hview.snd')
      (encMMRInclusionForgeryOutput_forgedLeaf_polyTime (List Bool) encBits hview.snd') hrcptBytes)
  exact (hAdv.map_pair hstep).congr fun p => by
    simp only [mmrInclusionForgerToCollisionFinder, pmf_norm]
    rfl

/-- **Asymptotic SCITT MMR inclusion receipt soundness from collision resistance**: if `H` is
`CollisionResistantForOn` for a parameter-indexed digest family `Digest : Param → Type` under
`setup` on a domain eventually containing all byte-aligned inputs, `H` and `toBytes` are
polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d)` holds for all `d`, then
SCITT MMR inclusion receipts satisfy `MMRInclusionSound`. -/
theorem mmrInclusionSound_of_collisionResistantForOn {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {setup : ℕ → PMF Param} {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support,
      ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    MMRInclusionSound encParam encDigest setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (mmrInclusionForgerToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_mmrInclusionForgerToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_mmrInclusionForgeryGame_le_collisionGameFor
        setup H toBytes valid hpair adversary n hn

/-! ### SCITT MMR consistency receipt soundness game and reduction -/

/-- Output of a SCITT MMR consistency-equivocation adversary. -/
@[ext]
structure MMRConsistencyEquivocationOutput (D : Type) where
  /-- Earlier MMR leaf sequence `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Later MMR leaf sequence `L₂`. -/
  secondLeaves : List (List UInt8)
  /-- Claimed SCITT MMR consistency receipt between `L₁` and `L₂`. -/
  receipt : MMRConsistencyReceipt D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MMRConsistencyEquivocationOutput D`. -/
enc_structure encMMRConsistencyEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    MMRConsistencyEquivocationOutput D where
  firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List),
  receipt : (encMMRConsistencyReceipt D encD)

/-- A SCITT MMR consistency-equivocation adversary receives `(n, d)` and outputs an
`MMRConsistencyEquivocationOutput (Digest d)`. -/
abbrev MMRConsistencyEquivocator (Param : Type) (Digest : Param → Type) :=
  (n : ℕ) → (d : Param) → ProbComp (MMRConsistencyEquivocationOutput (Digest d))

/-- Winning condition for the SCITT MMR consistency-equivocation game: `firstLeaves` is not a
prefix of `secondLeaves`, yet `verifyMMRConsistency` accepts `receipt` between `mmrRoot firstLeaves`
and `mmrRoot secondLeaves`. -/
@[expose] def isMMRConsistencyEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : MMRConsistencyEquivocationOutput D) : Bool :=
  decide (out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length) &&
    verifyMMRConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
      (mmrRoot H toBytes out.firstLeaves) (mmrRoot H toBytes out.secondLeaves) out.receipt

/-- Propositional characterization of `isMMRConsistencyEquivocation`. -/
@[simp, scoped grind =]
theorem isMMRConsistencyEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : MMRConsistencyEquivocationOutput D} :
    isMMRConsistencyEquivocation H toBytes out = true ↔
      out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length ∧
      verifyMMRConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
        (mmrRoot H toBytes out.firstLeaves) (mmrRoot H toBytes out.secondLeaves) out.receipt =
        true := by
  simp only [isMMRConsistencyEquivocation, Bool.and_eq_true, decide_eq_true_eq]

/-- **SCITT MMR consistency-equivocation game**: draw `d ← setup n`, run `adversary n d`, and accept
when its output satisfies `isMMRConsistencyEquivocation` under `fun xs => H d (encUInt8List xs)`. -/
@[expose] noncomputable def mmrConsistencyEquivocationGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : MMRConsistencyEquivocator Param Digest) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isMMRConsistencyEquivocation (fun xs => H d (encUInt8List xs)) (toBytes d) out

/-- Asymptotic soundness of SCITT MMR consistency receipts for a parameter-indexed digest family
`Digest : Param → Type`: every uniform strict PPT `MMRConsistencyEquivocator` wins
`mmrConsistencyEquivocationGame` with negligible probability. -/
abbrev MMRConsistencySound {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8) : Prop :=
  Game.Indistinguishable
    (mmrConsistencyEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam)
        (Cslib.Encoding.encSigma encParam fun d =>
          encMMRConsistencyEquivocationOutput (Digest d) (encDigest d))
        (fun p => Sigma.mk p.2 <$> adversary p.1 p.2))

/-- Explicit collision-finding reduction from an `MMRConsistencyEquivocator`: run `adversary n d`,
serialize digests via `toBytes d`, and invoke `extractMMRConsistencyCollision`. -/
def mmrConsistencyEquivocatorToCollisionFinder {Param : Type} {Digest : Param → Type}
    (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : MMRConsistencyEquivocator Param Digest) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractMMRConsistencyCollision
      (fun xs => toBytes d (H d (encUInt8List xs))) id
      out.firstLeaves out.secondLeaves (mapMMRConsistencyReceipt (toBytes d) out.receipt))

/-- **Zero-loss SCITT MMR consistency-soundness reduction**: for every security parameter `n` and
adversary, the MMR consistency-equivocation probability is at most the `collisionGameFor`
probability of `mmrConsistencyEquivocatorToCollisionFinder`. -/
theorem succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (adversary : MMRConsistencyEquivocator Param Digest) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (mmrConsistencyEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor setup H valid
        (mmrConsistencyEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [mmrConsistencyEquivocationGame, collisionGameFor, Game.withSetup, collisionExperiment,
    mmrConsistencyEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isMMRConsistencyEquivocation (fun xs => H d (encUInt8List xs)) (toBytes d) out
  · simp
  · obtain ⟨hne, hver⟩ := isMMRConsistencyEquivocation_eq_true_iff.mp hwin
    let : Inhabited (Digest d) := ⟨H d []⟩
    obtain ⟨u, v, hcol, huv, hHeq⟩ := extractMMRConsistencyCollision_spec (hpair d) hver hne
    rw [← extractMMRConsistencyCollision_toBytes
      (injective_toBytes_of_digestPairInjective (hpair d))] at hcol
    simp [hcol, unwrapCollisionPair, isCollisionFor, hvalid d hd,
      encUInt8List.injective.ne huv, hHeq]

private theorem mmrConsistencyView_polyTime {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, MMRConsistencyEquivocationOutput (Digest d)) =>
        (q.2.1, (⟨q.2.2.firstLeaves, q.2.2.secondLeaves,
          mapMMRConsistencyReceipt (encDigest q.2.1) q.2.2.receipt⟩ :
          MMRConsistencyEquivocationOutput (List Bool))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encMMRConsistencyEquivocationOutput (Digest d) (encDigest d)))
      (encProd encParam (encMMRConsistencyEquivocationOutput (List Bool) encBits)) :=
  (ComputableInPolyTime.snd _ _).of_enc_eq fun q => by
    have hasc_fn : ⇑(encMMRPeakAscent (Digest q.2.1) (encDigest q.2.1)) =
        fun x => delimit (encUnary x.targetPeakIndex) ++
          encList encBits (x.path.map (encDigest q.2.1)) :=
      funext fun x => by
        simp only [encMMRPeakAscent_apply, encMMRPeakAscentFields, encProd_apply,
          encList_eq_encList_bits_map (encDigest q.2.1)]
    simp only [Cslib.Encoding.encSigma_apply, encProd_apply,
      encMMRConsistencyEquivocationOutput_apply, encMMRConsistencyEquivocationOutputFields,
      encMMRConsistencyReceipt_apply, encMMRConsistencyReceiptFields, mapMMRConsistencyReceipt,
      encList_eq_encList_bits_map (encMMRPeak (Digest q.2.1) (encDigest q.2.1)),
      encList_eq_encList_bits_map (encMMRPeak (List Bool) encBits),
      encList_eq_encList_bits_map (encMMRPeakAscent (Digest q.2.1) (encDigest q.2.1)),
      encList_eq_encList_bits_map (encMMRPeakAscent (List Bool) encBits), List.map_map,
      Function.comp_def, mapMMRPeak, encMMRPeak_apply, encMMRPeakFields, mapMMRPeakAscent,
      encMMRPeakAscent_apply, encMMRPeakAscentFields, encBits_apply, hasc_fn]
    rfl

/-- **PPT efficiency witness for `mmrConsistencyEquivocatorToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_mmrConsistencyEquivocatorToCollisionFinder {Param : Type} {Digest : Param → Type}
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {adversary : MMRConsistencyEquivocator Param Digest}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (Cslib.Encoding.encSigma encParam fun d =>
        encMMRConsistencyEquivocationOutput (Digest d) (encDigest d))
      (fun p => Sigma.mk p.2 <$> adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => mmrConsistencyEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hHBytes :=
    computableInPolyTime_depDigest_toBytes htoBytes (.fst encParam encBits) hH fun _ => rfl
  have hDlenBytes := exists_poly_length_depToBytes_hash hDlen htoBytes
  have hview := mmrConsistencyView_polyTime encParam encDigest
  have hrcpt := encMMRConsistencyEquivocationOutput_receipt_polyTime (List Bool) encBits hview.snd'
  have hascStep := (encMMRPeakAscent_targetPeakIndex_polyTime (List Bool) encBits (.snd _ _)).prod
    (ComputableInPolyTime.mapWith (.id' (encIn := encProd encParam encBits)) (.fst _ _)
      (encMMRPeakAscent_path_polyTime (List Bool) encBits (.snd _ _)))
  have hascMap := encMMRPeakAscent_mk_polyTime (List UInt8) encUInt8List
    (encMMRPeakAscent_targetPeakIndex_polyTime _ _ .id')
    ((ComputableInPolyTime.map htoBytes).comp (encMMRPeakAscent_path_polyTime _ _ .id'))
  have hasc := ((ComputableInPolyTime.map hascMap).comp
    ((ComputableInPolyTime.mapWith hascStep hview.fst'
      (encMMRConsistencyReceipt_ascentPaths_polyTime (List Bool) encBits hrcpt)).of_enc_eq
      (encD := encList (encMMRPeakAscent (Σ d : Param, Digest d)
        (Cslib.Encoding.encSigma encParam encDigest)))
      (g := fun q => q.2.2.receipt.ascentPaths.map (mapMMRPeakAscent (Sigma.mk q.2.1)))
      fun q => by
        rw [encList_eq_encList_bits_map (encMMRPeakAscent _ _),
          encList_eq_encList_bits_map (encProd encUnary _)]
        simp only [mapMMRConsistencyReceipt, List.map_map]
        refine congrArg _ (List.map_congr_left fun asc _ => ?_)
        simp only [Function.comp_def, mapMMRPeakAscent, encMMRPeakAscent_apply,
          encMMRPeakAscentFields, encProd_apply,
          encList_eq_encList_bits_map (Cslib.Encoding.encSigma encParam encDigest),
          encList_eq_encList_bits_map (encProd encParam encBits), List.map_map]
        rfl)).of_enc_eq (encD := encList (encMMRPeakAscent (List UInt8) encUInt8List))
      (g := fun q => q.2.2.receipt.ascentPaths.map (mapMMRPeakAscent (toBytes q.2.1))) fun _ => by
    simp [mapMMRPeakAscent, List.map_map, Function.comp_def]
  have hstep := computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractMMRConsistencyCollision hHBytes hDlenBytes .id' hview.fst'
      (encMMRConsistencyEquivocationOutput_firstLeaves_polyTime (List Bool) encBits hview.snd')
      (encMMRConsistencyEquivocationOutput_secondLeaves_polyTime (List Bool) encBits hview.snd')
      (encMMRConsistencyReceipt_mk_polyTime (List UInt8) encUInt8List
        (computableInPolyTime_mmrPeaksToBytes htoBytes hview.fst'
          (encMMRConsistencyReceipt_oldPeaks_polyTime (List Bool) encBits hrcpt) fun _ => rfl)
        (computableInPolyTime_mmrPeaksToBytes htoBytes hview.fst'
          (encMMRConsistencyReceipt_newPeaks_polyTime (List Bool) encBits hrcpt) fun _ => rfl)
        hasc))
  exact (hAdv.map_pair hstep).congr fun p => by
    simp only [mmrConsistencyEquivocatorToCollisionFinder, pmf_norm]
    rfl

/-- **Asymptotic SCITT MMR consistency receipt soundness from collision resistance**: if `H` is
`CollisionResistantForOn` for a parameter-indexed digest family `Digest : Param → Type` under
`setup` on a domain eventually containing all byte-aligned inputs, `H` and `toBytes` are
polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d)` holds for all `d`, then
SCITT MMR consistency receipts satisfy `MMRConsistencySound`. -/
theorem mmrConsistencySound_of_collisionResistantForOn {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {setup : ℕ → PMF Param} {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support,
      ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    MMRConsistencySound encParam encDigest setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (mmrConsistencyEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_mmrConsistencyEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor
        setup H toBytes valid hpair adversary n hn

end Cslib.Crypto.Protocols.Transparency
