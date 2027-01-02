/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.ScanCommon
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.Tactic.RealizeStore
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Global Rehash: Per-Root Overflow Stacks over `physSig`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash bridge migration). Implements the `P.numNodes 1` bounded per-root LIFO
overflow stacks (capacity `2 * P.delta 1` each) as parameter-free `Store.Prog physSig` clients
backed by `PhysPort.overflowCnt`, `PhysPort.overflowSlots`, and the overflow half
`[P.numNodes 1, 2 * P.numNodes 1)` of the shared `RootPool` inside `PhysPort.core`.

All three operations run under the weak word-fit bounds `U ≤ 2 ^ w` and (for push and pop)
`V ≤ 2 ^ w`, require no `RootSubtreeRep` or `TreeMemRep`, and leave `.cfg`, `.rootPref`,
`.bridgeSeed`, and `.rKeys` untouched verbatim.

## Main definitions

* `OvfEnv`, `encOvfEnv`, `OvfPushArgs`, `encOvfPushArgs`, `OvfPopArgs`, `encOvfPopArgs`,
  `OvfPopOut`, `encOvfPopOut`: register records and faithful `15`-, `18`-, `16`-, and `4`-word
  encodings (with `WordEncoding` instances).
* `poolOnlyFp`: non-resizing `CoreRegion` footprint covering `CoreRegion.rootPoolDir` and
  `(rootPoolValSpan h).bits` inside `CoreRegion.valStore`, empty on the other `25` regions.
* `OverflowRep`, `OvfStoreReady`, `OvfFrame`: per-root overflow-stack invariant, three-port
  readiness precondition, and shared store/core framing postcondition.
* `initBridgeOvf`, `InitBridgeOvfPre`, `pushBridgeOvf`, `PushBridgeOvfPre`,
  `popBridgeOvfIfRoom`, `PopBridgeOvfPre`: zero-initialization, push, and room-guarded pop
  `Store.Prog physSig` clients and their non-exposed realization safety domains.

## Main results

* `OverflowRep.congr_pool`: transports `OverflowRep` across pool-count and pool-value updates
  preserving overflow buckets' counts and live entries.
* `OverflowRep.push`: updates `OverflowRep` after appending one `(PrimId 1, value)` entry to root
  `u₁`'s counter, packed slot, and overflow `RootPool` bucket.
* `realizes_initBridgeOvf`, `realizes_pushBridgeOvf`, `realizes_popBridgeOvfIfRoom`: uniform
  width-blind `Store.Realizes physSig .exact` certificates with zero residual local work.
* `initBridgeOvf_storeTriple`, `pushBridgeOvf_storeTriple`, `popBridgeOvfIfRoom_storeTriple`:
  canonical precondition discharge and framed `Store.StoreTriple` specifications with budgets
  `4 * P.numNodes 1`, `46 * P.rootSlabSize + 56`, and `36 * P.rootSlabSize + 18`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.Tactic
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple
  (bind_eq_only onPort_read_step onPort_step)
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream Layout Ops RootPool RootStorage SeedSampleBase
open SubtreeSample SubtreeSpace
open scoped BigOperators

/-! ## Section 1: Register Records, Footprint, and Representation Invariant -/

/-- Fifteen-word runtime environment for the global-rehash overflow stacks: the canonical
`14`-word `RootForestEnv` followed by `P.delta 1`. -/
structure OvfEnv where
  /-- Canonical level-`1` root-forest environment (`14` words, `base = 0`). -/
  fe : RootForestEnv
  /-- Level-`1` load slack `P.delta 1` (each overflow stack holds at most `2 * delta1` entries). -/
  delta1 : ℕ
  deriving DecidableEq

/-- Faithful `15`-word register encoding of `OvfEnv`. -/
word_enc_structure encOvfEnv : OvfEnv where
  fe : encRootForestEnv, delta1 : wordWords

instance : WordEncoding OvfEnv := ⟨15, encOvfEnv⟩

/-- Eighteen-word argument record `(env, u1, z, val)` for `pushBridgeOvf`. -/
structure OvfPushArgs where
  /-- Overflow-stack environment (`15` words). -/
  env : OvfEnv
  /-- Target level-`1` root bucket index (`< P.numNodes 1`). -/
  u1 : ℕ
  /-- Packed level-`1` primitive identifier `(prim1ToRouterRight P p).val`. -/
  z : ℕ
  /-- Associated value (`< P.valBound`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `18`-word register encoding of `OvfPushArgs`. -/
word_enc_structure encOvfPushArgs : OvfPushArgs where
  env : encOvfEnv, u1 : wordWords, z : wordWords, val : wordWords

instance : WordEncoding OvfPushArgs := ⟨18, encOvfPushArgs⟩

/-- Sixteen-word argument record `(env, u1)` for `popBridgeOvfIfRoom`. -/
structure OvfPopArgs where
  /-- Overflow-stack environment (`15` words). -/
  env : OvfEnv
  /-- Target level-`1` root bucket index (`< P.numNodes 1`). -/
  u1 : ℕ
  deriving DecidableEq

/-- Faithful `16`-word register encoding of `OvfPopArgs`. -/
word_enc_structure encOvfPopArgs : OvfPopArgs where
  env : encOvfEnv, u1 : wordWords

instance : WordEncoding OvfPopArgs := ⟨16, encOvfPopArgs⟩

/-- Four-word result record `(popped, xL, xR, val)` returned by `popBridgeOvfIfRoom`. -/
structure OvfPopOut where
  /-- Tag: `1` when an entry was popped, `0` when the stack was empty or the root table was full. -/
  popped : ℕ
  /-- Unpacked left coordinate `primXL p` (or `0` when `popped = 0`). -/
  xL : ℕ
  /-- Unpacked right coordinate `primXR p` (or `0` when `popped = 0`). -/
  xR : ℕ
  /-- Popped value (or `0` when `popped = 0`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `OvfPopOut`. -/
word_enc_structure encOvfPopOut : OvfPopOut where
  popped : wordWords, xL : wordWords, xR : wordWords, val : wordWords

instance : WordEncoding OvfPopOut := ⟨4, encOvfPopOut⟩

/-- Non-resizing `CoreRegion` write footprint of a shared `RootPool` push or pop: all of
`CoreRegion.rootPoolDir` and `(rootPoolValSpan h).bits` inside `CoreRegion.valStore`, leaving the
other `25` of the `27` `CoreRegion` ports empty. -/
@[expose] def poolOnlyFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : StoreFootprint CoreRegion where
  bits
    | .rootPoolDir => Set.univ
    | .valStore => (rootPoolValSpan h).bits
    | _ => ∅
  resize := ∅

/-- Representation invariant of the `P.numNodes 1` per-root global-rehash overflow stacks across
`PhysPort.overflowCnt`, `PhysPort.overflowSlots`, and `RootPool` buckets
`[P.numNodes 1, 2 * P.numNodes 1)`. Each slot stores a single packed
`(prim1ToRouterRight P p).val` of width `P.idBits 1 + Nat.clog 2 (P.quotUniv 1)` bits; values live
in the shared `RootPool` rather than in `PhysPort.overflowSlots`. -/
structure OverflowRep (P : TreeSchedule) (w : ℕ) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound))
    (cntMem slotMem : ℕ → ℕ) : Prop where
  /-- Each overflow stack holds at most `2 * P.delta 1` entries. -/
  len_le : ∀ u : Fin (P.numNodes 1), (ovf u).length ≤ 2 * P.delta 1
  /-- Overflow `RootPool` bucket `P.numNodes 1 + u.val` has active count `(ovf u).length`. -/
  cnt_eq : ∀ u : Fin (P.numNodes 1), cnts (P.numNodes 1 + u.val) = (ovf u).length
  /-- Packed counter `u` in `cntMem` equals `(ovf u).length`. -/
  cnt_read : ∀ u : Fin (P.numNodes 1),
    readBitsAt 0 (u.val * ptrBitsOf P) (ptrBitsOf P) w cntMem = (ovf u).length
  /-- Packed slot `(u, i)` in `slotMem` stores `(prim1ToRouterRight P p).val`. -/
  slot_read : ∀ (u : Fin (P.numNodes 1)) (i : ℕ) (hi : i < (ovf u).length),
    readBitsAt 0
      ((u.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
      (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem =
      (prim1ToRouterRight P ((ovf u)[i]'hi).1).val
  /-- Overflow `RootPool` bucket `P.numNodes 1 + u.val` stores entry `i`'s value at index `i`. -/
  val_eq : ∀ (u : Fin (P.numNodes 1)) (i : ℕ) (hi : i < (ovf u).length),
    vals (P.numNodes 1 + u.val) i = ((ovf u)[i]'hi).2.val

/-- Transport `OverflowRep` across updates to `cnts` and `vals` that preserve every overflow
bucket's count and its live values below `cnts (P.numNodes 1 + u.val)`. -/
theorem OverflowRep.congr_pool {P : TreeSchedule} {w : ℕ}
    {cnts cnts' : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem : ℕ → ℕ}
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (hcnt : ∀ u : Fin (P.numNodes 1),
      cnts' (P.numNodes 1 + u.val) = cnts (P.numNodes 1 + u.val))
    (hval : ∀ (u : Fin (P.numNodes 1)) (i : ℕ), i < cnts (P.numNodes 1 + u.val) →
      vals' (P.numNodes 1 + u.val) i = vals (P.numNodes 1 + u.val) i) :
    OverflowRep P w cnts' vals' ovf cntMem slotMem where
  len_le := hovf.len_le
  cnt_eq u := (hcnt u).trans (hovf.cnt_eq u)
  cnt_read := hovf.cnt_read
  slot_read := hovf.slot_read
  val_eq u i hi := (hval u i (hi.trans_eq (hovf.cnt_eq u).symm)).trans (hovf.val_eq u i hi)

private theorem ovf_prim_lt_pow (P : TreeSchedule) (p : P.PrimId 1) :
    (prim1ToRouterRight P p).val < 2 ^ (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) := by
  have hle : P.routerRightUniv 0 ≤ 2 ^ (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) := by
    change 2 ^ P.idBits 1 * P.quotOne ≤ 2 ^ (P.idBits 1 + Nat.clog 2 P.quotOne)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two P.quotOne)
  exact (prim1ToRouterRight P p).isLt.trans_le hle

private theorem ovf_prim_unpack (P : TreeSchedule) (p : P.PrimId 1) :
    (prim1ToRouterRight P p).val &&& ((1 <<< P.idBits 1) - 1) = primXL p ∧
    (prim1ToRouterRight P p).val >>> P.idBits 1 = primXR p := by
  have hlt : primXL p < 2 ^ P.idBits 1 := primXL_lt le_rfl p
  rw [val_prim1ToRouterRight_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem ovf_rep_update_one {P : TreeSchedule} {w newLen : ℕ}
    {cnts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem slotMem' : ℕ → ℕ} (hw : 0 < w)
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (u₁ : Fin (P.numNodes 1)) (l' : List (P.PrimId 1 × Fin P.valBound))
    (hlen : l'.length = newLen) (hle : newLen ≤ 2 * P.delta 1)
    (hpow : newLen < 2 ^ ptrBitsOf P)
    (hslot_self : ∀ (i : ℕ) (hi : i < l'.length),
      readBitsAt 0 ((u₁.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
        (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem' =
        (prim1ToRouterRight P (l'[i]'hi).1).val)
    (hslot_oth : ∀ (u : Fin (P.numNodes 1)), u ≠ u₁ → ∀ (i : ℕ) (hi : i < (ovf u).length),
      readBitsAt 0 ((u.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
        (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem' =
        (prim1ToRouterRight P ((ovf u)[i]'hi).1).val)
    (hval_self : ∀ (i : ℕ) (hi : i < l'.length),
      vals' (P.numNodes 1 + u₁.val) i = (l'[i]'hi).2.val)
    (hval_oth : ∀ (u : Fin (P.numNodes 1)), u ≠ u₁ → ∀ (i : ℕ) (hi : i < (ovf u).length),
      vals' (P.numNodes 1 + u.val) i = ((ovf u)[i]'hi).2.val) :
    OverflowRep P w (Function.update cnts (P.numNodes 1 + u₁.val) newLen) vals'
      (Function.update ovf u₁ l')
      (writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem newLen) slotMem' := by
  have hlen_self : (Function.update ovf u₁ l' u₁).length = newLen :=
    (congrArg List.length (Function.update_self u₁ l' ovf)).trans hlen
  have hlen_oth (u : Fin (P.numNodes 1)) (hu : u ≠ u₁) :
      (Function.update ovf u₁ l' u).length = (ovf u).length :=
    congrArg List.length (Function.update_of_ne hu l' ovf)
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, ?_, ?_⟩
  · by_cases hu : u = u₁
    · subst u
      exact hlen_self.le.trans hle
    · exact (hlen_oth u hu).le.trans (hovf.len_le u)
  · by_cases hu : u = u₁
    · subst u
      exact (Function.update_self (P.numNodes 1 + u₁.val) newLen cnts).trans hlen_self.symm
    · have hne : P.numNodes 1 + u.val ≠ P.numNodes 1 + u₁.val :=
        fun he => hu (Fin.ext (Nat.add_left_cancel he))
      exact (Function.update_of_ne hne newLen cnts).trans
        ((hovf.cnt_eq u).trans (hlen_oth u hu).symm)
  · by_cases hu : u = u₁
    · subst u
      exact (readBitsAt_writeBitsAt_self 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem
        hpow).trans hlen_self.symm
    · have hne : u₁.val ≠ u.val := fun he => hu (Fin.ext he.symm)
      exact (readBitsAt_writeBitsAt_of_disjoint (base := 0) hw
        ((Nat.lt_or_gt_of_ne hne).imp (StrideOmega.mul_add_le_of_lt (s := ptrBitsOf P))
          StrideOmega.mul_add_le_of_lt) cntMem newLen).trans
        ((hovf.cnt_read u).trans (hlen_oth u hu).symm)
  · have hsr := (Function.forall_update_iff ovf (a := u₁) (b := l')
      (fun (u : Fin (P.numNodes 1)) (l : List (P.PrimId 1 × Fin P.valBound)) =>
        ∀ (i : ℕ) (hi : i < l.length),
          readBitsAt 0 ((u.val * (2 * P.delta 1) + i) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
            (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w slotMem' =
            (prim1ToRouterRight P (l[i]'hi).1).val)).mpr ⟨hslot_self, hslot_oth⟩
    exact hsr
  · have hvr := (Function.forall_update_iff ovf (a := u₁) (b := l')
      (fun (u : Fin (P.numNodes 1)) (l : List (P.PrimId 1 × Fin P.valBound)) =>
        ∀ (i : ℕ) (hi : i < l.length),
          vals' (P.numNodes 1 + u.val) i = (l[i]'hi).2.val)).mpr ⟨hval_self, hval_oth⟩
    exact hvr

/-- Update `OverflowRep` after appending `(p, v)` to root `u₁`'s overflow stack, writing `c + 1`
to counter `u₁`, and writing `(prim1ToRouterRight P p).val` to slot `(u₁, c)`. -/
theorem OverflowRep.push {P : TreeSchedule} {w : ℕ}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem : ℕ → ℕ} (hw : 0 < w)
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (u₁ : Fin (P.numNodes 1)) (p : P.PrimId 1) (v : Fin P.valBound)
    (hroom : (ovf u₁).length < 2 * P.delta 1)
    (hpow : (ovf u₁).length + 1 < 2 ^ ptrBitsOf P) :
    let st := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)
    let c := (ovf u₁).length
    OverflowRep P w
      (Function.update cnts (P.numNodes 1 + u₁.val) (c + 1))
      (Function.update vals (P.numNodes 1 + u₁.val)
        (Function.update (vals (P.numNodes 1 + u₁.val)) c v.val))
      (Function.update ovf u₁ (ovf u₁ ++ [(p, v)]))
      (writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem (c + 1))
      (writeBitsAt 0 ((u₁.val * (2 * P.delta 1) + c) * st) st w slotMem
        (prim1ToRouterRight P p).val) := by
  have hlen : (ovf u₁ ++ [(p, v)]).length = (ovf u₁).length + 1 := by
    rw [List.length_append, List.length_singleton]
  refine ovf_rep_update_one hw hovf u₁ (ovf u₁ ++ [(p, v)]) hlen hroom hpow ?_ ?_ ?_ ?_
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hi.trans_eq hlen) with hlt | rfl
    · rw [List.getElem_append_left hlt,
        readBitsAt_writeBitsAt_of_disjoint hw
          (Or.inr (StrideOmega.mul_add_le_of_lt (Nat.add_lt_add_left hlt _)))]
      exact hovf.slot_read u₁ i hlt
    · rw [List.getElem_concat_length rfl,
        readBitsAt_writeBitsAt_self _ _ _ _ _ (ovf_prim_lt_pow P p)]
  · intro u hu i hi
    have hi_lt : i < 2 * P.delta 1 := hi.trans_le (hovf.len_le u)
    have hlin_ne : u₁.val * (2 * P.delta 1) + (ovf u₁).length ≠ u.val * (2 * P.delta 1) + i := by
      have hne : u₁.val ≠ u.val := fun he => hu (Fin.ext he.symm)
      have hd := StrideOmega.mul_trichotomy u₁.val u.val (2 * P.delta 1)
      omega
    rw [readBitsAt_writeBitsAt_of_disjoint hw ((Nat.lt_or_gt_of_ne hlin_ne).imp
      (StrideOmega.mul_add_le_of_lt (s := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
      StrideOmega.mul_add_le_of_lt)]
    exact hovf.slot_read u i hi
  · intro i hi
    rw [Function.update_self]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hi.trans_eq hlen) with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt), List.getElem_append_left hlt]
      exact hovf.val_eq u₁ i hlt
    · rw [Function.update_self, List.getElem_concat_length rfl]
  · intro u hu i hi
    have hne : P.numNodes 1 + u.val ≠ P.numNodes 1 + u₁.val :=
      fun he => hu (Fin.ext (Nat.add_left_cancel he))
    rw [Function.update_of_ne hne]
    exact hovf.val_eq u i hi

private theorem ovf_rep_pop {P : TreeSchedule} {w : ℕ}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)}
    {cntMem slotMem : ℕ → ℕ} (hw : 0 < w)
    (hovf : OverflowRep P w cnts vals ovf cntMem slotMem)
    (u₁ : Fin (P.numNodes 1))
    (hpow : (ovf u₁).length - 1 < 2 ^ ptrBitsOf P) :
    OverflowRep P w
      (Function.update cnts (P.numNodes 1 + u₁.val) ((ovf u₁).length - 1)) vals
      (Function.update ovf u₁ (ovf u₁).dropLast)
      (writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w cntMem ((ovf u₁).length - 1))
      slotMem :=
  ovf_rep_update_one hw hovf u₁ (ovf u₁).dropLast List.length_dropLast
    ((Nat.sub_le _ 1).trans (hovf.len_le u₁)) hpow
    (fun i hi => by
      rw [List.getElem_dropLast]
      exact hovf.slot_read u₁ i ((hi.trans_eq List.length_dropLast).trans_le (Nat.sub_le _ 1)))
    (fun u _ i hi => hovf.slot_read u i hi)
    (fun i hi => by
      rw [List.getElem_dropLast]
      exact hovf.val_eq u₁ i ((hi.trans_eq List.length_dropLast).trans_le (Nat.sub_le _ 1)))
    (fun u _ i hi => hovf.val_eq u i hi)

/-- Width, frontier, and well-formedness preconditions on the three physical ports accessed by
`pushBridgeOvf` and `popBridgeOvfIfRoom` (`.core`, `.overflowCnt`, and `.overflowSlots`), together
with the weak word-fit bounds `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. No assumptions are placed on `.cfg`,
`.rootPref`, `.bridgeSeed`, or `.rKeys`. -/
structure OvfStoreReady {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s : AddressSpaceStore PhysPort) : Prop where
  /-- Weak key-universe word-fit bound `U ≤ 2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Weak value-universe word-fit bound `V ≤ 2 ^ w`. -/
  v_le : V ≤ 2 ^ w
  /-- `PhysPort.core` has cell width `w`. -/
  core_width : (s .core).width = w
  /-- `PhysPort.core` covers the canonical dictionary block `[0, totalSpaceWords h w)`. -/
  core_fr : totalSpaceWords h w ≤ (s .core).frontier
  /-- `PhysPort.core` is `w`-bit well-formed (including `Fits w (s .core).frontier`). -/
  core_wf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩
  /-- `PhysPort.overflowCnt` has cell width `w`. -/
  cnt_width : (s .overflowCnt).width = w
  /-- `PhysPort.overflowCnt` covers `physPortWords h w .overflowCnt` words. -/
  cnt_fr : physPortWords h w .overflowCnt ≤ (s .overflowCnt).frontier
  /-- `PhysPort.overflowCnt` is `w`-bit well-formed (including `Fits w` on its frontier). -/
  cnt_wf : Memory.WellFormed w ⟨(s .overflowCnt).mem, (s .overflowCnt).frontier⟩
  /-- `PhysPort.overflowSlots` has cell width `w`. -/
  slots_width : (s .overflowSlots).width = w
  /-- `PhysPort.overflowSlots` covers `physPortWords h w .overflowSlots` words. -/
  slots_fr : physPortWords h w .overflowSlots ≤ (s .overflowSlots).frontier
  /-- `PhysPort.overflowSlots` is `w`-bit well-formed (including `Fits w` on its frontier). -/
  slots_wf : Memory.WellFormed w ⟨(s .overflowSlots).mem, (s .overflowSlots).frontier⟩

/-- Store- and core-framing postcondition shared by `pushBridgeOvf` and the active branch of
`popBridgeOvfIfRoom`: preserves `OvfStoreReady`, leaves the four untouched physical ports verbatim,
confines `coreView` writes to `poolOnlyFp h`, preserves `readBitsAt` for slices ending at
`≤ rootPoolOff fe`, and leaves the core suffix `[totalSpaceWords h w, (s .core).frontier)`
unchanged. -/
structure OvfFrame {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s s' : AddressSpaceStore PhysPort) : Prop where
  /-- Port readiness is preserved for subsequent overflow operations. -/
  ready : OvfStoreReady h w s'
  /-- Every port other than `.core`, `.overflowCnt`, and `.overflowSlots` is unchanged verbatim. -/
  other_ports : ∀ q : PhysPort,
    q ≠ .core → q ≠ .overflowCnt → q ≠ .overflowSlots → s' q = s q
  /-- Projected `CoreRegion` writes lie inside `poolOnlyFp h`. -/
  core_mod : ModifiesStore (poolOnlyFp h) (coreView h w 0 (s .core).mem)
    (coreView h w 0 (s' .core).mem)
  /-- Every bitstream slice ending at or before `rootPoolOff fe` is preserved unchanged. -/
  core_pre_eq : ∀ off width, off + width ≤ rootPoolOff (canonicalTreeLayout h w 0).fe →
    readBitsAt (canonicalTreeLayout h w 0).fe.streamBase off width w (s' .core).mem =
      readBitsAt (canonicalTreeLayout h w 0).fe.streamBase off width w (s .core).mem
  /-- Every word in the core suffix `[totalSpaceWords h w, (s .core).frontier)` is unchanged. -/
  core_tail : ∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
    (s' .core).mem idx = (s .core).mem idx


/-! ## Section 2: Single-Port Steps and Multi-Port `Store.Prog physSig` Clients -/

private abbrev ovfMRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

private abbrev ovfMSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

private abbrev ovfCntAcc (e : OvfEnv) (u1 : ℕ) : BitAccess :=
  ⟨0, u1 * e.fe.ptrBits, e.fe.ptrBits, e.fe.w⟩

private abbrev ovfSlotAcc (e : OvfEnv) (u1 idx : ℕ) : BitAccess :=
  ⟨0, (u1 * (2 * e.delta1) + idx) * (e.fe.fpBits + e.fe.quot1Bits),
    e.fe.fpBits + e.fe.quot1Bits, e.fe.w⟩

private abbrev OvfSlotOk (w : ℕ) (e : OvfEnv) (u1 idx : ℕ) (s : Memory.State) : Prop :=
  Fits w ((u1 * (2 * e.delta1) + idx) * (e.fe.fpBits + e.fe.quot1Bits)) ∧
    Fits w (u1 * (2 * e.delta1) + idx) ∧
    Fits w (2 * e.delta1) ∧
    Fits w 2 ∧
    Fits w (e.fe.fpBits + e.fe.quot1Bits) ∧
    BitAccessPre w (ovfSlotAcc e u1 idx) s

private def ovfInitCntProg (e : OvfEnv) : Memory.Prog Unit := do
  let _ ← zeroBucketLoopProg ((⟨e.fe.w, 0, 0, e.fe.ptrBits, e.fe.numRoots⟩, 0), e.fe.numRoots)
  pure ()

private def OvfInitCntPre (w : ℕ) (e : OvfEnv) (s : Memory.State) : Prop :=
  ZeroBucketLoopPre w ((⟨e.fe.w, 0, 0, e.fe.ptrBits, e.fe.numRoots⟩, 0), e.fe.numRoots) s

private theorem realizesBounded_ovfInitCnt :
    RealizesBounded .exact ovfInitCntProg encode encode OvfInitCntPre (fun _ _ => 0) := by
  realize [realizesBounded_zeroBucketLoop]
  exact h

private def ovfIncCntProg (a : OvfPushArgs) : Memory.Prog ℕ := do
  let c ← readBitsAtGenProg (ovfCntAcc a.env a.u1)
  writeBitsAtGenProg (ovfCntAcc a.env a.u1, c + 1)
  pure c

private def OvfIncCntPre (w : ℕ) (a : OvfPushArgs) (s : Memory.State) : Prop :=
  let acc := ovfCntAcc a.env a.u1
  Fits w (a.u1 * a.env.fe.ptrBits) ∧
    BitAccessPre w acc s ∧
    Fits w (ovfMRes s (readBitsAtGenProg acc) + 1) ∧
    BitAccessPre w acc (ovfMSt s (readBitsAtGenProg acc))

private theorem realizesBounded_ovfIncCnt :
    RealizesBounded .exact ovfIncCntProg encode encode OvfIncCntPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeBitsAtGen]
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4

private def ovfWriteSlotProg : OvfPushArgs × ℕ → Memory.Prog Unit
  | (a, c) => writeBitsAtGenProg (ovfSlotAcc a.env a.u1 c, a.z)

private def OvfWriteSlotPre (w : ℕ) : OvfPushArgs × ℕ → Memory.State → Prop
  | (a, c), s => OvfSlotOk w a.env a.u1 c s

private theorem realizesBounded_ovfWriteSlot :
    RealizesBounded .exact ovfWriteSlotProg encode encode OvfWriteSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨_, _, _, _, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

private def ovfPoolPushProg : OvfPushArgs × ℕ → Memory.Prog Unit
  | (a, c) => do
    let pe ← mkRootPoolEnvGenProg a.env.fe
    poolPushBackGenProg (pe, (a.env.fe.numRoots + a.u1, (c, a.val)))

private def OvfPoolPushPre (w : ℕ) : OvfPushArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    MkRootPoolEnvPre w a.env.fe s ∧
      Fits w (a.env.fe.numRoots + a.u1) ∧
      PoolPushBackPre w
        (ovfMRes s (mkRootPoolEnvGenProg a.env.fe), (a.env.fe.numRoots + a.u1, (c, a.val)))
        (ovfMSt s (mkRootPoolEnvGenProg a.env.fe))

private theorem realizesBounded_ovfPoolPush :
    RealizesBounded .exact ovfPoolPushProg encode encode OvfPoolPushPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootPoolEnvGen, realizesBounded_poolPushBackGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨h1, h2, h3⟩ := h
    first | exact h1 | exact h2 | exact h3

private def ovfReadCntProg (a : OvfPopArgs) : Memory.Prog ℕ :=
  readBitsAtGenProg (ovfCntAcc a.env a.u1)

private def OvfReadCntPre (w : ℕ) (a : OvfPopArgs) (s : Memory.State) : Prop :=
  Fits w (a.u1 * a.env.fe.ptrBits) ∧ BitAccessPre w (ovfCntAcc a.env a.u1) s

private theorem realizesBounded_ovfReadCnt :
    RealizesBounded .exact ovfReadCntProg encode encode OvfReadCntPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    obtain ⟨h1, h2⟩ := h
    first | exact h1 | exact h2

private def ovfReadRootCntProg (a : OvfPopArgs) : Memory.Prog ℕ :=
  readRootHdrGenProg (a.env.fe, 2 * a.u1)

private def OvfReadRootCntPre (w : ℕ) (a : OvfPopArgs) (s : Memory.State) : Prop :=
  Fits w (2 * a.u1) ∧ Fits w 2 ∧ ReadRootHdrPre w (a.env.fe, 2 * a.u1) s

private theorem realizesBounded_ovfReadRootCnt :
    RealizesBounded .exact ovfReadRootCntProg encode encode OvfReadRootCntPre (fun _ _ => 0) := by
  realize [realizesBounded_readRootHdrGen]
  all_goals
    obtain ⟨_, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

private def ovfDecCntProg : OvfPopArgs × ℕ → Memory.Prog Unit
  | (a, c) => writeBitsAtGenProg (ovfCntAcc a.env a.u1, c - 1)

private def OvfDecCntPre (w : ℕ) : OvfPopArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    Fits w (a.u1 * a.env.fe.ptrBits) ∧ 1 ≤ c ∧ BitAccessPre w (ovfCntAcc a.env a.u1) s

private theorem realizesBounded_ovfDecCnt :
    RealizesBounded .exact ovfDecCntProg encode encode OvfDecCntPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBitsAtGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨_, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

private def ovfReadSlotProg : OvfPopArgs × ℕ → Memory.Prog (ℕ × ℕ)
  | (a, c) => do
    let z ← readBitsAtGenProg (ovfSlotAcc a.env a.u1 (c - 1))
    pure (z &&& ((1 <<< a.env.fe.fpBits) - 1), z >>> a.env.fe.fpBits)

private def OvfReadSlotPre (w : ℕ) : OvfPopArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    1 ≤ c ∧ 1 ≤ 1 <<< a.env.fe.fpBits ∧ Fits w (1 <<< a.env.fe.fpBits) ∧
      OvfSlotOk w a.env a.u1 (c - 1) s

private theorem realizesBounded_ovfReadSlot :
    RealizesBounded .exact ovfReadSlotProg encode encode OvfReadSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨_, _, _, _, _, _, _, _, hpre⟩ := h
    first
      | exact hpre
      | dsimp only [Fits] at *
        omega

private def ovfPoolPopProg : OvfPopArgs × ℕ → Memory.Prog ℕ
  | (a, c) => do
    let pe ← mkRootPoolEnvGenProg a.env.fe
    poolPopBackGenProg (pe, (a.env.fe.numRoots + a.u1, c))

private def OvfPoolPopPre (w : ℕ) : OvfPopArgs × ℕ → Memory.State → Prop
  | (a, c), s =>
    MkRootPoolEnvPre w a.env.fe s ∧
      Fits w (a.env.fe.numRoots + a.u1) ∧
      PoolPopBackPre w
        (ovfMRes s (mkRootPoolEnvGenProg a.env.fe), (a.env.fe.numRoots + a.u1, c))
        (ovfMSt s (mkRootPoolEnvGenProg a.env.fe))

private theorem realizesBounded_ovfPoolPop :
    RealizesBounded .exact ovfPoolPopProg encode encode OvfPoolPopPre (fun _ _ => 0) := by
  realize [realizesBounded_mkRootPoolEnvGen, realizesBounded_poolPopBackGen]
  all_goals
    rcases d with ⟨a, c⟩
    obtain ⟨h1, h2, h3⟩ := h
    first | exact h1 | exact h2 | exact h3

private theorem ovfCanWrite_core : (physSig .core).canWrite = true := rfl
private theorem ovfCanWrite_cnt : (physSig .overflowCnt).canWrite = true := rfl
private theorem ovfCanWrite_slots : (physSig .overflowSlots).canWrite = true := rfl

private abbrev ovfMem (b : Cslib.WordRAM.AddressSpace) : Memory.State := ⟨b.mem, b.frontier⟩

private abbrev ovfRes {α : Type} (s : AddressSpaceStore PhysPort) (p : Store.Prog physSig α) : α :=
  (Store.spec physSig 0).clientResult s p

private abbrev ovfNext {α : Type} (s : AddressSpaceStore PhysPort)
    (p : Store.Prog physSig α) : AddressSpaceStore PhysPort :=
  (Store.spec physSig 0).clientState s p

private abbrev OvfOnPortOk {α : Type} (w : ℕ) (t : PhysPort) (s : AddressSpaceStore PhysPort)
    (p : Memory.Prog α) (pre : Prop) : Prop :=
  (s t).width = w ∧ Fits w (s t).frontier ∧ pre ∧
    ((Memory.spec 0).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤ (s t).frontier

/-- Zero-initialize all `e.fe.numRoots` packed `e.fe.ptrBits`-bit overflow counters on
`PhysPort.overflowCnt`. -/
def initBridgeOvf (e : OvfEnv) : Store.Prog physSig Unit :=
  Store.onPort .overflowCnt ovfCanWrite_cnt (ovfInitCntProg e)

/-- Non-exposed safety domain for `initBridgeOvf`, discharged by `initBridgeOvf_storeTriple`. -/
def InitBridgeOvfPre (w : ℕ) (e : OvfEnv) (s : AddressSpaceStore PhysPort) : Prop :=
  OvfOnPortOk w .overflowCnt s (ovfInitCntProg e) (OvfInitCntPre w e (ovfMem (s .overflowCnt)))

/-- Uniform width-blind `Store.Realizes physSig .exact` certificate (`work = 0`) for
`initBridgeOvf`. -/
theorem realizes_initBridgeOvf :
    Store.Realizes physSig .exact initBridgeOvf encode encode
      InitBridgeOvfPre (fun _ _ => 0) :=
  Store.Realizes.of_realizesBounded (σ := physSig) PhysPort.overflowCnt ovfCanWrite_cnt
    realizesBounded_ovfInitCnt

/-- Push packed primitive identifier `a.z` and value `a.val` onto root `a.u1`'s overflow stack:
increment counter `a.u1` on `PhysPort.overflowCnt`, write `a.z` to `PhysPort.overflowSlots`, and
append `a.val` to `RootPool` bucket `numRoots + a.u1` on `PhysPort.core`. -/
def pushBridgeOvf (a : OvfPushArgs) : Store.Prog physSig Unit := do
  let c ← Store.onPort .overflowCnt ovfCanWrite_cnt (ovfIncCntProg a)
  Store.onPort .overflowSlots ovfCanWrite_slots (ovfWriteSlotProg (a, c))
  Store.onPort .core ovfCanWrite_core (ovfPoolPushProg (a, c))

/-- Non-exposed safety domain for `pushBridgeOvf`, discharged by `pushBridgeOvf_storeTriple`. -/
def PushBridgeOvfPre (w : ℕ) (a : OvfPushArgs) (s : AddressSpaceStore PhysPort) : Prop :=
  let p₁ := Store.onPort .overflowCnt ovfCanWrite_cnt (ovfIncCntProg a)
  let c := ovfRes s p₁
  let s₁ := ovfNext s p₁
  let s₂ := ovfNext s₁ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfWriteSlotProg (a, c)))
  OvfOnPortOk w .overflowCnt s (ovfIncCntProg a) (OvfIncCntPre w a (ovfMem (s .overflowCnt))) ∧
  OvfOnPortOk w .overflowSlots s₁ (ovfWriteSlotProg (a, c))
    (OvfWriteSlotPre w (a, c) (ovfMem (s₁ .overflowSlots))) ∧
  OvfOnPortOk w .core s₂ (ovfPoolPushProg (a, c))
    (OvfPoolPushPre w (a, c) (ovfMem (s₂ .core)))

/-- Uniform width-blind `Store.Realizes physSig .exact` certificate (`work = 0`) for
`pushBridgeOvf`. -/
theorem realizes_pushBridgeOvf :
    Store.Realizes physSig .exact pushBridgeOvf encode encode
      PushBridgeOvfPre (fun _ _ => 0) := by
  realize [realizesBounded_ovfIncCnt, realizesBounded_ovfWriteSlot, realizesBounded_ovfPoolPush]

/-- Pop and unpack the top entry of root `a.u1`'s overflow stack when its count is positive and
root `a.u1`'s active table count `readRootCount` is strictly below `a.env.fe.tableCap1`; otherwise
return `⟨0, 0, 0, 0⟩` without modifying the store. -/
def popBridgeOvfIfRoom (a : OvfPopArgs) : Store.Prog physSig OvfPopOut := do
  let c ← Store.onPort .overflowCnt ovfCanWrite_cnt (ovfReadCntProg a)
  let rc ← Store.onPort .core ovfCanWrite_core (ovfReadRootCntProg a)
  if 0 < c then
    if rc < a.env.fe.tableCap1 then
      Store.onPort .overflowCnt ovfCanWrite_cnt (ovfDecCntProg (a, c))
      let xy ← Store.onPort .overflowSlots ovfCanWrite_slots (ovfReadSlotProg (a, c))
      let val ← Store.onPort .core ovfCanWrite_core (ovfPoolPopProg (a, c))
      pure ⟨1, xy.1, xy.2, val⟩
    else
      pure ⟨0, 0, 0, 0⟩
  else
    pure ⟨0, 0, 0, 0⟩

/-- Non-exposed safety domain for `popBridgeOvfIfRoom`, discharged by
`popBridgeOvfIfRoom_storeTriple`. -/
def PopBridgeOvfPre (w : ℕ) (a : OvfPopArgs) (s : AddressSpaceStore PhysPort) : Prop :=
  let p₁ := Store.onPort .overflowCnt ovfCanWrite_cnt (ovfReadCntProg a)
  let c := ovfRes s p₁
  let s₁ := ovfNext s p₁
  let p₂ := Store.onPort .core ovfCanWrite_core (ovfReadRootCntProg a)
  let rc := ovfRes s₁ p₂
  let s₂ := ovfNext s₁ p₂
  OvfOnPortOk w .overflowCnt s (ovfReadCntProg a) (OvfReadCntPre w a (ovfMem (s .overflowCnt))) ∧
  OvfOnPortOk w .core s₁ (ovfReadRootCntProg a) (OvfReadRootCntPre w a (ovfMem (s₁ .core))) ∧
  if 0 < c then
    if rc < a.env.fe.tableCap1 then
      let s₃ := ovfNext s₂ (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfDecCntProg (a, c)))
      let s₄ := ovfNext s₃ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfReadSlotProg (a, c)))
      OvfOnPortOk w .overflowCnt s₂ (ovfDecCntProg (a, c))
        (OvfDecCntPre w (a, c) (ovfMem (s₂ .overflowCnt))) ∧
      OvfOnPortOk w .overflowSlots s₃ (ovfReadSlotProg (a, c))
        (OvfReadSlotPre w (a, c) (ovfMem (s₃ .overflowSlots))) ∧
      OvfOnPortOk w .core s₄ (ovfPoolPopProg (a, c))
        (OvfPoolPopPre w (a, c) (ovfMem (s₄ .core))) ∧
      Fits w 1
    else True
  else True

/-- Uniform width-blind `Store.Realizes physSig .exact` certificate (`work = 0`) for
`popBridgeOvfIfRoom`. -/
theorem realizes_popBridgeOvfIfRoom :
    Store.Realizes physSig .exact popBridgeOvfIfRoom encode encode
      PopBridgeOvfPre (fun _ _ => 0) := by
  realize [realizesBounded_ovfReadCnt, realizesBounded_ovfReadRootCnt,
    realizesBounded_ovfDecCnt, realizesBounded_ovfReadSlot, realizesBounded_ovfPoolPop]
  all_goals
    simp only [PopBridgeOvfPre, OvfOnPortOk, ovfMem, ovfRes, ovfNext] at h
    split_ifs at h <;> first | contradiction | realize_close_domain


/-! ## Section 3: Canonical `Store.StoreTriple` Specifications -/

private abbrev ovfPorts : Set PhysPort := {.core, .overflowCnt, .overflowSlots}

private abbrev OvfList (P : TreeSchedule) : Type :=
  Fin (P.numNodes 1) → List (P.PrimId 1 × Fin P.valBound)

private theorem ovf_mem_core : PhysPort.core ∈ ovfPorts := Set.mem_insert_self _ _

private theorem ovf_mem_cnt : PhysPort.overflowCnt ∈ ovfPorts :=
  Set.mem_insert_of_mem _ (Set.mem_insert_self _ _)

section Specs

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev ovfCoreReg (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Set ℕ :=
  Set.Ico (canonicalTreeLayout h w 0).fe.streamBase
    ((canonicalTreeLayout h w 0).fe.streamBase + packedWords (layoutTotalBits h) 1 w)

private abbrev OvfPoolDisj (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem mem' : ℕ → ℕ) : Prop :=
  let pe := rootPoolEnv (canonicalTreeLayout h w 0).fe
  ∀ off width,
    (off + width ≤ pe.dirBitOff ∨
      (pe.dirBitOff + poolDirBits pe ≤ off ∧ off + width ≤ pe.valPoolBitOff) ∨
      pe.valPoolBitOff + poolValBits pe ≤ off) →
    readBitsAt pe.streamBase off width w mem' = readBitsAt pe.streamBase off width w mem

private abbrev OvfPoolAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  SharedRootPoolRep h w cnts vals (coreView h w 0 mem .rootPoolDir)
    ((rootPoolValSpan h).get (coreView h w 0 mem))

private theorem ovf_port_bits_lt {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    Fits w (P.numNodes 1 * ptrBitsOf P) ∧
    Fits w (P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1))) := by
  obtain ⟨-, -, hfbo⟩ := forestBitOff_slack_and_lt h
  have hlt : forestBitOffOf (canonicalSchedule h) < 2 ^ w := hfbo.trans_le hU
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf] at hlt
  exact ⟨lt_of_le_of_lt (by omega) hlt, lt_of_le_of_lt (by omega) hlt⟩

private theorem ovf_cnt_valid {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowCnt ≤ m.frontier) :
    let P := canonicalSchedule h
    BucketCntValid w (P.numNodes 1 * ptrBitsOf P) ⟨w, 0, 0, ptrBitsOf P, P.numNodes 1⟩ m := by
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  refine ⟨rfl, hpb1, hpbw, (ovf_port_bits_lt h hU).1, (Nat.zero_add _).le, ?_⟩
  dsimp only [packedWords]
  rw [Nat.zero_add, Nat.mul_one]
  exact hfr

private theorem ovf_cnt_acc_ok {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowCnt ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    0 < w ∧ ptrBitsOf P ≤ w ∧ u₁.val * ptrBitsOf P < P.numNodes 1 * ptrBitsOf P ∧
    0 + packedWords (P.numNodes 1 * ptrBitsOf P) 1 w ≤ m.frontier ∧
    Fits w (u₁.val * ptrBitsOf P) ∧
    BitAccessPre w ⟨0, u₁.val * ptrBitsOf P, ptrBitsOf P, w⟩ m := by
  obtain ⟨-, hw, hpbw, hpos, hfr', hfit, -⟩ := (ovf_cnt_valid h hU hfr).step_bounds u₁.isLt
  simp only [Nat.zero_add] at hpos hfit
  exact ⟨hw, hpbw, hpos, hfr', hfit, ⟨_, rfl, hw, hpbw, hpos, hfr'⟩⟩

private theorem ovf_stride_lt_w {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    P.idBits 1 + Nat.clog 2 (P.quotUniv 1) < w := by
  let P := canonicalSchedule h
  have hq : 2 ^ Nat.clog 2 P.quotOne ≤ 2 * P.quotOne :=
    Nat.pow_clog_le_mul Nat.one_lt_two (Nat.ne_of_gt P.quotOne_pos)
  have hpow : 2 ^ (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) ≤ 2 * P.routerRightUniv 0 := by
    change 2 ^ (P.idBits 1 + Nat.clog 2 P.quotOne) ≤ 2 * (2 ^ P.idBits 1 * P.quotOne)
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul_left (2 ^ P.idBits 1) hq).trans_eq
      (Nat.mul_left_comm (2 ^ P.idBits 1) 2 P.quotOne)
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((hpow.trans_lt (two_mul_routerRightUniv_zero_lt_univ h)).trans_le hU)

private theorem ovf_slot_ok {w idx : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowSlots ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hidx : idx < 2 * (canonicalSchedule h).delta 1) :
    let P := canonicalSchedule h
    let st := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)
    let tot := P.numNodes 1 * (2 * P.delta 1) * st
    st < w ∧
    (u₁.val * (2 * P.delta 1) + idx) * st < tot ∧
    0 + packedWords tot 1 w ≤ m.frontier ∧
    OvfSlotOk w ⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩ u₁.val idx m := by
  intro P st tot
  have hfp : 1 ≤ P.idBits 1 :=
    (P.branchBits_pos 1 (Nat.one_lt_two.trans_le P.two_le_depth)).trans
      ((Nat.le_add_right _ _).trans
        (P.idBits_step_le 1 le_rfl (Nat.one_lt_two.trans_le P.two_le_depth)))
  have hst_lt : st < w := ovf_stride_lt_w h hU
  have hst_pos : 1 ≤ st := hfp.trans (Nat.le_add_right _ _)
  have htot_fit : tot < 2 ^ w := (ovf_port_bits_lt h hU).2
  have hrow : u₁.val * (2 * P.delta 1) + 2 * P.delta 1 ≤ P.numNodes 1 * (2 * P.delta 1) :=
    Cslib.Tactic.StrideOmega.mul_add_le_of_lt u₁.isLt
  have hlin : u₁.val * (2 * P.delta 1) + idx < P.numNodes 1 * (2 * P.delta 1) :=
    (Nat.add_lt_add_left hidx _).trans_le hrow
  have hpos_end : (u₁.val * (2 * P.delta 1) + idx) * st + st ≤ tot :=
    Cslib.Tactic.StrideOmega.mul_add_le_of_lt hlin
  have hpos_lt : (u₁.val * (2 * P.delta 1) + idx) * st < tot := by omega
  have hcap_le : P.numNodes 1 * (2 * P.delta 1) ≤ tot :=
    Nat.le_mul_of_pos_right _ hst_pos
  have hfr' : 0 + packedWords tot 1 w ≤ m.frontier := by
    dsimp only [tot, packedWords]
    rw [Nat.zero_add, Nat.mul_one]
    exact hfr
  have h2_lt : 2 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 ≤ w))
  exact ⟨hst_lt, hpos_lt, hfr',
    hpos_lt.trans htot_fit,
    (hlin.trans_le hcap_le).trans htot_fit,
    ((Nat.le_add_left _ _).trans (hrow.trans hcap_le)).trans_lt htot_fit,
    h2_lt, hst_lt.trans Nat.lt_two_pow_self,
    ⟨tot, rfl, by omega, hst_lt.le, hpos_lt, hfr'⟩⟩

private theorem ovf_le_tc_lt_pow {w totalBits k : ℕ} {fe : RootForestEnv}
    {m : Memory.State} (hv : RootForestEnvValid w totalBits V fe m)
    (hk : k ≤ fe.tableCap1) : k < 2 ^ fe.ptrBits :=
  (hk.trans ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans (Nat.le_add_right _ 2))).trans_lt
    hv.two_tableCap1_add_two_lt_pow

private theorem ovf_two_mul_numRoots_lt {w totalBits : ℕ} {fe : RootForestEnv}
    {m : Memory.State} (hv : RootForestEnvValid w totalBits V fe m) :
    2 * fe.numRoots < 2 ^ w ∧ 2 < 2 ^ w := by
  obtain ⟨-, h2N, -⟩ := rootForest_subterms_lt_pow hv
  exact ⟨h2N.trans_eq (congrArg (2 ^ ·) hv.w_eq.symm),
    (by decide : 2 < 2 ^ 2).trans_le
      (Nat.pow_le_pow_right Nat.two_pos ((by decide : 2 ≤ 96).trans hv.w_ge))⟩

private theorem ovf_pool_iff {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) :
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals mem ↔
      OvfPoolAt h w cnts vals mem :=
  sharedRootPoolRep_core_iff (w := w) (fr := 0 + totalSpaceWords h w) (base := 0)
    h hU hV le_rfl cnts vals mem

private theorem ovf_pool_congr {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hm : mem₁ = mem₂) (hp : OvfPoolAt h w cnts vals mem₂) :
    OvfPoolAt h w cnts vals mem₁ := by
  rw [hm]
  exact hp

private theorem ovf_storeReady_of_ports {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s' : AddressSpaceStore PhysPort} {b0 bc bs : Cslib.WordRAM.AddressSpace}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb0 : s' .core = b0) (hcw : b0.width = w) (hcfr : totalSpaceWords h w ≤ b0.frontier)
    (hcwf : Memory.WellFormed w ⟨b0.mem, b0.frontier⟩)
    (hbc : s' .overflowCnt = bc) (hnw : bc.width = w)
    (hnfr : physPortWords h w .overflowCnt ≤ bc.frontier)
    (hnwf : Memory.WellFormed w ⟨bc.mem, bc.frontier⟩)
    (hbs : s' .overflowSlots = bs) (hsw : bs.width = w)
    (hsfr : physPortWords h w .overflowSlots ≤ bs.frontier)
    (hswf : Memory.WellFormed w ⟨bs.mem, bs.frontier⟩) : OvfStoreReady h w s' := by
  subst b0 bc bs
  exact ⟨hU, hV, hcw, hcfr, hcwf, hnw, hnfr, hnwf, hsw, hsfr, hswf⟩

private theorem ovf_frame_of_pool {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s s' : AddressSpaceStore PhysPort}
    (hfr : totalSpaceWords h w ≤ (s .core).frontier)
    (hrdy' : OvfStoreReady h w s')
    (hoth : ∀ q : PhysPort, q ≠ .core → q ≠ .overflowCnt → q ≠ .overflowSlots → s' q = s q)
    (hmod : Memory.Modifies (ovfCoreReg h w)
      ⟨(s .core).mem, (s .core).frontier⟩ ⟨(s' .core).mem, (s' .core).frontier⟩)
    (hdisj : OvfPoolDisj h w (s .core).mem (s' .core).mem) :
    OvfFrame h w s s' := by
  have hst_eq := (canonical_streamBase_add_eq (w := w) (base := 0) h).trans (Nat.zero_add _)
  exact ⟨hrdy', hoth,
    coreModifies_of_rootPool h (poolOnlyFp h) hmod ((Nat.zero_add _).le.trans hfr)
      (fun _ => Set.mem_univ _) (fun _ hx => hx) hdisj,
    fun off width hle => hdisj off width (Or.inl hle),
    fun idx hlo hhi => hmod.mem_eq_of_not_mem hhi fun hm =>
      Nat.not_lt_of_ge hlo (hm.2.trans_eq hst_eq)⟩

private theorem ovf_commit_frame {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s s_cnt s_sl s' : AddressSpaceStore PhysPort}
    {cnts' : ℕ → ℕ} {vals' : ℕ → ℕ → ℕ} {m_cnt m_sl : Memory.State}
    (hrdy : OvfStoreReady h w s)
    (hcnt_w : (s_cnt .overflowCnt).width = w)
    (hcnt_f : (s_cnt .overflowCnt).frontier = (s .overflowCnt).frontier)
    (hcnt_m : ovfMem (s_cnt .overflowCnt) = m_cnt)
    (hcnt_wf : Memory.WellFormed w m_cnt)
    (hsl_w : (s_sl .overflowSlots).width = w)
    (hsl_f : (s_sl .overflowSlots).frontier = (s .overflowSlots).frontier)
    (hsl_m : ovfMem (s_sl .overflowSlots) = m_sl)
    (hsl_wf : Memory.WellFormed w m_sl)
    (hcore_w : (s' .core).width = w) (hcore_f : (s' .core).frontier = (s .core).frontier)
    (hcore_wf : Memory.WellFormed w (ovfMem (s' .core)))
    (hoth_cnt : ∀ q, q ≠ .overflowCnt → s_cnt q = s q)
    (hoth_sl : ∀ q, q ≠ .overflowSlots → s_sl q = s_cnt q)
    (hoth_core : ∀ q, q ≠ .core → s' q = s_sl q)
    (hmod : Memory.Modifies (ovfCoreReg h w) (ovfMem (s .core)) (ovfMem (s' .core)))
    (hdisj : OvfPoolDisj h w (s .core).mem (s' .core).mem)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts' vals' (s' .core).mem) :
    OvfFrame h w s s' ∧ OvfPoolAt h w cnts' vals' (s' .core).mem ∧
      (s' .overflowCnt).mem = m_cnt.mem ∧ (s' .overflowSlots).mem = m_sl.mem := by
  have hs'_cnt : s' .overflowCnt = s_cnt .overflowCnt :=
    (hoth_core .overflowCnt (by decide)).trans (hoth_sl .overflowCnt (by decide))
  have hs'_sl : s' .overflowSlots = s_sl .overflowSlots := hoth_core .overflowSlots (by decide)
  have hrdy' := ovf_storeReady_of_ports (s' := s') h hrdy.u_le hrdy.v_le rfl hcore_w
    (hrdy.core_fr.trans_eq hcore_f.symm) hcore_wf hs'_cnt hcnt_w (hrdy.cnt_fr.trans_eq hcnt_f.symm)
    (Eq.mpr (congrArg (Memory.WellFormed w) hcnt_m) hcnt_wf) hs'_sl hsl_w
    (hrdy.slots_fr.trans_eq hsl_f.symm) (Eq.mpr (congrArg (Memory.WellFormed w) hsl_m) hsl_wf)
  exact ⟨ovf_frame_of_pool h hrdy.core_fr hrdy'
      (fun q hc hn hs => (hoth_core q hc).trans ((hoth_sl q hs).trans (hoth_cnt q hn)))
      hmod hdisj,
    (ovf_pool_iff h hrdy.u_le hrdy.v_le cnts' vals' (s' .core).mem).mp hrep,
    (congrArg Cslib.WordRAM.AddressSpace.mem hs'_cnt).trans (congrArg Memory.State.mem hcnt_m),
    (congrArg Cslib.WordRAM.AddressSpace.mem hs'_sl).trans (congrArg Memory.State.mem hsl_m)⟩

private theorem ovf_inc_cnt_spec {w z val c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hwf : Memory.WellFormed w m)
    (hfr : physPortWords h w .overflowCnt ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hread : readBitsAt 0 (u₁.val * ptrBitsOf (canonicalSchedule h))
      (ptrBitsOf (canonicalSchedule h)) w m.mem = c)
    (hc_fit : Fits w (c + 1)) :
    let P := canonicalSchedule h
    let a : OvfPushArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, u₁.val, z, val⟩
    OvfIncCntPre w a m ∧
    Memory.FramedTriple w m (ovfIncCntProg a) 6
      (Set.Ico 0 (0 + packedWords (P.numNodes 1 * ptrBitsOf P) 1 w)) fun r t =>
      r = c ∧ t =
        { mem := writeBitsAt 0 (u₁.val * ptrBitsOf P) (ptrBitsOf P) w m.mem (c + 1)
          frontier := m.frontier } := by
  intro P a
  obtain ⟨hw_pos, hpbw, hcpos, hcfr, hcfit, hcpre⟩ := ovf_cnt_acc_ok (m := m) h hU hfr u₁
  refine ⟨⟨hcfit, hcpre, ?_, ?_⟩, ?_⟩
  · dsimp only [ovfMRes]
    rw [clientResult_readBitsAtGenProg]
    change Fits w (readBitsAt 0 (u₁.val * ptrBitsOf (canonicalSchedule h))
      (ptrBitsOf (canonicalSchedule h)) w m.mem + 1)
    rw [hread]
    exact hc_fit
  · dsimp only [ovfMSt]
    rw [clientState_readBitsAtGenProg]
    exact hcpre
  · dsimp only [ovfIncCntProg, ovfCntAcc]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw_pos 0
      (u₁.val * ptrBitsOf P) (ptrBitsOf P) hcpos hcfr ?_
    dsimp only [P]
    rw [hread]
    exact Memory.FramedTriple.bind_same (c₂ := 0)
      ((writeBitsAtGenProg_framedTriple (a := ⟨0, u₁.val * ptrBitsOf P, ptrBitsOf P, w⟩)
        (val := c + 1) rfl hpbw hcpos hwf hcfr).mono
        le_rfl fun _ _ ht => Memory.FramedTriple.pure (a := c) (And.intro rfl ht))

private theorem ovf_read_slot_spec {w c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {m : Memory.State} (hfr : physPortWords h w .overflowSlots ≤ m.frontier)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (p : (canonicalSchedule h).PrimId 1)
    (hc_pos : 1 ≤ c) (hc_le : c ≤ 2 * (canonicalSchedule h).delta 1)
    (hslot : let P := canonicalSchedule h
      let st := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)
      readBitsAt 0 ((u₁.val * (2 * P.delta 1) + (c - 1)) * st) st w m.mem =
        (prim1ToRouterRight P p).val) :
    let P := canonicalSchedule h
    let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, u₁.val⟩
    OvfReadSlotPre w (a, c) m ∧
    Memory.FramedTriple w m (ovfReadSlotProg (a, c)) 2 ∅ fun xy t =>
      xy = (primXL p, primXR p) ∧ t = m := by
  intro P a
  obtain ⟨hst_lt, hspos, hsfr, hslok⟩ := ovf_slot_ok (idx := c - 1) h hU hfr u₁ (by omega)
  have hfp_lt : P.idBits 1 < w := (Nat.le_add_right _ _).trans_lt hst_lt
  refine ⟨⟨hc_pos, Nat.one_le_two_pow.trans_eq (Nat.one_shiftLeft _).symm,
    (Nat.one_shiftLeft _).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hfp_lt), hslok⟩, ?_⟩
  dsimp only [ovfReadSlotProg, ovfSlotAcc]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) (Nat.zero_lt_of_lt hst_lt) 0
    ((u₁.val * (2 * P.delta 1) + (c - 1)) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)))
    (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) hspos hsfr ?_
  dsimp only at hslot
  dsimp only [P]
  rw [hslot]
  obtain ⟨hxL, hxR⟩ := ovf_prim_unpack P p
  exact Memory.FramedTriple.pure ⟨Prod.ext hxL hxR, rfl⟩

private theorem ovf_pool_op_spec {α : Type} {w c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {m : Memory.State}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe m)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (op : RootPoolEnv → Memory.Prog α) (pre : RootPoolEnv → Memory.State → Prop)
    {Q : α → Memory.State → Prop}
    (hbody : (canonicalSchedule h).numNodes 1 + u₁.val < 2 * (canonicalSchedule h).numNodes 1 →
      pre (rootPoolEnv (canonicalTreeLayout h w 0).fe) m ∧
        Memory.FramedTriple w m (op (rootPoolEnv (canonicalTreeLayout h w 0).fe))
          c (ovfCoreReg h w) Q) :
    let fe := (canonicalTreeLayout h w 0).fe
    (MkRootPoolEnvPre w fe m ∧ Fits w (fe.numRoots + u₁.val) ∧
      pre (ovfMRes m (mkRootPoolEnvGenProg fe)) (ovfMSt m (mkRootPoolEnvGenProg fe))) ∧
    Memory.FramedTriple w m (mkRootPoolEnvGenProg fe >>= op) c (ovfCoreReg h w) Q := by
  have hu_lt : (canonicalSchedule h).numNodes 1 + u₁.val <
      2 * (canonicalSchedule h).numNodes 1 :=
    (Nat.add_lt_add_left u₁.isLt _).trans_eq (Nat.two_mul _).symm
  obtain ⟨hp, hft⟩ := hbody hu_lt
  refine ⟨⟨⟨layoutTotalBits h, V, hv⟩, hu_lt.trans (ovf_two_mul_numRoots_lt hv).1, ?_⟩, ?_⟩
  · dsimp only [ovfMRes, ovfMSt]
    rw [clientResult_mkRootPoolEnvGenProg, clientState_mkRootPoolEnvGenProg]
    exact hp
  · rw [mkRootPoolEnvGenProg_eq, pure_bind]
    exact hft

private theorem ovf_pool_push_spec {w z val c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {m : Memory.State} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe m)
    (hwf : Memory.WellFormed w m)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals m.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hc_eq : c = cnts ((canonicalSchedule h).numNodes 1 + u₁.val))
    (hc_tc : c + 1 ≤ (canonicalSchedule h).tableCap 1)
    (hcap : (∑ u ∈ Finset.range (2 * (canonicalSchedule h).numNodes 1), cnts u) + 1 ≤
      (canonicalSchedule h).rootValPoolCap)
    (hval : val < V) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let a : OvfPushArgs := ⟨⟨fe, P.delta 1⟩, u₁.val, z, val⟩
    OvfPoolPushPre w (a, c) m ∧
    Memory.FramedTriple w m (ovfPoolPushProg (a, c)) (46 * P.rootSlabSize + 46)
      (ovfCoreReg h w) fun _ t =>
      t.frontier = m.frontier ∧ Memory.WellFormed w t ∧
      RootPoolRep V (rootPoolEnv fe)
        (Function.update cnts (P.numNodes 1 + u₁.val) (c + 1))
        (Function.update vals (P.numNodes 1 + u₁.val)
          (Function.update (vals (P.numNodes 1 + u₁.val)) c val)) t.mem ∧
      OvfPoolDisj h w m.mem t.mem := by
  let fe := (canonicalTreeLayout h w 0).fe
  have hptr := rootPoolPtrBounds_of_valid hv
  exact ovf_pool_op_spec h hv u₁
    (fun pe => poolPushBackGenProg (pe, (fe.numRoots + u₁.val, (c, val))))
    (fun pe s => PoolPushBackPre w (pe, (fe.numRoots + u₁.val, (c, val))) s) fun hu_lt =>
    ⟨⟨layoutTotalBits h, V, cnts, vals, hv.pool, hv.frontier_le, hptr, hrep, hu_lt,
        hc_eq, hc_tc, hcap, hval⟩,
      (poolPushBack_framedTriple hv.pool hwf hv.frontier_le hptr hrep hu_lt hc_eq hc_tc
        hcap hval).mono le_rfl fun () _ ⟨hfr', hwf', _, hrep', hdisj⟩ =>
          ⟨hfr', hwf', hrep', hdisj⟩⟩

private theorem ovf_pool_pop_spec {w c : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {m : Memory.State} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe m)
    (hwf : Memory.WellFormed w m)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals m.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hc_eq : c = cnts ((canonicalSchedule h).numNodes 1 + u₁.val))
    (hc_pos : 1 ≤ c) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let a : OvfPopArgs := ⟨⟨fe, P.delta 1⟩, u₁.val⟩
    OvfPoolPopPre w (a, c) m ∧
    Memory.FramedTriple w m (ovfPoolPopProg (a, c)) (36 * P.rootSlabSize + 8)
      (ovfCoreReg h w) fun r t =>
      r = vals (P.numNodes 1 + u₁.val) (c - 1) ∧
      t.frontier = m.frontier ∧ Memory.WellFormed w t ∧
      RootPoolRep V (rootPoolEnv fe)
        (Function.update cnts (P.numNodes 1 + u₁.val) (c - 1)) vals t.mem ∧
      OvfPoolDisj h w m.mem t.mem := by
  let fe := (canonicalTreeLayout h w 0).fe
  have hptr := rootPoolPtrBounds_of_valid hv
  exact ovf_pool_op_spec h hv u₁ (fun pe => poolPopBackGenProg (pe, (fe.numRoots + u₁.val, c)))
    (fun pe s => PoolPopBackPre w (pe, (fe.numRoots + u₁.val, c)) s) fun hu_lt =>
    ⟨⟨layoutTotalBits h, V, cnts, vals, hv.pool, hv.frontier_le, hptr, hrep, hu_lt, hc_eq, hc_pos⟩,
      (poolPopBack_framedTriple hv.pool hwf hv.frontier_le hptr hrep hu_lt hc_eq hc_pos).mono le_rfl
        fun _ _ ⟨hr, hfr', hwf', _, hrep', hdisj⟩ => ⟨hr, hfr', hwf', hrep', hdisj⟩⟩

/-- Canonical safety precondition and framed `Store.StoreTriple` (`cost ≤ 4 * P.numNodes 1`) for
`initBridgeOvf`. Accesses only `PhysPort.overflowCnt` and establishes `OverflowRep` with all
stacks empty from `RootPoolOverflowEmpty`. -/
theorem initBridgeOvf_storeTriple {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hw_cnt : (s .overflowCnt).width = w)
    (hfr_cnt : physPortWords h w .overflowCnt ≤ (s .overflowCnt).frontier)
    (hwf_cnt : Memory.WellFormed w ⟨(s .overflowCnt).mem, (s .overflowCnt).frontier⟩)
    (hempty : RootPoolOverflowEmpty (canonicalSchedule h) cnts) :
    let P := canonicalSchedule h
    let env : OvfEnv := ⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩
    InitBridgeOvfPre w env s ∧
    Store.StoreTriple w s (initBridgeOvf env) (4 * P.numNodes 1)
      (StoreFootprint.only {.overflowCnt}) fun _ s' =>
        (∀ q : PhysPort, q ≠ .overflowCnt → s' q = s q) ∧
        Memory.WellFormed w ⟨(s' .overflowCnt).mem, (s' .overflowCnt).frontier⟩ ∧
        OverflowRep P w cnts vals (fun _ => [])
          (s' .overflowCnt).mem (s' .overflowSlots).mem := by
  intro P env
  obtain ⟨hzpre, hzft⟩ := zeroBucketLoop_spec (ovf_cnt_valid h hU hfr_cnt) hwf_cnt
  have hft : Memory.FramedTriple w (ovfMem (s .overflowCnt)) (ovfInitCntProg env)
      (4 * P.numNodes 1) (Set.Ico 0 (0 + packedWords (P.numNodes 1 * ptrBitsOf P) 1 w))
      fun _ t => t.frontier = (s .overflowCnt).frontier ∧ Memory.WellFormed w t ∧
        ∀ b < P.numNodes 1, readBitsAt 0 (0 + b * ptrBitsOf P) (ptrBitsOf P) w t.mem = 0 :=
    Memory.FramedTriple.bind_same (c₂ := 0)
      (hzft.mono le_rfl fun _ _ ⟨hfr, hwf, hz, _⟩ => Memory.FramedTriple.pure ⟨hfr, hwf, hz⟩)
  obtain ⟨hok, htr, -, -, hoth, -, -, hwf', hz⟩ :=
    onPort_step (σ := physSig) (s := s) .overflowCnt ovfCanWrite_cnt rfl
      (ovfInitCntProg env)
      (OvfInitCntPre w env) hw_cnt hwf_cnt hzpre hft (fun _ _ hq => hq.1.le)
  refine ⟨hok, htr.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun _ s' _ ⟨_, hs'⟩ => ?_⟩
  subst s'
  exact ⟨hoth, hwf', ⟨fun _ => Nat.zero_le _,
    fun u => hempty _ (Nat.le_add_right _ _)
      ((Nat.add_lt_add_left u.isLt _).trans_eq (Nat.two_mul _).symm),
    fun u => by simpa only [Nat.zero_add, List.length_nil] using hz u.val u.isLt,
    fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩

/-- Canonical safety precondition and framed `Store.StoreTriple`
(`cost ≤ 46 * P.rootSlabSize + 56`) for `pushBridgeOvf`, appending `(p, v)` to root `u₁`'s overflow
stack and updating `RootPool` bucket `P.numNodes 1 + u₁.val`. -/
theorem pushBridgeOvf_storeTriple {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin ((canonicalSchedule h).numNodes 1) →
      List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound)}
    (hrdy : OvfStoreReady h w s)
    (hpool : SharedRootPoolRep h w cnts vals
      (coreView h w 0 (s .core).mem .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h w 0 (s .core).mem)))
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (p : (canonicalSchedule h).PrimId 1) (v : Fin (canonicalSchedule h).valBound)
    (hroom : (ovf u₁).length < 2 * (canonicalSchedule h).delta 1)
    (hcap : (∑ u ∈ Finset.range (2 * (canonicalSchedule h).numNodes 1), cnts u) + 1 ≤
      (canonicalSchedule h).rootValPoolCap) :
    let P := canonicalSchedule h
    let a : OvfPushArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩,
      u₁.val, (prim1ToRouterRight P p).val, v.val⟩
    let c := (ovf u₁).length
    let cnts' := Function.update cnts (P.numNodes 1 + u₁.val) (c + 1)
    let vals' := Function.update vals (P.numNodes 1 + u₁.val)
      (Function.update (vals (P.numNodes 1 + u₁.val)) c v.val)
    PushBridgeOvfPre w a s ∧
    Store.StoreTriple w s (pushBridgeOvf a) (46 * P.rootSlabSize + 56)
      (StoreFootprint.only {.core, .overflowCnt, .overflowSlots}) fun _ s' =>
        OvfFrame h w s s' ∧
        SharedRootPoolRep h w cnts' vals'
          (coreView h w 0 (s' .core).mem .rootPoolDir)
          ((rootPoolValSpan h).get (coreView h w 0 (s' .core).mem)) ∧
        OverflowRep P w cnts' vals' (Function.update ovf u₁ (ovf u₁ ++ [(p, v)]))
          (s' .overflowCnt).mem (s' .overflowSlots).mem := by
  intro P a c cnts' vals'
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s .core)) h hrdy.u_le hrdy.v_le
    ((Nat.zero_add _).le.trans hrdy.core_fr)
  have hc_tc : c + 1 ≤ P.tableCap 1 := Nat.le_trans hroom (canonical_bridge_pool_params h).2
  have hc_pow : c + 1 < 2 ^ ptrBitsOf P := ovf_le_tc_lt_pow hv hc_tc
  obtain ⟨hpre₁, hft₁⟩ := ovf_inc_cnt_spec (m := ovfMem (s .overflowCnt))
    (z := (prim1ToRouterRight P p).val) (val := v.val) (c := c) h hrdy.u_le hrdy.cnt_wf
    hrdy.cnt_fr u₁ (hovf.cnt_read u₁)
    (hc_pow.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le))
  let s₁ := ovfNext s (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfIncCntProg a))
  obtain ⟨hok₁, htr₁, hw₁, hfe₁, hoth₁, -, hr₁, hm₁⟩ := onPort_step (σ := physSig) (s := s)
    .overflowCnt ovfCanWrite_cnt rfl (ovfIncCntProg a) (OvfIncCntPre w a) hrdy.cnt_width
    hrdy.cnt_wf hpre₁ hft₁ (fun _ _ hq => (congrArg Memory.State.frontier hq.2).le)
  obtain ⟨hst_lt, hspos, hsfr, hslok⟩ :=
    ovf_slot_ok (m := ovfMem (s .overflowSlots)) h hrdy.u_le hrdy.slots_fr u₁ hroom
  have hft₂ := writeBitsAtGenProg_framedTriple (a := ovfSlotAcc a.env a.u1 c) (val := a.z)
    rfl hst_lt.le hspos hrdy.slots_wf hsfr
  let s₂ := ovfNext s₁ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfWriteSlotProg (a, c)))
  obtain ⟨hok₂, htr₂, hw₂, hfe₂, hoth₂, -, hm₂⟩ :=
    onPort_step (σ := physSig) (s := s₁) .overflowSlots ovfCanWrite_slots
      (hoth₁ .overflowSlots (by decide)) (ovfWriteSlotProg (a, c)) (OvfWriteSlotPre w (a, c))
      hrdy.slots_width hrdy.slots_wf hslok hft₂
        (fun _ _ hq => (congrArg Memory.State.frontier hq).le)
  have hrep := (ovf_pool_iff h hrdy.u_le hrdy.v_le cnts vals (s .core).mem).mpr hpool
  obtain ⟨hpre₃, hft₃⟩ := ovf_pool_push_spec (z := (prim1ToRouterRight P p).val) h hv hrdy.core_wf
    hrep u₁ (hovf.cnt_eq u₁).symm hc_tc hcap (v.isLt.trans_eq (canonicalSchedule_valBound h))
  let s₃ := ovfNext s₂ (Store.onPort .core ovfCanWrite_core (ovfPoolPushProg (a, c)))
  obtain ⟨hok₃, htr₃, hw₃, hfe₃, hoth₃, hmod₃, -, hwf₃, hrep₃, hdisj₃⟩ :=
    onPort_step (σ := physSig) (s := s₂) (c := 46 * P.rootSlabSize + 46) .core
      ovfCanWrite_core ((hoth₂ .core (by decide)).trans (hoth₁ .core (by decide)))
      (ovfPoolPushProg (a, c)) (OvfPoolPushPre w (a, c)) hrdy.core_width hrdy.core_wf hpre₃ hft₃
      (fun _ _ hq => hq.1.le)
  refine ⟨by
    dsimp only [PushBridgeOvfPre, ovfRes, ovfNext]
    rw [hr₁]
    exact ⟨hok₁, hok₂, hok₃⟩, ?_⟩
  rw [hr₁] at htr₁
  dsimp only [pushBridgeOvf]
  refine bind_eq_only (c₂ := 46 * P.rootSlabSize + 50)
    (Set.singleton_subset_iff.mpr ovf_mem_cnt) htr₁ ?_ (by omega)
  refine bind_eq_only (c₂ := 46 * P.rootSlabSize + 46) (Set.singleton_subset_iff.mpr
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_singleton_self _)))) htr₂ ?_ (by omega)
  refine htr₃.mono le_rfl (fun _ _ hm => by
      simp only [StoreFootprint.only, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
      exact Eq.mpr (congrArg (· ∈ ovfPorts) hm) ovf_mem_core) Set.Subset.rfl
    fun _ s' _ ⟨_, hs'⟩ => ?_
  rw [show s' = s₃ from hs']
  obtain ⟨hfrm, hpool', hm'_cnt, hm'_sl⟩ := ovf_commit_frame h hrdy hw₁ hfe₁ hm₁
    (hrdy.cnt_wf.writeBitsAt hv.ptrBits_le (c + 1)) hw₂ hfe₂ hm₂
    (hrdy.slots_wf.writeBitsAt hst_lt.le a.z) hw₃ hfe₃ hwf₃ hoth₁ hoth₂ hoth₃
    hmod₃ hdisj₃ hrep₃
  refine ⟨hfrm, hpool', ?_⟩
  exact Eq.mpr (congrArg₂ (OverflowRep P w cnts' vals' (Function.update ovf u₁ _))
    hm'_cnt hm'_sl) (hovf.push (Nat.zero_lt_of_lt hst_lt) u₁ p v hroom hc_pow)

private theorem ovf_pop_active {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : OvfList (canonicalSchedule h)}
    (hrdy : OvfStoreReady h w s) (hpool : OvfPoolAt h w cnts vals (s .core).mem)
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hv : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe
      (ovfMem (s .core)))
    (hw_pos : 0 < w) (hpbw : ptrBitsOf (canonicalSchedule h) ≤ w)
    (hcpos : u₁.val * ptrBitsOf (canonicalSchedule h) <
      (canonicalSchedule h).numNodes 1 * ptrBitsOf (canonicalSchedule h))
    (hcfr : 0 + packedWords ((canonicalSchedule h).numNodes 1 * ptrBitsOf (canonicalSchedule h))
      1 w ≤ (s .overflowCnt).frontier)
    (hcfit : Fits w (u₁.val * ptrBitsOf (canonicalSchedule h)))
    (hcpre : BitAccessPre w ⟨0, u₁.val * ptrBitsOf (canonicalSchedule h),
      ptrBitsOf (canonicalSchedule h), w⟩ (ovfMem (s .overflowCnt)))
    (hc_pos : 0 < (ovf u₁).length) (h1 : Fits w 1) :
    let P := canonicalSchedule h
    let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, u₁.val⟩
    let c := (ovf u₁).length
    let s₃ := ovfNext s (Store.onPort .overflowCnt ovfCanWrite_cnt (ovfDecCntProg (a, c)))
    let s₄ := ovfNext s₃ (Store.onPort .overflowSlots ovfCanWrite_slots (ovfReadSlotProg (a, c)))
    let pv := (ovf u₁).getLast (List.ne_nil_of_length_pos hc_pos)
    let cnts' := Function.update cnts (P.numNodes 1 + u₁.val) (c - 1)
    (OvfOnPortOk w .overflowCnt s (ovfDecCntProg (a, c))
        (OvfDecCntPre w (a, c) (ovfMem (s .overflowCnt))) ∧
      OvfOnPortOk w .overflowSlots s₃ (ovfReadSlotProg (a, c))
        (OvfReadSlotPre w (a, c) (ovfMem (s₃ .overflowSlots))) ∧
      OvfOnPortOk w .core s₄ (ovfPoolPopProg (a, c)) (OvfPoolPopPre w (a, c) (ovfMem (s₄ .core))) ∧
      Fits w 1) ∧
    Store.StoreTriple w s (do
        Store.onPort .overflowCnt ovfCanWrite_cnt (ovfDecCntProg (a, c))
        let xy ← Store.onPort .overflowSlots ovfCanWrite_slots (ovfReadSlotProg (a, c))
        let val ← Store.onPort .core ovfCanWrite_core (ovfPoolPopProg (a, c))
        pure (⟨1, xy.1, xy.2, val⟩ : OvfPopOut))
      (36 * P.rootSlabSize + 14) (StoreFootprint.only ovfPorts) fun (out : OvfPopOut) s' =>
        out = ⟨1, primXL pv.1, primXR pv.1, pv.2.val⟩ ∧
        OvfFrame h w s s' ∧ OvfPoolAt h w cnts' vals (s' .core).mem ∧
        OverflowRep P w cnts' vals (Function.update ovf u₁ (ovf u₁).dropLast)
          (s' .overflowCnt).mem (s' .overflowSlots).mem := by
  intro P a c s₃ s₄ pv cnts'
  have hc_lt : c - 1 < (ovf u₁).length := Nat.sub_lt hc_pos Nat.one_pos
  have hpv : (ovf u₁)[c - 1]'hc_lt = pv := (List.getLast_eq_getElem _).symm
  have hc_pow : c - 1 < 2 ^ ptrBitsOf P := ovf_le_tc_lt_pow hv
    ((Nat.sub_le _ 1).trans ((hovf.len_le u₁).trans (canonical_bridge_pool_params h).2))
  have hft₃ := writeBitsAtGenProg_framedTriple (a := ovfCntAcc a.env a.u1) (val := c - 1)
    rfl hpbw hcpos hrdy.cnt_wf hcfr
  obtain ⟨hok₃, htr₃, hw₃, hfe₃, hoth₃, -, hm₃⟩ := onPort_step (σ := physSig) (s := s)
    .overflowCnt ovfCanWrite_cnt rfl (ovfDecCntProg (a, c)) (OvfDecCntPre w (a, c)) hrdy.cnt_width
    hrdy.cnt_wf ⟨hcfit, hc_pos, hcpre⟩ hft₃ (fun _ _ hq => (congrArg Memory.State.frontier hq).le)
  have hs₃_sl : s₃ .overflowSlots = s .overflowSlots := hoth₃ .overflowSlots (by decide)
  obtain ⟨hpre₄, hft₄⟩ := ovf_read_slot_spec (m := ovfMem (s .overflowSlots)) h hrdy.u_le
    hrdy.slots_fr u₁ pv.1 hc_pos (hovf.len_le u₁) ((hovf.slot_read u₁ (c - 1) hc_lt).trans
      (congrArg (fun x : P.PrimId 1 × Fin P.valBound => (prim1ToRouterRight P x.1).val) hpv))
  obtain ⟨hok₄, htr₄, -, hs₄⟩ := onPort_read_step (σ := physSig) (s := s₃)
    .overflowSlots ovfCanWrite_slots hs₃_sl (ovfReadSlotProg (a, c)) (OvfReadSlotPre w (a, c))
    hrdy.slots_width hrdy.slots_wf hpre₄ hft₄
  obtain ⟨hpre₅, hft₅⟩ := ovf_pool_pop_spec h hv hrdy.core_wf
    ((ovf_pool_iff h hrdy.u_le hrdy.v_le cnts vals (s .core).mem).mpr hpool)
    u₁ (hovf.cnt_eq u₁).symm hc_pos
  obtain ⟨hok₅, htr₅, hw₅, hfe₅, hoth₅, hmod₅, hr₅, -, hwf₅, hrep₅, hdisj₅⟩ :=
    onPort_step (σ := physSig) (s := s₃) (c := 36 * P.rootSlabSize + 8) .core ovfCanWrite_core
      (hoth₃ .core (by decide)) (ovfPoolPopProg (a, c)) (OvfPoolPopPre w (a, c)) hrdy.core_width
      hrdy.core_wf hpre₅ hft₅ (fun _ _ ⟨_, hfr, _⟩ => hfr.le)
  have hval₅ := hr₅.trans ((hovf.val_eq u₁ (c - 1) hc_lt).trans
    (congrArg (fun x : P.PrimId 1 × Fin P.valBound => x.2.val) hpv))
  refine ⟨⟨hok₃, hok₄, by rwa [show s₄ = s₃ from hs₄], h1⟩, ?_⟩
  rw [hval₅] at htr₅
  refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 10)
    (Set.singleton_subset_iff.mpr ovf_mem_cnt) htr₃ ?_ (by omega)
  refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 8) (Set.empty_subset _) htr₄ ?_ (by omega)
  refine bind_eq_only (c₂ := 0) (Set.singleton_subset_iff.mpr ovf_mem_core) htr₅
    (Store.StoreTriple.pure ?_) le_rfl
  obtain ⟨hfrm, hpool', hm'_cnt, hm'_sl⟩ := ovf_commit_frame h hrdy hw₃ hfe₃ hm₃
    (hrdy.cnt_wf.writeBitsAt hpbw (c - 1))
    ((congrArg Cslib.WordRAM.AddressSpace.width hs₃_sl).trans hrdy.slots_width)
    (congrArg Cslib.WordRAM.AddressSpace.frontier hs₃_sl) (congrArg ovfMem hs₃_sl) hrdy.slots_wf
    hw₅ hfe₅ hwf₅ hoth₃ (fun _ _ => rfl) hoth₅ hmod₅ hdisj₅ hrep₅
  refine ⟨rfl, hfrm, hpool', ?_⟩
  exact Eq.mpr (congrArg₂ (OverflowRep P w _ vals (Function.update ovf u₁ (ovf u₁).dropLast))
    hm'_cnt hm'_sl) (ovf_rep_pop hw_pos hovf u₁ hc_pow)

private theorem ovf_pop_noop {w : ℕ} {s : AddressSpaceStore PhysPort}
    {Q : OvfPopOut → AddressSpaceStore PhysPort → Prop} {c : ℕ}
    (hQ : Q ⟨0, 0, 0, 0⟩ s) :
    Store.StoreTriple (σ := physSig) w s (pure ⟨0, 0, 0, 0⟩) c
      (StoreFootprint.only ovfPorts) Q :=
  (Store.StoreTriple.pure hQ).mono (Nat.zero_le _) (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun _ _ _ hq => hq

/-- Canonical safety precondition and framed `Store.StoreTriple`
(`cost ≤ 36 * P.rootSlabSize + 18`) for `popBridgeOvfIfRoom`. When root `u₁`'s overflow stack is
nonempty and `readRootCount fe (s .core).mem u₁.val < P.tableCap 1`, pops and unpacks its last
entry; otherwise returns `⟨0, 0, 0, 0⟩` and leaves the entire store equal to `s`. -/
theorem popBridgeOvfIfRoom_storeTriple {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : Fin ((canonicalSchedule h).numNodes 1) →
      List ((canonicalSchedule h).PrimId 1 × Fin (canonicalSchedule h).valBound)}
    (hrdy : OvfStoreReady h w s)
    (hpool : SharedRootPoolRep h w cnts vals
      (coreView h w 0 (s .core).mem .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h w 0 (s .core).mem)))
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let a : OvfPopArgs := ⟨⟨fe, P.delta 1⟩, u₁.val⟩
    let cnts' := Function.update cnts (P.numNodes 1 + u₁.val) ((ovf u₁).length - 1)
    PopBridgeOvfPre w a s ∧
    Store.StoreTriple w s (popBridgeOvfIfRoom a) (36 * P.rootSlabSize + 18)
      (StoreFootprint.only {.core, .overflowCnt, .overflowSlots}) fun out s' =>
        if hpop : 0 < (ovf u₁).length ∧ readRootCount fe (s .core).mem u₁.val < P.tableCap 1 then
          let pv := (ovf u₁).getLast (List.ne_nil_of_length_pos hpop.1)
          out = ⟨1, primXL pv.1, primXR pv.1, pv.2.val⟩ ∧
          OvfFrame h w s s' ∧
          SharedRootPoolRep h w cnts' vals
            (coreView h w 0 (s' .core).mem .rootPoolDir)
            ((rootPoolValSpan h).get (coreView h w 0 (s' .core).mem)) ∧
          OverflowRep P w cnts' vals (Function.update ovf u₁ (ovf u₁).dropLast)
            (s' .overflowCnt).mem (s' .overflowSlots).mem
        else
          out = ⟨0, 0, 0, 0⟩ ∧ s' = s := by
  intro P fe a cnts'
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s .core)) h hrdy.u_le hrdy.v_le
    ((Nat.zero_add _).le.trans hrdy.core_fr)
  obtain ⟨hw_pos, hpbw, hcpos, hcfr, hcfit, hcpre⟩ :=
    ovf_cnt_acc_ok (m := ovfMem (s .overflowCnt)) h hrdy.u_le hrdy.cnt_fr u₁
  have hft₁ := readBitsAtGenProg_framedTriple (a := ovfCntAcc a.env a.u1) rfl hw_pos hcpos hcfr
  obtain ⟨hok₁, htr₁, hr₁, hs₁⟩ := onPort_read_step (σ := physSig) (s := s)
    (v := (ovf u₁).length) .overflowCnt ovfCanWrite_cnt rfl (ovfReadCntProg a)
    (OvfReadCntPre w a) hrdy.cnt_width hrdy.cnt_wf ⟨hcfit, hcpre⟩
    (hft₁.mono le_rfl fun _ _ ⟨hr, hm⟩ => ⟨hr.trans (hovf.cnt_read u₁), hm⟩)
  have h2u : 2 * u₁.val < 2 * fe.numRoots := Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos
  obtain ⟨h2N, h2⟩ := ovf_two_mul_numRoots_lt hv
  obtain ⟨hok₂, htr₂, hr₂, hs₂⟩ := onPort_read_step (σ := physSig) (s := s)
    (v := readRootCount fe (s .core).mem u₁.val) .core ovfCanWrite_core rfl
    (ovfReadRootCntProg a) (OvfReadRootCntPre w a) hrdy.core_width hrdy.core_wf
    ⟨h2u.trans h2N, h2, ⟨layoutTotalBits h, V, hv, h2u⟩⟩ (readRootHdr_framedTriple hv h2u)
  have hact := fun hc => ovf_pop_active h hrdy hpool hovf u₁ hv hw_pos hpbw hcpos hcfr hcfit hcpre
    hc (Nat.one_lt_two.trans h2)
  refine ⟨?_, ?_⟩
  · simp only [PopBridgeOvfPre, ovfNext, ovfRes, hs₁, hr₁, hs₂, hr₂]
    refine ⟨hok₁, hok₂, ?_⟩
    by_cases hc : 0 < (ovf u₁).length
    · rw [ite_eq_left hc]
      by_cases hrc : readRootCount fe (s .core).mem u₁.val < a.env.fe.tableCap1
      · rw [ite_eq_left hrc]
        exact (hact hc).1
      · rw [ite_eq_right hrc]
        trivial
    · rw [ite_eq_right hc]
      trivial
  · dsimp only [popBridgeOvfIfRoom]
    refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 16) (Set.empty_subset _) htr₁ ?_ (by omega)
    refine bind_eq_only (c₂ := 36 * P.rootSlabSize + 14) (Set.empty_subset _) htr₂ ?_ (by omega)
    by_cases hc : 0 < (ovf u₁).length
    · rw [ite_eq_left hc]
      by_cases hrc : readRootCount fe (s .core).mem u₁.val < a.env.fe.tableCap1
      · rw [ite_eq_left hrc]
        refine (hact hc).2.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ _ _ hq => ?_
        split_ifs with hpop
        · exact hq
        · exact (hpop ⟨hc, hrc⟩).elim
      · rw [ite_eq_right hrc]
        refine ovf_pop_noop ?_
        split_ifs with hpop
        · exact (hrc hpop.2).elim
        · exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hc]
      refine ovf_pop_noop ?_
      split_ifs with hpop
      · exact (hc hpop.1).elim
      · exact ⟨rfl, rfl⟩

/-! ## Section 4: Closed Non-Vacuity Witnesses -/

attribute [local irreducible] initBridgeOvf pushBridgeOvf popBridgeOvfIfRoom

private def ovfSetCore (s : AddressSpaceStore PhysPort) (b : Cslib.WordRAM.AddressSpace) :
    AddressSpaceStore PhysPort
  | .core => b
  | q => s q

private theorem ovf_witness_geom (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    1 ≤ P.delta 1 ∧ 1 ≤ P.rootValPoolCap ∧ 3 ≤ P.numNodes 1 := by
  intro P
  have hd1 : 1 ≤ P.delta 1 := delta_pos_of_le_depth h (Nat.one_le_of_lt P.two_le_depth)
  have hwm : 2 * workMaxSubtreeItems P ≤ P.numNodes 1 :=
    SubtreeHarvest.canonical_two_mul_workMax_le_numNodes_one h
  dsimp only [workMaxSubtreeItems] at hwm
  exact ⟨hd1, (canonical_root_caps_pos h).2, by omega⟩

private theorem ovf_witness_init {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    ∃ (s₁ : AddressSpaceStore PhysPort) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      OvfStoreReady h w s₁ ∧ OvfPoolAt h w cnts vals (s₁ .core).mem ∧
      OverflowRep P w cnts vals (fun _ => []) (s₁ .overflowCnt).mem (s₁ .overflowSlots).mem ∧
      (∀ u : Fin (P.numNodes 1), readRootCount fe (s₁ .core).mem u.val = 0) ∧
      (∑ u ∈ Finset.range (2 * P.numNodes 1), cnts u) = 0 := by
  intro P fe
  have hfs := (fits_fullSpaceWords (w := w) h hU hV).2
  have hcw_fit : Fits w (coreWords h w) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨1, by decide⟩).trans_lt hfs
  have hcnt_fit : Fits w (physPortWords h w .overflowCnt) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨4, by decide⟩).trans_lt hfs
  have hsl_fit : Fits w (physPortWords h w .overflowSlots) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨5, by decide⟩).trans_lt hfs
  have hsp_le : totalSpaceWords h w ≤ coreWords h w := by
    dsimp only [coreWords]
    omega
  let m₀ : Memory.State := ⟨fun _ => 0, coreWords h w⟩
  have hv₀ := canonical_rootForestEnvValid (base := 0) (s := m₀) h hU hV
    ((Nat.zero_add _).le.trans hsp_le)
  have hwf₀ : Memory.WellFormed w m₀ := ⟨hcw_fit, fun _ => fits_zero w⟩
  obtain ⟨r_i, m_i, -, -, -, -, hq_i⟩ :=
    (rootInitAllGenProg_framedTriple (h := h) hv₀ hwf₀ rfl).exists_eq
  cases r_i
  obtain ⟨hwf_i, -, -, hrep_i, -⟩ := hq_i
  have hrc0 (u : Fin (P.numNodes 1)) : readRootCount fe m_i.mem u.val = 0 :=
    (hrep_i.count_eq_card_dom u).trans
      ((congrArg Finset.card (StorageTable.dom_empty (I := P.idBits 1) (m := P.tableCap 1)
        (P.quotUniv_pos 1) P.val_pos)).trans Finset.card_empty)
  obtain ⟨vals₀, hcore₀, -⟩ := hrep_i
  have hcnt0 (u : ℕ) : rootCountsOf fe m_i.mem u = 0 := by
    by_cases hu : u < fe.numRoots
    · rw [rootCountsOf, ite_eq_left hu]
      exact hrc0 ⟨u, hu⟩
    · rw [rootCountsOf, ite_eq_right hu]
  let s₀ : AddressSpaceStore PhysPort :=
    ovfSetCore (fun q => ⟨w, physPortWords h w q, fun _ => 0⟩) ⟨w, coreWords h w, m_i.mem⟩
  obtain ⟨-, htr₁⟩ := initBridgeOvf_storeTriple (s := s₀) (cnts := rootCountsOf fe m_i.mem)
    (vals := vals₀) h hU rfl le_rfl ⟨hcnt_fit, fun _ => fits_zero w⟩ (fun u _ _ => hcnt0 u)
  obtain ⟨-, s₁, hms₁, hoth₁, hwf₁, hovf₁⟩ := htr₁.exists_post
  have hco : s₁ .core = ⟨w, coreWords h w, m_i.mem⟩ := hoth₁ .core (by decide)
  have hco_mem : (s₁ .core).mem = m_i.mem := congrArg Cslib.WordRAM.AddressSpace.mem hco
  have hsl : s₁ .overflowSlots = ⟨w, physPortWords h w .overflowSlots, fun _ => 0⟩ :=
    hoth₁ .overflowSlots (by decide)
  have hpool₀ : OvfPoolAt h w (rootCountsOf fe m_i.mem) vals₀ m_i.mem :=
    (ovf_pool_iff h hU hV (rootCountsOf fe m_i.mem) vals₀ m_i.mem).mp hcore₀.pool
  refine ⟨s₁, rootCountsOf fe m_i.mem, vals₀,
    ovf_storeReady_of_ports (s' := s₁) h hU hV hco rfl hsp_le ⟨hcw_fit, hwf_i.mem_fits⟩
      rfl (hms₁.width_eq .overflowCnt)
      (hms₁.frontier_eq .overflowCnt (Set.notMem_empty PhysPort.overflowCnt)).symm.le hwf₁
      hsl rfl le_rfl ⟨hsl_fit, fun _ => fits_zero w⟩,
    ovf_pool_congr hco_mem hpool₀, hovf₁, ?_, Finset.sum_eq_zero fun u _ => hcnt0 u⟩
  intro u
  rw [hco_mem]
  exact hrc0 u

private theorem ovf_witness_nopop {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : AddressSpaceStore PhysPort} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {ovf : OvfList (canonicalSchedule h)} (hrdy : OvfStoreReady h w s)
    (hpool : OvfPoolAt h w cnts vals (s .core).mem)
    (hovf : OverflowRep (canonicalSchedule h) w cnts vals ovf
      (s .overflowCnt).mem (s .overflowSlots).mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hno : ¬(0 < (ovf u₁).length ∧
      readRootCount (canonicalTreeLayout h w 0).fe (s .core).mem u₁.val <
        (canonicalSchedule h).tableCap 1)) :
    let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, (canonicalSchedule h).delta 1⟩, u₁.val⟩
    (Store.spec physSig w).clientResult s (popBridgeOvfIfRoom a) = ⟨0, 0, 0, 0⟩ ∧
    (Store.spec physSig w).clientState s (popBridgeOvfIfRoom a) = s := by
  obtain ⟨-, htr⟩ := popBridgeOvfIfRoom_storeTriple (s := s) h hrdy hpool hovf u₁
  obtain ⟨-, -, -, hq⟩ := Store.storeTriple_iff.mp htr
  rwa [dite_eq_right hno] at hq

private theorem ovf_witness_push {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    P.idBits 1 + Nat.clog 2 (P.quotUniv 1) < w ∧
    ∃ (hN3 : 3 ≤ P.numNodes 1) (s₂ : AddressSpaceStore PhysPort) (cnts₂ : ℕ → ℕ)
      (vals₂ : ℕ → ℕ → ℕ) (ovf₂ : OvfList P) (p : P.PrimId 1) (v : Fin P.valBound),
      OvfStoreReady h w s₂ ∧ OvfPoolAt h w cnts₂ vals₂ (s₂ .core).mem ∧
      OverflowRep P w cnts₂ vals₂ ovf₂ (s₂ .overflowCnt).mem (s₂ .overflowSlots).mem ∧
      ovf₂ ⟨1, by omega⟩ = [(p, v)] ∧
      primXL p = 1 ∧ primXR p = P.quotOne - 1 ∧ v.val = P.valBound - 1 ∧
      readRootCount fe (s₂ .core).mem 1 < P.tableCap 1 := by
  intro P fe
  obtain ⟨hd1, hpc, hN3⟩ : 1 ≤ P.delta 1 ∧ 1 ≤ P.rootValPoolCap ∧ 3 ≤ P.numNodes 1 :=
    ovf_witness_geom h
  obtain ⟨s₁, cnts₀, vals₀, hrdy₁, hpool₁, hovf₁, hrc₁, hsum₀⟩ := ovf_witness_init h hU hV
  have hv₁ := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s₁ .core)) h hU hV
    ((Nat.zero_add _).le.trans hrdy₁.core_fr)
  let u₁ : Fin (P.numNodes 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hN3⟩
  have hroom : 0 < 2 * P.delta 1 := by omega
  obtain ⟨hst_lt, -⟩ := ovf_slot_ok (m := ovfMem (s₁ .overflowSlots)) h hU hrdy₁.slots_fr
    u₁ hroom
  let p : P.PrimId 1 :=
    (⟨1, lt_of_lt_of_le Nat.one_lt_two (Nat.pow_le_pow_right Nat.two_pos hv₁.fpBits_pos)⟩,
      ⟨P.quotOne - 1, Nat.sub_lt P.quotOne_pos Nat.one_pos⟩)
  let v : Fin P.valBound := ⟨P.valBound - 1, Nat.sub_lt P.val_pos Nat.one_pos⟩
  obtain ⟨-, htr₂⟩ := pushBridgeOvf_storeTriple h hrdy₁ hpool₁ hovf₁ u₁ p v hroom
    ((congrArg (· + 1) hsum₀).le.trans hpc)
  obtain ⟨-, s₂, -, hfrm₂, hpool₂, hovf₂⟩ := htr₂.exists_post
  obtain ⟨-, hhdr₂, -, -⟩ := pool_write_frame (fe := fe) rfl fun o wd _ hh =>
    hfrm₂.core_pre_eq o wd hh
  have hrc₂ : readRootCount fe (s₂ .core).mem 1 < P.tableCap 1 :=
    ((hhdr₂ u₁.val u₁.isLt).1.trans (hrc₁ u₁)).le.trans_lt
      (hroom.trans_le (canonical_bridge_pool_params h).2)
  exact ⟨hst_lt, hN3, s₂, _, _, Function.update (fun _ => []) u₁ [(p, v)], p, v,
    hfrm₂.ready, hpool₂, hovf₂, Function.update_self u₁ _ _, rfl, rfl, rfl, hrc₂⟩

private abbrev OvfFullWitnessOk (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop :=
  let P := canonicalSchedule h
  let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, 1⟩
  ∃ (hN3 : 3 ≤ P.numNodes 1) (s₂ s_f : AddressSpaceStore PhysPort) (cnts₂ : ℕ → ℕ)
    (vals₂ : ℕ → ℕ → ℕ) (ovf₂ : OvfList P),
    0 < (ovf₂ ⟨1, by omega⟩).length ∧
    OverflowRep P w cnts₂ vals₂ ovf₂ (s₂ .overflowCnt).mem (s₂ .overflowSlots).mem ∧
    OvfStoreReady h w s_f ∧
    readRootCount (canonicalTreeLayout h w 0).fe (s_f .core).mem 1 = P.tableCap 1 ∧
    s_f .overflowCnt = s₂ .overflowCnt ∧ s_f .overflowSlots = s₂ .overflowSlots ∧
    (Store.spec physSig w).clientResult s_f (popBridgeOvfIfRoom a) = ⟨0, 0, 0, 0⟩ ∧
    (Store.spec physSig w).clientState s_f (popBridgeOvfIfRoom a) = s_f

private theorem ovf_witness_full_root {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) : OvfFullWitnessOk h w := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  obtain ⟨-, hN3, s₂, cnts₂, vals₂, ovf₂, p, v, hrdy, hpool, hovf, hu, -, -, -, -⟩ :=
    ovf_witness_push h hU hV
  let u₁ : Fin (P.numNodes 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hN3⟩
  have hv := canonical_rootForestEnvValid (base := 0) (s := ovfMem (s₂ .core)) h hU hV
    ((Nat.zero_add _).le.trans hrdy.core_fr)
  have htc_pow : P.tableCap 1 < 2 ^ fe.ptrBits := ovf_le_tc_lt_pow hv le_rfl
  obtain ⟨r_f, m_f, -, -, -, -, hq_f⟩ :=
    (writeRootHdr_framedTriple (v := P.tableCap 1) hv hrdy.core_wf
      (Nat.mul_lt_mul_of_pos_left u₁.isLt Nat.two_pos) htc_pow).exists_eq
  cases r_f
  obtain ⟨hwf_f, -, hcnt_f, -, hdis_f⟩ := hq_f
  obtain ⟨-, -, hpf, -⟩ :=
    hdr_write_frame (V := V) (fe := fe) rfl fun o wd hl => hdis_f o wd (.inr hl)
  let s_f : AddressSpaceStore PhysPort := ovfSetCore s₂ ⟨w, (s₂ .core).frontier, m_f.mem⟩
  have hrep := (ovf_pool_iff h hU hV cnts₂ vals₂ (s₂ .core).mem).mpr hpool
  have hpool_f : OvfPoolAt h w cnts₂ vals₂ (s_f .core).mem :=
    ovf_pool_congr (rfl : (s_f .core).mem = m_f.mem)
      ((ovf_pool_iff h hU hV cnts₂ vals₂ m_f.mem).mp (hpf cnts₂ vals₂ hrep))
  have hrdy_f : OvfStoreReady h w s_f :=
    ⟨hU, hV, rfl, hrdy.core_fr, ⟨hrdy.core_wf.frontier_fits, hwf_f.mem_fits⟩,
      hrdy.cnt_width, hrdy.cnt_fr, hrdy.cnt_wf, hrdy.slots_width, hrdy.slots_fr, hrdy.slots_wf⟩
  have hrc_f : readRootCount fe (s_f .core).mem u₁.val = P.tableCap 1 := hcnt_f
  exact ⟨hN3, s₂, s_f, cnts₂, vals₂, ovf₂,
    Nat.zero_lt_one.trans_eq (congrArg List.length hu).symm, hovf, hrdy_f, hrc_f, rfl, rfl,
    ovf_witness_nopop (s := s_f) h hrdy_f hpool_f hovf u₁
      (fun hp => Nat.ne_of_lt hp.2 hrc_f)⟩

private abbrev OvfPopWitnessOk (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop :=
  let P := canonicalSchedule h
  let a : OvfPopArgs := ⟨⟨(canonicalTreeLayout h w 0).fe, P.delta 1⟩, 1⟩
  P.idBits 1 + Nat.clog 2 (P.quotUniv 1) < w ∧ 3 ≤ P.numNodes 1 ∧
  (poolOnlyFp h).bits .hdr = ∅ ∧ (poolOnlyFp h).bits .tabs = ∅ ∧
  (poolOnlyFp h).bits .altSeeds = ∅ ∧ (poolOnlyFp h).bits .bridgeSeed = ∅ ∧
  ∃ (s₂ s₃ : AddressSpaceStore PhysPort) (cnts' : ℕ → ℕ) (vals' : ℕ → ℕ → ℕ) (ovf₂ : OvfList P),
    cnts' 0 = 1 ∧
    OverflowRep P w cnts' vals' ovf₂ (s₂ .overflowCnt).mem (s₂ .overflowSlots).mem ∧
    (Store.spec physSig w).clientResult s₂ (popBridgeOvfIfRoom a) =
      ⟨1, 1, P.quotOne - 1, P.valBound - 1⟩ ∧
    (Store.spec physSig w).clientState s₂ (popBridgeOvfIfRoom a) = s₃ ∧
    (Store.spec physSig w).clientResult s₃ (popBridgeOvfIfRoom a) = ⟨0, 0, 0, 0⟩ ∧
    (Store.spec physSig w).clientState s₃ (popBridgeOvfIfRoom a) = s₃

private theorem ovf_witness_pop_run {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) : OvfPopWitnessOk h w := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  obtain ⟨hst_lt, hN3, s₂, cnts₂, vals₂, ovf₂, p, v, hrdy₂, hpool₂, hovf₂,
    hovf₂_u, hxL, hxR, hv_eq, hrc₂⟩ := ovf_witness_push h hU hV
  let u₁ : Fin (P.numNodes 1) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) hN3⟩
  have hne0 (u : Fin (P.numNodes 1)) : P.numNodes 1 + u.val ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (P.numNodes_pos 1) (Nat.le_add_right _ _))
  have hovf_c := hovf₂.congr_pool (cnts' := Function.update cnts₂ 0 1)
    (vals' := Function.update vals₂ 0 (fun _ => 1))
    (fun u => Function.update_of_ne (hne0 u) 1 cnts₂)
    (fun u i _ => congrFun (Function.update_of_ne (hne0 u) (fun _ => 1) vals₂) i)
  have hc₂ : 0 < (ovf₂ u₁).length :=
    Nat.zero_lt_one.trans_eq (congrArg List.length hovf₂_u).symm
  obtain ⟨-, htr₃⟩ := popBridgeOvfIfRoom_storeTriple (s := s₂) h hrdy₂ hpool₂ hovf₂ u₁
  let s₃ := (Store.spec physSig w).clientState s₂ (popBridgeOvfIfRoom ⟨⟨fe, P.delta 1⟩, 1⟩)
  obtain ⟨-, -, -, hq₃⟩ := Store.storeTriple_iff.mp htr₃
  have hpop : 0 < (ovf₂ u₁).length ∧
      readRootCount (canonicalTreeLayout h w 0).fe (s₂ .core).mem u₁.val <
        (canonicalSchedule h).tableCap 1 := ⟨hc₂, hrc₂⟩
  rw [dite_eq_left hpop] at hq₃
  obtain ⟨hout₃, hfrm₃, hpool₃, hovf₃⟩ := hq₃
  have hovf₂_u' : ovf₂ u₁ = [(p, v)] := hovf₂_u
  have hlast : (ovf₂ u₁).getLast (List.ne_nil_of_length_pos hpop.1) = (p, v) := by
    simp only [hovf₂_u', List.getLast_singleton]
  rw [hlast] at hout₃
  dsimp only at hout₃
  rw [hxL, hxR, hv_eq] at hout₃
  have hovf₃_u : Function.update ovf₂ u₁ (ovf₂ u₁).dropLast u₁ = [] := by
    rw [Function.update_self, hovf₂_u', List.dropLast_singleton]
  obtain ⟨hr₄, hs₄⟩ := ovf_witness_nopop (s := s₃) h hfrm₃.ready hpool₃ hovf₃ u₁
    (fun hp => Nat.not_lt_zero _ (hp.1.trans_eq (congrArg List.length hovf₃_u)))
  exact ⟨hst_lt, hN3, rfl, rfl, rfl, rfl, s₂, s₃,
    Function.update cnts₂ 0 1, Function.update vals₂ 0 (fun _ => 1), ovf₂,
    Function.update_self 0 1 cnts₂, hovf_c, hout₃, rfl, hr₄, hs₄⟩

end Specs

private abbrev OvfBlindOf {k l : ℕ} {δ α : Type} (p : δ → Store.Prog physSig α)
    (inp : δ ↪ (Fin k → ℕ)) (out : α ↪ (Fin l → ℕ))
    (sf : ℕ → δ → AddressSpaceStore PhysPort → Prop) : Prop :=
  ∃ (ns C : ℕ)
    (emit : ∀ {r : ℕ}, (Fin k → Fin r) → (Fin (l + ns + 1) → Fin r) →
      Cslib.WordRAM.AddressSpace.Code physSig .exact r),
    Store.Realizes.Spec physSig .exact p inp out sf (fun _ _ => 0) ns C emit ∧
    ¬(emit (r := k + (l + ns + 1)) (Fin.castAdd (l + ns + 1))
      (fun j => ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)).ReadsWidth

/-- Closed boundary witnesses exercising `initBridgeOvf`, `pushBridgeOvf`, `OverflowRep.congr_pool`,
and all three `popBridgeOvfIfRoom` branches (nonempty full-root no-pop, active pop, and empty-stack
no-pop) at `U = 2 ^ w, V = 2` (`4 ≤ depth`) and at `U = 2 ^ w - 1` (`depth = 2`, `¬Fits w (U + n)`)
for `V ∈ {1, 2 ^ w - 1, 2 ^ w}`, together with `¬ReadsWidth` on all three `Store.Realizes`
certificates. -/
private example :
    let s := thresholdLogN 1 2
    let L₂ := 2 ^ (10 * s)
    let w₂ := 2 * L₂ + 1
    let U₂ := 2 ^ w₂ - 1
    let n₂ := 2 ^ L₂
    let R₂ := 2 ^ (L₂ - s)
    ¬Fits w₂ (U₂ + n₂) ∧
    (∃ (L₁ : ℕ) (h : ValidRegime (2 ^ (2 * L₁)) 2 (2 ^ L₁) (2 ^ L₁) 1 1 1 1),
      4 ≤ (canonicalSchedule h).depth ∧
        OvfPopWitnessOk h (2 * L₁) ∧ OvfFullWitnessOk h (2 * L₁)) ∧
    (∃ h : ValidRegime U₂ 1 n₂ R₂ 1 1 2 1,
      (canonicalSchedule h).depth = 2 ∧ OvfPopWitnessOk h w₂ ∧ OvfFullWitnessOk h w₂) ∧
    (∃ h : ValidRegime U₂ (2 ^ w₂ - 1) n₂ R₂ 1 1 2 1,
      OvfPopWitnessOk h w₂ ∧ OvfFullWitnessOk h w₂) ∧
    (∃ h : ValidRegime U₂ (2 ^ w₂) n₂ R₂ 1 1 2 1,
      OvfPopWitnessOk h w₂ ∧ OvfFullWitnessOk h w₂) ∧
    OvfBlindOf initBridgeOvf encode encode InitBridgeOvfPre ∧
    OvfBlindOf pushBridgeOvf encode encode PushBridgeOvfPre ∧
    OvfBlindOf popBridgeOvfIfRoom encode encode PopBridgeOvfPre := by
  intro s L₂ w₂ U₂ n₂ R₂
  have hblind {k l : ℕ} {δ α : Type} {p : δ → Store.Prog physSig α}
      {inp : δ ↪ (Fin k → ℕ)} {out : α ↪ (Fin l → ℕ)}
      {sf : ℕ → δ → AddressSpaceStore PhysPort → Prop}
      (hr : Store.Realizes physSig .exact p inp out sf (fun _ _ => 0)) :
      OvfBlindOf p inp out sf := by
    obtain ⟨ns, C, emit, hsp⟩ := hr
    exact ⟨ns, C, emit, hsp,
      (hsp (Fin.castAdd (l + ns + 1)) (fun j => ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)
        (fun i j he => Fin.ext (Nat.add_left_cancel
          (show k + i.val = k + j.val from congrArg Fin.val he)))
        (fun i j he => absurd (congrArg Fin.val he)
          (Nat.ne_of_lt ((show i.val < k from i.isLt).trans_le (Nat.le_add_right k j.val))))).1⟩
  obtain ⟨L₁, h0, hL₁, hd4⟩ := Ops.exists_validRegime_four_le_depth
  have h2_w₁ : 2 ≤ 2 ^ (2 * L₁) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ 2 * L₁))
  have h2_w₂ : 2 ≤ 2 ^ w₂ :=
    (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ 2 * L₂ + 1 by omega))
  obtain ⟨h1, hd2, hU1, hnf⟩ := Ops.exists_validRegime_depth_two_overflow (V := 1) le_rfl
  obtain ⟨hm, -, hUm, -⟩ :=
    Ops.exists_validRegime_depth_two_overflow (V := 2 ^ w₂ - 1) (by omega)
  obtain ⟨hw, -, hUw, -⟩ :=
    Ops.exists_validRegime_depth_two_overflow (V := 2 ^ w₂) (Nat.two_pow_pos w₂)
  exact ⟨hnf,
    ⟨L₁, h0, hd4, ovf_witness_pop_run h0 le_rfl h2_w₁, ovf_witness_full_root h0 le_rfl h2_w₁⟩,
    ⟨h1, hd2, ovf_witness_pop_run h1 hU1.le (by omega), ovf_witness_full_root h1 hU1.le (by omega)⟩,
    ⟨hm, ovf_witness_pop_run hm hUm.le (Nat.sub_le _ 1),
      ovf_witness_full_root hm hUm.le (Nat.sub_le _ 1)⟩,
    ⟨hw, ovf_witness_pop_run hw hUw.le le_rfl, ovf_witness_full_root hw hUw.le le_rfl⟩,
    hblind realizes_initBridgeOvf, hblind realizes_pushBridgeOvf,
    hblind realizes_popBridgeOvfIfRoom⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
