/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.SLHDSA.Hypertree.Verify
import CslibFrontier.Crypto.Primitives.SLHDSA.MessageCalls

-- This test module exports no public declarations.
set_option linter.privateModule false

/-!
# Checked clients for FIPS 205 XMSS root recovery and hypertree verification

These ordinary-import clients check:
- exact Section 7.1 Figure 13 signature byte sizes `(h + d * len) * n` across all six standardized
  FIPS 205 parameter sets and exact concrete byte ordering (layer `0` WOTS+ blocks at byte `0`,
  layer `0` authentication nodes at `len * n`, layer `1` WOTS+ blocks at `(len + h') * n`, and
  top-layer `d - 1` final authentication byte at `(h + d * len) * n - 1`);
- maximal `(h - h')`-bit tree-index slicing (including the 64-bit boundary of `SLH-DSA-256f`) and
  top-layer tree address `0` across all six parameter sets;
- XMSS abstract Algorithm 9 tree-root recovery at leaf `5 = 0b101` in height `h' = 3`;
- Algorithm 13's one-layer recurrence boundary (layer `0`) and successor layers (`1` and `2`),
  checking quotient/remainder index slicing, address order, and `XMSS.xmssPkFromSig` threading;
- a non-vacuous witness satisfying `htVerify_eq_true_of_validPath` and a negative boundary
  rejecting a single-byte mutation of `PK.root`.
-/

namespace SLHDSAHypertreeVerifyTests

open Cslib.Crypto Cslib.Crypto.SLHDSA Cslib.Crypto.SLHDSA.Hypertree

/-! ### All six standardized FIPS 205 parameter sets -/

/-- Exact Section 7.1 Figure 13 hypertree signature byte lengths `(h + d * len) * n` across all
six standardized parameter sets (Table 2). -/
example :
    (ParameterShape.totalHeight .bytes16 .small +
      ParameterShape.layers .bytes16 .small * WOTS.len .bytes16) *
      SecurityBytes.bytes16.count = 4928 ∧
    (ParameterShape.totalHeight .bytes16 .fast +
      ParameterShape.layers .bytes16 .fast * WOTS.len .bytes16) *
      SecurityBytes.bytes16.count = 13376 ∧
    (ParameterShape.totalHeight .bytes24 .small +
      ParameterShape.layers .bytes24 .small * WOTS.len .bytes24) *
      SecurityBytes.bytes24.count = 10080 ∧
    (ParameterShape.totalHeight .bytes24 .fast +
      ParameterShape.layers .bytes24 .fast * WOTS.len .bytes24) *
      SecurityBytes.bytes24.count = 28512 ∧
    (ParameterShape.totalHeight .bytes32 .small +
      ParameterShape.layers .bytes32 .small * WOTS.len .bytes32) *
      SecurityBytes.bytes32.count = 19200 ∧
    (ParameterShape.totalHeight .bytes32 .fast +
      ParameterShape.layers .bytes32 .fast * WOTS.len .bytes32) *
      SecurityBytes.bytes32.count = 38624 := by
  decide

/-! ### Concrete FIPS 205 Section 7.1 Figure 13 byte-order serialization check -/

/-- A tagged `SLH-DSA-128f` (`n = 16`, `len = 35`, `h' = 3`, `d = 22`) hypertree signature where
every WOTS+ block byte and authentication-node byte carries a distinct tag identifying its layer,
kind (WOTS+ vs auth), block index, and byte offset. -/
private def taggedSig128f : Signature .bytes16 .fast := fun j =>
  { wots := fun i b => ⟨(j.val * 3 + i.val + b.val) % 128, by omega⟩
    authentication := fun k b => ⟨128 + (j.val * 3 + k.val + b.val) % 128, by omega⟩ }

/-- Direct kernel evaluation (`decide`) pinning FIPS 205 Section 7.1 Figure 13 byte layout on
`SLH-DSA-128f` (`(h + d * len) * n = 13376`, `len = 35`, `h' = 3`, `n = 16`):
- offset `0`: layer `0`, WOTS+ block `0`, byte `0` (`0x00`);
- offset `1`: layer `0`, WOTS+ block `0`, byte `1` (`0x01`);
- offset `35 * 16 = 560`: layer `0`, authentication node `0`, byte `0` (`0x80`);
- offset `38 * 16 = 608`: layer `1`, WOTS+ block `0`, byte `0` (`0x03`);
- offset `(21 * 38 + 37) * 16 + 15 = 13375`: layer `21`, authentication node `2`, byte `15`
  (`0xd0`). -/
example :
    signatureBytesEquiv .bytes16 .fast taggedSig128f ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    signatureBytesEquiv .bytes16 .fast taggedSig128f ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
    signatureBytesEquiv .bytes16 .fast taggedSig128f ⟨560, by decide⟩ = ⟨128, by decide⟩ ∧
    signatureBytesEquiv .bytes16 .fast taggedSig128f ⟨608, by decide⟩ = ⟨3, by decide⟩ ∧
    signatureBytesEquiv .bytes16 .fast taggedSig128f ⟨13375, by decide⟩ = ⟨208, by decide⟩ := by
  decide

/-- Client check exercising the symbolic FIPS 205 Figure 13 byte-offset theorems
(`signatureBytesEquiv_apply_wots`, `signatureBytesEquiv_apply_authentication`,
`signatureBytesEquiv_symm_wots`, and `signatureBytesEquiv_symm_authentication`) on
`SLH-DSA-128f`. -/
example (sig : Signature .bytes16 .fast)
    (bytes : FixedBytes ((ParameterShape.totalHeight .bytes16 .fast +
      ParameterShape.layers .bytes16 .fast * WOTS.len .bytes16) * SecurityBytes.bytes16.count)) :
    signatureBytesEquiv .bytes16 .fast sig ⟨0, by decide⟩ =
      (sig ⟨0, by decide⟩).wots ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    signatureBytesEquiv .bytes16 .fast sig ⟨560, by decide⟩ =
      (sig ⟨0, by decide⟩).authentication ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    signatureBytesEquiv .bytes16 .fast sig ⟨608, by decide⟩ =
      (sig ⟨1, by decide⟩).wots ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    ((signatureBytesEquiv .bytes16 .fast).symm bytes ⟨0, by decide⟩).wots
      ⟨0, by decide⟩ ⟨0, by decide⟩ = bytes ⟨0, by decide⟩ ∧
    ((signatureBytesEquiv .bytes16 .fast).symm bytes ⟨21, by decide⟩).authentication
      ⟨2, by decide⟩ ⟨15, by decide⟩ = bytes ⟨13375, by decide⟩ :=
  ⟨signatureBytesEquiv_apply_wots sig ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨0, by decide⟩ (by decide),
    signatureBytesEquiv_apply_authentication sig ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨560, by decide⟩ (by decide),
    signatureBytesEquiv_apply_wots sig ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨608, by decide⟩ (by decide),
    signatureBytesEquiv_symm_wots bytes ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨0, by decide⟩ (by decide),
    signatureBytesEquiv_symm_authentication bytes ⟨21, by decide⟩ ⟨2, by decide⟩ ⟨15, by decide⟩
      ⟨13375, by decide⟩ (by decide)⟩

/-- The maximal `(h - h')`-bit tree index `2^(h - h') - 1` for each parameter set. -/
private def maxTreeIndex (p : SecurityBytes) (shape : ParameterShape) : TreeIndex p shape :=
  ⟨2 ^ (ParameterShape.totalHeight p shape - ParameterShape.xmssHeight p shape) - 1,
    Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩

/-- At the maximal tree index of each of the six parameter sets (including the full 64-bit index
of `SLH-DSA-256f`), layer `d - 2` still has nonzero tree index `2^h' - 1`, while the top layer
`d - 1` addresses tree `0` with maximal leaf index `2^h' - 1` and fits compressed SHA2. -/
example (p : SecurityBytes) (shape : ParameterShape) :
    layerTreeIndex (maxTreeIndex p shape) (ParameterShape.layers p shape - 2) =
      2 ^ ParameterShape.xmssHeight p shape - 1 ∧
    layerTreeAddress (maxTreeIndex p shape) (ParameterShape.layers p shape - 1) = 0 ∧
    (layerLeafIndex (maxTreeIndex p shape) ⟨0, Nat.two_pow_pos _⟩
      (ParameterShape.layers p shape - 1)).val =
      2 ^ ParameterShape.xmssHeight p shape - 1 ∧
    (layerAddress (maxTreeIndex p shape) (ParameterShape.layers p shape - 1)
      (Nat.sub_lt (ParameterShape.layers_pos p shape) (by decide))).FitsCompressed := by
  cases p <;> cases shape <;>
    refine ⟨by decide, layerTreeAddress_top _, by decide,
      layerAddress_fitsCompressed _ _ _⟩

/-! ### XMSS abstract Algorithm 9 tree-root recovery -/

private def sampleAddress : Address :=
  Address.wotsHash 3 0x0102030405060708 0 0 0

private def leafFive : XMSS.LeafIndex .bytes16 .fast := ⟨5, by decide⟩

/-- For leaf `5 = 0b101` in height `h' = 3`, climbing 2 levels along the Algorithm 10 sibling path
recovers node `(2, 1)` and climbing all 3 levels recovers the Algorithm 9 tree root. -/
example (family : HashFamily) (leaf : XMSS.LeafIndex .bytes16 .fast → NBytes .bytes16)
    (publicSeed : NBytes .bytes16) :
    XMSS.authenticationNode family leafFive
        (XMSS.siblingPath family leaf publicSeed sampleAddress leafFive)
        publicSeed sampleAddress (leaf leafFive) 2 (by decide) =
      XMSS.treeNode family leaf publicSeed sampleAddress 2 (by decide) 1 (by decide) ∧
    XMSS.authenticationNode family leafFive
        (XMSS.siblingPath family leaf publicSeed sampleAddress leafFive)
        publicSeed sampleAddress (leaf leafFive) 3 (by decide) =
      XMSS.treeRoot family leaf publicSeed sampleAddress := by
  refine ⟨?_, ?_⟩
  · exact XMSS.authenticationNode_eq_treeNode family leaf publicSeed sampleAddress leafFive 2
      (by decide)
  · rw [XMSS.treeRoot_eq]
    exact XMSS.authenticationNode_eq_treeNode family leaf publicSeed sampleAddress leafFive 3
      (by decide)

/-! ### Algorithm 13 layer-0 boundary and successor-layer evolution -/

/-- `idxTree = 43 = 0b101_011` on `SLH-DSA-128f` (`h' = 3`, `d = 22`) exercises three distinct
layers: layer 0 (`tree = 43`, `leaf = 5`), layer 1 (`leaf = 43 % 8 = 3`, `tree = 43 / 8 = 5`),
and layer 2 (`leaf = 5 % 8 = 5`, `tree = 5 / 8 = 0`). -/
private def idxTree43 : TreeIndex .bytes16 .fast := ⟨43, by decide⟩

example :
    layerTreeIndex idxTree43 0 = 43 ∧
    layerTreeIndex idxTree43 1 = 5 ∧
    layerTreeIndex idxTree43 2 = 0 ∧
    layerLeafIndex idxTree43 leafFive 0 = ⟨5, by decide⟩ ∧
    layerLeafIndex idxTree43 leafFive 1 = ⟨3, by decide⟩ ∧
    layerLeafIndex idxTree43 leafFive 2 = ⟨5, by decide⟩ ∧
    layerAddress idxTree43 0 (by decide) = Address.wotsHash 0 43 0 0 0 ∧
    layerAddress idxTree43 1 (by decide) = Address.wotsHash 1 5 0 0 0 ∧
    layerAddress idxTree43 2 (by decide) = Address.wotsHash 2 0 0 0 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact layerAddress_eq idxTree43 0 (by decide)
  · exact layerAddress_eq idxTree43 1 (by decide)
  · exact layerAddress_eq idxTree43 2 (by decide)

/-- Unrolling Algorithm 13 through layer `0` (one-layer boundary) and successor layer `1` shows
the exact `XMSS.xmssPkFromSig` call order, indices, and layer/tree addresses. -/
example (family : HashFamily) (M : WOTS.Message .bytes16)
    (sig : Signature .bytes16 .fast) (publicSeed : NBytes .bytes16) :
    layerRoot family M sig publicSeed idxTree43 leafFive 1 (by decide) =
      XMSS.xmssPkFromSig family ⟨3, by decide⟩ (sig ⟨1, by decide⟩)
        (XMSS.xmssPkFromSig family ⟨5, by decide⟩ (sig ⟨0, by decide⟩) M publicSeed
          (Address.wotsHash 0 43 0 0 0))
        publicSeed (Address.wotsHash 1 5 0 0 0) := by
  rw [layerRoot_succ, layerRoot_zero, layerAddress_eq, layerAddress_eq]
  rfl

/-! ### Non-vacuous positive witness and negative root-mismatch boundary -/

/-- Flip byte `0` of an `n`-byte string modulo 256, producing a distinct `NBytes` value. -/
private def corruptFirstByte {p : SecurityBytes} (x : NBytes p) : NBytes p :=
  fun i => if i.val = 0 then ⟨((x i).val + 1) % 256, Nat.mod_lt _ (by decide)⟩ else x i

/-- Recursively build a consistent abstract hypertree of Algorithm 9 leaves for a given WOTS+
signature and message along path `(idxTree, idxLeaf)`, witnessing non-vacuity of
`htVerify_eq_true_of_validPath`. -/
private def consistentLayerLeaves (family : HashFamily) {p : SecurityBytes}
    {shape : ParameterShape} (M : WOTS.Message p) (wotsSig : WOTS.Signature p)
    (publicSeed : NBytes p) (idxTree : TreeIndex p shape) :
    (layer : ℕ) → layer < ParameterShape.layers p shape →
      TreeAddress → XMSS.LeafIndex p shape → NBytes p
  | 0, _, t, i =>
      WOTS.wotsPkFromSig family wotsSig M publicSeed
        (((Address.wotsHash 0 t 0 0 0).setTypeAndClear .wotsHash).setKeyPairAddress
          (i.castLE (ParameterShape.two_pow_xmssHeight_le p shape)))
  | layer + 1, hlayer, t, i =>
      let prevRoot := XMSS.treeRoot family
        (consistentLayerLeaves family M wotsSig publicSeed idxTree layer
          (Nat.lt_of_succ_lt hlayer) (layerTreeAddress idxTree layer))
        publicSeed (layerAddress idxTree layer (Nat.lt_of_succ_lt hlayer))
      WOTS.wotsPkFromSig family wotsSig prevRoot publicSeed
        (((Address.wotsHash
          ⟨layer + 1, (hlayer.trans (ParameterShape.layers_lt_256 p shape)).trans (by decide)⟩
          t 0 0 0).setTypeAndClear .wotsHash).setKeyPairAddress
          (i.castLE (ParameterShape.two_pow_xmssHeight_le p shape)))

/-- Positive witness (via `htVerify_eq_true_of_validPath`) and negative boundary: a consistent
abstract hypertree signature is accepted against `htTreeRoot`, while corrupting byte `0` of the
root is rejected. -/
example (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (M : WOTS.Message p) (wotsSig : WOTS.Signature p) (publicSeed : NBytes p)
    (idxTree : TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape) :
    let leaves : Fin (ParameterShape.layers p shape) → TreeAddress →
        XMSS.LeafIndex p shape → NBytes p :=
      fun j => consistentLayerLeaves family M wotsSig publicSeed idxTree j.val j.isLt
    let sig : Signature p shape := fun j =>
      { wots := wotsSig
        authentication := XMSS.siblingPath family
          (leaves j (layerTreeAddress idxTree j.val))
          publicSeed (layerAddress idxTree j.val j.isLt)
          (layerLeafIndex idxTree idxLeaf j.val) }
    htVerify family M sig publicSeed idxTree idxLeaf
        (htTreeRoot family leaves publicSeed) = true ∧
    htVerify family M sig publicSeed idxTree idxLeaf
        (corruptFirstByte (htTreeRoot family leaves publicSeed)) = false := by
  intro leaves sig
  have hacc :
      htVerify family M sig publicSeed idxTree idxLeaf
        (htTreeRoot family leaves publicSeed) = true := by
    apply htVerify_eq_true_of_validPath family leaves M sig publicSeed idxTree idxLeaf
    · simp only [leaves, sig, consistentLayerLeaves, layerAddress_eq]
      rfl
    · rfl
    · intro j hj
      simp only [leaves, sig, consistentLayerLeaves, layerAddress_eq]
    · intro j hj
      rfl
  refine ⟨hacc, ?_⟩
  rw [Bool.eq_false_iff]
  intro hbad
  have heq : htTreeRoot family leaves publicSeed =
      corruptFirstByte (htTreeRoot family leaves publicSeed) :=
    ((htVerify_eq_true_iff ..).mp hacc).symm.trans ((htVerify_eq_true_iff ..).mp hbad)
  have h0 := congrArg (fun f : NBytes p => (f ⟨0, p.count_pos⟩).val) heq
  simp only [corruptFirstByte, ↓reduceIte] at h0
  have hlt := (htTreeRoot family leaves publicSeed ⟨0, p.count_pos⟩).isLt
  omega

/-! ### Ordinary-import specification equations, prefix consistency, and tree unfolding -/

/-- Ordinary-import client exercising `prf_shake`, `prf_sha2`, `tL_shake`, and `tL_sha2_*`
without `meta import`. -/
theorem hashCalls_spec_equations_client (pkSeed16 sk16 : NBytes .bytes16)
    (pkSeed24 : NBytes .bytes24) (pkSeed32 : NBytes .bytes32) (adrs : Address)
    (m16 : TwoNBytes .bytes16) (m24 : TwoNBytes .bytes24) (m32 : TwoNBytes .bytes32) :
    (f .shake pkSeed16 adrs sk16).toList =
        Keccak.shake256 (shakeInput pkSeed16 adrs sk16) 16 ∧
      f .sha2 pkSeed16 adrs sk16 =
        Fin.take 16 (by decide) (SHA2.sha256 (sha256Input pkSeed16 adrs sk16)) ∧
      (h .shake pkSeed16 adrs m16).toList =
        Keccak.shake256 (shakeInput pkSeed16 adrs m16) 16 ∧
      h .sha2 pkSeed16 adrs m16 =
        Fin.take 16 (by decide) (SHA2.sha256 (sha256Input pkSeed16 adrs m16)) ∧
      h .sha2 pkSeed24 adrs m24 =
        Fin.take 24 (by decide) (SHA2.sha512 (sha512Input pkSeed24 adrs m24)) ∧
      h .sha2 pkSeed32 adrs m32 =
        Fin.take 32 (by decide) (SHA2.sha512 (sha512Input pkSeed32 adrs m32)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f, prf_shake, FixedBytes.toList_ofListExact]; rfl
  · rw [f, prf_sha2]; rfl
  · rw [h, tL_shake, FixedBytes.toList_ofListExact]; rfl
  · rw [h, tL_sha2_bytes16]
  · rw [h, tL_sha2_bytes24]
  · rw [h, tL_sha2_bytes32]

/-- Ordinary-import client exercising `prfMessage_*`, `hMessage_*`, `hMessage_small_eq_take_fast`,
and `MGF1.mgf1SHA{256,512}Bytes_eq_toList` without `meta import`. -/
theorem messageCalls_spec_equations_client (sk16 r16 pk16 root16 : NBytes .bytes16)
    (sk24 r24 pk24 root24 : NBytes .bytes24) (sk32 r32 pk32 root32 : NBytes .bytes32)
    (msg : List Byte) :
    (prfMessage .shake sk16 r16 msg).toList =
        Keccak.shake256 (shakePRFMessageInput sk16 r16 msg) 16 ∧
      prfMessage .sha2 sk16 r16 msg =
        Fin.take 16 (by decide) (HMAC.hmacSHA256 sk16.toList (prfMessageText r16 msg)) ∧
      prfMessage .sha2 sk24 r24 msg =
        Fin.take 24 (by decide) (HMAC.hmacSHA512 sk24.toList (prfMessageText r24 msg)) ∧
      prfMessage .sha2 sk32 r32 msg =
        Fin.take 32 (by decide) (HMAC.hmacSHA512 sk32.toList (prfMessageText r32 msg)) ∧
      (hMessage .shake .small r16 pk16 root16 msg).toList =
        Keccak.shake256 (hMessageDigestInput r16 pk16 root16 msg) 30 ∧
      (hMessage .sha2 .small r16 pk16 root16 msg).toList =
        MGF1.mgf1SHA256Bytes
          (hMessageMGFSeed r16 pk16 (SHA2.sha256 (hMessageDigestInput r16 pk16 root16 msg))) 30 ∧
      (hMessage .sha2 .small r24 pk24 root24 msg).toList =
        MGF1.mgf1SHA512Bytes
          (hMessageMGFSeed r24 pk24 (SHA2.sha512 (hMessageDigestInput r24 pk24 root24 msg))) 39 ∧
      (hMessage .sha2 .small r32 pk32 root32 msg).toList =
        MGF1.mgf1SHA512Bytes
          (hMessageMGFSeed r32 pk32 (SHA2.sha512 (hMessageDigestInput r32 pk32 root32 msg))) 47 ∧
      hMessage .sha2 .small r16 pk16 root16 msg =
        Fin.take 30 (ParameterShape.digestBytes_small_le_fast .bytes16)
          (hMessage .sha2 .fast r16 pk16 root16 msg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prfMessage_shake, FixedBytes.toList_ofListExact]; rfl
  · exact prfMessage_sha2_bytes16 sk16 r16 msg
  · exact prfMessage_sha2_bytes24 sk24 r24 msg
  · exact prfMessage_sha2_bytes32 sk32 r32 msg
  · rw [hMessage_shake, FixedBytes.toList_ofListExact]; rfl
  · rw [hMessage_sha2_bytes16, ← MGF1.mgf1SHA256Bytes_eq_toList]; rfl
  · rw [hMessage_sha2_bytes24, ← MGF1.mgf1SHA512Bytes_eq_toList]; rfl
  · rw [hMessage_sha2_bytes32, ← MGF1.mgf1SHA512Bytes_eq_toList]; rfl
  · exact hMessage_small_eq_take_fast .sha2 r16 pk16 root16 msg

/-- Ordinary-import client exercising `WOTS.publicKeyInput_eq_blocksEquiv_symm`,
`XMSS.treeNode_zero`, `XMSS.treeNode_succ`, `XMSS.siblingPath_apply`, `htRoot_eq`, and
`htTreeRoot_eq`. -/
theorem tree_and_hypertree_equations_client (family : HashFamily)
    (wotsSig : WOTS.Signature .bytes16) (M : WOTS.Message .bytes16)
    (leaf : XMSS.LeafIndex .bytes16 .fast → NBytes .bytes16)
    (leaves : Fin (ParameterShape.layers .bytes16 .fast) → TreeAddress →
      XMSS.LeafIndex .bytes16 .fast → NBytes .bytes16)
    (sig : Signature .bytes16 .fast) (publicSeed : NBytes .bytes16) :
    Cslib.BitString.block (WOTS.publicKeyInput family wotsSig M publicSeed sampleAddress) =
        WOTS.chainEndNodes family wotsSig M publicSeed sampleAddress ∧
      XMSS.siblingPath family leaf publicSeed sampleAddress leafFive ⟨0, by decide⟩ =
        leaf ⟨4, by decide⟩ ∧
      XMSS.siblingPath family leaf publicSeed sampleAddress leafFive ⟨1, by decide⟩ =
        h family publicSeed (Address.tree 3 0x0102030405060708 1 3)
          (FixedBytes.pairBlocks (leaf ⟨6, by decide⟩) (leaf ⟨7, by decide⟩)) ∧
      (htVerify family M sig publicSeed idxTree43 leafFive
          (htTreeRoot family leaves publicSeed) = true ↔
        layerRoot family M sig publicSeed idxTree43 leafFive 21 (by decide) =
          XMSS.treeRoot family (leaves ⟨21, by decide⟩ 0) publicSeed
            (Address.wotsHash 21 0 0 0 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [WOTS.publicKeyInput_eq_blocksEquiv_symm, Cslib.BitString.block_blocksEquiv_symm]
  · rw [XMSS.siblingPath_apply]
    change XMSS.treeNode family leaf publicSeed sampleAddress 0 (by decide) 4 (by decide) = _
    exact XMSS.treeNode_zero family leaf publicSeed sampleAddress (by decide) 4 (by decide)
  · rw [XMSS.siblingPath_apply]
    change XMSS.treeNode family leaf publicSeed sampleAddress 1 (by decide) 3 (by decide) = _
    rw [XMSS.treeNode_succ]
    simp only [XMSS.treeNode_zero]
    rfl
  · simp only [htVerify_eq_true_iff, htRoot_eq, htTreeRoot_eq]
    rfl

end SLHDSAHypertreeVerifyTests
