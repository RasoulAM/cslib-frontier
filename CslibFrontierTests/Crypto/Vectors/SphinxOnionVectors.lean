/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Algebraic
import CslibFrontier.Crypto.Protocols.Voting.SphinxOnion

/-!
# Kernel-verified Algebraic Sphinx Onion Routing Test Harness (`HMAC-SHA-256`)

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, default
`maxHeartbeats`) test-harness suite instantiating the algebraic Sphinx onion routing definitions in
`CslibFrontier.Crypto.Protocols.Voting.SphinxOnion` (`SphinxSlot`, `SphinxHeader`, `SphinxPacket`,
`SphinxRoute`, `SphinxHopKey`, `prependZeroPrefix`, `hasZeroPrefix`, `shiftRight`, `shiftLeftPad`,
`peelRouting`, `sphinxWrapHop`, `sphinxPeelHop`, `extractHopSlot`, `verifyHopMac`, `sphinxFiller`,
`wrapOnion`, `peelRoute`, `peelRouteSlots`, `peelRouteVerifyMacs`, `peelRouteVerified`,
`idealSphinxHopDist`, `onionUnlinkabilityGame`) with:

* **Real FIPS 198-1 `Cslib.Crypto.HMAC.hmacSHA256`** (`sphinxHmacMacFn` authenticating the
  harness-local 4-byte big-endian encoding of `α` concatenated with all `L` routing slots
  `(node ‖ nextMac)`),
* **Toy prime-order blinding group `ZMod 65537`** (`q = 2^16 + 1`, Fermat prime `F₄`) with
  invertible per-hop blinding scalars `b₀ = 3`, `b₁ = 5`, `b₂ = 17` in `(ZMod 65537)ˣ`,
* **Bitwise-XOR stream blinding (`XorBytes n`)** backed by `Cslib.Crypto.xorFixedBytes` for 4-byte
  mix-node routing slots and 32-byte embedded next-hop MAC tags, and
* **Non-additive 4-round Feistel payload permutations (`Cslib.Crypto.LubyRackoff.feistel4`)** over
  20-byte payloads (`4`-byte `0^4` exit integrity prefix via `prependZeroPrefix` concatenated with
  the 16-byte message `"Sphinx-Vote-2026"`).

## Model scope and harness conventions

This file is a **synthetic kernel-verified test-harness suite for `SphinxOnion`'s algebraic model**,
not a wire-format or cryptographic security conformance suite for [DanezisGoldberg2009].
Every intermediate blinded group element `α_i`, masked routing vector, 32-byte `HMAC-SHA-256`
header tag, 20-byte Feistel-encrypted payload, and recomputed tampered MAC tag below was
independently cross-checked byte-for-byte against Python `hmac` / `hashlib.sha256` against the
following explicit harness conventions (which depart from [DanezisGoldberg2009]):

1. **Toy 17-bit additive group `ZMod 65537`:** discrete logarithms in `(ZMod 65537, +)` are
   trivial; this group is used strictly for deterministic algebraic blinding verification rather
   than a cryptographic elliptic-curve group.
2. **Hardcoded synthetic hop keys (`mkRamp`, `mkKeyBytes`, fixed Feistel round seeds):** hop
   blinding factors, routing stream masks, padding slots, HMAC keys, and payload-PRP round keys
   are hardcoded constants rather than derived via Diffie-Hellman `s = α^x` and a PRF / hash
   function.
3. **Direct `α`-in-MAC framing (`serializeHeader`):** `sphinxHmacMacFn` hashes `α ‖ slots`
   directly with `HMAC-SHA-256` under fixed `key.macKey`, rather than computing
   `γ = μ(h_μ(s), β)` where `s = α^x` implicitly binds `α`. Consequently, flipping `α₀` is detected
   here because `serializeHeader` commits to `α`, not via Diffie-Hellman key re-derivation.
4. **Lightweight 4-round Feistel payload PRP:** `mkFeistelPayloadPerm` instantiates
   `Cslib.Crypto.LubyRackoff.feistel4` over `XorBytes 10 × XorBytes 10` using a deterministic
   nonlinear byte-mixing round function rather than Lioness over a wide-block stream cipher and
   cryptographic hash; it is non-additive and avalanches payload bit flips into the `0^4` exit
   integrity prefix (`hasZeroPrefix`).
5. **Non-aborting and aborting peeling APIs:** both the diagnostic non-aborting helpers
   (`peelRoute`, `peelRouteSlots`, `peelRouteVerifyMacs`) and the aborting verified exit-checked
   peeler (`peelRouteVerified`) are exercised below.

## Coverage

1. **`shiftRight` / `shiftLeftPad` slot-shift invariants** on `L = 3` and `L = 4` headers.
2. **Non-additive 4-round Feistel payload PRP check** confirming `hopKey0.payloadPerm` is strictly
   non-linear under bitwise XOR and round-trips `prependZeroPrefix` payloads.
3. **3-hop (`k = L = 3`) `wrapOnion`, `sphinxPeelHop`, `verifyHopMac`, `peelRoute`,
   `peelRouteSlots`, `peelRouteVerifyMacs`, and `peelRouteVerified`** with real `HMAC-SHA-256` and
   4-round Feistel payload encryption.
4. **Short-route (`k < L`: `k = 1` and `k = 2` with `L = 3`) trailing-slot masking vectors:**
   verifies that zero-initialized inner padding is masked by all `k` hops' `routeMask` layers
   (leaving nonzero outer trailing slots `[k, 3)`) while maintaining full `HMAC-SHA-256` chain and
   `peelRouteVerified` acceptance.
5. **Adversarial tamper and wrong-key rejection suite:**
   * 1-bit flip in hop-0 MAC tag (`[false, true, true]`, `peelRouteVerified = none`),
   * 1-bit flip in group element `α₀` (`[false, false, false]`, `peelRouteVerified = none`),
   * 1-bit flip in encrypted routing slot 1 `node` (`[false, false, true]`) and `nextMac`
     (`[false, false, false]`, with `peelRouteVerified = none` in both cases),
   * Wrong hop key (`hopKey1` and 1-bit-flipped `macKey₀` at hop 0),
   * 1-bit flip in byte 19 of `expectedPkt0.payload` (passes all three header HMACs
     `[true, true, true]`, avalanches through the three 4-round Feistel PRPs to destroy the `0^4`
     exit prefix, and is rejected with `hasZeroPrefix = false` and `peelRouteVerified = none`).
6. **Distinct-`groupElem` unlinkability and replay separation witnesses** over `ZMod 5` exercising
   `idealSphinx_onionUnlinkability_advantage_zero` on honest wrapped packets and
   `idealSphinx_replay_advantage_pos` on a duplicate replay batch.
-/

-- This test module verifies the exported SphinxOnion & HMAC APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.SphinxOnionVectors

open Cslib.Crypto Cslib.Crypto.Protocols.Voting.SphinxOnion

/-! ### 1. Bitwise-XOR `AddCommGroup`, 4-round Feistel payload PRP, and `HMAC-SHA-256` MAC -/

/-- Fixed-length byte string equipped with componentwise bitwise XOR as its `AddCommGroup`
operation, modeling Sphinx's header routing-vector stream masking (`a ⊕ b`). -/
@[ext]
private structure XorBytes (n : ℕ) where
  bytes : FixedBytes n
deriving DecidableEq

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def mkXorBytes {n : ℕ} (xs : List Byte) : XorBytes n :=
  ⟨ofBytes xs⟩

private def mkKeyBytes (start : ℕ) : List Byte :=
  List.ofFn fun i : Fin 32 => Fin.ofNat 256 (start + i.val)

private def mkRamp {n : ℕ} (start : ℕ) : XorBytes n :=
  ⟨fun i => Fin.ofNat 256 (start + i.val)⟩

private def flipBit0 (b : Byte) : Byte :=
  ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩

private def flipXorByte0 {n : ℕ} (x : XorBytes n) : XorBytes n :=
  ⟨fun i => if i.val = 0 then flipBit0 (x.bytes i) else x.bytes i⟩

private instance {n : ℕ} : Zero (XorBytes n) :=
  ⟨⟨fun _ => 0⟩⟩

private instance {n : ℕ} : Add (XorBytes n) :=
  ⟨fun a b => ⟨xorFixedBytes a.bytes b.bytes⟩⟩

private instance {n : ℕ} : Neg (XorBytes n) :=
  ⟨fun a => a⟩

private instance {n : ℕ} : Sub (XorBytes n) :=
  ⟨fun a b => ⟨xorFixedBytes a.bytes b.bytes⟩⟩

private instance {n : ℕ} : AddCommGroup (XorBytes n) where
  add_assoc a b c := XorBytes.ext (xorFixedBytes_assoc a.bytes b.bytes c.bytes)
  zero_add a := XorBytes.ext (xorFixedBytes_zero_left a.bytes)
  add_zero a := XorBytes.ext (xorFixedBytes_zero_right a.bytes)
  add_comm a b := XorBytes.ext (xorFixedBytes_comm a.bytes b.bytes)
  neg_add_cancel a := XorBytes.ext (xorFixedBytes_self a.bytes)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

private abbrev SphinxQ : ℕ := 65537
private abbrev SphinxNode := XorBytes 4
private abbrev SphinxTag := XorBytes 32
private abbrev SphinxPayload := FixedBytes (4 + 16)
private abbrev SphinxSlotT := SphinxSlot SphinxNode SphinxTag

private def mkSlot (nodeStart macStart : ℕ) : SphinxSlotT :=
  ⟨mkRamp nodeStart, mkRamp macStart⟩

private def mkLiteralSlot (nodeBytes macBytes : List Byte) : SphinxSlotT :=
  ⟨mkXorBytes nodeBytes, mkXorBytes macBytes⟩

private def sboxByte (k : ℕ) (b : Byte) : ℕ :=
  (b.val * b.val + (2 * k + 3) * b.val + (k * 17 + 11)) % 256

private def feistelRoundMix (key : ℕ) (x : XorBytes 10) : XorBytes 10 :=
  let acc : ℕ :=
    (List.finRange 10).foldl
      (fun a j => (a * 131 + sboxByte (key + j.val) (x.bytes j) + 1) % 256)
      (key % 256)
  ⟨fun i =>
    Fin.ofNat 256
      (sboxByte (key + 7 * i.val) (x.bytes ⟨(i.val + 3) % 10, Nat.mod_lt _ (by decide)⟩) ^^^
        ((acc + 29 * i.val) % 256))⟩

private def fixedBytes20Split (b : SphinxPayload) : XorBytes 10 × XorBytes 10 :=
  (⟨fun i => b ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩⟩,
   ⟨fun i => b ⟨10 + i.val, Nat.add_lt_add_left i.isLt 10⟩⟩)

private def fixedBytes20Join (p : XorBytes 10 × XorBytes 10) : SphinxPayload :=
  fun j =>
    if h : j.val < 10 then p.1.bytes ⟨j.val, h⟩
    else p.2.bytes ⟨j.val - 10, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩

private theorem fixedBytes20Join_split (b : SphinxPayload) :
    fixedBytes20Join (fixedBytes20Split b) = b := by
  funext j
  by_cases h : j.val < 10
  · simp only [fixedBytes20Join, fixedBytes20Split, dite_eq_left h, Fin.eta]
  · simp only [fixedBytes20Join, fixedBytes20Split, dite_eq_right h]
    congr 1
    exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))

private theorem fixedBytes20Split_join (p : XorBytes 10 × XorBytes 10) :
    fixedBytes20Split (fixedBytes20Join p) = p := by
  rcases p with ⟨l, r⟩
  refine Prod.ext (XorBytes.ext (funext fun i => ?_)) (XorBytes.ext (funext fun i => ?_))
  · simp only [fixedBytes20Split, fixedBytes20Join, dite_eq_left i.isLt, Fin.eta]
  · have hnot : ¬ (10 + i.val < 10) := Nat.not_lt.mpr (Nat.le_add_right 10 i.val)
    simp only [fixedBytes20Split, fixedBytes20Join, dite_eq_right hnot]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left 10 i.val)

private def fixedBytes20EquivPair : SphinxPayload ≃ XorBytes 10 × XorBytes 10 where
  toFun := fixedBytes20Split
  invFun := fixedBytes20Join
  left_inv := fixedBytes20Join_split
  right_inv := fixedBytes20Split_join

private def mkFeistelPayloadPerm (k1 k2 k3 k4 : ℕ) : Equiv.Perm SphinxPayload :=
  fixedBytes20EquivPair.trans
    ((LubyRackoff.feistel4 (feistelRoundMix k1) (feistelRoundMix k2)
      (feistelRoundMix k3) (feistelRoundMix k4)).trans fixedBytes20EquivPair.symm)

private def flipPayloadByte19 (p : SphinxPayload) : SphinxPayload :=
  fun i => if i.val = 19 then flipBit0 (p i) else p i

/-- Harness-local big-endian byte serialization of a Sphinx header `(α, routingInfo)` fed into
`Cslib.Crypto.HMAC.hmacSHA256`: 4-byte big-endian encoding of `α.val` followed by all `L` routing
slots `(node ‖ nextMac)`. -/
private def serializeHeader {L : ℕ} (α : ZMod SphinxQ) (r : Fin L → SphinxSlotT) : List Byte :=
  [Fin.ofNat 256 (α.val / 16777216), Fin.ofNat 256 (α.val / 65536),
   Fin.ofNat 256 (α.val / 256), Fin.ofNat 256 α.val] ++
  (List.finRange L).flatMap fun j =>
    (r j).node.bytes.toList ++ (r j).nextMac.bytes.toList

/-- Real FIPS 198-1 `HMAC-SHA-256` Sphinx header authentication function invoking
`Cslib.Crypto.HMAC.hmacSHA256` over `serializeHeader`. -/
private def sphinxHmacMacFn {L : ℕ} (macKey : List Byte) (α : ZMod SphinxQ)
    (r : Fin L → SphinxSlotT) : SphinxTag :=
  ⟨HMAC.hmacSHA256 macKey (serializeHeader α r)⟩

private theorem fixedBytes_eq_of_toList {n : ℕ} {a b : FixedBytes n}
    (h : a.toList = b.toList) : a = b := by
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) h
  simpa only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] using hi

private theorem xorBytes_eq_of_toList {n : ℕ} {a b : XorBytes n}
    (h : a.bytes.toList = b.bytes.toList) : a = b :=
  XorBytes.ext (fixedBytes_eq_of_toList h)

private theorem toList_ofBytes {n : ℕ} (xs : List Byte) (hlen : xs.length = n) :
    (ofBytes (n := n) xs).toList = xs := by
  refine List.ext_getElem (by simp only [FixedBytes.length_toList, hlen]) fun i hi _ => ?_
  have hix : i < xs.length := by simpa only [FixedBytes.length_toList, hlen] using hi
  simp only [FixedBytes.toList, List.getElem_ofFn, ofBytes, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hix, Option.getD_some]

private theorem hmacSHA256_eq_ofBytes (key text expected : List Byte)
    (h : HMAC.hmacSHA256Bytes key text = expected) :
    HMAC.hmacSHA256 key text = ofBytes expected := by
  have hlen : expected.length = 32 := by
    rw [← h, HMAC.length_hmacSHA256Bytes]
  exact fixedBytes_eq_of_toList
    ((HMAC.hmacSHA256Bytes_eq_toList key text).symm.trans
      (h.trans (toList_ofBytes expected hlen).symm))

private theorem sphinxHmacMacFn_eq {L : ℕ} (macKey : List Byte) (α : ZMod SphinxQ)
    (r : Fin L → SphinxSlotT) (expected : List Byte)
    (h : HMAC.hmacSHA256Bytes macKey (serializeHeader α r) = expected) :
    sphinxHmacMacFn macKey α r = mkXorBytes expected :=
  XorBytes.ext (hmacSHA256_eq_ofBytes macKey (serializeHeader α r) expected h)

private theorem slot_eq_of_toList {a b : SphinxSlotT}
    (hn : a.node.bytes.toList = b.node.bytes.toList)
    (hm : a.nextMac.bytes.toList = b.nextMac.bytes.toList) : a = b :=
  SphinxSlot.ext (xorBytes_eq_of_toList hn) (xorBytes_eq_of_toList hm)

private theorem packet_eq_of_parts {L : ℕ}
    {p q : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L}
    (hα : p.header.groupElem = q.header.groupElem)
    (hr : ∀ j : Fin L,
      (p.header.routingInfo j).node.bytes.toList = (q.header.routingInfo j).node.bytes.toList ∧
      (p.header.routingInfo j).nextMac.bytes.toList = (q.header.routingInfo j).nextMac.bytes.toList)
    (hmac : p.header.mac = q.header.mac)
    (hpay : p.payload.toList = q.payload.toList) : p = q :=
  SphinxPacket.ext
    (SphinxHeader.ext hα (funext fun j => slot_eq_of_toList (hr j).1 (hr j).2) hmac)
    (fixedBytes_eq_of_toList hpay)

private theorem sphinxWrapHop_eq_of_expected {L : ℕ}
    (key : SphinxHopKey SphinxQ L (List Byte) SphinxNode SphinxTag SphinxPayload)
    (slot : SphinxNode)
    (inner expected : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L)
    (hα : key.blinding⁻¹ • inner.header.groupElem = expected.header.groupElem)
    (hr : ∀ j : Fin L,
      ((shiftRight ⟨slot, inner.header.mac⟩ inner.header.routingInfo j +
          key.routeMask j).node.bytes.toList = (expected.header.routingInfo j).node.bytes.toList) ∧
      ((shiftRight ⟨slot, inner.header.mac⟩ inner.header.routingInfo j +
          key.routeMask j).nextMac.bytes.toList =
        (expected.header.routingInfo j).nextMac.bytes.toList))
    (hmac : HMAC.hmacSHA256Bytes key.macKey
      (serializeHeader expected.header.groupElem expected.header.routingInfo) =
      expected.header.mac.bytes.toList)
    (hpay : (key.payloadPerm inner.payload).toList = expected.payload.toList) :
    sphinxWrapHop sphinxHmacMacFn key slot inner = expected := by
  have hr_eq : (fun j => shiftRight ⟨slot, inner.header.mac⟩ inner.header.routingInfo j +
      key.routeMask j) = expected.header.routingInfo :=
    funext fun j => slot_eq_of_toList (hr j).1 (hr j).2
  refine SphinxPacket.ext (SphinxHeader.ext hα hr_eq ?_) (fixedBytes_eq_of_toList hpay)
  dsimp only [sphinxWrapHop]
  rw [hα, hr_eq]
  have htag := sphinxHmacMacFn_eq key.macKey expected.header.groupElem expected.header.routingInfo
    expected.header.mac.bytes.toList hmac
  rw [htag]
  exact xorBytes_eq_of_toList (toList_ofBytes _ (FixedBytes.length_toList _))

private theorem verifyHopMac_eq_true_of_hmac {L : ℕ}
    (key : SphinxHopKey SphinxQ L (List Byte) SphinxNode SphinxTag SphinxPayload)
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L)
    (h : HMAC.hmacSHA256Bytes key.macKey
      (serializeHeader pkt.header.groupElem pkt.header.routingInfo) =
      pkt.header.mac.bytes.toList) :
    verifyHopMac sphinxHmacMacFn key pkt = true := by
  rw [verifyHopMac, sphinxHmacMacFn_eq _ _ _ _ h, decide_eq_true_eq]
  exact xorBytes_eq_of_toList (toList_ofBytes _ (FixedBytes.length_toList _)).symm

private theorem verifyHopMac_eq_false_of_hmac {L : ℕ}
    (key : SphinxHopKey SphinxQ L (List Byte) SphinxNode SphinxTag SphinxPayload)
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L)
    (recomputed : List Byte)
    (h : HMAC.hmacSHA256Bytes key.macKey
      (serializeHeader pkt.header.groupElem pkt.header.routingInfo) = recomputed)
    (hne : pkt.header.mac.bytes.toList ≠ recomputed) :
    verifyHopMac sphinxHmacMacFn key pkt = false := by
  rw [verifyHopMac, sphinxHmacMacFn_eq _ _ _ recomputed h, decide_eq_false_iff_not]
  intro heq
  apply hne
  have hlen : recomputed.length = 32 := by rw [← h, HMAC.length_hmacSHA256Bytes]
  have hto := congrArg (fun x : SphinxTag => x.bytes.toList) heq
  simpa only [mkXorBytes, toList_ofBytes recomputed hlen] using hto

/-! ### 2. `shiftRight` and `shiftLeftPad` slot-shift invariants on `L = 3` and `L = 4` headers -/

/-- Concrete `L = 3` and `L = 4` slot-shift check for `shiftRight` and `shiftLeftPad`
(head insertion, right shift, tail drop, left shift, pad append, and `shiftLeftPad ∘ shiftRight`
recovery of all leading `L - 1` slots). -/
theorem sphinx_shiftRight_shiftLeftPad_L3_L4 :
    let r3 : Fin 3 → ℕ := ![10, 20, 30]
    let r4 : Fin 4 → ℕ := ![100, 200, 300, 400]
    List.ofFn (shiftRight 99 r3) = [99, 10, 20] ∧
    List.ofFn (shiftLeftPad 77 r3) = [20, 30, 77] ∧
    List.ofFn (shiftLeftPad 77 (shiftRight 99 r3)) = [10, 20, 77] ∧
    List.ofFn (shiftRight 999 r4) = [999, 100, 200, 300] ∧
    List.ofFn (shiftLeftPad 777 r4) = [200, 300, 400, 777] ∧
    List.ofFn (shiftLeftPad 777 (shiftRight 999 r4)) = [100, 200, 300, 777] := by
  decide

/-! ### 3. Concrete 3-hop Sphinx route (`q = 65537`, `L = 3`) with `HMAC-SHA-256` & Feistel PRP -/

private def unit3 : (ZMod SphinxQ)ˣ := ⟨3, 21846, by decide, by decide⟩
private def unit5 : (ZMod SphinxQ)ˣ := ⟨5, 26215, by decide, by decide⟩
private def unit17 : (ZMod SphinxQ)ˣ := ⟨17, 30841, by decide, by decide⟩

private def hopKey0 : SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload where
  blinding := unit3
  routeMask := ![mkSlot 0x10 0x20, mkSlot 0x14 0x40, mkSlot 0x18 0x60]
  padSlot := mkSlot 0xa0 0xb0
  macKey := mkKeyBytes 0x01
  payloadPerm := mkFeistelPayloadPerm 0x31 0x32 0x33 0x34

private def hopKey1 : SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload where
  blinding := unit5
  routeMask := ![mkSlot 0x21 0x28, mkSlot 0x25 0x48, mkSlot 0x29 0x68]
  padSlot := mkSlot 0xa4 0xc0
  macKey := mkKeyBytes 0x41
  payloadPerm := mkFeistelPayloadPerm 0x51 0x52 0x53 0x54

private def hopKey2 : SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload where
  blinding := unit17
  routeMask := ![mkSlot 0x32 0x30, mkSlot 0x36 0x50, mkSlot 0x3a 0x70]
  padSlot := mkSlot 0xa8 0xd0
  macKey := mkKeyBytes 0x81
  payloadPerm := mkFeistelPayloadPerm 0x71 0x72 0x73 0x74

private def hopSlot0 : SphinxNode := mkXorBytes [0x4d, 0x49, 0x58, 0x30] -- "MIX0"
private def hopSlot1 : SphinxNode := mkXorBytes [0x4d, 0x49, 0x58, 0x31] -- "MIX1"
private def hopSlot2 : SphinxNode := mkXorBytes [0x4d, 0x49, 0x58, 0x32] -- "MIX2"

private def route3 :
    SphinxRoute SphinxNode
      (SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload) 3 where
  hops := ![hopSlot0, hopSlot1, hopSlot2]
  sharedKeys := ![hopKey0, hopKey1, hopKey2]

private def voteMessage : XorBytes 16 :=
  -- ASCII "Sphinx-Vote-2026"
  mkXorBytes [0x53, 0x70, 0x68, 0x69, 0x6e, 0x78, 0x2d, 0x56,
              0x6f, 0x74, 0x65, 0x2d, 0x32, 0x30, 0x32, 0x36]

private def payloadPlain : SphinxPayload :=
  prependZeroPrefix (κ := 4) voteMessage.bytes

private def initPkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 8634
      routingInfo := ![mkSlot 0xe0 0xf0, mkSlot 0xe4 0xf4, mkSlot 0xe8 0xf8]
      mac := mkRamp 0x90 }
  payload := payloadPlain

/-- Positive witness that `hopKey0.payloadPerm` (4-round Feistel via `LubyRackoff.feistel4`) is
strictly non-additive under bitwise XOR and round-trips `payloadPlain` with
`hasZeroPrefix = true`. -/
theorem sphinx_payloadPerm_nonadditive_and_roundtrip :
    let p1 : SphinxPayload := fun _ => 1
    let p2 : SphinxPayload := fun _ => 2
    (hopKey0.payloadPerm (xorFixedBytes p1 p2)).toList ≠
      (xorFixedBytes (hopKey0.payloadPerm p1) (hopKey0.payloadPerm p2)).toList ∧
    (hopKey0.payloadPerm.symm (hopKey0.payloadPerm payloadPlain)).toList = payloadPlain.toList ∧
    hasZeroPrefix (κ := 4) (m := 16) payloadPlain = true := by
  exact ⟨by decide, by decide, hasZeroPrefix_prependZeroPrefix voteMessage.bytes⟩

-- Expected hop-2 incoming packet (wrapped by hop 2 over `sphinxFiller route3`)
private def hop2MacExpected : List Byte := [
  0x78, 0x97, 0x39, 0x7a, 0x76, 0xe8, 0x69, 0xb6,
  0x8f, 0xdb, 0xe2, 0xff, 0xb2, 0x1d, 0x2f, 0x50,
  0x01, 0xf7, 0x78, 0xab, 0xf1, 0x57, 0x32, 0xa9,
  0xc0, 0xb3, 0xb4, 0x95, 0xd8, 0x2c, 0x57, 0x9d
]

private def expectedPkt2 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 4363
      routingInfo :=
        ![mkLiteralSlot [0x7f, 0x7a, 0x6c, 0x07]
            [0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
             0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
             0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0,
             0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0],
          mkLiteralSlot [0x89, 0x8b, 0x89, 0x8f]
            [0xd8, 0xd8, 0xd8, 0xd8, 0xd8, 0xd8, 0xd8, 0xd8,
             0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8,
             0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8,
             0x48, 0x48, 0x48, 0x48, 0x48, 0x48, 0x48, 0x48],
          mkLiteralSlot [0xa4, 0xa5, 0xa6, 0xa7]
            [0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
             0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf,
             0xd0, 0xd1, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7,
             0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xdf]]
      mac := mkXorBytes hop2MacExpected }
  payload := ofBytes [
    0xa2, 0x94, 0x50, 0x42, 0x23, 0x88, 0x32, 0x0b,
    0xd6, 0x8e, 0xe5, 0x00, 0x1d, 0x5a, 0xd3, 0x4d,
    0x22, 0xd4, 0x6e, 0x92
  ]

-- Expected hop-1 incoming packet (wrapped by hop 1 over `expectedPkt2`)
private def hop1MacExpected : List Byte := [
  0x37, 0xd4, 0x40, 0xde, 0xb1, 0x6b, 0x29, 0x5b,
  0x86, 0x8d, 0x7d, 0xef, 0x0a, 0x1c, 0x29, 0x93,
  0x6a, 0x0f, 0xed, 0xde, 0x93, 0xbc, 0x3e, 0x4a,
  0xb6, 0x75, 0xef, 0xd6, 0xee, 0xcb, 0x15, 0x13
]

private def expectedPkt1 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 13980
      routingInfo :=
        ![mkLiteralSlot [0x6c, 0x6b, 0x7b, 0x15]
            [0x50, 0xbe, 0x13, 0x51, 0x5a, 0xc5, 0x47, 0x99,
             0xbf, 0xea, 0xd0, 0xcc, 0x86, 0x28, 0x19, 0x67,
             0x39, 0xce, 0x42, 0x90, 0xcd, 0x6a, 0x0c, 0x96,
             0x80, 0xf2, 0xf6, 0xd6, 0x9c, 0x69, 0x11, 0xda],
          mkLiteralSlot [0x5a, 0x5c, 0x4b, 0x2f]
            [0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef,
             0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7,
             0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf,
             0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87],
          mkLiteralSlot [0xa0, 0xa1, 0xa2, 0xa3]
            [0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7,
             0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf,
             0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
             0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf]]
      mac := mkXorBytes hop1MacExpected }
  payload := ofBytes [
    0xc2, 0xaa, 0x2e, 0x80, 0xeb, 0xc2, 0xd4, 0x57,
    0x1a, 0x70, 0x8f, 0xb8, 0x13, 0x46, 0x11, 0x85,
    0x12, 0xde, 0x64, 0x32
  ]

-- Expected outer hop-0 packet (`wrapOnion sphinxHmacMacFn route3 initPkt`)
private def hop0MacExpected : List Byte := [
  0x0c, 0x2a, 0x89, 0x16, 0x18, 0xa6, 0xcd, 0x1a,
  0x51, 0x73, 0x42, 0xfe, 0x40, 0xf0, 0x06, 0xd4,
  0xbf, 0x85, 0x10, 0x2a, 0x61, 0xf9, 0x3b, 0xdd,
  0xf2, 0x2b, 0x90, 0xa5, 0x10, 0x8d, 0xed, 0xaf
]

private def expectedPkt0 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 4660
      routingInfo :=
        ![mkLiteralSlot [0x5d, 0x58, 0x4a, 0x23]
            [0x17, 0xf5, 0x62, 0xfd, 0x95, 0x4e, 0x0f, 0x7c,
             0xae, 0xa4, 0x57, 0xc4, 0x26, 0x31, 0x07, 0xbc,
             0x5a, 0x3e, 0xdf, 0xed, 0xa7, 0x89, 0x08, 0x7d,
             0x8e, 0x4c, 0xd5, 0xed, 0xd2, 0xf6, 0x2b, 0x2c],
          mkLiteralSlot [0x78, 0x7e, 0x6d, 0x02]
            [0x10, 0xff, 0x51, 0x12, 0x1e, 0x80, 0x01, 0xde,
             0xf7, 0xa3, 0x9a, 0x87, 0xca, 0x65, 0x57, 0x28,
             0x69, 0x9f, 0x10, 0xc3, 0x99, 0x3f, 0x5a, 0xc1,
             0xd8, 0xab, 0xac, 0x8d, 0xc0, 0x34, 0x4f, 0x85],
          mkLiteralSlot [0x42, 0x45, 0x51, 0x34]
            [0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88,
             0x98, 0x98, 0x98, 0x98, 0x98, 0x98, 0x98, 0x98,
             0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8,
             0xf8, 0xf8, 0xf8, 0xf8, 0xf8, 0xf8, 0xf8, 0xf8]]
      mac := mkXorBytes hop0MacExpected }
  payload := ofBytes [
    0xae, 0xec, 0x9e, 0x28, 0xa5, 0x6e, 0x02, 0xab,
    0xc2, 0xc0, 0xfd, 0xfe, 0x2f, 0x04, 0xaf, 0xdb,
    0xa8, 0x92, 0x06, 0x66
  ]

private theorem hmac_hop2_eq :
    HMAC.hmacSHA256Bytes hopKey2.macKey
      (serializeHeader expectedPkt2.header.groupElem expectedPkt2.header.routingInfo) =
    expectedPkt2.header.mac.bytes.toList := by
  decide +kernel

private theorem hmac_hop1_eq :
    HMAC.hmacSHA256Bytes hopKey1.macKey
      (serializeHeader expectedPkt1.header.groupElem expectedPkt1.header.routingInfo) =
    expectedPkt1.header.mac.bytes.toList := by
  decide +kernel

private theorem hmac_hop0_eq :
    HMAC.hmacSHA256Bytes hopKey0.macKey
      (serializeHeader expectedPkt0.header.groupElem expectedPkt0.header.routingInfo) =
    expectedPkt0.header.mac.bytes.toList := by
  decide +kernel

/-- Harness 3-hop (`k = L = 3`) Sphinx onion wrapping vector (`wrapOnion` with real
`Cslib.Crypto.HMAC.hmacSHA256`, toy `ZMod 65537` blinding, bitwise-XOR routing masks, and 4-round
Feistel payload permutations): verifies exact `sphinxWrapHop` outputs and 32-byte HMAC-SHA-256
header tags at hops 2, 1, and 0. -/
theorem sphinx_wrapOnion_3hop_hmacSHA256_vector :
    wrapOnion sphinxHmacMacFn route3 initPkt = expectedPkt0 ∧
    expectedPkt0.header.mac.bytes.toList = hop0MacExpected ∧
    expectedPkt1.header.mac.bytes.toList = hop1MacExpected ∧
    expectedPkt2.header.mac.bytes.toList = hop2MacExpected := by
  let inner3 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
    ⟨⟨initPkt.header.groupElem,
      fun j => if j.val < 3 - 3 then initPkt.header.routingInfo j else sphinxFiller route3 j,
      initPkt.header.mac⟩, initPkt.payload⟩
  have hw2 : sphinxWrapHop sphinxHmacMacFn hopKey2 hopSlot2 inner3 = expectedPkt2 :=
    sphinxWrapHop_eq_of_expected hopKey2 hopSlot2 inner3 expectedPkt2
      (by decide) (fun j => by fin_cases j <;> decide) hmac_hop2_eq (by decide)
  have hw1 : sphinxWrapHop sphinxHmacMacFn hopKey1 hopSlot1 expectedPkt2 = expectedPkt1 :=
    sphinxWrapHop_eq_of_expected hopKey1 hopSlot1 expectedPkt2 expectedPkt1
      (by decide) (fun j => by fin_cases j <;> decide) hmac_hop1_eq (by decide)
  have hw0 : sphinxWrapHop sphinxHmacMacFn hopKey0 hopSlot0 expectedPkt1 = expectedPkt0 :=
    sphinxWrapHop_eq_of_expected hopKey0 hopSlot0 expectedPkt1 expectedPkt0
      (by decide) (fun j => by fin_cases j <;> decide) hmac_hop0_eq (by decide)
  have hwrap : wrapOnion sphinxHmacMacFn route3 initPkt = expectedPkt0 := by
    change sphinxWrapHop sphinxHmacMacFn hopKey0 hopSlot0
      (sphinxWrapHop sphinxHmacMacFn hopKey1 hopSlot1
        (sphinxWrapHop sphinxHmacMacFn hopKey2 hopSlot2 inner3)) = expectedPkt0
    rw [hw2, hw1, hw0]
  exact ⟨hwrap, by decide, by decide, by decide⟩

private theorem hL3 : 0 < 3 := by decide

private theorem ofFn_peelRouteVerifyMacs_route3
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3) :
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 pkt) =
      [verifyHopMac sphinxHmacMacFn hopKey0 pkt,
       verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 pkt),
       verifyHopMac sphinxHmacMacFn hopKey2
         (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt))] := by
  simp only [List.ofFn_succ, List.ofFn_zero, peelRouteVerifyMacs, peelRouteVerifyMacsVec,
    Vector.getElem_ofFn, routeTail, route3, Matrix.cons_val_zero]
  rfl

private theorem ofFn_peelRouteSlots_route3
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3) :
    List.ofFn (peelRouteSlots hL3 route3 pkt) =
      [extractHopSlot hL3 hopKey0 pkt,
       extractHopSlot hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt),
       extractHopSlot hL3 hopKey2
         (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt))] := by
  simp only [List.ofFn_succ, List.ofFn_zero, peelRouteSlots, peelRouteSlotsVec,
    Vector.getElem_ofFn, routeTail, route3, Matrix.cons_val_zero]
  rfl

private theorem peelRoute_route3
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3) :
    peelRoute hL3 route3 pkt =
      sphinxPeelHop hL3 hopKey2
        (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt)) := by
  simp only [peelRoute, routeTail, route3, Matrix.cons_val_zero]
  rfl

/-- Hop-by-hop `sphinxPeelHop`, `extractHopSlot`, and `verifyHopMac` verification across all three
hops (`0 -> 1 -> 2 -> destination`), confirming exact intermediate packets, Sphinx `padSlot` filler
positions, 32-byte `HMAC-SHA-256` acceptance, and 4-round Feistel payload recovery with `0^4`
prefix integrity. -/
theorem sphinx_peelHop_and_verifyHopMac_3hop_vector :
    let p1 := sphinxPeelHop hL3 hopKey0 expectedPkt0
    let p2 := sphinxPeelHop hL3 hopKey1 p1
    let p3 := sphinxPeelHop hL3 hopKey2 p2
    verifyHopMac sphinxHmacMacFn hopKey0 expectedPkt0 = true ∧
    extractHopSlot hL3 hopKey0 expectedPkt0 = hopSlot0 ∧
    p1 = expectedPkt1 ∧
    verifyHopMac sphinxHmacMacFn hopKey1 p1 = true ∧
    extractHopSlot hL3 hopKey1 p1 = hopSlot1 ∧
    p2 = expectedPkt2 ∧
    verifyHopMac sphinxHmacMacFn hopKey2 p2 = true ∧
    extractHopSlot hL3 hopKey2 p2 = hopSlot2 ∧
    p3.header.groupElem = initPkt.header.groupElem ∧
    p3.header.mac = initPkt.header.mac ∧
    p3.payload = payloadPlain ∧
    hasZeroPrefix (κ := 4) (m := 16) p3.payload = true := by
  have hp1 : sphinxPeelHop hL3 hopKey0 expectedPkt0 = expectedPkt1 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have hp2 : sphinxPeelHop hL3 hopKey1 expectedPkt1 = expectedPkt2 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 expectedPkt0 = true :=
    verifyHopMac_eq_true_of_hmac hopKey0 expectedPkt0 hmac_hop0_eq
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt1 = true :=
    verifyHopMac_eq_true_of_hmac hopKey1 expectedPkt1 hmac_hop1_eq
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2 expectedPkt2 = true :=
    verifyHopMac_eq_true_of_hmac hopKey2 expectedPkt2 hmac_hop2_eq
  have hpay3 : (sphinxPeelHop hL3 hopKey2 expectedPkt2).payload = payloadPlain :=
    fixedBytes_eq_of_toList (by decide)
  refine ⟨hv0, xorBytes_eq_of_toList (by decide), hp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp1]
    exact hv1
  · rw [hp1]
    exact xorBytes_eq_of_toList (by decide)
  · rw [hp1]
    exact hp2
  · rw [hp1, hp2]
    exact hv2
  · rw [hp1, hp2]
    exact xorBytes_eq_of_toList (by decide)
  · rw [hp1, hp2]
    decide
  · rw [hp1, hp2]
    exact xorBytes_eq_of_toList (by decide)
  · rw [hp1, hp2]
    exact hpay3
  · rw [hp1, hp2, hpay3]
    exact hasZeroPrefix_prependZeroPrefix voteMessage.bytes

/-- End-to-end 3-hop `peelRoute`, `peelRouteSlots`, `peelRouteVerifyMacs`, and `peelRouteVerified`
vector on `wrapOnion sphinxHmacMacFn route3 initPkt`, recovering exact ordered routing slots
`[hopSlot0, hopSlot1, hopSlot2]`, final inner payload `0^4 ‖ "Sphinx-Vote-2026"`, initial group
element `8634`, destination MAC, `[true, true, true]` across all three `HMAC-SHA-256` checks, and
`peelRouteVerified = some (peelRoute ...)`. -/
theorem sphinx_peelRoute_end_to_end_3hop_vector :
    let wrapped := wrapOnion sphinxHmacMacFn route3 initPkt
    (peelRoute hL3 route3 wrapped).payload = payloadPlain ∧
    (peelRoute hL3 route3 wrapped).header.groupElem = initPkt.header.groupElem ∧
    (peelRoute hL3 route3 wrapped).header.mac = initPkt.header.mac ∧
    List.ofFn (peelRouteSlots hL3 route3 wrapped) = [hopSlot0, hopSlot1, hopSlot2] ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 wrapped) = [true, true, true] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route3 wrapped =
      some (peelRoute hL3 route3 wrapped) := by
  have hw := sphinx_wrapOnion_3hop_hmacSHA256_vector.1
  have hpeel := sphinx_peelHop_and_verifyHopMac_3hop_vector
  have hslot0 : extractHopSlot hL3 hopKey0 expectedPkt0 = hopSlot0 := hpeel.2.1
  have hp1 : sphinxPeelHop hL3 hopKey0 expectedPkt0 = expectedPkt1 := hpeel.2.2.1
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt1 = true := by
    simpa only [hp1] using hpeel.2.2.2.1
  have hslot1 : extractHopSlot hL3 hopKey1 expectedPkt1 = hopSlot1 := by
    simpa only [hp1] using hpeel.2.2.2.2.1
  have hp2 : sphinxPeelHop hL3 hopKey1 expectedPkt1 = expectedPkt2 := by
    simpa only [hp1] using hpeel.2.2.2.2.2.1
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2 expectedPkt2 = true := by
    simpa only [hp1, hp2] using hpeel.2.2.2.2.2.2.1
  have hslot2 : extractHopSlot hL3 hopKey2 expectedPkt2 = hopSlot2 := by
    simpa only [hp1, hp2] using hpeel.2.2.2.2.2.2.2.1
  have hfinal := hpeel.2.2.2.2.2.2.2.2
  rw [hp1, hp2] at hfinal
  have hverified := peelRouteVerified_wrapOnion hL3 sphinxHmacMacFn
    (hasZeroPrefix (κ := 4) (m := 16)) (le_refl 3) route3 initPkt
    (hasZeroPrefix_prependZeroPrefix voteMessage.bytes)
  dsimp only
  rw [hverified, hw, peelRoute_route3, ofFn_peelRouteSlots_route3,
    ofFn_peelRouteVerifyMacs_route3, hp1, hp2, hslot0, hslot1, hslot2, hpeel.1, hv1, hv2]
  exact ⟨hfinal.2.2.1, hfinal.1, hfinal.2.1, rfl, rfl, rfl⟩

/-! ### 4. Short-route (`k < L`: `k = 1`, `k = 2` with `L = 3`) trailing-slot masking vectors -/

private def route1 :
    SphinxRoute SphinxNode
      (SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload) 1 where
  hops := ![hopSlot0]
  sharedKeys := ![hopKey0]

private def route2 :
    SphinxRoute SphinxNode
      (SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload) 2 where
  hops := ![hopSlot0, hopSlot1]
  sharedKeys := ![hopKey0, hopKey1]

private def zeroPadInitPkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 8634
      routingInfo := fun _ => 0
      mac := mkRamp 0x90 }
  payload := payloadPlain

private def k1MacExpected : List Byte := [
  0x38, 0x34, 0xf8, 0xf3, 0x0a, 0xc0, 0x67, 0x56,
  0xab, 0xf0, 0xea, 0xc7, 0x63, 0x52, 0xdf, 0x76,
  0x60, 0x41, 0x9d, 0xe4, 0xc2, 0x3f, 0xa7, 0x4a,
  0xaa, 0xcc, 0x23, 0x87, 0x6b, 0x63, 0x53, 0x6d
]

private def expectedK1Pkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 2878
      routingInfo :=
        ![mkLiteralSlot [0x5d, 0x58, 0x4a, 0x23]
            [0xb0, 0xb0, 0xb0, 0xb0, 0xb0, 0xb0, 0xb0, 0xb0,
             0xb0, 0xb0, 0xb0, 0xb0, 0xb0, 0xb0, 0xb0, 0xb0,
             0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
             0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90],
          hopKey0.routeMask 1,
          hopKey0.routeMask 2]
      mac := mkXorBytes k1MacExpected }
  payload := ofBytes [
    0x22, 0x94, 0xd0, 0xc2, 0xa3, 0x88, 0x32, 0x8b,
    0x56, 0x8e, 0x65, 0x00, 0x9d, 0xda, 0x53, 0xcd,
    0x22, 0x54, 0x6e, 0x12
  ]

private def k2Hop1MacExpected : List Byte := [
  0xbf, 0xee, 0x0f, 0xca, 0x0a, 0x2b, 0xfe, 0x88,
  0x98, 0xd6, 0x53, 0xcf, 0x29, 0x93, 0x01, 0x65,
  0x0c, 0x8b, 0x40, 0x4d, 0x2f, 0x67, 0x9d, 0x4d,
  0x64, 0xd3, 0x0c, 0xa8, 0xde, 0xc6, 0x49, 0xb0
]

private def expectedK2Pkt1 :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 41049
      routingInfo :=
        ![mkLiteralSlot [0x6c, 0x6b, 0x7b, 0x15]
            [0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8,
             0xa8, 0xa8, 0xa8, 0xa8, 0xa8, 0xa8, 0xa8, 0xa8,
             0x98, 0x98, 0x98, 0x98, 0x98, 0x98, 0x98, 0x98,
             0xe8, 0xe8, 0xe8, 0xe8, 0xe8, 0xe8, 0xe8, 0xe8],
          hopKey1.routeMask 1,
          hopKey0.padSlot]
      mac := mkXorBytes k2Hop1MacExpected }
  payload := ofBytes [
    0xe2, 0x54, 0xd0, 0x82, 0x23, 0x88, 0xf2, 0xcb,
    0x96, 0x8e, 0x25, 0x80, 0x9d, 0xda, 0x13, 0x0d,
    0x22, 0x54, 0xae, 0x52
  ]

private def k2Hop0MacExpected : List Byte := [
  0x09, 0xb0, 0x60, 0x5e, 0x78, 0x40, 0xee, 0xf7,
  0x07, 0x29, 0x35, 0x36, 0x5b, 0xf0, 0xed, 0xb9,
  0x86, 0x87, 0xbf, 0x3e, 0xed, 0x03, 0xf2, 0xf3,
  0xd2, 0x60, 0x36, 0xcb, 0x6c, 0x1b, 0x26, 0x0d
]

private def expectedK2Pkt0 :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 13683
      routingInfo :=
        ![mkLiteralSlot [0x5d, 0x58, 0x4a, 0x23]
            [0x9f, 0xcf, 0x2d, 0xe9, 0x2e, 0x0e, 0xd8, 0xaf,
             0xb0, 0xff, 0x79, 0xe4, 0x05, 0xbe, 0x2f, 0x4a,
             0x3c, 0xba, 0x72, 0x7e, 0x1b, 0x52, 0xab, 0x7a,
             0x5c, 0xea, 0x36, 0x93, 0xe2, 0xfb, 0x77, 0x8f],
          mkLiteralSlot [0x78, 0x7e, 0x6d, 0x02]
            [0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff,
             0xe0, 0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7,
             0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf,
             0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7],
          hopKey1.routeMask 1 + hopKey0.routeMask 2]
      mac := mkXorBytes k2Hop0MacExpected }
  payload := ofBytes [
    0x82, 0xaa, 0x2e, 0xc0, 0x6b, 0x02, 0x94, 0x17,
    0x1a, 0x70, 0x4f, 0x78, 0x53, 0x06, 0x51, 0x05,
    0x92, 0xde, 0xa4, 0x32
  ]

private theorem hmac_k1_eq :
    HMAC.hmacSHA256Bytes hopKey0.macKey
      (serializeHeader expectedK1Pkt.header.groupElem expectedK1Pkt.header.routingInfo) =
    expectedK1Pkt.header.mac.bytes.toList := by
  decide +kernel

private theorem hmac_k2_hop1_eq :
    HMAC.hmacSHA256Bytes hopKey1.macKey
      (serializeHeader expectedK2Pkt1.header.groupElem expectedK2Pkt1.header.routingInfo) =
    expectedK2Pkt1.header.mac.bytes.toList := by
  decide +kernel

private theorem hmac_k2_hop0_eq :
    HMAC.hmacSHA256Bytes hopKey0.macKey
      (serializeHeader expectedK2Pkt0.header.groupElem expectedK2Pkt0.header.routingInfo) =
    expectedK2Pkt0.header.mac.bytes.toList := by
  decide +kernel

/-- Short-route (`k = 1` and `k = 2` with `L = 3`) real `HMAC-SHA-256` vectors on zero-initialized
inner padding `fun _ => 0`: verifies that trailing outer slots `[k, 3)` are masked by every hop's
`routeMask` (never emitted as plaintext `0`) and that full `peelRouteSlots`, `peelRouteVerifyMacs`,
and `peelRouteVerified` succeed. -/
theorem sphinx_k_lt_L_trailing_masking_and_hmac_vectors :
    let w1 := wrapOnion sphinxHmacMacFn route1 zeroPadInitPkt
    let w2 := wrapOnion sphinxHmacMacFn route2 zeroPadInitPkt
    w1 = expectedK1Pkt ∧
    w1.header.routingInfo 1 = hopKey0.routeMask 1 ∧
    (w1.header.routingInfo 1).node.bytes.toList ≠ (0 : SphinxNode).bytes.toList ∧
    w1.header.routingInfo 2 = hopKey0.routeMask 2 ∧
    (w1.header.routingInfo 2).node.bytes.toList ≠ (0 : SphinxNode).bytes.toList ∧
    List.ofFn (peelRouteSlots hL3 route1 w1) = [hopSlot0] ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route1 w1) = [true] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route1 w1 =
      some (peelRoute hL3 route1 w1) ∧
    w2 = expectedK2Pkt0 ∧
    w2.header.routingInfo 2 = hopKey1.routeMask 1 + hopKey0.routeMask 2 ∧
    (w2.header.routingInfo 2).node.bytes.toList ≠ (0 : SphinxNode).bytes.toList ∧
    List.ofFn (peelRouteSlots hL3 route2 w2) = [hopSlot0, hopSlot1] ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route2 w2) = [true, true] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route2 w2 =
      some (peelRoute hL3 route2 w2) := by
  let inner1 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
    ⟨⟨zeroPadInitPkt.header.groupElem,
      fun j => if j.val < 3 - 1 then zeroPadInitPkt.header.routingInfo j
        else sphinxFiller route1 j,
      zeroPadInitPkt.header.mac⟩, zeroPadInitPkt.payload⟩
  let inner2 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
    ⟨⟨zeroPadInitPkt.header.groupElem,
      fun j => if j.val < 3 - 2 then zeroPadInitPkt.header.routingInfo j
        else sphinxFiller route2 j,
      zeroPadInitPkt.header.mac⟩, zeroPadInitPkt.payload⟩
  have hw1 : wrapOnion sphinxHmacMacFn route1 zeroPadInitPkt = expectedK1Pkt :=
    sphinxWrapHop_eq_of_expected hopKey0 hopSlot0 inner1 expectedK1Pkt
      (by decide) (fun j => by fin_cases j <;> decide) hmac_k1_eq (by decide)
  have hw2_1 : sphinxWrapHop sphinxHmacMacFn hopKey1 hopSlot1 inner2 = expectedK2Pkt1 :=
    sphinxWrapHop_eq_of_expected hopKey1 hopSlot1 inner2 expectedK2Pkt1
      (by decide) (fun j => by fin_cases j <;> decide) hmac_k2_hop1_eq (by decide)
  have hw2_0 : sphinxWrapHop sphinxHmacMacFn hopKey0 hopSlot0 expectedK2Pkt1 = expectedK2Pkt0 :=
    sphinxWrapHop_eq_of_expected hopKey0 hopSlot0 expectedK2Pkt1 expectedK2Pkt0
      (by decide) (fun j => by fin_cases j <;> decide) hmac_k2_hop0_eq (by decide)
  have hw2 : wrapOnion sphinxHmacMacFn route2 zeroPadInitPkt = expectedK2Pkt0 := by
    change sphinxWrapHop sphinxHmacMacFn hopKey0 hopSlot0
      (sphinxWrapHop sphinxHmacMacFn hopKey1 hopSlot1 inner2) = expectedK2Pkt0
    rw [hw2_1, hw2_0]
  have hslots1 := peelRoute_wrapOnion_routing hL3 sphinxHmacMacFn (by decide : 1 ≤ 3)
    route1 zeroPadInitPkt
  have hmacs1 := peelRoute_wrapOnion_verifyMacs hL3 sphinxHmacMacFn (by decide : 1 ≤ 3)
    route1 zeroPadInitPkt
  have hslots2 := peelRoute_wrapOnion_routing hL3 sphinxHmacMacFn (by decide : 2 ≤ 3)
    route2 zeroPadInitPkt
  have hmacs2 := peelRoute_wrapOnion_verifyMacs hL3 sphinxHmacMacFn (by decide : 2 ≤ 3)
    route2 zeroPadInitPkt
  have hv1 := peelRouteVerified_wrapOnion hL3 sphinxHmacMacFn _ (by decide) route1 zeroPadInitPkt
    (hasZeroPrefix_prependZeroPrefix voteMessage.bytes)
  have hv2 := peelRouteVerified_wrapOnion hL3 sphinxHmacMacFn _ (by decide) route2 zeroPadInitPkt
    (hasZeroPrefix_prependZeroPrefix voteMessage.bytes)
  dsimp only
  rw [hslots1, hslots2, hv1, hv2, hw1, hw2]
  refine ⟨rfl, rfl, by decide, rfl, by decide, rfl, ?_, rfl, rfl, rfl, by decide, rfl, ?_, rfl⟩
  · simp only [← hw1, List.ofFn_succ, List.ofFn_zero, hmacs1]
  · simp only [← hw2, List.ofFn_succ, List.ofFn_zero, hmacs2]

/-! ### 5. Adversarial tamper (header + payload) and wrong-key rejection suite -/

private def tamperedMacPkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header := { expectedPkt0.header with mac := flipXorByte0 expectedPkt0.header.mac } }

private def tamperedAlphaPkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header := { expectedPkt0.header with groupElem := expectedPkt0.header.groupElem + 1 } }

private def tamperedSlot1NodePkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header :=
      { expectedPkt0.header with
        routingInfo := Function.update expectedPkt0.header.routingInfo 1
          ⟨flipXorByte0 (expectedPkt0.header.routingInfo 1).node,
           (expectedPkt0.header.routingInfo 1).nextMac⟩ } }

private def tamperedSlot1MacPkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header :=
      { expectedPkt0.header with
        routingInfo := Function.update expectedPkt0.header.routingInfo 1
          ⟨(expectedPkt0.header.routingInfo 1).node,
           flipXorByte0 (expectedPkt0.header.routingInfo 1).nextMac⟩ } }

private def tamperedPayloadPkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with payload := flipPayloadByte19 expectedPkt0.payload }

private def flippedMacKey0 :
    SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload :=
  { hopKey0 with
    macKey := match hopKey0.macKey with
      | b :: bs => flipBit0 b :: bs
      | [] => [] }

private def tamperedAlphaHop0Mac : List Byte := [
  0xac, 0xa9, 0x72, 0x0b, 0xe6, 0x0f, 0x22, 0x3a,
  0x89, 0x77, 0x19, 0xd0, 0x72, 0xe1, 0x32, 0xf0,
  0xe7, 0x35, 0x7f, 0xd5, 0xaa, 0xda, 0x1e, 0xce,
  0x37, 0xb5, 0x45, 0x28, 0xfd, 0xfb, 0xe4, 0x8a
]

private def tamperedAlphaHop1Mac : List Byte := [
  0x05, 0xc0, 0x75, 0xd3, 0x4f, 0x09, 0x22, 0xba,
  0xd2, 0x4d, 0x05, 0x59, 0x3a, 0x90, 0xcc, 0x11,
  0x5a, 0x27, 0xef, 0xf6, 0x8d, 0x0f, 0x8f, 0xfc,
  0x35, 0x06, 0x1b, 0x1e, 0xb6, 0x5a, 0x93, 0xb8
]

private def tamperedAlphaHop2Mac : List Byte := [
  0x91, 0x70, 0xf7, 0xd0, 0x6c, 0xbb, 0x58, 0xad,
  0xcb, 0xfb, 0xcb, 0xab, 0x1a, 0xe0, 0xf1, 0x69,
  0xd9, 0x54, 0xfb, 0x71, 0xbb, 0xab, 0x06, 0xe1,
  0x88, 0x29, 0xe8, 0x49, 0x13, 0x92, 0x8a, 0xc2
]

private def tamperedSlot1NodeHop0Mac : List Byte := [
  0x0f, 0x21, 0x73, 0x73, 0xd1, 0xbb, 0xd4, 0x2a,
  0x67, 0xf8, 0xa5, 0xa1, 0x7d, 0x70, 0xca, 0xb6,
  0xd5, 0x47, 0xa0, 0xa5, 0x38, 0x8b, 0x63, 0x64,
  0x27, 0x7b, 0x65, 0xb7, 0xbd, 0x30, 0x2c, 0x49
]

private def tamperedSlot1NodeHop1Mac : List Byte := [
  0x5a, 0x37, 0x8a, 0x08, 0x11, 0x3e, 0x22, 0xf3,
  0x47, 0xd9, 0x87, 0xc6, 0x93, 0x54, 0xa4, 0xf4,
  0x5a, 0xea, 0xae, 0x5d, 0xf3, 0xde, 0xd1, 0x30,
  0xba, 0x22, 0x7d, 0xcd, 0x3d, 0xcb, 0x83, 0xbb
]

private def tamperedSlot1MacHop0Mac : List Byte := [
  0x56, 0xee, 0x4c, 0xb9, 0x22, 0x01, 0x4e, 0x77,
  0xee, 0x52, 0x13, 0xdf, 0x99, 0x48, 0x07, 0x27,
  0x85, 0x71, 0xf2, 0x29, 0x77, 0x02, 0x2e, 0xac,
  0xd3, 0xea, 0x54, 0x02, 0x21, 0x1b, 0xbd, 0x74
]

private def tamperedSlot1MacHop1Mac : List Byte := [
  0x37, 0x93, 0x5d, 0x66, 0x82, 0x53, 0x94, 0x53,
  0xf1, 0xe0, 0x30, 0xea, 0xe6, 0x5f, 0x35, 0xd1,
  0x5a, 0x1e, 0x3c, 0x37, 0x8c, 0x28, 0x98, 0x7e,
  0xdc, 0xb8, 0xb0, 0x0a, 0xbb, 0xe5, 0x56, 0x35
]

private def wrongKey1Hop0Mac : List Byte := [
  0x99, 0x07, 0xc3, 0x4e, 0x3f, 0x5b, 0x86, 0x8f,
  0x2d, 0xd8, 0xc7, 0x57, 0x75, 0x63, 0x83, 0xd1,
  0xe8, 0x57, 0x6e, 0xcc, 0x19, 0x2a, 0x51, 0x35,
  0x5c, 0x3d, 0x05, 0xc9, 0xd3, 0xdd, 0xd3, 0x20
]

private def flippedKey0Hop0Mac : List Byte := [
  0x47, 0x9e, 0x94, 0x7e, 0x03, 0x1a, 0xca, 0x51,
  0x91, 0xfc, 0x6e, 0x6b, 0x43, 0x18, 0x3e, 0xe4,
  0x85, 0x37, 0x7d, 0x25, 0x8e, 0xb6, 0xaa, 0xd2,
  0xd2, 0xec, 0x6f, 0x30, 0xcb, 0x58, 0x95, 0x0b
]

/-- Adversarial tamper rejection (1): 1-bit flip in the hop-0 `HMAC-SHA-256` tag causes immediate
`verifyHopMac = false` at hop 0, `peelRouteVerifyMacs = [false, true, true]`, and
`peelRouteVerified = none`. -/
theorem sphinx_tamper_mac_bitflip_rejected :
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedMacPkt = false ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedMacPkt) =
      [false, true, true] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route3
      tamperedMacPkt = none := by
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedMacPkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedMacPkt expectedPkt0.header.mac.bytes.toList
      hmac_hop0_eq (by decide)
  have hp1 : sphinxPeelHop hL3 hopKey0 tamperedMacPkt = expectedPkt1 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have hpeel := sphinx_peelHop_and_verifyHopMac_3hop_vector
  have hp1_orig : sphinxPeelHop hL3 hopKey0 expectedPkt0 = expectedPkt1 := hpeel.2.2.1
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt1 = true := by
    simpa only [hp1_orig] using hpeel.2.2.2.1
  have hp2 : sphinxPeelHop hL3 hopKey1 expectedPkt1 = expectedPkt2 := by
    simpa only [hp1_orig] using hpeel.2.2.2.2.2.1
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2 expectedPkt2 = true := by
    simpa only [hp1_orig, hp2] using hpeel.2.2.2.2.2.2.1
  refine ⟨hv0, ?_, ?_⟩
  · rw [ofFn_peelRouteVerifyMacs_route3, hv0, hp1, hv1, hp2, hv2]
  · simp only [peelRouteVerified, route3, Matrix.cons_val_zero, hv0, Bool.false_eq_true, ↓reduceIte]

/-- Adversarial tamper rejection (2): 1-bit flip in the header group element `α₀` (`4660 -> 4661`)
breaks scalar blinding across all three hops (`final α = 8889 ≠ 8634`) and fails `verifyHopMac` at
every hop because `serializeHeader` hashes `α` directly under the fixed hop MAC keys
(`peelRouteVerifyMacs = [false, false, false]`, `peelRouteVerified = none`). -/
theorem sphinx_tamper_groupElem_bitflip_rejected :
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedAlphaPkt = false ∧
    (peelRoute hL3 route3 tamperedAlphaPkt).header.groupElem = (8889 : ZMod SphinxQ) ∧
    (peelRoute hL3 route3 tamperedAlphaPkt).header.groupElem ≠ initPkt.header.groupElem ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedAlphaPkt) =
      [false, false, false] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route3
      tamperedAlphaPkt = none := by
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedAlphaPkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedAlphaPkt tamperedAlphaHop0Mac
      (by decide +kernel) (by decide)
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt) =
      false :=
    verifyHopMac_eq_false_of_hmac hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt)
      tamperedAlphaHop1Mac (by decide +kernel) (by decide)
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt)) = false :=
    verifyHopMac_eq_false_of_hmac hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt))
      tamperedAlphaHop2Mac (by decide +kernel) (by decide)
  refine ⟨hv0, ?_, ?_, ?_, ?_⟩
  · rw [peelRoute_route3]
    decide
  · rw [peelRoute_route3]
    decide
  · rw [ofFn_peelRouteVerifyMacs_route3, hv0, hv1, hv2]
  · simp only [peelRouteVerified, route3, Matrix.cons_val_zero, hv0, Bool.false_eq_true, ↓reduceIte]

/-- Adversarial tamper rejection (3): 1-bit flip in an encrypted routing slot (`routingInfo 1`)
rejects at hop 0 AND propagates through `sphinxPeelHop` to cause hop-1 `verifyHopMac = false`
(flipping `node` yields `[false, false, true]`; flipping `nextMac` cascades to all three hops
`[false, false, false]`, with `peelRouteVerified = none` in both cases). -/
theorem sphinx_tamper_routingSlot_cascades_to_hop1_rejected :
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1NodePkt = false ∧
    verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt) = false ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedSlot1NodePkt) =
      [false, false, true] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route3
      tamperedSlot1NodePkt = none ∧
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1MacPkt = false ∧
    verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt) = false ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedSlot1MacPkt) =
      [false, false, false] ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route3
      tamperedSlot1MacPkt = none := by
  have hs1p2 : sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt) =
      expectedPkt2 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have ha0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1NodePkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedSlot1NodePkt tamperedSlot1NodeHop0Mac
      (by decide +kernel) (by decide)
  have ha1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt) =
      false :=
    verifyHopMac_eq_false_of_hmac hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt)
      tamperedSlot1NodeHop1Mac (by decide +kernel) (by decide)
  have ha2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt)) = true := by
    rw [hs1p2]
    exact verifyHopMac_eq_true_of_hmac hopKey2 expectedPkt2 hmac_hop2_eq
  have hs2p2_hdr :
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)).header.groupElem =
        expectedPkt2.header.groupElem ∧
      (sphinxPeelHop hL3 hopKey1
          (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)).header.routingInfo =
        expectedPkt2.header.routingInfo :=
    ⟨by decide, funext fun j => slot_eq_of_toList (by fin_cases j <;> decide)
      (by fin_cases j <;> decide)⟩
  have hb0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1MacPkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedSlot1MacPkt tamperedSlot1MacHop0Mac
      (by decide +kernel) (by decide)
  have hb1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt) =
      false :=
    verifyHopMac_eq_false_of_hmac hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)
      tamperedSlot1MacHop1Mac (by decide +kernel) (by decide)
  have hb2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)) = false := by
    refine verifyHopMac_eq_false_of_hmac hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt))
      expectedPkt2.header.mac.bytes.toList ?_ (by decide)
    rw [hs2p2_hdr.1, hs2p2_hdr.2]
    exact hmac_hop2_eq
  refine ⟨ha0, ha1, ?_, ?_, hb0, hb1, ?_, ?_⟩
  · rw [ofFn_peelRouteVerifyMacs_route3, ha0, ha1, ha2]
  · simp only [peelRouteVerified, route3, Matrix.cons_val_zero, ha0, Bool.false_eq_true, ↓reduceIte]
  · rw [ofFn_peelRouteVerifyMacs_route3, hb0, hb1, hb2]
  · simp only [peelRouteVerified, route3, Matrix.cons_val_zero, hb0, Bool.false_eq_true, ↓reduceIte]

/-- Adversarial tamper rejection (4): wrong hop key (`hopKey1` applied at hop 0, or a 1-bit flip
in `hopKey0.macKey`) fails `verifyHopMac`. -/
theorem sphinx_wrong_hop_key_rejected :
    verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt0 = false ∧
    verifyHopMac sphinxHmacMacFn flippedMacKey0 expectedPkt0 = false :=
  ⟨verifyHopMac_eq_false_of_hmac hopKey1 expectedPkt0 wrongKey1Hop0Mac
      (by decide +kernel) (by decide),
   verifyHopMac_eq_false_of_hmac flippedMacKey0 expectedPkt0 flippedKey0Hop0Mac
      (by decide +kernel) (by decide)⟩

/-- Adversarial tamper rejection (5): 1-bit flip in the last byte (byte 19) of
`expectedPkt0.payload` still passes all three header-only `HMAC-SHA-256` checks
(`[true, true, true]`), but avalanches through all three non-additive 4-round Feistel PRPs to
corrupt the leading `0^4` exit integrity prefix (`hasZeroPrefix = false`), so `peelRouteVerified`
rejects the tampered packet with `none`. -/
theorem sphinx_tamper_payload_bitflip_rejected :
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedPayloadPkt) =
      [true, true, true] ∧
    hasZeroPrefix (κ := 4) (m := 16) (peelRoute hL3 route3 tamperedPayloadPkt).payload = false ∧
    peelRouteVerified hL3 sphinxHmacMacFn (hasZeroPrefix (κ := 4) (m := 16)) route3
      tamperedPayloadPkt = none := by
  have hp1_hdr : (sphinxPeelHop hL3 hopKey0 tamperedPayloadPkt).header = expectedPkt1.header :=
    SphinxHeader.ext (by decide)
      (funext fun j => slot_eq_of_toList (by fin_cases j <;> decide) (by fin_cases j <;> decide))
      (xorBytes_eq_of_toList (by decide))
  have hp2_hdr :
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedPayloadPkt)).header =
        expectedPkt2.header :=
    SphinxHeader.ext (by decide)
      (funext fun j => slot_eq_of_toList (by fin_cases j <;> decide) (by fin_cases j <;> decide))
      (xorBytes_eq_of_toList (by decide))
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedPayloadPkt = true :=
    verifyHopMac_eq_true_of_hmac hopKey0 tamperedPayloadPkt hmac_hop0_eq
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedPayloadPkt) =
      true := by
    refine verifyHopMac_eq_true_of_hmac hopKey1 _ ?_
    rw [hp1_hdr]
    exact hmac_hop1_eq
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedPayloadPkt)) = true := by
    refine verifyHopMac_eq_true_of_hmac hopKey2 _ ?_
    rw [hp2_hdr]
    exact hmac_hop2_eq
  have hbad :
      hasZeroPrefix (κ := 4) (m := 16)
        (peelRoute hL3 route3 tamperedPayloadPkt).payload = false := by
    rw [peelRoute_route3]
    decide
  refine ⟨?_, hbad, peelRouteVerified_eq_none_of_bad_exit hL3 sphinxHmacMacFn _ route3 _ hbad⟩
  rw [ofFn_peelRouteVerifyMacs_route3, hv0, hv1, hv2]

/-! ### 6. Distinct-`groupElem` unlinkability and replay separation witnesses -/

/-- Positive distinct-`groupElem` unlinkability witness on honest `wrapOnion` packets over `ZMod 5`
paired with a negative replay-distinguisher witness showing `![p, p]` vs `![p, qPkt]` has strictly
positive `Game.advantage` under `idealSphinxHopDist`. -/
theorem sphinx_distinct_groupElem_and_replay_separation
    (D : (Fin 2 → ZMod 5 × SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5))
      (ZMod 5) (ZMod 5) 2) → Game) :
    let macFn : Unit → ZMod 5 → (Fin 2 → SphinxSlot (ZMod 5) (ZMod 5)) → ZMod 5 :=
      fun _ α r => α + (r 0).node + (r 1).node
    let k0 : SphinxHopKey 5 2 Unit (ZMod 5) (ZMod 5) (ZMod 5) :=
      ⟨1, fun _ => ⟨1, 2⟩, ⟨3, 4⟩, (), Equiv.swap (0 : ZMod 5) 1⟩
    let r : SphinxRoute (ZMod 5) (SphinxHopKey 5 2 Unit (ZMod 5) (ZMod 5) (ZMod 5)) 1 :=
      ⟨![2], ![k0]⟩
    let wA := wrapOnion macFn r ⟨⟨1, fun _ => 0, 1⟩, 0⟩
    let wB := wrapOnion macFn r ⟨⟨2, fun _ => 0, 1⟩, 1⟩
    let Drep : (Fin 2 → ZMod 5 × SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5))
        (ZMod 5) (ZMod 5) 2) → Game :=
      fun out => PMF.pure (decide ((out 0).2.header.groupElem = (out 1).2.header.groupElem))
    Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide)) ![wA, wB] ![wB, wA] D false)
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide)) ![wA, wB] ![wB, wA] D true) = 0 ∧
    0 < Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide))
        ![wA, wA] ![wA, wB] Drep false)
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide))
        ![wA, wA] ![wA, wB] Drep true) := by
  intro macFn k0 r wA wB Drep
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hwA : wA.header.groupElem = 1 := by decide
  have hwB : wB.header.groupElem = 2 := by decide
  have h₀ : ∀ i : Fin 2, ((![wA, wB] : Fin 2 → _) i).header.groupElem ≠ 0 := fun i => by
    fin_cases i
    · change wA.header.groupElem ≠ 0
      rw [hwA]
      exact h1
    · change wB.header.groupElem ≠ 0
      rw [hwB]
      exact h2
  have h₁ : ∀ i : Fin 2, ((![wB, wA] : Fin 2 → _) i).header.groupElem ≠ 0 := fun i => by
    fin_cases i
    · change wB.header.groupElem ≠ 0
      rw [hwB]
      exact h2
    · change wA.header.groupElem ≠ 0
      rw [hwA]
      exact h1
  have hinj₀ : Function.Injective fun i : Fin 2 =>
      ((![wA, wB] : Fin 2 → _) i).header.groupElem := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · change wA.header.groupElem = wB.header.groupElem at hij
      rw [hwA, hwB] at hij
      exact absurd hij h12
    · change wB.header.groupElem = wA.header.groupElem at hij
      rw [hwA, hwB] at hij
      exact absurd hij.symm h12
    · rfl
  have hinj₁ : Function.Injective fun i : Fin 2 =>
      ((![wB, wA] : Fin 2 → _) i).header.groupElem := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · change wB.header.groupElem = wA.header.groupElem at hij
      rw [hwA, hwB] at hij
      exact absurd hij.symm h12
    · change wA.header.groupElem = wB.header.groupElem at hij
      rw [hwA, hwB] at hij
      exact absurd hij h12
    · rfl
  have hne : wA.header.groupElem ≠ wB.header.groupElem := by
    rw [hwA, hwB]
    exact h12
  exact ⟨idealSphinx_onionUnlinkability_advantage_zero
      (by decide) (ZMod.card 5) h₀ h₁ hinj₀ hinj₁ D,
    idealSphinx_replay_advantage_pos (by decide) hne⟩

end CslibFrontierTests.Crypto.Vectors.SphinxOnionVectors
