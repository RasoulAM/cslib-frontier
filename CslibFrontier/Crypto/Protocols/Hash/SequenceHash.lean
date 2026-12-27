/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.ByteString.Format

/-!
# SequenceHash and SequenceMAC Tuple Framing

This module formalizes the `SequenceHash` and `SequenceMAC` double-hash tuple-framing construction
specified in [C2SPSequenceHash] (v1.0.0), Sections "Support functions and general requirements",
"Function indicators", "Header blocks", and "SequenceHash and SequenceMAC specification".

**Model and scope.** The construction is parameterized by a `HashSpec` bundling an arbitrary
byte-oriented hash function `H : List Byte → List Byte`, its block size (or sponge rate) `b` in
bytes, and its output length `L` in bytes. Big-endian 128-bit encoding (`EncodeMSBF`) reuses
`Cslib.Crypto.i2osp 16` directly, and little-endian 128-bit encoding (`encodeLSBF`) is its byte
reversal; values `≥ 2^128` are rejected with `none` per the specification, and `sequenceMAC`
rejects keys shorter than 32 bytes with `none`. Item-sequence framing injectivity (`encodeItems`)
and header domain separation require no assumptions on `H`; full collision extraction requires only
`∀ x, (H.hash x).length = H.digestLen` and `H.digestLen ≤ H.blockSize` (met by every hash function
in the specification's block-size table). This module provides the executable specification and
deterministic collision extractor (`extractSequenceCollision_spec`); canonical probabilistic CRHF,
PRF, and `EUF-CMA` security games and uniform PPT reductions are formalized in
`SequenceHashSecurity.lean`. Optional short-hash warnings and hash-specific aggregate input-length
caps are left to callers.

## Main definitions

* `Cslib.Crypto.Protocols.Hash.SequenceHash.encodeLSBF`: 128-bit little-endian integer encoding
  (`EncodeLSBF`), rejecting inputs `≥ 2^128`.
* `Cslib.Crypto.Protocols.Hash.SequenceHash.pad`: right zero-padding to the smallest positive
  multiple of `b` (`Pad`).
* `Cslib.Crypto.Protocols.Hash.SequenceHash.encodeItem`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.encodeItems`: suffix-length-delimited item and
  item-sequence framing (`Encode`).
* `Cslib.Crypto.Protocols.Hash.SequenceHash.deriveBlock`: HMAC-style key and customization block
  derivation with first-byte XOR tweak (`Derive`).
* `Cslib.Crypto.Protocols.Hash.SequenceHash.FunctionIndicator`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.headerI`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.headerO`: function indicators (`F_SEQMAC = 1`,
  `F_SEQHSH = 2`) and inner/outer domain-separation header blocks (`HeaderI`, `HeaderO`).
* `Cslib.Crypto.Protocols.Hash.SequenceHash.HashSpec`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.innerInput`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.outerInput`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.sequenceFunction`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.sequenceHash`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.sequenceMAC`: full `SequenceFunction`, `SequenceHash`,
  and `SequenceMAC` constructions.
* `Cslib.Crypto.Protocols.Hash.SequenceHash.extractSequenceCollision`: explicit deterministic
  collision extractor mapping colliding `SequenceFunction` inputs to an `H`-collision.

## Main results

* `Cslib.Crypto.Protocols.Hash.SequenceHash.encodeItems_injective`: suffix-length-delimited item
  framing is strictly injective on all sequences of bytestrings shorter than `2^128` bytes.
* `Cslib.Crypto.Protocols.Hash.SequenceHash.headerI_ne_headerO`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.innerInput_ne_outerInput`: inner and outer headers and
  hash inputs are strictly disjoint across all keys, customizers, modes, and item lists.
* `Cslib.Crypto.Protocols.Hash.SequenceHash.innerInput_injective_of_key_le`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.outerInput_injective_of_le`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.sequenceHash_outerInput_ne_sequenceMAC`: framing
  injectivity on one-block keys/customizers and cross-domain separation between `SequenceHash` and
  `SequenceMAC`.
* `Cslib.Crypto.Protocols.Hash.SequenceHash.extractSequenceCollision_spec`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.extractSequenceHashCollision_spec`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.extractSequenceMACCollision_spec`,
  `Cslib.Crypto.Protocols.Hash.SequenceHash.extractSequenceHashMACCollision_spec`: any collision
  in `sequenceFunction`, `sequenceHash`, `sequenceMAC`, or across `sequenceHash`/`sequenceMAC`
  explicitly constructs a collision in the underlying hash function `H`.

## References

* [O. Wright, S. Arciszewski, *SequenceHash and SequenceMAC*, v1.0.0][C2SPSequenceHash],
  Sections "Support functions and general requirements", "Function indicators", "Header blocks",
  "SequenceHash and SequenceMAC specification", and "Worked Examples".
-/

public section

namespace Cslib.Crypto.Protocols.Hash.SequenceHash

open Cslib.Crypto
open scoped Cslib.Crypto.Format

/-! ### 128-bit integer encodings (`EncodeMSBF` and `EncodeLSBF`) -/

/-- Encode a 128-bit unsigned integer as 16 bytes, least-significant byte first (`EncodeLSBF` of
[C2SPSequenceHash]), returning `none` when `2 ^ 128 ≤ n`. Defined as the byte reversal of
`i2osp 16 n` (`EncodeMSBF`). -/
@[expose] def encodeLSBF (n : ℕ) : Option (List Byte) :=
  (i2osp 16 n).map List.reverse

/-- `encodeLSBF n` fails if and only if `2 ^ 128 ≤ n`. -/
@[simp, scoped grind =] theorem encodeLSBF_eq_none_iff {n : ℕ} :
    encodeLSBF n = none ↔ 2 ^ 128 ≤ n := by
  have hpow : (256 : ℕ) ^ 16 = 2 ^ 128 := by decide
  simp only [encodeLSBF, Option.map_eq_none_iff, i2osp_eq_none_iff, hpow]

/-- `encodeLSBF n` succeeds if and only if `n < 2 ^ 128`. -/
@[simp, scoped grind =] theorem encodeLSBF_isSome_iff {n : ℕ} :
    (encodeLSBF n).isSome ↔ n < 2 ^ 128 := by
  have hpow : (256 : ℕ) ^ 16 = 2 ^ 128 := by decide
  simp only [encodeLSBF, Option.isSome_map, i2osp_isSome_iff, hpow]

/-- Every byte list produced by `encodeLSBF` has exact length 16. -/
theorem encodeLSBF_length {n : ℕ} {bs : List Byte} (h : encodeLSBF n = some bs) :
    bs.length = 16 := by
  obtain ⟨msbf, hmsbf, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_reverse, i2osp_length hmsbf]

/-- `encodeLSBF` is injective on successful outputs. -/
theorem encodeLSBF_injective {n₁ n₂ : ℕ} {bs : List Byte}
    (h₁ : encodeLSBF n₁ = some bs) (h₂ : encodeLSBF n₂ = some bs) : n₁ = n₂ := by
  obtain ⟨m₁, hm₁, hr₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨m₂, hm₂, hr₂⟩ := Option.map_eq_some_iff.mp h₂
  have hmeq : m₁ = m₂ := List.reverse_injective (hr₁.trans hr₂.symm)
  exact i2osp_injective hm₁ (hmeq ▸ hm₂)

/-! ### Block zero-padding (`Pad`) -/

/-- Pad a bytestring `x` on the right with zero bytes to the smallest positive multiple of `b`
(`Pad(x, b)` of [C2SPSequenceHash]). An empty input is padded to `b` zero bytes; a non-empty input
whose length is already a multiple of `b` is returned unchanged. -/
@[expose] def pad (b : ℕ) (x : List Byte) : List Byte :=
  if x.isEmpty then List.replicate b 0
  else if x.length % b = 0 then x
  else x ++ List.replicate (b - x.length % b) 0

/-- For `0 < b`, `pad b x` is always non-empty. -/
theorem pad_length_pos {b : ℕ} (hb : 0 < b) (x : List Byte) : 0 < (pad b x).length := by
  unfold pad
  split_ifs with h1 h2
  · simp only [List.length_replicate]
    exact hb
  · exact List.length_pos_iff_ne_nil.mpr (mt List.isEmpty_iff.mpr h1)
  · simp only [List.length_append, List.length_replicate]
    have hpos : 0 < x.length := List.length_pos_of_ne_nil (mt List.isEmpty_iff.mpr h1)
    omega

scoped grind_pattern pad_length_pos => pad b x

/-- For `0 < b`, `(pad b x).length` is a multiple of `b`. -/
theorem pad_length_mod {b : ℕ} (hb : 0 < b) (x : List Byte) : (pad b x).length % b = 0 := by
  unfold pad
  split_ifs with h1 h2
  · simp only [List.length_replicate, Nat.mod_self]
  · exact h2
  · simp only [List.length_append, List.length_replicate]
    have hlt : x.length % b < b := Nat.mod_lt _ hb
    have hsum : x.length + (b - x.length % b) = (x.length / b + 1) * b := by
      have hdm := Nat.div_add_mod x.length b
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    rw [hsum, Nat.mul_mod_left]

/-- For `x.length ≤ b`, `pad b x` has exact length `b`. -/
theorem pad_length_eq_of_le {b : ℕ} {x : List Byte} (hx : x.length ≤ b) :
    (pad b x).length = b := by
  unfold pad
  split_ifs with h1 h2
  · exact List.length_replicate
  · have hpos : 0 < x.length := List.length_pos_of_ne_nil (mt List.isEmpty_iff.mpr h1)
    by_cases hlt : x.length < b
    · rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    · omega
  · simp only [List.length_append, List.length_replicate]
    have hlt : x.length < b := by
      rcases Nat.eq_or_lt_of_le hx with heq | hlt
      · exact absurd (by rw [heq, Nat.mod_self]) h2
      · exact hlt
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- The first `x.length` bytes of `pad b x` always equal `x`. -/
@[simp, scoped grind =] theorem take_pad (b : ℕ) (x : List Byte) :
    (pad b x).take x.length = x := by
  unfold pad
  split_ifs with h1 h2
  · obtain rfl : x = [] := List.isEmpty_iff.mp h1
    rfl
  · exact List.take_length
  · rw [List.take_append_of_le_length le_rfl, List.take_length]

/-- The output length of `pad b` depends only on `b` and the input length. -/
theorem pad_length_eq_of_length_eq {b : ℕ} {x y : List Byte} (h : x.length = y.length) :
    (pad b x).length = (pad b y).length := by
  have heq : x.isEmpty = y.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff,
      ← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h]
  unfold pad
  simp only [heq, h]
  split_ifs <;> simp only [List.length_append, List.length_replicate, h]

/-! ### Suffix-length-delimited item and sequence encoding (`Encode`) -/

/-- Encode a single bytestring `x` shorter than `2^128` bytes by appending `EncodeLSBF(len(x))`
(`Encode(x) = x || EncodeLSBF(len(x))`, [C2SPSequenceHash]). -/
@[expose] def encodeItem (x : List Byte) : Option (List Byte) :=
  (encodeLSBF x.length).map (x ++ ·)

/-- Encode a sequence of bytestrings by concatenating `encodeItem` over every element
([C2SPSequenceHash]). -/
@[expose] def encodeItems : List (List Byte) → Option (List Byte)
  | [] => some []
  | m :: ms => do
    let em ← encodeItem m
    let ems ← encodeItems ms
    return em ++ ems

/-- Encoding the empty sequence yields the empty byte string. -/
@[simp, scoped grind =] theorem encodeItems_nil : encodeItems [] = some [] := rfl

/-- `encodeItem` is injective on successful outputs. -/
theorem encodeItem_injective {x y buf : List Byte}
    (hx : encodeItem x = some buf) (hy : encodeItem y = some buf) : x = y := by
  obtain ⟨lx, hlx, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ly, hly, hxy⟩ := Option.map_eq_some_iff.mp hy
  have hlen : lx.length = ly.length :=
    (encodeLSBF_length hlx).trans (encodeLSBF_length hly).symm
  exact (List.append_inj_left' hxy.symm hlen)

/-- Concatenation law for `encodeItems`: encoding `xs ++ ys` succeeds iff both halves succeed, and
equals the concatenation of their encodings. -/
theorem encodeItems_append (xs ys : List (List Byte)) :
    encodeItems (xs ++ ys) = do
      let exs ← encodeItems xs
      let eys ← encodeItems ys
      return exs ++ eys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, encodeItems]
    cases encodeItems ys <;> rfl
  | cons m ms ih =>
    simp only [List.cons_append, encodeItems, ih]
    cases encodeItem m with
    | none => rfl
    | some em =>
      cases encodeItems ms with
      | none => rfl
      | some ems =>
        cases encodeItems ys with
        | none => rfl
        | some eys => simp [List.append_assoc]

private theorem encodeItems_concat {xs : List (List Byte)} {m buf : List Byte}
    (h : encodeItems (xs ++ [m]) = some buf) :
    ∃ exs, m.length < 256 ^ 16 ∧ encodeItems xs = some exs ∧
      buf = exs ++ (m ++ (natToFixedBytesBE 16 m.length).toList.reverse) := by
  simp only [encodeItems_append, encodeItems, encodeItem, encodeLSBF, Option.bind_eq_bind,
    Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.some.injEq, i2osp_eq_some_iff, List.append_nil] at h
  obtain ⟨exs, hxs, _, ⟨_, ⟨_, ⟨_, ⟨hm, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨exs, hm, hxs, rfl⟩

/-- **Item-Sequence Framing Injectivity**: `encodeItems` is strictly injective on all sequences of
bytestrings shorter than `2^128` bytes. Decoding proceeds uniquely from the right using each item's
trailing 16-byte `EncodeLSBF` length tag. -/
theorem encodeItems_injective {xs ys : List (List Byte)} {buf : List Byte}
    (hx : encodeItems xs = some buf) (hy : encodeItems ys = some buf) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys buf with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys' m =>
      obtain ⟨_, _, _, hbuf⟩ := encodeItems_concat (Option.some.inj hx ▸ hy)
      have := congrArg List.length hbuf
      simp at this
  | append_singleton xs' x ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      obtain ⟨_, _, _, hbuf⟩ := encodeItems_concat (Option.some.inj hy ▸ hx)
      have := congrArg List.length hbuf
      simp at this
    | append_singleton ys' y =>
      obtain ⟨exs, hxlt, hxs', rfl⟩ := encodeItems_concat hx
      obtain ⟨eys, hylt, hys', hbuf⟩ := encodeItems_concat hy
      obtain ⟨hxy, hexs⟩ := (Format.lp 16).encode_append_inj
        (x := ⟨x.reverse, by simpa using hxlt⟩) (y := ⟨y.reverse, by simpa using hylt⟩)
        (r₁ := exs.reverse) (r₂ := eys.reverse)
        (by simpa [List.append_assoc] using congrArg List.reverse hbuf)
      rw [ih hxs' (List.reverse_injective hexs ▸ hys'),
        List.reverse_injective (congrArg Subtype.val hxy)]

/-- `encodeItems` fails if and only if some item has length at least `2^128`. -/
theorem encodeItems_eq_none_iff {items : List (List Byte)} :
    encodeItems items = none ↔ ∃ m ∈ items, 2 ^ 128 ≤ m.length := by
  induction items with
  | nil => simp [encodeItems]
  | cons m ms ih =>
    simp only [encodeItems, List.mem_cons, exists_eq_or_imp]
    cases hm : encodeItem m with
    | none =>
      have hge : 2 ^ 128 ≤ m.length := by
        simpa only [encodeItem, Option.map_eq_none_iff, encodeLSBF_eq_none_iff] using hm
      exact iff_of_true rfl (Or.inl hge)
    | some em =>
      have hlt : ¬ 2 ^ 128 ≤ m.length := by
        have hsome : (encodeLSBF m.length).isSome := by
          obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.mp hm
          simp [h]
        exact Nat.not_le.mpr (encodeLSBF_isSome_iff.mp hsome)
      simp only [hlt, false_or]
      cases hms : encodeItems ms with
      | none =>
        constructor
        · intro _
          exact ih.mp hms
        · intro _
          rfl
      | some ems =>
        constructor
        · intro h
          cases h
        · intro h
          exact absurd (ih.mpr h) (hms ▸ Option.some_ne_none _)

/-! ### Key and customizer block derivation (`Derive`) -/

/-- XOR the first byte of a bytestring with a one-byte tweak `t` (leaving empty strings empty). -/
@[expose] def xorFirstByte (t : Byte) : List Byte → List Byte
  | [] => []
  | b₀ :: rest => xorByte b₀ t :: rest

/-- `xorFirstByte t` preserves byte length. -/
@[simp, scoped grind =] theorem length_xorFirstByte (t : Byte) (bs : List Byte) :
    (xorFirstByte t bs).length = bs.length := by
  cases bs <;> rfl

/-- `xorFirstByte t` is an involution. -/
@[simp, scoped grind =] theorem xorFirstByte_xorFirstByte (t : Byte) (bs : List Byte) :
    xorFirstByte t (xorFirstByte t bs) = bs := by
  cases bs with
  | nil => rfl
  | cons b₀ rest => simp only [xorFirstByte, xorByte_cancel_right]

/-- `xorFirstByte t` is injective. -/
theorem xorFirstByte_injective (t : Byte) : Function.Injective (xorFirstByte t) := fun x y h => by
  have := congrArg (xorFirstByte t) h
  simpa only [xorFirstByte_xorFirstByte] using this

/-- Derive a block-sized key or customizer block (`Derive(I, H, t)` of [C2SPSequenceHash]):
inputs of length `≤ b` are padded directly to `b` bytes; longer inputs are hashed with `H` first
and then padded; finally byte 0 is XORed with `t`. -/
@[expose] def deriveBlock (H : List Byte → List Byte) (b : ℕ) (t : Byte)
    (input : List Byte) : List Byte :=
  xorFirstByte t (if input.length ≤ b then pad b input else pad b (H input))

/-- When `input.length ≤ b` or `(H input).length ≤ b`, `deriveBlock` produces exact length `b`. -/
theorem deriveBlock_length {H : List Byte → List Byte} {b : ℕ}
    (t : Byte) (input : List Byte) (hH : b < input.length → (H input).length ≤ b) :
    (deriveBlock H b t input).length = b := by
  unfold deriveBlock
  rw [length_xorFirstByte]
  split_ifs with hle
  · exact pad_length_eq_of_le hle
  · exact pad_length_eq_of_le (hH (Nat.lt_of_not_le hle))

/-- Equal-length inputs of length `≤ b` producing the same `deriveBlock` are identical. -/
theorem eq_of_deriveBlock_eq_of_le {H : List Byte → List Byte} {b : ℕ} {t : Byte}
    {x y : List Byte} (hlen : x.length = y.length) (hle : x.length ≤ b)
    (h : deriveBlock H b t x = deriveBlock H b t y) : x = y := by
  have hpad := xorFirstByte_injective t h
  have hle' : y.length ≤ b := hlen ▸ hle
  simp only [hle, hle', ↓reduceIte] at hpad
  have htake := congrArg (List.take x.length) hpad
  rw [take_pad, hlen, take_pad] at htake
  exact htake

/-- Inputs longer than `b` producing the same `deriveBlock` collide under `H` (given equal digest
lengths). -/
theorem hash_eq_of_deriveBlock_eq_of_gt {H : List Byte → List Byte} {b : ℕ} {t : Byte}
    {x y : List Byte} (hgtx : b < x.length) (hgty : b < y.length)
    (hHlen : (H x).length = (H y).length)
    (h : deriveBlock H b t x = deriveBlock H b t y) : H x = H y := by
  have hpad := xorFirstByte_injective t h
  have hnot₁ : ¬ x.length ≤ b := Nat.not_le.mpr hgtx
  have hnot₂ : ¬ y.length ≤ b := Nat.not_le.mpr hgty
  simp only [hnot₁, hnot₂, ↓reduceIte] at hpad
  have htake := congrArg (List.take (H x).length) hpad
  rw [take_pad, hHlen, take_pad] at htake
  exact htake

/-! ### Function indicators and header blocks (`HeaderI`, `HeaderO`) -/

/-- Domain-separation function indicators for the `SequenceHash` family ([C2SPSequenceHash],
Section "Function indicators"): `F_SEQMAC = 1` and `F_SEQHSH = 2`. -/
inductive FunctionIndicator where
  /-- Keyed mode `SequenceMAC` (`F_SEQMAC = 1`). -/
  | seqMAC
  /-- Unkeyed mode `SequenceHash` (`F_SEQHSH = 2`). -/
  | seqHash
  deriving @[expose] DecidableEq, Repr

/-- Integer value of a `FunctionIndicator` (`1` for `SequenceMAC`, `2` for `SequenceHash`). -/
@[expose] def FunctionIndicator.code : FunctionIndicator → ℕ
  | .seqMAC => 1
  | .seqHash => 2

/-- Distinct function indicators have distinct integer codes. -/
theorem FunctionIndicator.code_injective : Function.Injective FunctionIndicator.code := by
  intro f₁ f₂ h
  cases f₁ <;> cases f₂ <;> first | rfl | exact absurd h (by decide)

/-- ASCII bytes of `"SEQHSH_I"` (`0x53 45 51 48 53 48 5f 49`). -/
@[expose] def headerIPrefix : List Byte :=
  [0x53, 0x45, 0x51, 0x48, 0x53, 0x48, 0x5f, 0x49]

/-- ASCII bytes of `"SEQHSH_O"` (`0x53 45 51 48 53 48 5f 4f`). -/
@[expose] def headerOPrefix : List Byte :=
  [0x53, 0x45, 0x51, 0x48, 0x53, 0x48, 0x5f, 0x4f]

/-- Inner header block (`HeaderI(b, F, K)` of [C2SPSequenceHash]):
`Pad("SEQHSH_I" || EncodeMSBF(F) || EncodeMSBF(len(K)), b)`. -/
@[expose] def headerI (b : ℕ) (F : FunctionIndicator) (key : List Byte) : Option (List Byte) := do
  let fBytes ← i2osp 16 F.code
  let kBytes ← i2osp 16 key.length
  return pad b (headerIPrefix ++ fBytes ++ kBytes)

/-- Outer header block (`HeaderO(b, F, S, K)` of [C2SPSequenceHash]):
`Pad("SEQHSH_O" || EncodeMSBF(F) || EncodeMSBF(len(S)) || EncodeMSBF(len(K)), b)`. -/
@[expose] def headerO (b : ℕ) (F : FunctionIndicator) (custom key : List Byte) :
    Option (List Byte) := do
  let fBytes ← i2osp 16 F.code
  let sBytes ← i2osp 16 custom.length
  let kBytes ← i2osp 16 key.length
  return pad b (headerOPrefix ++ fBytes ++ sBytes ++ kBytes)

private def funcFmt : Format FunctionIndicator true :=
  Format.comap (.uint 16) (fun F => ⟨F.code, by cases F <;> decide⟩) fun _ _ h =>
    FunctionIndicator.code_injective (congrArg Fin.val h)

private theorem encode_funcFmt (F : FunctionIndicator) :
    funcFmt.encode F = (natToFixedBytesBE 16 F.code).toList := rfl

private def headerIFmt : Format (FunctionIndicator × Fin (2 ^ (8 * 16))) true :=
  Format.const headerIPrefix ▸⧺ funcFmt ⧺ Format.uint 16

private def headerOFmt :
    Format (FunctionIndicator × Fin (2 ^ (8 * 16)) × Fin (2 ^ (8 * 16))) true :=
  Format.const headerOPrefix ▸⧺ funcFmt ⧺ Format.uint 16 ⧺ Format.uint 16

private theorem pad_eq_append (b : ℕ) (x : List Byte) :
    pad b x = x ++ (pad b x).drop x.length := by
  simpa only [take_pad] using (List.take_append_drop x.length (pad b x)).symm

private theorem headerI_parts {b : ℕ} {F : FunctionIndicator} {key h : List Byte}
    (hh : headerI b F key = some h) :
    ∃ hk : key.length < 2 ^ (8 * 16), h = pad b (headerIFmt.encode (F, ⟨key.length, hk⟩)) := by
  simp only [headerI, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, i2osp_eq_some_iff] at hh
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨hk, rfl⟩, rfl⟩ := hh
  exact ⟨hk.trans_eq (Nat.pow_mul 2 8 16).symm,
    by simp [headerIFmt, encode_funcFmt, List.append_assoc]⟩

private theorem headerO_parts {b : ℕ} {F : FunctionIndicator} {custom key h : List Byte}
    (hh : headerO b F custom key = some h) :
    ∃ (hs : custom.length < 2 ^ (8 * 16)) (hk : key.length < 2 ^ (8 * 16)),
      h = pad b (headerOFmt.encode (F, ⟨custom.length, hs⟩, ⟨key.length, hk⟩)) := by
  simp only [headerO, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, i2osp_eq_some_iff] at hh
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨hs, rfl⟩, _, ⟨hk, rfl⟩, rfl⟩ := hh
  exact ⟨hs.trans_eq (Nat.pow_mul 2 8 16).symm, hk.trans_eq (Nat.pow_mul 2 8 16).symm,
    by simp [headerOFmt, encode_funcFmt, List.append_assoc]⟩

/-- **Inner-vs-Outer Header Separation**: `headerI` and `headerO` never agree, because their
leading 8 bytes (`"SEQHSH_I"` vs `"SEQHSH_O"`) differ at byte 7. -/
theorem headerI_ne_headerO {b : ℕ} {F₁ F₂ : FunctionIndicator}
    {key₁ custom key₂ h₁ h₂ : List Byte}
    (hh₁ : headerI b F₁ key₁ = some h₁) (hh₂ : headerO b F₂ custom key₂ = some h₂) :
    h₁ ≠ h₂ := by
  obtain ⟨_, rfl⟩ := headerI_parts hh₁
  obtain ⟨_, _, rfl⟩ := headerO_parts hh₂
  rw [pad_eq_append b (headerIFmt.encode _), pad_eq_append b (headerOFmt.encode _)]
  exact Format.encode_append_ne_of_prefixesDisjoint headerIFmt headerOFmt
    (by decide_prefixes_disjoint [headerIFmt, headerOFmt]) _ _ _ _

/-- `headerI` commits unambiguously to the function indicator `F` and key length `key.length`. -/
theorem headerI_injective {b : ℕ} {F₁ F₂ : FunctionIndicator} {key₁ key₂ h : List Byte}
    (hh₁ : headerI b F₁ key₁ = some h) (hh₂ : headerI b F₂ key₂ = some h) :
    F₁ = F₂ ∧ key₁.length = key₂.length := by
  obtain ⟨_, rfl⟩ := headerI_parts hh₁
  obtain ⟨_, hpad⟩ := headerI_parts hh₂
  have h := (pad_eq_append b _).symm.trans (hpad.trans (pad_eq_append b _))
  simpa using (headerIFmt.encode_append_inj h).1

/-- `headerO` commits unambiguously to `F`, `custom.length`, and `key.length`. -/
theorem headerO_injective {b : ℕ} {F₁ F₂ : FunctionIndicator}
    {custom₁ custom₂ key₁ key₂ h : List Byte}
    (hh₁ : headerO b F₁ custom₁ key₁ = some h) (hh₂ : headerO b F₂ custom₂ key₂ = some h) :
    F₁ = F₂ ∧ custom₁.length = custom₂.length ∧ key₁.length = key₂.length := by
  obtain ⟨_, _, rfl⟩ := headerO_parts hh₁
  obtain ⟨_, _, hpad⟩ := headerO_parts hh₂
  have h := (pad_eq_append b _).symm.trans (hpad.trans (pad_eq_append b _))
  simpa [and_assoc] using (headerOFmt.encode_append_inj h).1

/-! ### `SequenceFunction`, `SequenceHash`, and `SequenceMAC` -/

/-- Specification of the underlying byte-oriented hash function `H` ([C2SPSequenceHash],
Section "Notation and terms"). -/
structure HashSpec where
  /-- The underlying byte-oriented hash function `H`. -/
  hash : List Byte → List Byte
  /-- Block size (or sponge rate) `b` in bytes. -/
  blockSize : ℕ
  /-- Digest output length `L` in bytes. -/
  digestLen : ℕ

/-- Inner hash input of `SequenceFunction` ([C2SPSequenceHash]):
`K_I || HeaderI(b, F, K) || Encode(M_1) || ... || Encode(M_n)`, where
`K_I = Derive(K, H, 0x55)`. Independent of the customization string `S`. -/
@[expose] def innerInput (H : HashSpec) (key : List Byte) (F : FunctionIndicator)
    (items : List (List Byte)) : Option (List Byte) := do
  let hdrI ← headerI H.blockSize F key
  let enc ← encodeItems items
  return deriveBlock H.hash H.blockSize 0x55 key ++ hdrI ++ enc

/-- Outer hash input of `SequenceFunction` ([C2SPSequenceHash]):
`K_O || HeaderO(b, F, S, K) || S' || EncodeMSBF(n) || EncodeMSBF(L) || H(innerInput)`, where
`K_O = Derive(K, H, 0xaa)` and `S' = Derive(S, H, 0x00)`. -/
@[expose] def outerInput (H : HashSpec) (key custom : List Byte) (F : FunctionIndicator)
    (items : List (List Byte)) : Option (List Byte) := do
  let hdrO ← headerO H.blockSize F custom key
  let nBytes ← i2osp 16 items.length
  let lBytes ← i2osp 16 H.digestLen
  let inner ← innerInput H key F items
  let kO := deriveBlock H.hash H.blockSize 0xaa key
  let s' := deriveBlock H.hash H.blockSize 0x00 custom
  return kO ++ hdrO ++ s' ++ nBytes ++ lBytes ++ H.hash inner

/-- Generalized `SequenceFunction(H, K, S, F; M_1, ..., M_n)` ([C2SPSequenceHash]). -/
@[expose] def sequenceFunction (H : HashSpec) (key custom : List Byte) (F : FunctionIndicator)
    (items : List (List Byte)) : Option (List Byte) :=
  (outerInput H key custom F items).map H.hash

/-- `SequenceHash(H, S; M_1, ..., M_n) = SequenceFunction(H, '', S, F_SEQHSH; M_1, ..., M_n)`
([C2SPSequenceHash]). -/
@[expose] def sequenceHash (H : HashSpec) (custom : List Byte) (items : List (List Byte)) :
    Option (List Byte) :=
  sequenceFunction H [] custom .seqHash items

/-- `SequenceMAC(H, K, S; M_1, ..., M_n) = SequenceFunction(H, K, S, F_SEQMAC; M_1, ..., M_n)`
when `32 ≤ K.length`, and `none` when `K.length < 32` ([C2SPSequenceHash]). -/
@[expose] def sequenceMAC (H : HashSpec) (key custom : List Byte) (items : List (List Byte)) :
    Option (List Byte) :=
  if key.length < 32 then none else sequenceFunction H key custom .seqMAC items

/-- `sequenceMAC` rejects keys shorter than 32 bytes with `none`. -/
@[simp, scoped grind =] theorem sequenceMAC_eq_none_of_lt {H : HashSpec} {key custom : List Byte}
    {items : List (List Byte)} (hlt : key.length < 32) :
    sequenceMAC H key custom items = none := by
  simp only [sequenceMAC, hlt, ↓reduceIte]

private theorem innerInput_parts {H : HashSpec} {key : List Byte} {F : FunctionIndicator}
    {items : List (List Byte)} {buf : List Byte} (h : innerInput H key F items = some buf) :
    ∃ hdrI enc, headerI H.blockSize F key = some hdrI ∧ encodeItems items = some enc ∧
      buf = deriveBlock H.hash H.blockSize 0x55 key ++ hdrI ++ enc := by
  simp only [innerInput, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨hdrI, hh, enc, he, rfl⟩ := h
  exact ⟨hdrI, enc, hh, he, rfl⟩

private theorem outerInput_parts {H : HashSpec} {key custom : List Byte} {F : FunctionIndicator}
    {items : List (List Byte)} {buf : List Byte}
    (h : outerInput H key custom F items = some buf) :
    ∃ hdrO inner, items.length < 2 ^ (8 * 16) ∧ H.digestLen < 2 ^ (8 * 16) ∧
      headerO H.blockSize F custom key = some hdrO ∧
      innerInput H key F items = some inner ∧
      buf = deriveBlock H.hash H.blockSize 0xaa key ++ hdrO ++
        deriveBlock H.hash H.blockSize 0x00 custom ++
        (natToFixedBytesBE 16 items.length).toList ++
        (natToFixedBytesBE 16 H.digestLen).toList ++ H.hash inner := by
  simp only [outerInput, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, i2osp_eq_some_iff] at h
  obtain ⟨hdrO, hh, _, ⟨hn, rfl⟩, _, ⟨hl, rfl⟩, inner, hi, rfl⟩ := h
  exact ⟨hdrO, inner, hn.trans_eq (Nat.pow_mul 2 8 16).symm,
    hl.trans_eq (Nat.pow_mul 2 8 16).symm, hh, hi, rfl⟩

/-! ### Framing injectivity and domain separation -/

/-- **Inner-vs-Outer Input Disjointness**: whenever `H`-digests fit in one block, no `innerInput`
can ever equal an `outerInput` (even for arbitrary keys, customizers, modes, and item sequences),
because the 8 bytes at offset `H.blockSize` are `"SEQHSH_I"` vs `"SEQHSH_O"`. -/
theorem innerInput_ne_outerInput {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key₁ key₂ custom : List Byte} {F₁ F₂ : FunctionIndicator}
    {items₁ items₂ : List (List Byte)} {b₁ b₂ : List Byte}
    (h₁ : innerInput H key₁ F₁ items₁ = some b₁)
    (h₂ : outerInput H key₂ custom F₂ items₂ = some b₂) : b₁ ≠ b₂ := by
  obtain ⟨_, _, hhI, _, rfl⟩ := innerInput_parts h₁
  obtain ⟨_, _, _, _, hhO, _, rfl⟩ := outerInput_parts h₂
  obtain ⟨_, rfl⟩ := headerI_parts hhI
  obtain ⟨_, _, rfl⟩ := headerO_parts hhO
  intro heq
  simp only [List.append_assoc] at heq
  have hrest := List.append_inj_right heq
    ((deriveBlock_length 0x55 key₁ fun _ => hHle _).trans
      (deriveBlock_length 0xaa key₂ fun _ => hHle _).symm)
  rw [pad_eq_append _ (headerIFmt.encode _), pad_eq_append _ (headerOFmt.encode _),
    List.append_assoc, List.append_assoc] at hrest
  exact Format.encode_append_ne_of_prefixesDisjoint headerIFmt headerOFmt
    (by decide_prefixes_disjoint [headerIFmt, headerOFmt]) _ _ _ _ hrest

/-- Componentwise decomposition of equal `innerInput` byte buffers. -/
private theorem innerInput_eq_components {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key₁ key₂ : List Byte} {F₁ F₂ : FunctionIndicator}
    {items₁ items₂ : List (List Byte)} {buf : List Byte}
    (h₁ : innerInput H key₁ F₁ items₁ = some buf)
    (h₂ : innerInput H key₂ F₂ items₂ = some buf) :
    deriveBlock H.hash H.blockSize 0x55 key₁ = deriveBlock H.hash H.blockSize 0x55 key₂ ∧
    F₁ = F₂ ∧ key₁.length = key₂.length ∧ items₁ = items₂ := by
  obtain ⟨_, _, hh₁, he₁, rfl⟩ := innerInput_parts h₁
  obtain ⟨_, _, hh₂, he₂, hbuf⟩ := innerInput_parts h₂
  obtain ⟨_, rfl⟩ := headerI_parts hh₁
  obtain ⟨_, rfl⟩ := headerI_parts hh₂
  simp only [List.append_assoc] at hbuf
  obtain ⟨hk_eq, hrest⟩ := List.append_inj hbuf
    ((deriveBlock_length 0x55 key₁ fun _ => hHle _).trans
      (deriveBlock_length 0x55 key₂ fun _ => hHle _).symm)
  obtain ⟨hhdr_eq, henc_eq⟩ := List.append_inj hrest
    (pad_length_eq_of_length_eq (by simp [headerIFmt, encode_funcFmt]))
  obtain ⟨hF, hklen⟩ := headerI_injective hh₁ (hh₂.trans (congrArg some hhdr_eq.symm))
  exact ⟨hk_eq, hF, hklen, encodeItems_injective he₁ (henc_eq ▸ he₂)⟩

/-- **Inner Framing Injectivity (one-block keys)**: when `key₁.length ≤ H.blockSize`, `innerInput`
uniquely determines `(key, F, items)`. In particular, for `SequenceHash` (`key = []`), `innerInput`
uniquely determines `items` unconditionally. -/
theorem innerInput_injective_of_key_le {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key₁ key₂ : List Byte} {F₁ F₂ : FunctionIndicator}
    {items₁ items₂ : List (List Byte)} {buf : List Byte} (hkey : key₁.length ≤ H.blockSize)
    (h₁ : innerInput H key₁ F₁ items₁ = some buf)
    (h₂ : innerInput H key₂ F₂ items₂ = some buf) :
    key₁ = key₂ ∧ F₁ = F₂ ∧ items₁ = items₂ := by
  obtain ⟨hk_eq, hF, hklen, hitems⟩ := innerInput_eq_components hHle h₁ h₂
  exact ⟨eq_of_deriveBlock_eq_of_le hklen hkey hk_eq, hF, hitems⟩

/-- Componentwise decomposition of equal `outerInput` byte buffers. -/
private theorem outerInput_eq_components {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key₁ key₂ custom₁ custom₂ : List Byte} {F₁ F₂ : FunctionIndicator}
    {items₁ items₂ : List (List Byte)} {buf : List Byte}
    (h₁ : outerInput H key₁ custom₁ F₁ items₁ = some buf)
    (h₂ : outerInput H key₂ custom₂ F₂ items₂ = some buf) :
    ∃ inner₁ inner₂,
      innerInput H key₁ F₁ items₁ = some inner₁ ∧
      innerInput H key₂ F₂ items₂ = some inner₂ ∧
      deriveBlock H.hash H.blockSize 0xaa key₁ = deriveBlock H.hash H.blockSize 0xaa key₂ ∧
      deriveBlock H.hash H.blockSize 0x00 custom₁ =
        deriveBlock H.hash H.blockSize 0x00 custom₂ ∧
      F₁ = F₂ ∧ custom₁.length = custom₂.length ∧ key₁.length = key₂.length ∧
      items₁.length = items₂.length ∧ H.hash inner₁ = H.hash inner₂ := by
  obtain ⟨_, inn₁, hn₁, hl₁, hh₁, hi₁, rfl⟩ := outerInput_parts h₁
  obtain ⟨_, inn₂, hn₂, hl₂, hh₂, hi₂, hbuf⟩ := outerInput_parts h₂
  obtain ⟨_, _, rfl⟩ := headerO_parts hh₁
  obtain ⟨_, _, rfl⟩ := headerO_parts hh₂
  simp only [List.append_assoc] at hbuf
  obtain ⟨hk_eq, r₁⟩ := List.append_inj hbuf
    ((deriveBlock_length 0xaa key₁ fun _ => hHle _).trans
      (deriveBlock_length 0xaa key₂ fun _ => hHle _).symm)
  obtain ⟨hhdr_eq, r₂⟩ := List.append_inj r₁
    (pad_length_eq_of_length_eq (by simp [headerOFmt, encode_funcFmt]))
  obtain ⟨hs_eq, r₃⟩ := List.append_inj r₂
    ((deriveBlock_length 0x00 custom₁ fun _ => hHle _).trans
      (deriveBlock_length 0x00 custom₂ fun _ => hHle _).symm)
  have htail := (Format.uint 16 ⧺ Format.uint 16 ⧺ Format.rawTail).encode_injective
    (a₁ := (⟨items₁.length, hn₁⟩, ⟨H.digestLen, hl₁⟩, H.hash inn₁))
    (a₂ := (⟨items₂.length, hn₂⟩, ⟨H.digestLen, hl₂⟩, H.hash inn₂)) r₃
  simp only [Prod.mk.injEq, Fin.mk.injEq] at htail
  obtain ⟨hn_eq, _, hH_eq⟩ := htail
  obtain ⟨hF, hslen, hklen⟩ := headerO_injective hh₁ (hh₂.trans (congrArg some hhdr_eq.symm))
  exact ⟨inn₁, inn₂, hi₁, hi₂, hk_eq, hs_eq, hF, hslen, hklen, hn_eq, hH_eq⟩

/-- **Outer Framing Injectivity (one-block keys and customizers)**: when `key₁.length ≤ H.blockSize`
and `custom₁.length ≤ H.blockSize`, equal `outerInput` buffers force identical `(key, custom, F)`,
identical item count, and colliding inner hashes `H.hash inner₁ = H.hash inner₂`. -/
theorem outerInput_injective_of_le {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key₁ key₂ custom₁ custom₂ : List Byte} {F₁ F₂ : FunctionIndicator}
    {items₁ items₂ : List (List Byte)} {buf : List Byte}
    (hkey : key₁.length ≤ H.blockSize) (hcustom : custom₁.length ≤ H.blockSize)
    (h₁ : outerInput H key₁ custom₁ F₁ items₁ = some buf)
    (h₂ : outerInput H key₂ custom₂ F₂ items₂ = some buf) :
    key₁ = key₂ ∧ custom₁ = custom₂ ∧ F₁ = F₂ ∧ items₁.length = items₂.length ∧
      ∃ inner₁ inner₂, innerInput H key₁ F₁ items₁ = some inner₁ ∧
        innerInput H key₂ F₂ items₂ = some inner₂ ∧ H.hash inner₁ = H.hash inner₂ := by
  obtain ⟨inn₁, inn₂, hi₁, hi₂, hk_eq, hs_eq, hF, hslen, hklen, hnlen, hH_eq⟩ :=
    outerInput_eq_components hHle h₁ h₂
  exact ⟨eq_of_deriveBlock_eq_of_le hklen hkey hk_eq,
    eq_of_deriveBlock_eq_of_le hslen hcustom hs_eq, hF, hnlen, inn₁, inn₂, hi₁, hi₂, hH_eq⟩

/-- **Cross-Mode Domain Separation (`SequenceHash` vs `SequenceMAC`)**: the outer hash input of
`SequenceHash` never equals the outer hash input of `SequenceMAC`, for any key, customizers, or
item sequences. -/
theorem sequenceHash_outerInput_ne_sequenceMAC {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key custom₁ custom₂ : List Byte} {items₁ items₂ : List (List Byte)} {b₁ b₂ : List Byte}
    (h₁ : outerInput H [] custom₁ .seqHash items₁ = some b₁)
    (h₂ : outerInput H key custom₂ .seqMAC items₂ = some b₂) : b₁ ≠ b₂ := by
  intro heq
  obtain ⟨_, _, _, _, _, _, hF, _, _, _, _⟩ := outerInput_eq_components hHle h₁ (heq ▸ h₂)
  exact FunctionIndicator.noConfusion hF

/-! ### Explicit deterministic CRHF collision extraction -/

/-- Deterministically extract an `H`-collision `(x₁, x₂)` from two colliding `SequenceFunction`
inputs `(key₁, custom₁, F₁, items₁)` and `(key₂, custom₂, F₂, items₂)` (handling arbitrary key
and customizer lengths, including inputs longer than `H.blockSize`). -/
@[expose] def extractSequenceCollision (H : HashSpec)
    (key₁ custom₁ : List Byte) (F₁ : FunctionIndicator) (items₁ : List (List Byte))
    (key₂ custom₂ : List Byte) (F₂ : FunctionIndicator) (items₂ : List (List Byte)) :
    List Byte × List Byte :=
  match outerInput H key₁ custom₁ F₁ items₁, outerInput H key₂ custom₂ F₂ items₂ with
  | some out₁, some out₂ =>
    if out₁ ≠ out₂ then (out₁, out₂)
    else if key₁ ≠ key₂ then (key₁, key₂)
    else if custom₁ ≠ custom₂ then (custom₁, custom₂)
    else
      match innerInput H key₁ F₁ items₁, innerInput H key₂ F₂ items₂ with
      | some in₁, some in₂ => (in₁, in₂)
      | _, _ => ([], [])
  | _, _ => ([], [])

/-- **CRHF Collision Transfer for `SequenceFunction`**: whenever `H` maps every input to an
`H.digestLen`-byte digest with `H.digestLen ≤ H.blockSize`, any two distinct
`(key, custom, F, items)` inputs producing the same `sequenceFunction` output explicitly yield a
collision `(x₁, x₂)` with `x₁ ≠ x₂ ∧ H.hash x₁ = H.hash x₂`. -/
theorem extractSequenceCollision_spec {H : HashSpec}
    (hHlen : ∀ x, (H.hash x).length = H.digestLen)
    (hLb : H.digestLen ≤ H.blockSize)
    {key₁ key₂ custom₁ custom₂ : List Byte} {F₁ F₂ : FunctionIndicator}
    {items₁ items₂ : List (List Byte)} {d : List Byte}
    (hne : (key₁, custom₁, F₁, items₁) ≠ (key₂, custom₂, F₂, items₂))
    (h₁ : sequenceFunction H key₁ custom₁ F₁ items₁ = some d)
    (h₂ : sequenceFunction H key₂ custom₂ F₂ items₂ = some d) :
    let p := extractSequenceCollision H key₁ custom₁ F₁ items₁ key₂ custom₂ F₂ items₂
    p.1 ≠ p.2 ∧ H.hash p.1 = H.hash p.2 := by
  have hHle : ∀ x, (H.hash x).length ≤ H.blockSize := fun x => (hHlen x).le.trans hLb
  obtain ⟨out₁, hout₁, hd₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨out₂, hout₂, hd₂⟩ := Option.map_eq_some_iff.mp h₂
  unfold extractSequenceCollision
  rw [hout₁, hout₂]
  dsimp only
  split_ifs with hout hk hs
  · exact ⟨hout, hd₁.trans hd₂.symm⟩
  · obtain rfl : out₁ = out₂ := Classical.not_not.mp hout
    obtain ⟨_, _, _, _, hk_eq, _, _, _, hklen, _, _⟩ :=
      outerInput_eq_components hHle hout₁ hout₂
    have hgt : H.blockSize < key₁.length := Nat.lt_of_not_le fun hle =>
      hk (eq_of_deriveBlock_eq_of_le hklen hle hk_eq)
    exact ⟨hk, hash_eq_of_deriveBlock_eq_of_gt hgt (hklen ▸ hgt)
      ((hHlen key₁).trans (hHlen key₂).symm) hk_eq⟩
  · obtain rfl : out₁ = out₂ := Classical.not_not.mp hout
    obtain ⟨_, _, _, _, _, hs_eq, _, hslen, _, _, _⟩ :=
      outerInput_eq_components hHle hout₁ hout₂
    have hgt : H.blockSize < custom₁.length := Nat.lt_of_not_le fun hle =>
      hs (eq_of_deriveBlock_eq_of_le hslen hle hs_eq)
    exact ⟨hs, hash_eq_of_deriveBlock_eq_of_gt hgt (hslen ▸ hgt)
      ((hHlen custom₁).trans (hHlen custom₂).symm) hs_eq⟩
  · obtain rfl : out₁ = out₂ := Classical.not_not.mp hout
    obtain rfl : key₁ = key₂ := Classical.not_not.mp hk
    obtain rfl : custom₁ = custom₂ := Classical.not_not.mp hs
    obtain ⟨in₁, in₂, hi₁, hi₂, _, _, hF, _, _, _, hH_in⟩ :=
      outerInput_eq_components hHle hout₁ hout₂
    subst hF
    rw [hi₁, hi₂]
    dsimp only
    have hitems_ne : items₁ ≠ items₂ := fun heq => hne (by rw [heq])
    refine ⟨fun hin_eq => hitems_ne ?_, hH_in⟩
    exact (innerInput_eq_components hHle hi₁ (hin_eq ▸ hi₂)).2.2.2

/-- **CRHF Collision Transfer for `SequenceHash`**: any collision between distinct
`(custom, items)` pairs under `sequenceHash H` explicitly yields an `H`-collision. -/
theorem extractSequenceHashCollision_spec {H : HashSpec}
    (hHlen : ∀ x, (H.hash x).length = H.digestLen)
    (hLb : H.digestLen ≤ H.blockSize)
    {custom₁ custom₂ : List Byte} {items₁ items₂ : List (List Byte)} {d : List Byte}
    (hne : (custom₁, items₁) ≠ (custom₂, items₂))
    (h₁ : sequenceHash H custom₁ items₁ = some d)
    (h₂ : sequenceHash H custom₂ items₂ = some d) :
    let p := extractSequenceCollision H [] custom₁ .seqHash items₁ [] custom₂ .seqHash items₂
    p.1 ≠ p.2 ∧ H.hash p.1 = H.hash p.2 :=
  extractSequenceCollision_spec hHlen hLb
    (fun h => hne <| by
      have h' := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).2)
    h₁ h₂

/-- **CRHF Collision Transfer for `SequenceMAC`**: any collision between distinct
`(key, custom, items)` triples under `sequenceMAC H` explicitly yields an `H`-collision. -/
theorem extractSequenceMACCollision_spec {H : HashSpec}
    (hHlen : ∀ x, (H.hash x).length = H.digestLen)
    (hLb : H.digestLen ≤ H.blockSize)
    {key₁ key₂ custom₁ custom₂ : List Byte} {items₁ items₂ : List (List Byte)} {d : List Byte}
    (hne : (key₁, custom₁, items₁) ≠ (key₂, custom₂, items₂))
    (h₁ : sequenceMAC H key₁ custom₁ items₁ = some d)
    (h₂ : sequenceMAC H key₂ custom₂ items₂ = some d) :
    let p := extractSequenceCollision H key₁ custom₁ .seqMAC items₁ key₂ custom₂ .seqMAC items₂
    p.1 ≠ p.2 ∧ H.hash p.1 = H.hash p.2 := by
  have hk₁ : ¬ key₁.length < 32 := by
    intro hlt
    rw [sequenceMAC_eq_none_of_lt hlt] at h₁
    cases h₁
  have hk₂ : ¬ key₂.length < 32 := by
    intro hlt
    rw [sequenceMAC_eq_none_of_lt hlt] at h₂
    cases h₂
  simp only [sequenceMAC, hk₁, hk₂, ↓reduceIte] at h₁ h₂
  exact extractSequenceCollision_spec hHlen hLb
    (fun h => hne <| by
      obtain ⟨rfl, hrest⟩ := Prod.mk.inj h
      obtain ⟨rfl, hrest'⟩ := Prod.mk.inj hrest
      obtain ⟨_, rfl⟩ := Prod.mk.inj hrest'
      rfl)
    h₁ h₂

/-- **Cross-Mode CRHF Collision Transfer (`SequenceHash` vs `SequenceMAC`)**: whenever every
`H`-digest fits in one block (`≤ H.blockSize`), a `sequenceHash` digest matching a `sequenceMAC`
digest explicitly yields an `H`-collision directly from outer-input domain separation. -/
theorem extractSequenceHashMACCollision_spec {H : HashSpec}
    (hHle : ∀ x, (H.hash x).length ≤ H.blockSize)
    {key custom₁ custom₂ : List Byte} {items₁ items₂ : List (List Byte)} {d : List Byte}
    (h₁ : sequenceHash H custom₁ items₁ = some d)
    (h₂ : sequenceMAC H key custom₂ items₂ = some d) :
    let p := extractSequenceCollision H [] custom₁ .seqHash items₁ key custom₂ .seqMAC items₂
    p.1 ≠ p.2 ∧ H.hash p.1 = H.hash p.2 := by
  have hk : ¬ key.length < 32 := by
    intro hlt
    rw [sequenceMAC_eq_none_of_lt hlt] at h₂
    cases h₂
  simp only [sequenceMAC, hk, ↓reduceIte] at h₂
  obtain ⟨out₁, hout₁, hd₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨out₂, hout₂, hd₂⟩ := Option.map_eq_some_iff.mp h₂
  have hne : out₁ ≠ out₂ := sequenceHash_outerInput_ne_sequenceMAC hHle hout₁ hout₂
  unfold extractSequenceCollision
  rw [hout₁, hout₂]
  simp only [eq_true hne, ↓reduceIte]
  exact ⟨trivial, hd₁.trans hd₂.symm⟩

/-! ### Specification test vectors and boundary witnesses ([C2SPSequenceHash]) -/

-- `EncodeMSBF` and `EncodeLSBF` examples ([C2SPSequenceHash], `EncodeMSBF`/`EncodeLSBF`).
private example :
    i2osp 16 0 = some (List.replicate 16 0x00) ∧
    i2osp 16 1 = some (List.replicate 15 0x00 ++ [0x01]) ∧
    i2osp 16 170141183460469231731687303715884105728 =
      some (0x80 :: List.replicate 15 0x00) ∧
    i2osp 16 82056233853955569762636142348112307994 =
      some [0x3d, 0xbb, 0x74, 0xae, 0xac, 0x45, 0x74, 0x7d,
            0x1c, 0x1a, 0x44, 0x91, 0x52, 0x19, 0x27, 0x1a] ∧
    i2osp 16 340282366920938463463374607431768211456 = none ∧
    encodeLSBF 0 = some (List.replicate 16 0x00) ∧
    encodeLSBF 1 = some (0x01 :: List.replicate 15 0x00) ∧
    encodeLSBF 170141183460469231731687303715884105728 =
      some (List.replicate 15 0x00 ++ [0x80]) ∧
    encodeLSBF 82056233853955569762636142348112307994 =
      some [0x1a, 0x27, 0x19, 0x52, 0x91, 0x44, 0x1a, 0x1c,
            0x7d, 0x74, 0x45, 0xac, 0xae, 0x74, 0xbb, 0x3d] ∧
    encodeLSBF 340282366920938463463374607431768211456 = none := by
  decide

-- `Pad`, `Encode`, and ambiguity-rejection witnesses ([C2SPSequenceHash], `Pad`/`Encode`).
private example :
    pad 64 [] = List.replicate 64 0x00 ∧
    pad 64 [0x4a, 0x4a, 0x4a] = [0x4a, 0x4a, 0x4a] ++ List.replicate 61 0x00 ∧
    pad 64 (List.replicate 64 0x57) = List.replicate 64 0x57 ∧
    pad 64 (List.replicate 65 0x57) = List.replicate 65 0x57 ++ List.replicate 63 0x00 ∧
    encodeItem [] = some (List.replicate 16 0x00) ∧
    encodeItem [0x41, 0x41, 0x41] = some ([0x41, 0x41, 0x41, 0x03] ++ List.replicate 15 0x00) ∧
    encodeItems [] ≠ encodeItems [[]] ∧
    encodeItems [[0x01, 0x02]] ≠ encodeItems [[0x01], [0x02]] := by
  decide

-- Worked Example 1 (`SequenceHash`) intermediate blocks and `SequenceMAC` short-key rejection.
private example :
    let toyH : HashSpec := ⟨fun _ => List.replicate 32 0xab, 64, 32⟩
    deriveBlock toyH.hash 64 0x55 [] = 0x55 :: List.replicate 63 0x00 ∧
    deriveBlock toyH.hash 64 0xaa [] = 0xaa :: List.replicate 63 0x00 ∧
    deriveBlock toyH.hash 64 0x00 [] = List.replicate 64 0x00 ∧
    deriveBlock toyH.hash 64 0xff (List.replicate 64 0x57) =
      0xa8 :: List.replicate 63 0x57 ∧
    headerI 64 .seqHash [] = some
      (headerIPrefix ++ List.replicate 15 0x00 ++ [0x02] ++ List.replicate 40 0x00) ∧
    headerO 64 .seqHash [] [] = some
      (headerOPrefix ++ List.replicate 15 0x00 ++ [0x02] ++ List.replicate 40 0x00) ∧
    sequenceMAC toyH (List.replicate 31 0x27) [] [] = none ∧
    (sequenceMAC toyH (List.replicate 32 0x27) [0x00, 0x00, 0x00, 0x00] [[0x01]]).isSome = true ∧
    -- Distinct customization strings produce distinct outer inputs (`S = ""` vs `00000000`).
    outerInput toyH [] [] .seqHash [[0x01]] ≠
      outerInput toyH [] [0x00, 0x00, 0x00, 0x00] .seqHash [[0x01]] := by
  decide

-- Worked Example 2 `HeaderO` (`len(S) = 4 ≠ 32 = len(K)`), >blockSize `Derive`, and extraction.
private example :
    let toyH : HashSpec := ⟨fun _ => List.replicate 32 0xab, 64, 32⟩
    headerO 64 .seqMAC (List.replicate 4 0x00) (List.replicate 32 0x27) = some
      (headerOPrefix ++ List.replicate 15 0x00 ++ [0x01] ++
        List.replicate 15 0x00 ++ [0x04] ++ List.replicate 15 0x00 ++ [0x20] ++
        List.replicate 8 0x00) ∧
    deriveBlock toyH.hash 64 0x55 (List.replicate 65 0x11) =
      0xfe :: List.replicate 31 0xab ++ List.replicate 32 0x00 := by
  decide

private example :
    let smallH : HashSpec := ⟨fun _ => [0xab, 0xcd], 8, 2⟩
    let longKey₁ := List.replicate 33 0x11
    let longKey₂ := List.replicate 33 0x22
    let pItem := extractSequenceCollision smallH [] [] .seqHash [[0x01]] [] [] .seqHash [[0x02]]
    let pLongKey :=
      extractSequenceCollision smallH longKey₁ [] .seqMAC [[0x01]] longKey₂ [] .seqMAC [[0x01]]
    pItem.1 ≠ pItem.2 ∧ smallH.hash pItem.1 = smallH.hash pItem.2 ∧
    pLongKey = (longKey₁, longKey₂) ∧
    pLongKey.1 ≠ pLongKey.2 ∧ smallH.hash pLongKey.1 = smallH.hash pLongKey.2 := by
  decide

end Cslib.Crypto.Protocols.Hash.SequenceHash
