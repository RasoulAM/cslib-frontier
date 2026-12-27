/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.ByteString.Registry

/-!
# Tests for `ByteString.Format` and `ByteString.Registry`

Exercises the exported `module` API (without `import all`) of
`CslibFrontier.Crypto.Primitives.ByteString.Format` and
`CslibFrontier.Crypto.Primitives.ByteString.Registry` on compile-time rejections, boundary and
negative witnesses, `decide_prefixes_disjoint` with free payload parameters, a 20-tag sorted
`DstRegistry`, and `simp` / `scoped grind` automation:

* `#guard_msgs (error)` rejections when placing a `pf = false` format (`rawTail` or a tagged
  `rawTail`) on the left of `Format.seq`, and when passing NUL or non-ASCII strings to
  `Format.dstStr`.
* `isNulFreeAsciiStr` boundary checks alongside concrete modulo-256 `asciiBytes` wraparound
  collisions.
* Concrete collision witnesses for unframed ASCII concatenation and unframed trailing payloads,
  plus zero-width (`uint 0`, `lp 0`, `const []`) and big-endian `u16`/`u32`/`u64` byte vectors.
* `decide_prefixes_disjoint` positive and negative tests, including formats with free payload-width
  parameters.
* A 20-tag sorted `DstRegistry` verified by `decide +kernel`, `DstRegistry.ne_of_mem_ne` on entries
  sharing a `name`, and negative witnesses for unsorted, duplicate, and proper-prefix tag lists.
* `@[simp, scoped grind =]` and `scoped grind_pattern` automation tests.
-/

public section

namespace CslibFrontierTests.Crypto.ByteStringFormat

open Cslib.Crypto
open scoped Cslib.Crypto.Format Cslib.Crypto.DstRegistry

/-! ### Compile-time rejection of non-prefix-free left-hand sides -/

/-- Tagged format ending in an unframed `rawTail` (`pf = false`). -/
def rawTaggedFmt : Format (List Byte) false :=
  Format.dstStr "EXPROTO-v1-raw" ▸⧺ Format.rawTail

/--
error: Application type mismatch: The argument
  Format.rawTail
has type
  Format (List Byte) false
but is expected to have type
  Format (List Byte) true
in the application
  Format.rawTail.seq
-/
#guard_msgs (error) in
example : Format (List Byte × LpBytes 2) true :=
  Format.seq Format.rawTail (Format.lp 2)

/--
error: Application type mismatch: The argument
  rawTaggedFmt
has type
  Format (List Byte) false
but is expected to have type
  Format (List Byte) true
in the application
  rawTaggedFmt.seq
-/
#guard_msgs (error) in
example : Format (List Byte × Byte) true :=
  rawTaggedFmt ⧺ Format.byte

/-! ### Pre-truncation `isNulFreeAsciiStr` checks and `asciiBytes` wraparound -/

/-- `isNulFreeAsciiStr` accepts empty and boundary 7-bit non-NUL ASCII and rejects NUL, `0x80`, and
code points above 255 that wrap into NUL or ASCII under `asciiBytes`. -/
theorem isNulFreeAsciiStr_boundaries :
    isNulFreeAsciiStr "" = true ∧
    isNulFreeAsciiStr "\x01\x7f" = true ∧
    isNulFreeAsciiStr "EXPROTO-v1" = true ∧
    isNulFreeAsciiStr "EXPROTO-\x00" = false ∧
    isNulFreeAsciiStr "EXPROTO-\u0080" = false ∧
    isNulFreeAsciiStr "EXPROTO-\u0100" = false ∧
    isNulFreeAsciiStr "EXPROTO-\u0141" = false ∧
    isNulFreeAsciiStr "EXPROTO-\u8000" = false := by
  decide +kernel

/-- Without `isNulFreeAsciiStr`, `asciiBytes` silently collapses `U+0141` to `'A'` and `U+8000` to
NUL (`0x00`). -/
theorem asciiBytes_wraparound_collisions :
    asciiBytes "EXPROTO-\u0141" = asciiBytes "EXPROTO-A" ∧
    "EXPROTO-\u0141" ≠ "EXPROTO-A" ∧
    asciiBytes "EXPROTO-\u8000" = asciiBytes "EXPROTO-\x00" ∧
    "EXPROTO-\u8000" ≠ "EXPROTO-\x00" := by
  decide +kernel

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  isNulFreeAsciiStr "EXPROTO-\x00" = true
is false
-/
#guard_msgs (error) in
example : Format Unit true := Format.dstStr "EXPROTO-\x00"

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  isNulFreeAsciiStr "EXPROTO-Ł" = true
is false
-/
#guard_msgs (error) in
example : Format Unit true := Format.dstStr "EXPROTO-\u0141"

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  isNulFreeAsciiStr "EXPROTO-耀" = true
is false
-/
#guard_msgs (error) in
example : Format Unit true := Format.dstStr "EXPROTO-\u8000"

/-! ### Unframed collision witnesses and byte-layout vectors -/

/-- Unframed ASCII concatenation collides on distinct pairs, and appending a trailing byte to a
`pf = false` `rawTail` format collides with a different `rawTail` payload. -/
theorem unframed_ascii_collision :
    asciiBytes "ab" ++ asciiBytes "c" = asciiBytes "a" ++ asciiBytes "bc" ∧
    ("ab", "c") ≠ ("a", "bc") ∧
    (Format.dstStr "EXPROTO-v1-raw" ▸⧺ Format.rawTail).encode [0x61] ++ [0x62] =
      (Format.dstStr "EXPROTO-v1-raw" ▸⧺ Format.rawTail).encode [0x61, 0x62] ++ [] := by
  decide +kernel

/-- Boundary witness: zero-width `lp 0`, `uint 0`, and `const []` emit `[]`, while `u16`/`u32`/`u64`
match exact big-endian byte layouts across the `module` boundary. -/
theorem integer_and_zero_width_vectors :
    Format.u16.encode 0x0102 = [0x01, 0x02] ∧
    Format.u32.encode 0x01020304 = [0x01, 0x02, 0x03, 0x04] ∧
    Format.u64.encode 0x0102030405060708 =
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08] ∧
    (Format.lp 0).encode ⟨[], by decide +kernel⟩ = [] ∧
    (Format.uint 0).encode 0 = [] ∧
    (Format.const []).encode () = [] := by
  decide +kernel

/-! ### `decide_prefixes_disjoint` with free payload parameters -/

/-- Parameterized commitment-message format with a free integer width `w` and an unframed tail. -/
def commitFmt (w : ℕ) : Format (Fin (2 ^ (8 * w)) × List Byte) false :=
  Format.dstStr "EXPROTO-v1-commit-msg" ▸⧺ Format.uint w ⧺ Format.rawTail

/-- Parameterized commitment-opening format with a free integer width `w`. -/
def openFmt (w : ℕ) : Format (Fin (2 ^ (8 * w)) × LpBytes 2) true :=
  Format.dstStr "EXPROTO-v1-commit-open" ▸⧺ Format.uint w ⧺ Format.lp 2

/-- `decide_prefixes_disjoint` strips free payload-width parameters before `decide +kernel`. -/
theorem commitFmt_ne_openFmt (n m : ℕ) (x : Fin (2 ^ (8 * n)) × List Byte)
    (y : Fin (2 ^ (8 * m)) × LpBytes 2) :
    (commitFmt n).encode x ≠ (openFmt m).encode y :=
  Format.encode_ne_of_prefixesDisjoint (commitFmt n) (openFmt m)
    (by decide_prefixes_disjoint [commitFmt, openFmt]) x y

/-- Bare `decide_prefixes_disjoint` works on already-reduced `prefixesDisjoint` goals. -/
example : prefixesDisjoint [[0x01, 0x00]] [[0x01, 0x01]] = true := by
  decide_prefixes_disjoint

/--
error: Tactic `decide` proved that the proposition
  prefixesDisjoint [[1]] [[1, 2]] = true
is false
-/
#guard_msgs (error) in
example : prefixesDisjoint [[0x01]] [[0x01, 0x02]] = true := by
  decide_prefixes_disjoint

/-! ### 20-tag sorted DST registry and negative witnesses -/

private def asciiNulEntry (name label : String)
    (h : isNulFreeAsciiStr label = true := by decide +kernel) : DstEntry :=
  ⟨name, (Format.dstStr label h).encode ()⟩

/-- Twenty generic protocol DSTs sorted by `lexDivergeLt` (including `v1`, `v1-*`, and `v10`, which
are separated by their trailing NUL byte), certified via the adjacent-pair check and
`decide +kernel`. -/
def sampleRegistry : DstRegistry :=
  DstRegistry.ofSorted [
    asciiNulEntry "root-v1" "EXPROTO-v1",
    asciiNulEntry "aead-aad" "EXPROTO-v1-aead-aad",
    asciiNulEntry "aead-key" "EXPROTO-v1-aead-key",
    asciiNulEntry "aead-nonce" "EXPROTO-v1-aead-nonce",
    asciiNulEntry "auth-req" "EXPROTO-v1-auth-req",
    asciiNulEntry "auth-resp" "EXPROTO-v1-auth-resp",
    asciiNulEntry "commit-msg" "EXPROTO-v1-commit-msg",
    asciiNulEntry "commit-open" "EXPROTO-v1-commit-open",
    asciiNulEntry "export-key" "EXPROTO-v1-export-key",
    asciiNulEntry "hs-client" "EXPROTO-v1-hs-client",
    asciiNulEntry "hs-finish" "EXPROTO-v1-hs-finish",
    asciiNulEntry "hs-server" "EXPROTO-v1-hs-server",
    asciiNulEntry "kdf-expand" "EXPROTO-v1-kdf-expand",
    asciiNulEntry "kdf-prk" "EXPROTO-v1-kdf-prk",
    asciiNulEntry "kdf-salt" "EXPROTO-v1-kdf-salt",
    asciiNulEntry "mac-tag" "EXPROTO-v1-mac-tag",
    asciiNulEntry "rekey" "EXPROTO-v1-rekey",
    asciiNulEntry "sig-body" "EXPROTO-v1-sig-body",
    asciiNulEntry "transcript" "EXPROTO-v1-transcript",
    asciiNulEntry "root-v10" "EXPROTO-v10"
  ]

/-- The 20-tag registry has 20 entries and separates `v1` from `v10` and `aead-key` from
`aead-nonce` for all trailing payloads. -/
theorem sampleRegistry_properties (r₁ r₂ : List Byte) :
    sampleRegistry.entries.length = 20 ∧
    (asciiBytes "EXPROTO-v1" ++ [0]) ++ r₁ ≠ (asciiBytes "EXPROTO-v10" ++ [0]) ++ r₂ ∧
    (asciiBytes "EXPROTO-v1-aead-key" ++ [0]) ++ r₁ ≠
      (asciiBytes "EXPROTO-v1-aead-nonce" ++ [0]) ++ r₂ :=
  ⟨rfl,
    sampleRegistry.ne_of_idx_ne (i := 0) (j := 19) (by decide) (by decide) (by decide) r₁ r₂,
    sampleRegistry.ne_of_idx_ne (i := 2) (j := 3) (by decide) (by decide) (by decide) r₁ r₂⟩

/-- `DstRegistry.ne_of_mem_ne` separates distinct entries even when they share the same `name`. -/
theorem sameName_registry_sep (r₁ r₂ : List Byte) :
    ([0xff, 0x01] : List Byte) ++ r₁ ≠ [0xff, 0x02] ++ r₂ := by
  let reg := DstRegistry.ofSorted [⟨"shared", [0xff, 0x01]⟩, ⟨"shared", [0xff, 0x02]⟩]
  exact reg.ne_of_mem_ne (e₁ := ⟨"shared", [0xff, 0x01]⟩) (e₂ := ⟨"shared", [0xff, 0x02]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r₁ r₂

/-- Negative witnesses: without NUL termination, `"EXPROTO-v1"` and `"EXPROTO-v10"` overlap;
`chainDivergeLt` also rejects unsorted and duplicate lists. -/
theorem registry_negative_witnesses :
    prefixDisjoint (asciiBytes "EXPROTO-v1") (asciiBytes "EXPROTO-v10") = false ∧
    chainDivergeLt [asciiBytes "EXPROTO-v1", asciiBytes "EXPROTO-v10"] = false ∧
    chainDivergeLt [[0x02], [0x01]] = false ∧
    chainDivergeLt [[0x01], [0x01]] = false := by
  decide +kernel

/-! ### `simp` and `scoped grind` automation tests -/

/-- `simp` normalizes `u16`/`u32`/`u64`, `uint`, `alt`, `comap`, `leadingPrefixes`, and `os2ip`
without `unfold`, including when `Nat.reducePow` reduces `2 ^ 16` / `2 ^ 32` / `2 ^ 64` and when
`alt` mixes `pf = true` and `pf = false` branches. -/
example (v : Fin (2 ^ 16)) (c : Fin (2 ^ 32)) (t : Fin (2 ^ 64)) (w : Fin (2 ^ (8 * 2)))
    (x : Byte) :
    os2ip (Format.u16.encode v) = v.val % 256 ^ 2 ∧
    (Format.u32.encode c).length = 4 ∧
    (Format.u64.encode t).length = 8 ∧
    (Format.u16 ⧺ Format.byte).encode (v, x) = (natToFixedBytesBE 2 v.val).toList ++ [x] ∧
    (Format.uint 2).encode w = (natToFixedBytesBE 2 w.val).toList ∧
    (Format.byte.comap id Function.injective_id).encode x = [x] ∧
    (Format.alt [0x10] [0x20] (by decide +kernel) Format.byte Format.rawTail).encode (.inl x) =
      [0x10, x] ∧
    (Format.alt [0x10] [0x20] (by decide +kernel) Format.byte Format.rawTail).leadingPrefixes =
      [[0x10], [0x20]] ∧
    Format.u16.leadingPrefixes = [[]] ∧
    Format.u32.leadingPrefixes = [[]] ∧
    Format.u64.leadingPrefixes = [[]] ∧
    (Format.uint 2).leadingPrefixes = [[]] := by
  simp

/-- `grind` combines `scoped grind =` equations and `LpBytes.length_lt` to close framed length
inequalities, plus `prefixDisjoint`, `lexDivergeLt`, `chainDivergeLt`, `isNulFreeAscii`, and
`DstRegistry.entries_ofSorted` equations. -/
example (v : Fin (2 ^ 16)) (m : LpBytes 2) (a : Byte) (xs : List Byte) (es : List DstEntry)
    (h : chainDivergeLt (es.map DstEntry.bytes) = true) :
    ((Format.u16 ⧺ Format.lp 2).encode (v, m)).length < 2 + 2 + 256 ^ 2 ∧
    prefixDisjoint (a :: xs) (a :: xs) = false ∧
    lexDivergeLt (a :: xs) (a :: xs) = false ∧
    chainDivergeLt [xs] = true ∧
    isNulFreeAscii [] = true ∧
    (DstRegistry.ofSorted es h).entries.length = es.length := by
  grind [FixedBytes.length_toList]

end CslibFrontierTests.Crypto.ByteStringFormat
