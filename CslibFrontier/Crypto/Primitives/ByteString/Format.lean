/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Foundations.Data.List.Append

/-!
# Prefix-free-by-construction byte-string wire formats

This module defines a deeply embedded big-endian wire-layout grammar `Cslib.Crypto.Format α pf` over
`List Cslib.Crypto.Byte`, indexed by the encoded type `α : Type` and a Boolean `pf : Bool` tracking
whether the layout is syntactically prefix-free. Because the concrete byte-string carriers (`Unit`,
`Byte`, `Fin`, `List Byte`) live in `Type`, `Format` has type `Type → Bool → Type 1`.

Sequential composition (`Format.seq`, scoped notation `⧺`) requires `pf = true` on its left-hand
side, so placing an unframed variable-length field (`Format.rawTail`, which carries `pf = false`)
before any trailing field is rejected at typecheck time. A single structural induction proves
`Format.encode_append_inj` for every `Format α true`, yielding `Format.encode_prefixFree`; a second
proves `Format.encode_injective` for every `Format α pf`, including `pf = false` layouts ending in
an unframed tail. Fixed-width integer and length-prefix fields delegate directly to
`Cslib.Crypto.natToFixedBytesBE`, with `Cslib.Crypto.i2osp_eq_some_iff` bridging `Option`-returning
`Cslib.Crypto.i2osp` encoders.

The module also provides pre-truncation NUL-free 7-bit ASCII checks (`isNulFreeAscii`,
`isNulFreeAsciiStr`) guarding `Cslib.Crypto.asciiBytes` against silent modulo-256 wraparound and
embedded NUL bytes, computable `prefixDisjoint` and `prefixesDisjoint` checks using `Nat.beq`
directly to avoid typeclass unfolding during kernel reduction, and the scoped tactic
`decide_prefixes_disjoint` to simplify `Format.leadingPrefixes` before calling `decide +kernel`.
Executable definitions are marked `@[expose]` so downstream `module` clients can evaluate concrete
layouts with `decide +kernel` without `import all`.

## Main definitions

* `Cslib.Crypto.isNulFreeAscii`, `Cslib.Crypto.isNulFreeAsciiStr`: computable NUL-free 7-bit ASCII
  checks on byte lists and on `String` (checked before modulo-256 conversion in `asciiBytes`).
* `Cslib.Crypto.prefixDisjoint`, `Cslib.Crypto.prefixesDisjoint`: computable prefix-disjointness
  checks on byte lists and lists of byte-list prefixes.
* `Cslib.Crypto.LpBytes`: subtype abbreviation for byte lists with length strictly below `256 ^ w`.
* `Cslib.Crypto.Format`: deeply embedded `Type → Bool → Type 1` wire-format grammar, with derived
  combinators `Format.dstStr`, `Format.u16`, `Format.u32`, `Format.u64`, and `Format.seqR`.
* `Cslib.Crypto.Format.encode`: total byte-list encoder.
* `Cslib.Crypto.Format.leadingPrefixes`: conservative list of constant leading-byte prefixes
  covering every output of `Format.encode`.
* `decide_prefixes_disjoint`: scoped tactic simplifying `Format.leadingPrefixes` and closing a
  concrete disjointness goal via `decide +kernel`.

## Main results

* `Cslib.Crypto.i2osp_eq_some_iff`: exact characterization of successful `Cslib.Crypto.i2osp`
  outputs via `Cslib.Crypto.natToFixedBytesBE`.
* `Cslib.Crypto.isNulFreeAscii_eq_true_iff`, `Cslib.Crypto.isNulFreeAsciiStr_eq_true_iff`,
  `Cslib.Crypto.isNulFreeAscii_asciiBytes`, `Cslib.Crypto.asciiBytes_inj_of_isNulFreeAsciiStr`:
  exact characterizations of the NUL-free 7-bit ASCII checks, preservation, and injectivity of
  `asciiBytes` on guarded strings.
* `Cslib.Crypto.prefixDisjoint_eq_true_iff`, `Cslib.Crypto.prefixDisjoint_comm`,
  `Cslib.Crypto.prefixesDisjoint_eq_true_iff`: exact suffix-disjointness characterizations and
  symmetry.
* `Cslib.Crypto.Format.encode_append_inj`, `Cslib.Crypto.Format.encode_prefixFree`: every
  `Format α true` uniquely determines both the encoded value and any trailing suffix, and no
  encoding of a distinct value is a prefix of another.
* `Cslib.Crypto.Format.encode_injective`, `Cslib.Crypto.Format.injective_of_eq`: every
  `Format α pf` (including `pf = false`) has an injective encoder, transferable to pointwise-equal
  functions.
* `Cslib.Crypto.Format.exists_leadingPrefix`,
  `Cslib.Crypto.Format.encode_append_ne_of_prefixesDisjoint`,
  `Cslib.Crypto.Format.encode_ne_of_prefixesDisjoint`,
  `Cslib.Crypto.Format.prefixesDisjoint_dstStr_of_ne`: static leading-prefix coverage, cross-format
  domain separation, and disjointness of distinct NUL-free ASCII `dstStr` tags.

## References

This is general byte-string infrastructure rather than a formalization of an external result.
Big-endian integer encoding reuses `CslibFrontier.Crypto.Primitives.ByteString.BigEndian`, and ASCII
octet conversion reuses `CslibFrontier.Crypto.Primitives.ByteString.Ascii`.
-/

public section

namespace Cslib.Crypto

/-! ### Big-endian `i2osp` bridge -/

/-- `Cslib.Crypto.i2osp w n` returns `some bs` iff `n < 256 ^ w` and
`bs = (natToFixedBytesBE w n).toList`. -/
@[scoped grind =]
theorem i2osp_eq_some_iff {w n : ℕ} {bs : List Byte} :
    i2osp w n = some bs ↔ n < 256 ^ w ∧ bs = (natToFixedBytesBE w n).toList :=
  ⟨fun h =>
    let hlt := i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨bs, h⟩)
    ⟨hlt, Option.some.inj (h.symm.trans (i2osp_eq_natToFixedBytesBE hlt))⟩,
   fun ⟨hlt, hbs⟩ => hbs ▸ i2osp_eq_natToFixedBytesBE hlt⟩

private theorem natToFixedBytesBE_toList_append_inj {w x y : ℕ} {r₁ r₂ : List Byte}
    (hx : x < 256 ^ w) (hy : y < 256 ^ w)
    (h : (natToFixedBytesBE w x).toList ++ r₁ = (natToFixedBytesBE w y).toList ++ r₂) :
    x = y ∧ r₁ = r₂ :=
  i2osp_append_inj (i2osp_eq_natToFixedBytesBE hx) (i2osp_eq_natToFixedBytesBE hy) h

/-! ### NUL-free 7-bit ASCII and prefix-disjointness -/

/-- Whether every byte in `bs` is a non-NUL 7-bit ASCII octet (`0 < b.val` and `b.val < 128`).
Uses `Nat.blt` directly to avoid typeclass unfolding during kernel reduction. -/
@[expose] def isNulFreeAscii : List Byte → Bool
  | [] => true
  | b :: bs => Nat.blt 0 b.val && Nat.blt b.val 128 && isNulFreeAscii bs

/-- The empty byte list is NUL-free 7-bit ASCII. -/
@[simp, scoped grind =]
theorem isNulFreeAscii_nil : isNulFreeAscii [] = true := rfl

/-- Step equation for `isNulFreeAscii` on `cons`. -/
@[scoped grind =]
theorem isNulFreeAscii_cons (b : Byte) (bs : List Byte) :
    isNulFreeAscii (b :: bs) = (Nat.blt 0 b.val && Nat.blt b.val 128 && isNulFreeAscii bs) := rfl

/-- Exact characterization of `isNulFreeAscii`. -/
theorem isNulFreeAscii_eq_true_iff (bs : List Byte) :
    isNulFreeAscii bs = true ↔ ∀ b ∈ bs, 0 < b.val ∧ b.val < 128 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [isNulFreeAscii_cons, Bool.and_eq_true, Nat.blt_eq, ih, List.forall_mem_cons]

/-- Whether every character in `s` is a non-NUL 7-bit ASCII code point (`0 < c.toNat` and
`c.toNat < 128`), checked before modulo-256 conversion so non-ASCII code points cannot silently
wrap into ASCII or NUL. -/
@[expose] def isNulFreeAsciiStr (s : String) : Bool :=
  s.toList.all fun c => Nat.blt 0 c.toNat && Nat.blt c.toNat 128

/-- Exact characterization of `isNulFreeAsciiStr`. -/
theorem isNulFreeAsciiStr_eq_true_iff (s : String) :
    isNulFreeAsciiStr s = true ↔ ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < 128 := by
  simp only [isNulFreeAsciiStr, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq]

/-- A string passing `isNulFreeAsciiStr` encodes under `Cslib.Crypto.asciiBytes` to NUL-free 7-bit
ASCII bytes. -/
theorem isNulFreeAscii_asciiBytes {s : String} (h : isNulFreeAsciiStr s = true) :
    isNulFreeAscii (asciiBytes s) = true := by
  rw [isNulFreeAscii_eq_true_iff]
  rw [isNulFreeAsciiStr_eq_true_iff] at h
  rintro _ hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have ⟨hpos, hlt⟩ := h c hc
  dsimp only
  omega

/-- `Cslib.Crypto.asciiBytes` is injective on strings passing `isNulFreeAsciiStr`, because no code
point is truncated modulo 256. -/
theorem asciiBytes_inj_of_isNulFreeAsciiStr {s₁ s₂ : String}
    (h₁ : isNulFreeAsciiStr s₁ = true) (h₂ : isNulFreeAsciiStr s₂ = true)
    (h : asciiBytes s₁ = asciiBytes s₂) : s₁ = s₂ := by
  rw [isNulFreeAsciiStr_eq_true_iff] at h₁ h₂
  apply String.toList_injective
  have hlen : s₁.toList.length = s₂.toList.length := by
    simpa only [asciiBytes, List.length_map] using congrArg List.length h
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hbyte := congrArg (fun l : List Byte => (l[i]?).map Fin.val) h
  simp only [asciiBytes, List.getElem?_map, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at hbyte
  have hc₁ := (h₁ _ (List.getElem_mem hi₁)).2
  have hc₂ := (h₂ _ (List.getElem_mem hi₂)).2
  have hnat : s₁.toList[i].toNat = s₂.toList[i].toNat := by omega
  exact Char.ext (UInt32.toNat_inj.mp hnat)

private theorem zero_notMem_of_isNulFreeAscii {bs : List Byte} (h : isNulFreeAscii bs = true) :
    (0 : Byte) ∉ bs := fun hmem =>
  Nat.lt_irrefl 0 ((isNulFreeAscii_eq_true_iff bs).mp h 0 hmem).1

/-- Computable prefix-disjointness of two byte lists: returns `true` iff `a` and `b` differ at some
index strictly below `min a.length b.length`. Uses `Nat.beq` directly to avoid typeclass unfolding
during kernel reduction. -/
@[expose] def prefixDisjoint : List Byte → List Byte → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => if Nat.beq a.val b.val then prefixDisjoint as bs else true

/-- The empty list is not prefix-disjoint from any list on the right. -/
@[simp, scoped grind =]
theorem prefixDisjoint_nil_left (b : List Byte) : prefixDisjoint [] b = false := rfl

/-- The empty list is not prefix-disjoint from any list on the left. -/
@[simp, scoped grind =]
theorem prefixDisjoint_nil_right (a : List Byte) : prefixDisjoint a [] = false := by
  cases a <;> rfl

/-- Step equation for `prefixDisjoint` on two nonempty lists. -/
@[scoped grind =]
theorem prefixDisjoint_cons_cons (a b : Byte) (as bs : List Byte) :
    prefixDisjoint (a :: as) (b :: bs) =
      if Nat.beq a.val b.val then prefixDisjoint as bs else true := rfl

/-- Equal leading bytes cancel in `prefixDisjoint`. -/
@[simp, scoped grind =]
theorem prefixDisjoint_cons_self (a : Byte) (as bs : List Byte) :
    prefixDisjoint (a :: as) (a :: bs) = prefixDisjoint as bs := by
  simp only [prefixDisjoint_cons_cons, Nat.beq_refl, ↓reduceIte]

/-- No byte list is prefix-disjoint from itself. -/
@[simp, scoped grind =]
theorem prefixDisjoint_self (a : List Byte) : prefixDisjoint a a = false := by
  induction a with
  | nil => rfl
  | cons _ _ ih => rw [prefixDisjoint_cons_self, ih]

/-- Prefix-disjoint byte lists cannot agree under any pair of trailing suffixes. -/
theorem append_ne_of_prefixDisjoint {a b : List Byte} (h : prefixDisjoint a b = true)
    (r₁ r₂ : List Byte) : a ++ r₁ ≠ b ++ r₂ := by
  induction a generalizing b with
  | nil => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      intro heq
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      rw [prefixDisjoint_cons_self] at h
      exact ih h htail

/-- `prefixDisjoint` is exact: it returns `true` iff no pair of suffixes makes `a` and `b` equal. -/
theorem prefixDisjoint_eq_true_iff (a b : List Byte) :
    prefixDisjoint a b = true ↔ ∀ r₁ r₂ : List Byte, a ++ r₁ ≠ b ++ r₂ := by
  refine ⟨fun h => append_ne_of_prefixDisjoint h, fun h => ?_⟩
  induction a generalizing b with
  | nil => exact absurd (by simp : ([] : List Byte) ++ b = b ++ []) (h b [])
  | cons x xs ih =>
    cases b with
    | nil => exact absurd (by simp : (x :: xs) ++ [] = [] ++ (x :: xs)) (h [] (x :: xs))
    | cons y ys =>
      rw [prefixDisjoint_cons_cons]
      cases hbeq : Nat.beq x.val y.val with
      | false => rfl
      | true =>
        obtain rfl : x = y := Fin.ext (Nat.eq_of_beq_eq_true hbeq)
        exact ih ys fun r₁ r₂ heq => h r₁ r₂ (congrArg (x :: ·) heq)

/-- `prefixDisjoint` is symmetric. -/
theorem prefixDisjoint_comm (a b : List Byte) :
    prefixDisjoint a b = prefixDisjoint b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [prefixDisjoint_eq_true_iff]
  exact ⟨fun h r₁ r₂ heq => h r₂ r₁ heq.symm, fun h r₁ r₂ heq => h r₂ r₁ heq.symm⟩

private theorem prefixDisjoint_append_nul_of_ne {t₁ t₂ : List Byte}
    (h₁ : (0 : Byte) ∉ t₁) (h₂ : (0 : Byte) ∉ t₂) (hne : t₁ ≠ t₂) :
    prefixDisjoint (t₁ ++ [0]) (t₂ ++ [0]) = true := by
  rw [prefixDisjoint_eq_true_iff]
  intro r₁ r₂ heq
  simp only [List.append_assoc, List.singleton_append] at heq
  exact hne ((List.append_cons_inj_of_notMem_prefix h₁ h₂).mp heq).1

/-- Whether every prefix in `ps` is prefix-disjoint from every prefix in `qs`. -/
@[expose] def prefixesDisjoint (ps qs : List (List Byte)) : Bool :=
  ps.all fun p => qs.all fun q => prefixDisjoint p q

/-- `prefixesDisjoint` holds vacuously when the left list is empty. -/
@[simp, scoped grind =]
theorem prefixesDisjoint_nil_left (qs : List (List Byte)) :
    prefixesDisjoint [] qs = true := rfl

/-- `prefixesDisjoint` holds vacuously when the right list is empty. -/
@[simp, scoped grind =]
theorem prefixesDisjoint_nil_right (ps : List (List Byte)) :
    prefixesDisjoint ps [] = true := by
  simp [prefixesDisjoint]

/-- Exact characterization of `prefixesDisjoint`. -/
theorem prefixesDisjoint_eq_true_iff (ps qs : List (List Byte)) :
    prefixesDisjoint ps qs = true ↔ ∀ p ∈ ps, ∀ q ∈ qs, prefixDisjoint p q = true := by
  simp only [prefixesDisjoint, List.all_eq_true]

/-! ### The `Format` grammar -/

/-- A byte string whose length fits in `w` octets (`length < 256 ^ w`), matching the strict domain
of `Cslib.Crypto.i2osp w` without `ℕ` subtraction. -/
abbrev LpBytes (w : ℕ) : Type := { bs : List Byte // bs.length < 256 ^ w }

/-- Strict length upper bound for an `LpBytes w` value. -/
theorem LpBytes.length_lt {w : ℕ} (x : LpBytes w) : x.val.length < 256 ^ w := x.property

scoped grind_pattern LpBytes.length_lt => x.val.length

/-- Deeply embedded big-endian wire-layout grammar indexed by its encoded Lean type `α` and whether
its encoding is guaranteed prefix-free (`pf = true`). -/
inductive Format : Type → Bool → Type 1 where
  /-- Fixed constant octet sequence (no NUL terminator appended). -/
  | const (bytes : List Byte) : Format Unit true
  /-- NUL-terminated, NUL-free 7-bit ASCII domain-separation tag: emits `tag ++ [0]`. -/
  | dst (tag : List Byte) (hAscii : isNulFreeAscii tag = true) : Format Unit true
  /-- A single octet. -/
  | byte : Format Byte true
  /-- A fixed-width `w`-octet big-endian unsigned integer (`Fin (2 ^ (8 * w))`). -/
  | uint (w : ℕ) : Format (Fin (2 ^ (8 * w))) true
  /-- A `w`-octet big-endian length-prefixed byte string
  (`(natToFixedBytesBE w bs.length).toList ++ bs`). -/
  | lp (w : ℕ) : Format (LpBytes w) true
  /-- An unframed trailing byte string. Marks `pf = false`, so it cannot sit on the left of `seq`.
  -/
  | rawTail : Format (List Byte) false
  /-- Sequential composition. The left-hand format must be prefix-free (`pf = true`). -/
  | seq {α β : Type} {pf₂ : Bool} : Format α true → Format β pf₂ → Format (α × β) pf₂
  /-- Finite-domain constant-prefix discriminant: maps each `i : ι` to a prefix-disjoint byte tag,
  carrying a complete enumeration `vals` so `leadingPrefixes` covers every value of `ι`. -/
  | enumTag {ι : Type} (vals : List ι) (hmem : ∀ i, i ∈ vals) (tag : ι → List Byte)
      (hdisj : ∀ i j, i ≠ j → prefixDisjoint (tag i) (tag j) = true) : Format ι true
  /-- Binary sum separated by two explicit, prefix-disjoint constant headers. -/
  | alt {α β : Type} {pf₁ pf₂ : Bool} (p₁ p₂ : List Byte)
      (hdisj : prefixDisjoint p₁ p₂ = true) :
      Format α pf₁ → Format β pf₂ → Format (α ⊕ β) (pf₁ && pf₂)
  /-- Contravariant re-indexing along an injective function. -/
  | comap {α β : Type} {pf : Bool} :
      Format β pf → (g : α → β) → Function.Injective g → Format α pf

namespace Format

/-- Encode a value of type `α` to a list of bytes according to `f`. -/
@[expose] def encode : {α : Type} → {pf : Bool} → Format α pf → α → List Byte
  | _, _, .const bs, _ => bs
  | _, _, .dst tag _, _ => tag ++ [0]
  | _, _, .byte, b => [b]
  | _, _, .uint w, x => (natToFixedBytesBE w x.val).toList
  | _, _, .lp w, x => (natToFixedBytesBE w x.val.length).toList ++ x.val
  | _, _, .rawTail, bs => bs
  | _, _, .seq f₁ f₂, (x, y) => f₁.encode x ++ f₂.encode y
  | _, _, .enumTag _ _ tag _, i => tag i
  | _, _, .alt p₁ _ _ f₁ _, .inl x => p₁ ++ f₁.encode x
  | _, _, .alt _ p₂ _ _ f₂, .inr y => p₂ ++ f₂.encode y
  | _, _, .comap f g _, x => f.encode (g x)

/-! ### Normal-form equations for `encode` -/

/-- Encoding a constant emits its bytes. -/
@[simp, scoped grind =]
theorem encode_const (bs : List Byte) (u : Unit) : (const bs).encode u = bs := rfl

/-- Encoding a DST emits `tag ++ [0]`. -/
@[simp, scoped grind =]
theorem encode_dst (tag : List Byte) (h : isNulFreeAscii tag = true) (u : Unit) :
    (dst tag h).encode u = tag ++ [0] := rfl

/-- Encoding a single byte emits a singleton list. -/
@[simp, scoped grind =]
theorem encode_byte (b : Byte) : byte.encode b = [b] := rfl

/-- Encoding a fixed-width integer delegates to `natToFixedBytesBE`. The implicit carrier `α` is
marked `no_index` so `simp` still matches after `Nat.reducePow` reduces `2 ^ (8 * w)` on concrete
`w`. -/
@[simp, scoped grind =]
theorem encode_uint (w : ℕ) (x : Fin (2 ^ (8 * w))) :
    encode (α := no_index _) (uint w) x = (natToFixedBytesBE w x.val).toList := rfl

/-- Encoding a length-prefixed field prepends its `w`-octet big-endian length. -/
@[simp, scoped grind =]
theorem encode_lp (w : ℕ) (x : LpBytes w) :
    (lp w).encode x = (natToFixedBytesBE w x.val.length).toList ++ x.val := rfl

/-- Encoding `rawTail` is the identity. -/
@[simp, scoped grind =]
theorem encode_rawTail (bs : List Byte) : rawTail.encode bs = bs := rfl

/-- Encoding a `seq` concatenates the two encodings. -/
@[simp, scoped grind =]
theorem encode_seq {α β : Type} {pf₂ : Bool} (f₁ : Format α true) (f₂ : Format β pf₂)
    (p : α × β) : (seq f₁ f₂).encode p = f₁.encode p.1 ++ f₂.encode p.2 := rfl

/-- Encoding an `enumTag` returns `tag i`. -/
@[simp, scoped grind =]
theorem encode_enumTag {ι : Type} (vals : List ι) (hmem : ∀ i, i ∈ vals) (tag : ι → List Byte)
    (hdisj : ∀ i j, i ≠ j → prefixDisjoint (tag i) (tag j) = true) (i : ι) :
    (enumTag vals hmem tag hdisj).encode i = tag i := rfl

/-- Encoding the left branch of `alt` prepends `p₁`. The implicit `pf` index is marked `no_index`
so `simp` still matches after reducing `pf₁ && pf₂` on concrete Booleans. -/
@[simp, scoped grind =]
theorem encode_alt_inl {α β : Type} {pf₁ pf₂ : Bool} (p₁ p₂ : List Byte)
    (h : prefixDisjoint p₁ p₂ = true) (f₁ : Format α pf₁) (f₂ : Format β pf₂) (x : α) :
    encode (pf := no_index _) (alt p₁ p₂ h f₁ f₂) (.inl x) = p₁ ++ f₁.encode x := rfl

/-- Encoding the right branch of `alt` prepends `p₂`. -/
@[simp, scoped grind =]
theorem encode_alt_inr {α β : Type} {pf₁ pf₂ : Bool} (p₁ p₂ : List Byte)
    (h : prefixDisjoint p₁ p₂ = true) (f₁ : Format α pf₁) (f₂ : Format β pf₂) (y : β) :
    encode (pf := no_index _) (alt p₁ p₂ h f₁ f₂) (.inr y) = p₂ ++ f₂.encode y := rfl

/-- Encoding through `comap` applies `g` first. -/
@[simp, scoped grind =]
theorem encode_comap {α β : Type} {pf : Bool} (f : Format β pf) (g : α → β)
    (hg : Function.Injective g) (x : α) : (comap f g hg).encode x = f.encode (g x) := rfl

/-! ### Prefix-freeness and injectivity -/

private theorem encode_append_inj_aux :
    ∀ {α : Type} {pf : Bool} (f : Format α pf), pf = true →
      ∀ (x y : α) (r₁ r₂ : List Byte),
        f.encode x ++ r₁ = f.encode y ++ r₂ → x = y ∧ r₁ = r₂
  | _, _, .const _, _, (), (), _, _, h | _, _, .dst _ _, _, (), (), _, _, h =>
    ⟨rfl, List.append_cancel_left h⟩
  | _, _, .byte, _, _, _, _, _, h => List.cons.inj h
  | _, _, .uint w, _, x, y, _, _, h => by
    have hpow : (2 : ℕ) ^ (8 * w) = 256 ^ w := Nat.pow_mul 2 8 w
    obtain ⟨hxy, hr⟩ :=
      natToFixedBytesBE_toList_append_inj (x.isLt.trans_eq hpow) (y.isLt.trans_eq hpow) h
    exact ⟨Fin.ext hxy, hr⟩
  | _, _, .lp _, _, x, y, _, _, h => by
    simp only [encode_lp, List.append_assoc] at h
    obtain ⟨hlen, hrest⟩ := natToFixedBytesBE_toList_append_inj x.property y.property h
    obtain ⟨hxy, hr⟩ := List.append_inj hrest hlen
    exact ⟨Subtype.ext hxy, hr⟩
  | _, _, .rawTail, hpf, _, _, _, _, _ => Bool.noConfusion hpf
  | _, _, .seq f₁ f₂, hpf, (x₁, x₂), (y₁, y₂), r₁, r₂, h => by
    simp only [encode_seq, List.append_assoc] at h
    obtain ⟨rfl, hrest⟩ := encode_append_inj_aux f₁ rfl x₁ y₁ _ _ h
    obtain ⟨rfl, hr⟩ := encode_append_inj_aux f₂ hpf x₂ y₂ r₁ r₂ hrest
    exact ⟨rfl, hr⟩
  | _, _, .enumTag _ _ _ hdisj, _, x, y, r₁, r₂, h => by
    by_cases hxy : x = y
    · exact hxy ▸ ⟨rfl, List.append_cancel_left (hxy ▸ h)⟩
    · exact absurd h (append_ne_of_prefixDisjoint (hdisj x y hxy) r₁ r₂)
  | _, _, .alt _ _ _ f₁ _, hpf, .inl x, .inl y, r₁, r₂, h => by
    simp only [encode_alt_inl, List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := encode_append_inj_aux f₁ (Bool.and_eq_true_iff.mp hpf).1 x y r₁ r₂
      (List.append_cancel_left h)
    exact ⟨rfl, hr⟩
  | _, _, .alt _ _ hdisj _ _, _, .inl _, .inr _, _, _, h => by
    simp only [encode_alt_inl, encode_alt_inr, List.append_assoc] at h
    exact absurd h (append_ne_of_prefixDisjoint hdisj _ _)
  | _, _, .alt _ _ hdisj _ _, _, .inr _, .inl _, _, _, h => by
    simp only [encode_alt_inl, encode_alt_inr, List.append_assoc] at h
    exact absurd h.symm (append_ne_of_prefixDisjoint hdisj _ _)
  | _, _, .alt _ _ _ _ f₂, hpf, .inr x, .inr y, r₁, r₂, h => by
    simp only [encode_alt_inr, List.append_assoc] at h
    obtain ⟨rfl, hr⟩ := encode_append_inj_aux f₂ (Bool.and_eq_true_iff.mp hpf).2 x y r₁ r₂
      (List.append_cancel_left h)
    exact ⟨rfl, hr⟩
  | _, _, .comap f _ hg, hpf, _, _, r₁, r₂, h =>
    let ⟨hxy, hr⟩ := encode_append_inj_aux f hpf _ _ r₁ r₂ h
    ⟨hg hxy, hr⟩

/-- Every format indexed by `pf = true` is self-delimiting: equal suffixed encodings uniquely
determine both the encoded value and the trailing suffix. -/
theorem encode_append_inj {α : Type} (f : Format α true)
    {x y : α} {r₁ r₂ : List Byte} (h : f.encode x ++ r₁ = f.encode y ++ r₂) :
    x = y ∧ r₁ = r₂ :=
  encode_append_inj_aux f rfl x y r₁ r₂ h

/-- Every format indexed by `pf = true` is prefix-free: if `f.encode x` is a prefix of
`f.encode y`, then `x = y`. -/
theorem encode_prefixFree {α : Type} (f : Format α true) {x y : α}
    (h : f.encode x <+: f.encode y) : x = y := by
  obtain ⟨t, ht⟩ := h
  exact (f.encode_append_inj (r₁ := t) (r₂ := []) (by simpa only [List.append_nil] using ht)).1

/-- Every well-typed `Format` (including `pf = false` formats ending in `rawTail`) has an injective
encoder. -/
theorem encode_injective : ∀ {α : Type} {pf : Bool} (f : Format α pf),
    Function.Injective f.encode
  | _, _, .const _, (), (), _ | _, _, .dst _ _, (), (), _ => rfl
  | _, _, .byte, _, _, h => (List.cons.inj h).1
  | _, _, .uint w, _, _, h => (uint w).encode_prefixFree (h ▸ List.prefix_refl _)
  | _, _, .lp w, _, _, h => (lp w).encode_prefixFree (h ▸ List.prefix_refl _)
  | _, _, .enumTag vals hmem tag hdisj, _, _, h =>
    (enumTag vals hmem tag hdisj).encode_prefixFree (h ▸ List.prefix_refl _)
  | _, _, .rawTail, _, _, h => h
  | _, _, .seq f₁ f₂, (x₁, _), (_, _), h => by
    obtain ⟨rfl, hrest⟩ := f₁.encode_append_inj h
    exact congrArg (Prod.mk x₁) (encode_injective f₂ hrest)
  | _, _, .alt _ _ _ f₁ _, .inl _, .inl _, h =>
    congrArg Sum.inl (encode_injective f₁ (List.append_cancel_left h))
  | _, _, .alt _ _ hdisj _ _, .inl _, .inr _, h =>
    absurd h (append_ne_of_prefixDisjoint hdisj _ _)
  | _, _, .alt _ _ hdisj _ _, .inr _, .inl _, h =>
    absurd h.symm (append_ne_of_prefixDisjoint hdisj _ _)
  | _, _, .alt _ _ _ _ f₂, .inr _, .inr _, h =>
    congrArg Sum.inr (encode_injective f₂ (List.append_cancel_left h))
  | _, _, .comap f _ hg, _, _, h => hg (encode_injective f h)

/-- Transfer injectivity to a function `enc` that agrees pointwise with `f.encode`. -/
theorem injective_of_eq {α : Type} {pf : Bool} (f : Format α pf) {enc : α → List Byte}
    (heq : ∀ x, enc x = f.encode x) : Function.Injective enc :=
  funext heq ▸ f.encode_injective

/-! ### Derived combinators -/

/-- NUL-terminated, NUL-free 7-bit ASCII domain-separation tag from a `String`, checked with
`isNulFreeAsciiStr` before modulo-256 conversion in `Cslib.Crypto.asciiBytes`. -/
@[expose] def dstStr (s : String) (h : isNulFreeAsciiStr s = true := by decide +kernel) :
    Format Unit true :=
  .dst (asciiBytes s) (isNulFreeAscii_asciiBytes h)

/-- 16-bit big-endian unsigned integer format (`Fin (2 ^ 16)`). -/
@[expose] def u16 : Format (Fin (2 ^ 16)) true := .uint 2

/-- 32-bit big-endian unsigned integer format (`Fin (2 ^ 32)`). -/
@[expose] def u32 : Format (Fin (2 ^ 32)) true := .uint 4

/-- 64-bit big-endian unsigned integer format (`Fin (2 ^ 64)`). -/
@[expose] def u64 : Format (Fin (2 ^ 64)) true := .uint 8

/-- Prepend a `Unit`-valued prefix-free format (such as `dst`, `dstStr`, or `const`) without
introducing `Unit × ·` in the payload type. -/
@[expose] def seqR {β : Type} {pf : Bool} (f : Format Unit true) (g : Format β pf) : Format β pf :=
  (f.seq g).comap (fun x => ((), x)) fun _ _ h => (Prod.mk.inj h).2

/-- Encoding `dstStr` emits `asciiBytes s ++ [0]`. -/
@[simp, scoped grind =]
theorem encode_dstStr (s : String) (h : isNulFreeAsciiStr s = true) (u : Unit) :
    (dstStr s h).encode u = asciiBytes s ++ [0] := rfl

/-- Encoding `u16` emits 2 big-endian bytes via `natToFixedBytesBE`. The implicit carrier `α` is
marked `no_index` so `simp` still matches after `Nat.reducePow` reduces `2 ^ 16` to `65536`. -/
@[simp, scoped grind =]
theorem encode_u16 (x : Fin (2 ^ 16)) :
    encode (α := no_index _) u16 x = (natToFixedBytesBE 2 x.val).toList := rfl

/-- Encoding `u32` emits 4 big-endian bytes via `natToFixedBytesBE`. -/
@[simp, scoped grind =]
theorem encode_u32 (x : Fin (2 ^ 32)) :
    encode (α := no_index _) u32 x = (natToFixedBytesBE 4 x.val).toList := rfl

/-- Encoding `u64` emits 8 big-endian bytes via `natToFixedBytesBE`. -/
@[simp, scoped grind =]
theorem encode_u64 (x : Fin (2 ^ 64)) :
    encode (α := no_index _) u64 x = (natToFixedBytesBE 8 x.val).toList := rfl

/-- Encoding `seqR` prepends `f.encode ()`. -/
@[simp, scoped grind =]
theorem encode_seqR {β : Type} {pf : Bool} (f : Format Unit true) (g : Format β pf) (x : β) :
    (seqR f g).encode x = f.encode () ++ g.encode x := rfl

/-- Right-associative sequential composition of wire formats (requires `pf = true` on the left). -/
scoped infixr:60 " ⧺ " => Format.seq

/-- Right-associative unit-prefix composition of wire formats (e.g. `dstStr "TAG" ▸⧺ body`). -/
scoped infixr:60 " ▸⧺ " => Format.seqR

/-! ### Static leading-prefix extraction and cross-format disjointness -/

/-- Conservative list of constant byte prefixes covering every output of `f.encode`: for every
`x : α`, some `p ∈ f.leadingPrefixes` is a prefix of `f.encode x`. For `seq f₁ f₂`, only
`f₁.leadingPrefixes` is kept, so a shared `const` header should be merged with a following
discriminant when separating two formats statically. -/
@[expose] def leadingPrefixes : {α : Type} → {pf : Bool} → Format α pf → List (List Byte)
  | _, _, .const bs => [bs]
  | _, _, .dst tag _ => [tag ++ [0]]
  | _, _, .seq f₁ _ => f₁.leadingPrefixes
  | _, _, .enumTag vals _ tag _ => vals.map tag
  | _, _, .alt p₁ p₂ _ _ _ => [p₁, p₂]
  | _, _, .comap f _ _ => f.leadingPrefixes
  | _, _, _ => [[]]

/-- Leading prefixes of `const`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_const (bs : List Byte) : (const bs).leadingPrefixes = [bs] := rfl

/-- Leading prefixes of `dst`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_dst (tag : List Byte) (h : isNulFreeAscii tag = true) :
    (dst tag h).leadingPrefixes = [tag ++ [0]] := rfl

/-- Leading prefixes of `byte`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_byte : byte.leadingPrefixes = [[]] := rfl

/-- Leading prefixes of `uint`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_uint (w : ℕ) :
    leadingPrefixes (α := no_index _) (uint w) = [[]] := rfl

/-- Leading prefixes of `lp`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_lp (w : ℕ) : (lp w).leadingPrefixes = [[]] := rfl

/-- Leading prefixes of `rawTail`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_rawTail : rawTail.leadingPrefixes = [[]] := rfl

/-- Leading prefixes of `seq` are those of its left-hand format. -/
@[simp, scoped grind =]
theorem leadingPrefixes_seq {α β : Type} {pf₂ : Bool} (f₁ : Format α true) (f₂ : Format β pf₂) :
    (seq f₁ f₂).leadingPrefixes = f₁.leadingPrefixes := rfl

/-- Leading prefixes of `enumTag`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_enumTag {ι : Type} (vals : List ι) (hmem : ∀ i, i ∈ vals)
    (tag : ι → List Byte) (hdisj : ∀ i j, i ≠ j → prefixDisjoint (tag i) (tag j) = true) :
    (enumTag vals hmem tag hdisj).leadingPrefixes = vals.map tag := rfl

/-- Leading prefixes of `alt`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_alt {α β : Type} {pf₁ pf₂ : Bool} (p₁ p₂ : List Byte)
    (h : prefixDisjoint p₁ p₂ = true) (f₁ : Format α pf₁) (f₂ : Format β pf₂) :
    leadingPrefixes (pf := no_index _) (alt p₁ p₂ h f₁ f₂) = [p₁, p₂] := rfl

/-- Leading prefixes of `comap`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_comap {α β : Type} {pf : Bool} (f : Format β pf) (g : α → β)
    (hg : Function.Injective g) : (comap f g hg).leadingPrefixes = f.leadingPrefixes := rfl

/-- Leading prefixes of `dstStr`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_dstStr (s : String) (h : isNulFreeAsciiStr s = true) :
    (dstStr s h).leadingPrefixes = [asciiBytes s ++ [0]] := rfl

/-- Leading prefixes of `u16`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_u16 : leadingPrefixes (α := no_index _) u16 = [[]] := rfl

/-- Leading prefixes of `u32`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_u32 : leadingPrefixes (α := no_index _) u32 = [[]] := rfl

/-- Leading prefixes of `u64`. -/
@[simp, scoped grind =]
theorem leadingPrefixes_u64 : leadingPrefixes (α := no_index _) u64 = [[]] := rfl

/-- Leading prefixes of `seqR` are those of its left-hand prefix format. -/
@[simp, scoped grind =]
theorem leadingPrefixes_seqR {β : Type} {pf : Bool} (f : Format Unit true) (g : Format β pf) :
    (seqR f g).leadingPrefixes = f.leadingPrefixes := rfl

/-- Every encoded output of `f` begins with some element of `f.leadingPrefixes`. -/
theorem exists_leadingPrefix :
    ∀ {α : Type} {pf : Bool} (f : Format α pf) (x : α),
      ∃ p ∈ f.leadingPrefixes, p <+: f.encode x
  | _, _, .const bs, _ => ⟨bs, List.mem_singleton_self _, List.prefix_refl _⟩
  | _, _, .dst tag _, _ => ⟨tag ++ [0], List.mem_singleton_self _, List.prefix_refl _⟩
  | _, _, .seq f₁ _, (x, _) =>
    let ⟨p, hp, hpre⟩ := exists_leadingPrefix f₁ x
    ⟨p, hp, hpre.trans (List.prefix_append _ _)⟩
  | _, _, .enumTag _ hmem tag _, i =>
    ⟨tag i, List.mem_map_of_mem (hmem i), List.prefix_refl _⟩
  | _, _, .alt p₁ _ _ _ _, .inl _ => ⟨p₁, List.mem_cons_self, List.prefix_append _ _⟩
  | _, _, .alt _ p₂ _ _ _, .inr _ =>
    ⟨p₂, List.mem_cons_of_mem _ (List.mem_singleton_self _), List.prefix_append _ _⟩
  | _, _, .comap f g _, x => exists_leadingPrefix f (g x)
  | _, _, .byte, _ | _, _, .uint _, _ | _, _, .lp _, _ | _, _, .rawTail, _ =>
    ⟨[], List.mem_singleton_self _, List.nil_prefix⟩

/-- Two formats with pairwise prefix-disjoint `leadingPrefixes` never collide, even when arbitrary
suffixes are appended to either side. -/
theorem encode_append_ne_of_prefixesDisjoint {α β : Type} {pf₁ pf₂ : Bool}
    (f₁ : Format α pf₁) (f₂ : Format β pf₂)
    (h : prefixesDisjoint f₁.leadingPrefixes f₂.leadingPrefixes = true)
    (x : α) (y : β) (r₁ r₂ : List Byte) :
    f₁.encode x ++ r₁ ≠ f₂.encode y ++ r₂ := by
  obtain ⟨p₁, hp₁, s₁, hs₁⟩ := f₁.exists_leadingPrefix x
  obtain ⟨p₂, hp₂, s₂, hs₂⟩ := f₂.exists_leadingPrefix y
  have hd := (prefixesDisjoint_eq_true_iff _ _).mp h p₁ hp₁ p₂ hp₂
  rw [← hs₁, ← hs₂, List.append_assoc, List.append_assoc]
  exact append_ne_of_prefixDisjoint hd (s₁ ++ r₁) (s₂ ++ r₂)

/-- Two formats with pairwise prefix-disjoint `leadingPrefixes` have disjoint encodings. -/
theorem encode_ne_of_prefixesDisjoint {α β : Type} {pf₁ pf₂ : Bool}
    (f₁ : Format α pf₁) (f₂ : Format β pf₂)
    (h : prefixesDisjoint f₁.leadingPrefixes f₂.leadingPrefixes = true)
    (x : α) (y : β) : f₁.encode x ≠ f₂.encode y := by
  simpa only [List.append_nil] using encode_append_ne_of_prefixesDisjoint f₁ f₂ h x y [] []

/-- Distinct NUL-free 7-bit ASCII strings yield `dstStr` formats with disjoint leading prefixes. -/
theorem prefixesDisjoint_dstStr_of_ne {s₁ s₂ : String}
    (h₁ : isNulFreeAsciiStr s₁ = true) (h₂ : isNulFreeAsciiStr s₂ = true) (hne : s₁ ≠ s₂) :
    prefixesDisjoint (dstStr s₁ h₁).leadingPrefixes (dstStr s₂ h₂).leadingPrefixes = true := by
  rw [leadingPrefixes_dstStr, leadingPrefixes_dstStr, prefixesDisjoint_eq_true_iff]
  simp only [List.mem_singleton, forall_eq]
  exact prefixDisjoint_append_nul_of_ne
    (zero_notMem_of_isNulFreeAscii (isNulFreeAscii_asciiBytes h₁))
    (zero_notMem_of_isNulFreeAscii (isNulFreeAscii_asciiBytes h₂))
    fun heq => hne (asciiBytes_inj_of_isNulFreeAsciiStr h₁ h₂ heq)

end Format

/-! ### Reflection tactic for static prefix-disjointness -/

/-- Reduce `Format.leadingPrefixes` (optionally unfolding extra format definitions or lemmas given
in brackets) so free payload parameters disappear, then close the resulting closed Boolean goal
with `decide +kernel`. -/
scoped syntax "decide_prefixes_disjoint" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

scoped macro_rules
  | `(tactic| decide_prefixes_disjoint) =>
    `(tactic| decide_prefixes_disjoint [])
  | `(tactic| decide_prefixes_disjoint [$lemmas,*]) =>
    `(tactic| (
      try simp only [
        $lemmas,*,
        Cslib.Crypto.Format.leadingPrefixes_const,
        Cslib.Crypto.Format.leadingPrefixes_dst,
        Cslib.Crypto.Format.leadingPrefixes_dstStr,
        Cslib.Crypto.Format.leadingPrefixes_byte,
        Cslib.Crypto.Format.leadingPrefixes_uint,
        Cslib.Crypto.Format.leadingPrefixes_u16,
        Cslib.Crypto.Format.leadingPrefixes_u32,
        Cslib.Crypto.Format.leadingPrefixes_u64,
        Cslib.Crypto.Format.leadingPrefixes_lp,
        Cslib.Crypto.Format.leadingPrefixes_rawTail,
        Cslib.Crypto.Format.leadingPrefixes_seq,
        Cslib.Crypto.Format.leadingPrefixes_seqR,
        Cslib.Crypto.Format.leadingPrefixes_enumTag,
        Cslib.Crypto.Format.leadingPrefixes_alt,
        Cslib.Crypto.Format.leadingPrefixes_comap]
      decide +kernel))

end Cslib.Crypto
