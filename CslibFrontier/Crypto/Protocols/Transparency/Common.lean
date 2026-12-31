/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryBitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Byte Framing and Bottom-Up Collision Extraction for Internet Transparency

This module supplies shared, polynomial-time-certified primitives reused across the RFC 9162 CT v2,
SCITT-inspired Merkle Mountain Range (MMR), and IETF Key Transparency protocol formalizations under
`CslibFrontier.Crypto.Protocols.Transparency`:

1. **Canonical self-delimiting natural-number byte encoding (`encNatBytes`, `encNatBytesImpl`):**
   unsigned base-128 (LEB128) byte framing with continuation bit `0x80` on non-final bytes, giving
   prefix-free injectivity across all `ℕ`, single-byte encoding for values `< 128`, an
   unconditional `@[csimp]` logarithmic-time tail-recursive runtime implementation
   (`encNatBytes_eq_impl`), and a uniform polynomial-time certificate on unary inputs
   (`computableInPolyTime_encNatBytes`).
2. **Shared digest-injectivity and collision-encoding bounds:** deriving `Function.Injective` for
   `toBytes` directly from `TLog.DigestPairInjective` (`injective_toBytes_of_digestPairInjective`)
   and a shared encoded bit-length bound for `TLog.encByteCollisionOption`
   (`length_encByteCollisionOption_le`).
3. **Generic sticky-collision folds and absorbing sum-state iteration compilers
   (`stickyCollisionStep`, `stickyCollisionFold`, `stickySumStep`):** reusable soundness
   (`foldl_stickyCollisionStep_of_some`, `foldl_stickyCollisionStep_spec`,
   `stickyCollisionFold_spec`) and uniform polynomial-time compilers
   (`computableInPolyTime_stickyCollisionFold`, `computableInPolyTime_stickySumIterate`) shared
   across RFC 6962/9162, SCITT MMR, and Key Transparency collision extractors.
4. **Two-proof RFC 9162 inclusion collision extraction (`extractTwoInclusionCollision`):**
   deterministically extracts an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) directly
   from any two verified `TLog.verifyInclusion` proofs opening the same `(index, size, root)` to
   distinct leaves `leaf₁ ≠ leaf₂`, without requiring access to the full log leaf list, together
   with a uniform polynomial-time certificate (`computableInPolyTime_extractTwoInclusionCollision`).
5. **Dependent-digest serialization and `toBytes`-transport
   (`computableInPolyTime_depDigest_toBytes`, `computableInPolyTime_depDigestList_toBytes`,
   `exists_poly_length_depToBytes_hash`, `stickyCollisionFold_toBytes`,
   `extractTwoInclusionCollision_toBytes`):** shared polynomial-time combinators for
   parameter-indexed digest families `Digest : Param → Type` encoded via `Cslib.Encoding.encSigma`,
   together with `toBytes`-equivariance lemmas for `Common` collision extractors reused across
   CT, Key Transparency, and SCITT reductions.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.encNatBytes`,
  `Cslib.Crypto.Protocols.Transparency.encNatBytesImpl`: self-delimiting base-128 byte encoding of
  `ℕ` and its logarithmic-time `@[csimp]` runtime implementation.
* `Cslib.Crypto.Protocols.Transparency.CollisionFoldState`,
  `Cslib.Crypto.Protocols.Transparency.stickyCollisionStep`,
  `Cslib.Crypto.Protocols.Transparency.stickyCollisionFold`: generic bottom-up sticky-collision
  fold state, step, and extractor combinator.
* `Cslib.Crypto.Protocols.Transparency.stickySumStep`: absorbing sum-state iteration step for
  early-terminating extractors.
* `Cslib.Crypto.Protocols.Transparency.extractFoldInclusionCollision`,
  `Cslib.Crypto.Protocols.Transparency.extractTwoInclusionCollision`: explicit deterministic
  collision extractors from two converging RFC 9162 `foldInclusion` paths or two accepted
  inclusion proofs for distinct leaves at the same position and root.

## Main results

* `Cslib.Crypto.Protocols.Transparency.encNatBytes_eq_impl`,
  `Cslib.Crypto.Protocols.Transparency.encNatBytes_prefix_inj`,
  `Cslib.Crypto.Protocols.Transparency.encNatBytes_injective`,
  `Cslib.Crypto.Protocols.Transparency.length_encNatBytes_le`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_encNatBytes`: `@[csimp]` runtime
  equivalence, prefix-freeness, injectivity, linear length bound, and polynomial-time computability
  of `encNatBytes`.
* `Cslib.Crypto.Protocols.Transparency.injective_toBytes_of_digestPairInjective`,
  `Cslib.Crypto.Protocols.Transparency.length_encByteCollisionOption_le`,
  `Cslib.Crypto.Protocols.Transparency.taggedNodeInput_ne_of_digest_ne`: digest-serializer
  injectivity from `DigestPairInjective`, domain-separated node preimage separation, and bit-length
  bound for optional byte collisions.
* `Cslib.Crypto.Protocols.Transparency.foldl_stickyCollisionStep_of_some`,
  `Cslib.Crypto.Protocols.Transparency.foldl_stickyCollisionStep_spec`,
  `Cslib.Crypto.Protocols.Transparency.stickyCollisionFold_spec`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_stickyCollisionFold`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_stickySumIterate`: generic soundness
  and uniform polynomial-time compilers for sticky-collision folds and absorbing sum-state
  iterations.
* `Cslib.Crypto.Protocols.Transparency.extractFoldInclusionCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractFoldInclusionCollision`,
  `Cslib.Crypto.Protocols.Transparency.extractTwoInclusionCollision_of_foldInclusion`,
  `Cslib.Crypto.Protocols.Transparency.extractTwoInclusionCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractTwoInclusionCollision`:
  soundness and uniform polynomial-time computability of RFC 9162 inclusion collision extractors.
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_depDigest_toBytes`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_depDigestList_toBytes`,
  `Cslib.Crypto.Protocols.Transparency.exists_poly_length_depToBytes_hash`: shared dependent-digest
  serialization and polynomial length-bound helpers for parameter-indexed digest families.
* `Cslib.Crypto.Protocols.Transparency.stickyCollisionFold_toBytes`,
  `Cslib.Crypto.Protocols.Transparency.extractFoldInclusionCollision_toBytes`,
  `Cslib.Crypto.Protocols.Transparency.extractTwoInclusionCollision_toBytes`: injective
  `toBytes`-equivariance lemmas for `Common` collision extractors.
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Turing.MultiTapeTM

/-! ### Canonical self-delimiting base-128 (`LEB128`) byte encoding for `ℕ` -/

private def encNatBytesAux : ℕ → ℕ → List UInt8
  | 0, _ => []
  | fuel + 1, k =>
    if k < 128 then [UInt8.ofNat k]
    else UInt8.ofNat (k % 128 + 128) :: encNatBytesAux fuel (k / 128)

private theorem encNatBytesAux_eq_of_le :
    ∀ (f₁ f₂ k : ℕ), k < f₁ → k < f₂ → encNatBytesAux f₁ k = encNatBytesAux f₂ k
  | 0, _, _, h₁, _ => by omega
  | _, 0, _, _, h₂ => by omega
  | f₁ + 1, f₂ + 1, k, h₁, h₂ => by
    unfold encNatBytesAux
    split_ifs with hlt
    · rfl
    · congr 1
      exact encNatBytesAux_eq_of_le f₁ f₂ (k / 128) (by omega) (by omega)

/-- Canonical self-delimiting unsigned base-128 (LEB128) byte encoding of `k : ℕ`: every
continuation byte sets bit 7 (`≥ 128`), and the final byte clears bit 7 (`< 128`). For `k < 128`,
this emits the single byte `[UInt8.ofNat k]`. -/
@[expose] def encNatBytes (k : ℕ) : List UInt8 :=
  Nat.rec (motive := fun _ => ℕ → List UInt8)
    (fun _ => [])
    (fun _ ih m =>
      if m < 128 then [UInt8.ofNat m]
      else UInt8.ofNat (m % 128 + 128) :: ih (m / 128))
    (k + 1) k

private theorem encNatBytes_eq_aux (k : ℕ) : encNatBytes k = encNatBytesAux (k + 1) k := by
  suffices h : ∀ f m,
      Nat.rec (motive := fun _ => ℕ → List UInt8)
        (fun _ => [])
        (fun _ ih m =>
          if m < 128 then [UInt8.ofNat m]
          else UInt8.ofNat (m % 128 + 128) :: ih (m / 128))
        f m = encNatBytesAux f m from h (k + 1) k
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro m
    change (if m < 128 then _ else _) = _
    rw [encNatBytesAux]
    split_ifs
    · rfl
    · simp only [ih]

/-- For `k < 128`, `encNatBytes k` is the single byte `[UInt8.ofNat k]`. -/
@[simp, scoped grind =]
theorem encNatBytes_of_lt {k : ℕ} (h : k < 128) : encNatBytes k = [UInt8.ofNat k] := by
  rw [encNatBytes_eq_aux, encNatBytesAux, ite_eq_left h]

/-- `encNatBytes 0 = [0x00]`. -/
@[simp, scoped grind =]
theorem encNatBytes_zero : encNatBytes 0 = [0x00] := rfl

/-- Recursive unfolding of `encNatBytes k` for `128 ≤ k`. -/
theorem encNatBytes_of_ge {k : ℕ} (h : 128 ≤ k) :
    encNatBytes k = UInt8.ofNat (k % 128 + 128) :: encNatBytes (k / 128) := by
  have hnot : ¬ k < 128 := by omega
  rw [encNatBytes_eq_aux, encNatBytes_eq_aux, encNatBytesAux, ite_eq_right hnot]
  congr 1
  exact encNatBytesAux_eq_of_le k (k / 128 + 1) (k / 128) (by omega) (by omega)

private def encNatBytesImplLoop (k : ℕ) (acc : List UInt8) : List UInt8 :=
  if k < 128 then (UInt8.ofNat k :: acc).reverse
  else encNatBytesImplLoop (k / 128) (UInt8.ofNat (k % 128 + 128) :: acc)
termination_by k
decreasing_by omega

private theorem encNatBytesImplLoop_eq (k : ℕ) (acc : List UInt8) :
    encNatBytesImplLoop k acc = acc.reverse ++ encNatBytes k := by
  induction k using Nat.strong_induction_on generalizing acc with
  | ind k ih =>
    rw [encNatBytesImplLoop]
    by_cases h : k < 128
    · rw [ite_eq_left h, encNatBytes_of_lt h, List.reverse_cons]
    · rw [ite_eq_right h, encNatBytes_of_ge (by omega), ih (k / 128) (by omega),
        List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Logarithmic-time, constant-stack tail-recursive LEB128 byte encoder used by the compiler via
`@[csimp]` (`encNatBytes_eq_impl`) for `encNatBytes`. -/
def encNatBytesImpl (k : ℕ) : List UInt8 :=
  encNatBytesImplLoop k []

/-- Unconditional `@[csimp]` equivalence between `encNatBytes` and the logarithmic-time
tail-recursive encoder `encNatBytesImpl`. -/
@[csimp] theorem encNatBytes_eq_impl : @encNatBytes = @encNatBytesImpl := by
  funext k
  simpa only [encNatBytesImpl, List.reverse_nil, List.nil_append] using
    (encNatBytesImplLoop_eq k []).symm

/-- `encNatBytes k` is never empty. -/
theorem encNatBytes_ne_nil (k : ℕ) : encNatBytes k ≠ [] := by
  by_cases h : k < 128
  · simp [encNatBytes_of_lt h]
  · rw [encNatBytes_of_ge (by omega)]
    exact List.cons_ne_nil _ _

/-- Linear byte-length bound `(encNatBytes k).length ≤ k + 1`. -/
theorem length_encNatBytes_le (k : ℕ) : (encNatBytes k).length ≤ k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 128
    · rw [encNatBytes_of_lt h]
      simp
    · rw [encNatBytes_of_ge (by omega), List.length_cons]
      have hrec := ih (k / 128) (by omega)
      omega

scoped grind_pattern length_encNatBytes_le => encNatBytes k

/-- Prefix-freeness of `encNatBytes`: if `encNatBytes a ++ r₁ = encNatBytes b ++ r₂`, then
`a = b` and `r₁ = r₂`. -/
theorem encNatBytes_prefix_inj {a b : ℕ} {r₁ r₂ : List UInt8}
    (h : encNatBytes a ++ r₁ = encNatBytes b ++ r₂) : a = b ∧ r₁ = r₂ := by
  have hbyte : ∀ m < 256, (UInt8.ofNat m).toNat = m := fun m hm => by
    change m % 256 = m
    exact Nat.mod_eq_of_lt hm
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a < 128 <;> by_cases hb : b < 128
    · rw [encNatBytes_of_lt ha, encNatBytes_of_lt hb] at h
      simp only [List.singleton_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte a (by omega), hbyte b (by omega)] at hval
      exact ⟨hval, h.2⟩
    · rw [encNatBytes_of_lt ha, encNatBytes_of_ge (k := b) (by omega)] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte a (by omega), hbyte (b % 128 + 128) (by omega)] at hval
      omega
    · rw [encNatBytes_of_ge (k := a) (by omega), encNatBytes_of_lt hb] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte (a % 128 + 128) (by omega), hbyte b (by omega)] at hval
      omega
    · rw [encNatBytes_of_ge (k := a) (by omega), encNatBytes_of_ge (k := b) (by omega)] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have hval := congrArg UInt8.toNat h.1
      rw [hbyte (a % 128 + 128) (by omega), hbyte (b % 128 + 128) (by omega)] at hval
      obtain ⟨hdiv, hr⟩ := ih (a / 128) (by omega) h.2
      exact ⟨by omega, hr⟩

/-- `encNatBytes` is injective on `ℕ`. -/
theorem encNatBytes_injective : Function.Injective encNatBytes := fun _ _ h =>
  (encNatBytes_prefix_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

private structure NatBytesState where
  rem : ℕ
  done : Bool
  out : List UInt8

private enc_structure encNatBytesState : NatBytesState where
  rem : encUnary, done : encBool, out : encUInt8List

private def natBytesStep (s : NatBytesState) : NatBytesState :=
  if s.done then s
  else if s.rem < 128 then ⟨0, true, s.out ++ [UInt8.ofNat s.rem]⟩
  else ⟨s.rem / 128, false, s.out ++ [UInt8.ofNat (s.rem % 128 + 128)]⟩

private theorem natBytesStep_iterate_done (f : ℕ) (s : NatBytesState) (h : s.done = true) :
    natBytesStep^[f] s = s :=
  Function.iterate_fixed (by simp [natBytesStep, h]) f

private theorem natBytesStep_iterate_eq :
    ∀ (f k : ℕ) (acc : List UInt8), k < f →
      (natBytesStep^[f] ⟨k, false, acc⟩).out = acc ++ encNatBytesAux f k
  | 0, _, _, h => by omega
  | f + 1, k, acc, h => by
    rw [Function.iterate_succ_apply, natBytesStep, encNatBytesAux]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : k < 128
    · rw [ite_eq_left hlt, ite_eq_left hlt, natBytesStep_iterate_done f _ rfl]
    · rw [ite_eq_right hlt, ite_eq_right hlt,
        natBytesStep_iterate_eq f (k / 128) (acc ++ [UInt8.ofNat (k % 128 + 128)]) (by omega),
        List.append_assoc, List.singleton_append]

private theorem computableInPolyTime_natBytesStep :
    ComputableInPolyTime natBytesStep encNatBytesState encNatBytesState := by
  have hunaryToNat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInDegree.unaryToNat.computableInPolyTime
  have hofNat1 : ComputableInPolyTime (fun s : NatBytesState => UInt8.ofNat s.rem)
      encNatBytesState encUInt8 :=
    ComputableInPolyTime.uint8_ofNat' (hunaryToNat.comp (by realize_ppt))
  have hofNat2 : ComputableInPolyTime (fun s : NatBytesState => UInt8.ofNat (s.rem % 128 + 128))
      encNatBytesState encUInt8 :=
    ComputableInPolyTime.uint8_ofNat' (hunaryToNat.comp (by realize_ppt))
  have hsingle1 : ComputableInPolyTime (fun s : NatBytesState => [UInt8.ofNat s.rem])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_cons' hofNat1 (.const [])
  have hsingle2 : ComputableInPolyTime
      (fun s : NatBytesState => [UInt8.ofNat (s.rem % 128 + 128)])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_cons' hofNat2 (.const [])
  have happ1 : ComputableInPolyTime (fun s : NatBytesState => s.out ++ [UInt8.ofNat s.rem])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_append' (by realize_ppt) hsingle1
  have happ2 : ComputableInPolyTime
      (fun s : NatBytesState => s.out ++ [UInt8.ofNat (s.rem % 128 + 128)])
      encNatBytesState encUInt8List :=
    ComputableInPolyTime.uint8List_append' (by realize_ppt) hsingle2
  realize_ppt [natBytesStep]

/-- `encNatBytes` is computable in polynomial time on unary natural numbers. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_encNatBytes :
    ComputableInPolyTime encNatBytes encUnary encUInt8List := by
  have hiter := (ComputableInPolyTime.iterate_spec
    (encIn := encUnary) (encState := encNatBytesState)
    (count := fun n => n + 1) (init := fun n => ⟨n, false, []⟩) (step := natBytesStep)
    (by realize_ppt) (by realize_ppt) computableInPolyTime_natBytesStep
    (fun n i s => s.rem ≤ n ∧ s.out.length ≤ i)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun n i s _ hinv => by
      unfold natBytesStep
      split_ifs
      · exact ⟨hinv.1, by omega⟩
      · exact ⟨Nat.zero_le _, by simp; omega⟩
      · exact ⟨(Nat.div_le_self _ _).trans hinv.1, by simp; omega⟩)
    (size := fun n => 2 * n + 8 * (n + 1) + 20) (by growth_poly)
    (fun n i s hi hinv => by
      simp only [encNatBytesState_apply, length_encProd, encUnary_apply, encBool_apply,
        List.length_replicate, List.length_singleton, length_encUInt8List]
      omega)).1
  have hout : ComputableInPolyTime (fun n : ℕ => (natBytesStep^[n + 1] ⟨n, false, []⟩).out)
      encUnary encUInt8List :=
    (encNatBytesState_out_polyTime .id').comp hiter
  exact hout.of_enc_eq fun n => by
    rw [natBytesStep_iterate_eq (n + 1) n [] (Nat.lt_succ_self n), List.nil_append,
      ← encNatBytes_eq_aux]

/-! ### Shared digest-injectivity and collision-encoding bounds -/

/-- `DigestPairInjective H toBytes` immediately implies `Function.Injective toBytes` by pairing
both arguments with `H []`. -/
theorem injective_toBytes_of_digestPairInjective {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) :
    Function.Injective toBytes := fun a b hab =>
  (hpair (r₁ := H []) (r₂ := H []) (Or.inr ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩) (by rw [hab])).1

/-- Encoded bit-length bound for an optional byte-string collision pair whose components each
have encoded bit-length at most `U`. -/
theorem length_encByteCollisionOption_le {opt : Option (List UInt8 × List UInt8)} {U : ℕ}
    (h : match opt with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U) :
    (encByteCollisionOption opt).length ≤ 3 * U + 2 := by
  cases opt with
  | none => simp [encByteCollisionOption, encSilentOption_none]
  | some uv =>
    obtain ⟨h1, h2⟩ := h
    enc_len

/-- Each component of a pair `p ∈ l₁.zip l₂` has encoded length bounded by the sum of the encoded
lengths of `l₁` and `l₂`. -/
theorem length_enc_fst_snd_of_mem_zip {α : Type} (encA : α ↪ List Bool) {l₁ l₂ : List α}
    {p : α × α} (hmem : p ∈ l₁.zip l₂) :
    (encA p.1).length ≤ (encList encA l₁).length + (encList encA l₂).length ∧
      (encA p.2).length ≤ (encList encA l₁).length + (encList encA l₂).length :=
  ⟨(SizedListEncoding.length_elem_le (encL := encList encA) l₁ p.1
      (List.of_mem_zip hmem).1).trans (Nat.le_add_right _ _),
    (SizedListEncoding.length_elem_le (encL := encList encA) l₂ p.2
      (List.of_mem_zip hmem).2).trans (Nat.le_add_left _ _)⟩

/-! ### Generic sticky-collision fold and absorbing sum-state iteration compilers -/

private theorem taggedNodeInput_ne_of_digestLen {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    (tag : UInt8) (sibLeft : Prop) [Decidable sibLeft] {d₁ d₂ s₁ s₂ : D}
    (hw₁ : ∃ w₁, (toBytes d₁).length = (toBytes (H w₁)).length)
    (hw₂ : ∃ w₂, (toBytes d₂).length = (toBytes (H w₂)).length) (hne : d₁ ≠ d₂) :
    (if sibLeft then tag :: (toBytes s₁ ++ toBytes d₁)
      else tag :: (toBytes d₁ ++ toBytes s₁)) ≠
    (if sibLeft then tag :: (toBytes s₂ ++ toBytes d₂)
      else tag :: (toBytes d₂ ++ toBytes s₂)) := by
  by_cases hcond : sibLeft
  · simp only [hcond, ↓reduceIte]
    exact fun heq => hne (hpair (Or.inr ⟨hw₁, hw₂⟩) (List.tail_eq_of_cons_eq heq)).2
  · simp only [hcond, ↓reduceIte]
    exact fun heq => hne (hpair (Or.inl ⟨hw₁, hw₂⟩) (List.tail_eq_of_cons_eq heq)).1

/-- Given `DigestPairInjective H toBytes` and a domain-separated binary node preimage
`tag :: (toBytes l ++ toBytes r)`, placing two distinct `H`-output digests `d₁ ≠ d₂` on the same
side (`sibLeft` selecting whether `dᵢ` is the right or left child) produces distinct byte
preimages. -/
theorem taggedNodeInput_ne_of_digest_ne {D : Type*} {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    (tag : UInt8) (sibLeft : Prop) [Decidable sibLeft] {d₁ d₂ s₁ s₂ : D}
    (hw₁ : ∃ w₁, d₁ = H w₁) (hw₂ : ∃ w₂, d₂ = H w₂) (hne : d₁ ≠ d₂) :
    (if sibLeft then tag :: (toBytes s₁ ++ toBytes d₁)
      else tag :: (toBytes d₁ ++ toBytes s₁)) ≠
    (if sibLeft then tag :: (toBytes s₂ ++ toBytes d₂)
      else tag :: (toBytes d₂ ++ toBytes s₂)) :=
  taggedNodeInput_ne_of_digestLen hpair tag sibLeft
    (hw₁.imp fun _ h => congrArg (List.length ∘ toBytes) h)
    (hw₂.imp fun _ h => congrArg (List.length ∘ toBytes) h) hne

/-- Conditional domain-separated binary node preimage formatting
`if cond x then tag :: (toBytes (a x) ++ toBytes (b x)) else ...` is computable in polynomial
time whenever `toBytes`, `cond`, `a`, and `b` are. -/
theorem computableInPolyTime_condTaggedNodeInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) (tag : UInt8)
    {cond : γ → Bool} {a b : γ → D}
    (hcond : ComputableInPolyTime cond encIn encBool)
    (ha : ComputableInPolyTime a encIn encD)
    (hb : ComputableInPolyTime b encIn encD) :
    ComputableInPolyTime
      (fun x => if cond x then tag :: (toBytes (a x) ++ toBytes (b x))
                else tag :: (toBytes (b x) ++ toBytes (a x)))
      encIn encUInt8List := by
  have _ := htoBytes.comp ha
  have _ := htoBytes.comp hb
  realize_ppt

/-- Accumulator state for a bottom-up sticky-collision fold tracking auxiliary position metadata
`aux`, two parallel running digests `d₁, d₂`, and the first discovered byte-string collision
`found`. -/
structure CollisionFoldState (Aux D : Type) where
  /-- Auxiliary state threaded alongside the running digests (e.g., `(fn, sn)` or `()`). -/
  aux : Aux
  /-- Running digest for the first proof path. -/
  d₁ : D
  /-- Running digest for the second proof path. -/
  d₂ : D
  /-- First discovered byte-string collision `(u, v)`, sticky once `some`. -/
  found : Option (List UInt8 × List UInt8)

private enc_structure encCollisionFoldState (Aux : Type) (encAux : Aux ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : CollisionFoldState Aux D where
  aux : encAux, d₁ : encD, d₂ : encD, found : encByteCollisionOption

/-- One step of a bottom-up sticky-collision fold: once `st.found` is `some` or `stop st.aux`
holds, the state freezes; otherwise it constructs two candidate preimages `(u₁, u₂)`, hashes them
under `H`, records a collision whenever `u₁ ≠ u₂ ∧ H u₁ = H u₂`, and advances `aux` via
`nextAux`. -/
@[expose] def stickyCollisionStep {Aux D Elem : Type} [DecidableEq D]
    (H : List UInt8 → D) (stop : Aux → Bool) (nextAux : Aux → Aux)
    (pre₁ pre₂ : Aux → D → Elem → List UInt8)
    (st : CollisionFoldState Aux D) (elem : Elem) : CollisionFoldState Aux D :=
  if st.found.isSome || stop st.aux then st
  else
    let u₁ := pre₁ st.aux st.d₁ elem
    let u₂ := pre₂ st.aux st.d₂ elem
    let n₁ := H u₁
    let n₂ := H u₂
    let col := if u₁ ≠ u₂ ∧ n₁ = n₂ then some (u₁, u₂) else none
    ⟨nextAux st.aux, n₁, n₂, col⟩

/-- Run a bottom-up sticky-collision fold starting from two initial preimages `(u₁, u₂)` and
auxiliary state `initAux`, checking for an immediate collision before folding `elems`. -/
@[expose] def stickyCollisionFold {Aux D Elem : Type} [DecidableEq D]
    (H : List UInt8 → D) (stop : Aux → Bool) (nextAux : Aux → Aux)
    (pre₁ pre₂ : Aux → D → Elem → List UInt8)
    (initAux : Aux) (u₁ u₂ : List UInt8) (elems : List Elem) :
    Option (List UInt8 × List UInt8) :=
  let d₁ := H u₁
  let d₂ := H u₂
  let initFound := if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none
  (elems.foldl (stickyCollisionStep H stop nextAux pre₁ pre₂) ⟨initAux, d₁, d₂, initFound⟩).found

/-- Stickiness of `stickyCollisionStep`: once `st.found = some col`, folding any further elements
preserves `found = some col`. -/
theorem foldl_stickyCollisionStep_of_some {Aux D Elem : Type} [DecidableEq D]
    (H : List UInt8 → D) (stop : Aux → Bool) (nextAux : Aux → Aux)
    (pre₁ pre₂ : Aux → D → Elem → List UInt8)
    (elems : List Elem) (st : CollisionFoldState Aux D)
    {col : List UInt8 × List UInt8} (h : st.found = some col) :
    (elems.foldl (stickyCollisionStep H stop nextAux pre₁ pre₂) st).found = some col := by
  induction elems generalizing st with
  | nil => exact h
  | cons elem rest ih =>
    simp only [List.foldl_cons, stickyCollisionStep, h, Option.isSome_some, Bool.true_or,
      ↓reduceIte]
    exact ih _ h

/-- Divergence-to-collision induction for `stickyCollisionStep`: given a convergence relation `Conv`
whose base forces `d₁ = d₂` and whose step avoids `stop` and advances `(aux, d₁, d₂)` along
`(nextAux, H ∘ pre₁, H ∘ pre₂)`, any distinct `H`-output digests `d₁ ≠ d₂` satisfying `Conv`
yield an explicit collision `(u, v)` with `u ≠ v ∧ H u = H v`. -/
theorem foldl_stickyCollisionStep_spec {Aux D Elem : Type} [DecidableEq D]
    {H : List UInt8 → D} {stop : Aux → Bool} {nextAux : Aux → Aux}
    {pre₁ pre₂ : Aux → D → Elem → List UInt8}
    (Conv : Aux → D → D → List Elem → Prop)
    (hBase : ∀ aux d₁ d₂, Conv aux d₁ d₂ [] → d₁ = d₂)
    (hNotStop : ∀ aux d₁ d₂ elem rest, Conv aux d₁ d₂ (elem :: rest) → stop aux = false)
    (hStep : ∀ aux d₁ d₂ elem rest, Conv aux d₁ d₂ (elem :: rest) →
      Conv (nextAux aux) (H (pre₁ aux d₁ elem)) (H (pre₂ aux d₂ elem)) rest)
    (hInj : ∀ aux d₁ d₂ elem, (∃ w₁, d₁ = H w₁) → (∃ w₂, d₂ = H w₂) → d₁ ≠ d₂ →
      pre₁ aux d₁ elem ≠ pre₂ aux d₂ elem)
    {elems : List Elem} {aux : Aux} {d₁ d₂ : D}
    (hw₁ : ∃ w₁, d₁ = H w₁) (hw₂ : ∃ w₂, d₂ = H w₂) (hne : d₁ ≠ d₂)
    (hconv : Conv aux d₁ d₂ elems) :
    ∃ u v, (elems.foldl (stickyCollisionStep H stop nextAux pre₁ pre₂)
        ⟨aux, d₁, d₂, none⟩).found = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  induction elems generalizing aux d₁ d₂ with
  | nil => exact absurd (hBase aux d₁ d₂ hconv) hne
  | cons elem rest ih =>
    have hns := hNotStop aux d₁ d₂ elem rest hconv
    simp only [List.foldl_cons, stickyCollisionStep, Option.isSome_none, hns, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    have hu_ne := hInj aux d₁ d₂ elem hw₁ hw₂ hne
    by_cases hH : H (pre₁ aux d₁ elem) = H (pre₂ aux d₂ elem)
    · exact ⟨_, _, foldl_stickyCollisionStep_of_some H stop nextAux pre₁ pre₂ rest _
        (by simp [hu_ne, hH]), hu_ne, hH⟩
    · have hnone : (if pre₁ aux d₁ elem ≠ pre₂ aux d₂ elem ∧
          H (pre₁ aux d₁ elem) = H (pre₂ aux d₂ elem) then
          some (pre₁ aux d₁ elem, pre₂ aux d₂ elem) else none) = none := by
        simp [hH]
      rw [hnone]
      exact ih ⟨_, rfl⟩ ⟨_, rfl⟩ hH (hStep aux d₁ d₂ elem rest hconv)

/-- Full leaf-to-root soundness of `stickyCollisionFold`: distinct initial preimages `u₁ ≠ u₂`
whose digests converge under `Conv` yield an explicit `H`-collision `(u, v)`. -/
theorem stickyCollisionFold_spec {Aux D Elem : Type} [DecidableEq D]
    {H : List UInt8 → D} {stop : Aux → Bool} {nextAux : Aux → Aux}
    {pre₁ pre₂ : Aux → D → Elem → List UInt8}
    (Conv : Aux → D → D → List Elem → Prop)
    (hBase : ∀ aux d₁ d₂, Conv aux d₁ d₂ [] → d₁ = d₂)
    (hNotStop : ∀ aux d₁ d₂ elem rest, Conv aux d₁ d₂ (elem :: rest) → stop aux = false)
    (hStep : ∀ aux d₁ d₂ elem rest, Conv aux d₁ d₂ (elem :: rest) →
      Conv (nextAux aux) (H (pre₁ aux d₁ elem)) (H (pre₂ aux d₂ elem)) rest)
    (hInj : ∀ aux d₁ d₂ elem, (∃ w₁, d₁ = H w₁) → (∃ w₂, d₂ = H w₂) → d₁ ≠ d₂ →
      pre₁ aux d₁ elem ≠ pre₂ aux d₂ elem)
    {aux : Aux} {u₁ u₂ : List UInt8} {elems : List Elem}
    (hu_ne : u₁ ≠ u₂) (hconv : Conv aux (H u₁) (H u₂) elems) :
    ∃ u v, stickyCollisionFold H stop nextAux pre₁ pre₂ aux u₁ u₂ elems = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  unfold stickyCollisionFold
  dsimp only
  by_cases hH : H u₁ = H u₂
  · exact ⟨u₁, u₂, foldl_stickyCollisionStep_of_some H stop nextAux pre₁ pre₂ elems _
      (by simp [hu_ne, hH]), hu_ne, hH⟩
  · have hnone : (if u₁ ≠ u₂ ∧ H u₁ = H u₂ then some (u₁, u₂) else none) = none := by
      simp [hH]
    rw [hnone]
    exact foldl_stickyCollisionStep_spec Conv hBase hNotStop hStep hInj
      ⟨_, rfl⟩ ⟨_, rfl⟩ hH hconv

private theorem computableInPolyTime_stickyCollisionStep {Param Aux D Elem : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encAux : Aux ↪ List Bool}
    {encD : D ↪ List Bool} {encElem : Elem ↪ List Bool}
    {H : Param → List Bool → D} {stop : Aux → Bool} {nextAux : Aux → Aux}
    {pre₁ pre₂ : Aux → D → Elem → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hstop : ComputableInPolyTime stop encAux encBool)
    (hnext : ComputableInPolyTime nextAux encAux encAux)
    (hpre₁ : ComputableInPolyTime (fun q : (Aux × D) × Elem => pre₁ q.1.1 q.1.2 q.2)
      (encProd (encProd encAux encD) encElem) encUInt8List)
    (hpre₂ : ComputableInPolyTime (fun q : (Aux × D) × Elem => pre₂ q.1.1 q.1.2 q.2)
      (encProd (encProd encAux encD) encElem) encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × CollisionFoldState Aux D) × Elem =>
        stickyCollisionStep (byteHash H q.1.1) stop nextAux pre₁ pre₂ q.1.2 q.2)
      (encProd (encProd encParam (encCollisionFoldState Aux encAux D encD)) encElem)
      (encCollisionFoldState Aux encAux D encD) := by
  let encS := encProd (encProd encParam (encCollisionFoldState Aux encAux D encD)) encElem
  have hu1 : ComputableInPolyTime
      (fun q : (Param × CollisionFoldState Aux D) × Elem => pre₁ q.1.2.aux q.1.2.d₁ q.2)
      encS encUInt8List :=
    hpre₁.comp
      (g := fun q : (Param × CollisionFoldState Aux D) × Elem => ((q.1.2.aux, q.1.2.d₁), q.2))
      (by realize_ppt)
  have hu2 : ComputableInPolyTime
      (fun q : (Param × CollisionFoldState Aux D) × Elem => pre₂ q.1.2.aux q.1.2.d₂ q.2)
      encS encUInt8List :=
    hpre₂.comp
      (g := fun q : (Param × CollisionFoldState Aux D) × Elem => ((q.1.2.aux, q.1.2.d₂), q.2))
      (by realize_ppt)
  have _ := computableInPolyTime_byteHash hH (d := fun q => q.1.1) (by realize_ppt) hu1
  have _ := computableInPolyTime_byteHash hH (d := fun q => q.1.1) (by realize_ppt) hu2
  have _ : ComputableInPolyTime
      (fun q : (Param × CollisionFoldState Aux D) × Elem => stop q.1.2.aux) encS encBool :=
    hstop.comp (encIn := encS) (g := fun q => q.1.2.aux) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun q : (Param × CollisionFoldState Aux D) × Elem => nextAux q.1.2.aux) encS encAux :=
    hnext.comp (encIn := encS) (g := fun q => q.1.2.aux) (by realize_ppt)
  realize_ppt [stickyCollisionStep]

/-- Uniform polynomial-time compiler for `stickyCollisionFold`: any sticky-collision fold with
polynomial-time step components, polynomially bounded encoded digests, and a polynomially bounded
auxiliary state invariant `invAux` is computable in polynomial time. Collision preimage bit-lengths
are bounded automatically from `hpre₁.polyBounded_length` and `hpre₂.polyBounded_length`. -/
theorem computableInPolyTime_stickyCollisionFold {γ Param Aux D Elem : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encAux : Aux ↪ List Bool}
    {encD : D ↪ List Bool} {encElem : Elem ↪ List Bool}
    {H : Param → List Bool → D} {stop : Aux → Bool} {nextAux : Aux → Aux}
    {pre₁ pre₂ : Aux → D → Elem → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hstop : ComputableInPolyTime stop encAux encBool)
    (hnext : ComputableInPolyTime nextAux encAux encAux)
    (hpre₁ : ComputableInPolyTime (fun q : (Aux × D) × Elem => pre₁ q.1.1 q.1.2 q.2)
      (encProd (encProd encAux encD) encElem) encUInt8List)
    (hpre₂ : ComputableInPolyTime (fun q : (Aux × D) × Elem => pre₂ q.1.1 q.1.2 q.2)
      (encProd (encProd encAux encD) encElem) encUInt8List)
    {d : γ → Param} {initAux : γ → Aux} {u₁ u₂ : γ → List UInt8} {elems : γ → List Elem}
    (hd : ComputableInPolyTime d encIn encParam)
    (hinitAux : ComputableInPolyTime initAux encIn encAux)
    (hu₁ : ComputableInPolyTime u₁ encIn encUInt8List)
    (hu₂ : ComputableInPolyTime u₂ encIn encUInt8List)
    (helems : ComputableInPolyTime elems encIn (encList encElem))
    (invAux : γ → Aux → Prop)
    (hinv_init : ∀ x, invAux x (initAux x))
    (hinv_step : ∀ x a, invAux x a → invAux x (nextAux a))
    {sizeAux : γ → ℕ} (hsizeAux : PolyBounded (fun x => (encIn x).length) sizeAux)
    (hboundAux : ∀ x a, invAux x a → (encAux a).length ≤ sizeAux x) :
    ComputableInPolyTime
      (fun x => stickyCollisionFold (byteHash H (d x)) stop nextAux pre₁ pre₂
        (initAux x) (u₁ x) (u₂ x) (elems x))
      encIn encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨q₁, hq₁⟩ := hpre₁.polyBounded_length.exists_polynomial
  obtain ⟨q₂, hq₂⟩ := hpre₂.polyBounded_length.exists_polynomial
  let B := fun x : γ => poly.eval (encParam (d x)).length
  let M := fun x : γ => 2 * (2 * sizeAux x + 1 + B x) + 1 + (encList encElem (elems x)).length
  let U := fun x : γ =>
    (encUInt8List (u₁ x)).length + (encUInt8List (u₂ x)).length + q₁.eval (M x) + q₂.eval (M x)
  have hinit : ComputableInPolyTime
      (fun x : γ =>
        let d₁ := byteHash H (d x) (u₁ x)
        let d₂ := byteHash H (d x) (u₂ x)
        ({ aux := initAux x, d₁, d₂,
           found := if u₁ x ≠ u₂ x ∧ d₁ = d₂ then some (u₁ x, u₂ x) else none } :
          CollisionFoldState Aux D))
      encIn (encCollisionFoldState Aux encAux D encD) := by
    have _ := computableInPolyTime_byteHash hH hd hu₁
    have _ := computableInPolyTime_byteHash hH hd hu₂
    realize_ppt
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encL := encList encElem)
    (step := fun p st elem => stickyCollisionStep (byteHash H p) stop nextAux pre₁ pre₂ st elem)
    hd helems hinit (computableInPolyTime_stickyCollisionStep hH hstop hnext hpre₁ hpre₂)
    (fun x st => invAux x st.aux ∧ (encD st.d₁).length ≤ B x ∧ (encD st.d₂).length ≤ B x ∧
      match st.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x)
    (fun x => by
      refine ⟨hinv_init x, hpoly (d x) _, hpoly (d x) _, ?_⟩
      dsimp only [U]
      split_ifs
      · omega
      · trivial)
    (fun x st elem hmem ⟨haux, hd1, hd2, hfd⟩ => by
      unfold stickyCollisionStep
      by_cases hskip : (st.found.isSome || stop st.aux) = true
      · rw [ite_eq_left hskip]
        exact ⟨haux, hd1, hd2, hfd⟩
      · rw [ite_eq_right hskip]
        refine ⟨hinv_step x st.aux haux, hpoly (d x) _, hpoly (d x) _, ?_⟩
        dsimp only
        split_ifs
        · have hauxLen := hboundAux x st.aux haux
          have helemLen := SizedListEncoding.length_elem_le (encA := encElem)
            (encL := encList encElem) (elems x) elem hmem
          have hm1 : (encProd (encProd encAux encD) encElem ((st.aux, st.d₁), elem)).length ≤
              M x := by
            enc_len [M]
          have hm2 : (encProd (encProd encAux encD) encElem ((st.aux, st.d₂), elem)).length ≤
              M x := by
            enc_len [M]
          have h1 := (hq₁ ((st.aux, st.d₁), elem)).trans (Polynomial.eval_mono q₁ hm1)
          have h2 := (hq₂ ((st.aux, st.d₂), elem)).trans (Polynomial.eval_mono q₂ hm2)
          dsimp only [U] at h1 h2 ⊢
          omega
        · trivial)
    (size := fun x => 4 * sizeAux x + 8 * B x + 3 * U x + 16)
    (by
      have hB : PolyBounded (fun x => (encIn x).length) B :=
        PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval poly) hd.polyBounded_length
      have hM : PolyBounded (fun x => (encIn x).length) M := by
        dsimp only [M]
        growth_poly [hsizeAux, hB, helems.polyBounded_length]
      have hU : PolyBounded (fun x => (encIn x).length) U := by
        dsimp only [U]
        growth_poly [hu₁.polyBounded_length, hu₂.polyBounded_length,
          PolyBounded.of_polynomiallyBounded_comp
            (Cslib.PolynomiallyBounded.polynomial_eval q₁) hM,
          PolyBounded.of_polynomiallyBounded_comp
            (Cslib.PolynomiallyBounded.polynomial_eval q₂) hM]
      growth_poly [hsizeAux, hB, hU])
    (fun x st ⟨haux, hd1, hd2, hfd⟩ => by
      have hauxLen := hboundAux x st.aux haux
      have hfdLen := length_encByteCollisionOption_le (U := U x) hfd
      enc_len [encCollisionFoldState_apply])
  exact (encCollisionFoldState_found_polyTime Aux encAux D encD .id').comp hfold

/-- Lift a single-step transition `body : S → Out ⊕ S` into an absorbing sum-state transition
that leaves any terminal result `Sum.inl out` unchanged. -/
@[expose] def stickySumStep {Out S : Type} (body : S → Out ⊕ S) : Out ⊕ S → Out ⊕ S
  | Sum.inl out => Sum.inl out
  | Sum.inr s => body s

/-- `stickySumStep` leaves terminal `Sum.inl` results fixed. -/
@[simp]
theorem stickySumStep_inl {Out S : Type} (body : S → Out ⊕ S) (out : Out) :
    stickySumStep body (Sum.inl out) = Sum.inl out := rfl

/-- `stickySumStep` applies `body` on live `Sum.inr` states. -/
@[simp]
theorem stickySumStep_inr {Out S : Type} (body : S → Out ⊕ S) (s : S) :
    stickySumStep body (Sum.inr s) = body s := rfl

/-- Any number of iterations of `stickySumStep` leaves a terminal `Sum.inl` result fixed. -/
@[simp]
theorem iterate_stickySumStep_inl {Out S : Type} (body : S → Out ⊕ S) (k : ℕ) (out : Out) :
    (stickySumStep body)^[k] (Sum.inl out) = Sum.inl out :=
  Function.iterate_fixed rfl k

/-- Uniform polynomial-time compiler for absorbing sum-state iterations: if
`(stickySumStep (body (par x)))^[count x] (Sum.inr (init x)) = Sum.inl (f x)` where `body` is
computable in polynomial time and the live-state invariant `invS` is preserved on every `Sum.inr`
transition and implies a polynomially bounded encoded state size `sizeS x`, then `f` is computable
in polynomial time. Encoded sizes of terminal `Sum.inl` outputs are bounded automatically from
`hbody.polyBounded_length`. -/
theorem computableInPolyTime_stickySumIterate {γ π Out S : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {encOut : Out ↪ List Bool} {encS : S ↪ List Bool}
    {par : γ → π} {count : γ → ℕ} {init : γ → S}
    {body : π → S → Out ⊕ S} {f : γ → Out}
    (hpar : ComputableInPolyTime par encIn encP)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encS)
    (hbody : ComputableInPolyTime (fun q : π × S => body q.1 q.2)
      (encProd encP encS) (encSum encOut encS))
    (invS : γ → S → Prop)
    (hinit_inv : ∀ x, invS x (init x))
    (hstep_inv : ∀ x s s', invS x s → body (par x) s = Sum.inr s' → invS x s')
    {sizeS : γ → ℕ} (hsizeS : PolyBounded (fun x => (encIn x).length) sizeS)
    (hboundS : ∀ x s, invS x s → (encS s).length ≤ sizeS x)
    (heq : ∀ x, (stickySumStep (body (par x)))^[count x] (Sum.inr (init x)) = Sum.inl (f x)) :
    ComputableInPolyTime f encIn encOut := by
  by_cases hne : Nonempty γ
  · obtain ⟨x₀⟩ := hne
    obtain ⟨qBody, hqBody⟩ := hbody.polyBounded_length.exists_polynomial
    let M := fun x : γ => 2 * (encP (par x)).length + 1 + sizeS x
    let L := fun x : γ => max (qBody.eval (M x)) (sizeS x + 1)
    have hstep : ComputableInPolyTime
        (fun q : π × (Out ⊕ S) => stickySumStep (body q.1) q.2)
        (encProd encP (encSum encOut encS)) (encSum encOut encS) := by
      have hsum : ComputableInPolyTime
          (fun q : π × (Out ⊕ S) => q.2.elim Sum.inl (body q.1))
          (encProd encP (encSum encOut encS)) (encSum encOut encS) := by
        realize_ppt
      exact hsum.of_enc_eq fun ⟨_, st⟩ => by cases st <;> rfl
    have hiter := (ComputableInPolyTime.iterateWith_spec
      (encIn := encIn) (encPar := encP) (encState := encSum encOut encS)
      (par := par) (count := count) (init := fun x => Sum.inr (init x))
      (step := fun p => stickySumStep (body p))
      hpar hcount (by realize_ppt) hstep
      (fun x _ st => match st with
        | Sum.inl out => (encSum encOut encS (Sum.inl out)).length ≤ L x
        | Sum.inr s => invS x s)
      hinit_inv
      (fun x _ st _ hinv => by
        cases st with
        | inl out => exact hinv
        | inr s =>
          rw [stickySumStep_inr]
          cases hres : body (par x) s with
          | inl out =>
            have hs := hboundS x s hinv
            have hMle : (encProd encP encS (par x, s)).length ≤ M x := by
              enc_len [M]
            exact ((hres ▸ hqBody (par x, s)).trans (Polynomial.eval_mono qBody hMle)).trans
              (le_max_left _ _)
          | inr s' => exact hstep_inv x s s' hinv hres)
      (size := L)
      (by
        have hM : PolyBounded (fun x => (encIn x).length) M := by
          dsimp only [M]
          growth_poly [hpar.polyBounded_length, hsizeS]
        dsimp only [L]
        growth_poly [PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval qBody) hM, hsizeS])
      (fun x _ st _ hinv => by
        cases st with
        | inl out => exact hinv
        | inr s =>
          have hs := hboundS x s hinv
          have hlen : (encSum encOut encS (Sum.inr s)).length ≤ sizeS x + 1 := by
            rw [encSum_inr, List.length_cons]
            omega
          exact hlen.trans (le_max_right _ _))).1
    have hout : ComputableInPolyTime
        (fun x : γ =>
          ((stickySumStep (body (par x)))^[count x] (Sum.inr (init x))).elim id (fun _ => f x₀))
        encIn encOut := by
      have _ : ComputableInPolyTime (fun _ : γ => f x₀) encIn encOut := .const (f x₀)
      realize_ppt
    exact hout.of_enc_eq fun x => by
      rw [heq x]
      rfl
  · have : IsEmpty γ := not_nonempty_iff.mp hne
    exact ComputableInPolyTime.of_finite f

/-! ### Direct two-proof RFC 9162 inclusion collision extraction -/

private def twoIncNextAux (a : ℕ × ℕ) : ℕ × ℕ :=
  let q := if a.1 % 2 = 1 ∨ a.1 = a.2 then
    (fun x : ℕ × ℕ =>
      if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[a.1] (a.1, a.2)
    else a
  (q.1 / 2, q.2 / 2)

private def twoIncPre₁ {D : Type} (toBytes : D → List UInt8) (a : ℕ × ℕ) (d : D) (ps : D × D) :
    List UInt8 :=
  if a.1 % 2 = 1 ∨ a.1 = a.2 then nodeHashInput toBytes ps.1 d else nodeHashInput toBytes d ps.1

private def twoIncPre₂ {D : Type} (toBytes : D → List UInt8) (a : ℕ × ℕ) (d : D) (ps : D × D) :
    List UInt8 :=
  if a.1 % 2 = 1 ∨ a.1 = a.2 then nodeHashInput toBytes ps.2 d else nodeHashInput toBytes d ps.2

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two
converging RFC 9162 `foldInclusion` paths starting at the same node position `(fn, sn)` from
distinct digests `d₁ ≠ d₂`. -/
def extractFoldInclusionCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fn sn : ℕ) (d₁ d₂ : D) (proof₁ proof₂ : List D) :
    Option (List UInt8 × List UInt8) :=
  ((proof₁.zip proof₂).foldl
    (stickyCollisionStep H (fun a => a.2 == 0) twoIncNextAux
      (twoIncPre₁ toBytes) (twoIncPre₂ toBytes))
    ⟨(fn, sn), d₁, d₂, none⟩).found

private theorem foldInclusion_step_conv {D : Type} {H : List UInt8 → D}
    {toBytes : D → List UInt8} {fn sn : ℕ} {d₁ d₂ s₁ s₂ r : D} {t₁ t₂ : List D}
    (hf1 : foldInclusion H toBytes fn sn d₁ (s₁ :: t₁) = some r)
    (hf2 : foldInclusion H toBytes fn sn d₂ (s₂ :: t₂) = some r) :
    sn ≠ 0 ∧
      foldInclusion H toBytes (twoIncNextAux (fn, sn)).1 (twoIncNextAux (fn, sn)).2
        (H (twoIncPre₁ toBytes (fn, sn) d₁ (s₁, s₂))) t₁ = some r ∧
      foldInclusion H toBytes (twoIncNextAux (fn, sn)).1 (twoIncNextAux (fn, sn)).2
        (H (twoIncPre₂ toBytes (fn, sn) d₂ (s₁, s₂))) t₂ = some r := by
  simp only [foldInclusion] at hf1 hf2
  by_cases hsn : sn = 0
  · simp [hsn] at hf1
  · refine ⟨hsn, ?_, ?_⟩
    · by_cases hcond : fn % 2 = 1 ∨ fn = sn <;>
        simpa only [twoIncNextAux, twoIncPre₁, hsn, hcond, ↓reduceIte, nodeHash, nodeHashInput]
          using hf1
    · by_cases hcond : fn % 2 = 1 ∨ fn = sn <;>
        simpa only [twoIncNextAux, twoIncPre₂, hsn, hcond, ↓reduceIte, nodeHash, nodeHashInput]
          using hf2

/-- **Soundness of converging `foldInclusion` collision extraction**: given `DigestPairInjective`
and two distinct digests `d₁ ≠ d₂` whose serialized byte lengths match `H`-outputs, any two
`foldInclusion` paths converging from `(fn, sn, d₁)` and `(fn, sn, d₂)` to the same root `r` yield
an explicit `H`-collision via `extractFoldInclusionCollision`. -/
theorem extractFoldInclusionCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {fn sn : ℕ} {d₁ d₂ r : D} {proof₁ proof₂ : List D}
    (hlen₁ : ∃ w₁, (toBytes d₁).length = (toBytes (H w₁)).length)
    (hlen₂ : ∃ w₂, (toBytes d₂).length = (toBytes (H w₂)).length)
    (hne : d₁ ≠ d₂)
    (hf1 : foldInclusion H toBytes fn sn d₁ proof₁ = some r)
    (hf2 : foldInclusion H toBytes fn sn d₂ proof₂ = some r) :
    ∃ u v, extractFoldInclusionCollision H toBytes fn sn d₁ d₂ proof₁ proof₂ = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  rcases proof₁ with _ | ⟨s₁, t₁⟩ <;> rcases proof₂ with _ | ⟨s₂, t₂⟩
  · simp only [foldInclusion] at hf1 hf2
    split_ifs at hf1 hf2
    exact absurd ((Option.some.inj hf1).trans (Option.some.inj hf2).symm) hne
  · simp only [foldInclusion] at hf1 hf2
    split_ifs at hf1 hf2
  · simp only [foldInclusion] at hf1 hf2
    split_ifs at hf1 hf2
  · obtain ⟨hsn, hf1', hf2'⟩ := foldInclusion_step_conv hf1 hf2
    have hu_ne : twoIncPre₁ toBytes (fn, sn) d₁ (s₁, s₂) ≠
        twoIncPre₂ toBytes (fn, sn) d₂ (s₁, s₂) :=
      taggedNodeInput_ne_of_digestLen hpair 0x01 (fn % 2 = 1 ∨ fn = sn) hlen₁ hlen₂ hne
    unfold extractFoldInclusionCollision
    simp only [List.zip_cons_cons, List.foldl_cons, stickyCollisionStep, Option.isSome_none,
      beq_eq_false_iff_ne.mpr hsn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hH : H (twoIncPre₁ toBytes (fn, sn) d₁ (s₁, s₂)) =
        H (twoIncPre₂ toBytes (fn, sn) d₂ (s₁, s₂))
    · exact ⟨_, _, foldl_stickyCollisionStep_of_some H _ _ _ _ (t₁.zip t₂) _
        (by simp [hu_ne, hH]), hu_ne, hH⟩
    · rw [ite_eq_right (by simp [hH])]
      refine foldl_stickyCollisionStep_spec
        (fun (a : ℕ × ℕ) x₁ x₂ elems => ∃ p₁ p₂ r', p₁.zip p₂ = elems ∧
          foldInclusion H toBytes a.1 a.2 x₁ p₁ = some r' ∧
          foldInclusion H toBytes a.1 a.2 x₂ p₂ = some r')
        (fun _ _ _ ⟨p₁, p₂, _, hzip, h1, h2⟩ => by
          rcases p₁ with _ | ⟨_, _⟩ <;> rcases p₂ with _ | ⟨_, _⟩ <;>
            simp only [foldInclusion, List.zip_cons_cons, reduceCtorEq] at hzip h1 h2
          · split_ifs at h1 h2
            exact (Option.some.inj h1).trans (Option.some.inj h2).symm
          · split_ifs at h1 h2
          · split_ifs at h1 h2)
        (fun _ _ _ _ _ ⟨p₁, p₂, _, hzip, h1, h2⟩ => by
          rcases p₁ with _ | ⟨_, _⟩
          · simp at hzip
          · rcases p₂ with _ | ⟨_, _⟩
            · simp at hzip
            · exact beq_false_of_ne (foldInclusion_step_conv h1 h2).1)
        (fun ⟨a, b⟩ _ _ _ _ ⟨p₁, p₂, r', hzip, h1, h2⟩ => by
          rcases p₁ with _ | ⟨_, u₁⟩
          · simp at hzip
          · rcases p₂ with _ | ⟨_, u₂⟩
            · simp at hzip
            · simp only [List.zip_cons_cons, List.cons.injEq] at hzip
              obtain ⟨rfl, rfl⟩ := hzip
              obtain ⟨_, h1', h2'⟩ := foldInclusion_step_conv h1 h2
              exact ⟨u₁, u₂, r', rfl, h1', h2'⟩)
        (fun a _ _ _ hw₁ hw₂ hne' =>
          taggedNodeInput_ne_of_digest_ne hpair 0x01 (a.1 % 2 = 1 ∨ a.1 = a.2) hw₁ hw₂ hne')
        ⟨_, rfl⟩ ⟨_, rfl⟩ hH ⟨t₁, t₂, r, rfl, hf1', hf2'⟩

private theorem computableInPolyTime_twoIncNextAux :
    ComputableInPolyTime twoIncNextAux (encProd encNat encNat) (encProd encNat encNat) := by
  have _ := computableInPolyTime_shiftRightWhileEven_encNat
  realize_ppt [twoIncNextAux]

private theorem twoIncNextAux_le {fn sn : ℕ} (a : ℕ × ℕ) (ha1 : a.1 ≤ fn) (ha2 : a.2 ≤ sn) :
    (twoIncNextAux a).1 ≤ fn ∧ (twoIncNextAux a).2 ≤ sn := by
  unfold twoIncNextAux
  have hsh := halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) a.1 a.1 a.2
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hsh
  split_ifs
  · exact ⟨(Nat.div_le_self _ _).trans (hsh.1.trans ha1),
      (Nat.div_le_self _ _).trans (hsh.2.trans ha2)⟩
  · exact ⟨(Nat.div_le_self _ _).trans ha1, (Nat.div_le_self _ _).trans ha2⟩

private theorem computableInPolyTime_twoIncPre {D : Type} {encD : D ↪ List Bool}
    {toBytes : D → List UInt8} (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (proj : D × D → D) (hproj : ComputableInPolyTime proj (encProd encD encD) encD) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × D) × (D × D) =>
        if q.1.1.1 % 2 = 1 ∨ q.1.1.1 = q.1.1.2 then nodeHashInput toBytes (proj q.2) q.1.2
        else nodeHashInput toBytes q.1.2 (proj q.2))
      (encProd (encProd (encProd encNat encNat) encD) (encProd encD encD)) encUInt8List :=
  (computableInPolyTime_condTaggedNodeInput htoBytes 0x01
    (cond := fun q : ((ℕ × ℕ) × D) × (D × D) => decide (q.1.1.1 % 2 = 1 ∨ q.1.1.1 = q.1.1.2))
    (a := fun q => proj q.2) (b := fun q => q.1.2)
    (by realize_ppt) (hproj.comp (.snd _ _)) (by realize_ppt)).of_enc_eq fun _ => by
    simp only [nodeHashInput, decide_eq_true_eq]

private theorem length_encUInt8List_twoIncNode_le {D : Type} {encD : D ↪ List Bool}
    {toBytes : D → List UInt8} {qBytes : Polynomial ℕ}
    (hqBytes : ∀ a, (encUInt8List (toBytes a)).length ≤ qBytes.eval (encD a).length)
    (cond : Prop) [Decidable cond] {d s : D} {B P : ℕ}
    (hd : (encD d).length ≤ B) (hs : (encD s).length ≤ P) :
    (encUInt8List (if cond then nodeHashInput toBytes s d else nodeHashInput toBytes d s)).length ≤
      8 + qBytes.eval B + qBytes.eval P := by
  have h1 := (hqBytes d).trans (Polynomial.eval_mono qBytes hd)
  have h2 := (hqBytes s).trans (Polynomial.eval_mono qBytes hs)
  split_ifs <;> simp only [nodeHashInput, length_encUInt8List, List.length_cons,
    List.length_append] at h1 h2 ⊢ <;> omega

/-- `extractFoldInclusionCollision` is computable in polynomial time on binary-encoded (`encNat`)
`(fn, sn)` inputs whenever `H` and `toBytes` are computable in polynomial time and `H`'s encoded
digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractFoldInclusionCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ p : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ p.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {fn sn : γ → ℕ} {d₁ d₂ : γ → D} {proof₁ proof₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hfn : ComputableInPolyTime fn encIn encNat)
    (hsn : ComputableInPolyTime sn encIn encNat)
    (hd₁ : ComputableInPolyTime d₁ encIn encD)
    (hd₂ : ComputableInPolyTime d₂ encIn encD)
    (hproof₁ : ComputableInPolyTime proof₁ encIn (encList encD))
    (hproof₂ : ComputableInPolyTime proof₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractFoldInclusionCollision (byteHash H (d x)) toBytes
        (fn x) (sn x) (d₁ x) (d₂ x) (proof₁ x) (proof₂ x))
      encIn encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let B := fun x : γ =>
    poly.eval (encParam (d x)).length + (encD (d₁ x)).length + (encD (d₂ x)).length
  let U := fun x : γ =>
    8 + qBytes.eval (B x) + qBytes.eval ((encList encD (proof₁ x)).length +
      (encList encD (proof₂ x)).length)
  have hfold := ComputableInPolyTime.foldlWith_inv (encL := encList (encProd encD encD))
    (step := fun p st elem => stickyCollisionStep (byteHash H p) (fun a => a.2 == 0) twoIncNextAux
      (twoIncPre₁ toBytes) (twoIncPre₂ toBytes) st elem)
    hd (by realize_ppt : ComputableInPolyTime (fun x => (proof₁ x).zip (proof₂ x)) encIn _)
    (by realize_ppt : ComputableInPolyTime
      (fun x => (⟨(fn x, sn x), d₁ x, d₂ x, none⟩ : CollisionFoldState (ℕ × ℕ) D)) encIn
      (encCollisionFoldState (ℕ × ℕ) (encProd encNat encNat) D encD))
    (computableInPolyTime_stickyCollisionStep hH (by realize_ppt) computableInPolyTime_twoIncNextAux
      (computableInPolyTime_twoIncPre htoBytes Prod.fst (.fst encD encD))
      (computableInPolyTime_twoIncPre htoBytes Prod.snd (.snd encD encD)))
    (fun x st => st.aux.1 ≤ fn x ∧ st.aux.2 ≤ sn x ∧ (encD st.d₁).length ≤ B x ∧
      (encD st.d₂).length ≤ B x ∧ match st.found with
      | none => True | some (u, v) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x)
    (fun _ => ⟨le_rfl, le_rfl, Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
      Nat.le_add_left _ _, trivial⟩)
    (fun x st elem hmem ⟨ha1, ha2, h1, h2, hfd⟩ => by
      unfold stickyCollisionStep
      split_ifs
      · exact ⟨ha1, ha2, h1, h2, hfd⟩
      · obtain ⟨hn1, hn2⟩ := twoIncNextAux_le st.aux ha1 ha2
        obtain ⟨hp1, hp2⟩ := length_enc_fst_snd_of_mem_zip encD hmem
        have hB1 : ∀ y, (encD (H (d x) y)).length ≤ B x := fun y =>
          (hpoly (d x) y).trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        refine ⟨hn1, hn2, hB1 _, hB1 _, ?_⟩
        dsimp only
        split_ifs
        · exact ⟨length_encUInt8List_twoIncNode_le hqBytes _ h1 hp1,
            length_encUInt8List_twoIncNode_le hqBytes _ h2 hp2⟩
        · trivial)
    (size := fun x => 8 * (encNat (fn x)).length + 4 * (encNat (sn x)).length +
      8 * B x + 3 * U x + 20)
    (by
      have hB : PolyBounded (fun x => (encIn x).length) B := by
        growth_poly [PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval poly) hd.polyBounded_length,
          hd₁.polyBounded_length, hd₂.polyBounded_length]
      have hP : PolyBounded (fun x => (encIn x).length)
          (fun x => (encList encD (proof₁ x)).length + (encList encD (proof₂ x)).length) := by
        growth_poly [hproof₁.polyBounded_length, hproof₂.polyBounded_length]
      have hU : PolyBounded (fun x => (encIn x).length) U := by
        growth_poly [PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval qBytes) hB,
          PolyBounded.of_polynomiallyBounded_comp
            (Cslib.PolynomiallyBounded.polynomial_eval qBytes) hP]
      growth_poly [hfn.polyBounded_length, hsn.polyBounded_length, hB, hU])
    (fun x st ⟨ha1, ha2, h1, h2, hfd⟩ => by
      have hlen1 := length_encNat_mono ha1
      have hlen2 := length_encNat_mono ha2
      have hfdLen := length_encByteCollisionOption_le (U := U x) hfd
      enc_len [encCollisionFoldState_apply])
  exact (encCollisionFoldState_found_polyTime (ℕ × ℕ) (encProd encNat encNat) D encD .id').comp
    hfold

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) directly
from two RFC 9162 inclusion proofs `proof₁`, `proof₂` opening the same `(index, size, root)` to
distinct leaves `leaf₁ ≠ leaf₂`, without requiring the underlying leaf list. -/
def extractTwoInclusionCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (index size : ℕ) (leaf₁ leaf₂ : List UInt8)
    (proof₁ proof₂ : List D) : Option (List UInt8 × List UInt8) :=
  stickyCollisionFold H (fun a => a.2 == 0) twoIncNextAux (twoIncPre₁ toBytes) (twoIncPre₂ toBytes)
    (index, size - 1) (leafHashInput leaf₁) (leafHashInput leaf₂) (proof₁.zip proof₂)

/-- **Fold-level soundness of `extractTwoInclusionCollision`**: whenever two `foldInclusion` paths
open the same `(index, size - 1, root)` from distinct leaves `leaf₁ ≠ leaf₂`,
`extractTwoInclusionCollision` explicitly constructs an `H`-collision `(u, v)`. -/
theorem extractTwoInclusionCollision_of_foldInclusion {D : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {index size : ℕ} {leaf₁ leaf₂ : List UInt8} {proof₁ proof₂ : List D} {root : D}
    (hne : leaf₁ ≠ leaf₂)
    (hf1 : foldInclusion H toBytes index (size - 1) (leafHash H leaf₁) proof₁ = some root)
    (hf2 : foldInclusion H toBytes index (size - 1) (leafHash H leaf₂) proof₂ = some root) :
    ∃ u v, extractTwoInclusionCollision H toBytes index size leaf₁ leaf₂ proof₁ proof₂ =
        some (u, v) ∧ u ≠ v ∧ H u = H v := by
  have hu_ne : leafHashInput leaf₁ ≠ leafHashInput leaf₂ := leafHashInput_injective.ne hne
  unfold extractTwoInclusionCollision stickyCollisionFold
  dsimp only
  by_cases hH : H (leafHashInput leaf₁) = H (leafHashInput leaf₂)
  · exact ⟨_, _, foldl_stickyCollisionStep_of_some H _ _ _ _ (proof₁.zip proof₂) _
      (by simp [hu_ne, hH]), hu_ne, hH⟩
  · have hnone : (if leafHashInput leaf₁ ≠ leafHashInput leaf₂ ∧
        H (leafHashInput leaf₁) = H (leafHashInput leaf₂) then
        some (leafHashInput leaf₁, leafHashInput leaf₂) else none) = none := by
      simp [hH]
    rw [hnone]
    exact extractFoldInclusionCollision_spec hpair ⟨_, rfl⟩ ⟨_, rfl⟩ hH hf1 hf2

/-- **Soundness of two-proof RFC 9162 inclusion collision extraction**: whenever two inclusion
proofs open the same `(index, size, root)` to distinct leaves `leaf₁ ≠ leaf₂`,
`extractTwoInclusionCollision` explicitly constructs an `H`-collision `(u, v)`. -/
theorem extractTwoInclusionCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {index size : ℕ} {leaf₁ leaf₂ : List UInt8} {proof₁ proof₂ : List D} {root : D}
    (hne : leaf₁ ≠ leaf₂)
    (h1 : verifyInclusion H toBytes index size leaf₁ proof₁ root = true)
    (h2 : verifyInclusion H toBytes index size leaf₂ proof₂ root = true) :
    ∃ u v, extractTwoInclusionCollision H toBytes index size leaf₁ leaf₂ proof₁ proof₂ =
        some (u, v) ∧ u ≠ v ∧ H u = H v := by
  unfold verifyInclusion at h1 h2
  by_cases hle : size ≤ index
  · simp [hle] at h1
  · simp only [hle, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact extractTwoInclusionCollision_of_foldInclusion hpair hne h1.2 h2.2

/-- `extractTwoInclusionCollision` is computable in polynomial time on binary-encoded (`encNat`)
index and size inputs whenever `H` and `toBytes` are computable in polynomial time and `H`'s
encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractTwoInclusionCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ p : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ p.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {index size : γ → ℕ} {leaf₁ leaf₂ : γ → List UInt8}
    {proof₁ proof₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hindex : ComputableInPolyTime index encIn encNat)
    (hsize : ComputableInPolyTime size encIn encNat)
    (hleaf₁ : ComputableInPolyTime leaf₁ encIn encUInt8List)
    (hleaf₂ : ComputableInPolyTime leaf₂ encIn encUInt8List)
    (hproof₁ : ComputableInPolyTime proof₁ encIn (encList encD))
    (hproof₂ : ComputableInPolyTime proof₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractTwoInclusionCollision (byteHash H (d x)) toBytes
        (index x) (size x) (leaf₁ x) (leaf₂ x) (proof₁ x) (proof₂ x))
      encIn encByteCollisionOption := by
  exact computableInPolyTime_stickyCollisionFold hH hDlen
    (by realize_ppt) computableInPolyTime_twoIncNextAux
    (computableInPolyTime_twoIncPre htoBytes Prod.fst (.fst encD encD))
    (computableInPolyTime_twoIncPre htoBytes Prod.snd (.snd encD encD))
    hd (by realize_ppt)
    (computableInPolyTime_leafHashInput hleaf₁) (computableInPolyTime_leafHashInput hleaf₂)
    (by realize_ppt)
    (fun x a => a.1 ≤ index x ∧ a.2 ≤ size x)
    (fun _ => ⟨le_rfl, Nat.sub_le _ _⟩)
    (fun _ a ⟨ha1, ha2⟩ => twoIncNextAux_le a ha1 ha2)
    (sizeAux := fun x => 2 * (encNat (index x)).length + 1 + (encNat (size x)).length)
    (by growth_poly [hindex.polyBounded_length, hsize.polyBounded_length])
    (fun _ _ ⟨ha1, ha2⟩ => by
      have h1 := length_encNat_mono ha1
      have h2 := length_encNat_mono ha2
      simp only [length_encProd]
      omega)

/-! ### Shared dependent-digest polytime and `toBytes`-transport helpers -/

/-- Serialize a parameter-indexed digest `z q : Digest (d q)` via `toBytes (d q)` in polynomial
time given a polynomial-time encoded digest bit-string `y q = encDigest (d q) (z q)`. -/
theorem computableInPolyTime_depDigest_toBytes {γ Param : Type} {Digest : Param → Type}
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool}
    {encDigest : (d : Param) → Digest d ↪ List Bool}
    {toBytes : (d : Param) → Digest d → List UInt8}
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {d : γ → Param} {y : γ → List Bool} {z : ∀ q, Digest (d q)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hy : ComputableInPolyTime y encIn encBits)
    (hzy : ∀ q, y q = encDigest (d q) (z q)) :
    ComputableInPolyTime (fun q => toBytes (d q) (z q)) encIn encUInt8List :=
  htoBytes.comp ((hd.prod hy).of_enc_eq
    (g := fun q => Sigma.mk (d q) (z q)) fun q => by
      simp only [Cslib.Encoding.encSigma_apply, encProd_apply, encBits_apply, hzy q])

/-- Serialize a list of parameter-indexed digests `ys q : List (Digest (d q))` elementwise via
`toBytes (d q)` in polynomial time given the encoded bit-string list
`xs q = (ys q).map (encDigest (d q))`. -/
theorem computableInPolyTime_depDigestList_toBytes {γ Param : Type} {Digest : Param → Type}
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool}
    {encDigest : (d : Param) → Digest d ↪ List Bool}
    {toBytes : (d : Param) → Digest d → List UInt8}
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {d : γ → Param} {xs : γ → List (List Bool)} {ys : ∀ q, List (Digest (d q))}
    (hd : ComputableInPolyTime d encIn encParam)
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hxy : ∀ q, xs q = (ys q).map (encDigest (d q))) :
    ComputableInPolyTime (fun q => (ys q).map (toBytes (d q))) encIn (encList encUInt8List) :=
  ((ComputableInPolyTime.map htoBytes).comp
    ((ComputableInPolyTime.mapWith (.id' (encIn := encProd encParam encBits)) hd hxs).of_enc_eq
      (encD := encList (Cslib.Encoding.encSigma encParam encDigest))
      (g := fun q => (ys q).map (Sigma.mk (d q))) fun q => by
        rw [hxy q, encList_eq_encList_bits_map (Cslib.Encoding.encSigma encParam encDigest),
          encList_eq_encList_bits_map (encProd encParam encBits)]
        simp only [List.map_map]
        rfl)).of_enc_eq (encD := encList encUInt8List) fun _ => by
    simp [List.map_map, Function.comp_def]

/-- If `encDigest d (H d x)` has bit-length bounded by a polynomial in `(encParam d).length` and
`toBytes` is computable in polynomial time on `encSigma encParam encDigest`, then
`encUInt8List (toBytes d (H d x))` is also polynomially bounded in `(encParam d).length`. -/
theorem exists_poly_length_depToBytes_hash {Param : Type} {Digest : Param → Type}
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List) :
    ∃ p : Polynomial ℕ,
      ∀ d x, (encUInt8List (toBytes d (H d x))).length ≤ p.eval (encParam d).length := by
  obtain ⟨poly, hpoly⟩ := hDlen
  let sz : Param × List Bool → ℕ := fun q => (encParam q.1).length
  have hbd : PolyBounded sz (fun q =>
      (Cslib.Encoding.encSigma encParam encDigest ⟨q.1, H q.1 q.2⟩).length) :=
    (((PolyBounded.const 2).mul .self).add (.const 1) |>.add
      (PolyBounded.of_polynomiallyBounded sz
        (Cslib.PolynomiallyBounded.polynomial_eval poly))).mono fun q => by
      have := hpoly q.1 q.2
      simpa [sz, Cslib.Encoding.length_encSigma] using by omega
  obtain ⟨p, hp⟩ := (htoBytes.polyBounded_length.comp hbd).exists_polynomial
  exact ⟨p, fun d x => hp (d, x)⟩

private theorem foldl_stickyCollisionStep_toBytes {Aux D D' Elem Elem' : Type}
    [DecidableEq D] [DecidableEq D'] {H : List UInt8 → D} {toBytes : D → D'}
    (hinj : Function.Injective toBytes) {stop : Aux → Bool} {nextAux : Aux → Aux}
    {pre₁ pre₂ : Aux → D → Elem → List UInt8} {pre₁' pre₂' : Aux → D' → Elem' → List UInt8}
    (mapElem : Elem → Elem')
    (hpre₁ : ∀ aux d e, pre₁' aux (toBytes d) (mapElem e) = pre₁ aux d e)
    (hpre₂ : ∀ aux d e, pre₂' aux (toBytes d) (mapElem e) = pre₂ aux d e)
    (es : List Elem) (st : CollisionFoldState Aux D) :
    ((es.map mapElem).foldl (stickyCollisionStep (fun xs => toBytes (H xs)) stop nextAux
      pre₁' pre₂') ⟨st.aux, toBytes st.d₁, toBytes st.d₂, st.found⟩).found =
    (es.foldl (stickyCollisionStep H stop nextAux pre₁ pre₂) st).found := by
  induction es generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.foldl_cons, stickyCollisionStep]
    by_cases hstop : (st.found.isSome || stop st.aux) = true
    · rw [ite_eq_left hstop, ite_eq_left hstop]
      exact ih st
    · rw [ite_eq_right hstop, ite_eq_right hstop]
      simp only [hpre₁, hpre₂, hinj.eq_iff]
      exact ih ⟨nextAux st.aux, H (pre₁ st.aux st.d₁ e), H (pre₂ st.aux st.d₂ e), _⟩

/-- Transporting a `stickyCollisionFold` across an injective digest map `toBytes : D → D'`
(with element map `mapElem : Elem → Elem'`) leaves the extracted byte-string collision unchanged
whenever the preimage builders are invariant under `(toBytes, mapElem)`. -/
theorem stickyCollisionFold_toBytes {Aux D D' Elem Elem' : Type} [DecidableEq D] [DecidableEq D']
    {H : List UInt8 → D} {toBytes : D → D'} (hinj : Function.Injective toBytes)
    {stop : Aux → Bool} {nextAux : Aux → Aux}
    {pre₁ pre₂ : Aux → D → Elem → List UInt8}
    {pre₁' pre₂' : Aux → D' → Elem' → List UInt8}
    (mapElem : Elem → Elem')
    (hpre₁ : ∀ aux d e, pre₁' aux (toBytes d) (mapElem e) = pre₁ aux d e)
    (hpre₂ : ∀ aux d e, pre₂' aux (toBytes d) (mapElem e) = pre₂ aux d e)
    (initAux : Aux) (u₁ u₂ : List UInt8) (elems : List Elem) :
    stickyCollisionFold (fun xs => toBytes (H xs)) stop nextAux pre₁' pre₂' initAux u₁ u₂
        (elems.map mapElem) =
      stickyCollisionFold H stop nextAux pre₁ pre₂ initAux u₁ u₂ elems := by
  unfold stickyCollisionFold
  simp only [hinj.eq_iff]
  exact foldl_stickyCollisionStep_toBytes hinj mapElem hpre₁ hpre₂ elems ⟨initAux, H u₁, H u₂, _⟩

/-- Serializing `H`, initial digests, and proof digests through an injective `toBytes` leaves
`extractFoldInclusionCollision` unchanged. -/
theorem extractFoldInclusionCollision_toBytes {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (fn sn : ℕ) (d₁ d₂ : D) (proof₁ proof₂ : List D) :
    extractFoldInclusionCollision (fun xs => toBytes (H xs)) id fn sn (toBytes d₁) (toBytes d₂)
        (proof₁.map toBytes) (proof₂.map toBytes) =
      extractFoldInclusionCollision H toBytes fn sn d₁ d₂ proof₁ proof₂ := by
  unfold extractFoldInclusionCollision
  rw [List.zip_map]
  exact foldl_stickyCollisionStep_toBytes hinj (Prod.map toBytes toBytes)
    (fun _ _ _ => by simp [twoIncPre₁, nodeHashInput])
    (fun _ _ _ => by simp [twoIncPre₂, nodeHashInput]) _ ⟨(fn, sn), d₁, d₂, none⟩

/-- Serializing `H` and proof digests through an injective `toBytes` leaves
`extractTwoInclusionCollision` unchanged. -/
theorem extractTwoInclusionCollision_toBytes {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (index size : ℕ) (leaf₁ leaf₂ : List UInt8) (proof₁ proof₂ : List D) :
    extractTwoInclusionCollision (fun xs => toBytes (H xs)) id index size leaf₁ leaf₂
        (proof₁.map toBytes) (proof₂.map toBytes) =
      extractTwoInclusionCollision H toBytes index size leaf₁ leaf₂ proof₁ proof₂ := by
  unfold extractTwoInclusionCollision
  rw [List.zip_map]
  exact stickyCollisionFold_toBytes hinj (Prod.map toBytes toBytes)
    (fun _ _ _ => by simp [twoIncPre₁, nodeHashInput])
    (fun _ _ _ => by simp [twoIncPre₂, nodeHashInput]) _ _ _ _

end Cslib.Crypto.Protocols.Transparency
