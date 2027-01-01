/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Native
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.NTT
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.SeedExpansion
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.ByteEncoding
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Byte-Level `MLKEM768` & `MLKEM1024` `ComponentKEM` Adapters

This module instantiates the CFRG hybrid-KEM `ComponentKEM` interface
(`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed`) for `ML-KEM-768` and
`ML-KEM-1024` matching `draft-irtf-cfrg-concrete-hybrid-kems` ([ConnollyBarnes2026], Section 3.2.1)
and NIST FIPS 203 ([NISTFIPS203], Sections 6–7):

* **ML-KEM-768** (`mlkem768ByteSizes`): `Nseed = 64`, `Nek = 1184`, `Ndk = 64`, `Nct = 1088`,
  `Nss = 32`.
* **ML-KEM-1024** (`mlkem1024ByteSizes`): `Nseed = 64`, `Nek = 1568`, `Ndk = 64`, `Nct = 1568`,
  `Nss = 32`.

The wire-level adapter connects directly to existing `CslibFrontier` primitives with zero parallel
definitions:

* Encapsulation-key serialization, FIPS 203 Section 7.2 modulus checks (`ek` decoding validation),
  ciphertext length checks (Section 7.3), and 64-byte seed `(d, z)` parsing reuse
  `CslibFrontier.Crypto.Protocols.KEM.MLKEM.ByteEncoding` (which in turn wraps `Encoding.lean`,
  `CiphertextEncoding.lean`, and `SeedExpansion.lean`).
* Core decapsulation delegates directly to `MLKEMTransform.decapsWith`
  (`CslibFrontier.Crypto.Protocols.KEM.MLKEM`) over `toExplicitCoinPKE P`.
* Concrete FIPS 203 hash/PRF/CBD helpers (`fipsMLKEMByteOracles`) reuse `Keccak.sha3512`,
  `Keccak.sha3256`, `Keccak.shake256`, `Keccak.bytesToBitsLE`, `Keccak.fixedBytesEquivBitsLE`,
  `SeedExpansion.prf`, `SeedExpansion.matrixAcceptedPrefix`, and `Native.cbdResidues`.

## Model boundary

* Consistent with `CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`, internal K-PKE arithmetic
  runs in coefficient form `R_q` with negacyclic multiplication. At the FIPS 203 wire boundary,
  `mlkemKeyGenInternal` applies `nttPoly` (FIPS 203 Algorithm 9) to `pk.2` before `ByteEncode_12`,
  `mlkemEncapsInternal` and `mlkemEncaps` apply `invNttPoly` (Algorithm 10) after `ByteDecode_12`
  via `encapsKeyToPublicKey`, and `matrixFromSeedPrefix` applies `invNttPoly` to each `SampleNTT`
  output `Â[i, j]`. The domain conversions use the ring isomorphism `R_q ≃ T_q`
  (`ntt_negacyclicMul`).
* Consistent with `CslibFrontier.Crypto.Computational.SIS.MLKEM.SeedExpansion`,
  `MLKEMByteOracles` accepts an explicit coefficient-domain matrix-expansion map
  `expandMatrix : Seed32 → Matrix …` (modeling `NTT⁻¹(SampleNTT(ρ))`); `matrixFromSeedPrefix`
  is a total model that pads incomplete entries with zeros. Its generic correctness results
  assume a total expansion function. For a finite budget use `boundedMLKEMByteComponentKEM`,
  which checks every entry via `matrixFromSeedPrefixChecked` and propagates exhaustion as `none`.
* Real ML-KEM has nonzero decryption-failure probability `δ > 0`; accordingly, we do not claim
  unconditional zero-failure `ComponentKEM.Correct` for arbitrary noise. Instead, we prove
  unconditional `ComponentKEM.ByteWellFormed`, unconditional `DeriveKeyPairDistEq`, explicit
  wire-error rejection, implicit FO rejection, exact bounded-noise correctness
  (`mlkemDecaps_encapsInternal_of_noise_le`), and conditional `ComponentKEM.Correct` under a
  noise bound (`mlkemByteComponentKEM_correct_of_noise_le`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemByteSizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768ByteSizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024ByteSizes`: CFRG Section 3.2.1
  byte-length records for standard ML-KEM parameter sets.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.seed32ToMsgBits`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.msgBitsToSeed32`: FIPS 203 little-endian
  bijection between 32-byte messages and `Fin P.n → Bool`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMByteOracles`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.matrixFromSeedPrefix`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.fipsMLKEMByteOracles`: byte-level FIPS 203
  hash, PRF, CBD, and matrix-expansion bundle.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.matrixFromSeedPrefixChecked`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.boundedMLKEMByteComponentKEM`:
  Appendix B bounded expansion and byte operations.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.encapsKeyToPublicKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemKeyGenInternal`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDeriveKeyPair`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemEncapsInternal`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemEncaps`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDecaps`: byte-level FIPS 203
  `KeyGen_internal`, `DeriveKeyPair`, `Encaps`, and `Decaps` algorithms.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.sampleUniformBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemByteComponentKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768ComponentKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024ComponentKEM`: byte-level
  `ComponentKEM` instances for standard ML-KEM, ML-KEM-768, and ML-KEM-1024.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemByteComponentKEM_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768ComponentKEM_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024ComponentKEM_byteWellFormed`:
  unconditional `ComponentKEM.ByteWellFormed` certificates.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemByteComponentKEM_deriveKeyPairDistEq`:
  exact `DeriveKeyPairDistEq` linking `generateKeyPair` to `deriveKeyPair` on uniform 64-byte
  seeds.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDeriveKeyPair_eq_none_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemEncaps_eq_pure_none_of_length_ne`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemEncaps_eq_pure_none_of_raw_ge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDecaps_eq_none_of_dk_length_ne`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDecaps_eq_none_of_ct_length_ne`:
  explicit rejection on malformed seed, encapsulation-key (length or FIPS 203 Section 7.2
  modulus check), decapsulation-key, and ciphertext wire inputs.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDecaps_eq_rejectKey_of_reencrypt_ne`:
  implicit rejection via `J(z ‖ ct)` on valid-length ciphertexts failing FO re-encryption.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemDecaps_encapsInternal_of_noise_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemByteComponentKEM_correct_of_noise_le`:
  exact bounded-noise correctness from K-PKE bounded-noise decryption.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Sections 4–8
  (Algorithms 7 and 13–21, Equation (7.1), Table 3) and Appendix B, Table 4.
* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnes2026], Section 3.2.1 (`ML-KEM-768` and `ML-KEM-1024`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KEM.HybridCombiner Probability

/-! ### Concrete CFRG Section 3.2.1 Byte Sizes -/

/-- Exact byte sizes of a standard ML-KEM parameter set in compact 64-byte seed-key representation
([ConnollyBarnes2026], Section 3.2.1). -/
@[expose] def mlkemByteSizes (P : Params) (h : P.IsStandard) : ComponentKEM.ByteSizes :=
  ⟨64, ekByteLength P h, 64, ciphertextByteLength P h, 32⟩

/-- Exact CFRG Section 3.2.1 byte sizes for `ML-KEM-768`:
`Nseed = 64`, `Nek = 1184`, `Ndk = 64`, `Nct = 1088`, `Nss = 32`. -/
@[expose] def mlkem768ByteSizes : ComponentKEM.ByteSizes := ⟨64, 1184, 64, 1088, 32⟩

/-- Exact CFRG Section 3.2.1 byte sizes for `ML-KEM-1024`:
`Nseed = 64`, `Nek = 1568`, `Ndk = 64`, `Nct = 1568`, `Nss = 32`. -/
@[expose] def mlkem1024ByteSizes : ComponentKEM.ByteSizes := ⟨64, 1568, 64, 1568, 32⟩

/-- `mlkemByteSizes` specializes to `mlkem768ByteSizes` at `mlkem768`. -/
@[simp, scoped grind =] theorem mlkemByteSizes_mlkem768 (h : mlkem768.IsStandard) :
    mlkemByteSizes mlkem768 h = mlkem768ByteSizes := rfl

/-- `mlkemByteSizes` specializes to `mlkem1024ByteSizes` at `mlkem1024`. -/
@[simp, scoped grind =] theorem mlkemByteSizes_mlkem1024 (h : mlkem1024.IsStandard) :
    mlkemByteSizes mlkem1024 h = mlkem1024ByteSizes := rfl

/-! ### Message-Bit Bijection and FIPS 203 Byte-Oracle Bundle -/

/-- Convert a 32-byte ML-KEM message seed `m` to its `P.n = 256` little-endian message bits via
`Keccak.fixedBytesEquivBitsLE`. -/
@[expose] def seed32ToMsgBits {P : Params} (h : P.IsStandard) (m : Seed32) : Fin P.n → Bool :=
  Keccak.fixedBytesEquivBitsLE 32 m ∘ finCongr h.bounds.1

/-- Convert `P.n = 256` little-endian message bits back to a 32-byte seed `Seed32`. -/
@[expose] def msgBitsToSeed32 {P : Params} (h : P.IsStandard) (m : Fin P.n → Bool) : Seed32 :=
  (Keccak.fixedBytesEquivBitsLE 32).symm (m ∘ (finCongr h.bounds.1).symm)

/-- Converting a 32-byte message seed to bits and back recovers the seed. -/
@[simp, scoped grind =] theorem msgBitsToSeed32_seed32ToMsgBits {P : Params} (h : P.IsStandard)
    (m : Seed32) : msgBitsToSeed32 h (seed32ToMsgBits h m) = m := by
  have hcomp : seed32ToMsgBits h m ∘ (finCongr h.bounds.1).symm =
      Keccak.fixedBytesEquivBitsLE 32 m := by
    funext i
    simp only [Function.comp_apply, seed32ToMsgBits, Equiv.apply_symm_apply]
  simp only [msgBitsToSeed32, hcomp, Equiv.symm_apply_apply]

/-- Converting `P.n` message bits to a 32-byte seed and back recovers the bits. -/
@[simp, scoped grind =] theorem seed32ToMsgBits_msgBitsToSeed32 {P : Params} (h : P.IsStandard)
    (m : Fin P.n → Bool) : seed32ToMsgBits h (msgBitsToSeed32 h m) = m := by
  funext i
  simp only [seed32ToMsgBits, msgBitsToSeed32, Function.comp_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

/-- Concrete byte-level primitive suite for standard ML-KEM ([NISTFIPS203], Sections 4–6):
key-seed expansion `G(d ‖ k)`, public-key hash `H(ek)`, encapsulation key/coin derivation
`G(m ‖ h)`, implicit-rejection XOF `J(z ‖ ct)`, coefficient-domain matrix expansion
`A = NTT⁻¹(SampleNTT(ρ))`, and centered-binomial noise expansion `SamplePolyCBD(PRF(·, N))`. -/
structure MLKEMByteOracles (P : Params) (_h : P.IsStandard) where
  /-- Key-generation seed split `(ρ, σ) = G(d ‖ k)` ([NISTFIPS203], Algorithm 13). -/
  expandKeySeed : Seed32 → Seed32 × Seed32
  /-- Encapsulation-key hash `h = H(ek)` ([NISTFIPS203], Algorithm 16). -/
  hashEK : List Byte → Seed32
  /-- Encapsulation key/coin derivation `(K, r) = G(m ‖ h)` ([NISTFIPS203], Algorithms 17–18). -/
  deriveKeyCoins : Seed32 → Seed32 → Seed32 × Seed32
  /-- Implicit-rejection key derivation `J(z ‖ ct)` ([NISTFIPS203], Algorithm 18). -/
  rejectKey : Seed32 → List Byte → Seed32
  /-- Coefficient-domain public matrix expansion `A = NTT⁻¹(SampleNTT(ρ))` ([NISTFIPS203],
  Algorithms 7, 10, and 13). -/
  expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)
  /-- Key-generation noise `(s, e)` from `σ` via `SamplePolyCBD_{η₁}`. -/
  expandKeyNoise : Seed32 → SecretKey P × SecretKey P
  /-- Encryption noise `(r, e₁, e₂)` from `rSeed` via `SamplePolyCBD_{η₁, η₂}`. -/
  expandEncNoise : Seed32 → Coins P

private def split64ToSeed32Pair (bs : List Byte) (hlen : bs.length = 64) : Seed32 × Seed32 :=
  let fb : FixedBytes 64 := FixedBytes.ofListExact bs hlen
  (fun i => fb (Fin.castAdd 32 i), fun i => fb (Fin.natAdd 32 i))

private theorem split64ToSeed32Pair_toList (bs : List Byte) (hlen : bs.length = 64) :
    (split64ToSeed32Pair bs hlen).1.toList = bs.take 32 ∧
      (split64ToSeed32Pair bs hlen).2.toList = bs.drop 32 := by
  have hcat : (split64ToSeed32Pair bs hlen).1.toList ++
      (split64ToSeed32Pair bs hlen).2.toList = bs := by
    calc (split64ToSeed32Pair bs hlen).1.toList ++ (split64ToSeed32Pair bs hlen).2.toList
        = (FixedBytes.ofListExact bs hlen).toList := by
          apply List.ext_getElem
          · simp only [List.length_append, FixedBytes.length_toList]
          · intro i hi1 hi2
            simp only [split64ToSeed32Pair, FixedBytes.toList, List.getElem_append,
              List.length_ofFn, List.getElem_ofFn]
            split_ifs with hlt
            · congr 1
            · congr 1
              ext
              simp only [Fin.val_natAdd]
              omega
      _ = bs := FixedBytes.toList_ofListExact bs hlen
  exact ⟨(List.take_left' (FixedBytes.length_toList _)).symm.trans (congrArg (List.take 32) hcat),
    (List.drop_left' (FixedBytes.length_toList _)).symm.trans (congrArg (List.drop 32) hcat)⟩

private theorem standard_k_lt_256 {P : Params} (h : P.IsStandard) : 2 * P.k + 1 < 256 := by
  rcases h with rfl | rfl | rfl <;> decide

private def eta1NoiseWidth (P : Params) (h : P.IsStandard) : NoiseWidth :=
  ⟨P.η₁, by rcases h with rfl | rfl | rfl <;> decide⟩

private def eta2NoiseWidth (P : Params) (h : P.IsStandard) : NoiseWidth :=
  ⟨P.η₂, by rcases h with rfl | rfl | rfl <;> decide⟩

private def cbdPolyFromPRF (P : Params) (eta : NoiseWidth) (seed : Seed32) (counter : Byte) :
    Fin P.n → ZMod P.q :=
  let residues := cbdResidues P.n P.q eta.val (Keccak.bytesToBitsLE (prf eta seed counter))
  fun i => (residues.getD i.val 0 : ZMod P.q)

/-- Standard matrix indices fit the one-byte row and column fields of FIPS 203 Algorithm 13. -/
@[expose] def matrixIndexByte {P : Params} (h : P.IsStandard) (i : Fin P.k) : Byte :=
  ⟨i.val, by rcases h with rfl | rfl | rfl <;> exact lt_trans i.isLt (by decide)⟩

/-- Finite-prefix `SampleNTT` matrix expansion reading `bufBytes` SHAKE128 bytes per entry via
`SeedExpansion.matrixAcceptedPrefix` (zero-padding if a finite prefix yields fewer than `P.n`
accepted coefficients) and applying `invNttPoly` (FIPS 203 Algorithm 10) so the resulting matrix
`A = NTT⁻¹(Â)` lies in coefficient domain `R_q`. -/
@[expose] def matrixFromSeedPrefix (bufBytes : ℕ) (P : Params) (h : P.IsStandard) (rho : Seed32) :
    Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q) :=
  fun i j =>
    let row := matrixIndexByte h i
    let col := matrixIndexByte h j
    invNttPoly h fun coeff =>
      ((matrixAcceptedPrefix rho row col bufBytes).getD coeff.val 0 : ZMod P.q)

/-- The SHAKE128 input uses column followed by row ([NISTFIPS203], Algorithm 13). -/
theorem matrixXofInput_toList (rho : Seed32) (row col : Byte) :
    (matrixXofInput rho row col).toList = rho.toList ++ [col, row] := by
  refine (List.ofFn_fin_append rho _).trans (congrArg (rho.toList ++ ·) ?_)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add,
    Nat.one_ne_zero, ↓reduceIte]

/-- **FIPS 203 Algorithm 13, line 5 matrix index-order law**: in the NTT domain, entry `(i, j)`
of `matrixFromSeedPrefix bufBytes P h rho` equals the zero-padded `sampleNTTPrefix` parse of
`Keccak.shake128 (rho.toList ++ [col, row]) bufBytes`, absorbing the column byte `j` before the
row byte `i`. -/
theorem nttPoly_matrixFromSeedPrefix (bufBytes : ℕ) (P : Params) (h : P.IsStandard)
    (rho : Seed32) (i j : Fin P.k) (coeff : Fin P.n) :
    let row := matrixIndexByte h i
    let col := matrixIndexByte h j
    nttPoly h (matrixFromSeedPrefix bufBytes P h rho i j) coeff =
      ((sampleNTTPrefix (Keccak.shake128 (rho.toList ++ [col, row]) bufBytes)).getD
        coeff.val 0 : ZMod P.q) := by
  simp only [matrixFromSeedPrefix, nttPoly_invNttPoly, matrixAcceptedPrefix, matrixXofBytes,
    matrixXofInput_toList]

/-- Bounded matrix expansion ([NISTFIPS203], Algorithm 7 and Appendix B, Table 4).
A budget below 280 three-byte blocks, or exhaustion of any entry, returns `none` for the
whole operation. This models discarding all partial values. It makes no claim about physical
memory erasure. -/
@[expose] def matrixFromSeedPrefixChecked (bufBytes : ℕ) {P : Params} (h : P.IsStandard)
    (rho : Seed32) : Option (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) :=
  if 840 ≤ bufBytes ∧ ∀ i j : Fin P.k,
      (sampleNTTChecked (matrixXofBytes rho (matrixIndexByte h i)
        (matrixIndexByte h j) bufBytes)).isSome then
    some (matrixFromSeedPrefix bufBytes P h rho)
  else none

/-- The checked expansion agrees with the total model exactly on complete matrices whose
budget reaches the Appendix B minimum. -/
theorem matrixFromSeedPrefixChecked_eq_some_iff (bufBytes : ℕ) {P : Params} (h : P.IsStandard)
    (rho : Seed32) (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) :
    matrixFromSeedPrefixChecked bufBytes h rho = some A ↔
      840 ≤ bufBytes ∧ (∀ i j : Fin P.k, 256 ≤
        (matrixAcceptedPrefix rho (matrixIndexByte h i) (matrixIndexByte h j) bufBytes).length) ∧
        matrixFromSeedPrefix bufBytes P h rho = A := by
  simp [matrixFromSeedPrefixChecked, matrixAcceptedPrefix, and_assoc]

/-- Every successful entry has exactly the first 256 accepted NTT coefficients in stream order.
In particular no default value of the total matrix model is read. -/
theorem nttPoly_matrixFromSeedPrefixChecked {bufBytes : ℕ} {P : Params} {h : P.IsStandard}
    {rho : Seed32} {A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)}
    (hA : matrixFromSeedPrefixChecked bufBytes h rho = some A) (i j : Fin P.k) :
    List.ofFn (nttPoly h (A i j)) =
      ((matrixAcceptedPrefix rho (matrixIndexByte h i) (matrixIndexByte h j) bufBytes).take
        256).map (fun x : ℕ => (x : ZMod P.q)) := by
  obtain ⟨-, hfull, rfl⟩ := (matrixFromSeedPrefixChecked_eq_some_iff ..).mp hA
  have hlen := hfull i j
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_map, List.length_take, min_eq_left hlen, h.bounds.1]
  · intro c hc _
    rw [List.length_ofFn, h.bounds.1] at hc
    simp only [List.getElem_ofFn, matrixFromSeedPrefix, nttPoly_invNttPoly, List.getElem_map,
      List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hc.trans_le hlen),
      Option.getD_some]

/-- Canonical FIPS 203 byte-oracle instantiation wired directly to `Keccak.sha3512`,
`Keccak.sha3256`, `Keccak.shake256`, `SeedExpansion.prf`, and `Native.cbdResidues`, parameterized
by `expandMatrix`. -/
def fipsMLKEMByteOracles (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) :
    MLKEMByteOracles P h where
  expandKeySeed d :=
    let kByte : Byte := ⟨P.k, by have := standard_k_lt_256 h; omega⟩
    split64ToSeed32Pair (Keccak.sha3512 (d.toList ++ [kByte])) (Keccak.length_sha3512 _)
  hashEK ek := FixedBytes.ofListExact (Keccak.sha3256 ek) (Keccak.length_sha3256 ek)
  deriveKeyCoins m hEK :=
    split64ToSeed32Pair (Keccak.sha3512 (m.toList ++ hEK.toList)) (Keccak.length_sha3512 _)
  rejectKey z ct :=
    FixedBytes.ofListExact (Keccak.shake256 (z.toList ++ ct) 32) (Keccak.length_shake256 _ _)
  expandMatrix := expandMatrix
  expandKeyNoise σ :=
    (fun i => cbdPolyFromPRF P (eta1NoiseWidth P h) σ
        ⟨i.val, by have := standard_k_lt_256 h; omega⟩,
     fun i => cbdPolyFromPRF P (eta1NoiseWidth P h) σ
        ⟨P.k + i.val, by have := standard_k_lt_256 h; omega⟩)
  expandEncNoise rSeed :=
    (fun i => cbdPolyFromPRF P (eta1NoiseWidth P h) rSeed
        ⟨i.val, by have := standard_k_lt_256 h; omega⟩,
     fun i => cbdPolyFromPRF P (eta2NoiseWidth P h) rSeed
        ⟨P.k + i.val, by have := standard_k_lt_256 h; omega⟩,
     cbdPolyFromPRF P (eta2NoiseWidth P h) rSeed
        ⟨2 * P.k, by have := standard_k_lt_256 h; omega⟩)

/-- `fipsMLKEMByteOracles.expandKeySeed` splits `SHA3-512(d ‖ k)` into two 32-byte seeds. -/
theorem fipsMLKEMByteOracles_expandKeySeed (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (d : Seed32) :
    let (rho, sigma) := (fipsMLKEMByteOracles P h expandMatrix).expandKeySeed d
    let kByte : Byte := ⟨P.k, by rcases h with rfl | rfl | rfl <;> decide⟩
    rho.toList = (Keccak.sha3512 (d.toList ++ [kByte])).take 32 ∧
      sigma.toList = (Keccak.sha3512 (d.toList ++ [kByte])).drop 32 :=
  split64ToSeed32Pair_toList _ _

/-- `fipsMLKEMByteOracles.hashEK` computes FIPS 202 `SHA3-256` (`Keccak.sha3256`). -/
@[simp, scoped grind =] theorem fipsMLKEMByteOracles_hashEK (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (ek : List Byte) :
    (fipsMLKEMByteOracles P h expandMatrix).hashEK ek =
      FixedBytes.ofListExact (Keccak.sha3256 ek) (Keccak.length_sha3256 ek) := by
  unfold fipsMLKEMByteOracles
  rfl

/-- `fipsMLKEMByteOracles.deriveKeyCoins` splits `SHA3-512(m ‖ h)` into 32-byte key and coin
seeds. -/
theorem fipsMLKEMByteOracles_deriveKeyCoins (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (m hEK : Seed32) :
    let (kSeed, rSeed) := (fipsMLKEMByteOracles P h expandMatrix).deriveKeyCoins m hEK
    kSeed.toList = (Keccak.sha3512 (m.toList ++ hEK.toList)).take 32 ∧
      rSeed.toList = (Keccak.sha3512 (m.toList ++ hEK.toList)).drop 32 :=
  split64ToSeed32Pair_toList _ _

/-- `fipsMLKEMByteOracles.rejectKey` computes 32-byte `SHAKE256(z ‖ ct)`. -/
@[simp, scoped grind =] theorem fipsMLKEMByteOracles_rejectKey (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (z : Seed32) (ct : List Byte) :
    (fipsMLKEMByteOracles P h expandMatrix).rejectKey z ct =
      FixedBytes.ofListExact (Keccak.shake256 (z.toList ++ ct) 32)
        (Keccak.length_shake256 _ _) := by
  unfold fipsMLKEMByteOracles
  rfl

/-- `fipsMLKEMByteOracles.expandMatrix` is the supplied matrix-expansion function. -/
@[simp, scoped grind =] theorem fipsMLKEMByteOracles_expandMatrix (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) :
    (fipsMLKEMByteOracles P h expandMatrix).expandMatrix = expandMatrix := by
  unfold fipsMLKEMByteOracles
  rfl

/-- `fipsMLKEMByteOracles.expandKeyNoise` derives `(s, e)` from `σ` via `Native.cbdResidues` and
`SeedExpansion.prf` at counters `0..k-1` and `k..2k-1` ([NISTFIPS203], Algorithm 13). -/
theorem fipsMLKEMByteOracles_expandKeyNoise (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (σ : Seed32) :
    (fipsMLKEMByteOracles P h expandMatrix).expandKeyNoise σ =
      (fun i coeff =>
          ((cbdResidues P.n P.q P.η₁ (Keccak.bytesToBitsLE
            (prf ⟨P.η₁, by rcases h with rfl | rfl | rfl <;> decide⟩ σ
              ⟨i.val, by
                rcases h with rfl | rfl | rfl <;>
                  exact lt_trans i.isLt (by decide)⟩))).getD coeff.val 0 : ZMod P.q),
       fun i coeff =>
          ((cbdResidues P.n P.q P.η₁ (Keccak.bytesToBitsLE
            (prf ⟨P.η₁, by rcases h with rfl | rfl | rfl <;> decide⟩ σ
              ⟨P.k + i.val, by
                have hi := i.isLt
                rcases h with rfl | rfl | rfl <;>
                  simp only [mlkem512, mlkem768, mlkem1024] at hi ⊢ <;> omega⟩))).getD coeff.val 0 :
            ZMod P.q)) := by
  unfold fipsMLKEMByteOracles cbdPolyFromPRF eta1NoiseWidth
  rfl

/-- `fipsMLKEMByteOracles.expandEncNoise` derives `(r, e₁, e₂)` from `rSeed` via
`Native.cbdResidues` and `SeedExpansion.prf` at counters `0..k-1`, `k..2k-1`, and `2k`
([NISTFIPS203], Algorithm 14). -/
theorem fipsMLKEMByteOracles_expandEncNoise (P : Params) (h : P.IsStandard)
    (expandMatrix : Seed32 → Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (rSeed : Seed32) :
    (fipsMLKEMByteOracles P h expandMatrix).expandEncNoise rSeed =
      (fun i coeff =>
          ((cbdResidues P.n P.q P.η₁ (Keccak.bytesToBitsLE
            (prf ⟨P.η₁, by rcases h with rfl | rfl | rfl <;> decide⟩ rSeed
              ⟨i.val, by
                rcases h with rfl | rfl | rfl <;>
                  exact lt_trans i.isLt (by decide)⟩))).getD coeff.val 0 : ZMod P.q),
       fun i coeff =>
          ((cbdResidues P.n P.q P.η₂ (Keccak.bytesToBitsLE
            (prf ⟨P.η₂, by rcases h with rfl | rfl | rfl <;> decide⟩ rSeed
              ⟨P.k + i.val, by
                have hi := i.isLt
                rcases h with rfl | rfl | rfl <;>
                  simp only [mlkem512, mlkem768, mlkem1024] at hi ⊢ <;> omega⟩))).getD coeff.val 0 :
            ZMod P.q),
       fun coeff =>
          ((cbdResidues P.n P.q P.η₂ (Keccak.bytesToBitsLE
            (prf ⟨P.η₂, by rcases h with rfl | rfl | rfl <;> decide⟩ rSeed
              ⟨2 * P.k, by rcases h with rfl | rfl | rfl <;> decide⟩))).getD coeff.val 0 :
            ZMod P.q)) := by
  unfold fipsMLKEMByteOracles cbdPolyFromPRF eta1NoiseWidth eta2NoiseWidth
  rfl

/-! ### Byte-Level FIPS 203 Algorithms and `ComponentKEM` Instances -/

section Adapter

variable {P : Params} {h : P.IsStandard} (O : MLKEMByteOracles P h)

private theorem standard_neZero_q (h : P.IsStandard) : NeZero P.q :=
  ⟨by rw [h.bounds.2.1]; decide⟩

/-- Sample a uniform `n`-byte wire string as a `ProbComp (List Byte)`. -/
@[expose] noncomputable def sampleUniformBytes (n : ℕ) : ProbComp (List Byte) :=
  FixedBytes.toList <$> ProbComp.uniform (FixedBytes n)

/-- Every byte list in the support of `sampleUniformBytes n` has length `n`. -/
theorem length_of_mem_support_sampleUniformBytes {n : ℕ} {bs : List Byte}
    (hmem : bs ∈ (ProbComp.eval (sampleUniformBytes n)).support) : bs.length = n := by
  supp_cases hmem [sampleUniformBytes] with ⟨fb, -, rfl⟩
  exact FixedBytes.length_toList fb

/-- Lift a decoded FIPS 203 NTT-domain `EncapsKey` `(t̂, ρ)` to its coefficient-domain K-PKE
`PublicKey` `(O.expandMatrix ρ, NTT⁻¹(t̂))` via `invNttPoly` ([NISTFIPS203], Algorithms 10 & 14).
-/
@[expose] def encapsKeyToPublicKey (ek : EncapsKey P) : PublicKey P :=
  (O.expandMatrix ek.rho, fun i => invNttPoly h (ek.t i))

/-- `ML-KEM.KeyGen_internal(d, z)` ([NISTFIPS203], Algorithm 16): expand `d` into `(ρ, σ)`,
derive `A = expandMatrix ρ` and `(s, e) = expandKeyNoise σ`, transform `t̂ = NTT(t)` via `nttPoly`,
serialize `ek = ByteEncode_12(t̂) ‖ ρ`, and assemble the expanded `MLKEMTransform.DecapsKey`. -/
@[expose] def mlkemKeyGenInternal (seed : MLKEMSeed) :
    List Byte × MLKEMTransform.DecapsKey (PublicKey P) (SecretKey P) Seed32 Seed32 :=
  let keySeeds := O.expandKeySeed seed.d
  let A := O.expandMatrix keySeeds.1
  let keyNoise := O.expandKeyNoise keySeeds.2
  let pk := moduleLWEKeyGen A keyNoise.1 keyNoise.2
  let ekBytes := encodeEncapsKeyBytes h ⟨fun i => nttPoly h (pk.2 i), keySeeds.1⟩
  (ekBytes, ⟨keyNoise.1, pk, O.hashEK ekBytes, seed.z⟩)

/-- Exact byte length (`ekByteLength P h`) of the encapsulation key produced by
`mlkemKeyGenInternal`. -/
@[simp, scoped grind =] theorem length_mlkemKeyGenInternal_fst (seed : MLKEMSeed) :
    (mlkemKeyGenInternal O seed).1.length = ekByteLength P h := by
  simp only [mlkemKeyGenInternal, length_encodeEncapsKeyBytes]

/-- Decoding the wire encapsulation key produced by `mlkemKeyGenInternal` recovers its
NTT-domain public polynomial vector `t̂ = NTT(t)` and matrix seed `ρ`. -/
@[simp, scoped grind =] theorem decodeEncapsKeyBytes_mlkemKeyGenInternal (seed : MLKEMSeed) :
    decodeEncapsKeyBytes h (mlkemKeyGenInternal O seed).1 =
      some ⟨fun i => nttPoly h ((mlkemKeyGenInternal O seed).2.pk.2 i),
        (O.expandKeySeed seed.d).1⟩ := by
  simp only [mlkemKeyGenInternal, decodeEncapsKeyBytes_encode]

/-- The decapsulation key returned by `mlkemKeyGenInternal` stores `O.hashEK` of the wire
encapsulation key. -/
@[simp, scoped grind =] theorem pkHash_mlkemKeyGenInternal (seed : MLKEMSeed) :
    (mlkemKeyGenInternal O seed).2.pkHash = O.hashEK (mlkemKeyGenInternal O seed).1 := by
  simp only [mlkemKeyGenInternal]

/-- Lifting the decoded NTT-domain `EncapsKey` from `mlkemKeyGenInternal` via
`encapsKeyToPublicKey` (`invNttPoly` + `O.expandMatrix`) recovers the coefficient-domain K-PKE
`PublicKey` stored in the decapsulation key. -/
@[simp, scoped grind =] theorem toPublicKey_mlkemKeyGenInternal (seed : MLKEMSeed) :
    encapsKeyToPublicKey O
        ⟨fun i => nttPoly h ((mlkemKeyGenInternal O seed).2.pk.2 i),
          (O.expandKeySeed seed.d).1⟩ =
      (mlkemKeyGenInternal O seed).2.pk := by
  refine Prod.ext rfl ?_
  funext i
  exact invNttPoly_nttPoly h _

/-- `DeriveKeyPair(seed)` ([ConnollyBarnes2026], Section 3.2.1): parses a 64-byte seed `d ‖ z`,
runs `KeyGen_internal(d, z)`, and returns `(ekBytes, seed)` (with `Ndk = 64` seed-form
decapsulation key), rejecting any length other than `64`. -/
@[expose] def mlkemDeriveKeyPair (seedBytes : List Byte) : Option (List Byte × List Byte) :=
  (decodeMLKEMSeed seedBytes).map fun seed => ((mlkemKeyGenInternal O seed).1, seedBytes)

/-- `ML-KEM.Encaps_internal(ek, m)` ([NISTFIPS203], Algorithm 17 + Section 7.2 input check):
validates `ekBytes` via `decodeEncapsKeyBytes` (length + modulus `< 3329`), applies `NTT⁻¹` via
`encapsKeyToPublicKey`, derives `(K, r) = G(m ‖ H(ek))`, encrypts `m` with `K-PKE.Encrypt`, and
serializes `ct` to `ciphertextByteLength P h` bytes. -/
@[expose] def mlkemEncapsInternal (ekBytes : List Byte) (m : Seed32) :
    Option (List Byte × List Byte) :=
  (decodeEncapsKeyBytes h ekBytes).map fun ek =>
    let pk := encapsKeyToPublicKey O ek
    let derived := O.deriveKeyCoins m (O.hashEK ekBytes)
    let ct := encrypt P pk (seed32ToMsgBits h m) (O.expandEncNoise derived.2)
    (encodeCiphertextBytes h ct, derived.1.toList)

/-- `ML-KEM.Encaps(ek)` ([NISTFIPS203], Algorithm 20): validates `ekBytes` first (returning
`pure none` on invalid length or non-canonical coefficient `≥ 3329`), applies `NTT⁻¹` via
`encapsKeyToPublicKey`, then samples a uniform 32-byte message `m` and runs `mlkemEncapsInternal`.
-/
@[expose] noncomputable def mlkemEncaps (ekBytes : List Byte) :
    ProbComp (Option (List Byte × List Byte)) :=
  match decodeEncapsKeyBytes h ekBytes with
  | none => pure none
  | some ek =>
    (fun m : Seed32 =>
      let pk := encapsKeyToPublicKey O ek
      let derived := O.deriveKeyCoins m (O.hashEK ekBytes)
      let ct := encrypt P pk (seed32ToMsgBits h m) (O.expandEncNoise derived.2)
      some (encodeCiphertextBytes h ct, derived.1.toList)) <$> ProbComp.uniform Seed32

/-- The internal fixed-message operation is supported by randomized encapsulation. -/
theorem mlkemEncapsInternal_mem_support {ek ct ss : List Byte} {m : Seed32}
    (henc : mlkemEncapsInternal O ek m = some (ct, ss)) :
    some (ct, ss) ∈ (ProbComp.eval (mlkemEncaps O ek)).support := by
  simp only [mlkemEncapsInternal, Option.map_eq_some_iff] at henc
  obtain ⟨_, hdec, hpair⟩ := henc
  simp only [mlkemEncaps, hdec, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff]
  refine ⟨m, ?_, congrArg some hpair⟩
  rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private def mlkemByteG (mh : (Fin P.n → Bool) × Seed32) : List Byte × Coins P :=
  let derived := O.deriveKeyCoins (msgBitsToSeed32 h mh.1) mh.2
  (derived.1.toList, O.expandEncNoise derived.2)

private def mlkemByteJ (zc : Seed32 × Ciphertext P) : List Byte :=
  (O.rejectKey zc.1 (encodeCiphertextBytes h zc.2)).toList

/-- `ML-KEM.Decaps(dk, ct)` ([NISTFIPS203], Algorithms 18 & 21; [ConnollyBarnes2026],
Section 3.2.1): parses the 64-byte seed-form decapsulation key `dkBytes` and the exact-length
ciphertext `ctBytes` (explicitly returning `none` on malformed lengths), expands the internal
decapsulation key, and delegates directly to `MLKEMTransform.decapsWith`. -/
noncomputable def mlkemDecaps (dkBytes ctBytes : List Byte) : Option (List Byte) :=
  letI : NeZero P.q := standard_neZero_q h
  (decodeMLKEMSeed dkBytes).bind fun seed =>
    (decodeCiphertextBytes h ctBytes).map fun ct =>
      MLKEMTransform.decapsWith (toExplicitCoinPKE P) (mlkemByteG O) (mlkemByteJ O)
        (mlkemKeyGenInternal O seed).2 ct

/-- Concrete byte-level `ComponentKEM` adapter for a standard ML-KEM parameter set
([ConnollyBarnes2026], Section 3.2.1). -/
@[expose] noncomputable def mlkemByteComponentKEM :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  generateKeyPair := mlkemDeriveKeyPair O <$> sampleUniformBytes 64
  deriveKeyPair := mlkemDeriveKeyPair O
  encaps := mlkemEncaps O
  decaps := mlkemDecaps O

/-! ### Explicit Rejection, Implicit Rejection, and Well-Formedness Theorems -/

/-- `mlkemDeriveKeyPair` rejects a seed if and only if its byte length differs from `64`. -/
@[simp, scoped grind =] theorem mlkemDeriveKeyPair_eq_none_iff {seedBytes : List Byte} :
    mlkemDeriveKeyPair O seedBytes = none ↔ seedBytes.length ≠ 64 := by
  simp only [mlkemDeriveKeyPair, Option.map_eq_none_iff, decodeMLKEMSeed_eq_none_iff]

/-- `mlkemEncaps` explicitly rejects any encapsulation key whose byte length differs from
`ekByteLength P h`. -/
theorem mlkemEncaps_eq_pure_none_of_length_ne {ekBytes : List Byte}
    (hne : ekBytes.length ≠ ekByteLength P h) :
    mlkemEncaps O ekBytes = pure none := by
  simp only [mlkemEncaps, decodeEncapsKeyBytes_eq_none_of_length_ne hne]

/-- **FIPS 203 Section 7.2 rejection**: `mlkemEncaps` explicitly rejects any exact-length
encapsulation key containing a raw 12-bit coefficient `≥ 3329`. -/
theorem mlkemEncaps_eq_pure_none_of_raw_ge {ekBytes : List Byte}
    (hlen : ekBytes.length = ekByteLength P h) {i : Fin P.k} {j : Fin 256}
    (hge : 3329 ≤ rawCoefficient width12
      (ekPolySlice h (FixedBytes.ofListExact ekBytes hlen) i) j) :
    mlkemEncaps O ekBytes = pure none := by
  simp only [mlkemEncaps, decodeEncapsKeyBytes_eq_none_of_raw_ge hlen hge]

/-- `mlkemDecaps` explicitly rejects any decapsulation key whose byte length differs from `64`. -/
theorem mlkemDecaps_eq_none_of_dk_length_ne {dkBytes ctBytes : List Byte}
    (hne : dkBytes.length ≠ 64) :
    mlkemDecaps O dkBytes ctBytes = none := by
  simp only [mlkemDecaps, decodeMLKEMSeed_eq_none_iff.mpr hne, Option.bind_none]

/-- `mlkemDecaps` explicitly rejects any ciphertext whose byte length differs from
`ciphertextByteLength P h` (FIPS 203 Section 7.3 ciphertext type check). -/
theorem mlkemDecaps_eq_none_of_ct_length_ne {dkBytes ctBytes : List Byte}
    (hne : ctBytes.length ≠ ciphertextByteLength P h) :
    mlkemDecaps O dkBytes ctBytes = none := by
  simp only [mlkemDecaps, decodeCiphertextBytes_eq_none_iff.mpr hne, Option.map_none]
  cases decodeMLKEMSeed dkBytes <;> rfl

/-- **Implicit rejection** ([NISTFIPS203], Algorithm 18): for a valid 64-byte seed-form
decapsulation key and an exact-length wire ciphertext whose decrypted message fails FO
re-encryption, `mlkemDecaps` returns `some (J(z ‖ ct)).toList`. -/
theorem mlkemDecaps_eq_rejectKey_of_reencrypt_ne (seed : MLKEMSeed) (ct : Ciphertext P)
    (hbad :
      let dk := (mlkemKeyGenInternal O seed).2
      let m' := decrypt P dk.sk ct
      encrypt P dk.pk m' (O.expandEncNoise (O.deriveKeyCoins (msgBitsToSeed32 h m') dk.pkHash).2) ≠
        ct) :
    mlkemDecaps O (encodeMLKEMSeed seed) (encodeCiphertextBytes h ct) =
      some (O.rejectKey seed.z (encodeCiphertextBytes h ct)).toList := by
  have : NeZero P.q := standard_neZero_q h
  simp only [mlkemDecaps, decodeMLKEMSeed_encode, decodeCiphertextBytes_encode, Option.bind_some,
    Option.map_some, Option.some.injEq]
  have hrej : ∀ m', (toExplicitCoinPKE P).dec (mlkemKeyGenInternal O seed).2.sk ct = some m' →
      (toExplicitCoinPKE P).encDet (mlkemKeyGenInternal O seed).2.pk m'
        (mlkemByteG O (m', (mlkemKeyGenInternal O seed).2.pkHash)).2 ≠ ct := by
    intro m' hm'
    simp only [toExplicitCoinPKE, Option.some.injEq] at hm'
    subst hm'
    exact hbad
  rw [MLKEMTransform.decapsWith_of_reencrypt_ne (toExplicitCoinPKE P) (mlkemByteG O)
    (mlkemByteJ O) (mlkemKeyGenInternal O seed).2 ct hrej]
  rfl

private theorem length_decapsWith_mlkemByte (dk : MLKEMTransform.DecapsKey (PublicKey P)
    (SecretKey P) Seed32 Seed32) (ct : Ciphertext P) :
    letI : NeZero P.q := standard_neZero_q h
    (MLKEMTransform.decapsWith (toExplicitCoinPKE P) (mlkemByteG O) (mlkemByteJ O) dk ct).length =
      32 := by
  have : NeZero P.q := standard_neZero_q h
  unfold MLKEMTransform.decapsWith
  cases FujisakiOkamoto.decT (toExplicitCoinPKE P)
      (fun m => (mlkemByteG O (m, dk.pkHash)).2) dk.pk dk.sk ct with
  | none => exact FixedBytes.length_toList _
  | some m' => exact FixedBytes.length_toList _

/-- **Exact `DeriveKeyPairDistEq`** ([ConnollyBarnesGrubbs2026], PR `#130` Section 4.1):
`mlkemByteComponentKEM.generateKeyPair` has the exact same distribution as applying
`deriveKeyPair` to a uniform 64-byte seed. -/
theorem mlkemByteComponentKEM_deriveKeyPairDistEq :
    DeriveKeyPairDistEq (mlkemByteComponentKEM O) (sampleUniformBytes 64) := rfl

/-- **Unconditional `ComponentKEM.ByteWellFormed`** for `mlkemByteComponentKEM` at
`mlkemByteSizes P h`. -/
theorem mlkemByteComponentKEM_byteWellFormed :
    (mlkemByteComponentKEM O).ByteWellFormed (mlkemByteSizes P h) where
  generate_lengths keys hkeys := by
    rcases keys with ⟨ek, dk⟩
    supp_cases hkeys [mlkemByteComponentKEM] with ⟨seedBytes, hseed, hder⟩
    simp only [mlkemDeriveKeyPair, Option.map_eq_some_iff] at hder
    obtain ⟨seed, _, hEq⟩ := hder
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨by simp only [mlkemByteSizes, length_mlkemKeyGenInternal_fst],
      length_of_mem_support_sampleUniformBytes hseed⟩
  derive_lengths seedBytes keys hder := by
    rcases keys with ⟨ek, dk⟩
    simp only [mlkemByteComponentKEM, mlkemDeriveKeyPair, Option.map_eq_some_iff] at hder
    obtain ⟨seed, hdec, hEq⟩ := hder
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hlen : seedBytes.length = 64 := by
      rw [← encodeMLKEMSeed_of_decode hdec, length_encodeMLKEMSeed]
    exact ⟨hlen, by simp only [mlkemByteSizes, length_mlkemKeyGenInternal_fst], hlen⟩
  encaps_lengths ekBytes ctBytes ssBytes hmem := by
    simp only [mlkemByteComponentKEM, mlkemEncaps] at hmem
    cases hdec : decodeEncapsKeyBytes h ekBytes with
    | none =>
      rw [hdec] at hmem
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hmem
    | some ek =>
      rw [hdec] at hmem
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      obtain ⟨m, -, rfl, rfl⟩ := hmem
      exact ⟨length_of_decodeEncapsKeyBytes_eq_some hdec, length_encodeCiphertextBytes h _,
        FixedBytes.length_toList _⟩
  decaps_lengths dkBytes ctBytes ssBytes hdec := by
    simp only [mlkemByteComponentKEM, mlkemDecaps, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hdec
    obtain ⟨seed, hseed, ct, hct, rfl⟩ := hdec
    exact ⟨(encodeMLKEMSeed_of_decode hseed ▸ length_encodeMLKEMSeed seed : _),
      (encodeCiphertextBytes_of_decode hct ▸ length_encodeCiphertextBytes h ct : _),
      length_decapsWith_mlkemByte O _ ct⟩

/-! ### Bounded-Noise Correctness Bridge to `MLKEMTransform` -/

/-- **Exact correctness of wire-level `mlkemDecaps` / `mlkemEncapsInternal`** whenever K-PKE
decryption recovers the message bits `seed32ToMsgBits h m`. -/
theorem mlkemDecaps_encapsInternal_of_decrypt_eq (seed : MLKEMSeed) (m : Seed32)
    (hdec :
      let dk := (mlkemKeyGenInternal O seed).2
      let derived := O.deriveKeyCoins m (O.hashEK (mlkemKeyGenInternal O seed).1)
      decrypt P dk.sk
        (encrypt P dk.pk (seed32ToMsgBits h m) (O.expandEncNoise derived.2)) =
        seed32ToMsgBits h m) :
    let ekBytes := (mlkemKeyGenInternal O seed).1
    let derived := O.deriveKeyCoins m (O.hashEK ekBytes)
    let ct := encrypt P (mlkemKeyGenInternal O seed).2.pk (seed32ToMsgBits h m)
      (O.expandEncNoise derived.2)
    mlkemEncapsInternal O ekBytes m = some (encodeCiphertextBytes h ct, derived.1.toList) ∧
      mlkemDecaps O (encodeMLKEMSeed seed) (encodeCiphertextBytes h ct) =
        some derived.1.toList := by
  have : NeZero P.q := standard_neZero_q h
  dsimp only
  set ekBytes := (mlkemKeyGenInternal O seed).1
  set dk := (mlkemKeyGenInternal O seed).2
  set derived := O.deriveKeyCoins m (O.hashEK ekBytes)
  set ct := encrypt P dk.pk (seed32ToMsgBits h m) (O.expandEncNoise derived.2)
  have hEnc : mlkemEncapsInternal O ekBytes m =
      some (encodeCiphertextBytes h ct, derived.1.toList) := by
    simp only [mlkemEncapsInternal, ekBytes, decodeEncapsKeyBytes_mlkemKeyGenInternal,
      Option.map_some, toPublicKey_mlkemKeyGenInternal]
    rfl
  refine ⟨hEnc, ?_⟩
  simp only [mlkemDecaps, decodeMLKEMSeed_encode, decodeCiphertextBytes_encode, Option.bind_some,
    Option.map_some, Option.some.injEq]
  have hdecPKE : (toExplicitCoinPKE P).dec dk.sk ct = some (seed32ToMsgBits h m) :=
    congrArg some hdec
  have hGeq : mlkemByteG O (seed32ToMsgBits h m, dk.pkHash) =
      (derived.1.toList, O.expandEncNoise derived.2) := by
    simp only [mlkemByteG, msgBitsToSeed32_seed32ToMsgBits, dk, pkHash_mlkemKeyGenInternal,
      derived, ekBytes]
  have hctEq : (toExplicitCoinPKE P).encDet dk.pk (seed32ToMsgBits h m)
      (mlkemByteG O (seed32ToMsgBits h m, dk.pkHash)).2 = ct := by
    rw [hGeq]
    rfl
  rw [← hctEq, MLKEMTransform.decapsWith_encT (toExplicitCoinPKE P) (mlkemByteG O) (mlkemByteJ O)
    dk (seed32ToMsgBits h m) (hctEq ▸ hdecPKE), hGeq]

/-- **Exact bounded-noise correctness of wire-level `mlkemDecaps` / `mlkemEncapsInternal`**:
whenever the decryption noise of `(seed, m)` stays within `B` with `4 * B + 2 < 3329`,
encapsulating `m` under the derived encapsulation key and decapsulating the wire ciphertext
returns the exact 32-byte shared secret. -/
theorem mlkemDecaps_encapsInternal_of_noise_le (seed : MLKEMSeed) (m : Seed32)
    {B : ℕ} (hB : 4 * B + 2 < P.q)
    (hnoise :
      let (rho, sigma) := O.expandKeySeed seed.d
      let A := O.expandMatrix rho
      let (s, e) := O.expandKeyNoise sigma
      let ekBytes := (mlkemKeyGenInternal O seed).1
      let (_, coins) := O.deriveKeyCoins m (O.hashEK ekBytes)
      let (r, e1, e2) := O.expandEncNoise coins
      ∀ i, (decryptionNoise P A s e r e1 e2 (seed32ToMsgBits h m) i).valMinAbs.natAbs ≤ B) :
    let ekBytes := (mlkemKeyGenInternal O seed).1
    let derived := O.deriveKeyCoins m (O.hashEK ekBytes)
    let ct := encrypt P (mlkemKeyGenInternal O seed).2.pk (seed32ToMsgBits h m)
      (O.expandEncNoise derived.2)
    mlkemEncapsInternal O ekBytes m = some (encodeCiphertextBytes h ct, derived.1.toList) ∧
      mlkemDecaps O (encodeMLKEMSeed seed) (encodeCiphertextBytes h ct) =
        some derived.1.toList :=
  mlkemDecaps_encapsInternal_of_decrypt_eq O seed m
    (decrypt_encrypt_eq_of_noise_le P hB _ _ _ _ _ _ _ hnoise)

/-- Conditional `ComponentKEM.Correct` for `mlkemByteComponentKEM` whenever every `(seed, m)` pair
stays below the K-PKE decryption-noise bound `4 * B + 2 < P.q`. -/
theorem mlkemByteComponentKEM_correct_of_noise_le {B : ℕ} (hB : 4 * B + 2 < P.q)
    (hnoise : ∀ seed : MLKEMSeed, ∀ m : Seed32,
      let (rho, sigma) := O.expandKeySeed seed.d
      let A := O.expandMatrix rho
      let (s, e) := O.expandKeyNoise sigma
      let ekBytes := (mlkemKeyGenInternal O seed).1
      let (_, coins) := O.deriveKeyCoins m (O.hashEK ekBytes)
      let (r, e1, e2) := O.expandEncNoise coins
      ∀ i, (decryptionNoise P A s e r e1 e2 (seed32ToMsgBits h m) i).valMinAbs.natAbs ≤ B) :
    (mlkemByteComponentKEM O).Correct := by
  refine ComponentKEM.Correct.of_derive_eq (mlkemByteComponentKEM_deriveKeyPairDistEq O) ?_
  intro seedBytes keys hder ctBytes ssBytes hout
  simp only [mlkemByteComponentKEM, mlkemDeriveKeyPair, Option.map_eq_some_iff] at hder
  obtain ⟨seed, hdecSeed, rfl⟩ := hder
  have hseedBytes : seedBytes = encodeMLKEMSeed seed := (encodeMLKEMSeed_of_decode hdecSeed).symm
  simp only [mlkemByteComponentKEM, mlkemEncaps, decodeEncapsKeyBytes_mlkemKeyGenInternal,
    toPublicKey_mlkemKeyGenInternal] at hout
  supp_cases hout with ⟨m, -, rfl, rfl⟩
  have hcorr := (mlkemDecaps_encapsInternal_of_noise_le O seed m hB (hnoise seed m)).2
  rw [hseedBytes]
  exact hcorr

end Adapter

/-! ### Bounded FIPS 203 byte operations -/

section Bounded

variable (bufBytes : ℕ) {P : Params} (h : P.IsStandard)

/-- Public-key validation for the bounded path. Check the actual matrix seed in the decoded
encapsulation key, including for a key supplied independently of the local key generator. -/
@[expose] def boundedMLKEMValidEK (ekBytes : List Byte) : Bool :=
  (decodeEncapsKeyBytes h ekBytes).any fun ek =>
    (matrixFromSeedPrefixChecked bufBytes h ek.rho).isSome

/-- FIPS 203 Algorithm 17 with Appendix B exhaustion reported as `none`. -/
@[expose] def boundedMLKEMEncapsInternal (ekBytes : List Byte) (m : Seed32) :
    Option (List Byte × List Byte) :=
  if boundedMLKEMValidEK bufBytes h ekBytes then
    mlkemEncapsInternal (fipsMLKEMByteOracles P h (matrixFromSeedPrefix bufBytes P h)) ekBytes m
  else none

/-- A byte component with bounded SHAKE128 expansion ([NISTFIPS203], Appendix B). Key generation
and compact-key decapsulation check the matrix seed derived from `d`. Encapsulation checks the
matrix seed decoded from the peer's public key before sampling. Failed expansion yields only
`none`, distinct from the ordinary implicit-rejection secret for a valid-length ciphertext. -/
@[expose] noncomputable def boundedMLKEMByteComponentKEM :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  let O := fipsMLKEMByteOracles P h (matrixFromSeedPrefix bufBytes P h)
  let validSeed := fun bs => (decodeMLKEMSeed bs).any fun seed =>
    (matrixFromSeedPrefixChecked bufBytes h (O.expandKeySeed seed.d).1).isSome
  let derive := fun bs => if validSeed bs then mlkemDeriveKeyPair O bs else none
  { generateKeyPair := derive <$> sampleUniformBytes 64
    deriveKeyPair := derive
    encaps := fun ek => if boundedMLKEMValidEK bufBytes h ek then mlkemEncaps O ek else pure none
    decaps := fun dk ct => if validSeed dk then mlkemDecaps O dk ct else none }

/-- All successful bounded operations have the same wire lengths as the total model. -/
theorem boundedMLKEMByteComponentKEM_byteWellFormed :
    (boundedMLKEMByteComponentKEM bufBytes h).ByteWellFormed (mlkemByteSizes P h) := by
  have hwf := mlkemByteComponentKEM_byteWellFormed
    (fipsMLKEMByteOracles P h (matrixFromSeedPrefix bufBytes P h))
  constructor
  · intro keys hkeys
    simp only [boundedMLKEMByteComponentKEM, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
    obtain ⟨bs, _, hder⟩ := hkeys
    split at hder
    · exact (hwf.derive_lengths bs keys hder).2
    · contradiction
  · intro bs keys hder
    simp only [boundedMLKEMByteComponentKEM] at hder
    split at hder
    · exact hwf.derive_lengths bs keys hder
    · contradiction
  · intro ek ct ss hmem
    simp only [boundedMLKEMByteComponentKEM] at hmem
    split at hmem
    · exact hwf.encaps_lengths ek ct ss hmem
    · simp [ProbComp.eval_pure] at hmem
  · intro dk ct ss hdec
    simp only [boundedMLKEMByteComponentKEM] at hdec
    split at hdec
    · exact hwf.decaps_lengths dk ct ss hdec
    · contradiction

/-- The randomized bounded encapsulator supports every successful deterministic run. -/
theorem boundedMLKEMEncapsInternal_mem_support {ek ct ss : List Byte} {m : Seed32}
    (henc : boundedMLKEMEncapsInternal bufBytes h ek m = some (ct, ss)) :
    some (ct, ss) ∈
      (ProbComp.eval ((boundedMLKEMByteComponentKEM bufBytes h).encaps ek)).support := by
  unfold boundedMLKEMEncapsInternal at henc
  split at henc
  · rename_i hgood
    simp only [boundedMLKEMByteComponentKEM, hgood, ↓reduceIte]
    exact mlkemEncapsInternal_mem_support _ henc
  · contradiction

/-- A failed matrix expansion rules out both generating a key from the seed and decapsulating
with the same compact key. -/
theorem boundedMLKEM_reject_seed {seed : MLKEMSeed}
    (hfail : matrixFromSeedPrefixChecked bufBytes h
      ((fipsMLKEMByteOracles P h (matrixFromSeedPrefix bufBytes P h)).expandKeySeed seed.d).1 =
        none) (ct : List Byte) :
    let kem := boundedMLKEMByteComponentKEM bufBytes h
    kem.deriveKeyPair (encodeMLKEMSeed seed) = none ∧
      kem.decaps (encodeMLKEMSeed seed) ct = none := by
  simp [boundedMLKEMByteComponentKEM, hfail]

/-- A failed expansion of a decoded peer key rejects both encapsulation interfaces. -/
theorem boundedMLKEM_reject_encaps {bs : List Byte} {ek : EncapsKey P}
    (hdec : decodeEncapsKeyBytes h bs = some ek)
    (hfail : matrixFromSeedPrefixChecked bufBytes h ek.rho = none) (m : Seed32) :
    boundedMLKEMEncapsInternal bufBytes h bs m = none ∧
      (boundedMLKEMByteComponentKEM bufBytes h).encaps bs = pure none := by
  simp [boundedMLKEMEncapsInternal, boundedMLKEMByteComponentKEM, boundedMLKEMValidEK, hdec, hfail]

private example (rho : Seed32) :
    matrixFromSeedPrefixChecked 839 mlkem512_isStandard rho = none := by
  simp [matrixFromSeedPrefixChecked]

end Bounded

/-! ### Named `ML-KEM-768` and `ML-KEM-1024` Concrete `ComponentKEM` Specializations -/

/-- Concrete byte-level `ComponentKEM` for `ML-KEM-768` (`Nseed = 64`, `Nek = 1184`, `Ndk = 64`,
`Nct = 1088`, `Nss = 32`; [ConnollyBarnes2026], Section 3.2.1), parameterized by its
total coefficient-domain map `expandMatrix`. For bounded expansion use
`boundedMLKEMByteComponentKEM 840 mlkem768_isStandard`. -/
@[expose] noncomputable def mlkem768ComponentKEM
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  mlkemByteComponentKEM (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix)

/-- Concrete byte-level `ComponentKEM` for `ML-KEM-1024` (`Nseed = 64`, `Nek = 1568`, `Ndk = 64`,
`Nct = 1568`, `Nss = 32`; [ConnollyBarnes2026], Section 3.2.1), parameterized by its
total coefficient-domain map `expandMatrix`. For bounded expansion use
`boundedMLKEMByteComponentKEM 840 mlkem1024_isStandard`. -/
@[expose] noncomputable def mlkem1024ComponentKEM
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  mlkemByteComponentKEM (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard expandMatrix)

/-- **Unconditional `ComponentKEM.ByteWellFormed`** for `mlkem768ComponentKEM` at
`mlkem768ByteSizes = ⟨64, 1184, 64, 1088, 32⟩`. -/
theorem mlkem768ComponentKEM_byteWellFormed
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    (mlkem768ComponentKEM expandMatrix).ByteWellFormed mlkem768ByteSizes :=
  mlkemByteComponentKEM_byteWellFormed
    (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix)

/-- **Unconditional `ComponentKEM.ByteWellFormed`** for `mlkem1024ComponentKEM` at
`mlkem1024ByteSizes = ⟨64, 1568, 64, 1568, 32⟩`. -/
theorem mlkem1024ComponentKEM_byteWellFormed
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) :
    (mlkem1024ComponentKEM expandMatrix).ByteWellFormed mlkem1024ByteSizes :=
  mlkemByteComponentKEM_byteWellFormed
    (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard expandMatrix)

/-! ### Checked Concrete Boundary Witnesses -/

section BoundaryWitnesses

private def zeroMatrix768 : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
    (Fin mlkem768.n → ZMod mlkem768.q) := fun _ _ _ _ => 0

private def zeroMatrix1024 : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
    (Fin mlkem1024.n → ZMod mlkem1024.q) := fun _ _ _ _ => 0

private example :
    -- 1. Concrete CFRG Section 3.2.1 byte sizes, ByteWellFormed, and DeriveKeyPairDistEq
    (boundedMLKEMByteComponentKEM 840 mlkem768_isStandard).ByteWellFormed
      ⟨64, 1184, 64, 1088, 32⟩ ∧
    (boundedMLKEMByteComponentKEM 840 mlkem1024_isStandard).ByteWellFormed
      ⟨64, 1568, 64, 1568, 32⟩ ∧
    DeriveKeyPairDistEq (mlkem768ComponentKEM zeroMatrix768) (sampleUniformBytes 64) ∧
    DeriveKeyPairDistEq (mlkem1024ComponentKEM zeroMatrix1024) (sampleUniformBytes 64) ∧
    -- 2. Explicit rejection on wrong seed, ek, dk, and ct byte lengths
    (mlkem768ComponentKEM zeroMatrix768).deriveKeyPair (List.replicate 63 0) = none ∧
    (mlkem768ComponentKEM zeroMatrix768).encaps (List.replicate 1183 0) = pure none ∧
    (mlkem1024ComponentKEM zeroMatrix1024).encaps (List.replicate 1184 0) = pure none ∧
    (mlkem768ComponentKEM zeroMatrix768).decaps (List.replicate 63 0) (List.replicate 1088 0) =
      none ∧
    (mlkem768ComponentKEM zeroMatrix768).decaps (List.replicate 64 0) (List.replicate 1087 0) =
      none ∧
    (mlkem1024ComponentKEM zeroMatrix1024).decaps (List.replicate 64 0) (List.replicate 1088 0) =
      none :=
  ⟨boundedMLKEMByteComponentKEM_byteWellFormed 840 mlkem768_isStandard,
   boundedMLKEMByteComponentKEM_byteWellFormed 840 mlkem1024_isStandard,
   mlkemByteComponentKEM_deriveKeyPairDistEq _,
   mlkemByteComponentKEM_deriveKeyPairDistEq _,
   by
     simp only [mlkem768ComponentKEM, mlkemByteComponentKEM]
     exact (mlkemDeriveKeyPair_eq_none_iff _).mpr (by simp only [List.length_replicate]; decide),
   by
     simp only [mlkem768ComponentKEM, mlkemByteComponentKEM]
     exact mlkemEncaps_eq_pure_none_of_length_ne _ (by simp only [List.length_replicate]; decide),
   by
     simp only [mlkem1024ComponentKEM, mlkemByteComponentKEM]
     exact mlkemEncaps_eq_pure_none_of_length_ne _ (by simp only [List.length_replicate]; decide),
   by
     simp only [mlkem768ComponentKEM, mlkemByteComponentKEM]
     exact mlkemDecaps_eq_none_of_dk_length_ne _ (by simp only [List.length_replicate]; decide),
   by
     simp only [mlkem768ComponentKEM, mlkemByteComponentKEM]
     exact mlkemDecaps_eq_none_of_ct_length_ne _ (by simp only [List.length_replicate]; decide),
   by
     simp only [mlkem1024ComponentKEM, mlkemByteComponentKEM]
     exact mlkemDecaps_eq_none_of_ct_length_ne _ (by simp only [List.length_replicate]; decide)⟩

/-- Positive NTT wire-format witness and FIPS 203 Section 7.2 modulus-check rejection boundary:
1. For `t₀ = (1, 0, ..., 0)` (`A = 0`, `s = 0`, `e[0] = 1`), `mlkemKeyGenInternal` serializes
   `ByteEncode_12(NTT(t₀)) ‖ ρ`, whose decoded coefficient `(0, 2)` is `1` (matching
   `NTT(1) = (1, 0, 1, 0, ...)` rather than raw coefficient-domain `0`), and `encapsKeyToPublicKey`
   recovers the coefficient-domain K-PKE `PublicKey`.
2. An exact 1184-byte `ek` of `0xff` bytes has raw 12-bit coefficient `4095 ≥ 3329` and is
   explicitly rejected by `mlkemEncaps`. -/
private example :
    let z32 : Seed32 := fun _ => 0
    let unitPoly : Fin mlkem768.n → ZMod mlkem768.q := fun j => if j.val = 0 then 1 else 0
    let unitO : MLKEMByteOracles mlkem768 mlkem768_isStandard :=
      { expandKeySeed := fun _ => (z32, z32)
        hashEK := fun _ => z32
        deriveKeyCoins := fun _ _ => (z32, z32)
        rejectKey := fun _ _ => z32
        expandMatrix := zeroMatrix768
        expandKeyNoise := fun _ => (0, fun i => if i.val = 0 then unitPoly else 0)
        expandEncNoise := fun _ => (0, 0, 0) }
    let seed : MLKEMSeed := ⟨z32, z32⟩
    let ekBytes := (mlkemKeyGenInternal unitO seed).1
    (∃ ek, decodeEncapsKeyBytes mlkem768_isStandard ekBytes = some ek ∧
      ek.t ⟨0, by decide⟩ ⟨2, by decide⟩ = 1 ∧
      encapsKeyToPublicKey unitO ek = (mlkemKeyGenInternal unitO seed).2.pk) ∧
    (mlkem768ComponentKEM zeroMatrix768).encaps (List.replicate 1184 0xff) = pure none := by
  intro z32 unitPoly unitO seed ekBytes
  refine ⟨⟨_, decodeEncapsKeyBytes_mlkemKeyGenInternal unitO seed, ?_,
      toPublicKey_mlkemKeyGenInternal unitO seed⟩, ?_⟩
  · have hpk : (mlkemKeyGenInternal unitO seed).2.pk.2 ⟨0, by decide⟩ = unitPoly := by
      funext j
      simp only [mlkemKeyGenInternal, unitO, moduleLWEKeyGen, moduleSISMap, Pi.add_apply,
        Pi.zero_apply, negacyclicMul_zero, Finset.sum_const_zero, zero_add, ↓reduceIte]
    dsimp only
    rw [hpk]
    exact (congrFun (nttPoly_eq_ntt mlkem768_isStandard _) ⟨2, by decide⟩).trans
      ((ntt_unitPoly ⟨2, by decide⟩).trans rfl)
  · simp only [mlkem768ComponentKEM, mlkemByteComponentKEM, mlkemEncaps]
    rw [show (1184 : ℕ) = ekByteLength mlkem768 mlkem768_isStandard from rfl,
      decodeEncapsKeyBytes_replicate_allFF mlkem768_isStandard]

/-- Off-diagonal FIPS 203 matrix-orientation boundary witness:
1. The 34-byte XOF inputs `(matrixXofInput z32 0 1).toList` (`z32 ‖ 1 ‖ 0`) and
   `(matrixXofInput z32 1 0).toList` (`z32 ‖ 0 ‖ 1`) are distinct.
2. On an asymmetric `ML-KEM-768` matrix `A` (`A 0 1 = 1`, all other entries `0`),
   `mlkemKeyGenInternal` produces a strictly different wire encapsulation key under `A` than under
   `A.transpose`. -/
private example :
    let z32 : Seed32 := fun _ => 0
    let unitPoly : Fin mlkem768.n → ZMod mlkem768.q := fun j => if j.val = 0 then 1 else 0
    let asymA : Matrix (Fin mlkem768.k) (Fin mlkem768.k) (Fin mlkem768.n → ZMod mlkem768.q) :=
      fun i j => if i.val = 0 ∧ j.val = 1 then unitPoly else 0
    let mkO (A : Matrix (Fin mlkem768.k) (Fin mlkem768.k) (Fin mlkem768.n → ZMod mlkem768.q)) :
        MLKEMByteOracles mlkem768 mlkem768_isStandard :=
      { expandKeySeed := fun _ => (z32, z32)
        hashEK := fun _ => z32
        deriveKeyCoins := fun _ _ => (z32, z32)
        rejectKey := fun _ _ => z32
        expandMatrix := fun _ => A
        expandKeyNoise := fun _ => (fun i => if i.val = 1 then unitPoly else 0, 0)
        expandEncNoise := fun _ => (0, 0, 0) }
    let seed : MLKEMSeed := ⟨z32, z32⟩
    (matrixXofInput z32 0 1).toList ≠ (matrixXofInput z32 1 0).toList ∧
    (mlkemKeyGenInternal (mkO asymA) seed).1 ≠
      (mlkemKeyGenInternal (mkO asymA.transpose) seed).1 := by
  intro z32 unitPoly asymA mkO seed
  refine ⟨?_, ?_⟩
  · rw [matrixXofInput_toList, matrixXofInput_toList]
    intro hEq
    have htail := List.append_cancel_left hEq
    exact absurd (List.cons.inj htail).1 (by decide)
  · intro hEk
    have hdec := congrArg (decodeEncapsKeyBytes mlkem768_isStandard) hEk
    simp only [decodeEncapsKeyBytes_mlkemKeyGenInternal, Option.some.injEq] at hdec
    have ht := congrFun (congrFun (congrArg EncapsKey.t hdec) ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only at ht
    have hA : (mlkemKeyGenInternal (mkO asymA) seed).2.pk.2 ⟨0, by decide⟩ =
        negacyclicMul unitPoly unitPoly := by
      simp only [mlkemKeyGenInternal, mkO, moduleLWEKeyGen, moduleSISMap, add_zero]
      rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin mlkem768.k)]
      · simp only [asymA, ↓reduceIte, and_self]
      · intro x _ hx
        have hne : x.val ≠ 1 := fun h => hx (Fin.ext h)
        simp only [hne, ↓reduceIte, negacyclicMul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hAT : (mlkemKeyGenInternal (mkO asymA.transpose) seed).2.pk.2 ⟨0, by decide⟩ = 0 := by
      simp only [mlkemKeyGenInternal, mkO, moduleLWEKeyGen, moduleSISMap, add_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      change negacyclicMul (if x.val = 0 ∧ (0 : ℕ) = 1 then unitPoly else 0) _ = 0
      simp only [show (0 : ℕ) ≠ 1 by decide, and_false, ↓reduceIte, zero_negacyclicMul]
    rw [hA, hAT] at ht
    have h1 : nttPoly mlkem768_isStandard (negacyclicMul unitPoly unitPoly) ⟨0, by decide⟩ = 1 := by
      refine (congrFun (nttPoly_eq_ntt mlkem768_isStandard _) ⟨0, by decide⟩).trans ?_
      refine (congrFun (ntt_negacyclicMul unitPoly unitPoly) ⟨0, by decide⟩).trans ?_
      have hu0 : ntt unitPoly ⟨0, by decide⟩ = 1 := (ntt_unitPoly ⟨0, by decide⟩).trans rfl
      have hu1 : ntt unitPoly ⟨1, by decide⟩ = 0 := (ntt_unitPoly ⟨1, by decide⟩).trans rfl
      simp only [mulNTTs, Nat.zero_div, Nat.zero_mod, mul_zero, Nat.zero_add, ↓reduceIte,
        hu0, hu1, mul_one, zero_mul, add_zero]
      rfl
    have h0 : nttPoly mlkem768_isStandard (0 : Fin mlkem768.n → ZMod mlkem768.q) ⟨0, by decide⟩ =
        0 :=
      (congrFun (nttPoly_eq_ntt mlkem768_isStandard _) ⟨0, by decide⟩).trans
        (congrFun ntt_zero ⟨0, by decide⟩)
    rw [h1, h0] at ht
    exact absurd ht (by decide)

end BoundaryWitnesses

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
