/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.SLHDSA.MessageCalls
import CslibFrontier.Crypto.Primitives.SLHDSA.HashCalls
import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature
meta import CslibFrontier.Crypto.Primitives.SLHDSA.HashCalls
meta import CslibFrontier.Crypto.Primitives.SLHDSA.MessageCalls
meta import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature

/-!
# SLH-DSA message-call, WOTS+, and XMSS concrete clients

These clients exercise the exact FIPS 205 `PRF_msg`, `H_msg`, `PRF`, `F`, `H`, and `T_l` byte
packages for every distinct dispatch and all six digest lengths, together with concrete
`SLH-DSA-128f` (`n = 16`, `h' = 3`, `len = 35`) evaluations of multi-step `WOTS.chain`,
`WOTS.wotsPkFromSig`, `XMSS.treeRoot`, `XMSS.xmssPkFromSig`, and 1-bit tamper counterexamples
under both `.shake` and `.sha2`. Expected outputs were independently computed from FIPS 205
Sections 5, 6, and 11.1--11.2.2 with Python's standard-library SHAKE256, SHA-256, SHA-512, and
HMAC functions plus a direct MGF1 loop. They are concrete packaging and algorithm fixtures, not
official NIST ACVP validation vectors or security evidence.
-/

set_option linter.privateModule false

section

namespace SLHDSAMessageCallTests

open Cslib.Crypto Cslib.Crypto.SLHDSA

set_option linter.hashCommand false

private def sequence (start n : ℕ) : FixedBytes n := fun i =>
  ⟨(start + i.val) % 256, Nat.mod_lt _ (by decide)⟩

private def secretPRF (p : SecurityBytes) : NBytes p := sequence 0x10 p.count
private def publicSeed (p : SecurityBytes) : NBytes p := sequence 0x20 p.count
private def optionalRandomness (p : SecurityBytes) : NBytes p := sequence 0x40 p.count
private def randomizer (p : SecurityBytes) : NBytes p := sequence 0x70 p.count
private def publicRoot (p : SecurityBytes) : NBytes p := sequence 0xa0 p.count

private def message : List Byte := [0x00, 0x01, 0x02, 0xfe]

/-! ### Exact packages and parameter lengths -/

#guard prfMessageText (optionalRandomness .bytes16) message ==
  (optionalRandomness .bytes16).toList ++ message
#guard shakePRFMessageInput (secretPRF .bytes24) (optionalRandomness .bytes24) message ==
  (secretPRF .bytes24).toList ++ (optionalRandomness .bytes24).toList ++ message
#guard hMessageDigestInput (randomizer .bytes32) (publicSeed .bytes32)
    (publicRoot .bytes32) message ==
  (randomizer .bytes32).toList ++ (publicSeed .bytes32).toList ++
    (publicRoot .bytes32).toList ++ message

-- Algorithm 19's deterministic variant is the ordinary call with `opt_rand = PK.seed`.
#guard shakePRFMessageInput (secretPRF .bytes16) (publicSeed .bytes16) message ==
  (secretPRF .bytes16).toList ++ (publicSeed .bytes16).toList ++ message

#guard ParameterShape.digestBytes .bytes16 .small == 30
#guard ParameterShape.digestBytes .bytes16 .fast == 34
#guard ParameterShape.digestBytes .bytes24 .small == 39
#guard ParameterShape.digestBytes .bytes24 .fast == 42
#guard ParameterShape.digestBytes .bytes32 .small == 47
#guard ParameterShape.digestBytes .bytes32 .fast == 49

/-! ### Independent `PRF_msg` oracles -/

private def shakePRF16 : List Byte :=
  [0xac, 0x33, 0x81, 0x74, 0xfb, 0x27, 0x5d, 0x17,
    0xa4, 0xa8, 0x1a, 0x94, 0x0f, 0x6a, 0x84, 0x13]

private def shakePRF24 : List Byte :=
  [0xff, 0x60, 0x01, 0xa3, 0xa3, 0x58, 0xee, 0x62,
    0x00, 0x85, 0x62, 0xe1, 0x0c, 0xa4, 0x3c, 0x97,
    0xab, 0xc1, 0xa3, 0x95, 0xb2, 0xa0, 0x97, 0x72]

private def shakePRF32 : List Byte :=
  [0x29, 0x8d, 0x7a, 0x07, 0x08, 0xc7, 0xc8, 0x79,
    0xa2, 0x6b, 0x89, 0x99, 0x3a, 0x74, 0x7a, 0x78,
    0x9e, 0x48, 0xc4, 0x45, 0x98, 0x73, 0xb9, 0x69,
    0x17, 0x6b, 0x35, 0xe4, 0x31, 0x88, 0xb5, 0x2c]

private def sha2PRF16 : List Byte :=
  [0x10, 0xfa, 0x1a, 0x87, 0x42, 0x10, 0xc1, 0x4f,
    0xba, 0xe7, 0x3d, 0xd6, 0x61, 0x60, 0x0e, 0x05]

private def sha2PRF24 : List Byte :=
  [0xe3, 0x1d, 0xdd, 0x28, 0x80, 0x4d, 0x1b, 0x37,
    0x34, 0x57, 0xa1, 0x38, 0xb3, 0x86, 0x3e, 0x09,
    0xb0, 0xee, 0xa5, 0xef, 0xc4, 0x76, 0xdd, 0xf7]

private def sha2PRF32 : List Byte :=
  [0xe9, 0xcb, 0x94, 0x42, 0x69, 0x16, 0x9c, 0x83,
    0x9b, 0xf0, 0xe3, 0x2c, 0x25, 0x7b, 0x74, 0xf1,
    0x3d, 0xf8, 0xc0, 0xbc, 0xef, 0x0f, 0xd4, 0x68,
    0x55, 0x65, 0xd4, 0xee, 0x61, 0xc3, 0x56, 0xd2]

#guard (prfMessage .shake (secretPRF .bytes16) (optionalRandomness .bytes16) message).toList ==
  shakePRF16
#guard (prfMessage .shake (secretPRF .bytes24) (optionalRandomness .bytes24) message).toList ==
  shakePRF24
#guard (prfMessage .shake (secretPRF .bytes32) (optionalRandomness .bytes32) message).toList ==
  shakePRF32
#guard (prfMessage .sha2 (secretPRF .bytes16) (optionalRandomness .bytes16) message).toList ==
  sha2PRF16
#guard (prfMessage .sha2 (secretPRF .bytes24) (optionalRandomness .bytes24) message).toList ==
  sha2PRF24
#guard (prfMessage .sha2 (secretPRF .bytes32) (optionalRandomness .bytes32) message).toList ==
  sha2PRF32

private def shakePRFEmpty16 : List Byte :=
  [0x4c, 0xae, 0x59, 0x68, 0x24, 0xbc, 0x11, 0x07,
    0xa2, 0x28, 0xc8, 0xf5, 0x9a, 0xcc, 0x3f, 0xe6]

#guard (prfMessage .shake (secretPRF .bytes16) (optionalRandomness .bytes16) []).toList ==
  shakePRFEmpty16

private def shakeDeterministicPRF16 : List Byte :=
  [0x8c, 0xc3, 0x18, 0xb1, 0x38, 0xe8, 0xe9, 0xc3,
    0xf6, 0x65, 0x99, 0x64, 0x9b, 0xaf, 0xcb, 0x14]

private def sha2DeterministicPRF16 : List Byte :=
  [0x5e, 0xfd, 0xbc, 0x8f, 0x19, 0x2a, 0x04, 0x09,
    0xd8, 0xb8, 0x34, 0x08, 0x9e, 0xa9, 0xa8, 0x93]

#guard (prfMessage .shake (secretPRF .bytes16) (publicSeed .bytes16) message).toList ==
  shakeDeterministicPRF16
#guard (prfMessage .sha2 (secretPRF .bytes16) (publicSeed .bytes16) message).toList ==
  sha2DeterministicPRF16

/-! ### Independent `H_msg` oracles -/

private def shakeH16Fast : List Byte :=
  [0x34, 0x13, 0x67, 0x96, 0xa4, 0x49, 0x25, 0x2b,
    0xaa, 0x4f, 0x99, 0xf2, 0x9b, 0xf1, 0x4a, 0x87,
    0xed, 0x1c, 0x30, 0xbb, 0xb1, 0xff, 0xe6, 0xfd,
    0x66, 0xa6, 0x5e, 0xbf, 0x13, 0x0f, 0x47, 0x21,
    0x5b, 0xff]

private def sha2H16Fast : List Byte :=
  [0x72, 0x63, 0x74, 0xef, 0xb3, 0x8b, 0x8d, 0x8b,
    0x69, 0x3d, 0x74, 0x26, 0x1d, 0x8d, 0xa3, 0x7b,
    0x58, 0x5a, 0x3a, 0x83, 0xc0, 0xdd, 0xb8, 0x19,
    0x99, 0x51, 0xbc, 0x9f, 0xb6, 0xdf, 0x80, 0x85,
    0xd3, 0x3a]

private def shakeH24Fast : List Byte :=
  [0x7f, 0x1f, 0xea, 0x1a, 0xe4, 0x80, 0xb9, 0x48,
    0x57, 0x8e, 0xe9, 0x88, 0x6f, 0xed, 0xf3, 0xaa,
    0x0b, 0x67, 0x1e, 0x27, 0xcd, 0xbb, 0x52, 0xab,
    0xbf, 0xb7, 0x9c, 0x4f, 0xa2, 0x4c, 0x36, 0xc6,
    0x2e, 0x83, 0xd9, 0xe6, 0x81, 0xd5, 0xeb, 0x4f,
    0x1d, 0x38]

private def sha2H24Fast : List Byte :=
  [0x47, 0x4a, 0x0c, 0x19, 0x16, 0xea, 0x19, 0xa4,
    0xfa, 0xc8, 0xda, 0x77, 0x02, 0xc7, 0x3a, 0x56,
    0x50, 0xff, 0x0e, 0x04, 0x2b, 0xf2, 0x72, 0x5e,
    0x57, 0xd6, 0x61, 0x4b, 0x00, 0x30, 0x90, 0xb8,
    0xde, 0x7c, 0x7a, 0xa4, 0x53, 0xb2, 0xcd, 0x9b,
    0x13, 0xf0]

private def shakeH32Fast : List Byte :=
  [0x8d, 0x4e, 0xf7, 0x8b, 0xa6, 0x7b, 0xd1, 0x67,
    0xb2, 0xf3, 0x67, 0x94, 0xc2, 0xc0, 0x23, 0x9c,
    0x0a, 0x86, 0x6d, 0x8a, 0xfe, 0x52, 0xa3, 0x01,
    0x11, 0x03, 0x78, 0xd9, 0xc4, 0xd0, 0x9e, 0x04,
    0x07, 0xf6, 0xa9, 0x34, 0xdb, 0xc7, 0x11, 0x73,
    0x2a, 0x3b, 0x44, 0xfd, 0xe9, 0xb7, 0x61, 0x84,
    0x6b]

private def sha2H32Fast : List Byte :=
  [0xef, 0x9b, 0x92, 0xde, 0xac, 0xc4, 0xdb, 0xb4,
    0x47, 0xbf, 0xaa, 0x0e, 0x39, 0x3e, 0x44, 0x50,
    0xa7, 0x61, 0x03, 0xb0, 0xcf, 0x6e, 0x94, 0x7f,
    0xd0, 0xcf, 0x49, 0x24, 0x1a, 0x2c, 0xc9, 0xc5,
    0xab, 0x71, 0x61, 0x0e, 0xef, 0xa3, 0xa5, 0x66,
    0x6f, 0x9c, 0x8c, 0xac, 0xa6, 0x7c, 0xc1, 0x86,
    0x08]

#guard (hMessage .shake .small (randomizer .bytes16) (publicSeed .bytes16)
  (publicRoot .bytes16) message).toList == shakeH16Fast.take 30
#guard (hMessage .shake .fast (randomizer .bytes16) (publicSeed .bytes16)
  (publicRoot .bytes16) message).toList == shakeH16Fast
#guard (hMessage .sha2 .small (randomizer .bytes16) (publicSeed .bytes16)
  (publicRoot .bytes16) message).toList == sha2H16Fast.take 30
#guard (hMessage .sha2 .fast (randomizer .bytes16) (publicSeed .bytes16)
  (publicRoot .bytes16) message).toList == sha2H16Fast

#guard (hMessage .shake .small (randomizer .bytes24) (publicSeed .bytes24)
  (publicRoot .bytes24) message).toList == shakeH24Fast.take 39
#guard (hMessage .shake .fast (randomizer .bytes24) (publicSeed .bytes24)
  (publicRoot .bytes24) message).toList == shakeH24Fast
#guard (hMessage .sha2 .small (randomizer .bytes24) (publicSeed .bytes24)
  (publicRoot .bytes24) message).toList == sha2H24Fast.take 39
#guard (hMessage .sha2 .fast (randomizer .bytes24) (publicSeed .bytes24)
  (publicRoot .bytes24) message).toList == sha2H24Fast

#guard (hMessage .shake .small (randomizer .bytes32) (publicSeed .bytes32)
  (publicRoot .bytes32) message).toList == shakeH32Fast.take 47
#guard (hMessage .shake .fast (randomizer .bytes32) (publicSeed .bytes32)
  (publicRoot .bytes32) message).toList == shakeH32Fast
#guard (hMessage .sha2 .small (randomizer .bytes32) (publicSeed .bytes32)
  (publicRoot .bytes32) message).toList == sha2H32Fast.take 47
#guard (hMessage .sha2 .fast (randomizer .bytes32) (publicSeed .bytes32)
  (publicRoot .bytes32) message).toList == sha2H32Fast

private def sha2H16SmallEmpty : List Byte :=
  [0xbe, 0xc9, 0xd0, 0x3c, 0x57, 0xdb, 0xc9, 0xbc,
    0x15, 0x54, 0xa7, 0xb6, 0x82, 0x16, 0x17, 0x51,
    0x32, 0xca, 0xdd, 0xd4, 0x03, 0xa6, 0x28, 0x9a,
    0x34, 0xe3, 0xf8, 0x73, 0xf2, 0x7a]

#guard (hMessage .sha2 .small (randomizer .bytes16) (publicSeed .bytes16)
  (publicRoot .bytes16) []).toList == sha2H16SmallEmpty

end SLHDSAMessageCallTests

namespace SLHDSAHashCallTests

open Cslib.Crypto Cslib.Crypto.SLHDSA

set_option linter.hashCommand false

private def sequence (start n : ℕ) : FixedBytes n := fun i =>
  ⟨(start + i.val) % 256, Nat.mod_lt _ (by decide)⟩

private def publicSeed (p : SecurityBytes) : NBytes p := sequence 0x20 p.count
private def secretSeed (p : SecurityBytes) : NBytes p := sequence 0x60 p.count
private def message1 (p : SecurityBytes) : NBytes p := sequence 0xc0 p.count

private def message2 (p : SecurityBytes) : TwoNBytes p :=
  FixedBytes.pairBlocks (sequence 0xc0 p.count) (sequence (0xc0 + p.count) p.count)

private def message3Blocks (p : SecurityBytes) : Fin 3 → NBytes p := fun block offset =>
  ⟨(0xd0 + p.count * block.val + offset.val) % 256, Nat.mod_lt _ (by decide)⟩

private def message3 (p : SecurityBytes) : LBlocksBytes p 3 :=
  Cslib.BitString.blocksEquiv.symm (message3Blocks p)

private def prfAddress : Address :=
  Address.wotsPRF 0x00000003 0x0102030405060708 0x11223344 0x55667788

private def fAddress : Address :=
  Address.wotsHash 0x00000003 0x0102030405060708 0x11223344 0x55667788 0x99aabbcc

private def hAddress : Address :=
  Address.tree 0x00000003 0x0102030405060708 0x55667788 0x99aabbcc

private def tAddress : Address :=
  Address.wotsPK 0x00000003 0x0102030405060708 0x11223344

/-! ### Exact input packages -/

private def fAddressBytes : List Byte :=
  [0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
    0x00, 0x00, 0x00, 0x00, 0x11, 0x22, 0x33, 0x44,
    0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc]

private def fCompressedAddressBytes : List Byte :=
  [0x03, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x00, 0x11,
    0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc]

#guard shakeInput (publicSeed .bytes16) fAddress (message1 .bytes16) ==
  (publicSeed .bytes16).toList ++ fAddressBytes ++ (message1 .bytes16).toList

#guard sha256Input (publicSeed .bytes24) fAddress (message1 .bytes24) ==
  (publicSeed .bytes24).toList ++ List.replicate 40 0 ++ fCompressedAddressBytes ++
    (message1 .bytes24).toList

/-! ### Independent call oracles -/

private def shakeF16 : List Byte :=
  [0xce, 0x6e, 0x66, 0xd1, 0x9d, 0x54, 0x0a, 0x17,
    0xc0, 0xe9, 0x75, 0x5d, 0x58, 0x5b, 0x2b, 0x88]

private def shakePRF16 : List Byte :=
  [0x58, 0xed, 0xb1, 0x3c, 0xe3, 0x5b, 0xd7, 0x93,
    0x6d, 0x28, 0x54, 0x94, 0x9c, 0x30, 0xd5, 0x3d]

private def shakeH16 : List Byte :=
  [0x74, 0x6d, 0x13, 0x30, 0x15, 0xae, 0xc7, 0xce,
    0x3a, 0x59, 0xdc, 0xae, 0x2a, 0x16, 0xfd, 0xa9]

private def shakeT16 : List Byte :=
  [0x27, 0x49, 0x6e, 0x1b, 0x8c, 0xcf, 0xb6, 0x3d,
    0x2d, 0x6f, 0x9f, 0x64, 0xdc, 0x11, 0x40, 0xfd]

private def sha2PRF16 : List Byte :=
  [0x14, 0xb0, 0x7c, 0xfe, 0xf2, 0x53, 0x86, 0x82,
    0x94, 0x66, 0x5c, 0x71, 0xf3, 0xf1, 0x6f, 0x55]

private def sha2F24 : List Byte :=
  [0x16, 0xae, 0xda, 0x01, 0x93, 0x6f, 0x0f, 0xa6,
    0x80, 0x95, 0xaf, 0x04, 0x58, 0x6a, 0x17, 0x85,
    0xbe, 0x5b, 0x60, 0x74, 0x69, 0xde, 0x99, 0xb4]

private def sha2F32 : List Byte :=
  [0x9c, 0xc1, 0xc3, 0xda, 0xb7, 0x37, 0xa6, 0xe6,
    0x19, 0x3d, 0x36, 0x27, 0x4e, 0xaf, 0x1f, 0x4b,
    0x86, 0x67, 0xcf, 0xa9, 0x94, 0x1c, 0xf8, 0xe9,
    0xa1, 0x45, 0x0c, 0xfd, 0x49, 0xb4, 0xa3, 0xcd]

private def sha2H16 : List Byte :=
  [0x6a, 0xce, 0x77, 0x51, 0xac, 0xbc, 0x93, 0xe0,
    0x4e, 0x58, 0xd2, 0x1f, 0x98, 0x8d, 0x4c, 0x1c]

private def sha2H24 : List Byte :=
  [0xe9, 0x9e, 0xd9, 0xf0, 0x1c, 0x98, 0x95, 0xd8,
    0xcc, 0x61, 0xec, 0x3d, 0xeb, 0xc1, 0x31, 0x3d,
    0xe4, 0xc1, 0x48, 0xf6, 0xd2, 0x66, 0xa3, 0xe8]

private def sha2H32 : List Byte :=
  [0x3f, 0x46, 0x9b, 0xc7, 0x7b, 0xe2, 0x71, 0xef,
    0xf6, 0x4f, 0x44, 0x30, 0x71, 0x8e, 0xc3, 0x6f,
    0x52, 0x3f, 0x26, 0xdc, 0x08, 0x42, 0x53, 0x24,
    0x2c, 0x62, 0x1a, 0x78, 0x42, 0xea, 0xb4, 0x5e]

private def sha2T24 : List Byte :=
  [0x68, 0x63, 0x28, 0x02, 0x94, 0x18, 0x16, 0x6f,
    0xf3, 0x34, 0x86, 0xb6, 0x5c, 0xc0, 0x54, 0x75,
    0x66, 0x0c, 0x6c, 0xf0, 0xa2, 0x76, 0x8e, 0x1d]

private def sha2T16 : List Byte :=
  [0x8c, 0xde, 0x50, 0x04, 0x55, 0x1a, 0xba, 0x45,
    0x62, 0xb8, 0x7c, 0xbc, 0x60, 0xac, 0x1b, 0xd6]

private def sha2T32 : List Byte :=
  [0xc5, 0x73, 0xb4, 0x23, 0x8a, 0x89, 0x24, 0x91,
    0xe6, 0xd9, 0xe0, 0xbb, 0x23, 0x9b, 0xad, 0x87,
    0xda, 0xd3, 0xbd, 0x00, 0x72, 0x42, 0x66, 0xf0,
    0x40, 0xda, 0xa3, 0x82, 0x0e, 0x8e, 0xc6, 0xc3]

#guard (f .shake (publicSeed .bytes16) fAddress (message1 .bytes16)).toList == shakeF16
#guard (prf .shake (publicSeed .bytes16) (secretSeed .bytes16) prfAddress).toList == shakePRF16
#guard (h .shake (publicSeed .bytes16) hAddress (message2 .bytes16)).toList == shakeH16
#guard (tL .shake 3 (publicSeed .bytes16) tAddress (message3 .bytes16)).toList == shakeT16
#guard (prf .sha2 (publicSeed .bytes16) (secretSeed .bytes16) prfAddress).toList == sha2PRF16
#guard (f .sha2 (publicSeed .bytes24) fAddress (message1 .bytes24)).toList == sha2F24
#guard (f .sha2 (publicSeed .bytes32) fAddress (message1 .bytes32)).toList == sha2F32
#guard (h .sha2 (publicSeed .bytes16) hAddress (message2 .bytes16)).toList == sha2H16
#guard (h .sha2 (publicSeed .bytes24) hAddress (message2 .bytes24)).toList == sha2H24
#guard (h .sha2 (publicSeed .bytes32) hAddress (message2 .bytes32)).toList == sha2H32

#guard (tL .sha2 3 (publicSeed .bytes16) tAddress (message3 .bytes16)).toList == sha2T16
#guard (tL .sha2 3 (publicSeed .bytes24) tAddress (message3 .bytes24)).toList == sha2T24
#guard (tL .sha2 3 (publicSeed .bytes32) tAddress (message3 .bytes32)).toList == sha2T32

end SLHDSAHashCallTests

namespace SLHDSAWOTSXMSSTests

open Cslib.Crypto Cslib.Crypto.SLHDSA

set_option linter.hashCommand false

private def sequence (start n : ℕ) : FixedBytes n := fun i =>
  ⟨(start + i.val) % 256, Nat.mod_lt _ (by decide)⟩

private def flipFirstBit {n : ℕ} (x : FixedBytes n) : FixedBytes n := fun i =>
  if i.val = 0 then ⟨(x i).val ^^^ 1, Nat.xor_lt_two_pow (x i).isLt (by decide)⟩ else x i

private def pkSeed16 : NBytes .bytes16 := sequence 0x20 16

/-! ### Concrete 5-step `WOTS.chain` witnesses (`SLH-DSA-128f`, `.shake` and `.sha2`) -/

private def chainAdrs : Address :=
  Address.wotsHash 3 0x0102030405060708 5 7 0

private def chainStart : NBytes .bytes16 := sequence 0x90 16

private def expectedChain5Shake : List Byte :=
  [0x75, 0xaf, 0xf6, 0x53, 0xaa, 0x15, 0x4d, 0xe1,
    0x9d, 0xed, 0x22, 0x0d, 0x53, 0x02, 0xb2, 0xe7]

private def expectedChain5Sha2 : List Byte :=
  [0x31, 0xd1, 0x5a, 0xfd, 0x13, 0xbc, 0x2c, 0xd0,
    0xd6, 0xf1, 0x64, 0x68, 0x9d, 0xfe, 0x95, 0xee]

#guard (WOTS.chain .shake chainStart 2 5 pkSeed16 chainAdrs (by decide)).toList ==
  expectedChain5Shake
#guard (WOTS.chain .sha2 chainStart 2 5 pkSeed16 chainAdrs (by decide)).toList ==
  expectedChain5Sha2

-- Flipping 1 bit in the chain input changes the 5-step output under both hash families.
#guard (WOTS.chain .shake (flipFirstBit chainStart) 2 5 pkSeed16 chainAdrs (by decide)).toList !=
  expectedChain5Shake
#guard (WOTS.chain .sha2 (flipFirstBit chainStart) 2 5 pkSeed16 chainAdrs (by decide)).toList !=
  expectedChain5Sha2

/-! ### Concrete `WOTS.wotsPkFromSig` and `XMSS.xmssPkFromSig` witnesses (`h' = 3`) -/

/-- `M = [0xff, ..., 0xff, 0xfe]` has message digits `[15, ..., 15, 14]` and checksum `1`
(checksum digits `[0, 0, 1]`), exercising `45` `F` calls and `1` `T_35` call. -/
private def wotsMsg : WOTS.Message .bytes16 := fun i =>
  if i.val = 15 then 0xfe else 0xff

private def wotsMsgTampered : WOTS.Message .bytes16 := fun i =>
  if i.val = 15 then 0xff else wotsMsg i

private def wotsSig : WOTS.Signature .bytes16 := fun i =>
  sequence ((0x30 + 7 * i.val) % 256) 16

private def wotsSigTampered : WOTS.Signature .bytes16 := fun i =>
  if i.val = 0 then flipFirstBit (wotsSig i) else wotsSig i

private def xmssAdrs : Address :=
  Address.wotsHash 3 0x0102030405060708 0 0 0

private def leafIdx5 : XMSS.LeafIndex .bytes16 .fast := ⟨5, by decide⟩

private def expectedWotsPkShake : List Byte :=
  [0x80, 0x88, 0xdf, 0x08, 0x5a, 0xa3, 0x37, 0x93,
    0x82, 0x8e, 0xe9, 0xc5, 0xfc, 0xda, 0x38, 0x91]

private def expectedWotsPkSha2 : List Byte :=
  [0x7c, 0x9c, 0xbd, 0x44, 0x50, 0xe7, 0x68, 0xaf,
    0x30, 0xe7, 0x7c, 0x72, 0x49, 0xde, 0xc9, 0x83]

private def expectedXmssRootShake : List Byte :=
  [0xd1, 0xc7, 0x83, 0xe3, 0x73, 0x5c, 0x35, 0x82,
    0xc9, 0x56, 0x8e, 0x46, 0x1d, 0x89, 0xf1, 0x2e]

private def expectedXmssRootSha2 : List Byte :=
  [0x55, 0x0b, 0x6b, 0xa7, 0x41, 0x70, 0xf2, 0x7a,
    0x6d, 0xd1, 0x07, 0x94, 0x79, 0x53, 0x37, 0x22]

private def xmssLeaves (wotsPk : NBytes .bytes16) :
    XMSS.LeafIndex .bytes16 .fast → NBytes .bytes16 :=
  fun l => if l = leafIdx5 then wotsPk else sequence ((0x50 + 0x10 * l.val) % 256) 16

private def xmssSig (family : HashFamily)
    (leaves : XMSS.LeafIndex .bytes16 .fast → NBytes .bytes16) :
    XMSS.Signature .bytes16 .fast :=
  { wots := wotsSig
    authentication := XMSS.siblingPath family leaves pkSeed16 xmssAdrs leafIdx5 }

private def xmssSigTamperedWots (sig : XMSS.Signature .bytes16 .fast) :
    XMSS.Signature .bytes16 .fast :=
  { sig with wots := wotsSigTampered }

private def xmssSigTamperedAuth (sig : XMSS.Signature .bytes16 .fast) :
    XMSS.Signature .bytes16 .fast :=
  { sig with
    authentication := fun j =>
      if j.val = 0 then flipFirstBit (sig.authentication j) else sig.authentication j }

-- Passing concrete `WOTS.wotsPkFromSig`, `XMSS.treeRoot`, and `XMSS.xmssPkFromSig` at
-- leaf `5 = 0b101` (`h' = 3`) plus 1-bit tamper counterexamples on `sig.wots 0`,
-- `sig.authentication 0`, and `M` (`.shake`).
#guard
  let wotsPk := WOTS.wotsPkFromSig .shake wotsSig wotsMsg pkSeed16
    (Address.wotsHash 3 0x0102030405060708 5 0 0)
  let leaves := xmssLeaves wotsPk
  let sig := xmssSig .shake leaves
  wotsPk.toList == expectedWotsPkShake &&
  (XMSS.treeRoot .shake leaves pkSeed16 xmssAdrs).toList == expectedXmssRootShake &&
  (XMSS.xmssPkFromSig .shake leafIdx5 sig wotsMsg pkSeed16 xmssAdrs).toList ==
    expectedXmssRootShake &&
  (XMSS.xmssPkFromSig .shake leafIdx5 (xmssSigTamperedWots sig) wotsMsg pkSeed16 xmssAdrs).toList !=
    expectedXmssRootShake &&
  (XMSS.authenticationNode .shake leafIdx5 (xmssSigTamperedAuth sig).authentication pkSeed16
    xmssAdrs wotsPk 3 (by decide)).toList != expectedXmssRootShake &&
  (XMSS.xmssPkFromSig .shake leafIdx5 sig wotsMsgTampered pkSeed16 xmssAdrs).toList !=
    expectedXmssRootShake

-- Passing concrete `WOTS.wotsPkFromSig`, `XMSS.treeRoot`, and `XMSS.xmssPkFromSig` at
-- leaf `5 = 0b101` (`h' = 3`) plus 1-bit tamper counterexamples on `sig.wots 0`,
-- `sig.authentication 0`, and `M` (`.sha2`).
#guard
  let wotsPk := WOTS.wotsPkFromSig .sha2 wotsSig wotsMsg pkSeed16
    (Address.wotsHash 3 0x0102030405060708 5 0 0)
  let leaves := xmssLeaves wotsPk
  let sig := xmssSig .sha2 leaves
  wotsPk.toList == expectedWotsPkSha2 &&
  (XMSS.treeRoot .sha2 leaves pkSeed16 xmssAdrs).toList == expectedXmssRootSha2 &&
  (XMSS.xmssPkFromSig .sha2 leafIdx5 sig wotsMsg pkSeed16 xmssAdrs).toList ==
    expectedXmssRootSha2 &&
  (XMSS.xmssPkFromSig .sha2 leafIdx5 (xmssSigTamperedWots sig) wotsMsg pkSeed16 xmssAdrs).toList !=
    expectedXmssRootSha2 &&
  (XMSS.xmssPkFromSig .sha2 leafIdx5 (xmssSigTamperedAuth sig) wotsMsg pkSeed16 xmssAdrs).toList !=
    expectedXmssRootSha2 &&
  (XMSS.xmssPkFromSig .sha2 leafIdx5 sig wotsMsgTampered pkSeed16 xmssAdrs).toList !=
    expectedXmssRootSha2

end SLHDSAWOTSXMSSTests

end
