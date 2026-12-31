/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Shared Parameter Records for End-to-End Native TFHE Pipelines

Defines the gadget parameter records and `enc_structure` encodings shared across the native TFHE
application and bootstrapping-suite end-to-end pipelines without placing `Encodings.Structure` on
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean` or introducing leaf-to-leaf imports:

1. `TFHEPBSParams` / `encTFHEPBSParams`: binary gadget bit-widths and digit counts for single-PBS
   TFHE pipelines.
2. `TFHECircuitBootParams` / `encTFHECircuitBootParams`: gadget bit-widths and digit counts for
   circuit-bootstrapping TFHE pipelines (`ellOut` encoded in unary).

## Scope

This module supplies only parameter records and binary/unary encodings reused by end-to-end native
TFHE pipeline modules. It contains no cryptographic algorithms, semantic equivalences, or security
claims.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.TFHEPBSParams`, `Cslib.Crypto.RLWE.TFHE.encTFHEPBSParams`:
  binary decomposition parameters and encoding shared by single-PBS TFHE pipelines.
* `Cslib.Crypto.RLWE.TFHE.TFHECircuitBootParams`,
  `Cslib.Crypto.RLWE.TFHE.encTFHECircuitBootParams`:
  gadget parameters and encoding (`ellOut` in unary, rest binary) shared by circuit-bootstrapping
  TFHE pipelines.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Turing.MultiTapeTM

/-- Binary decomposition parameters shared by single-PBS TFHE pipelines. -/
@[ext] structure TFHEPBSParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHEPBSParams` via `enc_structure`. -/
enc_structure encTFHEPBSParams : TFHEPBSParams where
  bG : encNat, bKs : encNat, ellBr : encNat, ellKs : encNat

/-- Gadget parameters shared by circuit-bootstrapping TFHE pipelines. -/
@[ext] structure TFHECircuitBootParams where
  /-- Blind-rotation gadget bit-width. -/
  bBr : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Private functional key-switching gadget bit-width. -/
  bPf : ℕ
  /-- Output RGSW gadget bit-width. -/
  bOut : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  /-- Private functional key-switching gadget digit count. -/
  ellPf : ℕ
  /-- Output RGSW gadget digit count (encoded in unary). -/
  ellOut : ℕ
  deriving DecidableEq

/-- Encoding of `TFHECircuitBootParams` via `enc_structure` (`ellOut` in unary, rest binary). -/
enc_structure encTFHECircuitBootParams : TFHECircuitBootParams where
  bBr : encNat, bKs : encNat, bPf : encNat, bOut : encNat,
  ellBr : encNat, ellKs : encNat, ellPf : encNat, ellOut : encUnary

end Cslib.Crypto.RLWE.TFHE
