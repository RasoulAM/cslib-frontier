/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Conv2DNative

/-!
# Collected results: Native multi-key homomorphic 2D convolution
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-conv2d-native" where
  title := "Native multi-key homomorphic 2D convolution and decrypt pipelines"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mkSlotConv2DResidues_eq,
    mkSlotConv2DPartialsResidues_eq,
    mkSlotConv2DCombineResidues_eq,
    mkSlotConv2DBFVDecryptResidues_eq,
    mkSlotConv2DBGVDecryptResidues_eq,
    computableInPolyTime_mkSlotConv2DResidues,
    computableInPolyTime_mkSlotConv2DPartialsResidues,
    computableInPolyTime_mkSlotConv2DCombineResidues,
    computableInPolyTime_mkSlotConv2DBFVDecryptResidues,
    computableInPolyTime_mkSlotConv2DBGVDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Provides native \
    residue-list arithmetic, exact semantic equivalences under zero-collapse guards, and uniform \
    ComputableInPolyTime multi-tape Turing machine witnesses for \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Conv2D.lean, reusing MKCtResidues, \
    encMKCtResidues, encMKRotKeyTable, encIntPolyList, mkSumCtResidues, mkRotStepResidues, \
    mkMulConstResidues, mkPartialsZip, mkCombineResidues, mkBFVDecryptResidues, and \
    mkBGVDecryptResidues, and defines encMKConv2DRotKeys. Semantic equivalences: \
    mkSlotConv2DBFVDecryptResidues_eq holds unconditionally for all m, n, t, q, b, ℓ, H, W, kH, \
    kW (including q = 0, t ∈ {0, 1}, m = 0, n = 0, and empty active sets). \
    mkSlotConv2DResidues_eq guards 0 < q on slotConv2DActiveCount H W kH kW ≠ 0 →, \
    mkSlotConv2DPartialsResidues_eq guards 0 < q on \
    n ≠ 0 → (slotConv2DActiveCount H W kH kW ≠ 0 ∨ η ≠ 0) →, mkSlotConv2DCombineResidues_eq guards \
    0 < q on (slotConv2DActiveCount H W kH kW ≠ 0 ∨ (n ≠ 0 ∧ η ≠ 0)) →, and \
    mkSlotConv2DBGVDecryptResidues_eq guards 0 < q on \
    t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 →. On all 5 PPT witnesses, only ring degree d \
    uses unary encUnary. Party count n and kernel dimensions kH and kW are derived from list \
    lengths, while grid dimensions H and W, moduli t and q, scale η, gadget parameters b and ℓ, \
    keys, integer masks, ciphertexts, shares, and smudging noise lists use binary encodings. Does \
    not prove noise bounds, CRT slot batching correctness, CKKS \
    canonical-embedding error bounds, smudging simulation, or computational RLWE security."

end
