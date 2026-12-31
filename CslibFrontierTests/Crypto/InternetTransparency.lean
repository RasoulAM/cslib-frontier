/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.Transparency.CT
import CslibFrontier.Crypto.Protocols.Transparency.KeyTransparency
import CslibFrontier.Crypto.Protocols.Transparency.SCITTSecurity
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Concrete Vectors, Defensive Counterexample, and Non-Vacuity Tests for Internet Transparency

This test module exercises all three protocols in `CslibFrontier.Crypto.Protocols.Transparency`
through ordinary public imports (zero `import all`, zero `native_decide`):
1. **RFC 9162 CT v2 (`SUBPROOF` and untrusted-STH monitoring)**: kernel-checked `decide` vectors
   for `consistencySubproof`, `consistencyProof`, `verifyConsistency`, append-only transitivity,
   boundary rejections, snapshot collision extraction (`extractTransitivityCollision`,
   `extractLeafEquivocationCollision`), and untrusted-STH binary-size collision extraction
   (`extractSTHLeafEquivocationCollision`, including rogue non-`mth` STHs and multi-trailing-zero
   consistency proofs).
2. **SCITT-inspired MMR receipts**: kernel-checked `decide` vectors for `mmrPeaks` heights
   (`n = 0..8`), `mmrInclusionReceipt`/`verifyMMRInclusion`, `mmrConsistencyReceipt`/
   `verifyMMRConsistency`, boundary rejections, explicit collision extraction
   (`extractMMRBagCollision`, `extractMMRInclusionCollision`, `extractMMRConsistencyCollision`),
   and an executable witness of the **unequal-height MMR peak-bagging trap**
   (`unsafeBagPeaks` equivocation contrasted with safe `mmrBagPeaks`).
3. **IETF Key Transparency (`draft-ietf-keytrans-protocol-06`)**: kernel-checked `decide` vectors
   for depth-4 sparse prefix-tree inclusion and non-inclusion proofs, multi-epoch
   `ktBuildLookupReceipt`/`ktVerifyLookup`, boundary and wrong-width digest rejections, explicit
   collision extraction (`extractPrefixCollision`, `extractKTEquivocationCollision`), binary-epoch
   (`numEpochs = 2 ^ n`) `KTDirectoryBinding` witnesses, and word-level `dleqKTVerifyLookup`
   completeness and forged-`vrfIndex` rejection witnesses.
4. **Joint satisfiability and necessity witnesses**: concrete joint instantiation theorems firing
   all asymptotic security reductions simultaneously (including untrusted-STH
   `CTSTHLeafEquivocationFree`), paired with strict-PPT refutation witnesses proving that omitting
   collision resistance breaks every security property (including superpolynomial binary-size
   `CTSTHLeafEquivocationFree` at `size = 2 ^ n`) and omitting VRF uniqueness breaks
   `KTDirectoryBinding` even under an injective hash.
-/

namespace CslibFrontierTests.Crypto.InternetTransparency

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TLog Cslib.Crypto.Protocols.Transparency
open Cslib.Crypto.Protocols.DLEQVRF Cslib.Probability Turing.MultiTapeTM

/-! ### Deterministic test hashes -/

/-- Fixed 3-byte prime-modulus polynomial hash on byte lists (fast in kernel `decide +kernel` and
free of mod-256 nilpotency). -/
private def testHash (xs : List UInt8) : List UInt8 :=
  [UInt8.ofNat (xs.foldl (fun a b => (a * 131 + b.toNat + 1) % 251) 17),
   UInt8.ofNat (xs.foldl (fun a b => (a * 137 + b.toNat + 7) % 241) 43),
   UInt8.ofNat (xs.foldl (fun a b => (a * 149 + b.toNat + 13) % 239) 71)]

/-- Constant 1-byte colliding hash (used for collision-extraction and refutation witnesses). -/
private def constByteHash (_ : List UInt8) : List UInt8 := [0x42]

private theorem constByteHash_pairInj : DigestPairInjective constByteHash id :=
  DigestPairInjective.of_fixed_length Function.injective_id ⟨1, fun _ => rfl⟩

private abbrev sampleLeaves : List (List UInt8) :=
  [[0x01], [0x02], [0x03], [0x04], [0x05], [0x06], [0x07], [0x08]]

private abbrev sampleLeaves7 : List (List UInt8) := sampleLeaves.take 7

/-! ### 1. RFC 9162 CT v2 `SUBPROOF`, transitivity, and collision-extraction vectors -/

example :
    consistencySubproof testHash id 0 sampleLeaves7 true = [] ∧
    consistencySubproof testHash id 7 sampleLeaves7 true = [] ∧
    consistencySubproof testHash id 7 sampleLeaves7 false = [mth testHash id sampleLeaves7] ∧
    verifyConsistency testHash id 1 4 (mth testHash id (sampleLeaves.take 1))
      (mth testHash id (sampleLeaves.take 4))
      (consistencyProof testHash id (sampleLeaves.take 4) 1) = true ∧
    verifyConsistency testHash id 2 5 (mth testHash id (sampleLeaves.take 2))
      (mth testHash id (sampleLeaves.take 5))
      (consistencyProof testHash id (sampleLeaves.take 5) 2) = true ∧
    verifyConsistency testHash id 3 7 (mth testHash id (sampleLeaves.take 3))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 3) = true ∧
    verifyConsistency testHash id 4 7 (mth testHash id (sampleLeaves.take 4))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 4) = true ∧
    verifyConsistency testHash id 5 7 (mth testHash id (sampleLeaves.take 5))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 5) = true ∧
    -- Transitivity chain (2 → 5 → 7)
    verifyConsistency testHash id 2 7 (mth testHash id (sampleLeaves.take 2))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 2) = true ∧
    -- Boundary rejections: zero size, reversed sizes, corrupted proof, tampered root
    verifyConsistency testHash id 0 4 (mth testHash id []) (mth testHash id (sampleLeaves.take 4))
      [] = false ∧
    verifyConsistency testHash id 5 2 (mth testHash id (sampleLeaves.take 5))
      (mth testHash id (sampleLeaves.take 2)) [] = false ∧
    verifyConsistency testHash id 3 7 (mth testHash id (sampleLeaves.take 3))
      (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 3).tail = false ∧
    verifyConsistency testHash id 3 7 [0x00, 0x00, 0x00] (mth testHash id sampleLeaves7)
      (consistencyProof testHash id sampleLeaves7 3) = false := by
  decide +kernel

-- Concrete RFC 9162 transitivity and leaf-equivocation collision extraction under `constByteHash`.
example :
    ∃ u v, extractTransitivityCollision constByteHash id
        [[0x01]] [[0x01], [0x02]] [[0x99], [0x02], [0x03]] [[0x42]] [[0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractTransitivityCollision_spec constByteHash_pairInj (by decide) (by decide) (by decide)

example :
    ∃ u v, extractLeafEquivocationCollision constByteHash id
        [[0x01]] [[0x02]] 0 [0x01] [0x02] [] [] [] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractLeafEquivocationCollision_spec constByteHash_pairInj (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- Concrete untrusted-STH CT leaf-equivocation collision extraction across equal-size,
-- power-of-two, non-power-of-two same-subtree, non-power-of-two diff-subtree, and
-- trailing-zero-skip (`size₁ = 11, size₂ = 12, index = 0`) cases under `constByteHash`.
example :
    (∃ u v, extractSTHLeafEquivocationCollision constByteHash id 2 2 0 [0x42] [0x01] [0x02]
        [] [[0x42]] [[0x42]] = some (u, v) ∧ u ≠ v ∧ constByteHash u = constByteHash v) ∧
    (∃ u v, extractSTHLeafEquivocationCollision constByteHash id 2 5 1 [0x42] [0x01] [0x02]
        [[0x42], [0x42]] [[0x42]] [[0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v) ∧
    (∃ u v, extractSTHLeafEquivocationCollision constByteHash id 3 7 2 [0x42] [0x01] [0x02]
        [[0x42], [0x42], [0x42], [0x42]] [[0x42]] [[0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v) ∧
    (∃ u v, extractSTHLeafEquivocationCollision constByteHash id 3 7 0 [0x42] [0x01] [0x02]
        [[0x42], [0x42], [0x42], [0x42]] [[0x42], [0x42]] [[0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v) ∧
    (∃ u v, extractSTHLeafEquivocationCollision constByteHash id 11 12 0 [0x42] [0x01] [0x02]
        [[0x42], [0x42], [0x42], [0x42]]
        [[0x42], [0x42], [0x42], [0x42]] [[0x42], [0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v) :=
  ⟨extractSTHLeafEquivocationCollision_spec constByteHash_pairInj (root₂ := [0x42]) (by decide)
      (by decide) (by decide) (by decide) (by decide),
   extractSTHLeafEquivocationCollision_spec constByteHash_pairInj (root₂ := [0x42]) (by decide)
      (by decide) (by decide) (by decide) (by decide),
   extractSTHLeafEquivocationCollision_spec constByteHash_pairInj (root₂ := [0x42]) (by decide)
      (by decide) (by decide) (by decide) (by decide),
   extractSTHLeafEquivocationCollision_spec constByteHash_pairInj (root₂ := [0x42]) (by decide)
      (by decide) (by decide) (by decide) (by decide),
   extractSTHLeafEquivocationCollision_spec constByteHash_pairInj (root₂ := [0x42]) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- Hash whose `mth` on every leaf list is always `[0x42]`, while hashing `[0x42]` with the
non-hash sibling `[0xff]` yields the rogue STH root `[0x99]`. -/
private def rogueSTHByteHash (xs : List UInt8) : List UInt8 :=
  if xs == [0x01, 0x42, 0xff] then [0x99] else [0x42]

private theorem mth_rogueSTHByteHash_ne (L : List (List UInt8)) :
    mth rogueSTHByteHash id L ≠ [0x99] := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    match L with
    | [] => decide
    | [x] => simp [mth_singleton, leafHash, leafHashInput, rogueSTHByteHash]
    | x :: y :: rest =>
      subst hn
      have h2 : 2 ≤ (x :: y :: rest).length := Nat.le_add_left 2 rest.length
      rw [mth_of_two_le rogueSTHByteHash id h2]
      have hr := ih _ (length_drop_largestPowerOfTwoLt_lt h2) _ rfl
      have hr42 : mth rogueSTHByteHash id ((x :: y :: rest).drop
          (largestPowerOfTwoLt (x :: y :: rest).length)) = [0x42] := by
        rw [← hash_mthInput rogueSTHByteHash id _] at hr ⊢
        unfold rogueSTHByteHash at hr ⊢
        split_ifs at hr ⊢
        · exact absurd rfl hr
        · rfl
      rw [hr42]
      simp only [nodeHash, nodeHashInput, rogueSTHByteHash, id_eq, beq_iff_eq]
      split_ifs with heq
      · have hrev := congrArg List.reverse heq
        simp at hrev
      · decide

/-- **Rogue non-`mth` STH witness**: `[0x99]` is not `mth rogueSTHByteHash id L` for any leaf list
`L`, yet `isCTSTHLeafEquivocation` accepts it and `extractSTHLeafEquivocationCollision` extracts an
explicit collision. -/
example :
    (∀ L, mth rogueSTHByteHash id L ≠ [0x99]) ∧
    isCTSTHLeafEquivocation rogueSTHByteHash id
      ⟨2, 2, 0, [0x99], [0x99], [0x01], [0x02], [], [[0xff]], [[0xff]]⟩ = true ∧
    (∃ u v, extractSTHLeafEquivocationCollision rogueSTHByteHash id 2 2 0 [0x99] [0x01] [0x02]
        [] [[0xff]] [[0xff]] = some (u, v) ∧ u ≠ v ∧ rogueSTHByteHash u = rogueSTHByteHash v) :=
  ⟨mth_rogueSTHByteHash_ne, by decide,
    extractSTHLeafEquivocationCollision_spec (root₂ := [0x99])
      (DigestPairInjective.of_fixed_length Function.injective_id
        ⟨1, fun _ => by
          unfold rogueSTHByteHash
          split_ifs <;> rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 2. SCITT-inspired MMR peaks, receipts, peak-bagging trap, and collision extraction -/

example :
    (mmrPeaks testHash id (sampleLeaves.take 0)).map MMRPeak.height = [] ∧
    (mmrPeaks testHash id (sampleLeaves.take 1)).map MMRPeak.height = [0] ∧
    (mmrPeaks testHash id (sampleLeaves.take 2)).map MMRPeak.height = [1] ∧
    (mmrPeaks testHash id (sampleLeaves.take 3)).map MMRPeak.height = [1, 0] ∧
    (mmrPeaks testHash id (sampleLeaves.take 4)).map MMRPeak.height = [2] ∧
    (mmrPeaks testHash id (sampleLeaves.take 5)).map MMRPeak.height = [2, 0] ∧
    (mmrPeaks testHash id (sampleLeaves.take 6)).map MMRPeak.height = [2, 1] ∧
    (mmrPeaks testHash id (sampleLeaves.take 7)).map MMRPeak.height = [2, 1, 0] ∧
    (mmrPeaks testHash id sampleLeaves).map MMRPeak.height = [3] := by
  decide

example :
    (List.range 7).all (fun i =>
      verifyMMRInclusion testHash id i 7 (sampleLeaves7.getD i [])
        (mmrInclusionReceipt testHash id sampleLeaves7 i)
        (mmrRoot testHash id sampleLeaves7)) = true ∧
    -- Boundary rejections on SCITT MMR inclusion
    verifyMMRInclusion testHash id 2 7 [0xff]
      (mmrInclusionReceipt testHash id sampleLeaves7 2)
      (mmrRoot testHash id sampleLeaves7) = false ∧
    verifyMMRInclusion testHash id 2 6 [0x03]
      (mmrInclusionReceipt testHash id sampleLeaves7 2)
      (mmrRoot testHash id sampleLeaves7) = false ∧
    verifyMMRInclusion testHash id 2 7 [0x03]
      (mmrInclusionReceipt testHash id sampleLeaves7 2) [0x00, 0x00, 0x00] = false ∧
    -- SCITT MMR consistency completeness for (3 → 7), (4 → 7), (5 → 8)
    verifyMMRConsistency testHash id 3 7 (mmrRoot testHash id (sampleLeaves.take 3))
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = true ∧
    verifyMMRConsistency testHash id 4 7 (mmrRoot testHash id (sampleLeaves.take 4))
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 4) sampleLeaves7) = true ∧
    verifyMMRConsistency testHash id 5 8 (mmrRoot testHash id (sampleLeaves.take 5))
      (mmrRoot testHash id sampleLeaves)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 5) sampleLeaves) = true ∧
    -- Boundary rejections on SCITT MMR consistency
    verifyMMRConsistency testHash id 7 3 (mmrRoot testHash id sampleLeaves7)
      (mmrRoot testHash id (sampleLeaves.take 3))
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = false ∧
    verifyMMRConsistency testHash id 3 7 (mmrRoot testHash id [[0x99], [0x02], [0x03]])
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = false := by
  decide +kernel

-- Executable witness of the unequal-height MMR peak-bagging trap vs safe domain/height bagging.
example :
    let pL := nodeHash testHash id (leafHash testHash [0x01]) (leafHash testHash [0x02])
    let pR := nodeHash testHash id (leafHash testHash [0x03]) (leafHash testHash [0x04])
    let R := nodeHash testHash id pL pR
    let peaks4 : List (MMRPeak (List UInt8)) := [⟨2, R⟩]
    let peaks3 : List (MMRPeak (List UInt8)) := [⟨1, pL⟩, ⟨0, pR⟩]
    unsafeBagPeaks testHash id peaks4 = R ∧
    unsafeBagPeaks testHash id peaks3 = R ∧
    unsafeVerifyMMRInclusion testHash id 0 4 [0x01] ⟨0, [leafHash testHash [0x02], pR], peaks4⟩ R =
      true ∧
    unsafeVerifyMMRInclusion testHash id 0 3 [0x01] ⟨0, [leafHash testHash [0x02]], peaks3⟩ R =
      true ∧
    -- Safe height- and domain-separated bagging strictly distinguishes the two peak forests!
    mmrBagPeaks testHash id peaks4 ≠ mmrBagPeaks testHash id peaks3 := by
  decide +kernel

-- Concrete SCITT MMR collision extraction witnesses under `constByteHash`.
example :
    (match extractMMRBagCollision constByteHash id [⟨0, [0x42]⟩] [⟨1, [0x42]⟩] with
      | some (u, v) => decide (u ≠ v ∧ constByteHash u = constByteHash v)
      | none => false) = true := by
  decide

example :
    ∃ u v, extractMMRInclusionCollision constByteHash id [[0x01], [0x02]] 0 [0x99]
        (mmrInclusionReceipt constByteHash id [[0x01], [0x02]] 0) = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractMMRInclusionCollision_spec constByteHash_pairInj (by decide) (by decide) (by decide)

example :
    ∃ u v, extractMMRConsistencyCollision constByteHash id [[0x01]] [[0x99], [0x02]]
        (mmrConsistencyReceipt constByteHash id [[0x01]] [[0x01], [0x02]]) = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractMMRConsistencyCollision_spec constByteHash_pairInj (by decide) (by decide)

-- Positive SCITT MMR completeness witnesses and split-view / wrong-width rejection on 3-byte
-- `testHash`, plus root-level split-view collision witness on `mmrTailDistHash`.
example :
    verifyMMRInclusion testHash id 2 7 sampleLeaves7[2]
      (mmrInclusionReceipt testHash id sampleLeaves7 2)
      (mmrRoot testHash id sampleLeaves7) = true :=
  verifyMMRInclusion_mmrInclusionReceipt testHash id ⟨3, fun _ => rfl⟩ sampleLeaves7 (by decide)

example :
    verifyMMRConsistency testHash id 3 7 (mmrRoot testHash id (sampleLeaves.take 3))
      (mmrRoot testHash id sampleLeaves7)
      (mmrConsistencyReceipt testHash id (sampleLeaves.take 3) sampleLeaves7) = true :=
  verifyMMRConsistency_mmrConsistencyReceipt testHash id ⟨3, fun _ => rfl⟩
    (List.take_prefix 3 sampleLeaves7)

example :
    let h0 := leafHash testHash [0x01]
    let h1 := leafHash testHash [0x02]
    let P := h0 ++ h1
    let newPeaks2 := mmrPeaks testHash id [[0x01], [0x02]]
    let newRoot2 := mmrRoot testHash id [[0x01], [0x02]]
    -- Exact 3-byte split (k = 3) verifies, while non-3 splits k in {0, 1, 2, 4, 5, 6} fail
    verifyMMRConsistency testHash id 1 2 (mmrBagPeaks testHash id [⟨0, P.take 3⟩]) newRoot2
      ⟨[⟨0, P.take 3⟩], newPeaks2, [⟨0, [P.drop 3]⟩]⟩ = true ∧
    ([0, 1, 2, 4, 5, 6].all fun k =>
      !(verifyMMRConsistency testHash id 1 2 (mmrBagPeaks testHash id [⟨0, P.take k⟩]) newRoot2
        ⟨[⟨0, P.take k⟩], newPeaks2, [⟨0, [P.drop k]⟩]⟩)) = true ∧
    -- Wrong-width inclusion sibling and non-target peak widths {0, 1, 2, 4, 6} are rejected
    ([0, 1, 2, 4, 6].all fun w =>
      let bad := List.replicate w (0xaa : UInt8)
      let pkBad : MMRPeak (List UInt8) := ⟨1, mmrNodeHash testHash id 1 h0 bad⟩
      let peaksNonTgt : List (MMRPeak (List UInt8)) :=
        [⟨1, mmrNodeHash testHash id 1 h0 h1⟩, ⟨0, bad⟩]
      !(verifyMMRInclusion testHash id 0 2 [0x01] ⟨0, [bad], [pkBad]⟩
        (mmrBagPeaks testHash id [pkBad])) &&
      !(verifyMMRInclusion testHash id 0 3 [0x01] ⟨0, [h1], peaksNonTgt⟩
        (mmrBagPeaks testHash id peaksNonTgt))) = true := by
  decide +kernel

private def mmrTailDistHash (xs : List UInt8) : List UInt8 :=
  if xs.headD 0x00 == 0x03 then [xs.getD 2 0x00] else [0x42]

example :
    ∃ u v, u ≠ v ∧ mmrTailDistHash u = mmrTailDistHash v :=
  verifyMMRConsistency_exists_collision_of_root_ne
    (DigestPairInjective.of_fixed_length Function.injective_id
      ⟨1, fun xs => by
        unfold mmrTailDistHash
        split_ifs <;> rfl⟩)
    (L₂ := [[0x01], [0x02]]) (oldSize := 1) (oldRoot := [0x99])
    (receipt := ⟨[⟨0, [0x99]⟩], [⟨1, [0x42]⟩], [⟨0, [[0x42]]⟩]⟩) (by decide) (by decide)

/-! ### 3. IETF Key Transparency sparse prefix-tree and epoch-log lookup vectors -/

private abbrev ktIdxA : List Bool := [false, true, false, true]
private abbrev ktIdxB : List Bool := [false, true, true, false]
private abbrev ktIdxAbsent : List Bool := [true, false, false, true]

private abbrev ktTree0 : SparsePrefixTree :=
  ptInsert 4 .empty ktIdxA [0xaa, 0x01]

private abbrev ktTree1 : SparsePrefixTree :=
  ptInsert 4 ktTree0 ktIdxB [0xbb, 0x02]

private abbrev ktTree2 : SparsePrefixTree :=
  ptInsert 4 ktTree1 ktIdxA [0xaa, 0x03]

private abbrev ktEpochs : List SparsePrefixTree := [ktTree0, ktTree1, ktTree2]

private def testVRFVerify (_ : Unit) (label : List UInt8) (idx : List Bool) (_ : Unit) : Bool :=
  (label == [0x10] && idx == ktIdxA) ||
  (label == [0x20] && idx == ktIdxB) ||
  (label == [0x30] && idx == ktIdxAbsent)

example :
    -- Prefix-tree lookup & inclusion / non-inclusion verification at depth 4
    ptLookup 4 ktTree1 ktIdxA = some [0xaa, 0x01] ∧
    ptLookup 4 ktTree1 ktIdxB = some [0xbb, 0x02] ∧
    ptLookup 4 ktTree1 ktIdxAbsent = none ∧
    verifyPrefixProof testHash id 4 ktIdxA (some [0xaa, 0x01])
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = true ∧
    verifyPrefixProof testHash id 4 ktIdxAbsent none
      (ptProof testHash id 4 ktTree1 ktIdxAbsent) (ptRoot testHash id 4 ktTree1) = true ∧
    -- Boundary rejections: wrong value, inclusion vs non-inclusion swap, wrong depth
    verifyPrefixProof testHash id 4 ktIdxA (some [0xff])
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = false ∧
    verifyPrefixProof testHash id 4 ktIdxA none
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = false ∧
    verifyPrefixProof testHash id 4 ktIdxAbsent (some [0xaa, 0x01])
      (ptProof testHash id 4 ktTree1 ktIdxAbsent) (ptRoot testHash id 4 ktTree1) = false ∧
    verifyPrefixProof testHash id 3 ktIdxA (some [0xaa, 0x01])
      (ptProof testHash id 4 ktTree1 ktIdxA) (ptRoot testHash id 4 ktTree1) = false ∧
    -- Full epoch-logged Key Transparency lookup receipts (present and absent labels)
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 0 3 (ktLogRoot testHash id 4 ktEpochs)
      (some [0xaa, 0x01]) (ktBuildLookupReceipt testHash id 4 ktEpochs 0 ktIdxA ()) = true ∧
    ktVerifyLookup testHash id 4 testVRFVerify () [0x20] 0 3 (ktLogRoot testHash id 4 ktEpochs)
      none (ktBuildLookupReceipt testHash id 4 ktEpochs 0 ktIdxB ()) = true ∧
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      (some [0xaa, 0x03]) (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxA ()) = true ∧
    ktVerifyLookup testHash id 4 testVRFVerify () [0x30] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      none (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxAbsent ()) = true ∧
    -- Reject stale epoch value at epoch 2
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      (some [0xaa, 0x01]) (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxA ()) = false ∧
    -- Wrong-width digest rejections ({0, 1, 2, 4, 6} bytes vs 3-byte `testHash`)
    ([0, 1, 2, 4, 6].all fun w =>
      let bad := List.replicate w (0xaa : UInt8)
      let badEpRoot := ptNodeHash testHash id (testHash (ptLeafInput [0xaa, 0x01])) bad
      !(verifyPrefixProof testHash id 1 [false] (some [0xaa, 0x01]) [bad] badEpRoot) &&
      !(ktVerifyLookup testHash id 1 (fun _ _ _ _ => true) () [0x10] 0 1
        (leafHash testHash badEpRoot) (some [0xaa, 0x01]) ⟨[false], (), badEpRoot, [], [bad]⟩) &&
      !(ktVerifyLookup testHash id 0 (fun _ _ _ _ => true) () [0x10] 0 1
        (leafHash testHash bad) none ⟨[], (), bad, [], []⟩)) = true := by
  decide +kernel

-- Concrete Key Transparency prefix-tree and epoch-log collision extraction witnesses.
example :
    ∃ u v, extractPrefixCollision constByteHash id ktIdxA (some [0x01]) (some [0x02])
        [[0x42], [0x42], [0x42], [0x42]] [[0x42], [0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractPrefixCollision_spec constByteHash_pairInj (depth := 4) (root := [0x42])
    (by decide) (by decide) (by decide)

example :
    ∃ u v, extractPrefixCollision constByteHash id ktIdxA (some [0x01]) none
        [[0x42], [0x42], [0x42], [0x42]] [[0x42], [0x42], [0x42], [0x42]] = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractPrefixCollision_spec constByteHash_pairInj (depth := 4) (root := [0x42])
    (by decide) (by decide) (by decide)

example :
    ∃ u v, extractKTEquivocationCollision constByteHash id 0 1 (some [0x01]) (some [0x02])
        ⟨ktIdxA, (), [0x42], [], [[0x42], [0x42], [0x42], [0x42]]⟩
        ⟨ktIdxA, (), [0x42], [], [[0x42], [0x42], [0x42], [0x42]]⟩ = some (u, v) ∧
      u ≠ v ∧ constByteHash u = constByteHash v :=
  extractKTEquivocationCollision_spec constByteHash_pairInj
    (depth := 4) (vrfVerify := testVRFVerify) (vrfPK := ()) (label := [0x10]) (logRoot := [0x42])
    rfl (by decide) (by decide) (by decide)

/-! ### 4. Joint satisfiability and non-vacuity / necessity witnesses -/

/-- A trivial deterministic VRF (`verify _ _ idx _ := idx == [false]`) satisfying `VRF.UniqueOn`. -/
private def trivialUniqueVRF : VRF Bool Bool (List UInt8) (List Bool) Bool where
  keyGen := pure (false, false)
  eval _ _ := ([false], false)
  verify _ _ idx _ := idx == [false]

private theorem trivialUniqueVRF_unique (P : Bool → Prop) : trivialUniqueVRF.UniqueOn P := by
  intro _ _ _ y₁ y₂ _ _ h1 h2
  simp only [trivialUniqueVRF, beq_iff_eq] at h1 h2
  exact h1.trans h2.symm

/-- **Joint satisfiability witness (byte-string digest family)**: every fixed-length-per-parameter
polynomial-time collision-resistant hash family `(setup, H)` (`Digest _ = List UInt8`,
`toBytes _ = id`, `valid = fun _ _ _ => true`) jointly satisfies the hypotheses of all six
asymptotic security reductions (RFC 9162 CT snapshot transitivity, snapshot leaf non-equivocation,
and untrusted-STH leaf non-equivocation; SCITT-inspired MMR inclusion and consistency soundness;
and IETF Key Transparency directory binding). -/
private theorem all_six_reductions_jointly_satisfiable {Param : Type}
    (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param) (H : Param → List Bool → List UInt8)
    (len : Param → ℕ)
    (hCR : CollisionResistantForOn (Digest := fun _ => List UInt8) encParam setup H
      (fun _ _ _ => true))
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encUInt8List)
    (hFixLen : ∀ d x, (H d x).length = len d)
    (hLenPoly : ∃ poly : Polynomial ℕ, ∀ d, 8 * len d ≤ poly.eval (encParam d).length) :
    CTSnapshotTransitivitySound encParam (fun _ => encUInt8List) setup H (fun _ => id) ∧
    CTSnapshotLeafEquivocationFree encParam (fun _ => encUInt8List) setup H (fun _ => id) ∧
    CTSTHLeafEquivocationFree encParam (fun _ => encUInt8List) setup H (fun _ => id) ∧
    MMRInclusionSound encParam (fun _ => encUInt8List) setup H (fun _ => id) ∧
    MMRConsistencySound encParam (fun _ => encUInt8List) setup H (fun _ => id) ∧
    KTDirectoryBinding encParam (fun _ => encUInt8List) encBool encBool setup H (fun _ => id) 1
      (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) := by
  obtain ⟨poly, hpoly⟩ := hLenPoly
  have hHbits : ComputableInPolyTime (fun p : Param × List Bool => encUInt8List (H p.1 p.2))
      (encProd encParam encBits) encBits :=
    ComputableInPolyTime.encoding_comp hH
  have hDlen : ∃ p : Polynomial ℕ,
      ∀ d x, (encUInt8List (H d x)).length ≤ p.eval (encParam d).length :=
    ⟨poly, fun d x => by
      rw [length_encUInt8List, hFixLen]
      exact hpoly d⟩
  have htoBytes : ComputableInPolyTime (fun p : Σ _ : Param, List UInt8 => p.2)
      (Cslib.Encoding.encSigma encParam fun _ => encUInt8List) encUInt8List :=
    (ComputableInPolyTime.snd encParam encUInt8List).comp
      (ComputableInPolyTime.of_eq (f := fun p : Σ _ : Param, List UInt8 => (p.1, p.2))
        fun _ => rfl)
  have hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) id := fun d =>
    DigestPairInjective.of_fixed_length Function.injective_id
      ⟨len d, fun x => hFixLen d (encUInt8List x)⟩
  have hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      (fun _ _ _ => true) n d (encUInt8List xs) = true :=
    Filter.Eventually.of_forall fun _ _ _ _ => rfl
  refine ⟨ctSnapshotTransitivitySound_of_collisionResistantForOn hCR hHbits hDlen htoBytes hpair
      hvalid,
    ctSnapshotLeafEquivocationFree_of_collisionResistantForOn hCR hHbits hDlen htoBytes hpair
      hvalid,
    ctSTHLeafEquivocationFree_of_collisionResistantForOn hCR hHbits hDlen htoBytes hpair hvalid,
    mmrInclusionSound_of_collisionResistantForOn hCR hHbits hDlen htoBytes hpair hvalid,
    mmrConsistencySound_of_collisionResistantForOn hCR hHbits hDlen htoBytes hpair hvalid,
    ktDirectoryBinding_of_uniqueVRF_and_collisionResistant (vrf := fun _ => trivialUniqueVRF)
      (fun _ => trivialUniqueVRF_unique _) hCR hHbits hDlen htoBytes hpair hvalid⟩

/-- Serialize a `BitVec (n + 1)` digest injectively into `n + 1` bytes (`0x00`/`0x01` per bit). -/
private def varBitVecToBytes (n : ℕ) (v : BitVec (n + 1)) : List UInt8 :=
  (encBitVec (n + 1) v).map fun b => if b then 1 else 0

private theorem varBitVecToBytes_injective (n : ℕ) : Function.Injective (varBitVecToBytes n) := by
  intro v₁ v₂ h
  have hbit : Function.Injective (fun b : Bool => if b then (1 : UInt8) else 0) := by
    intro a b hab
    cases a <;> cases b <;> simp at hab ⊢
  exact (encBitVec (n + 1)).injective (List.map_injective_iff.mpr hbit h)

private theorem computableInPolyTime_varBitVecToBytes :
    ComputableInPolyTime (fun p : Σ n : ℕ, BitVec (n + 1) => varBitVecToBytes p.1 p.2)
      (Cslib.Encoding.encSigma encUnary fun n => encBitVec (n + 1)) encUInt8List := by
  have hview : ComputableInPolyTime
      (fun p : Σ n : ℕ, BitVec (n + 1) => (p.1, encBitVec (p.1 + 1) p.2))
      (Cslib.Encoding.encSigma encUnary fun n => encBitVec (n + 1)) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hbits : ComputableInPolyTime
      (fun p : Σ n : ℕ, BitVec (n + 1) => encBitVec (p.1 + 1) p.2)
      (Cslib.Encoding.encSigma encUnary fun n => encBitVec (n + 1)) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp hview.snd'
  have hmapByte : ComputableInPolyTime
      (fun bs : List Bool => bs.map fun b => if b then (1 : Byte) else 0)
      (encList encBool) (encList encByte) :=
    ComputableInPolyTime.map (ComputableInPolyTime.ite' .id' (.const 1) (.const 0))
  exact (ComputableInPolyTime.framedToByteList.comp (hmapByte.comp hbits)).of_enc_eq fun p => by
    simp only [Function.comp_apply, varBitVecToBytes, encUInt8List_apply, encByteList_apply,
      List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    cases b <;> rfl

/-- **Parameter-indexed variable-width `BitVec (n + 1)` joint instantiation**: every polynomial-time
collision-resistant hash family `H : (n : ℕ) → List Bool → BitVec (n + 1)` with growing digest
width `n + 1` directly instantiates all seven upgraded transparency security reductions
simultaneously (CT snapshot transitivity, CT snapshot leaf non-equivocation, CT untrusted-STH leaf
non-equivocation, SCITT-inspired MMR inclusion, SCITT-inspired MMR consistency, and both
computational-VRF and unique-VRF Key Transparency directory binding). -/
private theorem all_seven_reductions_varBitVec_satisfiable
    (setup : ℕ → PMF ℕ) (H : (n : ℕ) → List Bool → BitVec (n + 1))
    (hCR : CollisionResistantForOn encUnary setup H (fun _ _ _ => true))
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => encBitVec (p.1 + 1) (H p.1 p.2))
      (encProd encUnary encBits) encBits) :
    CTSnapshotTransitivitySound encUnary (fun n => encBitVec (n + 1)) setup H varBitVecToBytes ∧
    CTSnapshotLeafEquivocationFree encUnary (fun n => encBitVec (n + 1)) setup H varBitVecToBytes ∧
    CTSTHLeafEquivocationFree encUnary (fun n => encBitVec (n + 1)) setup H varBitVecToBytes ∧
    MMRInclusionSound encUnary (fun n => encBitVec (n + 1)) setup H varBitVecToBytes ∧
    MMRConsistencySound encUnary (fun n => encBitVec (n + 1)) setup H varBitVecToBytes ∧
    KTDirectoryBinding encUnary (fun n => encBitVec (n + 1)) encBool encBool setup H
      varBitVecToBytes 1 (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) ∧
    KTDirectoryBinding encUnary (fun n => encBitVec (n + 1)) encBool encBool setup H
      varBitVecToBytes 1 (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) := by
  have hDlen : ∃ poly : Polynomial ℕ,
      ∀ n x, (encBitVec (n + 1) (H n x)).length ≤ poly.eval (encUnary n).length :=
    ⟨Polynomial.X + 1, fun n x => by simp [encUnary_apply]⟩
  have hpair : ∀ n,
      DigestPairInjective (fun xs => H n (encUInt8List xs)) (varBitVecToBytes n) := fun n =>
    DigestPairInjective.of_fixed_length (varBitVecToBytes_injective n)
      ⟨n + 1, fun _ => by simp [varBitVecToBytes]⟩
  have hVRF : Game.Indistinguishable
      (vrfUniquenessGame setup (fun _ (_ : Bool) => true) (fun _ => trivialUniqueVRF.verify))
      (fun _ _ => PMF.pure false)
      (fun breaker =>
        IsPPTOn (encProd encUnary encUnary) (encVRFUniquenessOutput Bool encBool Bool encBool)
          (fun p => breaker p.1 p.2)) := by
    refine Game.Indistinguishable.of_negligible_succProbability fun breaker _ => ?_
    have hzero : ∀ m, Game.succProbability
        (vrfUniquenessGame setup (fun _ (_ : Bool) => true)
          (fun _ => trivialUniqueVRF.verify) breaker m) = 0 := fun m => by
      have hfalse : ∀ (out : VRFUniquenessOutput Bool Bool),
          isVRFUniquenessBreak (fun _ => true) trivialUniqueVRF.verify out = false := fun out => by
        rw [Bool.eq_false_iff]
        intro hwin
        simp only [isVRFUniquenessBreak, Bool.and_eq_true, bne_iff_ne, ne_eq] at hwin
        exact hwin.1.1.2 (trivialUniqueVRF_unique (fun _ => True) out.vrfPK trivial
          out.label out.index₁ out.index₂ out.proof₁ out.proof₂ hwin.1.2 hwin.2)
      simp [vrfUniquenessGame, Game.withSetup, Game.succProbability, hfalse, pmf_norm]
    simp [hzero]
  have hvalid : ∀ᶠ m in Filter.atTop, ∀ n ∈ (setup m).support, ∀ xs : List UInt8,
      (fun _ _ _ => true) m n (encUInt8List xs) = true :=
    Filter.Eventually.of_forall fun _ _ _ _ => rfl
  refine ⟨ctSnapshotTransitivitySound_of_collisionResistantForOn hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid,
    ctSnapshotLeafEquivocationFree_of_collisionResistantForOn hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid,
    ctSTHLeafEquivocationFree_of_collisionResistantForOn hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid,
    mmrInclusionSound_of_collisionResistantForOn hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid,
    mmrConsistencySound_of_collisionResistantForOn hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid,
    ktDirectoryBinding_of_vrfUniqueness_and_collisionResistant hVRF hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid,
    ktDirectoryBinding_of_uniqueVRF_and_collisionResistant (vrf := fun _ => trivialUniqueVRF)
      (fun _ => trivialUniqueVRF_unique _) hCR hH hDlen
      computableInPolyTime_varBitVecToBytes hpair hvalid⟩

/-- **Non-vacuity on `Digest n = BitVec (n + 1)`**: the constant-zero `BitVec (n + 1)` hash family
breaks `CTSnapshotTransitivitySound` with probability `1` via an explicit uniform PPT breaker. -/
private theorem not_ctSnapshotTransitivitySound_zeroVarBitVec :
    ¬ CTSnapshotTransitivitySound encUnary (fun n => encBitVec (n + 1)) (fun n => PMF.pure n)
        (fun n _ => (0 : BitVec (n + 1))) varBitVecToBytes := by
  let out : ∀ n : ℕ, CTSnapshotTransitivityOutput (BitVec (n + 1)) := fun n =>
    ⟨[[0x01]], [[0x01], [0x02]], [[0x02], [0x02], [0x03]], [0], [0]⟩
  have hok : ∀ n, isCTSnapshotTransitivityBreak (fun _ => (0 : BitVec (n + 1)))
      (varBitVecToBytes n) (out n) = true := fun n => by
    have hlen : ∀ (v : BitVec (n + 1)), (varBitVecToBytes n v).length = n + 1 := fun _ => by
      simp [varBitVecToBytes]
    have hne : ([[0x01]] : List (List UInt8)) ≠ [[0x02], [0x02], [0x03]].take 1 := by decide
    have h12 : verifyConsistency (fun _ => (0 : BitVec (n + 1))) (varBitVecToBytes n) 1 2 0 0 [0] =
        true := by
      simp [verifyConsistency, isPowerOfTwo, foldConsistency, nodeHash, hlen]
    have h23 : verifyConsistency (fun _ => (0 : BitVec (n + 1))) (varBitVecToBytes n) 2 3 0 0 [0] =
        true := by
      simp [verifyConsistency, isPowerOfTwo, foldConsistency, nodeHash, hlen]
    have hm1 : mth (fun _ => (0 : BitVec (n + 1))) (varBitVecToBytes n) [[0x01]] = 0 := by
      simp [mth_singleton, leafHash]
    have hm2 : mth (fun _ => (0 : BitVec (n + 1))) (varBitVecToBytes n) [[0x01], [0x02]] = 0 := by
      rw [mth_of_two_le _ _ (by decide)]
      rfl
    have hm3 : mth (fun _ => (0 : BitVec (n + 1))) (varBitVecToBytes n)
        [[0x02], [0x02], [0x03]] = 0 := by
      rw [mth_of_two_le _ _ (by decide)]
      rfl
    rw [isCTSnapshotTransitivityBreak_eq_true_iff]
    exact ⟨hne,
      by simpa only [out, hm1, hm2, List.length_cons, List.length_nil] using h12,
      by simpa only [out, hm2, hm3, List.length_cons, List.length_nil] using h23⟩
  have hrep : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.replicate (p.2 + 1) false)
      (encProd encUnary encUnary) (encList encBool) :=
    ComputableInPolyTime.replicate
      (ComputableInPolyTime.unary_add' (.snd encUnary encUnary) (.const 1)) (.const false)
  have hzeroBits : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.replicate (p.2 + 1) false)
      (encProd encUnary encUnary) encBits :=
    ComputableInPolyTime.listToBits.comp hrep
  have hlist1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => [List.replicate (p.2 + 1) false])
      (encProd encUnary encUnary) (encList encBits) :=
    ComputableInPolyTime.cons' hzeroBits (.const [])
  have houtBits : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (p.2, (⟨[[0x01]], [[0x01], [0x02]], [[0x02], [0x02], [0x03]],
          [List.replicate (p.2 + 1) false], [List.replicate (p.2 + 1) false]⟩ :
            CTSnapshotTransitivityOutput (List Bool))))
      (encProd encUnary encUnary)
      (encProd encUnary (encCTSnapshotTransitivityOutput (List Bool) encBits)) :=
    (ComputableInPolyTime.snd encUnary encUnary).prod
      (encCTSnapshotTransitivityOutput_mk_polyTime (List Bool) encBits
        (.const [[0x01]]) (.const [[0x01], [0x02]]) (.const [[0x02], [0x02], [0x03]])
        hlist1 hlist1)
  have hPPT : IsPPTOn (encProd encUnary encUnary)
      (Cslib.Encoding.encSigma encUnary fun n =>
        encCTSnapshotTransitivityOutput (BitVec (n + 1)) (encBitVec (n + 1)))
      (fun p => Sigma.mk p.2 <$> pure (out p.2)) :=
    ((houtBits.of_enc_eq
      (encD := Cslib.Encoding.encSigma encUnary fun n =>
        encCTSnapshotTransitivityOutput (BitVec (n + 1)) (encBitVec (n + 1)))
      (g := fun p : ℕ × ℕ => Sigma.mk p.2 (out p.2)) fun p => by
      have h0 : encBitVec (p.2 + 1) 0 = List.replicate (p.2 + 1) false := encBitVec_zero (p.2 + 1)
      simp only [Cslib.Encoding.encSigma_apply, encProd_apply,
        encCTSnapshotTransitivityOutput_apply, encCTSnapshotTransitivityOutputFields, encList_cons,
        encList_nil, h0, encBits_apply, out]).isPPTOn).congr fun _ => by
      simp [pmf_norm]
  intro hInd
  have hneg := Game.Indistinguishable.negligible_succProbability hInd (fun _ d => pure (out d)) hPPT
  exact not_negligible_const one_ne_zero (negligible_of_le hneg fun n => by
    simp only [ctSnapshotTransitivityGame, Game.withSetup, Game.succProbability, pmf_norm, hok n,
      PMF.pure_apply_self, ENNReal.toNNReal_one, le_refl])

example :=
  And.intro all_seven_reductions_varBitVec_satisfiable
    (And.intro (@all_six_reductions_jointly_satisfiable Bool)
      not_ctSnapshotTransitivitySound_zeroVarBitVec)

private noncomputable def constSetup : ℕ → PMF Bool := fun _ => PMF.pure false
private def constHash (_ : Bool) (_ : List Bool) : List UInt8 := [0x00]

private theorem not_game_indistinguishable_of_pure_win {α : Type} {enc : α ↪ List Bool}
    {G : (ℕ → Bool → ProbComp α) → ℕ → Game}
    (adv : ℕ → Bool → ProbComp α)
    (hPPT : IsPPTOn (encProd encUnary encBool) (Cslib.Encoding.encSigma encBool fun _ => enc)
      (fun p => Sigma.mk p.2 <$> adv p.1 p.2))
    (hwin : ∀ n, G adv n = PMF.pure true) :
    ¬ Game.Indistinguishable G (fun _ _ => PMF.pure false)
        (fun a => IsPPTOn (encProd encUnary encBool) (Cslib.Encoding.encSigma encBool fun _ => enc)
          (fun p => Sigma.mk p.2 <$> a p.1 p.2)) := by
  intro hInd
  have hneg := Game.Indistinguishable.negligible_succProbability hInd adv hPPT
  have hone : ∀ n, 1 ≤ Game.succProbability (G adv n) := fun n => by
    rw [Game.succProbability, hwin n, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

private theorem isPPTOn_constSigmaBool {α : Type} (enc : α ↪ List Bool) (a : α) :
    IsPPTOn (encProd encUnary encBool) (Cslib.Encoding.encSigma encBool fun _ => enc)
      (fun p : ℕ × Bool => Sigma.mk p.2 <$> (pure a : ProbComp α)) := by
  have hconst : IsPPTOn (encProd encUnary encBool) enc
      (fun _ : ℕ × Bool => (pure a : ProbComp α)) := by
    ppt
  have hstep : ComputableInPolyTime (fun q : (ℕ × Bool) × α => Sigma.mk q.1.2 q.2)
      (encProd (encProd encUnary encBool) enc) (Cslib.Encoding.encSigma encBool fun _ => enc) :=
    (((ComputableInPolyTime.snd encUnary encBool).comp (.fst _ _)).prod (.snd _ _)).of_enc_eq
      fun _ => rfl
  exact (hconst.map_with (f := fun p b => Sigma.mk p.2 b) hstep).congr fun _ => by
    simp [pmf_norm]

/-- **Non-vacuity of `CTSnapshotTransitivitySound`**: under `constHash`, a constant strict-PPT
breaker wins with probability `1`. -/
private theorem not_ctSnapshotTransitivitySound_constHash :
    ¬ CTSnapshotTransitivitySound encBool (fun _ => encUInt8List) constSetup constHash
        (fun _ => id) := by
  let out : CTSnapshotTransitivityOutput (List UInt8) :=
    ⟨[[0x01]], [[0x01], [0x02]], [[0x02], [0x02], [0x03]], [[0x00]], [[0x00]]⟩
  have hok : isCTSnapshotTransitivityBreak (fun xs => constHash false (encUInt8List xs)) id out =
      true := by
    decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp [ctSnapshotTransitivityGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `CTSnapshotLeafEquivocationFree`**: under `constHash`, a constant strict-PPT
equivocator wins with probability `1`. -/
private theorem not_ctSnapshotLeafEquivocationFree_constHash :
    ¬ CTSnapshotLeafEquivocationFree encBool (fun _ => encUInt8List) constSetup constHash
        (fun _ => id) := by
  let out : CTSnapshotLeafEquivocationOutput (List UInt8) :=
    ⟨[[0x01]], [[0x02]], 0, [0x01], [0x02], [], [], []⟩
  have hok : isCTSnapshotLeafEquivocation (fun xs => constHash false (encUInt8List xs)) id out =
      true := by
    decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp [ctSnapshotLeafEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `CTSTHLeafEquivocationFree`**: under `constHash`, a constant strict-PPT
untrusted-STH equivocator wins `ctSTHLeafEquivocationGame` with probability `1`. -/
private theorem not_ctSTHLeafEquivocationFree_constHash :
    ¬ CTSTHLeafEquivocationFree encBool (fun _ => encUInt8List) constSetup constHash
        (fun _ => id) := by
  let out : CTSTHLeafEquivocationOutput (List UInt8) :=
    ⟨3, 7, 0, [0x00], [0x00], [0x01], [0x02],
      [[0x00], [0x00], [0x00], [0x00]], [[0x00], [0x00]], [[0x00], [0x00], [0x00]]⟩
  have hok : isCTSTHLeafEquivocation (fun xs => constHash false (encUInt8List xs)) id out =
      true := by
    decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp [ctSTHLeafEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `MMRInclusionSound`**: under `constHash`, a constant strict-PPT inclusion
forger wins with probability `1`. -/
private theorem not_mmrInclusionSound_constHash :
    ¬ MMRInclusionSound encBool (fun _ => encUInt8List) constSetup constHash (fun _ => id) := by
  let out : MMRInclusionForgeryOutput (List UInt8) :=
    ⟨[[0x01]], 0, [0x02], ⟨0, [], [⟨0, [0x00]⟩]⟩⟩
  have hok : isMMRInclusionForgery (fun xs => constHash false (encUInt8List xs)) id out = true := by
    decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp [mmrInclusionForgeryGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Non-vacuity of `MMRConsistencySound`**: under `constHash`, a constant strict-PPT consistency
equivocator wins with probability `1`. -/
private theorem not_mmrConsistencySound_constHash :
    ¬ MMRConsistencySound encBool (fun _ => encUInt8List) constSetup constHash (fun _ => id) := by
  let out : MMRConsistencyEquivocationOutput (List UInt8) :=
    ⟨[[0x01]], [[0x02]], ⟨[⟨0, [0x00]⟩], [⟨0, [0x00]⟩], [⟨0, []⟩]⟩⟩
  have hok :
      isMMRConsistencyEquivocation (fun xs => constHash false (encUInt8List xs)) id out = true := by
    decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp [mmrConsistencyEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Necessity of CRHF for `KTDirectoryBinding`**: even with a perfectly unique VRF, under
`constHash` a constant strict-PPT equivocator wins with probability `1`. -/
private theorem not_ktDirectoryBinding_constHash :
    ¬ KTDirectoryBinding encBool (fun _ => encUInt8List) encBool encBool constSetup constHash
        (fun _ => id) 1 (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) := by
  let out : KTDirectoryEquivocationOutput (List UInt8) Bool Bool :=
    ⟨false, [0x01], 0, 1, [0x00], some [0xaa], some [0xbb],
      ⟨[false], false, [0x00], [], [[0x00]]⟩, ⟨[false], false, [0x00], [], [[0x00]]⟩⟩
  have hok : isKTDirectoryEquivocation (fun xs => constHash false (encUInt8List xs)) id 1
      (fun _ => true) trivialUniqueVRF.verify out = true := by decide
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp [ktDirectoryEquivocationGame, Game.withSetup, constSetup, hok, pmf_norm]

/-- **Necessity of VRF uniqueness for `KTDirectoryBinding`**: even under a globally injective hash
(`fun _ x => x`, zero collisions exist!) and fixed-width serialized digests on the receipt path, a
non-unique VRF (`verify _ _ _ _ := true`) lets a constant strict-PPT equivocator win with
probability `1`. -/
private theorem not_ktDirectoryBinding_nonUniqueVRF :
    let tagBytes : List Bool → List UInt8 := fun bits =>
      if bits == encUInt8List (ptLeafInput [0xaa]) then [0x01]
      else if bits == encUInt8List ptEmptyLeafInput then [0x02]
      else if bits == encUInt8List (ptNodeInput id [0x01] [0x02]) then [0x03]
      else if bits == encUInt8List (leafHashInput [0x03]) then [0x04]
      else 0x00 :: (bits.map fun b => if b then 1 else 0)
    ¬ KTDirectoryBinding encBool (fun _ => encBits) encBool encBool constSetup (fun _ x => x)
        (fun _ => tagBytes) 1 (fun _ _ => true) (fun _ _ _ _ _ => true) := by
  intro tagBytes
  let H : Bool → List Bool → List Bool := fun _ x => x
  let tr : SparsePrefixTree := ptInsert 1 .empty [false] [0xaa]
  let rcpt1 : KTLookupReceipt (List Bool) Bool :=
    ktBuildLookupReceipt (byteHash H false) tagBytes 1 [tr] 0 [false] false
  let rcpt2 : KTLookupReceipt (List Bool) Bool :=
    ktBuildLookupReceipt (byteHash H false) tagBytes 1 [tr] 0 [true] false
  let out : KTDirectoryEquivocationOutput (List Bool) Bool Bool :=
    ⟨false, [0x01], 0, 1, ktLogRoot (byteHash H false) tagBytes 1 [tr],
      some [0xaa], none, rcpt1, rcpt2⟩
  have hok : isKTDirectoryEquivocation (fun xs => H false (encUInt8List xs)) tagBytes 1
      (fun _ => true) (fun _ _ _ _ => true) out = true := by
    decide +kernel
  refine not_game_indistinguishable_of_pure_win (fun _ _ => pure out)
    (isPPTOn_constSigmaBool _ out) fun n => ?_
  simp only [ktDirectoryEquivocationGame, Game.withSetup, constSetup, pmf_norm]
  simpa [H, tagBytes] using congrArg PMF.pure hok

example :=
  And.intro not_ctSnapshotTransitivitySound_constHash
    (And.intro not_ctSnapshotLeafEquivocationFree_constHash
      (And.intro not_ctSTHLeafEquivocationFree_constHash
        (And.intro not_mmrInclusionSound_constHash
          (And.intro not_mmrConsistencySound_constHash
            (And.intro not_ktDirectoryBinding_constHash not_ktDirectoryBinding_nonUniqueVRF)))))

-- Positive completeness witness calling `ktVerifyLookup_ktBuildLookupReceipt` on `testHash`.
example :
    ktVerifyLookup testHash id 4 testVRFVerify () [0x10] 2 3 (ktLogRoot testHash id 4 ktEpochs)
      (ptLookup 4 ktEpochs[2] ktIdxA)
      (ktBuildLookupReceipt testHash id 4 ktEpochs 2 ktIdxA ()) = true :=
  ktVerifyLookup_ktBuildLookupReceipt testHash id ⟨3, fun _ => rfl⟩ 4 testVRFVerify () [0x10]
    ktEpochs (epoch := 2) (by decide) ktIdxA () rfl rfl

/-! ### 5. Binary-epoch `KTDirectoryBinding` (`numEpochs = 2 ^ n`) and `dleqKTVerifyLookup` -/

/-- Byte hash keeping the `[0xaa]` and `[0xbb]` branches distinct across all heights `< n` and
colliding into `[0x00]` only at height `n`. -/
private def heightNByteHash (n : ℕ) : List UInt8 → List UInt8
  | 0x11 :: v => v
  | 0x12 :: b :: _ => [b]
  | 0x00 :: rest => if n = 0 then [0x00] else rest
  | 0x01 :: rest => if rest.length ≤ n then rest else [0x00]
  | _ => [0x00]

/-- Bit-string hash family backed by `heightNByteHash`. -/
private def heightNHash (n : ℕ) (bits : List Bool) : List UInt8 :=
  (decUInt8List bits).elim [0x00] (heightNByteHash n)

/-- Equivocation output targeting `numEpochs = 2 ^ n` with an `n`-node inclusion proof. -/
private def expEpochEquivocationOut (n : ℕ) :
    KTDirectoryEquivocationOutput (List UInt8) Bool Bool :=
  let pf := List.replicate n ([0x00] : List UInt8)
  { vrfPK := false, label := [0x01], epoch := 0, numEpochs := 2 ^ n,
    logRoot := [0x00], value₁ := some [0xaa], value₂ := some [0xbb],
    receipt₁ := ⟨[false], false, [0xaa], pf, [[0x00]]⟩,
    receipt₂ := ⟨[false], false, [0xbb], pf, [[0x00]]⟩ }

/-- **Positive binary-encoding PPT witness**: producing a `KTDirectoryEquivocationOutput` with
`numEpochs = 2 ^ n` and `O(log numEpochs) = n` inclusion proof nodes satisfies `IsPPTOn` under the
binary `encNat` epoch encoding (impossible under `encUnary`, where output length is `≥ 2 ^ n`). -/
private theorem isPPTOn_expEpochEquivocator :
    IsPPTOn (encProd encUnary encUnary)
      (Cslib.Encoding.encSigma encUnary fun _ =>
        encKTDirectoryEquivocationOutput (List UInt8) encUInt8List Bool encBool Bool encBool)
      (fun p => Sigma.mk p.2 <$> pure (expEpochEquivocationOut p.1)) := by
  have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ p.1) (encProd encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (.fst encUnary encUnary)
  have hpf : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 ([0x00] : List UInt8))
      (encProd encUnary encUnary) (encList encUInt8List) :=
    ComputableInPolyTime.replicate (.fst encUnary encUnary) (.const [0x00])
  have hr1 : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (⟨[false], false, [0xaa], List.replicate p.1 [0x00], [[0x00]]⟩ :
          KTLookupReceipt (List UInt8) Bool))
      (encProd encUnary encUnary)
      (encKTLookupReceipt (List UInt8) encUInt8List Bool encBool) :=
    encKTLookupReceipt_mk_polyTime (List UInt8) encUInt8List Bool encBool
      (.const [false]) (.const false) (.const [0xaa]) hpf (.const [[0x00]])
  have hr2 : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (⟨[false], false, [0xbb], List.replicate p.1 [0x00], [[0x00]]⟩ :
          KTLookupReceipt (List UInt8) Bool))
      (encProd encUnary encUnary)
      (encKTLookupReceipt (List UInt8) encUInt8List Bool encBool) :=
    encKTLookupReceipt_mk_polyTime (List UInt8) encUInt8List Bool encBool
      (.const [false]) (.const false) (.const [0xbb]) hpf (.const [[0x00]])
  have hout := encKTDirectoryEquivocationOutput_mk_polyTime (List UInt8) encUInt8List Bool encBool
    Bool encBool (.const false) (.const [0x01]) (.const 0) hpow (.const [0x00])
    (.const (some [0xaa])) (.const (some [0xbb])) hr1 hr2
  exact ((((ComputableInPolyTime.snd encUnary encUnary).prod hout).of_enc_eq
    (encD := Cslib.Encoding.encSigma encUnary fun _ =>
      encKTDirectoryEquivocationOutput (List UInt8) encUInt8List Bool encBool Bool encBool)
    (g := fun p : ℕ × ℕ => Sigma.mk p.2 (expEpochEquivocationOut p.1))
    fun _ => rfl).isPPTOn).congr fun _ => by
    simp [pmf_norm]

private theorem foldInclusion_heightNByteHash (n : ℕ) :
    ∀ (k : ℕ) (acc : List UInt8), acc.length + (k + 1) = n + 1 →
      foldInclusion (heightNByteHash n) id 0 (2 ^ (k + 1) - 1) acc
        (List.replicate (k + 1) [0x00]) = some [0x00]
  | 0, acc, hlen => by
    have hacc : ¬ (acc ++ [0x00]).length ≤ n := by grind
    rw [show 2 ^ 1 - 1 = 1 from rfl, List.replicate_succ, List.replicate_zero, foldInclusion]
    simp only [one_ne_zero, ↓reduceIte, Nat.zero_mod, zero_ne_one, or_self,
      show (1 : ℕ) / 2 = 0 from rfl, nodeHash, nodeHashInput, id_eq, heightNByteHash, hacc,
      foldInclusion]
  | k + 1, acc, hlen => by
    have hsn : 2 ^ (k + 2) - 1 ≠ 0 ∧ (2 ^ (k + 2) - 1) / 2 = 2 ^ (k + 1) - 1 := by
      have := Nat.one_le_two_pow (n := k + 1)
      rw [Nat.pow_succ]
      omega
    rw [List.replicate_succ, foldInclusion, ite_eq_right hsn.1,
      ite_eq_right (by omega : ¬ (0 % 2 = 1 ∨ 0 = 2 ^ (k + 2) - 1)), Nat.zero_div, hsn.2]
    simp only [nodeHash, nodeHashInput, id_eq, heightNByteHash,
      show (acc ++ [0x00]).length ≤ n by grind, ↓reduceIte]
    exact foldInclusion_heightNByteHash n k (acc ++ [0x00]) (by grind)

/-- **Negative binary-epoch witness**: under `heightNHash`, whose `[0xaa]` and `[0xbb]` log
branches collide only at height `n`, the `poly(n)`-time adversary `expEpochEquivocationOut` wins
`ktDirectoryEquivocationGame` at `numEpochs = 2 ^ n` with probability `1`, refuting
`KTDirectoryBinding`. -/
example :
    ¬ KTDirectoryBinding encUnary (fun _ => encUInt8List) encBool encBool (fun n => PMF.pure n)
        heightNHash (fun _ => id) 1 (fun _ _ => true) (fun _ => trivialUniqueVRF.verify) := by
  have hbyte (n : ℕ) (xs : List UInt8) : byteHash heightNHash n xs = heightNByteHash n xs := by
    simp only [byteHash, heightNHash, decUInt8List_encUInt8List, Option.elim_some]
  have hinc (n : ℕ) (tag : UInt8) :
      verifyInclusion (byteHash heightNHash n) id 0 (2 ^ n) [tag]
        (List.replicate n [0x00]) [0x00] = true := by
    rw [show byteHash heightNHash n = heightNByteHash n from funext (hbyte n), verifyInclusion,
      ite_eq_right (Nat.not_le.mpr (Nat.two_pow_pos n)), Bool.and_eq_true]
    refine ⟨by simp, ?_⟩
    cases n with
    | zero => simp [leafHash, leafHashInput, heightNByteHash, foldInclusion]
    | succ k =>
      rw [show leafHash (heightNByteHash (k + 1)) [tag] = [tag] by
        simp [leafHash, leafHashInput, heightNByteHash],
        foldInclusion_heightNByteHash (k + 1) k [tag] (Nat.add_comm 1 _)]
      rfl
  have hkt (n : ℕ) (tag : UInt8) :
      ktVerifyLookup (byteHash heightNHash n) id 1 trivialUniqueVRF.verify false [0x01] 0 (2 ^ n)
        [0x00] (some [tag]) ⟨[false], false, [tag], List.replicate n [0x00], [[0x00]]⟩ = true := by
    simp only [ktVerifyLookup, trivialUniqueVRF, hinc n tag, verifyPrefixProof, ptFoldProof,
      ptLeafPreimage, ptLeafInput, ptNodeHash, ptNodeInput, hbyte, heightNByteHash,
      List.length_singleton, List.reverse_cons, List.reverse_nil, List.cons_append,
      List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
      List.all_cons, List.all_nil, Bool.false_eq_true, ↓reduceIte, id_eq, beq_self_eq_true,
      Bool.and_self]
  intro hInd
  have hneg := Game.Indistinguishable.negligible_succProbability hInd
    (fun n _ => pure (expEpochEquivocationOut n)) isPPTOn_expEpochEquivocator
  refine not_negligible_const one_ne_zero (negligible_of_le hneg fun n => ?_)
  have hok : isKTDirectoryEquivocation (fun xs => heightNHash n (encUInt8List xs)) id 1
      (fun _ => true) trivialUniqueVRF.verify (expEpochEquivocationOut n) = true :=
    isKTDirectoryEquivocation_eq_true_iff.mpr
      ⟨rfl, show some ([0xaa] : List UInt8) ≠ some [0xbb] by decide, hkt n 0xaa, hkt n 0xbb⟩
  simp [ktDirectoryEquivocationGame, Game.withSetup, Game.succProbability, hok, pmf_norm]

/-- **Negative superpolynomial binary-size CT STH witness**: under `heightNHash`, a uniform
`poly(n)`-time adversary targeting `size₁ = size₂ = 2 ^ n` with `n`-node inclusion proofs wins
`ctSTHLeafEquivocationGame` with probability `1`, demonstrating that `CTSTHLeafEquivocationFree`
covers exponentially large binary tree sizes without requiring explicit leaf lists. -/
example :
    ¬ CTSTHLeafEquivocationFree encUnary (fun _ => encUInt8List) (fun n => PMF.pure n)
        heightNHash (fun _ => id) := by
  let out : ℕ → CTSTHLeafEquivocationOutput (List UInt8) := fun n =>
    ⟨2 ^ n, 2 ^ n, 0, [0x00], [0x00], [0xaa], [0xbb],
      [], List.replicate n [0x00], List.replicate n [0x00]⟩
  have hbyte (n : ℕ) (xs : List UInt8) : byteHash heightNHash n xs = heightNByteHash n xs := by
    simp only [byteHash, heightNHash, decUInt8List_encUInt8List, Option.elim_some]
  have hinc (n : ℕ) (tag : UInt8) :
      verifyInclusion (byteHash heightNHash n) id 0 (2 ^ n) [tag]
        (List.replicate n [0x00]) [0x00] = true := by
    rw [show byteHash heightNHash n = heightNByteHash n from funext (hbyte n), verifyInclusion,
      ite_eq_right (Nat.not_le.mpr (Nat.two_pow_pos n)), Bool.and_eq_true]
    refine ⟨by simp, ?_⟩
    cases n with
    | zero => simp [leafHash, leafHashInput, heightNByteHash, foldInclusion]
    | succ k =>
      rw [show leafHash (heightNByteHash (k + 1)) [tag] = [tag] by
        simp [leafHash, leafHashInput, heightNByteHash],
        foldInclusion_heightNByteHash (k + 1) k [tag] (Nat.add_comm 1 _)]
      rfl
  have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ p.1) (encProd encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (.fst encUnary encUnary)
  have hpf : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 ([0x00] : List UInt8))
      (encProd encUnary encUnary) (encList encUInt8List) :=
    ComputableInPolyTime.replicate (.fst encUnary encUnary) (.const [0x00])
  have hout := encCTSTHLeafEquivocationOutput_mk_polyTime (List UInt8) encUInt8List
    hpow hpow (.const 0) (.const [0x00]) (.const [0x00]) (.const [0xaa]) (.const [0xbb])
    (.const []) hpf hpf
  have hPPT : IsPPTOn (encProd encUnary encUnary)
      (Cslib.Encoding.encSigma encUnary fun _ =>
        encCTSTHLeafEquivocationOutput (List UInt8) encUInt8List)
      (fun p => Sigma.mk p.2 <$> pure (out p.1)) :=
    ((((ComputableInPolyTime.snd encUnary encUnary).prod hout).of_enc_eq
      (encD := Cslib.Encoding.encSigma encUnary fun _ =>
        encCTSTHLeafEquivocationOutput (List UInt8) encUInt8List)
      (g := fun p : ℕ × ℕ => Sigma.mk p.2 (out p.1)) fun _ => rfl).isPPTOn).congr fun _ => by
      simp [pmf_norm]
  intro hInd
  have hneg := Game.Indistinguishable.negligible_succProbability hInd (fun n _ => pure (out n)) hPPT
  refine not_negligible_const one_ne_zero (negligible_of_le hneg fun n => ?_)
  have hok : isCTSTHLeafEquivocation (fun xs => heightNHash n (encUInt8List xs)) id (out n) =
      true := by
    rw [isCTSTHLeafEquivocation_eq_true_iff]
    exact ⟨Nat.two_pow_pos n, show ([0xaa] : List UInt8) ≠ [0xbb] by decide,
      by simp only [out, verifyConsistency_self _ _ (Nat.two_pow_pos n), List.isEmpty_nil,
        decide_true, Bool.and_self], hinc n 0xaa, hinc n 0xbb⟩
  simp [ctSTHLeafEquivocationGame, Game.withSetup, Game.succProbability, hok, pmf_norm]

/-- Positive word-level `DLEQVRF` completeness witness exercising `dleqKTVerifyLookup`. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {sk : ℕ} (hsk : sk % F.order d ≠ 0)
    {u : F.Carrier d} (hu : u ≠ 0) :
    ProbComp.eval (do
      let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
      let input := F.encode d u
      let (evalOut, cache') ←
        ((dleqVRFEval F.toPrimeOrderGroupFamily id 4 d sk input).runState
          (dleqWordRO 4)).run []
      match evalOut with
      | none => return false
      | some evalOut =>
        let vrfIndex := dleqKTIndex id 4 evalOut.output
        let rcpt := ktBuildLookupReceipt testHash id 4 ktEpochs 2 vrfIndex evalOut
        let (ok, _) ←
          ((dleqKTVerifyLookup F id 4 d testHash id id 4 pk input 2 ktEpochs.length
            (ktLogRoot testHash id 4 ktEpochs)
            (ptLookup 4 ktEpochs[2] rcpt.vrfIndex) rcpt).runState
            (dleqWordRO 4)).run cache'
        return ok) = PMF.pure true :=
  dleqVRF_kt_word_complete F id 4 d testHash id ⟨3, fun _ => rfl⟩ id 4 hsk hu ktEpochs
    (epoch := 2) (by decide) []

/-- Flip the head bit of a nonempty bit list to produce a distinct same-length index. -/
private def flipHeadBit : List Bool → List Bool
  | b :: bs => (!b) :: bs
  | [] => []

/-- **Negative `dleqKTVerifyLookup` index-binding witness**: forging `rcpt.vrfIndex` to
`flipHeadBit (dleqKTIndex id 4 evalOut.output)` still passes `dleqVRFVerify`, `verifyInclusion`,
and `verifyPrefixProof` individually with probability `1`, yet `dleqKTVerifyLookup` rejects the
forged receipt with probability `1`. -/
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {sk : ℕ} (hsk : sk % F.order d ≠ 0)
    {u : F.Carrier d} (hu : u ≠ 0) :
    ProbComp.eval (do
      let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
      let input := F.encode d u
      let (evalOut, cache') ←
        ((dleqVRFEval F.toPrimeOrderGroupFamily id 4 d sk input).runState
          (dleqWordRO 4)).run []
      match evalOut with
      | none => return false
      | some evalOut =>
        let badIdx := flipHeadBit (dleqKTIndex id 4 evalOut.output)
        let rcpt := ktBuildLookupReceipt testHash id 4 ktEpochs 2 badIdx evalOut
        let (vrfOk, _) ←
          ((dleqVRFVerify F id 4 d pk input rcpt.vrfProof.output rcpt.vrfProof.proof).runState
            (dleqWordRO 4)).run cache'
        let logOk := verifyInclusion testHash id 2 ktEpochs.length (id rcpt.epochTreeRoot)
          rcpt.epochLogProof (ktLogRoot testHash id 4 ktEpochs)
        let preOk := verifyPrefixProof testHash id 4 rcpt.vrfIndex
          (ptLookup 4 ktEpochs[2] rcpt.vrfIndex) rcpt.prefixSiblings rcpt.epochTreeRoot
        let (ktOk, _) ←
          ((dleqKTVerifyLookup F id 4 d testHash id id 4 pk input 2 ktEpochs.length
            (ktLogRoot testHash id 4 ktEpochs)
            (ptLookup 4 ktEpochs[2] rcpt.vrfIndex) rcpt).runState
            (dleqWordRO 4)).run cache'
        return vrfOk && logOk && preOk && !ktOk) = PMF.pure true := by
  have hinc : verifyInclusion testHash id 2 ktEpochs.length
      (ptRoot testHash id 4 ktEpochs[2])
      (inclusionProof testHash id (ktEpochRoots testHash id 4 ktEpochs) 2)
      (ktLogRoot testHash id 4 ktEpochs) = true := by
    decide +kernel
  have hflipLen : ∀ bits : List Bool, bits.length = 4 → (flipHeadBit bits).length = 4 := by
    rintro (_ | ⟨b, bs⟩) hlen
    · exact hlen
    · simpa only [flipHeadBit, List.length_cons] using hlen
  have hflipNe : ∀ bits : List Bool, bits.length = 4 → (flipHeadBit bits == bits) = false := by
    rintro (_ | ⟨b, bs⟩) hlen
    · simp at hlen
    · cases b <;> simp [flipHeadBit]
  rw [← dleqVRFVerify_of_eval F id 4 d hsk hu []]
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨evalOut, cache'⟩ => ?_)
  cases evalOut with
  | none => rfl
  | some evalOut =>
    have hidxLen : (dleqKTIndex id 4 evalOut.output).length = 4 := length_dleqKTIndex id 4 _
    have hbadNe : (flipHeadBit (dleqKTIndex id 4 evalOut.output) ==
        dleqKTIndex id 4 evalOut.output) = false := hflipNe _ hidxLen
    have hpre : verifyPrefixProof testHash id 4 (flipHeadBit (dleqKTIndex id 4 evalOut.output))
        (ptLookup 4 ktEpochs[2] (flipHeadBit (dleqKTIndex id 4 evalOut.output)))
        (ptProof testHash id 4 ktEpochs[2] (flipHeadBit (dleqKTIndex id 4 evalOut.output)))
        (ptRoot testHash id 4 ktEpochs[2]) = true :=
      verifyPrefixProof_ptProof testHash id ⟨3, fun _ => rfl⟩ 4 ktEpochs[2] _ (hflipLen _ hidxLen)
    simp only [ktBuildLookupReceipt, show ktEpochs.getD 2 .empty = ktEpochs[2] from rfl,
      hinc, hpre, id_eq, Bool.and_true, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨vrfOk, _⟩ => ?_)
    simp only [dleqKTVerifyLookup, hbadNe, Bool.and_false, Bool.false_and, Bool.not_false,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const,
      Bool.and_true]

end CslibFrontierTests.Crypto.InternetTransparency
