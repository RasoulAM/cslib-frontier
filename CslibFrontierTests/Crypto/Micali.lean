/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Kilian.MicaliConcrete
import CslibFrontierTests.Crypto.MerkleTestHash

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Micali CS Proofs

Consolidates concrete witnesses for `Kilian.Micali`, `Kilian.MicaliSoundness`, and
`Kilian.MicaliRaw`:
1. `merkleVerifyProg` and `micaliVerify` rejection boundaries (flipped leaf/bit, short path,
   out-of-range index, non-digest label, tampered root, dropped repetition, rejected table).
2. Straight-line trace extraction (`trHonest`), colliding-leaf forgery collision extraction
   (`trCollide`), and concrete proof-size (`micaliProofBits = 50`).
3. Raw framed wire acceptance and oversized / malformed raw-proof rejection.
-/

namespace CslibFrontierTests.Crypto.Micali

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MerkleTestHash

private abbrev pHash : List Bool → List Bool := polyHash
private abbrev leaves : List (List Bool) := [[true], [false]]
private abbrev x : List Bool := [true, false]
private def fixedFS : List Bool × List Bool → List (List Bool) := fun _ => [[false], [true]]

/-! ### 1. Oracle-program Merkle & Micali verifier rejection boundaries -/

private def toyVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 5 else 1000]
  verdict := fun x => x.answers == [true]

private abbrev toyOracle := micaliOracle pHash fixedFS
private abbrev honestProof : MicaliProof := micaliProvePure pHash fixedFS toyVerifier x [true, true]

example :
    OracleComp.evalPure pHash (merklePathProg leaves 0) = [pHash [false]] ∧
    OracleComp.evalPure pHash (merklePathProg leaves 1) = [pHash [true]] ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      let path ← merklePathProg leaves 0
      merkleVerifyProg 1 root 0 [false] path) = false ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      merkleVerifyProg 1 root 0 [true] []) = false ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      let path ← merklePathProg leaves 0
      merkleVerifyProg 1 root 2 [true] path) = false ∧
    OracleComp.evalPure pHash (do
      let root ← merkleRootProg leaves
      merkleVerifyProg 1 root 1 [false] [[true]]) = false ∧
    OracleComp.evalPure toyOracle (micaliVerify toyVerifier x honestProof) = true ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x ⟨[], honestProof.response⟩) = false ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x
        ⟨honestProof.root,
          [honestProof.response.getD 0 [],
           [⟨false, ((honestProof.response.getD 1 []).getD 0 ⟨false, []⟩).path⟩]]⟩) = false ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x
        ⟨honestProof.root, [honestProof.response.getD 0 [], [⟨true, []⟩]]⟩) = false ∧
    OracleComp.evalPure toyOracle
      (micaliVerify toyVerifier x ⟨honestProof.root, [honestProof.response.getD 0 []]⟩) = false ∧
    OracleComp.evalPure toyOracle (do
      let proof ← micaliProve toyVerifier x [true, false]
      micaliVerify toyVerifier x proof) = false := by
  decide +kernel

/-! ### 2. Straight-line trace extraction, dual collision extraction, and proof length -/

private def soundVerifier : PCPVerifier (List Bool) where
  coins _ := 1
  queries := fun (_, ρ) => [if ρ.headD false then 1 else 0]
  verdict := fun x => x.answers == [true]

private abbrev honestSoundProof : MicaliProof :=
  micaliProvePure pHash fixedFS soundVerifier x [true, true]

private def openingTrace (hTree : List Bool → List Bool) (proof : MicaliProof) :
    List (List Bool × List Bool) :=
  ((kilianOpenings soundVerifier x (fixedFS (x, proof.root)) proof.response).flatMap
    fun (a, opening) =>
      (merkleInputs (fun _ => hTree) [] [opening.leaf]
        (kilianPosition soundVerifier x a) opening.path).map fun q => (q, hTree q)).eraseDups

private abbrev trHonest : List (List Bool × List Bool) := openingTrace pHash honestSoundProof

private def collideLeafHash (q : List Bool) : List Bool :=
  polyHash <| if q == [true] then [false] else q

private abbrev forgedProof : MicaliProof :=
  ⟨kilianCommit (fun _ => collideLeafHash) soundVerifier [] x [false, false],
   [[⟨true, merklePath (fun _ => collideLeafHash) [] [[false], [false]] 0⟩],
    [⟨true, merklePath (fun _ => collideLeafHash) [] [[false], [false]] 1⟩]]⟩

private abbrev trCollide : List (List Bool × List Bool) :=
  openingTrace collideLeafHash
    (micaliProvePure collideLeafHash fixedFS soundVerifier x [false, false]) ++
    openingTrace collideLeafHash forgedProof

example :
    TraceConsistentWith pHash trHonest ∧
    TraceCollisionFree trHonest ∧
    micaliExtractCompactTable soundVerifier trHonest x honestSoundProof.root = [true, true] ∧
    micaliProofBits honestSoundProof = 50 ∧
    TraceConsistentWith collideLeafHash trCollide ∧
    micaliVerifyPure collideLeafHash fixedFS soundVerifier x forgedProof = true ∧
    micaliExtractCompactTable soundVerifier trCollide x forgedProof.root = [false, false] ∧
    soundVerifier.accepts x
      (micaliExtractProof soundVerifier trCollide x forgedProof.root) [true] = false := by
  decide +kernel

example : ∃ q₁ ∈ trCollide.map Prod.fst, ∃ q₂ ∈ trCollide.map Prod.fst,
    q₁ ≠ q₂ ∧ collideLeafHash q₁ = collideLeafHash q₂ :=
  exists_collision_of_micaliVerifyPure_of_rejects (H := fun _ => collideLeafHash) (k := [])
    (hFS := fixedFS) (V := soundVerifier) (tr := trCollide) (x := x) (proof := forgedProof)
    (ρ := [true]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### 3. Bounded-prefix raw Micali wire verification and oversized rejection -/

private def constTree (_ : List Bool) : List Bool := [false, true]

private abbrev honestRawProof : MicaliProof :=
  micaliProvePure constTree fixedFS toyVerifier x [true, true]

private abbrev honestRawTailMal : List Bool :=
  (delimit (encList encKilianOpening (honestRawProof.response.getD 1 []))).dropLast ++ [true]

private abbrev honestRawWireMal : List Bool :=
  delimit honestRawProof.root ++
    (delimit (encList encKilianOpening (honestRawProof.response.getD 0 [])) ++ honestRawTailMal)

private theorem honestRawWireMal_spec :
    honestRawWireMal ≠ encMicaliProof honestRawProof ∧
    honestRawWireMal.length = (encMicaliProof honestRawProof).length ∧
    micaliHasRootPrefix 2 honestRawWireMal = true ∧
    micaliProofDecoder.decode honestRawWireMal = honestRawProof := by
  have hresp : honestRawProof.response =
      [honestRawProof.response.getD 0 [], honestRawProof.response.getD 1 []] := rfl
  have hframesTail : frames honestRawTailMal =
      [encList encKilianOpening (honestRawProof.response.getD 1 [])] := by
    rw [frames_of_ne_nil (by decide), show undelimit honestRawTailMal =
        encList encKilianOpening (honestRawProof.response.getD 1 []) from by decide,
      show dropDelimited honestRawTailMal = [] from by decide, frames_nil]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [honestRawWireMal]
  refine MicaliProof.ext ?_ ?_
  · simp only [micaliProofDecoder, Decoder.map, Decoder.pair, Decoder.bits, id_eq,
      undelimit_delimit_append]
  · have hdecL (ans : List (MerkleOpening Bool)) :
        (frames (encList encKilianOpening ans)).map kilianOpeningDecoder.decode = ans :=
      (Decoder.list kilianOpeningDecoder).decode_enc ans
    simp only [micaliProofDecoder, kilianResponseDecoder, Decoder.map, Decoder.pair, Decoder.list,
      dropDelimited_delimit_append, frames_delimit_append, hframesTail, List.map_cons,
      List.map_nil, hdecL]
    exact hresp.symm

example :
    let wire := encMicaliProof honestRawProof
    micaliHasRootPrefix 2 wire = true ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x wire = true ∧
    honestRawWireMal ≠ wire ∧ honestRawWireMal.length = wire.length ∧
    micaliHasRootPrefix 2 honestRawWireMal = true ∧
    micaliProofDecoder.decode honestRawWireMal = honestRawProof ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x honestRawWireMal = false ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x
      (wire ++ List.replicate 500 true) = false ∧
    micaliVerifyRawBoundedPure constTree fixedFS toyVerifier 2 2 x
      (List.replicate 500 false) = false := by
  dsimp only
  have hspec := honestRawWireMal_spec
  refine ⟨by decide, ?_, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, ?_, ?_, ?_⟩
  · have hroot : honestRawProof.root.length = 2 := by decide
    rw [micaliVerifyRawBoundedPure_enc_eq_of_root_eq constTree fixedFS toyVerifier (m := 2) _
      hroot rfl (fun ρ hρ => by
        simp only [fixedFS, List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl <;> decide)]
    decide
  · exact micaliVerifyRawBoundedPure_eq_false_of_ne_enc constTree fixedFS toyVerifier
      (hspec.2.2.2 ▸ hspec.1.symm)
  · refine micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt constTree fixedFS toyVerifier
      (σ := 2) (m := 2) (d := 1) (fun _ _ _ => by simp [toyVerifier]) ?_
    rw [List.length_append, List.length_replicate]
    have hlt : micaliMaxProofCap toyVerifier 2 2 1 x < 500 := by decide
    omega
  · refine micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt constTree fixedFS toyVerifier
      (σ := 2) (m := 2) (d := 1) (fun _ _ _ => by simp [toyVerifier]) ?_
    rw [List.length_replicate]
    decide

-- Negative/boundary witness for `micaliVerifyRawBounded`, `micaliVerifyRawWordCore`, and
-- `micaliVerifyRawWord`: the same-length trailing-frame malleation `honestRawWireMal` decodes to
-- `honestRawProof` and passes `micaliHasRootPrefix`, yet all three oracle verifiers reject it with
-- output distribution `PMF.pure false` under any stateful handler.
example {State : Type}
    (oracle : (q : List Bool ⊕ (List Bool × List Bool)) →
      StateT State PMF (MicaliSpec (List Bool) q))
    (woracle : MicaliWordOp × List Bool → StateT State PMF (List Bool)) (s : State) :
    OracleComp.evalPure (micaliOracle constTree fixedFS)
      (micaliVerifyRawBounded toyVerifier 2 2 x (encMicaliProof honestRawProof)) = true ∧
    (OracleComp.runWith oracle (micaliVerifyRawBounded toyVerifier 2 2 x honestRawWireMal) s).map
      Prod.fst = PMF.pure false ∧
    (ProbOracleComp.runWith woracle
      (micaliVerifyRawWordCore toyVerifier encBits 1 (⟨2, 2, x⟩, honestRawWireMal)) s).map
      Prod.fst = PMF.pure false ∧
    (ProbOracleComp.runWith woracle
      (micaliVerifyRawWord toyVerifier encBits 1 1 (⟨2, 2, x⟩, honestRawWireMal)) s).map
      Prod.fst = PMF.pure false := by
  have hne : encMicaliProof (micaliProofDecoder.decode honestRawWireMal) ≠ honestRawWireMal :=
    honestRawWireMal_spec.2.2.2 ▸ honestRawWireMal_spec.1.symm
  refine ⟨?_,
    map_fst_runWith_micaliVerifyRawBounded_of_ne_enc oracle toyVerifier 2 2 x hne s,
    map_fst_runWith_micaliVerifyRawWordCore_of_ne_enc woracle toyVerifier encBits 1 ⟨2, 2, x⟩ hne s,
    map_fst_runWith_micaliVerifyRawWord_of_ne_enc woracle encBits
      (fun _ _ _ => by simp [toyVerifier]) ⟨2, 2, x⟩ hne s⟩
  rw [evalPure_micaliVerifyRawBounded,
    micaliVerifyRawBoundedPure_enc_eq_of_root_eq constTree fixedFS toyVerifier (m := 2) _
      (by decide) rfl (fun ρ hρ => by
        simp only [fixedFS, List.mem_cons, List.not_mem_nil, or_false] at hρ
        rcases hρ with rfl | rfl <;> decide)]
  decide

/-! ### 4. Stateful ROM bisimulation invariant and digest-width boundaries -/

-- Positive witness: `runWith_functionOracle_micaliVerifyRawWord_randomOracle` equates
-- `micaliVerifyRawWord` and `micaliVerifyRawBounded` on `RandomOracle.answer` from `fun _ => none`;
-- boundary: pre-populated oversized (`σ + 1`) or short (`0`) `.inl` digests violate the `= σ`
-- invariant.
example (rawProof : List Bool) :
    ProbOracleComp.runWith
        ((micaliWordCodec encBits).functionOracle
          (RandomOracle.answer (micaliOracleDist toyVerifier 2 2)))
        (micaliVerifyRawWord toyVerifier encBits 1 1 (⟨2, 2, x⟩, rawProof)) (fun _ => none) =
      OracleComp.runWith (RandomOracle.answer (micaliOracleDist toyVerifier 2 2))
        (micaliVerifyRawBounded toyVerifier 2 2 x rawProof) (fun _ => none) ∧
    (∀ w (d' : List Bool),
      (fun _ : List Bool ⊕ (List Bool × List Bool) => none) (.inl w) = some d' →
        d'.length = 1) ∧
    ¬ (∀ w (d' : List Bool),
      (Function.update (fun _ : List Bool ⊕ (List Bool × List Bool) => none) (.inl [])
        (some [true, false])) (.inl w) = some d' → d'.length = 1) ∧
    ¬ (∀ w (d' : List Bool),
      (Function.update (fun _ : List Bool ⊕ (List Bool × List Bool) => none) (.inl [])
        (some [])) (.inl w) = some d' → d'.length = 1) := by
  refine ⟨runWith_functionOracle_micaliVerifyRawWord_randomOracle
      (V := toyVerifier) (enc := encBits) (c := 1) (d := 1) (σ := 2) (m := 2)
      (fun _ => by simp [toyVerifier]) (fun _ _ _ => by simp [toyVerifier])
      x rawProof (fun _ => none) (fun _ _ h => by simp at h),
    fun _ _ h => by simp at h, fun h => ?_, fun h => ?_⟩
  · have heq := h [] [true, false] (by simp)
    simp at heq
  · have heq := h [] [] (by simp)
    simp at heq

/-- Zero-coin 1-query verifier exhibiting the exact-`σ` digest-width behavior at depth `0`. -/
private def zeroCoinVerifier : PCPVerifier Bool where
  coins _ := 0
  queries _ := [0]
  verdict y := y.answers == [true]

/-- Stateful handler returning a length-2 (`σ + 1`) Merkle digest on `.inl` queries and `[[]]` on
`.inr` queries. -/
private noncomputable def oversizedOracle :
    (q : List Bool ⊕ (Bool × List Bool)) → StateT Unit PMF (MicaliSpec Bool q)
  | .inl _, () => PMF.pure ([true, false], ())
  | .inr _, () => PMF.pure ([[]], ())

private abbrev oversizedRawProof : List Bool := encMicaliProof ⟨[true], [[⟨true, []⟩]]⟩

private theorem runWith_oversized_word :
    ProbOracleComp.runWith ((micaliWordCodec encBool).functionOracle oversizedOracle)
        (micaliVerifyRawWord zeroCoinVerifier encBool 0 1 (⟨1, 1, false⟩, oversizedRawProof)) () =
      PMF.pure (false, ()) := by
  have hfacts :
      oversizedRawProof.take (micaliMaxProofCap zeroCoinVerifier 1 1 1 false + 1) =
        oversizedRawProof ∧
      micaliHasRootPrefix 1 oversizedRawProof = true ∧
      undelimit (oversizedRawProof.take 3) = [true] ∧
      ¬ (encList encBits [[]]).length > micaliFSReplyCap encBool 0 1 false ∧
      (encList encBits [[]]).take (micaliFSReplyCap encBool 0 1 false + 1) = encList encBits [[]] ∧
      ¬ oversizedRawProof.length > kilianRawProverCap zeroCoinVerifier [false] false [[]] ∧
      kilianStructValid zeroCoinVerifier false [true] [[]] [[⟨true, []⟩]] = true := by
    decide
  have hdec : micaliProofDecoder.decode oversizedRawProof = ⟨[true], [[⟨true, []⟩]]⟩ :=
    micaliProofDecoder.decode_enc _
  have hfs_q : ((micaliWordCodec encBool).functionOracle oversizedOracle)
      (.fs, encProd encBool encBits (false, [true])) () = PMF.pure (encList encBits [[]], ()) := by
    simpa [micaliWordCodec, oversizedOracle, Functor.map, StateT.map, PMF.pure_bind] using
      congrFun ((micaliWordCodec encBool).functionOracle_encodeQuery oversizedOracle
        (.inr (false, [true]))) ()
  have hmt_q : ((micaliWordCodec encBool).functionOracle oversizedOracle) (.merkle, [true]) () =
      PMF.pure ([true, false], ()) := by
    simpa [micaliWordCodec, oversizedOracle, Functor.map, StateT.map, PMF.pure_bind] using
      congrFun ((micaliWordCodec encBool).functionOracle_encodeQuery oversizedOracle
        (.inl [true])) ()
  rw [micaliVerifyRawWord, hfacts.1, micaliVerifyRawWordCore]
  dsimp only
  rw [hfacts.2.1]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfacts.2.2.1,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hfs_q,
    PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, hfacts.2.2.2.2.1, hfacts.2.2.2.1,
    (Decoder.list Decoder.bits).decode_enc, show zeroCoinVerifier.coins false = 0 from rfl,
    List.length_cons, List.length_nil, beq_self_eq_true, List.all_cons, List.all_nil,
    Bool.and_self, List.replicate_one, hfacts.2.2.2.2.2.1, hdec, hfacts.2.2.2.2.2.2,
    kilianVerifyWord, kilianCheckWord, kilianCheckStructValid,
    show kilianDepth zeroCoinVerifier false = 0 from by decide,
    show kilianPosition zeroCoinVerifier false 0 = 0 from by decide,
    show decide (Nat.clog 2 (0 + 1) ≤ 0) = true from by decide,
    show zeroCoinVerifier.queries (false, []) = [0] from rfl, merkleVerifyWord,
    List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, OracleComp.iterate,
    Nat.pow_zero, Nat.zero_lt_one, and_self, hmt_q, ProbOracleComp.runWith_pure, bind_assoc,
    pure_bind]
  rfl

private theorem runWith_oversized_bounded :
    OracleComp.runWith oversizedOracle
        (micaliVerifyRawBounded zeroCoinVerifier 1 1 false oversizedRawProof) () =
      PMF.pure (false, ()) := by
  have hfacts :
      micaliHasRootPrefix 1 oversizedRawProof = true ∧
      undelimit (oversizedRawProof.take 3) = [true] ∧
      ¬ oversizedRawProof.length > kilianRawProverCap zeroCoinVerifier [false] false [[]] ∧
      kilianStructValid zeroCoinVerifier false [true] [[]] [[⟨true, []⟩]] = true := by
    decide
  have hdec : micaliProofDecoder.decode oversizedRawProof = ⟨[true], [[⟨true, []⟩]]⟩ :=
    micaliProofDecoder.decode_enc _
  rw [micaliVerifyRawBounded]
  dsimp only
  rw [hfacts.1]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfacts.2.1, OracleComp.runWith_bind,
    OracleComp.liftRight_query, OracleComp.runWith_query, oversizedOracle, PMF.pure_bind,
    show zeroCoinVerifier.coins false = 0 from rfl, List.length_cons, List.length_nil,
    beq_self_eq_true, List.all_cons, List.all_nil, Bool.and_self, List.replicate_one, hfacts.2.2.1,
    hdec, hfacts.2.2.2, OracleComp.liftLeft_bind, kilianVerifyProg, kilianCheckProg,
    show kilianDepth zeroCoinVerifier false = 0 from by decide,
    show kilianPosition zeroCoinVerifier false 0 = 0 from by decide,
    show zeroCoinVerifier.queries (false, []) = [0] from rfl, merkleVerifyProg,
    merkleRootOfPathProg, merkleInputsProg, List.zip_cons_cons, List.zip_nil_right,
    List.mapM_cons, List.mapM_nil, List.foldlM_nil, Nat.pow_zero, Nat.zero_lt_one, and_self,
    OracleComp.liftLeft_pure, OracleComp.liftLeft_query, OracleComp.runWith_pure, bind_assoc,
    pure_bind]
  rfl

-- Oversized-digest rejection witness: when an `.inl` Merkle handler returns a `(σ + 1)`-bit digest
-- (`[true, false]` at `σ = 1`), `micaliVerifyRawWord` reads `σ + 1` bits and rejects without
-- silent truncation (`PMF.pure (false, ())`), matching `micaliVerifyRawBounded`.
example :
    ProbOracleComp.runWith ((micaliWordCodec encBool).functionOracle oversizedOracle)
        (micaliVerifyRawWord zeroCoinVerifier encBool 0 1 (⟨1, 1, false⟩, oversizedRawProof)) () =
      PMF.pure (false, ()) ∧
    OracleComp.runWith oversizedOracle
        (micaliVerifyRawBounded zeroCoinVerifier 1 1 false oversizedRawProof) () =
      PMF.pure (false, ()) :=
  ⟨runWith_oversized_word, runWith_oversized_bounded⟩

/-- Stateful handler returning exact 1-bit Merkle digests (`d.length = 1`) while preserving
`s = true` on `.inl` Merkle queries and falsifying state on unqueried `.inr` Fiat-Shamir queries. -/
private noncomputable def exactOneBitOracle :
    (q : List Bool ⊕ (Bool × List Bool)) → StateT Bool PMF (MicaliSpec Bool q)
  | .inl _, s => PMF.pure ([true], s)
  | .inr _, _ => PMF.pure ([[]], false)

-- Positive witness exercising `runWith_merkleVerifyWord_eq` on a handler whose invariant `· = true`
-- holds on `.inl` Merkle queries while failing on unqueried `.inr` Fiat-Shamir queries.
example :
    ProbOracleComp.runWith ((micaliWordCodec encBool).functionOracle exactOneBitOracle)
        (merkleVerifyWord 1 1 [true] 0 [true] [[false]]) true =
      OracleComp.runWith exactOneBitOracle
        (OracleComp.liftLeft (spec₂ := MicaliFSSpec Bool)
          (merkleVerifyProg 1 [true] 0 [true] [[false]])) true :=
  runWith_merkleVerifyWord_eq exactOneBitOracle (enc := encBool) (· = true)
    (fun _ _ _ _ hs hmem => by
      simp only [exactOneBitOracle, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact hmem.2.trans hs)
    (fun _ _ _ _ _ hmem => by
      simp only [exactOneBitOracle, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      simp [hmem.1])
    1 [true] rfl 0 [true] [[false]] rfl true rfl

/-! ### 5. Randomized `ProbOracleComp` provers for Micali soundness -/

/-- A genuinely randomized zero-query `ProbOracleComp` prover flipping a private bit via `unifSpec`
to choose between two candidate proofs (`t_MT = 0, t_FS = 0`). -/
private def randCoinProver : ProbOracleComp (MicaliSpec Bool) (Bool × MicaliProof) := do
  let b ← ProbOracleComp.sample (ProbComp.unifFin 1)
  if b.val == 0 then pure (true, ⟨[false], [[]]⟩) else pure (true, ⟨[true], [[]]⟩)

/-- Randomized zero-query raw prover flipping a private bit via `unifSpec`. -/
private def randRawCoinProver : ProbOracleComp (MicaliSpec Bool) (Bool × List Bool) := do
  let b ← ProbOracleComp.sample (ProbComp.unifFin 1)
  if b.val == 0 then pure (true, encMicaliProof ⟨[false], [[]]⟩)
  else pure (true, encMicaliProof ⟨[true], [[]]⟩)

/-- A randomized prover making one Fiat-Shamir query (cannot fit in budget `0`). -/
private def oneFSQueryProver : ProbOracleComp (MicaliSpec Bool) (Bool × MicaliProof) := do
  let b ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let _ ← ProbOracleComp.query (spec := MicaliSpec Bool) (.inr (true, [b.val == 0]))
  pure (true, ⟨[b.val == 0], [[]]⟩)

-- Positive witness: `micaliSoundness_bound_of_prover_verifier` and `micaliRawSoundness_bound`
-- accept randomized `ProbOracleComp` provers using private `unifSpec` coins at zero oracle cost
-- (`t_MT = 0, t_FS = 0`), with two distinct outputs in support.
example (σ m : ℕ) :
    (true, (⟨[false], [[]]⟩ : MicaliProof)) ∈ randCoinProver.support ∧
    (true, (⟨[true], [[]]⟩ : MicaliProof)) ∈ randCoinProver.support ∧
    micaliSoundnessGame grindVerifier {false} randCoinProver σ m true ≤
      ((0 + 1 : ℕ) : ENNReal) * (1 / 2) ^ m +
        (0 : ENNReal) * ((0 + 1 : ℕ) * ((1 : ENNReal) / 2 ^ σ)) ∧
    micaliRawSoundnessGame grindVerifier {false} randRawCoinProver σ m true ≤
      ((0 + 1 : ℕ) : ENNReal) * (1 / 2) ^ m +
        (0 : ENNReal) * ((0 + 1 : ℕ) * ((1 : ENNReal) / 2 ^ σ)) := by
  have hMT0 : OracleComp.IsCostBounded micaliProbMTCost randCoinProver 0 := by
    refine (ProbOracleComp.isCostBounded_sample micaliMTCost (ProbComp.unifFin 1)).bind (m := 0)
      fun b => ?_
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  have hFS0 : OracleComp.IsCostBounded micaliProbFSCost randCoinProver 0 := by
    refine (ProbOracleComp.isCostBounded_sample micaliFSCost (ProbComp.unifFin 1)).bind (m := 0)
      fun b => ?_
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  have hRawMT0 : OracleComp.IsCostBounded micaliProbMTCost randRawCoinProver 0 := by
    refine (ProbOracleComp.isCostBounded_sample micaliMTCost (ProbComp.unifFin 1)).bind (m := 0)
      fun b => ?_
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  have hRawFS0 : OracleComp.IsCostBounded micaliProbFSCost randRawCoinProver 0 := by
    refine (ProbOracleComp.isCostBounded_sample micaliFSCost (ProbComp.unifFin 1)).bind (m := 0)
      fun b => ?_
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  have hV0 : ∀ x prf, (x, prf) ∈ randCoinProver.support →
      OracleComp.IsCostBounded micaliMTCost (micaliVerify grindVerifier x prf) 0 := by
    intro x prf _
    refine (OracleComp.IsCostBounded.query (spec := MicaliSpec Bool) (cost := micaliMTCost)
      (.inr (x, prf.root))).bind (m := 0) fun ρs => ?_
    have hkv : kilianVerifyProg grindVerifier x prf.root ρs prf.response =
        pure (prf.response.length == ρs.length &&
          (List.map (fun p => p.2.length == 0 && decide (p.1 = [true])) (ρs.zip prf.response)).all
            id) := by
      simp [kilianVerifyProg, kilianCheckProg, grindVerifier]
    rw [hkv, OracleComp.liftLeft_pure]
    exact OracleComp.IsCostBounded.pure _ 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [randCoinProver, ProbOracleComp.sample_unifFin, OracleComp.support]
    exact ⟨_, ⟨(0 : Fin 2), rfl⟩, by simp [OracleComp.supportWith_pure]⟩
  · simp only [randCoinProver, ProbOracleComp.sample_unifFin, OracleComp.support]
    exact ⟨_, ⟨(1 : Fin 2), rfl⟩, by simp [OracleComp.supportWith_pure]⟩
  · simpa using micaliSoundness_bound_of_prover_verifier grindVerifier {false} σ m
      grindVerifier_sound hMT0 hFS0 hV0
  · simpa using micaliRawSoundness_bound grindVerifier {false} σ m 0 grindVerifier_sound
      (fun _ _ _ => by simp [grindVerifier]) hRawMT0 hRawFS0 (q_V := 0) (fun _ _ _ => by simp)

-- Negative/boundary witness: a private coin draw costs `0` Fiat-Shamir queries, whereas issuing
-- one Fiat-Shamir query violates budget `0` (`¬ IsCostBounded micaliProbFSCost oneFSQueryProver 0`)
-- while fitting in budget `1`.
example :
    ¬ OracleComp.IsCostBounded micaliProbFSCost oneFSQueryProver 0 ∧
    OracleComp.IsCostBounded micaliProbFSCost oneFSQueryProver 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold oneFSQueryProver at h
    rw [ProbOracleComp.sample_unifFin] at h
    change OracleComp.IsCostBounded micaliProbFSCost
      (PFunctor.FreeM.liftBind (P := PFunctor.mk _ (unifSpec ⊕ₒ MicaliSpec Bool)) (Sum.inl 1)
        fun (b : Fin 2) =>
          PFunctor.FreeM.liftBind (P := PFunctor.mk _ (unifSpec ⊕ₒ MicaliSpec Bool))
            (Sum.inr (Sum.inr (true, [b.val == 0]))) fun _ =>
              pure (true, ({ root := [b.val == 0], response := [[]] } : MicaliProof))) 0 at h
    rw [OracleComp.IsCostBounded.liftBind_iff] at h
    have h1 := h.2 (0 : Fin 2)
    rw [OracleComp.IsCostBounded.liftBind_iff] at h1
    simp [micaliProbFSCost, micaliFSCost] at h1
  · unfold oneFSQueryProver
    exact (ProbOracleComp.isCostBounded_sample micaliFSCost (ProbComp.unifFin 1)).bind fun b =>
      (ProbOracleComp.isCostBounded_query (spec := MicaliSpec Bool) micaliFSCost
        (.inr (true, [b.val == 0]))).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

/-! ### 6. Exact root width, oracle-reply width, and zero-query prevalidation witnesses -/

/-- Deterministic query-counting interpreter for `FunctionOracleComp MicaliWordOp Bool`. -/
private def runWordCount (replyFn : MicaliWordOp × List Bool → List Bool)
    (comp : FunctionOracleComp MicaliWordOp Bool) : Bool × ℕ :=
  let hUnif : (n : ℕ) → StateM ℕ (Fin (n + 1)) := fun _ => pure 0
  let hExt : MicaliWordOp × List Bool → StateM ℕ (List Bool) := fun req => do
    modify (· + 1)
    return replyFn req
  (OracleComp.interpret (OracleComp.sumHandler hUnif hExt) comp).run 0

/-- Two-query 1-coin PCP verifier for discriminating `kilianCheckWord` and `kilianVerifyWord`
structural prevalidation. -/
private def twoQueryPCP : PCPVerifier Unit where
  coins _ := 1
  queries _ := [0, 1]
  verdict v := v.answers.all id

private abbrev wordRoot4 : List Bool := [true, false, true, false]
private abbrev wordOpen4 : MerkleOpening Bool :=
  ⟨true, List.replicate (kilianDepth twoQueryPCP ()) wordRoot4⟩
private abbrev badSibOpen4 : MerkleOpening Bool :=
  ⟨true, List.replicate (kilianDepth twoQueryPCP ()) []⟩

-- Discriminating kernel-checked witness for `merkleVerifyWord`, `kilianCheckWord`, and
-- `kilianVerifyWord`: positive exact-width acceptance, malformed root/sibling/index/count
-- rejection with zero oracle queries, and rejection of short (`< σ`) and oversized (`> σ`)
-- `.merkle` oracle replies without silent truncation or trailing oracle queries.
example :
    runWordCount (fun _ => wordRoot4)
      (merkleVerifyWord 4 1 wordRoot4 0 [true] [wordRoot4]) = (true, 2) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianCheckWord twoQueryPCP 4 () wordRoot4 [false] [wordOpen4, wordOpen4]) =
      (true, 2 * (kilianDepth twoQueryPCP () + 1)) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianVerifyWord twoQueryPCP 4 () wordRoot4 [[false], [true]]
        [[wordOpen4, wordOpen4], [wordOpen4, wordOpen4]]) =
      (true, 4 * (kilianDepth twoQueryPCP () + 1)) ∧
    runWordCount (fun _ => [])
      (merkleVerifyWord 128 1 [] 0 [true] [[]]) = (false, 0) ∧
    runWordCount (fun _ => [true, false])
      (merkleVerifyWord 4 1 [true, false] 0 [true] [[true, false]]) = (false, 0) ∧
    runWordCount (fun _ => true :: wordRoot4)
      (merkleVerifyWord 4 1 (true :: wordRoot4) 0 [true] [true :: wordRoot4]) = (false, 0) ∧
    runWordCount (fun _ => List.replicate 128 true)
      (merkleVerifyWord 128 4 (List.replicate 128 true) 0 [true] (List.replicate 4 [])) =
      (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (merkleVerifyWord 4 2 wordRoot4 0 [true] [wordRoot4, [true, false]]) = (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (merkleVerifyWord 4 2 wordRoot4 4 [true] [wordRoot4, wordRoot4]) = (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianCheckWord twoQueryPCP 4 () wordRoot4 [false] [wordOpen4]) = (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianCheckWord twoQueryPCP 4 () wordRoot4 [false] [wordOpen4, badSibOpen4]) =
      (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianCheckWord twoQueryPCP 4 () [] [false] [wordOpen4, wordOpen4]) = (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianVerifyWord twoQueryPCP 4 () wordRoot4 [[false], [true]] [[wordOpen4, wordOpen4]]) =
      (false, 0) ∧
    runWordCount (fun _ => wordRoot4)
      (kilianVerifyWord twoQueryPCP 4 () wordRoot4 [[false], [true]]
        [[wordOpen4, wordOpen4], [wordOpen4]]) = (false, 0) ∧
    runWordCount (fun q => if q.2 == [true] then [] else wordRoot4)
      (merkleVerifyWord 4 2 wordRoot4 0 [true] [wordRoot4, wordRoot4]) = (false, 1) ∧
    runWordCount (fun q => if q.2 == [true] then true :: wordRoot4 else wordRoot4)
      (merkleVerifyWord 4 2 wordRoot4 0 [true] [wordRoot4, wordRoot4]) = (false, 1) ∧
    runWordCount (fun _ => wordRoot4 ++ [true])
      (merkleVerifyWord 4 0 wordRoot4 0 [true] []) = (false, 1) ∧
    runWordCount (fun _ => [true, false])
      (merkleVerifyWord 4 0 wordRoot4 0 [true] []) = (false, 1) := by
  decide +kernel

-- Universal zero-query prevalidation witnesses exercising `undelimit_take_encMicaliProof`
-- (for strict `< σ`), `micaliHasRootPrefix_encMicaliProof_iff`,
-- `micaliVerifyRawBounded_eq_pure_false_of_not_rootPrefix`,
-- `micaliVerifyRawWord_eq_pure_false_of_not_rootPrefix`,
-- `merkleVerifyWord_eq_pure_false_of_invalid`, `kilianCheckWord_eq_pure_false_of_invalid`, and
-- `kilianVerifyWord_eq_pure_false_of_invalid`.
example (prf : MicaliProof) (hshort : prf.root.length ≠ 2) :
    Cslib.Encoding.undelimit ((encMicaliProof ⟨[true], []⟩).take (2 * 2 + 1)) = [true] ∧
    micaliHasRootPrefix 2 (encMicaliProof prf) = false ∧
    micaliVerifyRawBounded toyVerifier 2 2 x (encMicaliProof prf) = pure false ∧
    micaliVerifyRawWord toyVerifier encBits 1 1 (⟨2, 2, x⟩, encMicaliProof prf) = pure false ∧
    merkleVerifyWord 128 1 [] 0 [true] [[]] = pure false ∧
    kilianCheckWord twoQueryPCP 4 () wordRoot4 [false] [wordOpen4] = pure false ∧
    kilianVerifyWord twoQueryPCP 4 () wordRoot4 [[false], [true]] [[wordOpen4, wordOpen4]] =
      pure false := by
  have hhas : micaliHasRootPrefix 2 (encMicaliProof prf) = false := by
    rw [micaliHasRootPrefix_encMicaliProof_iff, decide_eq_false hshort]
  refine ⟨undelimit_take_encMicaliProof (σ := 2) ⟨[true], []⟩ (by decide), hhas,
    micaliVerifyRawBounded_eq_pure_false_of_not_rootPrefix toyVerifier 2 2 x hhas,
    micaliVerifyRawWord_eq_pure_false_of_not_rootPrefix toyVerifier encBits 1 1 ⟨2, 2, x⟩ hhas,
    merkleVerifyWord_eq_pure_false_of_invalid (by decide),
    kilianCheckWord_eq_pure_false_of_invalid twoQueryPCP (by decide),
    kilianVerifyWord_eq_pure_false_of_invalid twoQueryPCP (by decide)⟩

end CslibFrontierTests.Crypto.Micali
