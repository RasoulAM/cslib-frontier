/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Protocols.HessIBS.Concrete
import CslibFrontier.Crypto.Protocols.HessIBS.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Word-level Hess IBS and asymptotic EUF-ID-CMA security clients

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.HessIBS.Scheme` and
`CslibFrontier.Crypto.Protocols.HessIBS.Security` over the shared `ZMod p` pairing fixture
`CslibFrontierTests.Crypto.Pairing`:

1. **Concrete word-level Hess IBS execution and encoding boundaries on `ZMod 7`:** exercises
   rejection of non-canonical bit encodings (`[true, false]`) and out-of-range residues
   (`Nat.bits 8` modulo `7`), signing and verification correctness
   (`hessVerifyCheckWord_hessSignCoreWord`), wrong-challenge rejection, and word-level fork key
   extraction (`hessExtractKeyWord_of_fork`).
2. **Non-trivial adaptive `HessIBSForger.IsOraclePPT` witness:** constructs `adaptiveHessForger`,
   which reads `(n, d, mpkWord)` and issues dependent queries across all four channels of
   `HessOracleOp` (`.hashId`, `.extract`, `.sign`, `.hashMsg`), certifying its `IsOraclePPT`
   membership.
3. **Unconditional fixed-group nonvacuity witness:** constructs a zero-query `IsOraclePPT` forger
   `unitChalForger` outputting `([], [], encodeSig P d ⟨0, 1⟩)`, proves its exact winning
   probability in `hessIBSEufIdCmaGame` is `(q - 1) / q ^ 2` for every security parameter `n`
   (since `hessRecoverCommitWord` rejects `qid = 0` and accepts nonzero challenge `v = 1`), and
   derives `not_hessIBSEufIdCma_const : ¬ HessIBSEufIdCma P (fun _ => d)`.
4. **Subgroup, non-identity, nonzero nonce, and nonzero challenge regressions:** exercises honest
   signing and `hessGameFinish` acceptance alongside rejection of order-2 torsion and coset-shifted
   `mpk`/`qid`/`u` words on `cofactor2PairingFamily`, rejection of identity `mpk`/`qid` words
   (together with `hessSetupWord` non-identity support), exclusion of zero signing nonces from
   `hessGameOracle` support, universal rejection of zero challenges (`v = 0` / `[]`), and universal
   rejection of `+ q` shifted and trailing-zero-padded `vWord` encodings across every
   `BiDecodablePairingGroupFamily`.
5. **Public-key fixed-nonce forgery attacks and boundaries on `ZMod 5`:** exercises
   `hessFixedNonceForgeGame` (`CslibFrontier.Crypto.Protocols.HessIBS.Concrete`) on prime order
   `q = 5`, verifying `2`-query `mpk`-independent `hessNonceReuseForger` and `0`-query unbounded
   `hessDlogForger` (`succProbability = 1`, refuting `Game.SuccWithin` even at `qBound = 0`),
   together with blind-signature, zero-hash, and target-query freshness boundaries.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.HessIBSSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.BiDecodablePairingGroupFamily
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HessIBS Cslib.Crypto.Protocols.ROMSignature
open Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### Concrete `ZMod 7` word-level execution and encoding boundaries -/

-- Non-canonical `u` component (`[true, false]` represents `1` with trailing zero) is rejected by
-- `isValidSig`, `decodeSig`, and `hessVerifyCheckWord`, out-of-range scalar (`Nat.bits 8`) is
-- rejected, and non-canonical outer pair framing (`[]`) is rejected by `hessVerifyCheckWord`.
example :
    isValidSig biDecodablePrimePairing.toDecodablePairingGroupFamily d7
        (encWordPair ([true, false], Nat.bits 2)) = false ∧
      isValidSig biDecodablePrimePairing.toDecodablePairingGroupFamily d7
        (encWordPair (Nat.bits 3, Nat.bits 8)) = false ∧
      decodeSig biDecodablePrimePairing.toDecodablePairingGroupFamily d7
        (encWordPair ([true, false], Nat.bits 2)) = none ∧
      hessVerifyCheckWord biDecodablePrimePairing.toDecodablePairingGroupFamily d7
        [] [] = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- Concrete signing + verification + wrong-challenge rejection on `d7`:
-- master secret `s = 3`, identity hash `qid = 2`, nonce `k = 4`, challenge `v = 5`.
example :
    let P := biDecodablePrimePairing
    let mskW := P.G₀.encScalar d7 (3 : ZMod 7)
    let mpkW := P.G₁.encode d7 ((3 : ZMod 7) • P.G₁.generator d7)
    let qidW := P.G₀.encode d7 (2 : ZMod 7)
    let skW := hessExtractWord P.toPairingGroupFamily d7 mskW qidW
    let vW := P.G₀.encScalar d7 (5 : ZMod 7)
    let badVW := P.G₀.encScalar d7 (6 : ZMod 7)
    let sigW := hessSignCoreWord P.toPairingGroupFamily d7 skW 4 vW
    let uv := hessPairDecoder.decode sigW
    hessVerifyCheckWord P.toDecodablePairingGroupFamily d7 sigW vW = true ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d7 sigW badVW = false ∧
      hessRecoverCommitWord P d7 mpkW qidW uv.1 uv.2 =
        some (hessCommitWord P.toPairingGroupFamily d7 4) := by
  have hcomp := hessVerifyCheckWord_hessSignCoreWord biDecodablePrimePairing d7
    (fun _ _ => (5 : ZMod 7)) (by decide : (3 : ZMod 7) ≠ 0) (by decide : (2 : ZMod 7) ≠ 0)
    [] [] 4 (by decide : (5 : ZMod 7) ≠ 0)
  refine ⟨hcomp.2, ?_, hcomp.1⟩
  have hsk := hessExtractWord_encode biDecodablePrimePairing.toPairingGroupFamily d7
    (3 : ZMod 7) (2 : ZMod 7)
  have hsig := hessSignCoreWord_encode biDecodablePrimePairing.toPairingGroupFamily d7
    ((3 : ZMod 7) • (2 : ZMod 7)) 4 (5 : ZMod 7)
  dsimp only
  rw [hsk, hsig, hessVerifyCheckWord_encodeSig]
  simp only [decide_eq_true (by decide : (5 : ZMod (biDecodablePrimePairing.G₀.order d7)) ≠ 0),
    Bool.true_and, Bool.beq_eq_decide_eq, decide_eq_false_iff_not]
  exact fun h => absurd ((biDecodablePrimePairing.G₀.encScalar d7).injective h) (by decide)

-- Concrete fork key extraction on `d7`: two valid signatures on the same commitment `(k = 4)`
-- with distinct challenges `v₁ = 5`, `v₂ = 2` recover `s • qid = 3 * 2 = 6 (mod 7)`.
example :
    let P := biDecodablePrimePairing
    let s : ZMod 7 := 3
    let qid : ZMod 7 := 2
    let skW := hessExtractWord P.toPairingGroupFamily d7 (P.G₀.encScalar d7 s) (P.G₀.encode d7 qid)
    let sig₁ := hessSignCoreWord P.toPairingGroupFamily d7 skW 4 (P.G₀.encScalar d7 5)
    let sig₂ := hessSignCoreWord P.toPairingGroupFamily d7 skW 4 (P.G₀.encScalar d7 2)
    let uv₁ := hessPairDecoder.decode sig₁
    let uv₂ := hessPairDecoder.decode sig₂
    hessExtractKeyWord P.toPairingGroupFamily d7 uv₁.1 uv₁.2 uv₂.1 uv₂.2 =
      P.G₀.encode d7 (s • qid) := by
  have h1 := hessVerifyCheckWord_hessSignCoreWord biDecodablePrimePairing d7
    (fun _ _ => (5 : ZMod 7)) (by decide : (3 : ZMod 7) ≠ 0) (by decide : (2 : ZMod 7) ≠ 0)
    [] [] 4 (by decide : (5 : ZMod 7) ≠ 0)
  have h2 := hessVerifyCheckWord_hessSignCoreWord biDecodablePrimePairing d7
    (fun _ _ => (2 : ZMod 7)) (by decide : (3 : ZMod 7) ≠ 0) (by decide : (2 : ZMod 7) ≠ 0)
    [] [] 4 (by decide : (2 : ZMod 7) ≠ 0)
  exact hessExtractKeyWord_of_fork biDecodablePrimePairing d7 (by decide : (3 : ZMod 7) ≠ 0)
    (by decide : (2 : ZMod 7) ≠ 0) h1.2 h2.2 (h1.1.trans h2.1.symm)
    (by decide : (5 : ZMod 7) ≠ 2)

/-! ### Non-trivial adaptive `HessIBSForger.IsOraclePPT` witness -/

/-- Adaptive word-level Hess IBS forger that reads `(n, d, mpkWord)` and issues dependent queries
across all four channels of `HessOracleOp` (`.hashId`, `.extract`, `.sign`, `.hashMsg`). -/
private def adaptiveHessForger (P : PairingGroupFamily) : HessIBSForger P :=
  fun n d mpkWord => do
    let id₁ := List.take (n + 1) mpkWord
    let qid ← List.take 4 <$> ProbOracleComp.query (.hashId, id₁)
    let sk ← List.take 4 <$> ProbOracleComp.query (.extract, qid)
    let sig ← List.take 4 <$> ProbOracleComp.query (.sign, encWordPair (qid, sk))
    let chal ← List.take 4 <$>
      ProbOracleComp.query (.hashMsg, encodeHashPoint id₁ sig (P.G₀.encode d 0))
    return (sig, chal, encWordPair (P.G₀.encode d 0, []))

private theorem isOraclePPT_adaptiveHessForger (P : PairingGroupFamily) :
    (adaptiveHessForger P).IsOraclePPT := by
  unfold HessIBSForger.IsOraclePPT
  realize_ppt [adaptiveHessForger, encodeHashPoint, encHessInput, encWordTriple, encWordPair]

/-! ### Unconditional fixed-group nonvacuity witness for `HessIBSEufIdCma` -/

/-- Zero-query forger that guesses the fixed nonzero-challenge signature `⟨0, 1⟩` on empty
identity and message. Because `hessGameFinish` rejects `qid = 0` and otherwise recovers `rWord`
from `⟨0, 1⟩` and checks `1 = H₂([], [], rWord)`, it wins with exact probability `(q - 1) / q ^ 2`
in any group of prime order `q`. -/
private def unitChalForger (P : PairingGroupFamily) : HessIBSForger P :=
  fun _ d _ => pure ([], [], encodeSig P d ⟨0, 1⟩)

private theorem isOraclePPT_unitChalForger (P : PairingGroupFamily) :
    (unitChalForger P).IsOraclePPT := by
  have hppt : IsOraclePPTOn (encHessInput P) encWordTriple
      (fun x : ℕ × P.G₀.Desc × List Bool =>
        (pure ([], [], encWordPair (P.G₀.encode x.2.1 0, [true])) :
          FunctionOracleComp HessOracleOp (List Bool × List Bool × List Bool))) := by
    realize_ppt [encHessInput, encWordTriple, encWordPair]
  unfold HessIBSForger.IsOraclePPT
  convert hppt using 1
  funext x
  have : Fact (P.G₀.order x.2.1).Prime := ⟨P.G₀.prime_order x.2.1⟩
  simp only [unitChalForger, encodeSig, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_one]
  rfl

private theorem succProbability_hessIBSEufIdCmaGame_unitChalForger
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    Game.succProbability
        (hessIBSEufIdCmaGame P n d (unitChalForger P.toPairingGroupFamily)) =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d :=
    Nat.card_eq_fintype_card.symm.trans (P.G₀.card_carrier d)
  let inner : PMF Bool := (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun qid =>
    if qid = 0 then PMF.pure false
    else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v => PMF.pure (decide (v = 1))
  have hgame : hessIBSEufIdCmaGame P n d (unitChalForger P.toPairingGroupFamily) = inner := by
    rw [hessIBSEufIdCmaGame, ← PMF.bind_const (ProbComp.eval (hessSetupWord _ n d)) inner]
    ext b
    simp only [PMF.bind_apply]
    refine tsum_congr fun keys => ?_
    by_cases hkeys : keys ∈ (ProbComp.eval (hessSetupWord P.toPairingGroupFamily n d)).support
    · congr 1
      obtain ⟨(s : ZMod (P.G₀.order d)), hs, hmpk, _⟩ :=
        P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hkeys
      have hmpkNe : s • P.G₁.generator d ≠ 0 := fun h0 =>
        hs (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))
      refine congrFun (congrArg DFunLike.coe ?_) b
      simp only [unitChalForger, ProbOracleComp.runWith_pure, hessGameFinish,
        hessPairDecoder_decode_encodeSig, ROMSignature.oracle, Cslib.memoize, List.lookup,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, inner]
      refine congrArg (PMF.bind _) (funext fun qid => ?_)
      rcases eq_or_ne qid 0 with rfl | hqid
      · simp only [hessRecoverCommitWord, bne_self_eq_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
      · rw [hmpk, hessRecoverCommitWord_encode P d (s • P.G₁.generator d) qid 0 1 hmpkNe hqid
          one_ne_zero]
        simp only [hqid, ↓reduceIte, List.contains_nil, Bool.not_false, Bool.and_true,
          hessVerifyCheckWord_encodeSig, decide_eq_true one_ne_zero, Bool.true_and,
          Bool.beq_eq_decide_eq, (P.G₀.encScalar d).injective.eq_iff, eq_comm]
    · simp only [PMF.mem_support_iff, not_not] at hkeys
      rw [hkeys, zero_mul, zero_mul]
  rw [hgame, Game.succProbability, PMF.bind_apply, tsum_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : P.G₀.Carrier d))]
  simp only [↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero, zero_add]
  rw [Finset.sum_congr rfl (g := fun _ => (P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹)
      fun _ hmem => by
        simp only [(Finset.mem_erase.mp hmem).1, ↓reduceIte, PMF.bind_pure_decide_eq_apply_true',
          PMF.uniformOfFintype_apply, hcard, ZMod.card],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
    nsmul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast, sq, div_eq_mul_inv, mul_inv]

/-- **Unconditional nonvacuity of `HessIBSEufIdCma`**: no constant fixed-group instantiation
`fun _ => d` can satisfy `HessIBSEufIdCma`, since `unitChalForger` wins with constant probability
`(q - 1) / q ^ 2 > 0`. -/
theorem not_hessIBSEufIdCma_const (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    ¬ HessIBSEufIdCma P (fun _ => d) := by
  intro hsec
  have hq : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hneg := hsec (unitChalForger P.toPairingGroupFamily)
    (isOraclePPT_unitChalForger P.toPairingGroupFamily)
  simp only [succProbability_hessIBSEufIdCmaGame_unitChalForger] at hneg
  exact not_negligible_const
    (div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))) hneg

/-! ### Subgroup, non-identity, and canonical scalar regressions -/

-- Positive baseline on `cofactor2PairingFamily`: honest nonzero `mpk`/`qid`/`v` and canonical
-- `hessSignCoreWord` recover `some (hessCommitWord ...)`, pass `hessVerifyCheckWord`, and pass
-- `hessGameFinish` with exact probability `1` when `H₁`/`H₂` caches match.
example (d : Cofactor2OddPrime) {s qid : ZMod d.val} (hs : s ≠ 0) (hqid : qid ≠ 0)
    (k : ℕ) {v : ZMod d.val} (hv : v ≠ 0) (idStar msgStar : List Bool) :
    haveI : NeZero d.val := ⟨d.property.1.ne_zero⟩
    let P := cofactor2PairingFamily
    let mpkW := P.G₁.encode d (s • P.G₁.generator d)
    let qidW := P.G₀.encode d qid
    let skW := hessExtractWord P.toPairingGroupFamily d (P.G₀.encScalar d s) qidW
    let sigW := hessSignCoreWord P.toPairingGroupFamily d skW k (P.G₀.encScalar d v)
    let uv := hessPairDecoder.decode sigW
    let rW := hessCommitWord P.toPairingGroupFamily d k
    let st : HessGameState P.toPairingGroupFamily d :=
      { h1Cache := [(idStar, qid)]
        h2Cache := [(encodeHashPoint idStar msgStar rW, v)]
        extracted := []
        signed := [] }
    hessRecoverCommitWord P d mpkW qidW uv.1 uv.2 = some rW ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d sigW (P.G₀.encScalar d v) = true ∧
      hessGameFinish P d mpkW ((idStar, msgStar, sigW), st) = PMF.pure true := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  have hcomp := hessVerifyCheckWord_hessSignCoreWord cofactor2PairingFamily d
    (fun _ _ => v) hs hqid idStar msgStar k hv
  dsimp only [Params.mpk, toParams] at hcomp
  refine ⟨hcomp.1, hcomp.2, ?_⟩
  dsimp only
  simp only [hessGameFinish, ROMSignature.oracle, Cslib.memoize, List.lookup, beq_self_eq_true,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hcomp.1, hcomp.2,
    List.contains_nil, Bool.not_false, Bool.and_true]

-- Order-2 torsion `mpkWord` and coset-shifted non-subgroup `mpkWord` on `cofactor2PairingFamily`
-- are rejected by both `hessRecoverCommitWord` and `hessGameFinish`, blocking torsion key forgery
-- and cross-key substitution.
example (d : Cofactor2OddPrime) (mpk : ZMod d.val) (qidW uW vW : List Bool)
    (out : (List Bool × List Bool × List Bool) ×
      HessGameState cofactor2PairingFamily.toPairingGroupFamily d) :
    haveI : NeZero d.val := ⟨d.property.1.ne_zero⟩
    hessRecoverCommitWord cofactor2PairingFamily d (cofactor2TorsionWord d) qidW uW vW = none ∧
      hessGameFinish cofactor2PairingFamily d (cofactor2TorsionWord d) out = PMF.pure false ∧
      hessRecoverCommitWord cofactor2PairingFamily d (cofactor2ShiftedWord d mpk) qidW uW vW =
        none ∧
      hessGameFinish cofactor2PairingFamily d (cofactor2ShiftedWord d mpk) out =
        PMF.pure false := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  have ht : cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false :=
    (cofactor2TorsionWord_spec d).2
  have hs : cofactor2PairingFamily.isElem₁ (d, cofactor2ShiftedWord d mpk) = false :=
    (cofactor2ShiftedWord_spec d mpk).2
  have hrecT : ∀ q u v,
      hessRecoverCommitWord cofactor2PairingFamily d (cofactor2TorsionWord d) q u v = none := by
    intro q u v
    simp only [hessRecoverCommitWord, ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hrecS : ∀ q u v,
      hessRecoverCommitWord cofactor2PairingFamily d (cofactor2ShiftedWord d mpk) q u v = none := by
    intro q u v
    simp only [hessRecoverCommitWord, hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases out with ⟨⟨idStar, msgStar, sigStar⟩, st⟩
  refine ⟨hrecT qidW uW vW, ?_, hrecS qidW uW vW, ?_⟩
  · simp only [hessGameFinish, hrecT, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_const]
  · simp only [hessGameFinish, hrecS, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_const]

-- Non-subgroup `qidWord` and `uWord` on `cofactor2PairingFamily` (order-2 torsion and coset shift)
-- are rejected by `hessRecoverCommitWord`, `hessVerifyCheckWord`, and `hessGameFinish`.
example (d : Cofactor2OddPrime) (mpk qid u : ZMod d.val)
    (mpkW qidW uW vW h2W idStar msgStar : List Bool)
    (st : HessGameState cofactor2PairingFamily.toPairingGroupFamily d) :
    haveI : NeZero d.val := ⟨d.property.1.ne_zero⟩
    let P := cofactor2PairingFamily
    hessRecoverCommitWord P d (P.G₁.encode d mpk) (cofactor2TorsionWord d) uW vW = none ∧
      hessRecoverCommitWord P d (P.G₁.encode d mpk) (cofactor2ShiftedWord d qid) uW vW = none ∧
      hessRecoverCommitWord P d mpkW qidW (cofactor2TorsionWord d) vW = none ∧
      hessRecoverCommitWord P d mpkW qidW (cofactor2ShiftedWord d u) vW = none ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d
        (encWordPair (cofactor2TorsionWord d, vW)) h2W = false ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d
        (encWordPair (cofactor2ShiftedWord d u, vW)) h2W = false ∧
      hessGameFinish P d mpkW
        ((idStar, msgStar, encWordPair (cofactor2TorsionWord d, vW)), st) = PMF.pure false := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  have ht : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false :=
    (cofactor2TorsionWord_spec d).2
  have hsq : cofactor2PairingFamily.isElem₀ (d, cofactor2ShiftedWord d qid) = false :=
    (cofactor2ShiftedWord_spec d qid).2
  have hsu : cofactor2PairingFamily.isElem₀ (d, cofactor2ShiftedWord d u) = false :=
    (cofactor2ShiftedWord_spec d u).2
  have hrecU : ∀ q,
      hessRecoverCommitWord cofactor2PairingFamily d mpkW q (cofactor2TorsionWord d) vW = none := by
    intro q
    simp only [hessRecoverCommitWord, ht, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨?_, ?_, hrecU qidW, ?_, ?_, ?_, ?_⟩
  · simp only [hessRecoverCommitWord, ht, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [hessRecoverCommitWord, hsq, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [hessRecoverCommitWord, hsu, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [hessVerifyCheckWord, hessPairDecoder.decode_enc, ht, Bool.and_false, Bool.false_and]
  · simp only [hessVerifyCheckWord, hessPairDecoder.decode_enc, hsu, Bool.and_false, Bool.false_and]
  · simp only [hessGameFinish, hessPairDecoder.decode_enc, hrecU, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]

-- Universal identity-key / identity-`qid` rejection and `hessSetupWord` non-identity support across
-- every `BiDecodablePairingGroupFamily` (also exercising `hessRecoverCommitWord_eq_some_iff`).
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (mpkW qidW uW vW idStar msgStar sigStar : List Bool)
    (out : (List Bool × List Bool × List Bool) × HessGameState P.toPairingGroupFamily d)
    (st : HessGameState P.toPairingGroupFamily d) :
    (∀ pk sk, (pk, sk) ∈ (ProbComp.eval (hessSetupWord P.toPairingGroupFamily n d)).support →
        pk ≠ P.G₁.encode d 0) ∧
      hessRecoverCommitWord P d (P.G₁.encode d 0) qidW uW vW = none ∧
      hessGameFinish P d (P.G₁.encode d 0) out = PMF.pure false ∧
      hessRecoverCommitWord P d mpkW (P.G₀.encode d 0) uW vW = none ∧
      hessGameFinish P d mpkW
        ((idStar, msgStar, sigStar), { st with h1Cache := (idStar, 0) :: st.h1Cache }) =
        PMF.pure false := by
  have hrec0Mpk : ∀ q u v, hessRecoverCommitWord P d (P.G₁.encode d 0) q u v = none := by
    intro q u v
    cases h : hessRecoverCommitWord P d (P.G₁.encode d 0) q u v with
    | none => rfl
    | some rW =>
      obtain ⟨mpk, _, _, _, hmpk0, _, _, hmpkEnc, _⟩ :=
        (hessRecoverCommitWord_eq_some_iff P d _ _ _ _ _).mp h
      exact absurd (P.G₁.encode_injective d hmpkEnc).symm hmpk0
  have hrec0Qid : ∀ u v, hessRecoverCommitWord P d mpkW (P.G₀.encode d 0) u v = none := by
    intro u v
    cases h : hessRecoverCommitWord P d mpkW (P.G₀.encode d 0) u v with
    | none => rfl
    | some rW =>
      obtain ⟨_, qid, _, _, _, hqid0, _, _, hqidEnc, _⟩ :=
        (hessRecoverCommitWord_eq_some_iff P d _ _ _ _ _).mp h
      exact absurd (P.G₀.encode_injective d hqidEnc).symm hqid0
  rcases out with ⟨⟨idOut, msgOut, sigOut⟩, stOut⟩
  refine ⟨?_, hrec0Mpk qidW uW vW, ?_, hrec0Qid uW vW, ?_⟩
  · intro pk sk hmem h0
    obtain ⟨s, hs, hpk, _⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hmem
    let s' : ZMod (P.G₀.order d) := s
    have hs0 : s' • P.G₁.generator d = 0 := P.G₁.encode_injective d (hpk.symm.trans h0)
    exact hs (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using hs0))
  · simp only [hessGameFinish, hrec0Mpk, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_const]
  · simp only [hessGameFinish, ROMSignature.oracle, Cslib.memoize, List.lookup, beq_self_eq_true,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hrec0Qid]

-- Universal non-canonical scalar `vWord` rejection (`+ q` shift and trailing-zero padding) across
-- every `BiDecodablePairingGroupFamily` in `hessRecoverCommitWord`, `hessVerifyCheckWord`, and
-- `hessGameFinish` (also exercising `hessVerifyCheckWord_eq_true_iff`).
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (mpkW qidW uW idStar msgStar : List Bool) (u : P.G₀.Carrier d) (v : ZMod (P.G₀.order d))
    (st : HessGameState P.toPairingGroupFamily d) :
    let vShift := (v.val + P.G₀.order d).bits
    let vPad := P.G₀.encScalar d v ++ [false]
    hessRecoverCommitWord P d mpkW qidW uW vShift = none ∧
      hessRecoverCommitWord P d mpkW qidW uW vPad = none ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d
        (encWordPair (P.G₀.encode d u, vShift)) vShift = false ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d
        (encWordPair (P.G₀.encode d u, vPad)) vPad = false ∧
      hessGameFinish P d mpkW ((idStar, msgStar, encWordPair (uW, vShift)), st) = PMF.pure false ∧
      hessGameFinish P d mpkW ((idStar, msgStar, encWordPair (uW, vPad)), st) =
        PMF.pure false := by
  have hshift : P.G₀.isScalarWord d (v.val + P.G₀.order d).bits = false :=
    P.G₀.isScalarWord_of_le_ofBits d (by simp only [ofBits_bits]; omega)
  have hpad : P.G₀.isScalarWord d (P.G₀.encScalar d v ++ [false]) = false :=
    P.G₀.isScalarWord_append_false d (P.G₀.encScalar d v)
  have hrecShift : ∀ q,
      hessRecoverCommitWord P d mpkW q uW (v.val + P.G₀.order d).bits = none := by
    intro q
    simp only [hessRecoverCommitWord, hshift, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  have hrecPad : ∀ q,
      hessRecoverCommitWord P d mpkW q uW (P.G₀.encScalar d v ++ [false]) = none := by
    intro q
    simp only [hessRecoverCommitWord, hpad, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨hrecShift qidW, hrecPad qidW, ?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, v', _, _, hv'⟩ :=
      (hessVerifyCheckWord_eq_true_iff P.toDecodablePairingGroupFamily d _ _).mp h
    have ht := P.G₀.isScalarWord_encScalar d v'
    rw [← hv', hshift] at ht
    cases ht
  · rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, v', _, _, hv'⟩ :=
      (hessVerifyCheckWord_eq_true_iff P.toDecodablePairingGroupFamily d _ _).mp h
    have ht := P.G₀.isScalarWord_encScalar d v'
    rw [← hv', hpad] at ht
    cases ht
  · simp only [hessGameFinish, hessPairDecoder.decode_enc, hrecShift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]
  · simp only [hessGameFinish, hessPairDecoder.decode_enc, hrecPad, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]

-- Universal zero-challenge (`v = 0` / `[]`) rejection across every
-- `BiDecodablePairingGroupFamily` in `hessRecoverCommitWord`, `hessVerifyCheckWord`,
-- `hessGameFinish`, and `hessIBSEufIdCmaGame`.
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (mpkW qidW uW sigW h2W idStar msgStar : List Bool) (u : P.G₀.Carrier d)
    (st : HessGameState P.toPairingGroupFamily d) :
    hessRecoverCommitWord P d mpkW qidW uW (P.G₀.encScalar d 0) = none ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d
        (encodeSig P.toPairingGroupFamily d ⟨u, 0⟩) h2W = false ∧
      hessVerifyCheckWord P.toDecodablePairingGroupFamily d sigW (P.G₀.encScalar d 0) = false ∧
      hessGameFinish P d mpkW
        ((idStar, msgStar, encodeSig P.toPairingGroupFamily d ⟨u, 0⟩), st) = PMF.pure false ∧
      Game.succProbability (hessIBSEufIdCmaGame P n d
        (fun _ d' _ => pure ([], [], encodeSig P.toPairingGroupFamily d' ⟨0, 0⟩))) =
        0 := by
  have h0 : P.G₀.encScalar d 0 = [] := by
    have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ZMod.val_zero, show (0 : ℕ).bits = [] from rfl]
  have hrec0 : ∀ m q w, hessRecoverCommitWord P d m q w (P.G₀.encScalar d 0) = none := by
    intro m q w
    simp only [hessRecoverCommitWord, h0, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨hrec0 mpkW qidW uW, ?_, ?_, ?_, ?_⟩
  · simp only [hessVerifyCheckWord_encodeSig, ne_eq, not_true_eq_false, decide_false,
      Bool.false_and]
  · rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, v', hv', _, hvEq⟩ :=
      (hessVerifyCheckWord_eq_true_iff P.toDecodablePairingGroupFamily d _ _).mp h
    exact hv' ((P.G₀.encScalar d).injective hvEq).symm
  · simp only [hessGameFinish, hessPairDecoder_decode_encodeSig, hrec0, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]
  · have hfalse : hessIBSEufIdCmaGame P n d
        (fun _ d' _ => pure ([], [], encodeSig P.toPairingGroupFamily d' ⟨0, 0⟩)) =
        PMF.pure false := by
      simp only [hessIBSEufIdCmaGame, ProbOracleComp.runWith_pure, hessGameFinish,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        hessPairDecoder_decode_encodeSig, hrec0, PMF.bind_const]
    rw [hfalse]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero]

-- Universal nonzero signing-nonce regression: `hessGameOracle` draws signing nonces via
-- `P.G₀.sampleNonzeroExp n d`, so `k = 0` is excluded from support and no signing response with
-- nonzero challenge `v` satisfies `v⁻¹ • u = s • qid`.
example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) {v : ZMod (P.G₀.order d)} (hv : v ≠ 0)
    (id msg : List Bool) (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (ext : List (List Bool)) (signed : List (List Bool × List Bool)) :
    let st₀ : HessGameState P d := ⟨[(id, qid)], h2Cache, ext, signed⟩
    ∀ sigW st',
      (sigW, st') ∈ (hessGameOracle P n d (P.G₀.encScalar d s)
        (.sign, encWordPair (id, msg)) st₀).support →
      (hessPairDecoder.decode sigW).2 = P.G₀.encScalar d v →
      P.G₀.smul (d, BinaryGcd.modInv v.val (P.G₀.order d), (hessPairDecoder.decode sigW).1) ≠
        P.G₀.encode d (s • qid) := by
  intro st₀ sigW st' hmem hvEq hleak
  have hprime := P.G₀.prime_order d
  have : Fact (P.G₀.order d).Prime := ⟨hprime⟩
  have hinv : (BinaryGcd.modInv v.val (P.G₀.order d) : ZMod (P.G₀.order d)) = v⁻¹ := by
    simpa only [ZMod.natCast_zmod_val] using
      BinaryGcd.natCast_modInv_eq_inv_of_prime hprime (ZMod.val_pos.mpr hv) v.val_lt
  simp only [hessGameOracle, hessPairDecoder.decode_enc, ROMSignature.oracle, Cslib.memoize, st₀,
    List.lookup, beq_self_eq_true, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨k, hk, ⟨v', h2'⟩, _, hpair⟩ := hmem
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  rw [hessExtractWord_encode, hessSignCoreWord_encode, hessPairDecoder_decode_encodeSig]
    at hvEq hleak
  obtain rfl : v = v' := ((P.G₀.encScalar d).injective hvEq).symm
  rw [P.G₀.smul_encode, hinv] at hleak
  have hsk := P.G₀.encode_injective d hleak
  have hk0 : (k : ZMod (P.G₀.order d)) • P.G₀.generator d = 0 := by
    have hmul := congrArg (v • ·) hsk
    simp only [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hv, one_mul, add_eq_left] at hmul
    exact hmul
  exact P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hk
    (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using hk0))

/-! ### Concrete `ZMod 5` public-key fixed-nonce forgery attacks and boundaries -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def hess5 : Params 5 (ZMod 5) (ZMod 5) (ZMod 5) :=
  { p₁ := 1
    g₂ := 1
    pair := LinearMap.mul (ZMod 5) (ZMod 5) }

private def hash5 (m r : ZMod 5) : ZMod 5 :=
  if m = 0 then (if r = 0 then 1 else r) else m + r

-- Positive 2-query witness on `q = 5`: `fun _ => hessNonceReuseForger hess5 hash5 1 2 0 0`
-- wins the public-key `hessFixedNonceForgeGame` with probability `1` without reading `mpk`,
-- refuting `Game.SuccWithin` over the `mpk`-oblivious 2-query class against `ε = 2 / 5 < 1`.
example :
    Game.succProbability
        (hessFixedNonceForgeGame hess5 hash5 1 0
          (fun _ => hessNonceReuseForger hess5 hash5 1 2 0 0) 0) = 1 ∧
      ¬ Game.SuccWithin
        (hessFixedNonceForgeGame hess5 hash5 1 0)
        (fun (_ : ℕ) (_ : Unit) adv =>
          ∃ p, adv = (fun _ => p) ∧ p.IsQueryBounded 2 ∧ p.QueriesSatisfy (· ≠ 0))
        (fun _ _ => (2 : ℝ≥0) / 5) := by
  have hm₁ : (1 : ZMod 5) ≠ 0 := by decide
  have hm₂ : (2 : ZMod 5) ≠ 0 := by decide
  have hv : ∀ k : ZMod 5, hash5 1 (hess5.commit k) ≠ hash5 2 (hess5.commit k) := by decide
  refine ⟨?_, not_hessFixedNonceForge_succWithin hess5 hash5 1 hm₁ hm₂ 0 hv (n := 0) (r := ())
    ⟨hessNonceReuseForger hess5 hash5 1 2 0 0, rfl,
      isQueryBounded_hessNonceReuseForger hess5 hash5 1 2 0 0,
      queriesSatisfy_hessNonceReuseForger hess5 hash5 hm₁ hm₂ 0⟩
    (by norm_num)⟩
  rw [hessFixedNonceForgeGame_forger_eq_pure_true hess5 hash5 1 hm₁ hm₂ 0 0 hv]
  simp [Game.succProbability]

-- Unbounded 0-query discrete-log witness on `q = 5`: once `mpk = hess5.mpk s` is passed to `adv`,
-- `hessDlogForger` wins `hessFixedNonceForgeGame` with probability `1` in `0` signing queries,
-- refuting query-only `Game.SuccWithin` even at `qBound = 0` against `ε = 2 / 5 < 1`.
example :
    Game.succProbability
        (hessFixedNonceForgeGame hess5 hash5 1 0 (hessDlogForger hess5 hash5 1 0 0) 0) = 1 ∧
      ¬ Game.SuccWithin
        (hessFixedNonceForgeGame hess5 hash5 1 0)
        (fun (_ : ℕ) (_ : Unit) adv =>
          ∀ mpk, (adv mpk).IsQueryBounded 0 ∧ (adv mpk).QueriesSatisfy (· ≠ 0))
        (fun _ _ => (2 : ℝ≥0) / 5) := by
  refine ⟨?_, not_hessFixedNonceForge_succWithin_queryOnly hess5 hash5 1 0
    (fun _ (_ : Unit) => 0) (n := 0) (r := ()) (by norm_num)⟩
  rw [hessFixedNonceForgeGame_dlogForger_eq_pure_true hess5 hash5 1 0 0 0]
  simp [Game.succProbability]

-- Boundary and non-degeneracy witnesses on `q = 5`:
-- (1) blind signature `⟨0, 0⟩` fails with probability `0` under non-zero `hash5` (so
-- `Game.SuccWithin` holds at `ε = 0` on `{fun _ => pure ⟨0, 0⟩}`),
-- (2) blind signature `⟨0, 2⟩` wins with exact intermediate probability `1 / 5` over uniform `s`,
-- (3) under the degenerate zero hash `fun _ _ => 0`, `⟨0, 0⟩` wins with probability `1`, and
-- (4) querying `target = 0` directly is rejected by the internal `runLog` freshness check.
example :
    Game.SuccWithin
        (hessFixedNonceForgeGame hess5 hash5 1 (0 : ZMod 5))
        (fun (_ : ℕ) (_ : Unit) adv => adv = fun _ => pure ⟨0, 0⟩)
        (fun _ _ => 0) ∧
      Game.succProbability
        (hessFixedNonceForgeGame hess5 hash5 1 (0 : ZMod 5) (fun _ => pure ⟨0, 2⟩) 0) =
        (1 : ℝ≥0) / 5 ∧
      hessFixedNonceForgeGame hess5 (fun _ _ => 0) 1 (0 : ZMod 5) (fun _ => pure ⟨0, 0⟩) 0 =
        PMF.pure true ∧
      hessFixedNonceForgeGame hess5 hash5 1 (0 : ZMod 5)
        (fun _ => ProbOracleComp.query (spec := fun _ : ZMod 5 => Signature (ZMod 5) 5) 0) 0 =
        PMF.pure false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ adv hadv
    subst hadv
    have hno : ∀ s : ZMod 5, ¬ hess5.Verify hash5 (hess5.mpk s) 1 0 ⟨0, 0⟩ := by decide
    have hfalse : hessFixedNonceForgeGame hess5 hash5 1 (0 : ZMod 5) (fun _ => pure ⟨0, 0⟩) n =
        PMF.pure false := by
      simp only [hessFixedNonceForgeGame, ProbOracleComp.runLog, ProbOracleComp.runState_pure,
        StateT.run_pure]
      simp [hno, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map, Function.comp_def,
        PMF.bind_const]
    rw [hfalse]
    simp [Game.succProbability]
  · have huniq : ∀ s : ZMod 5, decide (hess5.Verify hash5 (hess5.mpk s) 1 0 ⟨0, 2⟩) =
        decide (s = 4) := by decide
    have hgame : hessFixedNonceForgeGame hess5 hash5 1 (0 : ZMod 5) (fun _ => pure ⟨0, 2⟩) 0 =
        (PMF.uniformOfFintype (ZMod 5)).bind fun s => PMF.pure (decide (s = 4)) := by
      simp only [hessFixedNonceForgeGame, ProbOracleComp.runLog, ProbOracleComp.runState_pure,
        StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, huniq,
        PMF.bind_const]
    rw [hgame, Game.succProbability, PMF.bind_pure_decide_eq_apply_true',
      PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
      Nat.cast_ofNat, one_div]
  · simp only [hessFixedNonceForgeGame, ProbOracleComp.runLog, ProbOracleComp.runState_pure,
      StateT.run_pure]
    simp [Params.Verify, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map, Function.comp_def,
      PMF.bind_const]
  · simp only [hessFixedNonceForgeGame, ProbOracleComp.runLog, ProbOracleComp.runState_query]
    dsimp only [StateT.run]
    simp [map_pure, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map, Function.comp_def,
      PMF.bind_const]

end CslibFrontierTests.Crypto.HessIBSSecurity
