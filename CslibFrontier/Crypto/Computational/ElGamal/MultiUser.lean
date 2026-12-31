/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.StatefulPRHL
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tight Adaptive Multi-User, Multi-Challenge ElGamal IND-CPA Security

Original Lean formalization of adaptive left-or-right oracle multi-user, multi-challenge IND-CPA
security for multiplicative group-element ElGamal over any `DecodablePrimeOrderGroupFamily`, built
above `ElGamal.MultiUser.Batch` (`MultiUserPKInput`, `MultiUserChallengeQuery`, and
the shared encodings), following the Multi-DDH
(I) random self-reduction of [BonehShoup2023] (Section 10.11, Exercises 10.8, 10.9, and 10.11,
pp. 425–426; Exercise 11.11, pp. 461–462) and the single-user group-element ElGamal formulation of
`ElGamal.Decodable` ([BonehShoup2023], Section 11.5, Exercise 11.5(a), p. 459), motivated by the
tight multi-user DDH paradigm of [BellareBoldyrevaMicali2000] (no numbered theorem locator is
claimed from [BellareBoldyrevaMicali2000], whose proceedings PDF was not inspected locally).

The adaptive LR-oracle formalization achieves **factor-`1`** tight reductions to `MultiDDH` and
single-instance `DDH` (factor `2` on left-vs-right two-world `Game.advantage`, with zero
`users n * challenges n` hybrid-argument loss):

* **Adaptive LR-oracle multi-user, multi-challenge IND-CPA (`FunctionOracleComp Unit Bool`):** an
  oracle adversary receives `(d, pks)` and adaptively queries a left-or-right encryption oracle on
  encoded `MultiUserChallengeQuery` requests (either capped at `challenges n` queries or uncapped
  with the query cap derived from `IsOraclePPT` and polynomially bounded description length).
* We prove an exact lazy-vs-eager equivalence with `multiDDHRealGame` and zero left/right
  advantage under `multiDDHRandomGame`, bridge to the executable `ProbComp` oracle using
  `F.sampleNonzeroExp` for user keys and `F.elGamalEncryptProb F.isElem` for challenge ciphertexts
  (failing closed with `[]` on out-of-list user indices or identity public keys `pk = 0`), with
  additive loss `(users n + challenges n) * (F.order (d n))⁻¹ + (users n + challenges n) / 2 ^ n`
  per world, and obtain uniform `IsOraclePPT` asymptotic security
  (`DDH.multiUserAdaptiveProb_indcpa` and `DDH.multiUserAdaptiveUncappedProb_indcpa`).

## Scope and modeling differences

* Messages are encoded group elements (`F.Carrier d`), validated by `F.isElem` (matching
  `ElGamal.Decodable`), rather than arbitrary bit-strings via Hashed ElGamal.
* Executable `ProbComp` endpoints (`multiUserAdaptiveProbGame`,
  `multiUserAdaptiveUncappedProbGame`) sample nonzero user keys with `F.sampleNonzeroExp` and
  encrypt with `F.elGamalEncryptProb F.isElem` for a deterministic group-description schedule
  `d : ℕ → F.Desc`, rejecting out-of-list user indices and identity public keys (`pk = 0`) with
  `[]`, and incurring explicit
  `(users n + challenges n) * (F.order (d n))⁻¹ + (users n + challenges n) / 2 ^ n` sampling error
  per world.
* Internally, the reduction bridges via an exact-uniform intermediate game drawing exponents
  from `PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary setup distribution `setup`,
  before paying `(users n + challenges n) * (F.order (d n))⁻¹ + (users n + challenges n) / 2 ^ n`
  sampling error.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.decodeQueryWord`: canonical polynomial-time
  decoder for `encMultiUserChallengeQuery` requests.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveProbGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserAdaptiveUncappedProbGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.adaptiveToMultiDDH`: executable `ProbComp` capped
  and uncapped adaptive LR-oracle IND-CPA games and `MultiDDH` reduction.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveProb_indcpa`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.multiUserAdaptiveUncappedProb_indcpa`: uniform
  `IsOraclePPT` IND-CPA security of executable capped and uncapped adaptive multi-user ElGamal
  under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiUserAdaptiveProbGame_le_ddh`:
  unconditional tight concrete advantage bound from the executable `ProbComp` adaptive game to
  single-instance `DDH`.
* On adversaries making at most `challenges n` queries, the uncapped game equals the capped one:
  `multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11, Exercises 10.8, 10.9, and 10.11 (pp. 425–426);
  Section 11.5, Exercise 11.5(a) (p. 459); Exercise 11.11 (pp. 461–462).
* [M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000][BellareBoldyrevaMicali2000], background motivation for
  tight multi-user ElGamal IND-CPA security under DDH.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Game PrimeOrderGroupFamily
open scoped ENNReal NNReal

section QueryEncoding

/-- Canonical polynomial-time decoder for `encMultiUserChallengeQuery` requests. -/
@[expose] def decodeQueryWord (w : List Bool) : Option MultiUserChallengeQuery :=
  let u := undelimit w
  let rest := dropDelimited w
  let m0 := undelimit rest
  let m1 := dropDelimited rest
  let q : MultiUserChallengeQuery := ⟨ofBits u, m0, m1⟩
  if encMultiUserChallengeQuery q == w then some q else none

theorem decodeQueryWord_encode (q : MultiUserChallengeQuery) :
    decodeQueryWord (encMultiUserChallengeQuery q) = some q := by
  have hnat : ofBits q.userIdx.bits = q.userIdx := Decoder.nat.decode_enc q.userIdx
  simp [decodeQueryWord, encMultiUserChallengeQuery_apply, hnat]

private theorem computableInPolyTime_decodeQueryWord :
    ComputableInPolyTime decodeQueryWord encBits (encSilentOption encMultiUserChallengeQuery) := by
  let queryDecoder : Decoder encMultiUserChallengeQuery :=
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.bits)).map
      (fun (u, m0, m1) => ⟨u, m0, m1⟩) (fun q => (q.userIdx, q.leftMsg, q.rightMsg))
      (fun _ => rfl) fun q => by
        simp [encMultiUserChallengeQuery_apply, encProd_apply]
  refine (PartialDecoder.ofDecoder queryDecoder).computable.of_enc_eq fun w =>
    congrArg (encSilentOption encMultiUserChallengeQuery) ?_
  simp only [PartialDecoder.ofDecoder, PartialDecoder.checked, queryDecoder, Decoder.map,
    Decoder.pair, Decoder.nat, Decoder.bits, decodeQueryWord, encMultiUserChallengeQuery_apply,
    beq_iff_eq]
  split_ifs <;> simp_all

end QueryEncoding

section AdaptiveDefinitions

variable (F : DecodablePrimeOrderGroupFamily)

/-- Answer one adaptive LR-encryption oracle query `(userIdx, leftMsg, rightMsg)` for `u` users,
returning `encProd encBits encBits (c₁, c₂)` for valid queries targeting an in-list non-identity
public key and `[]` otherwise. -/
private noncomputable def adaptiveElGamalReply (u : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (w : List Bool) : PMF (List Bool) :=
  match decodeQueryWord w with
  | some qry =>
    match pks[qry.userIdx]? with
    | some pkVal =>
      if qry.userIdx < u && pkVal != 0 &&
          F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
        let msg := if bit then qry.rightMsg else qry.leftMsg
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          PMF.pure (encProd encBits encBits
            (F.encode d (b • F.generator d), F.add (d, F.encode d (b • pkVal), msg)))
      else
        PMF.pure []
    | none => PMF.pure []
  | none => PMF.pure []

/-- Query-capped stateful LR-encryption oracle for adaptive multi-user ElGamal (`cnt < q`),
charging every call against `q` and answering with `([], cnt)` once exhausted. -/
private noncomputable def adaptiveElGamalOracle (u q : ℕ) (d : F.Desc)
    (pks : List (F.Carrier d)) (bit : Bool) (req : Unit × List Bool) (cnt : ℕ) :
    PMF (List Bool × ℕ) :=
  if cnt < q then
    (F.adaptiveElGamalReply u d pks bit req.2).map (·, cnt + 1)
  else
    PMF.pure ([], cnt)

/-- Adaptive LR-oracle multi-user, multi-challenge ElGamal IND-CPA game
(`FunctionOracleComp Unit Bool`) enforcing at most `challenges n` oracle queries via the stateful
counter `cnt`. -/
private noncomputable def multiUserAdaptiveGame (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)
  let pks := List.ofFn fun i => α i • F.generator d
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d, pks⟩
  (ProbOracleComp.runWith
    (F.adaptiveElGamalOracle (users n) (challenges n) d pks bit)
    (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)) 0).map Prod.fst

/-- Structured oracle handler call `(raw, req, cnt)` carrying a `RawMultiDDHInput`, an adaptive
oracle request, and the unary query counter. -/
private structure RawAdaptiveCall (F : PrimeOrderGroupFamily) where
  /-- Raw Multi-DDH input `(secParam, groupParameters, rawBlocks)`. -/
  raw : RawMultiDDHInput F
  /-- Adaptive oracle request `((), queryWord)`. -/
  req : Unit × List Bool
  /-- Unary query counter `cnt`. -/
  cnt : ℕ

/-- Bit-for-bit encoding of `RawAdaptiveCall F` matching
`encHandlerCall (encRawMultiDDHInput F) encUnit encUnary`. -/
private enc_structure encRawAdaptiveCall (F : PrimeOrderGroupFamily) :
    RawAdaptiveCall F where
  raw : (encRawMultiDDHInput F),
  req : (encProd encUnit encBits),
  cnt : encUnary

/-- Boolean validity guard for `rawAdaptiveMultiDDHOracle`: well-formed canonical query,
in-bounds user and challenge indices, non-identity user public key, and valid group-element
challenge messages. -/
private def rawAdaptiveValid (users : ℕ → ℕ)
    (call : RawAdaptiveCall F.toPrimeOrderGroupFamily) : Bool :=
  let oq := decodeQueryWord call.req.2
  let qry := oq.getD ⟨0, [], []⟩
  let block := call.raw.rawBlocks.getD qry.userIdx ([], [])
  oq.isSome && decide (qry.userIdx < users call.raw.secParam) &&
    decide (qry.userIdx < call.raw.rawBlocks.length) &&
    decide (call.cnt < block.2.length) &&
    (block.1 != F.encode call.raw.groupParameters 0) &&
    F.isElem (call.raw.groupParameters, qry.leftMsg) &&
    F.isElem (call.raw.groupParameters, qry.rightMsg)

/-- Deterministic raw oracle step answering the `cnt`-th adaptive query from `call.raw.rawBlocks`,
returning `([], cnt + 1)` on invalid or out-of-bounds queries and `([], cnt)` once exhausted. -/
private def rawAdaptiveMultiDDHOracle (users challenges : ℕ → ℕ) (bit : Bool)
    (call : RawAdaptiveCall F.toPrimeOrderGroupFamily) : List Bool × ℕ :=
  if call.cnt < challenges call.raw.secParam then
    if F.rawAdaptiveValid users call then
      let qry := (decodeQueryWord call.req.2).getD ⟨0, [], []⟩
      let pair := (call.raw.rawBlocks.getD qry.userIdx ([], [])).2.getD call.cnt ([], [])
      let msg := if bit then qry.rightMsg else qry.leftMsg
      (encProd encBits encBits (pair.1, F.add (call.raw.groupParameters, pair.2, msg)),
        call.cnt + 1)
    else
      ([], call.cnt + 1)
  else
    ([], call.cnt)

/-- Stateful Multi-DDH oracle handler used by `adaptiveToMultiDDH`: answers the `cnt`-th query for
user `i` using the `cnt`-th challenge pair of block `i`. -/
private def adaptiveMultiDDHOracle (users challenges : ℕ → ℕ) (bit : Bool)
    (x : F.MultiDDHInput) (req : Unit × List Bool) : StateT ℕ ProbComp (List Bool) :=
  fun cnt => pure (F.rawAdaptiveMultiDDHOracle users challenges bit
    ⟨rawMultiDDHInput F x, req, cnt⟩)

/-- Multi-DDH distinguisher realizing the tight factor-`1` adaptive LR-oracle reduction
(after [BonehShoup2023], Exercise 10.11, and [BellareBoldyrevaMicali2000]). -/
noncomputable def adaptiveToMultiDDH (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (bit : Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun n d blocks => do
    let x : F.MultiDDHInput := ⟨n, d, blocks⟩
    let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily (multiDDHPKInput F x))).runState
      (F.adaptiveMultiDDHOracle users challenges bit x)).run 0
    return res.1

/-- Executable `ProbComp` adaptive LR-encryption oracle reply for `u` users using
`F.elGamalEncryptProb`, returning `[]` on malformed, out-of-range (`u ≤ qry.userIdx` or
`pks.length ≤ qry.userIdx`), or identity-key (`pk = 0`) queries. -/
@[expose] noncomputable def adaptiveElGamalProbReply (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (w : List Bool) : ProbComp (List Bool) :=
  match decodeQueryWord w with
  | some qry =>
    match pks[qry.userIdx]? with
    | some pkVal =>
      if qry.userIdx < u && pkVal != 0 &&
          F.isElem (d n, qry.leftMsg) && F.isElem (d n, qry.rightMsg) then
        let pk := encProd F.encDesc encBits (d n, F.encode (d n) pkVal)
        let msg := if bit then qry.rightMsg else qry.leftMsg
        F.elGamalEncryptProb F.isElem (fun _ m => m) d n pk msg
      else
        pure []
    | none => pure []
  | none => pure []

/-- Out-of-list user indices (`pks.length ≤ qry.userIdx`) fail closed with `pure []` rather than
falling back to the identity public key. -/
theorem adaptiveElGamalProbReply_of_length_le (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (qry : MultiUserChallengeQuery)
    (hge : pks.length ≤ qry.userIdx) :
    F.adaptiveElGamalProbReply u d n pks bit (encMultiUserChallengeQuery qry) = pure [] := by
  simp only [adaptiveElGamalProbReply, decodeQueryWord_encode, List.getElem?_eq_none hge]

/-- Queries targeting a user slot whose public key is the group identity `0` fail closed with
`pure []`. -/
theorem adaptiveElGamalProbReply_zero_pk (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (qry : MultiUserChallengeQuery)
    (hzero : pks[qry.userIdx]? = some 0) :
    F.adaptiveElGamalProbReply u d n pks bit (encMultiUserChallengeQuery qry) = pure [] := by
  simp only [adaptiveElGamalProbReply, decodeQueryWord_encode, hzero, bne_self_eq_false,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Any ciphertext in the support of `adaptiveElGamalProbReply` for an in-range, non-identity
user public key `(a : ZMod (F.order (d n))) • F.generator (d n)` and valid group-element challenge
messages is non-empty and decrypts via `elGamalDecryptDet` under `encNat a` to the chosen
challenge message. -/
theorem elGamalDecryptDet_adaptiveElGamalProbReply (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (qry : MultiUserChallengeQuery)
    (a : ℕ) (hlt : qry.userIdx < u)
    (hpk : pks[qry.userIdx]? = some ((a : ZMod (F.order (d n))) • F.generator (d n)))
    (ha : (a : ZMod (F.order (d n))) ≠ 0)
    (hl : F.isElem (d n, qry.leftMsg) = true) (hr : F.isElem (d n, qry.rightMsg) = true)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (F.adaptiveElGamalProbReply u d n pks bit
      (encMultiUserChallengeQuery qry))).support) :
    ct ≠ [] ∧
    F.elGamalDecryptDet d n (encNat a) ct = if bit then qry.rightMsg else qry.leftMsg := by
  have hpk_ne : (a : ZMod (F.order (d n))) • F.generator (d n) ≠ 0 :=
    fun h => ha ((smul_eq_zero_iff_left (F.generator_ne_zero (d n))).mp h)
  have hmsg : F.isElem (d n, if bit then qry.rightMsg else qry.leftMsg) = true := by
    cases bit <;> assumption
  obtain ⟨mx, _, hmx⟩ := F.exists_decode_eq_some_of_isElem hmsg
  have hwf : F.isWellFormedElGamalPublicKey F.isElem (d n)
      (encProd F.encDesc encBits
        (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))) = true :=
    (F.isWellFormedElGamalPublicKey_eq_true_iff F.isElem_eq_true_iff (d n) _).mpr ⟨_, hpk_ne, rfl⟩
  simp only [adaptiveElGamalProbReply, decodeQueryWord_encode, hpk, hlt, decide_true,
    bne_iff_ne.mpr hpk_ne, hl, hr, Bool.and_self, ↓reduceIte, ← hmx, elGamalEncryptProb, hwf,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    at hct
  obtain ⟨b, _, rfl⟩ := hct
  have hnat : ofBits (encNat a) = a := Decoder.nat.decode_enc a
  refine ⟨by simp [encProd_apply], ?_⟩
  simp only [elGamalDecryptDet, hnat, dropDelimited_encProd_encBits,
    ← F.encodeElGamalPublicKey_eq_encode, ← hmx]
  rw [← Prod.mk.eta (p := F.encodeElGamalEncrypt _), undelimit_encProd_encBits,
    dropDelimited_encProd_encBits]
  exact F.decodeElGamal_encodeElGamalEncrypt (d n) a b mx

/-- Query-capped executable `ProbComp` adaptive LR-encryption oracle (`cnt < q`), charging every
call against `q` and answering with `([], cnt)` once exhausted. -/
@[expose] noncomputable def adaptiveElGamalProbOracle (u q : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (req : Unit × List Bool) :
    StateT ℕ ProbComp (List Bool) :=
  fun cnt =>
    if cnt < q then do
      let reply ← F.adaptiveElGamalProbReply u d n pks bit req.2
      pure (reply, cnt + 1)
    else
      pure ([], cnt)

/-- Uncapped memoryless executable `ProbComp` adaptive LR-encryption oracle. -/
@[expose] noncomputable def adaptiveElGamalUncappedProbOracle (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (req : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun _ => do
    let reply ← F.adaptiveElGamalProbReply u d n pks bit req.2
    pure (reply, ())

/-- Executable `ProbComp` query-capped adaptive LR-oracle multi-user, multi-challenge ElGamal
IND-CPA game sampling nonzero user keys with `F.sampleNonzeroExp` and encrypting via
`F.elGamalEncryptProb`. -/
@[expose] noncomputable def multiUserAdaptiveProbGame (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleNonzeroExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d n, pks⟩
  let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)).runState
    (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit)).run 0
  return res.1

/-- Executable `ProbComp` uncapped adaptive LR-oracle multi-user, multi-challenge ElGamal IND-CPA
game sampling nonzero user keys with `F.sampleNonzeroExp` and encrypting via
`F.elGamalEncryptProb`. -/
@[expose] noncomputable def multiUserAdaptiveUncappedProbGame (d : ℕ → F.Desc) (users : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let α ← OracleComp.replicate (users n) (F.sampleNonzeroExp n (d n))
  let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
  let inp : MultiUserPKInput F.toPrimeOrderGroupFamily := ⟨n, d n, pks⟩
  let res ← ((A n (encMultiUserPKInput F.toPrimeOrderGroupFamily inp)).runState
    (F.adaptiveElGamalUncappedProbOracle (users n) d n pks bit)).run ()
  return res.1

end AdaptiveDefinitions

section AdaptiveReductions

variable {F : DecodablePrimeOrderGroupFamily}

attribute [local fun_prop]
  encRawAdaptiveCall_raw_polyTime encRawAdaptiveCall_req_polyTime encRawAdaptiveCall_cnt_polyTime
  encRawAdaptiveCall_mk_polyTime

private theorem computableInPolyTime_rawAdaptiveMultiDDHOracle (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (F.rawAdaptiveMultiDDHOracle users challenges bit)
      (encRawAdaptiveCall F.toPrimeOrderGroupFamily) (encProd encBits encUnary) := by
  let encCall := encRawAdaptiveCall F.toPrimeOrderGroupFamily
  have hraw := encRawAdaptiveCall_raw_polyTime F.toPrimeOrderGroupFamily .id'
  have hsec := encRawMultiDDHInput_secParam_polyTime F.toPrimeOrderGroupFamily hraw
  have hrb := encRawMultiDDHInput_rawBlocks_polyTime F.toPrimeOrderGroupFamily hraw
  have hcnt := encRawAdaptiveCall_cnt_polyTime F.toPrimeOrderGroupFamily .id'
  have hoq := computableInPolyTime_decodeQueryWord.comp
    (by polytime : ComputableInPolyTime
      (fun p : RawAdaptiveCall F.toPrimeOrderGroupFamily => p.req.2) encCall encBits)
  have hqry := ComputableInPolyTime.optionGetDWithInput hoq
    (ComputableInPolyTime.const (⟨0, [], []⟩ : MultiUserChallengeQuery))
  have huser : ComputableInPolyTime (fun p : RawAdaptiveCall F.toPrimeOrderGroupFamily =>
      ((decodeQueryWord p.req.2).getD ⟨0, [], []⟩).userIdx) encCall encNat := by polytime
  have hblk : ComputableInPolyTime (fun p : RawAdaptiveCall F.toPrimeOrderGroupFamily =>
      p.raw.rawBlocks.getD ((decodeQueryWord p.req.2).getD ⟨0, [], []⟩).userIdx ([], []))
      encCall (encProd encBits (encList (encProd encBits encBits))) :=
    ComputableInPolyTime.listGetD_binary ([], []) hrb huser
  have hpair := ComputableInPolyTime.listGetDWithInput hblk.snd' hcnt ([], [])
  have his := ComputableInPolyTime.optionIsSome hoq
  have hlt1 := ComputableInPolyTime.binary_lt' huser
    (ComputableInPolyTime.unary_to_binary.comp (husers.comp hsec))
  have hlt2 := ComputableInPolyTime.binary_lt' huser
    (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list _).comp hrb))
  have hlt3 := ComputableInPolyTime.unary_lt' hcnt
    ((ComputableInPolyTime.length_list _).comp hblk.snd')
  have hzero := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (encRawMultiDDHInput_groupParameters_polyTime F.toPrimeOrderGroupFamily hraw)
  have hne0 : ComputableInPolyTime (fun p : RawAdaptiveCall F.toPrimeOrderGroupFamily =>
      (p.raw.rawBlocks.getD ((decodeQueryWord p.req.2).getD ⟨0, [], []⟩).userIdx ([], [])).1 !=
        F.encode p.raw.groupParameters 0) encCall encBool := by polytime
  have hval : ComputableInPolyTime (F.rawAdaptiveValid users) encCall encBool := by
    unfold rawAdaptiveValid; polytime
  have hmsg : ComputableInPolyTime (fun p : RawAdaptiveCall F.toPrimeOrderGroupFamily =>
      if bit then ((decodeQueryWord p.req.2).getD ⟨0, [], []⟩).rightMsg else
        ((decodeQueryWord p.req.2).getD ⟨0, [], []⟩).leftMsg) encCall encBits := by
    cases bit <;> polytime
  have hrep := ComputableInPolyTime.encoding_comp
    (hpair.fst'.prod (F.computableInPolyTime_add_comp
      (encRawMultiDDHInput_groupParameters_polyTime F.toPrimeOrderGroupFamily hraw)
      hpair.snd' hmsg))
  have hcnt_lt := ComputableInPolyTime.unary_lt' hcnt (hchallenges.comp hsec)
  have hsucc : ComputableInPolyTime (fun p : RawAdaptiveCall F.toPrimeOrderGroupFamily =>
      p.cnt + 1) encCall encUnary := by polytime
  have hfull := hcnt_lt.ite'
    (hval.ite' (hrep.prod hsucc) ((ComputableInPolyTime.const []).prod hsucc))
    ((ComputableInPolyTime.const []).prod hcnt)
  refine hfull.of_enc_eq fun p => congrArg (encProd encBits encUnary) ?_
  unfold rawAdaptiveMultiDDHOracle
  by_cases hcnt : p.cnt < challenges p.raw.secParam
  · cases hvg : F.rawAdaptiveValid users p <;> simp [hcnt]
  · simp [hcnt]

/-- Concrete polynomial-time multi-DDH reduction efficiency witness for `adaptiveToMultiDDH`. -/
theorem isPPT_adaptiveToMultiDDH {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp Unit Bool} (hA : IsOraclePPT encBool A) (bit : Bool) :
    (F.adaptiveToMultiDDH users challenges A bit).IsPPT := by
  have hprepare : ComputableInPolyTime
      (fun x : F.MultiDDHInput =>
        (x.secParam, encMultiUserPKInput F.toPrimeOrderGroupFamily (multiDDHPKInput F x)))
      F.encMultiDDHInput (encProd encUnary encBits) :=
    (encRawMultiDDHInput_secParam_polyTime F.toPrimeOrderGroupFamily
        (computableInPolyTime_rawMultiDDHInput F)).prod
      ((computableInPolyTime_multiDDHPKInput F).of_enc_eq fun _ => rfl)
  have hprepCall : ComputableInPolyTime
      (fun (⟨x, req, cnt⟩ : F.MultiDDHInput × (Unit × List Bool) × ℕ) =>
        (⟨rawMultiDDHInput F x, req, cnt⟩ : RawAdaptiveCall F.toPrimeOrderGroupFamily))
      (encHandlerCall F.encMultiDDHInput encUnit encUnary)
      (encRawAdaptiveCall F.toPrimeOrderGroupFamily) :=
    encRawAdaptiveCall_mk_polyTime F.toPrimeOrderGroupFamily
      ((computableInPolyTime_rawMultiDDHInput F).comp (ComputableInPolyTime.fst _ _))
      (by polytime) (by polytime)
  have horacle : IsPPTOn (encHandlerCall F.encMultiDDHInput encUnit encUnary)
      (encProd encBits encUnary)
      (fun ⟨x, req, cnt⟩ => F.adaptiveMultiDDHOracle users challenges bit x req cnt) :=
    ((computableInPolyTime_rawAdaptiveMultiDDHOracle F husers hchallenges bit).comp
      hprepCall).isPPTOn.congr fun ⟨_, _, _⟩ => rfl
  have hrun := hA.run_interpret_preprocess_of_bounded_growth hprepare horacle
    (ComputableInPolyTime.const 0) (fun _ _ => True) (fun _ => trivial)
    (growth := fun _ _ => 1) (PolyBounded.const 1) fun x req cnt _ result hres => by
      rw [adaptiveMultiDDHOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      refine ⟨trivial, ?_⟩
      unfold rawAdaptiveMultiDDHOracle
      split_ifs <;> simp [encUnary_apply]
  refine (MultiDDHDistinguisher.isPPT_iff _).mpr
    ((hrun.map (ComputableInPolyTime.fst encBool encUnary)).congr fun x => ?_)
  simp [adaptiveToMultiDDH, ProbComp.eval_map, ProbOracleComp.runState]

private theorem adaptiveMultiDDHOracle_eval_of_len (users challenges : ℕ → ℕ) (bit : Bool)
    (n : ℕ) (d : F.Desc)
    (bl : List (F.Carrier d × List (F.Carrier d × F.Carrier d)))
    (hbl : bl.length = users n) (hbl2 : ∀ b ∈ bl, b.2.length = challenges n)
    (req : Unit × List Bool) (cnt : ℕ) :
    ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit ⟨n, d, bl⟩ req cnt) =
      if cnt < challenges n then
        match decodeQueryWord req.2 with
        | some qry =>
          if qry.userIdx < users n && ((bl.getD qry.userIdx (0, [])).1 != 0) &&
              F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
            let pair := (bl.getD qry.userIdx (0, [])).2.getD cnt (0, 0)
            let msg := if bit then qry.rightMsg else qry.leftMsg
            PMF.pure (encProd encBits encBits
              (F.encode d pair.1, F.add (d, F.encode d pair.2, msg)), cnt + 1)
          else PMF.pure ([], cnt + 1)
        | none => PMF.pure ([], cnt + 1)
      else PMF.pure ([], cnt) := by
  change ProbComp.eval (pure (F.rawAdaptiveMultiDDHOracle users challenges bit
    ⟨⟨n, d, F.encodeMultiDDHBlocks d bl⟩, req, cnt⟩)) = _
  simp only [rawAdaptiveMultiDDHOracle, rawAdaptiveValid, ProbComp.eval_pure]
  by_cases hcnt : cnt < challenges n
  · simp only [hcnt, ↓reduceIte]
    cases hdec : decodeQueryWord req.2 with
    | none => simp
    | some qry =>
      simp only [Option.isSome_some, Option.getD_some, Bool.true_and, encodeMultiDDHBlocks,
        List.length_map, hbl]
      by_cases hu : qry.userIdx < users n
      · have hbi : qry.userIdx < bl.length := hbl ▸ hu
        have hlen2 : bl[qry.userIdx].2.length = challenges n := hbl2 _ (List.getElem_mem hbi)
        have hgetb : (bl.map fun b => (F.encode d b.1,
            b.2.map fun pr => (F.encode d pr.1, F.encode d pr.2))).getD qry.userIdx ([], []) =
            (F.encode d bl[qry.userIdx].1,
              bl[qry.userIdx].2.map fun pr => (F.encode d pr.1, F.encode d pr.2)) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_map, hbi,
            Option.getD_some, List.getElem_map]
        have hpair :
            (bl[qry.userIdx].2.map fun pr => (F.encode d pr.1, F.encode d pr.2)).getD cnt ([], []) =
              (F.encode d ((bl.getD qry.userIdx (0, [])).2.getD cnt (0, 0)).1,
                F.encode d ((bl.getD qry.userIdx (0, [])).2.getD cnt (0, 0)).2) := by
          have hci : cnt < bl[qry.userIdx].2.length := hlen2 ▸ hcnt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, List.length_map, hbi,
            hci, Option.getD_some, List.getElem_map]
        have hne : (F.encode d bl[qry.userIdx].1 != F.encode d 0) =
            ((bl.getD qry.userIdx (0, [])).1 != 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi, Option.getD_some,
            Bool.eq_iff_iff]
          simp [bne_iff_ne, (F.encode_injective d).eq_iff]
        simp only [hu, decide_true, Bool.true_and, hgetb, List.length_map, hlen2, hcnt, hpair, hne]
        cases hguard : (((bl.getD qry.userIdx (0, [])).1 != 0) &&
            F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)) <;> simp
      · simp [hu]
  · simp [hcnt]

private noncomputable def adaptiveDDHBlocks {V : Type*} (F : PrimeOrderGroupFamily) (u q : ℕ)
    (d : F.Desc) (α : Fin u → ZMod (F.order d))
    (entry : Fin u → Fin q → V → F.Carrier d × F.Carrier d) (T : Fin u × Fin q → V) :
    List (F.Carrier d × List (F.Carrier d × F.Carrier d)) :=
  List.ofFn fun i : Fin u =>
    (α i • F.generator d, List.ofFn fun j : Fin q => entry i j (T (i, j)))

private theorem runWith_adaptiveDDHBlocks_congr {V : Type*} (users challenges : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (d : F.Desc) (α : Fin (users n) → ZMod (F.order d))
    (entry : Fin (users n) → Fin (challenges n) → V → F.Carrier d × F.Carrier d)
    (T₁ T₂ : Fin (users n) × Fin (challenges n) → V) (cnt : ℕ)
    (hagree : ∀ i j, cnt ≤ j.val → T₁ (i, j) = T₂ (i, j))
    (p : FunctionOracleComp Unit Bool) :
    (ProbOracleComp.runWith (fun req st => ProbComp.eval (F.adaptiveMultiDDHOracle users
      challenges bit ⟨n, d, adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n)
        d α entry T₁⟩ req st)) p cnt) =
    (ProbOracleComp.runWith (fun req st => ProbComp.eval (F.adaptiveMultiDDHOracle users
      challenges bit ⟨n, d, adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n)
        d α entry T₂⟩ req st)) p cnt) := by
  have hlen (T) : (adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α
      entry T).length = users n := by simp [adaptiveDDHBlocks]
  have hlen2 (T) : ∀ b ∈ adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α
      entry T, b.2.length = challenges n := fun b hb => by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hb
    simp
  refine PRHL.coupled_eq_iff.mp (PRHL.rhl_conseq
    (PRHL.rhl_runWith (fun s₁ s₂ => s₁ = s₂ ∧ cnt ≤ s₁) ?_ p ⟨rfl, le_rfl⟩)
    fun _ _ ⟨ha, hst, _⟩ => Prod.ext ha hst)
  rintro q s _ ⟨rfl, hs⟩
  rw [adaptiveMultiDDHOracle_eval_of_len users challenges bit n d _ (hlen T₁) (hlen2 T₁) q s,
    adaptiveMultiDDHOracle_eval_of_len users challenges bit n d _ (hlen T₂) (hlen2 T₂) q s]
  by_cases hlt : s < challenges n
  · simp only [hlt, ↓reduceIte]
    cases decodeQueryWord q.2 with
    | none => exact PRHL.rhl_pure ⟨rfl, rfl, by omega⟩
    | some qry =>
      by_cases hu : qry.userIdx < users n
      · simp only [adaptiveDDHBlocks, List.getD_ofFn_of_lt _ hu, List.getD_ofFn_of_lt _ hlt,
          hagree ⟨qry.userIdx, hu⟩ ⟨s, hlt⟩ hs]
        split_ifs <;> exact PRHL.rhl_pure ⟨rfl, rfl, by omega⟩
      · simp only [hu, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact PRHL.rhl_pure ⟨rfl, rfl, by omega⟩
  · simp only [hlt, ↓reduceIte]
    exact PRHL.rhl_pure ⟨rfl, rfl, hs⟩

private theorem runWith_adaptiveMultiDDH_eq_of_valid_step {V : Type*} [Fintype V] [Nonempty V]
    (users challenges : ℕ → ℕ) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α : Fin (users n) → ZMod (F.order d))
    (entry : Fin (users n) → Fin (challenges n) → V → F.Carrier d × F.Carrier d)
    (target : Unit × List Bool → ℕ → PMF (List Bool × ℕ))
    (hnone : ∀ req cnt, cnt < challenges n → decodeQueryWord req.2 = none →
      target req cnt = PMF.pure ([], cnt + 1))
    (hinvalid : ∀ req qry cnt, cnt < challenges n → decodeQueryWord req.2 = some qry →
      (qry.userIdx < users n &&
        ((List.ofFn fun i => α i • F.generator d).getD qry.userIdx 0 != 0) &&
        F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)) = false →
      target req cnt = PMF.pure ([], cnt + 1))
    (hexhaust : ∀ req cnt, ¬ cnt < challenges n → target req cnt = PMF.pure ([], cnt))
    (hvalid : ∀ (q : Unit × List Bool) (qry : MultiUserChallengeQuery) (cnt : ℕ)
      (hu : qry.userIdx < users n) (hcnt : cnt < challenges n),
      decodeQueryWord q.2 = some qry →
      (qry.userIdx < users n &&
        ((List.ofFn fun i => α i • F.generator d).getD qry.userIdx 0 != 0) &&
        F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)) = true →
      ∀ k : List Bool → ℕ → PMF Bool,
        ((PMF.uniformOfFintype V).bind fun v =>
          k (encProd encBits encBits
            (F.encode d (entry ⟨qry.userIdx, hu⟩ ⟨cnt, hcnt⟩ v).1,
              F.add (d, F.encode d (entry ⟨qry.userIdx, hu⟩ ⟨cnt, hcnt⟩ v).2,
                if bit then qry.rightMsg else qry.leftMsg))) (cnt + 1)) =
        (target q cnt).bind fun ans => k ans.1 ans.2)
    (p : FunctionOracleComp Unit Bool) :
    ∀ cnt,
      ((PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) → V)).bind fun T =>
        (ProbOracleComp.runWith (fun req st =>
          ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
            ⟨n, d, adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α entry T⟩
            req st)) p cnt).map Prod.fst) =
      (ProbOracleComp.runWith target p cnt).map Prod.fst := by
  have hpk (T) (i) : ((adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α
      entry T).getD i (0, [])).1 = (List.ofFn fun j => α j • F.generator d).getD i 0 := by
    by_cases hi : i < users n <;> simp [adaptiveDDHBlocks, List.getD_eq_getElem?_getD, hi]
  induction p using ProbOracleComp.induction with
  | pure a => exact fun _ => by simp [ProbOracleComp.runWith_pure]
  | sample_bind m cont ih =>
    intro cnt
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind, ← ih _ cnt]
    pmf_swap
  | query_bind q cont ih =>
    intro cnt
    have heval (T) := adaptiveMultiDDHOracle_eval_of_len users challenges bit n d
      (adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α entry T)
      (by simp [adaptiveDDHBlocks])
      (fun _ hb => (List.mem_ofFn.mp hb).elim fun _ h => h ▸ List.length_ofFn) q cnt
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    by_cases hcnt : cnt < challenges n
    · cases hdec : decodeQueryWord q.2 with
      | none =>
        simp only [heval, hcnt, ↓reduceIte, hdec, hnone q cnt hcnt hdec, PMF.pure_bind]
        exact ih [] (cnt + 1)
      | some qry =>
        cases hguard : (qry.userIdx < users n &&
            ((List.ofFn fun i => α i • F.generator d).getD qry.userIdx 0 != 0) &&
            F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg)) with
        | false =>
          simp only [heval, hcnt, ↓reduceIte, hdec, hpk, hguard, Bool.false_eq_true,
            hinvalid q qry cnt hcnt hdec hguard, PMF.pure_bind]
          exact ih [] (cnt + 1)
        | true =>
          have hu : qry.userIdx < users n := of_decide_eq_true
            (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hguard).1).1).1
          let idx₀ : Fin (users n) × Fin (challenges n) := (⟨qry.userIdx, hu⟩, ⟨cnt, hcnt⟩)
          let rep (v : V) := encProd encBits encBits
            (F.encode d (entry ⟨qry.userIdx, hu⟩ ⟨cnt, hcnt⟩ v).1,
              F.add (d, F.encode d (entry ⟨qry.userIdx, hu⟩ ⟨cnt, hcnt⟩ v).2,
                if bit then qry.rightMsg else qry.leftMsg))
          have hstep (T) : ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
              ⟨n, d, adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α
                entry T⟩ q cnt) = PMF.pure (rep (T idx₀), cnt + 1) := by
            rw [heval T]
            simp only [hcnt, ↓reduceIte, hdec, hpk T qry.userIdx, hguard]
            simp only [adaptiveDDHBlocks, List.getD_ofFn_of_lt _ hu, List.getD_ofFn_of_lt _ hcnt,
              rep, idx₀]
          simp only [hstep, pmf_norm]
          rw [← hvalid q qry cnt hu hcnt hdec hguard
            fun a s => (ProbOracleComp.runWith target (cont a) s).map Prod.fst]
          simp only [← ih _ (cnt + 1)]
          conv_lhs =>
            rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => idx₀) (fun _ _ => rfl)]
          pmf_swap with v T
          simp only [Function.update_self, rep, idx₀]
          exact congrArg (PMF.map Prod.fst) (runWith_adaptiveDDHBlocks_congr users challenges
            bit n d α entry (Function.update T idx₀ v) T (cnt + 1)
            (fun i j hj => Function.update_of_ne
              (fun h : (i, j) = idx₀ => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self cnt) hj)
                (congrArg (fun x => x.2.val) h)) _ _) (cont (rep v)))
    · simp only [heval, hcnt, ↓reduceIte, hexhaust q cnt hcnt, PMF.pure_bind]
      exact ih [] cnt

/-- Exact distributional identity between `multiDDHRealGame` on `adaptiveToMultiDDH` and
`multiUserAdaptiveGame`. -/
private theorem multiDDHRealGame_adaptiveToMultiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) :
    F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A bit) n =
    F.multiUserAdaptiveGame setup users challenges A bit n := by
  unfold multiDDHRealGame adaptiveToMultiDDH multiUserAdaptiveGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1 with d : 1
  rw [F.iid_multiDDHRealBlockLaw_eq]
  simp only [pmf_norm]
  congr 1 with α : 1
  let entry : Fin (users n) → Fin (challenges n) → ZMod (F.order d) → F.Carrier d × F.Carrier d :=
    fun i _ b => (b • F.generator d, (α i * b) • F.generator d)
  simp only [multiDDHPKInput, List.map_ofFn, Function.comp_def, ← PMF.bind_pure_comp,
    ProbOracleComp.eval_runState]
  exact runWith_adaptiveMultiDDH_eq_of_valid_step users challenges bit n d α entry _
    (fun _ _ hc hd => by simp [adaptiveElGamalOracle, adaptiveElGamalReply, hc, hd])
    (fun _ qry _ hc hd hg => by
      by_cases hu : qry.userIdx < users n
      · simp only [List.getD_ofFn_of_lt _ hu, hu, decide_true, Bool.true_and] at hg
        simp only [adaptiveElGamalOracle, adaptiveElGamalReply, hc, ↓reduceIte, hd,
          List.getElem?_ofFn, hu, ↓reduceDIte, decide_true, Bool.true_and, hg,
          Bool.false_eq_true, PMF.pure_map]
      · simp only [adaptiveElGamalOracle, adaptiveElGamalReply, hc, ↓reduceIte, hd,
          List.getElem?_ofFn, hu, ↓reduceDIte, PMF.pure_map])
    (fun _ _ hc => by simp [adaptiveElGamalOracle, hc])
    (fun q qry cnt hu hcnt hdec hguard k => by
      simp only [List.getD_ofFn_of_lt _ hu, hu, decide_true, Bool.true_and] at hguard
      simp only [adaptiveElGamalOracle, adaptiveElGamalReply, hcnt, ↓reduceIte, hdec,
        List.getElem?_ofFn, hu, ↓reduceDIte, decide_true, Bool.true_and, hguard, entry,
        pmf_norm, mul_comm (α _), mul_smul])
    _ 0

private theorem uniform_add_encode_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (m : List Bool) (hm : F.isElem (d, m) = true) {α : Type*}
    (g : List Bool → PMF α) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      g (F.add (d, F.encode d (c • F.generator d), m))) =
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      g (F.encode d (c • F.generator d))) := by
  obtain ⟨y, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hm
  simp only [F.add_encode]
  exact F.uniform_smul_generator_add d y fun z => g (F.encode d z)

private noncomputable def adaptiveRandomElGamalOracle (F : DecodablePrimeOrderGroupFamily)
    (u q : ℕ) (d : F.Desc) (pks : List (F.Carrier d)) (req : Unit × List Bool) (cnt : ℕ) :
    PMF (List Bool × ℕ) :=
  if cnt < q then
    match decodeQueryWord req.2 with
    | some qry =>
      match pks[qry.userIdx]? with
      | some pkVal =>
        if qry.userIdx < u && pkVal != 0 &&
            F.isElem (d, qry.leftMsg) && F.isElem (d, qry.rightMsg) then
          (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun pr =>
            PMF.pure (encProd encBits encBits
              (F.encode d (pr.1 • F.generator d), F.encode d (pr.2 • F.generator d)), cnt + 1)
        else
          PMF.pure ([], cnt + 1)
      | none => PMF.pure ([], cnt + 1)
    | none => PMF.pure ([], cnt + 1)
  else
    PMF.pure ([], cnt)

/-- Exact bit-independence of `multiDDHRandomGame` on `adaptiveToMultiDDH`: challenge
ciphertexts mask the bit unconditionally when tuples come from `multiDDHRandomBlockLaw`. -/
private theorem multiDDHRandomGame_adaptiveToMultiDDH_false_eq_true (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A false) n =
    F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A true) n := by
  have hbit : ∀ bit : Bool,
      F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
        (F.adaptiveToMultiDDH users challenges A bit) n =
      (setup n).bind fun d =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (users n)).bind fun α =>
          (ProbOracleComp.runWith (adaptiveRandomElGamalOracle F (users n) (challenges n) d
            (List.ofFn fun i => α i • F.generator d))
            (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily
              ⟨n, d, List.ofFn fun i => α i • F.generator d⟩)) 0).map Prod.fst := by
    intro bit
    unfold multiDDHRandomGame adaptiveToMultiDDH
    simp only [PMF.monad_bind_eq_bind]
    congr 1 with d : 1
    rw [F.iid_multiDDHRandomBlockLaw_eq]
    simp only [pmf_norm]
    congr 1 with α : 1
    let prog := A n (encMultiUserPKInput F.toPrimeOrderGroupFamily
      ⟨n, d, List.ofFn fun i => α i • F.generator d⟩)
    let entry : Fin (users n) → Fin (challenges n) →
        ZMod (F.order d) × ZMod (F.order d) → F.Carrier d × F.Carrier d :=
      fun _ _ pr => (pr.1 • F.generator d, pr.2 • F.generator d)
    simp only [multiDDHPKInput, List.map_ofFn, Function.comp_def, ProbOracleComp.eval_runState]
    refine (?_ : _ = (PMF.uniformOfFintype (Fin (users n) × Fin (challenges n) →
        ZMod (F.order d) × ZMod (F.order d))).bind fun B =>
      (ProbOracleComp.runWith (fun req st =>
        ProbComp.eval (F.adaptiveMultiDDHOracle users challenges bit
          ⟨n, d, adaptiveDDHBlocks F.toPrimeOrderGroupFamily (users n) (challenges n) d α entry B⟩
          req st)) prog 0).map Prod.fst).trans ?_
    · simp only [← PMF.bind_pure_comp, Function.comp_def]
      relabel_uniform (Equiv.curry (Fin (users n)) (Fin (challenges n))
        (ZMod (F.order d) × ZMod (F.order d))).symm
    · simpa only [← PMF.bind_pure_comp, Function.comp_def] using
        runWith_adaptiveMultiDDH_eq_of_valid_step users challenges bit n d α entry _
          (fun _ _ hc hd => by simp [adaptiveRandomElGamalOracle, hc, hd])
          (fun _ qry _ hc hd hg => by
            by_cases hu : qry.userIdx < users n
            · simp only [List.getD_ofFn_of_lt _ hu, hu, decide_true, Bool.true_and] at hg
              simp only [adaptiveRandomElGamalOracle, hc, ↓reduceIte, hd,
                List.getElem?_ofFn, hu, ↓reduceDIte, decide_true, Bool.true_and, hg,
                Bool.false_eq_true]
            · simp only [adaptiveRandomElGamalOracle, hc, ↓reduceIte, hd,
                List.getElem?_ofFn, hu, ↓reduceDIte])
          (fun _ _ hc => by simp [adaptiveRandomElGamalOracle, hc])
          (fun q qry cnt hu hcnt hdec hguard k => by
            have hm : F.isElem (d, if bit then qry.rightMsg else qry.leftMsg) = true := by
              simp only [Bool.and_eq_true] at hguard
              cases bit <;> simp [hguard]
            simp only [List.getD_ofFn_of_lt _ hu, hu, decide_true, Bool.true_and] at hguard
            simp only [adaptiveRandomElGamalOracle, hcnt, ↓reduceIte, hdec, List.getElem?_ofFn,
              hu, ↓reduceDIte, decide_true, Bool.true_and, hguard, entry, pmf_norm,
              ← PMF.uniformOfFintype_prod]
            congr 1 with b : 1
            exact uniform_add_encode_eq F d _ hm fun w2 =>
              k (encProd encBits encBits (F.encode d (b • F.generator d), w2)) (cnt + 1))
          prog 0
  exact (hbit false).trans (hbit true).symm

private theorem runWith_capped_eq_uncapped_of_isQueryBounded
    (q : ℕ) (reply : List Bool → PMF (List Bool))
    {p : FunctionOracleComp Unit Bool} {k : ℕ} (hk : p.IsQueryBounded k) :
    ∀ cnt, cnt + k ≤ q →
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) cnt =>
          if cnt < q then (reply req.2).map (·, cnt + 1) else PMF.pure ([], cnt))
        p cnt).map Prod.fst =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (_ : Unit) => (reply req.2).map (·, ()))
        p ()).map Prod.fst := by
  induction hk with
  | pure a _ =>
    intro cnt _
    simp [ProbOracleComp.runWith_pure]
  | liftBind op cont m hcont ih =>
    intro cnt hle
    cases op with
    | inl n =>
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun a => ih a cnt (by simpa using hle))
    | inr req =>
      have hcnt : cnt < q := by
        simp only [Sum.elim_inr] at hle
        omega
      rw [show OracleComp.query (Sum.inr req) >>= cont =
        ProbOracleComp.query req >>= cont from rfl]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hcnt, ite_true,
        pmf_norm]
      refine congrArg _ (funext fun ans => ih ans (cnt + 1) ?_)
      simp only [Sum.elim_inr] at hle
      omega

/-- Ideal-sampling step (not an executable-scheme endpoint): tight concrete adaptive
multi-user ElGamal reduction to `MultiDDH`, tight factor-`2` bound on
left-vs-right `advantage` with zero `users n * challenges n` hybrid loss. -/
private theorem advantage_multiUserAdaptiveGame_le_multiDDH (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game.advantage (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n)
        (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A false) n) +
      Game.advantage
        (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n)
        (F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
          (F.adaptiveToMultiDDH users challenges A true) n) := by
  rw [← F.multiDDHRealGame_adaptiveToMultiDDH, ← F.multiDDHRealGame_adaptiveToMultiDDH]
  game_trans [F.toPrimeOrderGroupFamily.multiDDHRandomGame setup users challenges
      (F.adaptiveToMultiDDH users challenges A false) n]
    using [le_rfl, le_of_eq (congrArg
      (Game.advantage (F.toPrimeOrderGroupFamily.multiDDHRealGame setup users challenges
        (F.adaptiveToMultiDDH users challenges A true) n))
      (F.multiDDHRandomGame_adaptiveToMultiDDH_false_eq_true setup users challenges A n))]

/-- Ideal-sampling step (not an executable-scheme endpoint): tight concrete adaptive
multi-user ElGamal reduction to single-instance `DDH`, tight factor-`2`
bound on left-vs-right `advantage` with zero `users n * challenges n` hybrid loss. -/
private theorem advantage_multiUserAdaptiveGame_le_ddh (setup : ℕ → PMF F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game.advantage (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n) ≤
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame setup
          (F.multiDDHToDDHDistinguisher users challenges
            (F.adaptiveToMultiDDH users challenges A true)) n) +
      2 * ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) := by
  have h0 := F.advantage_multiDDHGame_le setup users challenges
    (F.adaptiveToMultiDDH users challenges A false) n
  have h1 := F.advantage_multiDDHGame_le setup users challenges
    (F.adaptiveToMultiDDH users challenges A true) n
  refine (F.advantage_multiUserAdaptiveGame_le_multiDDH setup users challenges A n).trans ?_
  exact (add_le_add h0 h1).trans_eq (by ring)

/-- Ideal-sampling step toward `DDH.multiUserAdaptiveProb_indcpa`, **not** an executable-scheme
endpoint: `multiUserAdaptiveGame` draws user keys and encryption exponents exactly uniformly
from `PMF.uniformOfFintype (ZMod (F.order d))` for an arbitrary `setup : ℕ → PMF F.Desc`. -/
private theorem DDH.multiUserAdaptive_indcpa_ideal {setup : ℕ → PMF F.Desc}
    {users challenges : ℕ → ℕ}
    (hDDH : F.DDH setup)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : ℕ → List Bool → FunctionOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (F.multiUserAdaptiveGame setup users challenges A false n)
        (F.multiUserAdaptiveGame setup users challenges A true n)) := by
  intro A hA
  have h0 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (F.isPPT_adaptiveToMultiDDH husers hchallenges hA false))
  have h1 := hDDH _ (F.isPPT_multiDDHToDDHDistinguisher husers hchallenges
    (F.isPPT_adaptiveToMultiDDH husers hchallenges hA true))
  have hord := hDDH.negligible_expected_inv_order
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserAdaptiveGame_le_ddh setup users challenges A

private theorem isQueryBounded_uncapped_pk {F : DecodablePrimeOrderGroupFamily}
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit Bool)
    {ce ke cq dq : ℕ}
    (hele : ∀ desc : F.Desc, ∀ y : F.Carrier desc,
      (F.encode desc y).length ≤ ce * ((F.encDesc desc).length + 1) ^ ke)
    (hbounds : ∀ n input,
      (A n input).IsQueryBounded (cq * (n + input.length + 2) ^ dq) ∧
        (A n input).QueriesSatisfy fun req => req.2.length ≤ cq * (n + input.length + 2) ^ dq)
    (hchal : ∀ n,
      cq * (n + (2 * n + 2 * (F.encDesc (d n)).length +
        users n * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) + 2) + 2) ^ dq ≤
        challenges n) :
    ∀ n, ∀ desc ∈ (PMF.pure (d n)).support, ∀ pks : List (F.Carrier desc),
      pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, desc, pks⟩)).IsQueryBounded
        (challenges n) := by
  intro n desc hdesc pks hpks
  rw [PMF.mem_support_pure_iff] at hdesc
  subst hdesc
  have hlist : ∀ l : List (F.Carrier (d n)),
      (encList encBits (l.map (F.encode (d n)))).length ≤
        l.length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons hd tl ih =>
      have hhd := hele (d n) hd
      calc (encList encBits ((hd :: tl).map (F.encode (d n)))).length
          = 2 * (F.encode (d n) hd).length + 1 +
              (encList encBits (tl.map (F.encode (d n)))).length := by
            simp [encList_cons, length_delimit]
        _ ≤ (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) +
              tl.length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) :=
            Nat.add_le_add (by omega) ih
        _ = (hd :: tl).length * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) := by
            simp [List.length_cons, Nat.succ_mul]; ring
  have hlist_pks := hlist pks
  have hlen_inp :
      (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩).length ≤
        2 * n + 2 * (F.encDesc (d n)).length +
          users n * (2 * (ce * ((F.encDesc (d n)).length + 1) ^ ke) + 2) + 2 := by
    have henc : encList ⟨F.encode (d n), F.encode_injective (d n)⟩ pks =
        encList encBits (pks.map (F.encode (d n))) := by
      simp [encList, List.flatMap_map, Function.comp_def]
    simp only [encMultiUserPKInput_apply, encProd_apply, List.length_append, length_delimit,
      encUnary_apply, List.length_replicate, henc, encBits_apply]
    rw [hpks] at hlist_pks
    omega
  have hqb := (hbounds n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).1
  have hq_le :
      cq * (n + (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩).length + 2) ^ dq ≤
        challenges n :=
    (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)).trans (hchal n)
  exact hqb.mono hq_le

private theorem exists_uncapped_challenges {d : ℕ → F.Desc} {users : ℕ → ℕ}
    (hd : PolynomiallyBounded fun n => (F.encDesc (d n)).length)
    (husers : ComputableInPolyTime users encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp Unit Bool} (hA : IsOraclePPT encBool A) :
    ∃ challenges : ℕ → ℕ, ComputableInPolyTime challenges encUnary encUnary ∧
      ∀ n, ∀ desc ∈ (PMF.pure (d n)).support, ∀ pks : List (F.Carrier desc),
        pks.length = users n →
        (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, desc, pks⟩)).IsQueryBounded
          (challenges n) := by
  obtain ⟨cq, dq, hbounds⟩ := hA.query_bounds
  obtain ⟨ce, ke, hele⟩ := F.exists_length_encode_le
  obtain ⟨cd, kd, hdle⟩ := polynomiallyBounded_iff_le.mp hd
  let dLen : ℕ → ℕ := fun n => cd * (n + 1) ^ kd
  let pkBound : ℕ → ℕ :=
    fun n => 2 * n + 2 * dLen n + users n * (2 * (ce * (dLen n + 1) ^ ke) + 2) + 2
  let challenges : ℕ → ℕ := fun n => cq * (n + pkBound n + 2) ^ dq
  have hdLen : ComputableInPolyTime dLen encUnary encUnary := by
    unfold dLen
    polytime
  have hpkBound : ComputableInPolyTime pkBound encUnary encUnary := by
    unfold pkBound
    polytime
  have hch : ComputableInPolyTime challenges encUnary encUnary := by
    unfold challenges
    polytime
  exact ⟨challenges, hch,
    isQueryBounded_uncapped_pk d users challenges A hele hbounds fun n => by
      unfold challenges pkBound dLen
      gcongr <;> exact hdle n⟩

private theorem advantage_adaptiveElGamalProbReply_le (u : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (w : List Bool) (k : List Bool → Game) :
    Game.advantage ((ProbComp.eval (F.adaptiveElGamalProbReply u d n pks bit w)).bind k)
      ((F.adaptiveElGamalReply u (d n) pks bit w).bind k) ≤
      (F.order (d n) : ℝ≥0)⁻¹ + (1 : ℝ≥0) / 2 ^ n := by
  unfold adaptiveElGamalProbReply adaptiveElGamalReply
  cases decodeQueryWord w with
  | none => simp [ProbComp.eval_pure]
  | some qry =>
    cases hpk : pks[qry.userIdx]? with
    | none => simp [hpk, ProbComp.eval_pure]
    | some pkVal =>
      by_cases hg : (qry.userIdx < u && pkVal != 0 && F.isElem (d n, qry.leftMsg) &&
          F.isElem (d n, qry.rightMsg)) = true
      · have hpk_ne : pkVal ≠ 0 := by
          simp only [Bool.and_eq_true, bne_iff_ne] at hg
          exact hg.1.1.2
        have hmsg : F.isElem (d n, if bit then qry.rightMsg else qry.leftMsg) = true := by
          simp only [Bool.and_eq_true] at hg
          cases bit
          · exact hg.1.2
          · exact hg.2
        simp only [hpk, hg, ↓reduceIte]
        obtain ⟨mx, _, hmx⟩ := F.exists_decode_eq_some_of_isElem hmsg
        have henc := F.eval_elGamalEncryptProb_encode F.isElem_eq_true_iff d n pkVal mx hpk_ne
        rw [← hmx, henc]
        simp only [PMF.bind_bind, PMF.pure_bind, elGamalExplicitCoinPKEWith,
          Protocols.ExplicitCoinPKE.encrypt, pmf_norm, Function.comp_def, ← F.add_encode]
        let k' : ZMod (F.order (d n)) → Game := fun b =>
          k (encProd encBits encBits (F.encode (d n) (b • F.generator (d n)),
            F.add (d n, F.encode (d n) (b • pkVal), F.encode (d n) mx)))
        exact F.advantage_bind_sampleNonzeroExp_le n (d n) k'
      · simp [hpk, hg, ProbComp.eval_pure]

private theorem advantage_runWith_adaptiveProb_le (u q : ℕ) (d : ℕ → F.Desc) (n : ℕ)
    (pks : List (F.Carrier (d n))) (bit : Bool) (p : FunctionOracleComp Unit Bool) :
    ∀ cnt ≤ q,
      Game.advantage
        ((ProbOracleComp.runWith
          (fun req st => ProbComp.eval (F.adaptiveElGamalProbOracle u q d n pks bit req st))
          p cnt).map Prod.fst)
        ((ProbOracleComp.runWith (F.adaptiveElGamalOracle u q (d n) pks bit) p cnt).map Prod.fst) ≤
        ((q - cnt : ℕ) : ℝ≥0) * ((F.order (d n) : ℝ≥0)⁻¹ + (1 : ℝ≥0) / 2 ^ n) := by
  induction p with
  | pure a =>
    intro cnt _
    simp [ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    intro cnt hle
    cases op with
    | inl m =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl m) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl,
        ← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      exact Game.advantage_bind_le_nnreal _ _ _ fun a => ih a cnt hle
    | inr req =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr req) cont =
        ProbOracleComp.query req >>= cont from rfl]
      by_cases hlt : cnt < q
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          adaptiveElGamalProbOracle, adaptiveElGamalOracle, hlt, ite_true, pmf_norm]
        have hhead := F.advantage_adaptiveElGamalProbReply_le u d n pks bit req.2 fun ans =>
          (ProbOracleComp.runWith
            (fun r s => ProbComp.eval (F.adaptiveElGamalProbOracle u q d n pks bit r s))
            (cont ans) (cnt + 1)).map Prod.fst
        have htail := Game.advantage_bind_le_nnreal
          (F.adaptiveElGamalReply u (d n) pks bit req.2) _ _ fun ans => ih ans (cnt + 1) hlt
        refine (Game.advantage_triangle _ _ _).trans ((add_le_add hhead htail).trans_eq ?_)
        have hsub : q - cnt = (q - (cnt + 1)) + 1 := by omega
        rw [hsub]
        push_cast
        ring
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          adaptiveElGamalProbOracle, adaptiveElGamalOracle, hlt, ite_false, pmf_norm]
        exact ih [] cnt hle

/-- Explicit sampling-error distance between executable `ProbComp` `multiUserAdaptiveProbGame`
(using `F.sampleNonzeroExp` and `F.elGamalEncryptProb F.isElem`) and ideal
`multiUserAdaptiveGame`. -/
private theorem advantage_multiUserAdaptiveProbGame_multiUserAdaptiveGame_le (d : ℕ → F.Desc)
    (users challenges : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit Bool)
    (bit : Bool) (n : ℕ) :
    Game.advantage (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n))
      (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (users n + challenges n : ℝ≥0) * (F.order (d n) : ℝ≥0)⁻¹ +
        (users n + challenges n : ℝ≥0) / 2 ^ n := by
  let k_pks : List (F.Carrier (d n)) → Game := fun pks =>
    (ProbOracleComp.runWith
      (fun req st =>
        ProbComp.eval (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit req st))
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)) 0).map Prod.fst
  have hkeys : Game.advantage
      (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n))
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind
        fun α => k_pks (List.ofFn fun i => α i • F.generator (d n))) ≤
      (users n : ℝ≥0) * ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
    have hcl := Game.advantage_bind_le_of_closeTo
      (F.closeTo_replicateFin_sampleNonzeroExp n (d n) (users n)).symm
      fun α => k_pks (List.ofFn fun i => α i • F.generator (d n))
    refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_) hcl
    · simp only [multiUserAdaptiveProbGame, ← OracleComp.map_ofFn_replicateFin, k_pks,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbOracleComp.eval_runState,
        PMF.bind_map, Function.comp_def]
      congr 1 with x : 1
      simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap,
        List.map_ofFn, Function.comp_def, ← PMF.bind_pure_comp]
    · rw [PMF.iid_uniformOfFintype]
  have hq : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) (users n)).bind
        fun α => k_pks (List.ofFn fun i => α i • F.generator (d n)))
      (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A bit n) ≤
      (challenges n : ℝ≥0) * ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
    simp only [multiUserAdaptiveGame, Function.comp_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    simpa only [k_pks, Nat.sub_zero] using
      F.advantage_runWith_adaptiveProb_le (users n) (challenges n) d n
        (List.ofFn fun i => α i • F.generator (d n)) bit
        (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily
          ⟨n, d n, List.ofFn fun i => α i • F.generator (d n)⟩)) 0 (Nat.zero_le _)
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hkeys hq).trans_eq (by ring))

private theorem advantage_multiUserAdaptiveProbGame_le_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A false n)
        (F.multiUserAdaptiveGame (PMF.pure ∘ d) users challenges A true n) +
      2 * ((users n + challenges n : ℝ≥0) * (F.order (d n) : ℝ≥0)⁻¹ +
        (users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hp0 :=
    F.advantage_multiUserAdaptiveProbGame_multiUserAdaptiveGame_le d users challenges A false n
  have hp1 :=
    F.advantage_multiUserAdaptiveProbGame_multiUserAdaptiveGame_le d users challenges A true n
  exact (Game.advantage_four_hop_le hp0 hp1).trans_eq (by ring)

/-- Unconditional tight concrete reduction from executable `ProbComp` adaptive LR-oracle
multi-user ElGamal (`multiUserAdaptiveProbGame`, using `F.sampleNonzeroExp` and
`F.elGamalEncryptProb F.isElem`) to single-instance `DDH`, with factor `2` on left-vs-right
`advantage` and zero `users n * challenges n` hybrid loss. -/
theorem advantage_multiUserAdaptiveProbGame_le_ddh (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n)) ≤
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A false)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A false)) n) +
      Game.advantage
        (F.ddhRealGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A true)) n)
        (F.ddhRandomGame (PMF.pure ∘ d) (F.multiDDHToDDHDistinguisher users challenges
          (F.adaptiveToMultiDDH users challenges A true)) n) +
      2 * ((F.order (d n) : ℝ≥0)⁻¹ +
        (2 * users n * (1 + 2 * challenges n) : ℝ≥0) / 2 ^ n) +
      2 * ((users n + challenges n : ℝ≥0) * (F.order (d n) : ℝ≥0)⁻¹ +
        (users n + challenges n : ℝ≥0) / 2 ^ n) := by
  have hid := F.advantage_multiUserAdaptiveGame_le_ddh (PMF.pure ∘ d) users challenges A n
  simp only [Function.comp_apply, PMF.pure_apply, ite_mul, one_mul, zero_mul,
    tsum_ite_eq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hid
  exact (F.advantage_multiUserAdaptiveProbGame_le_ideal d users challenges A n).trans
    (add_le_add hid le_rfl)

/-- On any adversary making at most `challenges n` oracle queries, the uncapped executable
`ProbComp` adaptive LR game agrees identically with `multiUserAdaptiveProbGame`. -/
theorem multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded
    (d : ℕ → F.Desc) (users challenges : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit Bool) (bit : Bool) (n : ℕ)
    (hq : ∀ pks : List (F.Carrier (d n)), pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).IsQueryBounded
        (challenges n)) :
    ProbComp.eval (F.multiUserAdaptiveUncappedProbGame d users A bit n) =
      ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A bit n) := by
  unfold multiUserAdaptiveUncappedProbGame multiUserAdaptiveProbGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState]
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun α => ?_
  by_cases hα : (ProbComp.eval (OracleComp.replicate (users n) (F.sampleNonzeroExp n (d n)))) α = 0
  · simp [hα]
  · congr 1
    let pks := α.map fun a => (a : ZMod (F.order (d n))) • F.generator (d n)
    let reply : List Bool → PMF (List Bool) :=
      fun w => ProbComp.eval (F.adaptiveElGamalProbReply (users n) d n pks bit w)
    have hpks_len : pks.length = users n := by
      simp [pks, ((ProbComp.mem_support_replicate_iff _ _ _).mp hα).1]
    have hor : (fun req st =>
        ProbComp.eval (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit req st)) =
        fun req cnt => if cnt < challenges n then (reply req.2).map (·, cnt + 1)
          else PMF.pure ([], cnt) := by
      funext req cnt
      dsimp only [adaptiveElGamalProbOracle, reply]
      split_ifs <;> simp [ProbComp.eval_pure, ← PMF.bind_pure_comp]
    have hunc : (fun req st =>
        ProbComp.eval (F.adaptiveElGamalUncappedProbOracle (users n) d n pks bit req st)) =
        fun req _ => (reply req.2).map (·, ()) := by
      funext req _
      simp [adaptiveElGamalUncappedProbOracle, reply, ← PMF.bind_pure_comp]
    have heq := runWith_capped_eq_uncapped_of_isQueryBounded (challenges n) reply
      (hq pks hpks_len) 0 (by omega)
    rw [← hor, ← hunc] at heq
    have hres :
        (ProbOracleComp.runWith (fun req st => ProbComp.eval
          (F.adaptiveElGamalUncappedProbOracle (users n) d n pks bit req st))
          (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)) ()).bind
          (fun x => PMF.pure x.1) =
        (ProbOracleComp.runWith (fun req st => ProbComp.eval
          (F.adaptiveElGamalProbOracle (users n) (challenges n) d n pks bit req st))
          (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)) 0).bind
          (fun x => PMF.pure x.1) := by
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using heq.symm
    exact congrArg (fun m : PMF Bool => m b) hres

/-- Uniform `IsOraclePPT` IND-CPA security for executable `ProbComp` query-capped adaptive
LR-oracle multi-user, multi-challenge group-element ElGamal (`multiUserAdaptiveProbGame`, using
`F.sampleNonzeroExp` and `F.elGamalEncryptProb`) under `F.DDH (PMF.pure ∘ d)`. -/
theorem DDH.multiUserAdaptiveProb_indcpa {d : ℕ → F.Desc} {users challenges : ℕ → ℕ}
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∀ A : ℕ → List Bool → FunctionOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A false n))
        (ProbComp.eval (F.multiUserAdaptiveProbGame d users challenges A true n))) := by
  intro A hA
  have hideal := DDH.multiUserAdaptive_indcpa_ideal hDDH husers hchallenges A hA
  have hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
    simpa [Function.comp_apply, PMF.pure_apply, tsum_ite_eq] using
      hDDH.negligible_expected_inv_order
  have husers_poly : PolynomiallyBounded users := husers.polynomiallyBounded
  have hchall_poly : PolynomiallyBounded challenges := hchallenges.polynomiallyBounded
  negligible using F.advantage_multiUserAdaptiveProbGame_le_ideal d users challenges A

/-- Uniform `IsOraclePPT` IND-CPA security for executable `ProbComp` uncapped adaptive LR-oracle
multi-user, multi-challenge group-element ElGamal (`multiUserAdaptiveUncappedProbGame`, using
`F.sampleNonzeroExp` and `F.elGamalEncryptProb`) for any group description schedule `d` whose
encodings have polynomially bounded length, under `F.DDH (PMF.pure ∘ d)`. -/
theorem DDH.multiUserAdaptiveUncappedProb_indcpa {d : ℕ → F.Desc} {users : ℕ → ℕ}
    (hd : PolynomiallyBounded fun n => (F.encDesc (d n)).length)
    (hDDH : F.DDH (PMF.pure ∘ d))
    (husers : ComputableInPolyTime users encUnary encUnary) :
    ∀ A : ℕ → List Bool → FunctionOracleComp Unit Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.advantage
        (ProbComp.eval (F.multiUserAdaptiveUncappedProbGame d users A false n))
        (ProbComp.eval (F.multiUserAdaptiveUncappedProbGame d users A true n))) := by
  intro A hA
  obtain ⟨challenges, hch, hcap⟩ := exists_uncapped_challenges (F := F) hd husers hA
  have hneg := DDH.multiUserAdaptiveProb_indcpa hDDH husers hch A hA
  refine negligible_of_le hneg fun n => le_of_eq ?_
  have hcap_n : ∀ pks : List (F.Carrier (d n)), pks.length = users n →
      (A n (encMultiUserPKInput F.toPrimeOrderGroupFamily ⟨n, d n, pks⟩)).IsQueryBounded
        (challenges n) :=
    fun pks hpks => hcap n (d n) (by simp) pks hpks
  rw [F.multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded
      d users challenges A false n hcap_n,
    F.multiUserAdaptiveUncappedProbGame_eq_multiUserAdaptiveProbGame_of_isQueryBounded
      d users challenges A true n hcap_n]

end AdaptiveReductions

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
