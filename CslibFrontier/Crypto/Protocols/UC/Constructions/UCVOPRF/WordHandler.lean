/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.WordPorts
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Handler and Reply-Windowed Reduction PPT Combinators for `UCVOPRF`

Shared payload-length measures, lowered query-count bounds, and uniform strict oracle-PPT
combinators for reply-windowed `VOPRFExecSpec F` reductions, built on
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.WordPorts`.

Library infrastructure in this library's local pull-based UC word-port model (no cited theorem).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfROPayloadLen`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfExecPayloadLen`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfReqPayloadBound`: payload-length measures on decoded
  `VOPRFROQuery F`, `VOPRFExecSpec F`, and raw `voprfExecWire` request words.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfRedBaseGrowth`: shared per-query base encoded-state growth
  bound for the honest-server `UCVOPRF` reductions.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfExecWordHandler`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfGuardedWindowDrawRun`: guarded word-handler and
  draw-and-interpret reply-windowed reduction wrappers.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.computableInPolyTime_dleqVerifyTranscript`,
  `Cslib.Crypto.Protocols.UC.VOPRF.length_encDLEQTranscript_dleqVerifyTranscript_le`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isCostBounded_voprfChalCost_of_isQueryBounded`: word-level
  transcript and challenge-cost helpers.
* `Cslib.Crypto.Protocols.UC.VOPRF.computableInPolyTime_voprfRedBaseGrowth`,
  `Cslib.Crypto.Protocols.UC.VOPRF.polyBounded_voprfReqPayloadBound`: unary polynomial-time
  computability of `voprfRedBaseGrowth` and polynomial bound on `voprfReqPayloadBound`.
* `Cslib.Crypto.Protocols.UC.VOPRF.exists_poly_queryBound_voprfLowerWith`: uniform polynomial query
  bound on lowered strict-PPT absorbed environments.
* `Cslib.Crypto.Protocols.UC.VOPRF.runWith_voprfExecWordHandler_lowerWith`: exact execution
  equivalence between interpreting `ProbOracleComp.lowerWith` through `voprfExecWordHandler` and
  interpreting `voprfWindowProg` through the typed handler.
* `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_of_voprfROQuery_snd`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_of_voprfInput_snd`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_of_voprfNetQ_snd`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_voprfExecWordHandler`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isOraclePPTOn_voprfGuardedWindowDrawRun`: uniform strict
  oracle-PPT combinators for reply-windowed `VOPRFExecSpec F` reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Local query-equivalence `fun_prop` rules -/

@[local fun_prop]
private theorem computableInPolyTime_voprfInputEquiv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → VOPRFInput}
    (hf : ComputableInPolyTime f enc (voprfInputPort F descDecoder).query) :
    ComputableInPolyTime (fun a => voprfInputEquiv (f a)) enc
      (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits encUnit)))) :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_voprfNetQEquiv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → VOPRFNetQ}
    (hf : ComputableInPolyTime f enc (voprfOwnNetPort F descDecoder).query) :
    ComputableInPolyTime (fun a => voprfNetQEquiv (f a)) enc
      (encSum encUnit (encSum encUnit (encSum encBits
        (encSum encUnit (encSum encBits (encSum encUnit encVOPRFServerResp)))))) :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_voprfROQueryEquiv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → VOPRFROQuery F}
    (hf : ComputableInPolyTime f enc (voprfROPort F descDecoder).query) :
    ComputableInPolyTime (fun a => voprfROQueryEquiv F (f a)) enc
      (encSum (encProd F.encDesc encBits)
        (encSum (encProd encBits encBits) (encProd F.encDesc encDLEQTranscript))) :=
  hf.of_enc_eq fun _ => rfl

/-! ### Word-level transcript and challenge-cost helpers -/

/-- `dleqVerifyTranscript` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dleqVerifyTranscript (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {pk a b : α → List Bool}
    {π : α → DLEQProof}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pk enc encBits)
    (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits)
    (hπ : ComputableInPolyTime π enc encDLEQProof) :
    ComputableInPolyTime (fun x => dleqVerifyTranscript F (d x) (pk x) (a x) (b x) (π x))
      enc encDLEQTranscript := by
  unfold dleqVerifyTranscript
  fun_prop

/-- Whenever `pk`, `a`, and `b` are valid encoded group elements in `F.Carrier d`, the encoded
reconstructed transcript `dleqVerifyTranscript F d pk a b π` has length at most
`10 * F.elemLenBound d + 16`. -/
theorem length_encDLEQTranscript_dleqVerifyTranscript_le (F : DecodablePrimeOrderGroupFamily)
    {d : F.Desc} {pk a b : List Bool} (π : DLEQProof)
    (hpk : F.isElem (d, pk) = true) (ha : F.isElem (d, a) = true) (hb : F.isElem (d, b) = true) :
    (encDLEQTranscript (dleqVerifyTranscript F d pk a b π)).length ≤
      10 * F.elemLenBound d + 16 := by
  obtain ⟨PK, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hpk
  obtain ⟨A, -, rfl⟩ := F.exists_decode_eq_some_of_isElem ha
  obtain ⟨B, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hb
  have _ := F.length_encode_le_elemLenBound d PK
  have _ := F.length_encode_le_elemLenBound d A
  have _ := F.length_encode_le_elemLenBound d B
  have _ := F.length_encode_le_elemLenBound d
    ((π.resp : ZMod (F.order d)) • F.generator d + (π.chal : ZMod (F.order d)) • PK)
  have _ := F.length_encode_le_elemLenBound d
    ((π.resp : ZMod (F.order d)) • A + (π.chal : ZMod (F.order d)) • B)
  simp only [dleqVerifyTranscript, F.smul_encode, F.add_encode]
  enc_len [encDLEQTranscript_apply]

/-- Every `VOPRFExecSpec F` query has `voprfChalCost` at most `1`. -/
theorem isCostBounded_voprfChalCost_of_isQueryBounded {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {P : ProbOracleComp (VOPRFExecSpec F) α} {q : ℕ} (hQ : P.IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F)) P q := by
  refine hQ.of_le fun req => ?_
  rcases req with _ | (_ | (_ | (nq | (⟨_, roQ⟩ | roQ)))) <;> try exact Nat.zero_le _
  · cases nq <;> simp [voprfChalCost]
  · cases roQ <;> simp [voprfChalCost]
  · cases roQ <;> simp [voprfChalCost]

/-! ### Payload-length measure, base state growth, and lowered query-count bound -/

/-- Payload length measure on a `VOPRFROQuery F`. -/
@[expose] noncomputable def voprfROPayloadLen (F : DecodablePrimeOrderGroupFamily) :
    VOPRFROQuery F → ℕ
  | .hashGroup d' x => (F.encDesc d').length + x.length + F.elemLenBound d'
  | .hashOut x u => x.length + u.length
  | .hashChal d' tr =>
      (F.encDesc d').length + (encDLEQTranscript tr).length + (encNat (F.order d')).length

/-- Payload length measure on a decoded `VOPRFExecSpec F` query. -/
@[expose] noncomputable def voprfExecPayloadLen (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → ℕ
  | .inl (_, .serverEval m) => m.length
  | .inl (_, .eval m) => m.length
  | .inr (.inr (.inr (.inl (_, roQ)))) => voprfROPayloadLen F roQ
  | .inr (.inr (.inr (.inr roQ))) => voprfROPayloadLen F roQ
  | _ => 0

/-- Shared per-query base encoded-state growth bound for the honest-server `UCVOPRF` reductions
(`Q = 0` for the `C = ∅` Gap-CDH handler, total query budget `Q` for the `C = {1}` One-More Gap-DH
handler). -/
@[expose] noncomputable def voprfRedBaseGrowth (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (Q : ℕ) : ℕ :=
  32 * Q + 128 * F.elemLenBound d + 32 * (encNat (F.order d)).length + 16 * outBits κ + 256

/-- `voprfRedBaseGrowth` is computable in polynomial time (unary output). -/
@[fun_prop] theorem computableInPolyTime_voprfRedBaseGrowth (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    {α : Type} {enc : α ↪ List Bool} {κ Q : α → ℕ} {d : α → F.Desc}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hQ : ComputableInPolyTime Q enc encUnary) :
    ComputableInPolyTime (fun a => voprfRedBaseGrowth F outBits (κ a) (d a) (Q a))
      enc encUnary := by
  have _ := F.computableInPolyTime_elemLenBound hd
  have _ :=
    (ComputableInPolyTime.encoding_length encNat).comp (F.computableInPolyTime_order.comp hd)
  have _ := houtBits.comp hκ
  dsimp only [voprfRedBaseGrowth]
  realize_ppt

/-- Combined payload-length upper bound for a raw request word decoded on either channel of
`voprfExecWire F descDecoder`. -/
@[expose] noncomputable def voprfReqPayloadBound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) : ℕ :=
  voprfExecPayloadLen F (.inl ((voprfPartyPort F descDecoder).queryDecoder.decode req)) +
    voprfExecPayloadLen F (.inr ((voprfRealNetPort F descDecoder).queryDecoder.decode req))

/-- `voprfReqPayloadBound` is polynomially bounded in the raw request word length. -/
theorem polyBounded_voprfReqPayloadBound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    PolyBounded (fun w : List Bool => w.length) (voprfReqPayloadBound F descDecoder) := by
  have hro : ComputableInPolyTime (voprfROPayloadLen F)
      (voprfROPort F descDecoder).query encUnary :=
    (show ComputableInPolyTime (fun roQ => match voprfROQueryEquiv F roQ with
        | .inl (d', x) => (F.encDesc d').length + x.length + F.elemLenBound d'
        | .inr (.inl (x, u)) => x.length + u.length
        | .inr (.inr (d', tr)) =>
            (F.encDesc d').length + (encDLEQTranscript tr).length + (encNat (F.order d')).length)
        (voprfROPort F descDecoder).query encUnary by
      have _ := ComputableInPolyTime.encoding_length encDLEQTranscript
      have _ := ComputableInPolyTime.encoding_length encNat
      realize_ppt).of_enc_eq fun roQ => by cases roQ <;> rfl
  have _ : ∀ {α : Type} {enc : α ↪ List Bool} {f : α → VOPRFROQuery F},
      ComputableInPolyTime f enc (voprfROPort F descDecoder).query →
      ComputableInPolyTime (fun a => voprfROPayloadLen F (f a)) enc encUnary :=
    fun hf => hro.comp hf
  have hp : ComputableInPolyTime (fun req => voprfExecPayloadLen F
      (.inl ((voprfPartyPort F descDecoder).queryDecoder.decode req))) encBits encUnary :=
    (show ComputableInPolyTime (fun req => match voprfInputEquiv
          ((voprfPartyPort F descDecoder).queryDecoder.decode req).2 with
        | .inr (.inl m) | .inr (.inr (.inr (.inl m))) => m.length | _ => 0) encBits encUnary by
      realize_ppt [voprfPartyPort, WordPort.party]).of_enc_eq fun req => by
        rcases (voprfPartyPort F descDecoder).queryDecoder.decode req with ⟨_, inp⟩
        cases inp <;> rfl
  have hn : ComputableInPolyTime (fun req => voprfExecPayloadLen F
      (.inr ((voprfRealNetPort F descDecoder).queryDecoder.decode req))) encBits encUnary :=
    (show ComputableInPolyTime (fun req =>
        match (voprfRealNetPort F descDecoder).queryDecoder.decode req with
        | .inr (.inr (.inl (_, roQ))) | .inr (.inr (.inr roQ)) => voprfROPayloadLen F roQ
        | _ => 0) encBits encUnary by
      realize_ppt [voprfRealNetPort, WordPort.sum, WordPort.party]).of_enc_eq fun req => by
        rcases (voprfRealNetPort F descDecoder).queryDecoder.decode req with
          _ | (_ | (⟨_, _⟩ | _)) <;> rfl
  unfold voprfReqPayloadBound
  simpa only [encBits_apply, encUnary_apply, List.length_replicate] using
    (hp.unary_add' hn).polyBounded_length

/-- Uniform polynomial query-count bound on lowered executions
`(absorbAdversary C A Z κ z).lowerWith` across all supported `(d, z)` from strict-PPT `gen`,
`draw`, and absorbed environment `hZ'`. -/
theorem exists_poly_queryBound_voprfLowerWith (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (C : Finset (Fin 2))
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hdraw : IsPPTOn encUnary encBits draw)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder)) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ κ d z, d ∈ (gen κ).eval.support → z ∈ (draw κ).eval.support →
        ((absorbAdversary C A Z κ z).lowerWith (voprfExecWire F descDecoder)
          (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded (Q κ) := by
  obtain ⟨cg, dg, hglen⟩ := hgen.length_le
  obtain ⟨cz, dz, hzlen⟩ := hdraw.length_le
  obtain ⟨cr, dr, hrlen⟩ :=
    (computableInPolyTime_voprfReplyCap F outBits elemCap houtBits
      helemCap).polyBounded_length.exists_le
  obtain ⟨cq, dq, hqb⟩ := hZ'.query_bounds
  let Ldesc (κ : ℕ) : ℕ := cg * (κ + 1) ^ dg
  let Laux (κ : ℕ) : ℕ := cz * (κ + 1) ^ dz
  let Lcap (κ : ℕ) : ℕ := cr * (2 * κ + Ldesc κ + 2) ^ dr
  let Q (κ : ℕ) : ℕ := cq * (2 * κ + 4 * Lcap κ + Laux κ + 6) ^ dq
  have hQpoly : PolynomiallyBounded Q := by
    dsimp only [Q, Lcap, Ldesc, Laux]
    fun_prop
  refine ⟨Q, hQpoly, fun κ d z hd hz => ?_⟩
  have hdl : (F.encDesc d).length ≤ Ldesc κ := by
    simpa only [encUnary_apply, List.length_replicate] using hglen κ d hd
  have hzl : z.length ≤ Laux κ := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hzlen κ z hz
  have hcap : voprfReplyCap F outBits elemCap κ d ≤ Lcap κ := by
    have hr := hrlen (κ, d)
    simp only [encUnary_apply, List.length_replicate] at hr
    exact hr.trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left (by enc_len) dr))
  exact (hqb ⟨κ, voprfReplyCap F outBits elemCap κ d, z⟩).1.mono
    (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by enc_len [encEnvParam_apply]) dq))

/-! ### Shared word-handler and reduction PPT combinators for `VOPRFExecSpec F` -/

/-- Lift a typed `VOPRFExecSpec F` transition handler to a `voprfExecWire` word handler,
short-circuiting to `([], st)` whenever `guard a = false`. -/
@[expose] noncomputable def voprfExecWordHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {Op Caller State : Type}
    (guard : Caller → Bool)
    (step : Caller → (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      State → FunctionOracleComp Op (VOPRFExecSpec F q × State))
    (a : Caller) (req : (voprfExecWire F descDecoder).Channel × List Bool) (st : State) :
    FunctionOracleComp Op (List Bool × State) :=
  if guard a then
    let I := voprfExecWire F descDecoder
    let q := I.decodeQuery req.1 req.2
    (fun p => (I.reply q p.1, p.2)) <$> step a q st
  else
    pure ([], st)

open ProbOracleComp in
/-- Whenever `guard a = true`, interpreting a lowered program `P.lowerWith` through
`voprfExecWordHandler` has the exact same joint law against every external oracle as interpreting
`voprfWindowProg` through `step a`. -/
theorem runWith_voprfExecWordHandler_lowerWith {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op Caller State ExtState α : Type}
    {guard : Caller → Bool}
    (step : Caller → (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      State → FunctionOracleComp Op (VOPRFExecSpec F q × State))
    {a : Caller} (hg : guard a = true) (lim : ℕ)
    (oracle : Op × List Bool → StateT ExtState PMF (List Bool))
    (P : ProbOracleComp (VOPRFExecSpec F) α) (init : State) (ext : ExtState) :
    runWith oracle
        (oprfRunInterpret (voprfExecWordHandler F descDecoder guard step a)
          (P.lowerWith (voprfExecWire F descDecoder) lim) init) ext =
      runWith oracle
        (oprfRunInterpret (step a) (voprfWindowProg F descDecoder lim P) init) ext := by
  rw [oprfRunInterpret, oprfRunInterpret, runWith_run_interpret, runWith_run_interpret,
    voprfWindowProg, lowerWith, runWith_simulate, runWith_simulate]
  refine congrArg (PMF.map _) (congrArg (fun h => runWith h _ (init, ext)) ?_)
  funext q ⟨st, e⟩
  rw [WordInterface.lowerQuery, runWith_map, runWith_map, runWith_map, runWith_query, runWith_query]
  dsimp only [StateT.run, voprfExecWordHandler]
  simp only [hg, ↓reduceIte, runWith_map, PMF.map_comp]
  have hq := (voprfExecWire F descDecoder).decodeQuery_request q
  generalize (voprfExecWire F descDecoder).decodeQuery
    ((voprfExecWire F descDecoder).channel q)
    ((voprfExecWire F descDecoder).request q) = q' at hq ⊢
  subst hq
  rfl

/-- Split an `IsOraclePPTOn` goal whose second input is a `VOPRFROQuery F` into its three
constructor branches. -/
theorem isOraclePPTOn_of_voprfROQuery_snd {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op α β : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × VOPRFROQuery F → FunctionOracleComp Op β}
    (hHG : IsOraclePPTOn (encProd ea (encProd F.encDesc encBits)) eb
      fun ⟨a, d, x⟩ => f (a, .hashGroup d x))
    (hHO : IsOraclePPTOn (encProd ea (encProd encBits encBits)) eb
      fun ⟨a, x, u⟩ => f (a, .hashOut x u))
    (hHC : IsOraclePPTOn (encProd ea (encProd F.encDesc encDLEQTranscript)) eb
      fun ⟨a, d, tr⟩ => f (a, .hashChal d tr)) :
    IsOraclePPTOn (encProd ea (voprfROPort F descDecoder).query) eb f :=
  IsOraclePPTOn.transport_snd (voprfROQueryEquiv F)
    (computableInPolyTime_voprfROQueryEquiv F descDecoder .id')
    (IsOraclePPTOn.of_sum_snd hHG (IsOraclePPTOn.of_sum_snd hHO hHC))

/-- Split an `IsOraclePPTOn` goal whose second input is a `VOPRFInput` into its five constructor
branches. -/
theorem isOraclePPTOn_of_voprfInput_snd {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op α β : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × VOPRFInput → FunctionOracleComp Op β}
    (hParams : IsOraclePPTOn ea eb fun a => f (a, .params))
    (hServerEval : IsOraclePPTOn (encProd ea encBits) eb fun p => f (p.1, .serverEval p.2))
    (hAllow : IsOraclePPTOn ea eb fun a => f (a, .allow))
    (hEval : IsOraclePPTOn (encProd ea encBits) eb fun p => f (p.1, .eval p.2))
    (hPoll : IsOraclePPTOn ea eb fun a => f (a, .poll)) :
    IsOraclePPTOn (encProd ea (voprfInputPort F descDecoder).query) eb f := by
  let drop {g : α → FunctionOracleComp Op β} (h : IsOraclePPTOn ea eb g) :
      IsOraclePPTOn (encProd ea encUnit) eb fun p => g p.1 := h.preprocess (by fun_prop)
  exact IsOraclePPTOn.transport_snd voprfInputEquiv
    (computableInPolyTime_voprfInputEquiv F descDecoder .id')
    (IsOraclePPTOn.of_sum_snd (drop hParams)
      (IsOraclePPTOn.of_sum_snd hServerEval
        (IsOraclePPTOn.of_sum_snd (drop hAllow)
          (IsOraclePPTOn.of_sum_snd hEval (drop hPoll)))))

/-- Split an `IsOraclePPTOn` goal whose second input is a `VOPRFNetQ` into its seven constructor
branches. -/
theorem isOraclePPTOn_of_voprfNetQ_snd {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op α β : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × VOPRFNetQ → FunctionOracleComp Op β}
    (hReadParams : IsOraclePPTOn ea eb fun a => f (a, .readParams))
    (hPublishPK : IsOraclePPTOn ea eb fun a => f (a, .publishPK))
    (hRegisterPK : IsOraclePPTOn (encProd ea encBits) eb fun p => f (p.1, .registerPK p.2))
    (hReadBlinded : IsOraclePPTOn ea eb fun a => f (a, .readBlinded))
    (hDeliverToServer : IsOraclePPTOn (encProd ea encBits) eb
      fun p => f (p.1, .deliverToServer p.2))
    (hReadResponse : IsOraclePPTOn ea eb fun a => f (a, .readResponse))
    (hDeliverToClient : IsOraclePPTOn (encProd ea encVOPRFServerResp) eb
      fun p => f (p.1, .deliverToClient p.2)) :
    IsOraclePPTOn (encProd ea (voprfOwnNetPort F descDecoder).query) eb f := by
  let drop {g : α → FunctionOracleComp Op β} (h : IsOraclePPTOn ea eb g) :
      IsOraclePPTOn (encProd ea encUnit) eb fun p => g p.1 := h.preprocess (by fun_prop)
  exact IsOraclePPTOn.transport_snd voprfNetQEquiv
    (computableInPolyTime_voprfNetQEquiv F descDecoder .id')
    (IsOraclePPTOn.of_sum_snd (drop hReadParams)
      (IsOraclePPTOn.of_sum_snd (drop hPublishPK)
        (IsOraclePPTOn.of_sum_snd hRegisterPK
          (IsOraclePPTOn.of_sum_snd (drop hReadBlinded)
            (IsOraclePPTOn.of_sum_snd hDeliverToServer
              (IsOraclePPTOn.of_sum_snd (drop hReadResponse) hDeliverToClient))))))

/-- Certify `voprfExecWordHandler` from its party-`0`, party-`1`, routed-party, network, routed-RO,
and direct-RO typed branches. -/
theorem isOraclePPTOn_voprfExecWordHandler {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {Op Caller State : Type} [DecidableEq Op]
    {encCaller : Caller ↪ List Bool} {encState : State ↪ List Bool}
    {guard : Caller → Bool}
    {step : Caller → (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      State → FunctionOracleComp Op (VOPRFExecSpec F q × State)}
    (hguard : ComputableInPolyTime guard encCaller encBool)
    (hParty0 : IsOraclePPTOn
      (encProd (encProd encCaller encState) (voprfInputPort F descDecoder).query)
      (encProd (encSilentOption (voprfInputPort F descDecoder).reply) encState)
      fun ⟨⟨a, st⟩, x⟩ => step a (.inl (0, x)) st)
    (hParty1 : IsOraclePPTOn
      (encProd (encProd encCaller encState) (voprfInputPort F descDecoder).query)
      (encProd (encSilentOption (voprfInputPort F descDecoder).reply) encState)
      fun ⟨⟨a, st⟩, x⟩ => step a (.inl (1, x)) st)
    (hNetParty : IsOraclePPTOn
      (encProd (encProd encCaller encState) (voprfPartyPort F descDecoder).query)
      (encProd (voprfRealNetPort F descDecoder).reply encState)
      fun ⟨⟨a, st⟩, x⟩ => step a (.inr (.inl x)) st)
    (hNetOwn : IsOraclePPTOn
      (encProd (encProd encCaller encState) (voprfOwnNetPort F descDecoder).query)
      (encProd (voprfRealNetPort F descDecoder).reply encState)
      fun ⟨⟨a, st⟩, x⟩ => step a (.inr (.inr (.inl x))) st)
    (hNetRoutedRO : IsOraclePPTOn
      (encProd (encProd encCaller encState) (WordPort.party (voprfROPort F descDecoder)).query)
      (encProd (voprfRealNetPort F descDecoder).reply encState)
      fun ⟨⟨a, st⟩, x⟩ => step a (.inr (.inr (.inr (.inl x)))) st)
    (hNetRO : IsOraclePPTOn
      (encProd (encProd encCaller encState) (voprfROPort F descDecoder).query)
      (encProd (voprfRealNetPort F descDecoder).reply encState)
      fun ⟨⟨a, st⟩, x⟩ => step a (.inr (.inr (.inr (.inr x)))) st) :
    IsOraclePPTOn
      (encHandlerCall encCaller (encFinite (voprfExecWire F descDecoder).Channel) encState)
      (encProd encBits encState)
      (fun ⟨a, req, st⟩ => voprfExecWordHandler F descDecoder guard step a req st) := by
  let EC := encHandlerCall encCaller (encFinite (voprfExecWire F descDecoder).Channel) encState
  let EP := encProd encCaller encState
  let partyCh : (voprfExecWire F descDecoder).Channel := .inl PUnit.unit
  have : Finite Op := hParty0.finite_operations
  have hParty : IsOraclePPTOn (encProd EP (voprfPartyPort F descDecoder).query)
      (encProd (voprfPartyPort F descDecoder).reply encState)
      (fun ⟨⟨a, st⟩, q⟩ => step a (.inl q) st) :=
    (show IsOraclePPTOn (encProd EP (voprfPartyPort F descDecoder).query)
        (encProd (voprfPartyPort F descDecoder).reply encState)
        fun p => if p.2.1 = 0 then step p.1.1 (.inl (0, p.2.2)) p.1.2
          else step p.1.1 (.inl (1, p.2.2)) p.1.2 by
      realize_ppt [voprfPartyPort, WordPort.party]).of_eq fun ⟨⟨_, _⟩, ⟨i, _⟩⟩ => by
      fin_cases i <;> rfl
  have hNet : IsOraclePPTOn (encProd EP (voprfRealNetPort F descDecoder).query)
      (encProd (voprfRealNetPort F descDecoder).reply encState)
      (fun ⟨⟨a, st⟩, q⟩ => step a (.inr q) st) :=
    IsOraclePPTOn.of_sum_snd hNetParty
      (IsOraclePPTOn.of_sum_snd hNetOwn (IsOraclePPTOn.of_sum_snd hNetRoutedRO hNetRO))
  have hPartyWord := (hParty.preprocess (input := EC)
      (prepare := fun ⟨a, req, st⟩ =>
        ((a, st), (voprfPartyPort F descDecoder).queryDecoder.decode req.2))
      (by
        dsimp only [EC, EP, encHandlerCall]
        fun_prop)).map
    (f := fun r => ((voprfPartyPort F descDecoder).reply r.1, r.2))
    (output := encProd encBits encState) (by fun_prop)
  have hNetWord := (hNet.preprocess (input := EC)
      (prepare := fun ⟨a, req, st⟩ =>
        ((a, st), (voprfRealNetPort F descDecoder).queryDecoder.decode req.2))
      (by
        dsimp only [EC, EP, encHandlerCall]
        fun_prop)).map
    (f := fun r => ((voprfRealNetPort F descDecoder).reply r.1, r.2))
    (output := encProd encBits encState) (by fun_prop)
  have hMain : IsOraclePPTOn EC (encProd encBits encState) fun x =>
      if guard x.1 then
        if x.2.1.1 = partyCh then
          (fun r => ((voprfPartyPort F descDecoder).reply r.1, r.2)) <$>
            step x.1 (.inl ((voprfPartyPort F descDecoder).queryDecoder.decode x.2.1.2)) x.2.2
        else
          (fun r => ((voprfRealNetPort F descDecoder).reply r.1, r.2)) <$>
            step x.1 (.inr ((voprfRealNetPort F descDecoder).queryDecoder.decode x.2.1.2)) x.2.2
      else pure ([], x.2.2) := by
    dsimp only [EC, encHandlerCall]
    realize_ppt
  refine hMain.of_eq fun ⟨a, ⟨ch, _⟩, _⟩ => ?_
  dsimp only [voprfExecWordHandler]
  cases guard a with
  | false => rfl
  | true =>
    rcases ch with ⟨⟩ | ⟨⟩ <;> simp only [partyCh, ↓reduceIte] <;> rfl

/-- Guarded draw-and-interpret runner on the reply-windowed absorbed execution
`voprfWindowProg F descDecoder (voprfReplyCap F outBits elemCap (secParam inp) (desc inp))`,
returning `fallback` when `guard inp = false`. -/
@[expose] noncomputable def voprfGuardedWindowDrawRun (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR Op Inp State Out : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (C : Finset (Fin 2))
    (secParam : Inp → ℕ) (desc : Inp → F.Desc) (guard : Inp → Bool)
    (step : Inp → (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      State → FunctionOracleComp Op (VOPRFExecSpec F q × State))
    (init : State) (extract : State → Out) (fallback : Out) (inp : Inp) :
    FunctionOracleComp Op Out :=
  if guard inp then do
    let z ← ProbOracleComp.sample (draw (secParam inp))
    let res ← oprfRunInterpret (step inp)
      (voprfWindowProg F descDecoder
        (voprfReplyCap F outBits elemCap (secParam inp) (desc inp))
        (absorbAdversary C A Z (secParam inp) z)) init
    return extract res.2
  else
    pure fallback

open ProbOracleComp in
/-- Certify a guarded draw-and-interpret reply-windowed `VOPRFExecSpec F` reduction directly from
its word-handler certificate and per-call encoded-state growth bound, with no `VOPRFElemBoundedAt`
premise. -/
theorem isOraclePPTOn_voprfGuardedWindowDrawRun {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    {AdvQ AdvR Op Inp State Out : Type} [DecidableEq Op]
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (C : Finset (Fin 2))
    {encInp : Inp ↪ List Bool} {encState : State ↪ List Bool} {encOut : Out ↪ List Bool}
    {secParam : Inp → ℕ} {desc : Inp → F.Desc} {guard : Inp → Bool}
    {step : Inp → (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      State → FunctionOracleComp Op (VOPRFExecSpec F q × State)}
    (init : State) {extract : State → Out} (fallback : Out)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary)
    (hZ' : (absorbAdversary C A Z).IsPPT (voprfPartyPort F descDecoder)
      (voprfRealNetPort F descDecoder))
    (hdraw : IsPPTOn encUnary encBits draw)
    (hκ : ComputableInPolyTime secParam encInp encUnary)
    (hd : ComputableInPolyTime desc encInp F.encDesc)
    (hguard : ComputableInPolyTime guard encInp encBool)
    (hextract : ComputableInPolyTime extract encState encOut)
    (hHandler : IsOraclePPTOn
      (encHandlerCall encInp (encFinite (voprfExecWire F descDecoder).Channel) encState)
      (encProd encBits encState)
      (fun ⟨inp, req, st⟩ => voprfExecWordHandler F descDecoder guard step inp req st))
    (growthInv : Inp → ℕ → State → Prop)
    (hGrowthInit : ∀ inp, guard inp = true → growthInv inp 0 init)
    (coeff : ℕ) (baseGrowth : Inp → ℕ → ℕ)
    (hbaseGrowth : ComputableInPolyTime (fun p : Inp × ℕ => baseGrowth p.1 p.2)
      (encProd encInp encUnary) encUnary)
    (hStepPreserve : ∀ inp k Q q st, guard inp = true → k < Q → growthInv inp k st →
      ∀ {ExtState : Type} (oracle : Op × List Bool → StateT ExtState PMF (List Bool))
        (ext : ExtState) {rep : VOPRFExecSpec F q} {st' : State} {ext' : ExtState},
        ((rep, st'), ext') ∈ (ProbOracleComp.runWith oracle (step inp q st) ext).support →
        growthInv inp (k + 1) st' ∧
          (encState st').length ≤
            (encState st).length + (coeff * voprfExecPayloadLen F q + baseGrowth inp Q)) :
    IsOraclePPTOn encInp encOut
      (voprfGuardedWindowDrawRun F descDecoder outBits elemCap A Z draw C secParam desc guard step
        init extract fallback) := by
  let I := voprfExecWire F descDecoder
  let wh (a : Inp × List Bool) := voprfExecWordHandler F descDecoder guard step a.1
  let prepare (a : Inp × List Bool) : EnvParam :=
    ⟨secParam a.1, voprfReplyCap F outBits elemCap (secParam a.1) (desc a.1), a.2⟩
  have _ := computableInPolyTime_voprfReplyCap F outBits elemCap houtBits helemCap
  have hprepare : ComputableInPolyTime prepare (encProd encInp encBits) encEnvParam := by fun_prop
  obtain ⟨cD, dD, hbounds⟩ := hZ'.query_bounds
  obtain ⟨cP, dP, hcP⟩ := (polyBounded_voprfReqPayloadBound F descDecoder).exists_le
  let budget (a : Inp × List Bool) : ℕ := cD * ((encEnvParam (prepare a)).length + 1) ^ dD
  have _ := (ComputableInPolyTime.encoding_length encEnvParam).comp hprepare
  have hbudget : ComputableInPolyTime budget (encProd encInp encBits) encUnary := by fun_prop
  let growth (a : Inp × List Bool) := coeff * (cP * (budget a + 1) ^ dP) + baseGrowth a.1 (budget a)
  have hgrowth : ComputableInPolyTime growth (encProd encInp encBits) encUnary := by fun_prop
  let runLowered (a : Inp × List Bool) := oprfRunInterpret (wh a)
    ((absorbAdversary C A Z (secParam a.1) a.2).lowerWith I
      (voprfReplyCap F outBits elemCap (secParam a.1) (desc a.1))) init
  have hsub : IsOraclePPTOn (encProd encInp encBits) (encProd encBool encState) runLowered :=
    hZ'.run_interpret_preprocess_open_of_budget
      (operationEncoding := encFinite I.Channel) (stateEncoding := encState) hprepare
      (hHandler.preprocess (input := encHandlerCall (encProd encInp encBits) _ encState)
        (prepare := fun ⟨a, rest⟩ => (a.1, rest)) (by fun_prop [encHandlerCall]))
      (.const init) hbudget (fun a => (hbounds (prepare a)).1) (fun a => (hbounds (prepare a)).2)
      (fun a k st => guard a.1 = true → growthInv a.1 k st) (fun a hg => hGrowthInit a.1 hg)
      (by simpa only [encUnary_apply, List.length_replicate] using hgrowth.polyBounded_length)
      (fun a k ⟨ch, w⟩ st hk hreq hinv _ hres => by
        obtain ⟨_, oracle, ext, _, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hres
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        cases hg : guard a.1 with
        | false =>
          supp_cases hrun [wh, voprfExecWordHandler, hg, Bool.false_eq_true, ↓reduceIte,
            runWith_norm]
          exact ⟨fun h => absurd (hg ▸ h) Bool.false_ne_true, Nat.le_add_right _ _⟩
        | true =>
          supp_cases hrun [wh, voprfExecWordHandler, hg, ↓reduceIte, runWith_map] with
            ⟨⟨⟨_, _⟩, _⟩, hstep, heq⟩
          obtain ⟨hinv', hlen'⟩ := hStepPreserve a.1 k (budget a) (I.decodeQuery ch w)
            st hg hk (hinv hg) oracle ext hstep
          have hdec : voprfExecPayloadLen F (I.decodeQuery ch w) ≤
              voprfReqPayloadBound F descDecoder w := by
            rcases ch with ⟨⟩ | ⟨⟩ <;>
              first | exact Nat.le_add_right _ _ | exact Nat.le_add_left _ _
          exact congrArg (fun p => p.1.2) heq ▸ ⟨fun _ => hinv', hlen'.trans (Nat.add_le_add_left
            (Nat.add_le_add_right (Nat.mul_le_mul_left coeff
              ((hdec.trans (hcP w)).trans (by gcongr))) _) _)⟩)
  have : Finite Op := hHandler.finite_operations
  have hLowered : IsOraclePPTOn encInp encOut fun inp => if guard inp then do
      let z ← ProbOracleComp.sample (draw (secParam inp))
      let res ← runLowered (inp, z)
      return extract res.2
    else pure fallback := by realize_ppt
  refine hLowered.congr fun inp _ oracle ext => ?_
  dsimp only [voprfGuardedWindowDrawRun]
  cases hg : guard inp with
  | false => rfl
  | true =>
    simp only [↓reduceIte, runLowered, runWith_bind, runWith_sample, runWith_pure, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind · _)
      (runWith_voprfExecWordHandler_lowerWith descDecoder step hg _ oracle _ init ext))

end Cslib.Crypto.Protocols.UC.VOPRF

end
