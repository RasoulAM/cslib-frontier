/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.SubPPT
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for `multiHComHybridWord` and `multiHComWordProtocol`

Certifies uniform strict polynomial time for the word-state counterpart of `multiHComProtocol`
(`MultiHComProtocol.lean`, #1212): each embedded pairwise `fHCom2Word` subroutine
(`multiHComPairSubsWord_isPPT`), the `n`-party multi-session hybrid protocol
(`multiHComHybridWord_isPPT`), and the composed `fHCom2Word`-hybrid protocol
(`multiHComWordProtocol_isPPT`).

The association-list word states (`MultiHComPartyWordState`, `MultiHComPubWordState`,
`MultiHComHybridWordState`), protocol definitions (`multiHComPairSubsWord`, `multiHComHybridWord`,
`multiHComWordProtocol`), and exact UC execution equivalences (`eval_exec_multiHComPairSubsWord_eq`,
`eval_exec_composeFamily_multiHComHybridWord_eq`, `eval_exec_multiHComWordProtocol_eq`) are publicly
imported from `MultiHComProtocolWord.Hybrid`; the certified network word ports
(`multiHComNetPort`, `multiHComSubNetPort`, `multiHComCompNetPort`, `multiHComRealNetPort`) are
publicly imported from `MultiHComSimWord.Ports`, reusing `multiHComPartyPort` from
`MultiHComPorts.lean`, while `MultiHComProtocolWord.multiHComSubPartyPort` aliases
`WordPort.party hcomIn`.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComPairSubsWord_isPPT`: uniform strict-PPT certificate for each
  embedded pairwise `fHCom2Word` session `multiHComPairSubsWord n cap e` over
  `(multiHComSubPartyPort n, hcom2BackPort)`.
* `Cslib.Crypto.Protocols.UC.multiHComHybridWord_isPPT`: uniform strict-PPT certificate
  (`HetMultiHybridProtocol.IsPPT`) for `multiHComHybridWord n cap` over
  `(multiHComPartyPort n, multiHComNetPort n, fun _ => multiHComSubPartyPort n)`.
* `Cslib.Crypto.Protocols.UC.multiHComHybridWord_exists_steady_cert`: steady strict-PPT certificate
  and polynomial-time per-activation request-cost budget for `multiHComHybridWord n cap`, enabling
  composition with alternative pairwise subroutine protocols.
* `Cslib.Crypto.Protocols.UC.multiHComWordProtocol_reply_le`: linear encoded reply-length bound
  for `corruptRouter C (multiHComWordProtocol ...)`.
* `Cslib.Crypto.Protocols.UC.multiHComWordProtocol_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for `multiHComWordProtocol n cap` over
  `(multiHComPartyPort n, multiHComCompNetPort n)`.

## Scope and guarantees

1. **Fixed party count `n ≥ 1`:** all three strict-PPT certificates hold for every fixed `n : ℕ`
   with `[NeZero n]` (including `n = 1`, where `pairCount 1 = 0`, and `n = 2`, where
   `pairCount 2 = 1`) and every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to
   binary `encNat`. The party count `n` is a constant, not a function of `κ`. At `n = 0`,
   `MultiHComCompNetQ 0` is empty so no total word port exists, while the exact execution
   equivalences in `MultiHComProtocolWord.Hybrid` still hold.
2. **Steady composition:** `multiHComHybridWord`'s additive encoded-state growth depends only on
   the decoded request length and the constant `n` (never on `PPTParam.replyBound` or the current
   state), and its per-activation `WordInterface.requestCost` is bounded by a polynomial in `κ` and
   the decoded request length, so `multiHComWordProtocol_isPPT` composes via
   `StepPolyBounded.isPPT_comp` against the polynomially step-bounded `sessionRouter` certificate.
3. **Model boundary:** only the word-state protocol and its pairwise `fHCom2Word` hybrid network
   are certified here (no word-state simulator or `Computational.EmulatesOn` theorem is proved in
   this module). `multiHComHybridWord` retains `MultiHComProtocol.lean`'s implicit non-equivocating
   authenticated broadcast (`MultiHComHybridWordState.pub`) and unconditional synchronous abort
   (`MultiHComHybridWordState.setAbortAll`) in this library's static-corruption, pull-based
   word-port UC model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Total party-port word interface for each embedded `fHCom2Word` session (`WordPort.party
hcomIn`). -/
abbrev MultiHComProtocolWord.multiHComSubPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × HComInput) (Option HComOutput) :=
  WordPort.party hcomIn

open Turing.MultiTapeTM Cslib.Probability MultiHComProtocolWord

private theorem encMultiHComNetQ_apply {n : ℕ} (q : MultiHComNetQ n) :
    encMultiHComNetQ n q = encMultiHComNetQPayload n (multiHComNetQEquiv n q) := rfl

private theorem encMultiHComCompNetQ_apply {n : ℕ} (q : MultiHComCompNetQ n) :
    encMultiHComCompNetQ n q = encMultiHComCompNetQPayload n (multiNetQEquiv _ _ _ q) := rfl

/-! ### Encoded-state length and growth bounds -/

private theorem length_encHybrid {n : ℕ} (st : MultiHComHybridWordState n) :
    (encMultiHComHybridWordState n st).length =
      2 * (encFinFn n (encMultiHComPartyWordState n) st.party).length +
      (encMultiHComPubWordState n st.pub).length + 1 := by
  enc_len [encMultiHComHybridWordState_apply, encMultiHComHybridWordStateFields]

private theorem length_updParty_le {n : ℕ} (st : MultiHComHybridWordState n) (i : Fin n)
    (p' : MultiHComPartyWordState n) {d : ℕ}
    (hp : (encMultiHComPartyWordState n p').length ≤
      (encMultiHComPartyWordState n (st.party i)).length + d) :
    (encMultiHComHybridWordState n (st.updParty i p')).length ≤
      (encMultiHComHybridWordState n st).length + 4 * d := by
  have hu := length_encFinFn_update_le (encMultiHComPartyWordState n) st.party i p' hp
  rw [length_encHybrid, length_encHybrid]
  dsimp only [MultiHComHybridWordState.updParty]
  omega

private theorem length_setPub_le {n : ℕ} (st : MultiHComHybridWordState n)
    (pub' : MultiHComPubWordState n) {d : ℕ}
    (hp : (encMultiHComPubWordState n pub').length ≤
      (encMultiHComPubWordState n st.pub).length + d) :
    (encMultiHComHybridWordState n { st with pub := pub' }).length ≤
      (encMultiHComHybridWordState n st).length + d := by
  rw [length_encHybrid, length_encHybrid]
  dsimp only
  omega

private theorem length_setAbortAll_le {n : ℕ} (C : Finset (Fin n)) (sender : Fin n)
    (st : MultiHComHybridWordState n) :
    (encMultiHComHybridWordState n (st.setAbortAll C sender)).length ≤
      (encMultiHComHybridWordState n st).length + 4 * n * (2 * n + 1) := by
  have hp := length_setAbortAll_party_le C sender st
  rw [length_encHybrid, length_encHybrid]
  change 2 * (encFinFn n (encMultiHComPartyWordState n) (st.setAbortAll C sender).party).length +
      (encMultiHComPubWordState n st.pub).length + 1 ≤ _
  nlinarith

private abbrev hybridGrowthConst (n : ℕ) : ℕ := 4 * n * (2 * n + 1) + 128

private abbrev NetGrowsBy {n : ℕ} (st : MultiHComHybridWordState n) (q : MultiHComNetQ n) :
    MultiHComNetR × MultiHComHybridWordState n → Prop :=
  fun y => (encMultiHComHybridWordState n y.2).length ≤
    (encMultiHComHybridWordState n st).length +
      (64 * (encMultiHComNetQ n q).length + hybridGrowthConst n)

private abbrev pubGrows {n : ℕ} (st : MultiHComHybridWordState n) (q : MultiHComNetQ n)
    (pub' : MultiHComPubWordState n) : Prop :=
  (encMultiHComPubWordState n pub').length ≤
    (encMultiHComPubWordState n st.pub).length + (8 * (encMultiHComNetQ n q).length + 12)

private theorem allOut_stay {n : ℕ} {r : MultiHComNetR} {st : MultiHComHybridWordState n}
    {q : MultiHComNetQ n} :
    AllOut (NetGrowsBy st q) (pure (r, st) : ProbOracleComp (MultiHComSubSpec n) _) :=
  allOut_pure (Nat.le_add_right _ _)

private theorem allOut_updParty {n : ℕ} {r : MultiHComNetR}
    {st : MultiHComHybridWordState n} {q : MultiHComNetQ n} {i : Fin n}
    {p' : MultiHComPartyWordState n}
    (hp : (encMultiHComPartyWordState n p').length ≤
      (encMultiHComPartyWordState n (st.party i)).length +
        (8 * (encMultiHComNetQ n q).length + 12)) :
    AllOut (NetGrowsBy st q)
      (pure (r, st.updParty i p') : ProbOracleComp (MultiHComSubSpec n) _) :=
  allOut_pure (by
    have hu := length_updParty_le st i p' hp
    change (encMultiHComHybridWordState n (st.updParty i p')).length ≤
      (encMultiHComHybridWordState n st).length + (64 * (encMultiHComNetQ n q).length +
        hybridGrowthConst n)
    dsimp only [hybridGrowthConst]; omega)

private theorem allOut_setPub {n : ℕ} {r : MultiHComNetR}
    {st : MultiHComHybridWordState n} {q : MultiHComNetQ n} {pub' : MultiHComPubWordState n}
    (hp : pubGrows st q pub') :
    AllOut (NetGrowsBy st q)
      (pure (r, { st with pub := pub' }) : ProbOracleComp (MultiHComSubSpec n) _) :=
  allOut_pure (by
    have hs := length_setPub_le st pub' hp
    change (encMultiHComHybridWordState n { st with pub := pub' }).length ≤
      (encMultiHComHybridWordState n st).length + (64 * (encMultiHComNetQ n q).length +
        hybridGrowthConst n)
    dsimp only [hybridGrowthConst]; omega)

private theorem allOut_if_stay {n : ℕ} {r : MultiHComNetR} {st : MultiHComHybridWordState n}
    {q : MultiHComNetQ n} {P : Prop} [Decidable P]
    {t : ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n)}
    (ht : P → AllOut (NetGrowsBy st q) t) :
    AllOut (NetGrowsBy st q) (if P then t else pure (r, st)) := by
  split_ifs with h
  · exact ht h
  · exact allOut_stay

private theorem allOut_dite_stay {n : ℕ} {r : MultiHComNetR} {st : MultiHComHybridWordState n}
    {q : MultiHComNetQ n} {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n)}
    (ht : ∀ h, AllOut (NetGrowsBy st q) (t h)) :
    AllOut (NetGrowsBy st q) (dite P t fun _ => pure (r, st)) := by
  split_ifs with h
  · exact ht h
  · exact allOut_stay

private theorem allOut_if_else {n : ℕ} {st : MultiHComHybridWordState n} {q : MultiHComNetQ n}
    {P : Prop} [Decidable P]
    {a b : ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n)}
    (ha : P → AllOut (NetGrowsBy st q) a) (hb : ¬P → AllOut (NetGrowsBy st q) b) :
    AllOut (NetGrowsBy st q) (if P then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

local macro "enc_pub_netq" : tactic =>
  `(tactic| enc_len [pubGrows, length_encPub, encList_cons, encMultiHComNetQ_apply,
    multiHComNetQEquiv, Equiv.coe_fn_mk])

local macro "enc_party_netq" : tactic =>
  `(tactic| enc_len [length_encParty, encList_cons, encMultiHComNetQ_apply, multiHComNetQEquiv,
    Equiv.coe_fn_mk])

local macro "enc_netq" : tactic =>
  `(tactic| enc_len [encMultiHComNetQ_apply, multiHComNetQEquiv, Equiv.coe_fn_mk, encVerKey_apply,
    encVerKeyFields])

private theorem allOut_netHandleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridWordState n) :
    AllOut (NetGrowsBy st q) (netHandleWord κ c C q st) := by
  cases q with
  | commitData sender id =>
    dsimp only [netHandleWord, netCommitData]
    refine allOut_if_stay fun _ => ?_
    cases (st.party sender).localBit.lookup id
    · exact allOut_stay
    · exact allOut_bind fun _ => allOut_updParty (by enc_party_netq)
  | commitMask ck =>
    dsimp only [netHandleWord, netCommitMask]
    exact allOut_if_stay fun _ => allOut_bind fun _ => allOut_bind fun _ =>
      allOut_updParty (by enc_len [length_encParty, encList_cons, encMultiHComNetQ_apply,
        multiHComNetQEquiv, Equiv.coe_fn_mk, encCheckKey_apply, encCheckKeyFields, encMaskKey])
  | ackMask vk =>
    have hp : pubGrows st (.ackMask vk)
        { st.pub with pubAckMask := vk :: st.pub.pubAckMask } := by enc_pub_netq
    dsimp only [netHandleWord, netAckMask]
    exact allOut_dite_stay fun _ => allOut_if_stay fun _ => allOut_if_else
      (fun _ => allOut_setPub hp) fun _ =>
      allOut_bind fun _ => allOut_bind fun _ => allOut_if_stay fun _ => allOut_setPub hp
  | sampleChallenge ck b =>
    have hp (ch : Bool) : pubGrows st (.sampleChallenge ck b)
        { st.pub with challenge := (ck, ch) :: st.pub.challenge } := by enc_pub_netq
    dsimp only [netHandleWord, netSampleChallenge]
    exact allOut_if_stay fun _ => allOut_if_else (fun _ => allOut_setPub (hp b)) fun _ =>
      allOut_bind fun ch => allOut_setPub (hp ch)
  | respondCheck ck b =>
    have hp (z : Bool) : pubGrows st (.respondCheck ck b)
        { st.pub with response := (ck, z) :: st.pub.response } := by enc_pub_netq
    dsimp only [netHandleWord, netRespondCheck]
    refine allOut_if_stay fun _ => ?_
    cases st.pub.challenge.lookup ck
    · exact allOut_stay
    · exact allOut_if_else (fun _ => allOut_setPub (hp b)) fun _ =>
        allOut_if_stay fun _ => allOut_bind fun _ => allOut_setPub (hp _)
  | verifyCheck vk =>
    have hp : pubGrows st (.verifyCheck vk)
        { st.pub with pubVer := vk :: st.pub.pubVer } := by enc_pub_netq
    dsimp only [netHandleWord, netVerifyCheck]
    refine allOut_dite_stay fun _ => allOut_if_stay fun _ => ?_
    split
    · exact allOut_if_else (fun _ => allOut_setPub hp) fun _ =>
        allOut_bind fun _ => allOut_if_stay fun _ => allOut_setPub hp
    · exact allOut_stay
  | deliverCommit r sender id =>
    dsimp only [netHandleWord, netDeliverCommit]
    exact allOut_if_stay fun _ => allOut_updParty (by enc_party_netq)
  | execOpen sender ids =>
    dsimp only [netHandleWord, netExecOpen]
    exact allOut_if_stay fun _ => allOut_bind fun _ => allOut_updParty (by enc_party_netq)
  | deliverOpen r sender ids =>
    dsimp only [netHandleWord, netDeliverOpen]
    refine allOut_dite_stay fun _ => allOut_if_stay fun _ => allOut_bind fun res => ?_
    cases extractPairOpened (ids.map (multiHComDataSlot n κ)) res
    · exact allOut_stay
    · exact allOut_updParty (by enc_party_netq)
  | abort sender =>
    dsimp only [netHandleWord]
    exact allOut_pure ((length_setAbortAll_le C sender st).trans
      (Nat.add_le_add_left (by dsimp only [hybridGrowthConst]; omega) _))

/-! ### Strict-PPT certificate for `multiHComHybridWord` -/

private noncomputable def multiHComHybridWordCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (multiHComHybridWord n cap) (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)) :=
  .ofDecoder (multiHComHybridWordStateDecoder n) (multiHComPartyPort n) (multiHComNetPort n) {}
    (fun κ C => (multiHComHybridWord n cap κ C).handle)
    (fun κ q st =>
      let r := (st.party q.1).stepInput (cap κ) q.1 q.2
      (r.1, st.updParty q.1 r.2)) 64 (fun _ => hybridGrowthConst n) (.const _) (fun _ _ _ _ => rfl)
    (by
      have hstep := computable_partyStepInput n
      have hmem : ComputableInPolyTime (fun x : Finset (Fin n) × Fin n => decide (x.2 ∈ x.1))
          (encProd (encFinite (Finset (Fin n))) (encFinEnum (Fin n))) encBool := .of_finite _
      have hparty : ComputableInPolyTime
          (fun x : (PPTParam n × MultiHComHybridWordState n) × (Fin n × MultiHComInput n) =>
            x.1.2.party x.2.1)
          (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n))
            (multiHComPartyPort n).query) (encMultiHComPartyWordState n) :=
        ComputableInPolyTime.finFn_apply'
          (encMultiHComHybridWordState_party_polyTime n (by realize_ppt)) (by realize_ppt)
      simp only [MultiHComHybridWordState.updParty]
      realize_ppt)
    (oppt_netHandleWord n hcap)
    (fun p q st => (length_updParty_le st q.1 _
      (d := 8 * ((multiHComPartyPort n).query q).length + 16)
      (length_partyStepInput_le (cap p.secParam) q (st.party q.1))).trans
        (by dsimp only [hybridGrowthConst]; omega))
    (fun p q st y hy => allOut_netHandleWord p.secParam (cap p.secParam) p.corrupted q st y
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy))

/-- In the word-port UC model over `(multiHComSubPartyPort n, hcom2BackPort)`, every embedded
pairwise `fHCom2Word` subroutine `multiHComPairSubsWord n cap e` is uniform strict PPT for every
fixed `n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem multiHComPairSubsWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (e : Fin (pairCount n)) :
    (multiHComPairSubsWord n cap e).IsPPT (multiHComSubPartyPort n) hcom2BackPort :=
  let ⟨_, _, certs, _⟩ := pairSubsWord_exists_poly_cert n hcap
  ⟨certs e⟩

/-- In the word-port UC model over
`(multiHComPartyPort n, multiHComNetPort n, fun _ => multiHComSubPartyPort n)`,
`multiHComHybridWord n cap` is uniform strict PPT (`HetMultiHybridProtocol.IsPPT`) for every fixed
`n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem multiHComHybridWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    HetMultiHybridProtocol.IsPPT (multiHComHybridWord n cap)
      (multiHComPartyPort n) (multiHComNetPort n) (fun _ => multiHComSubPartyPort n) :=
  ⟨multiHComHybridWordCert n hcap⟩

/-! ### Per-activation request-cost bounds and `multiHComWordProtocol_isPPT` -/

private theorem isCostBounded_sample_zero {n : ℕ} [NeZero n] {α : Type} (p : ProbComp α) :
    (ProbOracleComp.sample (spec := MultiHComSubSpec n) p).IsCostBounded (subIface n).requestCost
      0 := by
  induction p with
  | pure a => exact .pure a 0
  | liftBind k cont ih =>
    exact OracleComp.IsCostBounded.liftBind (Sum.inl k) _ 0 ih

private abbrev slotStride (n κ : ℕ) : ℕ := n * (κ + 1) + 1

private theorem length_dataSlot_le (n κ id : ℕ) :
    (encNat (multiHComDataSlot n κ id)).length ≤ (encNat id).length + slotStride n κ :=
  (length_encNat_mul_le id (slotStride n κ)).trans
    (Nat.add_le_add_left (length_encNat_le_self _) _)

private theorem length_maskSlot_le {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) :
    (encNat (multiHComMaskSlot κ id k t)).length ≤
      (encNat id).length + (encNat t).length + 2 * slotStride n κ + 4 := by
  have hds := length_dataSlot_le n κ id
  have hk : (encNat (k.val * (κ + 1))).length ≤ slotStride n κ :=
    (length_encNat_le_self _).trans
      ((Nat.mul_le_mul_right (κ + 1) k.isLt.le).trans (Nat.le_succ _))
  have h1 := length_encNat_add_le_add (id * slotStride n κ + 1 + k.val * (κ + 1)) t
  have h2 := length_encNat_add_le_add (id * slotStride n κ + 1) (k.val * (κ + 1))
  have h3 := length_encNat_add_le (id * slotStride n κ) 1
  dsimp only [multiHComMaskSlot, multiHComDataSlot, slotStride] at hds hk h1 h2 h3 ⊢
  omega

private theorem length_checkIds_le {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) (ch : Bool) :
    (encList encNat (multiHComCheckIds κ id k t ch)).length ≤
      4 * (encNat id).length + 2 * (encNat t).length + 6 * slotStride n κ + 10 := by
  have hds := length_dataSlot_le n κ id
  have hms := length_maskSlot_le κ id k t
  cases ch <;> simp only [multiHComCheckIds, Bool.false_eq_true, ↓reduceIte] <;>
    enc_len [encList_cons]

private theorem length_map_dataSlot_le (n κ : ℕ) (ids : List ℕ) :
    (encList encNat (ids.map (multiHComDataSlot n κ))).length ≤
      (2 * slotStride n κ + 1) * (encList encNat ids).length := by
  induction ids with
  | nil => simp
  | cons id rest ih =>
    have hds := length_dataSlot_le n κ id
    have hcons1 : (encList encNat (multiHComDataSlot n κ id ::
        rest.map (multiHComDataSlot n κ))).length =
        2 * (encNat (multiHComDataSlot n κ id)).length + 1 +
          (encList encNat (rest.map (multiHComDataSlot n κ))).length := by
      enc_len [encList_cons]
    have hcons2 : (encList encNat (id :: rest)).length =
        (2 * (encNat id).length + 1) + (encList encNat rest).length := by
      enc_len [encList_cons]
    simp only [List.map_cons, hcons1, hcons2, Nat.mul_add]
    have hmul : 2 * slotStride n κ ≤ 2 * slotStride n κ * (2 * (encNat id).length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith

private abbrev netBudgetOfLen (n κ qlen : ℕ) : ℕ :=
  (n + 2) * (16 * slotStride n κ * (qlen + 1) + 4 * n + 64)

private theorem netBudget_of_single (n κ qlen B : ℕ)
    (hB : B ≤ 16 * slotStride n κ * (qlen + 1) + 4 * n + 64) :
    n * B ≤ netBudgetOfLen n κ qlen :=
  Nat.mul_le_mul (by omega) hB

private theorem length_ck_fields_le {n : ℕ} (ck : CheckKey n) :
    (encNat ck.id).length + (encNat ck.round).length ≤ (encCheckKey n ck).length := by
  enc_len [encCheckKey_apply, encCheckKeyFields]

private theorem isCostBounded_qAllPeers_budget {n : ℕ} [NeZero n] {α : Type}
    (κ qlen : ℕ) (sender : Fin n) (x : HComInput) (a : α)
    (hx : (encHComInput x).length ≤ 16 * slotStride n κ * (qlen + 1) + 32) :
    (qAllPeers sender x >>= fun _ => pure a).IsCostBounded (subIface n).requestCost
      (netBudgetOfLen n κ qlen) :=
  (isCostBounded_qAllPeers sender x).bind_pure.mono
    (netBudget_of_single n κ qlen _ (by omega))

private theorem isCostBounded_qPairSub_budget {n : ℕ} [NeZero n] {α : Type}
    (κ qlen : ℕ) {i j : Fin n} (hne : i ≠ j) (x : HComInput)
    {k : Option HComOutput → ProbOracleComp (MultiHComSubSpec n) α}
    (hx : (encHComInput x).length ≤ 16 * slotStride n κ * (qlen + 1) + 32)
    (hk : ∀ r, (k r).IsCostBounded (subIface n).requestCost 0) :
    (qPairSub i j hne x >>= k).IsCostBounded (subIface n).requestCost
      (netBudgetOfLen n κ qlen) := by
  refine ((isCostBounded_qPairSub hne x).bind hk).mono ?_
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2))
  nlinarith

private theorem length_checkIds_budget {n : ℕ} (κ qlen : ℕ) (ck : CheckKey n) (ch : Bool)
    (hq : (encCheckKey n ck).length ≤ qlen) :
    (encList encNat (multiHComCheckIds κ ck.id ck.challenger ck.round ch)).length + 8 ≤
      16 * slotStride n κ * (qlen + 1) + 32 := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  have hck := length_ck_fields_le ck
  have hids := length_checkIds_le κ ck.id ck.challenger ck.round ch
  nlinarith

private theorem length_map_dataSlot_budget (n κ qlen : ℕ) (ids : List ℕ)
    (hq : (encList encNat ids).length ≤ qlen) :
    (encList encNat (ids.map (multiHComDataSlot n κ))).length + 8 ≤
      16 * slotStride n κ * (qlen + 1) + 32 := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  have hm := length_map_dataSlot_le n κ ids
  nlinarith

private theorem length_encHComInput_commit (s : ℕ) (b : Bool) :
    (encHComInput (.commit s b)).length ≤ 2 * (encNat s).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComInput_queryCommit (s : ℕ) :
    (encHComInput (.queryCommit s)).length ≤ (encNat s).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComInput_openLin (ids : List ℕ) :
    (encHComInput (.openLin ids)).length ≤ (encList encNat ids).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_encHComInput_queryOpen (ids : List ℕ) :
    (encHComInput (.queryOpen ids)).length ≤ (encList encNat ids).length + 8 := by
  enc_len [encHComInput_apply, encHComInput_toSum]

private theorem isCostBounded_if_pure {n : ℕ} [NeZero n] {α : Type} {P : Prop} [Decidable P]
    {t : ProbOracleComp (MultiHComSubSpec n) α} {r : α} {B : ℕ}
    (ht : P → t.IsCostBounded (subIface n).requestCost B) :
    (if P then t else pure r).IsCostBounded (subIface n).requestCost B := by
  split_ifs with h
  · exact ht h
  · exact (OracleComp.IsCostBounded.pure r 0).mono (Nat.zero_le B)

private theorem isCostBounded_dite_pure {n : ℕ} [NeZero n] {α : Type} {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (MultiHComSubSpec n) α} {r : α} {B : ℕ}
    (ht : ∀ h, (t h).IsCostBounded (subIface n).requestCost B) :
    (dite P t fun _ => pure r).IsCostBounded (subIface n).requestCost B := by
  split_ifs with h
  · exact ht h
  · exact (OracleComp.IsCostBounded.pure r 0).mono (Nat.zero_le B)

private theorem isCostBounded_pure_if {n : ℕ} [NeZero n] {α : Type} {P : Prop} [Decidable P]
    {t : ProbOracleComp (MultiHComSubSpec n) α} {r : α} {B : ℕ}
    (ht : ¬P → t.IsCostBounded (subIface n).requestCost B) :
    (if P then pure r else t).IsCostBounded (subIface n).requestCost B := by
  split_ifs with h
  · exact (OracleComp.IsCostBounded.pure r 0).mono (Nat.zero_le B)
  · exact ht h

private theorem isCostBounded_netHandleWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridWordState n) :
    (netHandleWord κ c C q st).IsCostBounded (subIface n).requestCost
      (netBudgetOfLen n κ (encMultiHComNetQ n q).length) := by
  have hS : 1 ≤ slotStride n κ := Nat.succ_pos _
  cases q with
  | abort _ => exact .pure _ _
  | deliverCommit _ _ _ =>
    dsimp only [netHandleWord, netDeliverCommit]
    split_ifs <;> exact .pure _ _
  | sampleChallenge _ _ =>
    dsimp only [netHandleWord, netSampleChallenge]
    exact isCostBounded_if_pure fun _ => isCostBounded_pure_if fun _ =>
      (isCostBounded_sample_zero unifBool).bind_pure.mono (Nat.zero_le _)
  | commitMask ck =>
    dsimp only [netHandleWord, netCommitMask]
    refine isCostBounded_if_pure fun _ => ((isCostBounded_sample_zero unifBool).bind fun r =>
      isCostBounded_qAllPeers_budget κ (encMultiHComNetQ n (.commitMask ck)).length ck.sender _ _
        (by nlinarith [(by enc_netq : (encCheckKey n ck).length ≤
              (encMultiHComNetQ n (.commitMask ck)).length), length_ck_fields_le ck,
            length_maskSlot_le κ ck.id ck.challenger ck.round, length_encHComInput_commit
              (multiHComMaskSlot κ ck.id ck.challenger ck.round) r])).mono (by omega)
  | ackMask vk =>
    dsimp only [netHandleWord, netAckMask]
    refine isCostBounded_dite_pure fun hne => isCostBounded_if_pure fun _ =>
      isCostBounded_pure_if fun _ => ((isCostBounded_qPairSub hne _).bind fun _ =>
        (isCostBounded_qPairSub hne _).bind (m := 0) fun _ => by split_ifs <;> exact .pure _ 0).mono
          (le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2)))
    nlinarith [(by enc_netq : (encCheckKey n vk.check).length ≤ (encMultiHComNetQ n
        (.ackMask vk)).length), length_ck_fields_le vk.check, length_dataSlot_le n κ vk.check.id,
      length_maskSlot_le κ vk.check.id vk.check.challenger vk.check.round,
      length_encHComInput_queryCommit (multiHComDataSlot n κ vk.check.id),
      length_encHComInput_queryCommit (multiHComMaskSlot κ vk.check.id vk.check.challenger
        vk.check.round)]
  | commitData sender id =>
    dsimp only [netHandleWord, netCommitData]
    refine isCostBounded_if_pure fun _ => ?_
    cases (st.party sender).localBit.lookup id <;> [exact .pure _ _; exact
      isCostBounded_qAllPeers_budget κ _ sender _ _ ((length_encHComInput_commit _ _).trans (by
        nlinarith [(by enc_netq : (encNat id).length ≤ (encMultiHComNetQ n (.commitData sender
          id)).length), length_dataSlot_le n κ id]))]
  | respondCheck ck b =>
    dsimp only [netHandleWord, netRespondCheck]
    refine isCostBounded_if_pure fun _ => ?_
    cases st.pub.challenge.lookup ck <;> [exact .pure _ _; exact isCostBounded_pure_if fun _ =>
      isCostBounded_if_pure fun _ => isCostBounded_qAllPeers_budget κ _ ck.sender _ _
        ((length_encHComInput_openLin _).trans (length_checkIds_budget κ _ ck _ (by enc_netq)))]
  | verifyCheck vk =>
    dsimp only [netHandleWord, netVerifyCheck]
    refine isCostBounded_dite_pure fun hne => isCostBounded_if_pure fun _ => ?_
    split <;> [exact isCostBounded_pure_if fun _ => isCostBounded_qPairSub_budget κ _ hne _
      ((length_encHComInput_queryOpen _).trans (length_checkIds_budget κ _ vk.check _
        (by enc_netq))) (fun _ => by split_ifs <;> exact .pure _ 0); exact .pure _ _]
  | execOpen sender ids =>
    dsimp only [netHandleWord, netExecOpen]
    refine isCostBounded_if_pure fun _ => isCostBounded_qAllPeers_budget κ _ sender _ _
      ((length_encHComInput_openLin _).trans (length_map_dataSlot_budget n κ _ ids (by enc_netq)))
  | deliverOpen r sender ids =>
    dsimp only [netHandleWord, netDeliverOpen]
    refine isCostBounded_dite_pure fun hne => isCostBounded_if_pure fun _ =>
      isCostBounded_qPairSub_budget κ _ hne _ ((length_encHComInput_queryOpen _).trans
        (length_map_dataSlot_budget n κ _ ids (by enc_netq)))
        fun res => by cases extractPairOpened _ res <;> exact .pure _ 0

private def compNetBudget (n : ℕ) [NeZero n] (p : PPTParam n) (w : List Bool) : ℕ :=
  netBudgetOfLen n p.secParam
    ((multiHComCompNetPort n).query ((multiHComCompNetPort n).queryDecoder.decode w)).length

private theorem computable_compNetBudget (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun x : PPTParam n × List Bool => compNetBudget n x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
  have hnorm := (multiHComCompNetPort n).queryDecoder.computableInPolyTime.encoding_comp
  have hqlen : ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        ((multiHComCompNetPort n).query
          ((multiHComCompNetPort n).queryDecoder.decode x.2)).length)
      (encProd (encPPTParam n) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (hnorm.comp (.snd _ _))
  realize_ppt [compNetBudget, netBudgetOfLen, slotStride]

private theorem multiHComCompNet_inl (n : ℕ) [NeZero n] (r : MultiHComNetR) :
    (multiHComCompNetPort n).reply (.inl r) = false :: (multiHComNetPort n).reply r := rfl

private theorem multiHComCompNet_inr (n : ℕ) [NeZero n]
    (r : RoutedNetR HComOutput (Option HComOutput)) :
    (multiHComCompNetPort n).reply (.inr r) = true :: (multiHComSubNetPort n).reply r := rfl

private theorem multiHComPairSubsWord_reply_le {n : ℕ} [NeZero n] (cap' : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (lim : ℕ) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (s : (multiHComPairSubsWord n cap' e κ C).State)
    {r : RoutedNetR HComOutput (Option HComOutput)}
    {s' : (multiHComPairSubsWord n cap' e κ C).State}
    (hr : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
        (((UC.corruptRouter C (multiHComPairSubsWord n cap' e κ C)).handle (.inr subQ)).run s))) :
    ((multiHComSubNetPort n).reply r).length ≤
      2 * ((multiHComSubNetPort n).query subQ).length + 8 := by
  refine (routeCorrupt_step_bounds (multiHComPairSubsWord n cap' e κ C) C WordInterface.empty lim
    (hcomIn.party (n := n)) hcom2BackPort (fun _ => 0) (fun L => 2 * L + 8)
    (fun _ => by omega) (Nat.zero_le _) hr (fun i x _ r0 _ h0 => ⟨?_, Nat.zero_le _⟩)
    (fun bq _ r0 _ h0 => ⟨?_, Nat.zero_le _⟩)).1.trans_eq (Nat.zero_add _)
  · dsimp only [multiHComPairSubsWord, Protocol.embedPair] at h0
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;>
      simp only [hpi] at h0 <;>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h0)
    · exact Nat.zero_le _
    · rename_i role
      have hx : (encHComInput x).length ≤ ((hcomIn.party (n := n)).query (i, x)).length := by
        change _ ≤ (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length
        rw [length_encProd]
        exact Nat.le_add_left _ _
      exact (length_encHCom2WordState_reply_stepInput_le role x s).trans (by omega)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h0)
    exact (length_encHCom2WordState_reply_stepBackdoor_le bq s).trans (Nat.le_add_left _ _)

private theorem multiHComWordProtocol_party_reply_le {n : ℕ} [NeZero n] (cap' : ℕ → ℕ) (κ : ℕ)
    (i : Fin n) (x : MultiHComInput n) (s : MultiHComHybridWordState n)
    {r0 : Option (MultiHComOutput n)}
    (hr : r0 = none ∨ r0 = ((s.party i).stepInput (cap' κ) i x).1) :
    ((multiHComPartyPort n).reply r0).length ≤
      2 * ((multiHComPartyPort n).query (i, x)).length + 4 := by
  have hu : (encUnit ()).length = 0 := rfl
  rcases hr with rfl | rfl
  · change (encSilentOption (encMultiHComOutput n) none).length ≤ _
    enc_len
  · cases x with
    | commit _ _ | openLin _ =>
      dsimp only [MultiHComPartyWordState.stepInput]
      change (encSilentOption (encMultiHComOutput n) _).length ≤ _
      split_ifs <;> enc_len
    | queryCommit sender id =>
      dsimp only [MultiHComPartyWordState.stepInput]
      change (encSilentOption (encMultiHComOutput n) _).length ≤
        2 * (encProd (encFinEnum (Fin n)) (encMultiHComInput n)
          (i, .queryCommit sender id)).length + 4
      split_ifs <;> enc_len [encMultiHComInput_apply, multiHComInputEquiv,
        encMultiHComOutput_apply, multiHComOutputEquiv, Equiv.coe_fn_mk]
    | queryOpen sender ids =>
      dsimp only [MultiHComPartyWordState.stepInput]
      change (encSilentOption (encMultiHComOutput n) _).length ≤
        2 * (encProd (encFinEnum (Fin n)) (encMultiHComInput n)
          (i, .queryOpen sender ids)).length + 4
      cases (s.party i).opened.lookup (sender, ids) <;> split_ifs <;>
        enc_len [encMultiHComInput_apply, multiHComInputEquiv, encMultiHComOutput_apply,
          multiHComOutputEquiv, Equiv.coe_fn_mk]

private theorem reply_fst_of_support_lowerWith_eq {α β σ : Type} {f : α → β × σ} {lim : ℕ}
    {m₁ : ProbOracleComp OracleSpec.empty (β × σ)} {m₂ : ProbOracleComp OracleSpec.empty α}
    {y : β × σ} (hm : m₁ = f <$> m₂)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim m₁)) :
    ∃ a ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim m₂),
      (f a).1 = y.1 := by
  obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
    ((congrArg OracleComp.support ((congrArg (ProbOracleComp.lowerWith WordInterface.empty lim)
      hm).trans (ProbOracleComp.simulate_map _ _ _))) ▸ hy)
  exact ⟨a, ha, rfl⟩

/-- Combined linear reply-length bound for every
`UC.corruptRouter C (multiHComWordProtocol n cap' κ C)` step over
`(multiHComPartyPort n, multiHComRealNetPort n)`. -/
theorem multiHComWordProtocol_reply_le {n : ℕ} [NeZero n] (cap' : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (lim : ℕ) (q : (Fin n × MultiHComInput n) ⊕ MultiHComRealQ n)
    (s : (multiHComWordProtocol n cap' κ C).State)
    (y : protocolSpec n (MultiHComInput n) (MultiHComOutput n)
        (MultiHComRealQ n) (MultiHComRealR n) q × (multiHComWordProtocol n cap' κ C).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((UC.corruptRouter C (multiHComWordProtocol n cap' κ C)).handle q).run s))) :
    ((WordInterface.protocol (multiHComPartyPort n) (multiHComRealNetPort n)).reply q y.1).length ≤
      2 * ((WordInterface.protocol (multiHComPartyPort n) (multiHComRealNetPort n)).request
        q).length + 2 * (pairCount n + 1) + 20 := by
  refine (routeCorrupt_step_bounds (multiHComWordProtocol n cap' κ C) C WordInterface.empty lim
    (multiHComPartyPort n) (multiHComCompNetPort n) (fun _ => 0)
    (fun L => 2 * L + 2 * (pairCount n + 1) + 20) (fun _ => by omega) (Nat.zero_le _) hy
    (fun i x _ r _ hr => ⟨?_, Nat.zero_le _⟩)
    (fun bq _ r _ hr => ⟨?_, Nat.zero_le _⟩)).1.trans_eq (Nat.zero_add _)
  · dsimp only [multiHComWordProtocol, composeFamily, pkgComposeHetFamily, pkgMultiHybridWrap,
      multiHComHybridWord, liftHetMultiParty, Machine.comp, StateT.run] at hr
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hr <;>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    · exact (multiHComWordProtocol_party_reply_le cap' κ i x s.1 (.inl rfl)).trans (by omega)
    · exact (multiHComWordProtocol_party_reply_le cap' κ i x s.1 (.inr rfl)).trans (by omega)
  · rcases s with ⟨s1, s2⟩
    rcases bq with nq | ⟨e, subQ⟩
    · let s1' : (multiHComHybridWord n cap' κ C).State := s1
      obtain ⟨⟨⟨r0, _⟩, _⟩, _, hreq⟩ := reply_fst_of_support_lowerWith_eq (by
        change (fun x => (x.1.1, x.1.2, x.2)) <$> ((hetSessionRouter C fun j =>
          multiHComPairSubsWord n cap' j κ C).runFrom (liftHetMultiParty ((Sum.inl <$>
            (multiHComHybridWord n cap' κ C).handle (.inr nq)).run s1')) s2) = _
        rw [StateT.run_map _ _ s1', liftHetMultiParty_map, Machine.runFrom_map, Functor.map_map]
        rfl) hr
      change (.inl r0 : MultiHComCompNetR) = r at hreq
      subst hreq
      have hrl : ((multiHComCompNetPort n).reply (.inl r0)).length ≤ 6 := by
        change (false :: encMultiHComNetR r0).length ≤ 6
        rcases r0 with _ | (_ | (_ | _)) <;> decide
      omega
    · let s2' : (SSP.parFinDep fun j =>
          UC.corruptRouter C (multiHComPairSubsWord n cap' j κ C)).State := s2
      obtain ⟨⟨r1, _⟩, hr1, hreq⟩ := reply_fst_of_support_lowerWith_eq (by
        change (fun x => (x.1.1, x.1.2, x.2)) <$> ((SSP.parFinDep fun j =>
          UC.corruptRouter C (multiHComPairSubsWord n cap' j κ C)).runFrom
            (StateT.lift ((fun r => Sum.inr ((multiReplyPkg (pairCount n) HComOutput
              (Option HComOutput)).inj e r)) <$>
              ProbOracleComp.query (spec := hetSessionSpec n _ _ _ _) ⟨e, Sum.inr subQ⟩) s1)
            s2') = _
        conv_lhs => dsimp only [StateT.lift, liftM, monadLift, MonadLift.monadLift]
        rw [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query, SSP.parFinDep_handle]
        simp only [bind_pure_comp, Machine.runFrom_pure, Functor.map_map]
        rfl) hr
      change (.inr r1 : MultiHComCompNetR) = r at hreq
      subst hreq
      have hrep := multiHComPairSubsWord_reply_le cap' κ C lim e subQ (s2 e) hr1
      have hq : ((multiHComSubNetPort n).query subQ).length ≤
          ((multiHComCompNetPort n).query (.sub e subQ)).length := by
        change _ ≤ (true :: encProd (encFinEnum (Fin (pairCount n)))
          (multiHComSubNetPort n).query (e, subQ)).length
        enc_len
      change ((multiHComSubNetPort n).reply r1).length + 1 ≤ _
      omega

/-- A strict-PPT certificate for `multiHComHybridWord n cap` whose additive state growth ignores
`PPTParam.replyBound`, with a polynomial-time per-activation request-cost budget: the caller
premises for composing it with pairwise subroutine protocols other than
`multiHComPairSubsWord n cap`. -/
theorem multiHComHybridWord_exists_steady_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (cert : PPTCertificate (multiHComHybridWord n cap)
        (hetMultiPartyInterface fun _ : Fin (pairCount n) => multiHComSubPartyPort n)
        (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)))
      (budget : PPTParam n → List Bool → ℕ),
      (∀ p b w, cert.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ cert.growth p w) ∧
      ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
        (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ p (req : (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)).Channel ×
          List Bool) s,
        OracleComp.IsCostBounded
          (hetMultiPartyInterface fun _ : Fin (pairCount n) => multiHComSubPartyPort n).requestCost
          (((multiHComHybridWord n cap p.secParam p.corrupted).handle
            ((WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)).decodeQuery
              req.1 req.2)).run s)
          (budget p req.2) := by
  let budget (p : PPTParam n) (w : List Bool) : ℕ :=
    netBudgetOfLen n p.secParam
      ((multiHComNetPort n).query ((multiHComNetPort n).queryDecoder.decode w)).length
  refine ⟨multiHComHybridWordCert n hcap, budget, fun _ _ _ => le_rfl, ?_, ?_⟩
  · have := (multiHComNetPort n).queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [budget, netBudgetOfLen, slotStride]
  · rintro p ⟨⟨⟩ | ⟨⟩, w⟩ s
    · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        multiHComHybridWord, StateT.run]
      split_ifs <;> exact .pure _ _
    · exact isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted
        ((multiHComNetPort n).queryDecoder.decode w) s

/-- In the composed word-port UC model over `(multiHComPartyPort n, multiHComCompNetPort n)`,
`multiHComWordProtocol n cap` is uniform strict PPT (`Protocol.IsPPT`) for every fixed `n ≥ 1`
(including `n = 1` and `n = 2`) whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem multiHComWordProtocol_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComWordProtocol n cap).IsPPT (multiHComPartyPort n) (multiHComCompNetPort n) := by
  obtain ⟨_, _, _, hd⟩ := sessionRouterWord_exists_poly_cert n hcap
  let hdec := WordPort.multiNet_decode (pairCount n) (multiHComNetPort n) (multiHComSubNetPort n)
  let a := multiHybridWrapCert (multiHComSubNetPort n) (multiHComCompNetPort n)
    (multiHComHybridWordCert n hcap) (multiHComCompNet_inl n) (multiHComCompNet_inr n) hdec
  have hsteady (p : PPTParam n) (b : ℕ) (w : List Bool) :
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w := by
    dsimp only [a]
    rw [multiHybridWrapCert_growth _ _ _ (multiHComCompNet_inl n) (multiHComCompNet_inr n) hdec,
      multiHybridWrapCert_growth _ _ _ (multiHComCompNet_inl n) (multiHComCompNet_inr n) hdec]
    exact Nat.le_refl _
  refine hd.isPPT_comp a hsteady (compNetBudget n) (computable_compNetBudget n) fun p req s => ?_
  refine isCostBounded_multiHybridWrap_handle (multiHComPartyPort n) (multiHComSubPartyPort n)
    (multiHComSubNetPort n) (multiHComCompNetPort n) _ (compNetBudget n p req.2) req s
    (fun _ => ?_) (fun nq _ hq => ?_) (fun e sq _ hq => ?_)
  · exact (by dsimp only [multiHComHybridWord, StateT.run]; split_ifs <;> exact .pure _ 0 :
      OracleComp.IsCostBounded _ _ 0).mono (Nat.zero_le _)
  · have hle : (encMultiHComNetQ n nq).length ≤
        ((multiHComCompNetPort n).query (.outer nq)).length := by
      change _ ≤ (false :: encMultiHComNetQ n nq).length
      simp
    refine (isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted nq s).mono ?_
    dsimp only [compNetBudget]; rw [hq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)) _) _)
  · have hle : ((multiHComSubNetPort n).query sq).length ≤
        ((multiHComCompNetPort n).query (.sub e sq)).length := by
      change (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor sq).length ≤
        (encMultiHComCompNetQ n (.sub e sq)).length
      enc_len [encMultiHComCompNetQ_apply, multiNetQEquiv, Equiv.coe_fn_mk]
    dsimp only [compNetBudget]; rw [hq]
    have hS : 1 ≤ slotStride n p.secParam := Nat.succ_pos _
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2))
    nlinarith

/-! ### Checked non-vacuity and boundary witnesses -/

/- Strict-PPT certificates instantiate at `n = 1` (`pairCount 1 = 0`, `cap = 0`), `n = 2`
(`pairCount 2 = 1`, constant `cap = 2`), and `n = 3` (`pairCount 3 = 3`, dynamic `cap = id`), and
lift through `Protocol.IsPPT.corruptRouter` onto `multiHComRealNetPort 3`. -/
private example :
    (multiHComWordProtocol 1 fun _ => 0).IsPPT (multiHComPartyPort 1) (multiHComCompNetPort 1) ∧
      (multiHComWordProtocol 2 fun _ => 2).IsPPT (multiHComPartyPort 2) (multiHComCompNetPort 2) ∧
      HetMultiHybridProtocol.IsPPT (multiHComHybridWord 3 id)
        (multiHComPartyPort 3) (multiHComNetPort 3) (fun _ => multiHComSubPartyPort 3) ∧
      (multiHComPairSubsWord 3 id ⟨0, by decide⟩).IsPPT
        (multiHComSubPartyPort 3) hcom2BackPort ∧
      Protocol.IsPPT (fun κ C => corruptRouter C (multiHComWordProtocol 3 id κ C))
        (multiHComPartyPort 3) (multiHComRealNetPort 3) :=
  ⟨multiHComWordProtocol_isPPT 1 (.const 0),
    multiHComWordProtocol_isPPT 2 (.const 2),
    multiHComHybridWord_isPPT 3 ComputableInPolyTime.unary_to_binary,
    multiHComPairSubsWord_isPPT 3 ComputableInPolyTime.unary_to_binary ⟨0, by decide⟩,
    (multiHComWordProtocol_isPPT 3 ComputableInPolyTime.unary_to_binary).corruptRouter
      (WordPort.computable_partyIndex (multiHComIn 3))⟩

/- `eval_exec_multiHComWordProtocol_eq` also covers the `n = 0` boundary where no word port
exists. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComCompNetQ 0) MultiHComCompNetR AdvQ AdvR)
    (Z : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) AdvQ AdvR) :
    (exec (multiHComWordProtocol 0 fun _ => 0) A ∅ Z 0 []).eval =
      (exec (multiHComProtocol 0 fun _ => 0) A ∅ Z 0 []).eval :=
  eval_exec_multiHComWordProtocol_eq 0 _ A ∅ Z 0 []

/- Concrete per-party word-state trace at `n = 3`, capacity `2`: party `1` records a valid commit,
rejects an out-of-bounds commit and duplicate slot, and logs `openLin [0]`. -/
private example :
    let p1 := (({} : MultiHComPartyWordState 3).stepInput 2 1 (.commit 0 true)).2
    let p2 := (p1.stepInput 2 1 (.commit 0 false)).2
    let p3 := (p2.stepInput 2 1 (.commit 2 true)).2
    let p4 := (p3.stepInput 2 1 (.openLin [0])).2
    p4.localBit = [(0, true)] ∧ p4.openReq = [[0]] ∧
      0 < (encMultiHComHybridWordState 3 {}).length := by
  decide

private example :
    (dummyAdversary 3 (MultiHComRealQ 3) (MultiHComRealR 3)).IsPPT
      (multiHComRealNetPort 3) (multiHComRealNetPort 3) :=
  Adversary.isPPT_dummyAdversary 3 (multiHComRealNetPort 3)

end Cslib.Crypto.Protocols.UC

end
