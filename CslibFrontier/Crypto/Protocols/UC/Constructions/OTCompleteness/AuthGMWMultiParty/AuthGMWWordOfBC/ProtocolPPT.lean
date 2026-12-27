/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.NetPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.SubPPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT of the Explicit-Broadcast Authenticated-GMW Protocol

For every fixed `n ≥ 1` (`[NeZero n]`) and every `cap : ℕ → ℕ` computable in polynomial time from
unary `κ` to binary `encNat`, the hybrid protocol `authGMWHybridWordOfBC n cap`, every subroutine
slot of `authGMWBCSubFamily n cap`, and the composed protocol `authGMWWordProtocolOfBC n cap` are
uniform strict PPT (#1212).

`authGMWHybridWordOfBCCert`, `authGMWHybridWordOfBCCert_growth_replyBound`,
`computable_authGMWHybridWordOfBCBudget`, and `isCostBounded_authGMWHybridWordOfBC` are the exact
caller hypotheses of `composeHetFamily_isPPT_of_steady`, so replacing slot `0` (`fMultiBCWord`) or
any tail slot with a strict-PPT realizing protocol requires only a certificate for that protocol.
The underlying handler certificate `AuthGMWWordState.oppt_netHandleWord`, subroutine certificates
`AuthGMWWordState.subFamilyWord_exists_poly_cert` and `fMultiBCWord_exists_stepPolyBounded`, and
broadcast-port helpers `computable_multiBCInput` and `computable_multiBCReadBit` are reused
directly.

No security or UC-realization statement is made here; see `AuthGMWWordOfBC.Hybrid` for the
remaining model boundaries (synchronous `finalizeWire` and `abort`, implicit input-owner
`mpGMWPairLinIn` relay, static corruption, fixed `n`, pull-based word-port UC model; no equivalence
with interactive Turing machine UC [Canetti2020] is claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWHybridWordOfBCCert`: strict-PPT certificate of the hybrid
  protocol.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWordOfBCBudget`: state- and query-independent
  request-cost budget of the hybrid protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWHybridWordOfBCCert_growth_replyBound`: reply-bound independence
  of the hybrid certificate's state growth.
* `Cslib.Crypto.Protocols.UC.computable_authGMWHybridWordOfBCBudget`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWHybridWordOfBC`: polynomial-time computability and
  soundness of the request-cost budget.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWordOfBC_isPPT`,
  `Cslib.Crypto.Protocols.UC.authGMWBCSubFamily_isPPT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfBC_isPPT`: uniform strict-PPT certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWWordState

/-! ### Polynomial-time state access -/

@[local fun_prop]
private theorem computable_view_apply {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → AuthGMWBCWordState n} {i : α → Fin n}
    (hst : ComputableInPolyTime st ea (encAuthGMWBCWordState n))
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).view (i a)) ea (encPubState n) :=
  ComputableInPolyTime.finFn_apply' (encAuthGMWBCWordState_view_polyTime n hst) hi

@[local fun_prop]
private theorem computable_party_apply {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → AuthGMWBCWordState n} {i : α → Fin n}
    (hst : ComputableInPolyTime st ea (encAuthGMWBCWordState n))
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).party (i a)) ea (encPartyState n) :=
  ComputableInPolyTime.finFn_apply' (encAuthGMWBCWordState_party_polyTime n hst) hi

@[local fun_prop]
private theorem computable_localState {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → AuthGMWBCWordState n} {i? : α → Option (Fin n)}
    (hst : ComputableInPolyTime st ea (encAuthGMWBCWordState n))
    (hi : ComputableInPolyTime i? ea (encSilentOption (encFinEnum (Fin n)))) :
    ComputableInPolyTime (fun a => (st a).localState (i? a)) ea (encHybridState n) := by
  have hpub : ComputableInPolyTime (fun a => (i? a).elim {} (st a).view) ea (encPubState n) :=
    ComputableInPolyTime.optionElimWithInput (body := fun a i => (st a).view i) hi
      (.const ({} : PubState n)) (by realize_ppt)
  realize_ppt [AuthGMWBCWordState.localState]

@[local fun_prop]
private theorem computable_recordAt {n : ℕ} {α : Type} {ea : α ↪ List Bool}
    {st : α → AuthGMWBCWordState n} {κ c : α → ℕ} {i : α → Fin n}
    {key : α → AuthGMWBCKey n} {b : α → Bool}
    (hst : ComputableInPolyTime st ea (encAuthGMWBCWordState n))
    (hκ : ComputableInPolyTime κ ea encUnary) (hc : ComputableInPolyTime c ea encNat)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin n)))
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (hb : ComputableInPolyTime b ea encBool) :
    ComputableInPolyTime (fun a => (st a).recordAt (κ a) (c a) (i a) (key a) (b a)) ea
      (encAuthGMWBCWordState n) := by
  have hv := computable_authGMWView_record (computable_view_apply hst hi) hκ hc hkey hb
  realize_ppt [AuthGMWBCWordState.recordAt]

variable {n : ℕ} [NeZero n]

/-- Word interface of the subroutine slots of `authGMWHybridWordOfBC n cap`. -/
private noncomputable abbrev authGMWBCSubIface (n : ℕ) [NeZero n] :
    WordInterface (AuthGMWBCSubSpec n) :=
  hetMultiPartyInterface (authGMWBCSubPartyPort n)

/-! ### Calls to the tail subroutine slots -/

private noncomputable def subsPortMap (n : ℕ) [NeZero n] :
    WordInterface.PortMap (subIface n) (authGMWBCSubIface n) where
  queryMap c := ⟨c.session.succ, c.party, c.input⟩
  replyBack _ r := r
  channelMap := Fin.succ
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_subsPortMap {α : Type} (prog : ProbOracleComp (AuthGMWSubSpec n) α) :
    (subsPortMap n).adapt prog = liftAuthGMWSubs prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => id_map _)

variable {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}

private theorem oppt_liftAuthGMWSubs {prog : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (h : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (prog a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (authGMWBCSubIface n) (lim a) (liftAuthGMWSubs (prog a)) :=
  (WordInterface.isOraclePPTOn_lowerWith_adapt (subsPortMap n) h hlim
    fun _ _ _ => List.length_take_le _ _).of_eq fun a =>
      congrArg (ProbOracleComp.lowerWith (authGMWBCSubIface n) (lim a))
        (adapt_subsPortMap (prog a))

/-! ### The scheduling handler -/

private abbrev encStepOut (n : ℕ) : (AuthGMWNetR × AuthGMWBCWordState n) ↪ List Bool :=
  encProd encAuthGMWNetR (encAuthGMWBCWordState n)

private abbrev StepCtx (n : ℕ) (Q : Type) : Type :=
  (PPTParam n × AuthGMWBCWordState n) × Q

private noncomputable abbrev encStepCtx {Q : Type} (n : ℕ) (eQ : Q ↪ List Bool) :
    StepCtx n Q ↪ List Bool :=
  encProd (encProd (encPPTParam n) (encAuthGMWBCWordState n)) eQ

private theorem computable_stepCtx_secParam {Q : Type} (n : ℕ) (eQ : Q ↪ List Bool) :
    ComputableInPolyTime (fun x : StepCtx n Q => x.1.1.secParam) (encStepCtx n eQ) encUnary := by
  realize_ppt

private theorem netHandle_step_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWBCWordState n) :
    authGMWBCNetHandle κ c C (.step q) st =
      if q.bcKey.elim false (fun key => decide (key.sender ∈ C) || !key.valid κ c) = true then
        pure (.ack, st)
      else liftAuthGMWSubs (netHandleWord κ c C q (st.localState q.actor?)) >>= fun out =>
        q.bcKey.elim (pure (.ack, { st with party := out.2.party })) fun key =>
          (out.2.pub.get key).elim (pure (.ack, { st with party := out.2.party })) fun b =>
            qAuthGMWBC key.sender (key.bcSid κ) (.broadcast [b]) >>= fun _ =>
              pure (.ack, ({ st with party := out.2.party } : AuthGMWBCWordState n).recordAt
                κ c key.sender key b) := by
  dsimp only [authGMWBCNetHandle]
  cases hq : q.bcKey with
  | none => rfl
  | some key =>
    rw [AuthGMWNetQ.actor?_of_bcKey hq]
    by_cases hs : key.sender ∈ C <;> cases hv : key.valid κ c <;>
      simp only [Option.elim_some, hs, hv, not_true_eq_false, not_false_eq_true, Bool.false_eq_true,
        and_false, false_and, and_self, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.or_true, Bool.true_or, Bool.or_self, ↓reduceIte]
    exact congrArg (_ >>= ·) (funext fun out => by cases out.2.pub.get key <;> rfl)

private theorem oppt_broadcast {st : α → AuthGMWBCWordState n} {κ c : α → ℕ}
    {key : α → AuthGMWBCKey n} {b : α → Bool} (hlim : ComputableInPolyTime lim ea encUnary)
    (hst : ComputableInPolyTime st ea (encAuthGMWBCWordState n))
    (hκ : ComputableInPolyTime κ ea encUnary) (hc : ComputableInPolyTime c ea encNat)
    (hkey : ComputableInPolyTime key ea (encAuthGMWBCKey n))
    (hb : ComputableInPolyTime b ea encBool) :
    IsOraclePPTOn ea (encStepOut n) fun a =>
      ProbOracleComp.lowerWith (authGMWBCSubIface n) (lim a)
        (qAuthGMWBC (key a).sender ((key a).bcSid (κ a)) (.broadcast [b a]) >>= fun _ =>
          pure (.ack, (st a).recordAt (κ a) (c a) (key a).sender (key a) (b a))) := by
  have hs := computable_authGMWBCKey_sender hkey
  exact (authGMWBCSubIface n).isOraclePPTOn_lowerWith_queryIgnore
    (fun a => ⟨0, (key a).sender, ((key a).bcSid (κ a), .broadcast [b a])⟩)
    (.const (0 : Fin (pairCount n + 2)))
    (computable_multiBCInput (x := fun a => some [b a]) hs (computable_authGMWBCKey_bcSid hκ hkey)
      (by realize_ppt)).encoding_comp hlim
    ((authGMWBCSubIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_step {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encStepCtx n (encAuthGMWNetQ n)) (encStepOut n) fun x =>
      ProbOracleComp.lowerWith (authGMWBCSubIface n) x.1.1.replyBound
        (authGMWBCNetHandle x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted (.step x.2)
          x.1.2) := by
  let I := authGMWBCSubIface n
  have hc := hcap.comp (computable_stepCtx_secParam n (encAuthGMWNetQ n))
  have hskip : ComputableInPolyTime (fun x : StepCtx n (AuthGMWNetQ n) => x.2.bcKey.elim false
      fun key => decide (key.sender ∈ x.1.1.corrupted) ||
        !key.valid x.1.1.secParam (cap x.1.1.secParam))
      (encStepCtx n (encAuthGMWNetQ n)) encBool :=
    ComputableInPolyTime.optionElimWithInput
      (body := fun (x : StepCtx n (AuthGMWNetQ n)) (key : AuthGMWBCKey n) =>
        decide (key.sender ∈ x.1.1.corrupted) || !key.valid x.1.1.secParam (cap x.1.1.secParam))
      (by realize_ppt) (.const false) (by realize_ppt)
  have hlocal : ComputableInPolyTime
      (fun x : StepCtx n (AuthGMWNetQ n) => ((x.1.1, x.1.2.localState x.2.actor?), x.2))
      (encStepCtx n (encAuthGMWNetQ n))
      (encProd (encProd (encPPTParam n) (encHybridState n)) (authGMWNetPort n).query) :=
    (ComputableInPolyTime.prod (by realize_ppt) (by realize_ppt)).prod (.snd _ _)
  have hout := oppt_liftAuthGMWSubs (n := n)
    (lim := fun x : StepCtx n (AuthGMWNetQ n) => x.1.1.replyBound)
    (by realize_ppt) ((oppt_netHandleWord n hcap).preprocess hlocal)
  refine IsOraclePPTOn.of_eq ?_ fun x =>
    (congrArg (ProbOracleComp.lowerWith I x.1.1.replyBound) (netHandle_step_eq _ _ _ _ _)).symm
  refine I.isOraclePPTOn_lowerWith_cond hskip
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt)) (I.isOraclePPTOn_lowerWith_bind hout ?_)
  refine I.isOraclePPTOn_lowerWith_optionCases (encAuthGMWBCKey n) (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine I.isOraclePPTOn_lowerWith_optionCases encBool (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  exact oppt_broadcast (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

private theorem oppt_recv {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encStepCtx n (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n)))
      (encStepOut n) fun x =>
      ProbOracleComp.lowerWith (authGMWBCSubIface n) x.1.1.replyBound
        (authGMWBCNetHandle x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted
          (.recv x.2.1 x.2.2) x.1.2) := by
  let I := authGMWBCSubIface n
  have hc := hcap.comp
    (computable_stepCtx_secParam n (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n)))
  dsimp only [authGMWBCNetHandle]
  refine I.isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine (I.isOraclePPTOn_lowerWith_queryBind
    (lim := fun x : StepCtx n (Fin n × AuthGMWBCKey n) => x.1.1.replyBound)
    (q := fun x : StepCtx n (Fin n × AuthGMWBCKey n) =>
      ⟨0, x.2.1, (x.2.2.bcSid x.1.1.secParam, .poll)⟩)
    (k := fun x w => (multiBCReadBit ((multiBCPartyPort n).replyDecoder.decode w)).elim
      (pure (.ack, x.1.2)) fun b => pure (.ack, x.1.2.recordAt x.1.1.secParam
        (cap x.1.1.secParam) x.2.1 x.2.2 b)) (.const (0 : Fin (pairCount n + 2)))
    (computable_multiBCInput (x := fun _ => none) (by realize_ppt) (by realize_ppt)
      (.const none)).encoding_comp (by realize_ppt) ?_).of_eq fun x => ?_
  · have hbit := computable_multiBCReadBit
      ((multiBCPartyPort n).replyDecoder.computableInPolyTime.comp
        (.snd (encStepCtx n (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n))) encBits))
    exact I.isOraclePPTOn_lowerWith_optionCases encBool hbit
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
      (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))
  · refine congrArg (ProbOracleComp.lowerWith I _) (congrArg (_ >>= ·) (funext fun r => ?_))
    rw [show (multiBCPartyPort n).replyDecoder.decode (I.reply _ r) = r from
      (multiBCPartyPort n).replyDecoder.decode_enc r]
    cases multiBCReadBit r <;> rfl

private theorem oppt_authGMWBCNetHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encStepCtx n (authGMWBCNetPort n).query) (encStepOut n) fun x =>
      ProbOracleComp.lowerWith (authGMWBCSubIface n) x.1.1.replyBound
        (authGMWBCNetHandle x.1.1.secParam (cap x.1.1.secParam) x.1.1.corrupted x.2 x.1.2) :=
  isOraclePPTOn_of_authGMWBCNetQ_snd (oppt_step hcap) (oppt_recv hcap)

/-! ### The hybrid protocol and its request-cost budget -/

/-- Uniform strict-PPT certificate of `authGMWHybridWordOfBC n cap`. -/
noncomputable def authGMWHybridWordOfBCCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMWHybridWordOfBC n cap)
      (hetMultiPartyInterface (authGMWBCSubPartyPort n))
      (WordInterface.protocol (authGMWPartyPort n) (authGMWBCNetPort n)) :=
  .ofDecoder (authGMWBCWordStateDecoder n) (authGMWPartyPort n) (authGMWBCNetPort n) {}
    (fun κ C => (authGMWHybridWordOfBC n cap κ C).handle)
    (fun κ q st =>
      let r := (st.party q.1).stepInput (cap κ) q.1 q.2
      (r.1, { st with party := Function.update st.party q.1 r.2 }))
    (authGMWBCGrowthSlope n) (fun _ => authGMWBCGrowthConst n) (.const _) (fun _ _ _ _ => rfl)
    (by
      have hstep := computable_partyStepInput n
      realize_ppt)
    (oppt_authGMWBCNetHandle hcap)
    (fun p q st => length_authGMWBCPartyStep_le (cap p.secParam) q.1 q.2 st)
    fun p q st y hy =>
      length_authGMWBCNetHandle_le p.secParam (cap p.secParam) p.corrupted q st y
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)

/-- The state growth of `authGMWHybridWordOfBCCert` does not depend on `PPTParam.replyBound`. -/
theorem authGMWHybridWordOfBCCert_growth_replyBound (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (p : PPTParam n) (b : ℕ) (w : List Bool) :
    (authGMWHybridWordOfBCCert n hcap).growth ⟨p.secParam, b, p.corrupted⟩ w ≤
      (authGMWHybridWordOfBCCert n hcap).growth p w :=
  le_rfl

/-- `authGMWHybridWordOfBC n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWHybridWordOfBC_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    HetMultiHybridProtocol.IsPPT (authGMWHybridWordOfBC n cap) (authGMWPartyPort n)
      (authGMWBCNetPort n) (authGMWBCSubPartyPort n) :=
  ⟨authGMWHybridWordOfBCCert n hcap⟩

/-- Request-cost budget of one activation of `authGMWHybridWordOfBC n cap` (independent of the
request word `w` and the current state, matching `composeHetFamily_isPPT_of_steady`). -/
@[expose] def authGMWHybridWordOfBCBudget (n : ℕ) (cap : ℕ → ℕ) (p : PPTParam n)
    (_w : List Bool) : ℕ :=
  authGMWBCNetCostBound n p.secParam (cap p.secParam)

/-- `authGMWHybridWordOfBCBudget n cap` is computable in polynomial time (in unary) whenever `cap`
is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem computable_authGMWHybridWordOfBCBudget (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool => authGMWHybridWordOfBCBudget n cap x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
  have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  have hnet := (computable_netCostBound n hcap).comp hκ
  have hbcLen := ComputableInPolyTime.length_bits_comp
    ((computable_authGMWBCCap n hcap).comp hκ).encoding_comp
  dsimp only [Function.comp_def, authGMWHybridWordOfBCBudget, authGMWBCNetCostBound,
    authGMWBCCallCostBound, authGMWBCCap, authGMWPairCap] at hnet hbcLen ⊢
  realize_ppt

/-- Every activation of `authGMWHybridWordOfBC n cap` stays within `authGMWHybridWordOfBCBudget`,
whatever its state is. -/
theorem isCostBounded_authGMWHybridWordOfBC (cap : ℕ → ℕ) (p : PPTParam n)
    (req : (WordInterface.protocol (authGMWPartyPort n) (authGMWBCNetPort n)).Channel × List Bool)
    (s : AuthGMWBCWordState n) :
    OracleComp.IsCostBounded (hetMultiPartyInterface (authGMWBCSubPartyPort n)).requestCost
      (((authGMWHybridWordOfBC n cap p.secParam p.corrupted).handle
        ((WordInterface.protocol (authGMWPartyPort n) (authGMWBCNetPort n)).decodeQuery
          req.1 req.2)).run s) (authGMWHybridWordOfBCBudget n cap p req.2) := by
  rcases req with ⟨_ | _, w⟩
  · change OracleComp.IsCostBounded _ (if _ then pure (none, s) else pure _) _
    split_ifs <;> exact .pure _ _
  · exact isCostBounded_authGMWBCNetHandle p.secParam (cap p.secParam) p.corrupted
      ((authGMWBCNetPort n).queryDecoder.decode w) s

/-! ### The subroutine family and composed protocol -/

/-- Every subroutine slot of `authGMWWordProtocolOfBC n cap` is uniform strict PPT for every fixed
`n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWBCSubFamily_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (j : Fin (pairCount n + 2)) :
    (authGMWBCSubFamily n cap j).IsPPT (authGMWBCSubPartyPort n j)
      (authGMWBCSubBackPort n j) := by
  induction j using Fin.cases with
  | zero =>
    obtain ⟨_, cert₀, _⟩ := fMultiBCWord_exists_stepPolyBounded n
      (computable_authGMWBCCap n hcap) (msgCap := multiBCBitMsgCap) (.const 1)
    exact ⟨cert₀⟩
  | succ j =>
    obtain ⟨_, _, certs, _⟩ := subFamilyWord_exists_poly_cert n hcap
    exact ⟨certs j⟩

/-- `authGMWWordProtocolOfBC n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWWordProtocolOfBC_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordProtocolOfBC n cap).IsPPT (authGMWPartyPort n) (authGMWBCCompNetPort n) :=
  composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
      (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
        WordPort.computable_partyIndex hcomMulIn))
    (authGMWHybridWordOfBCCert n hcap)
    (authGMWHybridWordOfBCCert_growth_replyBound n hcap)
    (authGMWHybridWordOfBCBudget n cap)
    (computable_authGMWHybridWordOfBCBudget n hcap)
    (isCostBounded_authGMWHybridWordOfBC cap)
    (authGMWBCSubFamily_isPPT n hcap)

end Cslib.Crypto.Protocols.UC

end
