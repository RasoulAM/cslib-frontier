/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Hybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Certificates and Reply Bounds for Circuit-Family Malicious GMW

Original library infrastructure (no cited external theorem) certifying uniform strict polynomial
time (`HybridProtocol.IsPPT`, `Protocol.IsPPT`), polynomial width/capacity/call bounds, global
`Machine.IsReplyBounded`, and `Computational.ReplyCap` for `maliciousGMWCircuitFamilyHybrid` and
`maliciousGMWCircuitFamilyProtocol` (over `fAuthGMWWord`) across growing `κ`-indexed families of
De Morgan Boolean circuits `C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)`
(part of `#1212`).

## Model boundary and encoding choices

* **Fixed party count and word-port UC.** All word-port certificates hold for a fixed constant party
  count `n ≥ 1` (`[NeZero n]`, intrinsically required for a total `WordPort (Fin n × _) _`) in this
  library's static-corruption, pull-based, uniform strict-PPT word-port UC model
  (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with interactive Turing machine UC
  ([Canetti2020]) is claimed. Only the hybrid and `fAuthGMWWord`-composed real protocols are
  certified here; the uniform simulator, `compSim` closure, top-level UC realization of
  `fsfeCircuitFamily`, and OT-hybrid realization of `fAuthGMWWord` remain separate steps under
  `#1212`.
* **Minimal uniformity premises.** Strict-PPT certification assumes only
  `hwIn : ComputableInPolyTime wIn encUnary encUnary` (unary output, required because submitting an
  input enumerates all `n * wIn κ` input and barrier wires) and
  `hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode`. Polynomial bounds on
  `wOut` (`polynomiallyBounded_gmwCircuitFamily_wOut`) and `gmwCircuitFamilyCap`
  (`polynomiallyBounded_gmwCircuitFamilyCap`) follow automatically from `hC` (and `hwIn`). The
  reply-length bounds (`maliciousGMWCircuitFamilyHybrid_isReplyBounded`,
  `maliciousGMWCircuitFamilyProtocol_isReplyBounded`, `maliciousGMWCircuitFamilyProtocol_replyCap`)
  require only `PolynomiallyBounded wOut`, matching `fsfeCircuitFamily_replyCap`.
* **No `of_finite`, `Decoder.finite`, or `encFinite` on wires, wire tables, or circuits.** Neither
  this module nor `CircuitFamily.Hybrid` imports `MaliciousGMW.Certificates` or
  `MaliciousGMW.SimStep`. The hybrid state `Fin n → Bool` uses the computable exact-`n`-bit codec
  `Decoder.bitString n` with zero additive state growth; `gmwCodePartyCmds` indexes raw `encBits`
  inputs using `ComputableInPolyTime.listGetD_binary`; `gmwDecodeOpenReplies` inspects
  `Option AuthGMWOutput` replies via injective-encoding equality (`ComputableInPolyTime.beq`); and
  both query loops over lists are certified via `IsOraclePPTOn.mapMWith`. (As in the rest of the
  fixed-`n` word-port UC framework, `PPTCertificate.handle` tags the two-element protocol channel
  `Unit ⊕ Unit` with `encFinite`, `encPPTParam n` encodes `Finset (Fin n)` with `encFinite`, and the
  reused `fAuthGMWWord_isPPT` internally handles fixed-`n` `Finset (Fin n)` and backdoor status keys
  via `of_finite`.)
* **Additive-state composition with any subroutine protocol.**
  `maliciousGMWCircuitFamilyHybrid_isPPT_compose` composes the hybrid with an arbitrary strict-PPT
  protocol over `authGMWPartyPort n`, whose state may grow additively. It applies
  `PPTCertificate.isPPT_comp_of_steady_cost` to the zero-growth certificate
  `maliciousGMWCircuitFamilyHybridCert` with the explicit per-activation request-cost bound
  `maliciousGMWCircuitFamilyHybrid_isCostBounded` (plus the single forwarded subroutine network
  request length on `hybridWrap`). `maliciousGMWCircuitFamilyProtocol_isPPT` is its instance at
  `fAuthGMWWord`.
* **Global `Machine.IsReplyBounded`.** Unlike `fsfeCircuitFamily` (whose `onInput` reads a stored
  `secParam` field), `maliciousGMWCircuitFamilyHybrid` reads `κ` directly from `PPTParam.secParam`,
  so every supported output payload at `κ` has exact length `wOut κ` even against arbitrary
  truncated oracle replies (`length_output_of_mem_support_maliciousGMWCircuitFamilyHybridHandle`).
  Both the hybrid and composed protocols therefore enjoy global `Machine.IsReplyBounded` for any
  polynomially bounded (possibly unbounded) `wOut`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybridCert`: computable strict-PPT certificate
  for `maliciousGMWCircuitFamilyHybrid` using `Decoder.bitString n` with zero additive growth.

## Main results

* `Cslib.Crypto.Protocols.UC.polynomiallyBounded_gmwCircuitFamily_wOut`,
  `Cslib.Crypto.Protocols.UC.polynomiallyBounded_gmwCircuitFamilyCap`,
  `Cslib.Crypto.Protocols.UC.exists_polyBounded_maliciousGMWCircuitFamilyHybrid`: polynomial bounds
  on output width, wire capacity, and hybrid call budget from uniformity.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodePartyCmds`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwDecodeOpenReplies`: polynomial-time
  certificates for raw-code command compilation and opening-reply decoding.
* `Cslib.Crypto.Protocols.UC.length_maliciousGMWCircuitFamilyHybridCert_enc`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid_isPPT`: exact `n`-bit state length
  and uniform `HybridProtocol.IsPPT`.
* `Cslib.Crypto.Protocols.UC.length_output_of_mem_support_maliciousGMWCircuitFamilyHybridHandle`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocol_replyCap`: global reply-length bounds
  and `Computational.ReplyCap` for the routed composed protocol.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid_isCostBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid_isPPT_compose`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocol_isPPT`: explicit per-activation
  request-cost bound, and uniform `Protocol.IsPPT` for the hybrid composed with any strict-PPT
  protocol over `authGMWPartyPort n`, in particular `maliciousGMWCircuitFamilyProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open Cslib.Complexity (CircuitCode)

/-! ### Polynomial bounds on output width, capacity, and call budget -/

/-- For fixed `n ≥ 1` (`[NeZero n]`), the per-party output width `wOut` of a polynomial-time
uniform circuit family is `PolynomiallyBounded`. -/
theorem polynomiallyBounded_gmwCircuitFamily_wOut (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    PolynomiallyBounded wOut :=
  (computable_wOut_of_code n hC).polynomiallyBounded

/-- The wire-ID capacity schedule `gmwCircuitFamilyCap n wIn wOut C` is `PolynomiallyBounded`
whenever `wIn` is unary-to-unary and `κ ↦ (C κ).code` is polynomial-time computable. -/
theorem polynomiallyBounded_gmwCircuitFamilyCap (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C) :=
  (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).polynomiallyBounded

/-- For every uniform circuit family with unary-computable `wIn`, `maliciousGMWCircuitFamilyHybrid`
admits a polynomial oracle-call budget `p : Polynomial ℕ`. -/
theorem exists_polyBounded_maliciousGMWCircuitFamilyHybrid (n : ℕ) {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ∃ p : Polynomial ℕ, (maliciousGMWCircuitFamilyHybrid n wIn wOut C).PolyBounded p := by
  obtain ⟨q, hq⟩ :=
    (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC).polyBounded_length.exists_polynomial
  exact ⟨2 * q + Polynomial.C n,
    maliciousGMWCircuitFamilyHybrid_polyBounded n wIn wOut C fun κ => by
      simpa only [encUnary_apply, List.length_replicate] using hq κ⟩

/-! ### Polynomial-time command compilation and reply decoding -/

section PolyTime

open ComputableInPolyTime

private theorem computable_codeWireCmd_entry (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {i : γ → Fin n} {val : γ → List Bool}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hval : ComputableInPolyTime val encIn encBits) :
    ComputableInPolyTime
      (fun x : γ × (ℕ × AuthGMWWireOp n) =>
        match x.2 with
        | (w, AuthGMWWireOp.input owner) =>
          AuthGMWInput.commitInput w owner
            (if owner = i x.1 ∧ (i x.1).val * wIn x.1 ≤ w then
              (val x.1).getD (w - (i x.1).val * wIn x.1) false
            else false)
        | (w, .gate g) => .gate w g)
      (encProd encIn (encProd encNat (encAuthGMWWireOp n)))
      (authGMWInputPort n).query := by
  let eCtx := encProd encIn encNat
  have ha := (fst eCtx (encFinEnum (Fin n))).fst'
  have hw := (fst eCtx (encFinEnum (Fin n))).snd'
  have ho := snd eCtx (encFinEnum (Fin n))
  have hb : ComputableInPolyTime (fun ((a, _), _) => (i a).val * wIn a)
      (encProd eCtx (encFinEnum (Fin n))) encNat :=
    (unary_to_binary.comp (unary_mul' (finVal hi) hwIn)).comp ha
  have hcond := bool_and' (ho.decide_eq' (hi.comp ha)) (bool_not.comp (binary_lt' hw hb))
  have hget := listGetD_binary (encA := encBool) false (hval.comp ha) (binary_sub' hw hb)
  have hbit := hcond.ite' hget (const false)
  let fI (aw : γ × ℕ) (owner : Fin n) : AuthGMWInput n :=
    .commitInput aw.2 owner
      (if owner = i aw.1 ∧ (i aw.1).val * wIn aw.1 ≤ aw.2 then
        (val aw.1).getD (aw.2 - (i aw.1).val * wIn aw.1) false else false)
  let fG (aw : γ × ℕ) (g : AuthGMWGateOp) : AuthGMWInput n := .gate aw.2 g
  have hI : ComputableInPolyTime (fun p : (γ × ℕ) × Fin n => fI p.1 p.2)
      (encProd eCtx (encFinEnum (Fin n))) (authGMWInputPort n).query :=
    ((computable_authGMWInputEquiv_symm n).comp
      ((sumInl (encAuthGMWCommitPayload n) _).comp (hw.prod (ho.prod hbit)))).of_enc_eq
      fun ⟨⟨a, w⟩, owner⟩ => congrArg (authGMWInputPort n).query (by
        change AuthGMWInput.commitInput w owner _ = AuthGMWInput.commitInput w owner _
        congr 1
        by_cases hc : owner = i a ∧ (i a).val * wIn a ≤ w <;> simp [hc])
  have hG : ComputableInPolyTime (fun p : (γ × ℕ) × AuthGMWGateOp => fG p.1 p.2)
      (encProd eCtx encAuthGMWGateOp) (authGMWInputPort n).query :=
    ((computable_authGMWInputEquiv_symm n).comp
      ((sumInr _ _).comp ((sumInl _ _).comp
        ((fst eCtx encAuthGMWGateOp).snd'.prod (snd eCtx encAuthGMWGateOp))))).of_enc_eq
      fun _ => rfl
  have hre : ComputableInPolyTime (fun (a, (w, op)) => ((a, w), op))
      (encProd encIn (encProd encNat (encAuthGMWWireOp n)))
      (encProd eCtx (encAuthGMWWireOp n)) := by realize_ppt [eCtx]
  exact ((authGMWWireOp_elim_poly n (fI := fI) (fG := fG) hI hG).comp hre).of_enc_eq
    fun ⟨_, _, op⟩ => by cases op <;> rfl

/-- Compiling `gmwCodePartyCmds n` from a unary input width, a `Boolean.encCode` circuit code, a
unary `Fin n` party index, and a raw `encBits` input list is polynomial-time, outputting framed
`(authGMWInputPort n).query` commands (no `of_finite` on wires or circuits). -/
@[fun_prop] theorem computableInPolyTime_gmwCodePartyCmds (n : ℕ) [NeZero n] {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    {i : γ → Fin n} {val : γ → List Bool}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hval : ComputableInPolyTime val encIn encBits) :
    ComputableInPolyTime (fun a => gmwCodePartyCmds n (wIn a) (code a) (i a) (val a))
      encIn (encList (authGMWInputPort n).query) := by
  have hwires := mapWithInput
    (f := fun a (p : ℕ × AuthGMWWireOp n) =>
      match p with
      | (w, .input owner) =>
        AuthGMWInput.commitInput w owner
          (if owner = i a ∧ (i a).val * wIn a ≤ w then
            (val a).getD (w - (i a).val * wIn a) false else false)
      | (w, .gate g) => .gate w g)
    (computableInPolyTime_gmwCodeWireSpec n hwIn hcode)
    (computable_codeWireCmd_entry n hwIn hi hval)
  have hopens : ComputableInPolyTime
      (fun a => (List.finRange n).flatMap fun r =>
        (gmwCodePartyOpenWires n (wIn a) (code a) r).map fun w => AuthGMWInput.openTo w r)
      encIn (encList (authGMWInputPort n).query) :=
    flatMapConst (List.finRange n) fun r _ =>
      mapWithInput (computableInPolyTime_gmwCodePartyOpenWires n hwIn hcode (const r))
        (computable_authGMWInput_openTo (snd encIn encNat) (const r))
  exact listAppend' hwires hopens

/-- Decoding a list of `authGMWPartyPort n` opening replies via `gmwDecodeOpenReplies` into
`(sfeFamilyPartyPort n).reply` is polynomial-time (using injective-encoding equality tests, with no
`of_finite`). -/
@[fun_prop] theorem computableInPolyTime_gmwDecodeOpenReplies (n : ℕ) [NeZero n] :
    ComputableInPolyTime gmwDecodeOpenReplies
      (encList (authGMWPartyPort n).reply) (sfeFamilyPartyPort n).reply := by
  let eR := (authGMWPartyPort n).reply
  let eL := encList eR
  have hne : ComputableInPolyTime (fun rs : List (Option AuthGMWOutput) =>
      !decide (rs.length = 0)) eL encBool :=
    bool_not.comp ((length_list' id').decide_eq' (const 0))
  have hall : ComputableInPolyTime (fun rs : List (Option AuthGMWOutput) =>
      rs.all fun r => r == some (.opened false) || r == some (.opened true)) eL encBool :=
    allWithInput id'
      (bool_or' (ComputableInPolyTime.beq (snd eL eR) (const (some (AuthGMWOutput.opened false))))
        (ComputableInPolyTime.beq (snd eL eR) (const (some (AuthGMWOutput.opened true)))))
  have hany : ComputableInPolyTime (fun rs : List (Option AuthGMWOutput) =>
      rs.any (· == some .aborted)) eL encBool :=
    anyWithInput id' (ComputableInPolyTime.beq (snd eL eR) (const (some AuthGMWOutput.aborted)))
  have hbits : ComputableInPolyTime (fun rs : List (Option AuthGMWOutput) =>
      rs.tail.map (· == some (.opened true))) eL encBits :=
    mapToBitsWithInput (listTail eR)
      (ComputableInPolyTime.beq (snd eL eR) (const (some (AuthGMWOutput.opened true))))
  have hout : ComputableInPolyTime (fun rs : List (Option AuthGMWOutput) =>
      some (some (rs.tail.map (· == some (.opened true)))))
      eL (encSilentOption (encSilentOption encBits)) := by realize_ppt
  refine ((bool_and' hne hall).ite' hout
    (hany.ite' (const (some none)) (const none))).of_enc_eq fun rs => ?_
  have hempty : rs.isEmpty = decide (rs.length = 0) := by
    cases rs <;> rfl
  dsimp only [gmwDecodeOpenReplies]
  rw [hempty]
  split_ifs <;> rfl

end PolyTime

/-! ### Strict-PPT certificate for `maliciousGMWCircuitFamilyHybrid` -/

private theorem isOraclePPTOn_lowerWith_mapM_netCall {Q R α Item : Type}
    (port : WordPort Q R) {ea : α ↪ List Bool} {eItem : Item ↪ List Bool}
    {list : α → List Item} {mkQ : α → Item → Q} {lim : α → ℕ}
    (hlist : ComputableInPolyTime list ea (encList eItem))
    (hq : ComputableInPolyTime (fun p : α × Item => mkQ p.1 p.2) (encProd ea eItem) port.query)
    (hlim : ComputableInPolyTime lim ea encUnary) :
    IsOraclePPTOn (Operation := Unit) ea (encList port.reply) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a)
        ((list a).mapM fun x => ProbOracleComp.query (spec := netSpec Q R) (mkQ a x)) :=
  (IsOraclePPTOn.mapMWith hlist
    (port.isOraclePPTOn_netCall hq (hlim.comp (ComputableInPolyTime.fst ea eItem)))).of_eq
    fun _ => (ProbOracleComp.simulate_mapM _ _ _).symm

private structure HybridPartyCtx (n : ℕ) : Type where
  secParam : ℕ
  replyBound : ℕ
  party : Fin n
  flags : Fin n → Bool

private enc_structure encHybridPartyCtx (n : ℕ) : HybridPartyCtx n where
  secParam : encUnary,
  replyBound : encUnary,
  party : (encFinEnum (Fin n)),
  flags : (encBitString n)

private theorem isOraclePPTOn_hybrid_party (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHybridPartyCtx n) (encSilentOption encBits))
      (encProd (sfeFamilyPartyPort n).reply (encBitString n))
      fun (ctx, ox) =>
        ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n)) ctx.replyBound
          ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C ctx.secParam
            (.inl (ctx.party, (sfeInputEquiv (List Bool)).symm ox))).run ctx.flags) := by
  let port := authGMWPartyPort n
  let eCtx := encHybridPartyCtx n
  let eOut := encProd (sfeFamilyPartyPort n).reply (encBitString n)
  have hκ := encHybridPartyCtx_secParam_polyTime n .id'
  have hlim := encHybridPartyCtx_replyBound_polyTime n .id'
  have hi := encHybridPartyCtx_party_polyTime n .id'
  have hst := encHybridPartyCtx_flags_polyTime n .id'
  refine IsOraclePPTOn.of_option_snd ?_ ?_
  · have hws := computableInPolyTime_gmwCodePartyOpenWires n (hwIn.comp hκ) (hC.comp hκ) hi
    have hpoll := isOraclePPTOn_lowerWith_mapM_netCall port
      (mkQ := fun ctx w => (ctx.party, AuthGMWInput.queryOpen w)) hws
      ((hi.comp (.fst eCtx encNat)).prod
        (computable_authGMWInput_queryOpen (n := n) (.snd eCtx encNat)))
      hlim
    have hpost : ComputableInPolyTime
        (fun p : HybridPartyCtx n × List (Option AuthGMWOutput) =>
          (gmwDecodeOpenReplies p.2, p.1.flags))
        (encProd eCtx (encList port.reply)) eOut := by
      realize_ppt [eCtx, port, eOut]
    exact (hpoll.map_with (f := fun ctx rs => (gmwDecodeOpenReplies rs, ctx.flags)) hpost).of_eq
      fun ctx => by
        simp only [sfeInputEquiv, Equiv.coe_fn_symm_mk, maliciousGMWCircuitFamilyHybridHandle,
          StateT.run, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
          Function.comp_def]
        exact map_eq_bind_pure_comp _ _ _
  · let eIn := encProd eCtx encBits
    let hc := ComputableInPolyTime.fst eCtx encBits
    have hfl := computable_bitString_apply (hst.comp hc) (hi.comp hc)
    have hlen : ComputableInPolyTime
        (fun p : HybridPartyCtx n × List Bool => decide (p.2.length = wIn p.1.secParam))
        eIn encBool := by
      have hw := hwIn.comp hκ
      realize_ppt [eIn, eCtx]
    have hcond := ComputableInPolyTime.bool_and' hlen (ComputableInPolyTime.bool_not.comp hfl)
    have hcmds := computableInPolyTime_gmwCodePartyCmds n
      (hwIn.comp (hκ.comp hc)) (hC.comp (hκ.comp hc)) (hi.comp hc) (.snd eCtx encBits)
    have hqCmd : ComputableInPolyTime (fun p : (HybridPartyCtx n × List Bool) × AuthGMWInput n =>
        (p.1.1.party, p.2)) (encProd eIn (authGMWInputPort n).query) port.query := by
      realize_ppt [eIn, port]
    have hsend := isOraclePPTOn_lowerWith_mapM_netCall port
      (mkQ := fun p cmd => (p.1.party, cmd)) hcmds hqCmd (hlim.comp hc)
    have hno : IsOraclePPTOn (Operation := Unit) eIn eOut (fun p =>
        ProbOracleComp.lowerWith (WordInterface.net port) p.1.replyBound
          (pure (none, p.1.flags))) := by
      have hst' := hst.comp hc
      exact port.lowerWith_pure (by realize_ppt [eIn, eOut])
    refine port.lowerWith_cond hcond ?_ hno
    have hset := computable_bitString_update_true (hst.comp hc) (hi.comp hc)
    have hret : ComputableInPolyTime (fun p : HybridPartyCtx n × List Bool =>
        ((none : Option (SFEOutput (List Bool))), Function.update p.1.flags p.1.party true))
        eIn eOut :=
      (ComputableInPolyTime.const (encOut := (sfeFamilyPartyPort n).reply) none).prod hset
    exact (hsend.map_discard hret).of_eq fun p => by
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, Function.comp_def]
      exact map_eq_bind_pure_comp _ _ _

private theorem isOraclePPTOn_hybridCert_handle (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    let iE := WordInterface.protocol (sfeFamilyPartyPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun (p, req, sw) =>
        wordHandle (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
          (WordInterface.net (authGMWPartyPort n)) iE
          (fun _ _ => WordCodec.ofDecoder (Decoder.bitString n)) p req sw) := by
  let eH := encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits
  have hst : ComputableInPolyTime
      (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool =>
        (Decoder.bitString n).decode x.2.2) eH (encBitString n) := by
    have hd := (Decoder.bitString n).computableInPolyTime
    realize_ppt [eH]
  have hq : ComputableInPolyTime
      (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool =>
        (sfeFamilyPartyPort n).queryDecoder.decode x.2.1.2)
      eH (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query) := by
    have hd := (sfeFamilyPartyPort n).queryDecoder.computableInPolyTime
    realize_ppt [eH]
  have hox := hq.snd'.of_enc_eq (encD := encSilentOption encBits) fun _ => rfl
  have hctx : ComputableInPolyTime
      (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool =>
        ({ secParam := x.1.secParam, replyBound := x.1.replyBound,
           party := ((sfeFamilyPartyPort n).queryDecoder.decode x.2.1.2).1,
           flags := (Decoder.bitString n).decode x.2.2 : HybridPartyCtx n }))
      eH (encHybridPartyCtx n) := by realize_ppt [eH]
  have hparty := ((isOraclePPTOn_hybrid_party n C hwIn hC).map
    (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits)
      (f := fun r : Option (SFEOutput (List Bool)) × (Fin n → Bool) =>
        ((sfeFamilyPartyPort n).reply r.1, encBitString n r.2))
      fun _ => rfl)).preprocess (hctx.prod hox)
  have hnet : IsOraclePPTOn (Operation := Unit) eH (encProd encBits encBits)
      (fun x => pure (([] : List Bool), encBitString n ((Decoder.bitString n).decode x.2.2))) := by
    realize_ppt [eH]
  have hch : ComputableInPolyTime
      (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool =>
        decide (x.2.1.1 = Sum.inl ()))
      eH encBool := by realize_ppt [eH]
  refine (IsOraclePPTOn.cond hch hparty hnet).of_eq ?_
  rintro ⟨p, ⟨u | u, req⟩, sw⟩ <;> cases u
  · rw [ite_eq_left (by simp)]
    dsimp only [wordHandle, maliciousGMWCircuitFamilyHybrid, WordCodec.ofDecoder,
      WordInterface.protocol, WordInterface.sum, WordInterface.net]
    rcases (sfeFamilyPartyPort n).queryDecoder.decode req with ⟨_, _ | _⟩ <;> rfl
  · rw [ite_eq_right (by simp)]
    simp only [wordHandle, maliciousGMWCircuitFamilyHybrid,
      maliciousGMWCircuitFamilyHybridHandle, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, WordPort.ofDecoder, StateT.run, ProbOracleComp.lowerWith_pure]
    rfl

/-- Computable uniform strict-PPT certificate for `maliciousGMWCircuitFamilyHybrid n wIn wOut C`
over `(sfeFamilyPartyPort n, WordPort.ofDecoder Decoder.unit Decoder.unit, authGMWPartyPort n)` for
fixed `n ≥ 1` (`[NeZero n]`), using the exact-`n`-bit binary state codec `Decoder.bitString n` with
zero additive state growth (no `of_finite`, `Decoder.finite`, or `encFinite` on wires, wire tables,
states, or circuits). -/
def maliciousGMWCircuitFamilyHybridCert (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    PPTCertificate (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfeFamilyPartyPort n)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) where
  codec _ _ := WordCodec.ofDecoder (Decoder.bitString n)
  init := (ComputableInPolyTime.const (encBitString n (fun _ => false))).isPPTOn
  handle := isOraclePPTOn_hybridCert_handle n C hwIn hC
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.bitString n)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve p req s _ h := by
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    have hlen (f : Fin n → Bool) : (encBitString n f).length = n := by
      change (List.ofFn f).length = n
      exact List.length_ofFn
    exact (hlen w.2).le.trans ((hlen s).symm.le.trans (Nat.le_add_right _ _))

/-- Every encoded state of `maliciousGMWCircuitFamilyHybridCert` has exact length `n` bits. -/
theorem length_maliciousGMWCircuitFamilyHybridCert_enc (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (κ : ℕ) (Cset : Finset (Fin n)) (st : Fin n → Bool) :
    (((maliciousGMWCircuitFamilyHybridCert n C hwIn hC).codec κ Cset).enc st).length = n := by
  change (List.ofFn (st : BitString n)).length = n
  exact List.length_ofFn

/-- The additive state growth of `maliciousGMWCircuitFamilyHybridCert` is identically `0` (in
particular independent of `PPTParam.replyBound`, so the hybrid is steady). -/
theorem growth_maliciousGMWCircuitFamilyHybridCert (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (p : PPTParam n) (w : List Bool) :
    (maliciousGMWCircuitFamilyHybridCert n C hwIn hC).growth p w = 0 := by
  rfl

/-- **Uniform strict-PPT certificate for `maliciousGMWCircuitFamilyHybrid`:** for every fixed
`n ≥ 1` (`[NeZero n]`), whenever `wIn` is polynomial-time computable from unary `κ` to unary
`encUnary` and `κ ↦ (C κ).code` is polynomial-time computable from unary `κ` to `Boolean.encCode`,
`maliciousGMWCircuitFamilyHybrid n wIn wOut C` satisfies `HybridProtocol.IsPPT` over
`(sfeFamilyPartyPort n, WordPort.ofDecoder Decoder.unit Decoder.unit, authGMWPartyPort n)` in the
static-corruption, pull-based word-port UC model (not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilyHybrid_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyHybrid n wIn wOut C).IsPPT
      (sfeFamilyPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWPartyPort n) :=
  ⟨maliciousGMWCircuitFamilyHybridCert n C hwIn hC⟩

/-! ### Global reply-length bounds and `Computational.ReplyCap` -/

/-- Every `some (.output v)` payload in the `OracleComp.support` of a party activation of
`maliciousGMWCircuitFamilyHybridHandle` at security parameter `κ` has exact length `wOut κ`,
regardless of the subroutine oracle's replies or the current state `st`. -/
theorem length_output_of_mem_support_maliciousGMWCircuitFamilyHybridHandle (n : ℕ)
    (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (i : Fin n) (x : SFEInput (List Bool)) (st st' : Fin n → Bool) {v : List Bool}
    (h : (some (.output v), st') ∈ OracleComp.support
      ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ (.inl (i, x))).run st)) :
    v.length = wOut κ := by
  cases x with
  | input val =>
    dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run] at h
    split_ifs at h
    · obtain ⟨_, _, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp h
      cases OracleComp.eq_of_mem_supportWith_pure h'
    · cases OracleComp.eq_of_mem_supportWith_pure h
  | query =>
    dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run] at h
    obtain ⟨rs, hrs, h'⟩ := OracleComp.mem_supportWith_bind_iff.mp h
    have hdec := (Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h')).1.symm
    have hlen := ((OracleComp.mem_supportWith_mapM_iff _ _ _ rs).mp hrs).length_eq
    rw [length_eq_of_gmwDecodeOpenReplies hdec, ← hlen, length_gmwCodePartyOpenWires]
    simp only [Circuit.code, List.length_ofFn, Nat.mul_div_right _ i.pos, Nat.add_sub_cancel]

/-- Global (all-state) `Machine.IsReplyBounded` for `maliciousGMWCircuitFamilyHybrid` whenever
`wOut` is `PolynomiallyBounded` (witnessed by `wOut p.secParam + 2`, since the handler reads `κ`
from `PPTParam.secParam` rather than stored state). -/
theorem maliciousGMWCircuitFamilyHybrid_isReplyBounded (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) :
    Machine.IsReplyBounded (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfeFamilyPartyPort n)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hwOut
  have hpoly : PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => wOut p.secParam + 2) := by
    have hκ : PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
        (fun p => p.secParam) :=
      (encPPTParam_secParam_polyTime n .id').polyBounded
    refine PolyBounded.mono (v := fun p : PPTParam n => c * (p.secParam + 1) ^ d + 2) ?_
      fun p => Nat.add_le_add_right (hcd p.secParam) 2
    growth_poly [hκ]
  refine ⟨fun p => wOut p.secParam + 2, hpoly, fun p q st y hy => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · have hsup := ProbOracleComp.support_lowerWith_subset _ _ _ hy
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
    rw [length_sfeFamilyPartyPort_reply]
    rcases y with ⟨_ | (v | _), st'⟩ <;> dsimp only
    · exact Nat.zero_le _
    · rw [length_output_of_mem_support_maliciousGMWCircuitFamilyHybridHandle
        n wIn wOut C p.secParam i x st st' hsup]
    · omega
  · simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.ofDecoder]

/-- Global (all-state) `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`) for `maliciousGMWCircuitFamilyProtocol` over
`WordInterface.protocol (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n)` whenever `wOut` is
`PolynomiallyBounded`. -/
theorem maliciousGMWCircuitFamilyProtocol_isReplyBounded (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) :
    Machine.IsReplyBounded (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
      WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n)) :=
  ((maliciousGMWCircuitFamilyHybrid_isReplyBounded n C hwOut).hybridWrap
    (nq := authGMWIdealNetPort n)).comp
    (fAuthGMWWord_routed_isReplyBounded n (gmwCircuitFamilyCap n wIn wOut C))

/-- Uniform `Computational.ReplyCap` for statically routed `maliciousGMWCircuitFamilyProtocol`
whenever `wOut` is `PolynomiallyBounded`, for every corruption set `Cset` and every environment
`Z` (directly discharging `Computational.ProtocolCap` and `isPPT_exec_of_reachable`). -/
theorem maliciousGMWCircuitFamilyProtocol_replyCap (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n)) :
    Computational.ReplyCap
      (fun κ set => corruptRouter set (maliciousGMWCircuitFamilyProtocol n wIn wOut C κ set))
      WordInterface.empty (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n) Cset Z :=
  Computational.ReplyCap.of_global Z Cset
    (maliciousGMWCircuitFamilyProtocol_isReplyBounded n C hwOut).routeCorrupt

/-! ### Per-activation request-cost bound and composed `Protocol.IsPPT` -/

private theorem length_authGMWPartyPort_query_le_of_wiresLt {n M : ℕ} [NeZero n]
    (i : Fin n) {cmd : AuthGMWInput n} (hcmd : cmd.wiresLt M) :
    ((authGMWPartyPort n).query (i, cmd)).length + 1 ≤ 5 * M + 4 * n + 10 := by
  have hnat : ∀ {w : ℕ}, w < M → (encNat w).length ≤ M := fun hw =>
    length_encNat_le_of_lt_two_pow (hw.trans Nat.lt_two_pow_self)
  have hfin (j : Fin n) : (encFinEnum (Fin n) j).length ≤ n := by
    simpa only [encFinEnum_fin_apply, encUnary_apply, List.length_replicate] using j.isLt.le
  have hi := hfin i
  change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query (i, cmd)).length + 1 ≤ _
  rw [length_encProd, authGMWInputPort_query_apply]
  cases cmd with
  | commitInput w owner b =>
    have hw := hnat hcmd
    have ho := hfin owner
    simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
    enc_len
  | gate w g =>
    have hw := hnat hcmd.1
    have hg := hcmd.2
    simp only [authGMWInputEquiv, Equiv.coe_fn_mk, encSum_inr, encSum_inl, List.length_cons,
      length_encProd, encAuthGMWGateOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      authGMWGateOpEquiv]
    cases g with
    | const _ => enc_len
    | not w₁ =>
      have h1 := hnat (by simpa [AuthGMWGateOp.inBounds] using hg)
      enc_len
    | xor w₁ w₂ | and w₁ w₂ =>
      obtain ⟨h1, h2⟩ : w₁ < M ∧ w₂ < M := by simpa [AuthGMWGateOp.inBounds] using hg
      have hl1 := hnat h1
      have hl2 := hnat h2
      enc_len
  | openTo w r =>
    have hw := hnat hcmd
    have hr := hfin r
    simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
    enc_len
  | queryWire w | queryOpen w =>
    have hw := hnat hcmd
    simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
    enc_len

/-- Explicit per-activation encoded request-cost bound for `maliciousGMWCircuitFamilyHybrid` over
`authGMWPartyPort n`: writing `M := gmwCircuitFamilyCap n wIn wOut C κ`, every activation spends at
most `(2 * M + n) * (5 * M + 4 * n + 10)` units of `WordInterface.requestCost` (independent of the
request word, state, and oracle replies; each binary wire ID `w < M` is bounded coarsely by `M`
bits). -/
theorem maliciousGMWCircuitFamilyHybrid_isCostBounded (n : ℕ) [NeZero n] (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) (st : Fin n → Bool) :
    let M := gmwCircuitFamilyCap n wIn wOut C κ
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun pq => ((authGMWPartyPort n).query pq).length + 1)
      ((maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ q).run st)
      ((2 * M + n) * (5 * M + 4 * n + 10)) := by
  intro M
  let K := 5 * M + 4 * n + 10
  have hcap : M = gmwOutBase n (wIn κ) (C κ) + n * wOut κ := gmwCapVal_eq n (wIn κ) (wOut κ) (C κ)
  have hdiv : (C κ).code.2.length / n = wOut κ := by
    simp only [Circuit.code, List.length_ofFn, Nat.mul_div_right _ (NeZero.pos n)]
  rcases q with ⟨i, val | _⟩ | ⟨⟩ <;>
    dsimp only [maliciousGMWCircuitFamilyHybridHandle, StateT.run]
  · split_ifs
    · refine ((OracleComp.IsCostBounded.mapM (n := K) fun cmd hcmd =>
        (OracleComp.IsCostBounded.query (Sum.inr (i, cmd))).mono
          (length_authGMWPartyPort_query_le_of_wiresLt i
            (gmwCodePartyCmds_wiresLt (C κ) i val hcmd))).bind fun _ => .pure _ 0).mono ?_
      have hlen := length_gmwCodePartyCmds_le n (wIn κ) (C κ).code i val
      rw [← gmwCircuitFamilyCap_eq_code, hdiv, Nat.mul_add, Nat.mul_one] at hlen
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_right K (by
        dsimp only [M] at hcap ⊢
        omega)
    · exact .pure _ _
  · refine ((OracleComp.IsCostBounded.mapM (n := K) fun w hw =>
      (OracleComp.IsCostBounded.query (Sum.inr (i, AuthGMWInput.queryOpen w))).mono
        (length_authGMWPartyPort_query_le_of_wiresLt i (cmd := AuthGMWInput.queryOpen w) (by
          rw [gmwCodePartyOpenWires_eq_gmwPartyOpenWires] at hw
          exact gmwPartyOpenWires_lt_cap hw))).bind fun _ => .pure _ 0).mono ?_
    have hmul : wOut κ + 1 ≤ n * (wOut κ + 1) := Nat.le_mul_of_pos_left _ i.pos
    rw [Nat.add_zero, length_gmwCodePartyOpenWires, hdiv]
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact Nat.mul_le_mul_right K (by omega)
  · exact .pure _ _

/-- **Uniform strict-PPT composition with `maliciousGMWCircuitFamilyHybrid`:** for every fixed
`n ≥ 1` (`[NeZero n]`), composing the circuit-family hybrid with any uniform strict-PPT protocol `π`
over the `fAuthGMW` party interface `authGMWPartyPort n`, whatever its network port `net`, satisfies
`Protocol.IsPPT` whenever `wIn` is unary-to-unary and `κ ↦ (C κ).code` is polynomial-time
computable. Uses the zero additive state growth of `maliciousGMWCircuitFamilyHybridCert` and the
request-cost bound `maliciousGMWCircuitFamilyHybrid_isCostBounded`. -/
theorem maliciousGMWCircuitFamilyHybrid_isPPT_compose (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {NQ NR : Type} {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR} {net : WordPort NQ NR}
    (hπ : π.IsPPT (authGMWPartyPort n) net) :
    (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C) π).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (WordPort.sum (authGMWPartyPort n) net)) := by
  let nq := WordPort.sum (authGMWPartyPort n) net
  let compNet := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) nq
  let hybCost (κ : ℕ) : ℕ :=
    (2 * gmwCircuitFamilyCap n wIn wOut C κ + n) *
      (5 * gmwCircuitFamilyCap n wIn wOut C κ + 4 * n + 10)
  let a := (maliciousGMWCircuitFamilyHybridCert n C hwIn hC).hybridWrap (nq := nq)
  refine a.isPPT_comp_of_steady_cost
    (hπ.corruptRouter (WordPort.computable_partyIndex (authGMWInputPort n))) (fun p b w => ?_)
    (fun p w => hybCost p.secParam + (compNet.query (compNet.queryDecoder.decode w)).length) ?_
    fun p req st => ?_
  · simp [a, PPTCertificate.hybridWrap, PPTCertificate.hybridWrapWith,
      PPTCertificate.hybridWrapWithEquiv, growth_maliciousGMWCircuitFamilyHybridCert]
  · have hq := compNet.queryDecoder.computableInPolyTime.encoding_comp
    have hcap := computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC
    realize_ppt [hybCost]
  · have hcost := maliciousGMWCircuitFamilyHybrid_isCostBounded n wIn wOut C p.secParam
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · exact (isCostBounded_liftParty nq
        (hcost (.inl ((sfeFamilyPartyPort n).queryDecoder.decode w)) st)).mono
          (Nat.le_add_right _ _)
    · change OracleComp.IsCostBounded _
        ((hybridWrap (maliciousGMWCircuitFamilyHybrid n wIn wOut C p.secParam p.corrupted)).handle
          (.inr (compNet.queryDecoder.decode w)) |>.run st) _
      rcases compNet.queryDecoder.decode w with u | sq
      · refine (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inl _ u st)).mpr ?_
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isCostBounded_liftParty nq (hcost (.inr u) st)).mono (Nat.le_add_right _ _))
      · refine (congrArg (OracleComp.IsCostBounded _ · _)
          (hybridWrap_handle_inr_inr _ sq st)).mpr ?_
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))

/-- **Uniform strict-PPT certificate for `maliciousGMWCircuitFamilyProtocol`:** for every fixed
`n ≥ 1` (`[NeZero n]`), whenever `wIn` is polynomial-time computable from unary `κ` to unary
`encUnary` and `κ ↦ (C κ).code` is polynomial-time computable from unary `κ` to `Boolean.encCode`,
`maliciousGMWCircuitFamilyProtocol n wIn wOut C` (composed over `fAuthGMWWord`) satisfies
`Protocol.IsPPT` over `(sfeFamilyPartyPort n, gmwAuthComposeNetPort n)` in the static-corruption,
pull-based word-port UC model (no `of_finite`, `Decoder.finite`, or `encFinite` on wires, wire
tables, or circuits; not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilyProtocol_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyProtocol n wIn wOut C).IsPPT
      (sfeFamilyPartyPort n) (gmwAuthComposeNetPort n) :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose n C hwIn hC
    (fAuthGMWWord_isPPT n (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC)).toProtocol

end Cslib.Crypto.Protocols.UC

end
