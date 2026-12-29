/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Strict-PPT Certificates and Dyadic Boundary for Helper-Assisted OT

Intermediate fixed-group step toward `#1212` and `#10521` (both issues remain open, together with
growing-parameter uniformity `#5285`). All declarations in this module are original library results
(no cited theorem endpoint is claimed).

Over the total binary `WordPort` presentations of
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Ports.lean` and the shared
`fotBoolBackPort`, this module establishes:

* **Dyadic-free global reply bounds:** for every finite `M`, `helperOTProtocol M`,
  `(HelperOT.fot M).toProtocol`, and `helperOTSim M` have constant-bounded encoded replies, using
  Mathlib's `Set.Finite.bddAbove` on `Set.finite_range` together with the explicit linear bounds of
  `CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Ports.lean`.
* **Uniform strict-PPT certificates and closure:** `HelperOT.fot M` is constructively uniform
  strict PPT for every message type `M` and total polynomial-time decoder `decM : Decoder encM`
  (no `[Finite M]`, `[AddCommGroup M]`, or dyadic hypothesis), using a tail-unframed `OTState M`
  codec whose `onInput` growth is at most the decoded party query word length plus `4` and whose
  `onBackdoor` growth is `0`. For finite `M`, `Set.Finite.bddAbove` on that same codec yields a
  constant state-length bound for `compose_fot_isPPT_of_fixedFinite`. Under
  `∃ k, Fintype.card M = 2 ^ k`, both `helperOTProtocol M` and `helperOTSim M` admit
  constant-bounded-state `PPTCertificate`s via `PPTCertificate.exists_of_fixedFinite` (certifying
  `helperOTSim M` solely through its three public interface lemmas `helperOTSim_eq_zero`,
  `finite_helperOTSim_state`, and `helperOTSim_queriesSatisfy`, without importing private
  internals). Consequently, `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` closes
  `compSim (helperOTSim M) A`, `compSim (hybridSim (helperOTSim M)) A`,
  `compose ρ (helperOTProtocol M)`, and (dyadic-free) `compose ρ (HelperOT.fot M).toProtocol` with
  zero steadiness or request-cost restrictions on `A` or `ρ`.
* **Exact dyadic sharpness:** when `¬ ∃ k, Fintype.card M = 2 ^ k`, neither `helperOTProtocol M` nor
  `helperOTSim M` is strict PPT, because at `C = {0}` querying `deliverH2S` reveals a uniform mask
  hitting `0` with probability `(Fintype.card M)⁻¹`, which no closed fair-coin
  `Turing.MultiTapePTM` run can emit (`Turing.MultiTapePTM.eval_runClosed_apply_ne_inv`).

## Model boundary

* **Fixed message group (`#5285`):** `(M, encM, decM)` is fixed outside every `.IsPPT` statement.
  `fot_isPPT` is constructive in `decM` with no `[Finite M]` assumption (only framing and copying
  `encM` payloads, so it applies to infinite types such as `List Bool` or `ℕ`). The
  `*_of_fixedFinite` protocol, simulator, and composition theorems apply
  `PPTCertificate.exists_of_fixedFinite` (or `Set.Finite.bddAbove` for
  `compose_fot_isPPT_of_fixedFinite`), so their uniformity is in `(κ, replyBound, C, req, state)`,
  not in `Fintype.card M`.
* **Exact dyadic sampling:** `helperOTProtocol M` and `helperOTSim M` draw exact
  `ProbComp.uniform M`, so exact strict PPT holds if and only if `∃ k, Fintype.card M = 2 ^ k`.
  Non-dyadic groups (such as `ZMod 3` or `ZMod 7`) require an approximate-sampling variant outside
  this module; `fot_isPPT`, `compose_fot_isPPT_of_fixedFinite`, and all three
  `Machine.IsReplyBounded` theorems hold without the dyadic hypothesis.
* **Pull-based word-port UC (`#1212`, `#10521`):** fixed three-party (`Fin 3`), single-session,
  static-corruption, pull-based, uniform strict-PPT word-port UC. No equivalence with interactive
  Turing machine UC [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.fot_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim_isReplyBounded`: dyadic-free constant global reply
  bounds.
* `Cslib.Crypto.Protocols.UC.HelperOT.fot_isPPT`: `[Finite M]`-free constructive uniform strict-PPT
  certificate for `HelperOT.fot M`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTProtocol_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_compSim_helperOTSim_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_compSim_hybridSim_helperOTSim_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.compose_helperOTProtocol_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.compose_fot_isPPT_of_fixedFinite`: fixed-instance uniform
  strict-PPT certificates and unrestricted `compSim` / `hybridSim` / `compose` closure.
* `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOTProtocol_isPPT_of_not_dyadic`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOTSim_isPPT_of_not_dyadic`: sharpness of the
  power-of-two cardinality hypothesis for exact fair-coin strict PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Dyadic-free global reply bounds -/

section ReplyBounds

/-- Every activation of `helperOTProtocol M` emits a reply word of constant-bounded length on
`helperOTPartyPort decM` and `helperOTNetPort decM` (dyadic-free). -/
theorem helperOTProtocol_isReplyBounded {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    Machine.IsReplyBounded (helperOTProtocol M) WordInterface.empty
      (WordInterface.protocol (helperOTPartyPort decM) (helperOTNetPort decM)) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  have hm (m : M) : (encM m).length ≤ B := hB ⟨m, rfl⟩
  refine ⟨fun _ => max (3 * B + 5) (B + 7), .const _, fun _ q _ x _ => ?_⟩
  rcases q with _ | _
  · exact (length_helperOTPartyPort_reply_le decM hm x.1).trans
      (show B + 2 ≤ max (3 * B + 5) (B + 7) by omega)
  · exact length_helperOTNetPort_reply_le decM hm x.1

/-- Every activation of `(HelperOT.fot M).toProtocol` emits a reply word of constant-bounded length
on `helperOTPartyPort decM` and `fotBoolBackPort` (no `[AddCommGroup M]` or dyadic hypothesis). -/
theorem fot_isReplyBounded {M : Type} [Finite M] {encM : M ↪ List Bool} (decM : Decoder encM) :
    Machine.IsReplyBounded (fot M).toProtocol WordInterface.empty
      (WordInterface.protocol (helperOTPartyPort decM) fotBoolBackPort) := by
  let _ := finite_otBackdoorReply
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  obtain ⟨bK, hbK⟩ :=
    (Set.finite_range fun r : OTBackdoorReply => (fotBoolBackPort.reply r).length).bddAbove
  refine ⟨fun _ => max (B + 2) bK, .const _, fun _ q _ x _ => ?_⟩
  rcases q with _ | _
  · exact (length_helperOTPartyPort_reply_le decM (fun m => hB ⟨m, rfl⟩) x.1).trans
      (le_max_left _ _)
  · exact (hbK ⟨x.1, rfl⟩).trans (le_max_right _ _)

/-- Every activation of `helperOTSim M` emits a reply word of constant-bounded length on
`helperOTRealNetPort decM` (dyadic-free). -/
theorem helperOTSim_isReplyBounded {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    Machine.IsReplyBounded (helperOTSim M)
      (WordInterface.net (helperOTIdealNetPort decM))
      (WordInterface.net (helperOTRealNetPort decM)) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  exact ⟨fun _ => max (3 * B + 5) (B + 7) + 1, .const _, fun _ _ _ x _ =>
    length_helperOTRealNetPort_reply_le decM (fun m => hB ⟨m, rfl⟩) x.1⟩

end ReplyBounds

/-! ### 2. Uniform strict-PPT certificates -/

section Certificates

private abbrev OTStateFields (M : Type) : Type :=
  (Bool × Bool) × Option Bool × Option (M × M)

private abbrev encOTStateFields {M : Type} (encM : M ↪ List Bool) :
    OTStateFields M ↪ List Bool :=
  encProd (encProd encBool encBool)
    (encProd (encSilentOption encBool) (encSilentOption (encProd encM encM)))

/-- Places `senderMsgs` at the unframed tail so storing a sender pair adds no framing factor and
flipping `delivered` or `aborted` preserves encoded length. -/
private def otStateEquiv (M : Type) : OTState M ≃ OTStateFields M where
  toFun s := ((s.delivered, s.aborted), s.receiverChoice,
    s.senderMsgs.map fun m => (m.m₀, m.m₁))
  invFun t :=
    { senderMsgs := t.2.2.map fun p => ⟨p.1, p.2⟩, receiverChoice := t.2.1,
      delivered := t.1.1, aborted := t.1.2 }
  left_inv s := by rcases s with ⟨_ | ⟨_, _⟩, _, _, _⟩ <;> rfl
  right_inv t := by rcases t with ⟨⟨_, _⟩, _, _ | ⟨_, _⟩⟩ <;> rfl

private abbrev encOTState {M : Type} (encM : M ↪ List Bool) : OTState M ↪ List Bool :=
  (otStateEquiv M).toEmbedding.trans (encOTStateFields encM)

private def fotBackdoor {M : Type} : OTBackdoor → OTState M → OTBackdoorReply × OTState M
  | .query, s => (.status s.status, s)
  | .deliver, s => (.ack, if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      { s with delivered := true } else s)
  | .abort, s => (.ack, if !s.delivered then { s with aborted := true } else s)

private theorem computable_fotInput {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    ComputableInPolyTime (fun p : (Fin 3 × OTInput M) × OTState M => fotInput p.1.1 p.1.2 p.2)
      (encProd (helperOTPartyPort decM).query (encOTState encM))
      (encProd (helperOTPartyPort decM).reply (encOTState encM)) := by
  let encIn := encProd (encProd (encFinEnum (Fin 3))
    (encSum (encProd encM encM) (encSilentOption encBool))) (encOTStateFields encM)
  have hpre : ComputableInPolyTime
      (fun p : (Fin 3 × OTInput M) × OTState M =>
        ((p.1.1, (otInputEquiv M p.1.2).map (fun m => (m.m₀, m.m₁)) id), otStateEquiv M p.2))
      (encProd (helperOTPartyPort decM).query (encOTState encM)) encIn :=
    .of_eq fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl
  have hstep : ComputableInPolyTime
      (fun p : (Fin 3 × ((M × M) ⊕ Option Bool)) × OTStateFields M =>
        p.1.2.elim
          (fun mp => (none, if p.1.1 = 0 ∧ p.2.2.2.isNone then (p.2.1, p.2.2.1, some mp) else p.2))
          (fun ob => ob.elim
            (if p.1.1 = 1 then
              (if p.2.1.2 then some none else if p.2.1.1 then
                p.2.2.2.elim none fun mp =>
                  p.2.2.1.elim none fun b => some (some (if b then mp.2 else mp.1))
              else none)
            else none, p.2)
            (fun b => (none,
              if p.1.1 = 1 ∧ p.2.2.1.isNone then (p.2.1, some b, p.2.2.2) else p.2))))
      encIn (encProd (encSilentOption (encSilentOption encM)) (encOTStateFields encM)) := by
    realize_ppt [encIn]
  refine (hstep.comp hpre).of_enc_eq fun ⟨⟨i, x⟩, s⟩ => ?_
  fin_cases i <;> rcases x with ⟨_, _⟩ | _ | _ <;>
    rcases s with ⟨_ | ⟨_, _⟩, _ | _, _ | _, _ | _⟩ <;> rfl

private theorem computable_fotBackdoor {M : Type} (encM : M ↪ List Bool) :
    ComputableInPolyTime (fun p : OTBackdoor × OTState M => fotBackdoor p.1 p.2)
      (encProd fotBoolBackPort.query (encOTState encM))
      (encProd fotBoolBackPort.reply (encOTState encM)) := by
  let encIn := encProd (encSilentOption encBool) (encOTStateFields encM)
  have hpre : ComputableInPolyTime
      (fun p : OTBackdoor × OTState M => (otBackdoorEquiv p.1, otStateEquiv M p.2))
      (encProd fotBoolBackPort.query (encOTState encM)) encIn := .of_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun p : Option Bool × OTStateFields M =>
        p.1.elim
          (some (⟨p.2.2.2.isSome, p.2.2.1.isSome, p.2.1.1, p.2.1.2⟩ : OTStatus), p.2)
          (fun isAbort => (none, if isAbort then
              (if !p.2.1.1 then ((p.2.1.1, true), p.2.2) else p.2)
            else if p.2.2.2.isSome && p.2.2.1.isSome && !p.2.1.2 then
              ((true, p.2.1.2), p.2.2) else p.2)))
      encIn (encProd (encSilentOption encOTStatus) (encOTStateFields encM)) := by
    realize_ppt [encIn]
  refine (hstep.comp hpre).of_enc_eq fun ⟨q, s⟩ => ?_
  cases q <;> rcases s with ⟨_ | ⟨_, _⟩, _ | _, _ | _, _ | _⟩ <;> rfl

private theorem length_encOTState {M : Type} (encM : M ↪ List Bool) (s : OTState M) :
    (encOTState encM s).length = 2 * (encSilentOption encBool s.receiverChoice).length + 10 +
      (encSilentOption (encProd encM encM) (s.senderMsgs.map fun m => (m.m₀, m.m₁))).length := by
  change (encOTStateFields encM (otStateEquiv M s)).length = _
  dsimp only [encOTStateFields, otStateEquiv, Equiv.coe_fn_mk]
  enc_len [encBool_apply]

private def fotCert {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    (fot M).PPTCertificate (helperOTPartyPort decM) fotBoolBackPort :=
  let decS : Decoder (encOTState encM) := ((Decoder.bool.pair Decoder.bool).pair
    ((Decoder.option Decoder.bool).pair (Decoder.option (decM.pair decM)))).mapEquiv
    (otStateEquiv M)
  let pp := helperOTPartyPort decM
  { stateCodec := WordCodec.ofDecoder decS
    init := (isPPTOn_iff_encoded.mp (ComputableInPolyTime.const
      (encOut := encOTState encM) ({} : OTState M)).isPPTOn).congr fun _ => rfl
    onInput := IdealFunctionality.wordStep_isPPTOn decS _
      (fun q : Fin 3 × OTInput M => (fot M).onInput q.1 q.2) (fun _ _ => rfl)
      (computable_fotInput decM)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decS _ (fot M).onBackdoor
      (fun b s => by cases b <;> rcases s with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl)
      (computable_fotBackdoor encM)
    normalize := decS.computableInPolyTime.encoding_comp
    growth := fun req => (pp.query (pp.queryDecoder.decode req)).length + 4
    growth_poly := pp.queryDecoder.computableInPolyTime.polyBounded_length.add (.const 4)
    preserve_onInput := fun req (s : OTState M) res hres => by
      obtain rfl := (PMF.mem_support_pure_iff _ res).mp hres
      rcases pp.queryDecoder.decode req with ⟨i, x⟩
      change (encOTState encM (fotInput i x s).2).length ≤
        (encOTState encM s).length + ((pp.query (i, x)).length + 4)
      fin_cases i <;> rcases x with ⟨m₀, m₁⟩ | b | _ <;> dsimp only [fotInput] <;>
        simp only [Fin.zero_eta, Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
          ↓reduceIte] <;>
        (try split_ifs with h) <;> try exact Nat.le_add_right _ _
      · have hq : (pp.query (0, .send ⟨m₀, m₁⟩)).length =
            (encProd encM encM (m₀, m₁)).length + 2 := rfl
        rw [length_encOTState, length_encOTState, hq, Option.isNone_iff_eq_none.mp h]
        enc_len [Option.map_some, Option.map_none]
      · rw [length_encOTState, length_encOTState, Option.isNone_iff_eq_none.mp h]
        enc_len [encBool_apply]
    preserve_onBackdoor := fun req (s : OTState M) res hres => by
      dsimp only [fot, UC.fot, StateT.run] at hres
      split at hres <;> (try split_ifs at hres) <;>
        obtain rfl := (PMF.mem_support_pure_iff _ res).mp hres <;>
        exact (show (encOTState encM _).length = (encOTState encM s).length by
          simp only [length_encOTState]).le.trans (Nat.le_add_right _ _) }

/-- Constructive uniform strict-PPT certificate for `HelperOT.fot M` over
`(helperOTPartyPort decM, fotBoolBackPort)` for every message type `M` with a total
polynomial-time decoder `decM : Decoder encM` (no `[Finite M]`, `[AddCommGroup M]`, or dyadic
hypothesis). -/
theorem fot_isPPT {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    (fot M).IsPPT (helperOTPartyPort decM) fotBoolBackPort :=
  ⟨fotCert decM⟩

private theorem finite_otInput (M : Type) [Finite M] : Finite (OTInput M) := by
  let _ : Finite (OTMessages M) :=
    Finite.of_injective (fun p : OTMessages M => (p.m₀, p.m₁)) fun ⟨_, _⟩ ⟨_, _⟩ h => by
      cases h
      rfl
  exact Finite.of_equiv _ (otInputEquiv M).symm

private theorem exists_helperOTProtocol_boundedCert {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    ∃ (cert : PPTCertificate (helperOTProtocol M) WordInterface.empty
        (WordInterface.protocol (helperOTPartyPort decM) (helperOTNetPort decM))) (B : ℕ),
      ∀ κ C s, ((cert.codec κ C).enc s).length ≤ B := by
  have hU {α : Type} [Fintype α] [Nonempty α] (hc : ∃ k, Fintype.card α = 2 ^ k) :
      OracleComp.QueriesSatisfy IsDyadicDraw (ProbComp.uniform α) :=
    let ⟨k, hk⟩ := hc
    (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (OracleComp.QueriesSatisfy.query ⟨k, (Nat.sub_add_cancel Fintype.card_pos).trans hk⟩)
  let _ : Finite (OTInput M) := finite_otInput M
  let _ : Finite (HelperOTNetQ M) := finite_helperOTNetQ M
  let _ : ∀ q : Empty, Finite (OracleSpec.empty q) := fun q => q.elim
  let _ : ∀ C : Finset (Fin 3), Finite (helperOTProtocol M 0 C).State :=
    fun _ => finite_helperOTState M
  refine PPTCertificate.exists_of_fixedFinite (fun C => helperOTProtocol M 0 C) WordInterface.empty
    (WordInterface.protocol (helperOTPartyPort decM) (helperOTNetPort decM)) (fun C => ?_)
    (fun C q s => ?_)
  · dsimp only [helperOTProtocol]
    split_ifs
    · exact .pure _
    · exact (hU hdyad).bind fun _ => (hU hdyad).bind fun _ =>
        (hU ⟨1, by simp⟩).bind fun _ => .pure _
  · rcases q with ⟨_, _⟩ | _ <;> exact .pure _

private theorem exists_helperOTSim_boundedCert {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    ∃ (cert : PPTCertificate (helperOTSim M)
        (WordInterface.net (helperOTIdealNetPort decM))
        (WordInterface.net (helperOTRealNetPort decM))) (B : ℕ),
      ∀ κ C s, ((cert.codec κ C).enc s).length ≤ B := by
  obtain ⟨k, hk⟩ := hdyad
  have hto : ∀ n, n = 1 ∨ n + 1 = Fintype.card M → IsDyadicDraw n := by
    rintro n (rfl | h)
    · exact isDyadicDraw_one
    · exact ⟨k, h.trans hk⟩
  let _ : Finite (OTInput M) := finite_otInput M
  let _ : Finite (OTOutput M) := Finite.of_equiv _ (otOutputEquiv M).symm
  let _ : Finite (HelperOTNetQ M) := finite_helperOTNetQ M
  let _ : Finite OTBackdoorReply := finite_otBackdoorReply
  let _ : ∀ C : Finset (Fin 3), Finite (helperOTSim M 0 C).State :=
    fun C => finite_helperOTSim_state M 0 C
  have heq : helperOTSim M = fun _ C => helperOTSim M 0 C :=
    funext fun κ => funext fun C => helperOTSim_eq_zero M κ C
  rw [heq]
  exact PPTCertificate.exists_of_fixedFinite (fun C => helperOTSim M 0 C)
    (WordInterface.net (helperOTIdealNetPort decM))
    (WordInterface.net (helperOTRealNetPort decM))
    (fun C => (helperOTSim_queriesSatisfy M 0 C).1.mono hto)
    (fun C q s => ((helperOTSim_queriesSatisfy M 0 C).2 q s).mono fun
      | .inl n, h => hto n h
      | .inr _, _ => trivial)

/-- Fixed-instance uniform strict-PPT certificate for `helperOTProtocol M` over
`(helperOTPartyPort decM, helperOTNetPort decM)` when `Fintype.card M` is a power of two (sharp by
`not_helperOTProtocol_isPPT_of_not_dyadic`; not uniform in `Fintype.card M`, `#5285`). -/
theorem helperOTProtocol_isPPT_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    (helperOTProtocol M).IsPPT (helperOTPartyPort decM) (helperOTNetPort decM) :=
  let ⟨cert, _, _⟩ := exists_helperOTProtocol_boundedCert decM hdyad
  ⟨cert⟩

/-- Fixed-instance uniform strict-PPT certificate for `helperOTSim M` over
`(helperOTIdealNetPort decM, helperOTRealNetPort decM)` when `Fintype.card M` is a power of two
(sharp by `not_helperOTSim_isPPT_of_not_dyadic`; not uniform in `Fintype.card M`, `#5285`). -/
theorem helperOTSim_isPPT_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    (helperOTSim M).IsPPT (helperOTIdealNetPort decM) (helperOTRealNetPort decM) :=
  let ⟨cert, _, _⟩ := exists_helperOTSim_boundedCert decM hdyad
  ⟨cert⟩

/-- Composing `helperOTSim M` with any strict-PPT adversary `A` over an arbitrary control port
`ctl` yields a strict-PPT ideal adversary, with no steadiness or request-cost restriction on `A`
(fixed dyadic `M`, `#5285`). -/
theorem isPPT_compSim_helperOTSim_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
    {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : A.IsPPT (helperOTRealNetPort decM) ctl) :
    (compSim (helperOTSim M) A).IsPPT (helperOTIdealNetPort decM) ctl := by
  obtain ⟨certA⟩ := hA
  obtain ⟨certS, B, hB⟩ := exists_helperOTSim_boundedCert decM hdyad
  exact certA.isPPT_comp_of_replyBounded_boundedState certS
    (helperOTSim_isReplyBounded decM) (fun _ => B) (.const B)
    (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Composing `hybridSim (helperOTSim M)` with any strict-PPT outer adversary `A` over arbitrary
outer ports `(party, raw, ctl)` yields a strict-PPT ideal adversary, with no steadiness or
request-cost restriction on `A` (fixed dyadic `M`, `#5285`). -/
theorem isPPT_compSim_hybridSim_helperOTSim_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
    {In Out NetQ NetR Q R : Type}
    (party : WordPort (Fin 3 × In) (Option Out)) (raw : WordPort NetQ NetR) (ctl : WordPort Q R)
    {A : ExecAdversary 3 In Out
      (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M)) Q R}
    (hA : A.IsPPT (WordPort.sum party (WordPort.sum raw (helperOTRealNetPort decM))) ctl) :
    (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (helperOTSim M)) A
      ).IsPPT (WordPort.sum party (WordPort.sum raw (helperOTIdealNetPort decM))) ctl := by
  obtain ⟨certA⟩ := hA
  obtain ⟨certS, B, hB⟩ := exists_helperOTSim_boundedCert decM hdyad
  exact certA.isPPT_comp_of_replyBounded_boundedState
    (certS.hybridSim party raw (helperOTPartyPort decM) (helperOTNetPort decM) fotBoolBackPort)
    ((helperOTSim_isReplyBounded decM).hybridSim party raw) (fun _ => B) (.const B)
    (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Composing any strict-PPT three-party hybrid protocol `ρ` with `helperOTProtocol M` yields a
strict-PPT protocol, with no steadiness or request-cost restriction on `ρ` (fixed dyadic `M`,
`#5285`). -/
theorem compose_helperOTProtocol_isPPT_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
    {In Out NetQ NetR : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} {raw : WordPort NetQ NetR}
    {ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)}
    (hρ : ρ.IsPPT party raw (helperOTPartyPort decM)) :
    (compose ρ (helperOTProtocol M)).IsPPT party
      (WordPort.sum raw (helperOTRealNetPort decM)) := by
  obtain ⟨certρ⟩ := hρ
  obtain ⟨certπ, B, hB⟩ := exists_helperOTProtocol_boundedCert decM hdyad
  exact (certρ.hybridWrap (nq := helperOTRealNetPort decM)).isPPT_comp_of_replyBounded_boundedState
    (certπ.routeCorrupt (WordPort.computable_partyIndex (helperOTInputPort decM)))
    (helperOTProtocol_isReplyBounded decM).routeCorrupt (fun _ => B) (.const B)
    (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Composing any strict-PPT three-party hybrid protocol `ρ` with `(HelperOT.fot M).toProtocol`
yields a strict-PPT protocol for every finite `M` (no `[AddCommGroup M]`, no dyadic hypothesis, and
no steadiness or request-cost restriction on `ρ`; `#5285`). -/
theorem compose_fot_isPPT_of_fixedFinite {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM)
    {In Out NetQ NetR : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} {raw : WordPort NetQ NetR}
    {ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)}
    (hρ : ρ.IsPPT party raw (helperOTPartyPort decM)) :
    (compose ρ (fot M).toProtocol).IsPPT party
      (WordPort.sum raw (helperOTIdealNetPort decM)) := by
  obtain ⟨certρ⟩ := hρ
  let _ : Finite (OTState M) := Finite.of_equiv _ (otStateEquiv M).symm
  let certF := fotCert decM
  obtain ⟨B, hB⟩ :=
    (Set.finite_range fun s : OTState M => (certF.stateCodec.enc s).length).bddAbove
  exact (certρ.hybridWrap (nq := helperOTIdealNetPort decM)).isPPT_comp_of_replyBounded_boundedState
    (certF.toProtocol.routeCorrupt (WordPort.computable_partyIndex (helperOTInputPort decM)))
    (fot_isReplyBounded decM).routeCorrupt (fun _ => B) (.const B)
    (fun _ _ _ y _ => (hB ⟨y.2, rfl⟩).trans (le_max_left _ _))

end Certificates

/-! ### 3. Sharpness of the dyadic cardinality condition -/

section DyadicSharpness

open Classical in
private noncomputable def peekMaskPred {M : Type} [Zero M] :
    RoutedNetR (OTOutput M) (HelperOTNetR M) → Bool
  | .inr (.helperPair (some p)) => decide (p.m₀ = 0)
  | _ => false

private noncomputable def peekMaskEnv (M : Type) [Zero M] :
    Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ =>
  ProbOracleComp.query (.inr (.inr .deliverH2S)) >>= fun r => pure (peekMaskPred r)

private theorem peekMaskEnv_isPPT {M : Type} [Zero M] [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    (peekMaskEnv M).IsPPT (helperOTPartyPort decM) (helperOTRealNetPort decM) := by
  let _ := finite_helperOTRealNetR M
  let realP := helperOTRealNetPort decM
  let iE := WordInterface.exec (helperOTPartyPort decM) realP
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool => peekMaskPred (realP.replyDecoder.decode p.2))
      (encProd encEnvParam encBits) encBool :=
    (ComputableInPolyTime.of_finite peekMaskPred).comp
      (realP.replyDecoder.computableInPolyTime.comp (.snd encEnvParam encBits))
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inr (.inr .deliverH2S) :
      (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)))
    (k := fun _ w => pure (peekMaskPred (realP.replyDecoder.decode w)))
    (.const _) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
      hpost)).congr fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  dsimp only [peekMaskEnv]
  congr 1
  funext r
  change pure (peekMaskPred (realP.replyDecoder.decode (realP.reply r))) = _
  rw [realP.replyDecoder.decode_enc]

private theorem not_isPPT_of_eval_eq_peekMask {M : Type} [AddCommGroup M] [Fintype M]
    (hnd : ¬ ∃ k, Fintype.card M = 2 ^ k) {prog : ℕ → List Bool → ProbComp Bool}
    (hp : IsPPT encBool prog)
    (heq : (prog 0 []).eval =
      (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {0} (peekMaskEnv M) 0 []).eval) :
    False := by
  classical
  have hodd : ∀ m : ℕ, 0 < m → (¬ ∃ k, m = 2 ^ k) → ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmnd
      by_cases h2 : 2 ∣ m
      · obtain ⟨q, rfl⟩ := h2
        obtain ⟨p, hpp, hp2, hpq⟩ := ih q (by omega) (by omega)
          fun ⟨k, hk⟩ => hmnd ⟨k + 1, by rw [hk, pow_succ']⟩
        exact ⟨p, hpp, hp2, dvd_mul_of_dvd_right hpq 2⟩
      · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd fun h1 => hmnd ⟨0, h1⟩
        exact ⟨p, hpp, fun h => h2 (h ▸ hpm), hpm⟩
  obtain ⟨p, hpp, hp2, hpm⟩ := hodd (Fintype.card M) Fintype.card_pos hnd
  have hreal : (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {0}
      (peekMaskEnv M) 0 []).eval =
      (PMF.uniformOfFintype M).bind fun r0 => PMF.pure (decide (r0 = 0)) := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    uc_norm [peekMaskEnv, corruptRouter, routeNet, helperOTProtocol, helperOTNetStep, StateT.run,
      Finset.mem_singleton, Fin.reduceEq, decide_true, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, PMF.bind_const, peekMaskPred]
    refine congrArg _ (funext fun r0 => ?_)
    drop_uniform with _r1
  have hprob : (prog 0 []).eval true = (Fintype.card M : ℝ≥0∞)⁻¹ := by
    rw [heq, hreal, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : M)]
    · simp [PMF.uniformOfFintype_apply]
    · intro r _ hr
      simp [hr]
    · exact fun h => absurd (Finset.mem_univ 0) h
  obtain ⟨_, _, _, machine, _, _, hrun⟩ := hp.on.exists_halting_polyClock
  have htm := congrArg (fun d : PMF (List Bool) => d (encBool true)) (hrun (0, [])).1
  have hmap : ((prog 0 []).eval.map encBool) (encBool true) = (Fintype.card M : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [hprob]
  exact machine.eval_runClosed_apply_ne_inv _ _ (encBool true) hpp hp2 hpm (htm.symm.trans hmap)

/-- When `Fintype.card M` is not a power of two, `helperOTProtocol M` is not strict PPT over
`(helperOTPartyPort decM, helperOTNetPort decM)`: at `C = {0}`, `deliverH2S` reveals a uniform
mask `r₀ : M` hitting `0` with non-dyadic probability `(Fintype.card M)⁻¹`. -/
theorem not_helperOTProtocol_isPPT_of_not_dyadic {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hnd : ¬ ∃ k, Fintype.card M = 2 ^ k) :
    ¬ (helperOTProtocol M).IsPPT (helperOTPartyPort decM) (helperOTNetPort decM) := fun hP =>
  not_isPPT_of_eval_eq_peekMask hnd
    (isPPT_exec (WordPort.computable_partyIndex (helperOTInputPort decM)) hP
      (helperOTProtocol_isReplyBounded decM) (Adversary.isPPT_dummyAdversary 3 _)
      (Machine.isReplyBounded_id (WordInterface.net (helperOTRealNetPort decM)))
      (peekMaskEnv_isPPT decM) {0}) rfl

/-- When `Fintype.card M` is not a power of two, `helperOTSim M` is not strict PPT over
`(helperOTIdealNetPort decM, helperOTRealNetPort decM)`: at `C = {0}`, `eval_exec_helperOT_dummy_eq`
and `fot_isPPT` would produce a closed strict-PPT run outputting `true` with
non-dyadic probability `(Fintype.card M)⁻¹`. -/
theorem not_helperOTSim_isPPT_of_not_dyadic {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hnd : ¬ ∃ k, Fintype.card M = 2 ^ k) :
    ¬ (helperOTSim M).IsPPT (helperOTIdealNetPort decM) (helperOTRealNetPort decM) := fun hS =>
  not_isPPT_of_eval_eq_peekMask hnd
    (isPPT_exec (WordPort.computable_partyIndex (helperOTInputPort decM))
      (fot_isPPT decM).toProtocol (fot_isReplyBounded decM) hS
      (helperOTSim_isReplyBounded decM) (peekMaskEnv_isPPT decM) {0})
    (eval_exec_helperOT_dummy_eq M {0} (by decide) (peekMaskEnv M) 0 []).symm

end DyadicSharpness

end Cslib.Crypto.Protocols.UC.HelperOT

end
