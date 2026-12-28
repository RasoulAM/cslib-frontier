/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate and Unconditional Reply Cap for `fcom`

Exports the shared uniform strict-PPT certificate `fcom_isPPT` and unconditional reply-cap
theorem `protocolCap_fcom` for the two-party ideal bit-commitment functionality `fcom`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment`) over `(fcomPartyPort, fcomBackPort)`
in this library's static-corruption, pull-based word-port UC model (`#10521`, `#8377`, `#5293`; no
equivalence with interactive Turing machine UC [Canetti2020] is claimed).

Shared across `CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/ExecCut.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/ROCommitment/ExecCut.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fcomExecCutTarget`: shared `Computational.Profile.execCut` ideal
  target profile for `fcom`.

## Main results

* `Cslib.Crypto.Protocols.UC.fcom_isPPT`: `fcom` is uniform strict PPT over
  `(fcomPartyPort, fcomBackPort)` using a constant-length (`≤ 11`-bit) binary state codec.
* `Cslib.Crypto.Protocols.UC.protocolCap_fcom`: every encoded reply of `fcom.toProtocol` fits in
  `3` bits (`length_fcomPartyPort_reply_le`), so `Computational.ProtocolCap` holds unconditionally
  for every adversary/simulator, static corruption set, and environment.
* `Cslib.Crypto.Protocols.UC.tests_fcomExecCutTarget_iff`: characterizes target test acceptance
  under `fcomExecCutTarget` as `Environment.IsPPT` together with `Computational.AdversaryCap`
  (discharging `Computational.ProtocolCap` via `protocolCap_fcom`).

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment functionality `fcom`.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

private def fcomStateEquiv : CommitmentState ≃ Option (Bool × Bool × Bool × Bool) where
  toFun
    | .idle => none
    | .active b ph => some (b, ph.opened, ph.recDelivered, ph.openDelivered)
  invFun
    | none => .idle
    | some (b, op, rd, od) => .active b ⟨op, rd, od⟩
  left_inv := by rintro (_ | ⟨_, _, _, _⟩) <;> rfl
  right_inv := by rintro (_ | ⟨_, _, _, _⟩) <;> rfl

private abbrev encFcomState : CommitmentState ↪ List Bool :=
  fcomStateEquiv.toEmbedding.trans
    (encSilentOption (encProd encBool (encProd encBool (encProd encBool encBool))))

private def fcomStateDecoder : Decoder encFcomState :=
  (Decoder.option (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.bool Decoder.bool)))).mapEquiv fcomStateEquiv

/-- In the word-port UC model over `(fcomPartyPort, fcomBackPort)`, `fcom` is uniform strict PPT
(with constant encoded-state growth bound `11`, original library certificate). -/
theorem fcom_isPPT : fcom.IsPPT fcomPartyPort fcomBackPort := by
  have := finite_commitmentInput
  have := finite_commitmentBackdoor
  have : Finite CommitmentState := Finite.of_equiv _ fcomStateEquiv.symm
  let sc : WordCodec CommitmentState := WordCodec.ofDecoder fcomStateDecoder
  have hlen (s : CommitmentState) : (encFcomState s).length ≤ 11 := by
    rcases s with _ | ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide
  have hstep {Q R : Type} [Finite Q] (port : WordPort Q R)
      (f : Q → CommitmentState → R × CommitmentState) :
      IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
        (IdealFunctionality.wordStep port sc fun q s => pure (f q s)) := by
    have hqd := port.queryDecoder.computableInPolyTime
    have hsd := fcomStateDecoder.computableInPolyTime
    have hfn : ComputableInPolyTime
        (fun p : Q × CommitmentState => (port.reply (f p.1 p.2).1, encFcomState (f p.1 p.2).2))
        (encProd port.query encFcomState) (encProd encBits encBits) := .of_finite _
    have hdec : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (port.queryDecoder.decode p.1, fcomStateDecoder.decode p.2))
        (encProd encBits encBits) (encProd port.query encFcomState) := by realize_ppt
    exact (hfn.comp hdec).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, sc, StateT.run, map_pure, Function.comp_apply]
  exact ⟨{
    stateCodec := sc
    init := (ComputableInPolyTime.const (encFcomState .idle)).isPPTOn
    onInput := hstep fcomPartyPort fun q s => s.stepInput 0 q.1 q.2
    onBackdoor := hstep fcomBackPort fun q s => s.stepBackdoor q
    normalize := fcomStateDecoder.computableInPolyTime.encoding_comp
    growth := fun _ => 11
    growth_poly := .const 11
    preserve_onInput := fun _ _ r _ => (hlen r.2).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ r _ => (hlen r.2).trans (Nat.le_add_left _ _) }⟩

/-- Every encoded reply of `fcom.toProtocol` over `(fcomPartyPort, fcomBackPort)` has at most `3`
bits (`length_fcomPartyPort_reply_le`), so `Computational.ProtocolCap` holds unconditionally for
`fcom` against every adversary/simulator and every environment. -/
theorem protocolCap_fcom {AdvQ AdvR : Type} (S : FcomAdversary AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    Computational.ProtocolCap fcomPartyPort fcomBackPort fcom.toProtocol S C Z :=
  have hrb : Machine.IsReplyBounded fcom.toProtocol WordInterface.empty
      (WordInterface.protocol fcomPartyPort fcomBackPort) :=
    ⟨fun _ => 3, .const 3, fun _ q _ x _ => by
      rcases q with _ | _ <;> exact length_fcomPartyPort_reply_le x.1⟩
  Computational.ReplyCap.of_global _ C hrb.routeCorrupt

/-- Shared `Computational.Profile.execCut` ideal-world target profile for `fcom` (`#10521`). -/
@[expose] def fcomExecCutTarget {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.execCut fcomPartyPort fcomBackPort control fcom.toProtocol

/-- Under `fcomExecCutTarget`, `ProtocolCap` is automatic and test acceptance reduces to
`Environment.IsPPT` together with `Computational.AdversaryCap`. -/
@[simp] theorem tests_fcomExecCutTarget_iff {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    (fcomExecCutTarget control).Tests fcomPartyPort control S C Z ↔
      Z.IsPPT fcomPartyPort control ∧
        Computational.AdversaryCap fcomPartyPort fcomIdealNetPort control S C Z := by
  simp only [fcomExecCutTarget, Computational.Profile.tests_execCut_iff,
    Computational.ExecCap, and_congr_right_iff]
  exact fun _ => ⟨fun h => h.1, fun h => ⟨h, protocolCap_fcom S C Z⟩⟩

end Cslib.Crypto.Protocols.UC

end
