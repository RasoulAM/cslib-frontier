/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for the One-Time-Pad Secure Channel

`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates` proves uniform
strict-PPT computational UC emulation (`pad_emulatesOn_exact`) of `(fsmt P.msgDom).toProtocol` by
`padHybridProtocol P` into `padTarget`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (#10521). This module hardens both sides into `Computational.Profile.execCut`
(`padExecCutSource` and `padExecCutTarget`) and derives `Computational.BoundedEmulation` together
with uniform strict-PPT closed execution output laws for both untruncated executions.

## Where the caps come from

* **Uniform domain length bound.** From `h : P.Efficient sim`, `P.keyGen κ` always supports a valid
  key `k` (`PadScheme.keyGen_dom`), so `P.mask κ k` maps every `m` with `P.msgDom κ m = true` into
  `P.ctDom κ`, where `h.dom_length` bounds ciphertext and key lengths polynomially in `κ` and
  `PadScheme.unmask_mask` plus `h.unmask_poly` yield a unary polynomial-time bound `B κ` on
  `m.length` (`padScheme_msgDom_length_poly`).
* **Unconditional `ProtocolCap`.** Every reachable state of `fsmt P.msgDom` stores only messages in
  `P.msgDom κ`, and every reachable state of `padHybridProtocol P` stores only `fke` keys in
  `P.keyDom κ` and `fauth` ciphertexts in `P.ctDom κ`. Under `PadScheme.Efficient sim`, both
  statically routed protocols therefore satisfy `Computational.ProtocolCap` unconditionally for
  every adversary, corruption set, and environment (`protocolCap_fsmt_of_efficient`,
  `protocolCap_padHybridProtocol_of_efficient`).
* **`AdversaryCap` and `BoundedEmulation`.** Because `padSimClean P` is globally
  `Machine.IsReplyBounded` (`padSimCleanWith_isReplyBounded`), `Computational.adversaryCap_compSim`
  transports real `AdversaryCap` directly to `compSim (padSimClean P) A` without restricting the
  adversary to `SteadyAdversaryAdmissible` or the environment to a global `requestCost` bound
  over arbitrary replies. Combining this with `protocolCap_fsmt_of_efficient` yields
  `Computational.BoundedEmulation` (`padHybridProtocol_boundedEmulation`).

## Model boundary

All results remain in `cslib-frontier`'s fixed-two-party (`Fin 2`), single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model in the `(fke, fauth)`-hybrid
model (#8377, #10521); no equivalence to interactive Turing machine UC [Canetti2020] is claimed.
Generic `P` relies on `PadScheme.secrecy` with no computational hardness assumption; `fsmt_isPPT`
(polymorphic in `dom`), `padHybridProtocol_isPPT`, `padHybridProtocol_boundedEmulation`,
`isPPT_ideal_exec_pad_execCut`, and `isPPT_real_exec_pad_execCut` take explicit polynomial-time
decidability certificates for the message domain (`PadScheme.msgDom`), and
`padHybridProtocol_isPPT` and `padHybridProtocol_boundedEmulation` take an explicit uniform
strict-PPT certificate for `PadScheme.keyGen` (`isPPT_real_exec_pad_execCut` inherits its
certificate from `isPPT_ideal_exec_pad_execCut` via `eval_exec_padProtocol_eq_padSimClean` without
requiring `PadScheme.keyGen` to be PPT). `padExecCutSource` and `padExecCutTarget` enforce
`Computational.ExecCap` (`AdversaryCap ∧ ProtocolCap` along the actual untruncated execution)
alongside `Environment.IsPPT` via `Profile.execCut` (rejecting echo-doubling pairs where reply
caps fail rather than imposing a global `HasPolyRequestCost` bound over arbitrary replies); the
polynomial `WordInterface.requestCost` bound (corresponding to `HasPolyRequestCost`, stated
inline as an existential in the public signature so
`CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import) enters only as the
sufficient condition in `execCap_padHybridProtocol_of_cost`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.padExecCutSource`: `Computational.Profile.execCut` profile for
  `padHybridProtocol P` on `padHetNetPort`.
* `Cslib.Crypto.Protocols.UC.padExecCutTarget`: `Computational.Profile.execCut` profile for
  `(fsmt P.msgDom).toProtocol` on `smtBack`.

## Main results

* `Cslib.Crypto.Protocols.UC.fsmt_isPPT`, `Cslib.Crypto.Protocols.UC.padHybridProtocol_isPPT`:
  uniform strict-PPT certificates for `fsmt` and `padHybridProtocol P`.
* `Cslib.Crypto.Protocols.UC.padScheme_msgDom_length_poly`,
  `Cslib.Crypto.Protocols.UC.protocolCap_fsmt_of_efficient`,
  `Cslib.Crypto.Protocols.UC.protocolCap_padHybridProtocol_of_efficient`,
  `Cslib.Crypto.Protocols.UC.execCap_padHybridProtocol_of_cost`: plaintext domain bound, protocol
  caps, and full execution reply cap.
* `Cslib.Crypto.Protocols.UC.pad_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.pad_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.pad_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.padHybridProtocol_boundedEmulation`,
  `Cslib.Crypto.Protocols.UC.xorPad_boundedEmulation`: execution-capped witnesses, emulation, and
  `BoundedEmulation`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_pad_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_pad_execCut`: uniform strict-PPT output laws for both
  untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped profiles -/

/-- Real-side `Computational.Profile.execCut` profile for `padHybridProtocol P` on `smtParty` and
`padHetNetPort` (#10521). -/
@[expose] def padExecCutSource (P : PadScheme) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R :=
  Computational.Profile.execCut smtParty padHetNetPort control (padHybridProtocol P)

/-- Ideal-side `Computational.Profile.execCut` profile for `(fsmt P.msgDom).toProtocol` on
`smtParty` and `smtBack` (#10521). -/
@[expose] def padExecCutTarget (P : PadScheme) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 SmtInput (List Bool) SmtBackdoor SmtStatus Q R :=
  Computational.Profile.execCut smtParty smtBack control (fsmt P.msgDom).toProtocol

/-! ### 2. Uniform strict-PPT certificates for `fsmt` and `padHybridProtocol` -/

private dec_structure encSmtState smtStateDecoder : SmtState where
  secParam : Decoder.unary, msg : (Decoder.option Decoder.bits),
  armed : Decoder.bool, live : Decoder.bool, receiverActive : Decoder.bool,
  delivered : Decoder.bool

private dec_structure encPadState padStateDecoder : PadState where
  pending : (Decoder.option Decoder.bits), sent : Decoder.bool

private theorem length_encSmtState (s : SmtState) :
    (encSmtState s).length = 2 * s.secParam + 2 * (encSilentOption encBits s.msg).length + 12 := by
  enc_len [encSmtState_apply, encSmtStateFields]

private theorem length_encPadState (s : PadState) :
    (encPadState s).length = 2 * (encSilentOption encBits s.pending).length + 2 := by
  enc_len [encPadState_apply, encPadStateFields]

section SmtPPT

@[local fun_prop]
private theorem computable_smtIn_equiv :
    ComputableInPolyTime SmtInput.equivOption smtIn.query (encSilentOption encBits) :=
  .of_eq fun _ => rfl

private theorem SmtState.input_facts (dom : ℕ → List Bool → Bool) (i : Fin 2) (x : SmtInput)
    (s : SmtState) :
    (SmtState.input dom i x s).2.secParam = s.secParam ∧
      (∀ m, s.msg = some m → (SmtState.input dom i x s).2.msg = some m) ∧
      (∀ m, (SmtState.input dom i x s).2.msg = some m →
        s.msg = some m ∨ (i = 0 ∧ x = .send m ∧ dom s.secParam m = true)) ∧
      ∀ m, (SmtState.input dom i x s).1 = some m → s.msg = some m := by
  by_cases hi : i = 0
  · subst hi
    cases x with
    | recv =>
      simp only [SmtState.input, ↓reduceIte]
      split_ifs <;> exact ⟨rfl, fun _ h => h, fun _ h => .inl h, by simp⟩
    | send m =>
      simp only [SmtState.input, ↓reduceIte]
      by_cases hc : (s.msg.isNone && dom s.secParam m) = true
      · obtain ⟨hn, hd⟩ := (Bool.and_eq_true _ _).mp hc
        simp only [hc, ↓reduceIte]
        split_ifs <;>
        · refine ⟨by simp, fun u hu => by simp [hu] at hn, ?_, by simp⟩
          intro u hu
          cases hu
          exact .inr ⟨by simp, by simp, hd⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> exact ⟨by simp, fun _ h => h, fun _ h => .inl h, by simp⟩
  · simp only [SmtState.input, hi, ↓reduceIte]
    refine ⟨by simp, fun _ h => h, fun _ h => .inl h, fun m hm => ?_⟩
    split_ifs at hm
    exact hm

private theorem SmtState.backdoor_facts (b : SmtBackdoor) (s : SmtState) :
    (SmtState.backdoor b s).2.secParam = s.secParam ∧ (SmtState.backdoor b s).2.msg = s.msg := by
  cases b with
  | status | arm => exact ⟨rfl, rfl⟩
  | deliver =>
    simp only [SmtState.backdoor]
    split_ifs <;> exact ⟨rfl, rfl⟩

private theorem computable_smtState_input {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (Fin 2 × SmtInput) × SmtState => SmtState.input dom x.1.1 x.1.2 x.2)
      (encProd smtParty.query encSmtState) (encProd smtParty.reply encSmtState) := by
  have _ := computable_smtIn_equiv
  have h : ComputableInPolyTime
      (fun x : (Fin 2 × SmtInput) × SmtState =>
        if x.1.1 = 0 then
          let s₁ : SmtState := (SmtInput.equivOption x.1.2).elim x.2 fun m =>
            if x.2.msg.isNone && dom x.2.secParam m then { x.2 with msg := some m } else x.2
          ((none : Option (List Bool)),
            if s₁.armed && s₁.msg.isSome then { s₁ with live := true } else s₁)
        else (if x.2.delivered then x.2.msg else none, { x.2 with receiverActive := true }))
      (encProd smtParty.query encSmtState) (encProd smtParty.reply encSmtState) := by
    unfold smtParty WordPort.party
    realize_ppt
  refine h.of_enc_eq fun x => congrArg (encProd smtParty.reply encSmtState) ?_
  cases x.1.2 <;> by_cases h0 : x.1.1 = 0 <;> simp [SmtState.input, SmtInput.equivOption, h0]

private theorem computable_smtState_backdoor :
    ComputableInPolyTime
      (fun x : SmtBackdoor × SmtState => SmtState.backdoor x.1 x.2)
      (encProd smtBack.query encSmtState) (encProd smtBack.reply encSmtState) := by
  have _ : ComputableInPolyTime SmtBackdoor.equivOptionBool smtBack.query (encOption encBool) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime SmtStatus.equivProd.symm
      (encProd encBool (encProd encBool encBool)) smtBack.reply :=
    ComputableInPolyTime.of_enc_eq .id' fun x =>
      congrArg (encProd encBool (encProd encBool encBool)) (SmtStatus.equivProd.apply_symm_apply x)
  have h : ComputableInPolyTime
      (fun x : SmtBackdoor × SmtState =>
        let s₁ := (SmtBackdoor.equivOptionBool x.1).elim x.2 fun b =>
          if b then (if x.2.live then { x.2 with delivered := true } else x.2)
          else { x.2 with armed := true }
        (SmtStatus.equivProd.symm (s₁.msg.isSome, s₁.live, s₁.receiverActive), s₁))
      (encProd smtBack.query encSmtState) (encProd smtBack.reply encSmtState) := by
    realize_ppt
  exact h.of_enc_eq fun x => congrArg (encProd smtBack.reply encSmtState) (by cases x.1 <;> rfl)

/-- `fsmt dom` is uniform strict PPT on `(smtParty, smtBack)` whenever `dom` is decidable in
polynomial time in unary `κ` and the message word. -/
theorem fsmt_isPPT {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    (fsmt dom).IsPPT smtParty smtBack := by
  have hdec := smtStateDecoder.computableInPolyTime
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ secParam := p.1 } : SmtState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encSmtState := by realize_ppt
  refine ⟨{
    stateCodec := WordCodec.ofDecoder smtStateDecoder
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := IdealFunctionality.wordStep_isPPTOn smtStateDecoder
      (fun p : (Fin 2 × SmtInput) × SmtState => SmtState.input dom p.1.1 p.1.2 p.2)
      (fun q => (fsmt dom).onInput q.1 q.2) (fun _ _ => rfl)
      (computable_smtState_input hdom)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn smtStateDecoder
      (fun p : SmtBackdoor × SmtState => SmtState.backdoor p.1 p.2)
      (fsmt dom).onBackdoor (fun _ _ => rfl) computable_smtState_backdoor
    normalize := hdec.encoding_comp
    growth := fun req => 2 * ((smtParty.query (smtParty.queryDecoder.decode req)).length + 1)
    growth_poly := (PolyBounded.const 2).mul
      (smtParty.queryDecoder.computableInPolyTime.polyBounded_length.add (.const 1))
    preserve_onInput := fun req (s : SmtState) result hres => by
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      rcases hq : smtParty.queryDecoder.decode req with ⟨i, x⟩
      rcases SmtState.input_facts dom i x s with ⟨hsec, _, hnew, _⟩
      change (encSmtState (SmtState.input dom i x s).2).length ≤
        (encSmtState s).length + 2 * ((smtParty.query (i, x)).length + 1)
      rw [length_encSmtState, length_encSmtState, hsec]
      cases hm : (SmtState.input dom i x s).2.msg with
      | none => enc_len
      | some m =>
        rcases hnew m hm with hs | ⟨rfl, rfl, _⟩
        · simp only [hs]
          omega
        · have hm' : (smtIn.query (.send m)).length = m.length + 1 := rfl
          have hlen : m.length + 1 ≤ (smtParty.query (0, .send m)).length := by
            change m.length + 1 ≤ (encProd (encFinEnum (Fin 2)) smtIn.query (0, .send m)).length
            enc_len [hm']
          cases s.msg <;> enc_len
    preserve_onBackdoor := fun req (s : SmtState) result hres => by
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      obtain ⟨hsec, hmsg⟩ := SmtState.backdoor_facts (smtBack.queryDecoder.decode req) s
      change (encSmtState (SmtState.backdoor _ s).2).length ≤ (encSmtState s).length + _
      rw [length_encSmtState, length_encSmtState, hsec, hmsg]
      exact Nat.le_add_right _ _ }⟩

private theorem KeState.input_facts (i : Fin 2) (e : KeState) :
    (KeState.input i e).2.secParam = e.secParam ∧ (KeState.input i e).2.key = e.key ∧
      ∀ k, (KeState.input i e).1 = some k → e.key = some k := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [KeState.input, KeState.setReq, KeState.out]
      split_ifs <;> refine ⟨rfl, rfl, ?_⟩ <;> simp

private theorem KeState.backdoor_facts (dom : ℕ → List Bool → Bool) (b : KeBackdoor) (e : KeState) :
    (KeState.backdoor dom b e).2.secParam = e.secParam ∧
      ((KeState.backdoor dom b e).2.key = e.key ∨
        ∃ k, b = .setKey k ∧ dom e.secParam k = true ∧
          (KeState.backdoor dom b e).2.key = some k) := by
  cases b with
  | status => exact ⟨rfl, .inl rfl⟩
  | deliver _ =>
    simp only [KeState.backdoor, KeState.setOut]
    split_ifs <;> exact ⟨rfl, .inl rfl⟩
  | setKey k =>
    simp only [KeState.backdoor]
    split_ifs with h
    · exact ⟨rfl, .inr ⟨k, rfl, ((Bool.and_eq_true _ _).mp h).2, rfl⟩⟩
    · exact ⟨rfl, .inl rfl⟩

@[local fun_prop]
private theorem computable_keState_input :
    ComputableInPolyTime
      (fun x : (Fin 2 × Unit) × KeState => KeState.input x.1.1 x.2)
      (encProd keParty.query encKeState) (encProd keParty.reply encKeState) := by
  unfold keParty WordPort.party
  realize_ppt [KeState.input, KeState.setReq, KeState.out]

private theorem keRouted_facts (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 Unit KeBackdoor) (e : KeState) :
    (keRouted dom C q e).2.secParam = e.secParam ∧
      ((keRouted dom C q e).2.key = e.key ∨
        ∃ k, q = .inr (.setKey k) ∧ dom e.secParam k = true ∧
          (keRouted dom C q e).2.key = some k) := by
  rcases q with ⟨i, _⟩ | b
  · by_cases hi : i ∈ C <;> simp [keRouted, routedPure, hi, (KeState.input_facts i e).1,
      (KeState.input_facts i e).2.1]
  · simpa [keRouted, routedPure] using KeState.backdoor_facts dom b e

end SmtPPT

/-! ### 3. Domain bounds from `PadScheme.Efficient` and `padHybridProtocol_isPPT` -/

section DomainAndRealPPT

private theorem padScheme_dom_length_poly {P : PadScheme} {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim) :
    ∃ B : ℕ → ℕ, ComputableInPolyTime B encUnary encUnary ∧
      ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ B κ := by
  obtain ⟨ℓ, hℓ⟩ := h.dom_length
  obtain ⟨c, d, hle⟩ := Cslib.polynomiallyBounded_iff_le.mp
    (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
  exact ⟨fun κ => c * (κ + 1) ^ d, by realize_ppt, fun κ w hw => (hℓ κ w hw).trans (hle κ)⟩

private theorem unmask_length_bound {P : PadScheme} {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim) :
    ∃ B : ℕ → ℕ, ComputableInPolyTime B encUnary encUnary ∧
      ∀ κ k c, P.keyDom κ k = true → P.ctDom κ c = true → (P.unmask κ k c).length ≤ B κ := by
  obtain ⟨Bℓ, hBℓ, hdomLen⟩ := padScheme_dom_length_poly h
  obtain ⟨cu, du, hu⟩ := h.unmask_poly.polyBounded_length.exists_le
  let B (κ : ℕ) := cu * (2 * κ + 4 * Bℓ κ + 10) ^ du
  refine ⟨B, by realize_ppt [B], fun κ k c hk hc => ?_⟩
  have hklen : k.length ≤ Bℓ κ := hdomLen κ k (.inl hk)
  have hclen : c.length ≤ Bℓ κ := hdomLen κ c (.inr hc)
  refine (hu (κ, k, c)).trans (Nat.mul_le_mul_left cu (Nat.pow_le_pow_left ?_ du))
  enc_len

/-- For any `P` with `P.Efficient sim`, valid plaintext messages in `P.msgDom κ` are bounded in
length by a unary polynomial-time computable function of `κ`. -/
theorem padScheme_msgDom_length_poly {P : PadScheme} {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim) :
    ∃ B : ℕ → ℕ, ComputableInPolyTime B encUnary encUnary ∧
      ∀ κ m, P.msgDom κ m = true → m.length ≤ B κ := by
  obtain ⟨B, hB, hu⟩ := unmask_length_bound h
  refine ⟨B, hB, fun κ m hm => ?_⟩
  obtain ⟨k, hk⟩ := (P.keyGen κ).eval.support_nonempty
  have hkdom : P.keyDom κ k = true := P.keyGen_dom κ k hk
  simpa only [P.unmask_mask κ k m hkdom hm] using
    hu κ k (P.mask κ k m) hkdom (P.mask_dom κ k m hkdom hm)

private abbrev PTime := @ComputableInPolyTime

private abbrev padCh := (WordInterface.protocol smtParty padHetNetPort).Channel

private abbrev encNetQ := encSum encUnit (encSum keNet.query authIdealNetPort.query)

private abbrev encNetR := encSum encUnit (encSum keNet.reply authIdealNetPort.reply)

private abbrev encPadRaw : (PadState × KeState) × (ℕ × AuthState) ↪ List Bool :=
  encProd (encProd encPadState encKeState) (encProd encUnary encAuthState)

private noncomputable def decPadRaw : Decoder encPadRaw :=
  Decoder.pair (padStateDecoder.pair keStateDecoder) (Decoder.unary.pair authStateDecoder)

private def padRealPackEquiv (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    PadState × AuthState × KeState ≃ (padHybridProtocol P κ C).State where
  toFun := padRealPack P κ C
  invFun s := (s.1, s.2 1, s.2 0)
  left_inv _ := rfl
  right_inv s := Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)

private theorem length_encPadRaw (x : (PadState × KeState) × (ℕ × AuthState)) :
    (encPadRaw x).length =
      4 * (encPadState x.1.1).length + 2 * (encKeState x.1.2).length +
        2 * x.2.1 + (encAuthState x.2.2).length + 4 := by
  enc_len

private def padRealReserve (Bℓ : ℕ → ℕ) (a : AuthState) : ℕ :=
  if a.slot.msg.isNone then 2 * Bℓ a.secParam + 2 else 0

private def padRealRawOf (Bℓ : ℕ → ℕ) (t : PadState × AuthState × KeState) :
    (PadState × KeState) × (ℕ × AuthState) :=
  ((t.1, t.2.2), (padRealReserve Bℓ t.2.1, t.2.1))

private def padRealInitRaw (Bℓ : ℕ → ℕ) (κ : ℕ) (k : Option (List Bool)) :
    (PadState × KeState) × (ℕ × AuthState) :=
  padRealRawOf Bℓ ({}, { secParam := κ }, { secParam := κ, external := k.isNone, key := k })

private noncomputable def padRealCodec (P : PadScheme) (Bℓ : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) : WordCodec ((padHybridProtocol P κ C).State) :=
  let dec := fun w =>
    let x := decPadRaw.decode w
    padRealPackEquiv P κ C (x.1.1, x.2.2, x.1.2)
  let hinv : ∀ s, dec (encPadRaw (padRealRawOf Bℓ ((padRealPackEquiv P κ C).symm s))) = s := by
    intro s
    dsimp only [dec, padRealRawOf]
    rw [decPadRaw.decode_enc]
    exact (padRealPackEquiv P κ C).apply_symm_apply s
  { enc := ⟨fun s => encPadRaw (padRealRawOf Bℓ ((padRealPackEquiv P κ C).symm s)),
      Function.LeftInverse.injective hinv⟩
    decode := dec
    decode_enc := hinv }

private noncomputable def padRealPartyStep (P : PadScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (q : Fin 2 × SmtInput) (s : PadState × AuthState × KeState) :
    Option (List Bool) × (PadState × AuthState × KeState) :=
  if q.1 ∈ C then (none, s)
  else if q.1 = 0 then (none, padRealSender P κ q.2 s)
  else padRealReceiver P κ s

private noncomputable def padRealNetStep (P : PadScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (q : PadHetNetQ) (s : PadState × AuthState × KeState) :
    PadHetNetR × (PadState × AuthState × KeState) :=
  (PadHetNetQ.equivSum q).elim
    (fun _ => (PadHetNetR.equivSum.symm (.inl ()), (s.1.clean P κ, s.2)))
    (Sum.elim
      (fun kq =>
        (PadHetNetR.equivSum.symm (.inr (.inl (keRouted P.keyDom C kq s.2.2).1)),
          (s.1, s.2.1, (keRouted P.keyDom C kq s.2.2).2)))
      (fun aq =>
        (PadHetNetR.equivSum.symm (.inr (.inr (authRouted P.ctDom C aq s.2.1).1)),
          (s.1, (authRouted P.ctDom C aq s.2.1).2, s.2.2))))

private noncomputable def padRealStep (P : PadScheme) (C : Finset (Fin 2)) (κ : ℕ) :
    (q : (Fin 2 × SmtInput) ⊕ PadHetNetQ) →
      PadState × AuthState × KeState →
        protocolSpec 2 SmtInput (List Bool) PadHetNetQ PadHetNetR q ×
          (PadState × AuthState × KeState)
  | .inl q, s => padRealPartyStep P C κ q s
  | .inr q, s => padRealNetStep P C κ q s

private def padRealGrowth (req : List Bool) : ℕ :=
  8 * ((smtParty.query (smtParty.queryDecoder.decode req)).length + 1) +
    4 * ((padHetNetPort.query (padHetNetPort.queryDecoder.decode req)).length + 1)

private theorem eq_of_mem_lowerWith_pure {ι α : Type} {E : ι → Type} {I : WordInterface E}
    {limit : ℕ} {m : ProbOracleComp E α} {a y : α} (hm : m = pure a)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith I limit m)) : y = a := by
  subst hm
  exact OracleComp.eq_of_mem_supportWith_pure hy

private theorem padHybridProtocol_handle_eq_padRealStep (P : PadScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × SmtInput) ⊕ PadHetNetQ)
    (s : PadState × AuthState × KeState) :
    ((padHybridProtocol P κ C).handle q).run (padRealPack P κ C s) =
      pure ((padRealStep P C κ q s).1, padRealPack P κ C (padRealStep P C κ q s).2) := by
  rcases s with ⟨p, a, e⟩
  rcases q with ⟨i, x⟩ | ⟨⟩ | ⟨j, b⟩
  · by_cases hi : i ∈ C
    · dsimp only [padHybridProtocol, composeHetFamily, pkgComposeHetFamily, pkgMultiHybridWrap,
        hetReplyPkg, Machine.comp, padProtocol, StateT.run, padRealStep, padRealPartyStep]
      simp only [hi, ↓reduceIte]
      rfl
    · rw [← corruptRouter_handle_inl_of_notMem C (padHybridProtocol P κ C) hi x]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · refine (padRealMachine_handle_sender P κ C hi x p a e).trans ?_
        simp only [padRealStep, padRealPartyStep, hi, ↓reduceIte]
        rfl
      · refine (padRealMachine_handle_receiver P κ C hi x p a e).trans ?_
        simp only [padRealStep, padRealPartyStep, hi, ↓reduceIte]
        rfl
  · rfl
  · have hst := (congrArg (fun m => StateT.run m (padRealPack P κ C (p, a, e)))
      (corruptRouter_handle_inr_inr C (padHybridProtocol P κ C) (.sub j b))).trans
      (StateT.run_map (Sum.inr : PadHetNetR → PadRealR)
        ((padHybridProtocol P κ C).handle (.inr (.sub j b))) (padRealPack P κ C (p, a, e)))
    have hmap := congrArg (fun m => (fun x : PadRealR × (padHybridProtocol P κ C).State =>
      ((Sum.elim (fun _ => .inl ()) id x.1 :
        protocolSpec 2 SmtInput (List Bool) PadHetNetQ PadHetNetR (.inr (.sub j b))), x.2)) <$> m)
      (hst.symm.trans (padRealMachine_handle_net P κ C j b p a e))
    simp only [Functor.map_map, Sum.elim_inr, id_eq] at hmap
    have hid : (fun a : protocolSpec 2 SmtInput (List Bool) PadHetNetQ PadHetNetR
        (.inr (.sub j b)) × (padHybridProtocol P κ C).State => (a.1, a.2)) = id :=
      funext fun ⟨_, _⟩ => rfl
    rw [hid, id_map] at hmap
    refine (hmap.trans (map_pure _ _)).trans ?_
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp [padRealStep, padRealNetStep, PadHetNetQ.equivSum, PadHetNetR.equivSum, padRealNet] <;>
      rfl

private theorem computable_padState_clean (P : PadScheme)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    PTime (fun x : ℕ × PadState => x.2.clean P x.1)
      (encProd encUnary encPadState) encPadState := by
  realize_ppt [PadState.clean, Option.filter]

private theorem computable_padRealPartyStep (P : PadScheme) {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : PPTParam 2 × (Fin 2 × SmtInput) × (PadState × AuthState × KeState) =>
        padRealPartyStep P x.1.corrupted x.1.secParam x.2.1 x.2.2)
      (encProd (encPPTParam 2)
        (encProd smtParty.query (encProd encPadState (encProd encAuthState encKeState))))
      (encProd smtParty.reply (encProd encPadState (encProd encAuthState encKeState))) := by
  let encS := encProd encPadState (encProd encAuthState encKeState)
  have _ := h.ctDom_poly
  have _ := h.mask_poly
  have _ := h.unmask_poly
  have _ := computable_smtIn_equiv
  have _ := computable_keState_input
  have _ := computable_authState_input h.ctDom_poly
  have _ : PTime AuthInput.send encBits authIn.query :=
    (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl
  have _ := computable_padState_clean P hmsg
  have _ : PTime (fun x : ℕ × SmtInput × PadState => (x.2.2.clean P x.1).record P x.1 x.2.1)
      (encProd encUnary (encProd smtIn.query encPadState)) encPadState :=
    (by realize_ppt : PTime (fun x : ℕ × SmtInput × PadState => (SmtInput.equivOption x.2.1).elim
      (x.2.2.clean P x.1) fun m => if (x.2.2.clean P x.1).pending.isNone && P.msgDom x.1 m then
        { x.2.2.clean P x.1 with pending := some m } else x.2.2.clean P x.1) _ _).of_enc_eq
      fun ⟨_, inp, _⟩ => by cases inp <;> rfl
  refine (by
    realize_ppt [padRealReceiver] : PTime
      (fun x : PPTParam 2 × (Fin 2 × SmtInput) × (PadState × AuthState × KeState) =>
        let p₁ := (x.2.2.1.clean P x.1.secParam).record P x.1.secParam x.2.1.2
        let k₀ := KeState.input 0 x.2.2.2.2
        let s₁ := if p₁.pending.isSome && !p₁.sent then
          k₀.1.elim (p₁, x.2.2.2.1, k₀.2) fun k => p₁.pending.elim (p₁, x.2.2.2.1, k₀.2) fun m =>
            ({ p₁ with sent := true },
              (AuthState.input P.ctDom 0 (.send (P.mask x.1.secParam k m)) x.2.2.2.1).2, k₀.2)
          else (p₁, x.2.2.2)
        if x.2.1.1 ∈ x.1.corrupted then (none, x.2.2)
        else if x.2.1.1 = 0 then (none, s₁) else padRealReceiver P x.1.secParam x.2.2)
      (encProd (encPPTParam 2) (encProd smtParty.query encS))
      (encProd smtParty.reply encS)).of_enc_eq fun ⟨p, ⟨i, inp⟩, pd, a, e⟩ => by
    refine congrArg (encProd smtParty.reply encS) ?_
    dsimp only [padRealPartyStep, padRealSender]
    split_ifs <;> try rfl
    cases (KeState.input 0 e).1 <;>
      cases ((pd.clean P p.secParam).record P p.secParam inp).pending <;> rfl

private theorem computable_padRealStep (P : PadScheme) (Bℓ : ℕ → ℕ)
    {sim : ℕ → ProbComp (List Bool)} (h : P.Efficient sim)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool)
    (hBℓ : ComputableInPolyTime Bℓ encUnary encUnary) :
    ComputableInPolyTime
      (fun x : PPTParam 2 ×
          ((WordInterface.protocol smtParty padHetNetPort).Channel × List Bool) × List Bool =>
        let raw := decPadRaw.decode x.2.2
        let q := (WordInterface.protocol smtParty padHetNetPort).decodeQuery x.2.1.1 x.2.1.2
        let res := padRealStep P x.1.corrupted x.1.secParam q (raw.1.1, raw.2.2, raw.1.2)
        ((WordInterface.protocol smtParty padHetNetPort).reply q res.1,
          encPadRaw (padRealRawOf Bℓ res.2)))
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.protocol smtParty padHetNetPort).Channel) encBits)
      (encProd encBits encBits) := by
  let encS := encProd encPadState (encProd encAuthState encKeState)
  have _ := decPadRaw.computableInPolyTime
  have _ := smtParty.queryDecoder.computableInPolyTime
  have _ := padHetNetPort.queryDecoder.computableInPolyTime
  have _ := h.ctDom_poly
  have _ := computable_keRouted h.keyDom_poly
  have _ := computable_authRouted h.ctDom_poly
  have _ := computable_padRealPartyStep P h hmsg
  have _ : PTime Sum.isLeft (encFinite padCh) encBool := .of_finite Sum.isLeft
  have _ : PTime PadHetNetQ.equivSum padHetNetPort.query encNetQ := .of_eq fun _ => rfl
  have _ : PTime PadHetNetR.equivSum.symm encNetR padHetNetPort.reply :=
    .of_enc_eq .id' fun _ => congrArg _ (PadHetNetR.equivSum.apply_symm_apply _)
  have _ := computable_padState_clean P hmsg
  have _ : PTime (fun x : PPTParam 2 × PadHetNetQ × (PadState × AuthState × KeState) =>
      padRealNetStep P x.1.corrupted x.1.secParam x.2.1 x.2.2)
      (encProd (encPPTParam 2) (encProd padHetNetPort.query encS))
      (encProd padHetNetPort.reply encS) := by
    unfold padRealNetStep
    realize_ppt
  let unpack (w : List Bool) : PadState × AuthState × KeState :=
    ((decPadRaw.decode w).1.1, (decPadRaw.decode w).2.2, (decPadRaw.decode w).1.2)
  have _ : PTime unpack encBits encS := by realize_ppt [unpack]
  have _ : PTime (fun s : PadState × AuthState × KeState => encPadRaw (padRealRawOf Bℓ s))
      encS encBits := by realize_ppt [padRealRawOf, padRealReserve]
  refine (by
    unfold encHandlerCall
    realize_ppt : PTime (fun x : PPTParam 2 × (padCh × List Bool) × List Bool =>
      if x.2.1.1.isLeft then
        let r := padRealPartyStep P x.1.corrupted x.1.secParam
          (smtParty.queryDecoder.decode x.2.1.2) (unpack x.2.2)
        (smtParty.reply r.1, encPadRaw (padRealRawOf Bℓ r.2))
      else
        let r := padRealNetStep P x.1.corrupted x.1.secParam
          (padHetNetPort.queryDecoder.decode x.2.1.2) (unpack x.2.2)
        (padHetNetPort.reply r.1, encPadRaw (padRealRawOf Bℓ r.2)))
      (encHandlerCall (encPPTParam 2) (encFinite padCh) encBits)
      (encProd encBits encBits)).of_enc_eq fun ⟨_, ⟨ch, _⟩, _⟩ => by cases ch <;> rfl

private theorem length_encPadState_clean (P : PadScheme) (κ : ℕ) (pd : PadState) :
    (encPadState (pd.clean P κ)).length ≤ (encPadState pd).length := by
  simp only [length_encPadState, PadState.clean]
  cases pd.pending with
  | none => rfl
  | some w =>
    simp only [Option.filter]
    split_ifs <;> enc_len

private theorem padRealReserve_mono (P : PadScheme) (Bℓ : ℕ → ℕ)
    (hdomLen : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ Bℓ κ)
    {a a' : AuthState} (hsec : a'.secParam = a.secParam)
    (hkeep : ∀ c, a.slot.msg = some c → a'.slot.msg = some c)
    (hnew : ∀ c, a'.slot.msg = some c → a.slot.msg = some c ∨ P.ctDom a.secParam c = true) :
    2 * padRealReserve Bℓ a' + (encAuthState a').length ≤
      2 * padRealReserve Bℓ a + (encAuthState a).length := by
  simp only [padRealReserve, length_encAuthState, hsec]
  cases hm : a.slot.msg with
  | some c => simp [hkeep c hm]
  | none =>
    cases hm' : a'.slot.msg with
    | none => simp
    | some c =>
      have hlen := hdomLen a.secParam c (.inr ((hnew c hm').resolve_left (by simp [hm])))
      enc_len [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]

private theorem padHybridProtocol_preserve (P : PadScheme) (Bℓ : ℕ → ℕ)
    (hdomLen : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ Bℓ κ) (p : PPTParam 2)
    (req : (WordInterface.protocol smtParty padHetNetPort).Channel × List Bool)
    (s : PadState × AuthState × KeState) :
    let q := (WordInterface.protocol smtParty padHetNetPort).decodeQuery req.1 req.2
    let s' := (padRealStep P p.corrupted p.secParam q s).2
    (encPadRaw (padRealRawOf Bℓ s')).length ≤
      (encPadRaw (padRealRawOf Bℓ s)).length + padRealGrowth req.2 := by
  dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
  rcases s with ⟨pd, a, e⟩
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩
  · dsimp only [WordInterface.decodeQuery]
    rcases hq : smtParty.queryDecoder.decode req with ⟨i, inp⟩
    by_cases hi : i ∈ p.corrupted
    · simp [padRealStep, padRealPartyStep, hi, padRealRawOf]
    · have hclean := length_encPadState_clean P p.secParam pd
      have hkl (j : Fin 2) : (encKeState (KeState.input j e).2).length = (encKeState e).length := by
        simp only [length_encKeState, (KeState.input_facts j e).1, (KeState.input_facts j e).2.1]
      have hrec : (encPadState ((pd.clean P p.secParam).record P p.secParam inp)).length ≤
          (encPadState pd).length + 2 * (smtParty.query (i, inp)).length := by
        cases inp with
        | recv => exact hclean.trans (Nat.le_add_right _ _)
        | send m =>
          have : m.length + 1 ≤ (smtParty.query (i, .send m)).length := by
            change _ ≤ (encProd (encFinEnum (Fin 2)) (encSilentOption encBits) (i, some m)).length
            enc_len
          simp only [PadState.record]
          split_ifs <;> enc_len [length_encPadState] at hclean ⊢
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [padRealStep, padRealPartyStep, padRealSender, hi, ↓reduceIte, hq, padRealGrowth]
        split_ifs
        · rw [length_encPadState] at hrec
          rcases hk : (KeState.input 0 e).1 with _ | k <;> rcases hp : ((pd.clean
              P p.secParam).record P p.secParam inp).pending with _ | m <;> simp only [padRealRawOf,
              length_encPadRaw, length_encPadState, hp, hkl 0] at hrec ⊢ <;> try omega
          have hA := AuthState.input_facts P.ctDom 0 (.send (P.mask p.secParam k m)) a
          have := padRealReserve_mono P Bℓ hdomLen hA.1 hA.2.1 fun c hc =>
            (hA.2.2.2 c hc).imp_right fun ⟨_, _, hd⟩ => hd
          omega
        · simp only [padRealRawOf, length_encPadRaw]
          omega
      · simp only [padRealStep, padRealPartyStep, hi, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
          padRealReceiver, padRealRawOf, length_encPadRaw, padRealGrowth, hkl 1]
        omega
  · dsimp only [WordInterface.decodeQuery, Sum.elim]
    rcases hq : padHetNetPort.queryDecoder.decode req with ⟨⟩ | ⟨j, q⟩
    · have := length_encPadState_clean P p.secParam pd
      simp only [padRealStep, padRealNetStep, PadHetNetQ.equivSum, PadHetNetR.equivSum,
        Equiv.coe_fn_mk, Equiv.symm, Sum.elim_inl, padRealRawOf, length_encPadRaw, padRealGrowth]
      omega
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [padRealStep, padRealNetStep, PadHetNetQ.equivSum, PadHetNetR.equivSum,
          Equiv.coe_fn_mk, Equiv.symm, Sum.elim_inr, Sum.elim_inl, padRealRawOf, length_encPadRaw,
          padRealGrowth]
      · obtain ⟨hsec, hkey⟩ := keRouted_facts P.keyDom p.corrupted q e
        rcases hkey with hkey | ⟨k, rfl, _, hkey⟩
        · rw [length_encKeState, length_encKeState, hsec, hkey]
          omega
        · rw [hq]
          have hk : k.length + 1 ≤ (padHetNetPort.query (.sub 0 (.inr (.setKey k)))).length := by
            change _ ≤ (encSum encUnit (encSum (encSum keParty.query (encOption (encSum encBool
              encBits))) authIdealNetPort.query) (.inr (.inl (.inr (some (.inr k)))))).length
            enc_len
          enc_len [length_encKeState, hsec, hkey]
      · obtain ⟨hsec, hkeep, _, hnew⟩ := authRouted_facts P.ctDom p.corrupted q a
        have := padRealReserve_mono P Bℓ hdomLen hsec hkeep hnew
        omega

/-- `padHybridProtocol P` is uniform strict PPT on `(smtParty, padHetNetPort)` whenever
`P.Efficient sim`, `P.msgDom` is polytime decidable, and `P.keyGen` is uniform strict PPT. The
certificate is built on the composed state: `composeHetFamily_isPPT_of_steady` needs a request-cost
bound for `padProtocol P` under every reply of `fke` (its hypothesis `sends`), and the sender passes
the reply `k` to `P.mask κ k m` without checking `P.keyDom κ k`. -/
theorem padHybridProtocol_isPPT (P : PadScheme) {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool)
    (hkey : IsPPTOn encUnary encBits P.keyGen) :
    (padHybridProtocol P).IsPPT smtParty padHetNetPort := by
  obtain ⟨Bℓ, hBℓ, hdomLen⟩ := padScheme_dom_length_poly h
  let iE := WordInterface.protocol smtParty padHetNetPort
  have hrun (p : PPTParam 2) (req : iE.Channel × List Bool) (w : List Bool) :
      wordHandle (padHybridProtocol P) WordInterface.empty iE (padRealCodec P Bℓ) p req w =
        pure (let raw := decPadRaw.decode w
          let q := iE.decodeQuery req.1 req.2
          let res := padRealStep P p.corrupted p.secParam q (raw.1.1, raw.2.2, raw.1.2)
          (iE.reply q res.1, encPadRaw (padRealRawOf Bℓ res.2))) := by
    let q := iE.decodeQuery req.1 req.2
    let raw := decPadRaw.decode w
    let out (y : protocolSpec 2 SmtInput (List Bool) PadHetNetQ PadHetNetR q ×
        (padHybridProtocol P p.secParam p.corrupted).State) :=
      (iE.reply q y.1, (padRealCodec P Bℓ p.secParam p.corrupted).enc y.2)
    exact congrArg (fun m => out <$> ProbOracleComp.lowerWith WordInterface.empty p.replyBound m)
      (padHybridProtocol_handle_eq_padRealStep P p.secParam p.corrupted q
        (raw.1.1, raw.2.2, raw.1.2))
  refine ⟨{
    codec := padRealCodec P Bℓ
    init := (IsPPTOn.ite (by realize_ppt) ((hkey.preprocess (by realize_ppt)).map_with
        (by realize_ppt [padRealInitRaw, padRealRawOf, padRealReserve]))
      (by realize_ppt [padRealInitRaw, padRealRawOf, padRealReserve]) : IsPPTOn _ _ fun p =>
      if p.corrupted = ∅ then (fun k => encPadRaw (padRealInitRaw Bℓ p.secParam (some k))) <$>
        P.keyGen p.secParam else pure (encPadRaw (padRealInitRaw Bℓ p.secParam none))).congr
      fun p => by
      refine Eq.trans ?_ ((ProbComp.eval_map _ _).trans
        (congrArg (PMF.map _) (padRealMachine_init (P := P)))).symm
      by_cases hC : p.corrupted = ∅ <;>
        simp only [hC, fke, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_pure]
      · refine Eq.trans ?_
          ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).symm
        rfl
      · refine Eq.trans ?_ ((congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)).symm
        rfl
    handle := ((computable_padRealStep P Bℓ h hmsg hBℓ).isOraclePPTOn (Operation := Empty)).congr
      fun x _ _ _ =>
        congrArg (fun prog => ProbOracleComp.runWith _ prog _) (hrun x.1 x.2.1 x.2.2).symm
    normalize := (by
      have _ := decPadRaw.computableInPolyTime
      realize_ppt [padRealRawOf, padRealReserve] : PTime (fun x : PPTParam 2 × List Bool =>
        encPadRaw (padRealRawOf Bℓ ((decPadRaw.decode x.2).1.1, (decPadRaw.decode x.2).2.2,
          (decPadRaw.decode x.2).1.2))) (encProd (encPPTParam 2) encBits) encBits).of_enc_eq
      fun _ => rfl
    growth := fun _ => padRealGrowth
    growth_poly := (((PolyBounded.const 8).mul (smtParty.queryDecoder.computableInPolyTime
      |>.polyBounded_length.add (.const 1))).add ((PolyBounded.const 4).mul
      (padHetNetPort.queryDecoder.computableInPolyTime.polyBounded_length.add (.const 1)))).comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length
    preserve := fun p req s res hres => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure (hrun p req _ ▸ hres)
      have hdec : decPadRaw.decode ((padRealCodec P Bℓ p.secParam p.corrupted).enc s) =
        padRealRawOf Bℓ (s.1, s.2 1, s.2 0) := decPadRaw.decode_enc _
      dsimp only
      rw [hdec]
      exact padHybridProtocol_preserve P Bℓ hdomLen p req (s.1, s.2 1, s.2 0) }⟩

end DomainAndRealPPT

/-! ### 4. Protocol and execution reply caps (`ProtocolCap` and `ExecCap`) -/

section Caps

private theorem smt_init_inv (dom : ℕ → List Bool → Bool) (κ B : ℕ) (C : Finset (Fin 2))
    (s0 : ((fsmt dom).toProtocol κ C).State)
    (hs0 : s0 ∈ ((fsmt dom).toProtocol κ C).init.eval.support) :
    s0.secParam = κ ∧ ∀ m, s0.msg = some m → m.length ≤ B := by
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs0
  exact ⟨rfl, fun _ hm => by contradiction⟩

private theorem smtParty_reply_len {B : ℕ} (o : Option (List Bool))
    (ho : ∀ m, o = some m → m.length ≤ B) :
    (smtParty.reply o).length ≤ B + 1 := by
  cases o with
  | none => simp [smtParty, WordPort.party]
  | some m =>
    have := ho m rfl
    enc_len [smtParty, WordPort.party, smtIn]

private theorem smtBack_reply_len (st : SmtStatus) : (smtBack.reply st).length ≤ 10 := by
  rcases st with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [smtBack, WordPort.ofEquiv, WordPort.ofDecoder]

private theorem smtInv_preserve_input (dom : ℕ → List Bool → Bool) (κ B : ℕ) (s : SmtState)
    (hs : s.secParam = κ ∧ ∀ m, s.msg = some m → m.length ≤ B) (i : Fin 2) (x : SmtInput)
    (hreq : ∀ m, i = 0 → x = .send m → dom κ m = true → m.length ≤ B) :
    (SmtState.input dom i x s).2.secParam = κ ∧
      (∀ m, (SmtState.input dom i x s).2.msg = some m → m.length ≤ B) ∧
      (smtParty.reply (SmtState.input dom i x s).1).length ≤ B + 1 := by
  obtain ⟨hsec, _, hnew, hout⟩ := SmtState.input_facts dom i x s
  refine ⟨hsec.trans hs.1, fun m hm => ?_, smtParty_reply_len _ fun m hm => hs.2 m (hout m hm)⟩
  rcases hnew m hm with hsold | ⟨rfl, rfl, hd⟩
  · exact hs.2 m hsold
  · exact hreq m rfl rfl (by simpa [hs.1] using hd)

private theorem smtInv_preserve (dom : ℕ → List Bool → Bool) (κ B : ℕ)
    (C : Finset (Fin 2)) (s : SmtState)
    (hs : s.secParam = κ ∧ ∀ m, s.msg = some m → m.length ≤ B)
    (q : (Fin 2 × SmtInput) ⊕ RoutedNetQ 2 SmtInput SmtBackdoor)
    (y : protocolSpec 2 SmtInput (List Bool) (RoutedNetQ 2 SmtInput SmtBackdoor)
      (RoutedNetR (List Bool) SmtStatus) q × SmtState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (((corruptRouter C ((fsmt dom).toProtocol κ C)).handle q).run s)))
    (hreq : ∀ m, q = .inl (0, .send m) ∨ q = .inr (.inl (0, .send m)) → dom κ m = true →
      m.length ≤ B) :
    y.2.secParam = κ ∧ (∀ m, y.2.msg = some m → m.length ≤ B) ∧
      ((WordInterface.exec smtParty smtNet).reply q y.1).length ≤ B + 12 := by
  rcases y with ⟨y1, y2⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | b)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      refine ⟨hs.1, hs.2, ?_⟩
      change (smtParty.reply none).length ≤ B + 12
      simp [smtParty, WordPort.party]
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      obtain ⟨h1, h2, h3⟩ := smtInv_preserve_input dom κ B s hs i x fun m hi0 hm => by
        subst hi0
        subst hm
        exact hreq m (.inl rfl)
      refine ⟨h1, h2, ?_⟩
      change (smtParty.reply (SmtState.input dom i x s).1).length ≤ B + 12
      omega
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      obtain ⟨h1, h2, h3⟩ := smtInv_preserve_input dom κ B s hs i x fun m hi0 hm => by
        subst hi0
        subst hm
        exact hreq m (.inr rfl)
      refine ⟨h1, h2, ?_⟩
      change (encSum smtParty.reply smtBack.reply
        (.inl (SmtState.input dom i x s).1)).length ≤ B + 12
      enc_len
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      exact ⟨hs.1, hs.2, by
        simp [WordInterface.exec, WordInterface.sum, WordInterface.net, smtNet, smtParty,
          WordPort.party, WordPort.sum]⟩
  · rw [corruptRouter_handle_inr_inr] at hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
    obtain ⟨hsec, hmsg⟩ := SmtState.backdoor_facts b s
    have hb := smtBack_reply_len (SmtState.backdoor b s).1
    refine ⟨hsec.trans hs.1, fun m hm => hs.2 m (hmsg ▸ hm), ?_⟩
    change (encSum smtParty.reply smtBack.reply (.inr (SmtState.backdoor b s).1)).length ≤ B + 12
    enc_len

/-- Under `P.Efficient sim`, `(fsmt P.msgDom).toProtocol` satisfies `Computational.ProtocolCap`
unconditionally for every simulator `S`, corruption set `C`, and environment `Z`. -/
theorem protocolCap_fsmt_of_efficient (P : PadScheme) {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim) {Q R : Type}
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) Q R) :
    Computational.ProtocolCap smtParty smtBack (fsmt P.msgDom).toProtocol S C Z := by
  obtain ⟨B, hB, hdom⟩ := padScheme_msgDom_length_poly h
  let iE := WordInterface.exec smtParty smtNet
  refine ⟨fun e => B e.secParam + 12, by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  refine RepliesFitOn.of_inv (corruptRouter C ((fsmt P.msgDom).toProtocol e.secParam C))
    WordInterface.empty iE e.replyBound (B e.secParam + 12)
    (fun s => s.secParam = e.secParam ∧ ∀ m, s.msg = some m → m.length ≤ B e.secParam)
    (fun q s x hs hx => ?_) oracle (absorbAdversary C S Z e.secParam e.aux) s0
    (smt_init_inv P.msgDom e.secParam (B e.secParam) C s0 hs0) sO
  rw [ProbOracleComp.lowerWith_empty_eq_zero e.replyBound] at hx
  obtain ⟨h1, h2, h3⟩ := smtInv_preserve P.msgDom e.secParam (B e.secParam) C s hs q x hx
    (fun m _ hm => hdom e.secParam m hm)
  exact ⟨h3, h1, h2⟩

private theorem padRealInv_ke (P : PadScheme) (Bℓ : ℕ → ℕ)
    (hdomLen : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ Bℓ κ)
    (κ : ℕ) (C : Finset (Fin 2)) (e : KeState) (heSec : e.secParam = κ)
    (heDom : ∀ k, e.key = some k → P.keyDom κ k = true) (qj : RoutedNetQ 2 Unit KeBackdoor) :
    (keRouted P.keyDom C qj e).2.secParam = κ ∧
      (∀ k, (keRouted P.keyDom C qj e).2.key = some k → P.keyDom κ k = true) ∧
      (keNet.reply (keRouted P.keyDom C qj e).1).length ≤ Bℓ κ + 5 := by
  obtain ⟨hsec, hkey⟩ := keRouted_facts P.keyDom C qj e
  refine ⟨hsec.trans heSec, fun k hk => hkey.elim (fun h => heDom k (h ▸ hk)) fun ⟨_, _, hd, h⟩ =>
    Option.some.inj (h.symm.trans hk) ▸ heSec ▸ hd, ?_⟩
  rcases qj with ⟨i, _⟩ | b
  · by_cases hi : i ∈ C <;> simp only [keRouted, routedPure_inl, hi, ↓reduceIte,
      length_keNet_reply_inl]
    · rcases hres : (KeState.input i e).1 with _ | k
      · enc_len
      · have hlen := hdomLen κ k (.inl (heDom k ((KeState.input_facts i e).2.2 k hres)))
        enc_len
    · enc_len
  · simp only [keRouted, routedPure_inr, length_keNet_reply_inr]
    omega

private theorem padRealInv_auth (P : PadScheme) (Bℓ : ℕ → ℕ)
    (hdomLen : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ Bℓ κ)
    (κ : ℕ) (C : Finset (Fin 2)) (a : AuthState) (haSec : a.secParam = κ)
    (haDom : ∀ c, a.slot.msg = some c → P.ctDom κ c = true) (qj : PadNetQ) :
    (authRouted P.ctDom C qj a).2.secParam = κ ∧
      (∀ c, (authRouted P.ctDom C qj a).2.slot.msg = some c → P.ctDom κ c = true) ∧
      (authIdealNetPort.reply (authRouted P.ctDom C qj a).1).length ≤ Bℓ κ + 5 := by
  obtain ⟨hsec, _, _, hnew⟩ := authRouted_facts P.ctDom C qj a
  have hlen := length_authIdealNetPort_reply_authRouted_le P.ctDom C qj a
    fun pk hpk => hdomLen κ pk (.inr (haDom pk hpk))
  exact ⟨hsec.trans haSec,
    fun c hc => (hnew c hc).elim (haDom c) fun hd => by simpa [haSec] using hd,
    hlen.trans (by omega)⟩

private theorem padRealInv_step_party (P : PadScheme) (Bℓ Bu : ℕ → ℕ)
    (hunmask : ∀ κ k c, P.keyDom κ k = true → P.ctDom κ c = true → (P.unmask κ k c).length ≤ Bu κ)
    (κ : ℕ) (C : Finset (Fin 2)) (p : PadState) (a : AuthState) (e : KeState)
    (haSec : a.secParam = κ) (heSec : e.secParam = κ)
    (haDom : ∀ c, a.slot.msg = some c → P.ctDom κ c = true)
    (heDom : ∀ k, e.key = some k → P.keyDom κ k = true)
    (i : Fin 2) (inp : SmtInput)
    (y : protocolSpec 2 SmtInput (List Bool) PadRealQ PadRealR (.inl (i, inp)) ×
      (PadState × PadSubState P κ C))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (((corruptRouter C (padHybridProtocol P κ C)).handle (.inl (i, inp))).run
        (padRealPack P κ C (p, a, e))))) :
    (smtParty.reply y.1).length ≤ max (Bu κ) (Bℓ κ) + 12 ∧
      (y.2.2 1).secParam = κ ∧ (y.2.2 0).secParam = κ ∧
      (∀ c, (y.2.2 1).slot.msg = some c → P.ctDom κ c = true) ∧
      (∀ k, (y.2.2 0).key = some k → P.keyDom κ k = true) := by
  by_cases hi : i ∈ C
  · obtain rfl := eq_of_mem_lowerWith_pure (padRealMachine_handle_inl_of_mem P κ C hi inp _) hy
    exact ⟨by simp [smtParty, WordPort.party], haSec, heSec, haDom, heDom⟩
  · obtain rfl := eq_of_mem_lowerWith_pure
      ((congrArg (fun m => StateT.run m (padRealPack P κ C (p, a, e)))
        (corruptRouter_handle_inl_of_notMem C (padHybridProtocol P κ C) hi inp)).trans
        (padHybridProtocol_handle_eq_padRealStep P κ C (.inl (i, inp)) (p, a, e))) hy
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [padRealStep, padRealPartyStep, hi, ↓reduceIte, padRealPack, padRealSender]
      split_ifs <;> try exact ⟨by simp [smtParty, WordPort.party], haSec, heSec, haDom, heDom⟩
      cases (KeState.input 0 e).1 <;> cases ((p.clean P κ).record P κ inp).pending <;>
        try exact ⟨by simp [smtParty, WordPort.party], haSec, heSec, haDom, heDom⟩
      rcases AuthState.input_facts P.ctDom 0 (.send (P.mask κ _ _)) a with ⟨hp', _, _, hnew⟩
      exact ⟨by simp [smtParty, WordPort.party], hp'.trans haSec, heSec,
        fun c hc => (hnew c hc).elim (haDom c) fun ⟨_, _, hv⟩ => by simpa [haSec] using hv, heDom⟩
    · simp only [padRealStep, padRealPartyStep, hi, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        padRealPack, padRealReceiver]
      refine ⟨(smtParty_reply_len (B := max (Bu κ) (Bℓ κ)) _ fun w hw => ?_).trans (by omega),
        haSec, heSec, haDom, heDom⟩
      obtain ⟨k, hk, hc'⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
      simp only [AuthState.input, AuthSlot.read, ↓reduceIte] at hc
      split_ifs at hc
      exact (hunmask κ k c (heDom k ((KeState.input_facts 1 e).2.2 k hk))
        (haDom c hc)).trans (le_max_left _ _)

private theorem padRealInv_step (P : PadScheme) (Bℓ Bu : ℕ → ℕ)
    (hdomLen : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ Bℓ κ)
    (hunmask : ∀ κ k c, P.keyDom κ k = true → P.ctDom κ c = true → (P.unmask κ k c).length ≤ Bu κ)
    (κ : ℕ) (C : Finset (Fin 2)) (s : PadState × PadSubState P κ C)
    (hs : (s.2 1).secParam = κ ∧ (s.2 0).secParam = κ ∧
      (∀ c, (s.2 1).slot.msg = some c → P.ctDom κ c = true) ∧
      (∀ k, (s.2 0).key = some k → P.keyDom κ k = true))
    (q : (Fin 2 × SmtInput) ⊕ PadRealQ)
    (y : protocolSpec 2 SmtInput (List Bool) PadRealQ PadRealR q × (PadState × PadSubState P κ C))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (((corruptRouter C (padHybridProtocol P κ C)).handle q).run s))) :
    ((WordInterface.exec smtParty padRealPort).reply q y.1).length ≤ max (Bu κ) (Bℓ κ) + 12 ∧
      (y.2.2 1).secParam = κ ∧ (y.2.2 0).secParam = κ ∧
      (∀ c, (y.2.2 1).slot.msg = some c → P.ctDom κ c = true) ∧
      (∀ k, (y.2.2 0).key = some k → P.keyDom κ k = true) := by
  rcases hs with ⟨haSec, heSec, haDom, heDom⟩
  rw [← (padRealPackEquiv P κ C).apply_symm_apply s] at hy
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | qN)
  · exact padRealInv_step_party P Bℓ Bu hunmask κ C s.1 (s.2 1) (s.2 0)
      haSec heSec haDom heDom i inp y hy
  · obtain rfl := eq_of_mem_lowerWith_pure (padRealMachine_handle_inr_inl P κ C i inp _ _) hy
    exact ⟨(length_padRealPort_reply_inl none).trans_le (by simp), haSec, heSec, haDom, heDom⟩
  · have hst := StateT.run_map (Sum.inr : PadHetNetR → PadRealR)
      ((padHybridProtocol P κ C).handle (.inr qN)) (padRealPack P κ C (s.1, s.2 1, s.2 0))
    obtain rfl := eq_of_mem_lowerWith_pure
      ((congrArg (fun m => StateT.run m (padRealPack P κ C (s.1, s.2 1, s.2 0)))
        (corruptRouter_handle_inr_inr C (padHybridProtocol P κ C) qN)).trans
        (hst.trans ((congrArg (Functor.map _) (padHybridProtocol_handle_eq_padRealStep P κ C
          (.inr qN) (s.1, s.2 1, s.2 0))).trans (map_pure _ _)))) hy
    rcases qN with ⟨⟩ | ⟨j, qj⟩
    · exact ⟨length_padRealPort_reply_outer.trans_le (by omega), haSec, heSec, haDom, heDom⟩
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [padRealStep, padRealNetStep, PadHetNetQ.equivSum, PadHetNetR.equivSum,
          Equiv.coe_fn_mk, Equiv.symm, Sum.elim_inr, Sum.elim_inl, WordInterface.exec,
          WordInterface.sum, WordInterface.net]
      · obtain ⟨h1, h2, hlen⟩ := padRealInv_ke P Bℓ hdomLen κ C (s.2 0) heSec heDom qj
        have hsub := length_padRealPort_reply_sub_zero (keRouted P.keyDom C qj (s.2 0)).1
        exact ⟨by omega, haSec, h1, haDom, h2⟩
      · obtain ⟨h1, h2, hlen⟩ := padRealInv_auth P Bℓ hdomLen κ C (s.2 1) haSec haDom qj
        have hsub := length_padRealPort_reply_sub_one (authRouted P.ctDom C qj (s.2 1)).1
        exact ⟨by omega, h1, heSec, h2, heDom⟩

/-- Under `P.Efficient sim`, `padHybridProtocol P` satisfies `Computational.ProtocolCap`
unconditionally for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem protocolCap_padHybridProtocol_of_efficient (P : PadScheme) {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) :
    Computational.ProtocolCap smtParty padHetNetPort (padHybridProtocol P) A C Z := by
  obtain ⟨Bℓ, hBℓ, hdomLen⟩ := padScheme_dom_length_poly h
  obtain ⟨Bu, hBu, hunmask⟩ := unmask_length_bound h
  let inv (κ : ℕ) (s : PadState × PadSubState P κ C) : Prop :=
    (s.2 1).secParam = κ ∧ (s.2 0).secParam = κ ∧
      (∀ c, (s.2 1).slot.msg = some c → P.ctDom κ c = true) ∧
      (∀ k, (s.2 0).key = some k → P.keyDom κ k = true)
  refine ⟨fun e => max (Bu e.secParam) (Bℓ e.secParam) + 12, by realize_ppt,
    fun e _ oracle sO s0 hs0 =>
      RepliesFitOn.of_inv (corruptRouter C (padHybridProtocol P e.secParam C))
        WordInterface.empty (WordInterface.exec smtParty padRealPort) e.replyBound
        (max (Bu e.secParam) (Bℓ e.secParam) + 12) (inv e.secParam)
        (fun q s x hs hx => padRealInv_step P Bℓ Bu hdomLen hunmask e.secParam C s hs q x
          ((ProbOracleComp.lowerWith_empty_eq_zero e.replyBound _) ▸ hx))
        oracle (absorbAdversary C A Z e.secParam e.aux) s0 ?_ sO⟩
  change s0 ∈ (padRealMachine P e.secParam C).init.eval.support at hs0
  rw [padRealMachine_init] at hs0
  obtain ⟨k0, hk0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs0
  simp only [fke] at hk0
  split_ifs at hk0
  · rw [ProbComp.eval_map] at hk0
    obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk0
    exact ⟨rfl, rfl, (fun _ => nofun), fun _ hc => (Option.some.inj hc) ▸ P.keyGen_dom _ _ hk⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hk0
    exact ⟨rfl, rfl, (fun _ => nofun), (fun _ => nofun)⟩

/-- For any `P.Efficient sim`, every strict-PPT adversary `A` and environment `Z` with
polynomial `WordInterface.requestCost` carry full `Computational.ExecCap` against
`padHybridProtocol P` (with no `AdversaryRequestCostBounded` assumption on `A`). -/
theorem execCap_padHybridProtocol_of_cost (P : PadScheme) {sim : ℕ → ProbComp (List Bool)}
    (h : P.Efficient sim) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R}
    (hA : A.IsPPT padRealPort control) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec smtParty control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap smtParty padHetNetPort control (padHybridProtocol P) A C Z :=
  ⟨(hA.liftAdversary (party := smtParty)).replyCapOn_of_cost C Z hcost,
    protocolCap_padHybridProtocol_of_efficient P h A C Z⟩

end Caps

/-! ### 5. Execution-capped witnesses, `EmulatesOn`, and `BoundedEmulation` -/

section Emulation

/-- Execution-capped dummy witness: `padSimClean P` simulates `dummyAdversary` with full
`Computational.ExecCap` against `(fsmt P.msgDom).toProtocol` for every static corruption set and
every strict-PPT tester, with no cap assumed on the source side (#10521).
`Computational.Witness.mono` restricts it to the capped source `padExecCutSource P padRealPort`. -/
theorem pad_execCut_dummy_witness (P : PadScheme) (h : P.Efficient P.ctGen) :
    Computational.Witness smtParty padRealPort
      (padSource PadRealQ PadRealR) (padExecCutTarget P padRealPort)
      (padHybridProtocol P) (fsmt P.msgDom).toProtocol
      (dummyAdversary 2 PadRealQ PadRealR) (padSimClean P) where
  eligible := ⟨⟨padSimCleanCertificate P h⟩, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1,
      Computational.ReplyCap.of_global Z C
        ((padSimCleanWith_isReplyBounded P h).liftRight (iL := WordInterface.net smtParty)),
      protocolCap_fsmt_of_efficient P h (padSimClean P) C Z⟩
  close C Z _ :=
    Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_pad_eq P C Z κ z).trans (eval_exec_padSimCleanWith_eq P P.ctGen C Z κ z).symm

/-- Execution-capped witness for any strict-PPT adversary `A`: `compSim (padSimClean P) A` preserves
`AdversaryCap` via `padSimCleanWith_isReplyBounded` (`Computational.adversaryCap_compSim`) and
satisfies `ProtocolCap` unconditionally (`protocolCap_fsmt_of_efficient`), requiring no
`SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded` premise (#10521). -/
theorem pad_execCut_witness (P : PadScheme) (h : P.Efficient P.ctGen) {Q R : Type}
    (control : WordPort Q R)
    {A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R}
    (hA : (padExecCutSource P control).Eligible control A) :
    Computational.Witness smtParty control
      (padExecCutSource P control) (padExecCutTarget P control)
      (padHybridProtocol P) (fsmt P.msgDom).toProtocol A (compSim (padSimClean P) A) where
  eligible := by
    obtain ⟨certA⟩ := hA.1
    obtain ⟨B, hB, hbound⟩ := padSimCleanWith_boundedState P h
    exact ⟨certA.isPPT_comp_of_replyBounded_boundedState (padSimCleanCertificate P h)
      (padSimCleanWith_isReplyBounded P h) B hB hbound, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1,
      Computational.adversaryCap_compSim (padSimCleanWith_isReplyBounded P h) hZ.2.1,
      protocolCap_fsmt_of_efficient P h (compSim (padSimClean P) A) C Z⟩
  close C Z _ := Computational.Close.of_eval_eq (eval_exec_padProtocol_eq_padSimClean P A C Z)

/-- Uniform strict-PPT computational UC emulation of `(fsmt P.msgDom).toProtocol` by
`padHybridProtocol P` into `padExecCutTarget` (#10521). -/
theorem pad_emulatesOn_execCut (P : PadScheme) (h : P.Efficient P.ctGen) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn smtParty control
      (padExecCutSource P control) (padExecCutTarget P control)
      (padHybridProtocol P) (fsmt P.msgDom).toProtocol :=
  fun _ hA => ⟨_, pad_execCut_witness P h control hA⟩

/-- Execution-capped `Computational.BoundedEmulation` for `padHybridProtocol P` realizing
`(fsmt P.msgDom).toProtocol` in the `(fke, fauth)`-hybrid model (#10521). -/
theorem padHybridProtocol_boundedEmulation (P : PadScheme) (h : P.Efficient P.ctGen)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool)
    (hkey : IsPPTOn encUnary encBits P.keyGen)
    {Q R : Type} (control : WordPort Q R) :
    Computational.BoundedEmulation smtParty control padHetNetPort smtBack
      (padHybridProtocol P) (fsmt P.msgDom).toProtocol where
  routing := WordPort.computable_partyIndex smtIn
  real := padHybridProtocol_isPPT P h hmsg hkey
  ideal := (fsmt_isPPT hmsg).toProtocol
  emulates := pad_emulatesOn_execCut P h control

/-- Concrete `Computational.BoundedEmulation` instantiation for the XOR one-time-pad secure
channel. -/
theorem xorPad_boundedEmulation {Q R : Type} (control : WordPort Q R) :
    Computational.BoundedEmulation smtParty control padHetNetPort smtBack
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol :=
  padHybridProtocol_boundedEmulation .xor xorPad_efficient
    (by realize_ppt [PadScheme.xor]) isPPTOn_sampleList control

end Emulation

/-! ### 6. Uniform strict-PPT output laws for the untruncated executions -/

section ClosedExecPPT

/-- Under `padExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `(fsmt P.msgDom).toProtocol` with
`compSim (padSimClean P) A`. -/
theorem isPPT_ideal_exec_pad_execCut (P : PadScheme) (h : P.Efficient P.ctGen)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R}
    (hA : (padExecCutSource P control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 SmtInput (List Bool) Q R}
    (hZ : (padExecCutSource P control).Tests smtParty control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z κ z) :=
  (pad_execCut_witness P h control hA).isPPT_ideal_exec rfl (fun ht => ht.2)
    (WordPort.computable_partyIndex smtIn) (fsmt_isPPT hmsg).toProtocol hZ

/-- Under `padExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `padHybridProtocol P` with `A`. -/
theorem isPPT_real_exec_pad_execCut (P : PadScheme) (h : P.Efficient P.ctGen)
    (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R}
    (hA : (padExecCutSource P control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 SmtInput (List Bool) Q R}
    (hZ : (padExecCutSource P control).Tests smtParty control A C Z) :
    IsPPT encBool (fun κ z => exec (padHybridProtocol P) A C Z κ z) :=
  (isPPT_ideal_exec_pad_execCut P h hmsg control hA C hZ).congr fun κ z =>
    (eval_exec_padProtocol_eq_padSimClean P A C Z κ z).symm

end ClosedExecPPT

end Cslib.Crypto.Protocols.UC

end
