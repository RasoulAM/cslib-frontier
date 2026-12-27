/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordState
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Polynomial-Time Transitions of `fMultiBCWord`

`fMultiBCWord_isPPT` certifies the broadcast functionality as a machine. A simulator that runs
`fMultiBCWord` inside its own state needs more: a typed encoding of `MultiBCState n` for which the
two pure transitions are polynomial-time functions and grow the state additively (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.fMultiBCWord_exists_computable_steps`: such an encoding exists.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

private theorem computable_step_of_wordStep {S Q R : Type} {port : WordPort Q R}
    {codec : WordCodec S} {step : Q → S → R × S}
    (h : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port codec fun q => (fun s => pure (step q s) :
        StateT S ProbComp R))) :
    ComputableInPolyTime (fun x : Q × S => step x.1 x.2) (encProd port.query codec.enc)
      (encProd port.reply codec.enc) := by
  have hprep : ComputableInPolyTime (fun x : Q × S => (port.query x.1, codec.enc x.2))
      (encProd port.query codec.enc) (encProd encBits encBits) :=
    (ComputableInPolyTime.fst port.query codec.enc).encoding_comp.prod
      (ComputableInPolyTime.snd port.query codec.enc).encoding_comp
  have hpure : IsPPTOn (encProd port.query codec.enc) (encProd encBits encBits)
      fun x : Q × S => pure (port.reply (step x.1 x.2).1, codec.enc (step x.1 x.2).2) := by
    refine (h.preprocess hprep).congr fun x => ?_
    dsimp only [Function.comp_apply, IdealFunctionality.wordStep]
    rw [port.queryDecoder.decode_enc, codec.decode_enc]
    exact congrArg ProbComp.eval (map_pure _ _)
  exact (computable_of_isPPTOn_pure hpure).of_enc_eq fun _ => rfl

/-- There is an encoding of `MultiBCState n` with a total decoder for which the initial state and
both transitions of `fMultiBCWord n cap msgCap` are computable in polynomial time, and for which one
transition grows the encoded state by at most `g request`, with `g` polynomially bounded. -/
theorem fMultiBCWord_exists_computable_steps (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    ∃ (enc : MultiBCState n ↪ List Bool) (_ : Decoder enc) (g : List Bool → ℕ),
      ComputableInPolyTime (fun p : ℕ × Finset (Fin n) =>
        MultiBCState.init (cap p.1) (msgCap p.1) p.2)
        (encProd encUnary (encFinite (Finset (Fin n)))) enc ∧
      ComputableInPolyTime (fun x : (Fin n × MultiBCInput n) × MultiBCState n =>
        x.2.onInput x.1.1 x.1.2) (encProd (multiBCPartyPort n).query enc)
        (encProd (multiBCPartyPort n).reply enc) ∧
      ComputableInPolyTime (fun x : MultiBCBackQ n × MultiBCState n => x.2.onBackdoor x.1)
        (encProd (multiBCBackPort n).query enc) (encProd (multiBCBackPort n).reply enc) ∧
      PolyBounded List.length g ∧
      (∀ i x s, (enc (s.onInput i x).2).length ≤
        (enc s).length + g ((multiBCPartyPort n).query (i, x))) ∧
      ∀ bq s, (enc (s.onBackdoor bq).2).length ≤
        (enc s).length + g ((multiBCBackPort n).query bq) := by
  obtain ⟨cert⟩ := fMultiBCWord_isPPT n hcap hmsgCap
  have hdec : ComputableInPolyTime cert.stateCodec.decode encBits cert.stateCodec.enc :=
    cert.normalize.of_enc_eq fun _ => rfl
  refine ⟨cert.stateCodec.enc, ⟨cert.stateCodec.decode, cert.stateCodec.decode_enc,
    hdec.exists_degree⟩, cert.growth, ?_, computable_step_of_wordStep cert.onInput,
    computable_step_of_wordStep cert.onBackdoor, cert.growth_poly, fun i x s => ?_,
    fun bq s => ?_⟩
  · have h : IsPPTOn (encProd encUnary (encFinite (Finset (Fin n)))) encBits
        fun p : ℕ × Finset (Fin n) => pure (cert.stateCodec.enc
          (MultiBCState.init (cap p.1) (msgCap p.1) p.2)) :=
      cert.init.congr fun _ => congrArg ProbComp.eval (map_pure _ _)
    exact (computable_of_isPPTOn_pure h).of_enc_eq fun _ => rfl
  · have h := cert.preserve_onInput ((multiBCPartyPort n).query (i, x)) s
    rw [(multiBCPartyPort n).queryDecoder.decode_enc] at h
    exact h _ (by change _ ∈ (ProbComp.eval (pure (s.onInput i x))).support; simp)
  · have h := cert.preserve_onBackdoor ((multiBCBackPort n).query bq) s
    rw [(multiBCBackPort n).queryDecoder.decode_enc] at h
    exact h _ (by change _ ∈ (ProbComp.eval (pure (s.onBackdoor bq))).support; simp)

end Cslib.Crypto.Protocols.UC

end
