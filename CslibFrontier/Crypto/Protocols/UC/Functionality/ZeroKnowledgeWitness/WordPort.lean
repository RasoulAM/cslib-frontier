/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeWitness
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Languages.Probabilistic.QueryCount.QueriesSatisfy
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word ports and a strict-PPT certificate for witness-submission zero knowledge

Binary presentation of the backdoor and of the state of `fzk R`, and a strict-PPT certificate for
`fzk R` whenever `R` is decidable in polynomial time. The party port is `zkPartyPort`, shared with
`fzkMembership`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zkWitnessBackPort`: backdoor word port of `fzk`.
* `Cslib.Crypto.Protocols.UC.zkWitnessStateCodec`: binary presentation of `ZKWitnessState`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_fzk_pptCertificate`,
  `Cslib.Crypto.Protocols.UC.fzk_isPPT`: strict-PPT certificate for `fzk R`, with its state codec.
* `Cslib.Crypto.Protocols.UC.execCap_fzk_of_cost`: full `Computational.ExecCap` for
  `(fzk R).toProtocol` from simulator strict PPT and polynomial environment request cost.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM

variable {W X : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}

/-- Backdoor word port of `fzk`. Queries: `query` is `[false, false]`, `deliver` is `[false, true]`,
and `corruptProve x w` is `true` followed by the encoded pair. Replies: `none` is `[]` and `some x`
is `true` followed by the encoded statement. -/
@[expose] def zkWitnessBackPort (decX : Decoder encX) (decW : Decoder encW) :
    WordPort (ZKWitnessBackdoor X W) (Option X) :=
  let eqQ : ZKWitnessBackdoor X W ≃ Bool ⊕ (X × W) :=
    ⟨fun | .query => .inl false | .deliver => .inl true | .corruptProve x w => .inr (x, w),
     fun | .inl false => .query | .inl true => .deliver | .inr (x, w) => .corruptProve x w,
     by rintro (_ | _ | _) <;> rfl,
     by rintro ((_ | _) | _) <;> rfl⟩
  { query := eqQ.toEmbedding.trans (encSum encBool (encProd encX encW))
    queryDecoder := (Decoder.sum Decoder.bool (Decoder.pair decX decW)).mapEquiv eqQ
    reply := encSilentOption encX
    replyDecoder := Decoder.option decX }

/-- Tuple presentation of `ZKWitnessState`. -/
@[expose] def zkWitnessStateEquiv (X W : Type) :
    ZKWitnessState X W ≃ Bool × Bool × Option (X × W) where
  toFun s := (s.corrupt0, s.delivered, s.proved)
  invFun := fun (corrupt0, delivered, proved) => { corrupt0, delivered, proved }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of `ZKWitnessState` in field order `(corrupt0, delivered, proved)` using
right-nested `encProd` framing: `corrupt0` (1-bit `encBool`, `encProd`-delimited), followed by
`delivered` (1-bit `encBool`, `encProd`-delimited), followed by `proved` via `encSilentOption`
(`none ↦ []`; `some (x, w) ↦ true :: encProd encX encW (x, w)`, where `true` is the tag bit and
`encX x` is `encProd`-delimited before `encW w`). -/
abbrev encZKWitnessState (encX : X ↪ List Bool) (encW : W ↪ List Bool) :
    ZKWitnessState X W ↪ List Bool :=
  (zkWitnessStateEquiv X W).toEmbedding.trans
    (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))

/-- Total polynomial-time decoder for `encZKWitnessState`. -/
@[expose] def zkWitnessStateDecoder (decX : Decoder encX) (decW : Decoder encW) :
    Decoder (encZKWitnessState encX encW) :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.option (Decoder.pair decX decW)))).mapEquiv (zkWitnessStateEquiv X W)

/-- State codec of `fzk`. -/
abbrev zkWitnessStateCodec (decX : Decoder encX) (decW : Decoder encW) :
    WordCodec (ZKWitnessState X W) :=
  WordCodec.ofDecoder (zkWitnessStateDecoder decX decW)

section Certificate

variable (decX : Decoder encX) (decW : Decoder encW) (R : W → X → Prop)
  [∀ w x, Decidable (R w x)]
  (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)

include hR

private abbrev encZKWitnessTuple (encX : X ↪ List Bool) (encW : W ↪ List Bool) :=
  encProd encBool (encProd encBool (encSilentOption (encProd encX encW)))

private abbrev fzkOnInputArg (p : (Fin 2 × ZKInput X W) × ZKWitnessState X W) :
    (Fin 2 × Option (X × W)) × (Bool × Bool × Option (X × W)) :=
  ((p.1.1, match p.1.2 with | .query => none | .prove x w => some (x, w)),
    zkWitnessStateEquiv X W p.2)

private abbrev fzkOnBackdoorArg (p : ZKWitnessBackdoor X W × ZKWitnessState X W) :
    (Bool ⊕ (X × W)) × (Bool × Bool × Option (X × W)) :=
  (match p.1 with | .query => .inl false | .deliver => .inl true | .corruptProve x w => .inr (x, w),
    zkWitnessStateEquiv X W p.2)

private def fzkOnInputStep (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (p : (Fin 2 × Option (X × W)) × (Bool × Bool × Option (X × W))) :
    Option X × (Bool × Bool × Option (X × W)) :=
  let ((i, q), (c0, del, st)) := p
  if decide (i = 0) then q.elim (none, (c0, del, st)) fun (x, w) =>
    (none, (c0, del, if st.isNone && decide (R w x) then some (x, w) else st))
  else q.elim (if del then st.map Prod.fst else none, (c0, del, st)) fun _ => (none, (c0, del, st))

private def fzkOnBackdoorStep (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (p : (Bool ⊕ (X × W)) × (Bool × Bool × Option (X × W))) :
    Option X × (Bool × Bool × Option (X × W)) :=
  let (bq, (c0, del, st)) := p
  bq.elim (fun d => if d then (none, (c0, if st.isSome then true else del, st))
      else (st.map Prod.fst, (c0, del, st)))
    fun (x, w) => (none, (c0, del, if c0 && st.isNone && decide (R w x) then some (x, w) else st))

/-- A party activation of `fzk R` is strict PPT on encoded requests and states. -/
private theorem isPPTOn_fzk_onInput :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (zkPartyPort decX decW) (zkWitnessStateCodec decX decW)
        fun q => (fzk R).onInput q.1 q.2) := by
  have hS : ComputableInPolyTime (fzkOnInputStep R) (encProd (encProd (encFinEnum (Fin 2))
      (encSilentOption (encProd encX encW))) (encZKWitnessTuple encX encW))
      (encProd (encSilentOption encX) (encZKWitnessTuple encX encW)) := by
    realize_ppt [fzkOnInputStep]
  exact IdealFunctionality.wordStep_isPPTOn (zkWitnessStateDecoder decX decW)
    (fun p => ((fzkOnInputStep R (fzkOnInputArg p)).1.map .verified,
      (zkWitnessStateEquiv X W).symm (fzkOnInputStep R (fzkOnInputArg p)).2))
    (fun q => (fzk R).onInput q.1 q.2) (fun (i, inp) ⟨c0, st, del⟩ => by
      by_cases hi : i = 0 <;> cases inp <;> cases st <;> cases del <;> simp [fzk, StateT.run,
        fzkOnInputStep, zkWitnessStateEquiv, hi, ZKWitnessState.record] <;> split_ifs <;> rfl)
    ((hS.comp (.of_eq (f := fzkOnInputArg) fun ((_, q), _) => by cases q <;> rfl)).of_enc_eq
      fun p => by rcases hw : fzkOnInputStep R (fzkOnInputArg p) with ⟨_ | _, _, _, _⟩ <;> simp [hw,
        Function.comp_apply, zkPartyPort, WordPort.party, zkInputPort, zkWitnessStateEquiv,
        encProd])

/-- A backdoor activation of `fzk R` is strict PPT on encoded requests and states. -/
private theorem isPPTOn_fzk_onBackdoor :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (zkWitnessBackPort decX decW) (zkWitnessStateCodec decX decW)
        (fzk R).onBackdoor) := by
  have hB : ComputableInPolyTime (fzkOnBackdoorStep R)
      (encProd (encSum encBool (encProd encX encW)) (encZKWitnessTuple encX encW))
      (encProd (encSilentOption encX) (encZKWitnessTuple encX encW)) := by
    realize_ppt [fzkOnBackdoorStep]
  refine IdealFunctionality.wordStep_isPPTOn (zkWitnessStateDecoder decX decW)
    (fun p => ((fzkOnBackdoorStep R (fzkOnBackdoorArg p)).1,
      (zkWitnessStateEquiv X W).symm (fzkOnBackdoorStep R (fzkOnBackdoorArg p)).2))
    (fzk R).onBackdoor (fun bq ⟨c0, st, del⟩ => by
      cases bq <;> cases c0 <;> cases st <;> cases del <;>
        simp [fzk, StateT.run, fzkOnBackdoorStep, zkWitnessStateEquiv,
          ZKWitnessState.record] <;> split_ifs <;> rfl)
    ((hB.comp (.of_eq (f := fzkOnBackdoorArg) fun (bq, _) => by cases bq <;> rfl)).of_enc_eq
      fun p => by rcases hw : fzkOnBackdoorStep R (fzkOnBackdoorArg p) with ⟨_ | _, _, _, _⟩ <;>
        simp [hw, Function.comp_apply, zkWitnessBackPort, zkWitnessStateEquiv, encProd])

omit hR in
private theorem record_length_le (x : X) (w : W) (s : ZKWitnessState X W) :
    (encZKWitnessState encX encW (s.record R x w)).length ≤
      (encZKWitnessState encX encW s).length + 1 + (encProd encX encW (x, w)).length := by
  unfold ZKWitnessState.record
  split_ifs with h
  · have hnone : s.proved = none := Option.isNone_iff_eq_none.mp h.1
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, zkWitnessStateEquiv,
      Equiv.coe_fn_mk, hnone]
    enc_len
  · omega

/-- Strict-PPT certificate for `fzk R` when `R` is decidable in polynomial time. Its state codec is
`zkWitnessStateCodec decX decW`. -/
theorem exists_fzk_pptCertificate :
    ∃ cert : IdealFunctionality.PPTCertificate (fzk R) (zkPartyPort decX decW)
      (zkWitnessBackPort decX decW), cert.stateCodec = zkWitnessStateCodec decX decW := by
  let party := zkPartyPort decX decW
  let back := zkWitnessBackPort decX decW
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) =>
        ({ corrupt0 := decide ((0 : Fin 2) ∈ p.2) } : ZKWitnessState X W))
      (encProd encUnary (encFinite (Finset (Fin 2)))) (encZKWitnessState encX encW) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2)))
      (encOut := encZKWitnessState encX encW) fun C =>
        ({ corrupt0 := decide ((0 : Fin 2) ∈ C) } : ZKWitnessState X W)).comp (by realize_ppt)
  refine ⟨{
    stateCodec := zkWitnessStateCodec decX decW
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := isPPTOn_fzk_onInput decX decW R hR
    onBackdoor := isPPTOn_fzk_onBackdoor decX decW R hR
    normalize := (zkWitnessStateDecoder decX decW).computableInPolyTime.encoding_comp
    growth := fun req => (party.query (party.queryDecoder.decode req)).length +
      (back.query (back.queryDecoder.decode req)).length + 1
    growth_poly := (party.queryDecoder.computableInPolyTime.polyBounded_length.add
      back.queryDecoder.computableInPolyTime.polyBounded_length).add (.const 1)
    preserve_onInput := fun req (s : ZKWitnessState X W) res hres => by
      change (encZKWitnessState encX encW res.2).length ≤ (encZKWitnessState encX encW s).length + _
      generalize party.queryDecoder.decode req = q at hres ⊢
      rcases q with ⟨i, ⟨x, w⟩ | _⟩ <;> dsimp only [fzk, StateT.run] at hres <;>
        supp_cases hres [ProbComp.eval_pure]
      · have hq : (encProd encX encW (x, w)).length ≤ (party.query (i, .prove x w)).length := by
          enc_len [party, zkPartyPort, WordPort.party, zkInputPort,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
        split_ifs
        · exact (record_length_le R x w s).trans (by omega)
        · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    preserve_onBackdoor := fun req (s : ZKWitnessState X W) res hres => by
      change (encZKWitnessState encX encW res.2).length ≤ (encZKWitnessState encX encW s).length + _
      generalize back.queryDecoder.decode req = q at hres ⊢
      rcases q with _ | ⟨x, w⟩ | _ <;> dsimp only [fzk, StateT.run] at hres <;>
        supp_cases hres [ProbComp.eval_pure]
      · exact Nat.le_add_right _ _
      · have hq : (encProd encX encW (x, w)).length ≤ (back.query (.corruptProve x w)).length := by
          enc_len [back, zkWitnessBackPort, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Equiv.coe_fn_mk]
        split_ifs
        · exact (record_length_le R x w s).trans (by omega)
        · exact Nat.le_add_right _ _
      · refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, zkWitnessStateEquiv,
          Equiv.coe_fn_mk]
        enc_len }, rfl⟩

/-- `fzk R` is strict PPT when `R` is decidable in polynomial time. -/
theorem fzk_isPPT :
    (fzk R).IsPPT (zkPartyPort decX decW) (zkWitnessBackPort decX decW) :=
  let ⟨cert, _⟩ := exists_fzk_pptCertificate decX decW R hR
  ⟨cert⟩

end Certificate

section ExecCap

variable {decX : Decoder encX} {decW : Decoder encW}

private theorem record_proved_step (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (x : X) (w : W) (s : ZKWitnessState X W) :
    (s.proved = none → ∀ p ∈ (s.record R x w).proved, p = (x, w)) ∧
    (∀ x' w', s.proved = some (x', w') → (s.record R x w).proved = some (x', w')) := by
  unfold ZKWitnessState.record
  refine ⟨fun hnone p hp => ?_, fun x' w' h => by simp [h]⟩
  split_ifs at hp
  · exact Option.some.inj hp.symm
  · rw [hnone] at hp; cases hp

private theorem fzk_onInput_step (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (i : Fin 2) (inp : ZKInput X W) (s : ZKWitnessState X W)
    {z : Option (ZKOutput X) × ZKWitnessState X W}
    (hz : z ∈ ((fzk R).onInput i inp s).eval.support) :
    (s.proved = none → ((zkPartyPort decX decW).reply z.1).length = 0 ∧
      ∀ p ∈ z.2.proved, (encX p.1).length ≤ ((zkPartyPort decX decW).query (i, inp)).length) ∧
    (∀ x w, s.proved = some (x, w) → ((zkPartyPort decX decW).reply z.1).length ≤
      (encX x).length + 1 ∧ z.2.proved = some (x, w)) := by
  rcases inp with ⟨x, w⟩ | _ <;> supp_cases hz [fzk, ProbComp.eval_pure]
  · have hrec := record_proved_step R x w s
    refine ⟨fun h => ⟨by simp [zkPartyPort, WordPort.party, zkInputPort], fun p hp => ?_⟩,
      fun x' w' h => ⟨by simp [zkPartyPort, WordPort.party, zkInputPort], by
        split_ifs; exacts [hrec.2 x' w' h, h]⟩⟩
    split_ifs at hp
    · obtain rfl := hrec.1 h p hp
      dsimp only [zkPartyPort, WordPort.party, zkInputPort]
      enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    · rw [h] at hp; cases hp
  · refine ⟨fun h => ⟨by rw [h]; split_ifs <;> simp [zkPartyPort, WordPort.party, zkInputPort],
      fun _ hp => by rw [h] at hp; cases hp⟩, fun x' w' h => ⟨?_, h⟩⟩
    rw [h]; split_ifs <;> simp [zkPartyPort, WordPort.party, zkInputPort]

/-- Single-step reply and state-record bounds for `corruptRouter C ((fzk R).toProtocol κ C)`:
while `s.proved = none` every reply has length at most `1` and any newly recorded statement fits
inside the request word; once `s.proved = some (x, w)` it is immutable and every reply has length
at most `(encX x).length + 2`. -/
theorem corruptRouter_fzk_step (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (C : Finset (Fin 2)) (κ b : ℕ)
    (q : (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W))
    (s : ZKWitnessState X W)
    {y : protocolSpec 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W)) (RoutedNetR (ZKOutput X) (Option X)) q ×
      ZKWitnessState X W}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fzk R).toProtocol κ C)).handle q).run s))) :
    let iF := WordInterface.exec (zkPartyPort decX decW)
      (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
    (s.proved = none → (iF.reply q y.1).length ≤ 1 ∧
      ∀ p ∈ y.2.proved, (encX p.1).length ≤ (iF.request q).length) ∧
    (∀ x w, s.proved = some (x, w) →
      (iF.reply q y.1).length ≤ (encX x).length + 2 ∧ y.2.proved = some (x, w)) := by
  have hno (h : s.proved = none) {p : X × W} (hp : p ∈ s.proved) : False :=
    Option.not_mem_none p (h ▸ hp)
  have hsamp {α : Type} (p : StateT (ZKWitnessState X W) ProbComp α)
      (f : α → RoutedNetR (ZKOutput X) (Option X))
      {v : RoutedNetR (ZKOutput X) (Option X) × ZKWitnessState X W}
      (hv : v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        ((f <$> (show StateT (ZKWitnessState X W) (ProbOracleComp OracleSpec.empty) α from
          fun s' => ProbOracleComp.sample (p s'))).run s))) :
      ∃ z ∈ (p s).eval.support, (f z.1, z.2) = v := by
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hv
    dsimp only [StateT.run] at hv
    rw [ProbOracleComp.lowerWith_sample] at hv
    obtain ⟨z, hz, hzv⟩ := OracleComp.mem_supportWith_map_iff.mp hv
    exact ⟨z, (ProbOracleComp.support_sample (p s)).subset hz, hzv⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | bq <;>
    dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net]
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact ⟨fun h => ⟨Nat.zero_le 1, fun _ hp => (hno h hp).elim⟩,
        fun _ _ h => ⟨Nat.zero_le _, h⟩⟩
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (ProbOracleComp.sample ((fzk R).onInput i inp s))) at hy
      rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hy
      have h := fzk_onInput_step (decX := decX) (decW := decW) R i inp s hy
      exact ⟨fun hn => ⟨(h.1 hn).1.le.trans (Nat.zero_le 1), (h.1 hn).2⟩,
        fun x w hs => ⟨(h.2 x w hs).1.trans (Nat.le_succ _), (h.2 x w hs).2⟩⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hy
      obtain ⟨z, hz, rfl⟩ := hsamp ((fzk R).onInput i inp) Sum.inl hy
      have h := fzk_onInput_step (decX := decX) (decW := decW) R i inp s hz
      exact ⟨fun hn => ⟨by simp [WordPort.sum, (h.1 hn).1],
          fun p hp => ((h.1 hn).2 p hp).trans (by simp [WordPort.sum])⟩,
        fun x w hs => ⟨Nat.succ_le_succ (h.2 x w hs).1, (h.2 x w hs).2⟩⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact ⟨fun h => ⟨le_rfl, fun _ hp => (hno h hp).elim⟩,
        fun _ _ h => ⟨Nat.le_add_left 1 _, h⟩⟩
  · rw [corruptRouter_handle_inr_inr] at hy
    obtain ⟨z, hz, rfl⟩ := hsamp ((fzk R).onBackdoor bq) Sum.inr hy
    rcases bq with _ | ⟨x, w⟩ | _ <;> supp_cases hz [fzk, ProbComp.eval_pure]
    · exact ⟨fun h => ⟨by simp [WordPort.sum, zkWitnessBackPort, h], fun _ hp => (hno h hp).elim⟩,
        fun _ _ h => ⟨by simp [WordPort.sum, zkWitnessBackPort, h], h⟩⟩
    · have hrec := record_proved_step R x w s
      refine ⟨fun h => ⟨le_rfl, fun p hp => ?_⟩,
        fun x' w' h => ⟨Nat.le_add_left 1 _, by split_ifs; exacts [hrec.2 x' w' h, h]⟩⟩
      split_ifs at hp
      · obtain rfl := hrec.1 h p hp
        enc_len [Sum.elim_inr, WordPort.sum, zkWitnessBackPort, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
      · exact (hno h hp).elim
    · exact ⟨fun h => ⟨le_rfl, fun _ hp => (hno h hp).elim⟩,
        fun _ _ h => ⟨Nat.le_add_left 1 _, h⟩⟩

private theorem repliesFitPost_fzk_recorded (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (C : Finset (Fin 2)) (κ b M : ℕ) {α : Type}
    (prog : ProbOracleComp (protocolSpec 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W)) (RoutedNetR (ZKOutput X) (Option X))) α)
    {s : ZKWitnessState X W} {x : X} {w : W} (hs : s.proved = some (x, w))
    (hx : (encX x).length ≤ M) :
    RepliesFitPost (corruptRouter C ((fzk R).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
      b (M + 2) prog s (fun _ s' => s'.proved = some (x, w)) := by
  induction prog generalizing s with
  | pure a => exact .pure hs
  | liftBind op cont ih =>
    cases op with
    | inl k => exact .sample_bind (p := ProbComp.unifFin k) fun a _ => ih a hs
    | inr q =>
      refine (RepliesFitPost.query fun y hy => ?_).bind fun r s' hs' => ih r hs'
      have hst := (corruptRouter_fzk_step (decX := decX) (decW := decW) R C κ b q s hy).2 x w hs
      exact ⟨hst.1.trans (Nat.add_le_add_right hx 2), hst.2⟩

private theorem liftRightProgram_liftBind_inl {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (j : ℕ) (cont : Fin (j + 1) → ProbOracleComp R α) :
    Machine.liftRightProgram L (PFunctor.FreeM.liftBind (Sum.inl j) cont) =
      ProbOracleComp.sample (ProbComp.unifFin j) >>= fun a =>
        Machine.liftRightProgram L (cont a) := by
  change Machine.liftRightProgram L (ProbOracleComp.sample (ProbComp.unifFin j) >>= cont) = _
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]

private theorem liftRightProgram_liftBind_inr {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (q : ιR) (cont : R q → ProbOracleComp R α) :
    Machine.liftRightProgram L (PFunctor.FreeM.liftBind (Sum.inr q) cont) =
      ProbOracleComp.query (spec := L ⊕ₒ R) (Sum.inr q) >>= fun r =>
        Machine.liftRightProgram L (cont r) := by
  change Machine.liftRightProgram L (ProbOracleComp.query q >>= cont) = _
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]

private abbrev fzkNetI (decX : Decoder encX) (decW : Decoder encW) :=
  WordInterface.net (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))

private theorem fzk_liftRight_query (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (C : Finset (Fin 2)) (κ b M : ℕ) (nq : RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W))
    {s : ZKWitnessState X W} (hst : s.proved = none)
    (hqlen : (ProbOracleComp.lowerWith (fzkNetI decX decW) 1 (ProbOracleComp.query
      (spec := netSpec _ _) nq)).QueriesSatisfy (fun cw => cw.2.length ≤ M)) :
    RepliesFitPost (corruptRouter C ((fzk R).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
      b (M + 2) (ProbOracleComp.query (Sum.inr nq)) s
      (fun r s1 => (∀ p ∈ s1.proved, (encX p.1).length ≤ M) ∧
        r ∈ OracleComp.support (ProbOracleComp.lowerWith (fzkNetI decX decW) 1
          (ProbOracleComp.query (spec := netSpec _ _) nq))) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    OracleComp.queriesSatisfy_map_iff] at hqlen
  refine RepliesFitPost.query fun y hy => ?_
  have hstep := (corruptRouter_fzk_step (decX := decX) (decW := decW) R C κ b (.inr nq) s hy).1 hst
  exact ⟨hstep.1.trans (by omega),
    fun p hp => (hstep.2 p hp).trans (OracleComp.QueriesSatisfy.liftBind_iff.mp hqlen).1,
    (fzkNetI decX decW).mem_support_lowerWith_query nq y.1 1 hstep.1⟩

private theorem liftRight_sample_step (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (C : Finset (Fin 2)) (κ b M : ℕ) {α : Type} (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (netSpec
      (RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W)) (RoutedNetR (ZKOutput X) (Option X))) α)
    {s : ZKWitnessState X W}
    (hprog : (ProbOracleComp.lowerWith (fzkNetI decX decW) 1
      (PFunctor.FreeM.liftBind (Sum.inl k) cont)).QueriesSatisfy (fun cw => cw.2.length ≤ M))
    (ih : ∀ u : Fin (k + 1), (ProbOracleComp.lowerWith (fzkNetI decX decW) 1
      (cont u)).QueriesSatisfy (fun cw => cw.2.length ≤ M) →
      RepliesFitPost (corruptRouter C ((fzk R).toProtocol κ C)) WordInterface.empty
        (WordInterface.exec (zkPartyPort decX decW)
          (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
        b (M + 2) (Machine.liftRightProgram (partySpec 2 (ZKInput X W) (ZKOutput X)) (cont u)) s
        (fun a s' => (∀ p ∈ s'.proved, (encX p.1).length ≤ M) ∧ (s'.proved = none → a ∈
          OracleComp.support (ProbOracleComp.lowerWith (fzkNetI decX decW) 1 (cont u))))) :
    RepliesFitPost (corruptRouter C ((fzk R).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
      b (M + 2) (Machine.liftRightProgram (partySpec 2 (ZKInput X W) (ZKOutput X))
        (PFunctor.FreeM.liftBind (Sum.inl k) cont)) s
      (fun a s' => (∀ p ∈ s'.proved, (encX p.1).length ≤ M) ∧ (s'.proved = none → a ∈
        OracleComp.support (ProbOracleComp.lowerWith (fzkNetI decX decW) 1
          (PFunctor.FreeM.liftBind (Sum.inl k) cont)))) := by
  have h1 := ProbOracleComp.lowerWith_bind (fzkNetI decX decW) 1
    (ProbOracleComp.sample (ProbComp.unifFin k)) cont
  rw [liftRightProgram_liftBind_inl]
  refine .sample_bind fun u hu => (ih u ((OracleComp.QueriesSatisfy.bind_iff.mp
    (ProbOracleComp.lowerWith_sample .. ▸ h1 ▸ hprog)).2 u
    ((ProbOracleComp.support_sample _).symm ▸ hu))).mono fun _ _ ⟨hF, h2⟩ => ⟨hF, fun hn => ?_⟩
  change _ ∈ OracleComp.support (ProbOracleComp.lowerWith _ 1
    (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
  rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
  exact OracleComp.mem_supportWith_bind_iff.mpr
    ⟨u, show u ∈ OracleComp.support _ by rw [ProbOracleComp.support_sample]; exact hu, h2 hn⟩

private theorem fzk_recorded_post (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (C : Finset (Fin 2)) (κ b M : ℕ) {α : Type}
    (prog : ProbOracleComp (protocolSpec 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W)) (RoutedNetR (ZKOutput X) (Option X))) α)
    {s : ZKWitnessState X W} {p : X × W} (hs : s.proved = some p) (hx : (encX p.1).length ≤ M)
    {Q : α → ZKWitnessState X W → Prop}
    (hQ : ∀ a s', (∀ p' ∈ s'.proved, (encX p'.1).length ≤ M) → s'.proved ≠ none → Q a s') :
    RepliesFitPost (corruptRouter C ((fzk R).toProtocol κ C)) WordInterface.empty
      (WordInterface.exec (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
      b (M + 2) prog s Q :=
  (repliesFitPost_fzk_recorded (decX := decX) (decW := decW) R C κ b M prog hs hx).mono
    fun a s' hs' => hQ a s' (fun _ hp' => Option.some.inj (hs'.symm.trans hp') ▸ hx)
      (hs'.symm ▸ Option.some_ne_none _)

private theorem repliesFitPost_fzk_liftRight (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (C : Finset (Fin 2)) (κ b M : ℕ) {α : Type} :
    ∀ (prog : ProbOracleComp (netSpec (RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W))
      (RoutedNetR (ZKOutput X) (Option X))) α) {s : ZKWitnessState X W},
      (∀ p ∈ s.proved, (encX p.1).length ≤ M) →
      (ProbOracleComp.lowerWith (fzkNetI decX decW) 1 prog).QueriesSatisfy
        (fun cw => cw.2.length ≤ M) →
      RepliesFitPost (corruptRouter C ((fzk R).toProtocol κ C)) WordInterface.empty
        (WordInterface.exec (zkPartyPort decX decW)
          (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)))
        b (M + 2) (Machine.liftRightProgram (partySpec 2 (ZKInput X W) (ZKOutput X)) prog) s
        (fun a s' => (∀ p ∈ s'.proved, (encX p.1).length ≤ M) ∧
          (s'.proved = none → a ∈ OracleComp.support
            (ProbOracleComp.lowerWith (fzkNetI decX decW) 1 prog)))
  | .pure a, _, hs, _ => .pure ⟨hs, fun _ => by simp [OracleComp.support]⟩
  | .liftBind (.inl k) cont, _, hs, hprog =>
    liftRight_sample_step R C κ b M k cont hprog fun u =>
      repliesFitPost_fzk_liftRight R C κ b M (cont u) hs
  | .liftBind (.inr nq) cont, s, hs, hprog =>
    match hst : s.proved with
    | some p => fzk_recorded_post R C κ b M _ hst (hs p hst) fun _ _ hF h =>
        ⟨hF, fun hn => absurd hn h⟩
    | none =>
      let h1 := ProbOracleComp.lowerWith_bind (fzkNetI decX decW) 1 (.query nq) cont
      let h2 := OracleComp.QueriesSatisfy.bind_iff.mp (h1 ▸ hprog)
      liftRightProgram_liftBind_inr (R := netSpec _ _) nq cont ▸
        (fzk_liftRight_query R C κ b M nq hst h2.1).bind fun r _ ⟨hs1, hmem⟩ =>
          (repliesFitPost_fzk_liftRight R C κ b M (cont r) hs1 (h2.2 r hmem)).mono
            fun _ _ ⟨hF, hr⟩ =>
              ⟨hF, fun hn => h1 ▸ OracleComp.mem_supportWith_bind_iff.mpr ⟨r, hmem, hr hn⟩⟩

private theorem repliesFitPost_runFrom_of_cost {ιI ιJ ιE α : Type} {I : ιI → Type}
    {J : ιJ → Type} {E : ιE → Type} {W : Machine J E} {P : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E} {b L : ℕ}
    (inv : ℕ → W.State → P.State → Prop)
    (step : ∀ k q sW sP, inv (k + iE.requestCost (.inr q)) sW sP →
      RepliesFitPost P iI iJ b L ((W.handle q).run sW) sP fun y s => inv k y.2 s)
    {prog : ProbOracleComp E α} {k : ℕ} (hk : OracleComp.IsCostBounded iE.requestCost prog k) :
    ∀ sW sP, inv k sW sP →
      RepliesFitPost P iI iJ b L (W.runFrom prog sW) sP (fun _ _ => True) := by
  induction hk with
  | pure _ _ => exact fun _ _ _ => .pure trivial
  | liftBind op cont k _ ih =>
    intro sW sP hinv
    cases op with
    | inl j =>
      change RepliesFitPost _ _ _ _ _ (W.runFrom (ProbOracleComp.sample (ProbComp.unifFin j) >>=
        cont) sW) _ _
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact .sample_bind fun a _ => ih a sW sP hinv
    | inr q =>
      change RepliesFitPost _ _ _ _ _ (W.runFrom (ProbOracleComp.query q >>= cont) sW) _ _
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      exact (step k q sW sP hinv).bind fun y s hy => ih y.1 y.2 s hy

private theorem cert_step_at_one {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : FzkAdversary X W AdvQ AdvR}
    (certS : PPTCertificate S (fzkNetI decX decW) (WordInterface.net control)) :
    ∃ cH dH cG dG : ℕ, ∀ (κ B Smax : ℕ) (C : Finset (Fin 2)) (qc : AdvQ) (sS : (S κ C).State),
      ((certS.codec κ C).enc sS).length ≤ Smax → (control.query qc).length ≤ B →
      (ProbOracleComp.lowerWith (fzkNetI decX decW) 1 (((S κ C).handle qc).run sS)).QueriesSatisfy
        (fun cw => cw.2.length ≤ gluePoly cH dH (4 * κ + 4 + 2 * Nat.card (Finset (Fin 2)) +
          4 * Nat.card (WordInterface.net control).Channel + 2 * B + Smax + 8)) ∧
      ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith (fzkNetI decX decW) 1
          (((S κ C).handle qc).run sS)),
        ((certS.codec κ C).enc y.2).length ≤ ((certS.codec κ C).enc sS).length +
          gluePoly cG dG (4 * κ + 4 + 2 * Nat.card (Finset (Fin 2)) + B + 6) := by
  obtain ⟨cH, dH, cG, dG, _, _, _, _, hact⟩ := certS.exists_handle_activation_bounds
  refine ⟨cH, dH, cG, dG, fun κ B Smax C qc sS hsS hq => ?_⟩
  let iC := WordInterface.net control
  have hbd := hact ⟨κ, 1, C⟩ (iC.channel qc) (iC.request qc) ((certS.codec κ C).enc sS)
  dsimp only at hbd
  have hq' : (iC.request qc).length ≤ B := hq
  refine ⟨((OracleComp.queriesSatisfy_map_iff _ _).mp (wordHandle_canonical _ _ _ _ _ _ _ ▸
      hbd.2.1)).mono fun cw h => by rcases cw with _ | cw; · trivial
                                    exact h.trans (gluePoly_mono_right cH dH (by omega)),
    fun y hy => (certS.preserve ⟨κ, 1, C⟩ (iC.channel qc, iC.request qc) sS (iC.reply qc y.1,
      (certS.codec κ C).enc y.2) (by rw [wordHandle_canonical]
                                     exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)
      ).trans (Nat.add_le_add_left (hbd.2.2.2.trans (gluePoly_mono_right cG dG
        (b := 4 * κ + 4 + 2 * Nat.card (Finset (Fin 2)) + B + 6) (by omega))) _)⟩

/-- Full `Computational.ExecCap` for `(fzk R).toProtocol` with any strict-PPT simulator `S` and any
environment `Z` of polynomial-time computable request cost: `AdversaryCap` comes directly from
`replyCapOn_of_cost`, and `ProtocolCap` follows because `fzk R` returns length-`≤ 1` replies until a
statement is recorded (bounding `S` at `replyBound = 1`), after which the recorded statement is
immutable. -/
theorem execCap_fzk_of_cost {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    (R : W → X → Prop) [∀ w x, Decidable (R w x)] {S : FzkAdversary X W AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW)) control)
    (C : Finset (Fin 2)) (Z : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : HasPolyRequestCost (zkPartyPort decX decW) control Z) :
    Computational.ExecCap (zkPartyPort decX decW) (zkWitnessBackPort decX decW) control
      (fzk R).toProtocol S C Z := by
  refine ⟨(hS.liftAdversary (party := zkPartyPort decX decW)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨certS⟩ := hS
  obtain ⟨cI, dI, _, _, hinit⟩ := certS.init_length_le
  obtain ⟨cH, dH, cG, dG, hstep⟩ := cert_step_at_one certS
  obtain ⟨B, hB, hZ⟩ := hcost
  let G (e : EnvParam) := gluePoly cG dG
    (4 * e.secParam + 4 + 2 * Nat.card (Finset (Fin 2)) + B (e.secParam, e.aux) + 6)
  let Smax (e : EnvParam) := gluePoly cI dI (2 * e.secParam + Nat.card (Finset (Fin 2)) + 2) +
    B (e.secParam, e.aux) * G e
  let M (e : EnvParam) := max (B (e.secParam, e.aux)) (gluePoly cH dH (4 * e.secParam + 4 +
    2 * Nat.card (Finset (Fin 2)) + 4 * Nat.card (WordInterface.net control).Channel +
    2 * B (e.secParam, e.aux) + Smax e + 8))
  refine ⟨fun e => M e + 2, by realize_ppt [M, Smax, G, gluePoly],
    fun e State oracle sO s0 hs0 => ?_⟩
  supp_cases hs0 [corruptRouter, IdealFunctionality.toProtocol, fzk, ProbComp.eval_pure] with rfl
  let inv (k : ℕ) (sS : (S e.secParam C).State) (sF : ZKWitnessState X W) : Prop :=
    k ≤ B (e.secParam, e.aux) ∧ (∀ p ∈ sF.proved, (encX p.1).length ≤ M e) ∧
    (sF.proved = none → ((certS.codec e.secParam C).enc sS).length + k * G e ≤ Smax e)
  refine (RepliesFitPost.sample_bind fun sS hsS => (repliesFitPost_runFrom_of_cost inv
    (fun k q sS sF ⟨hkB, hF, hSlen⟩ => ?_) (hZ e.secParam e.aux) sS _
    ⟨le_rfl, fun _ h => absurd h (Option.not_mem_none _),
      fun _ => Nat.add_le_add_right (hinit e.secParam C sS hsS) _⟩).map
    (post := fun _ _ => True)).1 State oracle sO
  cases hst : sF.proved with
  | some p => exact fzk_recorded_post R C e.secParam e.replyBound (M e) _ hst (hF p hst)
                fun _ _ hF' hne => ⟨Nat.le_trans (Nat.le_add_right _ _) hkB, hF',
                  fun hn => absurd hn hne⟩
  | none =>
    rcases q with pq | qc
    · exact RepliesFitPost.map (RepliesFitPost.query (q := Sum.inl pq) fun y hy =>
        let h1 := (corruptRouter_fzk_step (decX := decX) (decW := decW) R C e.secParam e.replyBound
          (.inl pq) sF hy).1 hst
        ⟨h1.1.trans (Nat.le_add_left 1 _), Nat.le_trans (Nat.le_add_right _ _) hkB,
          fun p hp => (h1.2 p hp).trans (le_trans (Nat.le_of_succ_le (Nat.le_trans
            (Nat.le_add_left _ k) hkB)) (le_max_left _ _)), fun _ => le_trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _) (hSlen hst)⟩)
    · have hstS : ((certS.codec e.secParam C).enc sS).length + (k + 1) * G e ≤ Smax e :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) k)) _) (hSlen hst)
      obtain ⟨hqsat, hgr⟩ := hstep e.secParam (B (e.secParam, e.aux)) (Smax e) C qc sS
        (Nat.le_trans (Nat.le_add_right _ _) hstS)
        (Nat.le_of_succ_le (Nat.le_trans (Nat.le_add_left _ k) hkB))
      exact (repliesFitPost_fzk_liftRight (decX := decX) (decW := decW) R C e.secParam
        e.replyBound (M e) _ hF (hqsat.mono fun _ h => h.trans (le_max_right _ _))).mono
        fun y _ ⟨hF', hmem⟩ => ⟨Nat.le_trans (Nat.le_add_right _ _) hkB, hF',
          fun hn => by have := hgr y (hmem hn); rw [Nat.succ_mul] at hstS; dsimp only [G] at hstS ⊢
                       omega⟩

end ExecCap

end Cslib.Crypto.Protocols.UC
