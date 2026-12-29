/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Unary-Reserve State Codecs and Closed-Protocol PPT Builder

Shared UC library infrastructure (no cited result) for certifying machines whose transitions perform
one-shot copies of previously stored words. Prepending a framed unary reserve potential `reserve s`
to an encoded state `encS s` lets an activation deposit unary credit when a word enters the state
and release that credit when the word is later copied, keeping additive encoded-state growth bounded
by `a * |query| + b p` across all (including unreachable) states as required by
`PPTCertificate.preserve`.

This module also hosts `length_clampWord_le_self` (placed here rather than in the high-fan-in
`CslibFrontier/Crypto/Protocols/UC/PortCodec.lean`), `mem_support_of_lowerWith_sample`, and
`polyBounded_param_of_unary`, which pair with state-sanitizing reserve codecs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encParamState`: paired encoding of `PPTParam n` and a machine state.
* `Cslib.Crypto.Protocols.UC.encWithReserve`: state encoding prepending a framed unary reserve
  potential `reserve s`.
* `Cslib.Crypto.Protocols.UC.decWithReserve`: total polynomial-time decoder for `encWithReserve`
  that discards the delimited prefix and decodes the trailing state.

## Main results

* `Cslib.Crypto.Protocols.UC.length_clampWord_le_self`: clamping never increases a word's length.
* `Cslib.Crypto.Protocols.UC.mem_support_of_lowerWith_sample`: support of a lowered
  `ProbOracleComp.sample` reduces to `ProbComp.eval` support.
* `Cslib.Crypto.Protocols.UC.polyBounded_param_of_unary`: a unary polynomial-time schedule evaluated
  at `p.secParam` is `PolyBounded` in `encPPTParam n`.
* `Cslib.Crypto.Protocols.UC.length_encWithReserve`,
  `Cslib.Crypto.Protocols.UC.computable_to_encWithReserve`: exact encoded length and
  polynomial-time reserve attachment.
* `Cslib.Crypto.Protocols.UC.ofReserve_branch`,
  `Cslib.Crypto.Protocols.UC.protocol_isPPT_of_reserve`: handler-branch lift and closed-protocol
  `Protocol.IsPPT` builder for unary-reserve state codecs.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Clamping never increases a word's length. -/
theorem length_clampWord_le_self (bound : ℕ) (w : List Bool) :
    (clampWord bound w).length ≤ w.length := by
  unfold clampWord
  split_ifs <;> simp

/-- Support of a lowered `ProbOracleComp.sample` reduces to `ProbComp.eval` support. -/
theorem mem_support_of_lowerWith_sample {ι α : Type} {E : ι → Type}
    {I : WordInterface E} {lim : ℕ} {m : ProbComp α} {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (ProbOracleComp.sample m))) :
    y ∈ m.eval.support := by
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at h
  exact h

/-- A unary polynomial-time schedule evaluated at `p.secParam` is `PolyBounded` in
`encPPTParam n`. -/
theorem polyBounded_param_of_unary {n : ℕ} {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length) (fun p => f p.secParam) := by
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam)
      (encPPTParam n) encUnary := by realize_ppt
  simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
    (hf.comp hsec).polyBounded_length

/-- Paired encoding of `PPTParam n` and a machine state `S`. -/
noncomputable abbrev encParamState {S : Type} (n : ℕ) (encS : S ↪ List Bool) :
    PPTParam n × S ↪ List Bool :=
  encProd (encPPTParam n) encS

/-- Prepend a framed unary reserve potential `reserve s` to an encoded state `encS s`. -/
@[expose] def encWithReserve {S : Type} (encS : S ↪ List Bool) (reserve : S → ℕ) :
    S ↪ List Bool where
  toFun s := encProd encUnary encS (reserve s, s)
  inj' _ _ h := congrArg Prod.snd ((encProd encUnary encS).injective h)

/-- Exact encoded length of `encWithReserve encS reserve s`. -/
theorem length_encWithReserve {S : Type} (encS : S ↪ List Bool) (reserve : S → ℕ) (s : S) :
    (encWithReserve encS reserve s).length = 2 * reserve s + (encS s).length + 1 := by
  change (encProd encUnary encS (reserve s, s)).length = _
  enc_len

/-- Attaching a polynomial-time unary reserve to an encoded state is polynomial-time. -/
theorem computable_to_encWithReserve {S : Type} {encS : S ↪ List Bool} {reserve : S → ℕ}
    (hres : ComputableInPolyTime reserve encS encUnary) :
    ComputableInPolyTime id encS (encWithReserve encS reserve) :=
  (hres.prod ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem computable_of_encWithReserve {S : Type} (encS : S ↪ List Bool) (reserve : S → ℕ) :
    ComputableInPolyTime id (encWithReserve encS reserve) encS :=
  (ComputableInPolyTime.snd encUnary encS).comp
    (ComputableInPolyTime.of_eq (f := fun s : S => (reserve s, s)) fun _ => rfl)

/-- Total polynomial-time decoder for `encWithReserve encS reserve`, discarding the prefix word and
decoding the trailing state with `dS`. -/
@[expose] def decWithReserve {S : Type} {encS : S ↪ List Bool} (dS : Decoder encS)
    (reserve : S → ℕ) (hres : ComputableInPolyTime reserve encS encUnary) :
    Decoder (encWithReserve encS reserve) where
  decode w := dS.decode (dropDelimited w)
  decode_enc s := by
    change dS.decode (dropDelimited (encProd encUnary encS (reserve s, s))) = s
    rw [encProd_apply, dropDelimited_delimit_append, dS.decode_enc]
  computable := by
    have hdrop : ComputableInPolyTime dropDelimited encBits encBits := by realize_ppt
    exact ((computable_to_encWithReserve hres).comp
      (dS.computableInPolyTime.comp hdrop)).exists_degree

/-- Lift an oracle-PPT handler over `encS` to `encWithReserve encS reserve` and raw
`encHandlerCall` wire words. -/
theorem ofReserve_branch {n : ℕ} {ιI S Q R ch : Type} {I : ιI → Type} {iI : WordInterface I}
    [Finite ch] {encS : S ↪ List Bool} (dS : Decoder encS) (reserve : S → ℕ)
    (hres : ComputableInPolyTime reserve encS encUnary) (port : WordPort Q R)
    {f : (PPTParam n × S) × Q → FunctionOracleComp iI.Channel (R × S)}
    (hf : IsOraclePPTOn (encProd (encParamState n encS) port.query)
      (encProd port.reply encS) f) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite ch) encBits)
      (encProd encBits encBits) fun x =>
        let (p, (_, w), sw) := x
        (fun r => (port.reply r.1, encWithReserve encS reserve r.2)) <$>
          f ((p, (decWithReserve dS reserve hres).decode sw), port.queryDecoder.decode w) := by
  let eR := encWithReserve encS reserve
  have hpre : ComputableInPolyTime id
      (encProd (encParamState n eR) port.query) (encProd (encParamState n encS) port.query) :=
    (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
      ((computable_of_encWithReserve encS reserve).comp
        ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))).prod (.snd _ _)
  have hpost : ComputableInPolyTime id (encProd port.reply encS) (encProd port.reply eR) :=
    (ComputableInPolyTime.fst _ _).prod ((computable_to_encWithReserve hres).comp (.snd _ _))
  have hfR : IsOraclePPTOn (encProd (encParamState n eR) port.query) (encProd port.reply eR) f :=
    ((hf.preprocess hpre).map hpost).of_eq fun _ => by simp
  exact (PPTCertificate.ofDecoder_branch (iI := iI)
    (decWithReserve dS reserve hres) port hfR).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl

/-- Build `Protocol.IsPPT` for a closed `ProbComp`-stepped protocol whose state admits a total
decoder `dS` and a polynomial-time unary reserve `reserve` keeping additive growth bounded by
`a * |query| + b p`. -/
theorem protocol_isPPT_of_reserve {n : ℕ} {S In Out NetQ NetR : Type}
    {encS : S ↪ List Bool} (dS : Decoder encS) (reserve : S → ℕ)
    (hres : ComputableInPolyTime reserve encS encUnary)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (init : ℕ → Finset (Fin n) → S)
    (partyStep : ℕ → Finset (Fin n) → Fin n × In → S → ProbComp (Option Out × S))
    (netStep : ℕ → Finset (Fin n) → NetQ → S → ProbComp (NetR × S))
    (hinit : ComputableInPolyTime (fun p : PPTParam n => init p.secParam p.corrupted)
      (encPPTParam n) encS)
    (hp : IsPPTOn (encProd (encParamState n encS) party.query) (encProd party.reply encS)
      fun x => partyStep x.1.1.secParam x.1.1.corrupted x.2 x.1.2)
    (hn : IsPPTOn (encProd (encParamState n encS) net.query) (encProd net.reply encS)
      fun x => netStep x.1.1.secParam x.1.1.corrupted x.2 x.1.2)
    (a : ℕ) (b : PPTParam n → ℕ) (hb : PolyBounded (fun p => (encPPTParam n p).length) b)
    (hpLen : ∀ (p : PPTParam n) q s y,
      y ∈ (partyStep p.secParam p.corrupted q s).eval.support →
      (encWithReserve encS reserve y.2).length ≤
        (encWithReserve encS reserve s).length + (a * (party.query q).length + b p))
    (hnLen : ∀ (p : PPTParam n) q s y,
      y ∈ (netStep p.secParam p.corrupted q s).eval.support →
      (encWithReserve encS reserve y.2).length ≤
        (encWithReserve encS reserve s).length + (a * (net.query q).length + b p)) :
    Protocol.IsPPT (fun κ C =>
      { State := S
        init := pure (init κ C)
        handle := fun q s => match q with
          | .inl pq => ProbOracleComp.sample (partyStep κ C pq s)
          | .inr nq => ProbOracleComp.sample (netStep κ C nq s) }) party net := by
  let dR := decWithReserve dS reserve hres
  let iE := WordInterface.protocol party net
  let M : Protocol n In Out NetQ NetR := fun κ C =>
    ⟨S, pure (init κ C), fun q s => match q with
      | .inl pq => ProbOracleComp.sample (partyStep κ C pq s)
      | .inr nq => ProbOracleComp.sample (netStep κ C nq s)⟩
  have htag : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        let (_, (c, _), _) := x
        c)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) (encFinite iE.Channel) := by
    unfold encHandlerCall
    realize_ppt
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder dR
    init := (((computable_to_encWithReserve hres).comp hinit).encoding_comp.isPPTOn).congr
      fun _ => by simp
    normalize := WordCodec.computable_normalize_ofDecoder dR
    growth := fun p w => a * ((party.query (party.queryDecoder.decode w)).length +
      (net.query (net.queryDecoder.decode w)).length) + b p
    growth_poly := ((PolyBounded.const a).mul
      ((party.polyBounded_decodeQuery (encPPTParam n)).add
        (net.polyBounded_decodeQuery (encPPTParam n)))).add
      (hb.comp (g := Prod.fst)
        (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length)
    handle := by
      refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
        (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          let (_, (c, _), _) := x
          c)
        (branch := fun c x =>
          let (p, (_, w), sw) := x
          wordHandle M WordInterface.empty iE (fun _ _ => WordCodec.ofDecoder dR) p (c, w) sw)
        htag ?_).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      rintro (⟨⟩ | ⟨⟩)
      · exact (ofReserve_branch (iI := WordInterface.empty) dS reserve hres party
          (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun x => x.1.1.replyBound)
            hp)).congr fun ⟨_, ⟨_, _⟩, _⟩ _ _ _ => rfl
      · exact (ofReserve_branch (iI := WordInterface.empty) dS reserve hres net
          (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun x => x.1.1.replyBound)
            hn)).congr fun ⟨_, ⟨_, _⟩, _⟩ _ _ _ => rfl
    preserve := fun p req s res hres' => by
      dsimp only [wordHandle] at hres'
      rw [dR.decode_enc, OracleComp.mem_supportWith_map_iff] at hres'
      obtain ⟨y, hy, rfl⟩ := hres'
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · refine (hpLen p _ s y (mem_support_of_lowerWith_sample hy)).trans ?_
        dsimp only [WordInterface.net]
        rw [Nat.mul_add]
        omega
      · refine (hnLen p _ s y (mem_support_of_lowerWith_sample hy)).trans ?_
        dsimp only [WordInterface.net]
        rw [Nat.mul_add]
        omega }⟩

end Cslib.Crypto.Protocols.UC

end
