/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Languages.Probabilistic.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Tactic.PolyTime

/-! # Strict-PPT certificates for finite-state network handlers

The initial state and transition table are independent of the security parameter. The
transition program may use the adversarial network. A word-level certificate for each
lowered transition therefore suffices by finite dispatch on the coalition, request and
decoded state. This construction is used by the coin-tossing and receiver-output AND simulators.

## Main results

* `Cslib.Crypto.Protocols.UC.PPTCertificate.ofFiniteNetwork`: lifts lowered finite-state
  transition certificates on a finite-query network port to a `PPTCertificate`.
* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_of_dyadic`: lowers a fixed
  dyadic-draw oracle computation over a finite-reply `WordInterface` to `IsOraclePPTOn`.
* `Cslib.Crypto.Protocols.UC.WordPort.isOraclePPTOn_lowerWith_of_fairCoins`: lowers a fair-coin
  network computation over a finite-reply port to `IsOraclePPTOn`.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.exists_of_fixedFinite`: fixed-instance (`#5285`)
  constant-bounded-state `PPTCertificate` for any security-parameter-independent `n`-party
  finite-state, finite-query machine family with dyadic draws and finite imported replies.
* `Cslib.Crypto.Protocols.UC.IdealFunctionality.wordStep_isPPTOn`: strict-PPT certificate for a
  deterministic `IdealFunctionality.wordStep` computable in polynomial time under total decoders.
* `Cslib.Crypto.Protocols.UC.wordStep_pure_of_narrow_isPPT`: fixed-instance strict-PPT certificate
  for a pure finite-state word step under an arbitrary total state decoder that reads its query
  through a finite polynomial-time tag.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Lift certificates for individual finite-state transitions to the actual encoded network
machine, including decoding arbitrary words, the imported-reply prefix bound and state growth. -/
@[expose] def PPTCertificate.ofFiniteNetwork {n : ℕ} {State AQ AR NQ NR : Type}
    [Finite State] [Finite AQ]
    (initial : State) (step : Finset (Fin n) → AQ → State →
      ProbOracleComp (netSpec NQ NR) (AR × State))
    (ideal : WordPort NQ NR) (real : WordPort AQ AR)
    (enc : State ↪ List Bool) (decoder : Decoder enc) (capacity : ℕ)
    (fits : ∀ s, (enc s).length ≤ capacity)
    (lower : ∀ C q s, IsOraclePPTOn (Operation := Unit) encUnary (encProd real.reply enc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit (step C q s))) :
    PPTCertificate (n := n) (fun _ C => { State := State, init := pure initial, handle := step C })
      (WordInterface.net ideal) (WordInterface.net real) where
  codec _ _ := ⟨enc, decoder.decode, decoder.decode_enc⟩
  init := (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits)
    (enc initial)).isPPTOn
  normalize := by
    have _ := decoder.computableInPolyTime
    polytime
  handle := by
    let Call := PPTParam n × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
    have _ := real.queryDecoder.computableInPolyTime
    have _ := decoder.computableInPolyTime
    let tag : Call → Finset (Fin n) × AQ × State :=
      fun x => (x.1.corrupted, real.queryDecoder.decode x.2.1.2, decoder.decode x.2.2)
    let branch : Finset (Fin n) × AQ × State → Call → FunctionOracleComp Unit
        (List Bool × List Bool) :=
      fun ⟨C, q, s⟩ x => (fun r : AR × State => (real.reply r.1, enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net ideal) x.1.replyBound (step C q s)
    have hcases : IsOraclePPTOn encCall (encProd encBits encBits) (fun x => branch (tag x) x) :=
      IsOraclePPTOn.finite_cases
        (tagEncoding := encProd (encFinite (Finset (Fin n))) (encProd real.query enc))
        (tag := tag) (branch := branch) (by polytime [encCall, encHandlerCall, tag])
        (fun ⟨C, q, s⟩ =>
          ((lower C q s).map (f := fun r : AR × State => (real.reply r.1, enc r.2))
            (ComputableInPolyTime.of_eq (encOut := encProd encBits encBits)
              fun _ => rfl)).preprocess
            (input := encCall) (prepare := fun x => x.1.replyBound)
            (by polytime [encCall, encHandlerCall]))
    exact hcases.congr fun _ _ _ _ => rfl
  growth _ _ := capacity
  growth_poly := PolyBounded.const capacity
  preserve _ _ _ _ hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (fits v.2).trans (Nat.le_add_left _ _)

/-- Fixed-instance helper (`#5285`): any fixed `ProbOracleComp I β` with only dyadic private draws
(`AreDyadicDraws`) over a `WordInterface I` whose reply types are all finite lowers to a uniform
strict-oracle-PPT computation in the unary reply-length cap. The output type `β` and query index
type `ι` need not be finite; the runtime is not uniform in the tree `prog` or in `Nat.card (I q)`.
-/
theorem WordInterface.isOraclePPTOn_lowerWith_of_dyadic {ι β : Type} {I : ι → Type}
    [∀ q, Finite (I q)] (iI : WordInterface I) {out : β ↪ List Bool}
    (prog : ProbOracleComp I β) (hprog : AreDyadicDraws prog) :
    IsOraclePPTOn (Operation := iI.Channel) encUnary out
      (fun limit => ProbOracleComp.lowerWith iI limit prog) := by
  induction prog with
  | pure a => exact iI.isOraclePPTOn_lowerWith_pure (lim := id) (.const a)
  | liftBind cmd cont ih =>
    obtain ⟨hcmd, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    cases cmd with
    | inl m =>
      exact (iI.isOraclePPTOn_lowerWith_sampleBind (lim := id)
        (isPPTOn_fixedDyadicDraw encUnary m hcmd)
        (IsOraclePPTOn.finite_cases (tag := Prod.snd) (by polytime) fun v =>
          (ih v (hcont v)).preprocess (by polytime))).congr fun _ _ _ _ => rfl
    | inr req =>
      have hdec : ComputableInPolyTime (fun p : ℕ × List Bool => iI.decodeReply req p.2)
          (encProd encUnary encBits) (encFinite (I req)) :=
        (iI.computable_fixedDecodeReply req).comp (by polytime)
      refine (iI.isOraclePPTOn_lowerWith_queryBind (lim := id) (q := fun _ => req)
        (k := fun _ w => cont (iI.decodeReply req w)) (.const _) (.const _) (by polytime)
        (IsOraclePPTOn.finite_cases hdec fun r =>
          (ih r (hcont r)).preprocess (by polytime))).congr fun _ _ _ _ => ?_
      simp only [iI.decodeReply_reply]
      rfl

/-- Any `ProbOracleComp (netSpec Q R) α` that only samples fair bits (`unifFin 1`) and queries a
finite-reply `WordPort Q R` lowers to a uniform strict-oracle-PPT computation on
`WordInterface.net port`. -/
theorem WordPort.isOraclePPTOn_lowerWith_of_fairCoins {Q R α : Type}
    (port : WordPort Q R) [Finite R] {out : α ↪ List Bool}
    (p : ProbOracleComp (netSpec Q R) α)
    (hp : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) p) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net port) limit p) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_of_dyadic p <| hp.mono fun
    | .inl _, h => h ▸ isDyadicDraw_one
    | .inr _, _ => trivial

/-- Fixed-instance helper (`#5285`): any security-parameter-independent `n`-party machine family
`F : Finset (Fin n) → Machine I E` with finite exported query type `ιE`, finite imported reply types
`I q`, finite (possibly coalition-dependent) state types `(F C).State`, and dyadic private draws in
`init` and `handle` admits a `PPTCertificate` whose encoded states have constant-bounded length.
Exported reply types `E q` and imported query type `ιI` need not be finite. Because dispatch uses
`Decoder.finite` and finite case splits, the certificate is not uniform in `n`, `Nat.card ιE`,
`Nat.card (I q)`, `Nat.card (F C).State`, or the transition trees. -/
theorem PPTCertificate.exists_of_fixedFinite {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type} [Finite ιE] [∀ q, Finite (I q)]
    (F : Finset (Fin n) → Machine I E) [∀ C, Finite (F C).State]
    (iI : WordInterface I) (iE : WordInterface E)
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw (F C).init)
    (hstep : ∀ C q s, AreDyadicDraws (((F C).handle q).run s)) :
    ∃ (cert : PPTCertificate (fun (_ : ℕ) C => F C) iI iE) (B : ℕ),
      ∀ κ C s, ((cert.codec κ C).enc s).length ≤ B := by
  let dec (C : Finset (Fin n)) : Decoder (encFinite (F C).State) :=
    let _ : Nonempty (F C).State := ⟨(F C).init.eval.support_nonempty.some⟩
    Decoder.finite (F C).State
  let cap : ℕ := Finset.univ.sup fun C : Finset (Fin n) => Nat.card (F C).State
  have hfit (C : Finset (Fin n)) (s : (F C).State) : (encFinite (F C).State s).length ≤ cap :=
    (length_encFinite_lt s).le.trans
      (Finset.le_sup (f := fun D : Finset (Fin n) => Nat.card (F D).State) (Finset.mem_univ C))
  let Call := PPTParam n × (iE.Channel × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  let decQ : iE.Channel × List Bool → ιE := fun rq => iE.decodeQuery rq.1 rq.2
  have hcor : ComputableInPolyTime (fun x : Call => x.1.corrupted) encCall
      (encFinite (Finset (Fin n))) := by polytime [encCall, encHandlerCall]
  have hlim : ComputableInPolyTime (fun x : Call => x.1.replyBound) encCall encUnary := by
    polytime [encCall, encHandlerCall]
  have hreq : ComputableInPolyTime (fun x : Call => decQ x.2.1) encCall (encFinite ιE) :=
    iE.computable_fixedDecodeQuery.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hhandle : IsOraclePPTOn encCall (encProd encBits encBits)
      (fun x => wordHandle (fun (_ : ℕ) C => F C) iI iE
        (fun _ C => WordCodec.ofDecoder (dec C)) x.1 x.2.1 x.2.2) := by
    refine IsOraclePPTOn.finite_cases hcor
      (branch := fun C (x : Call) =>
        let q := decQ x.2.1
        (fun r => (iE.reply q r.1, encFinite (F C).State r.2)) <$>
          ProbOracleComp.lowerWith iI x.1.replyBound
            (((F C).handle q).run ((dec C).decode x.2.2))) fun C => ?_
    have hst : ComputableInPolyTime (fun x : Call => (dec C).decode x.2.2)
        encCall (encFinite (F C).State) :=
      (dec C).computableInPolyTime.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    refine IsOraclePPTOn.finite_cases (hreq.prod hst)
      (branch := fun (qs : ιE × (F C).State) (x : Call) =>
        (fun r => (iE.reply qs.1 r.1, encFinite (F C).State r.2)) <$>
          ProbOracleComp.lowerWith iI x.1.replyBound (((F C).handle qs.1).run qs.2))
      fun ⟨q, s⟩ => ?_
    let f := fun r : E q × (F C).State => (iE.reply q r.1, encFinite (F C).State r.2)
    have hmap : AreDyadicDraws (f <$> ((F C).handle q).run s) :=
      (OracleComp.queriesSatisfy_map_iff f _).mpr (hstep C q s)
    exact ((iI.isOraclePPTOn_lowerWith_of_dyadic (out := encProd encBits encBits) _ hmap).preprocess
      hlim).congr fun _ _ _ _ => by
        dsimp only [Function.comp_apply]
        rw [ProbOracleComp.lowerWith_map]
  refine ⟨{
    codec := fun _ C => WordCodec.ofDecoder (dec C)
    init := IsPPTOn.finite_cases (tag := PPTParam.corrupted) (by polytime) fun C =>
      isPPTOn_iff_encoded.mp
        (isPPTOn_fixedDyadic (encPPTParam n) (encFinite (F C).State) (F C).init (hinit C))
    handle := hhandle
    normalize := ComputableInPolyTime.finite_cases
      (tag := fun x : PPTParam n × List Bool => x.1.corrupted) (by polytime) fun C =>
        WordCodec.computable_normalize_ofDecoder (dec C)
    growth := fun _ _ => cap
    growth_poly := .const cap
    preserve := fun p _ _ _ hr => by
      obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (hfit p.corrupted v.2).trans (Nat.le_add_left _ _) }, cap, fun _ C s => hfit C s⟩

/-- Lifting a deterministic transition `stepFn` computable in polynomial time under `port` and
`decSt` yields a uniform strict-PPT `IdealFunctionality.wordStep`. -/
theorem IdealFunctionality.wordStep_isPPTOn {Q R S : Type} {port : WordPort Q R}
    {encSt : S ↪ List Bool} (decSt : Decoder encSt)
    (stepFn : Q × S → R × S) (step : Q → StateT S ProbComp R)
    (hEq : ∀ q s, (step q).run s = pure (stepFn (q, s)))
    (hPoly : ComputableInPolyTime stepFn (encProd port.query encSt) (encProd port.reply encSt)) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port (WordCodec.ofDecoder decSt) step) := by
  have hW : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : R × S => (port.reply r.1, encSt r.2))
          (stepFn (port.queryDecoder.decode p.1, decSt.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (hPoly.comp ((port.queryDecoder.computableInPolyTime.comp (.fst encBits encBits)).prod
      (decSt.computableInPolyTime.comp (.snd encBits encBits)))).of_enc_eq fun _ => rfl
  exact hW.isPPTOn.congr fun _ => by
    dsimp only [IdealFunctionality.wordStep]
    rw [hEq, map_pure]

/-- Fixed-instance helper (`#5285`): a pure finite-state word step is strict PPT under any total
state decoder `decS : Decoder encS` whenever it depends on the query only through a finite tag
`narrowQ q` that is polynomial-time computable from the query word (`hnarrow`, `heq`); a finite
query type takes `narrowQ = unnarrowQ = id`. Because the step table is discharged via
`ComputableInPolyTime.of_finite`, the certificate is not uniform in `Nat.card QT` or `Nat.card S`.
-/
theorem wordStep_pure_of_narrow_isPPT {Q R S QT : Type}
    [Finite S] [Finite QT] {encQT : QT ↪ List Bool} {encS : S ↪ List Bool}
    (port : WordPort Q R) (decS : Decoder encS) (narrowQ : Q → QT) (unnarrowQ : QT → Q)
    (step : Q → S → R × S)
    (hnarrow : ComputableInPolyTime (fun w : List Bool => narrowQ (port.queryDecoder.decode w))
      encBits encQT)
    (heq : ∀ (q : Q) (s : S), step q s = step (unnarrowQ (narrowQ q)) s) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port (WordCodec.ofDecoder decS)
        fun q s => pure (step q s)) :=
  IdealFunctionality.wordStep_isPPTOn decS (fun p => step p.1 p.2) (fun q s => pure (step q s))
    (fun _ _ => rfl)
    (((ComputableInPolyTime.of_finite (encIn := encProd encQT encS)
        (encOut := encProd port.reply encS) fun p : QT × S => step (unnarrowQ p.1) p.2).comp
      ((hnarrow.comp ((ComputableInPolyTime.of_eq (encIn := port.query) (encOut := encBits)
        (f := port.query) fun _ => rfl).comp (.fst _ _))).prod (.snd _ _))).of_enc_eq
      fun ⟨q, s⟩ => by simp only [Function.comp_apply, port.queryDecoder.decode_enc, ← heq])

end Cslib.Crypto.Protocols.UC
