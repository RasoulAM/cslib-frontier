/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT, request-cost, and steady-adversary transport for `embedDummySim`

Lifts uniform strict-PPT certificates (`Adversary.IsPPT`), per-activation request-cost bounds
(`AdversaryRequestCostBounded`), and steady-adversary admissibility (`SteadyAdversaryAdmissible`)
for a two-party dummy-adversary simulator through `Cslib.Crypto.Protocols.UC.embedDummySim` onto
any pair of distinct parties `p0 ≠ p1` in `Fin n` (`n ≥ 1`), including the two-party swap used in
`SwapTransport.lean`, reusing `pairParam`, `remapPartyWord`, and `CertifiedStep.adapt`.

## Main results

* `Cslib.Crypto.Protocols.UC.restrictPairEnv_eq_simulate`,
  `Cslib.Crypto.Protocols.UC.liftRoutedProgram_eq_simulate`: `ProbOracleComp.simulate`
  characterizations of `restrictPairEnv` and `liftRoutedProgram`.
* `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.embedDummySim`: `embedDummySim p0 p1 hne` preserves
  `Adversary.IsPPT` over `WordPort.party inPort` for every fixed `n ≥ 1` and distinct `p0, p1`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.embedDummySim`: `embedDummySim p0 p1 hne`
  preserves `AdversaryRequestCostBounded` over `WordPort.party inPort` for every fixed `n ≥ 1` and
  distinct `p0, p1`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.embedDummySim`: `embedDummySim p0 p1 hne`
  preserves `SteadyAdversaryAdmissible` over `WordPort.party inPort` for every fixed `n ≥ 1` and
  distinct `p0, p1`, scaling outgoing request cost by `2 * n + 1`.

These are original library constructions for strict PPT in this library's static-corruption,
pull-based word-port UC model; `n` is a fixed constant, not a function of the security parameter.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- `restrictPairEnv` expressed via `ProbOracleComp.simulate` over `restrictQuery`. -/
theorem restrictPairEnv_eq_simulate {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (κ : ℕ) (z : List Bool) :
    restrictPairEnv p0 p1 hne Z κ z =
      ProbOracleComp.simulate (restrictQuery p0 p1 hne) (Z κ z) := by
  rw [restrictPairEnv, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · (Z κ z)) (funext fun | .inl _ => rfl | .inr _ => rfl)

/-- `liftRoutedProgram` expressed via `ProbOracleComp.simulate` over `embedRoutedNetQ`. -/
theorem liftRoutedProgram_eq_simulate {n : ℕ} {In Out NQ NR α : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    liftRoutedProgram p0 p1 hne prog = ProbOracleComp.simulate
      (fun q => ProbOracleComp.query (embedRoutedNetQ p0 p1 hne q)) prog := by
  rw [liftRoutedProgram, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => rfl)

section EmbedDummySim

variable {n : ℕ} [NeZero n] {In Out : Type}

/-- Word-level counterpart of `embedRoutedNetQ p0 p1 hne`: maps a two-party routed party query word
to its `n`-party counterpart via `pairEmb`, leaving raw network words (`true :: _`) unchanged. -/
private def embedRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : List Bool :=
  if w.headD false then w
  else
    let q := (WordPort.party (n := 2) inPort).queryDecoder.decode w.tail
    false :: (WordPort.party (n := n) inPort).query (pairEmb p0 p1 hne q.1, q.2)

private theorem computable_embedRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime (embedRoutedWord inPort p0 p1 hne) encBits encBits := by
  have hdec := (WordPort.party (n := 2) inPort).queryDecoder.computableInPolyTime
  have hemb : ComputableInPolyTime (pairEmb p0 p1 hne)
      (encFinEnum (Fin 2)) (encFinEnum (Fin n)) := .of_finite _
  have hparty : ComputableInPolyTime (fun w : List Bool =>
      let q := (WordPort.party (n := 2) inPort).queryDecoder.decode w.tail
      (WordPort.party (n := n) inPort).query (pairEmb p0 p1 hne q.1, q.2)) encBits encBits :=
    ((hemb.comp ((ComputableInPolyTime.fst _ _).comp
        (hdec.comp ComputableInPolyTime.bitsTail))).prod
      ((ComputableInPolyTime.snd _ _).comp
        (hdec.comp ComputableInPolyTime.bitsTail))).encoding_comp
  realize_ppt [embedRoutedWord]

/-- `WordInterface.PortMap` embedding a two-party routed network port onto `(p0, p1)` in `Fin n`. -/
private def embedNetPortMap {NQ NR : Type} (inPort : WordPort In Out) (netOut : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (WordInterface.net ((WordPort.party (n := 2) inPort).sum netOut)).PortMap
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut)) where
  queryMap := embedRoutedNetQ p0 p1 hne
  replyBack _ r := r
  channelMap _ := ()
  wordMap _ := embedRoutedWord inPort p0 p1 hne
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request
    | .inl (j, x) => by
      change embedRoutedWord inPort p0 p1 hne
        (false :: (WordPort.party (n := 2) inPort).query (j, x)) =
        false :: (WordPort.party (n := n) inPort).query (pairEmb p0 p1 hne j, x)
      simp only [embedRoutedWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        (WordPort.party (n := 2) inPort).queryDecoder.decode_enc]
    | .inr _ => rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly :=
    (computable_embedRoutedWord inPort p0 p1 hne).comp (.snd (encFinite Unit) encBits)
  replyMap_poly := .snd (encFinite Unit) encBits

private theorem adapt_embedNetPortMap {NQ NR α : Type} (inPort : WordPort In Out)
    (netOut : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    (embedNetPortMap inPort netOut p0 p1 hne).adapt prog =
      liftRoutedProgram p0 p1 hne prog := by
  rw [WordInterface.PortMap.adapt, liftRoutedProgram, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret]
  refine congrArg (OracleComp.interpret · prog) (funext fun
    | .inl _ => rfl
    | .inr q => by
      change (fun r => r) <$> ProbOracleComp.query (embedRoutedNetQ p0 p1 hne q) =
        queryNet (embedRoutedNetQ p0 p1 hne q)
      simp [queryNet])

/-- Restrict an `n`-party routed network query word to the embedded two-party interface via
`remapPartyWord`, leaving raw network words (`true :: _`) unchanged. -/
private def restrictRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : List Bool :=
  if w.headD false then w else false :: remapPartyWord inPort p0 p1 hne w.tail

private theorem computable_restrictRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime (restrictRoutedWord inPort p0 p1 hne) encBits encBits := by
  have := computable_remapPartyWord inPort p0 p1 hne
  realize_ppt [restrictRoutedWord]

/-- Whether an `n`-party routed query word targets either the raw network or a party in `{p0, p1}`.
-/
private def routedTargetsPair (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : Bool :=
  w.headD false ||
    (pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1).isSome

private theorem computable_routedTargetsPair (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime (routedTargetsPair inPort p0 p1 hne) encBits encBool := by
  have hdec := (WordPort.party (n := n) inPort).queryDecoder.computableInPolyTime
  have hmem : ComputableInPolyTime (fun i : Fin n => (pairIndex p0 p1 hne i).isSome)
      (encFinEnum (Fin n)) encBool := .of_finite _
  have hidx := hmem.comp ((ComputableInPolyTime.fst _ _).comp
    (hdec.comp ComputableInPolyTime.bitsTail))
  realize_ppt [routedTargetsPair]

private theorem decode_restrictRoutedWord_of_some {NQ NR : Type} (inPort : WordPort In Out)
    (netIn : WordPort NQ NR) {p0 p1 : Fin n} {hne : p0 ≠ p1} {w : List Bool} {role : Fin 2}
    (hhead : w.headD false = false)
    (hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1 =
      some role) :
    ((WordPort.party (n := 2) inPort).sum netIn).queryDecoder.decode
        (restrictRoutedWord inPort p0 p1 hne w) =
      .inl (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).2) := by
  simp only [restrictRoutedWord, hhead, Bool.false_eq_true, ↓reduceIte, WordPort.sum,
    Decoder.sum, List.headD_cons, List.tail_cons, decode_remap_party inPort hr]

private theorem embedDummySim_handle_eq {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (cert : PPTCertificate S (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ((WordPort.party inPort).sum netIn)))
    (p : PPTParam n) (w sw : List Bool) :
    let rIn2 := (WordPort.party (n := 2) inPort).sum netIn
    let rInN := (WordPort.party (n := n) inPort).sum netIn
    let rOutN := (WordPort.party (n := n) inPort).sum netOut
    let pp := pairParam p0 p1 hne p
    let c := cert.codec pp.secParam pp.corrupted
    let rw' := restrictRoutedWord inPort p0 p1 hne w
    wordHandle (embedDummySim p0 p1 hne S) (WordInterface.net rOutN) (WordInterface.net rInN)
        (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) p ((), w) sw =
      if routedTargetsPair inPort p0 p1 hne w then
        (fun res => (rIn2.reply res.1, c.enc res.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net rOutN) pp.replyBound
            ((embedNetPortMap inPort netOut p0 p1 hne).adapt
              (((S pp.secParam pp.corrupted).handle (rIn2.queryDecoder.decode rw')).run
                (c.decode sw)))
      else pure (rInN.reply (.inl none), c.enc (c.decode sw)) := by
  intro rIn2 rInN rOutN pp c rw'
  have hparty (hhead : w.headD false = false) :
      rInN.queryDecoder.decode w =
        .inl ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail) := by
    rcases w with _ | ⟨_ | _, _⟩ <;> first | rfl | cases hhead
  cases hhead : w.headD false with
  | true =>
    rcases w with _ | ⟨_ | _, u⟩
    · cases hhead
    · cases hhead
    · simp only [routedTargetsPair, List.headD_cons, Bool.true_or, ↓reduceIte]
      rw [adapt_embedNetPortMap]
      rfl
  | false =>
    simp only [routedTargetsPair, hhead, Bool.false_or]
    cases hr : pairIndex p0 p1 hne
        ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      dsimp only [wordHandle, WordInterface.net]
      rw [hparty hhead]
      simp only [embedDummySim, StateT.run, hr]
      rfl
    | some role =>
      simp only [Option.isSome_some, ↓reduceIte]
      rw [adapt_embedNetPortMap,
        show rIn2.queryDecoder.decode rw' =
            .inl (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).2) from
          decode_restrictRoutedWord_of_some inPort netIn hhead hr]
      dsimp only [wordHandle, WordInterface.net]
      rw [hparty hhead]
      simp only [embedDummySim, StateT.run, hr]
      rfl

private theorem embedDummySim_handle_ppt {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (cert : PPTCertificate S (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ((WordPort.party inPort).sum netIn)))
    (had : CertifiedStep cert (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut))
      (chOut := Unit) (fun p w => cert.growth p (restrictRoutedWord inPort p0 p1 hne w))
      (fun p _ w state =>
        let rIn2 := (WordPort.party (n := 2) inPort).sum netIn
        let rw' := restrictRoutedWord inPort p0 p1 hne w
        (fun res => (rIn2.reply res.1, (cert.codec p.secParam p.corrupted).enc res.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut))
            p.replyBound
            ((embedNetPortMap inPort netOut p0 p1 hne).adapt
              (((S p.secParam p.corrupted).handle (rIn2.queryDecoder.decode rw')).run
                ((cert.codec p.secParam p.corrupted).decode state)))))
    (hnorm : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
        (cert.codec x.1.secParam (pairCorrupt p0 p1 hne x.1.corrupted)).enc
          ((cert.codec x.1.secParam (pairCorrupt p0 p1 hne x.1.corrupted)).decode x.2))
      (encProd (encPPTParam n) encBits) encBits) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (UC.embedDummySim p0 p1 hne S)
        (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut))
        (WordInterface.net ((WordPort.party (n := n) inPort).sum netIn))
        (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 x.2.1 x.2.2) := by
  let rInN := (WordPort.party (n := n) inPort).sum netIn
  let rOutN := (WordPort.party (n := n) inPort).sum netOut
  let E := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hmap : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => (pairParam p0 p1 hne x.1, x.2))
      E (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) :=
    ((computable_pairParam p0 p1 hne).comp (.fst _ _)).prod (.snd _ _)
  have hcond : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
        routedTargetsPair inPort p0 p1 hne x.2.1.2) E encBool :=
    (computable_routedTargetsPair inPort p0 p1 hne).comp (by
      unfold E encHandlerCall
      realize_ppt)
  have hinert : IsOraclePPTOn (Operation := (WordInterface.net rOutN).Channel) E
      (encProd encBits encBits) (fun x =>
        pure (rInN.reply (.inl none),
          (cert.codec x.1.secParam (pairCorrupt p0 p1 hne x.1.corrupted)).enc
            ((cert.codec x.1.secParam (pairCorrupt p0 p1 hne x.1.corrupted)).decode x.2.2))) :=
    ((ComputableInPolyTime.const (rInN.reply (.inl none))).prod
      (hnorm.comp (g := fun x : PPTParam n × (Unit × List Bool) × List Bool => (x.1, x.2.2)) (by
        unfold E encHandlerCall
        realize_ppt))).isOraclePPTOn
  have hbranch := IsOraclePPTOn.finite_cases (tagEncoding := encBool)
    (tag := fun x : PPTParam n × (Unit × List Bool) × List Bool =>
      routedTargetsPair inPort p0 p1 hne x.2.1.2)
    hcond
    (branch := fun b x =>
      let pp := pairParam p0 p1 hne x.1
      let c := cert.codec pp.secParam pp.corrupted
      if b then
        (fun res => (((WordPort.party (n := 2) inPort).sum netIn).reply res.1, c.enc res.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net rOutN) pp.replyBound
            ((embedNetPortMap inPort netOut p0 p1 hne).adapt
              (((S pp.secParam pp.corrupted).handle
                (((WordPort.party (n := 2) inPort).sum netIn).queryDecoder.decode
                  (restrictRoutedWord inPort p0 p1 hne x.2.1.2))).run (c.decode x.2.2)))
      else pure (rInN.reply (.inl none), c.enc (c.decode x.2.2)))
    (fun | true => had.ppt.preprocess hmap | false => hinert)
  exact hbranch.of_eq fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ =>
    (embedDummySim_handle_eq inPort netOut netIn p0 p1 hne cert p w sw).symm

private theorem computable_pair_restrict (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (pairParam p0 p1 hne x.1, restrictRoutedWord inPort p0 p1 hne x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam 2) encBits) := by
  have := computable_pairParam p0 p1 hne
  have := computable_restrictRoutedWord inPort p0 p1 hne
  realize_ppt

private noncomputable def embedDummySimCert {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (cert : PPTCertificate S (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ((WordPort.party inPort).sum netIn))) :
    PPTCertificate (UC.embedDummySim p0 p1 hne S)
      (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ((WordPort.party inPort).sum netIn)) :=
  have hpp := computable_pairParam p0 p1 hne
  have hres := computable_restrictRoutedWord inPort p0 p1 hne
  have had := CertifiedStep.adapt (chOut := Unit) cert (embedNetPortMap inPort netOut p0 p1 hne)
    _root_.id .id' (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => List.length_take_le _ _)
    () (restrictRoutedWord inPort p0 p1 hne) hres fun _ _ => le_rfl
  have hnorm : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      (cert.codec x.1.secParam (pairCorrupt p0 p1 hne x.1.corrupted)).enc
        ((cert.codec x.1.secParam (pairCorrupt p0 p1 hne x.1.corrupted)).decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
    cert.normalize.comp ((hpp.comp (.fst _ _)).prod (.snd _ _))
  { codec := fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)
    init := cert.init.preprocess hpp
    handle := embedDummySim_handle_ppt inPort netOut netIn p0 p1 hne cert had hnorm
    normalize := hnorm
    growth := fun p w =>
      cert.growth (pairParam p0 p1 hne p) (restrictRoutedWord inPort p0 p1 hne w)
    growth_poly :=
      cert.growth_poly.comp (computable_pair_restrict inPort p0 p1 hne).polyBounded_length
    preserve := fun p ⟨⟨⟩, w⟩ s res hmem => by
      rw [embedDummySim_handle_eq inPort netOut netIn p0 p1 hne cert p w] at hmem
      split_ifs at hmem
      · exact had.preserve (pairParam p0 p1 hne p) () w s res hmem
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
        let c := cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)
        have hde : (c.enc (c.decode (c.enc s))).length = (c.enc s).length :=
          congrArg (fun t => (c.enc t).length) (c.decode_enc s)
        exact hde.le.trans (Nat.le_add_right _ _) }

/-- `embedDummySim p0 p1 hne` preserves uniform strict-PPT simulators over `WordPort.party inPort`
for every fixed party count `n ≥ 1` and distinct parties `p0, p1 : Fin n`. -/
theorem Adversary.IsPPT.embedDummySim {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (hS : S.IsPPT ((WordPort.party inPort).sum netOut) ((WordPort.party inPort).sum netIn)) :
    (UC.embedDummySim p0 p1 hne S).IsPPT
      ((WordPort.party inPort).sum netOut) ((WordPort.party inPort).sum netIn) :=
  let ⟨cert⟩ := hS
  ⟨embedDummySimCert inPort netOut netIn p0 p1 hne cert⟩

/-- Lifting a two-party routed network program onto `(p0, p1)` in `Fin n` multiplies its
`requestCost` by at most `2 * n + 1`. -/
private theorem isCostBounded_liftRoutedProgram {NQ NR α : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α} {B : ℕ}
    (h : OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party (n := 2) inPort).sum netOut)).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut)).requestCost
      (liftRoutedProgram p0 p1 hne prog) (B * (2 * n + 1)) := by
  let rN := (WordPort.party (n := n) inPort).sum netOut
  refine (h.mul_of_le (cost' := Sum.elim (fun _ => 0) fun q =>
      (rN.query (embedRoutedNetQ p0 p1 hne q)).length + 1) ?_).interpret ?_
  · rintro (_ | (⟨j, x⟩ | bq))
    · exact Nat.zero_le _
    · have hi : (pairEmb p0 p1 hne j).val < n := (pairEmb p0 p1 hne j).isLt
      have hlen : (rN.query (.inl (pairEmb p0 p1 hne j, x))).length + 1 ≤
          (((WordPort.party (n := 2) inPort).sum netOut).query (.inl (j, x))).length + 1 +
            2 * n := by
        change (false :: encProd (encFinEnum (Fin n)) inPort.query
            (pairEmb p0 p1 hne j, x)).length + 1 ≤
          (false :: encProd (encFinEnum (Fin 2)) inPort.query (j, x)).length + 1 + 2 * n
        enc_len [encFinEnum_fin_apply]
      dsimp only [Sum.elim_inr, WordInterface.requestCost, WordInterface.net, embedRoutedNetQ]
      set L := (((WordPort.party (n := 2) inPort).sum netOut).query (.inl (j, x))).length + 1
      have hL : 1 ≤ L := Nat.succ_pos _
      nlinarith
    · dsimp only [Sum.elim_inr, WordInterface.requestCost, WordInterface.net, embedRoutedNetQ, rN]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · rintro (_ | _)
    · exact .query _
    · exact .query _

private theorem embedDummySim_sends {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    {budget : PPTParam 2 → List Bool → ℕ}
    (hsends : ∀ (p : PPTParam 2) (req : List Bool) (s : (S p.secParam p.corrupted).State),
      OracleComp.IsCostBounded
        (WordInterface.net ((WordPort.party (n := 2) inPort).sum netOut)).requestCost
        (((S p.secParam p.corrupted).handle
          (((WordPort.party (n := 2) inPort).sum netIn).queryDecoder.decode req)).run s)
        (budget p req))
    (p : PPTParam n) (w : List Bool)
    (s : (UC.embedDummySim p0 p1 hne S p.secParam p.corrupted).State) :
    OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut)).requestCost
      (((UC.embedDummySim p0 p1 hne S p.secParam p.corrupted).handle
        (((WordPort.party (n := n) inPort).sum netIn).queryDecoder.decode w)).run s)
      (budget (pairParam p0 p1 hne p) (restrictRoutedWord inPort p0 p1 hne w) * (2 * n + 1)) := by
  cases hhead : w.headD false with
  | true =>
    rcases w with _ | ⟨_ | _, u⟩
    · cases hhead
    · cases hhead
    · have hdecN : ((WordPort.party (n := n) inPort).sum netIn).queryDecoder.decode (true :: u) =
          .inr (netIn.queryDecoder.decode u) := rfl
      have hdec2 : ((WordPort.party (n := 2) inPort).sum netIn).queryDecoder.decode (true :: u) =
          .inr (netIn.queryDecoder.decode u) := rfl
      have hs := hsends (pairParam p0 p1 hne p) (true :: u) s
      rw [hdec2] at hs
      rw [hdecN]
      exact isCostBounded_liftRoutedProgram inPort netOut p0 p1 hne hs
  | false =>
    have hdec : ((WordPort.party (n := n) inPort).sum netIn).queryDecoder.decode w =
        .inl ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail) := by
      rcases w with _ | ⟨_ | _, _⟩ <;> first | rfl | cases hhead
    rw [hdec]
    dsimp only [UC.embedDummySim, StateT.run]
    cases hr : pairIndex p0 p1 hne
        ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1 with
    | none => exact .pure _ _
    | some role =>
      have hs := hsends (pairParam p0 p1 hne p) (restrictRoutedWord inPort p0 p1 hne w) s
      rw [decode_restrictRoutedWord_of_some inPort netIn hhead hr] at hs
      exact isCostBounded_liftRoutedProgram inPort netOut p0 p1 hne hs

/-- `embedDummySim p0 p1 hne` preserves `AdversaryRequestCostBounded` over `WordPort.party inPort`
for every fixed party count `n ≥ 1` and distinct parties `p0, p1 : Fin n`. -/
theorem AdversaryRequestCostBounded.embedDummySim {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (hS : AdversaryRequestCostBounded ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn) S) :
    AdversaryRequestCostBounded ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn) (UC.embedDummySim p0 p1 hne S) := by
  obtain ⟨budget, hbudget, hsends⟩ := hS
  exact ⟨fun p w =>
      budget (pairParam p0 p1 hne p) (restrictRoutedWord inPort p0 p1 hne w) * (2 * n + 1),
    (hbudget.comp (computable_pair_restrict inPort p0 p1 hne).polyBounded_length).mul (.const _),
    embedDummySim_sends inPort netOut netIn p0 p1 hne hsends⟩

/-- `embedDummySim p0 p1 hne` preserves `SteadyAdversaryAdmissible` over `WordPort.party inPort`
for every fixed party count `n ≥ 1` and distinct parties `p0, p1 : Fin n`, scaling outgoing
request cost by `2 * n + 1`. -/
theorem SteadyAdversaryAdmissible.embedDummySim {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (hS : SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn) S) :
    SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn) (UC.embedDummySim p0 p1 hne S) := by
  obtain ⟨⟨cert, hsteady⟩, budget, hbudget, hsends⟩ := hS
  have hb : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      budget (pairParam p0 p1 hne x.1) (restrictRoutedWord inPort p0 p1 hne x.2))
      (encProd (encPPTParam n) encBits) encUnary :=
    hbudget.comp (computable_pair_restrict inPort p0 p1 hne)
  exact ⟨⟨embedDummySimCert inPort netOut netIn p0 p1 hne cert,
      fun p b w => hsteady (pairParam p0 p1 hne p) b (restrictRoutedWord inPort p0 p1 hne w)⟩,
    fun p w => budget (pairParam p0 p1 hne p) (restrictRoutedWord inPort p0 p1 hne w) * (2 * n + 1),
    by realize_ppt, embedDummySim_sends inPort netOut netIn p0 p1 hne hsends⟩

end EmbedDummySim

end Cslib.Crypto.Protocols.UC

end
