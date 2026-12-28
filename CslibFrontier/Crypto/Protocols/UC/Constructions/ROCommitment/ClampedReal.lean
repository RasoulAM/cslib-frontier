/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Clamped Random-Oracle Proxy and Strict-PPT Certificate for `roCommitProtocol`

Defines `Cslib.Crypto.Protocols.UC.roCommitClamped`, a `2 ^ outBits κ`-output-clamped variant of
`Cslib.Crypto.Protocols.UC.roCommitProtocol` backed by `Cslib.Crypto.Protocols.UC.roFixedDyadic` and
`Cslib.Crypto.Protocols.UC.evalClampedRO`, and proves its uniform strict-PPT certificate
`Cslib.Crypto.Protocols.UC.roCommitClamped_isPPT`. This internal helper module is privately
imported by `CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.ExecCut` (#10521); all
state encodings, decoders, single-step `ProbComp` transitions, and intermediate lemmas are private.

## Main definitions

* `Cslib.Crypto.Protocols.UC.evalClampedRO`: clamped random-oracle lookup step.
* `Cslib.Crypto.Protocols.UC.roFixedDyadic`: ideal clamped random-oracle subroutine protocol.
* `Cslib.Crypto.Protocols.UC.roCommitClamped`: clamped hybrid protocol over `roFixedDyadic`.
* `Cslib.Crypto.Protocols.UC.RealSt`: real hybrid protocol state (`CommitterState`,
  `ROReceiverState`, and `RandomOracleState`).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_evalClampedRO`: exact `PMF` formula for `evalClampedRO`.
* `Cslib.Crypto.Protocols.UC.roCommitClamped_isPPT`: uniform strict-PPT certificate for
  `roCommitClamped` on `(fcomPartyPort, roCommitFullNetPort)`.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Clamped RO lookup step returning `0` on any pre-existing out-of-range cache entry. -/
@[expose] public noncomputable def evalClampedRO (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (s : RandomOracleState ROCommitQuery ℕ) :
    ProbComp (ℕ × RandomOracleState ROCommitQuery ℕ) :=
  match s.cache.lookup q with
  | some v => pure (if v < 2 ^ outBits κ then v else 0, s)
  | none => do
    let v ← dyadicSample outBits κ
    pure (v, { s with cache := (q, v) :: s.cache })

/-- Ideal clamped random-oracle subroutine whose lookup step uses `evalClampedRO`. -/
@[expose] public noncomputable def roFixedDyadic (outBits : ℕ → ℕ) :
    Protocol 2 ROCommitQuery ℕ ROCommitQuery ℕ :=
  fun κ _ =>
    { State := RandomOracleState ROCommitQuery ℕ
      init := pure { secParam := κ, cache := [] }
      handle := fun q s =>
        match q with
        | .inl (_, x) =>
          ProbOracleComp.sample ((fun (v, s') => (some v, s')) <$> evalClampedRO outBits κ x s)
        | .inr x => ProbOracleComp.sample (evalClampedRO outBits κ x s) }

/-- Real hybrid commitment protocol composed with the clamped random oracle `roFixedDyadic`. -/
@[expose] public noncomputable def roCommitClamped (saltBits outBits : ℕ → ℕ) :
    Protocol 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR :=
  compose (roCommitHybrid saltBits) (roFixedDyadic outBits)

/-- Combined real hybrid state of `roCommitClamped` across committer, receiver, and RO. -/
public abbrev RealSt :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

/-- Exact `PMF` semantics of `evalClampedRO` on a cache hit or miss. -/
public theorem eval_evalClampedRO (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    (evalClampedRO outBits κ q ro).eval =
      match ro.cache.lookup q with
      | some v => PMF.pure (if v < 2 ^ outBits κ then v else 0, ro)
      | none =>
        (dyadicSample outBits κ).eval.map fun v =>
          (v, { ro with cache := (q, v) :: ro.cache }) := by
  cases h : ro.cache.lookup q with
  | some v => simp only [evalClampedRO, h, ProbComp.eval_pure]
  | none =>
    simp only [evalClampedRO, h, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def]

/-! ### Private state encodings and `fun_prop` certificates -/

private port_equiv commStateEquiv :
    CommitterState ℕ ROCommitQuery ≃ Option (Bool × (ℕ × ROCommitQuery)) where
  | .idle <=> none
  | .committed h o <=> some (false, (h, o))
  | .opened h o <=> some (true, (h, o))

private port_equiv recStateEquiv : ROReceiverState ≃ Option (Bool ⊕ ℕ) where
  | .waiting <=> none
  | .committed h <=> some (.inr h)
  | .opened b <=> some (.inl b)

private def roStateEquiv :
    RandomOracleState ROCommitQuery ℕ ≃ ℕ × List (ROCommitQuery × ℕ) where
  toFun s := (s.secParam, s.cache)
  invFun p := { secParam := p.1, cache := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

private def decROQuery : Decoder encROCommitQuery :=
  Decoder.pair Decoder.bool Decoder.nat

/-- Binary encoding of `CommitterState ℕ ROCommitQuery`: `[]` for `idle`, else `true :: _` framing
the opened flag, binary digest `encNat`, and `encROCommitQuery` opening. -/
private abbrev encComm : CommitterState ℕ ROCommitQuery ↪ List Bool :=
  commStateEquiv.toEmbedding.trans
    (encSilentOption (encProd encBool (encProd encNat encROCommitQuery)))

private def decComm : Decoder encComm :=
  Decoder.mapEquiv
    (Decoder.option (Decoder.pair Decoder.bool (Decoder.pair Decoder.nat decROQuery)))
    commStateEquiv

/-- Binary encoding of `ROReceiverState`: `[]` for `waiting`, `true :: false :: [b]` for `opened b`,
and `true :: true :: encNat h` for `committed h`. -/
private abbrev encRec : ROReceiverState ↪ List Bool :=
  recStateEquiv.toEmbedding.trans (encSilentOption (encSum encBool encNat))

private def decRec : Decoder encRec :=
  Decoder.mapEquiv (Decoder.option (Decoder.sum Decoder.bool Decoder.nat)) recStateEquiv

/-- Binary encoding of `RandomOracleState ROCommitQuery ℕ`: framed binary `secParam` followed by
the unframed `encMemoCache encROCommitQuery encNat` association list. -/
private abbrev encRO : RandomOracleState ROCommitQuery ℕ ↪ List Bool :=
  roStateEquiv.toEmbedding.trans
    (encProd encNat (encMemoCache encROCommitQuery encNat))

private def decRO : Decoder encRO :=
  Decoder.mapEquiv
    (Decoder.pair Decoder.nat (Decoder.list (Decoder.pair decROQuery Decoder.nat)))
    roStateEquiv

/-- Binary encoding of `RealSt`: framed `(encComm, encRec)` pair followed by unframed `encRO`. -/
private abbrev encRealSt : RealSt ↪ List Bool :=
  encProd (encProd encComm encRec) encRO

private def decRealSt : Decoder encRealSt :=
  Decoder.pair (Decoder.pair decComm decRec) decRO

section PrivateCerts

variable {α : Type} {ea : α ↪ List Bool}

@[local fun_prop] private theorem cpt_toROState
    {f : α → RandomOracleState ROCommitQuery ℕ} (hf : ComputableInPolyTime f ea encRO) :
    ComputableInPolyTime (fun x => roStateEquiv (f x)) ea
      (encProd encNat (encMemoCache encROCommitQuery encNat)) :=
  (ComputableInPolyTime.of_eq (f := roStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_roSec
    {f : α → RandomOracleState ROCommitQuery ℕ} (hf : ComputableInPolyTime f ea encRO) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encNat := by
  change ComputableInPolyTime (fun x => (roStateEquiv (f x)).1) ea encNat
  realize_ppt

@[local fun_prop] private theorem cpt_roCache
    {f : α → RandomOracleState ROCommitQuery ℕ} (hf : ComputableInPolyTime f ea encRO) :
    ComputableInPolyTime (fun x => (f x).cache) ea (encMemoCache encROCommitQuery encNat) := by
  change ComputableInPolyTime (fun x => (roStateEquiv (f x)).2) ea _
  realize_ppt

@[local fun_prop] private theorem cpt_roMk
    {fs : α → ℕ} {fc : α → List (ROCommitQuery × ℕ)}
    (hs : ComputableInPolyTime fs ea encNat)
    (hc : ComputableInPolyTime fc ea (encMemoCache encROCommitQuery encNat)) :
    ComputableInPolyTime (fun x => ({ secParam := fs x, cache := fc x } :
      RandomOracleState ROCommitQuery ℕ)) ea encRO :=
  (ComputableInPolyTime.of_eq (f := roStateEquiv.symm) fun _ => rfl).comp (hs.prod hc)

@[local fun_prop] private theorem cpt_toCommState
    {f : α → CommitterState ℕ ROCommitQuery} (hf : ComputableInPolyTime f ea encComm) :
    ComputableInPolyTime (fun x => commStateEquiv (f x)) ea
      (encSilentOption (encProd encBool (encProd encNat encROCommitQuery))) :=
  (ComputableInPolyTime.of_eq (f := commStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_commCommitted
    {fh : α → ℕ} {fo : α → ROCommitQuery}
    (hh : ComputableInPolyTime fh ea encNat)
    (ho : ComputableInPolyTime fo ea encROCommitQuery) :
    ComputableInPolyTime (fun x => CommitterState.committed (fh x) (fo x)) ea encComm :=
  (show ComputableInPolyTime (fun x => some (false, (fh x, fo x))) ea
      (encSilentOption (encProd encBool (encProd encNat encROCommitQuery))) by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_commOpened
    {fh : α → ℕ} {fo : α → ROCommitQuery}
    (hh : ComputableInPolyTime fh ea encNat)
    (ho : ComputableInPolyTime fo ea encROCommitQuery) :
    ComputableInPolyTime (fun x => CommitterState.opened (fh x) (fo x)) ea encComm :=
  (show ComputableInPolyTime (fun x => some (true, (fh x, fo x))) ea
      (encSilentOption (encProd encBool (encProd encNat encROCommitQuery))) by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_toRecState
    {f : α → ROReceiverState} (hf : ComputableInPolyTime f ea encRec) :
    ComputableInPolyTime (fun x => recStateEquiv (f x)) ea
      (encSilentOption (encSum encBool encNat)) :=
  (ComputableInPolyTime.of_eq (f := recStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_recOpened
    {fb : α → Bool} (hb : ComputableInPolyTime fb ea encBool) :
    ComputableInPolyTime (fun x => ROReceiverState.opened (fb x)) ea encRec :=
  (show ComputableInPolyTime (fun x => (some (.inl (fb x)) : Option (Bool ⊕ ℕ))) ea
      (encSilentOption (encSum encBool encNat)) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_recCommitted
    {fh : α → ℕ} (hh : ComputableInPolyTime fh ea encNat) :
    ComputableInPolyTime (fun x => ROReceiverState.committed (fh x)) ea encRec :=
  (show ComputableInPolyTime (fun x => (some (.inr (fh x)) : Option (Bool ⊕ ℕ))) ea
      (encSilentOption (encSum encBool encNat)) by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_rawNetEquiv
    {f : α → ROCommitNetQ} (hf : ComputableInPolyTime f ea roCommitRawNetPort.query) :
    ComputableInPolyTime (fun x => ROCommitNetQ.equivSum (f x)) ea
      (encSum encBool (encSum encNat encROCommitQuery)) :=
  (ComputableInPolyTime.of_eq (f := ROCommitNetQ.equivSum) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_rawCommitMsg
    {f : α → Option ℕ} (hf : ComputableInPolyTime f ea (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => (PlainNetR.commitMsg (f x) : ROCommitNetR))
      ea roCommitRawNetPort.reply :=
  (((ComputableInPolyTime.optionSome _).comp
    (ComputableInPolyTime.sumInl (encSilentOption encNat)
      (encSilentOption encROCommitQuery))).of_enc_eq (fun _ => rfl) :
    ComputableInPolyTime PlainNetR.commitMsg (encSilentOption encNat)
      roCommitRawNetPort.reply).comp hf

@[local fun_prop] private theorem cpt_rawOpenMsg
    {f : α → Option ROCommitQuery}
    (hf : ComputableInPolyTime f ea (encSilentOption encROCommitQuery)) :
    ComputableInPolyTime (fun x => (PlainNetR.openMsg (f x) : ROCommitNetR))
      ea roCommitRawNetPort.reply :=
  (((ComputableInPolyTime.optionSome _).comp
    (ComputableInPolyTime.sumInr (encSilentOption encNat)
      (encSilentOption encROCommitQuery))).of_enc_eq (fun _ => rfl) :
    ComputableInPolyTime PlainNetR.openMsg (encSilentOption encROCommitQuery)
      roCommitRawNetPort.reply).comp hf

@[local fun_prop] private theorem cpt_fin2_mem
    {f : α → Fin 2} {g : α → Finset (Fin 2)}
    (hf : ComputableInPolyTime f ea (encFinite (Fin 2)))
    (hg : ComputableInPolyTime g ea (encFinite (Finset (Fin 2)))) :
    ComputableInPolyTime (fun x => decide (f x ∈ g x)) ea encBool :=
  computable_finset_mem hg hf

@[local fun_prop] private theorem isPPTOn_dyadicSample_local {bits : ℕ → ℕ} {f : α → ℕ}
    (hb : ComputableInPolyTime bits encUnary encUnary)
    (hf : ComputableInPolyTime f ea encUnary) :
    IsPPTOn ea encNat fun a => dyadicSample bits (f a) :=
  (ComputableInPolyTime.sampleBinaryNat (hb.comp hf)).congr fun a =>
    (eval_dyadicSample_eq_sampleBinaryNat bits (f a)).symm

@[local fun_prop] private theorem isPPTOn_evalClampedRO {ob : ℕ → ℕ}
    (hob : ComputableInPolyTime ob encUnary encUnary)
    {fκ : α → ℕ} {fq : α → ROCommitQuery} {fro : α → RandomOracleState ROCommitQuery ℕ}
    (hκ : ComputableInPolyTime fκ ea encUnary)
    (hq : ComputableInPolyTime fq ea encROCommitQuery)
    (hro : ComputableInPolyTime fro ea encRO) :
    IsPPTOn ea (encProd encNat encRO) fun x => evalClampedRO ob (fκ x) (fq x) (fro x) := by
  have hm := IsPPTOn.memoize (compute := fun x _ => dyadicSample ob (fκ x))
    (isPPTOn_dyadicSample_local hob hκ) hq (cpt_roCache hro)
  have _ : ComputableInPolyTime (fun n : ℕ => (encNat n).length) encNat encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq (f := encNat) fun _ => rfl)
  refine (hm.map_with (f := fun x r =>
      (if decide ((encNat r.1).length ≤ ob (fκ x)) then r.1 else 0,
        { fro x with cache := r.2 })) (by realize_ppt)).congr fun x => ?_
  rw [eval_evalClampedRO, ProbComp.eval_map]
  cases hl : (fro x).cache.lookup (fq x) with
  | some v =>
    have hiff : (encNat v).length ≤ ob (fκ x) ↔ v < 2 ^ ob (fκ x) := by
      rw [length_encNat_eq_size, Nat.size_le]
    simp only [Cslib.memoize, hl, ProbComp.eval_pure, PMF.pure_map, decide_eq_true_eq, hiff]
  | none =>
    simp only [Cslib.memoize, hl, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    have hle := length_encNat_le_of_lt_two_pow (ROCommitmentInternal.lt_two_pow_dyadic hv)
    simp only [hle, decide_true, ↓reduceIte]

/-! ### Single-step `ProbComp` semantics and direct `closeEval` bridge -/

private def isCommitCmd (iq : Fin 2 × CommitmentInput) : Bool :=
  match iq.2 with | .commit _ => true | _ => false

private def commitBit (iq : Fin 2 × CommitmentInput) : Bool :=
  match iq.2 with | .commit b => b | _ => false

private noncomputable def clampedROStep (ob : ℕ → ℕ) (κ : ℕ) (rq : ROCommitQuery)
    (comm : CommitterState ℕ ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ)
    (resp : ℕ → ROCommitFullNetR) (recFn : ℕ → ROReceiverState) :
    ProbComp (ROCommitFullNetR × RealSt) :=
  (fun x => (resp x.1, ((comm, recFn x.1), x.2))) <$> evalClampedRO ob κ rq ro

private noncomputable def clampedPartyStep (sb ob : ℕ → ℕ) (p : PPTParam 2)
    (iq : Fin 2 × CommitmentInput) (s : RealSt) : ProbComp (Option CommitmentOutput × RealSt) :=
  let ((comm, recS), ro) := s
  if decide (iq.1 = 0) then
    if decide ((0 : Fin 2) ∈ p.corrupted) then pure (none, s)
    else Option.elim (commStateEquiv comm)
      (if isCommitCmd iq then do
        let r ← dyadicSample sb p.secParam
        let res ← evalClampedRO ob p.secParam (commitBit iq, r) ro
        pure (none, ((.committed res.1 (commitBit iq, r), recS), res.2))
      else pure (none, s))
      (fun t =>
        if !t.1 && decide (iq.2 = .openCom) then pure (none, ((.opened t.2.1 t.2.2, recS), ro))
        else pure (none, s))
  else
    if decide ((1 : Fin 2) ∈ p.corrupted) || !decide (iq.2 = .query) then pure (none, s)
    else Option.elim (recStateEquiv recS) (pure (none, s))
      (Sum.elim (fun b => pure (some (.opened b), s)) (fun _ => pure (some .receipt, s)))

private noncomputable def clampedNetStep (ob : ℕ → ℕ) (p : PPTParam 2)
    (q : ROCommitFullNetQ) (s : RealSt) : ProbComp (ROCommitFullNetR × RealSt) :=
  let ((comm, recS), ro) := s
  Sum.elim
    (fun pq => Sum.elim
      (fun isOpen =>
        if isOpen then
          pure (.inl (.openMsg (Option.elim (commStateEquiv comm) none
            fun t => if t.1 then some t.2.2 else none)), s)
        else
          pure (.inl (.commitMsg (Option.elim (commStateEquiv comm) none
            fun t => some t.2.1)), s))
      (Sum.elim
        (fun h =>
          if decide ((1 : Fin 2) ∈ p.corrupted) then pure (.inl .ack, s)
          else Option.elim (recStateEquiv recS)
            (let ok := decide ((0 : Fin 2) ∈ p.corrupted) ||
               Option.elim (commStateEquiv comm) false fun t => decide (h = t.2.1)
             pure (.inl .ack, ((comm, if ok then .committed h else .waiting), ro)))
            (fun _ => pure (.inl .ack, s)))
        (fun o =>
          if decide ((1 : Fin 2) ∈ p.corrupted) then pure (.inl .ack, s)
          else Option.elim (recStateEquiv recS) (pure (.inl .ack, s))
            (Sum.elim (fun _ => pure (.inl .ack, s)) fun h =>
              let ok := decide ((0 : Fin 2) ∈ p.corrupted) ||
                Option.elim (commStateEquiv comm) false fun t => t.1 && decide (o = t.2.2)
              if ok then
                clampedROStep ob p.secParam o comm ro (fun _ => .inl .ack)
                  (fun v => if decide (v = h) then .opened o.1 else .committed h)
              else pure (.inl .ack, s))))
      (ROCommitNetQ.equivSum pq))
    (Sum.elim
      (fun irq =>
        if decide (irq.1 ∈ p.corrupted) then
          clampedROStep ob p.secParam irq.2 comm ro (fun v => .inr (.inl (some v))) (fun _ => recS)
        else pure (.inr (.inl none), s))
      (fun rq =>
        clampedROStep ob p.secParam rq comm ro (fun v => .inr (.inr v)) (fun _ => recS)))
    q

private theorem closeEval_roFixed_inl (ob : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (rq : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval (((roFixedDyadic ob κ C).handle (.inl (i, rq))).run ro) =
      (evalClampedRO ob κ rq ro).eval.map fun x => (some x.1, x.2) :=
  (Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)

private abbrev HybSt := CommitterState ℕ ROCommitQuery × ROReceiverState

private abbrev ROSt := RandomOracleState ROCommitQuery ℕ

private theorem closeEval_routed_roFixed_lift {β : Type} (ob : ℕ → ℕ) (p : PPTParam 2)
    (prog : ProbOracleComp (partySpec 2 ROCommitQuery ℕ) β) (ro : ROSt) :
    Machine.closeEval
        ((corruptRouter p.corrupted (roFixedDyadic ob p.secParam p.corrupted)).runFrom
          (liftParty (NetQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery) (NetR := RoutedNetR ℕ ℕ)
            prog) ro) =
      ProbOracleComp.runWith (fun q t =>
        if q.1 ∈ p.corrupted then PMF.pure (none, t)
        else (evalClampedRO ob p.secParam q.2 t).eval.map fun z => (some z.1, z.2)) prog ro := by
  refine (closeEval_runFrom_liftParty
    (corruptRouter p.corrupted (roFixedDyadic ob p.secParam p.corrupted)) prog ro).trans ?_
  congr 1
  funext ⟨j, rq⟩ t
  refine (closeEval_corruptRouter_inl p.corrupted
    (roFixedDyadic ob p.secParam p.corrupted) j rq t).trans ?_
  split_ifs
  · rfl
  · exact closeEval_roFixed_inl ob p.secParam p.corrupted j rq t

private theorem closeEval_roCommitClamped_inl (sb ob : ℕ → ℕ) (p : PPTParam 2)
    (iq : Fin 2 × CommitmentInput) (s : RealSt) :
    Machine.closeEval
        (((roCommitClamped sb ob p.secParam p.corrupted).handle (.inl iq)).run s) =
      (clampedPartyStep sb ob p iq s).eval := by
  rcases iq with ⟨i, x⟩
  rcases s with ⟨⟨comm, recS⟩, ro⟩
  let M := roCommitHybrid sb p.secParam p.corrupted
  let R := roFixedDyadic ob p.secParam p.corrupted
  let st : M.State := (comm, recS)
  refine (Machine.closeEval_comp_handle (hybridWrap M) (corruptRouter p.corrupted R)
    (.inl (i, x)) st ro).trans ?_
  rw [hybridWrap_handle_inl]
  refine (congrArg
    (PMF.map fun z : (Option CommitmentOutput × HybSt) × ROSt => (z.1.1, (z.1.2, z.2)))
    (closeEval_routed_roFixed_lift (β := Option CommitmentOutput × HybSt) ob p
      ((M.handle (.inl (i, x))).run st) ro)).trans ?_
  dsimp only [M, st]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp [roCommitHybrid, clampedPartyStep, StateT.run, h0, ProbOracleComp.runWith_pure,
        ProbComp.eval_pure, PMF.pure_map]
    · cases x <;> cases comm <;>
        simp [roCommitHybrid, clampedPartyStep, commStateEquiv, isCommitCmd, commitBit,
          StateT.run, h0, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.map, PMF.bind_bind, PMF.pure_bind,
          ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_def]
  · by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp [roCommitHybrid, clampedPartyStep, StateT.run, hi0, h1, ProbOracleComp.runWith_pure,
        ProbComp.eval_pure, PMF.pure_map]
    · cases x <;> cases recS <;>
        simp [roCommitHybrid, clampedPartyStep, recStateEquiv, StateT.run, hi0, h1,
          ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]

private theorem closeEval_roCommitClamped_inr (sb ob : ℕ → ℕ) (p : PPTParam 2)
    (q : ROCommitFullNetQ) (s : RealSt) :
    Machine.closeEval
        (((roCommitClamped sb ob p.secParam p.corrupted).handle (.inr q)).run s) =
      (clampedNetStep ob p q s).eval := by
  rcases s with ⟨⟨comm, recS⟩, ro⟩
  let M := roCommitHybrid sb p.secParam p.corrupted
  let R := roFixedDyadic ob p.secParam p.corrupted
  let st : M.State := (comm, recS)
  let sR : R.State := ro
  let assoc (z : (ROCommitFullNetR × HybSt) × ROSt) : ROCommitFullNetR × RealSt :=
    (z.1.1, (z.1.2, z.2))
  refine (Machine.closeEval_comp_handle (hybridWrap M) (corruptRouter p.corrupted R)
    (.inr q) st sR).trans ?_
  rcases q with pq | sq
  · rw [hybridWrap_handle_inr_inl]
    let liftF (z : (ROCommitNetR × HybSt) × ROSt) : (ROCommitFullNetR × HybSt) × ROSt :=
      ((.inl z.1.1, z.1.2), z.2)
    refine (congrArg (PMF.map assoc)
      ((congrArg Machine.closeEval (Machine.runFrom_map (corruptRouter p.corrupted R) _ _ sR)).trans
        ((Machine.closeEval_map _ _).trans (congrArg (PMF.map liftF)
          (closeEval_routed_roFixed_lift (β := ROCommitNetR × HybSt) ob p
            ((M.handle (.inr pq)).run st) ro))))).trans ?_
    dsimp only [M, st, assoc, liftF]
    cases pq with
    | readCommit | readOpen =>
      cases comm <;> simp [roCommitHybrid, clampedNetStep, ROCommitNetQ.equivSum, commStateEquiv,
        StateT.run, ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]
    | deliverCommit _ | deliverOpen _ =>
      by_cases h1 : (1 : Fin 2) ∈ p.corrupted
      · simp [roCommitHybrid, clampedNetStep, ROCommitNetQ.equivSum, StateT.run, h1,
          ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]
      · cases recS <;> by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> cases comm <;>
          simp only [roCommitHybrid, clampedNetStep, clampedROStep, ROCommitNetQ.equivSum,
            commStateEquiv, recStateEquiv, Equiv.coe_fn_mk, StateT.run, h1, h0, decide_true,
            decide_false, Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.true_and,
            Bool.false_and, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
            decide_eq_true_eq, ↓reduceIte] <;> (try split_ifs) <;>
          simp [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query, h1,
            ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def]
  · rw [hybridWrap_handle_inr_inr]
    let subF (z : RoutedNetR ℕ ℕ × ROSt) : (ROCommitFullNetR × HybSt) × ROSt :=
      ((.inr z.1, (comm, recS)), z.2)
    refine (congrArg (PMF.map assoc) ((congrArg Machine.closeEval
      ((Machine.runFrom_map (corruptRouter p.corrupted R) _ _ sR).trans
        (congrArg _ (Machine.runFrom_query (corruptRouter p.corrupted R) (.inr sq) sR)))).trans
      (Machine.closeEval_map subF _))).trans ?_
    let wrap (d : PMF (RoutedNetR ℕ ℕ × ROSt)) := PMF.map assoc (PMF.map subF d)
    rcases sq with ⟨i, rq⟩ | rq
    · by_cases hi : i ∈ p.corrupted
      · refine (congrArg wrap ((closeEval_corruptRouter_inr_inl_mem p.corrupted R hi rq sR).trans
          (congrArg (PMF.map fun z : Option ℕ × ROSt => (Sum.inl z.1, z.2))
            (closeEval_roFixed_inl ob p.secParam p.corrupted i rq ro)))).trans ?_
        simp [wrap, clampedNetStep, clampedROStep, hi, ProbComp.eval_map, PMF.map_comp,
          Function.comp_def, assoc, subF]
      · refine (congrArg wrap ((closeEval_corruptRouter_inr_inl_notMem p.corrupted R hi rq sR).trans
          (rfl : _ = PMF.pure (α := RoutedNetR ℕ ℕ × ROSt) (.inl none, ro)))).trans ?_
        simp [wrap, clampedNetStep, hi, ProbComp.eval_pure, PMF.pure_map, assoc, subF]
    · refine (congrArg wrap ((closeEval_corruptRouter_inr_inr p.corrupted R rq sR).trans
        (congrArg (PMF.map fun z : ℕ × ROSt => (Sum.inr z.1, z.2))
          (Machine.closeEval_sample (evalClampedRO ob p.secParam rq ro))))).trans ?_
      simp [wrap, clampedNetStep, clampedROStep, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
        assoc, subF]

/-! ### Stepwise encoded-state length preservation -/

private theorem length_encRealSt (c : CommitterState ℕ ROCommitQuery) (r : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    (encRealSt ((c, r), ro)).length =
      4 * (encComm c).length + 2 * (encRec r).length + (encRO ro).length + 3 := by
  enc_len [encRealSt]

private theorem support_evalClampedRO (ob : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (ro : RandomOracleState ROCommitQuery ℕ) {v : ℕ}
    {ro' : RandomOracleState ROCommitQuery ℕ}
    (hv : (v, ro') ∈ (evalClampedRO ob κ q ro).eval.support) :
    v < 2 ^ ob κ ∧ (encRO ro').length ≤
      (encRO ro).length + 4 * (encNat q.2).length + 2 * ob κ + 15 := by
  rw [eval_evalClampedRO] at hv
  cases hl : ro.cache.lookup q with
  | some u =>
    simp only [hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨?_, by omega⟩
    split_ifs with hlt
    · exact hlt
    · exact Nat.two_pow_pos _
  | none =>
    simp only [hl, PMF.mem_support_map_iff, Prod.mk.injEq] at hv
    obtain ⟨w, hw, rfl, rfl⟩ := hv
    have hlt := ROCommitmentInternal.lt_two_pow_dyadic hw
    have hlen := length_encNat_le_of_lt_two_pow hlt
    have hro : (encRO { ro with cache := (q, w) :: ro.cache }).length ≤
        (encRO ro).length + 4 * (encROCommitQuery q).length + 2 * (encNat w).length + 3 := by
      change (encProd encNat (encList (encProd encROCommitQuery encNat))
        (ro.secParam, (q, w) :: ro.cache)).length ≤
        (encProd encNat (encList (encProd encROCommitQuery encNat))
          (ro.secParam, ro.cache)).length +
          4 * (encROCommitQuery q).length + 2 * (encNat w).length + 3
      enc_len [encROCommitQuery]
    have hql := length_encROCommitQuery q
    exact ⟨hlt, by omega⟩

private abbrev reqLen (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ) : ℕ :=
  ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length

private theorem preserve_of_pure {α : Type} {s s' : RealSt} {r r₀ : α} {B : ℕ}
    (hmem : (r, s') ∈ (pure (r₀, s) : ProbComp (α × RealSt)).eval.support) :
    (encRealSt s').length ≤ (encRealSt s).length + B := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
  rw [hmem.2]
  exact Nat.le_add_right _ _

private theorem preserve_clampedROStep {sb ob : ℕ → ℕ} {p : PPTParam 2}
    {comm : CommitterState ℕ ROCommitQuery} {rec0 : ROReceiverState}
    {ro0 : RandomOracleState ROCommitQuery ℕ} {rq : ROCommitQuery}
    {q : ROCommitFullNetQ} {resp : ℕ → ROCommitFullNetR} {recFn : ℕ → ROReceiverState}
    {r : ROCommitFullNetR} {s' : RealSt}
    (hq : (encNat rq.2).length ≤ (roCommitRealNetPort.query (.inr q)).length)
    (hrec : ∀ v, (encRec (recFn v)).length ≤ (encRec rec0).length + 6)
    (hmem : (r, s') ∈ (clampedROStep ob p.secParam rq comm ro0 resp recFn).eval.support) :
    (encRealSt s').length ≤ (encRealSt ((comm, rec0), ro0)).length +
      (4 * reqLen (.inr q) + 10 * (sb p.secParam + ob p.secParam) + 80) := by
  rw [clampedROStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨v, ro'⟩, hro', hmk⟩ := hmem
  dsimp only at hmk
  obtain ⟨-, rfl⟩ := Prod.mk.inj hmk
  have ⟨_, hro_len⟩ := support_evalClampedRO ob p.secParam rq ro0 hro'
  have hreal : (roCommitRealNetPort.query (.inr q)).length = reqLen (.inr q) + 1 := rfl
  have hrv := hrec v
  rw [length_encRealSt, length_encRealSt]
  omega

private theorem roCommitClamped_preserve {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ) (s s' : RealSt)
    (r : protocolSpec 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR q)
    (hmem : (r, s') ∈ (Machine.closeEval
      (((roCommitClamped sb ob p.secParam p.corrupted).handle q).run s)).support) :
    (encRealSt s').length ≤ (encRealSt s).length +
      (4 * reqLen q + 10 * (sb p.secParam + ob p.secParam) + 80) := by
  rcases s with ⟨⟨comm, recS⟩, ro⟩
  rcases q with ⟨i, x⟩ | q
  · have hm : ((r : Option CommitmentOutput), s') ∈
        (clampedPartyStep sb ob p (i, x) _).eval.support :=
      closeEval_roCommitClamped_inl sb ob p (i, x) ((comm, recS), ro) ▸ hmem
    by_cases hi0 : i = 0
    · subst hi0
      cases comm <;> simp only [clampedPartyStep, decide_true, ↓reduceIte, commStateEquiv,
        Equiv.coe_fn_mk, Option.elim_none, Option.elim_some] at hm <;>
        split_ifs at hm <;> try exact preserve_of_pure hm
      · supp_cases hm with ⟨salt, hsalt, ⟨hval, ro'⟩, hro', -, rfl⟩
        have ⟨hlt_h, hro_len⟩ := support_evalClampedRO ob p.secParam _ ro hro'
        have hh := length_encNat_le_of_lt_two_pow hlt_h
        have hs := length_encNat_le_of_lt_two_pow (ROCommitmentInternal.lt_two_pow_dyadic hsalt)
        dsimp only at hro_len ⊢
        rw [length_encRealSt, length_encRealSt]
        generalize (encRO ro').length = lr', (encRO ro).length = lr at hro_len ⊢
        enc_len [encComm, commStateEquiv, encROCommitQuery, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
      · supp_cases hm with ⟨-, rfl⟩
        exact Nat.le_add_right _ _
    · cases recS <;> simp only [clampedPartyStep, hi0, decide_false, Bool.false_eq_true,
        ↓reduceIte, recStateEquiv, Equiv.coe_fn_mk, Option.elim_none, Option.elim_some,
        Sum.elim_inl, Sum.elim_inr] at hm <;> split_ifs at hm <;> exact preserve_of_pure hm
  · have hm : ((r : ROCommitFullNetR), s') ∈ (clampedNetStep ob p q _).eval.support :=
      closeEval_roCommitClamped_inr sb ob p q ((comm, recS), ro) ▸ hmem
    rcases q with (pq | (⟨i, rq⟩ | rq)) <;>
      dsimp only [clampedNetStep, Sum.elim_inl, Sum.elim_inr] at hm
    · rcases pq with _ | _ | h | o <;> cases recS <;>
        simp only [ROCommitNetQ.equivSum, recStateEquiv, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some] at hm <;>
        split_ifs at hm <;> try exact preserve_of_pure hm
      · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        have hreq : (encNat h).length ≤ reqLen (.inr (.inl (.deliverCommit h))) + 1 :=
          length_encNat_le_roCommitRealNetPort_deliverCommit h
        rw [hm.2, length_encRealSt, length_encRealSt]
        enc_len [encRec, recStateEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.coe_fn_mk]
      · refine preserve_clampedROStep (length_encNat_le_roCommitRealNetPort_deliverOpen o)
          (fun _ => by
            split_ifs
            · enc_len [encRec, recStateEquiv, Function.Embedding.trans_apply,
                Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
            · exact Nat.le_add_right _ _) hm
    · split_ifs at hm
      · exact preserve_clampedROStep (length_encNat_le_roCommitRealNetPort_roParty i rq)
          (fun _ => Nat.le_add_right _ _) hm
      · exact preserve_of_pure hm
    · exact preserve_clampedROStep (length_encNat_le_roCommitRealNetPort_roBack rq)
        (fun _ => Nat.le_add_right _ _) hm

/-! ### Strict-PPT certificate for `roCommitClamped` -/

private theorem isPPTOn_clampedPartyStep {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encPPTParam 2) (encProd fcomPartyPort.query encRealSt))
      (encProd fcomPartyPort.reply encRealSt)
      fun x => clampedPartyStep sb ob x.1 x.2.1 x.2.2 := by
  obtain ⟨_, _⟩ := hp
  have : Finite CommitmentInput := finite_commitmentInput
  realize_ppt [clampedPartyStep]

private theorem isPPTOn_clampedNetStep {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encPPTParam 2) (encProd roCommitFullNetPort.query encRealSt))
      (encProd roCommitFullNetPort.reply encRealSt)
      fun x => clampedNetStep ob x.1 x.2.1 x.2.2 := by
  have := hp.outBits_poly
  have _ : ComputableInPolyTime (id : Fin 2 → Fin 2) (encFinEnum (Fin 2)) (encFinite (Fin 2)) :=
    .of_finite id
  unfold roCommitFullNetPort roIdealNetPort roPartyPort roQueryPort WordPort.sum WordPort.party
  realize_ppt [clampedNetStep, clampedROStep]

private theorem isPPTOn_portStep {Q R : Type} (port : WordPort Q R)
    {step : PPTParam 2 → Q → RealSt → ProbComp (R × RealSt)}
    (hstep : IsPPTOn (encProd (encPPTParam 2) (encProd port.query encRealSt))
      (encProd port.reply encRealSt) fun x => step x.1 x.2.1 x.2.2) :
    let iP := WordInterface.protocol fcomPartyPort roCommitFullNetPort
    IsPPTOn (encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits)
      (encProd encBits encBits)
      fun x => (fun res => (port.reply res.1, encRealSt res.2)) <$>
        step x.1 (port.queryDecoder.decode x.2.1.2) (decRealSt.decode x.2.2) := by
  intro iP
  have _ := port.queryDecoder.computableInPolyTime
  have _ := decRealSt.computableInPolyTime
  exact (hstep.preprocess
    (prepare := fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
      (x.1, (port.queryDecoder.decode x.2.1.2, decRealSt.decode x.2.2)))
    (by realize_ppt)).map (ComputableInPolyTime.of_eq fun _ => rfl)

private theorem runWith_portStep_eq {Q R State : Type} (port : WordPort Q R)
    {step : ProbComp (R × RealSt)} {prog : ProbOracleComp OracleSpec.empty (R × RealSt)}
    (h : Machine.closeEval prog = step.eval) (t : State) :
    PMF.map (fun x => (x, t)) (((fun res => (port.reply res.1, encRealSt res.2)) <$> step).eval) =
      PMF.map (Prod.map (fun res => (port.reply res.1, encRealSt res.2)) id ∘ fun a => (a, t))
        (Machine.closeEval prog) := by
  rw [ProbComp.eval_map, PMF.map_comp, h]
  rfl

private noncomputable def roClampedGrowth (saltBits outBits : ℕ → ℕ)
    (p : PPTParam 2) (w : List Bool) : ℕ :=
  4 * (fcomPartyPort.query (fcomPartyPort.queryDecoder.decode w)).length +
    4 * (roCommitFullNetPort.query (roCommitFullNetPort.queryDecoder.decode w)).length +
    10 * (saltBits p.secParam + outBits p.secParam) + 80

/-- `roCommitClamped saltBits outBits` is uniform strict PPT over `fcomPartyPort` and
`roCommitFullNetPort` whenever `saltBits` and `outBits` are unary polynomial-time computable. -/
public theorem roCommitClamped_isPPT {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    (roCommitClamped saltBits outBits).IsPPT fcomPartyPort roCommitFullNetPort := by
  let iP := WordInterface.protocol fcomPartyPort roCommitFullNetPort
  have ⟨_, _⟩ := hp
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder decRealSt
    init := (by realize_ppt : ComputableInPolyTime (fun p : PPTParam 2 =>
      (((.idle, .waiting), { secParam := p.secParam, cache := [] }) : RealSt))
      (encPPTParam 2) encRealSt).encoding_comp.isPPTOn
    handle := ((IsPPTOn.cond
      (condition := fun x => Sum.elim (fun _ => true) (fun _ => false) x.2.1.1) (by realize_ppt)
      (isPPTOn_portStep fcomPartyPort (isPPTOn_clampedPartyStep hp))
      (isPPTOn_portStep roCommitFullNetPort (isPPTOn_clampedNetStep hp))).isOraclePPTOn).congr
      fun ⟨p, ⟨ch, req⟩, state⟩ _ _ t => by
        rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
          simp only [wordHandle, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
            runWith_lowerWith_empty, PMF.map_comp]
        · exact runWith_portStep_eq fcomPartyPort (closeEval_roCommitClamped_inl ..) t
        · exact runWith_portStep_eq roCommitFullNetPort (closeEval_roCommitClamped_inr ..) t
    normalize := WordCodec.computable_normalize_ofDecoder decRealSt
    growth := roClampedGrowth saltBits outBits
    growth_poly := (by realize_ppt [roClampedGrowth] : ComputableInPolyTime
      (fun z : PPTParam 2 × List Bool => roClampedGrowth saltBits outBits z.1 z.2)
      (encProd (encPPTParam 2) encBits) encUnary).polyBounded_length.mono fun _ => by simp
    preserve := fun p ⟨ch, w⟩ (s : RealSt) _ hres => by
      obtain ⟨⟨r, s'⟩, hrs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain ⟨_, _, _, _, hrun⟩ :=
        (ProbOracleComp.mem_support_iff_exists (hne := fun q => q.1.elim)).mp hrs
      rw [← ProbOracleComp.runWith_eq_run_interpret, runWith_lowerWith_empty,
        PMF.mem_support_map_iff] at hrun
      obtain ⟨y, hy, hmk⟩ := hrun
      have hle := roCommitClamped_preserve p (iP.decodeQuery ch w)
        (decRealSt.decode (encRealSt s)) s' r ((Prod.mk.inj hmk).1 ▸ hy)
      rw [decRealSt.decode_enc] at hle
      have hq : reqLen (iP.decodeQuery ch w) ≤
          (fcomPartyPort.query (fcomPartyPort.queryDecoder.decode w)).length +
            (roCommitFullNetPort.query (roCommitFullNetPort.queryDecoder.decode w)).length := by
        rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
        · exact Nat.le_add_right _ _
        · exact Nat.le_add_left _ _
      dsimp only [roClampedGrowth]
      omega }⟩

end PrivateCerts

end Cslib.Crypto.Protocols.UC
