/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SplitSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certificates for callers that run one side internally

Word-level counterpart of `CslibFrontier/Crypto/Protocols/UC/Impossibility/SplitSession.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.absorbRight`: running a closed strict-PPT machine
  internally keeps a strict-PPT certificate.
* `Cslib.Crypto.Protocols.UC.Machine.isOraclePPTOn_lowerWith_swapProgram`: exchanging the two
  interfaces of a strict-PPT program.
* `Cslib.Crypto.Protocols.UC.Machine.isCostBounded_link_absorbRight`: the absorbed machine adds
  nothing to the external cost of the caller.
* `Cslib.Crypto.Protocols.UC.Machine.isCostBounded_swapProgram`: exchanging the interfaces keeps the
  external cost.
* `Cslib.Crypto.Protocols.UC.Machine.isPPT_finalState_of_reachable`: a strict-PPT caller run against
  a closed strict-PPT machine, returning a polynomial-time function of the machine's final state.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

variable {n : ℕ} {ι₁ ι₂ : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}

/-! ### Absorbing a certified closed machine -/

/-- The unique port map out of the empty interface. -/
private def emptyPortMap (iK : WordInterface E₁) :
    WordInterface.PortMap WordInterface.empty iK where
  queryMap q := q.elim
  replyBack q := q.elim
  channelMap c := c.elim
  wordMap c := c.elim
  replyMap c := c.elim
  channelMap_channel q := q.elim
  wordMap_request q := q.elim
  decodeReply_replyMap q := q.elim
  wordMap_poly := ComputableInPolyTime.of_eq fun x => x.1.elim
  replyMap_poly := ComputableInPolyTime.of_eq fun x => x.1.elim

private theorem adapt_emptyPortMap {α : Type} (iK : WordInterface E₁)
    (program : ProbOracleComp OracleSpec.empty α) :
    (emptyPortMap iK).adapt program = ProbOracleComp.sample (Machine.closeProgram program) := by
  unfold WordInterface.PortMap.adapt
  induction program using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.simulate_bind, Machine.closeProgram_bind,
      ProbOracleComp.sample_bind]
    rcases q with k | q
    · change ProbOracleComp.simulate _ (ProbOracleComp.sample (ProbComp.unifFin k)) >>= _ =
        ProbOracleComp.sample (Machine.closeProgram
          (ProbOracleComp.sample (ProbComp.unifFin k))) >>= _
      rw [ProbOracleComp.simulate_sample, Machine.closeProgram_sample]
      exact bind_congr ih
    · exact q.elim

/-- Running a closed strict-PPT machine internally keeps a strict-PPT certificate. -/
theorem Machine.IsPPTFamily.absorbRight {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E₂}
    {i₁ : WordInterface E₁} {i₂ : WordInterface E₂}
    (h : Machine.IsPPTFamily M WordInterface.empty i₂) :
    Machine.IsPPTFamily (fun κ C => (M κ C).absorbRight E₁) i₁ (i₁.sum i₂) := by
  obtain ⟨cert⟩ := h
  have hstep : CertifiedStep cert i₁ (chOut := (i₁.sum i₂).Channel) cert.growth
      (fun p ch w state => wordHandle (fun κ C => (M κ C).absorbRight E₁) i₁ (i₁.sum i₂) cert.codec
        p (ch, w) state) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with c₁ | c₂
    · refine (CertifiedStep.forward cert i₁ c₁ _root_.id ComputableInPolyTime.id').congr
        fun p _ w state => ?_
      simp only [wordHandle, WordInterface.sum, Machine.absorbRight, StateT.run, StateT.lift,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, bind_pure_comp]
      rfl
    · refine (CertifiedStep.adapt cert (emptyPortMap i₁) _root_.id ComputableInPolyTime.id'
          (fun _ => rfl) (fun _ => rfl) (fun _ c => c.elim) c₂ _root_.id
          ComputableInPolyTime.id'
          (fun _ _ => le_rfl)).congr fun p _ w state => ?_
      rw [adapt_emptyPortMap]
      rfl
  exact ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := cert.growth
    growth_poly := cert.growth_poly
    handle := hstep.ppt
    preserve := fun p req => hstep.preserve p req.1 req.2 }⟩

/-! ### Exchanging the interfaces -/

private def swapPortMap (i₁ : WordInterface E₁) (i₂ : WordInterface E₂) :
    WordInterface.PortMap (i₁.sum i₂) (i₂.sum i₁) where
  queryMap
    | .inl q => .inr q
    | .inr q => .inl q
  replyBack
    | .inl _, r => r
    | .inr _, r => r
  channelMap := Sum.swap
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel q := by cases q <;> rfl
  wordMap_request q := by cases q <;> rfl
  decodeReply_replyMap q _ := by cases q <;> rfl
  wordMap_poly := ComputableInPolyTime.snd _ _
  replyMap_poly := ComputableInPolyTime.snd _ _

/-- Exchanging the two interfaces of a strict-PPT program keeps it strict PPT. -/
theorem Machine.isOraclePPTOn_lowerWith_swapProgram {α β : Type} {i₁ : WordInterface E₁}
    {i₂ : WordInterface E₂} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → ProbOracleComp (E₁ ⊕ₒ E₂) β} {r : α → ℕ}
    (hprogram : IsOraclePPTOn (Operation := (i₁.sum i₂).Channel) input output
      fun a => ProbOracleComp.lowerWith (i₁.sum i₂) (r a) (program a))
    (hr : ComputableInPolyTime r input encUnary) :
    IsOraclePPTOn (Operation := (i₂.sum i₁).Channel) input output
      fun a => ProbOracleComp.lowerWith (i₂.sum i₁) (r a) (Machine.swapProgram (program a)) := by
  refine (WordInterface.isOraclePPTOn_lowerWith_adapt (swapPortMap i₁ i₂) hprogram hr
    fun a c w => List.length_take_le _ _).of_eq fun a => ?_
  refine congrArg _ (congrArg (ProbOracleComp.simulate · (program a)) (funext fun q => ?_))
  rcases q with q | q <;> exact id_map _

/-! ### Costs of external calls -/

/-- Absorbing a machine does not increase the external cost of its caller: private samples are free,
queries to the absorbed machine disappear, and all other queries are forwarded unchanged. -/
theorem Machine.isCostBounded_link_absorbRight {α : Type} {c₁ : ι₁ → ℕ} {c : ι₁ ⊕ ι₂ → ℕ}
    (hc : ∀ q, c₁ q ≤ c (.inl q)) (M : Machine OracleSpec.empty E₂)
    {program : ProbOracleComp (E₁ ⊕ₒ E₂) α} {B : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) program B) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₁) ((M.absorbRight E₁).link program) B := by
  have hsample {β : Type} (p : ProbComp β) (m : ℕ) : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) c₁) (ProbOracleComp.sample (spec := E₁) p) m :=
    (ProbOracleComp.isCostBounded_sample (spec := E₁) c₁ p).mono (Nat.zero_le m)
  refine ((hsample M.init 0).bind fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_).mono
    (Nat.zero_add _).le
  refine OracleComp.IsCostBounded.run_interpret (fun q s' => ?_) h s
  rcases q with k | q | q
  · change OracleComp.IsCostBounded _
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') _
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hsample _ _)
  · change OracleComp.IsCostBounded _ ((fun a => (a, s')) <$> ProbOracleComp.query q) _
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query (Sum.inr q)).mono (hc q))
  · exact hsample _ _

/-- Exchanging the interfaces keeps the external cost. -/
theorem Machine.isCostBounded_swapProgram {α : Type} {c : ι₁ ⊕ ι₂ → ℕ}
    {program : ProbOracleComp (E₁ ⊕ₒ E₂) α} {B : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) program B) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (c ∘ Sum.swap))
      (Machine.swapProgram program) B := by
  rw [Machine.swapProgram, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with k | q | q
  · exact (ProbOracleComp.isCostBounded_sample (spec := E₂ ⊕ₒ E₁) _ _).mono (Nat.zero_le _)
  · exact OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))
  · exact OracleComp.IsCostBounded.query (Sum.inr (Sum.inl q))

/-! ### Returning a function of the final state -/

section FinalState

variable {E : ι₁ → Type}

/-- Running a caller against a word handler from a sampled encoded state and returning a
polynomial-time function of the final state word is strict PPT. -/
private theorem isOraclePPTOn_run_state {β : Type} {encβ : β ↪ List Bool} {iE : WordInterface E}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E}
    (cert : PPTCertificate M WordInterface.empty iE)
    {caller : EnvParam → FunctionOracleComp iE.Channel Bool}
    (hcaller : IsOraclePPTOn encEnvParam encBool caller)
    {param : EnvParam → PPTParam n}
    (hparam : ComputableInPolyTime param encEnvParam (encPPTParam n))
    {out : List Bool → β} (hout : ComputableInPolyTime out encBits encβ) :
    IsOraclePPTOn (Operation := WordInterface.empty.Channel) encEnvParam encβ (fun e => do
      let s ← ProbOracleComp.sample ((cert.codec (param e).secParam (param e).corrupted).enc <$>
        (M (param e).secParam (param e).corrupted).init)
      (fun x => out x.2) <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordHandle M WordInterface.empty iE cert.codec (param e))) (caller e)).run s) := by
  let codec (e : EnvParam) := cert.codec (param e).secParam (param e).corrupted
  let Valid := { x : EnvParam × List Bool // x.2 ∈ Set.range (codec x.1).enc }
  let encValid : Valid ↪ List Bool :=
    (Function.Embedding.subtype _).trans (encProd encEnvParam encBits)
  have hval : ComputableInPolyTime (fun x : Valid => x.val) encValid
      (encProd encEnvParam encBits) := ComputableInPolyTime.of_eq fun _ => rfl
  have hvalid : IsPPTOn encEnvParam encValid (fun e =>
      (fun s => (⟨(e, (codec e).enc s), ⟨s, rfl⟩⟩ : Valid)) <$>
        (M (param e).secParam (param e).corrupted).init) := by
    have h := (cert.init.preprocess hparam).keep_input
    rw [isPPTOn_iff_encoded] at h ⊢
    refine h.congr fun e => ?_
    simp only [encValid, Function.Embedding.trans_apply, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
    rfl
  have hproj : ComputableInPolyTime (fun x : Valid × List Bool => (param x.1.val.1, x.2))
      (encProd encValid encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
  have hstep := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinite iE.Channel) hcaller (prepare := fun x : Valid => x.val.1)
    (input := encValid) (by realize_ppt)
    (handler := fun x => wordHandle M WordInterface.empty iE cert.codec (param x.val.1))
    (cert.handle.preprocess
      (prepare := fun x : Valid × (iE.Channel × List Bool) × List Bool => (param x.1.val.1, x.2))
      (by realize_ppt [encHandlerCall]))
    (initial := fun x => x.val.2) (by realize_ppt) (fun x w => w ∈ Set.range (codec x.val.1).enc)
    (fun x => x.property) (growth := fun x => cert.growth (param x.val.1))
    (cert.growth_poly.comp hproj.polyBounded_length)
    (fun x => cert.preserve_wordHandle (param x.val.1))
  refine ((hvalid.isOraclePPTOn.bind hstep).map (f := fun p => out p.2) (by realize_ppt)).congr
    fun e σ oracle w => ?_
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbComp.eval_map, PMF.bind_map, PMF.map_bind,
    Function.comp_def, codec]

/-- Running a strict-PPT caller against a closed strict-PPT machine family under a reachable reply
cap, and returning a polynomial-time function of the machine's encoded final state, is strict PPT in
`(1^kappa, z)`. -/
theorem Machine.isPPT_finalState_of_reachable {β : Type} {encβ : β ↪ List Bool}
    {iE : WordInterface E} {Z : ℕ → List Bool → ProbOracleComp E Bool}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E}
    (hZ : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool
      (fun e : EnvParam => ProbOracleComp.lowerWith iE e.replyBound (Z e.secParam e.aux)))
    (cert : PPTCertificate M WordInterface.empty iE) (C : Finset (Fin n))
    (hcap : Computational.ReplyCapOn M WordInterface.empty iE C Z)
    {out : List Bool → β} (hout : ComputableInPolyTime out encBits encβ) :
    IsPPT encβ (fun κ z => do
      let s ← (M κ C).init
      let r ← Machine.closeProgram ((M κ C).runFrom (Z κ z) s)
      return out ((cert.codec κ C).enc r.2)) := by
  obtain ⟨cap, hcapPoly, hreach⟩ := hcap
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, e.aux⟩
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (⟨x.1, 0, x.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt
  have hbase := isOraclePPTOn_run_state cert
    (hZ.preprocess (prepare := envParam) (by realize_ppt [envParam])) (param := param)
    (by realize_ppt [param]) hout
  refine ((hbase.isPPTOn_runEmptyOracle.preprocess hprep).congr fun x => ?_).isPPT
  let e : EnvParam := ⟨x.1, 0, x.2⟩
  let oracle : WordInterface.empty.Channel × List Bool → StateT Unit PMF (List Bool) :=
    fun q => q.1.elim
  refine Function.LeftInverse.injective (f := PMF.map fun a : β => (a, ())) (g := PMF.map Prod.fst)
    (fun a => (PMF.map_comp _ _ _).trans (PMF.map_id a)) ?_
  rw [← runWith_empty_eq_map_run oracle]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  have hrun := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit M
    WordInterface.empty iE cert.codec (param e) (cap e) (Z x.1 x.2) oracle s0 ()
    (hreach e Unit oracle () s0 hs0)
  rw [runWith_lowerWith_empty] at hrun
  refine (congrArg (PMF.map _) hrun).trans ?_
  simp only [Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  rfl

end FinalState

end Cslib.Crypto.Protocols.UC
