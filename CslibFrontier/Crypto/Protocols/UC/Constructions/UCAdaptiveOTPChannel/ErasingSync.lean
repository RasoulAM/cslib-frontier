/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSim
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: synchronization kernel and honest-party steps

Internal helper module for `UCAdaptiveOTPChannel.ErasingRealize` (mirroring `ErasingPre` and
`ErasingFlags`; original bookkeeping in this library's model, not a cited theorem).

Defines the lazy-to-eager state kernel `bhSimKernel` mapping an ideal-world state `(st, rs)` of
`(fsmtGroupAdaptive, bhOTPSim)` to a `BHState` distribution of `bhMidPlainMachine`, the router
evaluator `bhEvalFsmtNet` and its step laws, and the invariants `BHSimInv`, `BHSimSynced`,
`BHIdealInv`, and `BHIdealSynced`. Proves that `bhSimSync` realizes `bhSimKernel` and establishes
`BHIdealSynced`, and that honest-party `.inl` activations commute with `bhSimKernel` (using
`PrimeOrderGroupFamily.uniform_smul_generator_add` for the one-time-pad shift when both parties are
honest at encryption). Post-sync `bhSimBody` (`.inr`) specs and the realization theorems live in
`UCAdaptiveOTPChannel.ErasingRealize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BHFsmtRS`, `Cslib.Crypto.Protocols.UC.bhEvalFsmtNet`: router state and
  closed evaluation of `FsmtNetSpec` simulator programs against `fsmtGroupAdaptive`.
* `Cslib.Crypto.Protocols.UC.bhUnifExp`, `Cslib.Crypto.Protocols.UC.bhInitSender`,
  `Cslib.Crypto.Protocols.UC.bhDeriveState`, `Cslib.Crypto.Protocols.UC.bhSimReconstruct`,
  `Cslib.Crypto.Protocols.UC.bhSimKernel`: state-update primitives, synchronized-state
  reconstruction, and lazy-to-eager state kernel.
* `Cslib.Crypto.Protocols.UC.BHSimInv`, `Cslib.Crypto.Protocols.UC.BHSimSynced`,
  `Cslib.Crypto.Protocols.UC.BHIdealInv`, `Cslib.Crypto.Protocols.UC.BHIdealSynced`:
  ideal-world synchronization invariants.

## Main results

* `Cslib.Crypto.Protocols.UC.bhEvalFsmtNet_bhSimSync_spec`: `bhSimSync` matches `bhSimKernel` and
  establishes `BHIdealSynced`.
* `Cslib.Crypto.Protocols.UC.bhSimKernel_step_inl_party0`,
  `Cslib.Crypto.Protocols.UC.bhSimKernel_step_inl_party1`: honest sender (using
  `PrimeOrderGroupFamily.uniform_smul_generator_add` for the one-time-pad shift) and receiver
  kernel commutation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)

/-- Router state of `adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ C₀`. -/
abbrev BHFsmtRS (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) : Type :=
  AdaptiveRouterState ((fsmtGroupAdaptive F d).machine κ).State (Option (List Bool)) 2

private abbrev fsmtR (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C₀ : Finset (Fin 2)) :=
  adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ C₀

/-- Closed PMF evaluation of a simulator network program `prog` against `fsmtGroupAdaptive`'s
adaptive router starting from `rs`. -/
@[expose] noncomputable def bhEvalFsmtNet {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2))
    (prog : ProbOracleComp FsmtNetSpec α) (rs : BHFsmtRS F d κ) : PMF (α × BHFsmtRS F d κ) :=
  closeEval ((adaptiveRouter .adaptive (fsmtGroupAdaptive F d) κ C₀).runFrom
    (liftAdaptiveNet prog) rs)

section Defs

variable (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)

/-- Uniform exponent draw over `{0, ..., F.order desc - 1}` as a `PMF ℕ`. -/
@[expose] noncomputable def bhUnifExp : PMF ℕ :=
  ((Fin.val <$> ProbComp.unifFin (F.order desc - 1)) : ProbComp ℕ).eval

/-- Record freshly sampled sender exponent `a` and public share `a • g`. -/
@[expose] def bhInitSender (s : BHState) (a : ℕ) : BHState :=
  { s with
    pubA := some (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc))
    senderExp := some a }

/-- Record freshly sampled receiver share `b • g` and derived DH key `b • aElem`. -/
@[expose] def bhDeriveState (aElem : F.Carrier desc) (s : BHState) (b : ℕ) : BHState :=
  { s with
    pubB := some (F.encode desc ((b : ZMod (F.order desc)) • F.generator desc))
    recvKey := some (F.encode desc ((b : ZMod (F.order desc)) • aElem)) }

private def lazyState (st : BHSimState) (bh : BHState) (z : ℕ) : BHSimState :=
  { st with
    bh := { bh with
      senderExp := none, pendingMsg := none, senderSent := true, recvKey := none,
      pubC := some (F.encode desc ((z : ZMod (F.order desc)) • F.generator desc)) }
    lazyRecvKey := true }

/-- Reconstruct the `bhMidPlainMachine` state corresponding to a synchronized simulator state `st`
and the ideal functionality's recorded message `msg`. -/
@[expose] def bhSimReconstruct (st : BHSimState) (msg : Option (List Bool)) : BHState :=
  { st.bh with
    pendingMsg :=
      if (0 : Fin 2) ∉ st.bh.corrupted ∧ st.bh.senderSent = false then msg else st.bh.pendingMsg
    recvKey :=
      if st.lazyRecvKey then
        match st.bh.pubC.bind (F.decode desc), msg.bind (F.decode desc) with
        | some cElem, some mElem => some (F.encode desc (cElem - mElem))
        | _, _ => none
      else st.bh.recvKey
    delivered := if st.simDelivered then msg else st.bh.delivered }

private noncomputable def syncSenderPMF (submitted : Bool) (bh : BHState) : PMF BHState :=
  if (0 : Fin 2) ∉ bh.corrupted && submitted && bh.pubA.isNone then
    (bhUnifExp F desc).map (bhInitSender F desc bh)
  else PMF.pure bh

private noncomputable def syncRecvPMF (recvAct : Bool) (bh : BHState) : PMF BHState :=
  if (1 : Fin 2) ∉ bh.corrupted && recvAct then
    let s₁ := { bh with recvActive := true }
    if s₁.pubB.isNone then
      match s₁.deliveredA.bind (F.decode desc) with
      | some aElem => (bhUnifExp F desc).map (bhDeriveState F desc aElem s₁)
      | none => PMF.pure s₁
    else PMF.pure s₁
  else PMF.pure bh

private noncomputable def syncDeliverPMF (f : SmtState) (st : BHSimState) (bh : BHState) :
    PMF BHSimState :=
  if (0 : Fin 2) ∉ bh.corrupted && f.live && !bh.senderSent then
    if (1 : Fin 2) ∉ bh.corrupted then (bhUnifExp F desc).map (lazyState F desc st bh)
    else PMF.pure { st with bh := bhFinishSender F desc { bh with pendingMsg := f.msg } }
  else PMF.pure { st with bh := bh }

private noncomputable def syncSimPMF (st : BHSimState) (f : SmtState) : PMF BHSimState :=
  (syncSenderPMF F desc f.msg.isSome st.bh).bind fun bh₁ =>
    (syncRecvPMF F desc f.receiverActive bh₁).bind fun bh₂ => syncDeliverPMF F desc f st bh₂

/-- Lazy-to-eager state kernel mapping `(st, f)` to the `BHState` distribution obtained by running
the pending `bhSimSync` draws and applying `bhSimReconstruct`. -/
noncomputable def bhSimKernel (st : BHSimState) (f : SmtState) : PMF BHState :=
  (syncSimPMF F desc st f).map fun st₁ => bhSimReconstruct F desc st₁ f.msg

/-- Core state-relation invariant linking `bhOTPSim`'s state `st` and `fsmtGroupAdaptive`'s inner
`SmtState` `f` across arbitrary (possibly unsynchronized) activations. -/
structure BHSimInv (κ : ℕ) (st : BHSimState) (f : SmtState) : Prop where
  secParam : f.secParam = κ
  msgValid : ∀ w, f.msg = some w → F.isElem (desc, w) = true
  liveImp : f.live = true → f.armed = true ∧ f.msg.isSome = true
  delImpLive : f.delivered = true → f.live = true
  delBValid : ∀ w, st.bh.deliveredB = some w → F.isElem (desc, w) = true
  pubC_iff : st.bh.pubC.isSome = st.bh.senderSent
  pubA_exp : st.bh.pubA.isSome = true → st.bh.senderSent = false → st.bh.senderExp.isSome = true
  h0_pubA : (0 : Fin 2) ∉ st.bh.corrupted → st.bh.pubA.isSome = true → f.msg.isSome = true
  h0_delA : (0 : Fin 2) ∉ st.bh.corrupted → st.bh.deliveredA.isSome = true →
    st.bh.pubA.isSome = true
  h0_armed : (0 : Fin 2) ∉ st.bh.corrupted → f.armed = st.bh.deliveredB.isSome
  h0_sent : (0 : Fin 2) ∉ st.bh.corrupted → st.bh.senderSent = true → f.live = true
  h1_recvAct : (1 : Fin 2) ∉ st.bh.corrupted → st.bh.recvActive = true → f.receiverActive = true
  h1_pubB : (1 : Fin 2) ∉ st.bh.corrupted → st.bh.pubB.isSome = true → st.bh.recvActive = true
  h1_delB : (1 : Fin 2) ∉ st.bh.corrupted → st.bh.deliveredB.isSome = true →
    st.bh.pubB.isSome = true
  h1_del : (1 : Fin 2) ∉ st.bh.corrupted →
    (if st.simDelivered then f.msg else st.bh.delivered) = (if f.delivered then f.msg else none)
  h01_del : (0 : Fin 2) ∉ st.bh.corrupted → (1 : Fin 2) ∉ st.bh.corrupted → st.bh.delivered = none
  lazy_spec : st.lazyRecvKey = true →
    (1 : Fin 2) ∉ st.bh.corrupted ∧ st.simDelivered = false ∧ f.live = true ∧ f.delivered = false ∧
      st.bh.senderSent = true ∧ st.bh.pubB.isSome = true ∧ st.bh.recvKey = none ∧
      st.bh.delivered = none ∧ ∃ c, st.bh.pubC = some (F.encode desc c)
  simDel_spec : st.simDelivered = true →
    (1 : Fin 2) ∉ st.bh.corrupted ∧ st.lazyRecvKey = false ∧ f.delivered = true ∧
      st.bh.senderSent = true ∧ st.bh.pubB.isSome = true ∧ st.bh.recvKey = none ∧
      st.bh.delivered = none
  h1_lock : (1 : Fin 2) ∉ st.bh.corrupted → st.lazyRecvKey = false → st.simDelivered = false →
    st.bh.delivered = none →
      ((0 : Fin 2) ∉ st.bh.corrupted → st.bh.senderSent = false) ∧
      ((0 : Fin 2) ∈ st.bh.corrupted → f.live = false)

/-- Condition stating that `st` has no pending `bhSimSync` draws relative to `f`. -/
structure BHSimSynced (st : BHSimState) (f : SmtState) : Prop where
  sender : (0 : Fin 2) ∉ st.bh.corrupted → f.msg.isSome = true → st.bh.pubA.isSome = true
  recv : (1 : Fin 2) ∉ st.bh.corrupted → f.receiverActive = true →
    st.bh.recvActive = true ∧
      (st.bh.pubB.isNone = true → st.bh.deliveredA.bind (F.decode desc) = none)
  deliver : (0 : Fin 2) ∉ st.bh.corrupted → f.live = true → st.bh.senderSent = true

end Defs

/-- Ideal-world invariant relating `bhOTPSim`'s state `st` and `fsmtGroupAdaptive`'s router state
`rs` between arbitrary activations. -/
@[expose] def BHIdealInv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (st : BHSimState) (rs : BHFsmtRS F d κ) : Prop :=
  rs.corrupted = st.bh.corrupted ∧
    rs.inner.senderCorrupt = decide ((0 : Fin 2) ∈ st.bh.corrupted) ∧
    BHSimInv F (d κ) κ st rs.inner.smt

/-- Ideal-world invariant holding when `st` is also synchronized with `rs.inner.smt`. -/
@[expose] def BHIdealSynced (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (st : BHSimState) (rs : BHFsmtRS F d κ) : Prop :=
  BHIdealInv F d κ st rs ∧ BHSimSynced F (d κ) st rs.inner.smt

/-! ### Reusable invariant, reconstruction, and router-step lemmas -/

section Helpers

variable {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc} {κ : ℕ}
  {st : BHSimState} {f : SmtState}

/-- A corrupted receiver clears both `lazyRecvKey` and `simDelivered`. -/
theorem BHSimInv.flags_mem1 (hI : BHSimInv F desc κ st f) (h1 : (1 : Fin 2) ∈ st.bh.corrupted) :
    st.lazyRecvKey = false ∧ st.simDelivered = false :=
  ⟨Bool.eq_false_iff.mpr fun h => (hI.lazy_spec h).1 h1,
   Bool.eq_false_iff.mpr fun h => (hI.simDel_spec h).1 h1⟩

/-- Before `senderSent`, both `lazyRecvKey` and `simDelivered` are `false`. -/
theorem BHSimInv.flags_unsent (hI : BHSimInv F desc κ st f) (hs : st.bh.senderSent = false) :
    st.lazyRecvKey = false ∧ st.simDelivered = false :=
  ⟨Bool.eq_false_iff.mpr fun h => by
      have := hI.lazy_spec h
      simp_all,
   Bool.eq_false_iff.mpr fun h => by
      have := hI.simDel_spec h
      simp_all⟩

/-- While `pubB` is empty, both `lazyRecvKey` and `simDelivered` are `false`. -/
theorem BHSimInv.flags_pubB_none (hI : BHSimInv F desc κ st f)
    (hB : st.bh.pubB.isNone = true) : st.lazyRecvKey = false ∧ st.simDelivered = false := by
  have hBn := Option.isNone_iff_eq_none.mp hB
  exact ⟨Bool.eq_false_iff.mpr fun h => by
      obtain ⟨-, -, -, -, -, hpB, -⟩ := hI.lazy_spec h
      simp [hBn] at hpB,
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨-, -, -, -, hpB, -⟩ := hI.simDel_spec h
      simp [hBn] at hpB⟩

private theorem BHSimInv.ready (hI : BHSimInv F desc κ st f) (h0 : (0 : Fin 2) ∉ st.bh.corrupted)
    (hA : st.bh.pubA.isSome = true) (hs : st.bh.senderSent = false) (harm : f.armed = true)
    {wM : List Bool} (hm : f.msg = some wM) :
    ∃ (a : ℕ) (m bElem : F.Carrier desc), F.decode desc wM = some m ∧
      bhFinishArgs F desc { st.bh with pendingMsg := some wM } = some (a, m, bElem) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hI.pubA_exp hA hs)
  obtain ⟨wB, hwB⟩ := Option.isSome_iff_exists.mp ((hI.h0_armed h0).symm.trans harm)
  obtain ⟨m, hdm, -⟩ := F.exists_decode_eq_some_of_isElem (hI.msgValid wM hm)
  obtain ⟨bElem, hdb, -⟩ := F.exists_decode_eq_some_of_isElem (hI.delBValid wB hwB)
  exact ⟨a, m, bElem, hdm, by simp [bhFinishArgs, hs, ha, hwB, hdm, hdb]⟩

/-- `bhInitSender` preserves `BHSimInv`. -/
theorem BHSimInv.initSender (hI : BHSimInv F desc κ st f)
    (hmsg : (0 : Fin 2) ∉ st.bh.corrupted → f.msg.isSome = true) (a : ℕ) :
    BHSimInv F desc κ { st with bh := bhInitSender F desc st.bh a } f := by
  cases hI
  constructor <;> simp_all [bhInitSender]

/-- Setting `recvActive := true` preserves `BHSimInv`. -/
theorem BHSimInv.setRecvAct (hI : BHSimInv F desc κ st f)
    (hra : (1 : Fin 2) ∉ st.bh.corrupted → f.receiverActive = true) :
    BHSimInv F desc κ { st with bh := { st.bh with recvActive := true } } f := by
  cases hI
  constructor <;> simp_all

/-- `bhDeriveState` preserves `BHSimInv` when `pubB` is empty. -/
theorem BHSimInv.derive (hI : BHSimInv F desc κ st f) (hB : st.bh.pubB.isNone = true)
    (hra : (1 : Fin 2) ∉ st.bh.corrupted → st.bh.recvActive = true)
    (aElem : F.Carrier desc) (b : ℕ) :
    BHSimInv F desc κ { st with bh := bhDeriveState F desc aElem st.bh b } f := by
  obtain ⟨hl, hd⟩ := hI.flags_pubB_none hB
  cases hI
  constructor <;> simp_all [bhDeriveState]

/-- Closed evaluation of `bhRecvDerive` as a map of `bhUnifExp`. -/
theorem closeEval_bhRecvDerive (aElem : F.Carrier desc) (s : BHState) :
    closeEval (bhRecvDerive F desc aElem s) =
      (bhUnifExp F desc).map (bhDeriveState F desc aElem s) := by
  simp only [bhRecvDerive, closeEval_bind, closeEval_sample, closeEval_pure]
  rfl

/-- Closed evaluation of `bhRecvStep` on a reconstructed state with `lazyRecvKey = false`. -/
theorem closeEval_bhRecvStep_rec (msg : Option (List Bool)) (hl : st.lazyRecvKey = false) :
    closeEval (bhRecvStep F desc (bhSimReconstruct F desc st msg)) =
      let s₁ := { st.bh with recvActive := true }
      let out := if st.simDelivered then msg else st.bh.delivered
      if s₁.pubB.isNone then
        match s₁.deliveredA.bind (F.decode desc) with
        | some aElem => (bhUnifExp F desc).map fun b =>
            (out, bhSimReconstruct F desc { st with bh := bhDeriveState F desc aElem s₁ b } msg)
        | none => PMF.pure (out, bhSimReconstruct F desc { st with bh := s₁ } msg)
      else PMF.pure (out, bhSimReconstruct F desc { st with bh := s₁ } msg) := by
  dsimp only [bhRecvStep, bhSimReconstruct]
  cases hB : st.bh.pubB.isNone
  · simp
  · cases st.bh.deliveredA.bind (F.decode desc) with
    | none => simp
    | some aElem =>
      simp only [↓reduceIte, closeEval_bind, closeEval_bhRecvDerive, closeEval_pure, PMF.bind_map,
        Function.comp_def, bhDeriveState, hl, Bool.false_eq_true]
      rfl

end Helpers

section Router

variable {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ} {C₀ : Finset (Fin 2)}

/-- Pure law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_pure {α : Type} (a : α) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (pure a) rs = PMF.pure (a, rs) := by
  dsimp only [bhEvalFsmtNet, liftAdaptiveNet]
  rw [Machine.liftRightProgram_pure]
  exact (congrArg closeEval (Machine.runFrom_pure (fsmtR F d κ C₀) a rs)).trans (closeEval_pure _)

/-- Bind law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_bind {α β : Type} (p : ProbOracleComp FsmtNetSpec α)
    (k : α → ProbOracleComp FsmtNetSpec β) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (p >>= k) rs =
      (bhEvalFsmtNet F d κ C₀ p rs).bind fun x => bhEvalFsmtNet F d κ C₀ (k x.1) x.2 := by
  dsimp only [bhEvalFsmtNet, liftAdaptiveNet]
  rw [Machine.liftRightProgram_bind]
  exact (congrArg closeEval (Machine.runFrom_bind (fsmtR F d κ C₀) _ _ rs)).trans
    (closeEval_bind _ _)

/-- Map law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_map {α β : Type} (g : α → β) (p : ProbOracleComp FsmtNetSpec α)
    (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (g <$> p) rs =
      (bhEvalFsmtNet F d κ C₀ p rs).map fun x => (g x.1, x.2) := by
  rw [← bind_pure_comp, bhEvalFsmtNet_bind]
  simp only [bhEvalFsmtNet_pure]
  rfl

/-- Sample-then-pure law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_sample_pure {α β : Type} (p : ProbComp α) (g : α → β)
    (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (ProbOracleComp.sample p >>= fun a => pure (g a)) rs =
      p.eval.map fun a => (g a, rs) := by
  have hs : bhEvalFsmtNet F d κ C₀ (ProbOracleComp.sample p) rs = p.eval.map (·, rs) := by
    dsimp only [bhEvalFsmtNet, liftAdaptiveNet]
    rw [Machine.liftRightProgram_sample]
    exact (congrArg closeEval (Machine.runFrom_sample (fsmtR F d κ C₀) p rs)).trans
      ((closeEval_map _ _).trans (by
        rw [closeEval_sample]
        rfl))
  rw [bhEvalFsmtNet_bind, hs, PMF.bind_map]
  simp only [Function.comp_def, bhEvalFsmtNet_pure]
  rfl

private theorem evalNet_query (q : AdaptiveNetQ 2 SmtInput SmtBackdoor) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (queryNet q) rs =
      closeEval (((fsmtR F d κ C₀).handle (.inr q)).run rs) := by
  dsimp only [bhEvalFsmtNet, liftAdaptiveNet, queryNet]
  rw [Machine.liftRightProgram_query]
  exact congrArg closeEval (Machine.runFrom_query (fsmtR F d κ C₀) (.inr q) rs)

/-- Backdoor-query step law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_backdoor (q : SmtBackdoor) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (queryNet (.net q)) rs =
      PMF.pure (.net (AdaptiveSmtState.backdoor q rs.inner).1,
        (fsmtGroupAdaptive F d).recordSnapshot κ (AdaptiveSmtState.backdoor q rs.inner).2
          rs.corrupted rs.trace) :=
  (evalNet_query _ rs).trans (by
    simp only [fsmtR, adaptiveRouter, fsmtGroupAdaptive, StateT.run, pure_bind, closeEval_pure]
    rfl)

/-- Corrupted-party query step law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_party_mem (i : Fin 2) (x : SmtInput) (rs : BHFsmtRS F d κ)
    (hi : i ∈ rs.corrupted) :
    bhEvalFsmtNet F d κ C₀ (queryNet (.party i x)) rs =
      PMF.pure (.party (AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) i x rs.inner).1,
        (fsmtGroupAdaptive F d).recordSnapshot κ
          (AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) i x rs.inner).2
          rs.corrupted rs.trace) :=
  (evalNet_query _ rs).trans (by
    simp only [fsmtR, adaptiveRouter, fsmtGroupAdaptive, StateT.run, hi, ↓reduceIte, pure_bind,
      closeEval_pure]
    rfl)

/-- Fresh-corruption query step law for `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_corrupt_notMem (i : Fin 2) (rs : BHFsmtRS F d κ) (hi : i ∉ rs.corrupted) :
    bhEvalFsmtNet F d κ C₀ (queryNet (.corrupt i)) rs =
      let inn' : AdaptiveSmtState :=
        if i = 0 then { rs.inner with senderCorrupt := true } else rs.inner
      PMF.pure (.corrupt (some { current := fsmtGroupReveal κ inn' i, history := none }),
        { inner := inn', corrupted := insert i rs.corrupted, trace := rs.trace }) :=
  (evalNet_query _ rs).trans (by
    simp only [fsmtR, adaptiveRouter, AdaptiveProtocol.corruptionReport, fsmtGroupAdaptive,
      StateT.run, hi, ↓reduceIte, closeEval_pure]
    rfl)

/-- Evaluation of `bhSimRecvDerive` under `bhEvalFsmtNet`. -/
theorem bhEvalFsmtNet_recvDerive (aElem : F.Carrier (d κ)) (s : BHState) (rs : BHFsmtRS F d κ) :
    bhEvalFsmtNet F d κ C₀ (bhSimRecvDerive F (d κ) aElem s) rs =
      (bhUnifExp F (d κ)).map fun b => (bhDeriveState F (d κ) aElem s b, rs) :=
  bhEvalFsmtNet_sample_pure _ (bhDeriveState F (d κ) aElem s) rs

end Router

attribute [local simp] bhEvalFsmtNet_pure bhEvalFsmtNet_bind bhEvalFsmtNet_map
  bhEvalFsmtNet_backdoor bhEvalFsmtNet_party_mem bhEvalFsmtNet_corrupt_notMem
  bhEvalFsmtNet_recvDerive closeEval_bhRecvDerive

/-- At initialization, `bhSimKernel` concentrates on `{ corrupted := C₀ }`. -/
theorem bhSimKernel_init (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (κ : ℕ)
    (C₀ : Finset (Fin 2)) :
    bhSimKernel F desc { bh := { corrupted := C₀ } } { secParam := κ } =
      PMF.pure { corrupted := C₀ } := by
  simp [bhSimKernel, syncSimPMF, syncSenderPMF, syncRecvPMF, syncDeliverPMF, bhSimReconstruct]

/-- The initial ideal-world state satisfies `BHIdealInv`. -/
theorem bhIdealInv_init (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (C₀ : Finset (Fin 2)) (tr : Fin 2 → List (Option (List Bool))) :
    BHIdealInv F d κ { bh := { corrupted := C₀ } }
      { inner := { smt := { secParam := κ }, senderCorrupt := decide ((0 : Fin 2) ∈ C₀) }
        corrupted := C₀, trace := tr } :=
  ⟨rfl, rfl, by constructor <;> simp⟩

/-! ### Synchronization phase (`bhSimSync` and `bhSimKernel`) -/

section Sync

variable {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc} {κ : ℕ}

/-- On a synchronized state, `bhSimKernel` is the point mass at `bhSimReconstruct`. -/
theorem bhSimKernel_eq_pure_of_synced {st : BHSimState} {f : SmtState}
    (hS : BHSimSynced F desc st f) :
    bhSimKernel F desc st f = PMF.pure (bhSimReconstruct F desc st f.msg) := by
  have h1 : syncSenderPMF F desc f.msg.isSome st.bh = PMF.pure st.bh := by
    refine ite_eq_right fun hc => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨h0, hm⟩, hAn⟩ := hc
    simpa [hAn] using hS.sender h0 hm
  have h2 : syncRecvPMF F desc f.receiverActive st.bh = PMF.pure st.bh := by
    dsimp only [syncRecvPMF]
    split_ifs with hc hB
    · obtain ⟨h1c, hra⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hr, hdA⟩ := hS.recv (of_decide_eq_true h1c) hra
      have hEq : { st.bh with recvActive := true } = st.bh := by ext <;> simp [hr]
      simp [hdA hB, hEq]
    · obtain ⟨h1c, hra⟩ := Bool.and_eq_true_iff.mp hc
      have hr := (hS.recv (of_decide_eq_true h1c) hra).1
      exact congrArg PMF.pure (by ext <;> simp [hr])
    · rfl
  have h3 : syncDeliverPMF F desc f st st.bh = PMF.pure st := by
    refine ite_eq_right fun hc => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨h0, hl⟩, hs⟩ := hc
    simpa [hs] using hS.deliver h0 hl
  simp [bhSimKernel, syncSimPMF, h1, h2, h3]

private theorem supp_syncSender {st : BHSimState} {f : SmtState} (hI : BHSimInv F desc κ st f)
    {bh₁ : BHState} (h : bh₁ ∈ (syncSenderPMF F desc f.msg.isSome st.bh).support) :
    BHSimInv F desc κ { st with bh := bh₁ } f ∧ bh₁.corrupted = st.bh.corrupted ∧
      bh₁.senderSent = st.bh.senderSent ∧ bh₁.deliveredB = st.bh.deliveredB ∧
      bh₁.delivered = st.bh.delivered ∧
      ((0 : Fin 2) ∉ bh₁.corrupted → f.msg.isSome = true → bh₁.pubA.isSome = true) := by
  dsimp only [syncSenderPMF] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hm⟩, -⟩ := hc
    supp_cases h with ⟨a, -, rfl⟩
    exact ⟨hI.initSender (fun _ => hm) a, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · supp_cases h
    exact ⟨hI, rfl, rfl, rfl, rfl, fun h0 hm => by cases hA : st.bh.pubA <;> simp_all⟩

private theorem supp_syncRecv {st : BHSimState} {f : SmtState} (hI : BHSimInv F desc κ st f)
    {bh₂ : BHState} (h : bh₂ ∈ (syncRecvPMF F desc f.receiverActive st.bh).support) :
    BHSimInv F desc κ { st with bh := bh₂ } f ∧ bh₂.corrupted = st.bh.corrupted ∧
      bh₂.pubA = st.bh.pubA ∧ bh₂.senderSent = st.bh.senderSent ∧
      bh₂.deliveredB = st.bh.deliveredB ∧ bh₂.delivered = st.bh.delivered ∧
      ((1 : Fin 2) ∉ bh₂.corrupted → f.receiverActive = true →
        bh₂.recvActive = true ∧
          (bh₂.pubB.isNone = true → bh₂.deliveredA.bind (F.decode desc) = none)) := by
  dsimp only [syncRecvPMF] at h
  split_ifs at h with hc hB
  · have hI₁ := hI.setRecvAct (fun _ => (Bool.and_eq_true_iff.mp hc).2)
    cases hdA : st.bh.deliveredA.bind (F.decode desc) with
    | none =>
      supp_cases h [hdA]
      exact ⟨hI₁, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ => hdA⟩⟩
    | some aElem =>
      supp_cases h [hdA] with ⟨b, -, rfl⟩
      exact ⟨hI₁.derive hB (fun _ => rfl) aElem b, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, by simp [bhDeriveState]⟩⟩
  · supp_cases h
    exact ⟨hI.setRecvAct (fun _ => (Bool.and_eq_true_iff.mp hc).2), rfl, rfl, rfl, rfl, rfl,
      fun _ _ => ⟨rfl, fun h' => absurd h' hB⟩⟩
  · supp_cases h
    exact ⟨hI, rfl, rfl, rfl, rfl, rfl, fun h1 hra => by simp_all⟩

private theorem supp_syncSim {st : BHSimState} {f : SmtState} (hI : BHSimInv F desc κ st f)
    {st₁ : BHSimState} (h : st₁ ∈ (syncSimPMF F desc st f).support) :
    st₁.bh.corrupted = st.bh.corrupted ∧ st₁.bh.deliveredB = st.bh.deliveredB ∧
      st₁.bh.delivered = st.bh.delivered ∧ st₁.simDelivered = st.simDelivered ∧
      (f.live = false → st₁.bh.senderSent = st.bh.senderSent) ∧ BHSimSynced F desc st₁ f := by
  supp_cases h [syncSimPMF] with ⟨bh₁, h1, bh₂, h2, h3⟩
  obtain ⟨hI₁, hc₁, hs₁, hdB₁, hd₁, hsA⟩ := supp_syncSender hI h1
  obtain ⟨hI₂, hc₂, hpA₂, hs₂, hdB₂, hd₂, hsR⟩ := supp_syncRecv hI₁ h2
  have hsA₂ : (0 : Fin 2) ∉ bh₂.corrupted → f.msg.isSome = true → bh₂.pubA.isSome = true :=
    fun h0 hm => hpA₂ ▸ hsA (hc₂ ▸ h0) hm
  dsimp only [syncDeliverPMF] at h3
  split_ifs at h3 with hc h1c
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨h0, hlv⟩, hss⟩ := hc
    obtain ⟨harm, hmsg⟩ := hI₂.liveImp hlv
    obtain ⟨wM, hwM⟩ := Option.isSome_iff_exists.mp hmsg
    obtain ⟨_, _, _, -, hfa⟩ := hI₂.ready h0 (hsA₂ h0 hmsg) hss harm hwM
    supp_cases h3
    rw [hwM, bhFinishSender_eq_some F desc hfa]
    exact ⟨hc₂.trans hc₁, hdB₂.trans hdB₁, hd₂.trans hd₁, rfl,
      fun h => by simp [hlv] at h, ⟨hsA₂, hsR, fun _ _ => rfl⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨-, hlv⟩, -⟩ := hc
    supp_cases h3 with ⟨z, -, rfl⟩
    exact ⟨hc₂.trans hc₁, hdB₂.trans hdB₁, hd₂.trans hd₁, rfl,
      fun h => by simp [hlv] at h, ⟨hsA₂, hsR, fun _ _ => rfl⟩⟩
  · supp_cases h3
    exact ⟨hc₂.trans hc₁, hdB₂.trans hdB₁, hd₂.trans hd₁, rfl, fun _ => hs₂.trans hs₁,
      ⟨hsA₂, hsR, fun h0 hlv => by cases hs : bh₂.senderSent <;> simp_all⟩⟩

/-- Every state in the support of `bhSimKernel` preserves `st.bh.corrupted`. -/
theorem bhSimKernel_mem_corrupted {st : BHSimState} {f : SmtState}
    (hI : BHSimInv F desc κ st f) {s : BHState}
    (hs : s ∈ (bhSimKernel F desc st f).support) :
    s.corrupted = st.bh.corrupted := by
  supp_cases hs [bhSimKernel] with ⟨st₁, hst₁, rfl⟩
  exact (supp_syncSim hI hst₁).1

private theorem evalNet_syncDeliver_spec {d : ℕ → F.Desc} {C₀ : Finset (Fin 2)}
    (st : BHSimState) (rs : BHFsmtRS F d κ) (hI : BHIdealInv F d κ st rs)
    (hsA : (0 : Fin 2) ∉ st.bh.corrupted → rs.inner.smt.msg.isSome = true →
      st.bh.pubA.isSome = true)
    (hsR : (1 : Fin 2) ∉ st.bh.corrupted → rs.inner.smt.receiverActive = true →
      st.bh.recvActive = true ∧
        (st.bh.pubB.isNone = true → st.bh.deliveredA.bind (F.decode (d κ)) = none)) :
    let res := bhEvalFsmtNet F d κ C₀
      (bhSimSyncDeliver F (d κ) (SmtState.backdoor .status rs.inner.smt).1 st st.bh) rs
    res.map Prod.fst = syncDeliverPMF F (d κ) rs.inner.smt st st.bh ∧
      ∀ st' rs', (st', rs') ∈ res.support →
        rs'.inner.smt.msg = rs.inner.smt.msg ∧ BHIdealSynced F d κ st' rs' := by
  obtain ⟨hcor, hsc, hinv⟩ := hI
  dsimp only [bhSimSyncDeliver, syncDeliverPMF, SmtState.backdoor]
  by_cases hc : ((0 : Fin 2) ∉ st.bh.corrupted && rs.inner.smt.live && !st.bh.senderSent) = true
  · simp only [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨h0, hlv⟩, hss⟩ := hc
    obtain ⟨harm, hmsg⟩ := hinv.liveImp hlv
    obtain ⟨wM, hwM⟩ := Option.isSome_iff_exists.mp hmsg
    by_cases h1 : (1 : Fin 2) ∉ st.bh.corrupted
    · simp only [ite_eq_left h1]
      have hres := bhEvalFsmtNet_sample_pure (F := F) (d := d) (κ := κ) (C₀ := C₀)
        (Fin.val <$> ProbComp.unifFin (F.order (d κ) - 1)) (lazyState F (d κ) st st.bh) rs
      dsimp only [lazyState] at hres
      rw [hres]
      refine ⟨by simp [PMF.map_comp, Function.comp_def, bhUnifExp, lazyState], fun st' rs' hm => ?_⟩
      supp_cases hm with ⟨z, -, rfl, rfl⟩
      obtain ⟨-, hsd⟩ := hinv.flags_unsent hss
      have hdel0 := hinv.h01_del h0 h1
      have hfdel : rs.inner.smt.delivered = false := Bool.eq_false_iff.mpr fun hf => by
        simpa [hsd, hdel0, hf, hwM] using hinv.h1_del h1
      have hpubB := hinv.h1_delB h1 ((hinv.h0_armed h0).symm.trans harm)
      refine ⟨rfl, ⟨hcor, hsc, ?_⟩, ⟨hsA, hsR, fun _ _ => rfl⟩⟩
      cases hinv
      constructor <;> simp_all
    · simp only [ite_eq_right h1]
      have h1m : (1 : Fin 2) ∈ st.bh.corrupted := not_not.mp h1
      have h1r : (1 : Fin 2) ∈ rs.corrupted := hcor.symm ▸ h1m
      obtain ⟨_, _, _, -, hfa⟩ := hinv.ready h0 (hsA h0 hmsg) hss harm hwM
      obtain ⟨hl, hd⟩ := hinv.flags_mem1 h1m
      simp only [bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor, PMF.pure_bind,
        AdaptiveSmtState.backdoor, SmtState.backdoor, hlv, ↓reduceIte,
        AdaptiveProtocol.recordSnapshot, bhEvalFsmtNet_party_mem, h1r, AdaptiveSmtState.input,
        show (1 : Fin 2) ≠ 0 by decide, fsmtPartyOutOf, bhEvalFsmtNet_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq, true_and]
      rintro st' rs' ⟨rfl, rfl⟩
      simp only [hwM, bhFinishSender_eq_some F (d κ) hfa, true_and]
      refine ⟨⟨hcor, hsc, ?_⟩, ⟨fun _ _ => hsA h0 hmsg, fun h => absurd h1m h, fun _ _ => rfl⟩⟩
      cases hinv
      constructor <;> simp_all
  · simp only [ite_eq_right hc, bhEvalFsmtNet_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq, true_and]
    rintro st' rs' ⟨rfl, rfl⟩
    exact ⟨rfl, ⟨hcor, hsc, hinv⟩,
      ⟨hsA, hsR, fun h0 hl => by cases hs : st.bh.senderSent <;> simp_all⟩⟩

/-- Running `bhSimSync` against `fsmtGroupAdaptive` produces the exact `bhSimKernel` distribution
upon reconstruction and lands in `BHIdealSynced`. -/
theorem bhEvalFsmtNet_bhSimSync_spec (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2)) (st : BHSimState) (rs : BHFsmtRS F d κ)
    (hI : BHIdealInv F d κ st rs) :
    let res := bhEvalFsmtNet F d κ C₀ (bhSimSync F (d κ) st) rs
    res.map (fun x => bhSimReconstruct F (d κ) x.1 x.2.inner.smt.msg) =
        bhSimKernel F (d κ) st rs.inner.smt ∧
      ∀ st₁ rs₁, (st₁, rs₁) ∈ res.support → BHIdealSynced F d κ st₁ rs₁ := by
  obtain ⟨hcor, hsc, hinv⟩ := hI
  let rs₀ : BHFsmtRS F d κ :=
    (fsmtGroupAdaptive F d).recordSnapshot κ rs.inner rs.corrupted rs.trace
  let sm := (SmtState.backdoor .status rs.inner.smt).1
  have hS (bh : BHState) : bhEvalFsmtNet F d κ C₀ (bhSimSyncSender F (d κ) sm bh) rs₀ =
      (syncSenderPMF F (d κ) sm.submitted bh).map (·, rs₀) := by
    dsimp only [bhSimSyncSender, syncSenderPMF]
    split_ifs
    · refine (bhEvalFsmtNet_sample_pure _ (bhInitSender F (d κ) bh) rs₀).trans ?_
      simp [PMF.map_comp, Function.comp_def, bhUnifExp]
    · simp
  have hR (bh : BHState) : bhEvalFsmtNet F d κ C₀ (bhSimSyncRecv F (d κ) sm bh) rs₀ =
      (syncRecvPMF F (d κ) sm.receiverActive bh).map (·, rs₀) := by
    dsimp only [bhSimSyncRecv, syncRecvPMF]
    split_ifs <;> try simp
    cases bh.deliveredA.bind (F.decode (d κ)) <;> simp [PMF.map_comp, Function.comp_def]
  have hstep : bhEvalFsmtNet F d κ C₀ (bhSimSync F (d κ) st) rs =
      (syncSenderPMF F (d κ) rs.inner.smt.msg.isSome st.bh).bind fun bh₁ =>
        (syncRecvPMF F (d κ) rs.inner.smt.receiverActive bh₁).bind fun bh₂ =>
          bhEvalFsmtNet F d κ C₀ (bhSimSyncDeliver F (d κ) sm { st with bh := bh₂ } bh₂) rs₀ := by
    simp only [bhSimSync, bhEvalFsmtNet_bind, bhEvalFsmtNet_backdoor, PMF.pure_bind,
      AdaptiveSmtState.backdoor]
    change (bhEvalFsmtNet F d κ C₀ (bhSimSyncSender F (d κ) sm st.bh) rs₀).bind _ = _
    dsimp only [sm] at hR
    simp only [hS, hR, PMF.bind_map, Function.comp_def]
    rfl
  have hsub (bh₁) (h1 : bh₁ ∈ (syncSenderPMF F (d κ) rs.inner.smt.msg.isSome st.bh).support)
      (bh₂) (h2 : bh₂ ∈ (syncRecvPMF F (d κ) rs.inner.smt.receiverActive bh₁).support) :=
    let ⟨hI₁, hc₁, _, _, _, hsA⟩ := supp_syncSender hinv h1
    let ⟨hI₂, hc₂, hpA₂, _, _, _, hsR⟩ := supp_syncRecv hI₁ h2
    evalNet_syncDeliver_spec (C₀ := C₀) { st with bh := bh₂ } rs₀
      ⟨hcor.trans (hc₂.trans hc₁).symm,
       hsc.trans (congrArg (fun c => decide ((0 : Fin 2) ∈ c)) (hc₂.trans hc₁).symm), hI₂⟩
      (fun h0 hm => hpA₂ ▸ hsA (hc₂ ▸ h0) hm) hsR
  dsimp only
  rw [hstep]
  refine ⟨?_, fun st₁ rs₁ hm => ?_⟩
  · simp only [bhSimKernel, syncSimPMF, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun bh₁ h1 =>
      PMF.bind_congr_on_support _ _ _ fun bh₂ h2 => ?_
    obtain ⟨heq, hsup⟩ := hsub bh₁ h1 bh₂ h2
    change _ = syncDeliverPMF F (d κ) rs.inner.smt st bh₂ at heq
    rw [← heq, PMF.map_comp]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨st₁, rs₁⟩ hm => ?_
    simp only [Function.comp_def, (hsup st₁ rs₁ hm).1]
    rfl
  · supp_cases hm with ⟨bh₁, h1, bh₂, h2, h3⟩
    exact ((hsub bh₁ h1 bh₂ h2).2 st₁ rs₁ h3).2

/-! ### Honest-party (`.inl`) kernel commutation -/

private theorem bhSimKernel_step_finish {st : BHSimState} {f : SmtState}
    (hI : BHSimInv F desc κ st f) (h0 : (0 : Fin 2) ∉ st.bh.corrupted) :
    let f' := if f.armed && f.msg.isSome then { f with live := true } else f
    (bhSimKernel F desc st f).bind (fun s =>
        closeEval (bhPlainFinish F desc s >>= fun s₂ => pure ((none : Option (List Bool)), s₂))) =
      (bhSimKernel F desc st f').map (fun s => (none, s)) ∧ BHSimInv F desc κ st f' := by
  intro f'
  by_cases hgo : f.live = false ∧ f.armed = true ∧ f.msg.isSome = true
  · obtain ⟨hl0, harm, hmsg⟩ := hgo
    obtain ⟨wM, hwM⟩ := Option.isSome_iff_exists.mp hmsg
    have hs0 := Bool.eq_false_iff.mpr fun h => by simpa [hl0] using hI.h0_sent h0 h
    obtain ⟨hlz, hsd⟩ := hI.flags_unsent hs0
    simp only [f', ite_eq_left (show (f.armed && f.msg.isSome) = true by simp [harm, hmsg])]
    refine ⟨?_, by
      cases hI
      constructor <;> simp_all⟩
    simp only [bhSimKernel, syncSimPMF, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun bh₁ h1 => ?_
    obtain ⟨hI₁, hc₁, hs₁, -, -, hsA⟩ := supp_syncSender hI h1
    refine PMF.bind_congr_on_support _ _ _ fun bh₂ h2 => ?_
    obtain ⟨hI₂, hc₂, hpA₂, hs₂, -, -, -⟩ := supp_syncRecv hI₁ h2
    have h0₂ : (0 : Fin 2) ∉ bh₂.corrupted := by rwa [hc₂, hc₁]
    have hs₂' : bh₂.senderSent = false := (hs₂.trans hs₁).trans hs0
    obtain ⟨_, m, _, hdm, hfa⟩ := hI₂.ready h0₂ (hpA₂ ▸ hsA (hc₁.symm ▸ h0) hmsg) hs₂' harm hwM
    have hrec : bhSimReconstruct F desc { st with bh := bh₂ } (some wM) =
        { bh₂ with pendingMsg := some wM } := by
      ext <;> simp [bhSimReconstruct, h0₂, hs₂', hlz, hsd]
    simp only [syncDeliverPMF, hl0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      PMF.pure_bind, hwM, hrec, bhPlainFinish, hfa, bhFinishSender_eq_some F desc hfa]
    simp only [h0₂, not_false_eq_true, decide_true, hs₂', Bool.not_false, Bool.and_self, ↓reduceIte]
    by_cases h1c : (1 : Fin 2) ∉ bh₂.corrupted
    · have hotp := F.uniform_smul_generator_add desc m fun c =>
        PMF.pure ((none : Option (List Bool)), { bh₂ with
          senderExp := none, pendingMsg := none, senderSent := true,
          pubC := some (F.encode desc c), recvKey := some (F.encode desc (c - m)) })
      simp only [add_sub_cancel_right] at hotp
      simp only [add_comm _ m] at hotp
      simp only [h1c, not_false_eq_true, and_self, ↓reduceIte, closeEval_bind, closeEval_sample,
        closeEval_pure, bhUnifExp, ProbComp.eval_map_unifFinVal]
      simp only [pmf_norm]
      simpa only [PMF.map, Function.comp_def, ZMod.natCast_zmod_val, bhSimReconstruct, lazyState,
        Option.bind_some, F.decode_encode, hdm, hsd, Bool.false_eq_true, Bool.true_eq_false,
        and_false, ↓reduceIte] using hotp
    · simp [h1c, bhSimReconstruct, hlz, hsd]
  · have hf' : f' = f := by
      dsimp only [f']
      rcases f with ⟨_, _, _, _ | _, _, _⟩ <;> simp_all
    rw [hf']
    refine ⟨?_, hI⟩
    rw [bhSimKernel, PMF.bind_map, PMF.map_comp, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun st₁ hst₁ => ?_
    obtain ⟨hc₁, hdB₁, -, -, -, hS₁⟩ := supp_syncSim hI hst₁
    have h0₁ : (0 : Fin 2) ∉ st₁.bh.corrupted := hc₁.symm ▸ h0
    have hnone : bhFinishArgs F desc (bhSimReconstruct F desc st₁ f.msg) = none := by
      cases hl : f.live
      · have harm0 := hI.h0_armed h0
        cases hm : f.msg <;> cases hs : st₁.bh.senderSent <;>
          cases h : st.bh.deliveredB <;> cases ha : f.armed <;>
          simp_all [bhFinishArgs, bhSimReconstruct]
      · simp [bhFinishArgs, bhSimReconstruct, hS₁.deliver h0₁ hl]
    simp [Function.comp_def, bhPlainFinish, hnone]

private theorem kernel_submit_step {st : BHSimState} {f : SmtState} (hI : BHSimInv F desc κ st f)
    (h0 : (0 : Fin 2) ∉ st.bh.corrupted) (hm : f.msg = none) {w : List Bool}
    (hw : F.isElem (desc, w) = true) :
    BHSimInv F desc κ st { f with msg := some w } ∧ f.live = false ∧ st.bh.senderSent = false ∧
      (bhSimKernel F desc st f).bind (fun s => (bhUnifExp F desc).map fun a =>
        { bhInitSender F desc s a with pendingMsg := some w }) =
      bhSimKernel F desc st { f with msg := some w } := by
  have hl0 : f.live = false := Bool.eq_false_iff.mpr fun h => by simpa [hm] using (hI.liveImp h).2
  have hfd0 : f.delivered = false := Bool.eq_false_iff.mpr fun h => by
    simpa [hl0] using hI.delImpLive h
  have hpA0 : st.bh.pubA = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hw' => by
    simpa [hm] using hI.h0_pubA h0 (by simp [hw'])
  have hdA0 : st.bh.deliveredA = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hw' => by
    simpa [hpA0] using hI.h0_delA h0 (by simp [hw'])
  have hs0 : st.bh.senderSent = false := Bool.eq_false_iff.mpr fun h => by
    simpa [hl0] using hI.h0_sent h0 h
  obtain ⟨hlz, hsd⟩ := hI.flags_unsent hs0
  refine ⟨by
      cases hI
      constructor <;> simp_all, hl0, hs0, ?_⟩
  have hR (bh : BHState) (hdA : bh.deliveredA = none) :
      syncRecvPMF F desc f.receiverActive bh =
        PMF.pure (if (1 : Fin 2) ∉ bh.corrupted && f.receiverActive then
          { bh with recvActive := true } else bh) := by
    dsimp only [syncRecvPMF]
    split_ifs <;> simp [hdA]
  simp only [bhSimKernel, syncSimPMF, syncSenderPMF, syncDeliverPMF, hm, Option.isSome_none,
    Option.isSome_some, hpA0, Option.isNone_none, h0, not_false_eq_true, decide_true, hl0,
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, pmf_norm,
    hR _ hdA0, hR (bhInitSender F desc st.bh _) hdA0]
  by_cases hr : (1 : Fin 2) ∉ st.bh.corrupted ∧ f.receiverActive = true <;>
    simp [bhInitSender, hr, bhSimReconstruct, h0, hs0, hlz, hsd, PMF.map, Function.comp_def]

/-- Honest sender activation (`.inl (.party 0 x)`) commutes with `bhSimKernel` and preserves
`BHIdealInv`. -/
theorem bhSimKernel_step_inl_party0 (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (x : SmtInput) (st : BHSimState) (rs : BHFsmtRS F d κ) (hI : BHIdealInv F d κ st rs)
    (h0 : (0 : Fin 2) ∉ st.bh.corrupted) :
    let r := AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) 0 x rs.inner
    (bhSimKernel F (d κ) st rs.inner.smt).bind
        (fun s => closeEval (bhPlainHandle F (d κ) (.inl (.party 0 x)) s)) =
      (bhSimKernel F (d κ) st r.2.smt).map (fun s => (r.1, s)) ∧
    BHIdealInv F d κ st
      ((fsmtGroupAdaptive F d).recordSnapshot κ r.2 rs.corrupted rs.trace) := by
  dsimp only [BHIdealInv, AdaptiveSmtState.input, AdaptiveProtocol.recordSnapshot] at hI ⊢
  obtain ⟨hcor, hsc0, hinv⟩ := hI
  have hsc : rs.inner.senderCorrupt = false := by simp [hsc0, h0]
  simp only [↓reduceIte, hsc, Bool.false_and, Bool.or_false]
  generalize rs.inner.smt = f at hinv ⊢
  have hnosub (hno : ∀ w, x = .send w → ¬(f.msg = none ∧ F.isElem (d κ, w) = true)) :
      (bhSimKernel F (d κ) st f).bind
          (fun s => closeEval (bhPlainHandle F (d κ) (.inl (.party 0 x)) s)) =
        (bhSimKernel F (d κ) st f).bind (fun s =>
          closeEval (bhPlainFinish F (d κ) s >>= fun s₂ => pure (none, s₂))) := by
    simp only [bhSimKernel, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun st₁ hst₁ => ?_
    have h0₁ : (0 : Fin 2) ∉ st₁.bh.corrupted := (supp_syncSim hinv hst₁).1.symm ▸ h0
    cases x with
    | recv =>
      simp only [bhPlainHandle, bhSimReconstruct, h0₁, ↓reduceIte]
      rfl
    | send w =>
      have hf : ((bhSimReconstruct F (d κ) st₁ f.msg).pendingMsg.isNone &&
          !(bhSimReconstruct F (d κ) st₁ f.msg).senderSent && F.isElem (d κ, w)) = false := by
        cases hm : f.msg <;> cases hs : st₁.bh.senderSent <;>
          cases hw : F.isElem (d κ, w) <;> simp_all [bhSimReconstruct]
      change closeEval (if (0 : Fin 2) ∈ st₁.bh.corrupted then _ else _) = _
      simp only [h0₁, ↓reduceIte, hf, Bool.false_eq_true]
      rfl
  cases x with
  | recv =>
    obtain ⟨heq, hk⟩ := bhSimKernel_step_finish hinv h0
    exact ⟨(hnosub fun _ h => by cases h).trans heq, hcor, by simp [h0], hk⟩
  | send w =>
    by_cases hsub : f.msg = none ∧ F.isElem (d κ, w) = true
    · obtain ⟨hm, hw⟩ := hsub
      obtain ⟨hI₁, hl0, hs0, hks⟩ := kernel_submit_step hinv h0 hm hw
      obtain ⟨heq, hk⟩ := bhSimKernel_step_finish hI₁ h0
      simp only [show (f.msg.isNone && F.isElem (d f.secParam, w)) = true by
        simp [hm, hinv.secParam, hw], ↓reduceIte]
      refine ⟨?_, hcor, by simp [h0], hk⟩
      refine Eq.trans ?_ heq
      rw [← hks, PMF.bind_bind]
      simp only [bhSimKernel, PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun st₁ hst₁ => ?_
      obtain ⟨hc₁, -, -, -, hss₁, -⟩ := supp_syncSim hinv hst₁
      have h0₁ : (0 : Fin 2) ∉ st₁.bh.corrupted := hc₁.symm ▸ h0
      have hs₁ : st₁.bh.senderSent = false := (hss₁ hl0).trans hs0
      simp only [bhPlainHandle, bhSimReconstruct, h0₁, hs₁, hm, hw, not_false_eq_true, and_self,
        ↓reduceIte, Option.isNone_none, Bool.not_false, Bool.and_self, closeEval_bind,
        closeEval_sample, closeEval_pure, bhUnifExp, bhInitSender]
      rfl
    · have hcond : (f.msg.isNone && F.isElem (d f.secParam, w)) = false := by
        cases hm : f.msg <;> cases hw : F.isElem (d κ, w) <;> simp_all [hinv.secParam]
      obtain ⟨heq, hk⟩ := bhSimKernel_step_finish hinv h0
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(hnosub fun _ h => by rwa [SmtInput.send.inj h] at hsub).trans heq,
        hcor, by simp [h0], hk⟩

/-- Honest receiver activation (`.inl (.party 1 x)`) commutes with `bhSimKernel` and preserves
`BHIdealInv`. -/
theorem bhSimKernel_step_inl_party1 (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (x : SmtInput) (st : BHSimState) (rs : BHFsmtRS F d κ) (hI : BHIdealInv F d κ st rs)
    (h1 : (1 : Fin 2) ∉ st.bh.corrupted) :
    let r := AdaptiveSmtState.input (fun k w => F.isElem (d k, w)) 1 x rs.inner
    (bhSimKernel F (d κ) st rs.inner.smt).bind
        (fun s => closeEval (bhPlainHandle F (d κ) (.inl (.party 1 x)) s)) =
      (bhSimKernel F (d κ) st r.2.smt).map (fun s => (r.1, s)) ∧
    BHIdealInv F d κ st
      ((fsmtGroupAdaptive F d).recordSnapshot κ r.2 rs.corrupted rs.trace) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlhs : (bhSimKernel F (d κ) st rs.inner.smt).bind
      (fun s => closeEval (bhPlainHandle F (d κ) (.inl (.party 1 x)) s)) =
      (bhSimKernel F (d κ) st rs.inner.smt).bind (fun s => closeEval (bhRecvStep F (d κ) s)) :=
    PMF.bind_congr_on_support _ _ _ fun s hs => by
      simp only [bhPlainHandle, show (1 : Fin 2) ∉ s.corrupted from
        (bhSimKernel_mem_corrupted hI.2.2 hs).symm ▸ h1, h10, ↓reduceIte]
      rfl
  dsimp only [BHIdealInv, AdaptiveSmtState.input, AdaptiveProtocol.recordSnapshot] at hI ⊢
  obtain ⟨hcor, hsc0, hinv⟩ := hI
  simp only [h10, ↓reduceIte]
  refine ⟨hlhs.trans ?_, hcor, hsc0, by
    cases hinv
    constructor <;> simp_all⟩
  generalize rs.inner.smt = f at hinv ⊢
  cases hra : f.receiverActive with
  | true =>
    have hf' : { f with receiverActive := true } = f := by
      cases f
      simp_all
    rw [hf', bhSimKernel, PMF.bind_map, PMF.map_comp, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun st₁ hst₁ => ?_
    obtain ⟨hc₁, -, hd₁, hsd₁, -, hS₁⟩ := supp_syncSim hinv hst₁
    obtain ⟨hr₁, hdA₁⟩ := hS₁.recv (hc₁.symm ▸ h1) hra
    dsimp only [Function.comp_def, bhRecvStep, bhSimReconstruct]
    cases hB : st₁.bh.pubB.isNone <;> simp [hdA₁, hB, hsd₁, hd₁, hinv.h1_del h1, hr₁]
  | false =>
    have hB0 : st.bh.pubB = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hB => by
      simpa [hra] using hinv.h1_recvAct h1 (hinv.h1_pubB h1 (by simp [hB]))
    obtain ⟨hlz, -⟩ := hinv.flags_pubB_none (by simp [hB0])
    have hnodel (bh : BHState) (hbc : bh.corrupted = st.bh.corrupted) :
        ((0 : Fin 2) ∉ bh.corrupted && f.live && !bh.senderSent) = false := by
      by_cases h0 : (0 : Fin 2) ∉ st.bh.corrupted
      · have hl0 := Bool.eq_false_iff.mpr fun hl => by
          simpa [hB0] using hinv.h1_delB h1 ((hinv.h0_armed h0).symm.trans (hinv.liveImp hl).1)
        simp [hl0]
      · simp [hbc, h0]
    simp only [bhSimKernel, syncSimPMF, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun bh₁ hb₁ => ?_
    obtain ⟨-, hc₁, -, -, hd₁, -⟩ := supp_syncSender hinv hb₁
    have h1₁ : (1 : Fin 2) ∉ bh₁.corrupted := hc₁.symm ▸ h1
    have hnd1 := hnodel { bh₁ with recvActive := true } hc₁
    have hout : (if st.simDelivered then f.msg else bh₁.delivered) =
        if f.delivered then f.msg else none := hd₁.symm ▸ hinv.h1_del h1
    simp only [syncRecvPMF, hra, Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
      syncDeliverPMF, hnodel bh₁ hc₁, h1₁, not_false_eq_true, decide_true, Bool.and_self,
      closeEval_bhRecvStep_rec (st := { st with bh := bh₁ }) f.msg hlz, hout]
    cases hB₁ : bh₁.pubB.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, hnd1, PMF.pure_map]
    · cases bh₁.deliveredA.bind (F.decode (d κ)) with
      | none => simp only [↓reduceIte, PMF.pure_bind, hnd1, Bool.false_eq_true, PMF.pure_map]
      | some aElem =>
        simp only [↓reduceIte, PMF.bind_map, Function.comp_def,
          hnodel (bhDeriveState F (d κ) aElem { bh₁ with recvActive := true } _) hc₁,
          Bool.false_eq_true, PMF.pure_map]
        rfl

end Sync

end Cslib.Crypto.Protocols.UC
