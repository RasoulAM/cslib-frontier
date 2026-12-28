/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Tactic.SuppCases

/-!
# Shifted-Key Dual-Mode DDH 1-out-of-2 OT Core: Fixed-CRS Execution Plumbing

Publicly re-exports `DualMode` and `Protocol` for the shifted-key variant of the dual-mode DDH
cryptosystem of [PeikertVaikuntanathanWaters2008] (Sections 3–5; locator not verified), confines
the internal step evaluators and machine plumbing (`evalFotSimProg`, `pvwIdealFromInit`,
`pvwFixedStep`, `pvwIdealStep`, `paramInitMachine`, `otState_receiverOutput_exists`) to
`Cslib.Crypto.Protocols.UC.PVWOTInternal`, and supplies the fixed-CRS reduction
`eval_exec_pvwOTProtocolIdeal_eq_fixedCRS` in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWOTInternal.paramInitMachine`: closed machine sampling a read-only
  parameter once at initialization.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.evalFotSimProg`: closed evaluator for simulator programs
  against `corruptRouter C (fot Bool)`.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwIdealFromInit`: ideal machine initialized at a fixed
  simulator state.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwFixedStep`,
  `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwIdealStep`: typed closed single-step transition PMFs.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocolIdeal_eq_fixedCRS`: equates running
  `pvwOTProtocolIdeal` with `dummyAdversary` to sampling `crs` from `pvwRealCRS` and running
  `pvwFixedCRSMachine`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Internal execution plumbing (`PVWOTInternal`) -/

namespace PVWOTInternal

/-- Shared `OTState` output-existence lemma: once `delivered || aborted` holds and delivery implies
both inputs are set without abort, `receiverOutput` is `some`. -/
theorem otState_receiverOutput_exists {fSt : OTState Bool}
    (hor : (fSt.delivered || fSt.aborted) = true)
    (hdel : fSt.delivered = true →
      fSt.senderMsgs.isSome ∧ fSt.receiverChoice.isSome ∧ fSt.aborted = false) :
    ∃ o, fSt.receiverOutput = some o := by
  rcases Bool.or_eq_true_iff.mp hor with hd | hab
  · obtain ⟨hm, hc, hab⟩ := hdel hd
    cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice <;>
      simp_all [OTState.receiverOutput]
  · exact ⟨.aborted, by simp [OTState.receiverOutput, hab]⟩

/-- Closed machine that samples a read-only parameter `p : P` once at initialization and then
delegates every query to `step p` on state type `S` starting from `s₀`. -/
@[expose] def paramInitMachine {ι : Type} {spec : OracleSpec ι} {P S : Type}
    (sampleP : ProbComp P) (s₀ : S)
    (step : P → (q : ι) → StateT S (ProbOracleComp OracleSpec.empty) (spec q)) :
    Machine OracleSpec.empty spec where
  State := S × P
  init := (fun p => (s₀, p)) <$> sampleP
  handle q st := (fun x => (x.1, (x.2, st.2))) <$> (step st.2 q).run st.1

/-- Running `paramInitMachine` equals sampling `p` from `sampleP` and running the corresponding
fixed-parameter machine initialized at `s₀`. -/
theorem eval_run_paramInitMachine {ι : Type} {spec : OracleSpec ι} {P S α : Type}
    (sampleP : ProbComp P) (s₀ : S)
    (step : P → (q : ι) → StateT S (ProbOracleComp OracleSpec.empty) (spec q))
    (prog : ProbOracleComp spec α) :
    ((paramInitMachine sampleP s₀ step).run prog).eval =
      sampleP.eval.bind fun p =>
        (({ State := S, init := pure s₀, handle := step p } :
          Machine OracleSpec.empty spec).run prog).eval := by
  let Mp := paramInitMachine sampleP s₀ step
  change Machine.closeEval (Mp.link prog) = _
  simp only [Machine.link, Mp, paramInitMachine, Machine.closeEval_bind,
    Machine.closeEval_sample, ProbComp.eval_map, PMF.bind_map, Machine.closeEval_map]
  refine congrArg _ (funext fun p => ?_)
  let Mf : Machine OracleSpec.empty spec := { State := S, init := pure s₀, handle := step p }
  have hmap := Machine.runFrom_map_state Mp Mf (fun st => (st, p)) (fun _ _ => rfl) prog s₀
  change (Machine.closeEval (Mp.runFrom prog (s₀, p))).map Prod.fst = _
  rw [hmap, Machine.closeEval_map, PMF.map_comp]
  change (Machine.closeEval (Mf.runFrom prog s₀)).map Prod.fst = _
  rw [← Machine.closeEval_map]; rfl

/-- Closed PMF evaluator running a simulator program against `corruptRouter C (fot Bool)`.
The security parameter is fixed at `0`, which is exact because the handlers of
`(fot Bool).toProtocol` do not depend on `κ` (definitionally equal across all `κ`). -/
@[expose] noncomputable def evalFotSimProg {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α)
    (fSt : OTState Bool) : PMF (α × OTState Bool) :=
  Machine.closeEval ((corruptRouter C ((fot Bool).toProtocol 0 C)).runFrom
    (Machine.liftRightProgram _ p) (fSt : (corruptRouter C ((fot Bool).toProtocol 0 C)).State))

@[simp] theorem evalFotSimProg_pure {α : Type} (C : Finset (Fin 2)) (a : α)
    (fSt : OTState Bool) : evalFotSimProg C (pure a) fSt = PMF.pure (a, fSt) := rfl

theorem evalFotSimProg_bind {α β : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α)
    (k : α → ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) β)
    (fSt : OTState Bool) :
    evalFotSimProg C (p >>= k) fSt =
      (evalFotSimProg C p fSt).bind fun x => evalFotSimProg C (k x.1) x.2 := by
  let M := corruptRouter C ((fot Bool).toProtocol 0 C)
  let s : M.State := fSt
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (Machine.liftRightProgram_bind _ p k)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_bind M _ _ s)).trans
      (Machine.closeEval_bind _ _))

theorem evalFotSimProg_sample {α : Type} (C : Finset (Fin 2)) (sp : ProbComp α)
    (fSt : OTState Bool) :
    evalFotSimProg C (ProbOracleComp.sample sp) fSt = sp.eval.map (·, fSt) := by
  let M := corruptRouter C ((fot Bool).toProtocol 0 C)
  let s : M.State := fSt
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (Machine.liftRightProgram_sample _ sp)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_sample M sp s)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _) (Machine.closeEval_sample sp))))

theorem evalFotSimProg_query_inr (C : Finset (Fin 2)) (bd : OTBackdoor) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inr bd)) fSt =
      (((fot Bool).onBackdoor bd).run fSt).eval.map fun p => (.inr p.1, p.2) :=
  closeEval_ideal_queryNet_inr (fot Bool) 0 C bd fSt

theorem evalFotSimProg_query_inl_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (inp : OTInput Bool) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inl (i, inp))) fSt =
      (((fot Bool).onInput i inp).run fSt).eval.map fun p => (.inl p.1, p.2) := by
  have h := closeEval_ideal_queryNet_inl (fot Bool) 0 C i inp fSt
  simp only [hi, ↓reduceIte] at h; exact h

/-- Ideal `fot Bool` + `pvwOTSimIdeal` machine initialized at a fixed simulator state `s₀`. -/
@[expose] def pvwIdealFromInit (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWSimState × OTState Bool
  init := pure (s₀, {})
  handle q st := ((execMachine (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C).handle q).run st

/-- Typed closed step of `pvwFixedCRSMachine` (with concrete state type `PVWState`). -/
@[expose] noncomputable def pvwFixedStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q) (st : PVWState) :
    PMF (PVWExecSpec q × PVWState) :=
  Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle q).run st)

/-- Typed closed step of `pvwIdealFromInit` (with concrete state `PVWSimState × OTState Bool`). -/
@[expose] noncomputable def pvwIdealStep (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q) (s : PVWSimState × OTState Bool) :
    PMF (PVWExecSpec q × (PVWSimState × OTState Bool)) :=
  Machine.closeEval (((execMachine (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C).handle q).run s)

/-- Ideal step on a network/adversary query unfolds through `evalFotSimProg`. -/
theorem pvwIdealStep_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inr q) (stS, fSt) =
      (evalFotSimProg C (((pvwOTSimAtIdeal F (d κ) C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (pvwOTSimIdeal F d κ C))
    (corruptRouter C ((fot Bool).toProtocol κ C)) (.inr q) stS fSt

/-- Ideal step on a corrupted party's environment port is a no-op returning `none`. -/
theorem pvwIdealStep_inl_of_mem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt) = PMF.pure (none, (stS, fSt)) := by
  dsimp only [pvwIdealStep]
  rw [execMachine_handle_inl_of_mem (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C hi x]
  exact Machine.closeEval_pure (none, (stS, fSt))

/-- Ideal step on an honest party's environment port delegates to `(fot Bool).onInput`. -/
theorem pvwIdealStep_inl_of_notMem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt) =
      ((fot Bool).onInput i x fSt).eval.map fun p => (p.1, (stS, p.2)) := by
  refine (congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C hi x
      (stS, fSt))).trans ?_
  rw [Machine.closeEval_map]
  exact congrArg (PMF.map _) (Machine.closeEval_sample (((fot Bool).onInput i x).run fSt))

/-- Pull simulator initialization out of the ideal execution. -/
theorem eval_exec_pvwIdeal_eq_bind_init (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((execMachine (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C).run prog).eval =
      (pvwOTSimAtIdeal F (d κ) C).init.eval.bind fun s₀ =>
        ((pvwIdealFromInit F d κ C s₀).run prog).eval := by
  change Machine.closeEval ((execMachine (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C).link prog) =
    _
  simp only [Machine.link, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, IdealFunctionality.toProtocol, fot, pvwOTSimIdeal, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun s₀ => ?_)
  let M := pvwIdealFromInit F d κ C s₀
  change (Machine.closeEval (M.runFrom prog ((s₀, {}) : M.State))).map Prod.fst = _
  rw [← Machine.closeEval_map]; rfl

/-- Auxiliary fixed-CRS machine identical to `pvwFixedCRSMachine` except that honest receiver `1`
draws `r ← pvwUnifExp (F.order desc)` (over all of `ZMod q`) instead of `pvwUnifNonzeroExp`. -/
@[expose] def pvwFixedCRSMachineUnifRecv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWState
  init := pure {}
  handle
    | .inl (i, .choose b), st =>
      if i ∈ C then pure (none, st)
      else if i = 0 then pure (none, st)
      else match st.recvChoice with
        | none => do
          let r ← ProbOracleComp.sample (pvwUnifExp (F.order desc))
          let pk := pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r
          pure (none, { st with recvChoice := some ⟨b, r, pk⟩ })
        | some _ => pure (none, st)
    | q, st => (pvwFixedCRSMachine F desc crs C).handle q st

/-- Typed closed step of `pvwFixedCRSMachineUnifRecv`. -/
@[expose] noncomputable def pvwFixedUnifRecvStep (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (C : Finset (Fin 2)) (q) (st : PVWState) :
    PMF (PVWExecSpec q × PVWState) :=
  Machine.closeEval (((pvwFixedCRSMachineUnifRecv F desc crs C).handle q).run st)

private theorem pvwFixedCRSMachine_recvChoice_unchanged (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (C : Finset (Fin 2)) {q}
    (hq : ∀ i b, q ≠ .inl (i, .choose b)) (st : PVWState) {y : PVWExecSpec q × PVWState}
    (hy : y ∈ (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle q).run st)).support) :
    y.2.recvChoice = st.recvChoice := by
  rcases q with ⟨i, ⟨⟩ | b | ⟨⟩⟩ | ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  case inl.choose => exact (hq i b rfl).elim
  all_goals
    dsimp only [pvwFixedCRSMachine, StateT.run] at hy
    repeat' split at hy
    all_goals
      supp_cases hy [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure]
      rfl

/-- Replacing honest receiver `1`'s single `pvwUnifNonzeroExp` draw by `pvwUnifExp` moves
`pvwFixedCRSMachine` by at most `(F.order desc : ℝ≥0)⁻¹` (and `0` when `1 ∈ C`). -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; matches Sampling)
theorem closeTo_pvwFixedCRSMachine_unifRecv {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (C : Finset (Fin 2))
    (prog : ProbOracleComp PVWExecSpec β) :
    CloseTo ((pvwFixedCRSMachine F desc crs C).run prog).eval
      ((pvwFixedCRSMachineUnifRecv F desc crs C).run prog).eval
      (if (1 : Fin 2) ∈ C then 0 else (((F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  have : Fact (F.order desc).Prime := ⟨F.prime_order desc⟩
  have hq0 : (F.order desc : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order desc).ne_zero
  let bud (st : PVWState) : ℝ≥0∞ :=
    if (1 : Fin 2) ∉ C ∧ st.recvChoice.isNone = true then (F.order desc : ℝ≥0∞)⁻¹ else 0
  have hinit : bud {} =
      (if (1 : Fin 2) ∈ C then 0 else (((F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp [bud, h1, ENNReal.coe_inv hq0]
  rw [← hinit]
  refine Machine.closeTo_eval_run (pvwFixedCRSMachine F desc crs C)
    (pvwFixedCRSMachineUnifRecv F desc crs C) Eq bud (bud {}) prog
    (fun k₁ k₂ hk => by
      dsimp only [pvwFixedCRSMachine, pvwFixedCRSMachineUnifRecv] at k₁ k₂ hk ⊢
      simpa only [ProbComp.eval_pure, PMF.pure_bind] using hk {} {} rfl)
    fun q s₁ st k₁ k₂ hEq hk => ?_
  dsimp only [pvwFixedCRSMachine, pvwFixedCRSMachineUnifRecv] at s₁ st k₁ k₂ hEq hk
  subst s₁
  by_cases hch : ∃ i b, q = .inl (i, .choose b)
  · rcases hch with ⟨i, b, rfl⟩
    by_cases hi : i ∈ C
    · simpa [pvwFixedCRSMachine, pvwFixedCRSMachineUnifRecv, hi, StateT.run,
        Machine.closeEval_pure] using hk none st st rfl
    · by_cases hi0 : i = 0
      · subst hi0
        simpa [pvwFixedCRSMachine, pvwFixedCRSMachineUnifRecv, hi, StateT.run,
          Machine.closeEval_pure] using hk none st st rfl
      · obtain rfl : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
        cases hrc : st.recvChoice with
        | some _ =>
          simpa [pvwFixedCRSMachine, pvwFixedCRSMachineUnifRecv, hi, hi0, hrc, StateT.run,
            Machine.closeEval_pure] using hk none st st rfl
        | none =>
          have hbud : bud st = (F.order desc : ℝ≥0∞)⁻¹ + 0 := by simp [bud, hi, hrc]
          rw [hbud]
          dsimp only [pvwFixedCRSMachine, pvwFixedCRSMachineUnifRecv, StateT.run]
          simp only [hi, hi0, hrc, ↓reduceIte, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure, PMF.bind_bind, PMF.pure_bind,
            bind_eval_pvwUnifNonzeroExp, bind_eval_pvwUnifExp]
          have hL : ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun u =>
              k₁ (none, { st with recvChoice := some ⟨b, (u : ZMod (F.order desc)).val,
                pvwChoosePK F.toPrimeOrderGroupFamily desc crs b
                  (u : ZMod (F.order desc)).val⟩ })) =
              ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).map Units.val).bind fun r =>
                k₁ (none, { st with recvChoice := some ⟨b, r.val,
                  pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r.val⟩ }) := by
            rw [PMF.bind_map]
            rfl
          rw [hL]
          exact (closeTo_uniformOfFintype_zmod_units (F.order desc)).symm.bind fun r _ =>
            (hk none _ _ rfl).mono (by
              dsimp only [bud]
              simp)
  · have hsame : ((pvwFixedCRSMachineUnifRecv F desc crs C).handle q).run st =
        ((pvwFixedCRSMachine F desc crs C).handle q).run st := by
      rcases q with ⟨i, ⟨⟩ | b | ⟨⟩⟩ | _ <;> [rfl; exact (hch ⟨i, b, rfl⟩).elim; rfl; rfl]
    rw [hsame]
    refine CloseTo.bind_right _ fun y hy => (hk y.1 y.2 y.2 rfl).mono (le_of_eq ?_)
    simp only [bud,
      pvwFixedCRSMachine_recvChoice_unchanged F desc crs C (fun i b h => hch ⟨i, b, h⟩) st hy]

end PVWOTInternal

open PVWOTInternal

/-! ### Fixed-CRS reduction for `pvwOTProtocolIdeal` -/

private abbrev fixedCRSWithSample (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine (pvwRealCRS F.toPrimeOrderGroupFamily d κ) ({} : PVWState)
    fun crs => (pvwFixedCRSMachine F (d κ) crs C).handle

private theorem fixedCRS_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocolIdeal F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    simp only [fixedCRSWithSample, paramInitMachine, pvwFixedCRSMachine, hi, ↓reduceIte,
      StateT.run, map_pure, Machine.closeEval_pure]; rfl
  · refine (closeEval_corruptRouter_compose_fcrs_inl_of_notMem (pvwOTHybridIdeal F d)
      (pvwRealCRS F.toPrimeOrderGroupFamily d) κ hi x st crs).trans ?_
    change (evalFcrs (pvwRealCRS F.toPrimeOrderGroupFamily d) κ C
      (((pvwOTHybridAtIdeal F (d κ) C).handle (.inl (i, x))).run st) crs).map
      (fun ((r, st'), crs') => (r, (st', crs'))) = _
    dsimp only [pvwOTHybridAtIdeal, fixedCRSWithSample, paramInitMachine, pvwFixedCRSMachine,
      StateT.run]
    simp only [hi, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; cases x <;> cases st.senderMsgs <;>
        simp only [↓reduceIte, evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · have hi1 : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
      subst hi1; simp only [hi0, ↓reduceIte]
      cases x with
      | choose b => cases st.recvChoice with
        | none =>
          simp only [evalFcrs_bind, evalFcrs_query_of_notMem _ κ hi, PMF.pure_bind,
            evalFcrs_sample, evalFcrs_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
            Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, Function.comp_def]
        | some _ => simp only [evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
      | query | send _ =>
        simp only [evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]

private theorem fixedCRS_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocolIdeal F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  refine (closeEval_corruptRouter_compose_fcrs_net (pvwOTHybridIdeal F d)
    (pvwRealCRS F.toPrimeOrderGroupFamily d) κ C nq st crs).trans ?_
  change (evalFcrs (pvwRealCRS F.toPrimeOrderGroupFamily d) κ C
    (((pvwOTHybridAtIdeal F (d κ) C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × CRSTriple))) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs))
  dsimp only [pvwOTHybridAtIdeal, fixedCRSWithSample, paramInitMachine, pvwFixedCRSMachine,
    StateT.run]
  cases nq with
  | readPK | readCT =>
    simp only [evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h0, ↓reduceIte]
      cases st.senderMsgs <;> cases st.senderCT <;>
        simp only [evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
      split_ifs <;>
        simp only [evalFcrs_bind, evalFcrs_query_of_notMem _ κ h0, PMF.pure_bind,
          evalFcrs_sample, evalFcrs_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
          Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, map_pure, Function.comp_def]
  | deliverCT ct =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;> cases st.recvChoice <;>
        (split_ifs <;>
          simp only [evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure])
  | abort =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;>
        simp only [evalFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]

private theorem fixedCRS_step_fcrs (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 Unit Unit) (st : PVWState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocolIdeal F d κ C)).handle
        (.inr (.inr (.inr q)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inr q)))).run (st, crs)) := by
  refine (closeEval_corruptRouter_compose_fcrs_sub (pvwOTHybridIdeal F d)
    (pvwRealCRS F.toPrimeOrderGroupFamily d) κ C q st crs).trans ?_
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    simp only [fixedCRSWithSample, paramInitMachine, pvwFixedCRSMachine, StateT.run, map_pure,
      Machine.closeEval_pure] <;> rfl

/-- Running `pvwOTProtocolIdeal` with `dummyAdversary` is identically distributed to sampling `crs`
from `pvwRealCRS` and running `pvwFixedCRSMachine` on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocolIdeal_eq_fixedCRS {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((corruptRouter C (pvwOTProtocolIdeal F d κ C)).run prog).eval =
      (pvwRealCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachine F (d κ) crs C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocolIdeal F d κ C)
  let M₂ := fixedCRSWithSample F d κ C
  let castS : M₂.State → M₁.State := fun s => s
  have hstep : ∀ q (s : M₂.State),
      Machine.closeEval ((M₁.handle q).run (castS s)) =
        Machine.closeEval ((M₂.handle q).run s) := by
    intro q ⟨st, crs⟩
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
    · exact fixedCRS_step_inl F d κ C i x st crs
    · by_cases hi : i ∈ C
      · let P := pvwOTProtocolIdeal F d κ C; let ps : P.State := (st, crs)
        change Machine.closeEval (((corruptRouter C P).handle (.inr (.inl (i, x)))).run ps) = _
        rw [closeEval_corruptRouter_inr_inl_mem C P hi x ps]
        have hp : (P.handle (.inl (i, x))).run ps = pure (none, ps) := by
          simp only [P, ps, pvwOTProtocolIdeal, compose, Machine.comp, hybridWrap, pvwOTHybridIdeal,
            pvwOTHybridAtIdeal, hi, ↓reduceIte, StateT.run, liftParty_pure]; rfl
        rw [hp, Machine.closeEval_pure, PMF.pure_map]; rfl
      · change Machine.closeEval (((corruptRouter C (pvwOTProtocolIdeal F d κ C)).handle
            (.inr (.inl (i, x)))).run (st, crs)) = _
        rw [closeEval_corruptRouter_inr_inl_notMem C (pvwOTProtocolIdeal F d κ C) hi x (st, crs)]
        rfl
    · exact fixedCRS_step_net F d κ C nq st crs
    · exact fixedCRS_step_fcrs F d κ C fq st crs
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ (fun _ => True) (fun s => PMF.pure (castS s))
      (fun q s _ => by
        rw [PMF.pure_bind, hstep q s]
        simp only [PMF.pure_map]; exact (PMF.bind_pure _).symm)
      (fun _ _ _ _ _ => trivial)
      (by simp [M₁, M₂, castS, corruptRouter, pvwOTProtocolIdeal, compose, Machine.comp,
        hybridWrap, pvwOTHybridIdeal, pvwOTHybridAtIdeal, fcrs, IdealFunctionality.toProtocol,
        fixedCRSWithSample, paramInitMachine, PMF.map, Function.comp_def])
      (fun _ _ => trivial) prog
  exact heq.trans (eval_run_paramInitMachine (pvwRealCRS F.toPrimeOrderGroupFamily d κ)
    ({} : PVWState) (fun crs => (pvwFixedCRSMachine F (d κ) crs C).handle) prog)

end Cslib.Crypto.Protocols.UC
