/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# PVW08 Dual-Mode DDH UC Oblivious Transfer: Honest-Sender DDH Reduction (`0 ∉ C`)

Proves the concrete `DDHAdv + 6 * q⁻¹ + 25 / 2 ^ κ` distinguishing advantage bound
(`advantage_pvwOT_honestSender_sampled_le`) for the fair-coin
(`PrimeOrderGroupFamily.sampleNonzeroExp` / `PrimeOrderGroupFamily.sampleExp`) sanitized protocol
`pvwOTProtocol` (a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008], Sections 3–5, locator not verified) against `fot Bool` with
unified simulator `pvwOTSim` and the dummy adversary whenever sender `0` is honest (`0 ∉ C`,
covering `C = {1}` and `C = ∅`), in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC
port model (#8377 / #5293):

* **Corrupted receiver (`C = {1}`):** One DDH hop on `(h, u, v)` switches from Decryption Mode
  `(α • g, y • g, (α * y) • g)` to Messy Mode `(α • g, y • g, z • g)`. Whenever `z ≠ α * y` (all
  but `1 / q` of choices), at most one branch of any canonical key `(A, B)` satisfies
  `B_j = α • A_j`, so `pvwExtractChoice` leaves the opposite branch messy and
  `closeTo_pvwSampleEncPairNonzero_messy_match` yields `2 / q` statistical closeness on the
  ideal-unit hop (`3 / q` total).
* **Both honest (`C = ∅`):** The CRS stays in Decryption Mode `(α • g, y • g, (α * y) • g)`. After
  a `1 / q` bridge from nonzero receiver randomness to uniform `ZMod q`, an exact `0`-error kernel
  shifts receiver `1`'s key to `(w • g, (α * w) • g)` (`w = r + b * y`) and delivers
  `msgs.select b` directly via `pvwDecrypt_encryptPairNonzero_correct`. One DDH hop on `(h, A, B)`
  (sampling `y` locally for `u = y • g, v = y • h` without knowing `α`) replaces it with
  `(w₁ • g, w₂ • g)`. Whenever `w₂ ≠ α * w₁` (all but `1 / q` of choices), both branches are
  simultaneously messy (`4 / q` across the two `pvwEncryptBranchNonzero` branches, `6 / q` total).
* **Fair-coin switching:** The exact-sampling (`pvwUnifNonzeroExp` / `pvwUnifExp`) protocol
  `pvwOTProtocolIdeal`, `pvwOTSimIdeal`, both-honest hybrid machine, and DDH distinguisher serve
  only as private intermediate hybrid hops, replaced via `Sampling.lean` statistical switching by
  `pvwBothHonestMachineSampled` and `pvwDDHDistinguisherSampled`.

## Scope notes

`pvwDDHDistinguisherSampled` runs an arbitrary environment `Z` (no call bound is assumed) with
auxiliary input sampled from `draw`. No `DDHDistinguisher.IsPPT` hypothesis is assumed here; the
uniform strict-PPT certificates for `pvwOTSim`, `compSim`, and `pvwDDHDistinguisherSampled` and
asymptotic `UC.Computational.EmulatesOn` composition are proved in `Certificates.lean` and
`Realize.lean` (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWBothHonestState`,
  `Cslib.Crypto.Protocols.UC.pvwBothHonestMachineSampled`: state and fair-coin
  (`sampleNonzeroExp` / `sampleExp`) clamped fixed-`(crs, pk)` both-honest machine for `C = ∅`.
* `Cslib.Crypto.Protocols.UC.pvwDDHDistinguisherSampled`: fair-coin
  (`sampleNonzeroExp` / `sampleExp`) explicit `DDHDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_honestSender_sampled_le`: unified concrete
  `DDHAdv + 6 * (F.order (d κ))⁻¹ + 25 / 2 ^ κ` bound for `pvwOTProtocol` vs. `fot Bool` with
  `pvwOTSim` for every `C` with `0 ∉ C`.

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

open Cslib.Crypto Probability PVWOTInternal
open scoped ENNReal NNReal

attribute [local uc_norm]
  evalFotSimProg_bind evalFotSimProg_sample evalFotSimProg_query_inr evalFotSimProg_pure
  pvwIdealStep_inr

local syntax "hs_step" ("[" Lean.Parser.Tactic.simpLemma,* "]")? (" at " ident)? : tactic
local macro_rules
  | `(tactic| hs_step $[at $h]?) => `(tactic| hs_step [] $[at $h]?)
  | `(tactic| hs_step [$xs,*] $[at $h]?) =>
    `(tactic| uc_norm [↓reduceIte, Finset.notMem_empty, Bool.false_eq_true, Option.isNone_none,
      Option.isNone_some, Option.isSome_some, Option.isSome_none, Option.map_some, Option.map_none,
      Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.and_true, Bool.false_and, Bool.and_false, decide_true, decide_false, beq_self_eq_true,
      ← PMF.bind_pure_comp, $xs,*] $[at $h]?)

/-! ### Both-honest hybrid machine and unified DDH distinguisher -/

/-- State of `pvwBothHonestMachineSampled` and its private exact-sampling hybrid counterpart
(no receiver discrete-log randomness stored). -/
structure PVWBothHonestState : Type where
  /-- Honest sender `0`'s message pair, write-once. -/
  senderMsgs : Option (OTMessages Bool) := none
  /-- Honest sender `0`'s ciphertext pair, write-once. -/
  senderCT : Option PVWSendMsg := none
  /-- Honest receiver `1`'s choice bit, write-once. -/
  recvBit : Option Bool := none
  /-- Honest receiver `1`'s delivered or aborted output, write-once. -/
  recvOut : Option (OTOutput Bool) := none
  deriving DecidableEq, Repr

/-- Private exact-sampling (`pvwUnifNonzeroExp`) closed execution machine for `C = ∅` with a fixed
`crs` and pre-fixed receiver key `pk₀`. When `dummy = false`, `deliverPK pk₀` encrypts `msgs`; when
`dummy = true`, it encrypts `⟨false, false⟩`. On `deliverCT`, honest receiver `1` outputs
`msgs.select b` directly. -/
private def pvwBothHonestMachine (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk₀ : PVWRecvMsg) (dummy : Bool) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWBothHonestState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b =>
          if st.recvBit.isNone then pure (none, { st with recvBit := some b }) else pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if st.recvBit.isSome then some pk₀ else none))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        if st.recvBit.isSome && (pk == pk₀) then do
          let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
          let ct ← ProbOracleComp.sample (pvwSampleEncPairNonzero F desc crs pk₀ payload)
          pure (.inr (.inl .ack), { st with senderCT := some ct })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st => pure (.inr (.inl (.ct st.senderCT)), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      match st.recvOut, st.senderMsgs, st.recvBit with
      | none, some msgs, some b =>
        if st.senderCT == some ct then
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
        else pure (.inr (.inl .ack), st)
      | _, _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl _))), st => pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))), st => pure (.inr (.inr (.inr crs)), st)

/-- Private exact-sampling (`pvwUnifNonzeroExp` / `pvwUnifExp`) intermediate DDH distinguisher
used internally in the honest-sender hybrid step towards `pvwDDHDistinguisherSampled` (`0 ∉ C`). -/
private def pvwDDHDistinguisher (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  if (1 : Fin 2) ∈ C then
    fun κ desc h u v => do
      let z ← draw κ
      let crs : CRSTriple := { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v }
      (pvwFixedCRSMachine F desc crs C).run (Z κ z)
  else
    fun κ desc h a b => do
      let y ← pvwUnifExp (F.order desc)
      let z ← draw κ
      let wg := F.encode desc (F.generator desc)
      let wh := F.encode desc h
      let crs : CRSTriple := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }
      let pk₀ : PVWRecvMsg := { a := F.encode desc a, b := F.encode desc b }
      (pvwBothHonestMachine F.toPrimeOrderGroupFamily desc crs pk₀ false).run (Z κ z)

/-! ### Shared PMF helper -/

private theorem map_eq_bind_pure_map {α β γ : Type} (p : PMF (α × β)) (f : β → γ) :
    p.map (fun x => (x.1, f x.2)) = p.bind fun x => (PMF.pure (f x.2)).map (x.1, ·) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.pure_bind]

/-! ### Case 1: Corrupted receiver, honest sender (`C = {1}`) -/

private structure CRInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = crsOfExponents F desc α y z
  halpha : s.1.alpha = α.val
  hab : s.2.aborted = false
  hnone : s.1.simCT = none → s.2.receiverChoice = none ∧ s.2.delivered = false

private def crRep (p : PVWSimState × OTState Bool) : PVWState :=
  { senderMsgs := p.2.senderMsgs, senderCT := p.1.simCT }

private noncomputable def crBudget (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : PVWSimState × OTState Bool) : ℝ≥0∞ :=
  if s.1.simCT.isNone then (((2 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) else 0

private abbrev CRExactStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  pvwFixedStep F (d κ) (crsOfExponents Fp (d κ) α y z) {1} q (crRep s) =
    (pvwIdealStep F d κ {1} q s).map (fun p => (p.1, crRep p.2)) ∧
    ∀ p ∈ (pvwIdealStep F d κ {1} q s).support,
      CRInv Fp (d κ) α y z p.2 ∧ crBudget F (d κ) p.2 ≤ crBudget F (d κ) s

private theorem cr_closeTo_of_exact {β : Type} {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {κ : ℕ} {α y z : ZMod (F.order (d κ))}
    {q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    {s : PVWSimState × OTState Bool} (hex : CRExactStepProp F d κ α y z q s)
    {k₁ : PVWExecSpec q × PVWState → PMF β}
    {k₂ : PVWExecSpec q × (PVWSimState × OTState Bool) → PMF β}
    (hk : ∀ r s'', CRInv F.toPrimeOrderGroupFamily (d κ) α y z s'' →
      CloseTo ((PMF.pure (crRep s'')).bind fun t => k₁ (r, t)) (k₂ (r, s''))
        (crBudget F (d κ) s'')) :
    CloseTo
      ((PMF.pure (crRep s)).bind fun t =>
        (pvwFixedStep F (d κ) (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z) {1} q t).bind
          k₁)
      ((pvwIdealStep F d κ {1} q s).bind k₂) (crBudget F (d κ) s) :=
  Machine.closeTo_step_of_exact
    (M₁ := pvwFixedCRSMachine F (d κ) (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z) {1})
    (M₂ := pvwIdealFromInit F d κ {1}
      { crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z, alpha := α.val, y := y.val })
    ((PMF.pure_bind _ _).trans (hex.1.trans (map_eq_bind_pure_map _ crRep))) hex.2 hk

private theorem cr_closeTo_deliverPK_active {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool) (msgs : OTMessages Bool)
    (hs : CRInv F.toPrimeOrderGroupFamily (d κ) α y z (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hvalid : pvwValidRecvMsg F (d κ) pk = true)
    {k₁ : PVWExecSpec (.inr (.inr (.inl (.deliverPK pk)))) × PVWState → PMF β}
    {k₂ : PVWExecSpec (.inr (.inr (.inl (.deliverPK pk)))) × (PVWSimState × OTState Bool) → PMF β}
    (hk : ∀ r s'', CRInv F.toPrimeOrderGroupFamily (d κ) α y z s'' →
      CloseTo ((PMF.pure (crRep s'')).bind fun t => k₁ (r, t)) (k₂ (r, s''))
        (crBudget F (d κ) s'')) :
    CloseTo
      ((PMF.pure (crRep (stS, fSt))).bind fun t =>
        (pvwFixedStep F (d κ) (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z) {1}
          (.inr (.inr (.inl (.deliverPK pk)))) t).bind k₁)
      ((pvwIdealStep F d κ {1} (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt)).bind k₂)
      (crBudget F (d κ) (stS, fSt)) := by
  obtain ⟨A, B, rfl⟩ := exists_encode_of_validRecvMsg F (d κ) hvalid
  obtain ⟨hcrs, halpha, hab, hnone⟩ := hs
  have hrc : fSt.receiverChoice = none := (hnone hct).1
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only at hcrs halpha hab hrc
  hs_step [pvwFixedStep, crRep, pvwFixedCRSMachine, pvwOTSimAtIdeal, StateT.run, h0, h1, h10, hsm,
    hct, pvwValidRecvMsg_encode, evalFotSimProg_query_inl_of_mem h1, fot, OTState.status, hrc, hab,
    halpha, hcrs, OTState.receiverOutput]
  rw [show crBudget F (d κ) (stS, fSt) =
    (((2 * (F.order (d κ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) + 0 by simp [crBudget, hct]]
  have hm := closeTo_pvwSampleEncPairNonzero_messy_match F.toPrimeOrderGroupFamily (d κ) α y z hz
    A B msgs
  dsimp only at hm
  cases hb : pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) α.val
      { a := F.encode (d κ) A, b := F.encode (d κ) B } <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
    exact hm.bind fun ct _ => by
      simpa only [crRep, hsm, hab, hcrs, halpha, crBudget, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, PMF.pure_bind] using
        hk (.inr (.inl .ack))
          ({ stS with simCT := some ct }, { fSt with receiverChoice := some _, delivered := true })
          ⟨hcrs, halpha, hab, fun h => by cases h⟩

private theorem closeTo_fixedCRS_ideal_corruptReceiver_of_ne (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
    CloseTo ((pvwFixedCRSMachine F (d κ) crs {1}).run prog).eval
      ((pvwIdealFromInit F d κ {1} { crs := crs, alpha := α.val, y := y.val }).run prog).eval
      (((2 * (F.order (d κ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  refine Machine.closeTo_eval_run_of_kernel _ _ (CRInv F.toPrimeOrderGroupFamily (d κ) α y z)
    (fun s => PMF.pure (crRep s)) (crBudget F (d κ)) _ prog
    (by simp [pvwFixedCRSMachine, pvwIdealFromInit, crRep])
    (fun s hs => by
      supp_cases hs [pvwIdealFromInit]
      exact ⟨⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, by simp [crBudget]⟩)
    fun q ⟨stS, fSt⟩ k₁ k₂ hs hk => ?_
  have hcrs : stS.crs = _ := hs.hcrs
  rcases q with ⟨i, x⟩ | qNet
  · fin_cases i
    · refine cr_closeTo_of_exact (q := .inl (0, x)) ?_ hk
      rw [CRExactStepProp, pvwIdealStep_inl_of_notMem _ _ _ h0]
      cases x <;> cases hsm : fSt.senderMsgs
      case send.none msgs =>
        exact ⟨by simp [pvwFixedStep, crRep, pvwFixedCRSMachine, h0, fot, hsm, StateT.run],
          fun p hp => by
            hs_step [fot, hsm] at hp
            supp_cases hp
            exact ⟨⟨hs.hcrs, hs.halpha, hs.hab, hs.hnone⟩, le_rfl⟩⟩
      all_goals simp [pvwFixedStep, crRep, pvwFixedCRSMachine, h0, fot, hsm, StateT.run, hs]
    · exact cr_closeTo_of_exact (q := .inl (1, x)) (by
        simp [CRExactStepProp, pvwIdealStep_inl_of_mem _ _ _ h1, pvwFixedStep, crRep,
          pvwFixedCRSMachine, h1, StateT.run, hs]) hk
  · rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
    case inr.inl.deliverPK =>
      cases hct : stS.simCT <;> cases hsm : fSt.senderMsgs <;>
        cases hv : pvwValidRecvMsg F (d κ) pk
      case none.some.true msgs =>
        exact cr_closeTo_deliverPK_active F d κ α y z hz pk stS fSt msgs hs hct hsm hv hk
      all_goals
        exact cr_closeTo_of_exact (by
          simp [CRExactStepProp, pvwIdealStep_inr, pvwFixedStep, crRep, pvwFixedCRSMachine,
            pvwOTSimAtIdeal, h0, h1, hct, hsm, hv, StateT.run, evalFotSimProg_bind,
            evalFotSimProg_query_inr, fot, OTState.status, hs]) hk
    all_goals
      exact cr_closeTo_of_exact (by
        simp [CRExactStepProp, pvwIdealStep_inr, pvwFixedStep, crRep, pvwFixedCRSMachine,
          pvwOTSimAtIdeal, h0, h1, hcrs, StateT.run, hs]) hk

private theorem advantage_pvwOT_corruptReceiver_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) {1} Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) {1} Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ) +
      3 * (F.order (d κ) : ℝ≥0)⁻¹ := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  let ddhRand := F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
    (pvwDDHDistinguisher F {1} Z draw) κ
  have hreal : ((draw κ).eval.bind fun w =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) {1} Z κ w).eval) =
      F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F {1} Z draw) κ := by
    simp only [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS]
    rhl_swap left crs to_front
    simp only [pvwRealCRS_eval, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure,
      eval_ddhRealExperiment, pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind,
      PMF.bind_bind, PMF.pure_bind, crsOfExponents]
  rw [hreal]
  refine (Game.advantage_triangle _ ddhRand _).trans (add_le_add le_rfl ?_)
  simp_rw [ddhRand, exec, eval_exec_pvwIdeal_eq_bind_init]
  simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure, eval_ddhRandomExperiment,
    pvwDDHDistinguisher, pvwOTSimAtIdeal, h0, h1, not_false_eq_true, decide_true, Bool.and_self,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp, PMF.bind_bind,
    PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val]
  peel_binds α y
  rw [PMF.bind_comm (draw κ).eval,
    show 3 * (F.order (d κ) : ℝ≥0)⁻¹ = (F.order (d κ) : ℝ≥0)⁻¹ + 2 * (F.order (d κ) : ℝ≥0)⁻¹ by
      ring]
  refine Game.advantage_uniform_bind_le_of_ne (α * y) _ _ (2 * (F.order (d κ) : ℝ≥0)⁻¹)
    fun z hz => ?_
  peel_binds w
  exact Game.closeTo_iff_advantage_le.mp
    (closeTo_fixedCRS_ideal_corruptReceiver_of_ne F d κ α y z hz (Z κ w))

/-! ### Case 2: Both parties honest (`C = ∅`) -/

private abbrev bhEagerPKMachine (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (samplePK : ProbComp PVWRecvMsg) (dummy : Bool) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine samplePK ({} : PVWBothHonestState)
    fun pk => (pvwBothHonestMachine F desc crs pk dummy).handle

private noncomputable def bhEagerStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (dummy : Bool) (q) (p : PVWBothHonestState × PVWRecvMsg) :
    PMF (PVWExecSpec q × (PVWBothHonestState × PVWRecvMsg)) :=
  (Machine.closeEval (((pvwBothHonestMachine F desc crs p.2 dummy).handle q).run p.1)).map
    fun x => (x.1, (x.2, p.2))

private def sampleDecPK (F : PrimeOrderGroupFamily) (desc : F.Desc) (α : ZMod (F.order desc)) :
    ProbComp PVWRecvMsg := do
  let w ← pvwUnifExp (F.order desc); let g := F.generator desc
  return { a := F.encode desc ((w : ZMod (F.order desc)) • g)
           b := F.encode desc ((α * (w : ZMod (F.order desc))) • g) }

private def sampleRandPK (F : PrimeOrderGroupFamily) (desc : F.Desc) : ProbComp PVWRecvMsg := do
  let w₁ ← pvwUnifExp (F.order desc); let w₂ ← pvwUnifExp (F.order desc)
  let wg := F.encode desc (F.generator desc)
  return { a := F.smul (desc, w₁, wg), b := F.smul (desc, w₂, wg) }

private noncomputable def bhLazyKernel {S : Type} (base : S → PVWBothHonestState)
    (pkOf : S → Option PVWRecvMsg) (samplePK : ProbComp PVWRecvMsg) (s : S) :
    PMF (PVWBothHonestState × PVWRecvMsg) :=
  match pkOf s with
  | some pk => PMF.pure (base s, pk)
  | none => samplePK.eval.map (base s, ·)

private theorem bhLazy_det {S : Type} {F : PrimeOrderGroupFamily} {desc : F.Desc} {crs : CRSTriple}
    {dummy : Bool} {base : S → PVWBothHonestState} {pkOf : S → Option PVWRecvMsg}
    {samplePK : ProbComp PVWRecvMsg} {Inv : S → Prop}
    {stepS : (q : _) → S → PMF (PVWExecSpec q × S)} {q} {s s' : S} (r : PVWExecSpec q)
    (hpk : pkOf s' = pkOf s) (hinv : Inv s')
    (h1 : ∀ pk, ((pvwBothHonestMachine F desc crs pk dummy).handle q).run (base s) =
      pure (r, base s'))
    (h2 : stepS q s = PMF.pure (r, s')) :
    ((bhLazyKernel base pkOf samplePK s).bind fun p => bhEagerStep F desc crs dummy q p) =
      (stepS q s).bind (fun z => (bhLazyKernel base pkOf samplePK z.2).map (z.1, ·)) ∧
      ∀ z ∈ (stepS q s).support, Inv z.2 := by
  have h1' : ∀ pk, bhEagerStep F desc crs dummy q (base s, pk) = PMF.pure (r, (base s', pk)) :=
    fun pk => by
      dsimp only [bhEagerStep]; rw [h1 pk]
      exact (congrArg (PMF.map _) (Machine.closeEval_pure _)).trans (PMF.pure_map _ _)
  refine ⟨?_, fun z hz => by rw [h2, PMF.mem_support_pure_iff] at hz; cases hz; exact hinv⟩
  rw [h2, PMF.pure_bind]; dsimp only [bhLazyKernel]; rw [hpk]
  cases pkOf s with
  | some pk => rw [PMF.pure_bind, h1' pk, PMF.pure_map]
  | none =>
    rw [PMF.bind_map, PMF.map_comp]; simp only [Function.comp_def, h1', ← PMF.bind_pure_comp]

private structure BHRealInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (st : PVWState) : Prop where
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      rc.pk = pvwChoosePK F desc (crsOfExponents F desc α y (α * y)) rc.bit rc.rand
  hct : ∀ ct, st.senderCT = some ct →
    ∃ msgs rc, st.senderMsgs = some msgs ∧ st.recvChoice = some rc ∧
      pvwDecrypt F desc rc.bit rc.rand ct = msgs.select rc.bit

private def bhRealBase (st : PVWState) : PVWBothHonestState :=
  { senderMsgs := st.senderMsgs, senderCT := st.senderCT,
    recvBit := st.recvChoice.map (·.bit), recvOut := st.recvOut }

private abbrev BHRealStepProp (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (st : PVWState) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp desc α y (α * y)
  let ker := bhLazyKernel bhRealBase (fun s => s.recvChoice.map (·.pk)) (sampleDecPK Fp desc α)
  ((ker st).bind fun p => bhEagerStep Fp desc crs false q p) =
    (pvwFixedUnifRecvStep F desc crs ∅ q st).bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwFixedUnifRecvStep F desc crs ∅ q st).support, BHRealInv Fp desc α y z.2

local macro "bh_real_det " h:ident r:term:max : tactic =>
  `(tactic| exact bhLazy_det $r rfl $h
    (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, *])
    (by simp [pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine, StateT.run, *]))

private theorem bhReal_step_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inl (i, x)) st := by
  fin_cases i
  · change BHRealStepProp F desc α y (.inl (0, x)) st
    cases x <;> cases hsm : st.senderMsgs
    case send.none msgs =>
      refine bhLazy_det (s' := { st with senderMsgs := some msgs }) none rfl
        ⟨hs.hrc, fun ct h => by
          rcases hs.hct ct h with ⟨_, _, hm, _⟩
          simp [hsm] at hm⟩
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, hsm])
        (by simp [pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine,
          StateT.run, hsm])
    all_goals bh_real_det hs none
  · change BHRealStepProp F desc α y (.inl (1, x)) st
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases x with
    | choose b =>
      cases hrc : st.recvChoice with
      | some _ => bh_real_det hs none
      | none =>
        refine ⟨?_, fun z hz => ?_⟩
        · hs_step [bhLazyKernel, bhRealBase, hrc, bhEagerStep, pvwBothHonestMachine,
            pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, h10, StateT.run, sampleDecPK,
            bind_eval_pvwUnifExp, ZMod.natCast_zmod_val]
          let e : ZMod (F.order desc) ≃ ZMod (F.order desc) :=
            if b then Equiv.addRight y else Equiv.refl _
          rw [← PMF.uniformOfFintype_bind_equiv e]
          refine congrArg _ (funext fun r => ?_)
          have hpk := pvwChoosePK_decMode F.toPrimeOrderGroupFamily desc α y r b
          cases b <;>
            simp only [e, Equiv.coe_addRight, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte]
              at hpk ⊢ <;>
            rw [hpk]
        · hs_step [pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, h10, StateT.run, hrc,
            bind_eval_pvwUnifExp] at hz
          supp_cases hz with ⟨r, -, rfl⟩
          refine ⟨fun _ h => Option.some.inj h ▸ ⟨r.val_lt, rfl⟩, fun ct h => ?_⟩
          rcases hs.hct ct h with ⟨_, _, _, hc, _⟩
          simp [hrc] at hc
    | query => bh_real_det hs st.recvOut
    | send _ => bh_real_det hs none

private theorem bhReal_step_deliverPK (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (pk : PVWRecvMsg) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr (.inr (.inl (.deliverPK pk)))) st := by
  cases hsm : st.senderMsgs <;> cases hct : st.senderCT <;> cases hrc : st.recvChoice
  case some.none.some msgs rc =>
    by_cases hpk : pk = rc.pk
    · subst hpk
      refine ⟨?_, fun z hz => ?_⟩
      · hs_step [bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachine,
          pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine, StateT.run, hsm,
          hct, hrc]
      · hs_step [pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine,
          pvwSampleEncPairNonzero, StateT.run, hsm, hct, hrc] at hz
        supp_cases hz with ⟨s₀, -, t₀, -, s₁, -, t₁, -, rfl⟩
        refine ⟨fun rc' h => hs.hrc rc' (hrc.trans h), fun _ h => ?_⟩
        cases h
        refine ⟨msgs, rc, rfl, rfl, ?_⟩
        rw [(hs.hrc rc hrc).2]
        exact pvwDecrypt_encryptPairNonzero_correct F.toPrimeOrderGroupFamily desc α y (α * y)
          rc.bit rc.rand s₀ t₀ s₁ t₁ msgs
    · have hne1 : (some rc.pk == some pk) = false :=
        beq_false_of_ne fun h => hpk (Option.some.inj h).symm
      simp [BHRealStepProp, bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachine,
        pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine, StateT.run, hsm,
        hct, hrc, hpk, hne1, hs]
  all_goals bh_real_det hs (Sum.inr (.inl .ack))

private theorem bhReal_step_deliverCT (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (ct : PVWSendMsg) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr (.inr (.inl (.deliverCT ct)))) st := by
  cases ho : st.recvOut <;> cases hrc : st.recvChoice
  case none.some rc =>
    by_cases hmatch : st.senderCT = some ct
    · obtain ⟨msgs, rc', hsm, hrc', hdec⟩ := hs.hct ct hmatch
      obtain rfl : rc = rc' := Option.some.inj (hrc.symm.trans hrc')
      exact bhLazy_det (s' := { st with recvOut := some (.delivered (msgs.select rc.bit)) })
        (Sum.inr (.inl .ack)) rfl ⟨hs.hrc, hs.hct⟩
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, ho, hrc, hsm, hmatch])
        (by simp [pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine, StateT.run,
          ho, hrc, hmatch, hdec])
    · have hne : (st.senderCT == some ct) = false := beq_false_of_ne hmatch
      cases hsm : st.senderMsgs <;> bh_real_det hs (Sum.inr (.inl .ack))
  all_goals bh_real_det hs (Sum.inr (.inl .ack))

private theorem bhReal_step_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr qNet) st := by
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · bh_real_det hs (Sum.inl none)
  · cases hrc : st.recvChoice with
    | none => bh_real_det hs (Sum.inr (.inl (.pk none)))
    | some _ =>
      simp [BHRealStepProp, bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachine,
        pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine, StateT.run, hrc, hs]
  · exact bhReal_step_deliverPK F desc α y pk st hs
  · bh_real_det hs (Sum.inr (.inl (.ct st.senderCT)))
  · exact bhReal_step_deliverCT F desc α y ct st hs
  · cases ho : st.recvOut with
    | some _ => bh_real_det hs (Sum.inr (.inl .ack))
    | none =>
      exact bhLazy_det (s' := { st with recvOut := some .aborted }) (Sum.inr (.inl .ack)) rfl
        ⟨hs.hrc, hs.hct⟩
        (fun _ => by simp [bhRealBase, pvwBothHonestMachine, StateT.run, ho])
        (by simp [pvwFixedUnifRecvStep, pvwFixedCRSMachineUnifRecv, pvwFixedCRSMachine, StateT.run,
          ho])
  · bh_real_det hs (Sum.inr (.inr (.inl none)))
  · exact bhLazy_det (Sum.inr (.inr (.inr crs))) rfl hs (fun _ => rfl) rfl

private theorem closeTo_bothHonest_false_true_of_ne (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y w₁ w₂ : ZMod (F.order desc)) (hw : w₂ ≠ α * w₁)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := crsOfExponents F desc α y (α * y)
    let pk₀ : PVWRecvMsg :=
      { a := F.encode desc (w₁ • F.generator desc), b := F.encode desc (w₂ • F.generator desc) }
    CloseTo ((pvwBothHonestMachine F desc crs pk₀ false).run prog).eval
      ((pvwBothHonestMachine F desc crs pk₀ true).run prog).eval
      (((4 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  intro crs pk₀
  let bud (st : PVWBothHonestState) : ℝ≥0∞ :=
    if st.senderCT.isNone then (((4 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) else 0
  refine Machine.closeTo_eval_run (pvwBothHonestMachine F desc crs pk₀ false)
    (pvwBothHonestMachine F desc crs pk₀ true) Eq bud (bud {}) prog
    (fun k₁ k₂ hk => by
      dsimp only [pvwBothHonestMachine] at k₁ k₂ hk ⊢
      simpa only [ProbComp.eval_pure, PMF.pure_bind] using hk {} {} rfl)
    fun q s₁ st k₁ k₂ hEq hk => ?_
  dsimp only [pvwBothHonestMachine] at s₁ st k₁ k₂ hEq hk
  subst s₁
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  case inr.inr.inl.deliverPK =>
    dsimp only [pvwBothHonestMachine, StateT.run]
    rcases hsm : st.senderMsgs with _ | msgs <;> rcases hct : st.senderCT with _ | sct
    case some.none =>
      by_cases hcond : (st.recvBit.isSome && (pk == pk₀)) = true
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_bind,
          Machine.closeEval_sample, Machine.closeEval_pure, PMF.bind_bind, PMF.pure_bind]
        rw [show bud st = (((4 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) + 0 by simp [bud, hct]]
        exact (closeTo_pvwSampleEncPairNonzero_messy_both F desc α y w₁ w₂ hw msgs).bind
          fun _ _ => (hk (.inr (.inl .ack)) _ _ rfl).mono (by simp [bud])
      · simpa only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
          Machine.closeEval_pure, PMF.pure_bind] using hk _ _ _ rfl
    all_goals simpa only [Machine.closeEval_pure, PMF.pure_bind] using hk _ _ _ rfl
  all_goals
    refine CloseTo.bind_right _ fun y hy => (hk y.1 y.2 y.2 rfl).mono ?_
    dsimp only [pvwBothHonestMachine, StateT.run] at hy
    repeat' split at hy
    all_goals
      supp_cases hy [Machine.closeEval_pure]
      exact le_rfl

private structure BHIdealInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = crsOfExponents F desc α y (α * y)
  hdone : s.1.recDone = (s.2.delivered || s.2.aborted)
  hpk : s.1.simPK.isSome → s.2.receiverChoice.isSome
  hct : s.1.simCT.isSome → s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.1.simPK.isSome
  hdel : s.2.delivered = true →
    s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.2.aborted = false ∧ s.1.simCT.isSome
  hab : s.2.aborted = true → s.2.delivered = false

private theorem BHIdealInv.out_some {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS : PVWSimState} {fSt : OTState Bool}
    (hs : BHIdealInv F desc α y (stS, fSt)) (hd : stS.recDone = true) :
    ∃ o, fSt.receiverOutput = some o :=
  otState_receiverOutput_exists (hs.hdone.symm.trans hd) fun hdel =>
    let ⟨hm, hr, hab, _⟩ := hs.hdel hdel; ⟨hm, hr, hab⟩

private theorem BHIdealInv.withSimCT {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS stS' : PVWSimState} {fSt : OTState Bool}
    {msgs : OTMessages Bool} {b : Bool} (hs : BHIdealInv F desc α y (stS, fSt))
    (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b)
    (hcrs : stS'.crs = stS.crs) (hdone : stS'.recDone = stS.recDone)
    (hpk' : stS'.simPK.isSome = true) (hct' : stS'.simCT.isSome = true) :
    BHIdealInv F desc α y (stS', fSt) :=
  ⟨hcrs.trans hs.hcrs, hdone.trans hs.hdone, (fun _ => by simp [hrc]),
    (fun _ => ⟨by simp [hsm], by simp [hrc], hpk'⟩),
    (fun hd => by have h := hs.hdel hd; exact ⟨h.1, h.2.1, h.2.2.1, hct'⟩), hs.hab⟩

private def bhIdealBase (s : PVWSimState × OTState Bool) : PVWBothHonestState :=
  { senderMsgs := s.2.senderMsgs, senderCT := s.1.simCT,
    recvBit := s.2.receiverChoice, recvOut := s.2.receiverOutput }

private abbrev BHIdealStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp (d κ) α y (α * y)
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  ((ker s).bind fun p => bhEagerStep Fp (d κ) crs true q p) =
    (pvwIdealStep F d κ ∅ q s).bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwIdealStep F d κ ∅ q s).support, BHIdealInv Fp (d κ) α y z.2

local macro "bh_ideal_det " h:ident r:term:max : tactic =>
  `(tactic| exact bhLazy_det $r rfl $h
    (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, *])
    (by simp [pvwIdealStep_inr, pvwIdealStep_inl_of_notMem, Finset.notMem_empty,
      pvwOTSimAtIdeal, evalFotSimProg_bind, evalFotSimProg_query_inr, fot, OTState.status,
      StateT.run, *]))

private theorem bhIdeal_step_recDone (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) {nq : PVWNetQ} (stS : PVWSimState)
    (fSt : OTState Bool) (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hd : stS.recDone = true) (hnq : (∃ ct, nq = .deliverCT ct) ∨ nq = .abort) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl nq))) (stS, fSt) := by
  obtain ⟨o, ho⟩ := hs.out_some hd
  rcases hnq with ⟨ct, rfl⟩ | rfl <;> bh_ideal_det hs (Sum.inr (.inl .ack))

private def bhIdealDeliverPKCont (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk pk₀ : PVWRecvMsg) (st1 : PVWSimState) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState) :=
  if pk = pk₀ then do
    let ct ← ProbOracleComp.sample (pvwSampleEncPairNonzero F desc crs pk₀ ⟨false, false⟩)
    pure (.inr (.inl .ack), { st1 with simCT := some ct })
  else pure (.inr (.inl .ack), st1)

private theorem bhIdeal_deliverPK_cont (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk pk₀ : PVWRecvMsg) (stS st1 : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b)
    (hcrs1 : st1.crs = stS.crs) (hdone1 : st1.recDone = stS.recDone) (hct1 : st1.simCT = none)
    (hpk1 : st1.simPK.map (·.pk) = some pk₀) :
    let Fp := F.toPrimeOrderGroupFamily; let crs := crsOfExponents Fp (d κ) α y (α * y)
    let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
    let step := (evalFotSimProg ∅ (bhIdealDeliverPKCont Fp (d κ) stS.crs pk pk₀ st1) fSt).map
      fun ((r, st'), fs') => (r, (st', fs'))
    bhEagerStep Fp (d κ) crs true (.inr (.inr (.inl (.deliverPK pk))))
        (bhIdealBase (stS, fSt), pk₀) =
      step.bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ step.support, BHIdealInv Fp (d κ) α y z.2 := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hpk1Some : st1.simPK.isSome = true := by
    cases hp : st1.simPK <;> simp [hp] at hpk1 ⊢
  by_cases heq : pk = pk₀
  · refine ⟨?_, fun z hz => ?_⟩
    · hs_step [bhIdealDeliverPKCont, heq, bhEagerStep, bhIdealBase, bhLazyKernel,
        pvwBothHonestMachine, StateT.run, hsm, hct, hrc, hcrs, hpk1]
    · supp_cases hz [bhIdealDeliverPKCont, heq, evalFotSimProg_bind, evalFotSimProg_sample,
        evalFotSimProg_pure]
      exact hs.withSimCT hsm hrc hcrs1 hdone1 hpk1Some rfl
  · have hne : (pk == pk₀) = false := beq_false_of_ne heq
    refine ⟨?_, fun z hz => ?_⟩
    · hs_step [bhIdealDeliverPKCont, heq, hne, bhEagerStep, bhIdealBase, bhLazyKernel,
        pvwBothHonestMachine, StateT.run, hsm, hct, hct1, hrc, hpk1]
    · supp_cases hz [bhIdealDeliverPKCont, heq, evalFotSimProg_pure]
      exact ⟨hcrs1.trans hs.hcrs, hdone1.trans hs.hdone, (fun _ => by simp [hrc]),
        (fun h => by simp [hct1] at h),
        (fun hd => by
          have h := hs.hdel hd
          simp [hct] at h),
        hs.hab⟩

private theorem bhIdeal_step_deliverPK_ready (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk : PVWRecvMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hrc : fSt.receiverChoice = some b) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  let Fp := F.toPrimeOrderGroupFamily
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  rw [BHIdealStepProp]
  cases hpk : stS.simPK with
  | some sp =>
    have hsim : pvwIdealStep F d κ ∅ (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
        (evalFotSimProg ∅ (bhIdealDeliverPKCont Fp (d κ) stS.crs pk sp.pk stS) fSt).map
          (fun ((r, st'), fs') => (r, (st', fs'))) := by
      hs_step [pvwOTSimAtIdeal, StateT.run, hct, hpk, fot, OTState.status, hsm, hrc,
        bhIdealDeliverPKCont, Fp]
    rw [hsim]
    change ((ker (stS, fSt)).bind _) = _ ∧ _
    rw [show ker (stS, fSt) = PMF.pure (bhIdealBase (stS, fSt), sp.pk) by
        simp [ker, bhLazyKernel, hpk], PMF.pure_bind]
    exact bhIdeal_deliverPK_cont F d κ α y pk sp.pk stS stS fSt msgs b hs hct hsm hrc rfl rfl hct
      (by simp [hpk])
  | none =>
    have hcont (p) := bhIdeal_deliverPK_cont F d κ α y pk p stS { stS with simPK := some ⟨p, 0⟩ }
      fSt msgs b hs hct hsm hrc rfl rfl hct rfl
    have hsim : pvwIdealStep F d κ ∅ (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
        (sampleRandPK Fp (d κ)).eval.bind fun p =>
          (evalFotSimProg ∅
            (bhIdealDeliverPKCont Fp (d κ) stS.crs pk p { stS with simPK := some ⟨p, 0⟩ }) fSt).map
            (fun ((r, st'), fs') => (r, (st', fs'))) := by
      hs_step [pvwOTSimAtIdeal, StateT.run, hct, hpk, fot, OTState.status, hsm, hrc, sampleRandPK,
        bhIdealDeliverPKCont, Fp]
    rw [hsim]
    refine ⟨?_, fun z hz => by
        obtain ⟨p, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        exact (hcont p).2 z hz⟩
    change ((ker (stS, fSt)).bind _) = _
    rw [show ker (stS, fSt) = (sampleRandPK Fp (d κ)).eval.map (bhIdealBase (stS, fSt), ·) by
        simp [ker, bhLazyKernel, hpk], PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (funext fun p => (hcont p).1)

private theorem bhIdeal_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (i : Fin 2) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inl (i, x)) (stS, fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnoDel : fSt.senderMsgs = none ∨ fSt.receiverChoice = none → fSt.delivered = false := by
    intro h
    cases hd : fSt.delivered with
    | false => rfl
    | true =>
      have := hs.hdel hd
      rcases h with hm | hr <;> simp_all
  fin_cases i
  · change BHIdealStepProp F d κ α y (.inl (0, x)) (stS, fSt)
    cases x <;> cases hsm : fSt.senderMsgs
    case send.none msgs =>
      have hdF := hnoDel (Or.inl hsm)
      refine bhLazy_det (s' := (stS, { fSt with senderMsgs := some msgs })) none rfl
        ⟨hs.hcrs, hs.hdone, hs.hpk, (fun h => by simpa [hsm] using (hs.hct h).1),
          (fun hd => by simp [hdF] at hd), hs.hab⟩
        (fun _ => by
          simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hsm, OTState.receiverOutput, hdF])
        (by simp [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 0), fot, hsm])
    all_goals bh_ideal_det hs none
  · change BHIdealStepProp F d κ α y (.inl (1, x)) (stS, fSt)
    cases x with
    | choose b =>
      cases hrc : fSt.receiverChoice with
      | none =>
        have hdF := hnoDel (Or.inr hrc)
        refine bhLazy_det (s' := (stS, { fSt with receiverChoice := some b })) none rfl
          ⟨hs.hcrs, hs.hdone, (fun _ => rfl), (fun h => by simpa [hrc] using (hs.hct h).2.1),
            (fun hd => by simp [hdF] at hd), hs.hab⟩
          (fun _ => by
            simp [bhIdealBase, pvwBothHonestMachine, StateT.run, h10, hrc,
              OTState.receiverOutput, hdF])
          (by simp [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1), fot, h10, hrc])
      | some _ => bh_ideal_det hs none
    | query => bh_ideal_det hs fSt.receiverOutput
    | send _ => bh_ideal_det hs none

private theorem bhIdeal_step_readPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  cases hrc : fSt.receiverChoice with
  | none =>
    have hpkN : stS.simPK = none := by
      cases hp : stS.simPK <;> [rfl; simpa [hrc] using hs.hpk (by simp [hp])]
    bh_ideal_det hs (Sum.inr (.inl (.pk none)))
  | some _ =>
    rw [BHIdealStepProp, pvwIdealStep_inr]
    cases hpk : stS.simPK with
    | some _ =>
      simp [bhLazyKernel, bhIdealBase, bhEagerStep, pvwBothHonestMachine, pvwOTSimAtIdeal,
        StateT.run, hpk, hrc, hs]
    | none =>
      refine ⟨by hs_step [bhLazyKernel, bhIdealBase, bhEagerStep, pvwBothHonestMachine,
          pvwOTSimAtIdeal, sampleRandPK, StateT.run, hpk, hrc, fot, OTState.status],
        fun z hz => by
          hs_step [pvwOTSimAtIdeal, StateT.run, hpk, fot, OTState.status, hrc] at hz
          supp_cases hz
          exact ⟨hcrs, hs.hdone, (fun _ => by simp [hrc]),
            (fun h => ⟨(hs.hct h).1, by simp [hrc], rfl⟩), hs.hdel, hs.hab⟩⟩

private theorem bhIdeal_step_deliverCT (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (ct : PVWSendMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) := by
  have hcrs : stS.crs = crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  cases hd : stS.recDone with
  | true => exact bhIdeal_step_recDone F d κ α y stS fSt hs hd (.inl ⟨ct, rfl⟩)
  | false =>
    obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (hs.hdone.symm.trans hd)
    dsimp only at hdel hab
    have ho : fSt.receiverOutput = none := by simp [OTState.receiverOutput, hdel, hab]
    by_cases hmatch : stS.simCT = some ct
    · obtain ⟨hm, hr, _⟩ := hs.hct (by simp [hmatch])
      cases hsm : fSt.senderMsgs <;> [simp [hsm] at hm; skip]
      cases hrc : fSt.receiverChoice <;> [simp [hrc] at hr; skip]
      refine bhLazy_det (s' := ({ stS with recDone := true }, { fSt with delivered := true }))
        (Sum.inr (.inl .ack)) rfl
        ⟨hcrs, rfl, hs.hpk, hs.hct,
          (fun _ => ⟨by simp [hsm], by simp [hrc], hab, by simp [hmatch]⟩),
          (fun h => by simp [hab] at h)⟩
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hmatch, hsm, hrc, hdel,
          hab, OTState.receiverOutput])
        (by hs_step [pvwOTSimAtIdeal, hd, hmatch, StateT.run, fot, hsm, hrc, hab])
    · have hne : (stS.simCT == some ct) = false := beq_false_of_ne hmatch
      cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice <;>
        bh_ideal_det hs (Sum.inr (.inl .ack))

private theorem bhIdeal_step_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr qNet) (stS, fSt) := by
  let crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)
  have hcrs : stS.crs = crs := hs.hcrs
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · bh_ideal_det hs (Sum.inl none)
  · exact bhIdeal_step_readPK F d κ α y stS fSt hs
  · cases hct : stS.simCT <;> cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice
    case none.some.some =>
      exact bhIdeal_step_deliverPK_ready F d κ α y pk stS fSt _ _ hs hct hsm hrc
    all_goals bh_ideal_det hs (Sum.inr (.inl .ack))
  · bh_ideal_det hs (Sum.inr (.inl (.ct stS.simCT)))
  · exact bhIdeal_step_deliverCT F d κ α y ct stS fSt hs
  · cases hd : stS.recDone with
    | true => exact bhIdeal_step_recDone F d κ α y stS fSt hs hd (.inr rfl)
    | false =>
      obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (hs.hdone.symm.trans hd)
      dsimp only at hdel hab
      exact bhLazy_det (s' := ({ stS with recDone := true }, { fSt with aborted := true }))
        (Sum.inr (.inl .ack)) rfl
        ⟨hcrs, by simp, hs.hpk, hs.hct, (fun h => by simp [hdel] at h), (fun _ => hdel)⟩
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachine, StateT.run, hdel, hab,
          OTState.receiverOutput])
        (by hs_step [pvwOTSimAtIdeal, hd, StateT.run, fot, hdel])
  · bh_ideal_det hs (Sum.inr (.inr (.inl none)))
  · exact bhLazy_det (Sum.inr (.inr (.inr crs))) rfl hs (fun _ => rfl)
      (by simp [pvwIdealStep_inr, pvwOTSimAtIdeal, StateT.run, hcrs])

private theorem eval_run_eq_bind_bothHonest {M : Machine OracleSpec.empty PVWExecSpec}
    (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (samplePK : ProbComp PVWRecvMsg) (dummy : Bool)
    (Inv : M.State → Prop) (base : M.State → PVWBothHonestState)
    (pkOf : M.State → Option PVWRecvMsg) (s₀ : M.State)
    (hinit : M.init = pure s₀) (hinv₀ : Inv s₀) (hbase₀ : base s₀ = {}) (hpk₀ : pkOf s₀ = none)
    (hstep : ∀ q s, Inv s →
      ((bhLazyKernel base pkOf samplePK s).bind fun p => bhEagerStep F desc crs dummy q p) =
        (Machine.closeEval ((M.handle q).run s)).bind
          (fun z => (bhLazyKernel base pkOf samplePK z.2).map (z.1, ·)) ∧
      ∀ z ∈ (Machine.closeEval ((M.handle q).run s)).support, Inv z.2)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    (M.run prog).eval = samplePK.eval.bind fun pk =>
      ((pvwBothHonestMachine F desc crs pk dummy).run prog).eval :=
  (Machine.eval_run_eq_of_kernel (bhEagerPKMachine F desc crs samplePK dummy) M Inv
    (bhLazyKernel base pkOf samplePK)
    (fun q s hs => (congrArg _ (funext fun _ => Machine.closeEval_map _ _)).trans (hstep q s hs).1)
    (fun q s hs => (hstep q s hs).2)
    (by simp [bhEagerPKMachine, paramInitMachine, hinit, bhLazyKernel, hbase₀, hpk₀])
    (fun s hs => by
      supp_cases hs [hinit]
      exact hinv₀) prog).symm.trans
    (eval_run_paramInitMachine samplePK ({} : PVWBothHonestState)
      (fun pk => (pvwBothHonestMachine F desc crs pk dummy).handle) prog)

private theorem bhReal_pt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwFixedCRSMachineUnifRecv F desc (crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
        ∅).run prog).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r =>
        ((pvwBothHonestMachine F.toPrimeOrderGroupFamily desc
          (crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
          { a := F.encode desc (r • F.generator desc),
            b := F.encode desc ((α * r) • F.generator desc) } false).run prog).eval := by
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp desc α y (α * y)
  refine (eval_run_eq_bind_bothHonest (M := pvwFixedCRSMachineUnifRecv F desc crs ∅) Fp desc crs
    (sampleDecPK Fp desc α) false (BHRealInv Fp desc α y) bhRealBase
    (fun s => s.recvChoice.map (·.pk)) {} rfl
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ rfl rfl
    (fun q st hs => match q with
      | .inl p => bhReal_step_inl F desc α y p.1 p.2 st hs
      | .inr qn => bhReal_step_inr F desc α y qn st hs) prog).trans ?_
  simp only [sampleDecPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, ZMod.natCast_zmod_val, crs, Fp]

private theorem bhIdeal_pt (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (α y : ZMod (F.order (d κ))) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwIdealFromInit F d κ ∅
        { crs := crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y),
          alpha := α.val, y := y.val }).run prog).eval =
      (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₁ =>
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₂ =>
          ((pvwBothHonestMachine F.toPrimeOrderGroupFamily (d κ)
            (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))
            { a := F.encode (d κ) (w₁ • F.generator (d κ)),
              b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run prog).eval := by
  let Fp := F.toPrimeOrderGroupFamily
  let crs := crsOfExponents Fp (d κ) α y (α * y)
  refine (eval_run_eq_bind_bothHonest
    (M := pvwIdealFromInit F d κ ∅ { crs := crs, alpha := α.val, y := y.val }) Fp (d κ) crs
    (sampleRandPK Fp (d κ)) true (BHIdealInv Fp (d κ) α y) bhIdealBase
    (fun t => t.1.simPK.map (·.pk)) ({ crs := crs, alpha := α.val, y := y.val }, {}) rfl
    ⟨rfl, rfl, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h)⟩
    (by simp [bhIdealBase, OTState.receiverOutput]) rfl
    (fun q s hs => match q with
      | .inl p => bhIdeal_step_inl F d κ α y p.1 p.2 s.1 s.2 hs
      | .inr qn => bhIdeal_step_inr F d κ α y qn s.1 s.2 hs) prog).trans ?_
  simp only [sampleRandPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, crs, Fp]

private theorem bothHonest_ideal_eq (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let uQ := PMF.uniformOfFintype (ZMod (F.order (d κ)))
    ((draw κ).eval.bind fun w =>
      (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) ∅ Z κ w).eval) =
      uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachine Fp (d κ) (crsOfExponents Fp (d κ) α y (α * y))
            { a := F.encode (d κ) (w₁ • F.generator (d κ)),
              b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run (Z κ w)).eval := by
  dsimp only
  simp_rw [exec, eval_exec_pvwIdeal_eq_bind_init]
  simp only [pvwOTSimAtIdeal, Finset.notMem_empty, decide_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  rhl_swap right y before w₁
  rhl_swap right w to_front
  refine congrArg (PMF.bind _) (funext fun w => congrArg (PMF.bind _) (funext fun α =>
    congrArg (PMF.bind _) (funext fun y => ?_)))
  rw [mul_comm y α]
  exact bhIdeal_pt F d κ α y (Z κ w)

private theorem advantage_pvwOT_bothHonest_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) ∅ Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F ∅ Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F ∅ Z draw) κ) +
      6 * (F.order (d κ) : ℝ≥0)⁻¹ := by
  let Fp := F.toPrimeOrderGroupFamily
  let uQ := PMF.uniformOfFintype (ZMod (F.order (d κ)))
  let ddhR := Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ
  let ddhRand := Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ
  have hrealUnif : ((draw κ).eval.bind fun w => uQ.bind fun α => uQ.bind fun y =>
      ((pvwFixedCRSMachineUnifRecv F (d κ) (crsOfExponents Fp (d κ) α y (α * y)) ∅).run
        (Z κ w)).eval) = ddhR := by
    dsimp only [Fp, uQ]
    simp_rw [bhReal_pt]
    simp only [ddhR, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure,
      eval_ddhRealExperiment, pvwDDHDistinguisher, Finset.notMem_empty, ↓reduceIte,
      ProbComp.eval_bind, bind_eval_pvwUnifExp, F.smul_encode, ZMod.natCast_zmod_val, smul_smul,
      crsOfExponents, Fp]
    rhl_swap left w after r
    rhl_swap left r before y
    peel_binds α r y w
    rw [mul_comm y α]
  have hreal : Game.advantage
      ((draw κ).eval.bind fun w =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ Z κ w).eval)
      ddhR ≤ (F.order (d κ) : ℝ≥0)⁻¹ := by
    rw [← hrealUnif]
    simp only [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval,
      PMF.bind_bind, PMF.pure_bind, uQ, Fp]
    refine Game.closeTo_iff_advantage_le.mp ?_
    peel_binds w α y
    simpa only [Finset.notMem_empty, ↓reduceIte] using
      closeTo_pvwFixedCRSMachine_unifRecv F (d κ)
        (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) ∅ (Z κ w)
  have hmessy : Game.advantage ddhRand
      ((draw κ).eval.bind fun w =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) ∅ Z κ w).eval) ≤
      5 * (F.order (d κ) : ℝ≥0)⁻¹ := by
    rw [bothHonest_ideal_eq F d Z draw κ]
    simp only [ddhRand, PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure,
      eval_ddhRandomExperiment, pvwDDHDistinguisher, Finset.notMem_empty, ↓reduceIte,
      ProbComp.eval_bind, bind_eval_pvwUnifExp, F.smul_encode, ZMod.natCast_zmod_val, smul_smul,
      crsOfExponents, mul_comm, Fp]
    peel_binds α w₁
    refine (Game.advantage_uniform_bind_le_of_ne (α * w₁) _ _ (4 * (F.order (d κ) : ℝ≥0)⁻¹)
      fun w₂ hw => ?_).trans_eq (by ring)
    peel_binds y w
    exact Game.closeTo_iff_advantage_le.mp
      (closeTo_bothHonest_false_true_of_ne Fp (d κ) α y w₁ w₂ hw (Z κ w))
  game_trans using [hreal, le_rfl, hmessy]

/-! ### Fair-coin both-honest machine, sampled distinguisher, and unified bound -/

/-- Fair-coin (`sampleNonzeroExp` / `sampleExp`), clamped version of `pvwBothHonestMachine` for
`C = ∅` with fixed `crs` and pre-fixed receiver key `pk₀` (#8377 / #5293). -/
@[expose] noncomputable def pvwBothHonestMachineSampled (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg) (dummy : Bool) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWBothHonestState
  init := pure {}
  handle
    | .inl (i, x), st =>
      if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b =>
          if st.recvBit.isNone then pure (none, { st with recvBit := some b })
          else pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _), st => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)), st =>
      pure (.inr (.inl (.pk (if st.recvBit.isSome then
        some (pvwClampRecvMsg (F.elemLenBound desc) pk₀) else none))), st)
    | .inr (.inr (.inl (.deliverPK pk))), st =>
      let B := F.elemLenBound desc
      match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        if st.recvBit.isSome && (pk == pvwClampRecvMsg B pk₀) then do
          let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
          let ct ← ProbOracleComp.sample
            (pvwSampleEncPairSampled F desc κ (clampCRS B crs) (pvwClampRecvMsg B pk₀) payload)
          pure (.inr (.inl .ack), { st with senderCT := some (pvwClampSendMsg B ct) })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)), st =>
      pure (.inr (.inl (.ct (st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc))))), st)
    | .inr (.inr (.inl (.deliverCT ct))), st =>
      match st.recvOut, st.senderMsgs, st.recvBit with
      | none, some msgs, some b =>
        if st.senderCT == some ct then
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
        else pure (.inr (.inl .ack), st)
      | _, _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)), st =>
      match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl _))), st => pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))), st =>
      pure (.inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs))), st)

/-- Fair-coin (`sampleNonzeroExp` / `sampleExp`) explicit DDH distinguisher for the honest-sender
reduction (`0 ∉ C`): embeds `(h, u, v)` as the CRS in `pvwFixedCRSMachineSampled` when `1 ∈ C`
(`C = {1}`), or draws fresh `y ← F.sampleExp κ desc` for `crs = (h, y • g, y • h)` and embeds
`(a, b)` as `pk₀` in `pvwBothHonestMachineSampled ... false` when `1 ∉ C` (`C = ∅`). -/
@[expose] noncomputable def pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  if (1 : Fin 2) ∈ C then
    fun κ desc h u v => do
      let z ← draw κ
      let crs : CRSTriple := { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v }
      (pvwFixedCRSMachineSampled F desc crs κ C).run (Z κ z)
  else
    fun κ desc h a b => do
      let y ← F.toPrimeOrderGroupFamily.sampleExp κ desc
      let z ← draw κ
      let wg := F.encode desc (F.generator desc)
      let wh := F.encode desc h
      let crs : CRSTriple := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }
      let pk₀ : PVWRecvMsg := { a := F.encode desc a, b := F.encode desc b }
      (pvwBothHonestMachineSampled F.toPrimeOrderGroupFamily desc crs κ pk₀ false).run (Z κ z)

private noncomputable def pvwBothHonestBudget (κ : ℕ) (st : PVWBothHonestState) : ℝ≥0∞ :=
  (((if st.senderCT.isNone then (4 : ℝ≥0) else 0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)

private theorem closeTo_pvwBothHonest_deliverPK {β : Type} (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (κ : ℕ)
    (dummy : Bool) (pk : PVWRecvMsg) (st : PVWBothHonestState)
    (hst : ∀ ct, st.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWBothHonestState → PMF β}
    (hk : ∀ r s₁ s₂,
      s₁ = s₂ ∧ (∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct) →
      CloseTo (k₁ (r, s₁)) (k₂ (r, s₂)) (pvwBothHonestBudget κ s₁)) :
    let crs := crsOfExponents F desc α y z
    let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    CloseTo
      ((Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₁)
      ((Machine.closeEval
        (((pvwBothHonestMachine F desc crs pk₀ dummy).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₂)
      (pvwBothHonestBudget κ st) := by
  let crs := crsOfExponents F desc α y z
  let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  rcases hsm : st.senderMsgs with _ | msgs <;> rcases hct : st.senderCT with _ | ct
  case some.none =>
    have hcrs := clampCRS_crsOfExponents F desc α y z
    have hpk := pvwClampRecvMsg_encode F desc A B
    by_cases hcond : (st.recvBit.isSome && (pk == pk₀)) = true
    · obtain ⟨hrb, hpkEq⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct, hcrs, hpk,
        hrb, hpkEq, pk₀, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      rw [show pvwBothHonestBudget κ st = (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + 0 by
        simp [pvwBothHonestBudget, hct]]
      exact closeTo_pvwSampleEncPairSampled F desc κ ⟨α, y, z, rfl⟩ A B
        (if dummy then ⟨false, false⟩ else msgs) (ε := (0 : ℝ≥0∞))
        (fun c => k₁ (.inr (.inl .ack), { st with senderMsgs := some msgs, senderCT := some c }))
        (fun c => k₂ (.inr (.inl .ack), { st with senderMsgs := some msgs, senderCT := some c }))
        fun c hc =>
          (hk (.inr (.inl .ack)) { st with senderMsgs := some msgs, senderCT := some c } _
            ⟨rfl, fun _ hc' => Option.some.inj hc' ▸ hc⟩).mono
          (by simp [pvwBothHonestBudget])
    · simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct, hpk, pk₀,
        Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure,
        PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩
  all_goals
    simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hsm, hct,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩

private theorem closeTo_pvwBothHonest_inl {β : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg) (dummy : Bool) (i : Fin 2)
    (x : OTInput Bool) (st : PVWBothHonestState)
    (hst : ∀ ct, st.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    {k₁ k₂ : Option (OTOutput Bool) × PVWBothHonestState → PMF β}
    (hk : ∀ r s₁ s₂,
      s₁ = s₂ ∧ (∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct) →
      CloseTo (k₁ (r, s₁)) (k₂ (r, s₂)) (pvwBothHonestBudget κ s₁)) :
    CloseTo
      ((Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).handle (.inl (i, x))).run
          st)).bind k₁)
      ((Machine.closeEval
        (((pvwBothHonestMachine F desc crs pk₀ dummy).handle (.inl (i, x))).run st)).bind k₂)
      (pvwBothHonestBudget κ st) := by
  dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run]
  by_cases hi : i = 0
  · subst hi
    cases x <;> cases st.senderMsgs <;>
      simp only [↓reduceIte, Machine.closeEval_pure, PMF.pure_bind] <;>
      exact hk _ _ _ ⟨rfl, hst⟩
  · simp only [hi, ↓reduceIte]
    cases x with
    | choose _ =>
      cases st.recvBit <;>
        simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Machine.closeEval_pure, PMF.pure_bind] <;>
        exact hk _ _ _ ⟨rfl, hst⟩
    | _ =>
      simp only [Machine.closeEval_pure, PMF.pure_bind]
      exact hk _ _ _ ⟨rfl, hst⟩

/-- On canonical CRS and public key encodings, `pvwBothHonestMachineSampled` and
`pvwBothHonestMachine` are within statistical distance `4 / 2 ^ κ` for any client program type `β`
(#8377 / #5293). -/
private theorem closeTo_eval_run_pvwBothHonestMachineSampled {β : Type} (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (κ : ℕ)
    (dummy : Bool) (prog : ProbOracleComp PVWExecSpec β) :
    let crs := crsOfExponents F desc α y z
    let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    CloseTo ((pvwBothHonestMachineSampled F desc crs κ pk₀ dummy).run prog).eval
      ((pvwBothHonestMachine F desc crs pk₀ dummy).run prog).eval
      (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let crs := crsOfExponents F desc α y z
  let pk₀ : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  rw [show (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) = pvwBothHonestBudget κ {} by
    simp [pvwBothHonestBudget]]
  refine Machine.closeTo_eval_run (pvwBothHonestMachineSampled F desc crs κ pk₀ dummy)
    (pvwBothHonestMachine F desc crs pk₀ dummy)
    (fun s₁ s₂ => s₁ = s₂ ∧
      ∀ ct, s₂.senderCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    (pvwBothHonestBudget κ) (pvwBothHonestBudget κ {}) prog
    (fun k₁ k₂ hk => by
      dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine] at k₁ k₂ hk ⊢
      simpa only [ProbComp.eval_pure, PMF.pure_bind] using hk {} {} ⟨rfl, fun _ h => nomatch h⟩)
    (fun q s₁ st k₁ k₂ ⟨hEq, hst⟩ hk => ?_)
  dsimp only [pvwBothHonestMachineSampled, pvwBothHonestMachine] at s₁ st k₁ k₂ hEq hst hk
  subst s₁
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  case inl => exact closeTo_pvwBothHonest_inl F desc crs κ pk₀ dummy i x st hst hk
  case inr.inr.inl.deliverPK =>
    exact closeTo_pvwBothHonest_deliverPK F desc α y z A B κ dummy pk st hst hk
  case inr.inr.inl.readCT =>
    have hmap : st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc)) = st.senderCT := by
      cases hct : st.senderCT <;> simp [hct, hst]
    simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, hmap,
      Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩
  case inr.inr.inl.deliverCT | inr.inr.inl.abort =>
    obtain ⟨sm, sct, rb, ro⟩ := st
    cases ro <;> cases sm <;> cases rb <;>
      simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run,
        Machine.closeEval_pure, PMF.pure_bind]
    all_goals try (split_ifs <;> simp only [Machine.closeEval_pure, PMF.pure_bind])
    all_goals exact hk _ _ _ ⟨rfl, hst⟩
  all_goals
    simp only [pvwBothHonestMachineSampled, pvwBothHonestMachine, StateT.run, pk₀, crs,
      pvwClampRecvMsg_encode, clampCRS_crsOfExponents, Machine.closeEval_pure, PMF.pure_bind]
    exact hk _ st st ⟨rfl, hst⟩

private theorem closeTo_pvwDDHDistinguisherSampled_pt (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) (α b c : ZMod (F.order (d κ))) :
    let g := F.generator (d κ)
    CloseTo
      (pvwDDHDistinguisherSampled F C Z draw κ (d κ) (α • g) (b • g) (c • g)).eval
      (pvwDDHDistinguisher F C Z draw κ (d κ) (α • g) (b • g) (c • g)).eval
      (((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [pvwDDHDistinguisherSampled, pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind]
    exact (CloseTo.bind_right (draw κ).eval fun z _ =>
      closeTo_eval_run_pvwFixedCRSMachineSampled F (d κ) α b c κ C (Z κ z)).mono (by simp [h0, h1])
  · let Fp := F.toPrimeOrderGroupFamily
    let desc := d κ
    let g := F.generator desc
    let pk₀ : PVWRecvMsg := { a := F.encode desc (b • g), b := F.encode desc (c • g) }
    have hL : (pvwDDHDistinguisherSampled F C Z draw κ desc (α • g) (b • g) (c • g)).eval =
        ((Fp.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))).bind fun y =>
          (draw κ).eval.bind fun z =>
            ((pvwBothHonestMachineSampled Fp desc (crsOfExponents Fp desc α y (α * y)) κ pk₀
              false).run (Z κ z)).eval := by
      simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ProbComp.eval_bind, PMF.bind_map,
        Function.comp_def, F.smul_encode, smul_smul, crsOfExponents, mul_comm, Fp, pk₀, desc, g]
    have hR : (pvwDDHDistinguisher F C Z draw κ desc (α • g) (b • g) (c • g)).eval =
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun y =>
          (draw κ).eval.bind fun z =>
            ((pvwBothHonestMachine Fp desc (crsOfExponents Fp desc α y (α * y)) pk₀ false).run
              (Z κ z)).eval := by
      simp only [pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind, bind_eval_pvwUnifExp,
        F.smul_encode, ZMod.natCast_zmod_val, smul_smul, crsOfExponents, mul_comm, Fp, pk₀, desc, g]
    rw [hL, hR, ite_eq_right h1, show (((5 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
        (1 / 2 ^ κ : ℝ≥0) + (((4 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) by
      rw [← ENNReal.coe_add, ← add_div]
      congr 1
      norm_num]
    exact (Fp.closeTo_uniform_sampleExp κ desc).symm.bind fun y _ =>
      CloseTo.bind_right (draw κ).eval fun z _ =>
        closeTo_eval_run_pvwBothHonestMachineSampled Fp desc α y (α * y) (b • g) (c • g) κ false
          (Z κ z)

private theorem ddh_adv_pvwDDHDistinguisher_le_sampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F C Z draw) κ) ≤
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ)
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisherSampled F C Z draw) κ) +
    (if (1 : Fin 2) ∈ C then (8 : ℝ≥0) else 10) / 2 ^ κ := by
  let Fp := F.toPrimeOrderGroupFamily
  have hreal : Game.advantage
      (Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F C Z draw) κ)
      (Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisherSampled F C Z draw) κ) ≤
      (if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ :=
    Game.closeTo_iff_advantage_le.mp (CloseTo.symm <| by
      simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment]
      peel_binds
      exact closeTo_pvwDDHDistinguisherSampled_pt F d h0 Z draw κ _ _ _)
  have hrand : Game.advantage
      (Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisherSampled F C Z draw) κ)
      (Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F C Z draw) κ) ≤
      (if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ :=
    Game.closeTo_iff_advantage_le.mp (by
      simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure,
        eval_ddhRandomExperiment]
      peel_binds
      exact closeTo_pvwDDHDistinguisherSampled_pt F d h0 Z draw κ _ _ _)
  dsimp only [Fp] at hreal hrand
  game_trans using [hreal, le_rfl, hrand]
  rw [add_right_comm, add_comm ((if (1 : Fin 2) ∈ C then (4 : ℝ≥0) else 5) / 2 ^ κ + _)]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, ← add_div] <;> norm_num

private theorem advantage_pvwOT_sampled_of_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) {c : ℝ≥0}
    (hideal : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F C Z draw) κ) + c) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ) +
      c + (if (1 : Fin 2) ∈ C then (21 : ℝ≥0) else 25) / 2 ^ κ := by
  have hp := Game.advantage_bind_le_nnreal (draw κ).eval _ _
    (ε := (if (1 : Fin 2) ∈ C then (6 : ℝ≥0) else 7) / 2 ^ κ) fun z =>
      (advantage_pvwOTProtocol_ideal_le F d C Z κ z).trans_eq (by
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1] <;> norm_num)
  have hs := Game.advantage_bind_le_nnreal (draw κ).eval _ _
    (ε := (if (1 : Fin 2) ∈ C then (7 : ℝ≥0) else 8) / 2 ^ κ) fun z =>
      (Game.closeTo_iff_advantage_le.mp
        (closeTo_eval_exec_pvwOTSim_ideal F d C Z κ z).symm).trans_eq (by
          by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h0, h1] <;> norm_num)
  have hddh := ddh_adv_pvwDDHDistinguisher_le_sampled F d h0 Z draw κ
  game_trans using [hp, hideal.trans (add_le_add hddh le_rfl), hs]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;>
    exact le_of_eq (by ring)

/-- Tight corrupted-receiver (`C = {1}`) DDH distinguishing advantage bound
`DDHAdv + 3 * (F.order (d κ))⁻¹ + 21 / 2 ^ κ` for `pvwOTProtocol` against `fot Bool` with
`pvwOTSim` for the dummy adversary under any auxiliary-input sampler `draw`. -/
private theorem advantage_pvwOT_corruptReceiver_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) {1} Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) {1} Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F {1} Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F {1} Z draw) κ) +
      3 * (F.order (d κ) : ℝ≥0)⁻¹ +
      (21 : ℝ≥0) / 2 ^ κ :=
  (advantage_pvwOT_sampled_of_ideal F d (C := {1}) (by decide) Z draw κ
    (advantage_pvwOT_corruptReceiver_le F d Z draw κ)).trans_eq (by simp)

/-- Both-honest (`C = ∅`) DDH distinguishing advantage bound
`DDHAdv + 6 * (F.order (d κ))⁻¹ + 25 / 2 ^ κ` for `pvwOTProtocol` against `fot Bool` with
`pvwOTSim` for the dummy adversary under any auxiliary-input sampler `draw`. -/
private theorem advantage_pvwOT_bothHonest_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) ∅ Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F ∅ Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F ∅ Z draw) κ) +
      6 * (F.order (d κ) : ℝ≥0)⁻¹ +
      (25 : ℝ≥0) / 2 ^ κ :=
  (advantage_pvwOT_sampled_of_ideal F d (C := ∅) (Finset.notMem_empty 0) Z draw κ
    (advantage_pvwOT_bothHonest_le F d Z draw κ)).trans_eq (by simp)

/-- Concrete honest-sender (`0 ∉ C`) DDH distinguishing advantage bound for the fair-coin
(`sampleNonzeroExp` / `sampleExp`) sanitized protocol `pvwOTProtocol` against `fot Bool` with
simulator `pvwOTSim` for the dummy adversary under any auxiliary-input sampler `draw`
(#8377, #5293). The exact-sampling protocol `pvwOTProtocolIdeal`, `pvwOTSimIdeal`, and
exact-sampling DDH distinguisher serve only as internal hybrid hops. -/
theorem advantage_pvwOT_honestSender_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisherSampled F C Z draw) κ) +
      6 * (F.order (d κ) : ℝ≥0)⁻¹ +
      (25 : ℝ≥0) / 2 ^ κ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · have hC : C = {1} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hC
    refine (advantage_pvwOT_corruptReceiver_sampled_le F d Z draw κ).trans (add_le_add ?_ ?_)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · have hC : C = ∅ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hC
    exact advantage_pvwOT_bothHonest_sampled_le F d Z draw κ

end Cslib.Crypto.Protocols.UC
