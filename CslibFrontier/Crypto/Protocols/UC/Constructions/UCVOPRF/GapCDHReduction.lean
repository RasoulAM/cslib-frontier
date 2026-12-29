/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.GapCDHReduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerCommon
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnifiedRO
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Honest-Parties (`C = ∅`) Gap-CDH Reduction for Verifiable `2HashDH` UC VOPRF

Intermediate step toward `#8377` and `#11047`: tight black-box Gap-CDH reduction for `voprfReal`
against `(fvoprf, compSim voprfSim A)` when both server `0` and client `1` are honest (`C = ∅`).
The unconditional uniform strict oracle-PPT certificate for `voprfGapCDHRedCut` and the asymptotic
`C = ∅` sampled distinguishing-advantage step under `DecodablePrimeOrderGroupFamily.GapCDH` live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.GapCDHPPT`.

Given a Gap-CDH challenge `(1^κ, d, u = a • g, v = b • g)` and fixed-base DDH oracle for `b`:

* If `u = 0` or `v = 0`, `voprfGapCDHRed` immediately outputs `F.encode d 0` and wins with
  probability `1` (giving zero additive loss when bridging `voprfBadGame`'s nonzero key
  `k ← (ZMod q)ˣ` to `gapCDHWordGame`'s `b ← ZMod q` via `uniform_units_bind_le_uniform_zmod`).
* `publishPK` latches `pkPublished := true`, exposing `v = b • g` as the committed server key.
* Same-group `H₁(d, x)` reuses `OPRF.ensureGapH1` to draw `r_x ← sampleNonzeroExp κ d` and return
  `r_x • u = (r_x * a) • g` (no query-guessing loss).
* `deliverToServer` computes `r_sim • v = b • (r_sim • g)` and simulates the Fiat–Shamir
  Chaum–Pedersen DLEQ proof without `b` via `simDLEQProof`, programming the challenge RO with at
  most `2 / 2 ^ κ + (|hChal| + 1) / F.order d` statistical drift per step (`(2 * q) / 2 ^ κ` plus
  `(q * (q + 1) / 2) / F.order d` over `q` queries).
* Fresh `H₂(x, w)` queries `O_b(r_x • u, w)`; on acceptance, `powMod` Fermat inversion recovers
  `r_x⁻¹ • w = (a * b) • g` and freezes state transitions.

## Model boundary

* Only the reply-windowed reduction `voprfGapCDHRedCut` is certified `IsOraclePPTOn` (in
  `GapCDHPPT.lean`).
* `voprfSim.IsPPT`, `voprfReal.IsPPT`, `Computational.Witness`, `Computational.EmulatesOn`, and
  `Computational.BoundedEmulation` are **not** proved here (`voprfSim` and `voprfReal` use exact
  non-dyadic `ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ`).
* Assuming `(absorbAdversary ∅ A Z).IsPPT` directly does not imply that `A` is PPT or
  `(compSim (voprfSim F outBits) A).IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VGapRedState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfGapROStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfGapStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfGapCDHRed`: explicit `C = ∅` Gap-CDH reduction.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_voprfBadGame_empty_le_gapCDH_expected`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_voprfBadGame_empty_le_gapCDH`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_empty_le_gapCDH`: concrete `C = ∅`
  Gap-CDH bounds.

Original formalization for this library's local pull-based programmable-RO UC model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open scoped ENNReal NNReal

/-! ### `C = ∅` Gap-CDH reduction -/

/-- State of the `C = ∅` Gap-CDH reduction handler `voprfGapStep`. (`table` is placed last so that
clearing `pending` on `deliverToClient` pays for inserting the pending input into `table` under
right-associated `encProd` framing.) -/
structure VGapRedState : Type where
  /-- Whether the honest server has published `inp.rightPublic` via `publishPK`. -/
  pkPublished : Bool := false
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Number of blinded requests answered by the honest server. -/
  serverUsed : ℕ := 0
  /-- Pending honest-client session `(input, r_sim)` with `1 ≤ r_sim < F.order d`. -/
  pending : Option (List Bool × ℕ) := none
  /-- Outgoing honest-server response `(r_sim • v, π)`. -/
  resp : Option VOPRFServerResp := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Re-randomization exponent table `x ↦ r_x` (`H₁(d, x) = r_x • u`). -/
  h1 : List (List Bool × ℕ) := []
  /-- Lazy off-group `H₁(d', x)` cache (`(encDesc d', x) ↦ w`). -/
  h1Other : List ((List Bool × List Bool) × List Bool) := []
  /-- Same-group programmable `H_chal(d, tr)` cache (`tr ↦ c`). -/
  hChal : List (DLEQTranscript × ℕ) := []
  /-- Lazy off-group `H_chal(d', tr)` cache (`(encDesc d', tr) ↦ c`). -/
  hChalOther : List ((List Bool × DLEQTranscript) × ℕ) := []
  /-- Direct `H₂(x, w)` digest cache. -/
  h2 : List ((List Bool × List Bool) × ℕ) := []
  /-- Extracted Gap-CDH solution `F.encode d ((a * b) • g)`, once found. -/
  solution : Option (List Bool) := none
  /-- Lazy honest-server `fvoprf` random-function table (`x ↦ y`). -/
  table : List (List Bool × ℕ) := []
  deriving DecidableEq, Repr

/-- Random-oracle transition step of the `C = ∅` VOPRF Gap-CDH reduction. -/
@[expose] noncomputable def voprfGapROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (roQ : VOPRFROQuery F) (st : VGapRedState) :
    FunctionOracleComp Unit (VOPRFROValue × VGapRedState) :=
  let κ := inp.secParam
  let d := inp.groupParameters
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then do
      let (r, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d x st.h1)
      return (.groupElem (F.smul (d, r, inp.leftPublic)), { st with h1 := h1' })
    else do
      let (w, ho') ← ProbOracleComp.sample (stepH1OtherList F κ d' x st.h1Other)
      return (.groupElem w, { st with h1Other := ho' })
  | .hashChal d' tr =>
    if F.encDesc d' == F.encDesc d then do
      let (c, hc') ← ProbOracleComp.sample (stepVHChalList F κ d tr st.hChal)
      return (.chal c, { st with hChal := hc' })
    else do
      let (c, hco') ← ProbOracleComp.sample (stepVHChalOtherList F κ d' tr st.hChalOther)
      return (.chal c, { st with hChalOther := hco' })
  | .hashOut x w =>
    match st.h2.lookup (x, w) with
    | some y => pure (.digest y, st)
    | none => do
      let (r, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d x st.h1)
      let isDH ← queryDDHWord (F.smul (d, r, inp.leftPublic)) w
      let y ← ProbOracleComp.sample (dyadicSample outBits κ)
      let sol := if isDH && F.isElem (d, w) then
          some (F.smul (d, powMod (F.order d) r (F.order d - 2), w))
        else none
      return (.digest y, { st with h1 := h1', h2 := ((x, w), y) :: st.h2, solution := sol })

/-- Full `VOPRFExecSpec F` transition handler of the `C = ∅` Gap-CDH reduction. Freezes state and
returns `voprfDummyReply` once `st.solution.isSome`. -/
@[expose] noncomputable def voprfGapStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VGapRedState) :
    FunctionOracleComp Unit (VOPRFExecSpec F q × VGapRedState) :=
  let κ := inp.secParam
  let d := inp.groupParameters
  let pk := inp.rightPublic
  if st.solution.isSome then pure (voprfDummyReply F d q, st)
  else match q with
  | .inl (i, x) =>
    if i = 0 then match x with
      | .params => pure (if st.pkPublished then some (.params d pk) else none, st)
      | .allow => pure (none, { st with allowed := st.allowed + 1 })
      | .serverEval msg => do
        let (_, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d msg st.h1)
        let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
        return (some (.value y), { st with h1 := h1', table := tab' })
      | .eval _ | .poll => pure (none, st)
    else match x with
      | .params => pure (if st.pkPublished then some (.params d pk) else none, st)
      | .eval msg => match st.pending with
        | none => do
          let (_, h1') ← ProbOracleComp.sample (ensureGapH1 F κ d msg st.h1)
          let rSim ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d)
          return (none, { st with h1 := h1', pending := some (msg, rSim), ready := none })
        | some _ => pure (none, st)
      | .poll => pure (st.ready.map .value, st)
      | .serverEval _ | .allow => pure (none, st)
  | .inr (.inl _) => pure (.inl none, st)
  | .inr (.inr (.inl netQ)) => match netQ with
    | .readParams => pure (.inr (.inl (.params d (if st.pkPublished then some pk else none))), st)
    | .publishPK => pure (.inr (.inl .ack), { st with pkPublished := true })
    | .registerPK _ => pure (.inr (.inl .ack), st)
    | .readBlinded =>
      pure (.inr (.inl (.blinded (st.pending.map fun p =>
        F.smul (d, p.2, F.encode d (F.generator d))))), st)
    | .readResponse => pure (.inr (.inl (.response st.resp)), st)
    | .deliverToServer a =>
      if st.pkPublished then match st.pending with
        | some (_, rSim) =>
          let blinded := F.smul (d, rSim, F.encode d (F.generator d))
          if allowVDeliverToServer F ∅ d st.serverUsed st.allowed st.resp (some blinded) a then do
            let b := F.smul (d, rSim, pk)
            let (π, hc') ← ProbOracleComp.sample (simDLEQProof F κ d pk a b st.hChal)
            return (.inr (.inl .ack), { st with
              hChal := hc', resp := some ⟨b, π⟩, serverUsed := st.serverUsed + 1 })
          else pure (.inr (.inl .ack), st)
        | none => pure (.inr (.inl .ack), st)
      else pure (.inr (.inl .ack), st)
    | .deliverToClient resp =>
      if st.pkPublished then match st.pending with
        | some (msg, rSim) =>
          if allowVDeliverToClient F ∅ d st.resp resp then do
            let blinded := F.smul (d, rSim, F.encode d (F.generator d))
            let tr := dleqVerifyTranscript F d pk blinded resp.evalElem resp.proof
            let (c, hc') ← ProbOracleComp.sample (stepVHChalList F κ d tr st.hChal)
            if c == resp.proof.chal then do
              let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
              return (.inr (.inl .ack), { st with
                hChal := hc', pending := none, resp := none, ready := some y, table := tab' })
            else return (.inr (.inl .ack), { st with hChal := hc' })
          else pure (.inr (.inl .ack), st)
        | none => pure (.inr (.inl .ack), st)
      else pure (.inr (.inl .ack), st)
  | .inr (.inr (.inr (.inl _))) => pure (.inr (.inr (.inl none)), st)
  | .inr (.inr (.inr (.inr roQ))) => do
    let (v, st') ← voprfGapROStep F outBits inp roQ st
    return (.inr (.inr (.inr v)), st')

/-- Tight `C = ∅` reduction from `(A, Z, draw)` to `DecodablePrimeOrderGroupFamily.GapCDH`. -/
@[expose] noncomputable def voprfGapCDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) : F.GapCDHAdversary := fun inp =>
  let d := inp.groupParameters
  if !(F.isElem (d, inp.leftPublic) && F.isElem (d, inp.rightPublic)) then
    pure []
  else if inp.leftPublic == F.encode d 0 || inp.rightPublic == F.encode d 0 then
    pure (F.encode d 0)
  else do
    let z ← ProbOracleComp.sample (draw inp.secParam)
    let res ← oprfRunInterpret (voprfGapStep F outBits inp)
      (absorbAdversary ∅ A Z inp.secParam z) {}
    return res.2.solution.getD []

/-! ### Concrete `C = ∅` Gap-CDH coupling and bounds -/

/-- Lift a natural-number exponent `r` into `(ZMod (F.order d))ˣ`, defaulting to `1` when
`(r : ZMod (F.order d)) = 0`. -/
private def voprfToUnitNZ (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (r : ℕ) :
    (ZMod (F.order d))ˣ :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  if h : (r : ZMod (F.order d)) = 0 then 1 else Units.mk0 (r : ZMod (F.order d)) h

private theorem voprfToUnitNZ_val_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < F.order d) :
    ((voprfToUnitNZ F d r : (ZMod (F.order d))ˣ) : ZMod (F.order d)) = (r : ZMod (F.order d)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hne : (r : ZMod (F.order d)) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r (F.order d)).mp h0)) (by omega)
  simp [voprfToUnitNZ, hne]

/-- Project a `C = ∅` Gap-CDH reduction state `VGapRedState` onto a flagged unified VOPRF state
`VOPRFUnifiedState F d × Bool` for nonzero challenge exponents `(a, b)`. -/
private def vGapStateProj (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a b : (ZMod (F.order d))ˣ) (st : VGapRedState) : VOPRFUnifiedState F d × Bool :=
  ({ committedKey := if st.pkPublished then
       some (F.encode d ((b : ZMod (F.order d)) • F.generator d)) else none
     allowed := st.allowed, used := 0, serverUsed := st.serverUsed
     pending := st.pending.map fun p => (p.1, voprfToUnitNZ F d p.2)
     resp := st.resp, ready := st.ready
     h1 := fun x => (st.h1.lookup x).map fun r => voprfToUnitNZ F d r * a
     h2 := fun p => st.h2.lookup p
     hChal := lookupVHChal F d st.hChal
     roOther := lookupVROOther F st.h1Other st.hChalOther
     table := lookupTab st.table },
   st.solution.isSome)

/-- Simulation invariant on `VGapRedState` for nonzero Gap-CDH challenge exponents `(a, b)`. -/
private structure VGapInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a b : (ZMod (F.order d))ˣ) (st : VGapRedState) : Prop where
  /-- Every cached `H₁` re-randomization exponent lies in `[1, F.order d)`. -/
  h1 : ∀ x r, (x, r) ∈ st.h1 → 1 ≤ r ∧ r < F.order d
  /-- Any pending simulated blinding exponent lies in `[1, F.order d)`. -/
  pending : ∀ x r, st.pending = some (x, r) → 1 ≤ r ∧ r < F.order d
  /-- Every cached same-group `H_chal` scalar is strictly below `F.order d`. -/
  hChal : ∀ tr c, (tr, c) ∈ st.hChal → c < F.order d
  /-- Any extracted `solution` equals the exact Gap-CDH target `F.encode d ((a * b) • g)`. -/
  sol : ∀ w, st.solution = some w →
    w = F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d)

private theorem closeTo_stepH1Fn_ensureGapH1_bind (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (a : (ZMod (F.order d))ˣ) (x : List Bool) (h1 : List (List Bool × ℕ))
    (hh1 : ∀ x' r', (x', r') ∈ h1 → 1 ≤ r' ∧ r' < F.order d) {γ : Type*}
    {k₁ : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) → PMF γ}
    {k₂ : ℕ × List (List Bool × ℕ) → PMF γ} {ε : ℝ≥0∞}
    (hk : ∀ r h1', 1 ≤ r → r < F.order d →
      CloseTo
        (k₁ (voprfToUnitNZ F d r * a,
          fun x' => (h1'.lookup x').map fun r' => voprfToUnitNZ F d r' * a))
        (k₂ (r, h1')) ε) :
    CloseTo
      ((stepH1Fn F d x (fun x' => (h1.lookup x').map fun r => voprfToUnitNZ F d r * a)).bind k₁)
      ((ensureGapH1 F κ d x h1).eval.bind k₂) (((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  classical
  have hbase : CloseTo
      (stepH1Fn F d x (fun x' => (h1.lookup x').map fun r => voprfToUnitNZ F d r * a))
      ((ensureGapH1 F κ d x h1).eval.map fun (r, h1') =>
        (voprfToUnitNZ F d r * a,
          fun x' => (h1'.lookup x').map fun r' => voprfToUnitNZ F d r' * a))
      ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    simp only [stepH1Fn, ensureGapH1]
    cases hlu : h1.lookup x with
    | some r =>
      rw [RandomOracle.answer_of_some _ _ x (voprfToUnitNZ F d r * a)
        (by simp only [hlu, Option.map_some])]
      simpa only [ProbComp.eval_pure, PMF.pure_map] using (CloseTo.refl _).mono zero_le
    | none =>
      rw [RandomOracle.answer_of_none _ _ x (by simp only [hlu, Option.map_none])]
      let f : (ZMod (F.order d))ˣ → _ := fun t =>
        (t, Function.update
          (fun x' => (h1.lookup x').map fun r => voprfToUnitNZ F d r * a) x (some t))
      have hupd : ∀ r,
          (fun x' => (((x, r) :: h1).lookup x').map fun r' => voprfToUnitNZ F d r' * a) =
          Function.update (fun x' => (h1.lookup x').map fun r' => voprfToUnitNZ F d r' * a) x
            (some (voprfToUnitNZ F d r * a)) := fun r => funext fun x' => by
        by_cases hx : x' = x <;> simp [List.lookup, hx, beq_false_of_ne]
      have hcl := ((F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExpUnit κ d).map
        (Equiv.mulRight a)).map f
      rw [PMF.uniformOfFintype_map_equiv] at hcl
      simp only [PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_map, PMF.map_comp,
        Equiv.coe_mulRight] at hcl
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hupd]
      simpa only [← PMF.bind_pure_comp, Function.comp_def, f, voprfToUnitNZ] using hcl
  refine (hbase.bind_left k₁).trans ?_
  rw [PMF.bind_map]
  exact CloseTo.bind_right _ fun ⟨r, h1'⟩ hm =>
    let hr := (mem_support_ensureGapH1 hh1 hm).1
    hk r h1' hr.1 hr.2

/-- One-step `PMF` transition kernel of `voprfGapStep` evaluated against the exact fixed-base DDH
oracle `F.ddhFunctionOracle d b` on challenge `(a • g, b • g)`. -/
private noncomputable def vGapStepEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VGapRedState) :
    PMF (VOPRFExecSpec F q × VGapRedState) :=
  ((voprfGapStep F outBits
      ⟨κ, d, F.encode d (a • F.generator d), F.encode d ((b : ZMod (F.order d)) • F.generator d)⟩
      q st).run fun req => pure (F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2)).eval

private theorem vGap_run_pure_inv {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {a b : (ZMod (F.order d))ˣ} {R : Type} {n : ℕ}
    {oracle : Unit × List Bool → ProbComp (List Bool)} {x : R × VGapRedState}
    {r : R} {st' : VGapRedState}
    (h : x ∈ (ProbOracleComp.run (pure (r, st')) oracle).eval.support)
    (hi : VGapInv F d a b st') (hl : st'.hChal.length ≤ n) :
    VGapInv F d a b x.2 ∧ x.2.hChal.length ≤ n := by
  supp_cases h [ProbOracleComp.run_pure]
  exact ⟨hi, hl⟩

private theorem closeTo_vGap_pure {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {a b : (ZMod (F.order d))ˣ} {R : Type} {ε : ℝ≥0∞}
    {oracle : Unit × List Bool → ProbComp (List Bool)} {r : R}
    {s₁ : VOPRFUnifiedState F d × Bool} {s₂ : VGapRedState}
    (h : s₁ = vGapStateProj F d a b s₂) :
    CloseTo (PMF.pure (r, s₁))
      ((ProbOracleComp.run (pure (r, s₂)) oracle).eval.map
        (Prod.map id (vGapStateProj F d a b))) ε := by
  simpa only [h, ProbOracleComp.run_pure, pmf_norm, Prod.map, id_eq] using
    (CloseTo.refl _).mono zero_le

private theorem vGap_encode_pending {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {a b : (ZMod (F.order d))ˣ} {st : VGapRedState} (hinv : VGapInv F d a b st)
    {x : List Bool} {r : ℕ} (hp : st.pending = some (x, r)) :
    F.encode d (voprfToUnitNZ F d r • F.generator d) =
      F.smul (d, r, F.encode d (F.generator d)) := by
  obtain ⟨hr1, hrlt⟩ := hinv.pending _ _ hp
  rw [F.smul_encode, Units.smul_def, voprfToUnitNZ_val_eq F d hr1 hrlt]

/-- `voprfGapROStep` preserves `VGapInv` and grows `hChal` by at most one entry against the exact
fixed-base DDH oracle `F.ddhFunctionOracle d b`. -/
private theorem voprfGapROStep_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ) (roQ : VOPRFROQuery F) (st : VGapRedState)
    (hinv : VGapInv F d a b st) {v : VOPRFROValue} {st' : VGapRedState}
    (hx : (v, st') ∈ ((voprfGapROStep F outBits
        ⟨κ, d, F.encode d (a • F.generator d),
          F.encode d ((b : ZMod (F.order d)) • F.generator d)⟩ roQ st).run
        fun req => pure (F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2)).eval.support) :
    VGapInv F d a b st' ∧ st'.hChal.length ≤ st.hChal.length + 1 := by
  cases roQ with
  | hashGroup _ _ =>
    simp only [voprfGapROStep] at hx
    split_ifs at hx <;>
      supp_cases hx [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        Prod.mk.injEq] with ⟨⟨_, _⟩, hr, rfl, rfl⟩
    · exact ⟨{ hinv with h1 := (mem_support_ensureGapH1 hinv.h1 hr).2 }, Nat.le_succ _⟩
    · exact ⟨{ hinv with }, Nat.le_succ _⟩
  | hashChal _ _ =>
    simp only [voprfGapROStep] at hx
    split_ifs at hx <;>
      supp_cases hx [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        Prod.mk.injEq] with ⟨⟨_, _⟩, hc, rfl, rfl⟩
    · obtain ⟨_, hhc', hlen⟩ := mem_support_stepVHChalList hinv.hChal hc
      exact ⟨{ hinv with hChal := hhc' }, hlen⟩
    · exact ⟨{ hinv with }, Nat.le_succ _⟩
  | hashOut msg w =>
    simp only [voprfGapROStep] at hx
    cases hlu : st.h2.lookup (msg, w) with
    | some _ => exact vGap_run_pure_inv (by simpa only [hlu] using hx) hinv (Nat.le_succ _)
    | none =>
      supp_cases hx [hlu, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_pure, F.run_queryDDHWord, Prod.mk.injEq] with
        ⟨⟨r, _⟩, hr, _, -, rfl, rfl⟩
      obtain ⟨⟨hr1, hrlt⟩, hh1'⟩ := mem_support_ensureGapH1 hinv.h1 hr
      refine ⟨{ hinv with h1 := hh1', sol := fun w' hw' => ?_ }, Nat.le_succ _⟩
      split_ifs at hw' with hddh
      rw [F.smul_encode, Units.smul_def, smul_smul, F.ddhOraclePred_smul_eq_beq, beq_iff_eq] at hddh
      exact Option.some.inj hw' ▸ hddh ▸ smul_powMod_inv_eq F d hr1 hrlt a b

open ProbOracleComp in
/-- `vGapStepEval` preserves `VGapInv` and grows `hChal` by at most one entry on every query. -/
private theorem voprfGapStep_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VGapRedState)
    (hinv : VGapInv F d a b st) {x : VOPRFExecSpec F q × VGapRedState}
    (hx : x ∈ (vGapStepEval F outBits κ d a b q st).support) :
    VGapInv F d a b x.2 ∧ x.2.hChal.length ≤ st.hChal.length + 1 := by
  dsimp only [vGapStepEval, voprfGapStep] at hx
  by_cases hsol : st.solution.isSome = true
  · exact vGap_run_pure_inv (by rwa [ite_eq_left hsol] at hx) hinv (Nat.le_succ _)
  rw [ite_eq_right hsol] at hx
  rcases q with ⟨i, inp⟩ | (_ | (nq | (_ | roQ))) <;>
    try exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
  · dsimp only at hx
    by_cases hi : i = 0
    · rw [ite_eq_left hi] at hx
      cases inp <;> try exact vGap_run_pure_inv hx { hinv with } (Nat.le_succ _)
      supp_cases hx [run_bind, run_sample, run_pure] with ⟨⟨_, _⟩, hr, -, -, rfl⟩
      exact ⟨{ hinv with h1 := (mem_support_ensureGapH1 hinv.h1 hr).2 }, Nat.le_succ _⟩
    · rw [ite_eq_right hi] at hx
      cases inp <;> try exact vGap_run_pure_inv hx { hinv with } (Nat.le_succ _)
      cases hp : st.pending <;> simp only [hp] at hx <;>
        try exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
      supp_cases hx [run_bind, run_sample, run_pure] with ⟨⟨_, _⟩, hr, _, hrSim, rfl⟩
      exact ⟨{ hinv with
        h1 := (mem_support_ensureGapH1 hinv.h1 hr).2
        pending := fun _ _ heq => (Prod.mk.inj (Option.some.inj heq)).2 ▸
          F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hrSim }, Nat.le_succ _⟩
  · dsimp only at hx
    cases nq <;> dsimp only at hx <;> try exact vGap_run_pure_inv hx { hinv with } (Nat.le_succ _)
    · cases hpk : st.pkPublished <;> simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hx
      · exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
      cases hp : st.pending <;> simp only [hp] at hx
      · exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
      split_ifs at hx
      · supp_cases hx [run_bind, run_sample, run_pure] with ⟨⟨_, _⟩, hsim, rfl⟩
        obtain ⟨_, _, hhc', hlen⟩ := mem_support_simDLEQProof hinv.hChal hsim
        exact ⟨{ hinv with hChal := hhc', pending := hp ▸ hinv.pending }, hlen⟩
      · exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
    · cases hpk : st.pkPublished <;> simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hx
      · exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
      cases hp : st.pending <;> simp only [hp] at hx
      · exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
      split_ifs at hx
      · simp only [run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
        rcases hx with ⟨⟨_, _⟩, hc, hrest⟩
        obtain ⟨_, hhc', hlen⟩ := mem_support_stepVHChalList hinv.hChal hc
        dsimp only at hrest
        split_ifs at hrest
        · supp_cases hrest [run_bind, run_sample, run_pure] with ⟨⟨_, _⟩, -, rfl⟩
          exact ⟨{ hinv with hChal := hhc', pending := fun _ _ => nofun }, hlen⟩
        · exact vGap_run_pure_inv hrest
            { hinv with hChal := hhc', pending := hp ▸ hinv.pending } hlen
      · exact vGap_run_pure_inv hx hinv (Nat.le_succ _)
  · supp_cases hx [run_bind, run_pure] with ⟨⟨_, _⟩, hro, rfl⟩
    exact voprfGapROStep_inv F outBits κ d a b roQ st hinv hro

open ProbOracleComp in
/-- Before a solution is found (`st.solution = none`), `voprfGapROStep` simulates
`voprfUnifiedROStep F outBits κ ∅ d b false` within statistical distance `1 / 2 ^ κ`. -/
private theorem closeTo_voprfGapROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ) (roQ : VOPRFROQuery F) (st : VGapRedState)
    (hinv : VGapInv F d a b st) (hsol : st.solution = none) :
    CloseTo (voprfUnifiedROStep F outBits κ ∅ d b false roQ (vGapStateProj F d a b st).1)
      ((((voprfGapROStep F outBits
          ⟨κ, d, F.encode d (a • F.generator d),
            F.encode d ((b : ZMod (F.order d)) • F.generator d)⟩ roQ st).run
        fun req => pure (F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2)).eval).map
          (Prod.map id (vGapStateProj F d a b)))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  cases roQ with
  | hashGroup d' x =>
    simp only [voprfUnifiedROStep, voprfGapROStep]
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [hdd, ↓reduceIte, run_bind, run_sample, run_pure, pmf_norm, Prod.map, id_eq]
      rw [← PMF.bind_pure_comp, ← add_zero ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)]
      refine closeTo_stepH1Fn_ensureGapH1_bind F κ d a x st.h1 hinv.h1 fun r _ hr1 hrlt => ?_
      simp only [Function.comp_def, vGapStateProj, hsol, Option.isSome_none, F.smul_encode,
        Units.smul_def, Units.val_mul, smul_smul, voprfToUnitNZ_val_eq F d hr1 hrlt]
      exact CloseTo.refl _
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, run_pure, pmf_norm,
        Prod.map, id_eq]
      have hcl := (closeTo_stepH1OtherList_voprf F outBits κ d' x st.h1Other st.hChalOther).map
        fun p => (p.1, ({ (vGapStateProj F d a b st).1 with roOther := p.2 }, false))
      rw [PMF.map_comp] at hcl
      simpa only [← PMF.bind_pure_comp, Function.comp_def, vGapStateProj, hsol,
        Option.isSome_none] using hcl
  | hashChal d' tr =>
    have hcl := closeTo_voprfUnifiedRO_hashChal F outBits κ (Finset.notMem_empty 0) d d' b tr
      (vGapStateProj F d a b st).1 st.h1Other st.hChal st.hChalOther rfl rfl hinv.hChal
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true <;>
      simpa only [voprfGapROStep, hdd, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample,
        run_pure, pmf_norm, Prod.map, id_eq, vGapStateProj, hsol, Option.isSome_none] using hcl
  | hashOut x w =>
    simp only [voprfUnifiedROStep, voprfGapROStep]
    cases hlu : st.h2.lookup (x, w) with
    | some _ =>
      simp only [vGapStateProj, hlu, hsol, Option.isSome_none, run_pure, pmf_norm, Prod.map, id_eq]
      exact (CloseTo.refl _).mono zero_le
    | none =>
      have hlu' : (vGapStateProj F d a b st).1.h2 (x, w) = none := hlu
      simp only [hlu', Finset.notMem_empty, not_false_eq_true, false_and, Bool.false_eq_true,
        ↓reduceIte, run_bind, run_sample, run_pure, F.run_queryDDHWord, pmf_norm]
      rw [← add_zero ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)]
      refine closeTo_stepH1Fn_ensureGapH1_bind F κ d a x st.h1 hinv.h1 fun r _ hr1 hrlt => ?_
      rw [F.smul_encode, Units.smul_def, smul_smul, F.ddhOraclePred_smul_eq_beq, Units.val_mul,
        voprfToUnitNZ_val_eq F d hr1 hrlt]
      split_ifs <;>
        simpa only [← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq, vGapStateProj,
          Option.isSome_some, Option.isSome_none, lookup_cons_eq_update] using CloseTo.refl _

open ProbOracleComp in
private theorem closeTo_vGap_deliverToClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ)
    (resp : VOPRFServerResp) (st : VGapRedState) (hinv : VGapInv F d a b st)
    (hsol : st.solution = none) :
    CloseTo (voprfUnifiedStep F outBits κ ∅ d b false (.inr (.inr (.inl (.deliverToClient resp))))
        (vGapStateProj F d a b st).1)
      ((vGapStepEval F outBits κ d a b (.inr (.inr (.inl (.deliverToClient resp)))) st).map
        (Prod.map id (vGapStateProj F d a b)))
      ↑(voprfHonestStepErr F κ d st.hChal.length) := by
  simp only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty]
  cases hpk : st.pkPublished <;> rcases hp : st.pending with _ | ⟨msg, rSim⟩ <;>
    simp only [vGapStateProj, hpk, hp, Bool.false_eq_true, ↓reduceIte, Option.map_none,
      Option.map_some] <;>
    try exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hpk, hp])
  split_ifs <;> try exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hpk, hp])
  rw [vGap_encode_pending hinv hp, stepVHChalFlagged_of_notMem F (Finset.notMem_empty 0)]
  simp only [run_bind, run_sample, pmf_norm]
  let tr := dleqVerifyTranscript F d (F.encode d ((b : ZMod (F.order d)) • F.generator d))
    (F.smul (d, rSim, F.encode d (F.generator d))) resp.evalElem resp.proof
  let ack : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) := .inr (.inl .ack)
  let cont : ℕ × (DLEQTranscript → Option (ZMod (F.order d))) → _ := fun (c, hc') =>
    if c == resp.proof.chal then
      (stepTableFn outBits κ (none, msg) (lookupTab st.table)).map fun (y, tab') =>
        (ack, ({ (vGapStateProj F d a b st).1 with
          hChal := hc', pending := none, resp := none, ready := some y, table := tab' }, false))
    else PMF.pure (ack, ({ (vGapStateProj F d a b st).1 with hChal := hc' }, false))
  have hcl := ((closeTo_stepVHChalList F κ d tr st.hChal hinv.hChal).bind_left cont).mono
    (ENNReal.coe_le_coe.mpr (one_div_two_pow_le_voprfHonestStepErr F κ d st.hChal.length))
  simp only [PMF.bind_map, Function.comp_def, Prod.map, id_eq, cont, ack, vGapStateProj, hpk,
    hp, ↓reduceIte, Option.map_some] at hcl
  refine (hcl.trans (CloseTo.bind_right (ε := 0) _ fun ⟨_, _⟩ _ => ?_)).mono (add_zero _).le
  dsimp only
  split_ifs
  · rw [← eval_stepTableList_map outBits κ msg st.table, PMF.map_comp]
    simpa only [run_bind, run_sample, run_pure, pmf_norm, ← PMF.bind_pure_comp,
      Function.comp_def, Prod.map, id_eq, vGapStateProj, ↓reduceIte, Option.map_none,
      Option.isSome_none] using CloseTo.refl _
  · simpa only [run_pure, pmf_norm, Prod.map, id_eq, vGapStateProj, ↓reduceIte,
      Option.map_some, Option.isSome_none] using CloseTo.refl _

open ProbOracleComp in
/-- Before a solution is found (`st.solution = none`), `vGapStepEval` simulates `voprfUnifiedStep`
on every own-network query `nq : VOPRFNetQ` within `voprfHonestStepErr F κ d st.hChal.length`. -/
private theorem closeTo_voprfGapStep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ) (nq : VOPRFNetQ) (st : VGapRedState)
    (hinv : VGapInv F d a b st) (hsol : st.solution = none) :
    CloseTo (voprfUnifiedStep F outBits κ ∅ d b false (.inr (.inr (.inl nq)))
        (vGapStateProj F d a b st).1)
      ((vGapStepEval F outBits κ d a b (.inr (.inr (.inl nq))) st).map
        (Prod.map id (vGapStateProj F d a b)))
      ↑(voprfHonestStepErr F κ d st.hChal.length) := by
  cases nq with
  | deliverToClient resp =>
    exact closeTo_vGap_deliverToClient F outBits κ d a b resp st hinv hsol
  | readParams | readResponse | registerPK _ =>
    simp only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_and]
    exact closeTo_vGap_pure (by simp only [vGapStateProj, hsol, Option.isSome_none])
  | publishPK =>
    cases hpk : st.pkPublished <;>
      simp only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, vGapStateProj, hpk,
        Finset.notMem_empty, not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none, Option.isNone_none, Option.isNone_some] <;>
      exact closeTo_vGap_pure (by simp only [vGapStateProj, Option.isSome_none, ↓reduceIte])
  | readBlinded =>
    rcases hp : st.pending with _ | _ <;>
      simp only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, vGapStateProj, hp,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some]
    · exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hp])
    · rw [vGap_encode_pending hinv hp]
      exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hp])
  | deliverToServer msg =>
    cases hpk : st.pkPublished <;> rcases hp : st.pending with _ | ⟨_, rSim⟩ <;>
      simp only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, vGapStateProj, hpk, hp,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.map_some] <;>
      try exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hpk, hp])
    · have hno : ((none : Option (List Bool)) == some msg) = false := rfl
      simp only [allowVDeliverToServer, Finset.notMem_empty, ↓reduceIte, hno, Bool.and_false,
        Bool.false_and, Bool.false_eq_true]
      exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hpk, hp])
    · rw [vGap_encode_pending hinv hp]
      split_ifs with hall <;> try exact closeTo_vGap_pure (by simp [vGapStateProj, hsol, hpk, hp])
      have ha := (allowVDeliverToServer_honest hall).2
      simp only [allowVDeliverToServer, Finset.notMem_empty, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq, Option.some.injEq, and_assoc] at hall
      have hbeq : F.smul (d, rSim, F.encode d ((b : ZMod (F.order d)) • F.generator d)) =
          F.smul (d, (b : ZMod (F.order d)).val, msg) := by
        rw [← hall.2.2.2.1, F.smul_encode, F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val,
          smul_smul, smul_smul, mul_comm]
      rw [hbeq]
      simpa only [run_bind, run_sample, run_pure, pmf_norm, Prod.map, id_eq, vGapStateProj, hpk,
        hp, hsol, ↓reduceIte, Option.map_some, Option.isSome_none] using
        closeTo_voprfUnified_deliverToServer_sim F κ d (b : ZMod (F.order d)) ha
          (vGapStateProj F d a b st).1 st.hChal

open ProbOracleComp in
/-- Before the bad flag fires, `vGapStepEval` simulates
`OracleComp.withBadFlag (voprfUnifiedStep F outBits κ ∅ d b false)` within
`voprfHonestStepErr F κ d st.hChal.length` on every `VOPRFExecSpec F` query. -/
private theorem closeTo_voprfGapStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (st : VGapRedState)
    (hinv : VGapInv F d a b st) (hbad : (vGapStateProj F d a b st).2 = false) :
    CloseTo (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ ∅ d b false) q
        (vGapStateProj F d a b st))
      ((vGapStepEval F outBits κ d a b q st).map (Prod.map id (vGapStateProj F d a b)))
      ↑(voprfHonestStepErr F κ d st.hChal.length) := by
  have hsol := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hbad)
  have hst0 : (_, false) = vGapStateProj F d a b st := Prod.ext rfl hbad.symm
  rw [← hst0, OracleComp.withBadFlag_false]
  rcases q with ⟨i, inp⟩ | (_ | (nq | (_ | roQ)))
  · simp only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, Option.isSome_none,
      Bool.false_eq_true, Finset.notMem_empty, ↓reduceIte]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      cases inp with
      | eval _ | poll => exact closeTo_vGap_pure hst0
      | params => cases hpk : st.pkPublished <;> simpa [vGapStateProj, hpk, hsol] using
          closeTo_vGap_pure (oracle := fun _ => pure []) (s₂ := st) hst0
      | allow => exact closeTo_vGap_pure (by simp only [vGapStateProj, hsol, Option.isSome_none])
      | serverEval _ =>
        simp only [run_bind, run_sample, run_pure, pmf_norm]
        refine (closeTo_stepH1Fn_ensureGapH1_bind F κ d a _ st.h1 hinv.h1 (ε := 0)
          fun _ _ _ _ => ?_).mono ((add_zero _).trans_le (ENNReal.coe_le_coe.mpr
            (one_div_two_pow_le_voprfHonestStepErr F κ d _)))
        dsimp only [vGapStateProj]
        rw [← eval_stepTableList_map outBits κ _ st.table, PMF.map_comp]
        simpa only [← PMF.bind_pure_comp, pmf_norm, Function.comp_def, Prod.map, id_eq,
          vGapStateProj, hsol, Option.isSome_none] using CloseTo.refl _
    · simp only [hi, ↓reduceIte]
      cases inp with
      | allow | serverEval _ | poll => exact closeTo_vGap_pure hst0
      | params => cases hpk : st.pkPublished <;> simpa [vGapStateProj, hpk, hsol] using
          closeTo_vGap_pure (oracle := fun _ => pure []) (s₂ := st) hst0
      | eval msg =>
        rcases hp : st.pending with _ | _
        · simp only [vGapStateProj, hp, Option.map_none, run_bind, run_sample, run_pure, pmf_norm]
          refine (closeTo_stepH1Fn_ensureGapH1_bind F κ d a msg st.h1 hinv.h1
            (ε := ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) fun _ h1' _ _ => ?_).mono (by
              rw [← ENNReal.coe_add, show (1 / 2 ^ κ : ℝ≥0) + 1 / 2 ^ κ = 2 / 2 ^ κ by ring]
              exact ENNReal.coe_le_coe.mpr (two_div_two_pow_le_voprfHonestStepErr F κ d _))
          have hcl := (F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExpUnit κ d).map fun rSim =>
            ((none : Option (VOPRFOutput F.Desc (List Bool))),
              ({ (vGapStateProj F d a b st).1 with
                h1 := fun x' => (h1'.lookup x').map fun r' => voprfToUnitNZ F d r' * a
                pending := some (msg, rSim), ready := none }, false))
          simp only [PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_map, PMF.map_comp]
            at hcl
          simpa only [← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq, vGapStateProj,
            hsol, Option.isSome_none, Option.map_some, voprfToUnitNZ] using hcl
        · simpa [vGapStateProj, hsol, hp] using
            closeTo_vGap_pure (oracle := fun _ => pure []) (s₂ := st) hst0
  · simpa only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] using closeTo_vGap_pure hst0
  · exact closeTo_voprfGapStep_net F outBits κ d a b nq st hinv hsol
  · simpa only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, Option.isSome_none,
      Bool.false_eq_true, Finset.notMem_empty, ↓reduceIte] using closeTo_vGap_pure hst0
  · simpa only [vGapStepEval, voprfGapStep, voprfUnifiedStep, hsol, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, ← PMF.bind_pure_comp, pmf_norm,
      Function.comp_def, Prod.map, id_eq] using
      ((closeTo_voprfGapROStep F outBits κ d a b roQ st hinv hsol).map fun x =>
        ((Sum.inr (Sum.inr (Sum.inr x.1)) :
            RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)), x.2)).mono
        (ENNReal.coe_le_coe.mpr (one_div_two_pow_le_voprfHonestStepErr F κ d _))

private theorem eval_run_voprfGapStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (a b : (ZMod (F.order d))ˣ) {α : Type}
    (P : ProbOracleComp (VOPRFExecSpec F) α) :
    (ProbOracleComp.run (oprfRunInterpret (voprfGapStep F outBits
        ⟨κ, d, F.encode d (a • F.generator d),
          F.encode d ((b : ZMod (F.order d)) • F.generator d)⟩) P {})
      fun req => pure (F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2)).eval =
      ProbOracleComp.runWith (vGapStepEval F outBits κ d a b) P {} := by
  let ddhO : Unit × List Bool → StateT Unit PMF (List Bool) :=
    fun req () => PMF.pure (F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2, ())
  rw [oprfRunInterpret, ← runWith_unit_map_fst (fun req : Unit × List Bool =>
      F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2),
    ProbOracleComp.runWith_run_interpret _ ddhO, PMF.map_comp]
  simpa only [Function.comp_def, Prod.map, id_eq] using
    ProbOracleComp.runWith_map_state _ (vGapStepEval F outBits κ d a b) Prod.fst
      (fun _ ⟨_, ⟨⟩⟩ => by
        rw [vGapStepEval, ← runWith_unit_map_fst (fun req : Unit × List Bool =>
          F.ddhFunctionOracle d (b : ZMod (F.order d)) req.2), PMF.map_comp]
        rfl) P ({}, ())

open ProbOracleComp in
/-- Concrete `C = ∅` Gap-CDH bound on `voprfBadGame` in terms of the expected inverse group order of
`gen κ` (no uniform group-order lower bound required). -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem succProbability_voprfBadGame_empty_le_gapCDH_expected (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    Game.succProbability (voprfBadGame F gen outBits A ⟨∅, Z, z⟩ κ) ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ +
        ((q * (q + 1) / 2 : ℕ) : ℝ≥0) *
          (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  simp only [voprfBadGame, DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine F.toPrimeOrderGroupFamily.succProbability_bind_le_add_expected_inv_order
    (gen κ).eval _ _ _ _ fun d _ => ?_
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))), add_assoc]
  refine uniform_units_bind_le_uniform_zmod _ _ _ ?_ fun bu => ?_
  · rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_one]
    simp only [voprfGapCDHRed, zero_smul, mul_zero, F.isElem_encode, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_true, run_pure, ProbComp.eval_pure,
      PMF.pure_bind, decide_true, PMF.bind_const, PMF.pure_apply_self]
  · rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
      Game.coe_succProbability_ennreal]
    refine (congrArg (fun p : PMF Bool => p true)
      (PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) _).symm).trans_le ?_
    refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun a _ => ?_
    by_cases ha : a = 0
    · subst ha
      simp only [voprfGapCDHRed, zero_smul, zero_mul, F.isElem_encode, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or, run_pure,
        ProbComp.eval_pure, PMF.pure_bind, decide_true, PMF.pure_apply_self]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · let au : (ZMod (F.order d))ˣ := Units.mk0 a ha
      have ha0 : (F.encode d (a • F.generator d) == F.encode d 0) = false :=
        beq_eq_false_iff_ne.mpr (encode_unit_smul_generator_ne_zero F d au)
      have hb0 : (F.encode d ((bu : ZMod (F.order d)) • F.generator d) == F.encode d 0) = false :=
        beq_eq_false_iff_ne.mpr (encode_unit_smul_generator_ne_zero F d bu)
      have hrun := runWith_voprfBad_le_accept_of_closeTo F outBits κ ∅ d bu
        (vGapStepEval F outBits κ d au bu) (vGapStateProj F d au bu) (VGapInv F d au bu)
        (fun st => st.hChal.length) (fun st => st.solution.isSome)
        (fun st => decide (st.solution.getD [] =
          F.encode d ((a * (bu : ZMod (F.order d))) • F.generator d)))
        (s₀ := {})
        ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), nofun⟩ rfl
        (Prod.ext (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (lookupVROOther_nil F) lookupTab_nil) rfl)
        (fun _ _ hb => hb)
        (fun _ _ _ hw _ hx => by
          supp_cases hx [vGapStepEval, voprfGapStep, hw, run_pure]
          exact hw)
        (fun _ hi hs => by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
          simp only [hw, Option.getD_some, hi.sol w hw, decide_true, au, Units.val_mk0])
        (fun r st hi _ hx => voprfGapStep_inv F outBits κ d au bu r st hi hx)
        (fun r st hi hb => closeTo_voprfGapStep F outBits κ d au bu r st hi hb) hQ
      simp only [voprfGapCDHRed, F.isElem_encode, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ha0, hb0, Bool.or_self, ↓reduceIte, run_bind, run_sample, run_pure, pmf_norm]
      rw [show a • F.generator d = au • F.generator d from rfl, eval_run_voprfGapStep]
      simpa only [← PMF.bind_pure_comp, Function.comp_def, ENNReal.coe_add,
        Game.coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr hrun

/-- Concrete `C = ∅` Gap-CDH bound on `voprfBadGame` with uniform group-order lower bound `M > 0`.
-/
theorem succProbability_voprfBadGame_empty_le_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    Game.succProbability (voprfBadGame F gen outBits A ⟨∅, Z, z⟩ κ) ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
  refine (succProbability_voprfBadGame_empty_le_gapCDH_expected F gen outBits A Z κ z hQ).trans ?_
  rw [div_eq_mul_inv (((q * (q + 1) / 2 : ℕ) : ℝ≥0))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (F.toPrimeOrderGroupFamily.expected_inv_order_le_inv_of_le (gen κ).eval hM hgen) zero_le)

/-- Concrete `C = ∅` UC distinguishing advantage bound for `voprfReal` vs
`(fvoprf, compSim voprfSim A)` in terms of `voprfGapCDHRed`, dyadic sampling drift
`(2 * q) / 2 ^ κ`, and Fiat–Shamir DLEQ programming/nonzero-nonce error `(q * (q + 1) / 2) / M`. -/
theorem advantage_voprf_empty_le_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol A
        (compSim (voprfSim F outBits) A) ∅ Z κ z ≤
      Game.succProbability (F.gapCDHWordGame (fun n => (gen n).eval)
        (voprfGapCDHRed F outBits A Z (fun _ => pure z)) κ) +
        (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) :=
  (advantage_voprf_le_bad F gen outBits A ∅ Z κ z).trans
    (succProbability_voprfBadGame_empty_le_gapCDH F gen outBits A Z κ z hM hgen hQ)

end Cslib.Crypto.Protocols.UC.VOPRF

end
