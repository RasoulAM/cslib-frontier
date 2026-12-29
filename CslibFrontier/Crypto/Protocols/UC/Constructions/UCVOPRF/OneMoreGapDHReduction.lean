/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.OneMoreGapDHReduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerCommon
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Corrupt-Client (`C = {1}`) One-More Gap-DH Reduction for Verifiable `2HashDH` UC VOPRF

Intermediate step toward `#8377` and `#11047`: tight black-box One-More Gap-DH reduction for
`voprfReal` against `(fvoprf, compSim voprfSim A)` when server `0` is honest and client `1` is
corrupted (`C = {1}`). The unconditional uniform strict oracle-PPT certificate for
`voprfOMGapDHRedCut` and the asymptotic `C = {1}` sampled distinguishing-advantage step under
`DecodablePrimeOrderGroupFamily.OneMoreGapDH` live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.OneMoreGapDHPPT`.

Given a One-More Gap-DH input `(1^κ, d, pk = k • g)` and adaptive access to `OneMoreGapDHOp`:

* If `pk = F.encode d 0`, `voprfOMGapDHRed` delegates to
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHGuessZero` (`1` `.challenge`
  query, `0` `.dhEval` queries), winning with probability `1` when `k = 0` so bridging
  `voprfBadGame`'s nonzero key `k ← (ZMod q)ˣ` to `oneMoreGapDHGame`'s `k ← ZMod q` incurs zero
  additive loss (`uniform_units_bind_le_uniform_zmod`).
* `publishPK` latches `pkPublished := true`, exposing `pk = k • g`.
* Fresh same-group `H₁(d, x)` queries reuse `OPRF.ensureOMH1` (`queryOMChallenge`).
* Admitted `deliverToServer a` queries (`pkPublished`, `serverUsed < allowed`, `F.isElem (d, a)`,
  and `a ≠ F.encode d 0`) call `queryOMDHEval`, clamp non-element replies from arbitrary external
  oracles to `F.encode d 0` (a no-op against `oneMoreGapDHOracle`), and simulate the Fiat–Shamir
  Chaum–Pedersen DLEQ proof without `k` via `simDLEQProof`, programming the challenge RO.
* Fresh `H₂(x, u)` queries call `queryOMDDH`; when `FlagBad` fires (`allowed ≤ used` on a fresh
  valid `(x, k • H₁(d, x))` query), `solved` holds `used + 1 > serverUsed = evalCount` distinct
  valid challenge claims and `voprfOMStep` freezes on `won = true`.

## Model boundary

* Only the reply-windowed reduction `voprfOMGapDHRedCut` is certified `IsOraclePPTOn` (in
  `OneMoreGapDHPPT.lean`).
* `voprfSim.IsPPT`, `voprfReal.IsPPT`, `Computational.Witness`, `Computational.EmulatesOn`, and
  `Computational.BoundedEmulation` are **not** proved here (`voprfSim` and `voprfReal` use exact
  non-dyadic `ProbComp.uniform` sampling over `ZMod (F.order d)` and `(ZMod (F.order d))ˣ`).
* Assuming `(absorbAdversary {1} A Z).IsPPT` directly does not imply that `A` is PPT or
  `(compSim (voprfSim F outBits) A).IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VOMRedState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfOMROStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfOMStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfOMGapDHRed`: explicit `C = {1}` One-More Gap-DH
  reduction.

## Main results

* `VOPRF.succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH_expected`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_corruptClient_le_oneMoreGapDH`: concrete
  `C = {1}` One-More Gap-DH bounds.

Original formalization for this library's local pull-based programmable-RO UC model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open scoped ENNReal NNReal

/-! ### `C = {1}` One-More Gap-DH reduction -/

/-- State of the `C = {1}` One-More Gap-DH reduction handler `voprfOMStep`. -/
structure VOMRedState : Type where
  /-- Whether the honest server has published `inp.publicKey` via `publishPK`. -/
  pkPublished : Bool := false
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Ideal VOPRF ticket counter consumed on valid corrupted-client `H₂` queries. -/
  used : ℕ := 0
  /-- Number of blinded requests answered by the honest server (`dhEval` calls made). -/
  serverUsed : ℕ := 0
  /-- Outgoing honest-server response `(b, π)`. -/
  resp : Option VOPRFServerResp := none
  /-- Next chronological challenge index allocated on a fresh `H₁(d, x)` query. -/
  nextIdx : ℕ := 0
  /-- Same-group `H₁(d, x)` table mapping `x ↦ (challengeIndex, challengeWord)`. -/
  h1 : List (List Bool × (ℕ × List Bool)) := []
  /-- Lazy off-group `H₁(d', x)` cache (`(encDesc d', x) ↦ w`). -/
  h1Other : List ((List Bool × List Bool) × List Bool) := []
  /-- Same-group programmable `H_chal(d, tr)` cache (`tr ↦ c`). -/
  hChal : List (DLEQTranscript × ℕ) := []
  /-- Lazy off-group `H_chal(d', tr)` cache (`(encDesc d', tr) ↦ c`). -/
  hChalOther : List ((List Bool × DLEQTranscript) × ℕ) := []
  /-- Direct `H₂(x, u)` digest cache. -/
  h2 : List ((List Bool × List Bool) × ℕ) := []
  /-- Collected valid `(challengeIndex, dhWord)` claims. -/
  solved : List OneMoreGapDHClaim := []
  /-- Freeze latch set once `FlagBad` fires (`allowed ≤ used` on a fresh valid `H₂` pair). -/
  won : Bool := false
  /-- Lazy honest-server `fvoprf` random-function table (`x ↦ y`). -/
  table : List (List Bool × ℕ) := []
  deriving DecidableEq, Repr

/-- Random-oracle transition step of the `C = {1}` VOPRF One-More Gap-DH reduction. -/
@[expose] noncomputable def voprfOMROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) (roQ : VOPRFROQuery F) (st : VOMRedState) :
    FunctionOracleComp OneMoreGapDHOp (VOPRFROValue × VOMRedState) :=
  let κ := inp.secParam
  let d := inp.groupParameters
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then do
      let ((_, w), nextIdx', h1') ← ensureOMH1 F d x st.nextIdx st.h1
      return (.groupElem w, { st with nextIdx := nextIdx', h1 := h1' })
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
  | .hashOut x u => match st.h2.lookup (x, u) with
    | some y => pure (.digest y, st)
    | none => do
      let ((idx, hWord), nextIdx', h1') ← ensureOMH1 F d x st.nextIdx st.h1
      let isDH ← queryOMDDH hWord u
      if isDH && F.isElem (d, u) then
        if st.used < st.allowed then do
          let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ x st.table)
          return (.digest y, { st with
            used := st.used + 1, nextIdx := nextIdx', h1 := h1',
            h2 := ((x, u), y) :: st.h2, solved := ⟨idx, u⟩ :: st.solved, table := tab' })
        else do
          let y ← ProbOracleComp.sample (dyadicSample outBits κ)
          return (.digest y, { st with
            nextIdx := nextIdx', h1 := h1', h2 := ((x, u), y) :: st.h2,
            solved := ⟨idx, u⟩ :: st.solved, won := true })
      else do
        let y ← ProbOracleComp.sample (dyadicSample outBits κ)
        return (.digest y, { st with
          nextIdx := nextIdx', h1 := h1', h2 := ((x, u), y) :: st.h2 })

/-- Stateful handler simulating `voprfUnifiedStep F outBits κ {1} d k false` against the interactive
`OneMoreGapDHOp` oracle, freezing immediately once `st.won = true`. -/
@[expose] noncomputable def voprfOMStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (inp : OneMoreGapDHInput F.toPrimeOrderGroupFamily) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT VOMRedState (FunctionOracleComp OneMoreGapDHOp) (VOPRFExecSpec F q) :=
  fun q st =>
    let κ := inp.secParam
    let d := inp.groupParameters
    let pk := inp.publicKey
    if st.won then pure (voprfDummyReply F d q, st)
    else match q with
    | .inl (i, x) =>
      if i = 1 then pure (none, st)
      else match x with
        | .params => pure (if st.pkPublished then some (.params d pk) else none, st)
        | .allow => pure (none, { st with allowed := st.allowed + 1 })
        | .serverEval msg => do
          let (_, nextIdx', h1') ← ensureOMH1 F d msg st.nextIdx st.h1
          let (y, tab') ← ProbOracleComp.sample (stepTableList outBits κ msg st.table)
          return (some (.value y), { st with nextIdx := nextIdx', h1 := h1', table := tab' })
        | .eval _ | .poll => pure (none, st)
    | .inr (.inl _) => pure (.inl none, st)
    | .inr (.inr (.inl netQ)) => match netQ with
      | .readParams => pure (.inr (.inl (.params d (if st.pkPublished then some pk else none))), st)
      | .publishPK => pure (.inr (.inl .ack), { st with pkPublished := true })
      | .registerPK _ | .deliverToClient _ => pure (.inr (.inl .ack), st)
      | .readBlinded => pure (.inr (.inl (.blinded none)), st)
      | .readResponse => pure (.inr (.inl (.response st.resp)), st)
      | .deliverToServer a =>
        if st.pkPublished && decide (st.serverUsed < st.allowed) &&
            F.isElem (d, a) && (a != F.encode d 0) then do
          let bRaw ← queryOMDHEval (F.elemLenBound d) a
          let b := if F.isElem (d, bRaw) then bRaw else F.encode d 0
          let (π, hc') ← ProbOracleComp.sample (simDLEQProof F κ d pk a b st.hChal)
          return (.inr (.inl .ack), { st with
            hChal := hc', resp := some ⟨b, π⟩, serverUsed := st.serverUsed + 1 })
        else pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl (i, roQ)))) =>
      if i = 1 then do
        let (v, st') ← voprfOMROStep F outBits inp roQ st
        return (.inr (.inr (.inl (some v))), st')
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr roQ))) => do
      let (v, st') ← voprfOMROStep F outBits inp roQ st
      return (.inr (.inr (.inr v)), st')

/-- Explicit `C = {1}` One-More Gap-DH reduction adversary from `(A, Z, draw)`. -/
@[expose] noncomputable def voprfOMGapDHRed (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) : F.OneMoreGapDHAdversary := fun inp =>
  let d := inp.groupParameters
  if !F.isElem (d, inp.publicKey) then pure []
  else if inp.publicKey == F.encode d 0 then F.oneMoreGapDHGuessZero inp
  else do
    let z ← ProbOracleComp.sample (draw inp.secParam)
    let res ← oprfRunInterpret (voprfOMStep F outBits inp)
      (absorbAdversary {1} A Z inp.secParam z) {}
    return res.2.solved

/-! ### Coupling between `voprfUnifiedStep ... {1}` and `voprfOMStep` -/

/-- Noncomputable discrete-logarithm retraction mapping `u • F.generator d ↦ u` for units
`u : (ZMod (F.order d))ˣ` and defaulting to `1` outside the nonzero orbit (used only in the
proof-only state projection `vOMStateProj`). -/
private noncomputable def voprfElemUnit (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    F.Carrier d → (ZMod (F.order d))ˣ :=
  Function.extend (fun u : (ZMod (F.order d))ˣ => u • F.generator d) id (fun _ => 1)

private theorem voprfElemUnit_smul_gen (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u : (ZMod (F.order d))ˣ) : voprfElemUnit F d (u • F.generator d) = u :=
  Function.Injective.extend_apply
    (fun _ _ h => Units.ext (F.smul_generator_injective d h)) id _ u

/-- Project a joint `C = {1}` reduction and `OneMoreGapDHState` pair onto a flagged unified VOPRF
state `VOPRFUnifiedState F d × Bool` for nonzero server key `k`. -/
private noncomputable def vOMStateProj (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (state : VOMRedState × F.OneMoreGapDHState d) :
    VOPRFUnifiedState F d × Bool :=
  let st := state.1
  let om := state.2
  ({ committedKey := if st.pkPublished then
       some (F.encode d ((k : ZMod (F.order d)) • F.generator d)) else none
     allowed := st.allowed, used := st.used, serverUsed := st.serverUsed
     pending := none, resp := st.resp, ready := none
     h1 := fun x => (st.h1.lookup x).bind fun p => (om.challenges[p.1]?).map (voprfElemUnit F d)
     h2 := fun p => st.h2.lookup p
     hChal := lookupVHChal F d st.hChal
     roOther := lookupVROOther F st.h1Other st.hChalOther
     table := lookupTab st.table },
   st.won)

/-- Joint simulation invariant on `VOMRedState × F.OneMoreGapDHState d` for nonzero server key `k`.
-/
private structure VOMInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (state : VOMRedState × F.OneMoreGapDHState d) : Prop where
  /-- `nextIdx` tracks the exact number of issued One-More Gap-DH challenges. -/
  nextIdx_eq : state.1.nextIdx = state.2.challenges.length
  /-- `evalCount` equals the number of honest-server `deliverToServer` evaluations performed. -/
  evalCount_eq : state.2.evalCount = state.1.serverUsed
  /-- Honest-server evaluations never exceed authorized tickets. -/
  serverUsed_le : state.1.serverUsed ≤ state.1.allowed
  /-- Every issued challenge is a nonzero unit multiple of `F.generator d`. -/
  challenges_unit : ∀ h ∈ state.2.challenges, ∃ u : (ZMod (F.order d))ˣ, h = u • F.generator d
  /-- Every cached `H₁` entry points to its in-bounds encoded challenge. -/
  h1_valid : ∀ x idx w, (x, (idx, w)) ∈ state.1.h1 →
    idx < state.2.challenges.length ∧ (state.2.challenges[idx]?).map (F.encode d) = some w
  /-- Cached `H₁` entries have pairwise distinct challenge indices. -/
  h1_idxs_nodup : (state.1.h1.map fun (_, idx, _) => idx).Nodup
  /-- Every cached same-group `H_chal` scalar is strictly below `F.order d`. -/
  hChal_lt : ∀ tr c, (tr, c) ∈ state.1.hChal → c < F.order d
  /-- Before `won` latches, `used` equals `solved.length` and stays at most `allowed`. -/
  used_eq : state.1.won = false →
    state.1.used = state.1.solved.length ∧ state.1.used ≤ state.1.allowed
  /-- Collected `solved` claims carry pairwise distinct challenge indices. -/
  solved_nodup : (state.1.solved.map OneMoreGapDHClaim.challengeIndex).Nodup
  /-- Every collected claim is backed by a cached `H₁` challenge, exact `k • h`, and `H₂` entry. -/
  solved_valid : ∀ c ∈ state.1.solved, ∃ x w h,
    state.1.h1.lookup x = some (c.challengeIndex, w) ∧
    state.2.challenges[c.challengeIndex]? = some h ∧
    c.dhWord = F.encode d ((k : ZMod (F.order d)) • h) ∧
    (state.1.h2.lookup (x, c.dhWord)).isSome = true
  /-- Once `won` latches, `oneMoreGapDHAccept` accepts `solved`. -/
  won_accept : state.1.won = true →
    F.oneMoreGapDHAccept d (k : ZMod (F.order d)) state.2 state.1.solved = true

private theorem vOMInv_after_ensureOMH1 {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : (ZMod (F.order d))ˣ} {st : VOMRedState} {om : F.OneMoreGapDHState d}
    (hinv : VOMInv F d k (st, om)) (x : List Bool)
    {p : ℕ × List Bool} {nextIdx' : ℕ} {h1' : List (List Bool × (ℕ × List Bool))}
    {om' : F.OneMoreGapDHState d}
    (hm : ((p, nextIdx', h1'), om') ∈
      (ProbOracleComp.runWith (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
        (ensureOMH1 F d x st.nextIdx st.h1) om).support) :
    VOMInv F d k ({ st with nextIdx := nextIdx', h1 := h1' }, om') ∧
      h1'.lookup x = some p ∧
      ∃ u : (ZMod (F.order d))ˣ,
        om'.challenges[p.1]? = some (u • F.generator d) ∧
        p.2 = F.encode d (u • F.generator d) := by
  simp only [ensureOMH1] at hm
  cases hlu : st.h1.lookup x with
  | some _ =>
    supp_cases hm [hlu, runWith_norm, Prod.mk.injEq] with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨hlt, hget⟩ := hinv.h1_valid x p.1 p.2 (mem_of_lookup_eq_some hlu)
    have hch : om'.challenges[p.1]? = some om'.challenges[p.1] := List.getElem?_eq_getElem hlt
    rw [hch, Option.map_some, Option.some.injEq] at hget
    obtain ⟨u, hu⟩ := hinv.challenges_unit _ (List.getElem_mem hlt)
    exact ⟨hinv, hlu, u, hu ▸ hch, hu ▸ hget.symm⟩
  | none =>
    simp only [hlu, ProbOracleComp.runWith_bind, F.runWith_queryOMChallenge d _ le_rfl,
      ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨u, -, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hnext : st.nextIdx = om.challenges.length := hinv.nextIdx_eq
    have hlast :
        (om.challenges ++ [u • F.generator d])[st.nextIdx]? = some (u • F.generator d) := by
      simp only [hnext, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    have hnot_idx : st.nextIdx ∉ st.h1.map (fun e => e.2.1) := fun hmem => by
      rcases List.mem_map.mp hmem with ⟨⟨x', idx', w'⟩, hm', hidx⟩
      have := (hinv.h1_valid x' idx' w' hm').1
      dsimp only at this hidx
      omega
    refine ⟨{ hinv with
        nextIdx_eq := by simp [hnext]
        challenges_unit := fun h hm' => (List.mem_append.mp hm').elim
          (hinv.challenges_unit h) (fun h1 => ⟨u, List.mem_singleton.mp h1⟩)
        h1_valid := fun x' idx' w' hm' => (List.mem_cons.mp hm').elim
          (fun hEq => by
            cases hEq
            exact ⟨by simp [hnext], by simp [hlast]⟩)
          (fun hm'' => let ⟨hlt, hget⟩ := hinv.h1_valid x' idx' w' hm''
            ⟨by simpa using Nat.lt_succ_of_lt hlt, by rwa [List.getElem?_append_left hlt]⟩)
        h1_idxs_nodup := List.nodup_cons.mpr ⟨hnot_idx, hinv.h1_idxs_nodup⟩
        solved_valid := fun c hc => by
          obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv.solved_valid c hc
          have hlt_c := (hinv.h1_valid xc c.challengeIndex wc (mem_of_lookup_eq_some hlu_c)).1
          have hne_x : xc ≠ x := fun hEq => by simp [hEq, hlu] at hlu_c
          exact ⟨xc, wc, hc', by simp [List.lookup, beq_false_of_ne hne_x, hlu_c],
            by rwa [List.getElem?_append_left hlt_c], hdh_c, hh2_c⟩
        won_accept := fun hwon => by
          have hacc := (F.oneMoreGapDHAccept_eq_true_iff d _ om st.solved).mp (hinv.won_accept hwon)
          refine (F.oneMoreGapDHAccept_eq_true_iff d _ _ st.solved).mpr
            ⟨hacc.1, hacc.2.1, fun c hc => ?_⟩
          obtain ⟨h, hget, hdh⟩ := hacc.2.2 c hc
          exact ⟨h, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1],
            hdh⟩ },
      by simp [List.lookup], u, hlast, rfl⟩

private theorem closeTo_stepH1Fn_ensureOMH1_bind (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ) (x : List Bool) (st : VOMRedState) (om : F.OneMoreGapDHState d)
    (hinv : VOMInv F d k (st, om)) {γ : Type*}
    {k₁ : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) → PMF γ}
    {k₂ : ((ℕ × List Bool) × ℕ × List (List Bool × (ℕ × List Bool))) ×
      F.OneMoreGapDHState d → PMF γ} {ε : ℝ≥0∞}
    (hk : ∀ p nextIdx' h1' om' (u : (ZMod (F.order d))ˣ),
      p.2 = F.encode d (u • F.generator d) →
      CloseTo
        (k₁ (u, fun x' => (h1'.lookup x').bind fun q =>
          (om'.challenges[q.1]?).map (voprfElemUnit F d)))
        (k₂ ((p, nextIdx', h1'), om')) ε) :
    CloseTo ((stepH1Fn F d x (vOMStateProj F d k (st, om)).1.h1).bind k₁)
      ((ProbOracleComp.runWith (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
        (ensureOMH1 F d x st.nextIdx st.h1) om).bind k₂) ε := by
  classical
  have hmap : (ProbOracleComp.runWith (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
        (ensureOMH1 F d x st.nextIdx st.h1) om).map (fun ((p, _, h1'), om') =>
          (voprfElemUnit F d (om'.challenges[p.1]?.getD 0),
            fun x' => (h1'.lookup x').bind fun q =>
              (om'.challenges[q.1]?).map (voprfElemUnit F d))) =
      stepH1Fn F d x (vOMStateProj F d k (st, om)).1.h1 := by
    simp only [ensureOMH1, stepH1Fn, vOMStateProj]
    cases hlu : st.h1.lookup x with
    | some p =>
      obtain ⟨hlt, _⟩ := hinv.h1_valid x p.1 p.2 (mem_of_lookup_eq_some hlu)
      have hget : om.challenges[p.1]? = some om.challenges[p.1] := List.getElem?_eq_getElem hlt
      rw [RandomOracle.answer_of_some _ _ x (voprfElemUnit F d om.challenges[p.1])
        (by simp only [hlu, Option.bind_some, hget, Option.map_some])]
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, hget, Option.getD_some]
    | none =>
      rw [RandomOracle.answer_of_none _ _ x (by simp only [hlu, Option.bind_none])]
      simp only [ProbOracleComp.runWith_bind, F.runWith_queryOMChallenge d _ le_rfl,
        ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun u => congrArg PMF.pure ?_)
      have hnext : st.nextIdx = om.challenges.length := hinv.nextIdx_eq
      have hlast : (om.challenges ++ [u • F.generator d])[st.nextIdx]? =
          some (u • F.generator d) := by
        simp only [hnext, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero]
      refine Prod.ext (by simp only [hlast, Option.getD_some, voprfElemUnit_smul_gen])
        (funext fun x' => ?_)
      rcases eq_or_ne x' x with rfl | hx
      · simp [List.lookup, hlast, voprfElemUnit_smul_gen]
      · simp only [List.lookup, beq_false_of_ne hx, Function.update_of_ne hx]
        cases hlu' : st.h1.lookup x' with
        | none => rfl
        | some q =>
          simp only [Option.bind_some,
            List.getElem?_append_left (hinv.h1_valid x' q.1 q.2 (mem_of_lookup_eq_some hlu')).1]
  rw [← hmap, PMF.bind_map]
  refine CloseTo.bind_right _ fun ⟨⟨p, nextIdx', h1'⟩, om'⟩ hm => ?_
  obtain ⟨_, _, u, hget, hp2⟩ := vOMInv_after_ensureOMH1 hinv x hm
  simpa only [Function.comp_def, hget, Option.getD_some, voprfElemUnit_smul_gen] using
    hk p nextIdx' h1' om' u hp2

/-- One-step joint `PMF` transition kernel of `voprfOMStep` executed against
`F.oneMoreGapDHOracle d k`. -/
private noncomputable def vOMStepEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (state : VOMRedState × F.OneMoreGapDHState d) :
    PMF (VOPRFExecSpec F q × (VOMRedState × F.OneMoreGapDHState d)) :=
  (ProbOracleComp.runWith (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
    (voprfOMStep F outBits (F.oneMoreGapDHPublicInput κ d (k : ZMod (F.order d))) q state.1)
    state.2).map fun ((r, st'), om') => (r, (st', om'))

private theorem vOM_runWith_pure_inv {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : (ZMod (F.order d))ˣ} {R : Type} {n : ℕ} {r r₀ : R}
    {st' st₀ : VOMRedState} {om om' : F.OneMoreGapDHState d}
    (h : ((r, st'), om') ∈ (ProbOracleComp.runWith
      (F.oneMoreGapDHOracle d (k : ZMod (F.order d))) (pure (r₀, st₀)) om).support)
    (hi : VOMInv F d k (st₀, om)) (hl : st₀.hChal.length ≤ n) :
    VOMInv F d k (st', om') ∧ st'.hChal.length ≤ n := by
  supp_cases h [runWith_norm]
  exact ⟨hi, hl⟩

private theorem closeTo_vOM_pure {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : (ZMod (F.order d))ˣ} {R : Type} {ε : ℝ≥0∞} {r : R}
    {st' : VOMRedState} {om : F.OneMoreGapDHState d} {s₁ : VOPRFUnifiedState F d × Bool}
    (h : s₁ = vOMStateProj F d k (st', om)) :
    CloseTo (PMF.pure (r, s₁))
      (((ProbOracleComp.runWith (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
        (pure (r, st')) om).map fun ((r', st''), om'') => (r', (st'', om''))).map
          (Prod.map id (vOMStateProj F d k))) ε := by
  simpa only [h, ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq] using
    (CloseTo.refl _).mono zero_le

private theorem vOMInv_solved_valid_cons_h2 {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : (ZMod (F.order d))ˣ} {st : VOMRedState} {om : F.OneMoreGapDHState d}
    (hinv : VOMInv F d k (st, om)) (m u : List Bool) (y : ℕ)
    {c : OneMoreGapDHClaim} (hc : c ∈ st.solved) :
    ∃ x w h, st.h1.lookup x = some (c.challengeIndex, w) ∧
      om.challenges[c.challengeIndex]? = some h ∧
      c.dhWord = F.encode d ((k : ZMod (F.order d)) • h) ∧
      ((((m, u), y) :: st.h2).lookup (x, c.dhWord)).isSome = true := by
  obtain ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv.solved_valid c hc
  refine ⟨xc, wc, hc', hlu_c, hget_c, hdh_c, ?_⟩
  by_cases heq : (xc, c.dhWord) = (m, u) <;> simp [List.lookup, heq, beq_false_of_ne, hh2_c]

private theorem vOMInv_hashOut_hit {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {k : (ZMod (F.order d))ˣ} {st1 : VOMRedState} {om1 : F.OneMoreGapDHState d}
    (hinv1 : VOMInv F d k (st1, om1)) (hwon : st1.won = false)
    {m u : List Bool} {p : ℕ × List Bool} {u0 : (ZMod (F.order d))ˣ}
    (hlu : st1.h2.lookup (m, u) = none) (hlu_m : st1.h1.lookup m = some p)
    (hget_h : om1.challenges[p.1]? = some (u0 • F.generator d))
    (hp2 : p.2 = F.encode d (u0 • F.generator d))
    (hcond : (F.ddhOraclePred d (k : ZMod (F.order d)) p.2 u && F.isElem (d, u)) = true)
    (y : ℕ) (tab' : List (List Bool × ℕ)) :
    (st1.used < st1.allowed → VOMInv F d k ({ st1 with
        used := st1.used + 1, h2 := ((m, u), y) :: st1.h2,
        solved := ⟨p.1, u⟩ :: st1.solved, table := tab' }, om1)) ∧
      (¬ st1.used < st1.allowed → VOMInv F d k ({ st1 with
        h2 := ((m, u), y) :: st1.h2, solved := ⟨p.1, u⟩ :: st1.solved, won := true }, om1)) := by
  have hu_eq : u = F.encode d ((k : ZMod (F.order d)) • (u0 • F.generator d)) := by
    rw [hp2, Units.smul_def, F.ddhOraclePred_smul_eq_beq, beq_iff_eq] at hcond
    simpa only [Units.smul_def, smul_smul] using hcond
  have hnot_solved : p.1 ∉ st1.solved.map OneMoreGapDHClaim.challengeIndex := fun hmem => by
    rcases List.mem_map.mp hmem with ⟨c, hc, hidx⟩
    obtain ⟨xc, _, _, hlu_c, hget_c, hdh_c, hh2_c⟩ := hinv1.solved_valid c hc
    rw [hidx] at hlu_c hget_c
    have hxm : xc = m := congrArg Prod.fst
      ((List.nodup_map_iff_inj_on (List.Nodup.of_map _ hinv1.h1_idxs_nodup)).mp
        hinv1.h1_idxs_nodup _ (mem_of_lookup_eq_some hlu_c) _ (mem_of_lookup_eq_some hlu_m) rfl)
    simp [hxm, hdh_c, Option.some.inj (hget_c.symm.trans hget_h), ← hu_eq, hlu] at hh2_c
  have hnodup' := List.nodup_cons.mpr ⟨hnot_solved, hinv1.solved_nodup⟩
  have hvalid' (c : OneMoreGapDHClaim) (hc : c ∈ (⟨p.1, u⟩ :: st1.solved)) :
      ∃ x w h, st1.h1.lookup x = some (c.challengeIndex, w) ∧
        om1.challenges[c.challengeIndex]? = some h ∧
        c.dhWord = F.encode d ((k : ZMod (F.order d)) • h) ∧
        ((((m, u), y) :: st1.h2).lookup (x, c.dhWord)).isSome = true := by
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨m, p.2, _, hlu_m, hget_h, hu_eq, by simp [List.lookup]⟩
    · exact vOMInv_solved_valid_cons_h2 hinv1 m u y hc'
  refine ⟨fun hlt => { hinv1 with
      used_eq := fun _ => ⟨by simpa using congrArg Nat.succ (hinv1.used_eq hwon).1, hlt⟩
      solved_nodup := hnodup', solved_valid := hvalid'
      won_accept := fun h => absurd (hwon ▸ h) Bool.false_ne_true },
    fun hlt => { hinv1 with
      used_eq := fun h => absurd h Bool.false_ne_true.symm
      solved_nodup := hnodup', solved_valid := hvalid'
      won_accept := fun _ => (F.oneMoreGapDHAccept_eq_true_iff d _ om1 _).mpr ⟨hnodup', by
        have h1 := (hinv1.used_eq hwon).1
        have h2 := hinv1.serverUsed_le
        have h3 := hinv1.evalCount_eq
        simp only [List.length_cons] at h1 h2 h3 ⊢
        omega,
        fun c hc => by
          obtain ⟨_, _, h', _, hg', hd', _⟩ := hvalid' c hc
          exact ⟨h', hg', hd'⟩⟩ }⟩

/-- Before `won` latches, `voprfOMROStep` preserves `VOMInv` and grows `hChal` by at most one entry
against `F.oneMoreGapDHOracle d k`. -/
private theorem voprfOMROStep_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (roQ : VOPRFROQuery F)
    (st : VOMRedState) (om : F.OneMoreGapDHState d) (hinv : VOMInv F d k (st, om))
    (hwon : st.won = false) {v : VOPRFROValue} {st' : VOMRedState} {om' : F.OneMoreGapDHState d}
    (hx : ((v, st'), om') ∈ (ProbOracleComp.runWith
      (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
      (voprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d (k : ZMod (F.order d))) roQ st)
      om).support) :
    VOMInv F d k (st', om') ∧ st'.hChal.length ≤ st.hChal.length + 1 := by
  cases roQ with
  | hashGroup _ m =>
    simp only [voprfOMROStep] at hx
    split_ifs at hx
    · supp_cases hx [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, Prod.mk.injEq] with
        ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, rfl⟩, rfl⟩
      exact ⟨(vOMInv_after_ensureOMH1 hinv m hm).1, Nat.le_succ _⟩
    · supp_cases hx [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, -, ⟨_, rfl⟩, rfl⟩
      exact ⟨{ hinv with }, Nat.le_succ _⟩
  | hashChal _ _ =>
    simp only [voprfOMROStep] at hx
    split_ifs at hx
    · supp_cases hx [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, hc, ⟨_, rfl⟩, rfl⟩
      obtain ⟨_, hhc', hlen⟩ := mem_support_stepVHChalList hinv.hChal_lt hc
      exact ⟨{ hinv with hChal_lt := hhc' }, hlen⟩
    · supp_cases hx [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨⟨_, _⟩, -, ⟨_, rfl⟩, rfl⟩
      exact ⟨{ hinv with }, Nat.le_succ _⟩
  | hashOut m u =>
    simp only [voprfOMROStep] at hx
    cases hlu : st.h2.lookup (m, u) with
    | some _ => exact vOM_runWith_pure_inv (by simpa only [hlu] using hx) hinv (Nat.le_succ _)
    | none =>
      simp only [hlu, ProbOracleComp.runWith_bind, F.runWith_queryOMDDH, PMF.pure_bind,
        PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨⟨p, _, _⟩, _⟩, hm, hrest⟩
      obtain ⟨hinv1, hlu_m, _, hget_h, hp2⟩ := vOMInv_after_ensureOMH1 hinv m hm
      by_cases hcond : (F.ddhOraclePred d (k : ZMod (F.order d)) p.2 u && F.isElem (d, u)) = true
      · simp only [hcond, ↓reduceIte] at hrest
        by_cases hlt : st.used < st.allowed
        · supp_cases hrest [hlt, runWith_norm, pmf_norm, Prod.mk.injEq] with
            ⟨⟨y, tab'⟩, -, ⟨_, rfl⟩, rfl⟩
          exact ⟨(vOMInv_hashOut_hit hinv1 hwon hlu hlu_m hget_h hp2 hcond y tab').1 hlt,
            Nat.le_succ _⟩
        · supp_cases hrest [hlt, runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨y, -, ⟨_, rfl⟩, rfl⟩
          exact ⟨(vOMInv_hashOut_hit hinv1 hwon hlu hlu_m hget_h hp2 hcond y st.table).2 hlt,
            Nat.le_succ _⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hrest
        supp_cases hrest [runWith_norm, pmf_norm, Prod.mk.injEq] with ⟨y, -, ⟨_, rfl⟩, rfl⟩
        exact ⟨{ hinv1 with solved_valid := fun _ hc =>
          vOMInv_solved_valid_cons_h2 hinv1 m u y hc }, Nat.le_succ _⟩

open ProbOracleComp in
/-- `vOMStepEval` preserves `VOMInv` and grows `hChal` by at most one entry on every query. -/
private theorem voprfOMStep_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (state : VOMRedState × F.OneMoreGapDHState d) (hinv : VOMInv F d k state)
    {rep : VOPRFExecSpec F q} {st' : VOMRedState} {om' : F.OneMoreGapDHState d}
    (hx : (rep, (st', om')) ∈ (vOMStepEval F outBits κ d k q state).support) :
    VOMInv F d k (st', om') ∧ st'.hChal.length ≤ state.1.hChal.length + 1 := by
  rcases state with ⟨st, om⟩
  supp_cases hx [vOMStepEval, Prod.mk.injEq] with ⟨⟨⟨_, _⟩, _⟩, hrun, rfl, rfl, rfl⟩
  dsimp only [voprfOMStep] at hrun
  cases hwon : st.won with
  | true => exact vOM_runWith_pure_inv (by rwa [ite_eq_left hwon] at hrun) hinv (Nat.le_succ _)
  | false =>
    rw [ite_eq_right (by simp [hwon])] at hrun
    rcases q with ⟨i, qi⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ)))
    · dsimp only at hrun
      by_cases hi : i = 1
      · exact vOM_runWith_pure_inv (by rwa [ite_eq_left hi] at hrun) hinv (Nat.le_succ _)
      rw [ite_eq_right hi] at hrun
      cases qi with
      | allow =>
        exact vOM_runWith_pure_inv hrun { hinv with
          serverUsed_le := Nat.le_succ_of_le hinv.serverUsed_le
          used_eq := fun _ => ⟨(hinv.used_eq hwon).1, Nat.le_succ_of_le (hinv.used_eq hwon).2⟩
          won_accept := fun hw => absurd (hwon ▸ hw) Bool.false_ne_true } (Nat.le_succ _)
      | serverEval msg =>
        supp_cases hrun [runWith_bind, runWith_sample, runWith_pure, pmf_norm, Prod.mk.injEq] with
          ⟨⟨⟨_, _, _⟩, _⟩, hm, ⟨_, _⟩, -, ⟨_, rfl⟩, rfl⟩
        exact ⟨{ (vOMInv_after_ensureOMH1 hinv msg hm).1 with }, Nat.le_succ _⟩
      | _ => exact vOM_runWith_pure_inv hrun hinv (Nat.le_succ _)
    · exact vOM_runWith_pure_inv hrun hinv (Nat.le_succ _)
    · dsimp only at hrun
      cases nq with
      | deliverToServer a =>
        dsimp only at hrun
        split_ifs at hrun with hall
        · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hall
          rcases hall with ⟨-, hlt, ha, -⟩
          supp_cases hrun [runWith_bind,
            F.runWith_queryOMDHEval_of_isElem d (k : ZMod (F.order d)) le_rfl ha,
            runWith_sample, runWith_pure, pmf_norm, Prod.mk.injEq] with
            ⟨⟨_, _⟩, hsim, ⟨_, rfl⟩, rfl⟩
          obtain ⟨_, _, hhc', hlen⟩ := mem_support_simDLEQProof hinv.hChal_lt hsim
          exact ⟨{ hinv with
            evalCount_eq := by simpa only [Nat.add_right_cancel_iff] using hinv.evalCount_eq
            serverUsed_le := hlt, hChal_lt := hhc', used_eq := fun _ => hinv.used_eq hwon
            won_accept := fun hw => absurd (hwon ▸ hw) Bool.false_ne_true }, hlen⟩
        · exact vOM_runWith_pure_inv hrun hinv (Nat.le_succ _)
      | _ => exact vOM_runWith_pure_inv hrun { hinv with } (Nat.le_succ _)
    all_goals
      dsimp only at hrun
      try split_ifs at hrun <;> try exact vOM_runWith_pure_inv hrun hinv (Nat.le_succ _)
      supp_cases hrun [runWith_bind, runWith_pure, Prod.mk.injEq] with
        ⟨⟨⟨_, _⟩, _⟩, hro, ⟨_, rfl⟩, rfl⟩
      exact voprfOMROStep_inv F outBits κ d k roQ st om hinv hwon hro

open ProbOracleComp in
/-- Before `won` latches, `voprfOMROStep` simulates `voprfUnifiedROStep F outBits κ {1} d k false`
within statistical distance `1 / 2 ^ κ`. -/
private theorem closeTo_voprfOMROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (roQ : VOPRFROQuery F)
    (st : VOMRedState) (om : F.OneMoreGapDHState d) (hinv : VOMInv F d k (st, om))
    (hwon : st.won = false) :
    CloseTo (voprfUnifiedROStep F outBits κ {1} d k false roQ (vOMStateProj F d k (st, om)).1)
      ((runWith (F.oneMoreGapDHOracle d (k : ZMod (F.order d)))
          (voprfOMROStep F outBits (F.oneMoreGapDHPublicInput κ d (k : ZMod (F.order d))) roQ st)
          om).map fun ((v, st'), om') => (v, vOMStateProj F d k (st', om')))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  cases roQ with
  | hashGroup d' x =>
    simp only [voprfUnifiedROStep, voprfOMROStep]
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [hdd, ↓reduceIte, runWith_bind, runWith_pure, pmf_norm]
      rw [← PMF.bind_pure_comp]
      refine closeTo_stepH1Fn_ensureOMH1_bind F d k x st om hinv fun _ _ _ _ _ hp2 => ?_
      simp only [vOMStateProj, hwon, hp2]
      exact (CloseTo.refl _).mono zero_le
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte, runWith_bind, runWith_sample, runWith_pure,
        pmf_norm]
      have hcl := (closeTo_stepH1OtherList_voprf F outBits κ d' x st.h1Other st.hChalOther).map
        fun p => (p.1, ({ (vOMStateProj F d k (st, om)).1 with roOther := p.2 }, false))
      rw [PMF.map_comp] at hcl
      simpa only [← PMF.bind_pure_comp, Function.comp_def, vOMStateProj, hwon] using hcl
  | hashChal d' tr =>
    have hcl := closeTo_voprfUnifiedRO_hashChal F outBits κ h0 d d' k tr
      (vOMStateProj F d k (st, om)).1 st.h1Other st.hChal st.hChalOther rfl rfl hinv.hChal_lt
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true <;>
      simpa only [voprfOMROStep, hdd, Bool.false_eq_true, ↓reduceIte, runWith_bind, runWith_sample,
        runWith_pure, pmf_norm, vOMStateProj, hwon] using hcl
  | hashOut x u =>
    simp only [voprfUnifiedROStep, voprfOMROStep]
    cases hlu : st.h2.lookup (x, u) with
    | some _ =>
      simp only [vOMStateProj, hlu, hwon, runWith_pure, pmf_norm]
      exact (CloseTo.refl _).mono zero_le
    | none =>
      have hlu' : (vOMStateProj F d k (st, om)).1.h2 (x, u) = none := hlu
      simp only [hlu', h0, h1, false_and, not_false_eq_true, true_and, Bool.false_eq_true,
        ↓reduceIte, runWith_bind, F.runWith_queryOMDDH, pmf_norm]
      refine closeTo_stepH1Fn_ensureOMH1_bind F d k x st om hinv fun _ _ _ _ u0 hp2 => ?_
      dsimp only [vOMStateProj]
      rw [hp2, Units.smul_def, F.ddhOraclePred_smul_eq_beq]
      by_cases hdh : (u == F.encode d (((k : ZMod (F.order d)) * (u0 : ZMod (F.order d))) •
          F.generator d)) = true
      · by_cases hlt : st.used < st.allowed
        · simp only [hdh, hlt, ↓reduceIte, runWith_bind, runWith_sample, runWith_pure, pmf_norm]
          rw [← eval_stepTableList_map outBits κ x st.table, PMF.map_comp]
          simpa only [← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq, hwon,
            lookup_cons_eq_update] using (CloseTo.refl _).mono zero_le
        · simpa only [hdh, hlt, ↓reduceIte, runWith_bind, runWith_sample, runWith_pure, pmf_norm,
            ← PMF.bind_pure_comp, Function.comp_def, lookup_cons_eq_update] using
            (CloseTo.refl _).mono zero_le
      · simpa only [hdh, Bool.false_eq_true, ↓reduceIte, runWith_bind, runWith_sample, runWith_pure,
          pmf_norm, ← PMF.bind_pure_comp, Function.comp_def, hwon, lookup_cons_eq_update] using
          (CloseTo.refl _).mono zero_le

open ProbOracleComp in
private theorem closeTo_vOM_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ) (nq : VOPRFNetQ)
    (st : VOMRedState) (om : F.OneMoreGapDHState d) (hwon : st.won = false) :
    CloseTo (voprfUnifiedStep F outBits κ {1} d k false (.inr (.inr (.inl nq)))
        (vOMStateProj F d k (st, om)).1)
      ((vOMStepEval F outBits κ d k (.inr (.inr (.inl nq))) (st, om)).map
        (Prod.map id (vOMStateProj F d k)))
      ↑(voprfHonestStepErr F κ d st.hChal.length) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  simp only [vOMStepEval, voprfOMStep, voprfUnifiedStep, hwon, Bool.false_eq_true, h0,
    not_false_eq_true, true_and, false_and, ↓reduceIte]
  cases nq with
  | readParams | readResponse | registerPK _ | readBlinded =>
    exact closeTo_vOM_pure (by simp only [vOMStateProj, hwon])
  | deliverToClient _ =>
    cases hpk : st.pkPublished <;>
      simp only [vOMStateProj, hpk, Bool.false_eq_true, ↓reduceIte] <;>
      exact closeTo_vOM_pure (by simp [vOMStateProj, hpk, hwon])
  | publishPK =>
    cases hpk : st.pkPublished <;>
      simp only [vOMStateProj, hpk, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
        Option.isNone_some] <;>
      exact closeTo_vOM_pure (by simp [vOMStateProj])
  | deliverToServer a =>
    cases hpk : st.pkPublished <;>
      simp only [vOMStateProj, hpk, Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte,
        allowVDeliverToServer, h0, h1, not_false_eq_true, decide_true, Bool.and_true]
    · exact closeTo_vOM_pure (by simp [vOMStateProj, hpk, hwon])
    · split_ifs with hall
      · have ha : F.isElem (d, a) = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hall).1).2
        have hb := F.isElem_smul_of_isElem (k : ZMod (F.order d)).val ha
        simpa only [runWith_bind,
          F.runWith_queryOMDHEval_of_isElem d (k : ZMod (F.order d)) le_rfl ha, hb, ↓reduceIte,
          runWith_sample, runWith_pure, pmf_norm, Prod.map, id_eq, vOMStateProj, hpk, hwon] using
          closeTo_voprfUnified_deliverToServer_sim F κ d (k : ZMod (F.order d)) ha
            (vOMStateProj F d k (st, om)).1 st.hChal
      · exact closeTo_vOM_pure (by simp [vOMStateProj, hpk, hwon])

open ProbOracleComp in
/-- Before the bad flag fires, `vOMStepEval` simulates
`OracleComp.withBadFlag (voprfUnifiedStep F outBits κ {1} d k false)` within
`voprfHonestStepErr F κ d state.1.hChal.length` on every `VOPRFExecSpec F` query. -/
private theorem closeTo_voprfOMStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (state : VOMRedState × F.OneMoreGapDHState d) (hinv : VOMInv F d k state)
    (hbad : (vOMStateProj F d k state).2 = false) :
    CloseTo (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ {1} d k false) q
        (vOMStateProj F d k state))
      ((vOMStepEval F outBits κ d k q state).map (Prod.map id (vOMStateProj F d k)))
      ↑(voprfHonestStepErr F κ d state.1.hChal.length) := by
  rcases state with ⟨st, om⟩
  have hwon : st.won = false := hbad
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hst0 : ((vOMStateProj F d k (st, om)).1, false) = vOMStateProj F d k (st, om) :=
    Prod.ext rfl hbad.symm
  have hwrap (roQ : VOPRFROQuery F)
      (wrap : VOPRFROValue → RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
    ((closeTo_voprfOMROStep F outBits κ d k roQ st om hinv hwon).map fun x => (wrap x.1, x.2)).mono
      (ENNReal.coe_le_coe.mpr (one_div_two_pow_le_voprfHonestStepErr F κ d st.hChal.length))
  rw [← hst0, OracleComp.withBadFlag_false]
  rcases q with ⟨i, qi⟩ | (_ | (nq | (⟨i, roQ⟩ | roQ)))
  · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [vOMStepEval, voprfOMStep, voprfUnifiedStep, hwon, Bool.false_eq_true, h0,
        Fin.reduceEq, ↓reduceIte]
      cases qi with
      | eval _ | poll => exact closeTo_vOM_pure hst0
      | params =>
        cases hpk : st.pkPublished <;>
          simpa [vOMStateProj, hpk, hwon] using closeTo_vOM_pure (st' := st) hst0
      | allow => exact closeTo_vOM_pure (by simp only [vOMStateProj, hwon])
      | serverEval _ =>
        simp only [runWith_bind, runWith_sample, runWith_pure, pmf_norm]
        refine closeTo_stepH1Fn_ensureOMH1_bind F d k _ st om hinv fun _ _ _ _ _ _ => ?_
        dsimp only [vOMStateProj]
        rw [← eval_stepTableList_map outBits κ _ st.table, PMF.map_comp]
        simpa only [← PMF.bind_pure_comp, pmf_norm, Function.comp_def, Prod.map, id_eq,
          vOMStateProj, hwon] using (CloseTo.refl _).mono zero_le
    · simp only [vOMStepEval, voprfOMStep, voprfUnifiedStep, hwon, Bool.false_eq_true, h1,
        ↓reduceIte]
      exact closeTo_vOM_pure hst0
  · simp only [vOMStepEval, voprfOMStep, hwon, Bool.false_eq_true, ↓reduceIte]
    exact closeTo_vOM_pure hst0
  · exact closeTo_vOM_net F outBits κ d k nq st om hwon
  · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [vOMStepEval, voprfOMStep, voprfUnifiedStep, hwon, Bool.false_eq_true, h0,
        Fin.reduceEq, ↓reduceIte]
      exact closeTo_vOM_pure hst0
    · simpa only [vOMStepEval, voprfOMStep, voprfUnifiedStep, hwon, Bool.false_eq_true, h1,
        ↓reduceIte, runWith_bind, runWith_pure, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def,
        Prod.map, id_eq] using hwrap roQ (fun v => .inr (.inr (.inl (some v))))
  · simpa only [vOMStepEval, voprfOMStep, voprfUnifiedStep, hwon, Bool.false_eq_true, ↓reduceIte,
      runWith_bind, runWith_pure, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def, Prod.map,
      id_eq] using hwrap roQ (fun v => .inr (.inr (.inr v)))

open ProbOracleComp in
/-- Concrete `C = {1}` One-More Gap-DH bound on `voprfBadGame` in terms of the expected inverse
group order of `gen κ` (no uniform group-order lower bound required). -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH_expected
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary {1} A Z κ z).IsQueryBounded q) :
    Game.succProbability (voprfBadGame F gen outBits A ⟨{1}, Z, z⟩ κ) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (voprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (2 * q : ℝ≥0) / 2 ^ κ +
        ((q * (q + 1) / 2 : ℕ) : ℝ≥0) *
          (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  simp only [voprfBadGame, DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage,
    DecodablePrimeOrderGroupFamily.oneMoreGapDHGame]
  refine F.toPrimeOrderGroupFamily.succProbability_bind_le_add_expected_inv_order
    (gen κ).eval _ _ _ _ fun d _ => ?_
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [DecodablePrimeOrderGroupFamily.oneMoreGapDHExperiment, add_assoc]
  refine uniform_units_bind_le_uniform_zmod _ _ _ ?_ fun ku => ?_
  · rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_one]
    simp only [DecodablePrimeOrderGroupFamily.oneMoreGapDHPublicInput, voprfOMGapDHRed, zero_smul,
      F.isElem_encode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      DecodablePrimeOrderGroupFamily.oneMoreGapDHGuessZero, queryOMChallenge, runWith_bind,
      runWith_map, runWith_query, runWith_pure, DecodablePrimeOrderGroupFamily.oneMoreGapDHOracle,
      pmf_norm, Prod.map, id_eq, DecodablePrimeOrderGroupFamily.oneMoreGapDHAccept, List.map_cons,
      List.map_nil, List.nodup_singleton, true_and, decide_true, List.length_singleton,
      Nat.lt_add_one, Bool.and_self, List.all_cons, List.all_nil, List.nil_append,
      List.getElem?_cons_zero, PMF.bind_const, PMF.pure_apply_self]
  · have hk0 : (F.encode d ((ku : ZMod (F.order d)) • F.generator d) == F.encode d 0) = false :=
      beq_eq_false_iff_ne.mpr (encode_unit_smul_generator_ne_zero F d ku)
    have hrun := runWith_voprfBad_le_accept_of_closeTo F outBits κ {1} d ku
      (vOMStepEval F outBits κ d ku) (vOMStateProj F d ku) (VOMInv F d ku)
      (fun s => s.1.hChal.length) (fun s => s.1.won)
      (fun s => F.oneMoreGapDHAccept d (ku : ZMod (F.order d)) s.2 s.1.solved) (s₀ := ({}, {}))
      ⟨rfl, rfl, Nat.zero_le 0, nofun, (fun _ _ _ h => nomatch h), List.nodup_nil,
        (fun _ _ h => nomatch h), fun _ => ⟨rfl, Nat.zero_le 0⟩, List.nodup_nil, nofun, nofun⟩ rfl
      (Prod.ext (VOPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (lookupVROOther_nil F) lookupTab_nil) rfl)
      (fun _ _ hb => hb)
      (fun _ _ _ hw _ hx => by
        supp_cases hx [vOMStepEval, voprfOMStep, hw, runWith_norm]
        exact hw)
      (fun _ hi hw => hi.won_accept hw)
      (fun r s hi _ hx => voprfOMStep_inv F outBits κ d ku r s hi hx)
      (fun r s hi hb => closeTo_voprfOMStep F outBits κ d ku r s hi hb) hQ
    simp only [DecodablePrimeOrderGroupFamily.oneMoreGapDHPublicInput, voprfOMGapDHRed,
      oprfRunInterpret, F.isElem_encode, Bool.not_true, Bool.false_eq_true, hk0, ↓reduceIte,
      runWith_bind, runWith_sample, runWith_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      runWith_run_interpret, PMF.map_bind, PMF.bind_map, Function.comp_def]
    have hkeq : (fun q (state : VOMRedState × F.OneMoreGapDHState d) =>
        (runWith (F.oneMoreGapDHOracle d (ku : ZMod (F.order d)))
          ((voprfOMStep F outBits {
              secParam := κ, groupParameters := d,
              publicKey := F.encode d ((ku : ZMod (F.order d)) • F.generator d) } q).run
            state.1) state.2).map fun x => (x.1.1, (x.1.2, x.2))) =
        vOMStepEval F outBits κ d ku := rfl
    rw [hkeq]
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using hrun

/-- Concrete `C = {1}` One-More Gap-DH bound on `voprfBadGame` with uniform group-order lower bound
`M > 0`. -/
theorem succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (absorbAdversary {1} A Z κ z).IsQueryBounded q) :
    Game.succProbability (voprfBadGame F gen outBits A ⟨{1}, Z, z⟩ κ) ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (voprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) := by
  refine (succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH_expected
    F gen outBits A Z κ z hQ).trans ?_
  rw [div_eq_mul_inv (((q * (q + 1) / 2 : ℕ) : ℝ≥0))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (F.toPrimeOrderGroupFamily.expected_inv_order_le_inv_of_le (gen κ).eval hM hgen) zero_le)

/-- Concrete `C = {1}` UC distinguishing advantage bound for `voprfReal` vs
`(fvoprf, compSim voprfSim A)` in terms of `voprfOMGapDHRed`, dyadic sampling drift
`(2 * q) / 2 ^ κ`, and Fiat–Shamir DLEQ programming/nonzero-nonce error `(q * (q + 1) / 2) / M`. -/
theorem advantage_voprf_corruptClient_le_oneMoreGapDH (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M q : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hQ : (absorbAdversary {1} A Z κ z).IsQueryBounded q) :
    advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol A
        (compSim (voprfSim F outBits) A) {1} Z κ z ≤
      F.oneMoreGapDHAdvantage (fun n => (gen n).eval)
        (voprfOMGapDHRed F outBits A Z (fun _ => pure z)) κ +
        (2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (M : ℝ≥0) :=
  (advantage_voprf_le_bad F gen outBits A {1} Z κ z).trans
    (succProbability_voprfBadGame_corruptClient_le_oneMoreGapDH F gen outBits A Z κ z hM hgen hQ)

end Cslib.Crypto.Protocols.UC.VOPRF

end
