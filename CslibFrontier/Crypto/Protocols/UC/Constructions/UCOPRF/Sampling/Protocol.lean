/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Internal
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-Coin Dyadic `2HashDH` UC OPRF Protocol and Sampling Bridge

Replaces every exact, non-dyadic `ProbComp.uniform` draw over `(ZMod (F.order d))ˣ` in `oprfRO`,
`oprfHybrid`, and `oprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Protocol.lean`) with the fair-coin
approximate sampler `PrimeOrderGroupFamily.sampleNonzeroExp`, computing modular inverses via
Fermat's little theorem (`Turing.MultiTapeTM.powMod`). Part of `#8377`, `#11047`, and `#10521`.

Every output of `sampleUnitElemSampled F κ d` is a genuine unit of `ZMod (F.order d)` paired with
its nonzero encoded group element, so honest-run correctness (`oprfHonestRunSampled_eval`) holds
with exact probability `1`. Initialization draws `1` nonzero server key via `sampleNonzeroExp`,
and each activation of the composed `fro`-hybrid execution draws at most `2` nonzero exponents
(honest client `eval` samples `H₁` and a blinding unit; `H₂` already uses `dyadicSample`), giving
`CloseTo` distance at most `(2 * q + 1) / 2 ^ κ` over any `q`-query-bounded or
`oprfReplyCap`-lowered `q`-query-bounded (`OPRFElemBoundedAt`) absorbed execution.

## Model boundary

This module covers only the fair-coin sampler, protocol definitions, exact honest-run correctness,
and `CloseTo` closeness to `oprfReal` in this library's two-party, single-session,
static-corruption, pull-based, local programmable-RO UC model (not ITM UC [Canetti2020]). No
`Protocol.IsPPT` certificate is proved here: `oprfROSampled` stores `secParam` inside
`RandomOracleState` (via `fro`) and `oprfHybridSampled` stores `desc : F.Desc` inside
`OPRFProtoState`, so `PPTCertificate.preserve` over unreachable states with unbounded `outBits` or
`PrimeOrderGroupFamily.Desc` requires a separate `κ`-fixed/clamped proxy (as in `ROCommitment`).
All declarations are original formalizations for this library.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.unitScalarOfNat`,
  `Cslib.Crypto.Protocols.UC.OPRF.sampleUnitElemSampled`: Fermat-inversion `UnitScalar` builder and
  fair-coin approximate nonzero-element sampler.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfROSampleDyadic`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfROSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHybridSampledHandle`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHybridSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfRealSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRunSampled`: fair-coin local random oracle, hybrid
  protocol, composed real protocol, and honest-run sequence.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.unitScalarOfNat_ofUnit`,
  `Cslib.Crypto.Protocols.UC.OPRF.mem_support_sampleUnitElemSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.closeTo_sampleUnitElemSampled`: exact unit correspondence,
  support characterization, and `1 / 2 ^ κ` closeness for `sampleUnitElemSampled`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRunSampled_eval`: exact probability-`1` honest-run
  correctness of `oprfHybridSampledHandle` under `C = ∅`.
* `Cslib.Crypto.Protocols.UC.OPRF.closeTo_eval_exec_oprfRealSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.closeTo_eval_exec_oprfRealSampled_of_lowered`:
  `(2 * q + 1) / 2 ^ κ` closeness between `oprfRealSampled` and `oprfReal`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified): `2HashDH`
  OPRF protocol.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, pp. 454–456 (`2HashDH` / `OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal
open scoped ENNReal NNReal

/-! ### Fair-coin unit-scalar and group-element samplers -/

/-- Build a `UnitScalar` from a canonical residue `r` modulo `q`, computing its inverse via
Fermat's little theorem `powMod q r (q - 2)`. -/
@[expose] def unitScalarOfNat (q r : ℕ) : UnitScalar :=
  { fwd := r, inv := powMod q r (q - 2) }

/-- For a prime modulus `q`, `unitScalarOfNat q u.val.val` equals `UnitScalar.ofUnit u`. -/
theorem unitScalarOfNat_ofUnit {q : ℕ} (hq : q.Prime) (u : (ZMod q)ˣ) :
    unitScalarOfNat q u.val.val = UnitScalar.ofUnit u := by
  have : Fact q.Prime := ⟨hq⟩
  have hlt : powMod q u.val.val (q - 2) < q := by
    rw [powMod_of_ne_zero hq.ne_zero]
    exact Nat.mod_lt _ hq.pos
  have hcast : (powMod q u.val.val (q - 2) : ZMod q) = (u⁻¹ : (ZMod q)ˣ).val := by
    rw [powMod_sub_two_zmod u.val u.ne_zero, Units.val_inv_eq_inv_val]
  have hinv : powMod q u.val.val (q - 2) = (u⁻¹ : (ZMod q)ˣ).val.val := by
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt] at hv
  simp only [unitScalarOfNat, UnitScalar.ofUnit, hinv]

/-- Fair-coin dyadic approximation to `sampleUnitElem`: draws `r ← sampleNonzeroExp κ d` and
returns `(unitScalarOfNat (F.order d) r, F.smul (d, r, F.encode d (F.generator d)))`. -/
@[expose] noncomputable def sampleUnitElemSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) : ProbComp (UnitScalar × List Bool) := do
  let r ← F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d
  return (unitScalarOfNat (F.order d) r, F.smul (d, r, F.encode d (F.generator d)))

/-- Every outcome in the support of `sampleUnitElemSampled F κ d` is
`(UnitScalar.ofUnit u, F.encode d (u • F.generator d))` for some unit `u : (ZMod (F.order d))ˣ`. -/
theorem mem_support_sampleUnitElemSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) {sc : UnitScalar} {w : List Bool}
    (h : (sc, w) ∈ (sampleUnitElemSampled F κ d).eval.support) :
    ∃ u : (ZMod (F.order d))ˣ,
      sc = UnitScalar.ofUnit u ∧ w = F.encode d (u • F.generator d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  supp_cases h [sampleUnitElemSampled] with ⟨r, hr, rfl, rfl⟩
  have hlt := (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr).2
  have hne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp κ d hr
  let u : (ZMod (F.order d))ˣ := Units.mk0 (r : ZMod (F.order d)) hne
  have hval : u.val.val = r := ZMod.val_natCast_of_lt hlt
  refine ⟨u, ?_, ?_⟩
  · rw [← hval, unitScalarOfNat_ofUnit (F.prime_order d) u]
  · rw [F.smul_encode, Units.smul_def, Units.val_mk0]

/-- `sampleUnitElemSampled F κ d` is within statistical distance `1 / 2 ^ κ` of
`sampleUnitElem F d` mapped through `UnitScalar.ofUnit`. -/
theorem closeTo_sampleUnitElemSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) :
    CloseTo (sampleUnitElemSampled F κ d).eval
      ((sampleUnitElem F d).eval.map (Prod.map UnitScalar.ofUnit id))
      (1 / 2 ^ κ : ℝ≥0) := by
  let f : ZMod (F.order d) → UnitScalar × List Bool := fun z =>
    (unitScalarOfNat (F.order d) z.val, F.encode d (z • F.generator d))
  have hL : (sampleUnitElemSampled F κ d).eval =
      ((F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d).eval.map
        (Nat.cast : ℕ → ZMod (F.order d))).map f := by
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    simp only [sampleUnitElemSampled, ProbComp.eval_bind, ProbComp.eval_pure]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hlt := (F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hr).2
    simp only [Function.comp_apply, f, ZMod.val_natCast_of_lt hlt, F.smul_encode]
  have hR : (sampleUnitElem F d).eval.map (Prod.map UnitScalar.ofUnit id) =
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map f := by
    simp only [sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.map_comp]
    rw [← PMF.bind_pure_comp]
    simp only [Function.comp_def, Prod.map, id_eq, f,
      unitScalarOfNat_ofUnit (F.prime_order d), Units.smul_def]
  rw [hL, hR]
  exact (F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units κ d).map f

/-! ### Fair-coin dyadic `2HashDH` OPRF protocol -/

/-- Fair-coin fresh-answer sampler for `oprfROSampled`, replacing `sampleUnitElem` with
`sampleUnitElemSampled` on `hashGroup` and keeping `dyadicSample` on `hashOut`. -/
@[expose] noncomputable def oprfROSampleDyadic (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) : OPRFROQuery F → ProbComp OPRFROValue
  | .hashGroup d _ => do
    let (_, w) ← sampleUnitElemSampled F κ d
    return .groupElem w
  | .hashOut _ _ => do
    let y ← dyadicSample outBits κ
    return .digest y

/-- Fair-coin local random oracle $\mathcal{F}_{\mathrm{ro}}$ instantiating `UC.fro 2` with
`oprfROSampleDyadic`. -/
noncomputable abbrev oprfROSampled (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 (OPRFROQuery F) OPRFROValue (OPRFROQuery F) OPRFROValue :=
  fro 2 (oprfROSampleDyadic F outBits)

/-- Transition handler of `oprfHybridSampled`: replaces the client's exact uniform blinding draw in
`.inl (i, .eval inp)` with `sampleUnitElemSampled F κ s.desc`, and delegates every other branch
(none of which calls `ProbComp.uniform`) directly to `oprfHybridHandle`. -/
@[expose] noncomputable def oprfHybridSampledHandle (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × OPRFInput) ⊕ OPRFNetQ) (s : OPRFProtoState F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (protocolSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc) q ×
        OPRFProtoState F) :=
  match q with
  | .inl (i, .eval inp) =>
    if i = 0 then pure (none, s)
    else if (1 : Fin 2) ∈ C then pure (none, s)
    else match s.clientPending with
      | none => do
        let hOpt ← callRO 1 (.hashGroup s.desc inp)
        let (sc, _) ← ProbOracleComp.sample (sampleUnitElemSampled F κ s.desc)
        let a := blindWord F s.desc sc (extractGroupElem hOpt)
        return (none, { s with
          clientPending := some { input := inp, blind := sc, blindedMsg := a }
          clientReady := none })
      | some _ => pure (none, s)
  | q' => oprfHybridHandle F C q' s

/-- Fair-coin two-party Hashed-DH (`2HashDH`) OPRF hybrid protocol, sampling the nonzero server key
with `PrimeOrderGroupFamily.sampleNonzeroExp` and client blinding scalars with
`sampleUnitElemSampled`. -/
@[expose] noncomputable def oprfHybridSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc)
      (OPRFROQuery F) OPRFROValue := fun κ C => {
  State := OPRFProtoState F
  init := do
    let d ← gen κ
    let k ← F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d
    return { desc := d, key := k }
  handle q s := oprfHybridSampledHandle F κ C q s }

/-- Composed fair-coin real-world Hashed-DH OPRF protocol `oprfHybridSampled^oprfROSampled`. -/
@[expose] noncomputable def oprfRealSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    Protocol 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) :=
  compose (oprfHybridSampled F gen) (oprfROSampled F outBits).toProtocol

/-- Honest-run sequence of `oprfHybridSampledHandle` under `C = ∅`, mirroring `oprfHonestRun`. -/
@[expose] noncomputable def oprfHonestRunSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (x : List Bool) (s : OPRFProtoState F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (Option (OPRFOutput F.Desc) × OPRFProtoState F) := do
  let (_, s₁) ← oprfHybridSampledHandle F κ ∅ (.inl (0, .allow)) s
  let (_, s₂) ← oprfHybridSampledHandle F κ ∅ (.inl (1, .eval x)) s₁
  let (rB, s₃) ← oprfHybridSampledHandle F κ ∅ (.inr .readBlinded) s₂
  match (rB : OPRFNetR F.Desc) with
  | OPRFNetR.msg (some a) =>
    let (_, s₄) ← oprfHybridSampledHandle F κ ∅ (.inr (.deliverToServer a)) s₃
    let (rR, s₅) ← oprfHybridSampledHandle F κ ∅ (.inr .readResponse) s₄
    match (rR : OPRFNetR F.Desc) with
    | OPRFNetR.msg (some b) =>
      let (_, s₆) ← oprfHybridSampledHandle F κ ∅ (.inr (.deliverToClient b)) s₅
      oprfHybridSampledHandle F κ ∅ (.inl (1, .poll)) s₆
    | _ => pure (none, s₅)
  | _ => pure (none, s₃)

/-- Exact honest-run correctness of `oprfHybridSampledHandle` under `C = ∅`: because every draw of
`sampleUnitElemSampled` is a genuine unit of `ZMod (F.order s.desc)`, unblinding cancels blinding
with probability `1` against any deterministic oracle `(H₁, H₂)` with `H₁ s.desc x ≠ 0` from any
idle honest state with nonzero server key `(s.key : ZMod (F.order s.desc)) ≠ 0`. -/
theorem oprfHonestRunSampled_eval (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (x : List Bool) (s : OPRFProtoState F)
    (hkey : (s.key : ZMod (F.order s.desc)) ≠ 0) (hH1 : H₁ s.desc x ≠ 0)
    (hp : s.clientPending = none) (hr : s.serverResp = none) (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂) (oprfHonestRunSampled F κ x s) ()).map
        (fun ((out, _), _) => out) =
      PMF.pure (some (.value
        (H₂ x (F.smul (s.desc, s.key, F.encode s.desc (H₁ s.desc x)))))) := by
  let s₁ : OPRFProtoState F := { s with allowed := s.allowed + 1 }
  have hallow : oprfHybridSampledHandle F κ ∅ (.inl (0, .allow)) s = pure (none, s₁) := by
    simp [oprfHybridSampledHandle, oprfHybridHandle, s₁]
  have heval : ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂)
      (oprfHybridSampledHandle F κ ∅ (.inl (1, .eval x)) s₁) () =
      (sampleUnitElemSampled F κ s.desc).eval.bind fun p =>
        PMF.pure ((none, { s₁ with
          clientPending := some {
            input := x, blind := p.1
            blindedMsg := blindWord F s.desc p.1 (F.encode s.desc (H₁ s.desc x)) }
          clientReady := none }), ()) := by
    simp only [oprfHybridSampledHandle, s₁, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      Finset.notMem_empty, hp, callRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      fixedOPRFRO, PMF.pure_bind, extractGroupElem, ProbOracleComp.runWith_sample, PMF.bind_map,
      ProbOracleComp.runWith_pure]
    rfl
  unfold oprfHonestRunSampled
  rw [hallow]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind, heval,
    PMF.bind_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨sc, w⟩ hmem => ?_).trans (PMF.bind_const _ _)
  obtain ⟨r, rfl, -⟩ := mem_support_sampleUnitElemSampled F κ s.desc hmem
  have ha := isElem_blindWord F s.desc (.ofUnit r) (F.isElem_encode s.desc (H₁ s.desc x))
  simp [oprfHybridSampledHandle, oprfHybridHandle, allowDeliverToServer, allowDeliverToClient, s₁,
    mod_order_ne_zero_of_ne_zero F s.desc hkey, hr, Nat.lt_succ_of_le hu, ha,
    blindWord_ne_encode_zero F s.desc r hH1,
    show F.isElem (s.desc, F.smul (s.desc, s.key,
      blindWord F s.desc (.ofUnit r) (F.encode s.desc (H₁ s.desc x)))) = true from
      isElem_blindWord F s.desc ⟨s.key, 0⟩ ha,
    smul_blindWord_ne_encode_zero F s.desc hkey r hH1, callRO, fixedOPRFRO,
    unblindWord_smul_blindWord F s.desc s.key r (H₁ s.desc x), extractDigest,
    -blindWord_ofUnit_encode, -unblindWord_ofUnit_encode]

/-! ### Protocol closeness bridge: `oprfRealSampled` vs `oprfReal` -/

open Classical in
private noncomputable abbrev realFnSampled (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  froRealFnHandler (oprfHybridSampledHandle F κ C) (oprfROSampleDyadic F outBits) κ C

open Classical in
private theorem subClose_stepRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : OPRFROQuery F) (ro : OPRFROQuery F → Option OPRFROValue) :
    SubClose κ (froStepFn (oprfROSampleDyadic F outBits) κ roQ ro)
      (stepROFn F outBits κ roQ ro) 1 := by
  dsimp only [froStepFn, stepROFn]
  cases hlu : ro roQ with
  | some v =>
    rw [RandomOracle.answer_of_some _ ro roQ v hlu, RandomOracle.answer_of_some _ ro roQ v hlu]
    exact SubClose.refl _
  | none =>
    rw [RandomOracle.answer_of_none _ ro roQ hlu, RandomOracle.answer_of_none _ ro roQ hlu]
    cases roQ with
    | hashGroup d x =>
      refine SubClose.map ?_ (fun v => (v, Function.update ro (.hashGroup d x) (some v)))
      have hu := subClose_sampleUnitElem_of F κ d _ (closeTo_sampleUnitElemSampled F κ d)
        (fun _ _ h => mem_support_sampleUnitElemSampled F κ d h)
      simpa only [oprfROSampleDyadic, oprfROSample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_map, Function.comp_def, Prod.map, id_eq] using
        hu.bind_left (fun p => PMF.pure (OPRFROValue.groupElem p.2))
    | hashOut _ _ => exact SubClose.refl _

open Classical in
private theorem subClose_partyRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (roQ : OPRFROQuery F)
    (ro : OPRFROQuery F → Option OPRFROValue) :
    SubClose κ (froPartyFn (oprfROSampleDyadic F outBits) κ C (i, roQ) ro)
      (fnPartyRO F outBits κ C (i, roQ) ro) 1 := by
  dsimp only [froPartyFn, fnPartyRO]
  split_ifs
  · exact SubClose.refl _
  · exact (subClose_stepRO F outBits κ roQ ro).map _

private theorem subClose_runWith_pure {Q S α : Type} {spec : Q → Type} {κ k : ℕ}
    (o₁ o₂ : (q : Q) → StateT S PMF (spec q)) (a : α) (s : S) :
    SubClose κ (ProbOracleComp.runWith o₁ (pure a) s) (ProbOracleComp.runWith o₂ (pure a) s) k := by
  simpa only [ProbOracleComp.runWith_pure] using SubClose.refl (PMF.pure (a, s))

open Classical in
private theorem subClose_hybrid_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : OPRFInput)
    (p : OPRFProtoState F) (ro : OPRFROQuery F → Option OPRFROValue) :
    SubClose κ
      (ProbOracleComp.runWith (froPartyFn (oprfROSampleDyadic F outBits) κ C)
        (oprfHybridSampledHandle F κ C (.inl (i, x)) p) ro)
      (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (oprfHybridHandle F C (.inl (i, x)) p) ro) 2 := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · cases x with
    | serverEval _ =>
      simp only [oprfHybridSampledHandle, oprfHybridHandle, ↓reduceIte, hi, callRO]
      split_ifs
      · exact subClose_runWith_pure _ _ _ _
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure]
        exact (subClose_partyRO F outBits κ C 0 (.hashGroup p.desc _) ro).bind (k₂ := 1)
          fun ⟨_, ro₁⟩ _ => (subClose_partyRO F outBits κ C 0 (.hashOut _ _) ro₁).bind_left _
    | _ =>
      simp only [oprfHybridSampledHandle, oprfHybridHandle, ↓reduceIte, hi]
      exact subClose_runWith_pure _ _ _ _
  · cases x with
    | eval inp =>
      simp only [oprfHybridSampledHandle, oprfHybridHandle, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte, hi, callRO]
      cases p.clientPending with
      | some _ => exact subClose_runWith_pure _ _ _ _
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map,
          Function.comp_def]
        refine (subClose_partyRO F outBits κ C 1 (.hashGroup p.desc inp) ro).bind (k₂ := 1)
          fun ⟨hOpt, ro₁⟩ _ => ?_
        have hu₀ := subClose_sampleUnitElem_of F κ p.desc _
          (closeTo_sampleUnitElemSampled F κ p.desc)
          (fun _ _ h => mem_support_sampleUnitElemSampled F κ p.desc h)
        have hu := hu₀.bind_left fun sw =>
          PMF.pure (((none : Option (OPRFOutput F.Desc)), { p with
            clientPending := some {
              input := inp, blind := sw.1
              blindedMsg := blindWord F p.desc sw.1 (extractGroupElem hOpt) }
            clientReady := none }), ro₁)
        simp only [sampleUnitElem, pmf_norm, Prod.map] at hu
        exact hu
    | _ =>
      simp only [oprfHybridSampledHandle, oprfHybridHandle, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte, hi]
      exact subClose_runWith_pure _ _ _ _

open Classical in
private theorem subClose_realFnStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)) :
    SubClose κ (realFnSampled F outBits κ C q st) (realFnHandler F outBits κ C q st) 2 := by
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, x⟩ | (_ | (netQ | (⟨i, roQ⟩ | roQ)))
  · dsimp only [realFnSampled, froRealFnHandler, realFnHandler]
    split_ifs with hi
    · exact SubClose.refl _
    · exact (subClose_hybrid_inl F outBits κ C hi x p ro).map (Equiv.prodAssoc _ _ _)
  · exact SubClose.refl _
  · dsimp only [realFnSampled, froRealFnHandler, realFnHandler, oprfHybridSampledHandle]
    refine SubClose.map ?_ _
    cases netQ with
    | deliverToServer a =>
      dsimp only [oprfHybridHandle]
      split_ifs <;> exact subClose_runWith_pure _ _ _ _
    | deliverToClient b =>
      dsimp only [oprfHybridHandle]
      cases p.clientPending with
      | none => exact subClose_runWith_pure _ _ _ _
      | some _ =>
        cases allowDeliverToClient F C p.desc p.serverResp b <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · exact subClose_runWith_pure _ _ _ _
        · simp only [callRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure]
          exact ((subClose_partyRO F outBits κ C 1 (.hashOut _ _) ro).bind_left _).mono
            (Nat.le_succ 1)
    | _ => exact subClose_runWith_pure _ _ _ _
  · dsimp only [realFnSampled, froRealFnHandler, realFnHandler]
    split_ifs
    · exact ((subClose_stepRO F outBits κ roQ ro).map _).mono (Nat.le_succ 1)
    · exact SubClose.refl _
  · exact ((subClose_stepRO F outBits κ roQ ro).map _).mono (Nat.le_succ 1)

private def ROValFits (F : DecodablePrimeOrderGroupFamily) (m : ℕ) :
    OPRFROQuery F → OPRFROValue → Prop
  | .hashGroup d' _, .groupElem w => F.isElem (d', w) = true ∧ w.length ≤ F.elemLenBound d'
  | .hashOut _ _, .digest y => (encNat y).length ≤ m
  | _, _ => False

private structure RealFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (st : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)) : Prop where
  desc : st.1.desc = d
  resp : ∀ w, st.1.serverResp = some w → w.length ≤ F.elemLenBound d
  pend : ∀ sess, st.1.clientPending = some sess → sess.blindedMsg.length ≤ F.elemLenBound d
  ready : ∀ y, st.1.clientReady = some y → (encNat y).length ≤ outBits κ
  ro : ∀ q v, st.2 q = some v → ROValFits F (outBits κ) q v

open Classical in
private theorem stepROFn_fits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ} {κ : ℕ}
    {ro : OPRFROQuery F → Option OPRFROValue}
    (hro : ∀ q v, ro q = some v → ROValFits F (outBits κ) q v)
    (roQ : OPRFROQuery F) {x : OPRFROValue × (OPRFROQuery F → Option OPRFROValue)}
    (hx : x ∈ (stepROFn F outBits κ roQ ro).support) :
    ROValFits F (outBits κ) roQ x.1 ∧ ∀ q v, x.2 q = some v → ROValFits F (outBits κ) q v := by
  dsimp only [stepROFn] at hx
  cases hlu : ro roQ with
  | some v₀ =>
    rw [RandomOracle.answer_of_some _ ro roQ v₀ hlu, PMF.mem_support_pure_iff] at hx
    exact hx ▸ ⟨hro roQ v₀ hlu, hro⟩
  | none =>
    rw [RandomOracle.answer_of_none _ ro roQ hlu, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨v₀, hv₀, rfl⟩
    have hv : ROValFits F (outBits κ) roQ v₀ := by
      cases roQ with
      | hashGroup d' _ =>
        supp_cases hv₀ [oprfROSample, sampleUnitElem, bind_assoc, pure_bind] with ⟨_, -, rfl⟩
        exact ⟨F.isElem_encode d' _, F.length_encode_le_elemLenBound d' _⟩
      | hashOut _ _ =>
        supp_cases hv₀ [oprfROSample] with ⟨_, hy, rfl⟩
        exact mem_support_dyadicSample_length outBits κ hy
    refine ⟨hv, fun q v hq => ?_⟩
    dsimp only at hq
    rcases eq_or_ne q roQ with rfl | hne
    · exact Option.some.inj (by simpa only [Function.update_self] using hq) ▸ hv
    · exact hro q v (by rwa [Function.update_of_ne hne] at hq)

private theorem eq_of_mem_map_runWith_pure {Q S α β : Type} {spec : Q → Type}
    {o : (q : Q) → StateT S PMF (spec q)} {a : α} {s : S} {g : α × S → β} {y : β}
    (h : y ∈ ((ProbOracleComp.runWith o (pure a) s).map g).support) : y = g (a, s) := by
  simpa only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] using h

open Classical in
private theorem realFn_inl_fits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc} {i : Fin 2} (hi : i ∉ C) (inp : OPRFInput)
    {p : OPRFProtoState F} {ro : OPRFROQuery F → Option OPRFROValue}
    (hs : RealFits F outBits κ d (p, ro))
    {x : Option (OPRFOutput F.Desc) × (OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue))}
    (hx : x ∈ ((ProbOracleComp.runWith (fnPartyRO F outBits κ C)
      (oprfHybridHandle F C (.inl (i, inp)) p) ro).map (Equiv.prodAssoc _ _ _)).support) :
    OPRFReplyFits F d (outBits κ) (.inl (i, inp)) x.1 ∧ RealFits F outBits κ d x.2 := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [oprfHybridHandle, ↓reduceIte, hi] at hx
    cases inp with
    | params => exact eq_of_mem_map_runWith_pure hx ▸ ⟨hs.desc, hs⟩
    | allow =>
      exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, ⟨hs.desc, hs.resp, hs.pend, hs.ready, hs.ro⟩⟩
    | eval _ | poll => exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩
    | serverEval _ =>
      split_ifs at hx
      · exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩
      · supp_cases hx [callRO, fnPartyRO, hi, runWith_norm, pmf_norm] with
          ⟨⟨_, _⟩, h1, ⟨v₂, _⟩, h2, rfl⟩
        obtain ⟨hv₂, hro₂⟩ := stepROFn_fits (stepROFn_fits hs.ro _ h1).2 _ h2
        cases v₂ <;> first | exact hv₂.elim |
          exact ⟨hv₂, ⟨hs.desc, hs.resp, hs.pend, hs.ready, hro₂⟩⟩
  · simp only [oprfHybridHandle, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hi] at hx
    cases inp with
    | params => exact eq_of_mem_map_runWith_pure hx ▸ ⟨hs.desc, hs⟩
    | serverEval _ | allow => exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩
    | poll => exact eq_of_mem_map_runWith_pure hx ▸ ⟨match hr : p.clientReady with
        | none => trivial | some y => hs.ready y hr, hs⟩
    | eval _ =>
      cases hp : p.clientPending <;> simp only [hp] at hx
      · supp_cases hx [callRO, fnPartyRO, hi, runWith_norm, pmf_norm] with
          ⟨⟨v₁, _⟩, h1, r, -, rfl⟩
        obtain ⟨hv₁, hro₁⟩ := stepROFn_fits hs.ro _ h1
        rcases v₁ with _ | _
        · have hbl := (length_smul_le_elemLenBound_of_isElem F (a := (UnitScalar.ofUnit r).fwd)
            hv₁.1).trans_eq (congrArg F.elemLenBound hs.desc)
          exact ⟨trivial, ⟨hs.desc, hs.resp, fun _ h => Option.some.inj h ▸ hbl, nofun, hro₁⟩⟩
        · exact hv₁.elim
      · exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩

open Classical in
private theorem realFnHandler_replyFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue))
    (hs : RealFits F outBits κ d st)
    (x : OPRFExecSpec F q × (OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)))
    (hx : x ∈ (realFnHandler F outBits κ C q st).support) :
    OPRFReplyFits F d (outBits κ) q x.1 ∧ RealFits F outBits κ d x.2 := by
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, inp⟩ | (⟨_, inp⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · dsimp only [realFnHandler] at hx
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hx
    · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨by cases inp <;> trivial, hs⟩
    · exact realFn_inl_fits hi inp hs hx
  · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨by cases inp <;> trivial, hs⟩
  · dsimp only [realFnHandler, oprfHybridHandle] at hx
    cases netQ with
    | readParams => exact eq_of_mem_map_runWith_pure hx ▸ ⟨hs.desc, hs⟩
    | readBlinded => exact eq_of_mem_map_runWith_pure hx ▸ ⟨match hp : p.clientPending with
        | none => trivial | some s => hs.pend s hp, hs⟩
    | readResponse => exact eq_of_mem_map_runWith_pure hx ▸ ⟨match hr : p.serverResp with
        | none => trivial | some w => hs.resp w hr, hs⟩
    | deliverToServer a =>
      by_cases hcond : (p.key % F.order p.desc != 0 &&
          allowDeliverToServer F C p.desc p.used p.allowed p.serverResp
            (p.clientPending.map (·.blindedMsg)) a) = true
      · simp only [hcond, ↓reduceIte] at hx
        have hall := ((Bool.and_eq_true _ _).mp hcond).2
        have hlen := (length_smul_le_elemLenBound_of_isElem F (a := p.key)
          (allowDeliverToServer_parts hall).2.2.2.1).trans_eq (congrArg F.elemLenBound hs.desc)
        exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, ⟨hs.desc,
          fun _ h => Option.some.inj h ▸ hlen, hs.pend, hs.ready, hs.ro⟩⟩
      · simp only [hcond] at hx
        exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩
    | deliverToClient b =>
      cases hp : p.clientPending <;> simp only [hp] at hx
      · exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩
      · cases hall : allowDeliverToClient F C p.desc p.serverResp b <;>
          simp only [hall, Bool.false_eq_true, ↓reduceIte] at hx
        · exact eq_of_mem_map_runWith_pure hx ▸ ⟨trivial, hs⟩
        · have h1 : (1 : Fin 2) ∉ C := (allowDeliverToClient_parts hall).1
          supp_cases hx [callRO, fnPartyRO, h1, runWith_norm, pmf_norm] with ⟨⟨v, _⟩, hv, rfl⟩
          obtain ⟨hvf, hro₁⟩ := stepROFn_fits hs.ro _ hv
          rcases v with _ | _
          · exact hvf.elim
          · exact ⟨trivial, ⟨hs.desc, fun w hw => hs.resp w (by
              dsimp only at hw
              split_ifs at hw
              exact hw), nofun, fun _ h => Option.some.inj h ▸ hvf, hro₁⟩⟩
  · dsimp only [realFnHandler] at hx
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hx
    · obtain ⟨⟨v, _⟩, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      obtain ⟨hvf, hro₁⟩ := stepROFn_fits hs.ro roQ hv
      exact ⟨by cases roQ <;> cases v <;> first | exact hvf.2 | exact hvf,
        ⟨hs.desc, hs.resp, hs.pend, hs.ready, hro₁⟩⟩
    · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨by cases roQ <;> trivial, hs⟩
  · obtain ⟨⟨v, _⟩, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    obtain ⟨hvf, hro₁⟩ := stepROFn_fits hs.ro roQ hv
    exact ⟨by cases roQ <;> cases v <;> first | exact hvf.2 | exact hvf,
      ⟨hs.desc, hs.resp, hs.pend, hs.ready, hro₁⟩⟩

open Classical in
private theorem closeTo_oprfRealSampled_of_run (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hrun : ∀ d ∈ (gen κ).eval.support, ∀ k : ℕ,
      CloseTo
        (ProbOracleComp.runWith (realFnSampled F outBits κ C) (absorbAdversary C A Z κ z)
          ({ desc := d, key := k }, fun _ => none))
        (ProbOracleComp.runWith (realFnHandler F outBits κ C) (absorbAdversary C A Z κ z)
          ({ desc := d, key := k }, fun _ => none))
        (((2 * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0)) :
    CloseTo (exec (oprfRealSampled F gen outBits) A C Z κ z).eval
      (exec (oprfReal F gen outBits) A C Z κ z).eval
      ((2 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  have hcorrupt : ∀ i x (s : OPRFProtoState F),
      i ∈ C → ((oprfHybridSampled F gen κ C).handle (.inl (i, x))).run s = pure (none, s) := by
    intro i x s hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> cases x <;>
      simp [oprfHybridSampled, oprfHybridSampledHandle, oprfHybridHandle, StateT.run, hi]
  rw [oprfRealSampled, eval_exec_compose_fro_eq_fn (oprfHybridSampled F gen)
    (oprfROSampleDyadic F outBits) A C Z κ z hcorrupt, eval_exec_oprfReal_eq_realFn]
  dsimp only [oprfHybridSampled, StateT.run]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine CloseTo.bind_right (gen κ).eval fun d hd => ?_
  have hR : ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
        (ProbOracleComp.runWith (realFnHandler F outBits κ C) (absorbAdversary C A Z κ z)
          ({ desc := d, key := (k : ZMod (F.order d)).val }, fun _ => none)).map Prod.fst) =
      ((ProbComp.uniform (ZMod (F.order d))ˣ).eval.map
          (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val)).bind fun k =>
        (ProbOracleComp.runWith (realFnHandler F outBits κ C) (absorbAdversary C A Z κ z)
          ({ desc := d, key := k }, fun _ => none)).map Prod.fst := by
    rw [ProbComp.eval_uniform, PMF.bind_map]
    rfl
  rw [hR]
  refine ((subClose_sampleNonzeroExp F κ d).close.bind fun k _ => (hrun d hd k).map Prod.fst).mono
    (le_of_eq ?_)
  rw [← ENNReal.coe_add, ← add_div]
  push_cast
  ring_nf

/-- **Protocol sampling bridge (query-bounded):** for every `q`-query-bounded absorbed execution
`absorbAdversary C A Z κ z`, `oprfRealSampled` and `oprfReal` are within statistical distance
`(2 * q + 1) / 2 ^ κ` (`1` key draw at initialization plus at most `2` nonzero-exponent draws per
query). -/
theorem closeTo_eval_exec_oprfRealSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    CloseTo (exec (oprfRealSampled F gen outBits) A C Z κ z).eval
      (exec (oprfReal F gen outBits) A C Z κ z).eval
      ((2 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  classical
  exact closeTo_oprfRealSampled_of_run F gen outBits A C Z κ z q fun _ _ _ =>
    closeTo_runWith_of_subClose _ _ (fun _ => True)
      (fun x st _ => subClose_realFnStep F outBits κ C x st) (fun _ _ _ _ _ => trivial) hQ trivial

/-- **Protocol sampling bridge (reply-windowed / lowered):** when `absorbAdversary C A Z κ z`
satisfies `OPRFElemBoundedAt` and its `oprfReplyCap`-lowered program is `q`-query-bounded on every
supported descriptor `d ∈ (gen κ).eval.support`, `oprfRealSampled` and `oprfReal` are within
statistical distance `(2 * q + 1) / 2 ^ κ`. -/
theorem closeTo_eval_exec_oprfRealSampled_of_lowered (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (helem : ∀ d ∈ (gen κ).eval.support,
      OPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support,
      ((absorbAdversary C A Z κ z).lowerWith (oprfExecWire F descDecoder)
        (oprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    CloseTo (exec (oprfRealSampled F gen outBits) A C Z κ z).eval
      (exec (oprfReal F gen outBits) A C Z κ z).eval
      ((2 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  classical
  exact closeTo_oprfRealSampled_of_run F gen outBits A C Z κ z q fun d hd _ =>
    closeTo_runWith_of_lowered_subClose descDecoder outBits elemCap κ d _ _
      (RealFits F outBits κ d) (fun x st _ => subClose_realFnStep F outBits κ C x st)
      (realFnHandler_replyFits F outBits κ C d) (helem d hd) (hQ d hd)
      ⟨rfl, nofun, nofun, nofun, fun _ _ h => nomatch h⟩

-- Guard witness: `oprfHybridSampled.init` always samples a nonzero key in
-- `1 ≤ s.key < F.order s.desc`.
private example (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) {s : OPRFProtoState F}
    (hs : s ∈ ((oprfHybridSampled F gen κ C).init).eval.support) :
    1 ≤ s.key ∧ s.key < F.order s.desc := by
  change s ∈ (do
    let d ← gen κ
    let k ← F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d
    return ({ desc := d, key := k } : OPRFProtoState F)).eval.support at hs
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hs
  obtain ⟨d, -, k, hk, rfl⟩ := hs
  exact F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ d hk

end Cslib.Crypto.Protocols.UC.OPRF

end
