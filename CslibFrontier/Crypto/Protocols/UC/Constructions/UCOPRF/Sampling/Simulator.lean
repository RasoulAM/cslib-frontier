/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Internal
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-Coin Dyadic `2HashDH` UC OPRF Simulator and Sampling Bridge

Replaces every exact, non-dyadic `ProbComp.uniform` draw in `oprfSim`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Sim.lean`) with the
fair-coin approximate samplers `PrimeOrderGroupFamily.sampleNonzeroExp` and `sampleUnitElemSampled`,
reusing `simQueryStatus`, `simSampleH2`, `simHandleNet`, `OPRFSimCore`, and `OPRFSimState` verbatim.
Part of `#8377`, `#11047`, and `#10521`.

Initialization performs no draws, and each activation of `oprfSimSampled` against `foprf` makes at
most `2` external queries (`oprfSimSampledHandle_isQueryBounded`) and at most `3` approximate draws
(`simInitCoreSampled`, `simSyncBlindedSampled`, and `simHandleROSampled`), yielding `CloseTo`
distance at most `(3 * q) / 2 ^ κ` between `compSim (oprfSimSampled F outBits) A` and
`compSim (oprfSim F outBits) A` against `foprf` over any `q`-query-bounded or
`oprfReplyCap`-lowered `q`-query-bounded (`OPRFElemBoundedAt`) absorbed execution.

## Design for strict-PPT certification (not proved here)

Two small changes prepare `oprfSimSampled` for a follow-up `Adversary.IsPPT` certificate without
changing its behavior against `foprf`:

1. `oprfSimSampledHandle` takes `κ` directly as a parameter instead of reading `s.secParam`, so
   unreachable states with oversized `s.secParam` cannot inflate `dyadicSample` or exponent
   sampling.
2. `simWithCoreSampled` checks `F.encDesc c₀.desc == F.encDesc st.param` after `simQueryStatus`,
   returning `(fallback, s)` unchanged on a mismatch. Against `foprf`, `param` never changes so
   this guard is always `true`; against an arbitrary lowered oracle, it bounds `c₀.desc` by the
   truncated `status` reply length (`PPTParam.replyBound`).

## Model boundary

This module proves only the fair-coin simulator definitions, per-activation external query bound,
and `CloseTo` closeness to `oprfSim` in this library's two-party, single-session,
static-corruption, pull-based, local programmable-RO UC model (not ITM UC [Canetti2020]).
`Adversary.IsPPT` for `oprfSimSampled` and packaged `Computational.Witness` /
`Computational.EmulatesOn` are **not** proved here. All declarations are original formalizations
for this library.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.simInitCoreSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.simSyncBlindedSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.simEnsureH1Sampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.simHandleROSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.simWithCoreSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSimSampledHandle`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfSimSampled`: fair-coin unified dummy-adversary simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprfSimSampledHandle_isQueryBounded`: per-activation external
  query bound `2` for `oprfSimSampledHandle` (private coin draws uncharged).
* `Cslib.Crypto.Protocols.UC.OPRF.closeTo_eval_exec_oprfSimSampled`,
  `Cslib.Crypto.Protocols.UC.OPRF.closeTo_eval_exec_oprfSimSampled_of_lowered`:
  `(3 * q) / 2 ^ κ` closeness between `oprfSimSampled` and `oprfSim` against `foprf`.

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
open scoped NNReal

/-! ### Fair-coin dyadic unified simulator `oprfSimSampled` -/

/-- Initialize `OPRFSimCore` from `st.param` using fair-coin `sampleNonzeroExp κ st.param`. -/
@[expose] noncomputable def simInitCoreSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (st : OPRFStatus F.Desc) (s : OPRFSimState F) : SimProg F (OPRFSimCore F) :=
  match s.core with
  | some c => pure c
  | none => do
    let k ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ st.param)
    return { desc := st.param, key := k }

/-- Synchronize `simBlinded` with `st.pending` for an honest client (`1 ∉ C`) using
`sampleUnitElemSampled`. -/
@[expose] noncomputable def simSyncBlindedSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (st : OPRFStatus F.Desc) (c : OPRFSimCore F) :
    SimProg F (OPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else if st.pending then
    match c.simBlinded with
    | some _ => pure c
    | none => do
      let p ← ProbOracleComp.sample (sampleUnitElemSampled F κ c.desc)
      return { c with simBlinded := some p }
  else pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)` using
`sampleUnitElemSampled`. -/
@[expose] noncomputable def simEnsureH1Sampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (x : List Bool) (c : OPRFSimCore F) : SimProg F (UnitScalar × OPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let (sc, _) ← ProbOracleComp.sample (sampleUnitElemSampled F κ c.desc)
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Simulate one `oprfROSampled` query inside `oprfSimSampled`, replacing `simEnsureH1` and
`sampleUnitElem` with `simEnsureH1Sampled` and `sampleUnitElemSampled` and reusing
`simSampleH2`. -/
@[expose] noncomputable def simHandleROSampled (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : OPRFROQuery F) (c : OPRFSimCore F) :
    SimProg F (OPRFROValue × OPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← simEnsureH1Sampled F κ x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else
      let key := OPRFROQuery.hashGroup d x
      match c.h1Other.lookup key with
      | some w => pure (.groupElem w, c)
      | none => do
        let (_, w) ← ProbOracleComp.sample (sampleUnitElemSampled F κ d)
        return (.groupElem w, { c with h1Other := (key, w) :: c.h1Other })
  | .hashOut x u =>
    match c.h2Cache.lookup (x, u) with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (c.desc, u) then do
          let (sc, c₁) ← simEnsureH1Sampled F κ x c
          match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
              (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
          | .inr (.evalResult (some y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => simSampleH2 F outBits κ x u c₁
        else simSampleH2 F outBits κ x u c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← simEnsureH1Sampled F κ x c
        let h := blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))
        if u == F.smul (c.desc, c.key, h) then
          match ← queryNet (NetQ := OPRFIdealNetQ) (NetR := OPRFIdealNetR F)
              (.inl (1, .eval x)) with
          | .inl (some (.value y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => simSampleH2 F outBits κ x u c₁
        else simSampleH2 F outBits κ x u c₁
      else simSampleH2 F outBits κ x u c

/-- Query `foprf.status`, initialize `OPRFSimCore` via `simInitCoreSampled`, verify
`F.encDesc c₀.desc == F.encDesc st.param` (always `true` against `foprf`, and guarding additive
state growth against unreachable stored descriptors), synchronize `simBlinded`, and run
`k st c₁`. -/
@[expose] noncomputable def simWithCoreSampled {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (C : Finset (Fin 2)) (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (s : OPRFSimState F) : SimProg F (α × OPRFSimState F) := do
  let some st ← simQueryStatus F | return (fallback, s)
  let c₀ ← simInitCoreSampled F κ st s
  if F.encDesc c₀.desc == F.encDesc st.param then
    let c₁ ← simSyncBlindedSampled F κ C st c₀
    let (r, c₂) ← k st c₁
    return (r, { s with core := some c₂ })
  else
    return (fallback, s)

/-- Explicit transition handler of `oprfSimSampled`, taking `κ` directly as a parameter rather than
reading `s.secParam` and reusing `simHandleNet`. -/
@[expose] noncomputable def oprfSimSampledHandle (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : OPRFSimState F) :
    SimProg F (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) × OPRFSimState F) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl netQ) =>
    simWithCoreSampled F κ C (.inr (.inl .ack)) (fun st c => do
      let (r, c') ← simHandleNet F C st netQ c
      return (.inr (.inl r), c')) s
  | .inr (.inr (.inl (i, roQ))) =>
    if i ∈ C then
      simWithCoreSampled F κ C (.inr (.inr (.inl none))) (fun _ c => do
        let (v, c') ← simHandleROSampled F outBits κ C roQ c
        return (.inr (.inr (.inl (some v))), c')) s
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr roQ)) =>
    simWithCoreSampled F κ C (.inr (.inr (.inr (.digest 0)))) (fun _ c => do
      let (v, c') ← simHandleROSampled F outBits κ C roQ c
      return (.inr (.inr (.inr v)), c')) s

/-- Fair-coin unified dummy-adversary simulator `oprfSimSampled F outBits` for `oprfRealSampled`
against `foprf` across all static corruption sets `C : Finset (Fin 2)`. -/
@[expose] noncomputable def oprfSimSampled (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) :
    ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) OPRFBackQ (OPRFBackR F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) := fun κ C => {
  State := OPRFSimState F
  init := pure { secParam := κ }
  handle q s := oprfSimSampledHandle F outBits κ C q s }

/-! ### Per-activation external query bound -/

private theorem qb_bind_pure {Q α β : Type} {spec : Q → Type} {p : ProbOracleComp spec α} {n : ℕ}
    (h : p.IsQueryBounded n) (f : α → β) : (p >>= fun a => pure (f a)).IsQueryBounded n :=
  (h.bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero n).le

private theorem qb_sample_pure {Q α β : Type} {spec : Q → Type} (p : ProbComp α) (f : α → β) :
    (ProbOracleComp.sample (spec := spec) p >>= fun a => pure (f a)).IsQueryBounded 0 :=
  qb_bind_pure (ProbOracleComp.isCostBounded_sample (fun _ => 1) p) f

private theorem simHandleROSampled_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (roQ : OPRFROQuery F) (c : OPRFSimCore F) :
    (simHandleROSampled F outBits κ C roQ c).IsQueryBounded 1 := by
  have hh1 : ∀ x, (simEnsureH1Sampled F κ x c).IsQueryBounded 0 := fun x => by
    unfold simEnsureH1Sampled
    cases c.h1Trapdoor.lookup x <;> first | exact .pure _ 0 | exact qb_sample_pure _ _
  have hh2 : ∀ x u c', (simSampleH2 F outBits κ x u c').IsQueryBounded 0 :=
    fun _ _ _ => qb_sample_pure _ _
  cases roQ with
  | hashGroup d x =>
    dsimp only [simHandleROSampled]
    split_ifs
    · exact (qb_bind_pure (hh1 x) _).mono (Nat.zero_le 1)
    · cases c.h1Other.lookup (.hashGroup d x) <;>
        first | exact .pure _ 1 | exact (qb_sample_pure _ _).mono (Nat.zero_le 1)
  | hashOut x u =>
    dsimp only [simHandleROSampled]
    cases c.h2Cache.lookup (x, u) with
    | some _ => exact .pure _ 1
    | none =>
      dsimp only
      split_ifs
      · exact ((hh1 x).bind (m := 1) fun (_, c₁) =>
          ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
            rcases r with _ | (_ | (_ | _)) <;>
              first | exact .pure _ 0 | exact hh2 x u c₁).mono (by omega)).mono (by omega)
      · exact (hh2 x u c).mono (Nat.zero_le 1)
      · refine ((hh1 x).bind (m := 1) fun (_, c₁) => ?_).mono (by omega)
        dsimp only
        split_ifs
        · exact ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
            rcases r with (_ | (_ | _)) | _ <;>
              first | exact .pure _ 0 | exact hh2 x u c₁).mono (by omega)
        · exact (hh2 x u c₁).mono (Nat.zero_le 1)
      · exact (hh2 x u c).mono (Nat.zero_le 1)

/-- Every activation of `oprfSimSampledHandle` makes at most `2` external queries to `foprf`
(`simQueryStatus` plus at most one `deliver`, `offlineEval`, or corrupted-client `eval` query);
private coin samples are uncharged. -/
theorem oprfSimSampledHandle_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) (s : OPRFSimState F) :
    (oprfSimSampledHandle F outBits κ C q s).IsQueryBounded 2 := by
  have hwc : ∀ {α : Type} (fb : α)
      (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F)),
      (∀ st c, (k st c).IsQueryBounded 1) →
      (simWithCoreSampled F κ C fb k s).IsQueryBounded 2 := by
    intro α fb k hk
    have hst : (simQueryStatus F).IsQueryBounded 1 :=
      ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
        rcases r with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)
    refine (hst.bind (m := 1) fun opt => ?_).mono (by omega)
    cases opt with
    | none => exact .pure _ 1
    | some st =>
      have hi : (simInitCoreSampled F κ st s).IsQueryBounded 0 := by
        unfold simInitCoreSampled
        cases s.core <;> first | exact .pure _ 0 | exact qb_sample_pure _ _
      refine (hi.bind (m := 1) fun c₀ => ?_).mono (by omega)
      dsimp only
      split_ifs
      · have hsy : (simSyncBlindedSampled F κ C st c₀).IsQueryBounded 0 := by
          unfold simSyncBlindedSampled
          split_ifs <;> try exact .pure _ 0
          cases c₀.simBlinded <;> first | exact .pure _ 0 | exact qb_sample_pure _ _
        exact (hsy.bind fun c₁ => qb_bind_pure (hk st c₁) _).mono (by omega)
      · exact .pure _ 1
  rcases q with _ | (netQ | (⟨_, roQ⟩ | roQ))
  · exact .pure _ 2
  · refine hwc _ _ fun st c => qb_bind_pure ?_ _
    cases netQ <;> dsimp only [simHandleNet] <;> try exact .pure _ 1
    · split_ifs <;> exact .pure _ 1
    · cases c.simBlinded with
      | none => exact .pure _ 1
      | some _ =>
        dsimp only
        split_ifs <;>
          first | exact .pure _ 1 | exact qb_bind_pure (ProbOracleComp.IsQueryBounded.query _) _
  · dsimp only [oprfSimSampledHandle]
    split_ifs
    · exact hwc _ _ fun _ c =>
        qb_bind_pure (simHandleROSampled_isQueryBounded F outBits κ C roQ c) _
    · exact .pure _ 2
  · exact hwc _ _ fun _ c =>
      qb_bind_pure (simHandleROSampled_isQueryBounded F outBits κ C roQ c) _

/-! ### Simulator closeness bridge: `oprfSimSampled` vs `oprfSim` -/

private theorem subClose_unitElem (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    SubClose κ (sampleUnitElemSampled F κ d).eval
      ((sampleUnitElem F d).eval.map (Prod.map UnitScalar.ofUnit id)) 1 :=
  subClose_sampleUnitElem_of F κ d _ (closeTo_sampleUnitElemSampled F κ d)
    (fun _ _ h => mem_support_sampleUnitElemSampled F κ d h)

private noncomputable abbrev foprfNetStep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : OPRFIdealNetQ) → StateT (OPRFState F.Desc) PMF (OPRFIdealNetR F) :=
  fun q f => Machine.closeEval
    (((corruptRouter C ((foprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

private noncomputable def simStepOf (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (h : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → OPRFSimState F →
      SimProg F (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) × OPRFSimState F)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFSimState F × OPRFState F.Desc) PMF (OPRFExecSpec F q)
  | .inl (i, x), (sim, f) =>
    if i ∈ C then PMF.pure (none, (sim, f))
    else (foprfOnInput outBits i x f).eval.map fun p => (p.1, (sim, p.2))
  | .inr nq, (sim, f) =>
    (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C) (h nq sim) f).map
      (Equiv.prodAssoc _ _ _)

private structure SimCoreFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (c : OPRFSimCore F) : Prop where
  desc : c.desc = d
  blinded : ∀ p, c.simBlinded = some p → p.2.length ≤ F.elemLenBound d
  resp : ∀ w, c.simResp = some w → w.length ≤ F.elemLenBound d
  h1Other : ∀ d' x w, (OPRFROQuery.hashGroup d' x, w) ∈ c.h1Other → w.length ≤ F.elemLenBound d'
  h2 : ∀ e ∈ c.h2Cache, (encNat e.2).length ≤ outBits κ

private structure SimFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (st : OPRFSimState F × OPRFState F.Desc) : Prop where
  secParam : st.1.secParam = κ
  fstate : FoprfStateFits outBits κ d st.2
  cc : st.2.clientCorrupt = decide ((1 : Fin 2) ∈ C)
  core : ∀ c, st.1.core = some c → SimCoreFits F outBits κ d c

private theorem foprfNetStep_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    (q : OPRFIdealNetQ) {f f' : OPRFState F.Desc} {r : OPRFIdealNetR F}
    (hf : FoprfStateFits outBits κ d f)
    (hm : (r, f') ∈ (foprfNetStep F gen outBits κ C q f).support) :
    FoprfStateFits outBits κ d f' ∧ f'.clientCorrupt = f.clientCorrupt ∧
      (∀ y, r = .inl (some (.value y)) ∨ r = .inr (.evalResult (some y)) →
        (encNat y).length ≤ outBits κ) := by
  let P := (foprf gen outBits).toProtocol κ C
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have heq : foprfNetStep F gen outBits κ C (.inl (i, x)) f =
          (foprfOnInput outBits i x f).eval.map fun p => (Sum.inl p.1, p.2) :=
        (closeEval_corruptRouter_inr_inl_mem C P hi x f).trans
          (congrArg (PMF.map _) (Machine.closeEval_sample _))
      rw [heq, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨o, f₁⟩, ho, hmk⟩ := hm
      cases hmk
      obtain ⟨hf₁, -, hcc, hof⟩ := foprfOnInput_stateFits i x hf ho
      refine ⟨hf₁, hcc, fun y hy => ?_⟩
      rcases hy with h | h <;> cases h
      cases x <;> first | exact hof | exact hof.2.2 | exact hof.elim
    · have heq : foprfNetStep F gen outBits κ C (.inl (i, x)) f = PMF.pure (.inl none, f) :=
        closeEval_corruptRouter_inr_inl_notMem C P hi x f
      rw [heq, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨hf, rfl, fun _ h => by rcases h with h | h <;> cases h⟩
  · have heq : foprfNetStep F gen outBits κ C (.inr bq) f =
        (foprfOnBackdoor outBits bq f).eval.map fun p => (Sum.inr p.1, p.2) :=
      (closeEval_corruptRouter_inr_inr C P bq f).trans
        (congrArg (PMF.map _) (Machine.closeEval_sample _))
    rw [heq, PMF.mem_support_map_iff] at hm
    obtain ⟨⟨o, f₁⟩, ho, hmk⟩ := hm
    cases hmk
    obtain ⟨hf₁, -, hcc, hof⟩ := foprfOnBackdoor_stateFits bq hf ho
    refine ⟨hf₁, hcc, fun y hy => ?_⟩
    rcases hy with h | h <;> cases h
    exact hof

private theorem runWith_simWithCore_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (fb : α) (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) :
    ProbOracleComp.runWith (foprfNetStep F gen outBits κ C) (simWithCore F C fb k sim) f =
      ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
        (do
          let c₀ ← simInitCore F f.toStatus sim
          let c₁ ← simSyncBlinded F C f.toStatus c₀
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f := by
  have hq := runWith_simQueryStatus_foprf F gen outBits κ C f
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [simWithCore_of_mem_client F h1, ProbOracleComp.runWith_bind, hq]
    simp only [simSyncBlinded, h1, ↓reduceIte, pure_bind, PMF.pure_bind]
  · rw [simWithCore_of_not_mem_client F h1, ProbOracleComp.runWith_bind, hq, PMF.pure_bind]
    simp only [simSyncBlinded, h1, ↓reduceIte]
    refine congrArg (fun g => ProbOracleComp.runWith _ (simInitCore F f.toStatus sim >>= g) f)
      (funext fun c₀ => ?_)
    by_cases hp : f.toStatus.pending = true <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
    cases c₀.simBlinded <;> rfl

private theorem eq_of_mem_runWith_pure {Q S α : Type} {spec : Q → Type}
    {o : (q : Q) → StateT S PMF (spec q)} {a : α} {s : S} {x : α × S}
    (h : x ∈ (ProbOracleComp.runWith o (pure a) s).support) : x = (a, s) := by
  simpa only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] using h

private theorem exists_of_mem_runWith_sample_pure {Q S α β : Type} {spec : Q → Type}
    {o : (q : Q) → StateT S PMF (spec q)} {p : ProbComp α} {g : α → β} {s : S} {x : β × S}
    (h : x ∈ (ProbOracleComp.runWith o
      (ProbOracleComp.sample p >>= fun a => pure (g a)) s).support) :
    ∃ a ∈ p.eval.support, x = (g a, s) := by
  simpa only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] using h

private theorem len_of_mem_sampleUnitElem {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {p : (ZMod (F.order d))ˣ × List Bool} (h : p ∈ (sampleUnitElem F d).eval.support) :
    p.2.length ≤ F.elemLenBound d := by
  supp_cases h [sampleUnitElem] with ⟨u, -, rfl⟩
  exact F.length_encode_le_elemLenBound d (u • F.generator d)

private theorem simInitCore_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    {sim : OPRFSimState F} {f f₀ : OPRFState F.Desc} {c₀ : OPRFSimCore F}
    (hs : SimFits F outBits κ C d (sim, f))
    (h : (c₀, f₀) ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simInitCore F f.toStatus sim) f).support) :
    SimCoreFits F outBits κ d c₀ ∧ f₀ = f := by
  dsimp only [simInitCore] at h
  cases hsc : sim.core <;> simp only [hsc] at h
  · obtain ⟨_, -, hmk⟩ := exists_of_mem_runWith_sample_pure h
    rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
    exact ⟨⟨hs.fstate.param, nofun, nofun, (fun _ _ _ hm => nomatch hm),
      (fun _ hm => nomatch hm)⟩, rfl⟩
  · rcases Prod.mk.inj (eq_of_mem_runWith_pure h) with ⟨rfl, rfl⟩
    exact ⟨hs.core _ hsc, rfl⟩

private theorem simSyncBlinded_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    {f f₁ : OPRFState F.Desc} {c₀ c₁ : OPRFSimCore F}
    (hc₀ : SimCoreFits F outBits κ d c₀)
    (h : (c₁, f₁) ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c₀) f).support) :
    SimCoreFits F outBits κ d c₁ ∧ f₁ = f := by
  dsimp only [simSyncBlinded] at h
  split_ifs at h
  · exact ⟨(Prod.mk.inj (eq_of_mem_runWith_pure h)).1 ▸ hc₀,
      (Prod.mk.inj (eq_of_mem_runWith_pure h)).2⟩
  · cases hsb : c₀.simBlinded <;> simp only [hsb] at h
    · obtain ⟨p, hp, hmk⟩ := exists_of_mem_runWith_sample_pure h
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      have hwl := (len_of_mem_sampleUnitElem hp).trans_eq (congrArg F.elemLenBound hc₀.desc)
      exact ⟨⟨hc₀.desc, fun _ hq => Option.some.inj hq ▸ hwl, hc₀.resp, hc₀.h1Other, hc₀.h2⟩, rfl⟩
    · exact ⟨(Prod.mk.inj (eq_of_mem_runWith_pure h)).1 ▸ hc₀,
        (Prod.mk.inj (eq_of_mem_runWith_pure h)).2⟩
  · rcases Prod.mk.inj (eq_of_mem_runWith_pure h) with ⟨rfl, rfl⟩
    exact ⟨⟨hc₀.desc, nofun, hc₀.resp, hc₀.h1Other, hc₀.h2⟩, rfl⟩

private theorem subClose_simHandleRO (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roQ : OPRFROQuery F) (c : OPRFSimCore F) (f : OPRFState F.Desc) :
    SubClose κ
      (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
        (simHandleROSampled F outBits κ C roQ c) f)
      (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
        (simHandleRO F outBits κ C roQ c) f) 1 := by
  let o := foprfNetStep F gen outBits κ C
  have hh1 : ∀ x, SubClose κ (ProbOracleComp.runWith o (simEnsureH1Sampled F κ x c) f)
      (ProbOracleComp.runWith o (simEnsureH1 F x c) f) 1 := fun x => by
    dsimp only [simEnsureH1Sampled, simEnsureH1]
    cases c.h1Trapdoor.lookup x with
    | some _ => exact SubClose.refl _
    | none =>
      exact (subClose_unitElem F κ c.desc).runWith_sample_bind o f
        (fun p => pure (p.1, { c with h1Trapdoor := (x, p.1) :: c.h1Trapdoor }))
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup]
    dsimp only [simHandleROSampled]
    split_ifs
    · simp only [ProbOracleComp.runWith_bind]
      exact (hh1 x).bind_left _
    · cases c.h1Other.lookup (.hashGroup d' x) with
      | some _ => exact SubClose.refl _
      | none =>
        exact (subClose_unitElem F κ d').runWith_sample_bind o f fun p =>
          pure (OPRFROValue.groupElem p.2,
            { c with h1Other := (.hashGroup d' x, p.2) :: c.h1Other })
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some y =>
      rw [simHandleRO_hashOut_of_some F outBits κ C hlk]
      simp only [simHandleROSampled, hlk]
      exact SubClose.refl _
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · cases hu : F.isElem (c.desc, u)
        · rw [simHandleRO_hashOut_corruptServer_notElem F outBits κ h01 hlk hu]
          simp only [simHandleROSampled, hlk, ite_eq_left h01, hu, Bool.false_eq_true, ↓reduceIte,
            simSampleH2]
          exact SubClose.refl _
        · rw [simHandleRO_hashOut_corruptServer F outBits κ h01 hlk hu]
          simp only [simHandleROSampled, hlk, ite_eq_left h01, hu, ↓reduceIte, simSampleH2,
            ProbOracleComp.runWith_bind]
          exact (hh1 x).bind_left _
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · rw [simHandleRO_hashOut_corruptClient F outBits κ h10 hlk]
          simp only [simHandleROSampled, hlk, ite_eq_right h01, ite_eq_left h10, simSampleH2,
            ProbOracleComp.runWith_bind]
          exact (hh1 x).bind_left _
        · rw [simHandleRO_hashOut_fresh F outBits κ h01 h10 hlk]
          simp only [simHandleROSampled, hlk, ite_eq_right h01, ite_eq_right h10, simSampleH2]
          exact SubClose.refl _

private theorem subClose_simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {d : F.Desc}
    (fb : α) (k₁ k₂ : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hs : SimFits F outBits κ C d (sim, f))
    (hk : ∀ c, SubClose κ
      (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C) (k₁ f.toStatus c) f)
      (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C) (k₂ f.toStatus c) f) 1) :
    SubClose κ
      (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
        (simWithCoreSampled F κ C fb k₁ sim) f)
      (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
        (simWithCore F C fb k₂ sim) f) 3 := by
  let o := foprfNetStep F gen outBits κ C
  rw [simWithCoreSampled, ProbOracleComp.runWith_bind,
    runWith_simQueryStatus_foprf F gen outBits κ C f, PMF.pure_bind,
    runWith_simWithCore_eq F gen outBits κ C fb k₂ sim f]
  simp only [ProbOracleComp.runWith_bind]
  have hinit : SubClose κ (ProbOracleComp.runWith o (simInitCoreSampled F κ f.toStatus sim) f)
      (ProbOracleComp.runWith o (simInitCore F f.toStatus sim) f) 1 := by
    dsimp only [simInitCoreSampled, simInitCore]
    cases sim.core with
    | some _ => exact SubClose.refl _
    | none =>
      exact (subClose_sampleNonzeroExp F κ f.toStatus.param).runWith_sample_bind o f
        (fun k => pure ({ desc := f.toStatus.param, key := k } : OPRFSimCore F))
  refine hinit.bind (k₂ := 2) fun ⟨c₀, f₀⟩ hc₀ => ?_
  obtain ⟨hc₀', hf₀⟩ := simInitCore_fits hs hc₀
  subst f₀
  have hd₀ : c₀.desc = f.toStatus.param := hc₀'.desc.trans hs.fstate.param.symm
  simp only [hd₀, beq_self_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind]
  have hsync : SubClose κ (ProbOracleComp.runWith o (simSyncBlindedSampled F κ C f.toStatus c₀) f)
      (ProbOracleComp.runWith o (simSyncBlinded F C f.toStatus c₀) f) 1 := by
    dsimp only [simSyncBlindedSampled, simSyncBlinded]
    split_ifs
    · exact SubClose.refl _
    · cases c₀.simBlinded with
      | some _ => exact SubClose.refl _
      | none =>
        exact (subClose_unitElem F κ c₀.desc).runWith_sample_bind o f
          (fun p => pure { c₀ with simBlinded := some p })
    · exact SubClose.refl _
  refine hsync.bind (k₂ := 1) fun ⟨c₁, f₁⟩ hc₁ => ?_
  obtain ⟨-, hf₁⟩ := simSyncBlinded_fits hc₀' hc₁
  subst f₁
  exact (hk c₁).bind_left _

private theorem subClose_idealStep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {d : F.Desc}
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFSimState F × OPRFState F.Desc) (hs : SimFits F outBits κ C d st) :
    SubClose κ (simStepOf F gen outBits κ C (oprfSimSampledHandle F outBits κ C) q st)
      (simStepOf F gen outBits κ C (oprfSimHandle F outBits C) q st) 3 := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨_, _⟩ | nq
  · exact SubClose.refl _
  · have hκ : sim.secParam = κ := hs.secParam
    refine SubClose.map ?_ (Equiv.prodAssoc _ _ _)
    rcases nq with _ | (_ | (⟨_, roQ⟩ | roQ)) <;> dsimp only [oprfSimSampledHandle, oprfSimHandle]
    · exact SubClose.refl _
    · exact subClose_simWithCore F gen outBits κ C _ _ _ sim f hs fun _ => SubClose.refl _
    · split_ifs
      · refine subClose_simWithCore F gen outBits κ C _ _ _ sim f hs fun c => ?_
        simp only [hκ, ProbOracleComp.runWith_bind]
        exact (subClose_simHandleRO F gen outBits κ C roQ c f).bind_left _
      · exact SubClose.refl _
    · refine subClose_simWithCore F gen outBits κ C _ _ _ sim f hs fun c => ?_
      simp only [hκ, ProbOracleComp.runWith_bind]
      exact (subClose_simHandleRO F gen outBits κ C roQ c f).bind_left _

private abbrev SimPost {β : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (cc : Bool) (P : β → Prop) (y : (β × OPRFSimCore F) × OPRFState F.Desc) : Prop :=
  P y.1.1 ∧ SimCoreFits F outBits κ d y.1.2 ∧ FoprfStateFits outBits κ d y.2 ∧
    y.2.clientCorrupt = cc

private theorem SimCoreFits.consH2 {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ} {κ : ℕ}
    {d : F.Desc} {c : OPRFSimCore F} (hc : SimCoreFits F outBits κ d c)
    (x u : List Bool) {n : ℕ} (hn : (encNat n).length ≤ outBits κ) :
    SimCoreFits F outBits κ d { c with h2Cache := ((x, u), n) :: c.h2Cache } :=
  ⟨hc.desc, hc.blinded, hc.resp, hc.h1Other, fun e he =>
    (List.mem_cons.mp he).elim (fun h => h ▸ hn) (hc.h2 e)⟩

private theorem simEnsureH1_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    {x : List Bool} {c c₁ : OPRFSimCore F} {sc : UnitScalar} {f f₁ : OPRFState F.Desc}
    (hc : SimCoreFits F outBits κ d c)
    (h : ((sc, c₁), f₁) ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simEnsureH1 F x c) f).support) :
    SimCoreFits F outBits κ d c₁ ∧ f₁ = f := by
  dsimp only [simEnsureH1] at h
  cases hlk : c.h1Trapdoor.lookup x <;> simp only [hlk] at h
  · obtain ⟨_, -, hmk⟩ := exists_of_mem_runWith_sample_pure h
    exact ⟨(Prod.mk.inj (Prod.mk.inj hmk).1).2 ▸
      ⟨hc.desc, hc.blinded, hc.resp, hc.h1Other, hc.h2⟩, (Prod.mk.inj hmk).2⟩
  · have hmk := eq_of_mem_runWith_pure h
    exact ⟨(Prod.mk.inj (Prod.mk.inj hmk).1).2 ▸ hc, (Prod.mk.inj hmk).2⟩

private theorem simSampleH2_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    {cc : Bool} {x u : List Bool} {c : OPRFSimCore F} {f : OPRFState F.Desc}
    {y : (OPRFROValue × OPRFSimCore F) × OPRFState F.Desc}
    (hc : SimCoreFits F outBits κ d c) (hf : FoprfStateFits outBits κ d f)
    (hcc : f.clientCorrupt = cc)
    (h : y ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simSampleH2 F outBits κ x u c) f).support) :
    SimPost F outBits κ d cc (fun v => OPRFReplyFits F d (outBits κ)
      (.inr (.inr (.inr (.inr (.hashOut x u))))) (.inr (.inr (.inr v)))) y := by
  obtain ⟨n, hn, rfl⟩ := exists_of_mem_runWith_sample_pure h
  have hnl := mem_support_dyadicSample_length outBits κ hn
  exact ⟨hnl, hc.consH2 x u hnl, hf, hcc⟩

private theorem simQueryH2_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    {x u : List Bool} {c : OPRFSimCore F} {f : OPRFState F.Desc}
    {y : (OPRFROValue × OPRFSimCore F) × OPRFState F.Desc}
    (nq : OPRFIdealNetQ) (k : OPRFIdealNetR F → SimProg F (OPRFROValue × OPRFSimCore F))
    (hc : SimCoreFits F outBits κ d c) (hf : FoprfStateFits outBits κ d f)
    (hk : ∀ r, k r = simSampleH2 F outBits κ x u c ∨
      ∃ n, (r = .inl (some (.value n)) ∨ r = .inr (.evalResult (some n))) ∧
        k r = pure (.digest n, { c with h2Cache := ((x, u), n) :: c.h2Cache }))
    (h : y ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (queryNet nq >>= k) f).support) :
    SimPost F outBits κ d f.clientCorrupt (fun v => OPRFReplyFits F d (outBits κ)
      (.inr (.inr (.inr (.inr (.hashOut x u))))) (.inr (.inr (.inr v)))) y := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨r, _⟩, hr, htail⟩ := h
  obtain ⟨hf₂, hcc, hry⟩ := foprfNetStep_fits nq hf hr
  rcases hk r with hkr | ⟨n, hnr, hkr⟩
  · exact simSampleH2_fits hc hf₂ hcc (hkr ▸ htail)
  · exact eq_of_mem_runWith_pure (hkr ▸ htail) ▸ ⟨hry n hnr, hc.consH2 x u (hry n hnr), hf₂, hcc⟩

private theorem simHandleRO_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    (roQ : OPRFROQuery F) {c : OPRFSimCore F} {f : OPRFState F.Desc}
    {y : (OPRFROValue × OPRFSimCore F) × OPRFState F.Desc}
    (hc : SimCoreFits F outBits κ d c) (hf : FoprfStateFits outBits κ d f)
    (hm : y ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).support) :
    SimPost F outBits κ d f.clientCorrupt
      (fun v => OPRFReplyFits F d (outBits κ) (.inr (.inr (.inr (.inr roQ))))
        (.inr (.inr (.inr v)))) y := by
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup] at hm
    split_ifs at hm with hdd
    · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨⟨sc, _⟩, f₁⟩, h1, hret⟩ := hm
      obtain ⟨hc₁, hf₁⟩ := simEnsureH1_fits hc h1
      subst f₁
      exact eq_of_mem_runWith_pure hret ▸ ⟨(F.encDesc.injective (beq_iff_eq.mp hdd)) ▸
        F.length_smul_encode_le_elemLenBound c.desc sc.fwd (F.generator c.desc), hc₁, hf, rfl⟩
    · cases hlk : c.h1Other.lookup (.hashGroup d' x) <;> simp only [hlk] at hm
      · obtain ⟨p, hp, rfl⟩ := exists_of_mem_runWith_sample_pure hm
        have hwl := len_of_mem_sampleUnitElem hp
        refine ⟨hwl, ⟨hc.desc, hc.blinded, hc.resp, fun d'' x'' w'' hmem => ?_, hc.h2⟩, hf, rfl⟩
        rcases List.mem_cons.mp hmem with heq | hmem
        · cases heq
          exact hwl
        · exact hc.h1Other d'' x'' w'' hmem
      · exact eq_of_mem_runWith_pure hm ▸
          ⟨hc.h1Other d' x _ (mem_of_lookup_eq_some hlk), hc, hf, rfl⟩
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some n =>
      exact eq_of_mem_runWith_pure (simHandleRO_hashOut_of_some F outBits κ C hlk ▸ hm) ▸
        ⟨hc.h2 ((x, u), n) (mem_of_lookup_eq_some hlk), hc, hf, rfl⟩
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · cases hu : F.isElem (c.desc, u)
        · rw [simHandleRO_hashOut_corruptServer_notElem F outBits κ h01 hlk hu] at hm
          exact simSampleH2_fits hc hf rfl hm
        · rw [simHandleRO_hashOut_corruptServer F outBits κ h01 hlk hu,
            ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
          obtain ⟨⟨⟨_, _⟩, f₁⟩, h1, hrest⟩ := hm
          obtain ⟨hc₁, hf₁⟩ := simEnsureH1_fits hc h1
          subst f₁
          exact simQueryH2_fits _ _ hc₁ hf (fun r => by
            rcases r with _ | (_ | (_ | n)) <;>
              first | exact Or.inl rfl | exact Or.inr ⟨n, Or.inr rfl, rfl⟩) hrest
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · rw [simHandleRO_hashOut_corruptClient F outBits κ h10 hlk,
            ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
          obtain ⟨⟨⟨_, _⟩, f₁⟩, h1, hrest⟩ := hm
          obtain ⟨hc₁, hf₁⟩ := simEnsureH1_fits hc h1
          subst f₁
          dsimp only at hrest
          split_ifs at hrest
          · exact simQueryH2_fits _ _ hc₁ hf (fun r => by
              rcases r with (_ | (_ | n)) | _ <;>
                first | exact Or.inl rfl | exact Or.inr ⟨n, Or.inl rfl, rfl⟩) hrest
          · exact simSampleH2_fits hc₁ hf rfl hrest
        · rw [simHandleRO_hashOut_fresh F outBits κ h01 h10 hlk] at hm
          exact simSampleH2_fits hc hf rfl hm

private theorem simHandleNet_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    (netQ : OPRFNetQ) {c : OPRFSimCore F} {f : OPRFState F.Desc}
    {z : (OPRFNetR F.Desc × OPRFSimCore F) × OPRFState F.Desc}
    (hc : SimCoreFits F outBits κ d c) (hf : FoprfStateFits outBits κ d f)
    (hn : z ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).support) :
    SimPost F outBits κ d f.clientCorrupt
      (fun r => OPRFReplyFits F d (outBits κ) (.inr (.inr (.inl netQ))) (.inr (.inl r))) z := by
  cases netQ with
  | readParams => exact eq_of_mem_runWith_pure hn ▸ ⟨hc.desc, hc, hf, rfl⟩
  | readBlinded => exact eq_of_mem_runWith_pure hn ▸ ⟨match hb : c.simBlinded with
      | none => trivial | some p => hc.blinded p hb, hc, hf, rfl⟩
  | readResponse => exact eq_of_mem_runWith_pure hn ▸ ⟨match hr : c.simResp with
      | none => trivial | some w => hc.resp w hr, hc, hf, rfl⟩
  | deliverToServer a =>
    dsimp only [simHandleNet] at hn
    cases hall : allowDeliverToServer F C c.desc c.serverUsed f.toStatus.allowed c.simResp
        (c.simBlinded.map Prod.snd) a <;>
      simp only [hall, Bool.false_eq_true, ↓reduceIte] at hn
    · exact eq_of_mem_runWith_pure hn ▸ ⟨trivial, hc, hf, rfl⟩
    · have hlen := (length_smul_le_elemLenBound_of_isElem F (a := c.key)
        (allowDeliverToServer_parts hall).2.2.2.1).trans_eq (congrArg F.elemLenBound hc.desc)
      exact eq_of_mem_runWith_pure hn ▸ ⟨trivial, ⟨hc.desc, hc.blinded,
        fun _ h => Option.some.inj h ▸ hlen, hc.h1Other, hc.h2⟩, hf, rfl⟩
  | deliverToClient b =>
    dsimp only [simHandleNet] at hn
    cases hb : c.simBlinded <;> simp only [hb] at hn
    · exact eq_of_mem_runWith_pure hn ▸ ⟨trivial, hc, hf, rfl⟩
    · cases hall : allowDeliverToClient F C c.desc c.simResp b <;>
        simp only [hall, Bool.false_eq_true, ↓reduceIte] at hn
      · exact eq_of_mem_runWith_pure hn ▸ ⟨trivial, hc, hf, rfl⟩
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          PMF.mem_support_bind_iff] at hn
        obtain ⟨⟨_, _⟩, hq, hret⟩ := hn
        obtain ⟨hf₂, hcc, -⟩ := foprfNetStep_fits _ hf hq
        exact eq_of_mem_runWith_pure hret ▸ ⟨trivial, ⟨hc.desc, nofun, fun w hw => hc.resp w (by
          dsimp only at hw
          split_ifs at hw
          exact hw), hc.h1Other, hc.h2⟩, hf₂, hcc⟩

private theorem simWithCore_fits {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}
    {α β : Type} {P : α → Prop} {sim : OPRFSimState F} {f : OPRFState F.Desc}
    {y : (α × OPRFSimState F) × OPRFState F.Desc}
    (hs : SimFits F outBits κ C d (sim, f)) (fb : α) (g : β → α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (β × OPRFSimCore F))
    (h : y ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C)
      (simWithCore F C fb (fun st c => k st c >>= fun p => pure (g p.1, p.2)) sim) f).support)
    (hk : ∀ c₁ z, SimCoreFits F outBits κ d c₁ →
      z ∈ (ProbOracleComp.runWith (foprfNetStep F gen outBits κ C) (k f.toStatus c₁) f).support →
      SimPost F outBits κ d f.clientCorrupt (fun r => P (g r)) z) :
    P y.1.1 ∧ SimFits F outBits κ C d (y.1.2, y.2) := by
  rw [runWith_simWithCore_eq] at h
  supp_cases h [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
    ⟨⟨c₀, f₀⟩, hc₀, ⟨c₁, f₁⟩, hc₁, _, ⟨z, hk₂, rfl⟩, rfl⟩
  obtain ⟨hc₀', hf₀⟩ := simInitCore_fits hs hc₀
  subst f₀
  obtain ⟨hc₁', hf₁⟩ := simSyncBlinded_fits hc₀' hc₁
  subst f₁
  obtain ⟨hrep, hc₂', hf', hcc⟩ := hk c₁ z hc₁' hk₂
  exact ⟨hrep, ⟨hs.secParam, hf', hcc.trans hs.cc, fun _ hc => Option.some.inj hc ▸ hc₂'⟩⟩

private theorem idealStep_replyFits (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFSimState F × OPRFState F.Desc) (hs : SimFits F outBits κ C d st)
    (x : OPRFExecSpec F q × (OPRFSimState F × OPRFState F.Desc))
    (hx : x ∈ (simStepOf F gen outBits κ C (oprfSimHandle F outBits C) q st).support) :
    OPRFReplyFits F d (outBits κ) q x.1 ∧ SimFits F outBits κ C d x.2 := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, inp⟩ | nq
  · dsimp only [simStepOf] at hx
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hx
    · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨by cases inp <;> trivial, hs⟩
    · obtain ⟨⟨o, _⟩, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      obtain ⟨hf', -, hcc, hof⟩ := foprfOnInput_stateFits i inp hs.fstate ho
      refine ⟨?_, ⟨hs.secParam, hf', hcc.trans hs.cc, hs.core⟩⟩
      cases inp <;> rcases o with _ | (_ | _) <;> try exact hof
      exact hi (hof.1 ▸ of_decide_eq_true (hs.cc.symm.trans hof.2.1))
  · obtain ⟨y, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hκ : sim.secParam = κ := hs.secParam
    rcases nq with ⟨_, inp⟩ | (netQ | (⟨i, roQ⟩ | roQ)) <;> dsimp only [oprfSimHandle] at hm
    · exact eq_of_mem_runWith_pure hm ▸ ⟨by cases inp <;> trivial, hs⟩
    · exact simWithCore_fits hs _ (fun r => .inr (.inl r))
        (fun st c => simHandleNet F C st netQ c) hm fun _ _ hc₁ hn =>
          simHandleNet_fits netQ hc₁ hs.fstate hn
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm
      · refine simWithCore_fits hs _ (fun v => .inr (.inr (.inl (some v))))
          (fun _ c => simHandleRO F outBits sim.secParam C roQ c) hm fun _ ⟨⟨v, _⟩, _⟩ hc₁ hro => ?_
        obtain ⟨hv, hrest⟩ := simHandleRO_fits roQ hc₁ hs.fstate (hκ ▸ hro)
        exact ⟨by cases roQ <;> cases v <;> exact hv, hrest⟩
      · exact eq_of_mem_runWith_pure hm ▸ ⟨by cases roQ <;> trivial, hs⟩
    · exact simWithCore_fits hs _ (fun v => .inr (.inr (.inr v)))
        (fun _ c => simHandleRO F outBits sim.secParam C roQ c) hm fun _ _ hc₁ hro =>
          simHandleRO_fits roQ hc₁ hs.fstate (hκ ▸ hro)

private theorem closeTo_oprfSimSampled_of_run (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hrun : ∀ d ∈ (gen κ).eval.support,
      let s₀ : OPRFSimState F × OPRFState F.Desc :=
        ({ secParam := κ },
          { secParam := κ
            param := d
            serverCorrupt := decide ((0 : Fin 2) ∈ C)
            clientCorrupt := decide ((1 : Fin 2) ∈ C) })
      CloseTo
        (ProbOracleComp.runWith
          (simStepOf F gen outBits κ C (oprfSimSampledHandle F outBits κ C))
          (absorbAdversary C A Z κ z) s₀)
        (ProbOracleComp.runWith
          (simStepOf F gen outBits κ C (oprfSimHandle F outBits C))
          (absorbAdversary C A Z κ z) s₀)
        (((3 * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0)) :
    CloseTo
      (exec (foprf gen outBits).toProtocol (compSim (oprfSimSampled F outBits) A) C Z κ z).eval
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z κ z).eval
      ((3 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  let mkS (h : ℕ → Finset (Fin 2) → RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → OPRFSimState F →
      SimProg F (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) × OPRFSimState F)) :
      ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) OPRFBackQ (OPRFBackR F.Desc)
        (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) := fun k C' =>
    { State := OPRFSimState F, init := pure { secParam := k }, handle := fun q s => h k C' q s }
  have heval : ∀ h,
      (exec (foprf gen outBits).toProtocol (compSim (mkS h) A) C Z κ z).eval =
        (gen κ).eval.bind fun d =>
          (ProbOracleComp.runWith (simStepOf F gen outBits κ C (h κ C))
            (absorbAdversary C A Z κ z)
            ({ secParam := κ },
              { secParam := κ
                param := d
                serverCorrupt := decide ((0 : Fin 2) ∈ C)
                clientCorrupt := decide ((1 : Fin 2) ∈ C) })).map Prod.fst := by
    intro h
    rw [exec_compSim, exec, Machine.eval_run_eq_bind_closeEval]
    have hstep : (fun q (st : OPRFSimState F × OPRFState F.Desc) =>
          Machine.closeEval
            (((execMachine (foprf gen outBits).toProtocol (mkS h) κ C).handle q).run st)) =
        simStepOf F gen outBits κ C (h κ C) := by
      funext q ⟨sim, f⟩
      rcases q with ⟨i, inp⟩ | nq
      · dsimp only [simStepOf]
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · exact (congrArg (fun m => Machine.closeEval (m.run (sim, f)))
            (execMachine_handle_inl_of_mem (foprf gen outBits).toProtocol (mkS h) κ C hi inp)).trans
            (Machine.closeEval_pure _)
        · exact (congrArg Machine.closeEval
            (execMachine_handle_inl_of_notMem (foprf gen outBits).toProtocol (mkS h) κ C hi inp
              (sim, f))).trans ((Machine.closeEval_map _ _).trans
              (congrArg (PMF.map _) (Machine.closeEval_sample _)))
      · exact (congrArg Machine.closeEval
          (execMachine_handle_inr (foprf gen outBits).toProtocol (mkS h) κ C nq (sim, f))).trans
          ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _)
            (closeEval_runFrom_liftNet (corruptRouter C ((foprf gen outBits).toProtocol κ C)) _ f)))
    simp only [Machine.closeEval_runFrom]
    refine (congrArg (fun o =>
      (execMachine (foprf gen outBits).toProtocol (mkS h) κ C).init.eval.bind fun st =>
        (ProbOracleComp.runWith o (absorbAdversary C A Z κ z) st).map Prod.fst) hstep).trans ?_
    simp only [execMachine, mkS, foprf, IdealFunctionality.toProtocol, corruptRouter,
      liftAdversary, Machine.liftRight, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind]
  change CloseTo
    (exec (foprf gen outBits).toProtocol
      (compSim (mkS fun k C' => oprfSimSampledHandle F outBits k C') A) C Z κ z).eval
    (exec (foprf gen outBits).toProtocol
      (compSim (mkS fun _ C' => oprfSimHandle F outBits C') A) C Z κ z).eval _
  rw [heval, heval]
  refine CloseTo.bind_right (gen κ).eval fun d hd => ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hrun d hd).map Prod.fst

/-- **Simulator sampling bridge (query-bounded):** for every `q`-query-bounded absorbed execution
`absorbAdversary C A Z κ z`, running `foprf` with `compSim (oprfSimSampled F outBits) A` is within
statistical distance `(3 * q) / 2 ^ κ` of running `foprf` with `compSim (oprfSim F outBits) A` (at
most `3` approximate draws per activation: `simInitCoreSampled`, `simSyncBlindedSampled`, and
`simHandleROSampled`). -/
theorem closeTo_eval_exec_oprfSimSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    CloseTo
      (exec (foprf gen outBits).toProtocol (compSim (oprfSimSampled F outBits) A) C Z κ z).eval
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z κ z).eval
      ((3 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) :=
  closeTo_oprfSimSampled_of_run F gen outBits A C Z κ z q fun d _ =>
    closeTo_runWith_of_subClose _ _ (SimFits F outBits κ C d)
      (fun x s hs => subClose_idealStep F gen outBits κ C x s hs)
      (fun x s hs y hy => (idealStep_replyFits F gen outBits κ C d x s hs y hy).2)
      hQ ⟨rfl, ⟨rfl, rfl, nofun, fun _ h => nomatch h⟩, rfl, nofun⟩

/-- **Simulator sampling bridge (reply-windowed / lowered):** when `absorbAdversary C A Z κ z`
satisfies `OPRFElemBoundedAt` and its `oprfReplyCap`-lowered program is `q`-query-bounded on every
supported descriptor `d ∈ (gen κ).eval.support`, `compSim (oprfSimSampled F outBits) A` and
`compSim (oprfSim F outBits) A` against `foprf` are within statistical distance
`(3 * q) / 2 ^ κ`. -/
theorem closeTo_eval_exec_oprfSimSampled_of_lowered (F : DecodablePrimeOrderGroupFamily)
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
    CloseTo
      (exec (foprf gen outBits).toProtocol (compSim (oprfSimSampled F outBits) A) C Z κ z).eval
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) C Z κ z).eval
      ((3 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) :=
  closeTo_oprfSimSampled_of_run F gen outBits A C Z κ z q fun d hd =>
    closeTo_runWith_of_lowered_subClose descDecoder outBits elemCap κ d _ _
      (SimFits F outBits κ C d) (fun x s hs => subClose_idealStep F gen outBits κ C x s hs)
      (idealStep_replyFits F gen outBits κ C d) (helem d hd) (hQ d hd)
      ⟨rfl, ⟨rfl, rfl, nofun, fun _ h => nomatch h⟩, rfl, nofun⟩

-- Guard witness: `simInitCoreSampled` always samples a nonzero key in
-- `1 ≤ c.key < F.order st.param`.
private example (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (st : OPRFStatus F.Desc)
    {S : Type} (o : (q : OPRFIdealNetQ) → StateT S PMF (OPRFIdealNetR F)) (s₀ : S)
    {c : OPRFSimCore F} {s₁ : S}
    (hc : (c, s₁) ∈
      (ProbOracleComp.runWith o (simInitCoreSampled F κ st { secParam := κ }) s₀).support) :
    1 ≤ c.key ∧ c.key < F.order st.param := by
  dsimp only [simInitCoreSampled] at hc
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def] at hc
  rw [PMF.mem_support_bind_iff] at hc
  obtain ⟨k, hk, hc⟩ := hc
  rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, -⟩
  exact F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp κ st.param hk

end Cslib.Crypto.Protocols.UC.OPRF

end
