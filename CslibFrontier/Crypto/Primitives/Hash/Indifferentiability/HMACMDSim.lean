/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMDBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad.Quadratic
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases

/-!
# HMAC-MD Indifferentiability: Two-Phase Coupling and Bad-Event Bound

This module defines the internal two-phase coupled execution (`Internal.hmacMDCoupledRun`) for
single-compression HMAC-style Merkle-Damgard indifferentiability, proves that its first marginal
recovers the ideal game `(indiffLazyUniformRO, simHMACMD)` (`Internal.hmacMDCoupledRun_map_fst`),
and establishes the quadratic bad-event bound `3 * Q^2 / (2 * |H|)`
(`Internal.hmacMDCoupledRun_bad_le`).

All coupling state, handlers, and `ENNReal` bounds live in `namespace Cslib.Crypto.Internal` and
are imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMD`.

## Main definitions

* `Cslib.Crypto.Internal.hmacMDWalk`: partial HMAC table walk (reusing `mdIndiffWalk`).
* `Cslib.Crypto.Internal.hmacMDTouched`, `Cslib.Crypto.Internal.hmacMDTouchedBool`: touched
  chaining values (base `iv`, recorded sources, outputs, and decoded input blocks).
* `Cslib.Crypto.Internal.hmacMDPhase1Handler`,
  `Cslib.Crypto.Internal.hmacMDPhase2All`, `Cslib.Crypto.Internal.hmacMDCoupledRun`: two-phase
  coupled execution (reusing `MDIndiffCoupledState`).

## Main results

* `Cslib.Crypto.Internal.hmacMDCoupledRun_map_fst`: coupled marginal matches the ideal game.
* `Cslib.Crypto.Internal.hmacMDCoupledRun_bad_le`: explicit `3 * Q^2 / (2 * |H|)` bad-event bound.
-/

public section

namespace Cslib.Crypto.Internal

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Partial table walks and touched chaining values -/

/-- Follow a complete HMAC-style evaluation along recorded table `T`. -/
@[expose] def hmacMDWalk {H B : Type} [DecidableEq H] [DecidableEq B]
    (T : List ((H × B) × H)) (iv : H) (ipad opad : B) (embed : H → B) (ms : List B) : Option H :=
  (T.lookup (iv, ipad)).bind fun ivIn =>
    (T.lookup (iv, opad)).bind fun ivOut =>
      (mdIndiffWalk T ivIn ms).bind fun h => T.lookup (ivOut, embed h)

/-- Chaining values already touched by `iv` or by any source, output, or `embedInv`-decoded block
in `T`. Including decoded blocks ensures a fresh `ivIn` cannot accidentally match a guessed outer
query `(ivOut, embed ivIn)`. -/
@[expose] def hmacMDTouched {H B : Type} (iv : H) (embedInv : B → Option H)
    (T : List ((H × B) × H)) (y : H) : Prop :=
  y = iv ∨ ∃ entry ∈ T,
    match entry with
    | ((src, blk), out) => src = y ∨ out = y ∨ embedInv blk = some y

/-- Decidable boolean test for `hmacMDTouched`. -/
@[expose] def hmacMDTouchedBool {H B : Type} [DecidableEq H] (iv : H) (embedInv : B → Option H)
    (T : List ((H × B) × H)) (y : H) : Bool :=
  decide (y = iv) || T.any fun entry =>
    match entry with
    | ((src, blk), out) => decide (src = y ∨ out = y ∨ embedInv blk = some y)

theorem hmacMDTouchedBool_eq_true_iff {H B : Type} [DecidableEq H] (iv : H)
    (embedInv : B → Option H) (T : List ((H × B) × H)) (y : H) :
    hmacMDTouchedBool iv embedInv T y = true ↔ hmacMDTouched iv embedInv T y := by
  simp [hmacMDTouchedBool, hmacMDTouched]

/-- Collision bound against `iv` and the three per-entry projections `(src, out, embedInv blk)`. -/
private theorem toOuterMeasure_uniformOfFintype_hmacMDTouched_le {H B β : Type}
    [Fintype H] [Nonempty H] (iv : H) (embedInv : B → Option H)
    (T : List ((H × B) × H)) (G : H → β × Bool)
    (hbad : ∀ v, (G v).2 = true → hmacMDTouched iv embedInv T v) :
    ((PMF.uniformOfFintype H).map G).toOuterMeasure {x | x.2 = true} ≤
      (3 * T.length + 1 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  let sSrc : Finset H := (T.map fun entry => match entry with | ((src, _), _) => src).toFinset
  let sOut : Finset H := (T.map fun entry => match entry with | (_, dst) => dst).toFinset
  let sBlk : Finset H := (T.filterMap fun entry =>
    match entry with | ((_, blk), _) => embedInv blk).toFinset
  have hsub : (Finset.univ.filter fun v : H => v ∈ G ⁻¹' {x | x.2 = true}) ⊆
      ({iv} ∪ sSrc) ∪ (sOut ∪ sBlk) := by
    intro v hv
    rcases hbad v (Finset.mem_filter.mp hv).2 with rfl | ⟨⟨⟨src, blk⟩, dst⟩, hp, h⟩
    · simp
    · rcases h with rfl | rfl | hinv
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun e => e.fst.fst) hp)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun e => e.snd) hp)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨((src, blk), dst), hp, hinv⟩)))
  have hs : sSrc.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have ho : sOut.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have hb : sBlk.card ≤ T.length := (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  exact_mod_cast (show (Finset.univ.filter fun v : H => v ∈ G ⁻¹' {x | x.2 = true}).card ≤
      3 * T.length + 1 by finset_card [hsub, hs, ho, hb])

/-! ### Coupled state, transition helpers, and two-phase execution -/

/-- Initial coupled state with empty table, cache, and inner tree. -/
@[expose] def hmacMDCoupledInit {H B : Type} : MDIndiffCoupledState (List B) H B :=
  ⟨[], [], [], fun _ => none, false⟩

/-- Coupled state update on a fresh `(iv, ipad)` call returning `y`. -/
@[expose] def hmacMDStepIpad {H B : Type} [DecidableEq H] (iv : H) (embedInv : B → Option H)
    (st : MDIndiffCoupledState (List B) H B) (p : H × B) (y : H) :
    MDIndiffCoupledState (List B) H B :=
  { st with
    table := (p, y) :: st.table
    tree := hmacMDInitTree st.tree y
    bad := st.bad || hmacMDTouchedBool iv embedInv st.table y }

/-- Coupled state update on a fresh `(iv, opad)` or non-leaf outer call returning `y`. -/
@[expose] def hmacMDStepNonLeaf {H B : Type} [DecidableEq H] (iv : H) (embedInv : B → Option H)
    (st : MDIndiffCoupledState (List B) H B) (p : H × B) (y : H) :
    MDIndiffCoupledState (List B) H B :=
  { st with
    table := (p, y) :: st.table
    bad := st.bad || hmacMDTouchedBool iv embedInv st.table y }

/-- Coupled state update on a fresh inner or unrelated call returning `y`. -/
@[expose] def hmacMDStepInner {H B : Type} [DecidableEq H] (iv : H) (embedInv : B → Option H)
    (st : MDIndiffCoupledState (List B) H B) (p : H × B) (y : H) :
    MDIndiffCoupledState (List B) H B :=
  { st with
    table := (p, y) :: st.table
    tree := mdIndiffUpdateTree st.tree p y
    bad := st.bad || hmacMDTouchedBool iv embedInv st.table y }

/-- Phase 1 coupled handler for single-compression HMAC-MD indifferentiability. -/
@[expose] noncomputable def hmacMDPhase1Handler {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) :
    (q : ℕ ⊕ (List B ⊕ (H × B))) →
      StateT (MDIndiffCoupledState (List B) H B) PMF
        (probOracleSpec (IndiffSpec (List B) H (H × B) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl ms) => fun st =>
      match st.cacheF.lookup ms with
      | some z => PMF.pure (z, { st with hQueries := ms :: st.hQueries })
      | none => (PMF.uniformOfFintype H).map fun z => (z, mdIndiffStepHMiss st ms z)
  | .inr (.inr p) => fun st =>
      match st.table.lookup p with
      | some y => PMF.pure (y, st)
      | none =>
        if p = (iv, ipad) then
          (PMF.uniformOfFintype H).map fun y => (y, hmacMDStepIpad iv embedInv st p y)
        else if p = (iv, opad) then
          (PMF.uniformOfFintype H).map fun y => (y, hmacMDStepNonLeaf iv embedInv st p y)
        else if st.table.lookup (iv, opad) = some p.1 then
          match embedInv p.2 with
          | some h =>
            match st.tree h with
            | some ms =>
              match st.cacheF.lookup ms with
              | some y => PMF.pure (y, { st with table := (p, y) :: st.table })
              | none => (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepLeafMiss st p ms y)
            | none => (PMF.uniformOfFintype H).map fun y =>
                (y, hmacMDStepNonLeaf iv embedInv st p y)
          | none => (PMF.uniformOfFintype H).map fun y =>
              (y, hmacMDStepNonLeaf iv embedInv st p y)
        else
          (PMF.uniformOfFintype H).map fun y => (y, hmacMDStepInner iv embedInv st p y)

/-- Phase 2 completion of an inner block list starting from chaining value `h`. -/
@[expose] noncomputable def hmacMDPhase2Blocks {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) :
    H → List B → StateT (MDIndiffCoupledState (List B) H B) PMF H
  | h, [] => pure h
  | h, b :: bs => do
    let h' ← hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (h, b)))
    hmacMDPhase2Blocks iv ipad opad embedInv h' bs

private theorem hmacMDPhase2Blocks_eq_foldlM {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) (h : H) (bs : List B) :
    hmacMDPhase2Blocks iv ipad opad embedInv h bs =
      bs.foldlM (fun acc b => hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (acc, b)))) h :=
  by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    simp only [hmacMDPhase2Blocks, List.foldlM_cons]
    exact congrArg (Bind.bind _) (funext ih)

/-- Phase 2 completion of one full HMAC evaluation for message `ms`. -/
@[expose] noncomputable def hmacMDPhase2One {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (ms : List B) : StateT (MDIndiffCoupledState (List B) H B) PMF H := do
  let ivIn ← hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (iv, ipad)))
  let ivOut ← hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (iv, opad)))
  let h ← hmacMDPhase2Blocks iv ipad opad embedInv ivIn ms
  hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (ivOut, embed h)))

/-- Phase 2 completion of all recorded `H`-queries `mss`. -/
@[expose] noncomputable def hmacMDPhase2All {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H) :
    List (List B) → StateT (MDIndiffCoupledState (List B) H B) PMF Unit
  | [] => pure ()
  | ms :: mss => do
    let _ ← hmacMDPhase2One iv ipad opad embed embedInv ms
    hmacMDPhase2All iv ipad opad embed embedInv mss

private theorem hmacMDPhase2All_eq_foldlM {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (mss : List (List B)) (st : MDIndiffCoupledState (List B) H B) :
    (hmacMDPhase2All iv ipad opad embed embedInv mss).run st =
      (mss.foldlM (fun _ ms =>
        (fun _ : H => ()) <$> hmacMDPhase2One iv ipad opad embed embedInv ms) ()).run st := by
  induction mss generalizing st with
  | nil => rfl
  | cons ms mss ih =>
    simp only [hmacMDPhase2All, List.foldlM_cons, StateT.run_bind, StateT.run_map, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun y => ih y.2)

/-- Two-phase coupled execution starting from state `st`. -/
@[expose] noncomputable def hmacMDCoupledFrom {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (D : IndiffDistinguisher (List B) H (H × B) H) (st : MDIndiffCoupledState (List B) H B) :
    PMF (Bool × MDIndiffCoupledState (List B) H B) :=
  ((interpret (hmacMDPhase1Handler iv ipad opad embedInv) D).run st).bind fun (out, st₁) =>
    ((hmacMDPhase2All iv ipad opad embed embedInv st₁.hQueries).run st₁).map
      fun (_, st₂) => (out, st₂)

/-- Full two-phase coupled execution from `hmacMDCoupledInit`. -/
@[expose] noncomputable def hmacMDCoupledRun {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (D : IndiffDistinguisher (List B) H (H × B) H) :
    PMF (Bool × MDIndiffCoupledState (List B) H B) :=
  hmacMDCoupledFrom iv ipad opad embed embedInv D hmacMDCoupledInit

/-! ### Phase 1 branch classification and ideal marginal -/

theorem hmacMDPhase1_P_support_cases {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embedInv : B → Option H} {p : H × B}
    {st : MDIndiffCoupledState (List B) H B} {a : H} {st' : MDIndiffCoupledState (List B) H B}
    (hmem : (a, st') ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support) :
    (st.table.lookup p = some a ∧ st' = st) ∨
    (st.table.lookup p = none ∧ p = (iv, ipad) ∧ st' = hmacMDStepIpad iv embedInv st p a) ∨
    (st.table.lookup p = none ∧ p = (iv, opad) ∧ st' = hmacMDStepNonLeaf iv embedInv st p a) ∨
    (st.table.lookup p = none ∧ p ≠ (iv, ipad) ∧ p ≠ (iv, opad) ∧
      st.table.lookup (iv, opad) = some p.1 ∧
      (∀ h ms, embedInv p.2 = some h → st.tree h = some ms → False) ∧
      st' = hmacMDStepNonLeaf iv embedInv st p a) ∨
    (st.table.lookup p = none ∧ p ≠ (iv, ipad) ∧ p ≠ (iv, opad) ∧
      st.table.lookup (iv, opad) = some p.1 ∧
      ∃ h ms, embedInv p.2 = some h ∧ st.tree h = some ms ∧ st.cacheF.lookup ms = some a ∧
        st' = { st with table := (p, a) :: st.table }) ∨
    (st.table.lookup p = none ∧ p ≠ (iv, ipad) ∧ p ≠ (iv, opad) ∧
      st.table.lookup (iv, opad) = some p.1 ∧
      ∃ h ms, embedInv p.2 = some h ∧ st.tree h = some ms ∧ st.cacheF.lookup ms = none ∧
        st' = mdIndiffStepLeafMiss st p ms a) ∨
    (st.table.lookup p = none ∧ p ≠ (iv, ipad) ∧ p ≠ (iv, opad) ∧
      st.table.lookup (iv, opad) ≠ some p.1 ∧ st' = hmacMDStepInner iv embedInv st p a) := by
  unfold hmacMDPhase1Handler at hmem
  cases hlu : st.table.lookup p with
  | some y =>
    simp only [hlu] at hmem
    supp_cases hmem
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hlu] at hmem
    by_cases hi : p = (iv, ipad)
    · simp only [hi, ↓reduceIte] at hmem
      supp_cases hmem
      exact Or.inr (Or.inl ⟨rfl, hi, hi ▸ rfl⟩)
    · simp only [hi, ↓reduceIte] at hmem
      by_cases ho : p = (iv, opad)
      · simp only [ho, ↓reduceIte] at hmem
        supp_cases hmem
        exact Or.inr (Or.inr (Or.inl ⟨rfl, ho, ho ▸ rfl⟩))
      · simp only [ho, ↓reduceIte] at hmem
        by_cases hop : st.table.lookup (iv, opad) = some p.1
        · simp only [hop, ↓reduceIte] at hmem
          cases he : embedInv p.2 with
          | none =>
            simp only [he] at hmem
            supp_cases hmem
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, ho, hop, ?_, rfl⟩)))
            intro h ms hh
            cases hh
          | some h =>
            simp only [he] at hmem
            cases ht : st.tree h with
            | none =>
              simp only [ht] at hmem
              supp_cases hmem
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, ho, hop, ?_, rfl⟩)))
              intro h' ms hh hth
              cases hh
              cases ht.symm.trans hth
            | some ms =>
              simp only [ht] at hmem
              cases hc : st.cacheF.lookup ms with
              | some y =>
                simp only [hc] at hmem
                supp_cases hmem
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨rfl, hi, ho, hop, h, ms, rfl, ht, hc, rfl⟩))))
              | none =>
                simp only [hc] at hmem
                supp_cases hmem
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨rfl, hi, ho, hop, h, ms, rfl, ht, hc, rfl⟩)))))
        · simp only [hop, ↓reduceIte] at hmem
          supp_cases hmem
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi, ho, hop, rfl⟩)))))

private theorem hmacMDPhase1_map_state_P {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) (p : H × B)
    (st : MDIndiffCoupledState (List B) H B) :
    (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).map
        (fun x => (x.1, (RandomOracle.ofList x.2.cacheF,
          MDIndiffSimState.mk x.2.table x.2.tree))) =
      ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
        ((simHMACMD iv ipad opad embedInv).sim p ⟨st.table, st.tree⟩)).run
          (RandomOracle.ofList st.cacheF)).map fun ((r, s'), f') => (r, (f', s')) := by
  unfold hmacMDPhase1Handler simHMACMD
  dsimp only
  cases ht : st.table.lookup p with
  | some y => simp [PMF.pure_map]
  | none =>
    by_cases hi : p = (iv, ipad)
    · simp only [hi, ↓reduceIte, hmacMDStepIpad, interp_norm, ProbComp.eval_uniform, pmf_norm]
      rfl
    · simp only [hi, ↓reduceIte]
      by_cases ho : p = (iv, opad)
      · simp only [ho, ↓reduceIte, hmacMDStepNonLeaf, interp_norm, ProbComp.eval_uniform, pmf_norm]
        rfl
      · simp only [ho, ↓reduceIte]
        by_cases hop : st.table.lookup (iv, opad) = some p.1
        · simp only [hop, ↓reduceIte]
          cases he : embedInv p.2 with
          | none =>
            simp only [hmacMDStepNonLeaf, interp_norm, ProbComp.eval_uniform, pmf_norm]
            rfl
          | some h =>
            cases htr : st.tree h with
            | none =>
              simp only [htr, hmacMDStepNonLeaf, interp_norm, ProbComp.eval_uniform, pmf_norm]
              rfl
            | some ms =>
              simp only [htr, interp_norm, pmf_norm]
              cases hc : st.cacheF.lookup ms with
              | some y =>
                dsimp only [StateT.run]
                rw [RandomOracle.answer_of_some (fun _ => PMF.uniformOfFintype H)
                  (RandomOracle.ofList st.cacheF) ms y hc]
                simp only [pmf_norm]
              | none =>
                dsimp only [StateT.run]
                rw [RandomOracle.answer_of_none (fun _ => PMF.uniformOfFintype H)
                  (RandomOracle.ofList st.cacheF) ms hc]
                simp only [mdIndiffStepLeafMiss, pmf_norm]
                congr 1 with y : 1
                exact Prod.ext rfl (Prod.ext (RandomOracle.ofList_cons st.cacheF ms y) rfl)
        · simp only [hop, ↓reduceIte, hmacMDStepInner, interp_norm, ProbComp.eval_uniform, pmf_norm]
          rfl

private theorem hmacMDPhase1_map_state {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H)
    (D : IndiffDistinguisher (List B) H (H × B) H) :
    ((interpret (hmacMDPhase1Handler iv ipad opad embedInv) D).run hmacMDCoupledInit).map
        (fun (a, st) => (a, (RandomOracle.ofList st.cacheF,
          MDIndiffSimState.mk st.table st.tree))) =
      (interpret (indiffIdealHandler (indiffLazyUniformRO (List B) H)
        (simHMACMD iv ipad opad embedInv)) D).run
          (fun _ => none, (simHMACMD iv ipad opad embedInv).init) := by
  refine run_interpret_map_state _ _
    (fun st : MDIndiffCoupledState (List B) H B =>
      (RandomOracle.ofList st.cacheF, MDIndiffSimState.mk st.table st.tree))
    (fun q st => ?_) D hmacMDCoupledInit
  rcases q with n | (ms | p)
  · simp only [hmacMDPhase1Handler, indiffIdealHandler, sumHandler, StateT.lift, PMF.map,
      pmf_norm]
    rfl
  · unfold hmacMDPhase1Handler indiffIdealHandler
    dsimp only [sumHandler, indiffLazyUniformRO]
    cases hc : st.cacheF.lookup ms with
    | some z =>
      rw [RandomOracle.answer_of_some (fun _ => PMF.uniformOfFintype H)
        (RandomOracle.ofList st.cacheF) ms z hc]
      simp only [pmf_norm]
      rfl
    | none =>
      rw [RandomOracle.answer_of_none (fun _ => PMF.uniformOfFintype H)
        (RandomOracle.ofList st.cacheF) ms hc]
      simp only [mdIndiffStepHMiss, pmf_norm]
      congr 1 with z : 1
      exact Prod.ext rfl (Prod.ext (RandomOracle.ofList_cons st.cacheF ms z) rfl)
  · exact hmacMDPhase1_map_state_P iv ipad opad embedInv p st

theorem hmacMDCoupledRun_map_fst {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (D : IndiffDistinguisher (List B) H (H × B) H) :
    (hmacMDCoupledRun iv ipad opad embed embedInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO (List B) H) (simHMACMD iv ipad opad embedInv) D := by
  unfold hmacMDCoupledRun hmacMDCoupledFrom indiffIdealGame
  rw [indiffCoupledFrom_map_fst _ fun st₁ =>
    (hmacMDPhase2All iv ipad opad embed embedInv st₁.hQueries).run st₁]
  have h := congrArg (PMF.map Prod.fst) (hmacMDPhase1_map_state iv ipad opad embedInv D)
  simpa only [indiffLazyUniformRO, pmf_norm] using h

/-! ### Quadratic bad-event bound `3 * Q^2 / (2 * |H|)` -/

private theorem touched_mul_le_scaled (t c : ℕ) :
    (3 * t + 1 : ℕ) * (c : ℝ≥0∞)⁻¹ ≤
      (2 * t + 1 : ℕ) * ((3 : ℝ≥0∞) * (2 * c : ℝ≥0∞)⁻¹) := by
  have hnum : (2 : ℝ≥0∞) * ((3 * t + 1 : ℕ) : ℝ≥0∞) ≤
      (3 : ℝ≥0∞) * ((2 * t + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 * (3 * t + 1) ≤ 3 * (2 * t + 1) by omega)
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    (3 * t + 1 : ℕ) * (c : ℝ≥0∞)⁻¹
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (3 * t + 1 : ℕ)) * (c : ℝ≥0∞)⁻¹ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞) * (2 * t + 1 : ℕ)) * (c : ℝ≥0∞)⁻¹ := by gcongr
    _ = (2 * t + 1 : ℕ) * ((3 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)⁻¹)) := by ring
    _ = (2 * t + 1 : ℕ) * ((3 : ℝ≥0∞) * (2 * c : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv (Or.inl h2ne) (Or.inl h2top)]

private theorem hmacMDPhase1_P_bad {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) (p : H × B)
    (st : MDIndiffCoupledState (List B) H B) (hs : st.bad = false) :
    (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).toOuterMeasure
        {x | x.2.bad = true} ≤
      (2 * st.table.length + 1 : ℕ) * ((3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹) := by
  have hstep_le (F : H → MDIndiffCoupledState (List B) H B)
      (hF : ∀ y, (F y).bad = true → hmacMDTouched iv embedInv st.table y) :
      ((PMF.uniformOfFintype H).map fun y => (y, F y)).toOuterMeasure {x | x.2.bad = true} ≤
        (2 * st.table.length + 1 : ℕ) * ((3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹) := by
    have hmap := toOuterMeasure_uniformOfFintype_hmacMDTouched_le iv embedInv st.table
      (fun y => (y, (F y).bad)) (fun y hy => hF y hy)
    have heq : ((PMF.uniformOfFintype H).map fun y => (y, F y)).toOuterMeasure
        {x | x.2.bad = true} =
        ((PMF.uniformOfFintype H).map fun y => (y, (F y).bad)).toOuterMeasure {x | x.2 = true} :=
      by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      rfl
    rw [heq]
    exact hmap.trans (touched_mul_le_scaled st.table.length (Fintype.card H))
  dsimp only [hmacMDPhase1Handler]
  split
  · simp [hs, PMF.toOuterMeasure_pure_apply]
  · split_ifs
    · exact hstep_le _ fun y hy => (hmacMDTouchedBool_eq_true_iff ..).mp (by
        simpa [hmacMDStepIpad, hs] using hy)
    · exact hstep_le _ fun y hy => (hmacMDTouchedBool_eq_true_iff ..).mp (by
        simpa [hmacMDStepNonLeaf, hs] using hy)
    · split
      · split
        · split
          · simp [hs, PMF.toOuterMeasure_pure_apply]
          · rename_i ms _ _ _
            rw [PMF.toOuterMeasure_map_apply]
            have hpre : (fun y : H => (y, mdIndiffStepLeafMiss st p ms y)) ⁻¹'
                {x | x.2.bad = true} = ∅ := by
              ext y
              simp [mdIndiffStepLeafMiss, hs]
            simp [hpre]
        · exact hstep_le _ fun y hy => (hmacMDTouchedBool_eq_true_iff ..).mp (by
            simpa [hmacMDStepNonLeaf, hs] using hy)
      · exact hstep_le _ fun y hy => (hmacMDTouchedBool_eq_true_iff ..).mp (by
          simpa [hmacMDStepNonLeaf, hs] using hy)
    · exact hstep_le _ fun y hy => (hmacMDTouchedBool_eq_true_iff ..).mp (by
        simpa [hmacMDStepInner, hs] using hy)

private theorem hmacMDPhase1_P_grow {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) (p : H × B)
    (st : MDIndiffCoupledState (List B) H B) {x : H × MDIndiffCoupledState (List B) H B}
    (hx : x ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support) :
    x.2.table.length ≤ st.table.length + 1 ∧ x.2.hQueries = st.hQueries := by
  rcases x with ⟨a, st'⟩
  rcases hmacMDPhase1_P_support_cases hx with
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ <;>
    simp [hmacMDStepIpad, hmacMDStepNonLeaf, mdIndiffStepLeafMiss, hmacMDStepInner]

theorem hmacMDPhase1_step_mono {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H)
    (q : ℕ ⊕ (List B ⊕ (H × B))) (st : MDIndiffCoupledState (List B) H B)
    (a : probOracleSpec (IndiffSpec (List B) H (H × B) H) q)
    (st' : MDIndiffCoupledState (List B) H B)
    (hp : (a, st') ∈ (hmacMDPhase1Handler iv ipad opad embedInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (ms | p)
  · supp_cases hp [hmacMDPhase1Handler, StateT.lift]
    exact ⟨id, fun _ h => h, fun _ h => h⟩
  · unfold hmacMDPhase1Handler at hp
    cases hc : st.cacheF.lookup ms <;> simp only [hc] at hp
    · supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · supp_cases hp
      exact ⟨id, fun _ h => h, fun _ h => h⟩
  · rcases hmacMDPhase1_P_support_cases hp with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩
    · exact ⟨id, fun _ h => h, fun _ h => h⟩
    · exact ⟨fun h => by simp [hmacMDStepIpad, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · exact ⟨fun h => by simp [hmacMDStepNonLeaf, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · exact ⟨fun h => by simp [hmacMDStepNonLeaf, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨fun h => by simp [hmacMDStepInner, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩

theorem hmacMDPhase1_P_mem_table {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) (p : H × B)
    (st : MDIndiffCoupledState (List B) H B) {x : H × MDIndiffCoupledState (List B) H B}
    (hx : x ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support) :
    (p, x.1) ∈ x.2.table := by
  rcases x with ⟨a, st'⟩
  rcases hmacMDPhase1_P_support_cases hx with
    ⟨hlu, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩
  · exact List.mem_of_lookup_eq_some hlu
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self

theorem hmacMDPhase2Blocks_grow {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) (h : H) (bs : List B)
    (st : MDIndiffCoupledState (List B) H B) (x : H × MDIndiffCoupledState (List B) H B)
    (hx : x ∈ ((hmacMDPhase2Blocks iv ipad opad embedInv h bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing h st with
  | nil =>
    supp_cases hx [hmacMDPhase2Blocks, StateT.run_pure]
    exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    supp_cases hx [hmacMDPhase2Blocks, StateT.run_bind] with ⟨y, hy, hrest⟩
    obtain ⟨hl1, hq1⟩ := hmacMDPhase1_P_grow iv ipad opad embedInv (h, b) st hy
    obtain ⟨hb1, ht1, hc1⟩ :=
      hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (h, b))) st y.1 y.2 hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    exact ⟨Nat.le_trans hl2 (by
        simp only [List.length_cons]
        omega), fun hb => hb2 (hb1 hb),
      fun e he => ht2 e (ht1 e he), fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

theorem hmacMDPhase2One_grow {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (ms : List B) (st : MDIndiffCoupledState (List B) H B)
    (x : H × MDIndiffCoupledState (List B) H B)
    (hx : x ∈ ((hmacMDPhase2One iv ipad opad embed embedInv ms).run st).support) :
    x.2.table.length ≤ st.table.length + (ms.length + 3) ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  supp_cases hx [hmacMDPhase2One, StateT.run_bind] with ⟨y1, hy1, y2, hy2, y3, hy3, hy4⟩
  obtain ⟨l1, q1⟩ := hmacMDPhase1_P_grow iv ipad opad embedInv (iv, ipad) st hy1
  obtain ⟨b1, t1, c1⟩ :=
    hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (iv, ipad))) st y1.1 y1.2 hy1
  obtain ⟨l2, q2⟩ := hmacMDPhase1_P_grow iv ipad opad embedInv (iv, opad) y1.2 hy2
  obtain ⟨b2, t2, c2⟩ :=
    hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (iv, opad))) y1.2 y2.1 y2.2 hy2
  obtain ⟨l3, b3, t3, c3, q3⟩ := hmacMDPhase2Blocks_grow iv ipad opad embedInv y1.1 ms y2.2 y3 hy3
  obtain ⟨l4, q4⟩ := hmacMDPhase1_P_grow iv ipad opad embedInv (y2.1, embed y3.1) y3.2 hy4
  obtain ⟨b4, t4, c4⟩ := hmacMDPhase1_step_mono iv ipad opad embedInv
    (.inr (.inr (y2.1, embed y3.1))) y3.2 x.1 x.2 hy4
  exact ⟨by omega, fun hb => b4 (b3 (b2 (b1 hb))),
    fun e he => t4 e (t3 e (t2 e (t1 e he))),
    fun e he => c4 e (c3 e (c2 e (c1 e he))), q4.trans (q3.trans (q2.trans q1))⟩

theorem hmacMDPhase2All_mono {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (mss : List (List B)) (st : MDIndiffCoupledState (List B) H B)
    (x : Unit × MDIndiffCoupledState (List B) H B)
    (hx : x ∈ ((hmacMDPhase2All iv ipad opad embed embedInv mss).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction mss generalizing st with
  | nil =>
    supp_cases hx [hmacMDPhase2All, StateT.run_pure]
    exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons ms mss ih =>
    supp_cases hx [hmacMDPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ :=
      hmacMDPhase2One_grow iv ipad opad embed embedInv ms st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem hmacMDPhase2One_bad_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (ms : List B) (st : MDIndiffCoupledState (List B) H B) (hs : st.bad = false) :
    let δ : ℝ≥0∞ := (3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹
    ((hmacMDPhase2One iv ipad opad embed embedInv ms).run st).toOuterMeasure {x | x.2.bad = true} ≤
      ((ms.length + 3) * (2 * st.table.length + (ms.length + 3)) : ℕ) * δ := by
  simp only [hmacMDPhase2One, StateT.run_bind, PMF.monad_bind_eq_bind]
  dsimp only [StateT.run]
  set δ : ℝ≥0∞ := (3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹
  have hP (p : H × B) (t : MDIndiffCoupledState (List B) H B) (ht : t.bad = false) :
      (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) t).toOuterMeasure
        {x | x.2.bad = true} ≤ (1 * (2 * t.table.length + 1) : ℕ) * δ := by
    simpa only [one_mul] using hmacMDPhase1_P_bad iv ipad opad embedInv p t ht
  have hbind {p : PMF (H × MDIndiffCoupledState (List B) H B)}
      {k : H × MDIndiffCoupledState (List B) H B →
        PMF (H × MDIndiffCoupledState (List B) H B)} {a b t : ℕ}
      (hp : p.toOuterMeasure {x | x.2.bad = true} ≤ (a * (2 * t + a) : ℕ) * δ)
      (hgrow : ∀ y ∈ p.support, y.2.table.length ≤ t + a)
      (hk : ∀ y ∈ p.support, y.2.bad = false →
        (k y).toOuterMeasure {x | x.2.bad = true} ≤ (b * (2 * y.2.table.length + b) : ℕ) * δ) :
      (p.bind k).toOuterMeasure {x | x.2.bad = true} ≤ ((a + b) * (2 * t + (a + b)) : ℕ) * δ := by
    have htail : ∀ y ∈ p.support, y ∉ {x | x.2.bad = true} →
        (k y).toOuterMeasure {x | x.2.bad = true} ≤ (b * (2 * (t + a) + b) : ℕ) * δ :=
      fun y hy hnb => (hk y hy (Bool.eq_false_iff.mpr hnb)).trans (by
        have := hgrow y hy
        gcongr)
    refine (Probability.PMF.toOuterMeasure_bind_le_add p k _ _ _ htail).trans
      ((add_le_add hp le_rfl).trans_eq ?_)
    rw [← add_mul, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞) * δ) (by ring)
  have hstep_blocks (ivIn : H) (t : MDIndiffCoupledState (List B) H B) (ht : t.bad = false) :
      (hmacMDPhase2Blocks iv ipad opad embedInv ivIn ms t).toOuterMeasure
        {x | x.2.bad = true} ≤ (ms.length * (2 * t.table.length + ms.length) : ℕ) * δ := by
    change ((hmacMDPhase2Blocks iv ipad opad embedInv ivIn ms).run t).toOuterMeasure _ ≤ _
    rw [hmacMDPhase2Blocks_eq_foldlM]
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] using
      foldlM_toOuterMeasure_bad_quad_le
        (step := fun acc b => hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (acc, b))))
        (bad := fun s => s.bad = true) (fun _ => 1) (fun s => s.table.length) δ
        (fun acc b s hsb => hP (acc, b) s (Bool.eq_false_iff.mpr hsb))
        (fun acc b s _ x hx _ => (hmacMDPhase1_P_grow iv ipad opad embedInv (acc, b) s hx).1)
        ms ivIn t (by simp [ht])
  simpa only [show 1 + (1 + (ms.length + 1)) = ms.length + 3 by omega] using
    hbind (hP (iv, ipad) st hs)
      (fun y1 hy1 => (hmacMDPhase1_P_grow iv ipad opad embedInv (iv, ipad) st hy1).1)
      fun y1 _ hnb1 => hbind (hP (iv, opad) y1.2 hnb1)
        (fun y2 hy2 => (hmacMDPhase1_P_grow iv ipad opad embedInv (iv, opad) y1.2 hy2).1)
        fun y2 _ hnb2 => hbind (hstep_blocks y1.1 y2.2 hnb2)
          (fun y3 hy3 => (hmacMDPhase2Blocks_grow iv ipad opad embedInv y1.1 ms y2.2 y3 hy3).1)
          fun y3 _ hnb3 => hP (y2.1, embed y3.1) y3.2 hnb3

private theorem hmacMDPhase2All_bad_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (mss : List (List B)) (st : MDIndiffCoupledState (List B) H B) (hs : st.bad = false) :
    ((hmacMDPhase2All iv ipad opad embed embedInv mss).run st).toOuterMeasure {x | x.2.bad = true} ≤
      ((mss.map fun ms => ms.length + 3).sum *
        (2 * st.table.length + (mss.map fun ms => ms.length + 3).sum) : ℕ) *
        ((3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹) := by
  rw [hmacMDPhase2All_eq_foldlM]
  refine foldlM_toOuterMeasure_bad_quad_le
    (step := fun (_ : Unit) ms =>
      (fun _ : H => ()) <$> hmacMDPhase2One iv ipad opad embed embedInv ms)
    (bad := fun s => s.bad = true) (fun ms => ms.length + 3) (fun s => s.table.length)
    ((3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹) (fun _ ms s hsb => ?_)
    (fun _ ms s _ x hx _ => ?_) mss () st (by simp [hs])
  · rw [show (((fun _ : H => ()) <$> hmacMDPhase2One iv ipad opad embed embedInv ms) s) =
        ((hmacMDPhase2One iv ipad opad embed embedInv ms).run s).map (fun x => ((), x.2)) from rfl,
      PMF.toOuterMeasure_map_apply]
    exact hmacMDPhase2One_bad_le iv ipad opad embed embedInv ms s (Bool.eq_false_iff.mpr hsb)
  · change x ∈ (((hmacMDPhase2One iv ipad opad embed embedInv ms).run s).map
      fun y => ((), y.2)).support at hx
    supp_cases hx with ⟨y, hy, rfl⟩
    exact (hmacMDPhase2One_grow iv ipad opad embed embedInv ms s y hy).1

theorem hmacMDCoupledRun_bad_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    {D : IndiffDistinguisher (List B) H (H × B) H} {Q : ℕ}
    (hQ : D.CostBounded hmacMDCost Q) :
    (hmacMDCoupledRun iv ipad opad embed embedInv D).toOuterMeasure {x | x.2.bad = true} ≤
      ((3 * Q ^ 2 : ℕ) : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹ := by
  have h := indiffCoupled_bad_le (fun ms => ms.length + 3)
    (hmacMDPhase1Handler iv ipad opad embedInv)
    (hmacMDPhase2All iv ipad opad embed embedInv)
    (fun s => s.bad) (fun s => s.table.length) (fun s => s.hQueries)
    ((3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹) (fun _ => rfl) ?_ ?_
    (fun p st hs => hmacMDPhase1_P_bad iv ipad opad embedInv p st hs)
    (fun p st _ _ hy => hmacMDPhase1_P_grow iv ipad opad embedInv p st hy)
    (fun mss st hs => hmacMDPhase2All_bad_le iv ipad opad embed embedInv mss st hs)
    (D := D) (Q := Q) (by
      convert hQ using 1
      funext q
      cases q <;> rfl) hmacMDCoupledInit rfl
  · refine (by simpa [hmacMDCoupledRun, hmacMDCoupledFrom, hmacMDCoupledInit, sq] using h :
      _ ≤ ((Q * Q : ℕ) : ℝ≥0∞) * ((3 : ℝ≥0∞) * (2 * Fintype.card H : ℝ≥0∞)⁻¹)).trans_eq ?_
    push_cast
    ring
  · intro ms st hs
    dsimp only [hmacMDPhase1Handler]
    cases st.cacheF.lookup ms with
    | some _ => simp [hs, PMF.toOuterMeasure_pure_apply]
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun z : H => (z, mdIndiffStepHMiss st ms z)) ⁻¹'
          {x | x.2.bad = true} = ∅ := by
        ext z
        simp [mdIndiffStepHMiss, hs]
      simp [hpre]
  · intro ms st _ y hy
    unfold hmacMDPhase1Handler at hy
    cases hc : st.cacheF.lookup ms <;> simp only [hc] at hy
    all_goals
      supp_cases hy
      exact ⟨le_rfl, rfl⟩

end Cslib.Crypto.Internal
