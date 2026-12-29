/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Sanitized Flat Real-World Protocol for `PAKE-to-aPAKE` (`pakeToApakeLocalClean`)

This module defines the computable, flat, state-sanitized real-world protocol proxy
`pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen` over `RealLocalState`
(matching `realLocalStep` in `LocalStep.lean`). Before each activation, `cleanRealLocalState`
clamps stored password-file `(salt, rw)` words to `(saltLen κ, outLen κ)`, resets
`pake.secParam := κ`, clamps `.fresh` `fpake` session-key bundles to `(keyLen κ, kcLen κ, kcLen κ)`
(leaving `.compromised` and `.interrupted` bundles untouched), and clamps cached random-oracle
digests to `outLen κ`.

On all reachable states (`RealCleanInv`), `cleanRealLocalState` is the identity, so
`eval_exec_pakeToApakeLocalClean_eq` establishes exact output-law equality with
`composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
(pakeToApakeSubProtocols outLen keyLen kcLen)` (covering both `pakeToApakeStaticProtocol` and
`pakeToApakeLocalProtocol`) for every adversary, corruption set, environment, security parameter,
and auxiliary input, with zero edits to `LocalStep.lean`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanPAKEKeyBundle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanRealLocalState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.RealCleanInv`: sanitization and reachable invariant.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanParty`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanOuterNet`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanSub`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanNet`: computable `ProbComp` transitions
  realizing `realLocalStep`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalClean`: sanitized flat real protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanRealLocalState_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanRealLocalState_eq_of_inv`: sanitization establishes
  and fixes `RealCleanInv`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanParty_preserves_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanOuterNet_preserves_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanSub_preserves_inv`: preservation of
  `RealCleanInv`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeLocalClean_eq`: exact execution
  equality with the composed `(fpakeBundle, froBits)`-hybrid protocol.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (mem_upsertAssoc_cases)

/-! ### 1. Sanitization and reachable invariant -/

/-- Clamp each component of a `PAKEKeyBundle` to `(kB, kcB, kcB)` bits via `clampWord`. -/
@[expose] def cleanPAKEKeyBundle (kB kcB : ℕ) (b : PAKEKeyBundle) : PAKEKeyBundle :=
  { key := clampWord kB b.key, kcS := clampWord kcB b.kcS, kcC := clampWord kcB b.kcC }

/-- Sanitize an arbitrary `RealLocalState` to enforce `RealCleanInv` at security parameter `κ`. -/
@[expose] def cleanRealLocalState (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (st : RealLocalState) : RealLocalState :=
  { proto := { st.proto with
      files := st.proto.files.map fun e =>
        (e.1, { e.2 with
          salt := clampWord (saltLen κ) e.2.salt
          rw := clampWord (outLen κ) e.2.rw }) }
    pake := { st.pake with
      secParam := κ
      sessions := st.pake.sessions.map fun e =>
        (e.1, if e.2.status == .fresh then
          { e.2 with key := e.2.key.map (cleanPAKEKeyBundle (keyLen κ) (kcLen κ)) }
        else e.2) }
    ro := st.ro.map fun e => (e.1, clampWord (outLen κ) e.2) }

/-- Reachable-state length invariant of `realLocalStep` at security parameter `κ`. -/
@[expose] def RealCleanInv (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (st : RealLocalState) : Prop :=
  (∀ e ∈ st.proto.files, e.2.salt.length ≤ saltLen κ ∧ e.2.rw.length ≤ outLen κ) ∧
  st.pake.secParam = κ ∧
  (∀ e ∈ st.pake.sessions, e.2.status = .fresh → ∀ b, e.2.key = some b →
    b.key.length ≤ keyLen κ ∧ b.kcS.length ≤ kcLen κ ∧ b.kcC.length ≤ kcLen κ) ∧
  (∀ e ∈ st.ro, e.2.length ≤ outLen κ)

/-- `cleanRealLocalState` always satisfies `RealCleanInv`. -/
theorem cleanRealLocalState_inv (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (st : RealLocalState) :
    RealCleanInv saltLen outLen keyLen kcLen κ
      (cleanRealLocalState saltLen outLen keyLen kcLen κ st) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨_, f⟩, -, rfl⟩ := List.mem_map.mp he
    exact ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩
  · intro e he hst b hb
    obtain ⟨⟨_, r⟩, -, rfl⟩ := List.mem_map.mp he
    dsimp only at hst hb
    by_cases hf : r.status = .fresh
    · simp only [hf, beq_self_eq_true, ↓reduceIte] at hb
      cases hk : r.key with
      | none => simp [hk] at hb
      | some b₀ =>
        simp only [hk, Option.map_some, Option.some.injEq] at hb
        subst hb
        exact ⟨length_clampWord_le _ _, length_clampWord_le _ _, length_clampWord_le _ _⟩
    · simp only [beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte] at hst
      exact absurd hst hf
  · intro e he
    obtain ⟨⟨_, v⟩, -, rfl⟩ := List.mem_map.mp he
    exact length_clampWord_le _ _

/-- `cleanRealLocalState` is the identity on states satisfying `RealCleanInv`. -/
theorem cleanRealLocalState_eq_of_inv {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    {st : RealLocalState} (h : RealCleanInv saltLen outLen keyLen kcLen κ st) :
    cleanRealLocalState saltLen outLen keyLen kcLen κ st = st := by
  rcases st with ⟨⟨psp, psc, pcc, fs, pr, ss, cs⟩, ⟨ksp, c0, c1, ps⟩, ro⟩
  rcases h with ⟨hfs, rfl, hps, hro⟩
  simp only [cleanRealLocalState, RealLocalState.mk.injEq, PAKEtoAPAKEState.mk.injEq,
    PAKEState.mk.injEq, true_and, and_true]
  refine ⟨(List.map_congr_left fun ⟨u, f⟩ hf => ?_).trans (List.map_id _),
    (List.map_congr_left fun ⟨k, r⟩ hr => ?_).trans (List.map_id _),
    (List.map_congr_left fun ⟨q, v⟩ hv => ?_).trans (List.map_id _)⟩
  · obtain ⟨hs, hrw⟩ := hfs _ hf
    rcases f with ⟨sa, rw, cp⟩
    simp only [clampWord_of_le hs, clampWord_of_le hrw, id_eq]
  · rcases r with ⟨pw, sta, key⟩
    by_cases hf : sta = .fresh
    · subst hf
      cases key with
      | none => rfl
      | some b =>
        obtain ⟨h1, h2, h3⟩ := hps _ hr rfl b rfl
        rcases b with ⟨bk, bs, bc⟩
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, cleanPAKEKeyBundle,
          clampWord_of_le h1, clampWord_of_le h2, clampWord_of_le h3, id_eq]
    · simp only [beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte, id_eq]
  · simp only [clampWord_of_le (hro _ hv), id_eq]

/-! ### 2. Computable `ProbComp` transitions and `PMF` correspondence -/

/-- Computable `ProbComp` party-port transition matching `realLocalStepParty`. -/
@[expose] def realLocalCleanParty (allowEnvCompromise : Bool)
    (saltLen outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (st : RealLocalState) : ProbComp (Option (APAKEOutput (List Bool)) × RealLocalState) :=
  if i ∈ C then pure (none, st)
  else match x with
    | .storePwdFile uid pw =>
      if i = 0 then
        match st.proto.getFile uid with
        | some _ => pure (none, st)
        | none => do
          let salt ← BitString.uniformBits (saltLen κ)
          let (rw, ro') ← memoize (fun _ => BitString.uniformBits (outLen κ))
            { uid := uid, salt := salt, pw := pw } st.ro
          let entry : PwdFileEntry :=
            { salt := salt, rw := rw, compromised := st.proto.serverCorrupt }
          return (none, { st with proto := st.proto.setFile uid entry, ro := ro' })
      else pure (none, st)
    | .register uid pw =>
      if i = 1 then
        match st.proto.getPendingReg uid with
        | none => pure (none,
            { st with proto := st.proto.setPendingReg uid { password := pw, delivered := false } })
        | some _ => pure (none, st)
      else pure (none, st)
    | .compromiseFile uid =>
      if allowEnvCompromise && decide (i = 0) then
        match st.proto.getFile uid with
        | some f => pure (none,
            { st with proto := st.proto.setFile uid { f with compromised := true } })
        | none => pure (none, st)
      else pure (none, st)
    | .serverSession sid uid =>
      if i = 0 then
        match st.proto.getFile uid, st.proto.getServer sid with
        | some f, none => pure (none,
            { st with
              proto := st.proto.setServer sid { uid := uid, salt := f.salt }
              pake := (fpakeOnInput 0 (.newSession sid f.rw) st.pake).2 })
        | _, _ => pure (none, st)
      else pure (none, st)
    | .clientSession sid uid pw =>
      if i = 1 then
        match st.proto.getClient sid with
        | none => pure (none, { st with proto := st.proto.setClient sid { uid := uid, pw := pw } })
        | some _ => pure (none, st)
      else pure (none, st)
    | .poll sid =>
      if i = 0 then pure ((st.proto.getServer sid).bind ServerSessionRec.outcome, st)
      else pure ((st.proto.getClient sid).bind ClientSessionRec.outcome, st)

/-- Computable `ProbComp` outer-network transition matching `realLocalStepOuterNet`. -/
@[expose] def realLocalCleanOuterNet (saltLen outLen keyLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (st : RealLocalState) :
    ProbComp (PAKEtoAPAKENetR × RealLocalState) :=
  match nq with
  | .deliverRegister uid =>
    if (1 : Fin 2) ∈ C then pure (.ack false, st)
    else match st.proto.getPendingReg uid with
      | some reg =>
        if reg.delivered then pure (.ack false, st)
        else
          let proto₁ := st.proto.setPendingReg uid { reg with delivered := true }
          match proto₁.getFile uid with
          | some _ => pure (.ack false, { st with proto := proto₁ })
          | none => do
            let salt ← BitString.uniformBits (saltLen κ)
            let (rw, ro') ← memoize (fun _ => BitString.uniformBits (outLen κ))
              { uid := uid, salt := salt, pw := reg.password } st.ro
            let entry : PwdFileEntry :=
              { salt := salt, rw := rw, compromised := proto₁.serverCorrupt }
            return (.ack true, { st with proto := proto₁.setFile uid entry, ro := ro' })
      | none => pure (.ack false, st)
  | .readPwdFile uid =>
    pure (match st.proto.getFile uid with
      | some f => if f.compromised then .pwdFile (some (f.salt, f.rw)) else .pwdFile none
      | none => .pwdFile none, st)
  | .readServerSalt sid =>
    if (0 : Fin 2) ∈ C then pure (.serverSalt none, st)
    else pure (.serverSalt ((st.proto.getServer sid).map fun r => (r.uid, r.salt)), st)
  | .deliverSalt sid salt =>
    if (1 : Fin 2) ∈ C then pure (.ack false, st)
    else match st.proto.getClient sid with
      | some r =>
        match r.salt with
        | none => do
          let (rw, ro') ← memoize (fun _ => BitString.uniformBits (outLen κ))
            { uid := r.uid, salt := salt, pw := r.pw } st.ro
          return (.ack true,
            { proto := st.proto.setClient sid { r with salt := some salt }
              pake := (fpakeOnInput 1 (.newSession sid rw) st.pake).2
              ro := ro' })
        | some _ => pure (.ack false, st)
      | none => pure (.ack false, st)
  | .readServerConfirm sid =>
    if (0 : Fin 2) ∈ C then pure (.confirmTag none, st)
    else match st.proto.getServer sid with
      | some _ =>
        pure (.confirmTag ((extractBundle (fpakeOnInput 0 (.poll sid) st.pake).1).map
          PAKEKeyBundle.kcS), st)
      | none => pure (.confirmTag none, st)
  | .readClientConfirm sid =>
    if (1 : Fin 2) ∈ C then pure (.confirmTag none, st)
    else match st.proto.getClient sid with
      | some r =>
        if r.salt.isSome then
          pure (.confirmTag ((extractBundle (fpakeOnInput 1 (.poll sid) st.pake).1).map
            PAKEKeyBundle.kcC), st)
        else pure (.confirmTag none, st)
      | none => pure (.confirmTag none, st)
  | .deliverServerConfirm sid tagS =>
    if (1 : Fin 2) ∈ C then pure (.ack false, st)
    else match st.proto.getClient sid with
      | some r =>
        if r.salt.isSome && r.outcome.isNone then
          match extractBundle (fpakeOnInput 1 (.poll sid) st.pake).1 with
          | some b =>
            let dec : APAKEOutput (List Bool) :=
              if tagS = b.kcS ∧ b.key.length = keyLen κ then .key b.key else .abort
            pure (.ack true,
              { st with proto := st.proto.setClient sid { r with outcome := some dec } })
          | none => pure (.ack false, st)
        else pure (.ack false, st)
      | none => pure (.ack false, st)
  | .deliverClientConfirm sid tagC =>
    if (0 : Fin 2) ∈ C then pure (.ack false, st)
    else match st.proto.getServer sid with
      | some r =>
        if r.outcome.isNone then
          match extractBundle (fpakeOnInput 0 (.poll sid) st.pake).1 with
          | some b =>
            let dec : APAKEOutput (List Bool) :=
              if tagC = b.kcC ∧ b.key.length = keyLen κ then .key b.key else .abort
            pure (.ack true,
              { st with proto := st.proto.setServer sid { r with outcome := some dec } })
          | none => pure (.ack false, st)
        else pure (.ack false, st)
      | none => pure (.ack false, st)

/-- Computable `ProbComp` subroutine-network transition matching `realLocalStepSub`. -/
@[expose] def realLocalCleanSub (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) : ProbComp (PAKEtoAPAKELocalNetR × RealLocalState) :=
  match j, sq with
  | 0, .inl _ => pure (.inr ⟨0, .inl none⟩, st)
  | 0, .inr bq => do
    let (br, pake') ← fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq st.pake
    return (.inr ⟨0, .inr br⟩, { st with pake := pake' })
  | 1, .inl (i, hq) =>
    if i ∈ C then do
      let (v, ro') ← memoize (fun _ => BitString.uniformBits (outLen κ)) hq st.ro
      return (.inr ⟨1, .inl (some v)⟩, { st with ro := ro' })
    else pure (.inr ⟨1, .inl none⟩, st)
  | 1, .inr hq => do
    let (v, ro') ← memoize (fun _ => BitString.uniformBits (outLen κ)) hq st.ro
    return (.inr ⟨1, .inr v⟩, { st with ro := ro' })

/-- Combined computable `ProbComp` unrouted network transition of `pakeToApakeLocalClean`. -/
@[expose] def realLocalCleanNet (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : PAKEtoAPAKELocalNetQ) (st : RealLocalState) :
    ProbComp (PAKEtoAPAKELocalNetR × RealLocalState) :=
  match q with
  | .outer nq => do
    let (nr, st') ← realLocalCleanOuterNet saltLen outLen keyLen κ C nq st
    return (.inl nr, st')
  | .sub j sq => realLocalCleanSub outLen keyLen kcLen κ C j sq st

private theorem eval_realLocalCleanParty (allowEnvCompromise : Bool) (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput) (st : RealLocalState) :
    (realLocalCleanParty allowEnvCompromise saltLen outLen κ C i x st).eval =
      realLocalStepParty allowEnvCompromise saltLen outLen κ C i x st := by
  dsimp only [realLocalCleanParty, realLocalStepParty]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, ProbComp.eval_pure]
  cases x <;> dsimp only <;> split_ifs <;> try exact ProbComp.eval_pure _
  · cases st.proto.getFile _ with
    | some _ => exact ProbComp.eval_pure _
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
        ProbComp.eval_memoize]
      rfl
  · cases st.proto.getPendingReg _ <;> exact ProbComp.eval_pure _
  · cases st.proto.getFile _ <;> exact ProbComp.eval_pure _
  · cases st.proto.getFile _ <;> cases st.proto.getServer _ <;> exact ProbComp.eval_pure _
  · cases st.proto.getClient _ <;> exact ProbComp.eval_pure _

private theorem eval_realLocalCleanOuterNet (saltLen outLen keyLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (st : RealLocalState) :
    (realLocalCleanOuterNet saltLen outLen keyLen κ C nq st).eval.map
        (fun p => ((.inr (.inl p.1) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
          p.2)) =
      realLocalStepOuterNet saltLen outLen keyLen κ C nq st := by
  have hp : ∀ {r : PAKEtoAPAKENetR} {s : RealLocalState},
      (pure (r, s) : ProbComp _).eval.map (fun p =>
        ((.inr (.inl p.1) : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), p.2)) =
        PMF.pure (.inr (.inl r), s) := fun {_ _} => by rw [ProbComp.eval_pure, PMF.pure_map]
  cases nq <;> dsimp only [realLocalCleanOuterNet, realLocalStepOuterNet]
  · rename_i uid
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hp
    cases st.proto.getPendingReg uid with
    | none => exact hp
    | some reg =>
      dsimp only
      cases reg.delivered <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try exact hp
      cases (st.proto.setPendingReg uid { reg with delivered := true }).getFile uid with
      | some _ => exact hp
      | none =>
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
          ProbComp.eval_memoize, PMF.map_bind, PMF.pure_map]
        rfl
  · rename_i uid
    rw [ProbComp.eval_pure, PMF.pure_map]
    cases st.proto.getFile uid <;> rfl
  · split_ifs <;> exact hp
  · rename_i sid salt
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hp
    cases st.proto.getClient sid with
    | none => exact hp
    | some r =>
      dsimp only
      cases r.salt with
      | some _ => exact hp
      | none =>
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
          BitString.eval_uniformBits, PMF.map_bind, PMF.pure_map]
        rfl
  · rename_i sid
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;>
      cases st.proto.getServer sid <;> exact hp
  · rename_i sid
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hp
    cases st.proto.getClient sid <;> dsimp only <;> (try split_ifs) <;> exact hp
  · rename_i sid _
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hp
    cases st.proto.getClient sid <;> dsimp only <;> try exact hp
    rename_i r
    cases r.salt.isSome && r.outcome.isNone <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases extractBundle (fpakeOnInput 1 (.poll sid) st.pake).1 <;> exact hp
  · rename_i sid _
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> try exact hp
    cases st.proto.getServer sid <;> dsimp only <;> try exact hp
    rename_i r
    cases r.outcome.isNone <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases extractBundle (fpakeOnInput 0 (.poll sid) st.pake).1 <;> exact hp

private theorem eval_realLocalCleanSub (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) :
    (realLocalCleanSub outLen keyLen kcLen κ C j sq st).eval.map
        (fun p => ((.inr p.1 : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), p.2)) =
      realLocalStepSub outLen keyLen kcLen κ C j sq st := by
  fin_cases j <;> rcases sq with ⟨i, x⟩ | bq <;>
    dsimp only [realLocalCleanSub, realLocalStepSub]
  · rw [ProbComp.eval_pure, PMF.pure_map]
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · split_ifs
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
        BitString.eval_uniformBits, PMF.map_bind, PMF.pure_map]
      rfl
    · rw [ProbComp.eval_pure, PMF.pure_map]
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
      BitString.eval_uniformBits, PMF.map_bind, PMF.pure_map]
    rfl

/-! ### 3. Preservation of `RealCleanInv` and exact execution equality -/

private theorem memoize_uniformBits_len {k : ℕ} {hq : PAKEtoAPAKEHashQuery}
    {ro : List (PAKEtoAPAKEHashQuery × List Bool)} (hro : ∀ e ∈ ro, e.2.length ≤ k)
    {res : List Bool × List (PAKEtoAPAKEHashQuery × List Bool)}
    (hres : res ∈ (memoize (fun _ => BitString.uniformBits k) hq ro).eval.support) :
    res.1.length ≤ k ∧ ∀ e ∈ res.2, e.2.length ≤ k := by
  simp only [ProbComp.eval_memoize, BitString.eval_uniformBits] at hres
  exact RandomOracle.memoize_invariant (fun _ => BitString.uniformList k)
    (fun _ v => v.length ≤ k) hq ro hro
    (fun _ hv => (BitString.length_of_mem_support_uniformList hv).le) res hres

private theorem fpakeOnInput_newSession_fresh {keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    {pk : PAKEState PAKEKeyBundle} (hsp : pk.secParam = κ)
    (hps : ∀ e ∈ pk.sessions, e.2.status = .fresh → ∀ b, e.2.key = some b →
      b.key.length ≤ keyLen κ ∧ b.kcS.length ≤ kcLen κ ∧ b.kcC.length ≤ kcLen κ)
    (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) :
    (fpakeOnInput p (.newSession sid pw) pk).2.secParam = κ ∧
      ∀ e ∈ (fpakeOnInput p (.newSession sid pw) pk).2.sessions, e.2.status = .fresh →
        ∀ b, e.2.key = some b →
          b.key.length ≤ keyLen κ ∧ b.kcS.length ≤ kcLen κ ∧ b.kcC.length ≤ kcLen κ := by
  refine ⟨(fpakeOnInput_preserves_meta p (.newSession sid pw) pk).1.trans hsp,
    fun e he hst b hb => ?_⟩
  dsimp only [fpakeOnInput] at he
  repeat' split at he
  · exact hps e he hst b hb
  · rcases mem_upsertAssoc_cases he with rfl | hm
    · simp at hb
    · exact hps e hm hst b hb
  · exact hps e he hst b hb

private theorem files_inv_setFile {sB oB : ℕ} {fs : List (APAKEUserId × PwdFileEntry)}
    (hfs : ∀ e ∈ fs, e.2.salt.length ≤ sB ∧ e.2.rw.length ≤ oB)
    (u : APAKEUserId) (f : PwdFileEntry) (hf : f.salt.length ≤ sB ∧ f.rw.length ≤ oB) :
    ∀ e ∈ Cslib.ForMathlib.List.upsertAssoc u f fs,
      e.2.salt.length ≤ sB ∧ e.2.rw.length ≤ oB := fun e he => by
  rcases mem_upsertAssoc_cases he with rfl | hm
  · exact hf
  · exact hfs e hm

/-- `realLocalCleanParty` preserves `RealCleanInv`. -/
theorem realLocalCleanParty_preserves_inv {allowEnvCompromise : Bool}
    {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : APAKEInput) {st : RealLocalState}
    (h : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : Option (APAKEOutput (List Bool)) × RealLocalState}
    (hy : y ∈ (realLocalCleanParty allowEnvCompromise saltLen outLen κ C i x st).eval.support) :
    RealCleanInv saltLen outLen keyLen kcLen κ y.2 := by
  rcases h with ⟨hfs, hsp, hps, hro⟩
  have hpure : ∀ {o s'}, y ∈ (pure (o, s') : ProbComp _).eval.support →
      RealCleanInv saltLen outLen keyLen kcLen κ s' →
      RealCleanInv saltLen outLen keyLen kcLen κ y.2 := fun hy' hs' => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy'
    exact hy' ▸ hs'
  dsimp only [realLocalCleanParty] at hy
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
  · exact hpure hy ⟨hfs, hsp, hps, hro⟩
  · cases x with
    | storePwdFile uid pw =>
      dsimp only at hy
      by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at hy
      · cases hf : st.proto.getFile uid <;> rw [hf] at hy
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
          rcases hy with ⟨salt, hsalt, ⟨rw, ro'⟩, hm, rfl⟩
          obtain ⟨hrw, hro'⟩ := memoize_uniformBits_len hro hm
          exact ⟨files_inv_setFile hfs _ _
            ⟨(BitString.length_of_mem_support_uniformList hsalt).le, hrw⟩, hsp, hps, hro'⟩
        · exact hpure hy ⟨hfs, hsp, hps, hro⟩
      · exact hpure hy ⟨hfs, hsp, hps, hro⟩
    | compromiseFile uid =>
      dsimp only at hy
      cases hc : allowEnvCompromise && decide (i = 0) <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hy
      · exact hpure hy ⟨hfs, hsp, hps, hro⟩
      · cases hf : st.proto.getFile uid with
        | none =>
          rw [hf] at hy
          exact hpure hy ⟨hfs, hsp, hps, hro⟩
        | some f =>
          rw [hf] at hy
          exact hpure hy ⟨files_inv_setFile hfs uid { f with compromised := true }
            (hfs (uid, f) (List.mem_of_lookup_eq_some hf)), hsp, hps, hro⟩
    | serverSession sid uid =>
      dsimp only at hy
      repeat' split at hy
      all_goals first
        | exact hpure hy ⟨hfs, hsp, hps, hro⟩
        | exact hpure hy ⟨hfs, (fpakeOnInput_newSession_fresh hsp hps 0 _ _).1,
            (fpakeOnInput_newSession_fresh hsp hps 0 _ _).2, hro⟩
    | _ =>
      dsimp only at hy
      repeat' split at hy
      all_goals exact hpure hy ⟨hfs, hsp, hps, hro⟩

/-- `realLocalCleanOuterNet` preserves `RealCleanInv`. -/
theorem realLocalCleanOuterNet_preserves_inv {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (nq : PAKEtoAPAKENetQ) {st : RealLocalState}
    (h : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C nq st).eval.support) :
    RealCleanInv saltLen outLen keyLen kcLen κ y.2 := by
  rcases h with ⟨hfs, hsp, hps, hro⟩
  cases nq <;> dsimp only [realLocalCleanOuterNet] at hy <;> repeat' split at hy
  all_goals first
    | (simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
       subst hy
       exact ⟨hfs, hsp, hps, hro⟩)
    | (simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
         PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
       rcases hy with ⟨salt, hsalt, ⟨rw, ro'⟩, hm, rfl⟩
       obtain ⟨hrw, hro'⟩ := memoize_uniformBits_len hro hm
       exact ⟨files_inv_setFile hfs _ _
         ⟨(BitString.length_of_mem_support_uniformList hsalt).le, hrw⟩, hsp, hps, hro'⟩)
    | (simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
         PMF.mem_support_pure_iff] at hy
       rcases hy with ⟨⟨rw, ro'⟩, hm, rfl⟩
       obtain ⟨-, hro'⟩ := memoize_uniformBits_len hro hm
       obtain ⟨h1, h2⟩ := fpakeOnInput_newSession_fresh hsp hps 1 _ rw
       exact ⟨hfs, h1, h2, hro'⟩)

private theorem fpakeOnBackdoor_preserves_freshBundle {keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    (bq : PAKEBackQ PAKEKeyBundle) {pk : PAKEState PAKEKeyBundle} (hsp : pk.secParam = κ)
    (hps : ∀ e ∈ pk.sessions, e.2.status = .fresh → ∀ b, e.2.key = some b →
      b.key.length ≤ keyLen κ ∧ b.kcS.length ≤ kcLen κ ∧ b.kcC.length ≤ kcLen κ)
    {z : PAKEBackR × PAKEState PAKEKeyBundle}
    (hz : z ∈ (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq pk).eval.support) :
    z.2.secParam = κ ∧ ∀ e ∈ z.2.sessions, e.2.status = .fresh → ∀ b, e.2.key = some b →
      b.key.length ≤ keyLen κ ∧ b.kcS.length ≤ kcLen κ ∧ b.kcC.length ≤ kcLen κ := by
  refine ⟨(fpakeOnBackdoor_preserves_meta hz).1.trans hsp, fun e he hst b hb => ?_⟩
  cases bq with
  | listSessions | readSession _ _ =>
    simp only [fpakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    exact hps e (by rwa [hz] at he) hst b hb
  | testPwd sid p g =>
    simp only [fpakeOnBackdoor, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    repeat' split at he
    all_goals first
      | exact hps e he hst b hb
      | (rcases mem_upsertAssoc_cases he with rfl | hm
         · cases hst
         · exact hps e hm hst b hb)
  | newKey sid p c? =>
    dsimp only [fpakeOnBackdoor] at hz
    cases hr : pk.getRecord p sid with
    | none =>
      simp only [hr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      exact hps e (by rwa [hz] at he) hst b hb
    | some rec =>
      rw [hr] at hz
      dsimp only at hz
      cases hks : rec.key.isSome
      · simp only [hks, Bool.false_eq_true, ↓reduceIte] at hz
        split at hz
        · rename_i k hk
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
          subst hz
          rcases mem_upsertAssoc_cases he with rfl | hm
          · dsimp only at hst hb
            cases hb
            simp only [hst, PAKEState.freshPartnerKey] at hk
            repeat' split at hk
            all_goals first | cases hk | (
              rename_i hpr hcond
              exact hps _ (List.mem_of_lookup_eq_some hpr)
                (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1) _ hk)
          · exact hps e hm hst b hb
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hz
          rcases hz with ⟨k, hk, rfl⟩
          rcases mem_upsertAssoc_cases he with rfl | hm
          · cases hb
            obtain ⟨h1, h2, h3⟩ := lengths_of_mem_support_sampleKeyBundle (hsp ▸ hk)
            exact ⟨h1.le, h2.le, h3.le⟩
          · exact hps e hm hst b hb
      · simp only [hks, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
        exact hps e (by rwa [hz] at he) hst b hb

/-- `realLocalCleanSub` preserves `RealCleanInv`. -/
theorem realLocalCleanSub_preserves_inv {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    {st : RealLocalState} (h : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : PAKEtoAPAKELocalNetR × RealLocalState}
    (hy : y ∈ (realLocalCleanSub outLen keyLen kcLen κ C j sq st).eval.support) :
    RealCleanInv saltLen outLen keyLen kcLen κ y.2 := by
  rcases h with ⟨hfs, hsp, hps, hro⟩
  fin_cases j <;> rcases sq with ⟨i, x⟩ | bq <;> dsimp only [realLocalCleanSub] at hy
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    exact hy ▸ ⟨hfs, hsp, hps, hro⟩
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := fpakeOnBackdoor_preserves_freshBundle bq hsp hps hz
    exact ⟨hfs, h1, h2, hro⟩
  · split_ifs at hy
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨⟨_, ro'⟩, hm, rfl⟩
      exact ⟨hfs, hsp, hps, (memoize_uniformBits_len hro hm).2⟩
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      exact hy ▸ ⟨hfs, hsp, hps, hro⟩
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨⟨_, ro'⟩, hm, rfl⟩
    exact ⟨hfs, hsp, hps, (memoize_uniformBits_len hro hm).2⟩

/-- Sanitized flat real-world protocol proxy for the local `(fpakeBundle, froBits)`-hybrid
`PAKE-to-aPAKE` compiler. -/
@[expose] def pakeToApakeLocalClean (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    Protocol 2 APAKEInput (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR :=
  fun κ C =>
    { State := RealLocalState
      init := pure (realLocalInit κ C)
      handle := fun q st => match q with
        | .inl pq => ProbOracleComp.sample
            (realLocalCleanParty allowEnvCompromise saltLen outLen κ C pq.1 pq.2
              (cleanRealLocalState saltLen outLen keyLen kcLen κ st))
        | .inr nq => ProbOracleComp.sample
            (realLocalCleanNet saltLen outLen keyLen kcLen κ C nq
              (cleanRealLocalState saltLen outLen keyLen kcLen κ st)) }

/-- `pakeToApakeLocalClean` has the exact same evaluated `exec` output distribution as the composed
`(fpakeBundle, froBits)`-hybrid protocol for every adversary, corruption set, environment, security
parameter, and auxiliary input. -/
theorem eval_exec_pakeToApakeLocalClean_eq (allowEnvCompromise : Bool)
    (saltLen outLen keyLen kcLen : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen) A C Z κ z).eval =
      (exec (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen),
    exec_eq_exec_dummy (composeHetFamily _ _),
    eval_exec_pakeToApakeLocal_eq_runWith, exec_dummyAdversary]
  let P := pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen κ C
  let M := corruptRouter C P
  rw [Machine.eval_run_of_init_pure M _ (ProbComp.eval_pure (realLocalInit κ C : M.State))]
  refine (congrArg (PMF.map Prod.fst)
    (Machine.closeEval_runFrom M _ (realLocalInit κ C))).trans ?_
  have hstep : ∀ q (st : RealLocalState), RealCleanInv saltLen outLen keyLen kcLen κ st →
      Machine.closeEval ((M.handle q).run st) =
        realLocalStep allowEnvCompromise saltLen outLen keyLen kcLen κ C q st := by
    intro q st hs
    have hcl := cleanRealLocalState_eq_of_inv hs
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, sq⟩))
    · by_cases hi : i ∈ C
      · refine (congrArg (fun h => Machine.closeEval (h.run st))
          (corruptRouter_handle_inl_of_mem C P hi x)).trans ?_
        simp only [realLocalStep, realLocalStepParty, hi, ↓reduceIte]
        exact Machine.closeEval_pure (none, st)
      · refine (congrArg (fun h => Machine.closeEval (h.run st))
          (corruptRouter_handle_inl_of_notMem C P hi x)).trans ?_
        exact (Machine.closeEval_sample _).trans (by
          rw [hcl]
          exact eval_realLocalCleanParty _ _ _ _ _ i x st)
    · by_cases hi : i ∈ C
      · refine (closeEval_corruptRouter_inr_inl_mem C P hi x st).trans ?_
        refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
        simp only [hcl, realLocalCleanParty, hi, ↓reduceIte, realLocalStep]
        exact (congrArg (PMF.map _) (ProbComp.eval_pure (none, st))).trans (PMF.pure_map _ _)
      · exact closeEval_corruptRouter_inr_inl_notMem C P hi x st
    · refine (closeEval_corruptRouter_inr_inr C P (.outer nq) st).trans ?_
      refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
      change PMF.map (fun p : PAKEtoAPAKELocalNetR × RealLocalState =>
          ((Sum.inr p.1 : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), p.2))
        (realLocalCleanNet saltLen outLen keyLen kcLen κ C (.outer nq)
          (cleanRealLocalState saltLen outLen keyLen kcLen κ st)).eval = _
      simp only [hcl, realLocalCleanNet, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, realLocalStep, ← eval_realLocalCleanOuterNet]
      rfl
    · refine (closeEval_corruptRouter_inr_inr C P (.sub j sq) st).trans ?_
      refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
      rw [hcl]
      exact eval_realLocalCleanSub _ _ _ _ _ j sq st
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ id
    (RealCleanInv saltLen outLen keyLen kcLen κ) (fun q st hs a st' hm => ?_)
    (fun q st hs => (PMF.map_id _).trans (hstep q st hs)) _ (realLocalInit κ C)
    ⟨by simp [realLocalInit], rfl, by simp [realLocalInit], by simp [realLocalInit]⟩
  rw [hstep q st hs] at hm
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, sq⟩))
  · rw [realLocalStep, ← eval_realLocalCleanParty] at hm
    exact realLocalCleanParty_preserves_inv i x hs hm
  · simp only [realLocalStep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ hs
  · rw [realLocalStep, ← eval_realLocalCleanOuterNet, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨_, _⟩, h₁, heq⟩
    exact (Prod.mk.inj heq).2 ▸ realLocalCleanOuterNet_preserves_inv nq hs h₁
  · rw [realLocalStep, ← eval_realLocalCleanSub, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨_, _⟩, h₁, heq⟩
    exact (Prod.mk.inj heq).2 ▸ realLocalCleanSub_preserves_inv j sq hs h₁

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
