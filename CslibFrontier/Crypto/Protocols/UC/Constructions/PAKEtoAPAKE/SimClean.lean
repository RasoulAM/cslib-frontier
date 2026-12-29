/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReserveCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Sanitized `PAKE-to-aPAKE` Simulator and State Codec

Because `PPTCertificate.preserve` quantifies over every `PAKEtoAPAKESimState` (including
unreachable states with `secParam ≠ κ` or oversized simulated password-file `(salt, rw)` entries),
this module defines the sanitized simulator `pakeToApakeSimClean`, which resets `secParam := κ` and
clamps stored `files` entries to `(saltLen κ, outLen κ)` before running `pakeToApakeSim`.

* On all reachable states (`SimCleanInv`), `cleanSimState` is the identity, yielding exact
  output-law equality `eval_exec_pakeToApakeSimClean_eq` against `pakeToApakeSim` for **every**
  ideal protocol `F`.
* `encSimState`, `decSimState`, and `simReserve` encode `PAKEtoAPAKESimState` with a unary reserve
  of `8 * cl.uid.raw.length` on each `.fresh` simulated client session, paying for the one-shot
  copy of `cl.uid` into `files` when `simHandlePakeBackdoor` runs `testPwd sid 1` under
  `serverCorrupt = true` and transitions `cl.pakeStatus` out of `.fresh`.

Companion modules `SimGrowth.lean` and `SimCertificate.lean` prove the additive reserve-growth
bounds, `IsOraclePPTOn` transition certificates, `pakeToApakeSimClean_isPPT`, and
`isPPT_compSim_pakeToApakeSimClean`. Library infrastructure (no cited result) for this library's
word-port UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanSimState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.SimCleanInv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSimClean`: sanitized simulator and invariant.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encSimState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.decSimState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simReserve`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simResLen`: simulator state encoding, total decoder, unary
  reserve, and reserve-encoded bit length.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.cleanSimState_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.flushServerKeys_fields`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simEnsureFile_post`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simEnsureServer_post`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_exec_pakeToApakeSimClean_eq`: invariant, helper
  postconditions, and exact execution equality with `pakeToApakeSim`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_encSimState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_encSimSessTuple`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_cleanSimState_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_addPakeKey_le`: encoded-length identities and basic
  growth bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (assocWeightSum lookup_upsertAssoc mem_upsertAssoc_cases)

/-! ### 1. Sanitization, invariant, and exact execution equality -/

/-- Sanitize a `PAKEtoAPAKESimState` by setting `secParam := κ` and clamping every simulated file's
`(salt, rw)` to `(saltLen κ, outLen κ)`. -/
@[expose] def cleanSimState (saltLen outLen : ℕ → ℕ) (κ : ℕ) (s : PAKEtoAPAKESimState) :
    PAKEtoAPAKESimState :=
  { s with
    secParam := κ
    files := s.files.map fun e =>
      (e.1, { salt := clampWord (saltLen κ) e.2.salt, rw := clampWord (outLen κ) e.2.rw }) }

/-- Reachable-state invariant of `pakeToApakeSim` at security parameter `κ`. -/
@[expose] def SimCleanInv (saltLen outLen : ℕ → ℕ) (κ : ℕ) (s : PAKEtoAPAKESimState) : Prop :=
  s.secParam = κ ∧ ∀ e ∈ s.files, e.2.salt.length ≤ saltLen κ ∧ e.2.rw.length ≤ outLen κ

/-- `cleanSimState` always satisfies `SimCleanInv`. -/
theorem cleanSimState_inv (saltLen outLen : ℕ → ℕ) (κ : ℕ) (s : PAKEtoAPAKESimState) :
    SimCleanInv saltLen outLen κ (cleanSimState saltLen outLen κ s) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨⟨_, f⟩, -, rfl⟩ := List.mem_map.mp he
  exact ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩

private theorem cleanSimState_eq_of_inv {saltLen outLen : ℕ → ℕ} {κ : ℕ} {s : PAKEtoAPAKESimState}
    (h : SimCleanInv saltLen outLen κ s) : cleanSimState saltLen outLen κ s = s := by
  rcases s with ⟨sp, sc, cc, fs, ro, ss, cs, po⟩
  obtain ⟨rfl, hfs⟩ := h
  simp only [cleanSimState, PAKEtoAPAKESimState.mk.injEq, true_and, and_true]
  refine (List.map_congr_left fun ⟨u, f⟩ hf => ?_).trans (List.map_id _)
  obtain ⟨hs, hrw⟩ := hfs _ hf
  rcases f with ⟨sa, rw⟩
  simp only [clampWord_of_le hs, clampWord_of_le hrw, id_eq]

/-- Sanitized dummy-adversary simulator wrapping `pakeToApakeSim` with `cleanSimState`. -/
@[expose] def pakeToApakeSimClean (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) :=
  fun κ C =>
    { State := PAKEtoAPAKESimState
      init := (pakeToApakeSim saltLen outLen keyLen kcLen κ C).init
      handle := fun q s =>
        ((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle q).run
          (cleanSimState saltLen outLen κ s) }

/-- `flushServerKeys` modifies only `pakeOrder`, leaving `secParam`, `files`, `roCache`,
`serverSessions`, and `clientSessions` unchanged. -/
theorem flushServerKeys_fields (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).secParam = s.secParam ∧
    (s.flushServerKeys views).files = s.files ∧
    (s.flushServerKeys views).roCache = s.roCache ∧
    (s.flushServerKeys views).serverSessions = s.serverSessions ∧
    (s.flushServerKeys views).clientSessions = s.clientSessions := by
  induction views generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons e t ih =>
    dsimp only [PAKEtoAPAKESimState.flushServerKeys, List.foldl_cons,
      PAKEtoAPAKESimState.addPakeKey]
    split_ifs <;> exact ih _

/-- Postcondition of `simEnsureFile`: preserves `SimCleanInv`, `serverSessions`, and
`clientSessions`, and bounds any returned file's `(salt, rw)` lengths. -/
theorem simEnsureFile_post {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    (uid : APAKEUserId) {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {y : Option SimFileRec × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s)) :
    SimCleanInv saltLen outLen κ y.2 ∧
      y.2.serverSessions = s.serverSessions ∧ y.2.clientSessions = s.clientSessions ∧
      (∀ f, y.1 = some f → f.salt.length ≤ saltLen κ ∧ f.rw.length ≤ outLen κ) := by
  dsimp only [simEnsureFile] at hy
  cases hf : s.getFile uid with
  | some f =>
    rw [hf] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨hs, rfl, rfl, fun _ h => Option.some.inj h ▸ hs.2 _ (List.mem_of_lookup_eq_some hf)⟩
  | none =>
    rw [hf] at hy
    obtain ⟨_, -, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    split at hy
    · obtain ⟨sa, hsa, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain ⟨rw, hrw, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      change sa ∈ OracleComp.support (ProbOracleComp.sample _) at hsa
      change rw ∈ OracleComp.support (ProbOracleComp.sample _) at hrw
      rw [ProbOracleComp.support_sample, BitString.eval_uniformBits, hs.1] at hsa hrw
      have hlen : sa.length ≤ saltLen κ ∧ rw.length ≤ outLen κ :=
        ⟨(BitString.length_of_mem_support_uniformList hsa).le,
          (BitString.length_of_mem_support_uniformList hrw).le⟩
      refine ⟨⟨hs.1, fun e he => ?_⟩, rfl, rfl, fun _ h => Option.some.inj h ▸ hlen⟩
      rcases mem_upsertAssoc_cases he with rfl | hm
      · exact hlen
      · exact hs.2 e hm
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact ⟨hs, rfl, rfl, fun _ h => nomatch h⟩

/-- Postcondition of `simEnsureServer`: preserves `SimCleanInv` and `clientSessions`, and any
returned server record is stored at `sid`. -/
theorem simEnsureServer_post {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    (sid : PAKESessionId) {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {y : Option SimServerRec × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s)) :
    SimCleanInv saltLen outLen κ y.2 ∧ y.2.clientSessions = s.clientSessions ∧
      (∀ r, y.1 = some r → y.2.getServer sid = some r) := by
  dsimp only [simEnsureServer] at hy
  cases hsc : s.serverCorrupt
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hy
    cases hgs : s.getServer sid with
    | some r =>
      rw [hgs] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact ⟨hs, rfl, fun _ h => Option.some.inj h ▸ hgs⟩
    | none =>
      rw [hgs] at hy
      obtain ⟨_, -, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      split at hy
      · rename_i views
        obtain ⟨hsp, hfs, -, -, hcs⟩ := flushServerKeys_fields s views
        have hs₀ : SimCleanInv saltLen outLen κ (s.flushServerKeys views) :=
          ⟨hsp.trans hs.1, hfs.symm ▸ hs.2⟩
        split at hy
        · obtain ⟨⟨mf, s₁⟩, h₁, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          obtain ⟨hi₁, -, hc₁, -⟩ := simEnsureFile_post _ hs₀ h₁
          refine ⟨hi₁, hc₁.trans hcs, fun r hr => ?_⟩
          cases hr
          simp [PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.setServer, lookup_upsertAssoc]
        · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          exact ⟨hs₀, hcs, fun _ h => nomatch h⟩
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact ⟨hs, rfl, fun _ h => nomatch h⟩
  · simp only [hsc, ↓reduceIte] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨hs, rfl, fun _ h => nomatch h⟩

private theorem simInv_flush {saltLen outLen : ℕ → ℕ} {κ : ℕ} {s : PAKEtoAPAKESimState}
    (hs : SimCleanInv saltLen outLen κ s) (vs : List (PAKESessionKey × APAKESessionView)) :
    SimCleanInv saltLen outLen κ (s.flushServerKeys vs) := by
  obtain ⟨hsp, hfs, -⟩ := flushServerKeys_fields s vs
  exact ⟨hsp.trans hs.1, hfs.symm ▸ hs.2⟩

private theorem simHandleOuterNet_preserves_inv {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    (nq : PAKEtoAPAKENetQ)
    {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {z : PAKEtoAPAKENetR × PAKEtoAPAKESimState}
    (hz : z ∈ OracleComp.support
      (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s)) :
    SimCleanInv saltLen outLen κ z.2 := by
  cases nq <;> dsimp only [simHandleOuterNet] at hz
  · repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
  · split_ifs at hz
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      exact OracleComp.eq_of_mem_supportWith_pure hz ▸ (simEnsureFile_post _ hs hw).1
    · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
  · split_ifs at hz
    · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      exact OracleComp.eq_of_mem_supportWith_pure hz ▸ (simEnsureServer_post _ hs hw).1
  · repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    all_goals obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    all_goals first
      | exact hs
      | exact simInv_flush hs _
      | (dsimp only [PAKEtoAPAKESimState.addPakeKey]
         split_ifs <;> exact simInv_flush hs _)
  · split_ifs at hz
    · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      exact OracleComp.eq_of_mem_supportWith_pure hz ▸ (simEnsureServer_post _ hs hw).1
  · split_ifs at hz <;> exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
  · repeat' split at hz
    all_goals first
      | exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
      | (obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
         exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs)
      | (obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
         obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
         exact OracleComp.eq_of_mem_supportWith_pure hz ▸
           (simEnsureServer_post _ (s := s.setClient _ _) hs hw).1)
  · split_ifs at hz
    · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      have hi := (simEnsureServer_post _ hs hw).1
      repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hi

private theorem simHandlePakeBackdoor_preserves_inv {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    (bq : PAKEBackQ PAKEKeyBundle) {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {z : PAKEBackR × PAKEtoAPAKESimState}
    (hz : z ∈ OracleComp.support (simHandlePakeBackdoor saltLen outLen keyLen kcLen
      (fun q => ProbOracleComp.query q)
      (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache)) bq s)) :
    SimCleanInv saltLen outLen κ z.2 := by
  cases bq <;> dsimp only [simHandlePakeBackdoor, simSyncServerOrder] at hz
  · obtain ⟨s₁, hs₁, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨_, -, hs₁⟩ := OracleComp.mem_supportWith_bind_iff.mp hs₁
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hs₁
    dsimp only
    split <;> first | exact simInv_flush hs _ | exact hs
  · split_ifs at hz
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      exact OracleComp.eq_of_mem_supportWith_pure hz ▸ (simEnsureServer_post _ hs hw).1
    · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
  · rename_i sid p _
    by_cases hp : p = 0 <;> simp only [hp, ↓reduceIte] at hz
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      have hi := (simEnsureServer_post _ hs hw).1
      repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hi
    · cases hgc : s.getClient sid <;> rw [hgc] at hz <;> dsimp only at hz
      · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
      · rename_i cl
        cases hgd : cl.pakeStatus == .fresh && cl.pakeBundle.isNone <;>
          simp only [hgd, Bool.false_eq_true, ↓reduceIte] at hz
        · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
        · cases hsc : s.serverCorrupt <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hz
          · repeat' first
              | split at hz
              | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
            all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
          · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
            have hi := (simEnsureFile_post _ hs hw).1
            repeat' first
              | split at hz
              | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
            all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hi
  · split_ifs at hz
    · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      have hi := (simEnsureServer_post _ hs hw).1
      repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hi
    · repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs

private theorem pakeToApakeSim_preserves_inv {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)}
    (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {y : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle q).run s)) :
    SimCleanInv saltLen outLen κ y.2 := by
  have hro : ∀ hq {z}, z ∈ OracleComp.support (simEvalLocalRO saltLen outLen hq s) →
      SimCleanInv saltLen outLen κ z.2 := fun hq {z} hz => by
    dsimp only [simEvalLocalRO] at hz
    cases hlk : s.roCache.lookup hq <;> rw [hlk] at hz <;> dsimp only at hz
    · split_ifs at hz
      · obtain ⟨w, hw, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
        have hi := (simEnsureFile_post _ hs hw).1
        repeat' first | split at hz | obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
        all_goals exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hi
      · obtain ⟨_, -, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
        exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
    · exact OracleComp.eq_of_mem_supportWith_pure hz ▸ hs
  rcases q with _ | (nq | ⟨j, sq⟩)
  · exact OracleComp.eq_of_mem_supportWith_pure hy ▸ hs
  · obtain ⟨z, hz, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    exact OracleComp.eq_of_mem_supportWith_pure hy ▸ simHandleOuterNet_preserves_inv nq hs hz
  · fin_cases j <;> rcases sq with ⟨i, x⟩ | bq <;> dsimp only [pakeToApakeSim, StateT.run] at hy
    · exact OracleComp.eq_of_mem_supportWith_pure hy ▸ hs
    · obtain ⟨z, hz, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      exact OracleComp.eq_of_mem_supportWith_pure hy ▸ simHandlePakeBackdoor_preserves_inv bq hs hz
    · split_ifs at hy
      · obtain ⟨z, hz, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        exact OracleComp.eq_of_mem_supportWith_pure hy ▸ hro x hz
      · exact OracleComp.eq_of_mem_supportWith_pure hy ▸ hs
    · obtain ⟨z, hz, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      exact OracleComp.eq_of_mem_supportWith_pure hy ▸ hro bq hz

/-- `pakeToApakeSimClean` induces the exact same evaluated `exec` output distribution as
`pakeToApakeSim` against **every** ideal protocol `F`. -/
theorem eval_exec_pakeToApakeSimClean_eq (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (F : Protocol 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (exec F (pakeToApakeSimClean saltLen outLen keyLen kcLen) C Z κ z).eval =
      (exec F (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z).eval := by
  let S₁ := pakeToApakeSimClean saltLen outLen keyLen kcLen
  let S₂ := pakeToApakeSim saltLen outLen keyLen kcLen
  let M₁ := execMachine F S₁ κ C
  let M₂ := execMachine F S₂ κ C
  change (M₁.run (Z κ z)).eval = (M₂.run (Z κ z)).eval
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  change M₁.init.eval.bind _ = M₁.init.eval.bind _
  refine PMF.bind_congr_on_support M₁.init.eval _ _ fun st₀ hst₀ => ?_
  have hs₀ : SimCleanInv saltLen outLen κ st₀.1 := by
    let sInit : PAKEtoAPAKESimState :=
      ⟨κ, decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C), [], [], [], [], []⟩
    have h1 : (st₀.1 : PAKEtoAPAKESimState) = sInit :=
      (PMF.mem_support_pure_iff sInit _).mp
        (Eq.mp (congrArg (fun p : PMF PAKEtoAPAKESimState => st₀.1 ∈ p.support)
          (ProbComp.eval_pure sInit)) (mem_support_execMachine_init hst₀).1)
    exact h1 ▸ ⟨rfl, by simp [sInit]⟩
  refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom M₁ _ st₀)).trans
    (Eq.trans ?_ (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom M₂ _ st₀)).symm)
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ id
    (fun st : M₁.State => SimCleanInv saltLen outLen κ st.1)
    (fun q st hs a st' hm => ?_) (fun q st hs => (PMF.map_id _).trans ?_) (Z κ z) st₀ hs₀
  · rcases q with ⟨i, x⟩ | aq
    · by_cases hi : i ∈ C
      · rw [show M₁.handle (.inl (i, x)) = pure none from
          execMachine_handle_inl_of_mem F S₁ κ C hi x, StateT.run_pure, Machine.closeEval_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hm.2 ▸ hs
      · rw [execMachine_handle_inl_of_notMem F S₁ κ C hi x st, Machine.closeEval_map,
          PMF.mem_support_map_iff] at hm
        rcases hm with ⟨⟨_, _⟩, -, heq⟩
        exact (Prod.mk.inj heq).2 ▸ hs
    · rw [execMachine_handle_inr F S₁ κ C aq st, Machine.closeEval_map, closeEval_runFrom_liftNet,
        PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨⟨_, _⟩, _⟩, hrun, heq⟩
      have hsup := ProbOracleComp.mem_support_of_mem _ hrun
      change _ ∈ OracleComp.support
        (((S₂ κ C).handle aq).run (cleanSimState saltLen outLen κ st.1)) at hsup
      rw [cleanSimState_eq_of_inv hs] at hsup
      exact (Prod.mk.inj heq).2 ▸ pakeToApakeSim_preserves_inv aq hs hsup
  · rcases q with ⟨i, x⟩ | aq
    · by_cases hi : i ∈ C
      · exact congrArg (fun h => Machine.closeEval (h.run st))
          ((execMachine_handle_inl_of_mem F S₁ κ C hi x).trans
            (execMachine_handle_inl_of_mem F S₂ κ C hi x).symm)
      · exact congrArg Machine.closeEval
          ((execMachine_handle_inl_of_notMem F S₁ κ C hi x st).trans
            (execMachine_handle_inl_of_notMem F S₂ κ C hi x st).symm)
    · refine congrArg Machine.closeEval ((execMachine_handle_inr F S₁ κ C aq st).trans
        (Eq.trans ?_ (execMachine_handle_inr F S₂ κ C aq st).symm))
      have hh : ((S₁ κ C).handle aq).run st.1 = ((S₂ κ C).handle aq).run st.1 := by
        change ((S₂ κ C).handle aq).run (cleanSimState saltLen outLen κ st.1) = _
        rw [cleanSimState_eq_of_inv hs]
      rw [hh]
      rfl

/-! ### 2. Simulator state encoding, decoder, and unary reserve -/

/-- Equivalence unpacking `SimFileRec` into `(salt, rw)`. -/
@[expose] port_equiv simFileRecEquiv : SimFileRec ≃ List Bool × List Bool where
  | ⟨salt, rw⟩ <=> (salt, rw)

/-- Framed pair encoding of `SimFileRec`. -/
abbrev encSimFileRec : SimFileRec ↪ List Bool :=
  simFileRecEquiv.toEmbedding.trans (encProd encBits encBits)

private def decSimFileRec : Decoder encSimFileRec :=
  (Decoder.bits.pair Decoder.bits).mapEquiv simFileRecEquiv

/-- Framed tuple encoding shared by the unpacked `SimServerRec` and `SimClientRec` fields. -/
abbrev encSimSessTuple :
    APAKEUserId × List Bool × PAKEStatus × Option PAKEKeyBundle × Bool ↪ List Bool :=
  encProd encAPAKEUserId (encProd encBits (encProd encPAKEStatus (encProd encOptBundle encBool)))

private def decSimSessTuple : Decoder encSimSessTuple :=
  decAPAKEUserId.pair (Decoder.bits.pair
    (decPAKEStatus.pair ((Decoder.option decPAKEKeyBundle).pair Decoder.bool)))

/-- Equivalence unpacking `SimServerRec` in field order. -/
@[expose] port_equiv simServerRecEquiv :
    SimServerRec ≃ APAKEUserId × List Bool × PAKEStatus × Option PAKEKeyBundle × Bool where
  | ⟨u, sa, st, b, c⟩ <=> (u, sa, st, b, c)

/-- Framed tuple encoding of `SimServerRec`. -/
abbrev encSimServerRec : SimServerRec ↪ List Bool :=
  simServerRecEquiv.toEmbedding.trans encSimSessTuple

private def decSimServerRec : Decoder encSimServerRec :=
  decSimSessTuple.mapEquiv simServerRecEquiv

/-- Equivalence unpacking `SimClientRec` in field order. -/
@[expose] port_equiv simClientRecEquiv :
    SimClientRec ≃ APAKEUserId × List Bool × PAKEStatus × Option PAKEKeyBundle × Bool where
  | ⟨u, sa, st, b, c⟩ <=> (u, sa, st, b, c)

/-- Framed tuple encoding of `SimClientRec`. -/
abbrev encSimClientRec : SimClientRec ↪ List Bool :=
  simClientRecEquiv.toEmbedding.trans encSimSessTuple

private def decSimClientRec : Decoder encSimClientRec :=
  decSimSessTuple.mapEquiv simClientRecEquiv

/-- Framed association-list encoding of `PAKEtoAPAKESimState.files`. -/
abbrev encSimFiles : List (APAKEUserId × SimFileRec) ↪ List Bool :=
  encList (encProd encAPAKEUserId encSimFileRec)

/-- Framed association-list encoding of `PAKEtoAPAKESimState.serverSessions`. -/
abbrev encSimServers : List (PAKESessionId × SimServerRec) ↪ List Bool :=
  encList (encProd encPAKESessionId encSimServerRec)

/-- Framed association-list encoding of `PAKEtoAPAKESimState.clientSessions`. -/
abbrev encSimClients : List (PAKESessionId × SimClientRec) ↪ List Bool :=
  encList (encProd encPAKESessionId encSimClientRec)

/-- Framed list encoding of `PAKEtoAPAKESimState.pakeOrder`. -/
abbrev encSimPakeOrder : List PAKESessionKey ↪ List Bool := encList encPAKESessionKey

/-- Equivalence unpacking `PAKEtoAPAKESimState` in field order. -/
@[expose] port_equiv simStateEquiv :
    PAKEtoAPAKESimState ≃
      ℕ × Bool × Bool × List (APAKEUserId × SimFileRec) ×
        List (PAKEtoAPAKEHashQuery × List Bool) × List (PAKESessionId × SimServerRec) ×
        List (PAKESessionId × SimClientRec) × List PAKESessionKey where
  | ⟨sp, sc, cc, fs, ro, ss, cs, po⟩ <=> (sp, sc, cc, fs, ro, ss, cs, po)

/-- Framed tuple encoding of the unpacked `PAKEtoAPAKESimState` fields. -/
abbrev encSimStateTuple :
    ℕ × Bool × Bool × List (APAKEUserId × SimFileRec) ×
      List (PAKEtoAPAKEHashQuery × List Bool) × List (PAKESessionId × SimServerRec) ×
      List (PAKESessionId × SimClientRec) × List PAKESessionKey ↪ List Bool :=
  encProd encUnary (encProd encBool (encProd encBool (encProd encSimFiles
    (encProd encPAKEtoAPAKEROCache (encProd encSimServers
      (encProd encSimClients encSimPakeOrder))))))

/-- Framed tuple encoding of `PAKEtoAPAKESimState` (`secParam` in unary). -/
abbrev encSimState : PAKEtoAPAKESimState ↪ List Bool :=
  simStateEquiv.toEmbedding.trans encSimStateTuple

/-- Total decoder for `encSimState`. -/
def decSimState : Decoder encSimState :=
  (Decoder.unary.pair (Decoder.bool.pair (Decoder.bool.pair
    ((Decoder.list (decAPAKEUserId.pair decSimFileRec)).pair
      ((Decoder.list (decPAKEtoAPAKEHashQuery.pair Decoder.bits)).pair
        ((Decoder.list (decPAKESessionId.pair decSimServerRec)).pair
          ((Decoder.list (decPAKESessionId.pair decSimClientRec)).pair
            (Decoder.list decPAKESessionKey)))))))).mapEquiv simStateEquiv

/-- Unary reserve potential of `PAKEtoAPAKESimState`: `8` bits per `uid` bit of each `.fresh`
client session, paying for the one-shot copy of `cl.uid` into `files` on `testPwd sid 1`. -/
@[expose] def simReserve (s : PAKEtoAPAKESimState) : ℕ :=
  8 * assocWeightSum
    (fun _ cl => if cl.pakeStatus == .fresh then cl.uid.raw.length else 0) s.clientSessions

/-- Reserve-encoded bit length of a `PAKEtoAPAKESimState`. -/
abbrev simResLen (s : PAKEtoAPAKESimState) : ℕ :=
  (encWithReserve encSimState simReserve s).length

/-- Exact encoded length of `encSimState s`. -/
theorem length_encSimState (s : PAKEtoAPAKESimState) :
    (encSimState s).length =
      2 * s.secParam + 2 * (encSimFiles s.files).length +
        2 * (encPAKEtoAPAKEROCache s.roCache).length +
        2 * (encSimServers s.serverSessions).length +
        2 * (encSimClients s.clientSessions).length +
        (encSimPakeOrder s.pakeOrder).length + 11 := by
  change (encSimStateTuple (s.secParam, s.serverCorrupt, s.clientCorrupt, s.files,
    s.roCache, s.serverSessions, s.clientSessions, s.pakeOrder)).length = _
  enc_len

/-- Exact encoded length of `encSimSessTuple (u, sa, st, b, c)`. -/
theorem length_encSimSessTuple (u : APAKEUserId) (sa : List Bool) (st : PAKEStatus)
    (b : Option PAKEKeyBundle) (c : Bool) :
    (encSimSessTuple (u, sa, st, b, c)).length =
      2 * u.raw.length + 2 * sa.length + 2 * (encPAKEStatus st).length +
        2 * (encOptBundle b).length + 5 := by
  have hu : (encAPAKEUserId u).length = u.raw.length := rfl
  enc_len

/-- `cleanSimState` increases `simResLen` by at most `2 * κ`. -/
theorem length_cleanSimState_le (saltLen outLen : ℕ → ℕ) (κ : ℕ) (s : PAKEtoAPAKESimState) :
    simResLen (cleanSimState saltLen outLen κ s) ≤ simResLen s + 2 * κ := by
  have hfs : (encSimFiles (cleanSimState saltLen outLen κ s).files).length ≤
      (encSimFiles s.files).length :=
    length_encList_map_le _ _ fun ⟨u, f⟩ _ => by
      have h1 := length_clampWord_le_self (saltLen κ) f.salt
      have h2 := length_clampWord_le_self (outLen κ) f.rw
      change (encProd encAPAKEUserId (encProd encBits encBits)
        (u, (clampWord (saltLen κ) f.salt, clampWord (outLen κ) f.rw))).length ≤
        (encProd encAPAKEUserId (encProd encBits encBits) (u, (f.salt, f.rw))).length
      enc_len
  have hres : simReserve (cleanSimState saltLen outLen κ s) = simReserve s := rfl
  simp only [simResLen, length_encWithReserve, hres, length_encSimState]
  dsimp only [cleanSimState] at hfs ⊢
  omega

/-- Appending one key via `addPakeKey` increases `encSimState` by at most
`2 * |encPAKESessionKey k| + 1`. -/
theorem length_addPakeKey_le (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (encSimState (s.addPakeKey k)).length ≤
      (encSimState s).length + (2 * (encPAKESessionKey k).length + 1) := by
  dsimp only [PAKEtoAPAKESimState.addPakeKey]
  split_ifs
  · exact Nat.le_add_right _ _
  · have ha := length_encList_append_singleton encPAKESessionKey s.pakeOrder k
    simp only [length_encSimState, encSimPakeOrder] at ha ⊢
    omega

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
