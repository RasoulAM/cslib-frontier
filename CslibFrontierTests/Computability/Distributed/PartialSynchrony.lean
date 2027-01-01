/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.PartialSynchrony.Liveness

/-! Partial-synchrony consensus (checked as a `module` client with ordinary imports):
`decide`-checked 3-view `Fin 4, t = 1` execution of `byzQuorumProtocol` with pre-GST Byzantine
leader equivocation in view `0`, pre-GST split lock and timeout in view `1`, and unanimous decision
at `GST = 12` in view `2`, together with a `decide`-checked 2-view `Fin 3, t = 1` execution of
`omissionQuorumProtocol`. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.PartialSynchrony

open Cslib.Distributed Cslib.Distributed.PartialSynchrony

/-! ### `Fin 4, t = 1` multi-view Byzantine trace: equivocation, split lock, post-GST decision -/

/-- Round-robin `byzQuorumProtocol` instance on `Fin 4` against `t = 1` Byzantine fault. -/
def fin4ByzProto : PartialSyncProtocol (Fin 4) Bool (ByzViewState Bool) (ByzViewMsg Bool) :=
  byzQuorumProtocol (Fin 4) Bool (List.finRange 4) (rotatingCoordinator (List.finRange 4) 0) 1

/-- Initial inputs on `Fin 4`: `0, 1 ↦ false`, `2, 3 ↦ true`. -/
def fin4Inputs : Fin 4 → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true

/-- Adversarial pre-GST delivery schedule with `GST = 12` (start of view `2`):
* View `0` (`r = 0..5`): delivers in subrounds `0..3` and drops all messages in subrounds `4..5`.
* View `1` (`r = 6..11`): delivers in subrounds `0..3`, delivers only to process `1` in subround `4`
  (`r = 10`, creating a split lock at `1` while `2, 3` time out unlocked), and drops subround `5`.
* View `2` onward (`r ≥ 12`): `GST` holds and all messages are delivered. -/
def fin4Deliver (r : ℕ) (_j i : Fin 4) : Bool :=
  if r < 4 then true
  else if r < 6 then false
  else if r < 10 then true
  else if r = 10 then decide (i = 1)
  else if r = 11 then false
  else true

/-- Equivocating Byzantine adversary controlled by faulty process `0`:
* Round `0`: sends `.rawStatus false []` to all processes so both `false` and `true` appear twice.
* Round `2` (view `0` proposal, `leader 0 = 0`): equivocates—proposes `true` to `{1, 2}` and
  `false` to `{3}`.
* Round `3` (view `0` echo): equivocates—sends `.echo 0 true` to `1` and `.echo 0 false` to `3`.
* Rounds `12..17` (view `2`, post-GST): attempts to disrupt consensus by sending conflicting
  `false` messages. -/
def fin4ByzAdv (r : ℕ) (_j i : Fin 4) : Option (ByzViewMsg Bool) :=
  if r = 0 then some (.rawStatus false [])
  else if r = 2 then
    if i = 3 then some (.propose 0 ⟨false, none⟩) else some (.propose 0 ⟨true, none⟩)
  else if r = 3 then
    if i = 1 then some (.echo 0 true)
    else if i = 3 then some (.echo 0 false)
    else none
  else if 12 ≤ r then some (.echo 2 false)
  else none

-- `fin4Deliver` satisfies `IsGST` starting at round `12` (view `2`).
theorem fin4Deliver_isGST : IsGST fin4Deliver ({0} : Finset (Fin 4)) 12 := by
  intro r hr _ _ _ _
  have h1 : ¬ r < 4 := by omega
  have h2 : ¬ r < 6 := by omega
  have h3 : ¬ r < 10 := by omega
  have h4 : r ≠ 10 := by omega
  have h5 : r ≠ 11 := by omega
  simp only [fin4Deliver, h1, h2, h3, h4, h5, ↓reduceIte]

-- View `0` (pre-GST): Byzantine coordinator `0` equivocates (`true` accepted by `1, 2` and `false`
-- accepted by `3`), `1` records a Stage-2 vote `⟨0, true⟩` while `prevoteQuorum_unique` blocks `3`
-- from voting `false`, and pre-GST drops leave everyone unlocked and undecided at round `6`.
example :
    let st := fin4ByzProto.byzantineState {0} fin4Deliver fin4ByzAdv fin4Inputs
    (st 3 1).myEcho = some true ∧
    (st 3 2).myEcho = some true ∧
    (st 3 3).myEcho = some false ∧
    (st 4 1).votedViews = [⟨0, true⟩] ∧
    (st 4 3).myVote = none ∧
    (∀ i : Fin 4, i ≠ 0 → (st 6 i).locked = none ∧ (st 6 i).decided = none) := by
  decide

-- View `1` (pre-GST): honest coordinator `1` runs under partial omissions, causing `1` to acquire a
-- lock `⟨1, true⟩` while `2` and `3` time out unlocked (`locked = none`), and nobody decides yet.
example :
    let st := fin4ByzProto.byzantineState {0} fin4Deliver fin4ByzAdv fin4Inputs
    (st 12 1).locked = some ⟨1, true⟩ ∧
    (st 12 2).locked = none ∧
    (st 12 3).locked = none ∧
    (∀ i : Fin 4, i ≠ 0 → (st 12 i).decided = none) := by
  decide

-- View `2` (`GST = 12`): unlocked honest coordinator `2` relays view `1`'s certified lock via the
-- 2-round unauthenticated status amplification, and all correct processes `{1, 2, 3}` unanimously
-- decide `some true` at round `18`.
example :
    ∀ i : Fin 4, i ≠ 0 →
      fin4ByzProto.byzantineDecision {0} fin4Deliver fin4ByzAdv fin4Inputs 18 i = some true := by
  decide

/-! ### `Fin 3, t = 1` general-omission trace (`2 * t < 3`) -/

/-- Round-robin `omissionQuorumProtocol` instance on `Fin 3` against `t = 1` omission fault. -/
def fin3OmissionProto :
    PartialSyncProtocol (Fin 3) Bool (OmissionViewState Bool) (OmissionViewMsg Bool) :=
  omissionQuorumProtocol (Fin 3) Bool (List.finRange 3) (rotatingCoordinator (List.finRange 3) 0) 1

/-- Schedule on `Fin 3` where crashed process `0` omits all messages in view `0` (`leader 0 = 0`),
and `GST = 3` (view `1`, `leader 1 = 1`) delivers among correct `{1, 2}`. -/
def fin3OmissionDeliver (r : ℕ) (j i : Fin 3) : Bool :=
  decide (3 ≤ r ∧ j ≠ 0 ∧ i ≠ 0)

example :
    let dec := fin3OmissionProto.omissionDecision fin3OmissionDeliver (fun i => decide (i = 1))
    dec 3 1 = none ∧ dec 3 2 = none ∧ dec 6 1 = some true ∧ dec 6 2 = some true := by
  decide

/-! ### `Fin 2, t = 1` `IsGST` vs. round-0 crash separation -/

/-- Alternating schedule on `Fin 2` with `F = {1}`, `gst = 0`: faulty process `1` alternates
sending/omitting to `0` (`r % 2 = 0`) and drops messages from `0`. -/
def altFin2Deliver (r : ℕ) (j i : Fin 2) : Bool :=
  if j = 1 ∧ i = 0 then decide (r % 2 = 0)
  else if j = 0 ∧ i = 1 then false
  else true

/-- Negative witness: `altFin2Deliver` satisfies `IsGST _ {1} 0` yet is neither fail-stop/crash
(sender `1` resumes at round `2`) nor send-omission-only (correct-to-faulty `0 → 1` is dropped
after `gst = 0`). -/
theorem altFin2Deliver_isGST_not_crash :
    IsGST altFin2Deliver ({1} : Finset (Fin 2)) 0 ∧
      altFin2Deliver 0 1 0 = true ∧
      altFin2Deliver 1 1 0 = false ∧
      altFin2Deliver 2 1 0 = true ∧
      altFin2Deliver 0 0 1 = false := by
  refine ⟨fun r _ j hj i hi => ?_, by decide, by decide, by decide, by decide⟩
  have hj0 : j = 0 := by
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd (Finset.mem_singleton_self 1) hj
  have hi0 : i = 0 := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd (Finset.mem_singleton_self 1) hi
  subst hj0
  subst hi0
  simp [altFin2Deliver]

/-- Toy `Fin 2` protocol deciding `x i` once process `i` observes its peer `1 - i` either deliver
in two consecutive rounds or be absent in two consecutive rounds. -/
def twoConsecProto :
    PartialSyncProtocol (Fin 2) Bool (Bool × Option Bool × Option Bool) Unit where
  init _ v := (v, none, none)
  send _ _ _ _ := ()
  update _ i st recv :=
    let seen := (recv (1 - i)).isSome
    let dec' := match st.2.2 with
      | some v => some v
      | none => if st.2.1 == some seen then some st.1 else none
    (st.1, some seen, dec')
  output _ st := st.2.2

/-- Negative/positive separation witness for `not_crashPartialSync_weakUnanimity`:
`twoConsecProto` never terminates for process `0` under the `IsGST`-valid alternating schedule
`altFin2Deliver` (so it cannot instantiate `IsGST`-based termination), yet terminates by round `2`
under every round-0 crash schedule (`F.card ≤ 1`), so `not_crashPartialSync_weakUnanimity`
directly refutes failure-free agreement on `twoConsecProto`. -/
theorem twoConsecProto_separates_isGST_and_instantiates_crash_bound :
    (∀ x r, twoConsecProto.omissionDecision altFin2Deliver x r 0 = none) ∧
    ¬ (∀ deliver x r₁ r₂ i j v₁ v₂, (∃ gst, IsGST deliver ∅ gst) →
      twoConsecProto.omissionDecision deliver x r₁ i = some v₁ →
      twoConsecProto.omissionDecision deliver x r₂ j = some v₂ → v₁ = v₂) := by
  have halt : ∀ x r, twoConsecProto.omissionState altFin2Deliver x r 0 =
      (x 0, if r = 0 then none else some (decide ((r - 1) % 2 = 0)), none) := by
    intro x r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [PartialSyncProtocol.omissionState, ih]
      have h10 : (1 : Fin 2) - 0 = 1 := by decide
      cases r with
      | zero => simp [twoConsecProto, altFin2Deliver]
      | succ k =>
        have hne : decide ((k + 1) % 2 = 0) ≠ decide (k % 2 = 0) := by
          intro h
          have := decide_eq_decide.mp h
          omega
        cases hb : decide ((k + 1) % 2 = 0) <;>
          simp_all [twoConsecProto, altFin2Deliver]
  refine ⟨fun x r => by
      rw [PartialSyncProtocol.omissionDecision, halt x r]
      rfl,
    fun hag => not_crashPartialSync_weakUnanimity twoConsecProto (t := 1) (by decide) (by decide)
      hag ?_ ?_⟩
  · intro deliver x v _ hv r i w hw
    have hinv : ∀ n, (twoConsecProto.omissionState deliver x n i).1 = x i ∧
        ∀ u, (twoConsecProto.omissionState deliver x n i).2.2 = some u → u = x i := by
      intro n
      induction n with
      | zero => exact ⟨rfl, fun _ h => nomatch h⟩
      | succ n ih =>
        refine ⟨ih.1, fun u hu => ?_⟩
        rw [PartialSyncProtocol.omissionState] at hu
        set st := twoConsecProto.omissionState deliver x n i
        change (match st.2.2 with
          | some v => some v
          | none => if (st.2.1 == some (if deliver n (1 - i) i then some () else none).isSome)
              then some st.1 else none) = some u at hu
        cases hprev : st.2.2 with
        | some u₀ =>
          rw [hprev] at hu
          exact (Option.some.inj hu).symm.trans (ih.2 u₀ hprev)
        | none =>
          rw [hprev] at hu
          dsimp only at hu
          by_cases hcond :
              (st.2.1 == some (if deliver n (1 - i) i then some () else none).isSome) = true
          · rw [ite_eq_left hcond] at hu
            exact (Option.some.inj hu).symm.trans ih.1
          · rw [ite_eq_right hcond] at hu
            cases hu
    exact ((hinv r).2 w hw).trans (hv i)
  · intro F _ x
    refine ⟨fun _ j _ => decide (j ∉ F), fun _ j _ _ => decide_eq_true_iff, fun i _ => ⟨2, ?_⟩⟩
    simp only [PartialSyncProtocol.omissionDecision, PartialSyncProtocol.omissionState,
      twoConsecProto]
    cases decide (1 - i ∉ F) <;> simp

end CslibFrontierTests.Distributed.PartialSynchrony
