/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.OTCommitment
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.PolyTime
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.World
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.LinearSolve
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
meta import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core

/-!
# Tests for OT commitment binding, extraction, equivocation, opening, and sender-program growth

Concrete boundary, sharpness, and counterexample witnesses for:
1. `Accepts`, `doubleOpens`, and `bindingGame` (`k = 0` succeeds with prob `1`; `k = 1` attains
   `1/2`; `mixedSender` at `k = 2` has extraction error `1/2` vs double-opening `1/4`).
2. `extractPairs` (empty, tied, strict majority) and `equivocate` / `equivocatePairs` (duplicated
   slots, honest answer/opening correlation, wrong-parity rejection).
3. `openPairs` rejection across all malformed length, parity, and selected-bit directions.
4. `senderIdeal` / `receiverIdeal` world transitions including zero-round release and withholding.
5. `SenderProgram.PolyTime` state-growth counterexample (`doubling` / `doubling_excluded`):
   polytime individual callbacks can still cause exponential state growth under iteration, showing
   why the per-step additive state-growth hypothesis cannot be dropped.
6. `HCom.LinearSolve` (`gf2Consistent`, `gf2ConsistentBitString`, `sampleGF2Affine`) and word-state
   simulator `hComSim0Word` boundary `#guard` witnesses, `strictMajorityWord`/`linVecWord`
   checks, and `RealizesWithin` realization of `fHComWord`.
7. Computational emulation of `fHComWord` by `hComProtocol0Word`: the three strict-PPT certificates
   (hybrid protocol, ideal functionality, and simulator) and the emulation theorems at one capacity,
   zero error unless exactly the committer is corrupted, honest-run completeness, and an environment
   that reads its auxiliary input.
8. Computational emulation of `fHComWord` over bit OT by `hComBitOTWordProtocol`: concrete wire
   encoding pins, scaling non-vacuity at `cap` with a reply-inspecting strict-PPT environment and
   polynomial `RuntimeBudget` schedule, exact-zero-error and rejection/refutation witnesses
   (zero-state budget, off-trace `Machine.IsReplyBounded` on `hComBitOTSimWord`, and global
   `Machine.RepliesWithin` on `hComBitOTWordProtocol`), and a negative distinguishing witness
   against a broken protocol.
9. Computational emulation of `fHCom2Word` over bit OT by `hCom2BitOTWordProtocol`: a session-`1`
   wire encoding pin, all certificates and emulation theorems at `cap`, both witnesses on a two-call
   environment for every corruption set, explicit numeric and zero errors, and a negative
   distinguishing witness in the direction from committer `1` to verifier `0`.
10. Computational emulation of `fMultiHComWord` over bit OT by `multiHComWordProtocolOfBitOT`:
    concrete wire-encoding pin (`n = 3`), `n = 1` round-trip and `n = 0` empty-port boundary,
    strict-PPT certificates (`protocol`, `sim`, `compSim`) and emulation theorems at `n = 1, 2, 3`,
    dummy and admissible witnesses on an interactive two-call environment across `∅`, `{0}`, `{1}`,
    `{0, 1}`, and `Finset.univ`, explicit numeric and crossing-pair sharpness bounds plus exact
    zero-error equalities, polynomial `RuntimeBudget` schedule and zero-state rejection, and a
    negative distinguishing witness at `n = 3`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OTCommitment

open Cslib.Probability Cslib.Crypto.Protocols.MPC OTCommitment Cslib.Crypto.Protocols.Commitment
open scoped ENNReal

/-! ### 1. Acceptance, double-opening sharpness, and extraction gap -/

example : Accepts (fun _ : Fin 2 => true) (fun _ => true) true
    (opening true (fun _ => false)) := by
  intro i
  simp [opening]

example : ¬ Accepts (fun _ : Fin 1 => true) (fun _ => false) true
    (opening true (fun _ => false)) ∧
    ¬ Accepts (fun _ : Fin 1 => true) (fun _ => false) true
      (opening false (fun _ => false)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h 0).2
    simp [opening] at this
  · have := (h 0).1
    simp [opening] at this

private noncomputable def zeroSender : Sender Unit where
  choose _ _ := pure (fun _ => false, ())
  receive _ _ := ()

private def twoOpenings (k : ℕ) : Option (Opening k × Opening k) :=
  some (opening false (fun _ => false), opening true (fun _ => false))

example : doubleOpens (fun _ : Fin 1 => false) (fun _ => false) (twoOpenings 1) = true ∧
    doubleOpens (fun _ : Fin 1 => true) (fun _ => false) (twoOpenings 1) = false := by
  simp [doubleOpens, twoOpenings, Accepts, opening]

-- With `k = 0` calls the attack succeeds with prob 1; with `k = 1` it attains `1/2`.
example : bindingGame zeroSender 0 (pure ()) (fun _ => pure (twoOpenings 0)) true = 1 ∧
    bindingGame zeroSender 1 (pure ()) (fun _ => pure (twoOpenings 1)) true = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨by simp [bindingGame, senderRun, twoOpenings, doubleOpens, Accepts,
    PMF.bind_const, PMF.pure_apply], ?_⟩
  have hgame : bindingGame zeroSender 1 (pure ()) (fun _ => pure (twoOpenings 1)) =
      (PMF.uniformOfFintype (Fin 1 → Bool)).map (fun c => !(c 0)) := by
    simp only [bindingGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      senderRun, zeroSender, transfer_eq, PMF.map]
    congr 1 with c : 1
    cases h : c 0 <;>
      simp [doubleOpens, twoOpenings, Accepts, opening, Fin.forall_fin_one, Fin.cons, h]
    rfl
  rw [hgame, PMF.uniformOfFintype_map_apply]
  have hc : Nat.card {c : Fin 1 → Bool // (!(c 0)) = true} = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hc]
  simp

private noncomputable def mixedSender : Sender Unit where
  choose remaining _ := pure (table (remaining == 0) false, ())
  receive _ _ := ()

private def claimOne (k : ℕ) : Option (Bool × Opening k) :=
  some (true, opening true (fun _ => false))

-- At `k = 2`, `mixedSender` opens to `true` in the real world with prob `1/2`, double-opens with
-- prob `1/4`, and always aborts under the tie-false ideal extractor (`k = 0` also separates them).
example : realOpening mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ()))
      (some true, (), ()) = (2 : ℝ≥0∞)⁻¹ ∧
    (senderIdeal mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ())) .idle).map Prod.fst =
      pure (Phased.Observation.receipt, Phased.Observation.aborted, (), ()) ∧
    bindingGame mixedSender 2 (pure ())
      (fun _ => pure (some (opening false (fun _ => false), opening true (fun _ => false)))) true =
      (2 : ℝ≥0∞)⁻¹ ^ 2 ∧
    realOpening mixedSender 0 (pure ()) (fun _ => pure (claimOne 0, ())) =
      pure (some true, (), ()) ∧
    simulatedOpening mixedSender 0 (pure ()) (fun _ => pure (claimOne 0, ())) =
      pure (none, (), ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hr : realOpening mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ())) =
        (PMF.uniformOfFintype (Fin 2 → Bool)).map
          (fun c => (if c 0 then none else some true, (), ())) := by
      simp only [realOpening, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        senderRun, mixedSender, transfer_eq, PMF.map]
      congr 1 with c : 1
      cases h₀ : c 0 <;> cases h₁ : c 1 <;>
        simp [openResult, claimOne, Accepts, opening, table, Fin.forall_fin_two,
          Fin.cons, Fin.tail, h₀, h₁, fin4ToBoolPair_boolPairToFin4] <;> rfl
    rw [hr, PMF.uniformOfFintype_map_apply]
    have hc : Nat.card {c : Fin 2 → Bool //
        (if c 0 then none else some true, (), ()) = (some true, (), ())} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hc]
    norm_num only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat,
      Nat.reducePow]
    rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 4,
      ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_inv (by norm_num)]
    norm_num
  · rw [senderIdeal_run]
    let ts : Fin 2 → Fin 4 → Bool :=
      Fin.cons (table false false) (Fin.cons (table true false) Fin.elim0)
    have ht : senderTables mixedSender 2 () = pure (ts, ()) := by
      simp only [senderTables_succ, senderTables_zero, mixedSender, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind]
      rfl
    have he : extract ts = false := by decide
    have hresult (c : Fin 2 → Bool) : openResult c
        (fun i => ts i (boolPairToFin4 (false, c i))) (claimOne 2) ≠ some false := by
      simp only [openResult, claimOne]
      split <;> simp
    simp [simulatedOpening, ht, he, hresult, PMF.bind_const]
  · have he : bindingGame mixedSender 2 (pure ())
        (fun _ => pure (some (opening false (fun _ => false), opening true (fun _ => false)))) =
        (PMF.uniformOfFintype (Fin 2 → Bool)).map (fun c => (!(c 0)) && (!(c 1))) := by
      simp only [bindingGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        senderRun, mixedSender, transfer_eq, PMF.map]
      congr 1 with c : 1
      cases h₀ : c 0 <;> cases h₁ : c 1 <;>
        simp [doubleOpens, Accepts, opening, table, Fin.forall_fin_two,
          Fin.cons, Fin.tail, h₀, h₁, fin4ToBoolPair_boolPairToFin4] <;> rfl
    rw [he, PMF.uniformOfFintype_map_apply]
    have hc : Nat.card {c : Fin 2 → Bool // ((!(c 0)) && (!(c 1))) = true} = 1 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hc]
    norm_num [← ENNReal.inv_pow]
  · simp [realOpening, senderRun, openResult, claimOne, Accepts, PMF.bind_const]
  · have he : extract (k := 0) Fin.elim0 = false := by decide
    simp [simulatedOpening, senderTables_zero, he, openResult, claimOne, Accepts, PMF.bind_const]

/-! ### 2. `extractPairs`, `equivocatePairs`, and `openPairs` malformed-length checks -/

example : extractPairs [] = false ∧
    extractPairs [(false, false), (false, true)] = false ∧
    extractPairs [(false, false), (false, true), (true, false)] = true ∧
    equivocatePairs true [(3, false), (2, false)] = [(true, false), (false, true)] ∧
    openPairs [false, true] [true, true] (some (true, [(true, false), (false, true)])) =
      some true ∧
    openPairs [false] [false] (some (true, [(false, false)])) = none ∧
    openPairs [true] [false] (some (true, [(false, true)])) = none ∧
    openPairs [] [false] (some (false, [(false, false)])) = none ∧
    openPairs [false, false] [false] (some (false, [(false, false)])) = none ∧
    openPairs [false] [] (some (false, [(false, false)])) = none ∧
    openPairs [false] [false, false] (some (false, [(false, false)])) = none ∧
    openPairs [false] [false] (some (false, [])) = none ∧
    openPairs [false] [false] (some (false, [(false, false), (false, false)])) = none := by decide

/-! ### 3. Honest answer/opening correlation and zero-round ideal-world transitions -/

private noncomputable def fixedReceiver (j : Fin 4) : Receiver Unit where
  choose _ _ := pure (j, ())
  receive _ _ := pure ()

example (j : Fin 4) :
    ((receiverIdeal (fixedReceiver j) true 1 () (fun _ _ => pure (true, ()))
      (fun τ _ _ observed pairs => pure
        (observed, (τ 0).2, pairs.map (fun o => o 0 (fin4ToBoolPair j).2))) .idle).map
      Prod.fst).map (fun (_, _, _, _, _, out) => out) =
        (PMF.uniformOfFintype Bool).map (fun r =>
          (Phased.Observation.opened true, table true r j, some (table true r j))) := by
  rw [receiverIdeal_eq_real]
  simp only [receiverReal, receiverCommit_zero, receiverCommit_succ, fixedReceiver, transfer_eq,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    ↓reduceIte, PMF.map, PMF.bind_bind, Function.comp_def]
  apply congrArg ((PMF.uniformOfFintype Bool).bind)
  funext r
  fin_cases j <;> cases r <;> rfl

example (b : Bool) :
    ((receiverIdeal (fixedReceiver 3) b 0 () (fun _ _ => pure (true, ()))
      (fun _ _ _ observed _ => pure observed) .idle).map Prod.fst).map
        (fun (_, observed, _, _, _, out) => (observed, out)) = pure (.opened b, .opened b) ∧
    ((receiverIdeal (fixedReceiver 2) b 0 () (fun _ _ => pure (false, true))
      (fun _ _ later observed pairs => pure (later, observed, pairs.isSome)) .idle).map
      Prod.fst).map (fun (_, observed, _, _, _, out) => (observed, out)) =
        pure (.aborted, true, .aborted, false) := by
  rw [receiverIdeal_eq_real, receiverIdeal_eq_real]
  simp [receiverReal, receiverCommit_zero]

/-! ### 4. Per-step additive state-growth counterexample for `SenderProgram.PolyTime` -/

section SenderProgramGrowthCounterexample

open Cslib Turing.MultiTapeTM

-- Efficient individual callbacks can still yield exponential state growth under iteration.
private def doubling (st : List Bool) (_ : Unit) : List Bool := st ++ st

example : ComputableInPolyTime (fun st => doubling st ()) encBits encBits := by
  unfold doubling
  fun_prop

private noncomputable def keepState (_ : ℕ) (st : List Bool) :
    ProbComp ((Fin 4 → Bool) × List Bool) := pure (table false false, st)

example : IsPPTOn (encProd encUnary encBits)
    (encProd (encFinEnum (Fin 4 → Bool)) encBits) (fun p => keepState p.1 p.2) := by
  unfold keepState
  ppt

private theorem doubling_excluded : ¬ ∃ growth : ℕ,
    ∀ k st t middle, (t, middle) ∈ (ProbComp.eval (keepState k st)).support →
      (encBits (doubling middle ())).length ≤ (encBits st).length + growth := by
  rintro ⟨growth, h⟩
  have hg := h 0 (List.replicate (growth + 1) false) (table false false)
    (List.replicate (growth + 1) false) (by simp [keepState])
  simp only [doubling, encBits_apply, List.length_append, List.length_replicate] at hg
  omega

end SenderProgramGrowthCounterexample

section HComLinearSolve

open Cslib Cslib.Crypto.Protocols.UC.HCom Cslib.BitString Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC (encGF2AffineEqs)

example :
    let eqs : List (BitString 2 × Bool) :=
      [(ofList 2 [true, false], true), (ofList 2 [true, false], false)]
    let wEqs := eqs.map fun p => (List.ofFn p.1, p.2)
    gf2ConsistentBitString 2 eqs = false ∧ ¬ (linSol 2 eqs).Nonempty ∧
      ProbComp.eval (sampleGF2Affine 2 wEqs) = PMF.pure none := by
  intro eqs wEqs
  have hnot : ¬ (linSol 2 eqs).Nonempty := by
    rintro ⟨x, hx⟩
    rw [mem_linSol_iff] at hx
    have h1 := hx _ (List.mem_cons_self ..)
    have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact Bool.false_ne_true (h2.symm.trans h1)
  have heq : (wEqs.map fun p => (ofList 2 p.1, p.2)) = eqs := by decide
  refine ⟨Bool.eq_false_iff.mpr (mt (gf2ConsistentBitString_eq_true_iff 2 eqs).mp hnot), hnot, ?_⟩
  exact eval_sampleGF2Affine_eq_pure_none (heq ▸ Finset.not_nonempty_iff_eq_empty.mp hnot)

example :
    let eqs : List (BitString 2 × Bool) :=
      [(ofList 2 [true, false], true), (ofList 2 [true, true], false)]
    let wEqs := eqs.map fun p => (List.ofFn p.1, p.2)
    gf2ConsistentBitString 2 eqs = true ∧ (linSol 2 eqs).card = 1 ∧
      ofList 2 [true, true] ∈ linSol 2 eqs ∧
      ∃ hne : (linSol 2 eqs).Nonempty,
        ProbComp.eval (sampleGF2Affine 2 wEqs) =
          (Cslib.Probability.PMF.uniformOfFinset (linSol 2 eqs) hne).map
            fun x => some (List.ofFn x) := by
  intro eqs wEqs
  have hmem : ofList 2 [true, true] ∈ linSol 2 eqs := by decide
  have heq : (wEqs.map fun p => (ofList 2 p.1, p.2)) = eqs := by decide
  have hne : (linSol 2 (wEqs.map fun p => (ofList 2 p.1, p.2))).Nonempty :=
    ⟨ofList 2 [true, true], heq ▸ hmem⟩
  refine ⟨(gf2ConsistentBitString_eq_true_iff 2 eqs).mpr (heq ▸ hne), by decide, hmem,
    heq ▸ hne, ?_⟩
  rw [eval_sampleGF2Affine_of_nonempty hne]
  congr 2

example :
    let eqs : List (BitString 3 × Bool) := [(ofList 3 [true, false, true], true)]
    let wEqs := eqs.map fun p => (List.ofFn p.1, p.2)
    gf2ConsistentBitString 3 eqs = true ∧ (linSol 3 eqs).card = 4 ∧
      ofList 3 [false, true, true] ∈ linSol 3 eqs ∧
      ProbComp.eval (sampleGF2Affine 3 wEqs) (some [false, true, true]) = (4 : ℝ≥0∞)⁻¹ := by
  intro eqs wEqs
  have hmem : ofList 3 [false, true, true] ∈ linSol 3 eqs := by decide
  have heq : (wEqs.map fun p => (ofList 3 p.1, p.2)) = eqs := by decide
  have hne : (linSol 3 (wEqs.map fun p => (ofList 3 p.1, p.2))).Nonempty :=
    ⟨ofList 3 [false, true, true], heq ▸ hmem⟩
  have hcard : (linSol 3 eqs).card = 4 := by decide
  refine ⟨(gf2ConsistentBitString_eq_true_iff 3 eqs).mpr (heq ▸ hne), hcard, hmem, ?_⟩
  rw [eval_sampleGF2Affine_of_nonempty hne, PMF.map_apply,
    tsum_eq_single (ofList 3 [false, true, true])]
  · have hof : some [false, true, true] = some (List.ofFn (ofList 3 [false, true, true])) :=
      congrArg some (ofFn_ofList (by simp)).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hof), Cslib.Probability.PMF.uniformOfFinset_apply, heq,
      ite_eq_left_of_eq_true _ _ (eq_true hmem), hcard]
    norm_num
  · intro x hx
    rw [ite_eq_right_of_eq_false]
    apply eq_false
    intro h
    apply hx
    have hof : List.ofFn x = [false, true, true] := Option.some.inj h.symm
    rw [← hof, ofList_ofFn]

example :
    let enc := encProd encUnary encGF2AffineEqs
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => gf2Consistent p.1 p.2)
      enc encBool ∧
    IsPPTOn enc (encSilentOption encBits)
      (fun p : ℕ × List (List Bool × Bool) => sampleGF2Affine p.1 p.2) := by
  intro enc
  refine ⟨?_, ?_⟩
  · fun_prop
  · ppt

end HComLinearSolve

/-! ### 5. Word-state simulator `hComSim0Word` -/

section HComSimWord

set_option linter.hashCommand false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom
open scoped NNReal

/-- Run a probabilistic program with every coin equal to zero. -/
meta def runZero {α : Type} (p : ProbComp α) : α :=
  OracleComp.interpret (m := Id) (fun n => (0 : Fin (n + 1))) p

/-- State of a corrupted verifier's OT session `0` at choice bit `δ`, after slot `0` with masked bit
`true` has been opened to `v` with tag bit `t` in that session. -/
meta def opened (δ v t : Bool) : HComSimWordState :=
  { committerSetup := true
    sub := { choice := [(0, δ)] }
    sentD := [(0, true)]
    openEqs := [(0, ⟨[true], v, t⟩)] }

/-- The delivered main bit of session `0` with zero coins. -/
meta def deliveredMain (s : HComSimWordState) : Option (List Bool) :=
  ((runZero (s.subCorruptVerifier 1 1 0 (.inr .deliver))).2.delQ.lookup 0).map fun q => q.main

-- The recorded opening determines the delivered bit: `Q[0] = t ⊕ (δ ∧ (d ⊕ v))`.
#guard [false, true].all fun δ => [false, true].all fun v => [false, true].all fun t =>
  deliveredMain (opened δ v t) == some [t ^^ (δ && (true ^^ v))]

-- An unconstrained session is delivered from the coins, a session outside `{0, …, 4κ - 1}` or
-- without a choice bit is not delivered.
#guard deliveredMain { opened true true true with openEqs := [] } == some [false]
#guard deliveredMain { opened true true true with sub := {} } == none
#guard (runZero ((opened true true true).subCorruptVerifier 1 1 4 (.inr .deliver))).2 ==
  opened true true true

-- Contradictory constraints cannot arise from `openTagLoopWord`; the sampler still answers.
#guard deliveredMain { opened false true true with
  openEqs := [(0, ⟨[true], true, true⟩), (0, ⟨[true], true, false⟩)] } == some []

-- Opening the same slot again repeats the recorded tag bit in session `0` and draws the others.
#guard (runZero (openTagLoopWord 1 [0] [true] true [(0, true)] [] [(0, ⟨[true], true, true⟩)]
  4)).1 == [(3, false), (2, false), (1, false), (0, true)]

-- After delivery the tag bit is determined by the delivered output.
#guard (runZero (openTagLoopWord 1 [0] [true] true [(0, false)] [(0, ⟨true, [true], [false]⟩)] []
  1)).1 == [(0, false)]

-- The codec restores a state in which every kind of field is populated.
#guard
  let s := { opened true false true with
    setupResp := some ([[true]], ([false], [[true, false]]))
    sentOpen := [([0, 2], (true, [false]))]
    delQ := [(1, ⟨true, [true], [false]⟩)]
    chalEs := some [[true]], recvD := [(3, false)], recvOpen := [([3], true)], aborted := true
    deltaKnown := [true, false], deltaVals := [false], extractedU := some [true] }
  hComSimWordStateDecoder.decode (encHComSimWordState s) == s

-- The strict majority needs more than half of the entries.
example :
    strictMajorityWord [[true], [false], [true]] = some [true] ∧
      strictMajorityWord [[true], [false]] = none ∧ strictMajorityWord [] = none := by
  decide

-- Slots outside the capacity and repeated slots cancel in the indicator word.
example : linVecWord 3 [0, 2, 5, 2] = [true, false, false] := by
  decide

-- `startCommitterSetup` fills exactly the `4κ` sessions, keeps existing messages, and is inert
-- when committer `0` is corrupted.
example :
    let s : HComSimWordState := { sub := { msgs := [(1, ([true, true], [false, false]))] } }
    let s' := (s.netStartCommitterSetup 1 1 ∅).2
    (s'.sub.toSub 2 0).ot.senderMsgs = some ⟨[false, false], [false, false]⟩ ∧
      (s'.sub.toSub 2 1).ot.senderMsgs = some ⟨[true, true], [false, false]⟩ ∧
      (s'.sub.toSub 2 4).ot.senderMsgs = none ∧
      (s.netStartCommitterSetup 1 1 {0}).2 = s :=
  ⟨rfl, rfl, rfl, rfl⟩

-- The interpretation reads the head entry of a duplicated key and pads short bit strings.
example :
    let s : HComSimWordState :=
      { sentD := [(0, true), (0, false)], deltaKnown := [false, true], extractedU := some [true] }
    (s.toSimState 2 1).sentD 0 = some true ∧ (s.toSimState 2 1).sentD 1 = none ∧
      (s.toSimState 2 1).deltaKnown = {1} ∧
      (s.toSimState 2 1).extractedU = some ![true, false] := by
  decide

/-- The word-state simulator compiles for a computable capacity schedule. -/
def sim : HComSim := hComSim0Word fun κ => κ + 1

-- `hComSim0Word` is a simulator for the word-state functionality, with the concrete error
-- `(κ + 1) · 2⁻ᵏ` and the call budget of `hComSim0`.
example (cap : ℕ → ℕ) :
    RealizesWithin (hComProtocol0 cap) (fHComWord 0 cap) (compSimPoly (4 * Polynomial.X + 3))
      (fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨hComSim0Word cap, hComSim0Word_polyBounded cap, fun C Z _ _ κ z => by
      rw [advantage, eval_exec_fHComWord_hComSim0Word_eq]
      exact advantage_hCom0_dummy_le cap C Z κ z⟩

end HComSimWord

/-! ### 7. Computational emulation of `fHComWord` by `hComProtocol0Word` -/

section HComWordRealize

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom Turing.MultiTapeTM
open scoped NNReal

/-- A capacity schedule other than the identity. -/
private def cap (κ : ℕ) : ℕ := 2 * κ + 3

private theorem computable_cap : ComputableInPolyTime cap encUnary encUnary := by
  unfold cap
  realize_ppt

-- The certificates of the hybrid protocol, the ideal functionality, and the simulator, and the
-- emulation theorems share their ports and their capacity hypothesis.
example {Q R : Type} (control : WordPort Q R) :
    (hComHybrid0Word cap).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort ∧
      (fHComWord 0 cap).IsPPT hcomPartyPort hcomBackPort ∧
      (hComSim0Word cap).IsPPT (hComTarget Q R).network (hComSource control).network ∧
      Computational.ConcreteEmulates (hComRuntimeSource control) (hComRuntimeTarget control)
        (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol (fun _ b => b)
        (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      Computational.EmulatesOn hcomPartyPort control (hComSource control) (hComTarget Q R)
        (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol ∧
      Computational.EmulatesOn hcomPartyPort control (hComSource control) (hComTarget Q R)
        (hComProtocol0Word cap) (fHCom 0 cap).toProtocol :=
  ⟨hComHybrid0Word_isPPT computable_cap,
    fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp computable_cap),
    hComSim0Word_isPPT computable_cap, hComWord_concreteEmulates computable_cap control,
    hComWord_emulatesOn_fHComWord_admissible computable_cap control,
    hComWord_emulatesOn_admissible computable_cap control⟩

-- The simulation has zero error unless exactly the committer is corrupted.
example {C : Finset (Fin 2)} (hC : C ≠ {0})
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0Word cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z κ z).eval := by
  rw [eval_exec_hComProtocol0Word_eq, eval_exec_fHComWord_hComSim0Word_eq]
  exact eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (by decide +revert) Z κ z

-- For a corrupted committer and any adversary the error is below `1 / 64` at `κ = 10`.
example {Q R : Type} (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (Z : Environment 2 HComInput HComOutput Q R) (z : List Bool) :
    advantage (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol A
      (compSim (hComSim0Word cap) A) {0} Z 10 z < (64 : ℝ≥0)⁻¹ :=
  (advantage_hComProtocol0Word_compSim_le cap A {0} Z 10 z).trans_lt (by norm_num)

-- The protocol is not vacuous: an honest run commits slots `0` and `4` and opens their XOR.
example (b₀ b₁ : Bool) (z : List Bool) :
    (exec (hComProtocol0Word cap) (dummyAdversary 2 _ _) ∅ (hCom0HonestEnv 0 4 b₀ b₁) 1 z).eval =
      PMF.pure true := by
  rw [eval_exec_hComProtocol0Word_eq]
  exact eval_exec_hCom0HonestEnv cap b₀ b₁ 1 z (by decide) (by decide) (by decide)

-- The dummy adversary is admitted, and both asymptotic witnesses apply to a strict-PPT environment
-- that reads its auxiliary input, for every corruption set.
example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR)
    let Z : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR) := fun _ z => pure (z.headD false)
    Computational.Close (exec (hComProtocol0Word cap) D C Z)
        (exec (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z) ∧
      Computational.Close (exec (hComProtocol0Word cap) D C Z)
        (exec (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) D) C Z) := by
  intro D Z
  have hZ : Z.IsPPT hcomPartyPort hComRealNetPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  exact ⟨(hComWordDummyWitness computable_cap).close C Z ⟨hZ, trivial⟩,
    (hComWordWitness computable_cap hComRealNetPort hComSource_eligible_dummy).close C Z
      ⟨hZ, trivial⟩⟩

end HComWordRealize

/-! ### 8. Computational emulation of `fHComWord` over bit OT (`hComBitOTWordProtocol`) -/

section HComBitOTWordRealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom Turing.MultiTapeTM
open scoped NNReal

/-- Reply-inspecting environment polling verifier `1`'s commitment slot `0` and XORing reply
presence with the first auxiliary-input bit. -/
private def pollCommitEnv : Environment 2 HComInput HComOutput
    (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR) :=
  fun _ z =>
    (fun o : Option HComOutput => o.isSome ^^ z.headD false) <$>
      ProbOracleComp.query
        (spec := execSpec 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR))
        (Sum.inl (1, .queryCommit 0))

-- Concrete bit-list wire-encoding pins for outer commitment and nested string-OT network queries.
example :
    hComBitOTRoutedNetPort.query (.inr (.outer .startCommitterSetup)) = [true, false, false] ∧
      hComBitOTRoutedNetPort.query (.inr (.sub 0 (.inr (.outer .readCipher)))) =
        [true, true, false, true, false, true] :=
  ⟨by decide +kernel, by decide +kernel⟩

-- Scaling non-vacuity witness at `cap κ = 2 * κ + 3`: strict-PPT certificates, concrete and
-- asymptotic emulation, `Close` on `dummyAdversary` and `pollCommitEnv`, a polynomial
-- `RuntimeBudget` schedule with a scaling sampler, and sub-1 error for all `κ ≥ 3`.
example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
      (RoutedNetR HComOutput HComBitOTCompNetR)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rSrc := hComBitOTRuntimeSource hComBitOTRoutedNetPort
    let err (κ : ℕ) : ℝ≥0 := ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ
    (hComBitOTWordProtocol cap).IsPPT hcomPartyPort hComBitOTRealNetPort ∧
      (hComBitOTSimWord cap).IsPPT hComIdealNetPort hComBitOTRoutedNetPort ∧
      Computational.ConcreteEmulates (hComBitOTRuntimeSource control) (hComRuntimeTarget control)
        (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
        (fun _ b => b) (fun κ _ => err κ) ∧
      Computational.EmulatesOn hcomPartyPort control (hComBitOTSource control) (hComTarget Q R)
        (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol ∧
      Computational.EmulatesOn hcomPartyPort control (hComBitOTSource control) (hComTarget Q R)
        (hComBitOTWordProtocol cap) (fHCom 0 cap).toProtocol ∧
      Computational.Close (exec (hComBitOTWordProtocol cap) D C pollCommitEnv)
        (exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C pollCommitEnv) ∧
      Computational.Close (exec (hComBitOTWordProtocol cap) D C pollCommitEnv)
        (exec (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) D) C pollCommitEnv) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, rSrc.tester κ (budget κ) D C pollCommitEnv draw ∧
          Game.advantage
            (Computational.sampled (exec (hComBitOTWordProtocol cap) D C pollCommitEnv) draw κ)
            (Computational.sampled (exec (fHComWord 0 cap).toProtocol
              (compSim (hComBitOTSimWord cap) D) C pollCommitEnv) draw κ) ≤ err κ) ∧
      (∀ κ ≥ 3, err κ < 1) := by
  intro D draw rSrc err
  let iE := WordInterface.exec hcomPartyPort hComBitOTRoutedNetPort
  have hZ : pollCommitEnv.IsPPT hcomPartyPort hComBitOTRoutedNetPort := by
    have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ => .inl (1, .queryCommit 0)) (limit := fun e => e.replyBound)
      (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
    exact (hq.map_with (f := fun e w => w.headD false ^^ e.aux.headD false)
      (by realize_ppt)).of_eq fun _ => by
      dsimp only [pollCommitEnv]
      rw [ProbOracleComp.lowerWith_map, Functor.map_map]
      refine congrArg (· <$> _) (funext fun o => ?_)
      cases o <;> rfl
  have hTests : (hComBitOTSource hComBitOTRoutedNetPort).Tests hcomPartyPort
      hComBitOTRoutedNetPort D C pollCommitEnv := ⟨hZ, trivial⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have wC := hComBitOTWord_concreteWitness computable_cap hComBitOTRoutedNetPort
    hComBitOTSource_eligible_dummy
  have hlt : ∀ κ ≥ 3, err κ < 1 := by
    intro κ hκ
    have hnat : ∀ m, 2 * (m + 3) < 2 ^ (m + 3) := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]
        omega
    have hpow : max (κ + 1) (2 * κ) < 2 ^ κ := by
      have hm := hnat (κ - 3)
      rw [Nat.sub_add_cancel hκ] at hm
      omega
    have hcast : ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) < (2 : ℝ≥0) ^ κ := by exact_mod_cast hpow
    dsimp only [err]
    rw [inv_pow, mul_inv_lt_iff₀ (pow_pos (by norm_num) κ), one_mul]
    exact hcast
  exact ⟨hComBitOTWordProtocol_isPPT computable_cap, hComBitOTSimWord_isPPT computable_cap,
    hComBitOTWord_concreteEmulates computable_cap control,
    hComBitOTWord_emulatesOn_fHComWord_admissible computable_cap control,
    hComBitOTWord_emulatesOn_admissible computable_cap control,
    (hComBitOTWordDummyWitness computable_cap).close C pollCommitEnv hTests,
    (hComBitOTWordWitness computable_cap hComBitOTRoutedNetPort
      hComBitOTSource_eligible_dummy).close C pollCommitEnv hTests,
    ⟨budget, hpoly, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, wC.bound κ (budget κ) C pollCommitEnv draw ht⟩⟩,
    hlt⟩

-- Exact zero error when both parties share corruption status, rejection of a zero-state
-- `RuntimeBudget`, and refutations of global `Machine.IsReplyBounded` on `hComBitOTSimWord`
-- (off-trace `chalEs`) and global `Machine.RepliesWithin` on `hComBitOTWordProtocol` (constructed
-- state with an oversized cached opening).
example (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
      (RoutedNetR HComOutput HComBitOTCompNetR)
    (exec (hComBitOTWordProtocol cap) D ∅ pollCommitEnv κ z).eval =
        (exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) ∅ pollCommitEnv κ z).eval ∧
      (exec (hComBitOTWordProtocol cap) D Finset.univ pollCommitEnv κ z).eval =
        (exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) Finset.univ
          pollCommitEnv κ z).eval ∧
      ¬ (hComBitOTRuntimeSource hComBitOTRoutedNetPort).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C pollCommitEnv (fun _ => pure []) ∧
      ¬ Machine.IsReplyBounded (hComBitOTSimWord cap)
        (WordInterface.net hComIdealNetPort) (WordInterface.net hComBitOTRoutedNetPort) ∧
      ∀ repCap : ℕ → ℕ, ¬ Machine.RepliesWithin (hComBitOTWordProtocol cap) WordInterface.empty
        (WordInterface.protocol hcomPartyPort hComBitOTRealNetPort) (fun _ => 0) repCap := by
  intro D
  refine ⟨eval_exec_hComBitOTWord_dummy_eq cap (by simp) pollCommitEnv κ z,
    eval_exec_hComBitOTWord_dummy_eq cap (by simp) pollCommitEnv κ z,
    fun ⟨_, _, hEnv, _⟩ => Computational.not_withinEnvControlTime_zero_states hEnv,
    ?_, fun repCap hrep => ?_⟩
  · rintro ⟨B, _, hB⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let big : List Bool := List.replicate (B p + 1) false
    let sH : HComSimWordState := { chalEs := some [big] }
    have hmem : ((.inr (.inl (.challenge (some [big]))) :
          RoutedNetR HComOutput HComBitOTCompNetR),
        (([] : List (ℕ × StringOTSimWordState)), sH)) ∈
        OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hComIdealNetPort) 0
          (((hComBitOTSimWord cap 0 ∅).handle (.inr (.outer .sendSetupChallenge))).run
            ([], sH))) := rfl
    have hle := hB p (.inr (.outer .sendSetupChallenge)) ([], sH) _ hmem
    change (true :: false :: encHComNetR (.challenge (some [big]))).length ≤ B p at hle
    rw [List.length_cons, List.length_cons, encHComNetR_apply] at hle
    enc_len [encHComNetR_toSum, big] at hle
  · let ids : List ℕ := List.replicate (repCap 0 + 1) 0
    let sP : HComHybridWordState := { receiver := { recvOpen := [(ids, false)] } }
    have hmem : ((some (.openedLin ids false) : Option HComOutput),
        (sP, ([] : List (ℕ × (StringOTState × List (ℕ × OTState Bool)))))) ∈
        OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (((hComBitOTWordProtocol cap 0 ∅).handle (.inl (1, .queryOpen ids))).run (sP, []))) := by
      dsimp only [hComBitOTWordProtocol, composeDynWord, Machine.comp, dynHybridWrap,
        hybridWrapWith, liftDynParty, hComHybrid0Word, HComHybridWordState.stepParty,
        HComReceiverWordState.poll, sP, StateT.run]
      simp only [one_ne_zero, Finset.notMem_empty, ↓reduceIte, List.lookup_cons, beq_self_eq_true]
      rfl
    have hle := hrep 0 ∅ (.inl (1, .queryOpen ids)) (sP, []) _ hmem
    change (true :: encHComOutput (.openedLin ids false)).length ≤ repCap 0 at hle
    rw [List.length_cons, encHComOutput_apply] at hle
    have hlist : repCap 0 + 1 ≤ (encList encNat ids).length := by
      rw [length_encList]
      simp [ids]
    enc_len [encHComOutput_toSum] at hle

-- Negative distinguishing witness: `pollCommitEnv` separates a broken protocol (falsely reporting
-- slot `0` committed before any input) from `(fHComWord 0 cap).toProtocol` with advantage `1`
-- against every simulator at `C = ∅`.
example (S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
    (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR)) :
    let broken : Protocol 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle := fun
            | .inl _ => fun _ => pure (some (.committed 0), ())
            | .inr _ => fun _ => pure (.inl .ack, ()) }
    advantage broken (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) S ∅
      pollCommitEnv 0 [] = 1 := by
  intro broken
  have hreal : (exec broken (dummyAdversary 2 _ _) ∅ pollCommitEnv 0 []).eval = PMF.pure true := by
    have hr : exec broken (dummyAdversary 2 _ _) ∅ pollCommitEnv 0 [] = pure true := by
      rw [exec_dummyAdversary]
      rfl
    rw [hr, ProbComp.eval_pure]
  have hideal :
      (exec (fHComWord 0 cap).toProtocol S ∅ pollCommitEnv 0 []).eval = PMF.pure false := by
    let E := execMachine (fHComWord 0 cap).toProtocol S 0 ∅
    let mkS : (S 0 ∅).State → E.State := fun sS => (sS, HComWordState.init 3)
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hinit : E.init.eval = (S 0 ∅).init.eval.map mkS := by
      simp [E, mkS, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fHComWord, cap, PMF.map]
    change E.init.eval.bind (fun s =>
      (Machine.closeEval (E.runFrom (pollCommitEnv 0 []) s)).map Prod.fst) = _
    rw [hinit, PMF.bind_map]
    have hstep (sS : (S 0 ∅).State) :
        (Machine.closeEval (E.runFrom (pollCommitEnv 0 []) (mkS sS))).map Prod.fst =
          PMF.pure false := by
      have hq : (E.handle (.inl (1, .queryCommit 0))).run (mkS sS) = pure (none, mkS sS) := rfl
      dsimp only [pollCommitEnv]
      rw [Machine.runFrom_map, Machine.runFrom_query, hq, map_pure, Machine.closeEval_pure,
        PMF.pure_map]
      rfl
    simp only [Function.comp_def, hstep, PMF.bind_const]
  rw [advantage, hreal, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]

end HComBitOTWordRealize

/-! ### 9. Computational emulation of `fHCom2Word` over bit OT (`hCom2BitOTWordProtocol`) -/

section HCom2BitOTWordRealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom Turing.MultiTapeTM
open scoped NNReal

/-- One party-port call of an environment for `hCom2BitOTWordProtocol`. -/
private abbrev askParty (q : Fin 2 × HComInput) :
    ProbOracleComp (execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)) (Option HComOutput) :=
  ProbOracleComp.query (Sum.inl q)

/-- Party `1` commits to the first auxiliary-input bit in slot `0`, then the environment polls party
`0` for the receipt and XORs its presence with that bit. -/
private def commitPollEnv : Environment 2 HComInput HComOutput
    (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR) :=
  fun _ z => askParty (1, .commit 0 (z.headD false)) >>= fun _ =>
    (fun o : Option HComOutput => o.isSome ^^ z.headD false) <$> askParty (0, .queryCommit 0)

private theorem commitPollEnv_isPPT :
    commitPollEnv.IsPPT hcomPartyPort hCom2BitOTRoutedNetPort := by
  let iE := WordInterface.exec hcomPartyPort hCom2BitOTRoutedNetPort
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encProd encEnvParam encBits)
    (query := fun _ => .inl (0, .queryCommit 0)) (limit := fun p => p.1.replyBound)
    (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
  have hpoll := (hq.map_with (f := fun p w => w.headD false ^^ p.1.aux.headD false)
    (by realize_ppt)).of_eq
      (g := fun p => ProbOracleComp.lowerWith iE p.1.replyBound
        ((fun o : Option HComOutput => o.isSome ^^ p.1.aux.headD false) <$>
          askParty (0, .queryCommit 0))) fun _ => by
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun o => ?_)
    cases o <;> rfl
  have hreq : ComputableInPolyTime
      (fun e : EnvParam => iE.request (.inl (1, .commit 0 (e.aux.headD false))))
      encEnvParam encBits :=
    (ComputableInPolyTime.of_finite fun b : Bool => iE.request (.inl (1, .commit 0 b))).comp
      (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool)
  exact iE.isOraclePPTOn_lowerWith_queryBind (lim := fun e : EnvParam => e.replyBound)
    (k := fun e _ => (fun o : Option HComOutput => o.isSome ^^ e.aux.headD false) <$>
      askParty (0, .queryCommit 0))
    (.const (encOut := encFinite iE.Channel) (.inl ())) hreq (by realize_ppt) hpoll

-- Concrete wire-encoding pin: a query to session `1` carries the session index in the word.
example :
    hCom2BitOTRoutedNetPort.query (.inr (.sub 1 (.inr (.outer .startCommitterSetup)))) =
      [true, true, true, false, true, false, false] := by
  decide +kernel

-- Strict-PPT certificates and emulation theorems at `cap κ = 2 * κ + 3`, over any control port.
example {Q R : Type} (control : WordPort Q R) :
    (hCom2BitOTWordProtocol cap).IsPPT hcomPartyPort (hCom2CompNetPortOf hComBitOTRealNetPort) ∧
      (hCom2BitOTSimWord cap).IsPPT hCom2IdealNetPort hCom2BitOTRoutedNetPort ∧
      Computational.ConcreteEmulates (hCom2BitOTRuntimeSource control)
        (hCom2RuntimeTarget control) (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol
        (fun _ b => b) (fun κ _ => ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      Computational.EmulatesOn hcomPartyPort control (hCom2BitOTSource control) (hCom2Target Q R)
        (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol ∧
      Computational.EmulatesOn hcomPartyPort control (hCom2BitOTSource control) (hCom2Target Q R)
        (hCom2BitOTWordProtocol cap) (fHCom2 cap).toProtocol :=
  ⟨hCom2BitOTWordProtocol_isPPT computable_cap, hCom2BitOTSimWord_isPPT computable_cap,
    hCom2BitOTWord_concreteEmulates computable_cap control,
    hCom2BitOTWord_emulatesOn_fHCom2Word_admissible computable_cap control,
    hCom2BitOTWord_emulatesOn_admissible computable_cap control⟩

-- Both witnesses apply to `dummyAdversary` and `commitPollEnv` for all four corruption sets.
example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)
    Computational.Close (exec (hCom2BitOTWordProtocol cap) D C commitPollEnv)
        (exec (fHCom2Word cap).toProtocol (hCom2BitOTSimWord cap) C commitPollEnv) ∧
      Computational.Close (exec (hCom2BitOTWordProtocol cap) D C commitPollEnv)
        (exec (fHCom2Word cap).toProtocol (compSim (hCom2BitOTSimWord cap) D) C commitPollEnv) :=
  ⟨(hCom2BitOTWord_dummyWitness computable_cap).close C _ ⟨commitPollEnv_isPPT, trivial⟩,
    (hCom2BitOTWord_admissibleWitness computable_cap hCom2BitOTRoutedNetPort
      hCom2BitOTSource_eligible_dummy).close C _ ⟨commitPollEnv_isPPT, trivial⟩⟩

-- For any adversary and corruption set the error is below `1 / 16` at `κ = 10`, and it vanishes for
-- the dummy adversary at `C = ∅` and `C = {0, 1}`.
example {Q R : Type} (A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ
    HCom2BitOTCompNetR Q R) (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (z : List Bool) :
    advantage (hCom2BitOTWordProtocol cap) (fHCom2Word cap).toProtocol A
        (compSim (hCom2BitOTSimWord cap) A) C Z 10 z < (16 : ℝ≥0)⁻¹ ∧
      ∀ C' ∈ ({∅, {0, 1}} : Finset (Finset (Fin 2))), ∀ κ,
        (exec (hCom2BitOTWordProtocol cap) (dummyAdversary 2 _ _) C' commitPollEnv κ z).eval =
          (exec (fHCom2Word cap).toProtocol (hCom2BitOTSimWord cap) C' commitPollEnv κ z).eval :=
  ⟨(advantage_hCom2BitOTWord_compSim_le cap A C Z 10 z).trans_lt (by norm_num),
    fun _ hC' κ => eval_exec_hCom2BitOTWord_dummy_eq cap (by decide +revert) commitPollEnv κ z⟩

-- Concrete `RuntimeBudget` schedule witness (scaling sampler `draw κ = 1^κ`) and zero-state
-- `RuntimeBudget` rejection for `hCom2BitOTRuntimeSource`, mirroring §8.
example (C : Finset (Fin 2)) (κ₀ : ℕ) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR Q R)
    (Z : Environment 2 HComInput HComOutput Q R) (draw₀ : Computational.Sampler) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rSrc := hCom2BitOTRuntimeSource hCom2BitOTRoutedNetPort
    let err (κ : ℕ) : ℝ≥0 := ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, rSrc.tester κ (budget κ) D C commitPollEnv draw ∧
        Game.advantage
          (Computational.sampled (exec (hCom2BitOTWordProtocol cap) D C commitPollEnv) draw κ)
          (Computational.sampled (exec (fHCom2Word cap).toProtocol
            (compSim (hCom2BitOTSimWord cap) D) C commitPollEnv) draw κ) ≤ err κ) ∧
      ¬ (hCom2BitOTRuntimeSource control).tester κ₀
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A C Z draw₀ := by
  intro D draw rSrc err
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule commitPollEnv_isPPT hdraw (fun _ => 0) (.const 0)
  have wC := hCom2BitOTWord_concreteWitness computable_cap hCom2BitOTRoutedNetPort
    hCom2BitOTSource_eligible_dummy
  exact ⟨⟨budget, hpoly, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, wC.bound κ (budget κ) C commitPollEnv draw ht⟩⟩,
    fun ⟨_, _, hEnv, _⟩ => Computational.not_withinEnvControlTime_zero_states hEnv⟩

-- Negative distinguishing witness: `commitPollEnv` separates a broken protocol, which reports a
-- receipt that was never delivered, from `fHCom2Word` with advantage `1` against every simulator.
example (S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput)
    (RoutedNetQ 2 HComInput HCom2BitOTCompNetQ) (RoutedNetR HComOutput HCom2BitOTCompNetR)) :
    let broken : Protocol 2 HComInput HComOutput HCom2BitOTCompNetQ HCom2BitOTCompNetR :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle := fun
            | .inl _ => fun _ => pure (some (.committed 0), ())
            | .inr _ => fun _ => pure (.inr (.inl none), ()) }
    advantage broken (fHCom2Word cap).toProtocol (dummyAdversary 2 _ _) S ∅
      commitPollEnv 0 [] = 1 := by
  intro broken
  have hreal : exec broken (dummyAdversary 2 _ _) ∅ commitPollEnv 0 [] = pure true := by
    rw [exec_dummyAdversary]
    rfl
  let E := execMachine (fHCom2Word cap).toProtocol S 0 ∅
  let mkS : (S 0 ∅).State → E.State := fun sS => (sS, HCom2WordState.init 3)
  have hideal :
      (exec (fHCom2Word cap).toProtocol S ∅ commitPollEnv 0 []).eval = PMF.pure false := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hinit : E.init.eval = (S 0 ∅).init.eval.map mkS := by
      simp [E, mkS, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fHCom2Word, cap, PMF.map]
    change E.init.eval.bind (fun s =>
      (Machine.closeEval (E.runFrom (commitPollEnv 0 []) s)).map Prod.fst) = _
    rw [hinit, PMF.bind_map]
    have hstep (sS : (S 0 ∅).State) :
        (Machine.closeEval (E.runFrom (commitPollEnv 0 []) (mkS sS))).map Prod.fst =
          PMF.pure false := by
      let s' : E.State := (sS, ((HCom2WordState.init 3).stepInput 1 (.commit 0 false)).2)
      have hrun : E.runFrom (commitPollEnv 0 []) (mkS sS) = pure (false, s') := rfl
      rw [hrun, Machine.closeEval_pure, PMF.pure_map]
    simp only [Function.comp_def, hstep, PMF.bind_const]
  rw [advantage, hreal, ProbComp.eval_pure, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]

end HCom2BitOTWordRealize

/-! ### 10. `n`-party `fMultiHComWord` over bit OT (`MultiHComWordOfBitOT`) -/

section MultiHComWordOfBitOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom Turing.MultiTapeTM
open scoped NNReal

/-- Interactive two-call environment for `multiHComWordProtocolOfBitOT n cap`: `sender` commits to
the first auxiliary-input bit in slot `0`, then `recv` polls `sender`'s slot `0` and XORs receipt
presence with that bit. -/
private def multiCommitPollEnv (n : ℕ) (sender recv : Fin n) :
    Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n) :=
  fun _ z =>
    ProbOracleComp.query (Sum.inl (sender, .commit 0 (z.headD false))) >>= fun _ =>
      (fun o : Option (MultiHComOutput n) => o.isSome ^^ z.headD false) <$>
        ProbOracleComp.query (Sum.inl (recv, .queryCommit sender 0))

private theorem multiCommitPollEnv_isPPT (n : ℕ) [NeZero n] (sender recv : Fin n) :
    (multiCommitPollEnv n sender recv).IsPPT
      (multiHComPartyPort n) (multiHComOfBitOTRealNetPort n) := by
  let iE := WordInterface.exec (multiHComPartyPort n) (multiHComOfBitOTRealNetPort n)
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encProd encEnvParam encBits)
    (query := fun _ => .inl (recv, .queryCommit sender 0)) (limit := fun p => p.1.replyBound)
    (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
  have hpoll := (hq.map_with (f := fun p w => w.headD false ^^ p.1.aux.headD false)
    (by realize_ppt)).of_eq
      (g := fun p => ProbOracleComp.lowerWith iE p.1.replyBound
        ((fun o : Option (MultiHComOutput n) => o.isSome ^^ p.1.aux.headD false) <$>
          ProbOracleComp.query (Sum.inl (recv, .queryCommit sender 0)))) fun _ => by
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun o => ?_)
    cases o <;> rfl
  have hreq : ComputableInPolyTime
      (fun e : EnvParam => iE.request (.inl (sender, .commit 0 (e.aux.headD false))))
      encEnvParam encBits :=
    (ComputableInPolyTime.of_finite fun b : Bool =>
      iE.request (.inl (sender, .commit 0 b))).comp
      (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool)
  exact iE.isOraclePPTOn_lowerWith_queryBind (lim := fun e : EnvParam => e.replyBound)
    (k := fun e _ => (fun o : Option (MultiHComOutput n) => o.isSome ^^ e.aux.headD false) <$>
      ProbOracleComp.query (Sum.inl (recv, .queryCommit sender 0)))
    (.const (encOut := encFinite iE.Channel) (.inl ())) hreq (by realize_ppt) hpoll

-- Concrete wire-encoding pin at `n = 3` (pair `1`, inner session `1`), `n = 1` (`pairCount 1 = 0`)
-- outer-query round-trip, and `n = 0` absence of any total composed network word port.
example :
    (multiHComOfBitOTRealNetPort 3).query
        (.inr (.sub ⟨1, by decide⟩ (.inr (.sub 1 (.inr (.outer .startCommitterSetup)))))) =
      [true, true, true, true, false, true, true, true, false, true, false, false] ∧
      (multiHComOfBitOTRealNetPort 1).queryDecoder.decode
        ((multiHComOfBitOTRealNetPort 1).query (.inr (.outer (.abort 0)))) =
        .inr (.outer (.abort 0)) ∧
      ∀ R : Type, IsEmpty (WordPort (MultiHComOfBitOTCompNetQ 0) R) := by
  refine ⟨by decide +kernel, Decoder.decode_enc _ _, fun _ => ⟨fun p => ?_⟩⟩
  rcases p.queryDecoder.decode [] with nq | ⟨e, _⟩
  · cases nq with
    | commitData s _ | deliverCommit s _ _ | execOpen s _ | deliverOpen s _ _ | abort s =>
      exact s.elim0
    | commitMask ck | sampleChallenge ck _ | respondCheck ck _ => exact ck.sender.elim0
    | ackMask vk | verifyCheck vk => exact vk.verifier.elim0
  · exact Fin.elim0 e

/-- Shared bundle of strict-PPT certificates, negligibility, concrete emulation, and both asymptotic
`EmulatesOn` results at `cap κ = 2 * κ + 3` for a fixed `n ≥ 1`. -/
private theorem multiHComOfBitOT_bundle (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    let D := dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n)
    (multiHComWordProtocolOfBitOT n cap).IsPPT
        (multiHComPartyPort n) (multiHComOfBitOTCompNetPort n) ∧
      (multiHComSimWordOfBitOT n cap).IsPPT
        (multiHComIdealNetPort n) (multiHComOfBitOTRealNetPort n) ∧
      (compSim (multiHComSimWordOfBitOT n cap) D).IsPPT
        (multiHComIdealNetPort n) (multiHComOfBitOTRealNetPort n) ∧
      Negligible (multiHComWordOfBitOTErr n cap) ∧
      Computational.ConcreteEmulates (multiHComWordOfBitOTRuntimeSource n control)
        (multiHComRuntimeTarget n control) (multiHComWordProtocolOfBitOT n cap)
        (fMultiHComWord n cap).toProtocol (fun _ b => b)
        (fun κ _ => multiHComWordOfBitOTErr n cap κ) ∧
      Computational.EmulatesOn (multiHComPartyPort n) control
        (multiHComWordOfBitOTSource n control) (multiHComTarget n Q R)
        (multiHComWordProtocolOfBitOT n cap) (fMultiHComWord n cap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort n) control
        (multiHComWordOfBitOTSource n control) (multiHComTarget n Q R)
        (multiHComWordProtocolOfBitOT n cap) (fMultiHCom n cap).toProtocol :=
  ⟨multiHComWordProtocolOfBitOT_isPPT n computable_cap,
    multiHComSimWordOfBitOT_isPPT n computable_cap,
    isPPT_compSim_multiHComSimWordOfBitOT n computable_cap
      (multiHComWordOfBitOTSource_eligible_dummy n).2,
    negligible_multiHComWordOfBitOTErr n computable_cap.polynomiallyBounded,
    multiHComWordOfBitOT_concreteEmulates_of_implicitBroadcast n computable_cap control,
    multiHComWordOfBitOT_emulatesOn_word_admissible_of_implicitBroadcast
      n computable_cap control,
    multiHComWordOfBitOT_emulatesOn_admissible_of_implicitBroadcast n computable_cap control⟩

-- Instantiate strict-PPT certificates, `ConcreteEmulates`, and both `EmulatesOn` at `n = 1, 2, 3`.
example {Q R : Type} (control : WordPort Q R) :=
  And.intro (multiHComOfBitOT_bundle 1 control)
    (And.intro (multiHComOfBitOT_bundle 2 control)
      (multiHComOfBitOT_bundle 3 control))

/-- Dummy and admissible witnesses instantiated on `multiCommitPollEnv n sender recv` at `C`. -/
private theorem multiHComOfBitOT_close (n : ℕ) [NeZero n] (sender recv : Fin n)
    (C : Finset (Fin n)) :
    let D := dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n)
    let Z := multiCommitPollEnv n sender recv
    Computational.Close (exec (multiHComWordProtocolOfBitOT n cap) D C Z)
        (exec (fMultiHComWord n cap).toProtocol (multiHComSimWordOfBitOT n cap) C Z) ∧
      Computational.Close (exec (multiHComWordProtocolOfBitOT n cap) D C Z)
        (exec (fMultiHComWord n cap).toProtocol
          (compSim (multiHComSimWordOfBitOT n cap) D) C Z) :=
  let hZ := multiCommitPollEnv_isPPT n sender recv
  ⟨(multiHComWordOfBitOT_dummyWitness_of_implicitBroadcast n computable_cap).close
      C _ ⟨hZ, trivial⟩,
    (multiHComWordOfBitOT_admissibleWitness_of_implicitBroadcast n computable_cap
      (multiHComOfBitOTRealNetPort n) (multiHComWordOfBitOTSource_eligible_dummy n)).close
      C _ ⟨hZ, trivial⟩⟩

-- Dummy and admissible witnesses across empty, partial (`{0}`, `{1}`, `{0, 1}`), and full
-- corruption sets at `n = 2` and `n = 3`.
example :
    (∀ C ∈ ({∅, {0}, {1}, Finset.univ} : Finset (Finset (Fin 2))),
      let D := dummyAdversary 2 (MultiHComOfBitOTRealQ 2) (MultiHComOfBitOTRealR 2)
      let Z := multiCommitPollEnv 2 1 0
      Computational.Close (exec (multiHComWordProtocolOfBitOT 2 cap) D C Z)
          (exec (fMultiHComWord 2 cap).toProtocol (multiHComSimWordOfBitOT 2 cap) C Z) ∧
        Computational.Close (exec (multiHComWordProtocolOfBitOT 2 cap) D C Z)
          (exec (fMultiHComWord 2 cap).toProtocol
            (compSim (multiHComSimWordOfBitOT 2 cap) D) C Z)) ∧
    (∀ C ∈ ({∅, {0}, {1}, {0, 1}, Finset.univ} : Finset (Finset (Fin 3))),
      let D := dummyAdversary 3 (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3)
      let Z := multiCommitPollEnv 3 1 2
      Computational.Close (exec (multiHComWordProtocolOfBitOT 3 cap) D C Z)
          (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWordOfBitOT 3 cap) C Z) ∧
        Computational.Close (exec (multiHComWordProtocolOfBitOT 3 cap) D C Z)
          (exec (fMultiHComWord 3 cap).toProtocol
            (compSim (multiHComSimWordOfBitOT 3 cap) D) C Z)) :=
  ⟨fun C _ => multiHComOfBitOT_close 2 1 0 C, fun C _ => multiHComOfBitOT_close 3 1 2 C⟩

-- Explicit numeric error bounds at `κ = 10` (`cap 10 = 23`): `n = 2` has `multiHComErr = 0` and
-- advantage `< 1/16`; `n = 3, C = {0}` has 2 crossing pairs and advantage `< 1/8`, strictly below
-- the global bound `multiHComWordOfBitOTErr 3 cap 10` (`> 1/8` and `< 1/4`); and `C = ∅`,
-- `C = Finset.univ`, `n = 1`, and `n = 0` give exact zero-error `PMF` equality.
example {Q R : Type}
    (A₂ : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComOfBitOTCompNetQ 2) MultiHComOfBitOTCompNetR Q R)
    (A₃ : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfBitOTCompNetQ 3) MultiHComOfBitOTCompNetR Q R)
    (Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2) Q R)
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) Q R)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComOfBitOTRealQ 0) (MultiHComOfBitOTRealR 0))
    (Z₁ : Environment 1 (MultiHComInput 1) (MultiHComOutput 1)
      (MultiHComOfBitOTRealQ 1) (MultiHComOfBitOTRealR 1))
    (C₁ : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBitOT 2 cap) (fMultiHComWord 2 cap).toProtocol A₂
        (compSim (multiHComSimWordOfBitOT 2 cap) A₂) {0} Z₂ 10 z < (16 : ℝ≥0)⁻¹ ∧
      advantage (multiHComWordProtocolOfBitOT 3 cap) (fMultiHComWord 3 cap).toProtocol A₃
        (compSim (multiHComSimWordOfBitOT 3 cap) A₃) {0} Z₃ 10 z < (8 : ℝ≥0)⁻¹ ∧
      (8 : ℝ≥0)⁻¹ < multiHComWordOfBitOTErr 3 cap 10 ∧
      multiHComWordOfBitOTErr 3 cap 10 < (4 : ℝ≥0)⁻¹ ∧
      (∀ C ∈ ({∅, Finset.univ} : Finset (Finset (Fin 2))),
        (exec (multiHComWordProtocolOfBitOT 2 cap) (dummyAdversary 2 _ _) C
          (multiCommitPollEnv 2 1 0) κ z).eval =
        (exec (fMultiHComWord 2 cap).toProtocol (multiHComSimWordOfBitOT 2 cap) C
          (multiCommitPollEnv 2 1 0) κ z).eval) ∧
      (∀ C ∈ ({∅, Finset.univ} : Finset (Finset (Fin 3))),
        (exec (multiHComWordProtocolOfBitOT 3 cap) (dummyAdversary 3 _ _) C
          (multiCommitPollEnv 3 1 2) κ z).eval =
        (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWordOfBitOT 3 cap) C
          (multiCommitPollEnv 3 1 2) κ z).eval) ∧
      (exec (multiHComWordProtocolOfBitOT 1 cap) (dummyAdversary 1 _ _) C₁ Z₁ κ z).eval =
        (exec (fMultiHComWord 1 cap).toProtocol (multiHComSimWordOfBitOT 1 cap) C₁ Z₁ κ z).eval ∧
      (exec (multiHComWordProtocolOfBitOT 0 cap) (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
        (exec (fMultiHComWord 0 cap).toProtocol (multiHComSimWordOfBitOT 0 cap) ∅ Z₀ κ z).eval := by
  have hpc3 : pairCount 3 = 3 := by decide
  have hcard3 : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_,
    fun _ hC => eval_exec_multiHComWordOfBitOT_dummy_eq cap (by decide +revert) _ κ z,
    fun _ hC => eval_exec_multiHComWordOfBitOT_dummy_eq cap (by decide +revert) _ κ z,
    eval_exec_multiHComWordOfBitOT_dummy_eq cap (fun i j => by rw [Subsingleton.elim i j]) Z₁ κ z,
    eval_exec_multiHComWordOfBitOT_dummy_eq cap (fun i => i.elim0) Z₀ κ z⟩
  · refine (advantage_multiHComWordOfBitOT_compSim_le cap A₂ {0} Z₂ 10 z).trans_lt ?_
    rw [multiHComErr_of_le_two (by decide)]
    norm_num
  · refine (advantage_multiHComWordOfBitOT_compSim_le cap A₃ {0} Z₃ 10 z).trans_lt ?_
    simp only [multiHComErr, hcard3, Finset.card_singleton, cap]
    norm_num
  · simp only [multiHComWordOfBitOTErr, hpc3, cap]
    norm_num
  · simp only [multiHComWordOfBitOTErr, hpc3, cap]
    norm_num

/-- Polynomial `RuntimeBudget` schedule witness (scaling sampler `encUnary κ`) and zero-state
`RuntimeBudget` rejection for `multiHComWordOfBitOTRuntimeSource`. -/
private theorem multiHComOfBitOT_runtime_check (n : ℕ) [NeZero n] (sender recv : Fin n)
    (C : Finset (Fin n)) (κ₀ : ℕ) :
    let D := dummyAdversary n (MultiHComOfBitOTRealQ n) (MultiHComOfBitOTRealR n)
    let Z := multiCommitPollEnv n sender recv
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let rSrc := multiHComWordOfBitOTRuntimeSource n (multiHComOfBitOTRealNetPort n)
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, rSrc.tester κ (budget κ) D C Z draw ∧
        Game.advantage
          (Computational.sampled (exec (multiHComWordProtocolOfBitOT n cap) D C Z) draw κ)
          (Computational.sampled (exec (fMultiHComWord n cap).toProtocol
            (multiHComSimWordOfBitOT n cap) C Z) draw κ) ≤ multiHComWordOfBitOTErr n cap κ) ∧
      ¬ rSrc.tester κ₀ ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw := by
  intro D Z draw rSrc
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (multiCommitPollEnv_isPPT n sender recv) hdraw (fun _ => 0) (.const 0)
  have wD := multiHComWordOfBitOT_dummyConcreteWitness_of_implicitBroadcast n computable_cap
  exact ⟨⟨budget, hpoly, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, wD.bound κ (budget κ) C Z draw ht⟩⟩,
    fun ⟨_, _, hEnv, _⟩ => Computational.not_withinEnvControlTime_zero_states hEnv⟩

example (C₂ : Finset (Fin 2)) (C₃ : Finset (Fin 3)) (κ₀ : ℕ) :=
  And.intro (multiHComOfBitOT_runtime_check 2 1 0 C₂ κ₀)
    (multiHComOfBitOT_runtime_check 3 1 2 C₃ κ₀)

-- Negative distinguishing witness at `n = 3`, `C = ∅`: `multiCommitPollEnv 3 1 2` separates a
-- broken protocol returning an undelivered `some (.committed 1 0)` from `fMultiHComWord 3 cap` with
-- advantage `1` against every simulator.
example (S : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
    (MultiHComBackdoor 3) (Option (MultiHComOutput 3))
    (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3)) :
    let broken : Protocol 3 (MultiHComInput 3) (MultiHComOutput 3)
        (MultiHComOfBitOTCompNetQ 3) MultiHComOfBitOTCompNetR :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle := fun
            | .inl _ => fun _ => pure (some (.committed 1 0), ())
            | .inr _ => fun _ => pure (.inl .ack, ()) }
    advantage broken (fMultiHComWord 3 cap).toProtocol (dummyAdversary 3 _ _) S ∅
      (multiCommitPollEnv 3 1 2) 0 [] = 1 := by
  intro broken
  have hreal :
      exec broken (dummyAdversary 3 _ _) ∅ (multiCommitPollEnv 3 1 2) 0 [] = pure true := by
    rw [exec_dummyAdversary]
    rfl
  let E := execMachine (fMultiHComWord 3 cap).toProtocol S 0 ∅
  let mkS : (S 0 ∅).State → E.State := fun sS => (sS, MultiHComWordState.init 3)
  have hideal :
      (exec (fMultiHComWord 3 cap).toProtocol S ∅ (multiCommitPollEnv 3 1 2) 0 []).eval =
        PMF.pure false := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hinit : E.init.eval = (S 0 ∅).init.eval.map mkS := by
      simp [E, mkS, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fMultiHComWord, cap, PMF.map]
    change E.init.eval.bind (fun s =>
      (Machine.closeEval (E.runFrom (multiCommitPollEnv 3 1 2 0 []) s)).map Prod.fst) = _
    rw [hinit, PMF.bind_map]
    have hstep (sS : (S 0 ∅).State) :
        (Machine.closeEval (E.runFrom (multiCommitPollEnv 3 1 2 0 []) (mkS sS))).map Prod.fst =
          PMF.pure false := by
      let s' : E.State :=
        (sS, ((MultiHComWordState.init 3).stepInput (1 : Fin 3) (.commit 0 false)).2)
      have hrun : E.runFrom (multiCommitPollEnv 3 1 2 0 []) (mkS sS) = pure (false, s') := rfl
      rw [hrun, Machine.closeEval_pure, PMF.pure_map]
    simp only [Function.comp_def, hstep, PMF.bind_const]
  rw [advantage, hreal, ProbComp.eval_pure, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]

end MultiHComWordOfBitOT

end CslibFrontierTests.Crypto.OTCommitment
