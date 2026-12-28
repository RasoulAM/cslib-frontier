/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Certificate for `comAndSimWord`

Certifies uniform strict PPT (`comAndSimWord_isPPT`) for the word-state straight-line simulator
`comAndSimWord cap` (defined in `ComAnd.WordState.Core`; exact execution equivalence with
`comAndSim cap` is `eval_exec_comAndSimWord_eq` in `ComAnd.WordState.Equiv`, #1212) over
`comAndIdealNetPort` and `comAndRealNetPort`.

The per-activation oracle-PPT certificate is
`ComAndWordInternal.isOraclePPTOn_comAndSimWord_wordHandle` (`ComAnd.WordState.PolyTime`); this file
proves the polynomial encoded-state growth bound and assembles `comAndSimWord_isPPT`.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndSimWord_isPPT`: uniform strict-PPT certificate for
  `comAndSimWord` over `comAndIdealNetPort` and `comAndRealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_comAndSimWord`: uniform strict-PPT closure of
  `compSim (comAndSimWord cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.
* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_comAndSimWord`: `comAndSimWord cap` is itself
  `SteadyAdversaryAdmissible`, so an outer simulator can be composed with it.

## Scope and guarantees

For any `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`,
`comAndSimWord_isPPT` certifies `Adversary.IsPPT` over `comAndIdealNetPort` and
`comAndRealNetPort`: every handler activation is uniform strict oracle PPT on the encoded state and
query, and the encoded word state grows by at most a polynomial in the query length and `κ`,
independently of the reply bound. All definitions operate inside the two-party static-corruption
pull-based word-port UC model (`WordInterface.lean` and `PPT.lean`); no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability ComAndWordInternal

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp FComAndRoutedSpecW α) :
    FunctionOracleComp Unit α := ProbOracleComp.lowerWith (WordInterface.net comAndIdealNetPort) b p

private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

/-! ### Encoded-state growth bounds and `comAndSimWord_isPPT` -/

private abbrev slen (s : ComAndSimWordState) : ℕ := (encComAndSimWordState s).length

private theorem length_encComAndSimWordState (s : ComAndSimWordState) :
    slen s = 2 * (encHCom2WordState s.simHCom).length +
      2 * (encList (encProd encNat encSimProverState) s.prover0).length +
      2 * (encList (encProd encNat encSimProverState) s.prover1).length +
      2 * (encList (encProd encNat encVerifierProofState) s.verifier0).length +
      (encList (encProd encNat encVerifierProofState) s.verifier1).length + 4 := by
  enc_len [slen, encComAndSimWordState_apply, encComAndSimWordStateFields]

private theorem length_encList_updateFirst_le {α : Type} (enc : α ↪ List Bool)
    {k d : ℕ} {f : α → α} (hf : ∀ v, (enc (f v)).length ≤ (enc v).length + d)
    (l : List (ℕ × α)) :
    (encList (encProd encNat enc) (updateFirst k f l)).length ≤
      (encList (encProd encNat enc) l).length + 2 * d := by
  induction l with
  | nil => simp [updateFirst]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    dsimp only [updateFirst]
    split_ifs
    · have hv := hf v
      enc_len [encList_cons] at hv ⊢
    · enc_len [encList_cons] at ih ⊢

private theorem len_encSimProverState (st : SimProverState) :
    (encSimProverState st).length = match st with
      | .idle => 1
      | .committed idA idB => 4 * (encNat idA).length + 2 * (encNat idB).length + 5
      | .responded idA idB es tBits =>
        4 * (encNat idA).length + 2 * (encNat idB).length + 2 * es.length + tBits.length + 6 := by
  cases st with
  | idle => rfl
  | committed idA idB =>
    change (true :: encProd (encProd encNat encNat)
      (encSum encUnit (encProd encBits encBits)) ((idA, idB), .inl ())).length = _
    have hu : (encUnit ()).length = 0 := rfl
    enc_len [hu]
  | responded idA idB es tBits =>
    change (true :: encProd (encProd encNat encNat)
      (encSum encUnit (encProd encBits encBits)) ((idA, idB), .inr (es, tBits))).length = _
    enc_len

/-- Exact encoded bit length of `ComAndWordInternal.encVerifierProofState`. -/
theorem ComAndWordInternal.len_encVerifierProofState (st : VerifierProofState) :
    (encVerifierProofState st).length = match st with
      | .idle => 1
      | .aborted => 2
      | .verified idA idB => 4 * (encNat idA).length + 2 * (encNat idB).length + 5
      | .challenged idA idB es =>
        4 * (encNat idA).length + 2 * (encNat idB).length + es.length + 6 := by
  cases st with
  | idle => rfl
  | aborted => rfl
  | verified idA idB =>
    change (true :: true :: encProd (encProd encNat encNat)
      (encSilentOption encBits) ((idA, idB), none)).length = _
    have hnone : (encSilentOption encBits none).length = 0 := rfl
    enc_len [hnone]
  | challenged idA idB es =>
    change (true :: true :: encProd (encProd encNat encNat)
      (encSilentOption encBits) ((idA, idB), some es)).length = _
    have hsome : (encSilentOption encBits (some es)).length = es.length + 1 := by
      simp [encSilentOption]
    enc_len [hsome]

private theorem slen_setProverList_le (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × SimProverState)) {d : ℕ}
    (h : (encList (encProd encNat encSimProverState) l).length ≤
      (encList (encProd encNat encSimProverState) (s.proverList sender)).length + d) :
    slen (s.setProverList sender l) ≤ slen s + 2 * d := by
  by_cases hs : sender = 0 <;>
    simp only [ComAndSimWordState.setProverList, ComAndSimWordState.proverList, hs,
      ↓reduceIte] at h ⊢ <;>
    rw [length_encComAndSimWordState, length_encComAndSimWordState] <;> dsimp only <;> omega

private theorem slen_setVerifierList_le (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × VerifierProofState)) {d : ℕ}
    (h : (encList (encProd encNat encVerifierProofState) l).length ≤
      (encList (encProd encNat encVerifierProofState) (s.verifierList sender)).length + d) :
    slen (s.setVerifierList sender l) ≤ slen s + 2 * d := by
  by_cases hs : sender = 0 <;>
    simp only [ComAndSimWordState.setVerifierList, ComAndSimWordState.verifierList, hs,
      ↓reduceIte] at h ⊢ <;>
    rw [length_encComAndSimWordState, length_encComAndSimWordState] <;> dsimp only <;> omega

private theorem length_respondProver_le (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (es tBits : List Bool) :
    slen (s.respondProver sender idD es tBits) ≤
      slen s + 8 * es.length + 4 * tBits.length + 4 :=
  (slen_setProverList_le s sender _ (length_encList_updateFirst_le encSimProverState (k := idD)
    (d := 2 * es.length + tBits.length + 1)
    (fun v => by cases v <;> simp only [respondEntry, len_encSimProverState] <;> omega) _)).trans
    (by omega)

private theorem length_verifyOrAbort_le (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ) :
    slen (s.verifyVerifier sender idD) ≤ slen s ∧ slen (s.abortVerifier sender idD) ≤ slen s :=
  ⟨(slen_setVerifierList_le s sender _ (length_encList_updateFirst_le encVerifierProofState
      (k := idD) (d := 0) (fun v => by
        cases v <;> simp only [verifyEntry, len_encVerifierProofState] <;> omega) _)).trans
      (by omega),
   (slen_setVerifierList_le s sender _ (length_encList_updateFirst_le encVerifierProofState
      (k := idD) (d := 0) (fun v => by
        cases v <;> simp only [abortEntry, len_encVerifierProofState] <;> omega) _)).trans
      (by omega)⟩

private theorem length_setProver_committed_le (s : ComAndSimWordState) (sender : Fin 2)
    (idD idA idB : ℕ) :
    slen (s.setProver sender idD (.committed idA idB)) ≤
      slen s + 8 * (encNat idD).length + 16 * (encNat idA).length + 8 * (encNat idB).length +
        28 := by
  have hc := len_encSimProverState (.committed idA idB)
  by_cases hs : sender = 0 <;>
    simp only [ComAndSimWordState.setProver, ComAndSimWordState.setProverList,
      ComAndSimWordState.proverList, hs, ↓reduceIte] <;>
    rw [length_encComAndSimWordState, length_encComAndSimWordState] <;>
    enc_len [encList_cons, hc]

private theorem length_setVerifier_challenged_le (s : ComAndSimWordState) (sender : Fin 2)
    (idD idA idB : ℕ) (es : List Bool) :
    slen (s.setVerifier sender idD (.challenged idA idB es)) ≤
      slen s + 8 * (encNat idD).length + 16 * (encNat idA).length +
        8 * (encNat idB).length + 4 * es.length + 30 := by
  have hc := len_encVerifierProofState (.challenged idA idB es)
  by_cases hs : sender = 0 <;>
    simp only [ComAndSimWordState.setVerifier, ComAndSimWordState.setVerifierList,
      ComAndSimWordState.verifierList, hs, ↓reduceIte] <;>
    rw [length_encComAndSimWordState, length_encComAndSimWordState] <;>
    enc_len [encList_cons, hc]

private theorem slen_setSimHCom_le (s : ComAndSimWordState) {h' : HCom2WordState} {d : ℕ}
    (hh : (encHCom2WordState h').length ≤ (encHCom2WordState s.simHCom).length + d) :
    slen { s with simHCom := h' } ≤ slen s + 2 * d := by
  rw [length_encComAndSimWordState, length_encComAndSimWordState]
  dsimp only
  omega

private theorem length_setBank_le (s : ComAndSimWordState) (sender : Fin 2)
    {b : HComWordState} {d : ℕ}
    (hb : (encHComWordState b).length ≤ (encHComWordState (s.simHCom.bank sender)).length + d) :
    slen (s.setBank sender b) ≤ slen s + 4 * d :=
  (slen_setSimHCom_le s (length_encHCom2WordState_setBank_le s.simHCom sender hb)).trans
    (by omega)

/-- Every bit list in the support of `(sampleBits k).eval` has length `k`. -/
theorem length_sampleBits_of_mem_eval_support {k : ℕ} {bs : List Bool}
    (h : bs ∈ (ProbComp.eval (sampleBits k)).support) : bs.length = k := by
  rw [eval_sampleBits, PMF.mem_support_map_iff] at h
  rcases h with ⟨f, -, rfl⟩
  simp

private theorem mem_low_sample_iff {α : Type} {lim : ℕ} {p : ProbComp α} {a : α} :
    a ∈ OracleComp.support (low lim (ProbOracleComp.sample p)) ↔ a ∈ (ProbComp.eval p).support := by
  dsimp only [low]
  rw [ProbOracleComp.lowerWith_sample]
  exact Iff.of_eq (congrArg (a ∈ ·) (ProbOracleComp.support_sample
    (spec := fun _ : (WordInterface.net comAndIdealNetPort).Channel × List Bool => List Bool) p))

private theorem growth_syncProofWord (C : Finset (Fin 2)) (c lim : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimWordState) {s1 : ComAndSimWordState}
    (hs1 : s1 ∈ OracleComp.support (low lim (simSyncProofWord C c sender idD s))) :
    slen s1 ≤ slen s + 32 * (Nat.log2 c + 1) + 28 := by
  dsimp only [simSyncProofWord, syncIfWord] at hs1
  by_cases hskip : (decide (sender ∈ C) || decide (s.prover sender idD ≠ .idle) ||
      !decide (idD < c)) = true <;> simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hs1
  · rw [WordInterface.eq_of_mem_lowerWith_pure hs1]
    omega
  · have hD : idD < c := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        not_or, not_not] at hskip
      exact hskip.2
    obtain ⟨r, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hs1
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    rcases r with _ | (_ | (_ | _ | ⟨_, idA, idB, _⟩ | _)) <;> dsimp only <;> try omega
    split_ifs with hab
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      have hlog := length_encNat_le_log2 hD.le
      have hA := length_encNat_le_log2 hab.1.le
      have hB := length_encNat_le_log2 hab.2.le
      have hset := length_setProver_committed_le s sender idD idA idB
      omega
    · omega

private theorem growth_stepBackdoorWord (C : Finset (Fin 2)) (c κ : ℕ) (s : ComAndSimWordState)
    (sender : Fin 2) (bq : HComBackdoor) :
    slen (s.stepBackdoorWord C c κ sender bq).2 ≤
      slen s + 16 * (hcom2BackPort.query ⟨sender, bq⟩).length + 32 := by
  have hq : (hcomBackPort.query bq).length ≤ (hcom2BackPort.query ⟨sender, bq⟩).length := by
    change (encHComBackdoor bq).length ≤ (encHCom2Backdoor ⟨sender, bq⟩).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields]
  cases bq with
  | queryCommit _ | queryOpen _ =>
    dsimp [ComAndSimWordState.stepBackdoorWord]
    omega
  | abort =>
    exact (length_setBank_le s sender (d := 0)
      ((length_encHComWordState_abort _).le.trans (Nat.le_add_right _ 0))).trans (by omega)
  | deliverCommit id =>
    dsimp only [ComAndSimWordState.stepBackdoorWord]
    split_ifs <;> dsimp only <;> try omega
    have hid := (length_encNat_deliverCommit_le_hcomBackPort id).trans hq
    exact (length_setBank_le s sender
      (length_encHComWordState_cons_comDelivered_le _ id)).trans (by omega)
  | deliverOpen ids =>
    dsimp only [ComAndSimWordState.stepBackdoorWord]
    split_ifs <;> dsimp only <;> try omega
    have hids := (length_encList_deliverOpen_le_hcomBackPort ids).trans hq
    exact (length_setBank_le s sender
      (length_encHComWordState_cons_openDelivered_le _ ids)).trans (by omega)

private theorem growth_syncSlot_and_open (C : Finset (Fin 2)) (c κ lim : ℕ) (sender : Fin 2)
    (s : ComAndSimWordState) :
    (∀ id s1, s1 ∈ OracleComp.support (low lim (simSyncSlotWord C c κ sender id s)) →
      slen s1 ≤ slen s + 32 * (encNat id).length + 32 * (Nat.log2 c + 1) + 40) ∧
    (∀ ids s1, s1 ∈ OracleComp.support (low lim (simSyncUserOpenWord C c sender ids s)) →
      slen s1 ≤ slen s + 32 * (encList encNat ids).length + 40) := by
  refine ⟨fun id s1 hs1 => ?_, fun ids s1 hs1 => ?_⟩
  · dsimp only [simSyncSlotWord] at hs1
    rcases WordInterface.mem_lowerWith_ite hs1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [WordInterface.eq_of_mem_lowerWith_pure h1]
      omega
    rcases WordInterface.mem_lowerWith_ite h1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · dsimp only [syncIfWord] at h2
      rcases WordInterface.mem_lowerWith_ite h2 with ⟨-, h3⟩ | ⟨-, h3⟩
      · rw [WordInterface.eq_of_mem_lowerWith_pure h3]
        omega
      obtain ⟨r, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h3
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      rcases r with _ | (_ | (_ | _ | _ | _)) <;> dsimp only <;> try omega
      have hh := length_encHCom2WordState_setBankBit_le s.simHCom sender id false
      rw [Nat.add_assoc] at hh
      exact (slen_setSimHCom_le s hh).trans (by omega)
    · rcases WordInterface.mem_lowerWith_ite h2 with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact (growth_syncProofWord C c lim sender _ s h3).trans (by omega)
      · rw [WordInterface.eq_of_mem_lowerWith_pure h3]
        omega
  · dsimp only [simSyncUserOpenWord, syncIfWord] at hs1
    rcases WordInterface.mem_lowerWith_ite hs1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [WordInterface.eq_of_mem_lowerWith_pure h1]
      omega
    obtain ⟨r, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    rcases r with _ | (_ | (_ | ⟨_, v⟩ | _ | _)) <;> dsimp only <;> try omega
    have hh := length_encHCom2WordState_setBankOpened_le s.simHCom sender ids v
    rw [Nat.add_assoc] at hh
    exact (slen_setSimHCom_le s hh).trans (by omega)

private theorem bounds_of_mem_low_pure {lim B G : ℕ} {r : RoutedNetR HComAndOutput ComAndFullNetR}
    {s' : ComAndSimWordState} {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low lim (pure (r, s'))))
    (hr : (comAndRealNetPort.reply r).length ≤ slen s' + B) (hs : slen s' ≤ G) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + B ∧ slen y.2 ≤ G := by
  rw [WordInterface.eq_of_mem_lowerWith_pure hy]
  exact ⟨hr, hs⟩

private theorem length_reply_ann_challenge_le (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) :
    (comAndRealNetPort.reply (.inr (.inl (.proofAnn (s.prover sender idD).ann?)))).length ≤
        slen s + 16 ∧
      ∀ {idA idB : ℕ} {es : List Bool}, s.verifier sender idD = .challenged idA idB es →
        (comAndRealNetPort.reply (.inr (.inl (.challenge (some es))))).length ≤ slen s + 16 := by
  have hget {α : Type} (enc : α ↪ List Bool) (l : List (ℕ × α)) (d : α) :
      (enc ((l.lookup idD).getD d)).length ≤
        (encList (encProd encNat enc) l).length + (enc d).length := by
    cases h : l.lookup idD with
    | none => simp
    | some v =>
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
      have h1 : (encProd encNat enc (idD, v)).length ≤
          ((l₁ ++ (idD, v) :: l₂).map fun a => (encProd encNat enc a).length).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, by simp, rfl⟩)
      have h3 : (enc v).length ≤ (encProd encNat enc (idD, v)).length := by enc_len
      exact (h3.trans (h1.trans (sum_length_le_length_encList _ _))).trans (Nat.le_add_right _ _)
  have hls : (encList (encProd encNat encSimProverState) (s.proverList sender)).length +
      (encList (encProd encNat encVerifierProofState) (s.verifierList sender)).length ≤ slen s := by
    have hl := length_encComAndSimWordState s
    by_cases hs : sender = 0 <;>
      simp only [ComAndSimWordState.proverList, ComAndSimWordState.verifierList, hs,
        ↓reduceIte] <;> omega
  have hp : (encSimProverState (s.prover sender idD)).length ≤ slen s + 1 :=
    (hget encSimProverState (s.proverList sender) .idle).trans (by
      have : (encSimProverState .idle).length = 1 := rfl
      omega)
  have hv : (encVerifierProofState (s.verifier sender idD)).length ≤ slen s + 1 :=
    (hget encVerifierProofState (s.verifierList sender) .idle).trans (by
      have : (encVerifierProofState .idle).length = 1 := rfl
      omega)
  refine ⟨?_, fun {idA idB es} h => ?_⟩
  · have hnone : (comAndRealNetPort.reply (.inr (.inl (.proofAnn none)))).length ≤ 16 := by decide
    have hsome (a b : ℕ) :
        (comAndRealNetPort.reply (.inr (.inl (.proofAnn (some (a, b)))))).length =
          2 * (encNat a).length + (encNat b).length + 5 := by
      change (encSum _ (encSum encComAndNetR _) _).length = _
      enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]
    have hlv := len_encSimProverState (s.prover sender idD)
    generalize s.prover sender idD = st at hp hlv ⊢
    cases st <;> simp only [SimProverState.ann?, hsome] <;> dsimp only at hlv <;> omega
  · have hrep : (comAndRealNetPort.reply (.inr (.inl (.challenge (some es))))).length =
        es.length + 5 := by
      change (encSum _ (encSum encComAndNetR _) _).length = _
      enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]
    have hlv := len_encVerifierProofState (.challenged idA idB es)
    rw [h] at hv
    dsimp only at hlv
    omega

private theorem growth_handle_sendChallenge (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) (sender : Fin 2)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (idA idB idD : ℕ)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.sendChallenge sender idA idB idD))) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧
      slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query
        (.inr (.inl (.sendChallenge sender idA idB idD)))).length +
        32 * (Nat.log2 (cap p.secParam) + 1) + 12 * p.secParam + 96 := by
  have hnone : (comAndRealNetPort.reply (.inr (.inl (.challenge none)))).length ≤ 16 := by decide
  dsimp only [comAndSimWordHandle] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted <;> simp only [hv, ↓reduceIte] at hy
  · exact bounds_of_mem_low_pure hy (by omega) (by omega)
  obtain ⟨s1, hs1, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  have hs1L :=
    growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hs1
  cases hvf : s1.verifier sender idD with
  | challenged idA' idB' es' =>
    simp only [hvf] at hcont
    have hc := (length_reply_ann_challenge_le s1 sender idD).2 hvf
    split_ifs at hcont <;> exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  | verified _ _ | aborted =>
    simp only [hvf] at hcont
    exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  | idle =>
    simp only [hvf] at hcont
    rcases WordInterface.mem_lowerWith_ite hcont with ⟨-, hcont⟩ | ⟨-, hcont⟩
    · obtain ⟨es, hes, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
      have hlen := length_sampleBits_of_mem_eval_support (mem_low_sample_iff.mp hes)
      have hq : (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
          (comAndRealNetPort.query (.inr (.inl (.sendChallenge sender idA idB idD)))).length := by
        change _ ≤ (encSum _ (encSum encComAndNetQ _) _).length
        enc_len [encComAndNetQ_apply, encComAndNetQ_toSum]
      have hset := length_setVerifier_challenged_le s1 sender idD idA idB es
      have hver : (s1.setVerifier sender idD (.challenged idA idB es)).verifier sender idD =
          .challenged idA idB es := by
        fin_cases sender <;> simp [ComAndSimWordState.verifier, ComAndSimWordState.setVerifier,
          ComAndSimWordState.verifierList, ComAndSimWordState.setVerifierList]
      have hc := (length_reply_ann_challenge_le _ sender idD).2 hver
      exact bounds_of_mem_low_pure hret (by omega) (by omega)
    · exact bounds_of_mem_low_pure hcont (by omega) (by omega)

private theorem growth_handle_deliverChallenge (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) (sender : Fin 2)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (idD : ℕ) (es : List Bool)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.deliverChallenge sender idD es))) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧
      slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query
        (.inr (.inl (.deliverChallenge sender idD es)))).length +
        32 * (Nat.log2 (cap p.secParam) + 1) + 12 * p.secParam + 96 := by
  have hAck : (comAndRealNetPort.reply (.inr (.inl .ack))).length ≤ 16 := by decide
  dsimp only [comAndSimWordHandle] at hy
  by_cases hC : sender ∈ p.corrupted <;> simp only [hC, ↓reduceIte] at hy
  · exact bounds_of_mem_low_pure hy (by omega) (by omega)
  obtain ⟨s1, hs1, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  have hs1L :=
    growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s hs1
  cases hpr : s1.prover sender idD <;> simp only [hpr] at hcont
  · exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  · split_ifs at hcont with hlen
    · obtain ⟨tb, htb, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
      have htbl := length_sampleBits_of_mem_eval_support (mem_low_sample_iff.mp htb)
      have hrp := length_respondProver_le s1 sender idD es tb
      exact bounds_of_mem_low_pure hret (by omega) (by omega)
    · exact bounds_of_mem_low_pure hcont (by omega) (by omega)
  · exact bounds_of_mem_low_pure hcont (by omega) (by omega)

private theorem growth_handle_finishVerify (cap : ℕ → ℕ) (p : PPTParam 2)
    (s : ComAndSimWordState) {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (sender : Fin 2) (idD : ℕ)
    (hy : y ∈ OracleComp.support (low p.replyBound (comAndSimWordHandle cap p.secParam p.corrupted
      (.inr (.inl (.finishVerify sender idD))) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧ slen y.2 ≤ slen s := by
  have hAck : (comAndRealNetPort.reply (.inr (.inl .ack))).length ≤ 16 := by decide
  have hvo := length_verifyOrAbort_le s sender idD
  dsimp only [comAndSimWordHandle] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted <;> simp only [hv, ↓reduceIte] at hy
  · exact bounds_of_mem_low_pure hy (by omega) le_rfl
  cases hvf : s.verifier sender idD <;> simp only [hvf] at hy <;>
    try exact bounds_of_mem_low_pure hy (by omega) le_rfl
  rename_i idA idB es
  split_ifs at hy <;> try exact bounds_of_mem_low_pure hy (by omega) le_rfl
  cases hev : evalVerifyAuxWord p.corrupted (cap p.secParam) p.secParam s sender idD idA idB
      es p.secParam <;> simp only [hev] at hy <;>
    try exact bounds_of_mem_low_pure hy (by omega) le_rfl
  · obtain ⟨-, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
    exact bounds_of_mem_low_pure hret (by omega) hvo.1
  · obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    exact bounds_of_mem_low_pure hret (by omega) hvo.2

private theorem growth_handle_net (cap : ℕ → ℕ) (p : PPTParam 2) (nq : ComAndNetQ)
    (s : ComAndSimWordState)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted (.inr (.inl nq)) s))) :
    (comAndRealNetPort.reply y.1).length ≤ slen y.2 + 16 ∧
      slen y.2 ≤ slen s + 32 * (comAndRealNetPort.query (.inr (.inl nq))).length +
        32 * (Nat.log2 (cap p.secParam) + 1) + 12 * p.secParam + 96 := by
  cases nq with
  | sendChallenge sender idA idB idD =>
    exact growth_handle_sendChallenge cap p s sender idA idB idD hy
  | deliverChallenge sender idD es =>
    exact growth_handle_deliverChallenge cap p s sender idD es hy
  | finishVerify sender idD =>
    exact (growth_handle_finishVerify cap p s sender idD hy).imp_right (·.trans (by omega))
  | readProof sender idD =>
    have hnone : (comAndRealNetPort.reply (.inr (.inl (.proofAnn none)))).length ≤ 16 := by decide
    dsimp only [comAndSimWordHandle] at hy
    by_cases hC : sender ∈ p.corrupted <;> simp only [hC, ↓reduceIte] at hy
    · exact bounds_of_mem_low_pure hy (by omega) (by omega)
    obtain ⟨s1, hs1, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    exact bounds_of_mem_low_pure hret (length_reply_ann_challenge_le s1 sender idD).1
      ((growth_syncProofWord p.corrupted (cap p.secParam) p.replyBound sender idD s
        hs1).trans (by omega))

private theorem length_encNat_le_hcom2BackPort_query (sender : Fin 2) (id : ℕ) :
    (encNat id).length ≤ (hcom2BackPort.query ⟨sender, .queryCommit id⟩).length ∧
      (encNat id).length ≤ (hcom2BackPort.query ⟨sender, .deliverCommit id⟩).length := by
  refine ⟨?_, ?_⟩
  all_goals
    change _ ≤ (encHCom2Backdoor ⟨sender, _⟩).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields, encHComBackdoor_apply, encHComBackdoor_toSum]

private theorem length_encList_le_hcom2BackPort_query (sender : Fin 2) (ids : List ℕ) :
    (encList encNat ids).length ≤ (hcom2BackPort.query ⟨sender, .queryOpen ids⟩).length ∧
      (encList encNat ids).length ≤ (hcom2BackPort.query ⟨sender, .deliverOpen ids⟩).length := by
  refine ⟨?_, ?_⟩
  all_goals
    change _ ≤ (encHCom2Backdoor ⟨sender, _⟩).length
    rw [encHCom2Backdoor_apply]
    enc_len [encHCom2BackdoorFields, encHComBackdoor_apply, encHComBackdoor_toSum]

private theorem length_partyQuery_le_real (i : Fin 2) (cmd : HComInput) :
    (hcomPartyPort.query (i, cmd)).length ≤
      (comAndRealNetPort.query (.inr (.inr (.inl (i, cmd))))).length := by
  change _ ≤ (encSum _ (encSum _ (encSum hcomPartyPort.query _)) _).length
  enc_len

private theorem length_backQuery_le_real (sender : Fin 2) (bq : HComBackdoor) :
    (hcom2BackPort.query ⟨sender, bq⟩).length ≤
      (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length := by
  change _ ≤ (encSum _ (encSum _ (encSum _ hcom2BackPort.query)) _).length
  enc_len

private theorem length_encHComOutput_opt_le (o : Option HComOutput) :
    (encSilentOption encHComOutput o).length ≤ match o with
      | none | some .aborted => 4
      | some (.committed id) => (encNat id).length + 4
      | some (.openedLin ids _) => 2 * (encList encNat ids).length + 6 := by
  rcases o with _ | (_ | ⟨ids, v⟩ | _)
  · decide
  · simp only [encSilentOption_some, List.length_cons]
    enc_len [encHComOutput_apply, encHComOutput_toSum]
  · have hv : (encBool v).length = 1 := by cases v <;> rfl
    simp only [encSilentOption_some, List.length_cons]
    enc_len [encHComOutput_apply, encHComOutput_toSum, hv]
  · have hu : (encUnit ()).length = 0 := rfl
    simp only [encSilentOption_some, List.length_cons]
    enc_len [encHComOutput_apply, encHComOutput_toSum, hu]

private theorem length_hcomQuery_payload_le (i : Fin 2) (id : ℕ) (ids : List ℕ) :
    (encNat id).length ≤ (hcomPartyPort.query (i, .queryCommit id)).length ∧
      (encList encNat ids).length ≤ (hcomPartyPort.query (i, .queryOpen ids)).length := by
  refine ⟨?_, ?_⟩
  all_goals
    change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput _).length
    enc_len [encHComInput_apply, encHComInput_toSum]

private theorem length_reply_hcomStep_le (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2)
    (s : ComAndSimWordState) :
    (∀ i cmd, (comAndRealNetPort.reply
        (.inr (.inr (.inl (s.stepReceiverWord C c κ sender cmd))))).length ≤
      2 * (comAndRealNetPort.query (.inr (.inr (.inl (i, cmd))))).length + 16) ∧
    ∀ bq, (comAndRealNetPort.reply
        (.inr (.inr (.inr (s.stepBackdoorWord C c κ sender bq).1)))).length ≤
      2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length + 16 := by
  have hr (o : Option HComOutput) :
      (comAndRealNetPort.reply (.inr (.inr (.inl o)))).length =
          (encSilentOption encHComOutput o).length + 3 ∧
        (comAndRealNetPort.reply (.inr (.inr (.inr o)))).length =
          (encSilentOption encHComOutput o).length + 3 :=
    ⟨by
      change (encSum _ (encSum _ (encSum (encSilentOption encHComOutput) _)) _).length = _
      enc_len,
     by
      change (encSum _ (encSum _ (encSum _ (encSilentOption encHComOutput))) _).length = _
      enc_len⟩
  refine ⟨fun i cmd => ?_, fun bq => ?_⟩
  · have hq := length_partyQuery_le_real i cmd
    have hopt : (encSilentOption encHComOutput (s.stepReceiverWord C c κ sender cmd)).length ≤
        2 * (hcomPartyPort.query (i, cmd)).length + 6 := by
      refine (length_encHComOutput_opt_le _).trans ?_
      cases cmd with
      | commit _ _ | openLin _ => exact Nat.le_add_left _ _
      | queryCommit id =>
        have hid := (length_hcomQuery_payload_le i id []).1
        dsimp only [ComAndSimWordState.stepReceiverWord]
        split_ifs <;> dsimp only <;> omega
      | queryOpen ids =>
        have hids := (length_hcomQuery_payload_le i 0 ids).2
        dsimp only [ComAndSimWordState.stepReceiverWord]
        cases s.virtualOpened C c κ sender ids <;> split_ifs <;> dsimp only <;> omega
    rw [(hr _).1]
    omega
  · have hq := length_backQuery_le_real sender bq
    have hopt : (encSilentOption encHComOutput (s.stepBackdoorWord C c κ sender bq).1).length ≤
        2 * (hcom2BackPort.query ⟨sender, bq⟩).length + 6 := by
      refine (length_encHComOutput_opt_le _).trans ?_
      cases bq with
      | abort => exact Nat.le_add_left _ _
      | deliverCommit _ | deliverOpen _ =>
        dsimp only [ComAndSimWordState.stepBackdoorWord]
        split_ifs <;> exact Nat.le_add_left _ _
      | queryCommit id =>
        have hid := (length_encNat_le_hcom2BackPort_query sender id).1
        dsimp only [ComAndSimWordState.stepBackdoorWord]
        split_ifs <;> dsimp only <;> omega
      | queryOpen ids =>
        have hids := (length_encList_le_hcom2BackPort_query sender ids).1
        dsimp only [ComAndSimWordState.stepBackdoorWord]
        cases s.virtualOpened C c κ sender ids <;> dsimp only <;>
          (try split_ifs) <;> (try dsimp only) <;> omega
    rw [(hr _).2]
    omega

private theorem growth_handle_backdoor (cap : ℕ → ℕ) (p : PPTParam 2) (sender : Fin 2)
    (bq : HComBackdoor) (s : ComAndSimWordState)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted (.inr (.inr (.inr ⟨sender, bq⟩))) s))) :
    (comAndRealNetPort.reply y.1).length ≤
        slen y.2 + (2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length + 16) ∧
      slen y.2 ≤ slen s + 48 * (hcom2BackPort.query ⟨sender, bq⟩).length +
        32 * (Nat.log2 (cap p.secParam) + 1) + 80 := by
  have hbd : ∀ s1 bq' fwd, y ∈ OracleComp.support
      (low p.replyBound (simBackdoorStepWord p.corrupted (cap p.secParam) p.secParam
        s1 sender bq' fwd)) →
      (comAndRealNetPort.reply y.1).length ≤ slen y.2 +
          (2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq'⟩)))).length + 16) ∧
        slen y.2 ≤ slen s1 + 16 * (hcom2BackPort.query ⟨sender, bq'⟩).length + 32 := by
    intro s1 bq' fwd h1
    dsimp only [simBackdoorStepWord] at h1
    obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
    exact bounds_of_mem_low_pure hret ((length_reply_hcomStep_le p.corrupted (cap p.secParam)
        p.secParam sender s1).2 bq' |>.trans (Nat.le_add_left _ _))
      (growth_stepBackdoorWord p.corrupted (cap p.secParam) p.secParam s1 sender bq')
  have hsync := growth_syncSlot_and_open p.corrupted (cap p.secParam) p.secParam p.replyBound
    sender s
  dsimp only [comAndSimWordHandle] at hy
  cases bq with
  | abort => exact (hbd s .abort true hy).imp_right (·.trans (by omega))
  | queryCommit id | deliverCommit id =>
    obtain ⟨s1, hs1, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have := hsync.1 id s1 hs1
    have := hbd s1 _ _ h2
    have := length_encNat_le_hcom2BackPort_query sender id
    omega
  | queryOpen ids | deliverOpen ids =>
    obtain ⟨s1, hs1, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have := hsync.2 ids s1 hs1
    have := hbd s1 _ _ h2
    have := length_encList_le_hcom2BackPort_query sender ids
    omega

private theorem growth_handle_all (cap : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (s : ComAndSimWordState)
    {y : RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (comAndSimWordHandle cap p.secParam p.corrupted q s))) :
    (comAndRealNetPort.reply y.1).length ≤
        slen y.2 + (2 * (comAndRealNetPort.query q).length + 16) ∧
      slen y.2 ≤ slen s + 48 * (comAndRealNetPort.query q).length +
        32 * (Nat.log2 (cap p.secParam) + 1) + 12 * p.secParam + 128 := by
  have hinl : (comAndRealNetPort.reply (.inl none)).length ≤ 16 := by decide
  have hnone : (comAndRealNetPort.reply (.inr (.inr (.inl none)))).length ≤ 16 := by decide
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
  · dsimp only [comAndSimWordHandle] at hy
    exact bounds_of_mem_low_pure hy (by omega) (by omega)
  · exact (growth_handle_net cap p nq s hy).imp (·.trans (by omega)) (·.trans (by omega))
  · dsimp only [comAndSimWordHandle] at hy
    by_cases hi : i ∉ p.corrupted
    · simp only [hi] at hy
      exact bounds_of_mem_low_pure hy (by omega) (by omega)
    · simp only [hi, ↓reduceIte] at hy
      have hq := length_partyQuery_le_real i cmd
      have hstep := length_encHCom2WordState_stepInput_le (i, cmd) s.simHCom
      have hr := (length_reply_hcomStep_le p.corrupted (cap p.secParam) p.secParam (1 - i) s).1 i
        cmd
      dsimp only at hstep
      cases cmd with
      | queryCommit _ | queryOpen _ => exact bounds_of_mem_low_pure hy (by omega) (by omega)
      | commit _ _ | openLin _ =>
        obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        refine bounds_of_mem_low_pure hret ?_ ?_
        · dsimp only [HCom2WordState.stepInput, HComWordState.stepSender]
          split_ifs <;> exact hnone.trans (by omega)
        rw [length_encComAndSimWordState, length_encComAndSimWordState]
        dsimp only
        omega
  · have hq := length_backQuery_le_real sender bq
    exact (growth_handle_backdoor cap p sender bq s hy).imp_right (·.trans (by omega))

private theorem log2_le_length_encNat (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos n with h0 | _
  · simp [h0]
  · exact Nat.log2_le_size _

private noncomputable def comAndSimWordCertificate {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (comAndSimWord cap)
      (WordInterface.net comAndIdealNetPort) (WordInterface.net comAndRealNetPort) :=
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => ComAndSimWordState.init (extCap cap p.secParam))
      encP encComAndSimWordState := by
    have hκb : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [encP])
    unfold encP
    realize_ppt [ComAndSimWordState.init, HCom2WordState.init, HComWordState.init, extCap]
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    48 * (comAndRealNetPort.query (comAndRealNetPort.queryDecoder.decode w)).length +
      32 * ((encNat (cap p.secParam)).length + 1) + 12 * p.secParam + 128
  have hg_poly : PolyBounded (fun pair : PPTParam 2 × List Bool =>
      (encProd encP encBits pair).length) (fun pair => g pair.1 pair.2) := by
    have hq := comAndRealNetPort.queryDecoder.computableInPolyTime
    have hc := (hcap.comp (by realize_ppt [encP] : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd encP encBits) encUnary)).polyBounded_length
    dsimp only [g]
    growth_poly [encP, hq, hc]
  { codec _ _ := WordCodec.ofDecoder comAndSimWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [comAndSimWord]
      simp only [map_pure]
      rfl
    handle := isOraclePPTOn_comAndSimWord_wordHandle hcap
    normalize := WordCodec.computable_normalize_ofDecoder comAndSimWordStateDecoder
    growth := g
    growth_poly := hg_poly
    preserve p req s _ hr := by
      simp only [wordHandle] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      change ComAndSimWordState at s
      change y ∈ OracleComp.support (low p.replyBound
        (comAndSimWordHandle cap p.secParam p.corrupted
          (comAndRealNetPort.queryDecoder.decode req.2)
          (comAndSimWordStateDecoder.decode (encComAndSimWordState s)))) at hy
      rw [comAndSimWordStateDecoder.decode_enc] at hy
      have hlog := log2_le_length_encNat (cap p.secParam)
      have hg := (growth_handle_all cap p (comAndRealNetPort.queryDecoder.decode req.2) s hy).2
      dsimp only [g, slen] at hg ⊢
      omega }

/-- Uniform strict-PPT certificate for `comAndSimWord cap` over `comAndIdealNetPort` and
`comAndRealNetPort`, for any capacity function `cap` computable in polynomial time from unary `κ`
to binary `encNat`. -/
theorem comAndSimWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (comAndSimWord cap).IsPPT comAndIdealNetPort comAndRealNetPort :=
  ⟨comAndSimWordCertificate hcap⟩

/-- Composing `comAndSimWord cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (comAndSimWord cap) A` over
`comAndIdealNetPort` and `control` via `SteadyAdversaryAdmissible.isPPT_compSim`. -/
theorem isPPT_compSim_comAndSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : SteadyAdversaryAdmissible comAndRealNetPort control A) :
    (compSim (comAndSimWord cap) A).IsPPT comAndIdealNetPort control :=
  hA.isPPT_compSim (comAndSimWord_isPPT hcap)

/-! ### Outgoing request cost and steady admissibility -/

private abbrev simCost : ℕ ⊕ RoutedNetQ 2 HComAndInput HComAndBackdoor → ℕ :=
  (WordInterface.net comAndIdealNetPort).requestCost

private theorem cost_queryNet (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    (queryNet q : ProbOracleComp FComAndRoutedSpecW _).IsCostBounded simCost
      ((comAndIdealNetPort.query q).length + 1) :=
  OracleComp.IsCostBounded.query (cost := simCost) (Sum.inr q)

private theorem cost_maybeQueryNet {cond : Bool} {q : RoutedNetQ 2 HComAndInput HComAndBackdoor}
    {B : ℕ} (h : cond = true → (comAndIdealNetPort.query q).length + 1 ≤ B) :
    (maybeQueryNetWord cond q).IsCostBounded simCost B := by
  cases cond with
  | false => exact .pure _ _
  | true => exact ((cost_queryNet q).mono (h rfl)).bind_pure

private theorem cost_syncIf {skip : Bool} {q : HComAndBackdoor}
    {f : Option HComAndOutput → ComAndSimWordState} {s : ComAndSimWordState} {B : ℕ}
    (h : skip = false → (comAndIdealNetPort.query (.inr q)).length + 1 ≤ B) :
    (syncIfWord skip q f s).IsCostBounded simCost B := by
  cases skip with
  | true => exact .pure _ _
  | false => exact ((cost_queryNet (.inr q)).mono (h rfl)).bind_pure

private theorem cost_ite {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp FComAndRoutedSpecW α} {B : ℕ} (ha : P → a.IsCostBounded simCost B)
    (hb : ¬P → b.IsCostBounded simCost B) : (if P then a else b).IsCostBounded simCost B :=
  iteInduction (motive := (OracleComp.IsCostBounded simCost · B)) ha hb

private theorem length_query_hcom_le (sender : Fin 2) (bq : HComBackdoor) :
    (comAndIdealNetPort.query (.inr (.hcom ⟨sender, bq⟩))).length ≤
      (hcom2BackPort.query ⟨sender, bq⟩).length + 4 := by
  change (true :: encHComAndBackdoor (.hcom ⟨sender, bq⟩)).length ≤
    (encHCom2Backdoor ⟨sender, bq⟩).length + 4
  rw [encHComAndBackdoor_apply]
  enc_len [encHComAndBackdoor_toSum]

private theorem length_query_sync_le (sender : Fin 2) (id : ℕ) (ids : List ℕ) :
    (comAndIdealNetPort.query (.inr (.hcom ⟨sender, .queryCommit id⟩))).length ≤
        (encNat id).length + 12 ∧
      (comAndIdealNetPort.query (.inr (.hcom ⟨sender, .queryOpen ids⟩))).length ≤
        (encList encNat ids).length + 12 := by
  refine ⟨?_, ?_⟩
  all_goals
    change (true :: encHComAndBackdoor (.hcom ⟨sender, _⟩)).length ≤ _
    rw [encHComAndBackdoor_apply]
    enc_len [encFinEnum_fin_apply, encHComAndBackdoor_toSum, encHCom2Backdoor_apply,
      encHCom2BackdoorFields, encHComBackdoor_apply, encHComBackdoor_toSum]

private theorem length_query_andSlot_le (sender : Fin 2) (idD : ℕ) :
    ∀ bq ∈ [HComAndBackdoor.queryAnd sender idD, .deliverAnd sender idD, .abortAnd sender idD],
      (comAndIdealNetPort.query (.inr bq)).length ≤ (encNat idD).length + 8 := by
  intro bq hbq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbq
  rcases hbq with rfl | rfl | rfl <;>
  · change (true :: encHComAndBackdoor _).length ≤ _
    rw [encHComAndBackdoor_apply]
    enc_len [encFinEnum_fin_apply, encHComAndBackdoor_toSum]

private theorem length_query_party_le (i : Fin 2) (x : HComAndInput) :
    (comAndIdealNetPort.query (.inl (i, x))).length ≤ (encHComAndInput x).length + 4 := by
  change (false :: encProd (encFinEnum (Fin 2)) encHComAndInput (i, x)).length ≤ _
  enc_len [encFinEnum_fin_apply]

private theorem cost_syncProofWord (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimWordState) :
    (simSyncProofWord C c sender idD s).IsCostBounded simCost (Nat.log2 c + 16) :=
  cost_syncIf fun h => by
    have hD : idD < c := by simp_all
    have := length_encNat_le_log2 hD.le
    have := length_query_andSlot_le sender idD (.queryAnd sender idD) (by simp)
    omega

private theorem cost_syncSlotWord (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (s : ComAndSimWordState) :
    (simSyncSlotWord C c κ sender id s).IsCostBounded simCost
      ((encNat id).length + Nat.log2 c + 16) := by
  dsimp only [simSyncSlotWord]
  exact cost_ite (fun _ => .pure _ _) fun _ => cost_ite
    (fun _ => cost_syncIf fun _ =>
      (Nat.add_le_add_right (length_query_sync_le sender id []).1 1).trans (by omega))
    fun _ => cost_ite (fun _ => (cost_syncProofWord C c sender _ s).mono (by omega))
      fun _ => .pure _ _

private theorem cost_corruptHCom (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (cmd : HComInput) (s : ComAndSimWordState) :
    (comAndSimWordHandle cap κ C (.inr (.inr (.inl (i, cmd)))) s).IsCostBounded simCost
      ((comAndRealNetPort.query (.inr (.inr (.inl (i, cmd))))).length + 16) := by
  have hq := length_partyQuery_le_real i cmd
  have hlen : (encHComInput cmd).length ≤ (hcomPartyPort.query (i, cmd)).length := by
    change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, cmd)).length
    enc_len
  dsimp only [comAndSimWordHandle]
  refine cost_ite (fun _ => .pure _ _) fun _ => ?_
  cases cmd with
  | commit _ _ | openLin _ =>
    refine (cost_maybeQueryNet fun _ =>
      (Nat.add_le_add_right (length_query_party_le _ _) 1).trans ?_).bind_pure
    rw [encHComInput_apply] at hlen
    rw [encHComAndInput_apply]
    enc_len [encHComInput_toSum, encHComAndInput_toSum] at hlen ⊢
  | queryCommit _ | queryOpen _ => exact .pure _ _

private theorem cost_hcomBackdoor (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sender : Fin 2)
    (bq : HComBackdoor) (s : ComAndSimWordState) :
    (comAndSimWordHandle cap κ C (.inr (.inr (.inr ⟨sender, bq⟩))) s).IsCostBounded simCost
      (2 * (comAndRealNetPort.query (.inr (.inr (.inr ⟨sender, bq⟩)))).length +
        Nat.log2 (cap κ) + 32) := by
  have hq := length_backQuery_le_real sender bq
  have hstep (s1 : ComAndSimWordState) (fwd : Bool) :
      (simBackdoorStepWord C (cap κ) κ s1 sender bq fwd).IsCostBounded simCost
        ((hcom2BackPort.query ⟨sender, bq⟩).length + 5) :=
    (cost_maybeQueryNet fun _ => Nat.add_le_add_right (length_query_hcom_le _ _) 1).bind_pure
  dsimp only [comAndSimWordHandle]
  cases bq with
  | queryCommit id | deliverCommit id =>
    have := length_encNat_le_hcom2BackPort_query sender id
    exact ((cost_syncSlotWord C (cap κ) κ sender id s).bind fun _ => hstep _ _).mono (by omega)
  | queryOpen ids | deliverOpen ids =>
    have := length_encList_le_hcom2BackPort_query sender ids
    exact ((cost_syncIf fun _ => Nat.add_le_add_right (length_query_sync_le sender 0 ids).2 1).bind
      fun _ => hstep _ _).mono (by omega)
  | abort => exact (hstep s true).mono (by omega)

private theorem cost_finishVerify (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sender : Fin 2)
    (idD : ℕ) (s : ComAndSimWordState) :
    (comAndSimWordHandle cap κ C (.inr (.inl (.finishVerify sender idD))) s).IsCostBounded simCost
      (2 * (encNat idD).length + 4 * Nat.log2 (cap κ) + 48) := by
  have hslot := length_query_andSlot_le sender idD
  dsimp only [comAndSimWordHandle]
  refine cost_ite (fun _ => .pure _ _) fun _ => ?_
  cases s.verifier sender idD with
  | idle | verified _ _ | aborted => exact .pure _ _
  | challenged idA idB es =>
    dsimp only
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases evalVerifyAuxWord C (cap κ) κ s sender idD idA idB es κ with
    | waiting => exact .pure _ _
    | rejected =>
      have := hslot (.abortAnd sender idD) (by simp)
      exact ((cost_queryNet _).mono (by omega)).bind_pure
    | accepted =>
      have := hslot (.deliverAnd sender idD) (by simp)
      refine ((cost_maybeQueryNet (B := (encNat idD).length + 4 * Nat.log2 (cap κ) + 32)
        fun hg => ?_).bind fun _ => (cost_queryNet _).bind_pure).mono (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have := length_encNat_le_log2 hg.1.2.le
      have := length_encNat_le_log2 hg.2.le
      refine (Nat.add_le_add_right (length_query_party_le _ _) 1).trans ?_
      rw [encHComAndInput_apply]
      enc_len [encHComAndInput_toSum]

private theorem cost_comAndSimWordHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (s : ComAndSimWordState) :
    (comAndSimWordHandle cap κ C q s).IsCostBounded simCost
      (2 * (comAndRealNetPort.query q).length + 4 * Nat.log2 (cap κ) + 48) := by
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
  · exact .pure _ _
  · cases nq with
    | finishVerify sender idD =>
      have hD : (encNat idD).length ≤
          (comAndRealNetPort.query (.inr (.inl (.finishVerify sender idD)))).length := by
        change _ ≤ (encSum _ (encSum encComAndNetQ _) _).length
        enc_len [encComAndNetQ_apply, encComAndNetQ_toSum]
      exact (cost_finishVerify cap κ C sender idD s).mono (by omega)
    | readProof sender idD =>
      dsimp only [comAndSimWordHandle]
      exact cost_ite (fun _ => .pure _ _) fun _ =>
        ((cost_syncProofWord C (cap κ) sender idD s).mono (by omega)).bind_pure
    | sendChallenge sender idA idB idD =>
      dsimp only [comAndSimWordHandle]
      refine cost_ite (fun _ => .pure _ _) fun _ => ?_
      refine ((cost_syncProofWord C (cap κ) sender idD s).bind_zero_right fun s1 => ?_).mono
        (by omega)
      cases s1.verifier sender idD <;> dsimp only <;> (try split_ifs) <;>
        first | exact .pure _ _ | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
    | deliverChallenge sender idD es =>
      dsimp only [comAndSimWordHandle]
      refine cost_ite (fun _ => .pure _ _) fun _ => ?_
      refine ((cost_syncProofWord C (cap κ) sender idD s).bind_zero_right fun s1 => ?_).mono
        (by omega)
      cases s1.prover sender idD <;> dsimp only <;> (try split_ifs) <;>
        first | exact .pure _ _ | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  · exact (cost_corruptHCom cap κ C i cmd s).mono (by omega)
  · exact (cost_hcomBackdoor cap κ C sender bq s).mono (by omega)

/-- `comAndSimWord cap` is itself `SteadyAdversaryAdmissible`: its encoded-state growth and its
outgoing request cost are bounded uniformly in the reply bound and the stored state. Composing it
with an outer strict-PPT simulator over `comAndIdealNetPort` therefore preserves strict PPT. -/
theorem steadyAdversaryAdmissible_comAndSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible comAndIdealNetPort comAndRealNetPort (comAndSimWord cap) where
  steady := ⟨comAndSimWordCertificate hcap, fun _ _ _ => le_rfl⟩
  sends := by
    refine ⟨fun p w => 2 * (comAndRealNetPort.query
      (comAndRealNetPort.queryDecoder.decode w)).length +
        4 * (encNat (cap p.secParam)).length + 48, ?_, fun p w s =>
      (cost_comAndSimWordHandle cap p.secParam p.corrupted _ s).mono ?_⟩
    · have _ := comAndRealNetPort.queryDecoder.computableInPolyTime
      realize_ppt
    · have := log2_le_length_encNat (cap p.secParam)
      dsimp only
      omega

-- Non-vacuity: the identity capacity meets the hypothesis of `comAndSimWord_isPPT`, and `ComAnd`
-- real-network queries and simulator word states round-trip through their total decoders.
private example (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (s : ComAndSimWordState) :
    (comAndSimWord fun κ => κ).IsPPT comAndIdealNetPort comAndRealNetPort ∧
      comAndRealNetPort.queryDecoder.decode (comAndRealNetPort.query q) = q ∧
      comAndSimWordStateDecoder.decode (encComAndSimWordState s) = s :=
  ⟨comAndSimWord_isPPT ComputableInPolyTime.unary_to_binary,
    comAndRealNetPort.queryDecoder.decode_enc q, comAndSimWordStateDecoder.decode_enc s⟩

end Cslib.Crypto.Protocols.UC

end
