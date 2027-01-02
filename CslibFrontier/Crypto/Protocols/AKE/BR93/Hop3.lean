/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
public import CslibFrontier.Crypto.Protocols.AKE.BR93.DDH
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3Couple
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# BR93 Hop 3 no-forgery DDH reduction bound

Internal module proving `advantage_simBR93Game_noForge_le_ddh`: after excluding forgeries on both
long-term signing keys, the real-vs-ideal BR93 advantage is bounded by
`(dyadicSize (qBound n)) ^ 2` times the DDH distinguishing advantage of the guessed-pair simulator,
plus `(4 * (dyadicSize (qBound n)) ^ 2) / 2 ^ n` and `4 * (dyadicSize (qBound n)) ^ 2` times the
expected inverse group order for replacing `sampleNonzeroExp` by uniform exponents.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem simPreChallenger_eq_simBR93 (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool) :
    let dSample : PMF ℕ := ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)
    let dUnif : PMF (ZMod (F.order d)) := PMF.uniformOfFintype (ZMod (F.order d))
    simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then
          some (dUnif.map fun c => F.encode d (c • F.generator d))
        else none) =
      simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dSample dSample dUnif := by
  intro dSample dUnif
  funext ⟨op, req⟩ s
  cases op with
  | sendInit =>
    simp only [simPreChallenger, dSample, ite_self, simBR93Challenger, signedDH, rhl_inline,
      decSignedShareMsg.decode_enc]
    simp only [PMF.map, rhl_inline]
  | sendRespond =>
    simp only [simPreChallenger, dSample, ite_self, simBR93Challenger, Bool.true_and]
  | getParams | sendFinish | reveal | corrupt | test =>
    cases ideal <;> rfl

private theorem simPreChallenger_support_target (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (hQ : (adversary n []).IsQueryBounded (qBound n)) (ideal : Bool) :
    ∀ b s, (b, s) ∈ (ProbOracleComp.runWith
      (simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then
          some ((PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
            F.encode d (c • F.generator d))
        else none))
      (adversary n []) {}).support →
      s.tested = true →
      ∃ i : Fin (dyadicSize (qBound n)), ∃ j : Fin (dyadicSize (qBound n)),
        targetPair s = some (i.val, j.val) := by
  let M := dyadicSize (qBound n)
  have hQltM : qBound n < M := lt_dyadicSize (qBound n)
  let hC := simBR93Challenger F S n d pkA skA pkB skB false true true (if ideal then
    some ((PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d))
    else none)
  let invS (st : BR93State ×
      OracleComp.Transcript (fun _ : BR93Op × List Bool => List Bool)) : Prop :=
    st.1.alice.length ≤ st.2.length ∧ st.1.bob.length ≤ st.2.length ∧ ddhAuthInv st.1
  have hInvPres : ∀ q st, invS st → ∀ a st',
      (a, st') ∈ (OracleComp.withTranscript hC q st).support → invS st' := by
    rintro q ⟨s, tr⟩ ⟨hAl, hBl, hinv⟩ a ⟨s', tr'⟩ hm
    supp_cases hm [OracleComp.withTranscript] with ⟨⟨a', s₁⟩, hm', h1, rfl, rfl⟩
    dsimp only [hC] at hm'
    rw [simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB 0 0 ideal] at hm'
    have hSt := simPreChallenger_step F S n d pkA skA pkB skB 0 0 ideal _ _ _ none none
      (fun _ h => by cases h) (fun _ h => by cases h) q s _ _ hm'
    have ⟨hL1, hL2⟩ := hSt.length_le_add_one
    exact ⟨hL1.trans (Nat.add_le_add_right hAl 1), hL2.trans (Nat.add_le_add_right hBl 1),
      hSt.ddhAuthInv hinv⟩
  intro b s hmem ht
  rw [← ProbOracleComp.run_interpret_withTranscript hC (adversary n []) {} []] at hmem
  supp_cases hmem with ⟨⟨b', s', tr⟩, hmemT, rfl, rfl⟩
  obtain ⟨hAl, hBl, hBobA, hAliA, hTest⟩ := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript hC) invS hInvPres (adversary n []) ({}, [])
    ⟨by simp, by simp, fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩ _ _ hmemT
  dsimp only at ht hAl hBl
  have hTrLe : tr.length ≤ qBound n := hQ.length_transcript_le hC hmemT
  obtain ⟨tsl, htget, htfin⟩ := hTest ht
  cases hr : s'.testRole with
  | left =>
    simp only [BR93State.getSlot, BR93State.slots, hr, beq_self_eq_true, ↓reduceIte] at htget
    have hiLt : s'.testIdx < s'.alice.length := (List.getElem?_eq_some_iff.mp htget).1
    obtain ⟨bSl, j, hf, hjLt, _, _⟩ := Cslib.List.exists_find?_zipIdx_of_any s'.bob _
      ((hAliA tsl (List.mem_of_getElem? htget)).2 htfin)
    exact ⟨⟨s'.testIdx, by omega⟩, ⟨j, by omega⟩, by simp [targetPair, ht, hr, htget, hf]⟩
  | right =>
    simp only [BR93State.getSlot, BR93State.slots, hr, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at htget
    have hjLt : s'.testIdx < s'.bob.length := (List.getElem?_eq_some_iff.mp htget).1
    obtain ⟨aSl, i, hf, hiLt, _, _⟩ := Cslib.List.exists_find?_zipIdx_of_any s'.alice _
      (hBobA tsl (List.mem_of_getElem? htget))
    exact ⟨⟨i, by omega⟩, ⟨s'.testIdx, by omega⟩, by simp [targetPair, ht, hr, htget, hf]⟩

private theorem br93_partition_targetPair (M : ℕ) (μ : PMF (Bool × BR93State))
    (hSup : ∀ b s, (b, s) ∈ μ.support → s.tested = true →
      ∃ i : Fin M, ∃ j : Fin M, targetPair s = some (i.val, j.val)) :
    (Game.succProbability (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) : ℝ) =
      (Game.succProbability (μ.map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) : ℝ) +
      ∑ ij : Fin M × Fin M, (Game.succProbability (μ.map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
          isTargetPair ij.1.val ij.2.val p.2) : ℝ) := by
  have hEqENN :
      (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) true =
      (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) true +
      ∑ ij : Fin M × Fin M, (μ.map fun p =>
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
          isTargetPair ij.1.val ij.2.val p.2) true := by
    simp only [PMF.map_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
    refine tsum_congr fun ⟨b, s⟩ => ?_
    by_cases hμ0 : μ (b, s) = 0
    · simp [hμ0]
    · cases ht : s.tested with
      | false =>
        simp [isTargetPair, ht]
      | true =>
        obtain ⟨i₀, j₀, htp⟩ := hSup b s ((PMF.mem_support_iff _ _).mpr hμ0) ht
        simp only [Bool.not_true, Bool.and_false, Bool.true_eq_false, ↓reduceIte, zero_add,
          isTargetPair_eq_decide, htp, Option.some.injEq, Prod.mk.injEq, ← Fin.ext_iff]
        rw [Finset.sum_eq_single (i₀, j₀)]
        · simp
        · intro ij _ hne
          have hne' : ¬ (i₀ = ij.1 ∧ j₀ = ij.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)
          simp [hne']
        · intro h
          exact (h (Finset.mem_univ _)).elim
  ennreal_to_real at hEqENN
  simpa only [Game.coe_succProbability] using hEqENN

private theorem ddh_unif_pair_avg_bind {α : Type*} {M : ℕ} (hMpos : 0 < M) [NeZero M] (μ : PMF α)
    (f : α → Fin M → Fin M → Game) :
    (M : ℝ) ^ 2 * (Game.succProbability
      (μ.bind fun a => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        (PMF.uniformOfFintype (Fin M)).bind fun j => f a i j) : ℝ) =
    ∑ ij : Fin M × Fin M, (Game.succProbability (μ.bind fun a => f a ij.1 ij.2) : ℝ) := by
  have hENN :
      (μ.bind fun a => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        (PMF.uniformOfFintype (Fin M)).bind fun j => f a i j) true =
      ((M : ENNReal) ^ 2)⁻¹ * ∑ ij : Fin M × Fin M, (μ.bind fun a => f a ij.1 ij.2) true := by
    rhl_swap left a after j
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
      Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc, sq,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hMpos.ne')) (Or.inl (ENNReal.natCast_ne_top M))]
  ennreal_to_real at hENN
  simp only [Game.coe_succProbability]
  rw [hENN, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hMpos.ne')), one_mul]

private theorem simPreChallenger_presample_exp_alice (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (ideal : Bool) (adversary : BR93Adversary)
    (dA dB : PMF ℕ) (dC : PMF (ZMod (F.order d))) :
    ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC) (adversary n []) {} =
    dA.bind fun e => ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure e) dB dC)
      (adversary n []) {} :=
  ProbOracleComp.runWith_presample_once
    (fun d' => simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal d' dB dC)
    dA (fun s => iStar < s.alice.length)
    (fun _ _ ⟨op, _⟩ s hd => by
      cases op <;> try rfl
      simp only [simPreChallenger, beq_false_of_ne hd.ne', Bool.false_eq_true, ↓reduceIte])
    (fun d' q s hd a s' hm => lt_of_lt_of_le hd
      (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal d' dB dC q s a s'
        hm).1.1)
    (fun ⟨op, req⟩ s hnd => by
      cases op with
      | sendInit =>
        by_cases heq : s.alice.length = iStar
        · refine Or.inr ⟨by simp only [simPreChallenger, heq, beq_self_eq_true, ↓reduceIte,
            rhl_inline], fun α a s' hm => ?_⟩
          supp_cases hm [simPreChallenger, heq, beq_self_eq_true]
          simp only [List.length_append, List.length_singleton]
          omega
        · refine Or.inl ⟨fun _ _ => by simp [simPreChallenger, beq_false_of_ne heq],
            fun a s' hm => ?_⟩
          have hLe := (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal dA dB dC
            none none (fun _ h => by cases h) (fun _ h => by cases h) (.sendInit, req)
            s a s' hm).length_le_add_one.1
          omega
      | getParams | sendRespond | sendFinish | reveal | corrupt | test =>
        left
        refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
        have heq := (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
          dA dB dC (_, req) s a s' hm).1.2 (by rintro ⟨⟩)
        omega)
    (adversary n []) {} (Nat.not_lt_zero _)

private theorem simPreChallenger_presample_exp_bob (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (ideal : Bool) (adversary : BR93Adversary)
    (dA dB : PMF ℕ) (dC : PMF (ZMod (F.order d))) :
    ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC) (adversary n []) {} =
    dB.bind fun e => ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA (PMF.pure e) dC)
      (adversary n []) {} :=
  ProbOracleComp.runWith_presample_once
    (fun d' => simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA d' dC)
    dB (fun s => jStar < s.bob.length)
    (fun _ _ ⟨op, _⟩ s hd => by
      cases op <;> try rfl
      simp only [simPreChallenger, beq_false_of_ne hd.ne', Bool.false_eq_true, ↓reduceIte])
    (fun d' q s hd a s' hm => lt_of_lt_of_le hd
      (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal dA d' dC q s a s'
        hm).2.1.1)
    (fun ⟨op, req⟩ s hnd => by
      cases op with
      | sendRespond =>
        by_cases heq : s.bob.length = jStar
        · simp only [simPreChallenger]
          set w := decSignedShareMsg.decode req
          by_cases hok : (encSignedShareMsg w == req && F.isElem (d, w.share) &&
              (w.share != F.encode d 0) &&
              S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
              (s.alice.any fun a => a.share1 == w.share)) = true
          · simp only [Bool.and_eq_true] at hok
            refine Or.inr ⟨by simp only [hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2,
                Bool.and_self, ↓reduceIte, hok.2, Bool.not_true, Bool.false_eq_true, heq,
                beq_self_eq_true, rhl_inline], fun β a s' hm => ?_⟩
            supp_cases hm [hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2, heq,
              Bool.and_self, beq_self_eq_true]
            simp only [List.length_append, List.length_singleton]
            omega
          · refine Or.inl ⟨fun _ _ => by split_ifs <;> grind, fun a s' hm => ?_⟩
            split_ifs at hm <;> try grind
            all_goals supp_cases hm
            all_goals exact hnd
        · refine Or.inl ⟨fun _ _ => by simp only [simPreChallenger, beq_false_of_ne heq,
            Bool.false_eq_true, ↓reduceIte], fun a s' hm => ?_⟩
          have hLe := (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal dA dB dC
            none none (fun _ h => by cases h) (fun _ h => by cases h) (.sendRespond, req)
            s a s' hm).length_le_add_one.2
          omega
      | getParams | sendInit | sendFinish | reveal | corrupt | test =>
        left
        refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
        have heq := (simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
          dA dB dC (_, req) s a s' hm).2.1.2 (by rintro ⟨⟩)
        omega)
    (adversary n []) {} (Nat.not_lt_zero _)

private theorem simPreChallenger_tested_cases (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (dA dB : PMF ℕ)
    (q : BR93Op × List Bool) (s : BR93State) (hnt : s.tested = false) :
    ((∀ ideal₁ ideal₂ d₁ d₂,
        simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal₁ dA dB d₁ q s =
        simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal₂ dA dB d₂ q s) ∧
      ∀ ideal dC a s', (a, s') ∈
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support →
        s'.tested = false) ∨
    ((∀ ideal dC,
        simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s =
        dC.bind fun γ =>
          simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB (PMF.pure γ) q s) ∧
      ∀ ideal dC a s', (a, s') ∈
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support →
        s'.tested = true) := by
  rcases q with ⟨op, req⟩
  by_cases hop : op = .test
  · subst hop
    cases htc : s.testCheck req with
    | none =>
      refine Or.inl ⟨fun _ _ _ _ => by simp only [simPreChallenger, simBR93Challenger, htc],
        fun ideal dC a s' hm => ?_⟩
      supp_cases hm [simPreChallenger, simBR93Challenger, htc]
      exact hnt
    | some p =>
      have htp := congrArg (·.tested) (BR93State.spec_of_testCheck_eq_some htc).2.2.2.2.2.2.2.2
      refine Or.inr ⟨fun ideal dC => ?_, fun ideal dC a s' hm => ?_⟩
      · cases ideal
        · simp [simPreChallenger, simBR93Challenger, htc]
        · simp only [simPreChallenger, simBR93Challenger, htc, ↓reduceIte]
          split_ifs <;> simp only [PMF.map, rhl_inline, PMF.bind_const]
      · simp only [simPreChallenger, simBR93Challenger, htc] at hm
        cases ideal
        · supp_cases hm [Bool.false_eq_true]
          exact htp
        · supp_cases hm <;> exact htp
  · refine Or.inl ⟨fun _ _ _ _ => by cases op <;> first | exact (hop rfl).elim | rfl,
      fun ideal dC a s' hm => ?_⟩
    have hEq := (simPreChallenger_step F S n d pkA skA pkB skB iStar jStar ideal
      dA dB dC none none (fun _ h => by cases h) (fun _ h => by cases h)
      (op, req) s a s' hm).tested_eq_of_ne_test hop
    exact hEq.trans hnt

private theorem simPreChallenger_perPair_le (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (adversary : BR93Adversary)
    (iStar jStar : ℕ) (ideal : Bool) :
    let ddhOf (u v w : F.Carrier d) : Game :=
      (ProbOracleComp.runWith
        (fun q ds => ProbComp.eval (ddhSimHandler F S
          ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
            pkA, skA, pkB, skB, iStar, jStar⟩ q ds))
        (adversary n []) {}).map fun out =>
          out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
            !out.2.aborted && isTargetPair iStar jStar out.2.st
    Game.advantage
      ((ProbOracleComp.runWith
        (simBR93Challenger F S n d pkA skA pkB skB false true true
          (if ideal then
            some ((PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
              F.encode d (c • F.generator d))
          else none))
        (adversary n []) {}).map fun p =>
          p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && isTargetPair iStar jStar p.2)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          if ideal then
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
              ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
          else
            ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)) ≤
      2 / (2 : ℝ≥0) ^ n + 2 * (F.order d : ℝ≥0)⁻¹ := by
  intro ddhOf
  let dSample : PMF ℕ := ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)
  let dUnif : PMF (ZMod (F.order d)) := PMF.uniformOfFintype (ZMod (F.order d))
  have hPresC (x y : ℕ) :
      ProbOracleComp.runWith
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal (PMF.pure x) (PMF.pure y) dUnif)
        (adversary n []) {} =
      dUnif.bind fun γ => ProbOracleComp.runWith
        (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
          (PMF.pure x) (PMF.pure y) (PMF.pure γ))
        (adversary n []) {} :=
    ProbOracleComp.runWith_presample_once _ dUnif (fun s => s.tested = true)
      (fun _ _ ⟨op, _⟩ s ht => by
        cases op <;> try rfl
        simp [simPreChallenger, simBR93Challenger, BR93State.testCheck, ht])
      (fun d' q s ht a s' hm =>
        ((simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
          (PMF.pure x) (PMF.pure y) d' q s a s' hm).2.2.1 ht).1)
      (fun q s hnt =>
        (simPreChallenger_tested_cases F S n d pkA skA pkB skB iStar jStar
          (PMF.pure x) (PMF.pure y) q s (Bool.eq_false_iff.mpr hnt)).elim
          (fun ⟨heq, hns⟩ => Or.inl ⟨fun d₁ d₂ => heq ideal ideal d₁ d₂,
            fun a s' hm => Bool.eq_false_iff.mp (hns ideal dUnif a s' hm)⟩)
          (fun ⟨hbind, hts⟩ => Or.inr ⟨hbind ideal dUnif,
            fun γ a s' hm => hts ideal (PMF.pure γ) a s' hm⟩))
      (adversary n []) {} Bool.false_ne_true
  let body (α β : ZMod (F.order d)) : Game := if ideal then
      dUnif.bind fun γ => ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
    else ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)
  have hL :
      ((ProbOracleComp.runWith
        (simBR93Challenger F S n d pkA skA pkB skB false true true
          (if ideal then some (dUnif.map fun c => F.encode d (c • F.generator d)) else none))
        (adversary n []) {}).map fun p =>
          p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && isTargetPair iStar jStar p.2) =
      dSample.bind fun x => dSample.bind fun y =>
        body (x : ZMod (F.order d)) (y : ZMod (F.order d)) := by
    rw [simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB iStar jStar ideal,
      simPreChallenger_presample_exp_alice F S n d pkA skA pkB skB iStar jStar ideal adversary
        dSample dSample dUnif, PMF.map_bind]
    refine PMF.bind_congr_on_support dSample _ _ fun x hx => ?_
    rw [simPreChallenger_presample_exp_bob F S n d pkA skA pkB skB iStar jStar ideal adversary
      (PMF.pure x) dSample dUnif, PMF.map_bind]
    refine PMF.bind_congr_on_support dSample _ _ fun y _ => ?_
    rw [hPresC, PMF.map_bind]
    have hx' := F.toPrimeOrderGroupFamily.mem_support_sampleNonzeroExp n d hx
    cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte,
      simPreChallenger_couple_ddh F S n d pkA skA pkB skB iStar jStar _ adversary x y hx',
      PMF.bind_const, body, ddhOf]
  rw [hL, add_comm]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_pair_le n d body

private theorem ddh_eval_game_avg (F : DecodablePrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (qBound : ℕ → ℕ) (adversary : BR93Adversary)
    (dist : F.toPrimeOrderGroupFamily.DDHDistinguisher)
    (hdist : dist = fun n d u v w => do
      let (pkA, skA) ← S.keyGen n
      let (pkB, skB) ← S.keyGen n
      let iStar ← ProbComp.sampleDyadicIndex (qBound n)
      let jStar ← ProbComp.sampleDyadicIndex (qBound n)
      let ctx : DDHSimCtx F.toPrimeOrderGroupFamily := ⟨n, d, F.encode d u, F.encode d v,
        F.encode d w, pkA, skA, pkB, skB, iStar, jStar⟩
      let (b, ds) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ddhSimHandler F S ctx))
        (adversary n [])).run {}
      return (b && !(ds.st.corruptedAlice || ds.st.corruptedBob) &&
        !ds.aborted && isTargetPair iStar jStar ds.st))
    (n : ℕ) (isRand : Bool) :
    let M := dyadicSize (qBound n)
    let μ := (setup n).bind fun d => (ProbComp.eval (S.keyGen n)).bind fun keysA =>
      (ProbComp.eval (S.keyGen n)).map fun keysB => (d, keysA, keysB)
    let ddhRun (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool))
        (u v w : F.Carrier t.1) (i j : ℕ) : Game :=
      (ProbOracleComp.runWith (fun q ds => ProbComp.eval (ddhSimHandler F S ⟨n, t.1, F.encode t.1 u,
        F.encode t.1 v, F.encode t.1 w, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2, i, j⟩ q ds))
        (adversary n []) {}).map fun out => out.1 && !(out.2.st.corruptedAlice ||
          out.2.st.corruptedBob) && !out.2.aborted && isTargetPair i j out.2.st
    (M : ℝ) ^ 2 * (Game.succProbability (if isRand then
        F.toPrimeOrderGroupFamily.ddhRandomGame setup dist n
      else F.toPrimeOrderGroupFamily.ddhRealGame setup dist n) : ℝ) =
    ∑ ij : Fin M × Fin M, (Game.succProbability (μ.bind fun t =>
      (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun β =>
          if isRand then (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun γ =>
            ddhRun t (α • F.generator t.1) (β • F.generator t.1) (γ • F.generator t.1)
              ij.1.val ij.2.val
          else ddhRun t (α • F.generator t.1) (β • F.generator t.1)
            ((α * β) • F.generator t.1) ij.1.val ij.2.val) : ℝ) := by
  subst hdist
  intro M μ ddhRun
  have hGame := ddh_unif_pair_avg_bind (dyadicSize_pos (qBound n))
    (μ.bind fun t => (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun β =>
        if isRand then (PMF.uniformOfFintype (ZMod (F.order t.1))).map fun γ =>
          (⟨t, α, β, γ⟩ : Sigma fun s : F.Desc × (List Bool × List Bool) × (List Bool × List Bool)
            => ZMod (F.order s.1) × ZMod (F.order s.1) × ZMod (F.order s.1))
        else PMF.pure ⟨t, α, β, α * β⟩) fun x i j => ddhRun x.1 (x.2.1 • F.generator x.1.1)
      (x.2.2.1 • F.generator x.1.1) (x.2.2.2 • F.generator x.1.1) i.val j.val
  cases isRand <;>
    simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq,
      PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, eval_ddhRealExperiment,
      eval_ddhRandomExperiment, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbComp.eval_sampleDyadicIndex, PMF.map, μ, ddhRun, rhl_inline] at hGame ⊢
  · refine (congrArg (fun g => (M : ℝ) ^ 2 * (Game.succProbability g : ℝ)) ?_).trans hGame
    rhl_swap left a before iStar
    rhl_swap left b before iStar
  · refine (congrArg (fun g => (M : ℝ) ^ 2 * (Game.succProbability g : ℝ)) ?_).trans hGame
    rhl_swap left a before iStar
    rhl_swap left b before iStar
    rhl_swap left c before iStar

private theorem expected_inv_order_toNNReal (F : PrimeOrderGroupFamily) (setup : PMF F.Desc) :
    (∑' d, setup d * (F.order d : ℝ≥0∞)⁻¹).toNNReal =
      ∑' d, (setup d).toNNReal * (F.order d : ℝ≥0)⁻¹ := by
  have hnt := F.expected_inv_order_ne_top setup
  have hterm (d : F.Desc) :
      (((setup d).toNNReal * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
        setup d * (F.order d : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (setup.apply_ne_top d),
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero), ENNReal.coe_natCast]
  have hSum : Summable fun d => (setup d).toNNReal * (F.order d : ℝ≥0)⁻¹ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [hterm] using hnt)
  refine ENNReal.coe_injective ?_
  rw [ENNReal.coe_toNNReal hnt, ENNReal.coe_tsum hSum]
  exact tsum_congr fun d => (hterm d).symm

/-- Under `F.DDH setup`, the `ℝ≥0`-valued expected inverse group order
`∑' d, (setup n d).toNNReal * (F.order d : ℝ≥0)⁻¹` is negligible. -/
theorem ddh_negligible_expected_inv_order_nnreal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) :
    Negligible fun n => ∑' d, (setup n d).toNNReal * (F.order d : ℝ≥0)⁻¹ :=
  hDDH.negligible_expected_inv_order.congr fun n => expected_inv_order_toNNReal F (setup n)

/-- No-forgery real-vs-ideal BR93 advantage is bounded by `(dyadicSize (qBound n)) ^ 2` times the
DDH distinguishing advantage of the guessed-pair simulator plus the exponent-sampling error
`(4 * (dyadicSize (qBound n)) ^ 2) / 2 ^ n` and `4 * (dyadicSize (qBound n)) ^ 2` times the
expected inverse group order. -/
theorem advantage_simBR93Game_noForge_le_ddh (F : DecodablePrimeOrderGroupFamily)
    (S : WordSignatureScheme) (setup : ℕ → PMF F.Desc) (qBound : ℕ → ℕ)
    (adversary : BR93Adversary) (dist : F.toPrimeOrderGroupFamily.DDHDistinguisher)
    (hdist : dist = fun n d u v w => do
      let (pkA, skA) ← S.keyGen n
      let (pkB, skB) ← S.keyGen n
      let iStar ← ProbComp.sampleDyadicIndex (qBound n)
      let jStar ← ProbComp.sampleDyadicIndex (qBound n)
      let ctx : DDHSimCtx F.toPrimeOrderGroupFamily := ⟨n, d, F.encode d u, F.encode d v,
        F.encode d w, pkA, skA, pkB, skB, iStar, jStar⟩
      let (b, ds) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ddhSimHandler F S ctx))
        (adversary n [])).run {}
      return (b && !(ds.st.corruptedAlice || ds.st.corruptedBob) &&
        !ds.aborted && isTargetPair iStar jStar ds.st))
    (n : ℕ) (hQ : (adversary n []).IsQueryBounded (qBound n)) :
    Game.advantage
      (simBR93Game F S setup true true (fun _ => none) adversary n)
      (simBR93Game F S setup true true
        (fun d => some ((PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
          F.encode d (c • F.generator d))) adversary n) ≤
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup dist n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup dist n) +
        (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2) / 2 ^ n +
        4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
          ∑' d, (setup n d).toNNReal * (F.order d : ℝ≥0)⁻¹ := by
  let M := dyadicSize (qBound n)
  let μ := (setup n).bind fun d => (ProbComp.eval (S.keyGen n)).bind fun keysA =>
    (ProbComp.eval (S.keyGen n)).map fun keysB => (d, keysA, keysB)
  let L d := (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d)
  let ν (id : Bool) := μ.bind fun t => ProbOracleComp.runWith (simBR93Challenger F S n t.1 t.2.1.1
    t.2.1.2 t.2.2.1 t.2.2.2 false true true (if id then some (L t.1) else none)) (adversary n []) {}
  let ok (p : Bool × BR93State) := p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
  have hg : simBR93Game F S setup true true (fun _ => none) adversary n = (ν false).map ok ∧
      simBR93Game F S setup true true (fun d => some (L d)) adversary n = (ν true).map ok := by
    constructor <;> simp only [simBR93Game, ν, μ, L, ok, Bool.false_eq_true, ↓reduceIte, rhl_inline]
  have hPart (id : Bool) := br93_partition_targetPair M (ν id) fun b s hmem ht =>
    let ⟨t, _, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simPreChallenger_support_target F S n _ _ _ _ _ qBound adversary hQ id b s hm ht
  have hUntested : (Game.succProbability ((ν false).map fun p => ok p && !p.2.tested) : ℝ) =
      Game.succProbability ((ν true).map fun p => ok p && !p.2.tested) :=
    congrArg (fun g => (Game.succProbability g : ℝ)) <| by
      dsimp only [ν, L]
      rw [PMF.map_bind, PMF.map_bind]
      refine congrArg (PMF.bind μ) (funext fun ⟨d, ⟨pkA, skA⟩, ⟨pkB, skB⟩⟩ => ?_)
      rw [simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB 0 0 false,
        simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB 0 0 true]
      exact ProbOracleComp.runWith_map_eq_of_inv_dead _ _ (·.tested = false) (·.tested = true) _
        (fun _ _ ht => by simp [ht]) (fun _ _ ht _ _ hm =>
          ((simPreChallenger_step_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm).2.2.1 ht).1)
        (fun _ _ ht _ _ hm =>
          ((simPreChallenger_step_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm).2.2.1 ht).1)
        (fun q s hnt => (simPreChallenger_tested_cases _ _ _ _ _ _ _ _ 0 0 _ _ q s hnt).elim
          (fun ⟨heq, hns⟩ => Or.inl ⟨heq false true _ _, fun a s' h => Or.inl (hns false _ a s' h)⟩)
          (fun ⟨_, hts⟩ => Or.inr ⟨hts false _, hts true _⟩)) (adversary n []) {} rfl
  let invSum : ℝ≥0 := ∑' d, (setup n d).toNNReal * (F.order d : ℝ≥0)⁻¹
  have hDdh0 := ddh_eval_game_avg F S setup qBound adversary dist hdist n false
  have hDdh1 := ddh_eval_game_avg F S setup qBound adversary dist hdist n true
  simp only [Bool.false_eq_true, ↓reduceIte] at hDdh0 hDdh1
  rw [hg.1, hg.2, ← NNReal.coe_le_coe]
  simp only [Game.coe_advantage, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_div, NNReal.coe_ofNat, add_assoc]
  nth_rw 1 [← abs_of_nonneg (sq_nonneg (M : ℝ))]
  rw [← abs_mul]
  refine (sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add le_rfl ?_)
  dsimp only [ok] at hUntested ⊢
  rw [mul_sub, hDdh0, hDdh1, hPart false, hPart true, hUntested, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
    (g := fun _ : Fin M × Fin M => 2 * ((2 : ℝ) / 2 ^ n + 2 * invSum)) fun ij _ => ?_).trans_eq (by
    simp [nsmul_eq_mul]
    ring)
  rw [sub_sub_sub_comm, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [← Game.coe_advantage, show (2 : ℝ) / 2 ^ n + 2 * invSum =
      ((2 / (2 : ℝ≥0) ^ n + 2 * invSum : ℝ≥0) : ℝ) by norm_cast, NNReal.coe_le_coe]
    simp only [invSum, ← expected_inv_order_toNNReal F.toPrimeOrderGroupFamily (setup n),
      ν, μ, L, Bool.false_eq_true, ↓reduceIte, rhl_inline]
    refine F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order (setup n)
      (2 / (2 : ℝ≥0) ^ n) 2 _ _ fun d _ => ?_
    peel_binds keysA keysB
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      simPreChallenger_perPair_le F S n d keysA.1 keysA.2 keysB.1 keysB.2 adversary _ _ false
  · simpa only [↓reduceIte] using
      simPreChallenger_perPair_le F S n d keysA.1 keysA.2 keysB.1 keysB.2 adversary _ _ true

end Cslib.Crypto.Protocols.AKE
