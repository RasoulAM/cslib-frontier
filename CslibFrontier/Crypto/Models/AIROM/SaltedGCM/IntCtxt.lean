/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGCM.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `INT-CTXT` Security of Salted Random-Oracle GCM-Style AEAD

This module proves concrete `BF-ROM` and `AI-ROM` ciphertext-integrity (`INT-CTXT`) bounds and the
asymptotic `Negligible` corollary for the nonce-based, salted random-oracle GCM-style AEAD scheme
defined in `CslibFrontier.Crypto.Models.AIROM.SaltedGCM.Defs`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedGCM_intCtxt_le`: concrete `BF-ROM` `INT-CTXT` bound
  `P / (|Salt| * |K|) + q * T / |K| + q * max ε (1 / 2 ^ mLen)`.
* `Cslib.Crypto.AIROM.airom_saltedGCM_intCtxt_le`: concrete `AI-ROM` `INT-CTXT` bound valid for
  `1 ≤ P`, all `q, T : ℕ`, and all real `slack`.
* `Cslib.Crypto.AIROM.rom_saltedGCM_intCtxt_le`: pure-`ROM` (`S = 0`) `INT-CTXT` corollary without
  `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.negligible_airom_saltedGCM_intCtxt`: asymptotic `AI-ROM` `INT-CTXT` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindIntCtxt

variable {Salt K N AD State : Type} {mLen : ℕ}

private def gcmCt (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (f : SaltedGCMInput N → BitString mLen) (iv : N) (ad : AD) (m : BitString mLen) :
    SaltedGCMCiphertext N AD mLen :=
  let c := m + f (.inr (false, iv))
  ⟨iv, ad, c, hash (f (.inl ())) (ad, c) + f (.inr (true, iv))⟩

private noncomputable def gcmDecOk (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (f : SaltedGCMInput N → BitString mLen) (log : List (SaltedGCMCiphertext N AD mLen))
    (ct : SaltedGCMCiphertext N AD mLen) : Bool :=
  open scoped Classical in
  decide (ct ∉ log ∧ ct.tag = hash (f (.inl ())) (ct.ad, ct.body) + f (.inr (true, ct.nonce)))

private noncomputable def gcmHitCont
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (f : SaltedGCMInput N → BitString mLen) (log : List (SaltedGCMCiphertext N AD mLen))
    (next : List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) → ProbComp Bool) :
    SaltedGCMQuery N AD mLen State ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl (.enc iv ad m st') => open scoped Classical in
    if iv ∈ log.map SaltedGCMCiphertext.nonce then next log (some (st', .inl none))
    else
      let ct := gcmCt hash f iv ad m
      next (ct :: log) (some (st', .inl (some ct)))
  | .inl (.dec _ st') => next log (some (st', .inr none))

private noncomputable def hitGCMLoop [DecidableEq Salt] [DecidableEq K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) (k : K) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ℕ → List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) → ProbComp Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else gcmHitCont hash f log (hitGCMLoop hash H f a k B r') resp

private theorem sum_hitGCMLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) {B : SaltedGCMOnline Salt K N AD State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedGCMCiphertext N AD mLen))
      (st : Option (State × SaltedGCMReply N AD mLen)),
      ∑ k : K, Pr[hitGCMLoop hash H f a k B r log st] ≤ ((r * T : ℕ) : ℝ)
  | 0, _, _ => by simp [hitGCMLoop]
  | r' + 1, log, st => by
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k => gcmHitCont hash f log (hitGCMLoop hash H f a k B r'))
      (C := ((r' * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [gcmHitCont, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | dec _ _ => exact sum_hitGCMLoop_le hash H f a hB r' log _
      | enc _ _ _ _ =>
        dsimp only [gcmHitCont]
        split_ifs <;> exact sum_hitGCMLoop_le hash H f a hB r' _ _

private noncomputable def gcmBlindCont
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (f : SaltedGCMInput N → BitString mLen) (log : List (SaltedGCMCiphertext N AD mLen))
    (won : Bool) (next : List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) → Bool → ProbComp Bool) :
    SaltedGCMQuery N AD mLen State ⊕ Bool → ProbComp Bool
  | .inr _ => pure won
  | .inl (.enc iv ad m st') => open scoped Classical in
    if iv ∈ log.map SaltedGCMCiphertext.nonce then next log (some (st', .inl none)) won
    else
      let ct := gcmCt hash f iv ad m
      next (ct :: log) (some (st', .inl (some ct))) won
  | .inl (.dec ct st') => next log (some (st', .inr none)) (won || gcmDecOk hash f log ct)

private noncomputable def blindIntCtxtRawLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ℕ → List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) → Bool → ProbComp Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won =>
    ((B (a, st)).run fun x => pure (H x)) >>=
      gcmBlindCont hash f log won (blindIntCtxtRawLoop hash H f a B r')

private theorem abs_saltedGCMIntCtxtLoop_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) (k : K) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ∀ (r : ℕ) (log : List (SaltedGCMCiphertext N AD mLen))
      (st : Option (State × SaltedGCMReply N AD mLen)) (won : Bool),
      |Pr[(saltedGCMIntCtxtLoop hash a k B r log st won).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[blindIntCtxtRawLoop hash H f a B r log st won]| ≤
        Pr[hitGCMLoop hash H f a k B r log st]
  | 0, _, _, won => by simp [saltedGCMIntCtxtLoop, blindIntCtxtRawLoop, hitGCMLoop]
  | r' + 1, log, st, won => by
    classical
    let cReal : SaltedGCMQuery N AD mLen State ⊕ Bool →
        ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
      | .inr _ => pure won
      | .inl (.enc iv ad m st') =>
          if iv ∈ log.map SaltedGCMCiphertext.nonce then
            saltedGCMIntCtxtLoop hash a k B r' log (some (st', .inl none)) won
          else do
            let kh ← ProbOracleComp.query (a, k, Sum.inl ())
            let pad ← ProbOracleComp.query (a, k, Sum.inr (false, iv))
            let mask ← ProbOracleComp.query (a, k, Sum.inr (true, iv))
            let ct : SaltedGCMCiphertext N AD mLen :=
              ⟨iv, ad, m + pad, hash kh (ad, m + pad) + mask⟩
            saltedGCMIntCtxtLoop hash a k B r' (ct :: log) (some (st', .inl (some ct))) won
      | .inl (.dec ct st') => do
          let kh ← ProbOracleComp.query (a, k, Sum.inl ())
          let mask ← ProbOracleComp.query (a, k, Sum.inr (true, ct.nonce))
          let ok := decide (ct ∉ log ∧ ct.tag = hash kh (ct.ad, ct.body) + mask)
          saltedGCMIntCtxtLoop hash a k B r' log (some (st', .inr none)) (won || ok)
    let cBlind : SaltedGCMQuery N AD mLen State ⊕ Bool →
        ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool :=
      fun resp => ProbOracleComp.sample
        (gcmBlindCont hash f log won (blindIntCtxtRawLoop hash H f a B r') resp)
    have ha : saltedGCMIntCtxtLoop hash a k B (r' + 1) log st won = B (a, st) >>= cReal :=
      congrArg (B (a, st) >>= ·) (funext fun r => by
        cases r with | inr _ => rfl | inl q => cases q <;> simp [cReal])
    have hb : Pr[blindIntCtxtRawLoop hash H f a B (r' + 1) log st won] =
        Pr[(B (a, st) >>= cBlind).run fun x => pure (H x)] := by
      rw [blindIntCtxtRawLoop, run_bind]
      simp [cBlind, run_sample]
    rw [ha, hb, hitGCMLoop]
    refine abs_plant_step_le H f a k cReal cBlind
      (gcmHitCont hash f log (hitGCMLoop hash H f a k B r')) fun resp => ?_
    cases resp with
    | inr _ => simp [cReal, cBlind, gcmBlindCont, gcmHitCont]
    | inl qry => cases qry with
      | dec _ _ =>
        simpa [cReal, cBlind, gcmBlindCont, gcmHitCont, gcmDecOk, plantOracle, run_sample] using
          abs_saltedGCMIntCtxtLoop_plant_sub_blind_le hash H f a k B r' log _ _
      | enc _ _ _ _ =>
        dsimp only [cReal, cBlind, gcmBlindCont, gcmHitCont]
        split_ifs
        · simpa [run_sample] using
            abs_saltedGCMIntCtxtLoop_plant_sub_blind_le hash H f a k B r' log _ won
        · simpa [gcmCt, plantOracle, run_bind, run_query, run_sample] using
            abs_saltedGCMIntCtxtLoop_plant_sub_blind_le hash H f a k B r' _ _ won

private noncomputable def blindTagStep
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (fEnc : N → BitString mLen) (kh : BitString mLen)
    (log : List (SaltedGCMCiphertext N AD mLen))
    (next : List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) →
      ProbOracleComp (fun _ : N => BitString mLen) Bool) :
    SaltedGCMQuery N AD mLen State ⊕ Bool →
      ProbOracleComp (fun _ : N => BitString mLen) Bool := open scoped Classical in
  fun
  | .inr _ => pure false
  | .inl (.enc iv ad m st') =>
    if iv ∈ log.map SaltedGCMCiphertext.nonce then next log (some (st', .inl none))
    else
      ProbOracleComp.query iv >>= fun mask =>
        let ct : SaltedGCMCiphertext N AD mLen :=
          ⟨iv, ad, m + fEnc iv, hash kh (ad, m + fEnc iv) + mask⟩
        next (ct :: log) (some (st', .inl (some ct)))
  | .inl (.dec ct st') =>
    (ProbOracleComp.query ct.nonce >>= fun mask =>
      pure (decide (ct ∉ log ∧ ct.tag = hash kh (ct.ad, ct.body) + mask))) >>= fun b₁ =>
        next log (some (st', .inr none)) >>= fun b₂ => pure (b₁ || b₂)

private noncomputable def blindTagLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (fEnc : N → BitString mLen)
    (kh : BitString mLen) (a : Salt) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ℕ → List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) →
      ProbOracleComp (fun _ : N => BitString mLen) Bool
  | 0, _, _ => pure false
  | r' + 1, log, st =>
    ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) >>=
      blindTagStep hash fEnc kh log (blindTagLoop hash H fEnc kh a B r')

private def packInput (kh : BitString mLen) (fEnc fTag : N → BitString mLen) :
    SaltedGCMInput N → BitString mLen
  | .inl () => kh
  | .inr (false, iv) => fEnc iv
  | .inr (true, iv) => fTag iv

private theorem blindIntCtxtRawLoop_le_tagLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (kh : BitString mLen)
    (fEnc fTag : N → BitString mLen) (a : Salt) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ∀ (r : ℕ) (log : List (SaltedGCMCiphertext N AD mLen))
      (st : Option (State × SaltedGCMReply N AD mLen)) (won : Bool),
      Pr[blindIntCtxtRawLoop hash H (packInput kh fEnc fTag) a B r log st won] ≤
        (if won then (1 : ℝ) else 0) +
          Pr[(blindTagLoop hash H fEnc kh a B r log st).run fun x => pure (fTag x)]
  | 0, _, _, won => by cases won <;> simp [blindIntCtxtRawLoop, blindTagLoop]
  | r' + 1, log, st, true => by
    simp only [↓reduceIte]
    linarith [Probability.PMF.toReal_apply_le_one
        (ProbComp.eval
          (blindIntCtxtRawLoop hash H (packInput kh fEnc fTag) a B (r' + 1) log st true)) true,
      ENNReal.toReal_nonneg (a := ProbComp.eval
        ((blindTagLoop hash H fEnc kh a B (r' + 1) log st).run fun x => pure (fTag x)) true)]
  | r' + 1, log, st, false => by
    classical
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [blindIntCtxtRawLoop, blindTagLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun resp _ =>
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_)
    cases resp with
    | inr _ => simp [gcmBlindCont, blindTagStep]
    | inl qry => cases qry with
      | enc iv _ _ _ =>
        dsimp only [gcmBlindCont, blindTagStep, gcmCt, packInput]
        split_ifs
        · simpa using blindIntCtxtRawLoop_le_tagLoop hash H kh fEnc fTag a B r' log _ false
        · simpa [run_bind, run_query] using
            blindIntCtxtRawLoop_le_tagLoop hash H kh fEnc fTag a B r' _ _ false
      | dec ct st' =>
        simp only [gcmBlindCont, blindTagStep, gcmDecOk, packInput, Bool.false_or, run_bind,
          run_query, pure_bind, bind_assoc]
        by_cases hb : ct ∉ log ∧ ct.tag = hash kh (ct.ad, ct.body) + fTag ct.nonce
        · simp only [hb]
          have h2 : Pr[(blindTagLoop hash H fEnc kh a B r' log (some (st', .inr none))).run
              (fun x => pure (fTag x)) >>= fun _ => pure true] = 1 := by
            rw [ProbComp.eval_bind,
              Probability.PMF.bind_apply_of_forall (b := true) (c := 1) _ fun _ => by
                simp [ProbComp.eval_pure]]
            simp
          exact (Probability.PMF.toReal_apply_le_one _ _).trans_eq h2.symm
        · simpa [hb] using blindIntCtxtRawLoop_le_tagLoop hash H kh fEnc fTag a B r' log _ false

private noncomputable def zKey [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (log : List (SaltedGCMCiphertext N AD mLen)) (kh : BitString mLen) (iv : N) :
    BitString mLen :=
  match log.find? (fun e => decide (e.nonce = iv)) with
  | some e => e.tag + hash kh (e.ad, e.body)
  | none => 0

private noncomputable def avgCyl [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (log : List (SaltedGCMCiphertext N AD mLen))
    (p : BitString mLen → ProbOracleComp (fun _ : N => BitString mLen) Bool) : ℝ :=
  ∑ kh : BitString mLen, (PMF.uniformOfFintype (BitString mLen) kh).toReal *
    cylinderAcc (uniformOracle N (BitString mLen))
      (log.map SaltedGCMCiphertext.nonce).toFinset (zKey hash log kh) (p kh)

private theorem xor_tag_eq_iff (a b c d : BitString mLen) :
    (a = b + (c + d)) ↔ (b + d = a + c) := by
  have hbit (x y z w : Bool) : (x = xor y (xor z w)) ↔ (xor y w = xor x z) := by
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  exact ⟨fun h => funext fun i => (hbit _ _ _ _).mp (congrFun h i),
    fun h => funext fun i => (hbit _ _ _ _).mpr (congrFun h i)⟩

private theorem zero_le_max_inv_pow (ε : ℝ) (mLen : ℕ) :
    0 ≤ max ε (1 / (2 ^ mLen : ℝ)) :=
  le_trans (by positivity) (le_max_right _ _)

private theorem avgCyl_dec_head_le [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε)
    (log : List (SaltedGCMCiphertext N AD mLen))
    (ct : SaltedGCMCiphertext N AD mLen) :
    open scoped Classical in
    avgCyl hash log (fun kh =>
      ProbOracleComp.query ct.nonce >>= fun mask =>
        pure (decide (ct ∉ log ∧ ct.tag = hash kh (ct.ad, ct.body) + mask))) ≤
      max (ε : ℝ) (1 / (2 ^ mLen : ℝ)) *
        (1 / (2 ^ mLen : ℝ) ^ (log.map SaltedGCMCiphertext.nonce).toFinset.card) := by
  classical
  set J := (log.map SaltedGCMCiphertext.nonce).toFinset
  have hcardR : (Fintype.card (BitString mLen) : ℝ) = (2 ^ mLen : ℝ) := by simp [BitString]
  simp only [avgCyl, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  by_cases hmem : ct.nonce ∈ J
  · obtain ⟨e, he, hiv⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    cases hf : log.find? (fun x => decide (x.nonce = ct.nonce)) with
    | none => exact absurd ((List.find?_eq_none.mp hf) e he) (by simp [hiv])
    | some e' =>
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun kh =>
          (if (ct.ad, ct.body) ≠ (e'.ad, e'.body) ∧
            hash kh (ct.ad, ct.body) + hash kh (e'.ad, e'.body) = ct.tag + e'.tag
            then (1 : ℝ) else 0) * (1 / (2 ^ mLen : ℝ) ^ J.card)) fun kh _ => ?_)
        (by positivity)).trans ?_
      · rw [show ProbOracleComp.query ct.nonce = OracleComp.query (Sum.inr ct.nonce) from rfl,
          cylinderAcc_query_inr_mem _ _ hmem,
          show zKey hash log kh ct.nonce = e'.tag + hash kh (e'.ad, e'.body) by simp [zKey, hf]]
        by_cases h1 : ct ∉ log ∧
            ct.tag = hash kh (ct.ad, ct.body) + (e'.tag + hash kh (e'.ad, e'.body))
        · have hs := (xor_tag_eq_iff ..).mp h1.2
          rw [decide_eq_true h1, ite_eq_left ⟨fun hp => h1.1 (by
              rw [hp, BitString.add_self] at hs
              have : ct.tag = e'.tag := by simpa [add_assoc] using (congrArg (· + e'.tag) hs).symm
              have he'_mem := List.mem_of_find?_eq_some hf
              have he'_iv : e'.nonce = ct.nonce := by simpa using List.find?_some hf
              rcases ct
              rcases e'
              simp_all), hs⟩,
            cylinderAcc_pure_true, uniformOracle_cylinder_toReal, hcardR, one_mul]
        · rw [decide_eq_false h1, cylinderAcc_pure_false]
          positivity
      · rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_boole, inv_mul_eq_div]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        by_cases hpair : (ct.ad, ct.body) = (e'.ad, e'.body)
        · simp [hpair]
        · have hneg (v : BitString mLen) : -v = v :=
            neg_eq_iff_add_eq_zero.mpr (BitString.add_self v)
          have hb := ENNReal.toReal_mono ENNReal.coe_ne_top (hAXU _ _ hpair (ct.tag + e'.tag))
          rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ENNReal.coe_toReal] at hb
          simpa [hpair, sub_eq_add_neg, hneg] using hb.trans (le_max_left _ _)
  · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ =>
        (1 / (2 ^ mLen : ℝ)) * (1 / (2 ^ mLen : ℝ) ^ J.card)) fun kh _ => le_of_eq ?_)
      (by positivity)).trans ?_
    · rw [show ProbOracleComp.query ct.nonce = OracleComp.query (Sum.inr ct.nonce) from rfl,
        cylinderAcc_split_coord _ _ hmem,
        Finset.sum_eq_single_of_mem (ct.tag + hash kh (ct.ad, ct.body)) (Finset.mem_univ _)]
      · rw [decide_eq_true ⟨fun h => hmem (List.mem_toFinset.mpr (List.mem_map_of_mem h)),
            by simp [← add_assoc, add_comm ct.tag]⟩, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, hcardR, Finset.card_insert_of_notMem hmem, pow_succ,
          one_div_mul_one_div, mul_comm]
      · exact fun u _ hne => by rw [decide_eq_false fun h => hne (by simp only [h.2,
          add_comm (hash kh _), add_assoc, BitString.add_self, add_zero]), cylinderAcc_pure_false]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem avgCyl_sample_le [Fintype N] [DecidableEq N] {α : Type}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (log : List (SaltedGCMCiphertext N AD mLen)) (p : ProbComp α)
    (cont : α → BitString mLen → ProbOracleComp (fun _ : N => BitString mLen) Bool)
    {C : ℝ} (h : ∀ v, avgCyl hash log (cont v) ≤ C) :
    avgCyl hash log (fun kh => ProbOracleComp.sample p >>= fun v => cont v kh) ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind d next ih =>
    let g kh u := ProbOracleComp.sample (next u) >>= fun v => cont v kh
    have hq (kh) : (ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query d) next) >>=
        fun v => cont v kh) = OracleComp.query (Sum.inl d) >>= g kh := (congrArg (· >>= _)
      (OracleComp.substitute_bind _ _ _)).trans (bind_assoc (m := ProbOracleComp _) _ _ _)
    simp only [avgCyl, Probability.PMF.uniformOfFintype_apply_toReal, hq] at ih ⊢
    simp only [fun kh => cylinderAcc_query_inl (uniformOracle N _) (log.map (·.nonce)).toFinset
      (zKey hash log kh) d (g kh), mul_left_comm ((Fintype.card _ : ℝ)⁻¹), Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum (a := ((d + 1 : ℕ) : ℝ)⁻¹)]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ih u) (by positivity))
      (by simp [inv_mul_cancel_left₀ (by positivity : (d : ℝ) + 1 ≠ 0)])

private theorem avgCyl_enc_fresh_eq [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (log : List (SaltedGCMCiphertext N AD mLen)) (iv : N) (ad : AD) (c : BitString mLen)
    (hnotJ : iv ∉ (log.map SaltedGCMCiphertext.nonce).toFinset)
    (cont : BitString mLen → SaltedGCMCiphertext N AD mLen →
      ProbOracleComp (fun _ : N => BitString mLen) Bool) :
    avgCyl hash log (fun kh => ProbOracleComp.query iv >>= fun mask =>
        cont kh ⟨iv, ad, c, hash kh (ad, c) + mask⟩) =
      ∑ t : BitString mLen, avgCyl hash (⟨iv, ad, c, t⟩ :: log) (fun kh =>
        cont kh ⟨iv, ad, c, t⟩) := by
  classical
  unfold avgCyl
  refine (Finset.sum_congr rfl fun kh _ => ?_).trans Finset.sum_comm
  rw [← Finset.mul_sum, show ProbOracleComp.query iv = OracleComp.query (Sum.inr iv) from rfl,
    cylinderAcc_split_coord _ _ hnotJ, ← Equiv.sum_comp (Equiv.addLeft (hash kh (ad, c)))]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Equiv.coe_addLeft, show hash kh (ad, c) + (hash kh (ad, c) + t) = t by
        rw [← add_assoc, BitString.add_self, zero_add],
    show ((⟨iv, ad, c, t⟩ :: log).map SaltedGCMCiphertext.nonce).toFinset =
      insert iv (log.map SaltedGCMCiphertext.nonce).toFinset by simp]
  refine Finset.sum_congr rfl fun f _ => if_congr (forall₂_congr fun x _ => ?_) rfl rfl
  by_cases hx : x = iv <;> simp [zKey, hx, Ne.symm, add_comm]

private theorem avgCyl_blindTagLoop_le [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (fEnc : N → BitString mLen)
    (a : Salt) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ∀ (r : ℕ) (log : List (SaltedGCMCiphertext N AD mLen))
      (st : Option (State × SaltedGCMReply N AD mLen)),
      avgCyl hash log (fun kh => blindTagLoop hash H fEnc kh a B r log st) ≤
        ((r : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ))) *
          (1 / (2 ^ mLen : ℝ) ^ (log.map SaltedGCMCiphertext.nonce).toFinset.card)
  | 0, _, _ => by simp [avgCyl, blindTagLoop, cylinderAcc_pure_false]
  | r' + 1, log, st => by
    classical
    rw [show (fun kh => blindTagLoop hash H fEnc kh a B (r' + 1) log st) = fun kh =>
        ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) >>=
          blindTagStep hash fEnc kh log (blindTagLoop hash H fEnc kh a B r') from
      funext fun _ => blindTagLoop.eq_2 ..]
    refine avgCyl_sample_le hash log _ _ fun resp => ?_
    cases resp with
    | inr _ =>
      simp only [blindTagStep, avgCyl, cylinderAcc_pure_false, mul_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | dec ct st' =>
        refine le_trans ?_ ((add_le_add (avgCyl_dec_head_le hash hAXU log ct)
          (avgCyl_blindTagLoop_le hash hAXU H fEnc a B r' log (some (st', .inr none)))).trans_eq
          (by rw [Nat.cast_add_one, add_mul, one_mul, add_mul, add_comm]))
        unfold avgCyl
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun _ _ => (mul_le_mul_of_nonneg_left (by
          dsimp only [blindTagStep]
          convert cylinderAcc_or_le _ _ _ _ _) ENNReal.toReal_nonneg).trans_eq (mul_add ..)
      | enc iv ad m st' =>
        set J := (log.map SaltedGCMCiphertext.nonce).toFinset
        have hle : ((r' : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ))) * (1 / (2 ^ mLen : ℝ) ^ J.card) ≤
            _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.le_succ r')) (zero_le_max_inv_pow (ε : ℝ) mLen)) (by positivity)
        dsimp only [blindTagStep]
        split_ifs with hmem
        · exact (avgCyl_blindTagLoop_le hash hAXU H fEnc a B r' log _).trans hle
        · have hnotJ : iv ∉ J := by simpa [J] using hmem
          rw [avgCyl_enc_fresh_eq hash log iv ad (m + fEnc iv) hnotJ (fun kh ct =>
            blindTagLoop hash H fEnc kh a B r' (ct :: log) (some (st', .inl (some ct))))]
          refine (Finset.sum_le_sum fun t _ => (avgCyl_blindTagLoop_le hash hAXU H fEnc a B r' _ _)
            |>.trans_eq (by
              rw [List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hnotJ])).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, BitString.card,
            Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          exact (le_of_eq (by field_simp [pow_ne_zero mLen (two_ne_zero (α := ℝ))])).trans hle

private theorem saltedGCM_blindIntCtxt_avg_le [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (a : Salt)
    (B : SaltedGCMOnline Salt K N AD State mLen) (q : ℕ) :
    ∑ f : SaltedGCMInput N → BitString mLen,
      (uniformOracle (SaltedGCMInput N) (BitString mLen) f).toReal *
        Pr[blindIntCtxtRawLoop hash H f a B q [] none false] ≤
      (q : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ)) := by
  classical
  let e3 : (Bool × N → BitString mLen) ≃ (N → BitString mLen) × (N → BitString mLen) :=
    { toFun := fun g => (fun iv => g (false, iv), fun iv => g (true, iv))
      invFun := fun p q => if q.1 then p.2 q.2 else p.1 q.2
      left_inv := fun _ => funext fun ⟨b, _⟩ => by cases b <;> rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl) }
  let e := (Equiv.sumArrowEquivProdArrow Unit (Bool × N) (BitString mLen)).trans
    ((Equiv.punitArrowEquiv (BitString mLen)).prodCongr e3)
  have hpack (kh : BitString mLen) (fEnc fTag : N → BitString mLen) :
      e.symm (kh, (fEnc, fTag)) = packInput kh fEnc fTag := funext fun x => by
    cases x with
    | inl u =>
      cases u
      rfl
    | inr p =>
      rcases p with ⟨b, iv⟩
      cases b <;> simp [e, e3, packInput]
  have hcard : Fintype.card (SaltedGCMInput N → BitString mLen) =
      Fintype.card (BitString mLen) *
        (Fintype.card (N → BitString mLen) * Fintype.card (N → BitString mLen)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hpack]
  rw [Finset.sum_comm]
  have hsplit (fEnc : N → BitString mLen) :
      ∑ kh : BitString mLen, ∑ fTag : N → BitString mLen,
        (uniformOracle (SaltedGCMInput N) (BitString mLen) (packInput kh fEnc fTag)).toReal *
          Pr[blindIntCtxtRawLoop hash H (packInput kh fEnc fTag) a B q [] none false] =
      (PMF.uniformOfFintype (N → BitString mLen) fEnc).toReal *
        ∑ kh, (PMF.uniformOfFintype (BitString mLen) kh).toReal *
          ∑ fTag, (uniformOracle N (BitString mLen) fTag).toReal *
            Pr[blindIntCtxtRawLoop hash H (packInput kh fEnc fTag) a B q [] none false] := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kh _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun fTag _ => ?_
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard, Nat.cast_mul]
    rw [mul_inv, mul_inv]
    ring
  simp_rw [hsplit]
  refine (Finset.sum_le_sum fun fEnc _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  refine (Finset.sum_le_sum fun kh _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun fTag _ => mul_le_mul_of_nonneg_left
      (by simpa using blindIntCtxtRawLoop_le_tagLoop hash H kh fEnc fTag a B q [] none false)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
  simpa only [avgCyl, List.map_nil, List.toFinset_nil, Finset.card_empty, pow_zero, div_one,
    mul_one, cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal] using
    avgCyl_blindTagLoop_le hash hAXU H fEnc a B q [] none

end BlindIntCtxt

/-! ### Main `INT-CTXT` Security Theorems -/

/-- **BF-ROM Salted GCM-Style `INT-CTXT` Bound.** Valid unconditionally for all `P, q, T : ℕ`. -/
public theorem bfrom_saltedGCM_intCtxt_le {Salt K N AD State : Type} {mLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N]
    {hash : BitString mLen → AD × BitString mLen → BitString mLen} {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε)
    (O : BitFixingOracle (SaltedGCMDomain Salt K N) (BitString mLen) P)
    (B : SaltedGCMOnline Salt K N AD State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedGCMIntCtxtExp hash q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ)) := by
  let : Fintype (SaltedGCMDomain Salt K N → BitString mLen) := Pi.instFintype
  have hsplit : (Game.succProbability (bfromGame O (saltedGCMIntCtxtExp hash q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : SaltedGCMDomain Salt K N → BitString mLen, (O.toPMF H).toReal *
          (Pr[(saltedGCMIntCtxtLoop hash a k B q [] none false).run fun x => pure (H x)] - 0) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [sub_zero, saltedGCMIntCtxtExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hsplit]
  exact (le_abs_self _).trans <| bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedGCMIntCtxtLoop hash a k B q [] none false).run fun x => pure (H x)])
    (fun a H f => Pr[blindIntCtxtRawLoop hash H f a B q [] none false])
    (fun a k H f => Pr[hitGCMLoop hash H f a k B q [] none])
    (fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a k H f => abs_saltedGCMIntCtxtLoop_plant_sub_blind_le hash H f a k B q [] none false)
    (fun a H f => sum_hitGCMLoop_le hash H f a hB q [] none)
    (fun a H => by
      simpa only [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        saltedGCM_blindIntCtxt_avg_le hash hAXU H a B q)

/-- **AI-ROM Salted GCM-Style `INT-CTXT` Bound.** Valid for `1 ≤ P`, all `q, T : ℕ`, and all real
`slack`. -/
public theorem airom_saltedGCM_intCtxt_le {Salt K N AD State : Type} {mLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    {hash : BitString mLen → AD × BitString mLen → BitString mLen} {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε)
    (A : SaltedGCMAdversary Salt K N AD State mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} :
    (Game.succProbability (saltedGCMIntCtxtGame hash q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (q : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hslack : 0 < slack
  · exact airom_to_bfrom_search_of_le (saltedGCMIntCtxtExp hash q)
      (fun _ hB => isQueryBounded_saltedGCMIntCtxtExp hash hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedGCM_intCtxt_le hAXU O (A.online σ) (hA.online_bounded σ)
  · have hmax := zero_le_max_inv_pow (ε : ℝ) mLen
    have h1 : (Game.succProbability (saltedGCMIntCtxtGame hash q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow one_le_two (by linarith [not_lt.mp hslack])
    linarith [show 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ) /
        (P : ℝ)) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          (q : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ))) by positivity]

/-- **Pure-ROM Salted GCM-Style `INT-CTXT` Bound.** Specialized to `S = 0` with no `P` or `slack`
parameters. -/
public theorem rom_saltedGCM_intCtxt_le {Salt K N AD State : Type} {mLen q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    {hash : BitString mLen → AD × BitString mLen → BitString mLen} {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε)
    (A : SaltedGCMAdversary Salt K N AD State mLen 0)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedGCMIntCtxtGame hash q A) : ℝ) ≤
      ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (q : ℝ) * max (ε : ℝ) (1 / (2 ^ mLen : ℝ)) := by
  classical
  let O0 : BitFixingOracle (SaltedGCMDomain Salt K N) (BitString mLen) 0 :=
    { fixed := ∅, card_le := le_rfl, vals := fun _ => 0 }
  have hO0 : O0.toPMF = uniformOracle (SaltedGCMDomain Salt K N) (BitString mLen) :=
    bitFixingOracle_empty_toPMF O0
  have hgame : saltedGCMIntCtxtGame hash q A =
      bfromGame O0 (saltedGCMIntCtxtExp hash q) (A.online fun _ => false) := by
    unfold saltedGCMIntCtxtGame airomGame bfromGame
    simp_rw [show ∀ H, A.preprocess H = fun _ => false from fun _ => funext fun i => i.elim0]
    exact congrArg (evalAgainstOracle · _) hO0.symm
  rw [hgame]
  simpa using bfrom_saltedGCM_intCtxt_le (q := q) hAXU O0 (A.online fun _ => false)
    (hA.online_bounded fun _ => false)

/-- **Asymptotic `AI-ROM` Salted GCM-Style `INT-CTXT` Security.** Sharp `Filter.Eventually` lift
without redundant `hSalt` or `hN`. -/
public theorem negligible_airom_saltedGCM_intCtxt
    {Salt K N AD State : ℕ → Type} {len S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)]
    {hash : ∀ lam, BitString (len lam) → AD lam × BitString (len lam) → BitString (len lam)}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (hε : Negligible ε)
    (hAXU : ∀ᶠ lam in Filter.atTop,
      IsDeltaUniversalHash (PMF.uniformOfFintype (BitString (len lam))) (hash lam) (ε lam))
    (A : ∀ lam, SaltedGCMAdversary (Salt lam) (K lam) (N lam) (AD lam) (State lam)
      (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (saltedGCMIntCtxtGame (hash lam) (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam => 2 * ((lam + 2) * (q lam * (T lam + 3)) + q lam * T lam + q lam)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have htail : Negligible (fun lam =>
      ((poly lam : ℝ≥0) / (2 : ℝ≥0) ^ lam + ((2 : ℝ≥0) ^ (lam + 1))⁻¹) +
        (2 : ℝ≥0) * ((q lam : ℝ≥0) * ε lam)) :=
    (by negligible : Negligible fun lam =>
        (poly lam : ℝ≥0) / (2 : ℝ≥0) ^ lam + ((2 : ℝ≥0) ^ (lam + 1))⁻¹).add
      (by simpa only [mul_comm (ε _) _] using (hε.mul_polynomiallyBounded hq).const_mul 2)
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedGCMIntCtxtGame (hash lam) (q lam) (A lam)) : ℝ) ≤
        ((((poly lam : ℝ≥0) / (2 : ℝ≥0) ^ lam + ((2 : ℝ≥0) ^ (lam + 1))⁻¹) +
          (2 : ℝ≥0) * ((q lam : ℝ≥0) * ε lam) : ℝ≥0) : ℝ) := by
    filter_upwards [hSK, hK, hLen, hAXU, hA] with lam hSKn hKn hLenn hAXUn hAn
    by_cases hq0 : q lam = 0
    · rw [hq0, show Game.succProbability (saltedGCMIntCtxtGame (hash lam) 0 (A lam)) = 0 by
        simp [saltedGCMIntCtxtGame, airomGame, saltedGCMIntCtxtExp, saltedGCMIntCtxtLoop,
          Game.succProbability]]
      exact NNReal.coe_nonneg _
    · set P : ℕ := (S lam + (lam + 1)) * (q lam * (T lam + 3))
      have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
        (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.succ_pos _))
      have hb := airom_saltedGCM_intCtxt_le (q := q lam) (P := P) (slack := ((lam + 1 : ℕ) : ℝ))
        hAXUn (A lam) hAn hP_pos
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hexp : Real.exp (Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
          ((q lam * (T lam + 3) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 :=
        (Real.exp_le_exp.mpr ((div_le_iff₀ (by exact_mod_cast hP_pos)).mpr
          (by simp only [P, Nat.cast_mul, Nat.cast_add, mul_assoc, le_refl]))).trans_eq
          (Real.exp_log two_pos)
      have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) ≤
          (((lam + 2) * (q lam * (T lam + 3)) : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
          have h0 := hKn.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt lam)))
          exact_mod_cast (by simpa only [P, mul_right_comm] using
            Nat.mul_le_mul_right (q lam * (T lam + 3)) (by nlinarith :
              (S lam + (lam + 1)) * 2 ^ lam ≤
                (lam + 2) * (Fintype.card (Salt lam) * Fintype.card (K lam)))))
      have ht2 := div_le_div_of_nonneg_left (Nat.cast_nonneg (q lam * T lam))
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ lam)
        (by exact_mod_cast hKn : (2 : ℝ) ^ lam ≤ (Fintype.card (K lam) : ℝ))
      have ht3 := (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (by positivity))
        (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right two_pos hLenn : (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ _))
          (le_add_of_nonneg_left (NNReal.coe_nonneg (ε lam)))))
        (Nat.cast_nonneg (q lam))).trans_eq (by ring : (q lam : ℝ) * ((ε lam : ℝ) +
          1 / (2 : ℝ) ^ lam) = (q lam : ℝ) * (ε lam : ℝ) + (q lam : ℝ) / (2 : ℝ) ^ lam)
      refine hb.trans ((add_le_add (mul_le_mul hexp
        (show _ ≤ (((lam + 2) * (q lam * (T lam + 3)) + q lam * T lam + q lam : ℕ) : ℝ) /
            (2 : ℝ) ^ lam + (q lam : ℝ) * (ε lam : ℝ) by
          simp only [Nat.cast_add, add_div] at ht1 ht2 ⊢
          linarith)
        (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (zero_le_max_inv_pow _ _)))
        (by norm_num)) le_rfl).trans_eq (by
        simp only [poly, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv,
          NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_ofNat]
        push_cast
        ring))
  exact fun d => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htail d)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.mono hle fun _ h => mul_le_mul' le_rfl (by exact_mod_cast h))

end Cslib.Crypto.AIROM
