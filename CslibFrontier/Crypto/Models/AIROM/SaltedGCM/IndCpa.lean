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
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `IND$-CPA` Security of Salted Random-Oracle GCM-Style AEAD

This module proves concrete `BF-ROM` and `AI-ROM` `IND$-CPA` bounds and the asymptotic `Negligible`
corollary for the nonce-based, salted random-oracle GCM-style AEAD scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedGCM.Defs`.

Because fresh nonces are enforced by the experiment and every fresh encryption derives independent
uniform `(pad, mask)` values from the salted oracle slice, the blind `IND$-CPA` advantage is
identically zero (no nonce-collision or AXU error term appears).

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedGCM_indCpa_le`: concrete `BF-ROM` `IND$-CPA` bound
  `P / (|Salt| * |K|) + ((q + 1) * T) / |K|`.
* `Cslib.Crypto.AIROM.airom_saltedGCM_indCpa_le`: concrete `AI-ROM` `IND$-CPA` bound valid for
  `1 ≤ P`, all `q, T : ℕ`, and all `0 ≤ slack`.
* `Cslib.Crypto.AIROM.rom_saltedGCM_indCpa_le`: pure-`ROM` (`S = 0`) `IND$-CPA` corollary without
  `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.negligible_airom_saltedGCM_indCpa`: asymptotic `AI-ROM` `IND$-CPA` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindIndCpa

variable {Salt K N AD State : Type} {mLen : ℕ}

private def cpaCt (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (f : SaltedGCMInput N → BitString mLen) (iv : N) (ad : AD) (m : BitString mLen) :
    SaltedGCMCiphertext N AD mLen :=
  let c := m + f (.inr (false, iv))
  ⟨iv, ad, c, hash (f (.inl ())) (ad, c) + f (.inr (true, iv))⟩

private noncomputable def hitCpaLoop [DecidableEq Salt] [DecidableEq K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) (k : K) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ℕ → List N → Option (State × Option (SaltedGCMCiphertext N AD mLen)) → ProbComp Bool
  | 0, _, st =>
    Prod.snd <$> (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
  | r' + 1, used, st => open scoped Classical in do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl (iv, ad, m, st') =>
        if iv ∈ used then hitCpaLoop hash H f a k B r' used (some (st', none))
        else hitCpaLoop hash H f a k B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))

private theorem sum_hitCpaLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) {B : SaltedGCMCpaOnline Salt K N AD State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (SaltedGCMCiphertext N AD mLen))),
      ∑ k : K, Pr[hitCpaLoop hash H f a k B r used st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, used, st => by
    have heq (k : K) : hitCpaLoop hash H f a k B 0 used st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitCpaLoop evalFlag
      rw [map_eq_pure_bind]
      exact congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by cases hit <;> rfl)
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, used, st => by
    let step (k : K) : (N × AD × BitString mLen × State) ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl (iv, ad, m, st') => open scoped Classical in
          if iv ∈ used then hitCpaLoop hash H f a k B r' used (some (st', none))
          else hitCpaLoop hash H f a k B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))
    refine (sum_evalFlag_le H a (hB (a, st)) step (C := (((r' + 1) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [step, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl _ =>
      dsimp only [step]
      split_ifs <;> exact sum_hitCpaLoop_le hash H f a hB r' _ _

private noncomputable def blindCpaRealLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ℕ → List N → Option (State × Option (SaltedGCMCiphertext N AD mLen)) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl (iv, ad, m, st') =>
      if iv ∈ used then blindCpaRealLoop hash H f a B r' used (some (st', none))
      else blindCpaRealLoop hash H f a B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))

private theorem abs_saltedGCMCpaRealLoop_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (f : SaltedGCMInput N → BitString mLen)
    (a : Salt) (k : K) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (SaltedGCMCiphertext N AD mLen))),
      |Pr[(saltedGCMCpaRealLoop hash a k B r used st).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[blindCpaRealLoop hash H f a B r used st]| ≤
        Pr[hitCpaLoop hash H f a k B r used st]
  | 0, used, st => by
    let c : (N × AD × BitString mLen × State) ⊕ Bool →
        ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[blindCpaRealLoop hash H f a B 0 used st] =
        Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindCpaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [c]))
    have hh : Pr[hitCpaLoop hash H f a k B 0 used st] =
        Pr[evalFlag H a k false (B (a, st)) fun _ => pure false] := by
      rw [hitCpaLoop, evalFlag, map_eq_pure_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by cases hit <;> rfl))
    rw [saltedGCMCpaRealLoop, h0, hh]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, used, st => by
    classical
    let cReal : (N × AD × BitString mLen × State) ⊕ Bool →
        ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
      | .inr b => pure b
      | .inl (iv, ad, m, st') =>
          if iv ∈ used then saltedGCMCpaRealLoop hash a k B r' used (some (st', none))
          else do
            let kh ← ProbOracleComp.query (a, k, Sum.inl ())
            let pad ← ProbOracleComp.query (a, k, Sum.inr (false, iv))
            let mask ← ProbOracleComp.query (a, k, Sum.inr (true, iv))
            let ct : SaltedGCMCiphertext N AD mLen :=
              ⟨iv, ad, m + pad, hash kh (ad, m + pad) + mask⟩
            saltedGCMCpaRealLoop hash a k B r' (iv :: used) (some (st', some ct))
    let cBlind : (N × AD × BitString mLen × State) ⊕ Bool →
        ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
      | .inr b => pure b
      | .inl (iv, ad, m, st') => ProbOracleComp.sample <|
          if iv ∈ used then blindCpaRealLoop hash H f a B r' used (some (st', none))
          else
            blindCpaRealLoop hash H f a B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))
    let hStep : (N × AD × BitString mLen × State) ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl (iv, ad, m, st') =>
          if iv ∈ used then hitCpaLoop hash H f a k B r' used (some (st', none))
          else hitCpaLoop hash H f a k B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))
    have ha : saltedGCMCpaRealLoop hash a k B (r' + 1) used st = B (a, st) >>= cReal :=
      congrArg (B (a, st) >>= ·) (funext fun r => by cases r <;> simp [cReal])
    have hb : Pr[blindCpaRealLoop hash H f a B (r' + 1) used st] =
        Pr[(B (a, st) >>= cBlind).run fun x => pure (H x)] := by
      rw [blindCpaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [cBlind]))
    rw [ha, hb]
    refine abs_plant_step_le H f a k cReal cBlind hStep fun resp => ?_
    cases resp with
    | inr _ => simp [cReal, cBlind, hStep]
    | inl _ =>
      dsimp only [cReal, cBlind, hStep]
      split_ifs
      · simpa [run_sample] using
          abs_saltedGCMCpaRealLoop_plant_sub_blind_le hash H f a k B r' used _
      · simpa [cpaCt, plantOracle, run_bind, run_query, run_sample] using
          abs_saltedGCMCpaRealLoop_plant_sub_blind_le hash H f a k B r' _ _

private noncomputable def blindCpaOracleLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (kh : BitString mLen)
    (a : Salt) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ℕ → List N → Option (State × Option (SaltedGCMCiphertext N AD mLen)) →
      ProbOracleComp (fun _ : Bool × N => BitString mLen) Bool
  | 0, _, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (iv, ad, m, st') =>
      if iv ∈ used then
        blindCpaOracleLoop hash H kh a B r' used (some (st', none))
      else
        let pad ← ProbOracleComp.query (false, iv)
        let mask ← ProbOracleComp.query (true, iv)
        let c := m + pad
        let ct : SaltedGCMCiphertext N AD mLen := ⟨iv, ad, c, hash kh (ad, c) + mask⟩
        blindCpaOracleLoop hash H kh a B r' (iv :: used) (some (st', some ct))

private theorem abs_cylinderAcc_query_unif_eq [Fintype N] [DecidableEq N]
    (e : BitString mLen ≃ BitString mLen) (J : Finset (Bool × N))
    (z : Bool × N → BitString mLen) {x : Bool × N} (hx : x ∉ J)
    (p : BitString mLen → ProbOracleComp (fun _ : Bool × N => BitString mLen) Bool)
    (q : BitString mLen → ProbComp Bool)
    (h : ∀ u, |cylinderAcc (uniformOracle (Bool × N) (BitString mLen)) (insert x J)
        (Function.update z x u) (p u) - (1 / (2 ^ mLen : ℝ) ^ (J.card + 1)) * Pr[q (e u)]| = 0) :
    |cylinderAcc (uniformOracle (Bool × N) (BitString mLen)) J z
        (ProbOracleComp.query x >>= p) -
      (1 / (2 ^ mLen : ℝ) ^ J.card) * Pr[($ᵗ BitString mLen) >>= q]| = 0 := by
  have hcard : (Fintype.card (BitString mLen) : ℝ) = (2 ^ mLen : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| = 0
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard,
    ← Equiv.sum_comp e (fun c => Pr[q c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (2 ^ mLen : ℝ) ^ J.card) * (Pr[q (e u)] / (2 ^ mLen : ℝ)) =
      ∑ u, (1 / (2 ^ mLen : ℝ) ^ (J.card + 1)) * Pr[q (e u)] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  exact le_antisymm ((Finset.abs_sum_le_sum_abs _ _).trans (by
    simp_rw [h, Finset.sum_const_zero]
    exact le_rfl)) (abs_nonneg _)

private theorem abs_cylinderAcc_blindCpa_sub_ideal_eq [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (kh : BitString mLen)
    (a : Salt) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (SaltedGCMCiphertext N AD mLen)))
      (J : Finset (Bool × N)) (z : Bool × N → BitString mLen),
      (∀ b iv, (b, iv) ∈ J ↔ iv ∈ used) →
      |cylinderAcc (uniformOracle (Bool × N) (BitString mLen)) J z
          (blindCpaOracleLoop hash H kh a B r used st) -
        (1 / (2 ^ mLen : ℝ) ^ J.card) *
          Pr[(saltedGCMCpaIdealLoop a B r used st).run fun x => pure (H x)]| = 0
  | 0, _, st, J, z, _ => by
    rw [blindCpaOracleLoop, saltedGCMCpaIdealLoop, run_bind]
    refine le_antisymm ((abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_).trans le_rfl)
      (abs_nonneg _)
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b =>
      cases b
      · simp [cylinderAcc_pure_false]
      · rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
        simp [BitString]
  | r' + 1, used, st, J, z, hinv => by
    rw [blindCpaOracleLoop, saltedGCMCpaIdealLoop, run_bind]
    refine le_antisymm ((abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_).trans le_rfl)
      (abs_nonneg _)
    cases resp with
    | inr b =>
      cases b
      · simp [cylinderAcc_pure_false]
      · rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
        simp [BitString]
    | inl p =>
      rcases p with ⟨iv, ad, m, st'⟩
      by_cases hmem : iv ∈ used
      · simpa [hmem] using (abs_cylinderAcc_blindCpa_sub_ideal_eq hash H kh a B r' used _ J z
          hinv).le
      · simp only [hmem, ↓reduceIte, run_bind, run_sample]
        have h1J : (false, iv) ∉ J := fun h => hmem ((hinv false iv).mp h)
        have h2J : (true, iv) ∉ insert (false, iv) J := fun h =>
          (Finset.mem_insert.mp h).elim (by simp) fun hm => hmem ((hinv true iv).mp hm)
        refine (abs_cylinderAcc_query_unif_eq (.addLeft m) J z h1J _ _ fun pad => ?_).le
        rw [← Finset.card_insert_of_notMem h1J]
        refine abs_cylinderAcc_query_unif_eq (.addLeft (hash kh (ad, m + pad))) _ _ h2J _ _
          fun mask => ?_
        rw [← Finset.card_insert_of_notMem h2J]
        exact abs_cylinderAcc_blindCpa_sub_ideal_eq hash H kh a B r' (iv :: used) _
          (insert (true, iv) (insert (false, iv) J)) _ fun b iv' => by
            simp only [Finset.mem_insert, Prod.mk.injEq, List.mem_cons, hinv]
            cases b <;> simp

private theorem blindCpaRealLoop_eq_oracleLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (a : Salt)
    (B : SaltedGCMCpaOnline Salt K N AD State mLen)
    (f : SaltedGCMInput N → BitString mLen) :
    ∀ r used st,
      Pr[blindCpaRealLoop hash H f a B r used st] =
        Pr[(blindCpaOracleLoop hash H (f (.inl ())) a B r used st).run
          fun x => pure (f (.inr x))]
  | 0, _, _ => by
    rw [blindCpaRealLoop, blindCpaOracleLoop, run_bind, run_sample]
    exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
  | r' + 1, used, st => by
    rw [blindCpaRealLoop, blindCpaOracleLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal)
      (Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_)
    cases resp with
    | inr _ => simp
    | inl p =>
      rcases p with ⟨iv, ad, m, st'⟩
      dsimp only
      split_ifs
      · exact Probability.PMF.ext_bool
          ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
            (blindCpaRealLoop_eq_oracleLoop hash H a B f r' used _))
      · exact Probability.PMF.ext_bool
          ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp (by
            simpa only [cpaCt, run_bind, run_query, pure_bind] using
              blindCpaRealLoop_eq_oracleLoop hash H a B f r' (iv :: used) _))

private theorem blindCpa_avg_eq_ideal [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (H : SaltedGCMDomain Salt K N → BitString mLen) (a : Salt)
    (B : SaltedGCMCpaOnline Salt K N AD State mLen) (q : ℕ) :
    (∑ f : SaltedGCMInput N → BitString mLen,
        (uniformOracle (SaltedGCMInput N) (BitString mLen) f).toReal *
          Pr[blindCpaRealLoop hash H f a B q [] none]) =
      Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow Unit (Bool × N) (BitString mLen)).trans
    ((Equiv.punitArrowEquiv (BitString mLen)).prodCongr (Equiv.refl _))
  have hcard : Fintype.card (SaltedGCMInput N → BitString mLen) =
      Fintype.card (BitString mLen) * Fintype.card (Bool × N → BitString mLen) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinner (kh : BitString mLen) :
      ∑ g : Bool × N → BitString mLen,
        (uniformOracle (Bool × N) (BitString mLen) g).toReal *
          Pr[(blindCpaOracleLoop hash H kh a B q [] none).run fun x => pure (g x)] =
      Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
    have h0 := abs_cylinderAcc_blindCpa_sub_ideal_eq hash H kh a B q [] none ∅
      (fun _ => fun _ => false) (fun _ _ => by simp)
    simp only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Finset.card_empty, pow_zero, div_one, one_mul, abs_eq_zero, sub_eq_zero] at h0
    exact h0
  calc ∑ kh : BitString mLen, ∑ g : Bool × N → BitString mLen,
          (uniformOracle (SaltedGCMInput N) (BitString mLen) (e.symm (kh, g))).toReal *
            Pr[blindCpaRealLoop hash H (e.symm (kh, g)) a B q [] none]
      = ∑ kh : BitString mLen, (PMF.uniformOfFintype (BitString mLen) kh).toReal *
          ∑ g : Bool × N → BitString mLen,
            (uniformOracle (Bool × N) (BitString mLen) g).toReal *
              Pr[(blindCpaOracleLoop hash H kh a B q [] none).run fun x => pure (g x)] := by
        refine Finset.sum_congr rfl fun kh _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [blindCpaRealLoop_eq_oracleLoop hash H a B (e.symm (kh, g)) q [] none]
        have h1 : (e.symm (kh, g)) (.inl ()) = kh := rfl
        have h2 : (fun x => pure ((e.symm (kh, g)) (.inr x))) =
            (fun x => (pure (g x) : ProbComp (BitString mLen))) := rfl
        rw [h1, h2]
        simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard,
          Nat.cast_mul]
        rw [mul_inv, mul_assoc]
    _ = Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
        simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem bfrom_saltedGCMCpa_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [DecidableEq N]
    [Fintype (SaltedGCMDomain Salt K N → BitString mLen)] {P q : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (O : BitFixingOracle (SaltedGCMDomain Salt K N) (BitString mLen) P)
    (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    (Game.advantage (bfromGame O (saltedGCMCpaRealExp hash q) B)
      (bfromGame O (saltedGCMCpaIdealExp q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedGCMCpaRealLoop hash a k B q [] none).run fun x => pure (H x)] -
            Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)])| := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfromGame, bfromGame, evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have hr : ∑ H, (O.toPMF H).toReal *
        Pr[(saltedGCMCpaRealExp hash q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedGCMCpaRealLoop hash a k B q [] none).run fun x => pure (H x)] := by
    simp_rw [saltedGCMCpaRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hi : ∑ H, (O.toPMF H).toReal *
        Pr[(saltedGCMCpaIdealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
    have h1 : ∑ H, (O.toPMF H).toReal *
          Pr[(saltedGCMCpaIdealExp q B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
      simp_rw [saltedGCMCpaIdealExp, run_bind, run_sample, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        div_eq_inv_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']
  rw [hr, hi, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

end BlindIndCpa

/-! ### Main `IND$-CPA` Security Theorems -/

/-- **BF-ROM Salted GCM-Style `IND$-CPA` Bound.** Valid unconditionally for all `P, q, T : ℕ`. -/
public theorem bfrom_saltedGCM_indCpa_le {Salt K N AD State : Type} {mLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (O : BitFixingOracle (SaltedGCMDomain Salt K N) (BitString mLen) P)
    (B : SaltedGCMCpaOnline Salt K N AD State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedGCMCpaRealExp hash q) B)
      (bfromGame O (saltedGCMCpaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let : Fintype (SaltedGCMDomain Salt K N → BitString mLen) := Pi.instFintype
  rw [bfrom_saltedGCMCpa_eq_avg hash O B]
  exact (bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedGCMCpaRealLoop hash a k B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[blindCpaRealLoop hash H f a B q [] none])
    (fun a k H f => Pr[hitCpaLoop hash H f a k B q [] none])
    (fun a H => Pr[(saltedGCMCpaIdealLoop a B q [] none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_saltedGCMCpaRealLoop_plant_sub_blind_le hash H f a k B q [] none)
    (fun a H f => sum_hitCpaLoop_le hash H f a hB q [] none)
    (fun a H => by rw [blindCpa_avg_eq_ideal hash H a B q, sub_self, abs_zero])).trans_eq
      (add_zero _)

/-- **AI-ROM Salted GCM-Style `IND$-CPA` Bound.** Valid for `1 ≤ P`, all `q, T : ℕ`, and all
`0 ≤ slack`. -/
public theorem airom_saltedGCM_indCpa_le {Salt K N AD State : Type} {mLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (A : SaltedGCMCpaAdversary Salt K N AD State mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 ≤ slack) :
    (Game.advantage (saltedGCMCpaRealGame hash q A) (saltedGCMCpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hpos : 0 < slack
  · have h := airom_to_bfrom_distinguish_of_le (saltedGCMCpaRealExp hash q)
      (saltedGCMCpaIdealExp q)
      (fun _ hB => isQueryBounded_saltedGCMCpaRealExp hash hB)
      (fun _ hB => isQueryBounded_saltedGCMCpaIdealExp hB)
      A hA hP hpos (fun O σ => bfrom_saltedGCM_indCpa_le hash O (A.online σ)
        (hA.online_bounded σ))
    unfold saltedGCMCpaRealGame saltedGCMCpaIdealGame
    refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans h
    · exact airomGame_congr_decEq _ _ _ _
    · exact airomGame_congr_decEq _ _ _ _
  · have hs0 : slack = 0 := le_antisymm (not_lt.mp hpos) hslack
    subst hs0
    have h1 : (Game.advantage (saltedGCMCpaRealGame hash q A) (saltedGCMCpaIdealGame q A) : ℝ) ≤
        1 := NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnn : 0 ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + 0) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) := by
      positivity
    simp only [neg_zero, Real.rpow_zero]
    linarith

/-- **Pure-ROM Salted GCM-Style `IND$-CPA` Bound.** Specialized to `S = 0` with no `P` or `slack`
parameters. -/
public theorem rom_saltedGCM_indCpa_le {Salt K N AD State : Type} {mLen q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (A : SaltedGCMCpaAdversary Salt K N AD State mLen 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedGCMCpaRealGame hash q A) (saltedGCMCpaIdealGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let O0 : BitFixingOracle (SaltedGCMDomain Salt K N) (BitString mLen) 0 :=
    { fixed := ∅, card_le := le_rfl, vals := fun _ => 0 }
  have hO0 : O0.toPMF = uniformOracle (SaltedGCMDomain Salt K N) (BitString mLen) :=
    bitFixingOracle_empty_toPMF O0
  have hconst : ∀ H, A.preprocess H = fun _ => false := fun _ => funext fun i => i.elim0
  have hr : saltedGCMCpaRealGame hash q A =
      bfromGame O0 (saltedGCMCpaRealExp hash q) (A.online fun _ => false) := by
    unfold saltedGCMCpaRealGame airomGame bfromGame
    simp_rw [hconst]
    exact congrArg (evalAgainstOracle · _) hO0.symm
  have hi : saltedGCMCpaIdealGame q A =
      bfromGame O0 (saltedGCMCpaIdealExp q) (A.online fun _ => false) := by
    unfold saltedGCMCpaIdealGame airomGame bfromGame
    simp_rw [hconst]
    exact congrArg (evalAgainstOracle · _) hO0.symm
  rw [hr, hi]
  simpa using bfrom_saltedGCM_indCpa_le (q := q) hash O0 (A.online fun _ => false)
    (hA.online_bounded fun _ => false)

/-- **Asymptotic `AI-ROM` Salted GCM-Style `IND$-CPA` Security.** Sharp `Filter.Eventually` lift
requiring neither `hSalt`, `hN`, `hLen`, nor `hAXU`. -/
public theorem negligible_airom_saltedGCM_indCpa
    {Salt K N AD State : ℕ → Type} {len S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)]
    (hash : ∀ lam, BitString (len lam) → AD lam × BitString (len lam) → BitString (len lam))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (A : ∀ lam, SaltedGCMCpaAdversary (Salt lam) (K lam) (N lam) (AD lam) (State lam)
      (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedGCMCpaRealGame (hash lam) (q lam) (A lam))
        (saltedGCMCpaIdealGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    (lam + 2) * ((q lam + 1) * (T lam + 3)) + (q lam + 1) * T lam + 2
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.advantage (saltedGCMCpaRealGame (hash lam) (q lam) (A lam))
        (saltedGCMCpaIdealGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ (lam / 2) + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hA] with lam hSKn hKn hAn
    set Q : ℕ := (q lam + 1) * (T lam + 3)
    set sl : ℕ := S lam + (lam + 1)
    set P : ℕ := sl * Q * 2 ^ (lam / 2)
    have hQ : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hP_pos : 1 ≤ P :=
      Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _)) hQ) (Nat.pow_pos two_pos)
    have hb := airom_saltedGCM_indCpa_le (q := q lam) (P := P) (slack := ((lam + 1 : ℕ) : ℝ))
      (hash lam) (A lam) hAn hP_pos (by positivity)
    have hdiv (a : ℝ) (c : ℕ) (ha : 0 ≤ a) (hc : 2 ^ lam ≤ c) : a / c ≤ a / (2 : ℝ) ^ (lam / 2) :=
      (div_le_div_of_nonneg_left ha (by positivity) (by exact_mod_cast hc)).trans
        (div_le_div_of_nonneg_left ha (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.div_le_self lam 2)))
    have ht1 : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) ≤
        (((lam + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) := by
      have := hKn.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt lam)))
      have hSK_nat : (S lam + (lam + 1)) * 2 ^ lam ≤
          (lam + 2) * (Fintype.card (Salt lam) * Fintype.card (K lam)) := by nlinarith
      have h2m : 2 ^ (lam / 2) * 2 ^ (lam / 2) ≤ 2 ^ lam :=
        (pow_add 2 _ _).symm ▸ Nat.pow_le_pow_right two_pos (by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast ((Nat.mul_le_mul_left Q (Nat.mul_le_mul_left sl h2m)).trans
        (Nat.mul_le_mul_left Q hSK_nat)).trans_eq' (by
          simp only [P]
          ring) |>.trans_eq (by ring)
    have ht2 := hdiv (((q lam + 1) * T lam : ℕ) : ℝ) _ (Nat.cast_nonneg _) hKn
    have ht3 : 2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Q : ℝ) / (P : ℝ) ≤
        2 / (2 : ℝ) ^ (lam / 2) := by
      have hpos : (0 : ℝ) < (sl : ℝ) * (Q : ℝ) :=
        by exact_mod_cast Nat.mul_pos (Nat.add_pos_right (S lam) (Nat.succ_pos lam)) hQ
      rw [show (S lam : ℝ) + ((lam + 1 : ℕ) : ℝ) = (sl : ℝ) by simp [sl],
        show (P : ℝ) = (sl : ℝ) * (Q : ℝ) * (2 : ℝ) ^ (lam / 2) by simp [P]]
      have hle1 : 2 * Real.log 2 * (sl : ℝ) * (Q : ℝ) ≤ 2 * (sl : ℝ) * (Q : ℝ) :=
        by nlinarith [Real.log_le_sub_one_of_pos two_pos]
      exact (div_le_div_of_nonneg_right hle1 (by positivity)).trans_eq
        (by field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne'])
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hrhs : (((lam + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) +
        (((q lam + 1) * T lam : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) + 2 / (2 : ℝ) ^ (lam / 2) =
        (poly lam : ℝ) / (2 : ℝ) ^ (lam / 2) := by
      simp only [poly, Q]
      push_cast
      ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM
