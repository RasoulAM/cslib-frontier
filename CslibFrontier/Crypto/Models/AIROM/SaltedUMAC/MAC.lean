/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Defs
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Blind
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonce-Respecting EUF-CMA Unforgeability Bounds for Salted UMAC

This module proves concrete adaptive `q`-signing-query nonce-respecting EUF-CMA bounds for salted
nonce-based UMAC over any `eps`-almost-Delta-universal (`eps`-AXU) hash family `h : KH -> M -> Tag`
into an additive group `Tag` (for arbitrary message type `M` with `[DecidableEq M]`,
without any `[Finite M]` assumption) in `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`, together with a
junk-free `S = 0` pure-ROM corollary and a sharp `Filter.Eventually` `Negligible` lift.

The key-hit decoupling step reuses `Cslib.Crypto.AIROM.bfrom_slice_avg_le`,
`Cslib.Crypto.AIROM.abs_plant_step_le`, `Cslib.Crypto.AIROM.sum_evalFlag_le`,
`Cslib.Crypto.AIROM.sum_uniformOracle_sumElim`,
`Cslib.Crypto.AIROM.AdaptivePRF.saltedKeyedPairEquiv`, and
`Cslib.Crypto.AIROM.BitFixingOracle.sum_toReal_reindex`; the ideal-pad tag-oracle step
reuses `Cslib.Crypto.AIROM.SaltedUMAC.blindUmacTagLoop_prob_le`; the factor-2 `AI-ROM` regime
reuses `Cslib.Crypto.AIROM.AdaptivePRF.airom_search_le_two_of_le`; and the `S = 0` pure-ROM lift
reuses `Cslib.Crypto.AIROM.airomGame_zero_advice_eq_bfromGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedUMAC.bfrom_saltedUmacMac_le`: unconditional `(P, T)`-`BF-ROM`
  nonce-respecting EUF-CMA bound
  `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + max eps (1 / |Tag|)`.
* `Cslib.Crypto.AIROM.SaltedUMAC.airom_saltedUmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedUMAC.airom_saltedUmacMac_le_two`: multiplicative-factor-2 `AI-ROM`
  bound when `(S + slack) * ((q + 1) * (T + 2)) <= P` (handling `P = 0` when `S = 0` and
  `slack <= 0`).
* `Cslib.Crypto.AIROM.SaltedUMAC.airom_saltedUmacMac_le_pure`: junk-free `S = 0` pure-ROM bound
  `((q + 1) * T) / |K| + max eps (1 / |Tag|)` with no `P` or `slack` parameters.
* `Cslib.Crypto.AIROM.SaltedUMAC.negligible_airom_saltedUmacMac`: asymptotic `Negligible` EUF-CMA
  security under sharp positive sufficient hypotheses on `q`, `T`, `S / (|Salt| * |K|)`,
  `1 / |K|`, `1 / |Tag|`, and `eps`.
-/

namespace Cslib.Crypto.AIROM.SaltedUMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key-Hit Decoupling and `BF-ROM` EUF-CMA Bound -/

section BFROM

variable {Salt K KH M N Tag State : Type}

private abbrev umacSliceTag [AddGroup Tag] (h : KH → M → Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (m : M) (nonce : N) : Tag :=
  h (f (.inl ())).1 m + (f (.inr nonce)).2

private abbrev umacSim {α : Type}
    (p : ProbOracleComp (fun _ : UmacDomain Salt K N => UmacRange KH Tag) α) :
    ProbOracleComp (fun _ : Salt × K × (Unit ⊕ N) => UmacRange KH Tag) α :=
  ProbOracleComp.simulate
    (fun q => ProbOracleComp.query ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm q)) p

private noncomputable def umacHitCont [DecidableEq N] [AddGroup Tag]
    (h : KH → M → Tag) (f : Unit ⊕ N → UmacRange KH Tag) (log : List (M × N))
    (next : List (M × N) → Option (State × Option Tag) → ProbComp Bool) :
    (M × N × State) ⊕ (M × N × Tag) → ProbComp Bool
  | .inr _ => pure false
  | .inl (m, nonce, st') =>
    if nonce ∈ log.map Prod.snd then next log (some (st', none))
    else next ((m, nonce) :: log) (some (st', some (umacSliceTag h f m nonce)))

private noncomputable def hitUmacLoop [DecidableEq Salt] [DecidableEq K]
    [DecidableEq N] [AddGroup Tag]
    (h : KH → M → Tag) (H : Salt × K × (Unit ⊕ N) → UmacRange KH Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (a : Salt) (k : K)
    (B : UmacMacOnline Salt K KH M N Tag State) :
    ℕ → List (M × N) → Option (State × Option Tag) → ProbComp Bool
  | 0, _, st => evalFlag H a k false (umacSim (B (a, st))) fun _ => pure false
  | r' + 1, log, st =>
    evalFlag H a k false (umacSim (B (a, st)))
      (umacHitCont h f log (hitUmacLoop h H f a k B r'))

private theorem sum_hitUmacLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    [DecidableEq N] [AddGroup Tag] {T : ℕ}
    (h : KH → M → Tag) (H : Salt × K × (Unit ⊕ N) → UmacRange KH Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (a : Salt)
    {B : UmacMacOnline Salt K KH M N Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (M × N)) (st : Option (State × Option Tag)),
      ∑ k : K, Pr[hitUmacLoop h H f a k B r log st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, _, st =>
    (sum_evalFlag_le H a (IsQueryBounded.simulate (fun _ => .query _) (hB (a, st))) _
      (C := 0) (fun _ => by simp)).trans_eq (by simp)
  | r' + 1, log, st =>
    (sum_evalFlag_le H a (IsQueryBounded.simulate (fun _ => .query _) (hB (a, st))) _
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => by
        cases resp with
        | inr _ =>
          simp only [umacHitCont, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
            ↓reduceIte, ENNReal.toReal_zero, Finset.sum_const_zero]
          positivity
        | inl _ =>
          dsimp only [umacHitCont]
          split_ifs
          · exact sum_hitUmacLoop_le h H f a hB r' _ _
          · exact sum_hitUmacLoop_le h H f a hB r' _ _).trans_eq (by
      push_cast
      ring)

private noncomputable def umacRealCont [DecidableEq M] [DecidableEq N] [AddGroup Tag]
    [DecidableEq Tag] (h : KH → M → Tag) (a : Salt) (k : K)
    (B : UmacMacOnline Salt K KH M N Tag State) (r : ℕ) (log : List (M × N)) :
    (M × N × State) ⊕ (M × N × Tag) →
      ProbOracleComp (fun _ : Salt × K × (Unit ⊕ N) => UmacRange KH Tag) Bool
  | .inr (m, nonce, tag) =>
    umacSim (umacQueryM h a k m nonce) >>= fun tag' =>
      pure (decide ((m, nonce) ∉ log ∧ tag' = tag))
  | .inl (m, nonce, st') =>
    match r with
    | 0 => pure false
    | r' + 1 =>
      if nonce ∈ log.map Prod.snd then
        umacSim (saltedUmacMacLoop h a k B r' log (some (st', none)))
      else
        umacSim (umacQueryM h a k m nonce) >>= fun tag =>
          umacSim (saltedUmacMacLoop h a k B r' ((m, nonce) :: log) (some (st', some tag)))

private noncomputable def umacBlindCont [DecidableEq M] [DecidableEq N] [AddGroup Tag]
    [DecidableEq Tag] (h : KH → M → Tag) (f : Unit ⊕ N → UmacRange KH Tag)
    (r : ℕ) (log : List (M × N))
    (next : List (M × N) → Option (State × Option Tag) → ProbComp Bool) :
    (M × N × State) ⊕ (M × N × Tag) → ProbComp Bool
  | .inr (m, nonce, tag) => pure (decide ((m, nonce) ∉ log ∧ umacSliceTag h f m nonce = tag))
  | .inl (m, nonce, st') =>
    match r with
    | 0 => pure false
    | _ + 1 =>
      if nonce ∈ log.map Prod.snd then next log (some (st', none))
      else next ((m, nonce) :: log) (some (st', some (umacSliceTag h f m nonce)))

private noncomputable def blindUmacRawLoop
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (H : Salt × K × (Unit ⊕ N) → UmacRange KH Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (a : Salt)
    (B : UmacMacOnline Salt K KH M N Tag State) :
    ℕ → List (M × N) → Option (State × Option Tag) → ProbComp Bool
  | 0, log, st =>
    ((B (a, st)).run fun x => pure (H ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x))) >>=
      umacBlindCont h f 0 log fun _ _ => pure false
  | r' + 1, log, st =>
    ((B (a, st)).run fun x => pure (H ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x))) >>=
      umacBlindCont h f (r' + 1) log (blindUmacRawLoop h H f a B r')

private theorem saltedUmacMacLoop_plant_eq_cont [DecidableEq Salt] [DecidableEq K]
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (H : Salt × K × (Unit ⊕ N) → UmacRange KH Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (a : Salt) (k : K)
    (B : UmacMacOnline Salt K KH M N Tag State)
    (r : ℕ) (log : List (M × N)) (st : Option (State × Option Tag)) :
    (saltedUmacMacLoop h a k B r log st).run
        (fun x => pure (plantOracle a k H f ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x))) =
      (umacSim (B (a, st)) >>= umacRealCont h a k B r log).run
        fun x => pure (plantOracle a k H f x) := by
  unfold saltedUmacMacLoop umacSim
  simp only [run_bind, run_simulate, run_query]
  refine congrArg _ (funext fun resp => ?_)
  cases resp with
  | inr _ => simp [umacRealCont, umacSim, run_simulate, run_query]
  | inl _ =>
    cases r with
    | zero => simp [umacRealCont, run_pure]
    | succ _ =>
      dsimp only [umacRealCont]
      split_ifs
      · simp [umacSim, run_simulate, run_query]
      · simp [umacSim, run_bind, run_simulate, run_query]

private theorem abs_saltedUmacMacLoop_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (H : Salt × K × (Unit ⊕ N) → UmacRange KH Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (a : Salt) (k : K)
    (B : UmacMacOnline Salt K KH M N Tag State) :
    ∀ (r : ℕ) (log : List (M × N)) (st : Option (State × Option Tag)),
      |Pr[(saltedUmacMacLoop h a k B r log st).run
            fun x => pure (plantOracle a k H f
              ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x))] -
        Pr[blindUmacRawLoop h H f a B r log st]| ≤
        Pr[hitUmacLoop h H f a k B r log st]
  | 0, log, st => by
    rw [saltedUmacMacLoop_plant_eq_cont, blindUmacRawLoop, hitUmacLoop]
    have hb : (umacSim (B (a, st)) >>= fun resp => ProbOracleComp.sample
        (umacBlindCont h f 0 log (fun _ _ => pure false) resp)).run
        (fun x => pure (H x)) =
        ((B (a, st)).run fun x => pure (H ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x))) >>=
          umacBlindCont h f 0 log fun _ _ => pure false := by
      simp only [umacSim, run_bind, run_simulate, run_query, run_sample]
    rw [← hb]
    refine abs_plant_step_le H f a k (umacRealCont h a k B 0 log) _ (fun _ => pure false)
      fun resp => ?_
    cases resp with
    | inr _ =>
      simp [umacRealCont, umacBlindCont, umacQueryM, umacSliceTag,
        AdaptivePRF.saltedKeyedPairEquiv, plantOracle, run_bind, run_query, run_pure]
    | inl _ => simp [umacRealCont, umacBlindCont, run_pure]
  | r' + 1, log, st => by
    rw [saltedUmacMacLoop_plant_eq_cont, blindUmacRawLoop, hitUmacLoop]
    have hb : (umacSim (B (a, st)) >>= fun resp => ProbOracleComp.sample
        (umacBlindCont h f (r' + 1) log (blindUmacRawLoop h H f a B r') resp)).run
        (fun x => pure (H x)) =
        ((B (a, st)).run fun x => pure (H ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x))) >>=
          umacBlindCont h f (r' + 1) log (blindUmacRawLoop h H f a B r') := by
      simp only [umacSim, run_bind, run_simulate, run_query, run_sample]
    rw [← hb]
    refine abs_plant_step_le H f a k (umacRealCont h a k B (r' + 1) log) _
      (umacHitCont h f log (hitUmacLoop h H f a k B r')) fun resp => ?_
    cases resp with
    | inr _ =>
      simp [umacRealCont, umacBlindCont, umacHitCont, umacSim, umacQueryM, umacSliceTag,
        AdaptivePRF.saltedKeyedPairEquiv, plantOracle, run_bind, run_query, run_pure]
    | inl p =>
      rcases p with ⟨m, nonce, st'⟩
      dsimp only [umacRealCont, umacBlindCont, umacHitCont]
      split_ifs
      · simpa [umacSim, run_simulate, run_query, run_sample] using
          abs_saltedUmacMacLoop_plant_sub_blind_le h H f a k B r' log (some (st', none))
      · simpa [umacSim, umacQueryM, umacSliceTag, AdaptivePRF.saltedKeyedPairEquiv, plantOracle,
          run_bind, run_simulate, run_query, run_sample] using
          abs_saltedUmacMacLoop_plant_sub_blind_le h H f a k B r' ((m, nonce) :: log)
            (some (st', some (umacSliceTag h f m nonce)))

private theorem blindUmacRawLoop_eq_tagLoop
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (H : Salt × K × (Unit ⊕ N) → UmacRange KH Tag)
    (f : Unit ⊕ N → UmacRange KH Tag) (a : Salt)
    (B : UmacMacOnline Salt K KH M N Tag State) :
    ∀ (r : ℕ) (logTag : List (UmacLogEntry M N Tag)) (st : Option (State × Option Tag)),
      blindUmacRawLoop h H f a B r (logTag.map fun e => (e.msg, e.nonce)) st =
        (blindUmacTagLoop h (f (.inl ())).1
          (fun s => (B (a, s)).run
            fun x => pure (H ((AdaptivePRF.saltedKeyedPairEquiv Salt K N).symm x)))
          r logTag st).run fun iv => pure ((f (.inr iv)).2)
  | 0, logTag, st => by
    unfold blindUmacRawLoop blindUmacTagLoop
    simp only [run_bind, run_sample]
    refine congrArg _ (funext fun resp => ?_)
    cases resp with
    | inr _ => simp [umacBlindCont, umacSliceTag, run_query]
    | inl _ => simp [umacBlindCont, run_pure]
  | r' + 1, logTag, st => by
    unfold blindUmacRawLoop blindUmacTagLoop
    simp only [run_bind, run_sample]
    refine congrArg _ (funext fun resp => ?_)
    cases resp with
    | inr _ => simp [umacBlindCont, umacSliceTag, run_query]
    | inl p =>
      rcases p with ⟨m, nonce, st'⟩
      have hmem : (nonce ∈ (logTag.map fun e => (e.msg, e.nonce)).map Prod.snd) ↔
          nonce ∈ logTag.map UmacLogEntry.nonce := by
        simp [List.map_map, Function.comp_def]
      by_cases hn : nonce ∈ logTag.map UmacLogEntry.nonce
      · simp only [umacBlindCont, hmem.mpr hn, hn, ↓reduceIte]
        exact blindUmacRawLoop_eq_tagLoop h H f a B r' logTag (some (st', none))
      · simp only [umacBlindCont, hmem.not.mpr hn, hn, ↓reduceIte, run_bind, run_query,
          pure_bind]
        exact blindUmacRawLoop_eq_tagLoop h H f a B r'
          (⟨m, nonce, umacSliceTag h f m nonce⟩ :: logTag)
          (some (st', some (umacSliceTag h f m nonce)))

private theorem sum_uniformOracle_umac_split [Fintype KH] [Nonempty KH]
    [Fintype N] [DecidableEq N] [Fintype Tag] [Nonempty Tag]
    (φ : KH → (N → Tag) → ℝ) :
    ∑ f : Unit ⊕ N → UmacRange KH Tag,
      (uniformOracle (Unit ⊕ N) (UmacRange KH Tag) f).toReal *
        φ (f (.inl ())).1 (fun iv => (f (.inr iv)).2) =
      ∑ kh : KH, (PMF.uniformOfFintype KH kh).toReal *
        ∑ fPad : N → Tag, (uniformOracle N Tag fPad).toReal * φ kh fPad := by
  rw [sum_uniformOracle_sumElim]
  have h1 : (uniformOracle Unit (UmacRange KH Tag)).map (fun fIn => (fIn ()).1) =
      PMF.uniformOfFintype KH := by
    rw [uniformOracle, show (fun fIn : Unit → KH × Tag => (fIn ()).1) =
        Prod.fst ∘ (Equiv.funUnique Unit (KH × Tag)) from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv, Probability.PMF.uniformOfFintype_prod_map_fst]
  have h2 : (uniformOracle N (UmacRange KH Tag)).map (fun fOut iv => (fOut iv).2) =
      uniformOracle N Tag := by
    rw [uniformOracle, uniformOracle, show (fun fOut : N → KH × Tag => fun iv => (fOut iv).2) =
        Prod.snd ∘ (Equiv.arrowProdEquivProdArrow ..) from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv, Probability.PMF.uniformOfFintype_prod_map_snd]
  rw [← h1, ← h2]
  simp_rw [Probability.PMF.sum_map_mul, Sum.elim_inl, Sum.elim_inr]

/-- **BF-ROM Salted Nonce-Based UMAC EUF-CMA Bound.** Valid unconditionally for all
`P, q, T : Nat` (including `P = 0`, `q = 0`, `T = 0`, `|Salt| = 1`, and `eps = 0`) and arbitrary
message type `M` with `[DecidableEq M]`, whenever `h` is `eps`-Delta-universal (`eps`-AXU). -/
public theorem bfrom_saltedUmacMac_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH]
    [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    {P q T : ℕ} {ε : ℝ≥0} (h : KH → M → Tag)
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (O : BitFixingOracle (UmacDomain Salt K N) (UmacRange KH Tag) P)
    (B : UmacMacOnline Salt K KH M N Tag State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedUmacMacExp h q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  let e := AdaptivePRF.saltedKeyedPairEquiv Salt K N
  have hsplit : (Game.succProbability (bfromGame O (saltedUmacMacExp h q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H' : Salt × K × (Unit ⊕ N) → UmacRange KH Tag, ((O.reindex e).toPMF H').toReal *
          (Pr[(saltedUmacMacLoop h a k B q [] none).run
            fun x => pure (H' (e.symm x))] - 0) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      O.sum_toReal_reindex e]
    simp_rw [sub_zero, saltedUmacMacExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        dsimp only [Function.comp_apply]
        ring))
  rw [hsplit]
  refine (le_abs_self _).trans <| bfrom_slice_avg_le (O.reindex e)
    (fun a k H' => Pr[(saltedUmacMacLoop h a k B q [] none).run
      fun x => pure (H' (e.symm x))])
    (fun a H' f => Pr[blindUmacRawLoop h H' f a B q [] none])
    (fun a k H' f => Pr[hitUmacLoop h H' f a k B q [] none])
    (fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a k H' f => abs_saltedUmacMacLoop_plant_sub_blind_le h H' f a k B q [] none)
    (fun a H' f => sum_hitUmacLoop_le h H' f a hB q [] none)
    fun a H' => ?_
  rw [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  have hrew (f : Unit ⊕ N → UmacRange KH Tag) :
      Pr[blindUmacRawLoop h H' f a B q [] none] =
        Pr[(blindUmacTagLoop h (f (.inl ())).1
          (fun s => (B (a, s)).run fun x => pure (H' (e.symm x)))
          q [] none).run fun iv => pure ((f (.inr iv)).2)] :=
    congrArg (fun p : ProbComp Bool => Pr[p])
      (blindUmacRawLoop_eq_tagLoop h H' f a B q [] none)
  simp_rw [hrew]
  rw [sum_uniformOracle_umac_split (φ := fun kh fPad =>
    Pr[(blindUmacTagLoop h kh
      (fun s => (B (a, s)).run fun x => pure (H' (e.symm x))) q [] none).run
      fun iv => pure (fPad iv)])]
  exact blindUmacTagLoop_prob_le h hAXU _ q

end BFROM

/-! ### `AI-ROM`, Pure-ROM, and Asymptotic EUF-CMA Bounds -/

section AIROM

variable {Salt K KH M N Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype KH] [Nonempty KH]
  [Fintype N] [DecidableEq N]
  [DecidableEq M] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]

/-- **AI-ROM Salted Nonce-Based UMAC EUF-CMA Bound.** Valid for all `P >= 1` and `slack > 0`. -/
public theorem airom_saltedUmacMac_le {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Tag)
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : UmacMacAdversary Salt K KH M N Tag State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedUmacMacGame h q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedUmacMacExp h q)
    (fun _ hB => isQueryBounded_saltedUmacMacExp h hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedUmacMac_le h hAXU O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Nonce-Based UMAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 2) <= P`.** Holds for arbitrary `slack : Real` (also handling
`P = 0` when `S = 0` and `slack <= 0`). -/
public theorem airom_saltedUmacMac_le_two {S q T P : ℕ} {ε : ℝ≥0} (h : KH → M → Tag)
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : UmacMacAdversary Salt K KH M N Tag State S)
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedUmacMacGame h q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) +
        (2 : ℝ) ^ (-slack) :=
  AdaptivePRF.airom_search_le_two_of_le (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    (add_nonneg (add_nonneg (by positivity) (by positivity))
      (le_trans (by positivity) (le_max_right _ _)))
    (by positivity) hregime fun hP hslack =>
      airom_saltedUmacMac_le h hAXU A hA hP hslack

/-- **Pure-ROM (`S = 0`) Salted Nonce-Based UMAC EUF-CMA Corollary.** Junk-free bound with no
presampling budget `P` or `slack`. -/
public theorem airom_saltedUmacMac_le_pure {q T : ℕ} {ε : ℝ≥0} (h : KH → M → Tag)
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (A : UmacMacAdversary Salt K KH M N Tag State 0)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedUmacMacGame h q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  let d : UmacRange KH Tag := Classical.choice inferInstance
  let v : UmacDomain Salt K N → UmacRange KH Tag := fun _ => d
  let σ : BitString 0 := fun i => Fin.elim0 i
  rw [saltedUmacMacGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ]
  have hb := bfrom_saltedUmacMac_le (q := q) h hAXU
    (⟨∅, le_rfl, v⟩ : BitFixingOracle (UmacDomain Salt K N) (UmacRange KH Tag) 0)
    (A.online σ) (hA.online_bounded σ)
  simpa only [Nat.cast_zero, zero_div, zero_add] using hb

end AIROM

private theorem umac_mac_negl_step {Salt K KH M N Tag State : Type} {S q T n : ℕ} {ε : ℝ≥0}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype KH] [Nonempty KH]
    [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h (ε : ℝ≥0∞))
    (A : UmacMacAdversary Salt K KH M N Tag State S)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedUmacMacGame h q A) : ℝ) ≤
      ((2 * ((q + 1) * (T + 2)) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      ((2 * ((q + 1) * (T + 2) * (n + 1) + (q + 1) * T) : ℕ) : ℝ) * (Fintype.card K : ℝ)⁻¹ +
      2 * (ε : ℝ) + 2 * (Fintype.card Tag : ℝ)⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P : ℕ := (S + (n + 1)) * ((q + 1) * (T + 2))
  have hb := airom_saltedUmacMac_le_two h hAXU A hA (slack := ((n + 1 : ℕ) : ℝ)) (P := P) (by
    dsimp only [P]
    push_cast
    rfl)
  have hSK_ge : (Fintype.card K : ℝ) ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast Fintype.card_pos (α := Salt))
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((q + 1) * (T + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (((q + 1) * (T + 2) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Fintype.card K : ℝ)⁻¹ := by
    rw [show (P : ℝ) = (((q + 1) * (T + 2) : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      dsimp only [P]
      push_cast
      ring, mul_div_assoc, add_div, mul_add, mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hSK_ge) (by positivity)
  have hmax : max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) ≤ (ε : ℝ) + (Fintype.card Tag : ℝ)⁻¹ := by
    rw [one_div]
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (NNReal.coe_nonneg ε))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, div_eq_mul_inv (a := (((q + 1) * T : ℕ) : ℝ))]
    at hb
  push_cast at hb ht1 ⊢
  linarith [hb, ht1, hmax]

/-- **Asymptotic `AI-ROM` Salted Nonce-Based UMAC EUF-CMA Security.** Sharp lift requiring only
`PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / (|Salt n| * |K n|))`,
`Negligible (1 / |K n|)`, `Negligible (1 / |Tag n|)`, eventual `eps n`-Delta-universality of `h n`,
`Negligible eps`, and eventual `T n`-query boundedness of `A n`, for arbitrary message families
`M n` (without `[Finite (M n)]`). -/
public theorem negligible_airom_saltedUmacMac
    {Salt K KH M N Tag State : ℕ → Type} {S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (KH n)] [∀ n, Nonempty (KH n)]
    [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    [∀ n, DecidableEq (M n)]
    [∀ n, AddGroup (Tag n)] [∀ n, Fintype (Tag n)] [∀ n, DecidableEq (Tag n)]
    (h : ∀ n, KH n → M n → Tag n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : Negligible (fun n => (Fintype.card (K n) : ℝ≥0)⁻¹))
    (hTag : Negligible (fun n => (Fintype.card (Tag n) : ℝ≥0)⁻¹))
    (hAXU : ∀ᶠ n in Filter.atTop,
      IsDeltaUniversalHash (PMF.uniformOfFintype (KH n)) (h n) (ε n))
    (hε : Negligible ε)
    (A : ∀ n, UmacMacAdversary (Salt n) (K n) (KH n) (M n) (N n) (Tag n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedUmacMacGame (h n) (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2))
  let p2 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + 2) * (n + 1) + (q n + 1) * T n)
  have hp1 : PolynomiallyBounded p1 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 2)))
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      ((((hq.add (.const 1)).mul (hT.add (.const 2))).mul
          (PolynomiallyBounded.id.add (.const 1))).add ((hq.add (.const 1)).mul hT))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedUmacMacGame (h n) (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) * (Fintype.card (K n) : ℝ)⁻¹ +
          2 * (ε n : ℝ) + 2 * (Fintype.card (Tag n) : ℝ)⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hAXU, hA] with n hAXUn hAn
    exact umac_mac_negl_step (h n) hAXUn (A n) hAn
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedUMAC
