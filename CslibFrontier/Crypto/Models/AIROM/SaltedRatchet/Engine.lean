/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.Transport
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Forward-Secure Salted Key-Ratchet Security Bounds in `BF-ROM`, `ROM`, and `AI-ROM`

This module proves concrete and asymptotic real-or-random forward-secure key-ratchet distinguishing
bounds for the `L`-step domain-separated salted KDF-chain (`ratchetEval`) in the bit-fixing random
oracle model (`BF-ROM`), pure random oracle model (`ROM`), and auxiliary-input random oracle model
(`AI-ROM`).

The proof proceeds by induction on the chain length `L`: at each step, we transport the
`BitFixingOracle` along `sliceEquiv : Salt x ((K x AD) + (K x AD)) ≃ Salt x K x (AD + AD)` and
apply `Cslib.Crypto.AIROM.bfrom_slice_avg_le`, `abs_plant_step_le`, and `sum_evalFlag_le` to
decouple the step's session key `k_0` and next chain key `c_1` from the initial chain key `c_0`
with zero collision error (using domain separation `Sum.inl (ad 0) ≠ Sum.inr (ad 0)`).

## Main results

* `Cslib.Crypto.AIROM.SaltedRatchet.bfrom_saltedRatchet_le`: concrete `(P, T)`-`BF-ROM` bound
  `L * P / (|Salt| * |K|) + (L * T + L * (L - 1)) / |K|` for all `P, L, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedRatchet.rom_saltedRatchet_le`: junk-free pure-`ROM` bound
  `(L * T + L * (L - 1)) / |K|` for all `L, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedRatchet.airom_saltedRatchet_zero_advice_le`: junk-free `S = 0`
  `AI-ROM` corollary without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedRatchet.airom_saltedRatchet_le`: general `(S, T)`-`AI-ROM` bound
  for `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedRatchet.airom_saltedRatchet_sqrt_le`: balanced square-root
  `(S, T)`-`AI-ROM` bound via `SaltedSlice.airom_sqrt_of_exp_le` for all `S, L, T : Nat` and
  `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedRatchet.negligible_airom_saltedRatchet`: asymptotic `Negligible`
  corollary under `Filter.Eventually` hypotheses (with no redundant `Salt` lower bound).
-/

namespace Cslib.Crypto.AIROM.SaltedRatchet

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Single-Step Slice Decoupling and `L`-Step Hybrid Induction -/

section BFROM

private def sliceEquiv {Salt K AD : Type} :
    RatchetDomain Salt K AD ≃ Salt × K × (AD ⊕ AD) where
  toFun
    | (a, Sum.inl (c, ad)) => (a, c, Sum.inl ad)
    | (a, Sum.inr (c, ad)) => (a, c, Sum.inr ad)
  invFun
    | (a, c, Sum.inl ad) => (a, Sum.inl (c, ad))
    | (a, c, Sum.inr ad) => (a, Sum.inr (c, ad))
  left_inv := by rintro ⟨a, ⟨c, ad⟩ | ⟨c, ad⟩⟩ <;> rfl
  right_inv := by rintro ⟨a, c, ad | ad⟩ <;> rfl

variable {Salt K AD : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype AD] [DecidableEq AD]

omit [DecidableEq K] in
private theorem uniform_pair_sum_eq (ad0 : AD) (g : K → K → ℝ) :
    ∑ f : AD ⊕ AD → K, (uniformOracle (AD ⊕ AD) K f).toReal *
        g (f (Sum.inr ad0)) (f (Sum.inl ad0)) =
      (Fintype.card K : ℝ)⁻¹ * ∑ k0 : K, (Fintype.card K : ℝ)⁻¹ * ∑ c1 : K, g k0 c1 := by
  let emb : Bool ↪ AD ⊕ AD := ⟨fun b => if b then .inl ad0 else .inr ad0,
    fun b₁ b₂ h => by cases b₁ <;> cases b₂ <;> simp_all⟩
  let ePair : (Bool → K) ≃ K × K := ⟨fun h => (h false, h true), fun p b => if b then p.2 else p.1,
    fun h => funext fun b => by cases b <;> rfl, fun _ => rfl⟩
  have hlaw : (uniformOracle (AD ⊕ AD) K).map (fun f => (f (.inr ad0), f (.inl ad0))) =
      PMF.uniformOfFintype (K × K) := by
    have h := congrArg (PMF.map ePair)
      (Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := K) emb)
    rwa [Probability.PMF.uniformOfFintype_map_equiv ePair, PMF.map_comp] at h
  rw [← Probability.PMF.sum_map_mul (uniformOracle (AD ⊕ AD) K)
    (fun f => (f (.inr ad0), f (.inl ad0))) (fun p => g p.1 p.2), hlaw]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod, Nat.cast_mul,
    mul_inv, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def ratchetMidExp {L : ℕ} (ad : Fin (L + 1) → AD)
    (B : Salt × (Fin (L + 1) → K) × K →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool) :
    ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k0 ← ProbOracleComp.sample ($ᵗ K)
  let c1 ← ProbOracleComp.sample ($ᵗ K)
  let res ← ratchetEvalM a c1 (Fin.tail ad)
  B (a, Fin.cons k0 res.1, res.2)

private noncomputable def ratchetSliceTail {L : ℕ} (ad : Fin (L + 1) → AD)
    (B : Salt × (Fin (L + 1) → K) × K →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool)
    (a : Salt) (k0 c1 : K) : ProbOracleComp (fun _ : Salt × K × (AD ⊕ AD) => K) Bool :=
  reindexProg sliceEquiv
    (ratchetEvalM a c1 (Fin.tail ad) >>= fun res => B (a, Fin.cons k0 res.1, res.2))

omit [Nonempty Salt] in
private theorem bfrom_succ_avg_eq {P : ℕ}
    (O : BitFixingOracle (RatchetDomain Salt K AD) K P)
    (p : ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool)
    (g : Salt → K → (Salt × K × (AD ⊕ AD) → K) → ℝ)
    (hrun : ∀ H', Pr[(reindexProg sliceEquiv p).run fun x => pure (H' x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ c0, g a c0 H') :
    let O' := mapBitFixingOracle sliceEquiv O
    (Game.succProbability (evalAgainstOracle O.toPMF p) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, (Fintype.card K : ℝ)⁻¹ * ∑ c0,
        ∑ H', (O'.toPMF H').toReal * g a c0 H' := by
  intro O'
  rw [Game.coe_succProbability, evalAgainstOracle_reindex sliceEquiv O,
    evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Nonempty K] [DecidableEq K]
  [Fintype AD] [DecidableEq AD] in
private theorem run_ratchetSliceTail_eq {L : ℕ} (ad : Fin (L + 1) → AD)
    (B : Salt × (Fin (L + 1) → K) × K →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool)
    (H' : Salt × K × (AD ⊕ AD) → K) (a : Salt) (k0 c1 : K) :
    ∑ res : (Fin L → K) × K,
        (ProbComp.eval ((ratchetEvalM a c1 (Fin.tail ad)).run
          fun q => pure (H' (sliceEquiv q))) res).toReal *
          Pr[(B (a, Fin.cons k0 res.1, res.2)).run fun q => pure (H' (sliceEquiv q))] =
      Pr[(ratchetSliceTail ad B a k0 c1).run fun x => pure (H' x)] := by
  rw [ratchetSliceTail, run_reindexProg, run_bind, ProbComp.probability_bind]

private theorem bfrom_ratchet_first_step_le {P L T : ℕ}
    (O : BitFixingOracle (RatchetDomain Salt K AD) K P)
    (ad : Fin (L + 1) → AD)
    (B : Salt × (Fin (L + 1) → K) × K →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (ratchetRealExp ad) B)
      (bfromGame O (ratchetMidExp ad) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((2 * L + T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let realRun a c0 (H' : Salt × K × (AD ⊕ AD) → K) :=
    Pr[(ratchetSliceTail ad B a (H' (a, c0, .inr (ad 0)))
      (H' (a, c0, .inl (ad 0)))).run fun x => pure (H' x)]
  let blindRun a (H' : Salt × K × (AD ⊕ AD) → K) (f : AD ⊕ AD → K) :=
    Pr[(ratchetSliceTail ad B a (f (.inr (ad 0))) (f (.inl (ad 0)))).run fun x => pure (H' x)]
  let hitRun a c0 (H' : Salt × K × (AD ⊕ AD) → K) (f : AD ⊕ AD → K) :=
    Pr[evalFlag H' a c0 false (ratchetSliceTail ad B a (f (.inr (ad 0))) (f (.inl (ad 0))))
      (fun _ => pure false)]
  let idealRun a (H' : Salt × K × (AD ⊕ AD) → K) :=
    ∑ f : AD ⊕ AD → K, (uniformOracle (AD ⊕ AD) K f).toReal * blindRun a H' f
  have hR := bfrom_succ_avg_eq O (ratchetRealExp ad B) realRun fun H' => by
    rw [run_reindexProg]
    simp only [ratchetRealExp, ratchetEvalM, bind_assoc, pure_bind, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, run_query]
    simp_rw [run_ratchetSliceTail_eq, ← Finset.mul_sum]
    rfl
  have hM := bfrom_succ_avg_eq O (ratchetMidExp ad B) (fun a _ H' => idealRun a H') fun H' => by
    rw [run_reindexProg]
    simp only [ratchetMidExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
    simp_rw [run_ratchetSliceTail_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀
        (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := K)) : (Fintype.card K : ℝ) ≠ 0)]
    rw [← Finset.mul_sum]
    exact congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ =>
      (Finset.mul_sum ..).symm.trans ((congrArg ((Fintype.card K : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm)).trans
        (uniform_pair_sum_eq (ad 0) fun k0 c1 =>
          Pr[(ratchetSliceTail ad B a k0 c1).run fun x => pure (H' x)]).symm))
  have havg := bfrom_slice_avg_le (Salt := Salt) (K := K) (X := AD ⊕ AD) (R := K)
    (mapBitFixingOracle sliceEquiv O) realRun blindRun hitRun idealRun
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg,
      Probability.PMF.sum_mul_le _ _ 1 fun _ => Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := ((2 * L + T : ℕ) : ℝ)) (err := 0)
    (fun a c0 H' f => by
      simpa only [realRun, blindRun, hitRun, plantOracle, and_self, ↓reduceIte, bind_pure] using
        abs_plant_step_le H' f a c0
          (p := ratchetSliceTail ad B a (f (.inr (ad 0))) (f (.inl (ad 0))))
          pure pure (fun _ => pure false) (fun _ => by simp [run_pure, ProbComp.eval_pure]))
    (fun a H' f => by
      simpa only [hitRun, ratchetSliceTail, zero_add] using sum_evalFlag_le H' a
        (isQueryBounded_reindexProg sliceEquiv
          ((isQueryBounded_ratchetEvalM a _ (Fin.tail ad)).bind fun _ => hB _))
        (fun _ _ => pure false) (C := 0) (by simp))
    (fun _ _ => by simp [idealRun])
  rw [Game.coe_advantage, bfromGame_eq, bfromGame_eq, hR, hM, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa only [add_zero] using havg

omit [DecidableEq Salt] [DecidableEq K] [Fintype AD] [DecidableEq AD] in
private theorem pmf_bind_pull_k0 {α : Type}
    (ν : PMF (RatchetDomain Salt K AD → K))
    (f : (RatchetDomain Salt K AD → K) → Salt → K → PMF α) :
    (ν.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype K).bind fun k0 => f H a k0) =
    (PMF.uniformOfFintype K).bind fun k0 =>
      ν.bind fun H => (PMF.uniformOfFintype Salt).bind fun a => f H a k0 := by
  refine (congrArg (ν.bind ·) (funext fun _ => PMF.bind_comm ..)).trans ?_
  rw [PMF.bind_comm]

/-- **BF-ROM Salted Symmetric Key-Ratchet Bound.** Against any `P`-bit-fixing oracle `O` on
`RatchetDomain Salt K AD`, every `T`-query distinguisher receiving `(a, k_0..k_{L-1}, c_L)`
distinguishes the `L`-step salted key ratchet from independent uniform keys with advantage at most
`L * P / (|Salt| * |K|) + (L * T + L * (L - 1)) / |K|`. Valid unconditionally for all
`P, L, T : Nat` (including `L = 0`, `P = 0`, `T = 0`). -/
public theorem bfrom_saltedRatchet_le {P T : ℕ}
    (O : BitFixingOracle (RatchetDomain Salt K AD) K P) :
    ∀ {L : ℕ} (ad : Fin L → AD)
      (B : Salt × (Fin L → K) × K →
        ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool),
      (∀ c, (B c).IsQueryBounded T) →
      (Game.advantage (bfromGame O (ratchetRealExp ad) B)
        (bfromGame O (ratchetIdealExp L) B) : ℝ) ≤
        ((L * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((L * T + L * (L - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ)
  | 0, ad, B, _ => by
    rw [bfromGame_eq, bfromGame_eq, ratchet_advantage_eq_zero_of_steps_zero O.toPMF ad B]
    simp
  | L + 1, ad, B, hB => by
    have h1 := bfrom_ratchet_first_step_le O ad B hB
    have hmid_eq : bfromGame O (ratchetMidExp ad) B = (PMF.uniformOfFintype K).bind fun k0 =>
        bfromGame O (ratchetRealExp (Fin.tail ad)) fun c => B (c.1, Fin.cons k0 c.2.1, c.2.2) := by
      simp only [bfromGame_eq, evalAgainstOracle, ratchetMidExp, ratchetRealExp, run_bind,
        run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact pmf_bind_pull_k0 O.toPMF _
    have hideal_eq : bfromGame O (ratchetIdealExp (L + 1)) B = (PMF.uniformOfFintype K).bind
        fun k0 => bfromGame O (ratchetIdealExp L) fun c => B (c.1, Fin.cons k0 c.2.1, c.2.2) := by
      simp only [bfromGame_eq, evalAgainstOracle, ratchetIdealExp, run_bind, run_sample,
        ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_fin_succ, pmf_norm]
      exact pmf_bind_pull_k0 O.toPMF _
    have h2 := hmid_eq ▸ hideal_eq ▸ Game.advantage_bind_le (PMF.uniformOfFintype K) _ _ fun k0 =>
      bfrom_saltedRatchet_le O (Fin.tail ad) (fun c => B (c.1, Fin.cons k0 c.2.1, c.2.2))
        (fun _ => hB _)
    have hsum : ((2 * L + T : ℕ) : ℝ) + ((L * T + L * (L - 1) : ℕ) : ℝ) =
        (((L + 1) * T + (L + 1) * L : ℕ) : ℝ) := by
      cases L with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel]
        push_cast
        ring
    simp only [Nat.add_sub_cancel]
    refine (NNReal.coe_le_coe.mpr (Game.advantage_triangle _ (bfromGame O (ratchetMidExp ad) B) _))
      |>.trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← hsum]
    push_cast
    ring

/-- **Pure-ROM Salted Symmetric Key-Ratchet Bound.** Junk-free corollary of `bfrom_saltedRatchet_le`
at `P = 0` against the uniform random oracle (no `P` or `slack` parameters). -/
public theorem rom_saltedRatchet_le {L T : ℕ} (ad : Fin L → AD)
    (B : Salt × (Fin L → K) × K → ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (evalAgainstOracle (uniformOracle (RatchetDomain Salt K AD) K)
        (ratchetRealExp ad B))
      (evalAgainstOracle (uniformOracle (RatchetDomain Salt K AD) K)
        (ratchetIdealExp L B)) : ℝ) ≤
      ((L * T + L * (L - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let O0 : BitFixingOracle (RatchetDomain Salt K AD) K 0 :=
    ⟨∅, le_rfl, fun _ => Classical.choice ‹Nonempty K›⟩
  simpa [bfromGame_eq, toPMF_emptyOracle O0 rfl] using bfrom_saltedRatchet_le O0 ad B hB

/-- **Zero-Advice (`S = 0`) `AI-ROM` Salted Key-Ratchet Corollary.** Junk-free bound without `P`
or `slack`, since `BitString 0` is a singleton and preprocessing is constant. -/
public theorem airom_saltedRatchet_zero_advice_le {L T : ℕ} (ad : Fin L → AD)
    (A : AIROMAdversary (RatchetDomain Salt K AD) K 0 (Salt × (Fin L → K) × K) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (ratchetRealGame ad A) (ratchetIdealGame L A) : ℝ) ≤
      ((L * T + L * (L - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let σ0 : BitString 0 := fun i => i.elim0
  have hconst (exp : (Salt × (Fin L → K) × K →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool) →
      ProbOracleComp (fun _ : RatchetDomain Salt K AD => K) Bool) :
      airomGame exp A = evalAgainstOracle (uniformOracle (RatchetDomain Salt K AD) K)
        (exp (A.online σ0)) := by
    refine congrArg ((uniformOracle (RatchetDomain Salt K AD) K).bind ·) (funext fun H => ?_)
    rw [show A.preprocess H = σ0 from Subsingleton.elim _ _]
  rw [ratchetRealGame, ratchetIdealGame, hconst, hconst]
  exact rom_saltedRatchet_le ad (A.online σ0) (hA.online_bounded σ0)

end BFROM

/-! ### `AI-ROM` and Asymptotic Forward-Secure Key-Ratchet Bounds -/

section AIROM

variable {Salt K AD : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype AD] [DecidableEq AD]

/-- **AI-ROM Salted Symmetric Key-Ratchet Bound (general `P >= 1`).** Lifts
`bfrom_saltedRatchet_le` through `airom_to_bfrom_distinguish_exp_of_le` for all `P >= 1` and
`0 < slack`. -/
public theorem airom_saltedRatchet_le {S L T P : ℕ} (ad : Fin L → AD)
    (A : AIROMAdversary (RatchetDomain Salt K AD) K S (Salt × (Fin L → K) × K) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (ratchetRealGame ad A) (ratchetIdealGame L A) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((L * T + L * (L - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_to_bfrom_distinguish_exp_of_le (ratchetRealExp ad) (ratchetIdealExp L)
    (fun _ hB => isQueryBounded_ratchetRealExp ad hB)
    (fun _ hB => isQueryBounded_ratchetIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedRatchet_le O ad (A.online σ) (hA.online_bounded σ)
  rw [ratchetRealGame, ratchetIdealGame]
  simpa only [Nat.cast_mul] using h

/-- **Balanced Square-Root `AI-ROM` Salted Symmetric Key-Ratchet Bound.** Optimizes `P` via
`Cslib.Crypto.AIROM.airom_sqrt_of_exp_le` for all `S, L, T : Nat` (including `L = 0`, `S = 0`,
`T = 0`) and `0 < slack`. -/
public theorem airom_saltedRatchet_sqrt_le {S L T : ℕ} (ad : Fin L → AD)
    (A : AIROMAdversary (RatchetDomain Salt K AD) K S (Salt × (Fin L → K) × K) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (ratchetRealGame ad A) (ratchetIdealGame L A) : ℝ) ≤
      (1 + 2 * Real.log 2) *
          Real.sqrt ((L : ℝ) * ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (L : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((L * T + L * (L - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hL : L = 0
  · subst hL
    have hz : (Game.advantage (ratchetRealGame ad A) (ratchetIdealGame 0 A) : ℝ) = 0 := by
      simp only [ratchetRealGame, ratchetIdealGame, airomGame, Game.coe_advantage,
        Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
      have heq (H : RatchetDomain Salt K AD → K) :
          Pr[(ratchetRealExp ad (A.online (A.preprocess H))).run fun x => pure (H x)] =
            Pr[(ratchetIdealExp 0 (A.online (A.preprocess H))).run fun x => pure (H x)] := by
        have h0 := congrArg NNReal.toReal
          (ratchet_advantage_eq_zero_of_steps_zero (PMF.pure H) ad (A.online (A.preprocess H)))
        rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
          NNReal.coe_zero, abs_eq_zero, sub_eq_zero] at h0
        simpa [evalAgainstOracle] using h0
      simp_rw [heq, sub_self, abs_zero]
    rw [hz]
    positivity
  · have hL_pos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    have hSK_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
      exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := Salt)) (Fintype.card_pos (α := K))
    have h := airom_sqrt_of_exp_le
      (adv := (Game.advantage (ratchetRealGame ad A) (ratchetIdealGame L A) : ℝ))
      (SK := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) / (L : ℝ))
      (num := ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ))
      (rest := ((L * T + L * (L - 1) : ℕ) : ℝ) / (Fintype.card K : ℝ))
      (slack := slack) (div_pos hSK_pos hL_pos) (by positivity) fun P hP => by
        have hp := airom_saltedRatchet_le ad A hA hP hslack
        have h1 : (L : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) =
            (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) / (L : ℝ)) := by
          field_simp [hL_pos.ne', hSK_pos.ne']
        have h2 : Real.log 2 * ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) / (P : ℝ) =
            Real.log 2 * (((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ)) / (P : ℝ) := by ring
        rw [h1, h2] at hp
        linarith
    have hrad : ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) / (L : ℝ)) =
        (L : ℝ) * ((S : ℝ) + slack) * ((2 * L + T : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
      field_simp [hL_pos.ne', hSK_pos.ne']
    have hinv : 1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) / (L : ℝ)) =
        (L : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
      field_simp [hL_pos.ne', hSK_pos.ne']
    rw [hrad, hinv] at h
    exact h

end AIROM

private theorem ratchet_asymp_step {S L T SaltCard KCard n : ℕ} {adv : ℝ}
    (hSalt_pos : 0 < SaltCard) (hKn : 2 ^ n ≤ KCard)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt ((L : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * L + T : ℕ) : ℝ) /
          ((SaltCard : ℝ) * (KCard : ℝ))) +
      (L : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) +
      ((L * T + L * (L - 1) : ℕ) : ℝ) / (KCard : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((L * (2 * L + T) : ℕ) : ℝ) *
        ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
      ((L + L * T + L * L : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK' : (2 : ℝ) ^ n ≤ (KCard : ℝ) := by exact_mod_cast hKn
  have hSK' : (2 : ℝ) ^ n ≤ (SaltCard : ℝ) * (KCard : ℝ) := by
    exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left KCard hSalt_pos)
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrad : (L : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * L + T : ℕ) : ℝ) /
      ((SaltCard : ℝ) * (KCard : ℝ)) ≤
      ((L * (2 * L + T) : ℕ) : ℝ) *
        ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    have heq : (L : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * L + T : ℕ) : ℝ) /
        ((SaltCard : ℝ) * (KCard : ℝ)) =
        ((L * (2 * L + T) : ℕ) : ℝ) *
          ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) +
            ((n + 1 : ℕ) : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ))) := by
      push_cast
      ring
    rw [heq]
    gcongr
  have hts : (1 + 2 * Real.log 2) * Real.sqrt ((L : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((2 * L + T : ℕ) : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ))) ≤
      3 * Real.sqrt (((L * (2 * L + T) : ℕ) : ℝ) *
        ((S : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :=
    mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : (L : ℝ) / ((SaltCard : ℝ) * (KCard : ℝ)) ≤ (L : ℝ) / (2 : ℝ) ^ n := by gcongr
  have hnum : L * T + L * (L - 1) ≤ L * T + L * L :=
    Nat.add_le_add_left (Nat.mul_le_mul_left L (Nat.sub_le L 1)) (L * T)
  have hnumR : ((L * T + L * (L - 1) : ℕ) : ℝ) ≤ ((L * T + L * L : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have ht2 : ((L * T + L * (L - 1) : ℕ) : ℝ) / (KCard : ℝ) ≤
      ((L * T + L * L : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right hnumR (by positivity)).trans (by gcongr)
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  have hsum : (L : ℝ) / (2 : ℝ) ^ n + ((L * T + L * L : ℕ) : ℝ) / (2 : ℝ) ^ n =
      ((L + L * T + L * L : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted Symmetric Key-Ratchet Security.** For polynomially bounded
`(L, T)`, arbitrary advice schedule `S` with `Negligible (fun n => S n / (|Salt n| * |K n|))`,
eventually `2 ^ n <= |K n|`, and eventually `(A n).IsQueryBounded (T n)`, every adversary family
has negligible distinguishing advantage. No separate `Salt` lower bound is required (nonemptiness
gives `1 <= |Salt n|`), so canonical `Salt n = K n = BitString n` with `S n <= 2 ^ n` applies
directly. -/
public theorem negligible_airom_saltedRatchet
    {Salt K AD : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (AD n)] [∀ n, DecidableEq (AD n)]
    {S L T : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (ad : ∀ n, Fin (L n) → AD n)
    (A : ∀ n, AIROMAdversary (RatchetDomain (Salt n) (K n) (AD n)) (K n) (S n)
      (Salt n × (Fin (L n) → K n) × K n) Bool)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (ratchetRealGame (ad n) (A n))
      (ratchetIdealGame (L n) (A n))) := by
  let polyA : ℕ → ℕ := fun n => L n * (2 * L n + T n)
  let polyB : ℕ → ℕ := fun n => L n + L n * T n + L n * L n
  have hpolyA : PolynomiallyBounded polyA :=
    hL.mul (((PolynomiallyBounded.const 2).mul hL).add hT)
  have hpolyB : PolynomiallyBounded polyB := (hL.add (hL.mul hT)).add (hL.mul hL)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (ratchetRealGame (ad n) (A n)) (ratchetIdealGame (L n) (A n)) : ℝ) ≤
        3 * Real.sqrt ((polyA n : ℝ) *
            ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
              ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
          (polyB n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    exact ratchet_asymp_step Fintype.card_pos hKn
      (airom_saltedRatchet_sqrt_le (ad n) (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedRatchet
