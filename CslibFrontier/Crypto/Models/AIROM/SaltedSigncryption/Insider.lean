/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Planting
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Insider-Sender (Corrupted `skS`) Confidentiality of Salted Dual-DH Signcryption

This module proves concrete `(P, T)`-`BF-ROM` confidentiality bounds for salted dual-DH signcryption
against an **insider-sender** adversary who is given the sender's secret key `skS` (forward-secret
confidentiality under ephemeral Diffie-Hellman):

* Exact real-vs-uniform equivalence when `e |-> e * g` is bijective
  (`bfrom_signcrypt_insiderIdeal_eq_uniform_of_bijective`).
* Concrete `BF-ROM` real-vs-ideal (`IND$-CPA`) and real-vs-uniform bounds
  (`bfrom_signcrypt_insiderRealSel_le_hit`, `bfrom_signcrypt_insiderRealIdeal_le_hit`,
  `bfrom_signcrypt_insiderRealIdeal_le_cdh`, `bfrom_signcrypt_insiderUniform_le_hit`).
* Concrete `BF-ROM` left-vs-right `IND-CPA` bounds charging presampled triples only once
  (`bfrom_signcrypt_insiderLR_le_hit`, `bfrom_signcrypt_insiderLR_le_cdh`).

All `BF-ROM` bounds hold unconditionally for every `P : Nat` (including `P = 0`) and require only
injectivity of `x |-> x * g` (plus bijectivity for the uniform-ciphertext form).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Challenge-Slice Planting and Exact Blind Distribution Equality -/

section InsiderHelpers

variable {Salt G State Req : Type} {q n : ℕ}

private noncomputable def signcryptInsiderFixedBody
    (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS : ZMod q) (pkS pkR eph : G) (f : SigncryptOp n → BitString n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  match ← B ⟨a, skS, pkS, pkR, none⟩ with
  | .inr b => pure b
  | .inl (req, st) =>
    let c := sel req + f .pad
    signcryptInsiderStage2 B a skS pkS pkR st ⟨eph, c, f (.tag c)⟩

private def opFunEquiv (n : ℕ) :
    (SigncryptOp n → BitString n) ≃ BitString n × (BitString n → BitString n) where
  toFun f := (f .pad, fun c => f (.tag c))
  invFun p := fun | .pad => p.1 | .tag c => p.2 c
  left_inv _ := funext fun | .pad => rfl | .tag _ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private theorem bind_uniformOracle_traced_fixed_eq_blind [DecidableEq Salt] [DecidableEq G]
    (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS : ZMod q) (pkS pkR eph dhS : G)
    (H : SigncryptDomain Salt G n → BitString n) :
    let handler := OracleComp.traceHandler
      (ProbOracleComp.query (spec := fun _ : SigncryptDomain Salt G n => BitString n))
      (signcryptEphEmit a pkS pkR eph dhS)
    (uniformOracle (SigncryptOp n) (BitString n)).bind (fun f =>
      ProbComp.eval (((simulateState handler
        (signcryptInsiderFixedBody sel B a skS pkS pkR eph f)).run []).run
          fun x => pure (H x))) =
      (PMF.uniformOfFintype (BitString n)).bind fun uB =>
        (PMF.uniformOfFintype (BitString n)).bind fun uT =>
          ProbComp.eval (((simulateState handler
            (signcryptInsiderBlindBody B a skS pkS pkR eph uB uT)).run []).run
              fun x => pure (H x)) := by
  intro handler
  simp only [signcryptInsiderFixedBody, signcryptInsiderBlindBody, simulateState_bind,
    StateT.run_bind, run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  conv_rhs =>
    arg 2
    ext uB
    rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  cases p.1 with
  | inr b => simp [PMF.bind_const]
  | inl qst =>
    have hsplit : uniformOracle (SigncryptOp n) (BitString n) =
        (PMF.uniformOfFintype (BitString n × (BitString n → BitString n))).map
          (opFunEquiv n).symm :=
      (Probability.PMF.uniformOfFintype_map_equiv (opFunEquiv n).symm).symm
    rw [hsplit, PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, opFunEquiv, Equiv.coe_fn_symm_mk]
    refine (Probability.PMF.uniformOfFintype_bind_add_left (sel qst.1) fun uB =>
      (PMF.uniformOfFintype (BitString n → BitString n)).bind fun fTag =>
        ProbComp.eval (((simulateState handler
          (signcryptInsiderStage2 B a skS pkS pkR qst.2 ⟨eph, uB, fTag uB⟩)).run p.2).run
            fun x => pure (H x))).trans ?_
    refine congrArg (PMF.bind _) (funext fun uB => ?_)
    rw [← Probability.PMF.uniformOfFintype_pi_map_eval (ι := BitString n)
      (π := fun _ => BitString n) uB, PMF.bind_map]
    rfl

private theorem sum_uniformOracle_insiderFixed_eq
    (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS : ZMod q) (pkS pkR eph dhS : G)
    (H : SigncryptDomain Salt G n → BitString n) :
    (∑ f : SigncryptOp n → BitString n,
      (uniformOracle (SigncryptOp n) (BitString n) f).toReal *
        Pr[(signcryptInsiderFixedBody sel B a skS pkS pkR eph f).run fun x => pure (H x)]) =
      Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
        (signcryptInsiderBlindBody B a skS pkS pkR eph uB uT).run fun x => pure (H x)] := by
  classical
  have hfst (prog : ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool) :
      (ProbComp.eval (((simulateState (OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SigncryptDomain Salt G n => BitString n))
        (signcryptEphEmit a pkS pkR eph dhS)) prog).run []).run fun x => pure (H x))).map
          Prod.fst =
        ProbComp.eval (prog.run fun x => pure (H x)) := by
    rw [← ProbOracleComp.interpret_pure_eq_eval_run,
      ProbOracleComp.interpret_simulateState_traceHandler,
      ProbOracleComp.runWith_traceHandler_map_fst, ← ProbOracleComp.interpret_pure_eq_eval_run]
    congr 2
    funext d
    simp [ProbOracleComp.query, OracleComp.sumHandler]
  have hmap := congrArg (fun ν => ((ν.map Prod.fst) true).toReal)
    (bind_uniformOracle_traced_fixed_eq_blind sel B a skS pkS pkR eph dhS H)
  simpa only [PMF.map_bind, hfst, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.bind_apply_toReal] using hmap

private theorem sum_uniformOracle_insiderFixed_hit_eq [DecidableEq Salt] [DecidableEq G]
    (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS : ZMod q) (pkS pkR eph dhS dhE : G)
    (H : SigncryptDomain Salt G n → BitString n) :
    let handler := OracleComp.traceHandler
      (ProbOracleComp.query (spec := fun _ : SigncryptDomain Salt G n => BitString n))
      (signcryptEphEmit a pkS pkR eph dhS)
    (∑ f : SigncryptOp n → BitString n,
      (uniformOracle (SigncryptOp n) (BitString n) f).toReal *
        Pr[((simulateState handler (signcryptInsiderFixedBody sel B a skS pkS pkR eph f)).run [] >>=
          fun p => pure (decide (dhE ∈ p.2))).run fun x => pure (H x)]) =
      Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
        ((simulateState handler (signcryptInsiderBlindBody B a skS pkS pkR eph uB uT)).run [] >>=
          fun p => pure (decide (dhE ∈ p.2))).run fun x => pure (H x)] := by
  have hmap := congrArg (fun ν => ((ν.map fun p => decide (dhE ∈ p.2)) true).toReal)
    (bind_uniformOracle_traced_fixed_eq_blind sel B a skS pkS pkR eph dhS H)
  simp only [PMF.map_bind, Probability.PMF.bind_apply_toReal] at hmap
  simpa only [PMF.map, Function.comp_def, run_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, Probability.PMF.bind_apply_toReal] using hmap

private theorem run_insiderRealBody_extend_eq_fixed [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (H : SigncryptDomain Salt G n → BitString n) (f : SigncryptOp n → BitString n)
    (a : Salt) (skS skR e : ZMod q) :
    let emb := signcryptChallEmb a (skS • g) (skR • g) (e • g) (skS • (skR • g)) ((e * skR) • g)
    (signcryptInsiderRealBody g sel B a skS skR e).run (fun x => pure (Function.extend emb f H x)) =
      (signcryptInsiderFixedBody sel B a skS (skS • g) (skR • g) (e • g) f).run
        fun x => pure (Function.extend emb f H x) := by
  intro emb
  have hinj := signcryptChallEmb_injective (Salt := Salt) (n := n)
    a (skS • g) (skR • g) (e • g) (skS • (skR • g)) ((e * skR) • g)
  rw [signcryptInsiderRealBody, signcryptInsiderFixedBody, run_bind, run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr _ => rfl
  | inl p =>
    simp only [run_bind, run_query, pure_bind, smul_smul e skR g]
    change (signcryptInsiderStage2 B a skS (skS • g) (skR • g) p.2
      ⟨e • g, sel p.1 + Function.extend emb f H (emb .pad),
        Function.extend emb f H (emb (.tag (sel p.1 + Function.extend emb f H (emb .pad))))⟩).run
      (fun x => pure (Function.extend emb f H x)) = _
    rw [hinj.extend_apply f H .pad, hinj.extend_apply f H (.tag (sel p.1 + f .pad))]

private theorem abs_unfixed_insiderRealSel_sub_ideal_le
    [Fintype Salt] [DecidableEq Salt] [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Module (ZMod q) G] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    (g : G) (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS skR e : ZMod q)
    (hfree : ∀ op : SigncryptOp n,
      signcryptChallEmb a (skS • g) (skR • g) (e • g) (skS • (skR • g)) ((e * skR) • g) op ∉
        O.fixed) :
    let handler := OracleComp.traceHandler
      (ProbOracleComp.query (spec := fun _ : SigncryptDomain Salt G n => BitString n))
      (signcryptEphEmit a (skS • g) (skR • g) (e • g) (skS • (skR • g)))
    |∑ H, (O.toPMF H).toReal *
        (Pr[(signcryptInsiderRealBody g sel B a skS skR e).run fun x => pure (H x)] -
          Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
            (signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT).run
              fun x => pure (H x)])| ≤
      ∑ H, (O.toPMF H).toReal *
        Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
          ((simulateState handler
            (signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT)).run [] >>=
            fun p => pure (decide ((e * skR) • g ∈ p.2))).run fun x => pure (H x)] := by
  intro handler
  let emb := signcryptChallEmb (n := n) a (skS • g) (skR • g) (e • g)
    (skS • (skR • g)) ((e * skR) • g)
  have hplant := sum_toReal_extend_eq O
    (signcryptChallEmb_injective a (skS • g) (skR • g) (e • g) (skS • (skR • g)) ((e * skR) • g))
    hfree fun H => Pr[(signcryptInsiderRealBody g sel B a skS skR e).run fun x => pure (H x)]
  have hrew : ∑ H, (O.toPMF H).toReal *
        (Pr[(signcryptInsiderRealBody g sel B a skS skR e).run fun x => pure (H x)] -
          Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
            (signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT).run
              fun x => pure (H x)]) =
      ∑ H, (O.toPMF H).toReal *
        ∑ f : SigncryptOp n → BitString n, (uniformOracle (SigncryptOp n) (BitString n) f).toReal *
          (Pr[(signcryptInsiderFixedBody sel B a skS (skS • g) (skR • g) (e • g) f).run
              fun x => pure (Function.extend emb f H x)] -
            Pr[(signcryptInsiderFixedBody sel B a skS (skS • g) (skR • g) (e • g) f).run
              fun x => pure (H x)]) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hplant]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← sum_uniformOracle_insiderFixed_eq sel B a skS (skS • g) (skR • g) (e • g)
      (skS • (skR • g)) H, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((O.toPMF H).toReal * ·) ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_sub, ← mul_sub, run_insiderRealBody_extend_eq_fixed]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun H _ => ?_
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← sum_uniformOracle_insiderFixed_hit_eq sel B a skS (skS • g) (skR • g) (e • g)
    (skS • (skR • g)) ((e * skR) • g) H]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun f _ => ?_
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine abs_run_sub_le_trace_mem (Function.extend emb f H) H
    (signcryptEphEmit a (skS • g) (skR • g) (e • g) (skS • (skR • g))) ((e * skR) • g)
    (fun d _ hnot => Function.extend_apply' _ _ _ (signcryptChallEmb_notMem_range fun h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      exact hnot (by simp [signcryptEphEmit, h1, h2, h3, h4, h5, h6]))) _

private theorem bfrom_insider_pt_le [Fintype Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    (g₁ g₂ hit : Salt → ZMod q → ZMod q → ZMod q → (SigncryptDomain Salt G n → BitString n) → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ a skS skR e H, 0 ≤ g₁ a skS skR e H ∧ g₁ a skS skR e H ≤ 1)
    (h2 : ∀ a skS skR e H, 0 ≤ g₂ a skS skR e H ∧ g₂ a skS skR e H ≤ 1)
    (hhit : ∀ a skS skR e H, 0 ≤ hit a skS skR e H)
    (hfree : ∀ a skS skR e,
      (∀ op : SigncryptOp n,
        signcryptChallEmb a (skS • g) (skR • g) (e • g) (skS • (skR • g)) ((e * skR) • g) op ∉
          O.fixed) →
      |∑ H, (O.toPMF H).toReal * (g₁ a skS skR e H - g₂ a skS skR e H)| ≤
        c * ∑ H, (O.toPMF H).toReal * hit a skS skR e H)
    (a : Salt) (skS skR e : ZMod q) :
    let badImg := O.fixed.image fun d => (d.salt, d.ephPK, d.receiverPK)
    |∑ H, (O.toPMF H).toReal * (g₁ a skS skR e H - g₂ a skS skR e H)| ≤
      (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0) +
        c * ∑ H, (O.toPMF H).toReal * hit a skS skR e H := by
  intro badImg
  by_cases hb : (a, e • g, skR • g) ∈ badImg
  · rw [ite_eq_left hb]
    have hle1 : |∑ H, (O.toPMF H).toReal * (g₁ a skS skR e H - g₂ a skS skR e H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (abs_sub_le_iff.mpr ⟨by linarith [(h1 a skS skR e H).2, (h2 a skS skR e H).1],
            by linarith [(h1 a skS skR e H).1, (h2 a skS skR e H).2]⟩)).trans_eq
        (Probability.PMF.sum_toReal O.toPMF)
    have hnn : 0 ≤ c * ∑ H, (O.toPMF H).toReal * hit a skS skR e H :=
      mul_nonneg hc (Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg (hhit ..))
    linarith
  · rw [ite_eq_right hb, zero_add]
    exact hfree a skS skR e fun op hop => hb (Finset.mem_image.mpr ⟨_, hop, rfl⟩)

private theorem bfrom_insider_avg_split [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : P = 0 ∨ Function.Injective (fun x : ZMod q => x • g))
    (g₁ g₂ hit : Salt → ZMod q → ZMod q → ZMod q → (SigncryptDomain Salt G n → BitString n) → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ a skS skR e H, 0 ≤ g₁ a skS skR e H ∧ g₁ a skS skR e H ≤ 1)
    (h2 : ∀ a skS skR e H, 0 ≤ g₂ a skS skR e H ∧ g₂ a skS skR e H ≤ 1)
    (hhit : ∀ a skS skR e H, 0 ≤ hit a skS skR e H)
    (hfree : ∀ a skS skR e,
      (∀ op : SigncryptOp n,
        signcryptChallEmb a (skS • g) (skR • g) (e • g) (skS • (skR • g)) ((e * skR) • g) op ∉
          O.fixed) →
      |∑ H, (O.toPMF H).toReal * (g₁ a skS skR e H - g₂ a skS skR e H)| ≤
        c * ∑ H, (O.toPMF H).toReal * hit a skS skR e H) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q,
          ∑ H, (O.toPMF H).toReal * (g₁ a skS skR e H - g₂ a skS skR e H)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        c * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
          (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q,
            ∑ H, (O.toPMF H).toReal * hit a skS skR e H) := by
  have hSpos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  let badImg := O.fixed.image fun d => (d.salt, d.ephPK, d.receiverPK)
  have hbad_sum : ∑ a : Salt, ∑ skR : ZMod q, ∑ e : ZMod q,
      (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0) ≤ (P : ℝ) := by
    rcases hgen with rfl | hinj
    · have hempty : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero O.card_le)
      simp [badImg, hempty]
    · have hcomm : ∀ a : Salt, ∑ skR : ZMod q, ∑ e : ZMod q,
          (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0) =
          ∑ e : ZMod q, ∑ skR : ZMod q,
            (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0) := fun _ => Finset.sum_comm
      simp_rw [hcomm]
      exact (sum_triple_mem_image_le O.fixed (fun d => (d.salt, d.ephPK, d.receiverPK)) hinj).trans
        (by exact_mod_cast O.card_le)
  have hpull (F : Salt → ZMod q → ZMod q → ZMod q → ℝ) :
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
          (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q, F a skS skR e =
        ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 3)⁻¹ *
          ∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q, ∑ e : ZMod q, F a skS skR e := by
    simp_rw [← Finset.mul_sum]
    ring
  rw [hpull, hpull, abs_mul, abs_of_nonneg (by positivity)]
  have htri : |∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q, ∑ e : ZMod q,
      ∑ H, (O.toPMF H).toReal * (g₁ a skS skR e H - g₂ a skS skR e H)| ≤
      (∑ a : Salt, ∑ _skS : ZMod q, ∑ skR : ZMod q, ∑ e : ZMod q,
        (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0)) +
      c * ∑ a : Salt, ∑ skS : ZMod q, ∑ skR : ZMod q, ∑ e : ZMod q,
        ∑ H, (O.toPMF H).toReal * hit a skS skR e H := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun skS _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun skR _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun e _ =>
        bfrom_insider_pt_le O g g₁ g₂ hit hc h1 h2 hhit hfree a skS skR e).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans ?_
  rw [mul_add, ← mul_assoc, mul_comm _ c, mul_assoc]
  gcongr
  have hskS : (∑ a : Salt, ∑ _skS : ZMod q, ∑ skR : ZMod q, ∑ e : ZMod q,
      (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0)) =
      (q : ℝ) * ∑ a : Salt, ∑ skR : ZMod q, ∑ e : ZMod q,
        (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0) := by
    simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hskS]
  calc ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 3)⁻¹ *
        ((q : ℝ) * ∑ a : Salt, ∑ skR : ZMod q, ∑ e : ZMod q,
          (if (a, e • g, skR • g) ∈ badImg then (1 : ℝ) else 0))
      ≤ ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 3)⁻¹ * ((q : ℝ) * (P : ℝ)) := by gcongr
    _ = (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) := by
        field_simp [hSpos.ne', hqpos.ne']

private theorem insider_avg_sub [Fintype Salt]
    {q : ℕ} [NeZero q] {α : Type} [Fintype α] (w : α → ℝ)
    (f₁ f₂ : Salt → ZMod q → ZMod q → ZMod q → α → ℝ) :
    ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q, ∑ H, w H * f₁ a skS skR e H) -
      ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q, ∑ H, w H * f₂ a skS skR e H) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q,
          ∑ H, w H * (f₁ a skS skR e H - f₂ a skS skR e H) := by
  simp only [← mul_sub, ← Finset.sum_sub_distrib]

private theorem bfrom_insider_exp_expand [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [NeZero q] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    (body : Salt → ZMod q → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool) :
    (Game.succProbability (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
        let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let e ← ProbOracleComp.sample ($ᵗ ZMod q)
        body a skS skR e)) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q,
          ∑ H, (O.toPMF H).toReal * Pr[(body a skS skR e).run fun x => pure (H x)] := by
  have hqcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by simp [ZMod.card]
  rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hqcard, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun skS _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun skR _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun H _ => by ring

private theorem bfrom_insider_hit_expand [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q] {P : ℕ}
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (q : ℝ)⁻¹ * ∑ skS : ZMod q,
        (q : ℝ)⁻¹ * ∑ skR : ZMod q, (q : ℝ)⁻¹ * ∑ e : ZMod q,
          ∑ H, (O.toPMF H).toReal *
            Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
              ((simulateState (OracleComp.traceHandler
                  (ProbOracleComp.query (spec := fun _ => BitString n))
                  (signcryptEphEmit a (skS • g) (skR • g) (e • g) (skS • (skR • g))))
                (signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT)).run [] >>=
                fun p => pure (decide ((e * skR) • g ∈ p.2))).run fun x => pure (H x)] := by
  change (Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ) = _
  unfold signcryptInsiderHitExperiment
  rw [bfrom_insider_exp_expand O]
  simp only [run_bind, run_sample]

end InsiderHelpers

/-! ### Main Insider-Sender `BF-ROM` and Pure-ROM Theorems -/

section MainInsider

variable {Salt G State Req : Type} {q n P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- When `e |-> e * g` is bijective, insider-sender ideal and uniform-ciphertext experiments induce
identical `BF-ROM` games. -/
public theorem bfrom_signcrypt_insiderIdeal_eq_uniform_of_bijective
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hbij : Function.Bijective (fun x : ZMod q => x • g))
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    bfromGame O (signcryptInsiderIdealExperiment q g) B =
      bfromGame O (signcryptInsiderUniformExperiment q g) B := by
  simp only [bfromGame, evalAgainstOracle, signcryptInsiderIdealExperiment,
    signcryptInsiderUniformExperiment, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun skS => congrArg (PMF.bind _) (funext fun skR => ?_))))
  have hm := Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)
  let k (eph : G) : Game := (PMF.uniformOfFintype (BitString n)).bind fun uB =>
    (PMF.uniformOfFintype (BitString n)).bind fun uT =>
      ProbComp.eval ((signcryptInsiderBlindBody B a skS (skS • g) (skR • g) eph uB uT).run
        fun x => pure (H x))
  simpa only [k, PMF.bind_map, Function.comp_def, Equiv.ofBijective_apply] using
    congrArg (fun ν => ν.bind k) hm

private theorem bfrom_signcrypt_insiderRealSel_le_hit_aux
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : P = 0 ∨ Function.Injective (fun x : ZMod q => x • g))
    (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n) :
    (Game.advantage (bfromGame O (signcryptInsiderRealSelExperiment q g sel) B)
      (bfromGame O (signcryptInsiderIdealExperiment q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) := by
  rw [Game.coe_advantage]
  have hr := bfrom_insider_exp_expand O (fun a skS skR e =>
    signcryptInsiderRealBody g sel B a skS skR e)
  have hi := bfrom_insider_exp_expand O (fun a skS skR e => do
    let uB ← ProbOracleComp.sample ($ᵗ BitString n)
    let uT ← ProbOracleComp.sample ($ᵗ BitString n)
    signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT)
  simp only [run_bind, run_sample] at hi
  change |(Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ) -
      (Game.succProbability (evalAgainstOracle O.toPMF _) : ℝ)| ≤ _
  unfold signcryptInsiderRealSelExperiment signcryptInsiderIdealExperiment
  rw [hr, hi, insider_avg_sub]
  refine (bfrom_insider_avg_split O hgen _ _ _ zero_le_one
    (fun _ _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ _ => ENNReal.toReal_nonneg)
    (fun a skS skR e hf => by
      simpa only [one_mul] using
        abs_unfixed_insiderRealSel_sub_ideal_le O g sel B a skS skR e hf)).trans_eq ?_
  rw [one_mul, ← bfrom_insider_hit_expand O g B]

/-- **BF-ROM Insider-Sender Real-vs-Ideal Bound (general selector, hitting form).** -/
public theorem bfrom_signcrypt_insiderRealSel_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n) :
    (Game.advantage (bfromGame O (signcryptInsiderRealSelExperiment q g sel) B)
      (bfromGame O (signcryptInsiderIdealExperiment q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) :=
  bfrom_signcrypt_insiderRealSel_le_hit_aux O (Or.inr hgen) sel B

/-- **Pure-ROM (`P = 0`) Insider-Sender Real-vs-Ideal `IND$-CPA` Bound** (hitting form). Requires
no generator injectivity since `O.fixed = ∅`. -/
public theorem bfrom_signcrypt_insiderRealIdeal_le_hit_zero
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0)
    (g : G) (B : SigncryptInsiderOnline Salt G State (BitString n) q n) :
    (Game.advantage (bfromGame O (signcryptInsiderRealExperiment q g) B)
      (bfromGame O (signcryptInsiderIdealExperiment q g) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) := by
  unfold signcryptInsiderRealExperiment
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_insiderRealSel_le_hit_aux O (Or.inl rfl) id B

/-- **BF-ROM Insider-Sender Real-vs-Ideal `IND$-CPA` Bound** (hitting form). -/
public theorem bfrom_signcrypt_insiderRealIdeal_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (B : SigncryptInsiderOnline Salt G State (BitString n) q n) :
    (Game.advantage (bfromGame O (signcryptInsiderRealExperiment q g) B)
      (bfromGame O (signcryptInsiderIdealExperiment q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) :=
  bfrom_signcrypt_insiderRealSel_le_hit O hgen id B

/-- **BF-ROM Insider-Sender Real-vs-Ideal `IND$-CPA` Bound** (single-guess CDH form). -/
public theorem bfrom_signcrypt_insiderRealIdeal_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    {B : SigncryptInsiderOnline Salt G State (BitString n) q n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (signcryptInsiderRealExperiment q g) B)
      (bfromGame O (signcryptInsiderIdealExperiment q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        ((2 * T : ℕ) : ℝ) *
          (Game.succProbability (bfromGame O (signcryptInsiderCdhExperiment q g T) B) : ℝ) :=
  (bfrom_signcrypt_insiderRealIdeal_le_hit O hgen B).trans <|
    add_le_add le_rfl (succProbability_signcryptInsiderHit_le_cdh O g hB)

/-- **BF-ROM Insider-Sender `IND$-CPA` Uniform-Ciphertext Bound** (when `e |-> e * g` is
bijective). -/
public theorem bfrom_signcrypt_insiderUniform_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hbij : Function.Bijective (fun x : ZMod q => x • g))
    (B : SigncryptInsiderOnline Salt G State (BitString n) q n) :
    (Game.advantage (bfromGame O (signcryptInsiderRealExperiment q g) B)
      (bfromGame O (signcryptInsiderUniformExperiment q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) := by
  rw [← bfrom_signcrypt_insiderIdeal_eq_uniform_of_bijective O hbij B]
  exact bfrom_signcrypt_insiderRealIdeal_le_hit O hbij.injective B

private theorem bfrom_signcrypt_insiderLR_le_hit_aux
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : P = 0 ∨ Function.Injective (fun x : ZMod q => x • g))
    (B : SigncryptInsiderOnline Salt G State (BitString n × BitString n) q n) :
    (Game.advantage (bfromGame O (signcryptInsiderLRExperiment q g false) B)
      (bfromGame O (signcryptInsiderLRExperiment q g true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        2 * (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) := by
  rw [Game.coe_advantage]
  have hL := bfrom_insider_exp_expand O (fun a skS skR e =>
    signcryptInsiderRealBody g Prod.fst B a skS skR e)
  have hR := bfrom_insider_exp_expand O (fun a skS skR e =>
    signcryptInsiderRealBody g Prod.snd B a skS skR e)
  have hLR0 : bfromGame O (signcryptInsiderLRExperiment q g false) B =
      evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
        let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let e ← ProbOracleComp.sample ($ᵗ ZMod q)
        signcryptInsiderRealBody g Prod.fst B a skS skR e) := rfl
  have hLR1 : bfromGame O (signcryptInsiderLRExperiment q g true) B =
      evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
        let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
        let e ← ProbOracleComp.sample ($ᵗ ZMod q)
        signcryptInsiderRealBody g Prod.snd B a skS skR e) := rfl
  rw [hLR0, hLR1, hL, hR, insider_avg_sub]
  refine (bfrom_insider_avg_split O hgen _ _ _ zero_le_two
    (fun _ _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ _ _ => ENNReal.toReal_nonneg)
    (fun a skS skR e hf => ?_)).trans_eq (by rw [← bfrom_insider_hit_expand O g B])
  have h1 := abs_unfixed_insiderRealSel_sub_ideal_le O g Prod.fst B a skS skR e hf
  have h2 := abs_unfixed_insiderRealSel_sub_ideal_le O g Prod.snd B a skS skR e hf
  have hsplit : ∑ H, (O.toPMF H).toReal *
      (Pr[(signcryptInsiderRealBody g Prod.fst B a skS skR e).run fun x => pure (H x)] -
        Pr[(signcryptInsiderRealBody g Prod.snd B a skS skR e).run fun x => pure (H x)]) =
      (∑ H, (O.toPMF H).toReal *
        (Pr[(signcryptInsiderRealBody g Prod.fst B a skS skR e).run fun x => pure (H x)] -
          Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
            (signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT).run
              fun x => pure (H x)])) -
      (∑ H, (O.toPMF H).toReal *
        (Pr[(signcryptInsiderRealBody g Prod.snd B a skS skR e).run fun x => pure (H x)] -
          Pr[($ᵗ BitString n) >>= fun uB => ($ᵗ BitString n) >>= fun uT =>
            (signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uB uT).run
              fun x => pure (H x)])) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun H _ => by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  simp only [run_bind] at h1 h2 ⊢
  linarith

/-- **BF-ROM Insider-Sender Left-vs-Right `IND-CPA` Bound** (hitting form). Presampled triples
are charged only once before routing through the ideal game. -/
public theorem bfrom_signcrypt_insiderLR_le_hit
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (B : SigncryptInsiderOnline Salt G State (BitString n × BitString n) q n) :
    (Game.advantage (bfromGame O (signcryptInsiderLRExperiment q g false) B)
      (bfromGame O (signcryptInsiderLRExperiment q g true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        2 * (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) :=
  bfrom_signcrypt_insiderLR_le_hit_aux O (Or.inr hgen) B

/-- **Pure-ROM (`P = 0`) Insider-Sender Left-vs-Right `IND-CPA` Bound** (hitting form). Requires
no generator injectivity since `O.fixed = ∅`. -/
public theorem bfrom_signcrypt_insiderLR_le_hit_zero
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0)
    (g : G) (B : SigncryptInsiderOnline Salt G State (BitString n × BitString n) q n) :
    (Game.advantage (bfromGame O (signcryptInsiderLRExperiment q g false) B)
      (bfromGame O (signcryptInsiderLRExperiment q g true) B) : ℝ) ≤
      2 * (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) := by
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_insiderLR_le_hit_aux O (Or.inl rfl) B

/-- **BF-ROM Insider-Sender Left-vs-Right `IND-CPA` Bound** (single-guess CDH form). -/
public theorem bfrom_signcrypt_insiderLR_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P)
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    {B : SigncryptInsiderOnline Salt G State (BitString n × BitString n) q n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (signcryptInsiderLRExperiment q g false) B)
      (bfromGame O (signcryptInsiderLRExperiment q g true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        2 * (((2 * T : ℕ) : ℝ) *
          (Game.succProbability (bfromGame O (signcryptInsiderCdhExperiment q g T) B) : ℝ)) :=
  (bfrom_signcrypt_insiderLR_le_hit O hgen B).trans <|
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (succProbability_signcryptInsiderHit_le_cdh O g hB) zero_le_two)

end MainInsider

end Cslib.Crypto.AIROM
