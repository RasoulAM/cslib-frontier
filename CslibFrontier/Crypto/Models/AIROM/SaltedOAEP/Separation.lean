/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Break, Separation, and Non-Vacuity Witnesses for Salted OAEP

Without a public salt (`Salt = Unit`), an offline preprocessing adversary knowing the random
oracle `Phi` and the keyed bijection family `f` can precompute `saltedOAEPDec f Phi () pk ct`
for every `(pk, ct)` pair and store one bit per pair in `S >= |PK| * 2 ^ (k0 + (mLenPred + 1) + k1)`
bits of advice (for message length `mLen := mLenPred + 1 >= 1`). Online, with zero random-oracle
queries (`T = 0`), `unsaltedOAEPTableAdversary` achieves:

* Exact IND$-CPA (real-vs-uniform ciphertext) advantage `1 - 1 / 2 ^ (k1 + 1)` (`>= 1 / 2` for
  every `k1 : Nat`, and `= 3 / 4` at `k1 = 1`), proved cleanly via the two-round OAEP Feistel
  bijection `saltedOAEPFeistel`.
* Exact left-vs-right IND-CPA advantage `1`.

In contrast, with `Salt = BitString 20`, `PK = Bool`, `k0 = 1`, `mLen = 1` (`mLenPred = 0`),
`k1 = 1`, `S = 16`, and `T = 0`, every `(16, 0)`-`AI-ROM` adversary achieves advantage strictly
below `1 / 4` in both games (`salted_vs_unsalted_oaep_separation`).

This module also includes closed non-vacuity checks at both `T = 0` and `T = 1` (strictly `< 1`,
exercising both `G` and `H` queries and strictly positive OWF inversion probability) as well as a
closed asymptotic `Negligible` instantiation at `T = 1`.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedOAEPTableAdversary`: zero-RO-query preprocessing adversary against
  unsalted (`Salt = Unit`) two-round OAEP.
* `Cslib.Crypto.AIROM.sepOAEPBijection`: keyed non-identity trapdoor bijection on
  `BitString 1 x BitString (1 + 1)` used in the concrete separation witness.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedOAEPTableAdversary`: makes zero online RO queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedOAEPTableAdversary_realUniform_eq`: exact IND$-CPA
  advantage `1 - 1 / 2 ^ (k1 + 1)` (`>= 1 / 2`) on `Salt = Unit`.
* `Cslib.Crypto.AIROM.advantage_unsaltedOAEPTableAdversary_lr_eq`: exact left-vs-right IND-CPA
  advantage `1` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_oaep_separation`: concrete separation (`3 / 4` IND$-CPA
  and `1` LR unsalted vs. `< 1 / 4` in both games for `Salt = BitString 20`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Attack -/

section UnsaltedAttack

variable {PK : Type} {k0 mLenPred k1 S : ℕ}

private noncomputable def unsaltedOAEPEmb [Fintype PK]
    (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    (PK × (BitString k0 × BitString (mLenPred + 1 + k1)) → Bool) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    classical
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      BitString.card, BitString.card, BitString.card, ← pow_add, ← add_assoc]
    exact Nat.pow_le_pow_right two_pos hS))

private def unsaltedOAEPTable
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (Φ : SaltedOAEPDomain Unit PK k0 (mLenPred + 1) k1 → SaltedOAEPOut k0 (mLenPred + 1) k1) :
    PK × (BitString k0 × BitString (mLenPred + 1 + k1)) → Bool :=
  fun (pk, ct) => match saltedOAEPDec f Φ () pk ct with
    | some m => !(m 0)
    | none => false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) two-round OAEP using
`S >= |PK| * 2 ^ (k0 + (mLenPred + 1) + k1)` advice bits for message length `mLenPred + 1`. -/
public noncomputable def unsaltedOAEPTableAdversary {Req : Type} [Fintype PK]
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (req : Req) (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    SaltedOAEPAdversary Unit PK Unit Req k0 (mLenPred + 1) k1 S where
  preprocess Φ := unsaltedOAEPEmb hS (unsaltedOAEPTable f Φ)
  online σ c := match c.stage2 with
    | none => pure (.inl (req, ()))
    | some ((), ct) => pure (.inr (Function.invFun (unsaltedOAEPEmb hS) σ (c.pk, ct)))

/-- `unsaltedOAEPTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedOAEPTableAdversary {Req : Type} [Fintype PK]
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (req : Req) (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    (unsaltedOAEPTableAdversary (k0 := k0) (mLenPred := mLenPred) (k1 := k1) f req hS
      ).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedOAEPTableAdversary]
    cases c.stage2 with
    | none => exact .pure _ 0
    | some _ => exact .pure _ 0

private theorem succProb_unsalted_realSel_eq {Req : Type} [Fintype PK] [DecidableEq PK]
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (sel : Req → BitString (mLenPred + 1)) (req : Req)
    (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    (Game.succProbability (airomGame (saltedOAEPRealSelExperiment pkGen f sel)
      (unsaltedOAEPTableAdversary f req hS)) : ℝ) = if sel req 0 then 0 else 1 := by
  have hgame : airomGame (saltedOAEPRealSelExperiment pkGen f sel)
      (unsaltedOAEPTableAdversary f req hS) = PMF.pure (!(sel req 0)) := by
    simp only [airomGame, saltedOAEPRealSelExperiment, saltedOAEPRealBody, saltedOAEPStage2,
      unsaltedOAEPTableAdversary, run_bind, run_sample, run_pure, run_query, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!(sel req 0)))
      fun Φ _ => (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!(sel req 0)))
        fun a _ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!(sel req 0)))
      fun pk _ => (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!(sel req 0)))
        fun r _ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    rw [Function.leftInverse_invFun (unsaltedOAEPEmb hS).injective]
    have hct : f pk (r + (Φ ((), Sum.inr (pk, saltedOAEPPad (k1 := k1) (sel req) +
        (Φ ((), Sum.inl (pk, r))).gOut))).hOut,
        saltedOAEPPad (k1 := k1) (sel req) + (Φ ((), Sum.inl (pk, r))).gOut) =
        saltedOAEPEnc f Φ () pk r (sel req) := rfl
    rw [hct]
    simp [unsaltedOAEPTable, saltedOAEPDec_enc]
  rw [hgame, Game.coe_succProbability]
  cases sel req 0
  · simp
  · simp

private theorem prob_uniform_pad_valid_bit0 :
    ((PMF.uniformOfFintype (BitString (mLenPred + 1 + k1))).bind fun padded =>
      PMF.pure (if BitString.sndBits padded = fun _ => false then
        !(BitString.fstBits padded 0) else false)) true = ((2 : ℝ≥0∞) ^ (k1 + 1))⁻¹ := by
  have heq : (PMF.uniformOfFintype (BitString (mLenPred + 1 + k1))).bind (fun padded =>
      PMF.pure (if BitString.sndBits padded = fun _ => false then
        !(BitString.fstBits padded 0) else false)) =
      (PMF.uniformOfFintype (BitString (mLenPred + 1))).bind fun m =>
        (PMF.uniformOfFintype (BitString k1)).bind fun z =>
          PMF.pure (if z = fun _ => false then !(m 0) else false) := by
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Fin.appendEquiv (mLenPred + 1) k1),
      PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun m => congrArg (PMF.bind _) (funext fun z => by
      simp [Function.comp_def, Fin.appendEquiv]))
  have hz (m : BitString (mLenPred + 1)) :
      ((PMF.uniformOfFintype (BitString k1)).bind fun z =>
        PMF.pure (if z = fun _ => false then !(m 0) else false)) true =
      PMF.pure (!(m 0)) true * ((2 : ℝ≥0∞) ^ k1)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (fun _ => false)]
    · cases hm : m 0
      · simp [PMF.uniformOfFintype_apply]
      · simp [PMF.uniformOfFintype_apply]
    · intro z _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hbit : ((PMF.uniformOfFintype (BitString (mLenPred + 1))).bind fun m =>
      PMF.pure (!(m 0))) true = 2⁻¹ := by
    have hm := Probability.PMF.uniformOfFintype_pi_map_eval
      (π := fun _ : Fin (mLenPred + 1) => Bool) 0
    rw [show (fun m : BitString (mLenPred + 1) => PMF.pure (!(m 0))) =
        (fun x : Bool => PMF.pure (!x)) ∘ fun m => m 0 from rfl,
      ← PMF.bind_map, hm, PMF.bind_apply, tsum_bool]
    simp [PMF.uniformOfFintype_apply]
  rw [heq, PMF.bind_apply]
  simp_rw [hz, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, ← PMF.bind_apply, hbit, pow_succ',
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]

private theorem succProb_unsalted_uniform_eq {Req : Type} [Fintype PK] [DecidableEq PK]
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (req : Req) (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    (Game.succProbability (saltedOAEPUniformGame pkGen
      (unsaltedOAEPTableAdversary f req hS)) : ℝ) = 1 / (2 : ℝ) ^ (k1 + 1) := by
  have heq : (saltedOAEPUniformGame pkGen (unsaltedOAEPTableAdversary f req hS)) true =
      ((2 : ℝ≥0∞) ^ (k1 + 1))⁻¹ := by
    simp only [saltedOAEPUniformGame, airomGame, saltedOAEPUniformExperiment, saltedOAEPBlindBody,
      saltedOAEPStage2, unsaltedOAEPTableAdversary, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_of_forall _ fun Φ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
        Probability.PMF.bind_apply_of_forall _ fun pk => ?_
    simp only [Function.leftInverse_invFun (unsaltedOAEPEmb hS).injective (unsaltedOAEPTable f Φ)]
    let e := (saltedOAEPFeistel Φ () pk).trans (f pk)
    rw [← Probability.PMF.uniformOfFintype_bind_equiv e]
    have htab (p : BitString k0 × BitString (mLenPred + 1 + k1)) :
        unsaltedOAEPTable f Φ (pk, e p) =
          if BitString.sndBits p.2 = fun _ => false then !(BitString.fstBits p.2 0) else false := by
      simp only [unsaltedOAEPTable, saltedOAEPDec, e, Equiv.trans_apply, Equiv.symm_apply_apply]
      split_ifs
      · rfl
      · rfl
    simp_rw [htab]
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    exact Probability.PMF.bind_apply_of_forall _ fun _ => prob_uniform_pad_valid_bit0
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    one_div]

/-- **Unsalted IND$-CPA Constant-Advantage Break.** On `Salt = Unit`, whenever
`|PK| * 2 ^ (k0 + (mLenPred + 1) + k1) <= S`, `unsaltedOAEPTableAdversary` makes zero online RO
queries and achieves exact real-vs-uniform advantage `1 - 1 / 2 ^ (k1 + 1)` (`>= 1 / 2` for every
`k1 : Nat`). -/
public theorem advantage_unsaltedOAEPTableAdversary_realUniform_eq [Fintype PK] [DecidableEq PK]
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    (Game.advantage
      (saltedOAEPRealGame pkGen f
        (unsaltedOAEPTableAdversary f (fun _ : Fin (mLenPred + 1) => false) hS))
      (saltedOAEPUniformGame pkGen
        (unsaltedOAEPTableAdversary f (fun _ : Fin (mLenPred + 1) => false) hS)) : ℝ) =
      1 - 1 / (2 : ℝ) ^ (k1 + 1) := by
  have hR := succProb_unsalted_realSel_eq (k0 := k0) (mLenPred := mLenPred) (k1 := k1) pkGen f id
    (fun _ : Fin (mLenPred + 1) => false) hS
  have hU := succProb_unsalted_uniform_eq (k0 := k0) (mLenPred := mLenPred) (k1 := k1) pkGen f
    (fun _ : Fin (mLenPred + 1) => false) hS
  have hR' : (Game.succProbability (saltedOAEPRealGame pkGen f
      (unsaltedOAEPTableAdversary f (fun _ : Fin (mLenPred + 1) => false) hS)) : ℝ) = 1 := by
    rw [show saltedOAEPRealGame pkGen f
        (unsaltedOAEPTableAdversary f (fun _ : Fin (mLenPred + 1) => false) hS) =
        airomGame (saltedOAEPRealSelExperiment pkGen f id)
          (unsaltedOAEPTableAdversary f (fun _ : Fin (mLenPred + 1) => false) hS) from
        congrArg (fun e => airomGame e _) (funext fun _ => rfl)]
    simpa only [id_eq, Bool.false_eq_true, ↓reduceIte] using hR
  have hle : 1 / (2 : ℝ) ^ (k1 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  rw [Game.coe_advantage, hR', hU, abs_of_nonneg (by linarith)]

/-- **Unsalted Left-vs-Right IND-CPA Break.** On `Salt = Unit`, whenever
`|PK| * 2 ^ (k0 + (mLenPred + 1) + k1) <= S`, `unsaltedOAEPTableAdversary` makes zero online RO
queries and achieves exact left-vs-right IND-CPA advantage `1`. -/
public theorem advantage_unsaltedOAEPTableAdversary_lr_eq [Fintype PK] [DecidableEq PK]
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLenPred + 1 + k1)) ≃
      (BitString k0 × BitString (mLenPred + 1 + k1)))
    (hS : Fintype.card PK * 2 ^ (k0 + (mLenPred + 1) + k1) ≤ S) :
    (Game.advantage
      (saltedOAEPLRGame pkGen f false
        (unsaltedOAEPTableAdversary f
          (fun _ : Fin (mLenPred + 1) => false, fun _ : Fin (mLenPred + 1) => true) hS))
      (saltedOAEPLRGame pkGen f true
        (unsaltedOAEPTableAdversary f
          (fun _ : Fin (mLenPred + 1) => false, fun _ : Fin (mLenPred + 1) => true) hS)) : ℝ) =
      1 := by
  let req : BitString (mLenPred + 1) × BitString (mLenPred + 1) :=
    (fun _ => false, fun _ => true)
  have hL := succProb_unsalted_realSel_eq (k0 := k0) (mLenPred := mLenPred) (k1 := k1) pkGen f
    (fun p : BitString (mLenPred + 1) × BitString (mLenPred + 1) => if false then p.2 else p.1)
    req hS
  have hR := succProb_unsalted_realSel_eq (k0 := k0) (mLenPred := mLenPred) (k1 := k1) pkGen f
    (fun p : BitString (mLenPred + 1) × BitString (mLenPred + 1) => if true then p.2 else p.1)
    req hS
  have hL' : (Game.succProbability (saltedOAEPLRGame pkGen f false
      (unsaltedOAEPTableAdversary f req hS)) : ℝ) = 1 := by
    rw [show saltedOAEPLRGame pkGen f false (unsaltedOAEPTableAdversary f req hS) =
        airomGame (saltedOAEPRealSelExperiment pkGen f fun p => if false then p.2 else p.1)
          (unsaltedOAEPTableAdversary f req hS) from
        congrArg (fun e => airomGame e _) (funext fun _ => rfl)]
    simpa only [req, Bool.false_eq_true, ↓reduceIte] using hL
  have hR' : (Game.succProbability (saltedOAEPLRGame pkGen f true
      (unsaltedOAEPTableAdversary f req hS)) : ℝ) = 0 := by
    rw [show saltedOAEPLRGame pkGen f true (unsaltedOAEPTableAdversary f req hS) =
        airomGame (saltedOAEPRealSelExperiment pkGen f fun p => if true then p.2 else p.1)
          (unsaltedOAEPTableAdversary f req hS) from
        congrArg (fun e => airomGame e _) (funext fun _ => rfl)]
    simpa only [req, ↓reduceIte] using hR
  rw [Game.coe_advantage, hL', hR']
  norm_num

end UnsaltedAttack

/-! ### Concrete Salted-vs-Unsalted Separation and Closed Non-Vacuity Witnesses -/

/-- Keyed non-identity trapdoor bijection on `BitString 1 x BitString (1 + 1)` flipping all bits
when `pk = true` and acting as the identity when `pk = false`. -/
@[expose] public def sepOAEPBijection (pk : Bool) :
    (BitString 1 × BitString (1 + 1)) ≃ (BitString 1 × BitString (1 + 1)) :=
  if pk then
    { toFun := fun p => (fun i => !(p.1 i), fun j => !(p.2 j))
      invFun := fun p => (fun i => !(p.1 i), fun j => !(p.2 j))
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => Bool.not_not _)
        (funext fun _ => Bool.not_not _)
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => Bool.not_not _)
        (funext fun _ => Bool.not_not _) }
  else Equiv.refl _

private theorem sep_oaep_arith {adv : ℝ}
    (h : adv ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (2 : ℝ) ^ 1) +
      2 * ((4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (2 : ℝ) ^ (1 + 1)) +
        ((2 * 0 : ℕ) : ℝ) / (2 : ℝ) ^ 1 + 0) +
      2 * Real.log 2 * ((16 : ℝ) + 4) * ((2 * 0 + 2 : ℕ) : ℝ) / (4096 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, h2pow] at h
  linarith

/-- **Salted vs. Unsalted Two-Round OAEP Separation Witness.** On `PK = Bool`, keyed non-identity
bijection `sepOAEPBijection`, `k0 = 1`, `mLen = 1` (`mLenPred = 0`), `k1 = 1`, `S = 16`, and
`T = 0`: the unsalted (`Salt = Unit`) scheme breaks with exact advantage `3 / 4` (`>= 1 / 2`) in
IND$-CPA and `1` in left-vs-right IND-CPA, whereas every `(16, 0)`-`AI-ROM` adversary against
`Salt = BitString 20` achieves advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_oaep_separation :
    let f : Bool → (BitString 1 × BitString (1 + 1)) ≃ (BitString 1 × BitString (1 + 1)) :=
      sepOAEPBijection
    (∃ (hS : Fintype.card Bool * 2 ^ (1 + (0 + 1) + 1) ≤ 16),
      (unsaltedOAEPTableAdversary (k0 := 1) (mLenPred := 0) (k1 := 1) f
        (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (unsaltedOAEPTableAdversary (k0 := 1) (mLenPred := 0) (k1 := 1) f
        (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedOAEPRealGame ($ᵗ Bool) f
          (unsaltedOAEPTableAdversary (k0 := 1) (mLenPred := 0) (k1 := 1) f
            (fun _ : Fin 1 => false) hS))
        (saltedOAEPUniformGame ($ᵗ Bool)
          (unsaltedOAEPTableAdversary (k0 := 1) (mLenPred := 0) (k1 := 1) f
            (fun _ : Fin 1 => false) hS)) : ℝ) = 3 / 4 ∧
      (Game.advantage
        (saltedOAEPLRGame ($ᵗ Bool) f false
          (unsaltedOAEPTableAdversary (k0 := 1) (mLenPred := 0) (k1 := 1) f
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS))
        (saltedOAEPLRGame ($ᵗ Bool) f true
          (unsaltedOAEPTableAdversary (k0 := 1) (mLenPred := 0) (k1 := 1) f
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedOAEPAdversary (BitString 20) Bool State (BitString 1) 1 1 1 16),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedOAEPRealGame ($ᵗ Bool) f A)
        (saltedOAEPUniformGame ($ᵗ Bool) A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedOAEPAdversary (BitString 20) Bool State (BitString 1 × BitString 1) 1 1 1 16),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedOAEPLRGame ($ᵗ Bool) f false A)
        (saltedOAEPLRGame ($ᵗ Bool) f true A) : ℝ) < 1 / 4) := by
  intro f
  have hS : Fintype.card Bool * 2 ^ (1 + (0 + 1) + 1) ≤ 16 := by norm_num
  have hU := advantage_unsaltedOAEPTableAdversary_realUniform_eq (k0 := 1) (mLenPred := 0)
    (k1 := 1) ($ᵗ Bool) f hS
  have hL := advantage_unsaltedOAEPTableAdversary_lr_eq (k0 := 1) (mLenPred := 0) (k1 := 1)
    ($ᵗ Bool) f hS
  refine ⟨⟨hS, isQueryBounded_unsaltedOAEPTableAdversary f _ hS,
      isQueryBounded_unsaltedOAEPTableAdversary f _ hS, by linarith [hU], hL⟩,
    fun A hA => sep_oaep_arith <| by
      have h := airom_saltedOAEPRealUniform_le_of_owf_le (P := 4096) (ε := 0)
        ($ᵗ Bool) f A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries O ($ᵗ Bool)
            (fun pk => f pk) (hA.online_bounded σ)]
          simp
      have hnn : 0 ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (2 : ℝ) ^ (1 + 1)) := by
        positivity
      linarith,
    fun A hA => sep_oaep_arith <| by
      simpa only [Nat.cast_ofNat] using airom_saltedOAEPLR_le_of_owf_le (P := 4096) (ε := 0)
        ($ᵗ Bool) f A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries O ($ᵗ Bool)
            (fun pk => f pk) (hA.online_bounded σ)]
          simp⟩

/-- Non-vacuity check: decryption correctness on `sepOAEPBijection` with `k0 = 1, mLen = 1, k1 = 1`.
-/
private example (Φ : SaltedOAEPDomain (BitString 4) Bool 1 1 1 → SaltedOAEPOut 1 1 1)
    (a : BitString 4) (pk : Bool) (r : BitString 1) (m : BitString 1) :
    saltedOAEPDec sepOAEPBijection Φ a pk (saltedOAEPEnc sepOAEPBijection Φ a pk r m) = some m :=
  saltedOAEPDec_enc sepOAEPBijection Φ a pk r m

/-- Non-vacuity check: boundary `T = 0`, `S = 0`, `Salt = Unit` (`<= 0 < 1`) via pure-ROM corollary.
-/
private example :
    let A : SaltedOAEPAdversary Unit Bool Unit (BitString 1) 1 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.inr false) }
    (Game.advantage (saltedOAEPRealGame ($ᵗ Bool) sepOAEPBijection A)
      (saltedOAEPUniformGame ($ᵗ Bool) A) : ℝ) ≤ 0 := by
  intro A
  have hA : A.IsQueryBounded 0 := AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0
  have h := airom_saltedOAEPRealUniform_zero_advice_le ($ᵗ Bool) sepOAEPBijection A hA
  let d₀ : SaltedOAEPOut 1 1 1 := ⟨fun _ => false, fun _ => false⟩
  let O₀ : BitFixingOracle (SaltedOAEPDomain Unit Bool 1 1 1) (SaltedOAEPOut 1 1 1) 0 :=
    ⟨∅, le_rfl, fun _ => d₀⟩
  have h0 := succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries O₀ ($ᵗ Bool)
    (fun pk => sepOAEPBijection pk) (hA.online_bounded fun _ => false)
  rw [saltedOAEPOwfInvertGame_empty] at h0
  rw [h0, NNReal.coe_zero] at h
  simpa using h

private theorem succProb_saltedOAEPOwfInvert_oneEach_eq
    {Salt PK Req : Type} {k0 mLen k1 P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (req₀ : Req) (r₀ : BitString k0) (s₀ : BitString (mLen + k1)) :
    let B : SaltedOAEPOnline Salt PK Unit Req k0 mLen k1 := fun c =>
      match c.stage2 with
      | none => ProbOracleComp.query (c.salt, Sum.inl (c.pk, r₀)) >>=
          fun _ => pure (.inl (req₀, ()))
      | some _ => ProbOracleComp.query (c.salt, Sum.inr (c.pk, s₀)) >>=
          fun _ => pure (.inr false)
    (Game.succProbability (saltedOAEPOwfInvertGame O pkGen (fun pk => f pk) B) : ℝ) =
      1 / ((2 : ℝ) ^ k0 * (2 : ℝ) ^ (mLen + k1)) := by
  intro B
  have hlog_run (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) a pk y :
      ((simulateState logHandler (saltedOAEPBlindBody B a pk y)).run []).run
          (fun x => pure (Φ x)) = (saltedOAEPBlindBody B a pk y).runLog fun x => pure (Φ x) :=
    (run_simulateState ..).trans rfl
  have hrun (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) (pk : PK)
      (a : Salt) (x : BitString k0 × BitString (mLen + k1)) :
      ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk x)).runLog fun q => pure (Φ q)) =
        PMF.pure (false, [((a, Sum.inl (pk, r₀)), Φ (a, Sum.inl (pk, r₀))),
          ((a, Sum.inr (pk, s₀)), Φ (a, Sum.inr (pk, s₀)))]) := by
    simp only [saltedOAEPBlindBody, saltedOAEPStage2, B, runLog, runState_bind, runState_query,
      runState_pure, StateT.run, map_pure]
    rfl
  have hex (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) (pk : PK)
      (a : Salt) (x : BitString k0 × BitString (mLen + k1)) :
      extractOAEPPreimage (f pk) a pk (f pk x)
          [((a, Sum.inl (pk, r₀)), Φ (a, Sum.inl (pk, r₀))),
           ((a, Sum.inr (pk, s₀)), Φ (a, Sum.inr (pk, s₀)))] =
        if f pk (r₀ + saltedOAEPH Φ a pk s₀, s₀) = f pk x then
          some (r₀ + saltedOAEPH Φ a pk s₀, s₀)
        else none := by
    by_cases h : (r₀ + (Φ (a, Sum.inr (pk, s₀))).hOut, s₀) = x
    · simp [extractOAEPPreimage, saltedOAEPH, List.findSome?_cons, h]
    · simp [extractOAEPPreimage, saltedOAEPH, List.findSome?_cons, h]
  have heq : (saltedOAEPOwfInvertGame O pkGen (fun pk => f pk) B) true =
      ((Fintype.card (BitString k0 × BitString (mLen + k1)) : ℝ≥0∞))⁻¹ := by
    simp only [saltedOAEPOwfInvertGame, bfromGame, evalAgainstOracle, saltedOAEPOwfInvertExperiment,
      saltedOAEPInverter, run_bind, run_sample, run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hlog_run, hrun, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_of_forall O.toPMF fun Φ =>
      Probability.PMF.bind_apply_of_forall _ fun pk => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_of_forall _ fun a => ?_
    let target : BitString k0 × BitString (mLen + k1) := (r₀ + saltedOAEPH Φ a pk s₀, s₀)
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single target]
    · simp [hex, target, run_pure, ProbComp.eval_pure, PMF.uniformOfFintype_apply]
    · intro x _ hne
      have hne' : f pk target ≠ f pk x := fun h => hne ((f pk).injective h).symm
      simp [hex, target, hne', run_pure, ProbComp.eval_pure]
    · exact fun h => absurd (Finset.mem_univ target) h
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod,
    BitString.card, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    one_div]

/-- Non-vacuity check: concrete `T = 1` per-stage `BF-ROM` bound strictly `< 1 / 16` exercising
both a `G`-query and an `H`-query with strictly positive OWF inversion probability `1 / 4096`. -/
private example :
    let O : BitFixingOracle (SaltedOAEPDomain (BitString 8) Bool 6 4 2) (SaltedOAEPOut 6 4 2) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ => ⟨fun _ => false, fun _ => false⟩ }
    let B : SaltedOAEPOnline (BitString 8) Bool Unit (BitString 4) 6 4 2 := fun c =>
      match c.stage2 with
      | none => ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>=
          fun _ => pure (.inl (fun _ => false, ()))
      | some _ => ProbOracleComp.query (c.salt, Sum.inr (c.pk, fun _ => false)) >>=
          fun _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedOAEPRealExperiment ($ᵗ Bool) fun _ => Equiv.refl _) B)
      (bfromGame O (saltedOAEPUniformExperiment ($ᵗ Bool)) B) : ℝ) < 1 / 16 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    dsimp only [B]
    cases c.stage2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := bfrom_saltedOAEPRealUniform_le O ($ᵗ Bool) (fun _ => Equiv.refl _) hB
  have hinv : (Game.succProbability
      (saltedOAEPOwfInvertGame O ($ᵗ Bool) (fun _ => Equiv.refl _) B) : ℝ) =
      1 / ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (4 + 2)) :=
    succProb_saltedOAEPOwfInvert_oneEach_eq O ($ᵗ Bool) (fun _ => Equiv.refl _)
      ((fun _ => false) : BitString 4) ((fun _ => false) : BitString 6)
      ((fun _ => false) : BitString (4 + 2))
  have h8 : (Fintype.card (BitString 8) : ℝ) = 256 := by norm_num [BitString.card]
  rw [hinv, h8] at h
  linarith

/-- Non-vacuity check: concrete `T = 1` per-stage `AI-ROM` bound strictly `< 1 / 4` exercising
`airom_saltedOAEPRealUniform_le_of_owf_le` with `S = 4`, `P = 4096`, `slack = 4`, and strictly
positive OWF inversion probability `1 / 4096`. -/
private example :
    let A : SaltedOAEPAdversary (BitString 16) Bool Unit (BitString 4) 6 4 2 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => match c.stage2 with
          | none => ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>=
              fun _ => pure (.inl (fun _ => false, ()))
          | some _ => ProbOracleComp.query (c.salt, Sum.inr (c.pk, fun _ => false)) >>=
              fun _ => pure (.inr false) }
    (Game.advantage (saltedOAEPRealGame ($ᵗ Bool) (fun _ => Equiv.refl _) A)
      (saltedOAEPUniformGame ($ᵗ Bool) A) : ℝ) < 1 / 4 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [A]
    cases c.stage2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := airom_saltedOAEPRealUniform_le_of_owf_le (P := 4096) (ε := 1 / 4096)
    ($ᵗ Bool) (fun _ => Equiv.refl _) A hA (by norm_num) (slack := 4) (by norm_num) fun O _ => by
      have hinv := succProb_saltedOAEPOwfInvert_oneEach_eq O ($ᵗ Bool)
        (fun _ => Equiv.refl _) ((fun _ => false) : BitString 4) ((fun _ => false) : BitString 6)
        ((fun _ => false) : BitString (4 + 2))
      exact (le_of_eq hinv).trans (by norm_num)
  have h16 : (Fintype.card (BitString 16) : ℝ) = 65536 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [h16, h2pow] at h
  linarith

/-- Non-vacuity check: closed asymptotic `Negligible` instantiation at `T = 1` with `S n = n`,
`Salt n = BitString n`, `k0 n = mLen n = k1 n = n`, and strictly positive OWF inversion bound
`eps d n = 1 / (2 ^ n * 2 ^ (n + n))`. -/
private example :
    let A : ∀ n, SaltedOAEPAdversary (BitString n) Unit Unit (BitString n) n n n n := fun _ =>
      { preprocess := fun _ _ => false
        online := fun _ c => match c.stage2 with
          | none => ProbOracleComp.query (c.salt, Sum.inl (c.pk, fun _ => false)) >>=
              fun _ => pure (.inl (fun _ => false, ()))
          | some _ => ProbOracleComp.query (c.salt, Sum.inr (c.pk, fun _ => false)) >>=
              fun _ => pure (.inr false) }
    Negligible fun n =>
      Game.advantage (saltedOAEPRealGame (pure ()) (fun _ => Equiv.refl _) (A n))
        (saltedOAEPUniformGame (pure ()) (A n)) := by
  intro A
  have hA (n : ℕ) : (A n).IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A]
      cases c.stage2
      · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
      · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hSG : Negligible fun n =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ n) ≤
        (n : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
      simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Nat.cast_nonneg _)
    negligible using hle
  have hSH : Negligible fun n =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ (n + n)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ (n + n)) ≤
        (n : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
      simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Nat.cast_nonneg _)
    negligible using hle
  have hInvNeg : Negligible fun n => ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ (n + n))⁻¹ := by
    have hle : ∀ n : ℕ, ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ (n + n))⁻¹ ≤ ((2 : ℝ≥0) ^ n)⁻¹ := fun n =>
      inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    negligible using hle
  refine negligible_airom_saltedOAEPRealUniform_of_owf_le (fun _ => pure ())
    (fun _ _ => Equiv.refl _) (PolynomiallyBounded.const 1) hSG hSH (by negligible)
    (ε := fun _ n => ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ (n + n))⁻¹) (fun _ => hInvNeg)
    A (.of_forall hA) fun _ => .of_forall fun n O _ => ?_
  have hinv := succProb_saltedOAEPOwfInvert_oneEach_eq O (pure ()) (fun _ => Equiv.refl _)
    ((fun _ => false) : BitString n) ((fun _ => false) : BitString n)
    ((fun _ => false) : BitString (n + n))
  apply NNReal.coe_le_coe.mp
  exact (le_of_eq hinv).trans (by simp [one_div])

end Cslib.Crypto.AIROM
