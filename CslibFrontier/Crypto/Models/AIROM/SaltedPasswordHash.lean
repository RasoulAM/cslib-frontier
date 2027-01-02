/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Password Hashing and Multi-User Dictionary Resistance in `BF-ROM` and `AI-ROM`

Per-user salted password hashing `H(a_j, pw_j)` over a finite user set `U`, with independent
uniform public salts `a_j <- K` and independent passwords `pw_j <- D` drawn from any distribution
`D : ProbComp PW` with pointwise mass at most `pMax` (min-entropy at least `-log2 pMax`).

Both single-user and multi-user ("crack any user given `j |-> (a_j, H(a_j, pw_j))`") games are
formalized under two winning conditions: exact password recovery (`pw* = pw_{j*}`) and
hash-preimage cracking (`H(a_{j*}, pw*) = H(a_{j*}, pw_{j*})`).

In the `(P, T)`-`BF-ROM`, once all user salts miss the `P` fixed points (probability at most
`|U| * P / |K|`) and are pairwise distinct (probability at most `|U| * (|U| - 1) / (2 * |K|)`),
every online query targets at most one user, giving `(T + 1) * pMax` for exact recovery and
`(T + 1) * pMax + (T + 1) / |Out|` for hash-preimage cracking. Presampling lifts these bounds to
the `(S, T)`-`AI-ROM` and yields asymptotic `Negligible` security allowing super-polynomial advice
absorbed by `|K|`.

Finally, `unsaltedRainbowTableAdversary` stores an inverse table `Out -> PW` in `S` advice bits
against the unsalted scheme (`K = Unit`) and cracks any user in `T = 0` online queries with
probability `1` (preimage) and at least `(|Out| / |PW|) * (1 - (1 - 1 / |Out|)^|PW|)` (uniform
exact recovery), proving `salted_vs_unsalted_pwdhash_separation`.

## Main definitions

* `Cslib.Crypto.AIROM.buildPwdFile`.
* `Cslib.Crypto.AIROM.saltedMultiUserPwdExp`, `Cslib.Crypto.AIROM.saltedMultiUserPwdGame`,
  `Cslib.Crypto.AIROM.saltedMultiUserPwdPreimgExp`,
  `Cslib.Crypto.AIROM.saltedMultiUserPwdPreimgGame`.
* `Cslib.Crypto.AIROM.saltedPwdInvExp`, `Cslib.Crypto.AIROM.saltedPwdInvGame`,
  `Cslib.Crypto.AIROM.saltedPwdInvPreimgExp`, `Cslib.Crypto.AIROM.saltedPwdInvPreimgGame`.
* `Cslib.Crypto.AIROM.unsaltedRainbowTableAdversary`.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedMultiUserPwdExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedMultiUserPwdPreimgExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPwdInvExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPwdInvPreimgExp`.
* `Cslib.Crypto.AIROM.bfrom_saltedMultiUserPwd_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedMultiUserPwdPreimg_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedPwdInv_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedPwdInvPreimg_le`.
* `Cslib.Crypto.AIROM.airom_saltedMultiUserPwd_le`,
  `Cslib.Crypto.AIROM.airom_saltedMultiUserPwd_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedMultiUserPwdPreimg_le`,
  `Cslib.Crypto.AIROM.airom_saltedMultiUserPwdPreimg_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedPwdInv_le`,
  `Cslib.Crypto.AIROM.airom_saltedPwdInv_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedPwdInvPreimg_le`,
  `Cslib.Crypto.AIROM.airom_saltedPwdInvPreimg_le_two`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedMultiUserPwd`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedMultiUserPwdPreimg`.
* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedRainbowTableAdversary`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedRainbowTable_preimg_eq_one`,
  `Cslib.Crypto.AIROM.succProbability_unsaltedRainbowTable_exact_uniform_ge`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_pwdhash_separation`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {U K PW Out : Type}

private theorem uniformOfFintype_inst_eq {α : Type} (f1 f2 : Fintype α) (n1 n2 : Nonempty α) :
    @PMF.uniformOfFintype α f1 n1 = @PMF.uniformOfFintype α f2 n2 := by
  cases Subsingleton.elim f1 f2
  cases Subsingleton.elim n1 n2
  rfl

private theorem bind_unit_eq (D : ProbComp PW) [Fintype K] [Nonempty K] [Finite PW]
    (F : K → PW → PMF Bool) :
    ((PMF.uniformOfFintype (Unit → K)).bind fun a =>
      (ProbComp.eval (ProbComp.sampleEach fun _ : Unit => D)).bind fun pw => F (a ()) (pw ())) =
    (PMF.uniformOfFintype K).bind fun a => (ProbComp.eval D).bind fun pw => F a pw := by
  have hK : (PMF.uniformOfFintype (Unit → K)).map (fun f => f ()) = PMF.uniformOfFintype K :=
    PMF.uniformOfFintype_pi_map_eval (π := fun _ : Unit => K) ()
  have hP : (ProbComp.eval (ProbComp.sampleEach fun _ : Unit => D)).map (fun f => f ()) =
      ProbComp.eval D := by
    rw [ProbComp.eval_sampleEach, Probability.PMF.pi_map_eval]
  conv_rhs => rw [← hK, PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  dsimp only [Function.comp_def]
  conv_rhs => rw [← hP, PMF.bind_map]
  rfl

private theorem bfrom_saltedPwdInv_eq_multiUser [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PW] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    (B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW) :
    bfromGame O (saltedPwdInvExp D) B =
      bfromGame O (saltedMultiUserPwdExp D) (fun file => ((), ·) <$> B (file ())) := by
  unfold bfromGame evalAgainstOracle saltedPwdInvExp saltedMultiUserPwdExp
  refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
  simp only [run_bind, run_sample, run_map, run_query, run_buildPwdFile, pure_bind, run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map, ProbComp.eval_pure]
  have heq := (bind_unit_eq D fun a pw =>
    (ProbComp.eval ((B (a, H (a, pw))).run fun x => pure (H x))).bind
      fun pw' => PMF.pure (@decide (pw' = pw) (Classical.propDecidable _))).symm
  simp only [PMF.bind_map, Function.comp_def] at heq ⊢
  exact heq.trans (congrArg (fun μ : PMF (Unit → K) => μ.bind _)
    (uniformOfFintype_inst_eq _ _ _ _))

private theorem bfrom_saltedPwdInvPreimg_eq_multiUser [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PW] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    (B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW) :
    bfromGame O (saltedPwdInvPreimgExp D) B =
      bfromGame O (saltedMultiUserPwdPreimgExp D) (fun file => ((), ·) <$> B (file ())) := by
  unfold bfromGame evalAgainstOracle saltedPwdInvPreimgExp saltedMultiUserPwdPreimgExp
  refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
  simp only [run_bind, run_sample, run_map, run_query, run_buildPwdFile, pure_bind, run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map, ProbComp.eval_pure]
  have heq := (bind_unit_eq D fun a pw =>
    (ProbComp.eval ((B (a, H (a, pw))).run fun x => pure (H x))).bind
      fun pw' => PMF.pure (@decide (H (a, pw') = H (a, pw)) (Classical.propDecidable _))).symm
  simp only [PMF.bind_map, Function.comp_def] at heq ⊢
  exact heq.trans (congrArg (fun μ : PMF (Unit → K) => μ.bind _)
    (uniformOfFintype_inst_eq _ _ _ _))

private theorem col_nonneg (u k : ℕ) : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) / (2 * (k : ℝ)) := by
  have h : (u : ℝ) * ((u : ℝ) - 1) / (2 * (k : ℝ)) = ((u.choose 2 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_choose_two (K := ℝ)]
    ring
  rw [h]
  positivity

private theorem pMax_nonneg {PW : Type} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax) : 0 ≤ pMax := by
  obtain ⟨x, _⟩ := PMF.support_nonempty (ProbComp.eval D)
  exact le_trans ENNReal.toReal_nonneg (hpMax x)

end Helpers

/-! ### Main `BF-ROM` Bounds -/

/-- **BF-ROM Multi-User Salted Password Recovery Bound (Exact Password).** Against any
`P`-bit-fixing oracle `O` on `K x PW -> Out`, every `T`-query adversary recovers some user's exact
password with probability at most `|U| * P / |K| + |U| * (|U| - 1) / (2 * |K|) + (T + 1) * pMax`.
-/
public theorem bfrom_saltedMultiUserPwd_le {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PW] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P T : ℕ} (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (hB : ∀ file, (B file).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMultiUserPwdExp D) B) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) +
        ((T + 1 : ℕ) : ℝ) * pMax := by
  have hp0 := pMax_nonneg D hpMax
  let cont (a : U → K) (pw : U → PW) : ProbOracleComp (fun _ : K × PW => Out) Bool :=
    buildPwdFile a pw >>= fun file => B file >>= fun res =>
      pure (@decide (res.2 = pw res.1) (Classical.propDecidable _))
  have h := @bfrom_multiUser_avg_split U K PW Out _ (Classical.decEq U) _ _ _ _ _ _ _ _ O D cont
    (((T + 1 : ℕ) : ℝ) * pMax) (by positivity) fun a hinj hfree => by
      convert @bfrom_multiUser_exact_good_salt U K PW Out _ (Classical.decEq U) _ _ _ _ _ _ _ _
        O D _ hpMax B hB a hinj hfree
  have hEq : bfromGame O (saltedMultiUserPwdExp D) B =
      evalAgainstOracle O.toPMF
        (ProbOracleComp.sample
          (@ProbComp.uniform (U → K) (@Pi.instFintype _ _ (Classical.decEq U) _ _) _) >>=
          fun a => ProbOracleComp.sample (ProbComp.sampleEach fun _ : U => D) >>= cont a) := by
    unfold bfromGame saltedMultiUserPwdExp
    exact congrArg (evalAgainstOracle O.toPMF) rfl
  exact (congrArg (fun g : Game => (Game.succProbability g : ℝ)) hEq).trans_le h

/-- **BF-ROM Multi-User Salted Password Cracking Bound (Hash Preimage).** Adds `(T + 1) / |Out|`
to the exact password recovery bound. -/
public theorem bfrom_saltedMultiUserPwdPreimg_le {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PW] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P T : ℕ} (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (hB : ∀ file, (B file).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMultiUserPwdPreimgExp D) B) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) +
        ((T + 1 : ℕ) : ℝ) * pMax + ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  have hp0 := pMax_nonneg D hpMax
  let cont (a : U → K) (pw : U → PW) : ProbOracleComp (fun _ : K × PW => Out) Bool :=
    buildPwdFile a pw >>= fun file => B file >>= fun res =>
      ProbOracleComp.query (a res.1, res.2) >>= fun y' =>
        pure (@decide (y' = (file res.1).2) (Classical.propDecidable _))
  have h := @bfrom_multiUser_avg_split U K PW Out _ (Classical.decEq U) _ _ _ _ _ _ _ _ O D cont
    (((T + 1 : ℕ) : ℝ) * pMax + ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ))
    (by positivity) fun a hinj hfree => by
      convert @bfrom_multiUser_preimg_good_salt U K PW Out _ (Classical.decEq U) _ _ _ _ _
        _ _ _ O D _ hpMax B hB a hinj hfree
  have hEq : bfromGame O (saltedMultiUserPwdPreimgExp D) B =
      evalAgainstOracle O.toPMF
        (ProbOracleComp.sample
          (@ProbComp.uniform (U → K) (@Pi.instFintype _ _ (Classical.decEq U) _ _) _) >>=
          fun a => ProbOracleComp.sample (ProbComp.sampleEach fun _ : U => D) >>= cont a) := by
    unfold bfromGame saltedMultiUserPwdPreimgExp
    exact congrArg (evalAgainstOracle O.toPMF) rfl
  refine ((congrArg (fun g : Game => (Game.succProbability g : ℝ)) hEq).trans_le h).trans_eq ?_
  ring

/-- **BF-ROM Single-User Salted Password Recovery Bound (Exact Password).** -/
public theorem bfrom_saltedPwdInv_le {K PW Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PW] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P T : ℕ} (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPwdInvExp D) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) * pMax := by
  rw [bfrom_saltedPwdInv_eq_multiUser O D B]
  simpa using bfrom_saltedMultiUserPwd_le (U := Unit) O D hpMax
    (fun file => ((), ·) <$> B (file ()))
    (fun file => by
      rw [map_eq_pure_bind]
      exact ((hB (file ())).bind (m := 0) fun pw' => .pure ((), pw') 0).mono (by omega))

/-- **BF-ROM Single-User Salted Password Cracking Bound (Hash Preimage).** -/
public theorem bfrom_saltedPwdInvPreimg_le {K PW Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype PW] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P T : ℕ} (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPwdInvPreimgExp D) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) * pMax +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  rw [bfrom_saltedPwdInvPreimg_eq_multiUser O D B]
  simpa using bfrom_saltedMultiUserPwdPreimg_le (U := Unit) O D hpMax
    (fun file => ((), ·) <$> B (file ()))
    (fun file => by
      rw [map_eq_pure_bind]
      exact ((hB (file ())).bind (m := 0) fun pw' => .pure ((), pw') 0).mono (by omega))

/-! ### Main `AI-ROM` Bounds -/

private theorem airom_search_any_slack {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hε : 0 ≤ ε)
    (hbf : ∀ (O : BitFixingOracle D R P) (σ : BitString S),
      Pr[bfromGame O exp (A.online σ)] ≤ ε) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * ε +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · exact airom_to_bfrom_search_of_le exp hexp A hA hP hslack hbf
  · have h1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one (airomGame exp A))
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) * ε :=
      mul_nonneg (Real.exp_pos _).le hε
    linarith

private theorem airom_search_two_any_slack {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S T T_exp P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (hexp : ∀ B : γ → ProbOracleComp (fun _ : D => R) α,
      (∀ c, (B c).IsQueryBounded T) → (exp B).IsQueryBounded T_exp)
    (A : AIROMAdversary D R S γ α) (hA : A.IsQueryBounded T) {slack ε : ℝ} (hε : 0 ≤ ε)
    (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ))
    (hbf : ∀ (O : BitFixingOracle D R P) (B : γ → ProbOracleComp (fun _ : D => R) α),
      (∀ c, (B c).IsQueryBounded T) → Pr[bfromGame O exp B] ≤ ε) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤ 2 * ε + (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hle : bfromMaxSucc D R P T exp ≤ Real.toNNReal ε :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [Real.coe_toNNReal _ hε, Game.coe_succProbability] using hbf O B hB
    exact (airom_to_bfrom_search_two exp hexp A hA hslack hregime).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (by simpa [Real.coe_toNNReal _ hε] using NNReal.coe_le_coe.mpr hle) zero_le_two) le_rfl)
  · have h1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one (airomGame exp A))
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith

/-- **AI-ROM Multi-User Salted Password Recovery Bound (Exact Password).** Valid for all `P >= 1`
and all real `slack`. -/
public theorem airom_saltedMultiUserPwd_le {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (U → K × Out) (U × PW))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedMultiUserPwdGame D A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((Fintype.card U + T : ℕ) : ℝ) / (P : ℝ)) *
          (((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) +
            ((T + 1 : ℕ) : ℝ) * pMax) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  have hcol0 := col_nonneg (Fintype.card U) (Fintype.card K)
  exact airom_search_any_slack (saltedMultiUserPwdExp D)
    (fun _ hB => isQueryBounded_saltedMultiUserPwdExp D hB) A hA hP (by positivity) fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMultiUserPwd_le O D hpMax (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Multi-User Salted Password Recovery Bound in `(S + slack) * (|U| + T) <= P`.** -/
public theorem airom_saltedMultiUserPwd_le_two {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (U → K × Out) (U × PW))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((Fintype.card U + T : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMultiUserPwdGame D A) : ℝ) ≤
      2 * (((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) +
            ((T + 1 : ℕ) : ℝ) * pMax) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  have hcol0 := col_nonneg (Fintype.card U) (Fintype.card K)
  exact airom_search_two_any_slack (saltedMultiUserPwdExp D)
    (fun _ hB => isQueryBounded_saltedMultiUserPwdExp D hB) A hA (by positivity) hregime
    fun O B hB => by
      simpa only [Game.coe_succProbability] using bfrom_saltedMultiUserPwd_le O D hpMax B hB

/-- **AI-ROM Multi-User Salted Password Cracking Bound (Hash Preimage).** -/
public theorem airom_saltedMultiUserPwdPreimg_le {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (U → K × Out) (U × PW))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedMultiUserPwdPreimgGame D A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((Fintype.card U + T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          (((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) +
            ((T + 1 : ℕ) : ℝ) * pMax + ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  have hcol0 := col_nonneg (Fintype.card U) (Fintype.card K)
  exact airom_search_any_slack (saltedMultiUserPwdPreimgExp D)
    (fun _ hB => isQueryBounded_saltedMultiUserPwdPreimgExp D hB) A hA hP (by positivity)
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMultiUserPwdPreimg_le O D hpMax (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Multi-User Hash-Preimage Bound in `(S + slack) * (|U| + T + 1) <= P`.** -/
public theorem airom_saltedMultiUserPwdPreimg_le_two {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (U → K × Out) (U × PW))
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((Fintype.card U + T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMultiUserPwdPreimgGame D A) : ℝ) ≤
      2 * (((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) +
            ((T + 1 : ℕ) : ℝ) * pMax + ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  have hcol0 := col_nonneg (Fintype.card U) (Fintype.card K)
  exact airom_search_two_any_slack (saltedMultiUserPwdPreimgExp D)
    (fun _ hB => isQueryBounded_saltedMultiUserPwdPreimgExp D hB) A hA (by positivity) hregime
    fun O B hB => by
      simpa only [Game.coe_succProbability] using bfrom_saltedMultiUserPwdPreimg_le O D hpMax B hB

/-- **AI-ROM Single-User Salted Password Recovery Bound (Exact Password).** -/
public theorem airom_saltedPwdInv_le {K PW Out : Type}
    [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (K × Out) PW)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedPwdInvGame D A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) * pMax) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  exact airom_search_any_slack (saltedPwdInvExp D)
    (fun _ hB => isQueryBounded_saltedPwdInvExp D hB) A hA hP (by positivity) fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedPwdInv_le O D hpMax (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Single-User Salted Password Recovery Bound in `(S + slack) * (T + 1) <= P`.** -/
public theorem airom_saltedPwdInv_le_two {K PW Out : Type}
    [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (K × Out) PW)
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPwdInvGame D A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) * pMax) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  exact airom_search_two_any_slack (saltedPwdInvExp D)
    (fun _ hB => isQueryBounded_saltedPwdInvExp D hB) A hA (by positivity) hregime fun O B hB => by
      simpa only [Game.coe_succProbability] using bfrom_saltedPwdInv_le O D hpMax B hB

/-- **AI-ROM Single-User Salted Password Cracking Bound (Hash Preimage).** -/
public theorem airom_saltedPwdInvPreimg_le {K PW Out : Type}
    [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (K × Out) PW)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedPwdInvPreimgGame D A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) * pMax +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  exact airom_search_any_slack (saltedPwdInvPreimgExp D)
    (fun _ hB => isQueryBounded_saltedPwdInvPreimgExp D hB) A hA hP (by positivity)
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedPwdInvPreimg_le O D hpMax (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Single-User Hash-Preimage Bound in `(S + slack) * (T + 2) <= P`.** -/
public theorem airom_saltedPwdInvPreimg_le_two {K PW Out : Type}
    [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S T P : ℕ} (D : ProbComp PW) {pMax : ℝ}
    (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (A : AIROMAdversary (K × PW) Out S (K × Out) PW)
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPwdInvPreimgGame D A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) * pMax +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have hp0 := pMax_nonneg D hpMax
  exact airom_search_two_any_slack (saltedPwdInvPreimgExp D)
    (fun _ hB => isQueryBounded_saltedPwdInvPreimgExp D hB) A hA (by positivity) hregime
    fun O B hB => by
      simpa only [Game.coe_succProbability] using bfrom_saltedPwdInvPreimg_le O D hpMax B hB

/-! ### Asymptotic Multi-User `AI-ROM` Security -/

private theorem salt_terms_le {u k k' s n p : ℕ} (hsk : (s + 1) * k ≤ k')
    (hu : u - 1 ≤ p) (hpos : 0 < k') (hkpos : 0 < k) :
    ((u * ((s + (n + 1)) * p) : ℕ) : ℝ) / (k' : ℝ) + (u : ℝ) * ((u : ℝ) - 1) / (2 * (k' : ℝ)) ≤
      ((u * p * (n + 2) : ℕ) : ℝ) / (k : ℝ) := by
  have hk'R : (0 : ℝ) < k' := by exact_mod_cast hpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hk : k ≤ k' := le_trans (Nat.le_mul_of_pos_left k (Nat.succ_pos s)) hsk
  have h1 : ((u * ((s + (n + 1)) * p) : ℕ) : ℝ) / (k' : ℝ) ≤
      ((u * p * (n + 1) : ℕ) : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ hk'R hkR]
    have hmul : (s + (n + 1)) * k ≤ (n + 1) * k' := by
      calc (s + (n + 1)) * k = (s + 1) * k + n * k := by ring
        _ ≤ k' + n * k' := Nat.add_le_add hsk (Nat.mul_le_mul_left n hk)
        _ = (n + 1) * k' := by ring
    exact_mod_cast calc u * ((s + (n + 1)) * p) * k
        = (u * p) * ((s + (n + 1)) * k) := by ring
      _ ≤ (u * p) * ((n + 1) * k') := Nat.mul_le_mul_left _ hmul
      _ = u * p * (n + 1) * k' := by ring
  have h2 : (u : ℝ) * ((u : ℝ) - 1) / (2 * (k' : ℝ)) ≤ ((u * p : ℕ) : ℝ) / (k : ℝ) := by
    have heq : (u : ℝ) * ((u : ℝ) - 1) / (2 * (k' : ℝ)) = ((u.choose 2 : ℕ) : ℝ) / (k' : ℝ) := by
      rw [Nat.cast_choose_two (K := ℝ)]
      ring
    rw [heq, div_le_div_iff₀ hk'R hkR]
    have hch : u.choose 2 ≤ u * p :=
      ((Nat.choose_two_right u).le.trans (Nat.div_le_self _ 2)).trans (Nat.mul_le_mul_left u hu)
    exact_mod_cast calc u.choose 2 * k ≤ (u * p) * k := Nat.mul_le_mul_right k hch
      _ ≤ u * p * k' := Nat.mul_le_mul_left _ hk
  have hrhs : ((u * p * (n + 1) : ℕ) : ℝ) / (k : ℝ) + ((u * p : ℕ) : ℝ) / (k : ℝ) =
      ((u * p * (n + 2) : ℕ) : ℝ) / (k : ℝ) := by
    push_cast
    ring
  exact (add_le_add h1 h2).trans_eq hrhs

private theorem negligible_of_airom_salt_bound {U K : ℕ → Type}
    [∀ n, Fintype (U n)] [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {S T p extra : ℕ → ℕ} {pMax : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpNeg : Negligible pMax) (hU : PolynomiallyBounded fun n => Fintype.card (U n))
    (hT : PolynomiallyBounded T) (hp : PolynomiallyBounded p)
    (hp_ge : ∀ᶠ n in Filter.atTop, Fintype.card (U n) - 1 ≤ p n)
    (hextra : PolynomiallyBounded extra)
    (hSK : ∀ᶠ n in Filter.atTop, (S n + 1) * 2 ^ n ≤ Fintype.card (K n))
    (hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * (((Fintype.card (U n) * ((S n + (n + 1)) * p n) : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) +
          (Fintype.card (U n) : ℝ) * ((Fintype.card (U n) : ℝ) - 1) /
            (2 * (Fintype.card (K n) : ℝ)) +
          ((T n + 1 : ℕ) : ℝ) * (pMax n : ℝ) + ((extra n : ℕ) : ℝ) / (2 : ℝ) ^ n) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let poly : ℕ → ℕ := fun n => 2 * (Fintype.card (U n) * p n * (n + 2) + extra n)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      (((hU.mul hp).mul (PolynomiallyBounded.id.add (.const 2))).add hextra)
  have hnp : Negligible (fun n => ((2 * (T n + 1) : ℕ) : ℝ≥0) * pMax n) :=
    hpNeg.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul (hT.add (.const 1)))
  have hnt : Negligible (fun n => ((poly n : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n) +
      ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by negligible
  have hsum : Negligible (fun n => ((2 * (T n + 1) : ℕ) : ℝ≥0) * pMax n +
      ((poly n : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n) + ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by
    simpa only [add_assoc] using hnp.add_fun hnt
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (g n) ≤ ((2 * (T n + 1) : ℕ) : ℝ≥0) * pMax n +
        ((poly n : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
    filter_upwards [hp_ge, hSK, hbound] with n hpn hSKn hbn
    rw [← NNReal.coe_le_coe]
    have hs := salt_terms_le (s := S n) (n := n) (u := Fintype.card (U n))
      (p := p n) (k := 2 ^ n) (k' := Fintype.card (K n))
      hSKn hpn Fintype.card_pos (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbn
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
      NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_ofNat]
    have hdiv : 2 * (((Fintype.card (U n) * p n * (n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n +
        ((extra n : ℕ) : ℝ) / (2 : ℝ) ^ n) = (poly n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly]
      push_cast
      ring
    rw [Nat.cast_pow, Nat.cast_ofNat] at hs
    have hp2 : ((2 * (T n + 1) : ℕ) : ℝ) * (pMax n : ℝ) =
        2 * (((T n + 1 : ℕ) : ℝ) * (pMax n : ℝ)) := by
      push_cast
      ring
    linarith
  negligible eventually hle

/-- **Asymptotic Multi-User `AI-ROM` Salted Password Recovery (Exact Password).** Allows arbitrary
super-polynomial advice `S` absorbed by the salt space `|K n|`. -/
public theorem negligible_airom_saltedMultiUserPwd {U K PW Out : ℕ → Type}
    [∀ n, Fintype (U n)] [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (PW n)] [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S T : ℕ → ℕ} {pMax : ℕ → ℝ≥0} (D : ∀ n, ProbComp (PW n))
    (hpMax : ∀ᶠ n in Filter.atTop, ∀ x, ((ProbComp.eval (D n)) x).toReal ≤ (pMax n : ℝ))
    (hpNeg : Negligible pMax) (hU : PolynomiallyBounded fun n => Fintype.card (U n))
    (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop, (S n + 1) * 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, AIROMAdversary (K n × PW n) (Out n) (S n) (U n → K n × Out n) (U n × PW n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMultiUserPwdGame (D n) (A n))) := by
  refine negligible_of_airom_salt_bound hpNeg hU hT (hU.add hT)
    (Filter.Eventually.of_forall fun n => by omega) (.const 0) hSK ?_
  filter_upwards [hpMax, hA] with n hpMaxn hAn
  simpa using airom_saltedMultiUserPwd_le_two (D n) hpMaxn (A n) hAn
    (P := (S n + (n + 1)) * (Fintype.card (U n) + T n)) (slack := ((n + 1 : ℕ) : ℝ))
    (by push_cast; exact le_rfl)

/-- **Asymptotic Multi-User `AI-ROM` Salted Password Cracking (Hash Preimage).** -/
public theorem negligible_airom_saltedMultiUserPwdPreimg {U K PW Out : ℕ → Type}
    [∀ n, Fintype (U n)] [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (PW n)] [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S T : ℕ → ℕ} {pMax : ℕ → ℝ≥0} (D : ∀ n, ProbComp (PW n))
    (hpMax : ∀ᶠ n in Filter.atTop, ∀ x, ((ProbComp.eval (D n)) x).toReal ≤ (pMax n : ℝ))
    (hpNeg : Negligible pMax) (hU : PolynomiallyBounded fun n => Fintype.card (U n))
    (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop, (S n + 1) * 2 ^ n ≤ Fintype.card (K n))
    (hOut : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Out n))
    (A : ∀ n, AIROMAdversary (K n × PW n) (Out n) (S n) (U n → K n × Out n) (U n × PW n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMultiUserPwdPreimgGame (D n) (A n))) := by
  refine negligible_of_airom_salt_bound hpNeg hU hT ((hU.add hT).add (.const 1))
    (Filter.Eventually.of_forall fun n => by omega) (hT.add (.const 1)) hSK ?_
  filter_upwards [hpMax, hOut, hA] with n hpMaxn hOutn hAn
  have hb := airom_saltedMultiUserPwdPreimg_le_two (D n) hpMaxn (A n) hAn
    (P := (S n + (n + 1)) * (Fintype.card (U n) + T n + 1)) (slack := ((n + 1 : ℕ) : ℝ))
    (by push_cast; exact le_rfl)
  have hOutR : (2 : ℝ) ^ n ≤ (Fintype.card (Out n) : ℝ) := by exact_mod_cast hOutn
  refine hb.trans (by gcongr)

/-! ### Unsalted Zero-Query Rainbow-Table Attack and Concrete Separation -/

/-- Zero-query rainbow-table preprocessing adversary against the unsalted hash `H ((), pw)`:
when `|PW| ^ |Out| <= 2 ^ S`, stores an inverse table `Out -> PW` in `S` advice bits and cracks
any fixed user `j0 : U` with zero online queries. -/
@[expose] public noncomputable def unsaltedRainbowTableAdversary {U PW Out : Type}
    [Nonempty U] [Fintype PW] [Nonempty PW] [Fintype Out] {S : ℕ}
    (hS : Fintype.card PW ^ Fintype.card Out ≤ 2 ^ S) :
    AIROMAdversary (Unit × PW) Out S (U → Unit × Out) (U × PW) :=
  open scoped Classical in
  let emb : (Out → PW) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))
  let table (H : Unit × PW → Out) : Out → PW :=
    Function.extend (fun pw : PW => H ((), pw)) id fun _ => Classical.choice ‹Nonempty PW›
  { preprocess := fun H => emb (table H)
    online := fun σ file =>
      let j0 : U := Classical.choice ‹Nonempty U›
      pure (j0, Function.invFun emb σ (file j0).2) }

/-- `unsaltedRainbowTableAdversary` makes zero online oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedRainbowTableAdversary {U PW Out : Type}
    [Nonempty U] [Fintype PW] [Nonempty PW] [Fintype Out] {S : ℕ}
    (hS : Fintype.card PW ^ Fintype.card Out ≤ 2 ^ S) :
    (unsaltedRainbowTableAdversary (U := U) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Zero-Query Preimage Break (Exact Probability `1`).** -/
public theorem succProbability_unsaltedRainbowTable_preimg_eq_one {U PW Out : Type}
    [Fintype U] [Nonempty U] [Fintype PW] [Nonempty PW] [Fintype Out] [Nonempty Out]
    {S : ℕ} (D : ProbComp PW) (hS : Fintype.card PW ^ Fintype.card Out ≤ 2 ^ S) :
    Game.succProbability (saltedMultiUserPwdPreimgGame (U := U) (K := Unit) D
      (unsaltedRainbowTableAdversary hS)) = 1 := by
  classical
  let j0 : U := Classical.choice ‹Nonempty U›
  let emb : (Out → PW) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))
  have hgame : saltedMultiUserPwdPreimgGame (U := U) (K := Unit) D
      (unsaltedRainbowTableAdversary hS) = PMF.pure true := by
    unfold saltedMultiUserPwdPreimgGame airomGame saltedMultiUserPwdPreimgExp
      unsaltedRainbowTableAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_buildPwdFile, pure_bind, run_pure, run_query,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pw _ => ?_).trans
      (PMF.bind_const _ _)
    rw [Function.leftInverse_invFun emb.injective]
    have ha : a j0 = () := Subsingleton.elim _ _
    have hex : ∃ pw' : PW, H ((), pw') = H ((), pw j0) := ⟨pw j0, rfl⟩
    rw [ha]
    have hspec : H ((), Function.extend (fun pw' : PW => H ((), pw')) id
        (fun _ => Classical.choice ‹Nonempty PW›) (H ((), pw j0))) = H ((), pw j0) := by
      rw [Function.extend_def, dite_eq_left hex]
      exact Classical.choose_spec hex
    change PMF.pure (decide (H ((), Function.extend (fun pw' : PW => H ((), pw')) id
        (fun _ => Classical.choice ‹Nonempty PW›) (H ((), pw j0))) = H ((), pw j0))) = PMF.pure true
    rw [hspec, decide_eq_true rfl]
  rw [hgame]
  simp [Game.succProbability]

private theorem prob_unsalted_exact_fixed_oracle {U PW Out : Type}
    [Fintype U] [Nonempty U] [Fintype PW] [Nonempty PW] [Fintype Out]
    {S : ℕ} (hS : Fintype.card PW ^ Fintype.card Out ≤ 2 ^ S) (H : Unit × PW → Out) :
    let table := open Classical in
      Function.extend (fun pw : PW => H ((), pw)) id fun _ => Classical.choice ‹Nonempty PW›
    Pr[(saltedMultiUserPwdExp ($ᵗ PW) ((unsaltedRainbowTableAdversary (U := U) hS).online
      ((unsaltedRainbowTableAdversary (U := U) hS).preprocess H))).run fun x => pure (H x)] =
      (Fintype.card PW : ℝ)⁻¹ * ∑ pw : PW,
        open Classical in if table (H ((), pw)) = pw then (1 : ℝ) else 0 := by
  classical
  let j0 : U := Classical.choice ‹Nonempty U›
  let emb : (Out → PW) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))
  let table : Out → PW :=
    Function.extend (fun pw : PW => H ((), pw)) id fun _ => Classical.choice ‹Nonempty PW›
  unfold saltedMultiUserPwdExp unsaltedRainbowTableAdversary
  simp only [run_bind, run_sample, run_buildPwdFile, pure_bind, run_pure,
    ProbComp.probability_bind, ProbComp.eval_uniform]
  have hconst (a : U → Unit) :
      ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => $ᵗ PW)) pw).toReal *
          Pr[(pure (decide (Function.invFun emb (emb table) (H (a j0, pw j0)) = pw j0)) :
            ProbComp Bool)] =
        (Fintype.card PW : ℝ)⁻¹ * ∑ p : PW, if table (H ((), p)) = p then (1 : ℝ) else 0 := by
    rw [Function.leftInverse_invFun emb.injective table, ProbComp.eval_sampleEach,
      ProbComp.eval_uniform]
    have ha : a j0 = () := Subsingleton.elim _ _
    simp_rw [ha]
    rw [Probability.PMF.sum_pi_mul_eval (fun _ : U => PMF.uniformOfFintype PW) j0
      fun p => Pr[(pure (decide (table (H ((), p)) = p)) : ProbComp Bool)], Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Probability.PMF.uniformOfFintype_apply_toReal]
      by_cases h : table (H ((), p)) = p <;> simp [h]
  trans ∑ a : U → Unit, ((PMF.uniformOfFintype (U → Unit)) a).toReal *
      ((Fintype.card PW : ℝ)⁻¹ * ∑ p : PW, if table (H ((), p)) = p then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun a _ => congrArg _ (hconst a)
  · rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted Zero-Query Exact-Password Break (Uniform Passwords).** -/
public theorem succProbability_unsaltedRainbowTable_exact_uniform_ge {U PW Out : Type}
    [Fintype U] [Nonempty U] [Fintype PW] [Nonempty PW] [Fintype Out] [Nonempty Out]
    {S : ℕ} (hS : Fintype.card PW ^ Fintype.card Out ≤ 2 ^ S) :
    ((Fintype.card Out : ℝ) / (Fintype.card PW : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card PW) ≤
      (Game.succProbability (saltedMultiUserPwdGame (U := U) (K := Unit) ($ᵗ PW)
        (unsaltedRainbowTableAdversary hS)) : ℝ) := by
  classical
  have hgame_eq : (Game.succProbability (saltedMultiUserPwdGame (U := U) (K := Unit) ($ᵗ PW)
      (unsaltedRainbowTableAdversary hS)) : ℝ) =
      ∑ H : Unit × PW → Out, (uniformOracle (Unit × PW) Out H).toReal *
        Pr[(saltedMultiUserPwdExp ($ᵗ PW) ((unsaltedRainbowTableAdversary (U := U) hS).online
          ((unsaltedRainbowTableAdversary (U := U) hS).preprocess H))).run
            fun x => pure (H x)] := by
    have hg : saltedMultiUserPwdGame (U := U) (K := Unit) ($ᵗ PW)
        (unsaltedRainbowTableAdversary hS) =
        (uniformOracle (Unit × PW) Out).bind fun H =>
          ProbComp.eval ((saltedMultiUserPwdExp ($ᵗ PW)
            ((unsaltedRainbowTableAdversary (U := U) hS).online
              ((unsaltedRainbowTableAdversary (U := U) hS).preprocess H))).run
                fun x => pure (H x)) := by
      unfold saltedMultiUserPwdGame airomGame
      exact congrArg (fun μ : PMF (Unit × PW → Out) => μ.bind _)
        (uniformOfFintype_inst_eq _ _ _ _)
    rw [Game.coe_succProbability, hg, Probability.PMF.bind_apply_toReal]
  rw [hgame_eq]
  have hlhs : ((Fintype.card Out : ℝ) / (Fintype.card PW : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card PW) =
      (Fintype.card PW : ℝ)⁻¹ * ∑ H : Unit × PW → Out,
        (uniformOracle (Unit × PW) Out H).toReal *
          ((Finset.univ.image fun pw : PW => H ((), pw)).card : ℝ) := by
    have hexp : ∑ H : Unit × PW → Out, (uniformOracle (Unit × PW) Out H).toReal *
        ((Finset.univ.image fun pw : PW => H ((), pw)).card : ℝ) =
        (Fintype.card Out : ℝ) * (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card PW) := by
      convert expected_image_card_uniformOracle (R := Out)
        ⟨fun pw : PW => ((), pw), fun _ _ h => by simpa using h⟩ using 6
    rw [hexp]
    ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [prob_unsalted_exact_fixed_oracle hS H, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      ((image_card_le_sum_extend (fun pw : PW => H ((), pw)) (fun pw _ => pw)
        fun _ => Classical.choice ‹Nonempty PW›).trans_eq
        (Finset.sum_congr rfl fun _ _ => ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)))
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Password Hashing Separation.** On `PW = BitString 5`, `Out = BitString 6`,
`U = Unit`, uniform passwords, `S = 320`, and `T = 0`: the unsalted zero-query adversary wins with
probability `1` (preimage) and `>= 3 / 4` (exact), whereas every `(320, 0)`-`AI-ROM` adversary
against `K = BitString 16` wins with probability `< 1 / 4` in both games. -/
public theorem salted_vs_unsalted_pwdhash_separation :
    (∃ (hS : Fintype.card (BitString 5) ^ Fintype.card (BitString 6) ≤ 2 ^ 320),
      (unsaltedRainbowTableAdversary (U := Unit) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedMultiUserPwdPreimgGame (U := Unit) (K := Unit)
        ($ᵗ (BitString 5)) (unsaltedRainbowTableAdversary hS)) = 1 ∧
      (3 / 4 : ℝ) ≤ (Game.succProbability (saltedMultiUserPwdGame (U := Unit) (K := Unit)
        ($ᵗ (BitString 5)) (unsaltedRainbowTableAdversary hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 16 × BitString 5) (BitString 6) 320
        (Unit → BitString 16 × BitString 6) (Unit × BitString 5)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMultiUserPwdGame ($ᵗ (BitString 5)) A) : ℝ) < 1 / 4 ∧
      (Game.succProbability (saltedMultiUserPwdPreimgGame ($ᵗ (BitString 5)) A) : ℝ) < 1 / 4) := by
  have hPW : Fintype.card (BitString 5) = 32 := by simp [BitString]
  have hOut : Fintype.card (BitString 6) = 64 := by simp [BitString]
  constructor
  · have hS : Fintype.card (BitString 5) ^ Fintype.card (BitString 6) ≤ 2 ^ 320 := by
      rw [hPW, hOut, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
    refine ⟨hS, isQueryBounded_unsaltedRainbowTableAdversary hS,
      succProbability_unsaltedRainbowTable_preimg_eq_one _ hS, ?_⟩
    have h := succProbability_unsaltedRainbowTable_exact_uniform_ge (U := Unit) hS
    rw [hPW, hOut] at h
    exact le_trans (by norm_num) h
  · intro A hA
    have hK : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hpMax : ∀ x : BitString 5, ((ProbComp.eval ($ᵗ (BitString 5))) x).toReal ≤ 1 / 32 :=
      fun _ => by simp [ProbComp.eval_uniform, hPW]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    constructor
    · have h := airom_saltedMultiUserPwd_le_two (U := Unit) (K := BitString 16)
        ($ᵗ (BitString 5)) hpMax A hA (P := 326) (slack := 6) (by
          simp
          norm_num)
      rw [hK, h2pow] at h
      simp only [Fintype.card_unique] at h
      exact lt_of_le_of_lt h (by norm_num)
    · have h := airom_saltedMultiUserPwdPreimg_le_two (U := Unit) (K := BitString 16)
        ($ᵗ (BitString 5)) hpMax A hA (P := 652) (slack := 6) (by
          simp
          norm_num)
      rw [hK, hOut, h2pow] at h
      simp only [Fintype.card_unique] at h
      exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 16 × Fin 8) (Fin 8) 2)
      (saltedMultiUserPwdExp (U := Fin 2) ($ᵗ (Fin 8))) fun _ => pure (0, 0)) : ℝ) ≤ 7 / 16 :=
  (bfrom_saltedMultiUserPwd_le _ _ (pMax := 1 / 8)
    (fun _ => by simp [ProbComp.eval_uniform]) _ fun _ => .pure _ 0).trans_eq (by
      simp
      norm_num)

private example :
    Game.succProbability (saltedMultiUserPwdPreimgGame (U := Fin 2) (K := Unit)
      ($ᵗ (Fin 2)) (unsaltedRainbowTableAdversary (Out := Fin 2) (S := 2) (by decide))) = 1 :=
  succProbability_unsaltedRainbowTable_preimg_eq_one _ (by decide)

private example :
    Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 2 × Fin 2) (Fin 2) 0)
      (saltedMultiUserPwdExp (U := Fin 1) (pure (0 : Fin 2))) fun _ => pure (0, 0)) = 1 := by
  have h : bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 2 × Fin 2) (Fin 2) 0)
      (saltedMultiUserPwdExp (U := Fin 1) (pure (0 : Fin 2))) (fun _ => pure (0, 0)) =
      PMF.pure true := by
    unfold bfromGame evalAgainstOracle saltedMultiUserPwdExp
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_buildPwdFile, pure_bind, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun pw hpw => ?_).trans (PMF.bind_const _ _)
    have h0 : pw 0 = 0 := by
      have hm : pw 0 ∈ ((ProbComp.eval (ProbComp.sampleEach fun _ : Fin 1 =>
          (pure (0 : Fin 2) : ProbComp (Fin 2)))).map (fun g => g 0)).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨pw, hpw, rfl⟩
      rw [ProbComp.eval_sampleEach, Probability.PMF.pi_map_eval, ProbComp.eval_pure,
        PMF.support_pure] at hm
      exact hm
    simp [h0]
  rw [h]
  simp [Game.succProbability]

end Cslib.Crypto.AIROM
