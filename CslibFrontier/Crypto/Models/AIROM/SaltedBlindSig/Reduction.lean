/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice

/-!
# `BF-ROM` One-More Unforgeability Reduction for Salted FDH Blind Signatures

Proves the concrete `(P, T)`-`BF-ROM` reduction from one-more unforgeability of salted
full-domain-hash blind signatures to the chosen-target one-more inversion experiment `ctiExp`,
run against the explicit trapdoor-free inverter `blindSigInverter` with coins `blindSigCoins O`.

On every salt `a` outside the at most `P` salts touched by `O.fixed`,
`BitFixingOracle.toPMF_bind_bind_extend` decouples the salt-`a` slice of the oracle into independent
uniform targets, and the reduction reproduces the forger's experiment exactly: random-oracle queries
on salt `a` become target queries, blinded signer queries become inversion queries, and the winning
forgeries (with `used + 1` distinct messages after `used` signer queries) become winning one-more
inversions.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le`: the explicit inverter makes at most
  `(q + 1) * T + q` oracle queries, and every forger succeeds with probability at most
  `P / |Salt| + Pr[blindSigCtiGame f q O B]`.
* `Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le_of_cti_le`: the same bound with an assumed
  upper bound `eps` on the chosen-target one-more inversion experiment.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Simulation

variable {PK Salt M G State : Type} [Mul G] [DecidableEq Salt] [DecidableEq M] [DecidableEq G]

omit [DecidableEq M] [DecidableEq G] in
private theorem run_simulate_blindSigRoHandler (f : PK → G ≃* G) (pk : PK) (a : Salt)
    (H0 : Salt × M → G) (t : M → G) {α : Type}
    (A : ProbOracleComp (fun _ : Salt × M => G) α) (s : ℕ) :
    ((A.simulate (blindSigRoHandler a H0)).runState
        (ctiOracle (fun pk => (f pk).toEquiv) pk t)).run s =
      (·, s) <$> A.run fun x => pure (Function.extend (fun m : M => (a, m)) t H0 x) := by
  have hh : (fun x => OracleComp.interpret (OracleComp.sumHandler
      (fun n => StateT.lift (ProbComp.unifFin n)) (ctiOracle (fun pk => (f pk).toEquiv) pk t))
      (blindSigRoHandler a H0 x)) =
      fun x => StateT.lift (pure (Function.extend (fun m : M => (a, m)) t H0 x)) := by
    funext ⟨a', m⟩
    by_cases ha : a' = a
    · subst ha
      rw [(Prod.mk_right_injective a').extend_apply]
      simp only [blindSigRoHandler, ↓reduceIte, interpret_query]
      rfl
    · have hnot : ¬ ∃ m' : M, (a, m') = (a', m) := fun ⟨_, hm⟩ => ha (congrArg Prod.fst hm).symm
      rw [Function.extend_apply' _ _ _ hnot]
      simp only [blindSigRoHandler, ha, ↓reduceIte]
      rfl
  rw [runState, interpret_simulate, hh]
  exact runState_lift A _ s

omit [DecidableEq Salt] [DecidableEq M] in
private theorem run_blindSigVerifyAll (f : PK → G ≃* G) (pk : PK) (a : Salt) (H : Salt × M → G) :
    ∀ out : List (M × G), (blindSigVerifyAll f pk a out).run (fun x => pure (H x)) =
      pure (out.all fun p => decide (f pk p.2 = H (a, p.1)))
  | [] => rfl
  | (m, σ) :: rest => by
    simp only [blindSigVerifyAll, run_bind, run_query, pure_bind,
      run_blindSigVerifyAll f pk a H rest, run_pure, List.all_cons]

private theorem blindSigInvLoop_sim (f : PK → G ≃* G) (pk : PK) (a : Salt)
    (H0 : Salt × M → G) (t : M → G)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ∀ (r used : ℕ) (st : Option (State × G)),
      (((blindSigInvLoop pk a H0 B r st).runState
          (ctiOracle (fun pk => (f pk).toEquiv) pk t)).run used >>= fun z =>
        pure (ctiWin (fun pk x => (f pk).toEquiv x) pk t z.2 z.1)) =
        (blindSigLoop f pk a B r used st).run fun x =>
          pure (Function.extend (fun m : M => (a, m)) t H0 x)
  | r, used, st => by
    rw [blindSigInvLoop, blindSigLoop, runState_bind, StateT.run_bind,
      run_simulate_blindSigRoHandler, bind_map_left, bind_assoc, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge out =>
      by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup
      · simp [hw, ctiWin, run_blindSigVerifyAll, (Prod.mk_right_injective a).extend_apply]
      · simp [hw, ctiWin]
    | sign y st' =>
      cases r with
      | zero => simp [ctiWin]
      | succ r' =>
        have hstep : StateT.run (ctiOracle (fun pk => (f pk).toEquiv) pk t (.inr y)) used =
            pure ((f pk).symm y, used + 1) := rfl
        simp only [runState_bind, runState_query, StateT.run_bind, hstep, pure_bind]
        simpa using
          blindSigInvLoop_sim f pk a H0 t B r' (used + 1) (some (st', (f pk).symm y))

end Simulation

/-! ### Main `BF-ROM` Reduction -/

section Reduction

variable {PK Salt M G State : Type} [Mul G]
  [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype G] [Nonempty G] [DecidableEq G]

private noncomputable def blindSigSaltBody (q : ℕ) (f : PK → G ≃* G)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State))
    (a : Salt) (H : Salt × M → G) : PMF Bool :=
  (PMF.uniformOfFintype PK).bind fun pk =>
    ProbComp.eval ((blindSigLoop f pk a B q 0 none).run fun x => pure (H x))

private theorem bfromGame_blindSig_eq {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    bfromGame O (blindSigExp f q) B = (PMF.uniformOfFintype Salt).bind fun a =>
      O.toPMF.bind fun H => blindSigSaltBody q f B a H := by
  simp only [bfromGame, evalAgainstOracle, blindSigExp, blindSigSaltBody, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [congrArg (PMF.bind _) (funext fun H => PMF.bind_comm _ _ _)]
  exact PMF.bind_comm _ _ _

private theorem ctiExp_blindSig_eq {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B) =
      (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H0 =>
        (uniformOracle M G).bind fun t =>
          blindSigSaltBody q f B a (Function.extend (fun m : M => (a, m)) t H0) := by
  simp only [ctiExp, blindSigCoins, blindSigSaltBody, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, blindSigInverter, blindSigInvLoop_sim]
  exact congrArg _ (funext fun a => congrArg _ (funext fun H0 => PMF.bind_comm _ _ _))

private theorem succProbability_bfromGame_blindSig_le {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability
          (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B)) : ℝ) := by
  let bad : Salt → Finset Unit := fun a => if a ∈ O.fixed.image Prod.fst then Finset.univ else ∅
  have hbad_sum : ∑ a : Salt, (bad a).card ≤ P := by
    have hcard : ∀ a : Salt, (bad a).card = if a ∈ O.fixed.image Prod.fst then 1 else 0 := by
      intro a
      by_cases ha : a ∈ O.fixed.image Prod.fst
      · simp only [bad, ite_eq_left ha, Finset.card_univ, Fintype.card_unique]
      · simp only [bad, ite_eq_right ha, Finset.card_empty]
    simp_rw [hcard, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Finset.card_image_le.trans O.card_le
  have hres := bfrom_weighted_resample_le O (PMF.pure ()) (wmax := 1) (fun _ => by simp)
    (fun a _ m => (a, m)) (fun a _ => Prod.mk_right_injective a) bad
    (fun a _ ha m hm => by
      apply ha
      simp only [bad, ite_eq_left (Finset.mem_image.mpr ⟨(a, m), hm, rfl⟩)]
      exact Finset.mem_univ ())
    hbad_sum
    (fun a _ H => (blindSigSaltBody q f B a H true).toReal)
    (fun a H0 t =>
      (blindSigSaltBody q f B a (Function.extend (fun m : M => (a, m)) t H0) true).toReal)
    (fun _ _ _ _ => 0)
    (fun a H0 => (((uniformOracle M G).bind fun t =>
      blindSigSaltBody q f B a (Function.extend (fun m : M => (a, m)) t H0)) true).toReal)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := 0) (err := 0)
    (fun _ _ _ _ => by simp only [sub_self, abs_zero, le_refl])
    (fun a H0 => by
      rw [Probability.PMF.bind_apply_toReal]
      simp only [sub_self, abs_zero, le_refl])
    (fun _ _ _ => by simp only [Finset.sum_const_zero, le_refl])
  have hdiff : (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) -
      (Game.succProbability (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O)
        (blindSigInverter q B)) : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
    refine (le_abs_self _).trans (le_of_eq_of_le ?_ (hres.trans_eq (by simp)))
    rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame_blindSig_eq,
      ctiExp_blindSig_eq]
    simp only [Probability.PMF.bind_apply_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.sum_unique, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
      one_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (abs ·) (congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun a _ => ?_))
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun H _ => (mul_sub _ _ _).symm
  exact sub_le_iff_le_add.mp hdiff

/-- **BF-ROM One-More Unforgeability Reduction for Salted FDH Blind Signatures.** For every
`P`-bit-fixing oracle `O` on `Salt x M -> G`, every keyed homomorphic trapdoor bijection family
`f : PK -> MulEquiv G G`, and every adaptive one-more forger `B` making at most `T` random-oracle
queries per round and at most `q` blinded signer queries, the explicit trapdoor-free inverter
`blindSigInverter q B` makes at most `(q + 1) * T + q` chosen-target oracle queries, and `B` wins
with probability at most `P / |Salt| + Pr[blindSigCtiGame f q O B]` (where `blindSigCtiGame` runs
`ctiExp` with coins `blindSigCoins O` and `blindSigInverter q B`).
Valid for all `P`, `q`, `T`, and `|Salt|`. -/
public theorem bfrom_blindSig_le {P q T : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∀ k pk, (blindSigInverter q B k pk).IsQueryBounded ((q + 1) * T + q)) ∧
      (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) ≤
        (P : ℝ) / (Fintype.card Salt : ℝ) +
          (Game.succProbability (blindSigCtiGame f q O B) : ℝ) :=
  ⟨isQueryBounded_blindSigInverter hB, succProbability_bfromGame_blindSig_le f O B⟩

/-- `bfrom_blindSig_le` with an assumed bound `eps` on the chosen-target one-more inversion
experiment against the explicit inverter. -/
public theorem bfrom_blindSig_le_of_cti_le {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) {eps : ℝ}
    (hInv : (Game.succProbability
      (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B)) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + eps :=
  (succProbability_bfromGame_blindSig_le f O B).trans (add_le_add le_rfl hInv)

end Reduction

end Cslib.Crypto.AIROM.SaltedBlindSig
