/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.ZeroQuery

/-!
# Zero-Loss Threshold-to-FDH and `BF-ROM` Reductions for Salted Threshold Signatures

Proves the concrete `(P, T)`-`BF-ROM` unforgeability reductions for adaptive `q`-partial-signing-
query (`EUF-CMA`) and key-only (`EUF-KOA`) salted `t`-out-of-`n` threshold BLS / threshold-FDH
signatures against any static corrupt coalition `I` of `< t` signers (`I subseteq J`, `J.card =
params.threshold`).

The proof combines:
1. An exact zero-loss Shamir/Feldman reduction from threshold signing to single-signer salted FDH
   (`SaltedFDH.bfrom_saltedFdh_le` / `SaltedFDH.bfrom_saltedFdhKoa_le`) via
   `Shamir.uniformOfFintype_map_restrict_share`, `Feldman.interpCoeffCommitOfShares_eq_commit`,
   and `ThresholdPRF.simShareInExp_eq_share_smul`, reparameterized to the trapdoor-free co-CDH
   target games `saltedThreshCDHGame` and `saltedThreshKoaCDHGame`.
2. The direct `T = 0` blind-MAC bound in
   `CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.ZeroQuery`, so `T = 0` achieves
   `P / |Salt| + 1 / |G0|` with zero co-CDH term.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdSig.bfrom_saltedThresh_le`: concrete `(P, T)`-`BF-ROM`
  adaptive threshold `EUF-CMA` bound `P / |Salt| + 1 / |G0| + ((q + 1) * (2 * T)) *
  Pr[saltedThreshCDHGame]`.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.bfrom_saltedThreshKoa_le`: concrete `(P, T)`-`BF-ROM`
  key-only (`EUF-KOA`) threshold bound `P / |Salt| + 1 / |G0| + T * Pr[saltedThreshKoaCDHGame]`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF

/-! ### BLS Keyed Permutation and Threshold-to-FDH Adapter -/

section Adapter

variable {F Party G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private def blsPerm (sk : Fˣ) : G₀ ≃ G₀ where
  toFun σ := (sk : F)⁻¹ • σ
  invFun h := (sk : F) • h
  left_inv σ := by
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]
  right_inv h := by
    dsimp only
    rw [← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul]

private theorem blsPerm_eq_iff (sk : Fˣ) (σ h : G₀) :
    σ = (sk : F) • h ↔ blsPerm sk σ = h :=
  ⟨fun heq => by
      rw [blsPerm, Equiv.coe_fn_mk, heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul],
    fun heq => by
      rw [← heq, blsPerm, Equiv.coe_fn_mk, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]⟩

private theorem pair_eq_iff_blsPerm_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔ blsPerm sk σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff]
  exact blsPerm_eq_iff sk σ h

private abbrev FdhSt (F Party M State : Type) (I J : Finset Party) :=
  (J → F) × {p : Party // p ∉ I} × M × State

private noncomputable def threshStepToFdh (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g₁ : G₁)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I)
    (σ_J : J → F) (pk₁ : G₁) (a : Salt) (st : Option (State × G₀)) :
    ProbOracleComp (fun _ : Salt × M => G₀)
      (SaltedFdhQuery M Salt G₀ (FdhSt F Party M State I J)) :=
  let C := Shamir.Feldman.interpCoeffCommitOfShares params g₁ J pk₁ σ_J
  let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
  B ⟨C, corruptShares, a, st⟩ >>= fun
    | .forge m sig => pure (.forge m ⟨sig.salt, sig.elem⟩)
    | .sign signer m st' => pure (.sign m (σ_J, signer, m, st'))

private noncomputable def threshToFdh [Fintype F] (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g₁ : G₁)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I)
    (c : SaltedFdhChallenge Fˣ Salt G₀ (FdhSt F Party M State I J)) :
    ProbOracleComp (fun _ : Salt × M => G₀)
      (SaltedFdhQuery M Salt G₀ (FdhSt F Party M State I J)) :=
  match c.reply with
  | none => do
    let σ_J ← ProbOracleComp.sample ($ᵗ (J → F))
    threshStepToFdh params I J hIJ g₁ B σ_J ((c.pk : F) • g₁) c.salt none
  | some ((σ_J, signer, m, st'), sig) => do
    let h ← ProbOracleComp.query (c.salt, m)
    let partialSig := simShareInExp params J sig.preimage (fun l => σ_J l • h) signer.val
    threshStepToFdh params I J hIJ g₁ B σ_J ((c.pk : F) • g₁) c.salt (some (st', partialSig))

omit [AddCommGroup G₀] [Module F G₀] in
private theorem isQueryBounded_threshStepToFdh {T : ℕ} (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g₁ : G₁)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (σ_J : J → F) (pk₁ : G₁) (a : Salt)
    (st : Option (State × G₀)) :
    (threshStepToFdh params I J hIJ g₁ B σ_J pk₁ a st).IsQueryBounded T :=
  ((hB _).bind (m := 0) fun resp => by
    cases resp with
    | forge _ _ => exact .pure _ 0
    | sign _ _ _ => exact .pure _ 0).mono (Nat.add_zero T).le

private theorem isQueryBounded_threshToFdh [Fintype F] {T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J) (g₁ : G₁)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge Fˣ Salt G₀ (FdhSt F Party M State I J)) :
    (threshToFdh params I J hIJ g₁ B c).IsQueryBounded (2 * T) := by
  unfold threshToFdh
  cases c.reply with
  | none =>
    exact ((IsQueryBounded.sample ($ᵗ (J → F))).bind (m := T) fun σ_J =>
      isQueryBounded_threshStepToFdh params I J hIJ g₁ hB σ_J _ _ none).mono (by omega)
  | some p =>
    rcases p with ⟨⟨σ_J, signer, m, st'⟩, sig⟩
    have hq : (ProbOracleComp.query (spec := fun _ : Salt × M => G₀) (c.salt, m)).IsQueryBounded
        1 := IsQueryBounded.query (c.salt, m)
    exact (hq.bind (m := T) fun h =>
      isQueryBounded_threshStepToFdh params I J hIJ g₁ hB σ_J _ _
        (some (st', simShareInExp params J sig.preimage (fun l => σ_J l • h) signer.val))).mono
      (by omega)

private theorem eval_threshLoop_eq_fdhCont [Fintype F] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₀] [DecidableEq Gₜ] (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (r : Shamir.Randomness params) (a : Salt) (H : Salt × M → G₀)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      ProbComp.eval ((saltedThreshLoop params I pair g₁ (sk : F) r a B rem log st).run
          fun x => pure (H x)) =
        ProbComp.eval ((threshStepToFdh params I J hIJ g₁ B
            (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g₁) a st >>= fun
          | .forge m sig => ProbOracleComp.query (a, m) >>= fun y =>
              pure (decide (m ∉ log ∧ sig.salt = a ∧ blsPerm sk sig.preimage = y))
          | .sign m st' => match rem with
            | 0 => pure false
            | k + 1 => ProbOracleComp.query (a, m) >>= fun y =>
                saltedFdhLoop blsPerm sk a (threshToFdh params I J hIJ g₁ B)
                  k (m :: log) (some (st', ⟨a, (blsPerm sk).symm y⟩))).run
          fun x => pure (H x))
  | rem, log, st => by
    have hC := Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g₁ hJ (sk : F) r
    rw [saltedThreshLoop, threshStepToFdh, hC, bind_assoc, run_bind, run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | forge m sig =>
      simp only [pure_bind, run_bind, run_query, run_pure, ProbComp.eval_pure,
        Shamir.Feldman.commit_zero, pair_eq_iff_blsPerm_eq hpair sk]
    | sign signer m st' =>
      cases rem with
      | zero => simp [pure_bind, run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [pure_bind, run_bind, run_query, blsPerm, Equiv.coe_fn_symm_mk]
        rw [saltedFdhLoop, threshToFdh]
        dsimp only
        rw [bind_assoc, run_bind, run_query, pure_bind,
          simShareInExp_eq_share_smul params r (sk : F) hJ (H (a, m)) signer.val]
        refine (eval_threshLoop_eq_fdhCont params I J hIJ hJ hpair sk r a H B rem' (m :: log)
          (some (st', Shamir.share params r (sk : F) signer.val • H (a, m)))).trans ?_
        congr 3
        funext resp'
        cases resp' with
        | forge _ _ => rfl
        | sign _ _ =>
          cases rem' with
          | zero => rfl
          | succ _ => rfl

private theorem eval_saltedThreshExp_eq_fdh [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₀] [DecidableEq Gₜ] (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : J.card = params.threshold)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (q : ℕ)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) (H : Salt × M → G₀) :
    ProbComp.eval ((saltedThreshExp params I pair g₁ q B).run fun x => pure (H x)) =
      ProbComp.eval ((saltedFdhExp blsPerm q (threshToFdh params I J hIJ g₁ B)).run
        fun x => pure (H x)) := by
  unfold saltedThreshExp saltedFdhExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun sk => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) (PMF.uniformOfFintype Salt)]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [saltedFdhLoop, threshToFdh]
  dsimp only
  rw [bind_assoc, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    ← Shamir.uniformOfFintype_map_restrict_share params J hJ.le (sk : F), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  refine (eval_threshLoop_eq_fdhCont params I J hIJ hJ.ge hpair sk r a H B q [] none).trans ?_
  dsimp only [Function.comp_def]
  congr 3
  funext resp'
  cases resp' with
  | forge _ _ => rfl
  | sign _ _ =>
    cases q with
    | zero => rfl
    | succ _ => rfl

end Adapter

/-! ### Co-CDH Target-Game Equivalence -/

section TargetEquiv

variable {F Party G₀ G₁ Salt M State : Type}
  [Field F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

private noncomputable def scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) : (M → F) ≃ (M → G₀) :=
  Equiv.arrowCongr (Equiv.refl M) ((Equiv.ofBijective (fun k : F => k • g₀) hg₀).trans
    (blsPerm sk).symm)

private theorem scalarTableEquiv_apply (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    scalarTableEquiv g₀ hg₀ sk r m = r m • ((sk : F) • g₀) := by
  rw [scalarTableEquiv, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, Function.comp_apply, id_eq, Equiv.trans_apply, Equiv.ofBijective_apply,
    blsPerm, Equiv.coe_fn_symm_mk, ← mul_smul, mul_comm, mul_smul]

private theorem blsPerm_scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    blsPerm sk (scalarTableEquiv g₀ hg₀ sk r m) = r m • g₀ := by
  rw [scalarTableEquiv_apply, blsPerm, Equiv.coe_fn_mk, ← mul_smul, ← mul_smul,
    mul_assoc, mul_comm (r m), ← mul_assoc, inv_mul_cancel₀ sk.ne_zero, one_mul]

private theorem plantOracle_eq [DecidableEq Salt] [DecidableEq M] (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (a : Salt)
    (H0 : Salt × M → G₀) (r : M → F) (y : G₀) (idx : ℕ) :
    saltedFdhPlantOracle (fun s => blsPerm s) sk a H0 (scalarTableEquiv g₀ hg₀ sk r) y idx =
      saltedThreshPlantOracle g₀ a H0 r y idx := by
  funext ⟨a', m⟩ sim
  simp only [saltedThreshPlantOracle, saltedFdhPlantOracle, blsPerm_scalarTableEquiv g₀ hg₀ sk]

private theorem plantOracle_mem_seen [DecidableEq Salt] [DecidableEq M] (g₀ : G₀) (a : Salt)
    (H0 : Salt × M → G₀) (r : M → F) (y : G₀) (idx : ℕ) (m : M) (sim : SaltedFdhSimState M) :
    (saltedThreshPlantOracle g₀ a H0 r y idx (a, m)).run
        ⟨m :: sim.seen, sim.roCount, sim.planted⟩ =
      pure (if sim.planted = some m then y else r m • g₀,
        ⟨m :: sim.seen, sim.roCount, sim.planted⟩) := by
  dsimp only [StateT.run]
  unfold saltedThreshPlantOracle saltedFdhPlantOracle
  cases hp : sim.planted with
  | none => simp
  | some mt =>
    by_cases hmt : m = mt
    · simp [hmt]
    · simp [hmt, Ne.symm hmt]

private theorem eval_simLoop_eq_fdhSim [Fintype F] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₀] (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × M → G₀) (σ_J : J → F) (r : M → F) (y : G₀) (idx : ℕ)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    ∀ (rem : ℕ) (st : Option (State × G₀)) (sim : SaltedFdhSimState M),
      ProbComp.eval (do
          let out ← saltedThreshSimLoop params I J hIJ g₀ g₁ ((sk : F) • g₀) ((sk : F) • g₁)
            a H0 σ_J r y idx B rem st sim
          return match out with | none => false | some w => decide (w = (sk : F) • y)) =
        ProbComp.eval (do
          let (resp, sim') ← (ProbOracleComp.runState
            (threshStepToFdh params I J hIJ g₁ B σ_J ((sk : F) • g₁) a st)
            (saltedThreshPlantOracle g₀ a H0 r y idx)).run sim
          match resp with
          | .forge _ sig => return decide (blsPerm sk sig.preimage = y)
          | .sign m st' => match rem with
            | 0 => return false
            | k + 1 =>
              saltedFdhSimLoop (fun s => blsPerm s) sk a H0 (scalarTableEquiv g₀ hg₀ sk r) y idx
                (threshToFdh params I J hIJ g₁ B) k
                (some (st', ⟨a, scalarTableEquiv g₀ hg₀ sk r m⟩))
                ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩)
  | rem, st, sim => by
    rw [saltedThreshSimLoop, threshStepToFdh, runState_bind, StateT.run_bind, bind_assoc,
      bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun (resp, sim') => ?_)
    cases resp with
    | forge m sig =>
      simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure,
        decide_eq_decide.mpr (blsPerm_eq_iff sk sig.elem y)]
    | sign signer m st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
      | succ rem' =>
        simp only [runState_pure, StateT.run_pure, pure_bind]
        rw [saltedFdhSimLoop, threshToFdh]
        dsimp only
        rw [plantOracle_eq g₀ hg₀ sk, runState_bind, runState_query, StateT.run_bind, bind_assoc,
          plantOracle_mem_seen, pure_bind, scalarTableEquiv_apply g₀ hg₀ sk]
        refine (eval_simLoop_eq_fdhSim params I J hIJ g₀ hg₀ g₁ sk a H0 σ_J r y idx B rem'
          (some (st', simShareInExp params J (r m • ((sk : F) • g₀))
            (fun l => σ_J l • (if sim'.planted = some m then y else r m • g₀)) signer.val))
          ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩).trans ?_
        congr 2
        funext ⟨resp', s'⟩
        cases resp' with
        | forge _ _ => rfl
        | sign _ _ =>
          cases rem' with
          | zero => rfl
          | succ _ => rfl

private theorem saltedThreshCDHGame_eq_fdhTarget [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P q T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    saltedThreshCDHGame params I J hIJ g₀ g₁ q T O B =
      saltedFdhTargetInvertGame (fun s => blsPerm s) q (2 * T) O
        (threshToFdh params I J hIJ g₁ B) := by
  have hQ : 0 < (q + 1) * (2 * T) := Nat.mul_pos (Nat.succ_pos q) (by omega)
  have : Nonempty (Fin ((q + 1) * (2 * T))) := ⟨⟨0, hQ⟩⟩
  unfold saltedThreshCDHGame saltedFdhTargetInvertGame
  rw [dite_eq_left hT, dite_eq_left hQ]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y =>
    congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun H0 => ?_))))
  rw [PMF.bind_comm (PMF.uniformOfFintype (J → F)) (uniformOracle M F)]
  conv_rhs =>
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g₀ hg₀ sk),
      PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (J → F))
    (PMF.uniformOfFintype (Fin ((q + 1) * (2 * T))))]
  refine congrArg (PMF.bind _) (funext fun idx => ?_)
  rw [saltedFdhSimLoop, threshToFdh]
  dsimp only [Function.comp_def]
  rw [plantOracle_eq g₀ hg₀ sk, runState_bind, runState_sample, StateT.run_bind, StateT.run_lift,
    bind_assoc, bind_assoc]
  simp only [pure_bind]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun σ_J => ?_)
  refine (eval_simLoop_eq_fdhSim params I J hIJ g₀ hg₀ g₁ sk a H0 σ_J r y idx.val B q none
    ⟨[], 0, none⟩).trans ?_
  congr 2
  funext ⟨resp', s'⟩
  cases resp' with
  | forge _ _ => rfl
  | sign _ _ =>
    cases q with
    | zero => rfl
    | succ _ => rfl

end TargetEquiv

/-! ### Main `BF-ROM` Unforgeability Theorems -/

section MainBFROM

variable {F Party G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- **BF-ROM Salted Threshold Signature `EUF-CMA` Reduction.** Against any `P`-bit-fixing
oracle `O` on `Salt x M -> G0` and any static corrupt coalition `I subseteq J` (`J.card =
params.threshold`, `< t = params.threshold + 1` corrupt signers), every adaptive
`q`-partial-signing-query adversary `B` making at most `T` random-oracle queries per round forges
in `saltedThreshExp` with probability at most
`P / |Salt| + 1 / |G0| + ((q + 1) * (2 * T)) * Pr[saltedThreshCDHGame]`. Handles `P = 0`,
`T = 0`, `q = 0`, and `|Salt| = 1` cleanly. -/
public theorem bfrom_saltedThresh_le {P q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedThreshExp params I pair g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card G₀ : ℝ) +
        (((q + 1) * (2 * T) : ℕ) : ℝ) *
          (Game.succProbability (saltedThreshCDHGame params I J hIJ g₀ g₁ q T O B) : ℝ) := by
  by_cases hT : 0 < T
  · have hgame : bfromGame O (saltedThreshExp params I pair g₁ q) B =
        bfromGame O (saltedFdhExp blsPerm q) (threshToFdh params I J hIJ g₁ B) := by
      unfold bfromGame evalAgainstOracle
      refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
      exact eval_saltedThreshExp_eq_fdh params I J hIJ hJ hpair q B H
    rw [hgame, saltedThreshCDHGame_eq_fdhTarget hT params I J hIJ g₀ hg₀ g₁ O B]
    exact bfrom_saltedFdh_le blsPerm O (threshToFdh params I J hIJ g₁ B)
      (isQueryBounded_threshToFdh hT params I J hIJ g₁ hB)
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    simpa only [mul_zero, Nat.cast_zero, zero_mul, add_zero] using
      bfrom_saltedThresh_zero_le params I hpair O hB

private noncomputable def threshKoaToFdh (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g₁ : G₁)
    (B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I) :
    Fˣ × Salt → ProbOracleComp (fun _ : Salt × M => G₀) (M × SaltedFdhSig Salt G₀) :=
  fun (sk, a) => do
    let σ_J ← ProbOracleComp.sample ($ᵗ (J → F))
    let C := Shamir.Feldman.interpCoeffCommitOfShares params g₁ J ((sk : F) • g₁) σ_J
    let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
    let (m, sig) ← B ⟨C, corruptShares, a⟩
    return (m, ⟨sig.salt, sig.elem⟩)

private theorem saltedThreshKoaCDHGame_eq_fdhKoaTarget {P T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I) :
    saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T O B =
      saltedFdhKoaTargetInvertGame (fun s => blsPerm s) T O
        (threshKoaToFdh params I J hIJ g₁ B) := by
  have hQ : 0 < (0 + 1) * T := by simpa using hT
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have : Nonempty (Fin ((0 + 1) * T)) := ⟨⟨0, hQ⟩⟩
  unfold saltedThreshKoaCDHGame saltedFdhKoaTargetInvertGame saltedFdhTargetInvertGame
  rw [dite_eq_left hT, dite_eq_left hQ]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y =>
    congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun H0 => ?_))))
  rw [PMF.bind_comm (PMF.uniformOfFintype (J → F)) (uniformOracle M F)]
  conv_rhs =>
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g₀ hg₀ sk),
      PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (J → F)) (PMF.uniformOfFintype (Fin T))]
  have heqFin : (0 + 1) * T = T := one_mul T
  dsimp only [Function.comp_def]
  conv_rhs =>
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Fin.castOrderIso heqFin.symm).toEquiv,
      PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun idx => ?_)
  dsimp only [Function.comp_def]
  change _ = (saltedFdhSimLoop (fun s => blsPerm s) sk a H0 (scalarTableEquiv g₀ hg₀ sk r) y
    idx.val _ 0 none ⟨[], 0, none⟩).eval
  rw [saltedFdhSimLoop]
  dsimp only [threshKoaToFdh]
  rw [plantOracle_eq g₀ hg₀ sk, bind_assoc, runState_bind, runState_sample, StateT.run_bind,
    StateT.run_lift, bind_assoc, bind_assoc]
  simp only [pure_bind]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun σ_J => ?_)
  rw [bind_assoc, runState_bind, StateT.run_bind, bind_assoc, ProbComp.eval_bind,
    ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ((m, sig), sim') => ?_)
  simp only [pure_bind, runState_pure, StateT.run_pure, ProbComp.eval_pure,
    decide_eq_decide.mpr (blsPerm_eq_iff sk sig.elem y)]

/-- **BF-ROM Salted Threshold Signature Key-Only (`EUF-KOA`) Reduction.** Against any
`P`-bit-fixing oracle `O` on `Salt x M -> G0` and any static corrupt coalition `I subseteq J`
(`J.card = params.threshold`), every `T`-query key-only threshold adversary `B` forges in
`saltedThreshKoaExp` with probability at most
`P / |Salt| + 1 / |G0| + T * Pr[saltedThreshKoaCDHGame]`. Handles `P = 0`, `T = 0`, and
`|Salt| = 1` cleanly. -/
public theorem bfrom_saltedThreshKoa_le {P T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedThreshKoaExp params I pair g₁) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card G₀ : ℝ) +
        (T : ℝ) *
          (Game.succProbability (saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T O B) : ℝ) := by
  have hgame : bfromGame O (saltedThreshKoaExp params I pair g₁) B =
      bfromGame O (saltedFdhKoaExp blsPerm) (threshKoaToFdh params I J hIJ g₁ B) := by
    unfold bfromGame evalAgainstOracle
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    unfold saltedThreshKoaExp saltedFdhKoaExp threshKoaToFdh
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun sk => ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) (PMF.uniformOfFintype Salt)]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [← Shamir.uniformOfFintype_map_restrict_share params J hJ.le (sk : F), PMF.bind_map,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    dsimp only [Function.comp_def]
    rw [Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g₁ hJ.ge (sk : F) r,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun (m, sig) => ?_)
    simp only [run_query, run_pure, ProbComp.eval_pure, PMF.pure_bind,
      Shamir.Feldman.commit_zero, pair_eq_iff_blsPerm_eq hpair sk]
  have hB' : ∀ c, (threshKoaToFdh params I J hIJ g₁ B c).IsQueryBounded T := fun (sk, a) =>
    ((IsQueryBounded.sample ($ᵗ (J → F))).bind (m := T) fun σ_J =>
      ((hB _).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero T).le).mono (Nat.zero_add T).le
  have hmain := bfrom_saltedFdhKoa_le blsPerm O (threshKoaToFdh params I J hIJ g₁ B) hB'
  rw [← hgame] at hmain
  by_cases hT : 0 < T
  · rwa [← saltedThreshKoaCDHGame_eq_fdhKoaTarget hT params I J hIJ g₀ hg₀ g₁ O B] at hmain
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    simpa only [Nat.cast_zero, zero_mul, add_zero] using hmain

end MainBFROM

end Cslib.Crypto.AIROM.SaltedThresholdSig
