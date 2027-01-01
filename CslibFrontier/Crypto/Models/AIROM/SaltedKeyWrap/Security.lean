/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.IntCtxt
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAE
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Reindex
import Mathlib.Tactic.FieldSimp

/-!
# `INT-CTXT`, `IND-CCA`, and `IND$-CPA` Security of Salted SIV Key Wrapping

This module derives concrete `(P, T)`-`BF-ROM`, `(S, T)`-`AI-ROM`, and asymptotic `Negligible`
security bounds for single-`BitString kLen` random-oracle salted SIV key wrapping directly from
`CslibFrontier.Crypto.Models.AIROM.SaltedSIV` at `AD = Unit` and `ivLen = msgLen = kLen`.

All oracle-projection, `BitFixingOracle`-lifting, and game-compilation helpers are kept private;
only the final security theorems are exported.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_intCtxt_le`,
  `Cslib.Crypto.AIROM.airom_saltedKeyWrap_intCtxt_le`,
  `Cslib.Crypto.AIROM.airom_saltedKeyWrap_intCtxt_le_two`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_intCtxt`: `INT-CTXT` bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_indCca_le`,
  `Cslib.Crypto.AIROM.airom_saltedKeyWrap_indCca_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_indCca`: `IND-CCA` (nonce-free DAE) bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_indCpa_le`,
  `Cslib.Crypto.AIROM.airom_saltedKeyWrap_indCpa_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_indCpa`: wrap-only `IND$-CPA` bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedSIV
open scoped NNReal ENNReal Probability

/-! ### Private Single-RO to `SaltedSIV` Oracle Bridge -/

section OracleBridge

variable {Salt K : Type} {kLen : ℕ}

private def kwDomEquiv :
    SaltedKeyWrapDomain Salt K kLen ≃ SivDomain Salt K Unit kLen kLen where
  toFun
    | (a, wk, .inl sk) => (a, wk, .inl ((), sk))
    | (a, wk, .inr siv) => (a, wk, .inr siv)
  invFun
    | (a, wk, .inl (_, sk)) => (a, wk, .inl sk)
    | (a, wk, .inr siv) => (a, wk, .inr siv)
  left_inv
    | (_, _, .inl _) => rfl
    | (_, _, .inr _) => rfl
  right_inv
    | (_, _, .inl ((), _)) => rfl
    | (_, _, .inr _) => rfl

private def kwProjCoord :
    SaltedKeyWrapDomain Salt K kLen → SivCiphertext kLen kLen → BitString kLen
  | (_, _, .inl _), p => p.1
  | (_, _, .inr _), p => p.2

private def kwProjOracle
    (H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen) :
    SaltedKeyWrapDomain Salt K kLen → BitString kLen :=
  fun x => kwProjCoord x (H (kwDomEquiv x))

private def liftBitFixing {P : ℕ}
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P) :
    BitFixingOracle (SivDomain Salt K Unit kLen kLen) (SivCiphertext kLen kLen) P where
  fixed := O.fixed.map kwDomEquiv.toEmbedding
  card_le := (Finset.card_map _).trans_le O.card_le
  vals y :=
    let v := O.vals (kwDomEquiv.symm y)
    (v, v)

private def kwOtherCoord :
    SaltedKeyWrapDomain Salt K kLen → SivCiphertext kLen kLen → BitString kLen
  | (_, _, .inl _), p => p.2
  | (_, _, .inr _), p => p.1

private def kwPairCoord :
    SaltedKeyWrapDomain Salt K kLen → BitString kLen → BitString kLen → SivCiphertext kLen kLen
  | (_, _, .inl _), u, v => (u, v)
  | (_, _, .inr _), u, v => (v, u)

private def kwFiberEquiv [DecidableEq Salt] [DecidableEq K] {P : ℕ}
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (h : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (hagree : ∀ x ∈ O.fixed, h x = O.vals x) :
    {H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen //
      h = kwProjOracle H ∧ ∀ y ∈ (liftBitFixing O).fixed, H y = (liftBitFixing O).vals y} ≃
      ({x : SaltedKeyWrapDomain Salt K kLen // x ∉ O.fixed} → BitString kLen) where
  toFun H x := kwOtherCoord x.val (H.val (kwDomEquiv x.val))
  invFun g :=
    ⟨fun y =>
      let x := kwDomEquiv.symm y
      if hx : x ∈ O.fixed then (O.vals x, O.vals x) else kwPairCoord x (h x) (g ⟨x, hx⟩),
     ⟨funext fun x => by
        dsimp only [kwProjOracle]
        rw [Equiv.symm_apply_apply]
        by_cases hx : x ∈ O.fixed
        · simp only [hx, ↓reduceDIte]
          rcases x with ⟨a, wk, sk | siv⟩ <;> simp [kwProjCoord, hagree _ hx]
        · simp only [hx, ↓reduceDIte]
          rcases x with ⟨a, wk, sk | siv⟩ <;> rfl,
      fun y hy => by
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        simp [liftBitFixing, hx]⟩⟩
  left_inv H := by
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := kwDomEquiv.surjective y
    dsimp only
    rw [Equiv.symm_apply_apply]
    by_cases hx : x ∈ O.fixed
    · simp only [hx, ↓reduceDIte]
      have hmem : kwDomEquiv x ∈ (liftBitFixing O).fixed := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      simpa [liftBitFixing] using (H.property.2 (kwDomEquiv x) hmem).symm
    · simp only [hx, ↓reduceDIte]
      have hproj : h x = kwProjCoord x (H.val (kwDomEquiv x)) := congrFun H.property.1 x
      rw [hproj]
      rcases x with ⟨a, wk, sk | siv⟩ <;> rfl
  right_inv g := by
    funext ⟨x, hx⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    simp only [hx, ↓reduceDIte]
    rcases x with ⟨a, wk, sk | siv⟩ <;> rfl

private theorem liftBitFixing_toPMF_map_kwProjOracle [Fintype Salt] [Fintype K] {P : ℕ}
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P) :
    open scoped Classical in
    (liftBitFixing O).toPMF.map kwProjOracle = O.toPMF := by
  classical
  ext h
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun H _ => by split_ifs <;> simp [PMF.apply_ne_top], toPMF_apply_toReal]
  trans ∑ H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen,
      if h = kwProjOracle H ∧ ∀ y ∈ (liftBitFixing O).fixed, H y = (liftBitFixing O).vals y then
        1 / (Fintype.card (SivCiphertext kLen kLen) : ℝ) ^
          (Fintype.card (SivDomain Salt K Unit kLen kLen) - (liftBitFixing O).fixed.card)
      else 0
  · refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hp : h = kwProjOracle H <;> simp [hp, toPMF_apply_toReal]
  by_cases hagree : ∀ x ∈ O.fixed, h x = O.vals x
  · rw [ite_eq_left hagree, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have hcard_f : (Finset.univ.filter fun H =>
        h = kwProjOracle H ∧ ∀ y ∈ (liftBitFixing O).fixed, H y = (liftBitFixing O).vals y).card =
        Fintype.card (BitString kLen) ^
          (Fintype.card (SaltedKeyWrapDomain Salt K kLen) - O.fixed.card) := by
      have hsub : (Finset.univ.filter fun H =>
          h = kwProjOracle H ∧ ∀ y ∈ (liftBitFixing O).fixed, H y = (liftBitFixing O).vals y).card =
          (Finset.univ : Finset ({x // x ∉ O.fixed} → BitString kLen)).card :=
        Finset.card_bij (fun H hH => kwFiberEquiv O h hagree ⟨H, (Finset.mem_filter.mp hH).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => congrArg Subtype.val ((kwFiberEquiv O h hagree).injective heq))
          (fun g _ => ⟨((kwFiberEquiv O h hagree).symm g).val,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((kwFiberEquiv O h hagree).symm g).property⟩,
            (kwFiberEquiv O h hagree).apply_symm_apply g⟩)
      have hcard_fun (inst : Fintype {x : SaltedKeyWrapDomain Salt K kLen // x ∉ O.fixed}) :
          @Fintype.card ({x // x ∉ O.fixed} → BitString kLen) (@Pi.instFintype _ _ _ inst _) =
            Fintype.card (BitString kLen) ^
              (Finset.univ.filter (· ∉ O.fixed)).card := by
        rw [@Fintype.card_fun _ _ _ inst _]
        congr 1
        convert Fintype.card_subtype (fun x : SaltedKeyWrapDomain Salt K kLen => x ∉ O.fixed)
      rw [hsub, Finset.card_univ, hcard_fun]
      congr 1
      have hsum := Finset.card_union_of_disjoint
        (show Disjoint (Finset.univ.filter (· ∉ O.fixed)) O.fixed by simp [Finset.disjoint_left])
      rw [show Finset.univ.filter (· ∉ O.fixed) ∪ O.fixed = Finset.univ from
        Finset.ext fun x => by by_cases hx : x ∈ O.fixed <;> simp [hx], Finset.card_univ] at hsum
      omega
    rw [hcard_f, Fintype.card_congr kwDomEquiv.symm,
      show (liftBitFixing O).fixed.card = O.fixed.card from Finset.card_map _,
      Fintype.card_prod (BitString kLen) (BitString kLen), Nat.cast_pow, Nat.cast_mul, mul_pow]
    field_simp [show (Fintype.card (BitString kLen) : ℝ) ≠ 0 by
      exact_mod_cast Fintype.card_ne_zero (α := BitString kLen)]
  · rw [ite_eq_right hagree]
    refine Finset.sum_eq_zero fun H _ => ite_eq_right fun ⟨heq, hfix⟩ => hagree fun x hx => ?_
    rw [congrFun heq x, kwProjOracle, hfix (kwDomEquiv x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)]
    rcases x with ⟨a, wk, sk | siv⟩ <;> simp [liftBitFixing, kwProjCoord]

private theorem uniformOracle_map_kwProjOracle [Fintype Salt] [Fintype K] :
    open scoped Classical in
    (uniformOracle (SivDomain Salt K Unit kLen kLen) (SivCiphertext kLen kLen)).map kwProjOracle =
      uniformOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) := by
  classical
  unfold uniformOracle
  rw [← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_uniformOfFintype,
    show kwProjOracle = (fun (g : SaltedKeyWrapDomain Salt K kLen → SivCiphertext kLen kLen) x =>
      kwProjCoord x (g x)) ∘
      (Equiv.piCongrLeft (fun _ => SivCiphertext kLen kLen) kwDomEquiv).symm by
        funext H x
        rfl,
    ← PMF.map_comp, Probability.PMF.pi_map_piCongrLeft_symm, ← Probability.PMF.pi_map]
  congr 1
  funext x
  rcases x with ⟨a, wk, sk | siv⟩
  · exact Probability.PMF.uniformOfFintype_prod_map_fst
  · exact Probability.PMF.uniformOfFintype_prod_map_snd

private def kwSimHandler (x : SaltedKeyWrapDomain Salt K kLen) :
    ProbOracleComp (fun _ : SivDomain Salt K Unit kLen kLen => SivCiphertext kLen kLen)
      (BitString kLen) :=
  kwProjCoord x <$> ProbOracleComp.query (kwDomEquiv x)

private theorem isQueryBounded_kwSimHandler (x : SaltedKeyWrapDomain Salt K kLen) :
    (kwSimHandler x).IsQueryBounded 1 := by
  unfold kwSimHandler
  rw [map_eq_pure_bind]
  exact ((IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem run_simulate_kwSimHandler {α : Type}
    (H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen)
    (p : ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) α) :
    (ProbOracleComp.simulate kwSimHandler p).run (fun y => pure (H y)) =
      p.run (fun x => pure (kwProjOracle H x)) := by
  unfold ProbOracleComp.run
  rw [ProbOracleComp.interpret_simulate]
  refine congrArg (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin f) p) ?_
  funext x
  change (kwSimHandler x).run (fun y => pure (H y)) = pure (kwProjOracle H x)
  rw [kwSimHandler, map_eq_pure_bind, run_bind, run_query, pure_bind, run_pure]
  rfl

end OracleBridge

/-! ### Private `INT-CTXT` Game Equivalence -/

section IntCtxtBridge

variable {Salt K State : Type} {kLen : ℕ}

private noncomputable def toSivIntCtxtOnline
    (B : SaltedKeyWrapIntCtxtOnline Salt K State kLen) :
    Salt × Option (State × SivCiphertext kLen kLen) →
      ProbOracleComp (fun _ : SivDomain Salt K Unit kLen kLen => SivCiphertext kLen kLen)
        (SivIntCtxtAction Unit kLen kLen State) :=
  fun (a, st) => do
    let st' := st.map fun (s, ct) => (s, (WrappedKey.equivProd kLen).symm ct)
    match ← ProbOracleComp.simulate kwSimHandler (B (a, st')) with
    | .wrap sk next => pure (.enc () sk next)
    | .forge ct => pure (.forge () (WrappedKey.equivProd kLen ct))

private noncomputable def toSivIntCtxtAdv {S : ℕ}
    (A : SaltedKeyWrapIntCtxtAdversary Salt K State kLen S) :
    AIROMAdversary (SivDomain Salt K Unit kLen kLen) (SivCiphertext kLen kLen) S
      (Salt × Option (State × SivCiphertext kLen kLen))
      (SivIntCtxtAction Unit kLen kLen State) where
  preprocess H := A.preprocess (kwProjOracle H)
  online σ := toSivIntCtxtOnline (A.online σ)

private theorem isQueryBounded_toSivIntCtxtOnline {T : ℕ}
    {B : SaltedKeyWrapIntCtxtOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (toSivIntCtxtOnline B c).IsQueryBounded T := fun (a, st) => by
  unfold toSivIntCtxtOnline
  refine (((hB (a, _)).simulate isQueryBounded_kwSimHandler).bind (m := 0) fun resp => ?_).mono
    (by omega)
  cases resp <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem run_saltedKeyWrapIntCtxtLoop_eq
    (H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen) (a : Salt) (wk : K)
    (B : SaltedKeyWrapIntCtxtOnline Salt K State kLen) :
    ∀ (qw : ℕ) (log : List (WrappedKey kLen)) (st : Option (State × WrappedKey kLen)),
      (saltedKeyWrapIntCtxtLoop a wk B qw log st).run (fun x => pure (kwProjOracle H x)) =
        (saltedSivIntCtxtLoop a wk (toSivIntCtxtOnline B) qw
          (log.map fun ct => ((), WrappedKey.equivProd kLen ct))
          (st.map fun p => (p.1, WrappedKey.equivProd kLen p.2))).run (fun y => pure (H y))
  | qw, log, st => by
    have hst : (st.map fun p => (p.1, WrappedKey.equivProd kLen p.2)).map
        (fun p => (p.1, (WrappedKey.equivProd kLen).symm p.2)) = st := by
      cases st <;> rfl
    rw [saltedKeyWrapIntCtxtLoop, saltedSivIntCtxtLoop, toSivIntCtxtOnline, run_bind, run_bind,
      run_bind, hst, run_simulate_kwSimHandler, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge ct =>
      have hmem : ((), WrappedKey.equivProd kLen ct) ∈
          log.map (fun w => ((), WrappedKey.equivProd kLen w)) ↔ ct ∈ log := by
        simp [List.mem_map]
      simp only [run_bind, run_pure, pure_bind, run_saltedKeyUnwrapM, run_sivDecM, hmem]
      rfl
    | wrap sk st' =>
      cases qw with
      | zero => simp [run_pure]
      | succ qw' =>
        simp only [run_bind, run_pure, pure_bind, run_saltedKeyWrapM, run_sivEncM]
        have heq := run_saltedKeyWrapIntCtxtLoop_eq H a wk B qw'
          (saltedKeyWrap a wk (kwProjOracle H) sk :: log)
          (some (st', saltedKeyWrap a wk (kwProjOracle H) sk))
        exact heq

private theorem bfromGame_saltedKeyWrapIntCtxt_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P qw : ℕ}
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapIntCtxtOnline Salt K State kLen) :
    bfromGame O (saltedKeyWrapIntCtxtExp qw) B =
      (open scoped Classical in
        bfromGame (liftBitFixing O) (saltedSivIntCtxtExp qw) (toSivIntCtxtOnline B)) := by
  have hpmf :
      (open scoped Classical in (liftBitFixing O).toPMF).map kwProjOracle = O.toPMF :=
    (liftBitFixing_toPMF_map_kwProjOracle O).trans (toPMF_decEq_eq _ _ O)
  classical
  rw [bfromGame_eq, bfromGame_eq, evalAgainstOracle, evalAgainstOracle, ← hpmf, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H => congrArg ProbComp.eval ?_)
  unfold saltedKeyWrapIntCtxtExp saltedSivIntCtxtExp
  simp only [run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun wk =>
    run_saltedKeyWrapIntCtxtLoop_eq H a wk B qw [] none))

private theorem airomGame_saltedKeyWrapIntCtxt_eq [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Nonempty K] {S qw : ℕ}
    (A : SaltedKeyWrapIntCtxtAdversary Salt K State kLen S) :
    saltedKeyWrapIntCtxtGame qw A = saltedSivIntCtxtGame qw (toSivIntCtxtAdv A) := by
  classical
  rw [saltedKeyWrapIntCtxtGame, saltedSivIntCtxtGame, airomGame, airomGame,
    ← uniformOracle_map_kwProjOracle (Salt := Salt) (K := K) (kLen := kLen), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H => congrArg ProbComp.eval ?_)
  unfold saltedKeyWrapIntCtxtExp saltedSivIntCtxtExp toSivIntCtxtAdv
  simp only [run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun wk =>
    run_saltedKeyWrapIntCtxtLoop_eq H a wk (A.online (A.preprocess (kwProjOracle H))) qw [] none))

end IntCtxtBridge

/-! ### Private `IND-CCA` / `IND$-CPA` Game Equivalence -/

section CcaBridge

variable {Salt K State : Type} {kLen : ℕ}

private def replyOfSiv : SivMraeReply kLen kLen → SaltedKeyWrapReply kLen
  | .enc ct => .wrap ((WrappedKey.equivProd kLen).symm ct)
  | .dec res => .unwrap res

private def replyToSiv : SaltedKeyWrapReply kLen → SivMraeReply kLen kLen
  | .wrap ct => .enc (WrappedKey.equivProd kLen ct)
  | .unwrap res => .dec res

private noncomputable def toSivMraeOnline (B : SaltedKeyWrapOnline Salt K State kLen)
    (input : Salt × Option (State × SivMraeReply kLen kLen)) :
    ProbOracleComp (fun _ : SivDomain Salt K Unit kLen kLen => SivCiphertext kLen kLen)
      (SivMraeAction Unit kLen kLen State) := do
  let st' := input.2.map fun (s, r) => (s, replyOfSiv r)
  match ← ProbOracleComp.simulate kwSimHandler (B (input.1, st')) with
  | .done b => pure (.done b)
  | .query (.wrap sk) next => pure (.query (.enc () sk) next)
  | .query (.unwrap ct) next => pure (.query (.dec () (WrappedKey.equivProd kLen ct)) next)

private theorem toSivMraeOnline_apply (B : SaltedKeyWrapOnline Salt K State kLen)
    (a : Salt) (st : Option (State × SivMraeReply kLen kLen)) :
    toSivMraeOnline B (a, st) =
      (ProbOracleComp.simulate kwSimHandler
        (B (a, st.map fun (s, r) => (s, replyOfSiv r)))) >>= fun
        | .done b => pure (.done b)
        | .query (.wrap sk) next => pure (.query (.enc () sk) next)
        | .query (.unwrap ct) next =>
          pure (.query (.dec () (WrappedKey.equivProd kLen ct)) next) := rfl

private noncomputable def toSivMraeAdv {S : ℕ}
    (A : SaltedKeyWrapAdversary Salt K State kLen S) :
    AIROMAdversary (SivDomain Salt K Unit kLen kLen) (SivCiphertext kLen kLen) S
      (Salt × Option (State × SivMraeReply kLen kLen))
      (SivMraeAction Unit kLen kLen State) where
  preprocess H := A.preprocess (kwProjOracle H)
  online σ := toSivMraeOnline (A.online σ)

private def embedSaltedKeyWrapCpaAdv {S : ℕ}
    (A : SaltedKeyWrapCpaAdversary Salt K State kLen S) :
    SaltedKeyWrapAdversary Salt K State kLen S where
  preprocess := A.preprocess
  online σ := embedSaltedKeyWrapCpaOnline (A.online σ)

private theorem isQueryBounded_toSivMraeOnline {T : ℕ}
    {B : SaltedKeyWrapOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (toSivMraeOnline B c).IsQueryBounded T := fun (a, st) => by
  unfold toSivMraeOnline
  refine (((hB (a, _)).simulate isQueryBounded_kwSimHandler).bind (m := 0) fun resp => ?_).mono
    (by omega)
  cases resp with
  | done _ => exact OracleComp.IsCostBounded.pure _ 0
  | query q _ => cases q <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem run_saltedKeyWrapCcaRealLoop_eq
    (H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen) (a : Salt) (wk : K)
    (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (qw qu : ℕ) (seen : List (BitString kLen)) (log : List (WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      (saltedKeyWrapCcaRealLoop a wk B qw qu seen log st).run (fun x => pure (kwProjOracle H x)) =
        (saltedSivMraeRealLoop a wk (toSivMraeOnline B) qw qu
          (seen.map fun sk => ((), sk))
          (log.map fun ct => ((), WrappedKey.equivProd kLen ct))
          (st.map fun p => (p.1, replyToSiv p.2))).run (fun y => pure (H y))
  | qw, qu, seen, log, st => by
    have hst :
        (st.map fun p => (p.1, replyToSiv p.2)).map (fun p => (p.1, replyOfSiv p.2)) = st := by
      rcases st with _ | ⟨s, r | r⟩ <;> rfl
    rw [saltedKeyWrapCcaRealLoop, saltedSivMraeRealLoop.eq_def]
    dsimp only
    rw [toSivMraeOnline_apply, run_bind, run_bind, run_bind, hst, run_simulate_kwSimHandler,
      bind_assoc]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => simp [run_pure]
    | query q st' => cases q with
      | wrap sk => cases qw with
        | zero => simp [run_pure]
        | succ qw' =>
          have hmem : ((), sk) ∈ seen.map (fun s => ((), s)) ↔ sk ∈ seen := by simp
          simp only [run_pure, pure_bind, hmem]
          split_ifs
          · simp [run_pure]
          · simp only [run_bind, run_saltedKeyWrapM, run_sivEncM, pure_bind]
            exact run_saltedKeyWrapCcaRealLoop_eq H a wk B qw' qu (sk :: seen)
              (saltedKeyWrap a wk (kwProjOracle H) sk :: log)
              (some (st', .wrap (saltedKeyWrap a wk (kwProjOracle H) sk)))
      | unwrap ct => cases qu with
        | zero => simp [run_pure]
        | succ qu' =>
          have hmem : ((), WrappedKey.equivProd kLen ct) ∈
              log.map (fun w => ((), WrappedKey.equivProd kLen w)) ↔ ct ∈ log := by
            simp [List.mem_map]
          simp only [run_pure, pure_bind, hmem]
          split_ifs
          · simp [run_pure]
          · simp only [run_bind, run_saltedKeyUnwrapM, run_sivDecM, pure_bind]
            exact run_saltedKeyWrapCcaRealLoop_eq H a wk B qw qu' seen log
              (some (st', .unwrap (saltedKeyUnwrap a wk (kwProjOracle H) ct)))
termination_by qw qu => qw + qu

private theorem eval_saltedKeyWrapCcaIdealLoop_eq
    (H : SivDomain Salt K Unit kLen kLen → SivCiphertext kLen kLen) (a : Salt)
    (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (qw qu : ℕ) (seen : List (BitString kLen)) (log : List (WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      ProbComp.eval ((saltedKeyWrapCcaIdealLoop a B qw qu seen log st).run
          fun x => pure (kwProjOracle H x)) =
        ProbComp.eval ((saltedSivMraeIdealLoop a (toSivMraeOnline B) qw qu
          (seen.map fun sk => ((), sk))
          (log.map fun ct => ((), WrappedKey.equivProd kLen ct))
          (st.map fun p => (p.1, replyToSiv p.2))).run (fun y => pure (H y)))
  | qw, qu, seen, log, st => by
    have hst :
        (st.map fun p => (p.1, replyToSiv p.2)).map (fun p => (p.1, replyOfSiv p.2)) = st := by
      rcases st with _ | ⟨s, r | r⟩ <;> rfl
    rw [saltedKeyWrapCcaIdealLoop, saltedSivMraeIdealLoop.eq_def]
    dsimp only
    rw [toSivMraeOnline_apply, run_bind, run_bind, run_bind, hst, run_simulate_kwSimHandler,
      bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | done b => simp [run_pure]
    | query q st' => cases q with
      | wrap sk => cases qw with
        | zero => simp [run_pure]
        | succ qw' =>
          have hmem : ((), sk) ∈ seen.map (fun s => ((), s)) ↔ sk ∈ seen := by simp
          simp only [run_pure, pure_bind, hmem]
          split_ifs
          · simp [run_pure]
          · simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
            exact Probability.PMF.uniformOfFintype_bind_bijective
              (WrappedKey.equivProd kLen).bijective fun ct =>
                eval_saltedKeyWrapCcaIdealLoop_eq H a B qw' qu (sk :: seen) (ct :: log)
                  (some (st', .wrap ct))
      | unwrap ct => cases qu with
        | zero => simp [run_pure]
        | succ qu' =>
          have hmem : ((), WrappedKey.equivProd kLen ct) ∈
              log.map (fun w => ((), WrappedKey.equivProd kLen w)) ↔ ct ∈ log := by
            simp [List.mem_map]
          simp only [run_pure, pure_bind, hmem]
          split_ifs
          · simp [run_pure]
          · exact eval_saltedKeyWrapCcaIdealLoop_eq H a B qw qu' seen log
              (some (st', .unwrap none))
termination_by qw qu => qw + qu

private theorem bfromGame_saltedKeyWrapCcaReal_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P qw qu : ℕ}
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapOnline Salt K State kLen) :
    bfromGame O (saltedKeyWrapCcaRealExp qw qu) B =
      (open scoped Classical in
        bfromGame (liftBitFixing O) (saltedSivMraeRealExp qw qu) (toSivMraeOnline B)) := by
  have hpmf :
      (open scoped Classical in (liftBitFixing O).toPMF).map kwProjOracle = O.toPMF :=
    (liftBitFixing_toPMF_map_kwProjOracle O).trans (toPMF_decEq_eq _ _ O)
  classical
  rw [bfromGame_eq, bfromGame_eq, evalAgainstOracle, evalAgainstOracle, ← hpmf, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H => congrArg ProbComp.eval ?_)
  unfold saltedKeyWrapCcaRealExp saltedSivMraeRealExp
  simp only [run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun wk =>
    run_saltedKeyWrapCcaRealLoop_eq H a wk B qw qu [] [] none))

private theorem bfromGame_saltedKeyWrapCcaIdeal_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [DecidableEq K] {P qw qu : ℕ}
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapOnline Salt K State kLen) :
    bfromGame O (saltedKeyWrapCcaIdealExp qw qu) B =
      (open scoped Classical in
        bfromGame (liftBitFixing O)
          (saltedSivMraeIdealExp (K := K) qw qu) (toSivMraeOnline B)) := by
  have hpmf :
      (open scoped Classical in (liftBitFixing O).toPMF).map kwProjOracle = O.toPMF :=
    (liftBitFixing_toPMF_map_kwProjOracle O).trans (toPMF_decEq_eq _ _ O)
  classical
  rw [bfromGame_eq, bfromGame_eq, evalAgainstOracle, evalAgainstOracle, ← hpmf, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  unfold saltedKeyWrapCcaIdealExp saltedSivMraeIdealExp
  simp only [run_bind, run_sample, ProbComp.eval_bind]
  exact congrArg (PMF.bind _) (funext fun a =>
    eval_saltedKeyWrapCcaIdealLoop_eq H a B qw qu [] [] none)

private theorem airomGame_saltedKeyWrapCcaReal_eq [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Nonempty K] {S qw qu : ℕ}
    (A : SaltedKeyWrapAdversary Salt K State kLen S) :
    saltedKeyWrapCcaRealGame qw qu A = saltedSivMraeRealGame qw qu (toSivMraeAdv A) := by
  classical
  rw [saltedKeyWrapCcaRealGame, saltedSivMraeRealGame, airomGame, airomGame,
    ← uniformOracle_map_kwProjOracle (Salt := Salt) (K := K) (kLen := kLen), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H => congrArg ProbComp.eval ?_)
  unfold saltedKeyWrapCcaRealExp saltedSivMraeRealExp toSivMraeAdv
  simp only [run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun wk =>
    run_saltedKeyWrapCcaRealLoop_eq H a wk (A.online (A.preprocess (kwProjOracle H))) qw qu [] []
      none))

private theorem airomGame_saltedKeyWrapCcaIdeal_eq [Fintype Salt] [Nonempty Salt] [Fintype K]
    {S qw qu : ℕ} (A : SaltedKeyWrapAdversary Salt K State kLen S) :
    saltedKeyWrapCcaIdealGame qw qu A = saltedSivMraeIdealGame qw qu (toSivMraeAdv A) := by
  classical
  rw [saltedKeyWrapCcaIdealGame, saltedSivMraeIdealGame, airomGame, airomGame,
    ← uniformOracle_map_kwProjOracle (Salt := Salt) (K := K) (kLen := kLen), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  unfold saltedKeyWrapCcaIdealExp saltedSivMraeIdealExp toSivMraeAdv
  simp only [run_bind, run_sample, ProbComp.eval_bind]
  exact congrArg (PMF.bind _) (funext fun a =>
    eval_saltedKeyWrapCcaIdealLoop_eq H a (A.online (A.preprocess (kwProjOracle H))) qw qu [] []
      none)

end CcaBridge

/-! ### Main `INT-CTXT` Security Theorems -/

/-- **BF-ROM Salted Key-Wrap `INT-CTXT` Bound.** Derived directly from
`SaltedSIV.bfrom_saltedSivIntCtxt_le`; valid for all `P, qw, T : Nat`. -/
public theorem bfrom_saltedKeyWrap_intCtxt_le {Salt K State : Type} {kLen P qw T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapIntCtxtOnline Salt K State kLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp qw) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qw + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (2 : ℝ) ^ kLen := by
  rw [bfromGame_saltedKeyWrapIntCtxt_eq O B]
  exact bfrom_saltedSivIntCtxt_le (q := qw) (liftBitFixing O) (toSivIntCtxtOnline B)
    (isQueryBounded_toSivIntCtxtOnline hB)

/-- **AI-ROM Salted Key-Wrap `INT-CTXT` Bound.** Valid for all `1 <= P` and arbitrary
`slack : Real`. -/
public theorem airom_saltedKeyWrap_intCtxt_le {Salt K State : Type} {kLen S qw T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapIntCtxtAdversary Salt K State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedKeyWrapIntCtxtGame qw A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((qw + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((qw + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (2 : ℝ) ^ kLen) +
        (2 : ℝ) ^ (-slack) := by
  rw [airomGame_saltedKeyWrapIntCtxt_eq]
  exact airom_saltedSivIntCtxt_le (toSivIntCtxtAdv A)
    (AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_toSivIntCtxtOnline (hA.online_bounded σ)) hP slack

/-- **AI-ROM Salted Key-Wrap `INT-CTXT` Bound in the Standard Regime
`(S + slack) * (qw + 1) * (T + 2) <= P`.** -/
public theorem airom_saltedKeyWrap_intCtxt_le_two {Salt K State : Type} {kLen S qw T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapIntCtxtAdversary Salt K State kLen S)
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * (((qw + 1) * (T + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedKeyWrapIntCtxtGame qw A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((qw + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (2 : ℝ) ^ kLen) +
        (2 : ℝ) ^ (-slack) := by
  rw [airomGame_saltedKeyWrapIntCtxt_eq]
  exact airom_saltedSivIntCtxt_le_two (toSivIntCtxtAdv A)
    (AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_toSivIntCtxtOnline (hA.online_bounded σ)) slack hregime

/-- **Asymptotic `AI-ROM` Salted Key-Wrap `INT-CTXT` Security.** Needs no polynomial bound on
`S` beyond `S lam * 2 ^ lam <= |Salt lam| * |K lam|`. -/
public theorem negligible_airom_saltedKeyWrap_intCtxt
    {Salt K State : ℕ → Type} {kLen S qw T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    (hqw : PolynomiallyBounded qw) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ kLen lam)
    (A : ∀ lam, SaltedKeyWrapIntCtxtAdversary (Salt lam) (K lam) (State lam) (kLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability (saltedKeyWrapIntCtxtGame (qw lam) (A lam))) := by
  simp_rw [airomGame_saltedKeyWrapIntCtxt_eq]
  exact negligible_airom_saltedSivIntCtxt (AD := fun _ => Unit) hqw hT hSK hK hLen
    (fun lam => toSivIntCtxtAdv (A lam))
    (hA.mono fun _ hAn => AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_toSivIntCtxtOnline (hAn.online_bounded σ))

/-! ### Main `IND-CCA` (DAE) Security Theorems -/

/-- **BF-ROM Salted Key-Wrap `IND-CCA` Bound.** Derived directly from
`SaltedSIV.bfrom_saltedSivMrae_le`; valid for all `P, qw, qu, T : Nat`. -/
public theorem bfrom_saltedKeyWrap_indCca_le {Salt K State : Type} {kLen P qw qu T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapOnline Salt K State kLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp qw qu) B)
      (bfromGame O (saltedKeyWrapCcaIdealExp qw qu) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qw + qu + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qw : ℝ) * ((qw : ℝ) - 1)) / (2 * (2 : ℝ) ^ kLen) +
        (qu : ℝ) / (2 : ℝ) ^ kLen := by
  rw [bfromGame_saltedKeyWrapCcaReal_eq O B, bfromGame_saltedKeyWrapCcaIdeal_eq O B]
  exact bfrom_saltedSivMrae_le (qe := qw) (qd := qu) (liftBitFixing O) (toSivMraeOnline B)
    (isQueryBounded_toSivMraeOnline hB)

/-- **AI-ROM Salted Key-Wrap `IND-CCA` Bound.** Valid for all `1 <= P` and `0 <= slack`. -/
public theorem airom_saltedKeyWrap_indCca_le {Salt K State : Type} {kLen S qw qu T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapAdversary Salt K State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 ≤ slack) :
    (Game.advantage (saltedKeyWrapCcaRealGame qw qu A)
      (saltedKeyWrapCcaIdealGame qw qu A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qw + qu + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qw : ℝ) * ((qw : ℝ) - 1)) / (2 * (2 : ℝ) ^ kLen) +
        (qu : ℝ) / (2 : ℝ) ^ kLen +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qw + qu + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  rw [airomGame_saltedKeyWrapCcaReal_eq, airomGame_saltedKeyWrapCcaIdeal_eq]
  exact airom_saltedSivMrae_le (toSivMraeAdv A)
    (AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_toSivMraeOnline (hA.online_bounded σ)) hP hslack

/-- **Asymptotic `AI-ROM` Salted Key-Wrap `IND-CCA` Security.** Needs no polynomial bound on `S`
beyond `S lam * 2 ^ lam <= |Salt lam| * |K lam|`. -/
public theorem negligible_airom_saltedKeyWrap_indCca
    {Salt K State : ℕ → Type} {kLen S qw qu T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    (hqw : PolynomiallyBounded qw) (hqu : PolynomiallyBounded qu) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ kLen lam)
    (A : ∀ lam, SaltedKeyWrapAdversary (Salt lam) (K lam) (State lam) (kLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedKeyWrapCcaRealGame (qw lam) (qu lam) (A lam))
        (saltedKeyWrapCcaIdealGame (qw lam) (qu lam) (A lam))) := by
  simp_rw [airomGame_saltedKeyWrapCcaReal_eq, airomGame_saltedKeyWrapCcaIdeal_eq]
  exact negligible_airom_saltedSivMrae (AD := fun _ => Unit) hqw hqu hT hSK hK hLen
    (fun lam => toSivMraeAdv (A lam))
    (hA.mono fun _ hAn => AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_toSivMraeOnline (hAn.online_bounded σ))

/-! ### Main Wrap-Only `IND$-CPA` Security Theorems (`qu = 0`) -/

/-- **BF-ROM Salted Key-Wrap `IND$-CPA` Bound.** Specialization of `bfrom_saltedKeyWrap_indCca_le`
at `qu = 0`; valid for all `P, qw, T : Nat`. -/
public theorem bfrom_saltedKeyWrap_indCpa_le {Salt K State : Type} {kLen P qw T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapCpaOnline Salt K State kLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKeyWrapCpaRealExp qw) B)
      (bfromGame O (saltedKeyWrapCpaIdealExp qw) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qw + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qw : ℝ) * ((qw : ℝ) - 1)) / (2 * (2 : ℝ) ^ kLen) := by
  change (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp qw 0)
        (embedSaltedKeyWrapCpaOnline B))
      (bfromGame O (saltedKeyWrapCcaIdealExp qw 0) (embedSaltedKeyWrapCpaOnline B)) : ℝ) ≤ _
  simpa using bfrom_saltedKeyWrap_indCca_le (qu := 0) O (embedSaltedKeyWrapCpaOnline B)
    (isQueryBounded_embedSaltedKeyWrapCpaOnline hB)

/-- **AI-ROM Salted Key-Wrap `IND$-CPA` Bound.** Valid for all `1 <= P` and `0 <= slack`. -/
public theorem airom_saltedKeyWrap_indCpa_le {Salt K State : Type} {kLen S qw T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapCpaAdversary Salt K State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 ≤ slack) :
    (Game.advantage (saltedKeyWrapCpaRealGame qw A)
      (saltedKeyWrapCpaIdealGame qw A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qw + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qw : ℝ) * ((qw : ℝ) - 1)) / (2 * (2 : ℝ) ^ kLen) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qw + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  change (Game.advantage (saltedKeyWrapCcaRealGame qw 0 (embedSaltedKeyWrapCpaAdv A))
      (saltedKeyWrapCcaIdealGame qw 0 (embedSaltedKeyWrapCpaAdv A)) : ℝ) ≤ _
  simpa using airom_saltedKeyWrap_indCca_le (qu := 0) (embedSaltedKeyWrapCpaAdv A)
    (AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_embedSaltedKeyWrapCpaOnline (hA.online_bounded σ)) hP hslack

/-- **Asymptotic `AI-ROM` Salted Key-Wrap `IND$-CPA` Security.** Needs no polynomial bound on `S`
beyond `S lam * 2 ^ lam <= |Salt lam| * |K lam|`. -/
public theorem negligible_airom_saltedKeyWrap_indCpa
    {Salt K State : ℕ → Type} {kLen S qw T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    (hqw : PolynomiallyBounded qw) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ kLen lam)
    (A : ∀ lam, SaltedKeyWrapCpaAdversary (Salt lam) (K lam) (State lam) (kLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedKeyWrapCpaRealGame (qw lam) (A lam))
        (saltedKeyWrapCpaIdealGame (qw lam) (A lam))) :=
  negligible_airom_saltedKeyWrap_indCca hqw (PolynomiallyBounded.const 0) hT hSK hK hLen
    (fun lam => embedSaltedKeyWrapCpaAdv (A lam))
    (hA.mono fun _ hAn => AIROMAdversary.isQueryBounded_of_forall fun σ =>
      isQueryBounded_embedSaltedKeyWrapCpaOnline (hAn.online_bounded σ))

end Cslib.Crypto.AIROM
