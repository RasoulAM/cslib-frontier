/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Push-semantics (`UC.TypedPush`) realization of Diffie–Hellman key exchange

Lifts single-session sampled-setup Diffie–Hellman key exchange (`dhReal` vs. `fkeGroup`) into
`TypedPush.ucTypedPushSystem`. Original formalization for fixed `Fin 2` static corruption and
embedded pull wrappers (`ucAdvComp`, `ucEnvComp`), not arbitrary native push components; no
equivalence with Canetti's ITM UC model [Canetti2020] is claimed.

* **Scheduler fuel & sampling:** Private coins run inside one activation, so `dhSim F` makes `≤ 3`
  external queries (`1` status + `≤ 2` backdoor flushes) giving ideal fuel
  `ucPullBridgeFuel bZ (3 * tA)`. Both `dhReal_isBounded` and
  `isQueryBounded_run_fkeGroup_dhSim_typedPush` bound `F.order d` only on `(gen κ).eval.support`
  (no global uniform `orderBits` across `F.Desc`).
* **Asymptotic DDH & sharpness:** Under `PrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` and
  uniform strict-PPT auxiliary samplers, `dh_typedPush_dummy_close_of_ddh` handles `dummyAdversary`,
  `dh_typedPush_execCut_dummy_close_of_ddh` lifts `dhExecCutSource`, and `dh_typedPush_close_of_ddh`
  inherits `dhSource`. `dhCorruptReleaseEnv` (`C = {0}`) gives advantage `1` for
  `ucPullBridgeFuel (m + 1) 1 ≤ fuel ≤ 4 + 8 * m` (refuting `tS = 2` at `m = 2`, `fuel = 19`).

## Main definitions and results

* `dhCorruptReleaseEnv`, `isExtQueryBounded_dhSim`, `dhReal_isBounded`,
  `isQueryBounded_run_dhReal_typedPush`, `isQueryBounded_run_fkeGroup_dhSim_typedPush`,
  `dh_typedPush_none_eq_zero`, `closeTo_run_dh_typedPush`, `eval_run_dh_typedPush_eq_of_nonempty`,
  `dh_typedPush_close_of_ddh`, `dh_typedPush_dummy_close_of_ddh`,
  `dh_typedPush_execCut_dummy_close_of_ddh`, `eval_run_fkeGroup_dhSim_corruptRelease_timeout`,
  `advantage_dh_typedPush_corruptRelease_eq_one`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023], §10.5.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §§3.1.2, 4 (context only).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open TypedPush (ucTypedPushSystem ucPullBridgeFuel extBounded_of_total)
open scoped ENNReal NNReal

/-! ### 1. External-query bounds (private coin draws uncharged) -/

section ExternalQueries

/-- Every activation of `dhSim F κ C` makes at most `3` external queries (`1` status query and `≤ 2`
backdoor flushes), with no `orderBits` bound since `dhResolveExps` uses only private coins. -/
theorem isExtQueryBounded_dhSim (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2)) :
    (dhSim F κ C).IsExtQueryBounded 3 := fun q s => by
  rcases q with _ | (⟨⟩ | a)
  · exact OracleComp.IsCostBounded.pure _ 3
  · exact ((ProbOracleComp.IsQueryBounded.query _).bind fun r => by
      cases r <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono
      (show 1 + (0 + 2) ≤ 3 by omega)
    cases r with
    | inl _ => exact OracleComp.IsCostBounded.pure _ _
    | inr st =>
      refine (ProbOracleComp.IsQueryBounded.sample (dhResolveExps F κ st.desc s.exps)).bind
        fun e => ?_
      refine ((extBounded_of_total (isQueryBounded_queryNetAll _)).mono ?_).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0
      simpa only [List.length_map] using dhFlushBackdoor_length_le F C st.desc e _

end ExternalQueries

/-! ### 2. Total-call bounds and reachable-run sampling budgets -/

section SamplingBudgets

variable (F : DecodablePrimeOrderGroupFamily) {gen : ℕ → ProbComp F.Desc} {κ qGen orderBits : ℕ}

/-- Total-call budget for `dhReal F gen κ C`: `qGen + 2 * (κ + orderBits)` calls at initialization
(bounding `F.order d` only on `(gen κ).eval.support`) and `0` calls per activation. -/
theorem dhReal_isBounded (hgen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d ∈ (gen κ).eval.support, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (C : Finset (Fin 2)) :
    (dhReal F gen κ C).IsBounded (qGen + 2 * (κ + orderBits)) := by
  refine ⟨?_, fun q ⟨sD, sA⟩ => ?_⟩
  · change OracleComp.IsQueryBounded (pure ({ secParam := κ } : DuplexState) >>= fun sA =>
      (dhProtocol F gen κ C).init >>= fun sD => pure (sD, sA)) _
    rw [pure_bind]
    have hinit : (dhProtocol F gen κ C).init.IsQueryBounded (qGen + 2 * (κ + orderBits)) :=
      hgen.bind_on_support fun d hd => by
        have h0 := (F.sampleExp_isQueryBounded κ d).mono
          (Nat.add_le_add_left (hord d ((ProbComp.support_eval _).symm ▸ hd)) κ)
        exact (h0.bind fun _ => h0.bind fun _ => .pure _ 0).mono (by omega)
    exact (hinit.bind fun _ => .pure _ 0).mono (Nat.add_zero _).le
  · have hdup := isBounded_routeCorrupt C
      (⟨.pure _ 0, fun q' _ => by rcases q' with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩ :
        ((fauthDuplex fun _ _ => true).toProtocol κ C).IsBounded 0)
    refine ((OracleComp.isCostBounded_map_iff _ _ 0).mpr
      (OracleComp.IsCostBounded.run_interpret (cost := Sum.elim (fun _ => 1) (fun _ => 0))
        (fun q' s' => ?_) ?_ sA)).mono (Nat.zero_le _)
    · rcases q' with k | q'
      · change OracleComp.IsQueryBounded
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') 1
        rw [StateT.run_lift, bind_pure_comp]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_unifFin k))
      · exact hdup.2 q' s'
    · rcases q with ⟨i, x⟩ | (⟨⟩ | _)
      · dsimp only [hybridWrap, dhProtocol, StateT.run]
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · exact .pure _ 0
        · cases x with
          | params => exact .pure _ 0
          | key =>
            cases sD.started i <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ =>
                (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0
            · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0
      · exact .pure _ 0
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr _))

private theorem fkeGroup_isBounded (hgen : (gen κ).IsQueryBounded qGen) (C : Finset (Fin 2)) :
    ((fkeGroup F gen).toProtocol κ C).IsBounded (qGen + 1) := by
  refine ⟨hgen.bind fun d => ?_, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  by_cases hC : C = ∅ <;> simp only [hC, ↓reduceIte, uniformKey, bind_pure_comp, Functor.map_map]
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbComp.isQueryBounded_uniform (ZMod (F.order d)))
  · exact .pure _ 1

variable {AdvQ AdvR : Type}
  {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
  {tA tZ : ℕ} {z : List Bool}

/-- Reachable-run sampling budget for the embedded real-world DHKE push system at any `fuel : ℕ`
(including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_dhReal_typedPush (hgen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d ∈ (gen κ).eval.support, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A C Z κ) z fuel).IsQueryBounded
      (tA + (qGen + 2 * (κ + orderBits)) + fuel * max tZ (max tA (qGen + 2 * (κ + orderBits)))) :=
  TypedPush.isQueryBounded_run_ucTypedPushSystem (dhReal_isBounded F hgen hord C) hA hZ fuel

private inductive GoodBounded {F : DecodablePrimeOrderGroupFamily} (R : KeGroupNetR F → Prop)
    {α : Type} : ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) α → ℕ → Prop
  | pure a n : GoodBounded R (.pure a) n
  | sample k {c} n : (∀ a, GoodBounded R (c a) n) → GoodBounded R (.liftBind (.inl k) c) (n + 1)
  | query q {c} n : (∀ r, R r → GoodBounded R (c r) n) →
      GoodBounded R (.liftBind (.inr q) c) (n + 1)

private theorem GoodBounded.mono {F : DecodablePrimeOrderGroupFamily} {R : KeGroupNetR F → Prop}
    {α} {p : ProbOracleComp _ α} {n m} (h : GoodBounded R p n) (hle : n ≤ m) :
    GoodBounded R p m := by
  induction h generalizing m with
  | pure a _ => exact .pure a m
  | sample k _ _ ih =>
    cases m with | zero => omega | succ m => exact .sample k m fun a => ih a (by omega)
  | query q _ _ ih =>
    cases m with | zero => omega | succ m => exact .query q m fun r hr => ih r hr (by omega)
private theorem GoodBounded.of_total {F : DecodablePrimeOrderGroupFamily} {R : KeGroupNetR F → Prop}
    {α} {p : ProbOracleComp _ α} {n} (h : OracleComp.IsQueryBounded p n) : GoodBounded R p n := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q _ n _ ih =>
    cases q with | inl k => exact .sample k n ih | inr q => exact .query q n fun r _ => ih r
private theorem GoodBounded.bind {F : DecodablePrimeOrderGroupFamily} {R : KeGroupNetR F → Prop}
    {α β} {p : ProbOracleComp _ α} {k : α → ProbOracleComp _ β} {n m} (hp : GoodBounded R p n)
    (hk : ∀ a, GoodBounded R (k a) m) : GoodBounded R (p >>= k) (n + m) := by
  induction hp with
  | pure a _ => exact (hk a).mono (Nat.le_add_left m _)
  | sample j _ _ ih => exact Nat.succ_add _ _ ▸ .sample j _ ih
  | query q _ _ ih => exact Nat.succ_add _ _ ▸ .query q _ ih
private theorem GoodBounded.advance_spec {F : DecodablePrimeOrderGroupFamily}
    {R : KeGroupNetR F → Prop} {α} {p : ProbOracleComp _ α} {n} (h : GoodBounded R p n) :
    (advance p).IsQueryBounded n ∧
      ∀ cs ∈ (advance p).eval.support, ∀ q c, cs = .wait q c → ∀ r, R r →
        GoodBounded R (c r) n := by
  induction h with
  | pure a n => exact ⟨.pure _ n, fun cs hcs _ _ hc => by
      cases ((PMF.mem_support_pure_iff (a := CompStep.done a) (a' := cs)).mp hcs).symm.trans hc⟩
  | sample k m _ ih =>
    refine ⟨((ProbComp.isQueryBounded_unifFin k).bind fun a => (ih a).1).mono (by omega),
      fun cs hcs q' c' hw r hr => ?_⟩
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp
      (ProbComp.eval_bind (ProbComp.unifFin k) _ ▸ hcs)
    exact ((ih a).2 cs ha q' c' hw r hr).mono (Nat.le_succ m)
  | query q m h _ => exact ⟨.pure _ _, fun cs hcs _ _ hw r hr => by
      cases ((PMF.mem_support_pure_iff (a := CompStep.wait q _) (a' := cs)).mp hcs).symm.trans hw
      exact (h r hr).mono (Nat.le_succ m)⟩

private theorem goodBounded_compSim_dhSim (hA : (A κ C).IsBounded tA) (q : AdvQ)
    (s : (compSim (dhSim F) A κ C).State) :
    GoodBounded (fun r : KeGroupNetR F =>
        ∀ st, r = .inr st → (Encoding.encNat (F.order st.desc)).length ≤ orderBits)
      (((compSim (dhSim F) A κ C).handle q).run s)
      (ucCompSimBound (2 * (κ + orderBits) + 3) tA) := by
  let R : KeGroupNetR F → Prop := fun r =>
    ∀ st, r = .inr st → (Encoding.encNat (F.order st.desc)).length ≤ orderBits
  let d := 2 * (κ + orderBits) + 3
  have hdh (q' : DhRealQ) (sS : DhSimState) :
      GoodBounded R (((dhSim F κ C).handle q').run sS) d := by
    rcases q' with _ | (⟨⟩ | a)
    · exact .pure _ _
    · exact (GoodBounded.query (.inr .status) 0 fun r _ => by cases r <;> exact .pure _ 0).mono
        (by omega)
    · refine (GoodBounded.query (.inr .status) (2 * (κ + orderBits) + 2) fun r hr => ?_).mono
        (by omega)
      cases r with
      | inl _ => exact .pure _ _
      | inr st =>
        have hres : (dhResolveExps F κ st.desc sS.exps).IsQueryBounded (2 * (κ + orderBits)) :=
          match sS.exps with
          | some _ => .pure _ _
          | none =>
            let h0 := (F.sampleExp_isQueryBounded κ st.desc).mono
              (Nat.add_le_add_left (hr st rfl) κ)
            (h0.bind fun _ => h0.bind fun _ => .pure _ 0).mono (by omega)
        refine (GoodBounded.of_total (Machine.isQueryBounded_sample hres)).bind fun e =>
          (GoodBounded.of_total ((isQueryBounded_queryNetAll _).mono ?_)).bind fun _ => .pure _ 0
        simpa only [List.length_map] using dhFlushBackdoor_length_le F C st.desc e _
  have hrun {α} {prog : ProbOracleComp (netSpec DhRealQ (DhRealR F)) α} {n}
      (hp : OracleComp.IsQueryBounded prog n) (sS : (dhSim F κ C).State) :
      GoodBounded R ((dhSim F κ C).runFrom prog sS) (n * (d + 1)) := by
    induction hp generalizing sS with
    | pure a m => exact .pure _ _
    | liftBind q' cont m _ ih =>
      cases q' with
      | inl k =>
        rw [← PFunctor.FreeM.bind_eq_bind, machine_runFrom_sample]
        refine ((GoodBounded.of_total (Machine.isQueryBounded_sample
          (ProbComp.isQueryBounded_unifFin k))).bind fun a => ih a sS).mono ?_
        rw [Nat.succ_mul]
        omega
      | inr q' =>
        refine ((hdh q' sS).bind fun y => ih y.1 y.2).mono ?_
        rw [Nat.succ_mul]
        omega
  change GoodBounded R (Equiv.prodAssoc _ _ _ <$> (dhSim F κ C).runFrom (((A κ C).handle q).run s.1)
    s.2) (ucCompSimBound d tA)
  rw [← bind_pure_comp]
  exact ((hrun (hA.2 q s.1) s.2).bind fun _ => .pure _ 0).mono
    (Nat.add_zero _ ▸ Nat.le_add_right _ _)

/-- Reachable-run sampling budget for the embedded ideal-world `fkeGroup` push system with
`compSim (dhSim F) A` at any `fuel : ℕ`, bounding `F.order d` only on `(gen κ).eval.support`. -/
theorem isQueryBounded_run_fkeGroup_dhSim_typedPush (hgen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d ∈ (gen κ).eval.support, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let tS := ucCompSimBound (2 * (κ + orderBits) + 3) tA
    (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
      z fuel).IsQueryBounded (tS + (qGen + 1) + fuel * max tZ (max tS (qGen + 1))) := by
  intro tS
  let P (d : F.Desc) := (Encoding.encNat (F.order d)).length ≤ orderBits
  let R : KeGroupNetR F → Prop := fun r => ∀ st, r = .inr st → P st.desc
  refine TypedPush.isQueryBounded_run_ucTypedPushSystem_of_inv
    (fun sP : KeGroupState F => P sP.desc) R (fun prog => GoodBounded R prog tS)
    (fkeGroup_isBounded F hgen C) ?_ ?_ ?_ ?_ (goodBounded_compSim_dhSim F hA)
    (fun _ hp => hp.advance_spec) hZ fuel
  · exact fun sP hsP => hord _ (by
      by_cases hC : C = ∅ <;> supp_cases hsP [IdealFunctionality.toProtocol, fkeGroup, hC] <;>
        assumption)
  · rintro ⟨j, x⟩ sP hP y hy
    by_cases hj : j ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hj] at hy
      exact (PMF.mem_support_pure_iff _ _).mp hy ▸ hP
    · rw [corruptRouter_handle_inl_of_notMem C _ hj] at hy
      obtain rfl : y = KeGroupState.input j x sP := (PMF.mem_support_pure_iff _ _).mp hy
      cases x <;> exact hP
  · rintro (⟨j, x⟩ | b) sP hP y hy
    · by_cases hj : j ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem C _ hj] at hy
        obtain rfl : y = (.inl (KeGroupState.input j x sP).1, (KeGroupState.input j x sP).2) :=
          (PMF.mem_support_pure_iff _ _).mp hy
        cases x <;> exact ⟨hP, fun _ h => by cases h⟩
      · rw [corruptRouter_handle_inr_inl_of_notMem C _ hj] at hy
        exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hP, fun _ h => by cases h⟩
    · rw [corruptRouter_handle_inr_inr] at hy
      exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hP, fun st hst => (Sum.inr.inj hst) ▸ hP⟩
  · exact ((OracleComp.IsCostBounded.pure _ 0).bind fun _ => hA.1.bind fun _ => .pure _ 0).mono
      (Nat.zero_add _ ▸ Nat.add_zero _ ▸ (Nat.le_mul_of_pos_right tA (Nat.succ_pos _)).trans
        (Nat.le_add_right _ _))

end SamplingBudgets

/-! ### 3. Zero-timeout completion, concrete DDH/TV bounds, and corrupted exact simulation -/

section ConcreteSecurity

variable (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
  (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
  (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
  (κ : ℕ) (aux : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}

/-- Zero-timeout completion for real (`dhReal`, `A`) and ideal (`fkeGroup`, `compSim (dhSim F) A`)
embedded push runs at fuels `≥ ucPullBridgeFuel bZ tA` and `≥ ucPullBridgeFuel bZ (3 * tA)`. -/
theorem dh_typedPush_none_eq_zero (C : Finset (Fin 2))
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (3 * tA) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A C Z κ) aux fuel₁).eval none = 0 ∧
      (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
        aux fuel₂).eval none = 0 :=
  ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ (compSim (dhSim F) A) C Z κ aux hZ
      ((hA.comp (isExtQueryBounded_dhSim F κ C)).mono (Nat.mul_comm _ _).le) hfuel₂⟩

/-- **Concrete all-honest total-variation (`CloseTo`) DDH bound in `ucTypedPushSystem`.** At
`C = ∅` and sufficient fuels, the `Option Bool` output laws are within
`Adv^DDH(dhDistinguisher F A Z aux) + 4 / 2 ^ κ` (no `orderBits`; embedded pull wrappers only). -/
theorem closeTo_run_dh_typedPush
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ ∅).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (3 * tA) ≤ fuel₂) :
    let D := dhDistinguisher F A Z aux
    CloseTo (TypedPush.run (ucTypedPushSystem (dhReal F gen) A ∅ Z κ) aux fuel₁).eval
      (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z κ)
        aux fuel₂).eval
      (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval) D κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval) D κ) +
        4 / 2 ^ κ : ℝ≥0) := by
  rw [TypedPush.eval_run_ucTypedPushSystem (dhReal F gen) A ∅ Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z κ
      aux hZ ((hA.comp (isExtQueryBounded_dhSim F κ ∅)).mono (Nat.mul_comm _ _).le) hfuel₂]
  exact (Game.closeTo_iff_advantage_le.mpr (advantage_dh_le F gen A Z κ aux)).map some

/-- **Exact push-semantics simulation under static corruption.** For every nonempty `C` and
sufficient fuels, the real and ideal `TypedPush.run` output laws coincide (no DDH/`orderBits`). -/
theorem eval_run_dh_typedPush_eq_of_nonempty {C : Finset (Fin 2)} (hC : C.Nonempty)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (3 * tA) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A C Z κ) aux fuel₁).eval =
      (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
        aux fuel₂).eval := by
  rw [TypedPush.eval_run_ucTypedPushSystem _ A C Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ (compSim (dhSim F) A) C Z κ aux hZ
      ((hA.comp (isExtQueryBounded_dhSim F κ C)).mono (Nat.mul_comm _ _).le) hfuel₂,
    eval_exec_dh_eq_of_nonempty F gen A hC Z κ aux]

end ConcreteSecurity

/-! ### 4. Asymptotic push-semantics `Computational.Close` from DDH -/

section Asymptotic

variable (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
  (gen : ℕ → ProbComp F.Desc)

/-- **Asymptotic embedded `TypedPush` DHKE realization over `dhSource`-admissible adversaries.**
Under `PrimeOrderGroupFamily.DDH (fun n => (gen n).eval)`, `compSim (dhSim F) A` is strict PPT and
gives `Computational.Close` in `ucTypedPushSystem` for every `dhSource`-admitted `(C, Z)` and fuel
meeting `ucPullBridgeFuel (bZ κ z) (3 * tA κ)`. Inherits `DhAdversaryAdmissible` and `AdversaryCap`;
embedded pull wrappers and uniform strict-PPT samplers only, not ITM UC [Canetti2020]. -/
theorem dh_typedPush_close_of_ddh {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (hA : (dhSource F descDecoder control).Eligible control A) :
    (compSim (dhSim F) A).IsPPT (dhIdealNetPort F descDecoder) control ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR),
        (dhSource F descDecoder control).Tests (keGroupPartyPort F descDecoder) control A C Z →
        ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (3 * tA κ) ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem (dhReal F gen) A C Z κ) z (fuel κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
              z (fuel κ z)) := by
  have hw := dhWitness_of_ddh F descDecoder gen control hddh A hA
  refine ⟨hw.eligible.1, fun C Z hZ _ _ _ hZb hAb hfuel => ?_⟩
  exact TypedPush.typedPush_of_close (hw.close C Z hZ) hZb hAb
    (fun κ => ((hAb κ).comp (isExtQueryBounded_dhSim F κ C)).mono (Nat.mul_comm _ _).le)
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel

/-- **Asymptotic embedded `TypedPush` DHKE realization against `dummyAdversary`.** Under DDH,
`dhSim F` is strict PPT and gives `Computational.Close` against `dummyAdversary` in
`ucTypedPushSystem` for every `C`, strict-PPT `Z` with explicit external-query bound `bZ`, and fuel
meeting `ucPullBridgeFuel (bZ κ z) 3` (no `DhAdversaryAdmissible`, `AdversaryCap`, or `orderBits`;
embedded pull wrappers only, not ITM UC [Canetti2020]). -/
theorem dh_typedPush_dummy_close_of_ddh
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    (dhSim F).IsPPT (dhIdealNetPort F descDecoder) (dhRealNetPort F descDecoder) ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)),
        Z.IsPPT (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder) →
        ∀ {bZ fuel : ℕ → List Bool → ℕ}, (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 3 ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (dhReal F gen) (dummyAdversary 2 DhRealQ (DhRealR F)) C Z κ)
              z (fuel κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) C Z κ) z (fuel κ z)) := by
  have hw := dhDummyWitness_of_ddh F descDecoder gen hddh
  exact ⟨hw.eligible.1, fun C Z hZ _ _ hZb hfuel => TypedPush.typedPush_of_close
    (hw.close C Z (dhSource_tests_dummy F descDecoder C hZ)) hZb
    (fun _ => Machine.isExtQueryBounded_id _) (fun κ => isExtQueryBounded_dhSim F κ C)
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel⟩

/-- **Execution-capped embedded `TypedPush` DHKE realization against `dummyAdversary`.** Under
`hgen` and DDH, every `dhExecCutSource` tester `(C, Z)` satisfies `dhExecCutTarget` and admits a
polynomial-time computable `bZ` (from `HasPolyRequestCost`) such that any fuel meeting
`ucPullBridgeFuel (bZ (κ, z)) 3` yields `Computational.Close` (embedded pull wrappers only). -/
theorem dh_typedPush_execCut_dummy_close_of_ddh (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) (C : Finset (Fin 2))
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (hZ : (dhExecCutSource F descDecoder (dhRealNetPort F descDecoder)).Tests
      (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dummyAdversary 2 DhRealQ (DhRealR F)) C Z) :
    (dhExecCutTarget F descDecoder gen (dhRealNetPort F descDecoder)).Tests
        (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder) (dhSim F) C Z ∧
      ∃ bZ : ℕ × List Bool → ℕ, ComputableInPolyTime bZ (encProd encUnary encBits) encUnary ∧
        ∀ fuel : ℕ → List Bool → ℕ, (∀ κ z, ucPullBridgeFuel (bZ (κ, z)) 3 ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (dhReal F gen) (dummyAdversary 2 DhRealQ (DhRealR F)) C Z κ)
              z (fuel κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) C Z κ) z (fuel κ z)) := by
  have hw := dh_execCut_dummy_witness_of_ddh F descDecoder gen hgen hddh
  obtain ⟨B, hB, hcost⟩ := hZ.2
  exact ⟨hw.carry C Z hZ, B, hB, fun _ hfuel =>
    (dh_typedPush_dummy_close_of_ddh F descDecoder gen hddh).2 C Z hZ.1
      (fun κ z => (hcost κ z).of_le fun q => by cases q <;> simp [WordInterface.requestCost]) hfuel⟩

end Asymptotic

/-! ### 5. Fuel-sharpness separations -/

section Sharpness
open TypedPush (UCEnvCont UCAdvState UCSched ucSysState ucEnvSig ucNodeSig ucAdvSig ucEnvComp
  ucAdvComp)
section StepHelpers
variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
  {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR} {κ f : ℕ}
private abbrev Ready (ts : UCSched n In Out NetQ NetR AdvQ AdvR) : Prop :=
  ts.output = none ∧ ts.halted = ∅
private abbrev RunNone (S : TypedPush.TypedSystem (ucEnvSig n In Out AdvQ AdvR)
    (ucNodeSig n In Out NetQ NetR AdvQ AdvR)) (f : ℕ)
    (ts : UCSched n In Out NetQ NetR AdvQ AdvR) (st : TypedPush.SystemState S) : Prop :=
  ((TypedPush.runFrom S f ts st).eval).map (fun x => x.1.output) = PMF.pure none
variable {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
  {sE : Option (UCEnvCont n In Out AdvQ AdvR)}
  {sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}

private theorem runNone_env_adv {d : TypedPush.EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {q : AdvQ} {cont : AdvR → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool}
    (hr : Ready ts) (ht : ts.token = .env d)
    (henv : (ucEnvComp Z κ).handle d sE = pure (.emit .advQuery q, some ⟨.inr q, cont⟩))
    (hnext : ∀ ts', Ready ts' → ts'.token = .node .adv ⟨.advQuery, q⟩ →
      RunNone (ucTypedPushSystem π A C Z κ) f ts'
        (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) sA sP)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSysState π A C Z κ sE sA sP) := by
  dsimp only [RunNone]
  rw [TypedPush.runFrom_env_ucSysState hr.1 ht henv]
  exact hnext _ hr rfl

private theorem runNone_proto_net {rq : RoutedNetQ n In NetQ}
    (hr : Ready ts) (ht : ts.token = .node .proto ⟨.netQuery, rq⟩)
    (hnext : ∀ y ∈ (Machine.closeProgram
        (((corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support,
      ∀ ts', Ready ts' → ts'.token = .node .adv ⟨.netReply, y.1⟩ →
        RunNone (ucTypedPushSystem π A C Z κ) f ts' (ucSysState π A C Z κ sE sA y.2)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSysState π A C Z κ sE sA sP) := by
  dsimp only [RunNone]
  rw [TypedPush.runFrom_succ_node _ f hr.1 ht (by simp [hr.2])]
  have hmap : ∀ {α β γ : Type} (p : ProbComp α) (g : α → β) (k : β → ProbComp γ)
      (u : γ → Option Bool), (∀ y ∈ p.eval.support, (k (g y)).eval.map u = PMF.pure none) →
      ((p >>= fun y => pure (g y)) >>= k).eval.map u = PMF.pure none := fun _ _ _ _ h => by
    rw [bind_assoc, ProbComp.eval_bind, PMF.map_bind]
    exact PMF.bind_eq_pure_of_forall_mem_support fun y hy => by simpa only [pure_bind] using h y hy
  refine hmap (Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr rq)).run sP))
    (fun y => (TypedPush.PushOutcome.emit
      (sig := ucNodeSig n In Out NetQ NetR AdvQ AdvR .proto) .netReply y.1, y.2))
    _ _ fun y hy => ?_
  rw [TypedPush.ucSysState_updateProto π A C Z κ sE sA sP y.2]
  exact hnext y hy _ hr rfl

private theorem runNone_adv_net {inp : TypedPush.PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)}
    {rq : RoutedNetQ n In NetQ} {cont : RoutedNetR Out NetR →
      ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
    (hr : Ready ts) (ht : ts.token = .node .adv inp)
    (hadv : (ucAdvComp A κ C).handle inp sA = pure (.emit .netQuery rq, .waiting cont))
    (hnext : ∀ y ∈ (Machine.closeProgram
        (((corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support,
      ∀ ts', Ready ts' → ts'.token = .node .adv ⟨.netReply, y.1⟩ →
        RunNone (ucTypedPushSystem π A C Z κ) f ts' (ucSysState π A C Z κ sE (.waiting cont) y.2)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 2) ts (ucSysState π A C Z κ sE sA sP) := by
  dsimp only [RunNone]
  rw [show f + 2 = (f + 1) + 1 from rfl,
    TypedPush.runFrom_adv_ucSysState hr.1 ht (by simp [hr.2]) hadv]
  exact runNone_proto_net hr rfl hnext

private theorem runNone_adv_done {inp : TypedPush.PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)}
    {sA' : (A κ C).State} {r : AdvR} (hr : Ready ts) (ht : ts.token = .node .adv inp)
    (hadv : (ucAdvComp A κ C).handle inp sA = pure (.emit .advReply r, .idle sA'))
    (hnext : ∀ ts', Ready ts' → ts'.token = .env (.deliver ⟨.advReply, r⟩) →
      RunNone (ucTypedPushSystem π A C Z κ) f ts' (ucSysState π A C Z κ sE (.idle sA') sP)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSysState π A C Z κ sE sA sP) := by
  dsimp only [RunNone]
  rw [TypedPush.runFrom_adv_ucSysState hr.1 ht (by simp [hr.2]) hadv]
  exact hnext _ hr rfl

end StepHelpers

/-- `(m + 1)`-query corrupted-sender environment: sends `w` on slot `0` of `fauthDuplex`, releases
slot `0` `m` times, and outputs `true`. At `C = {0}` with valid `w`, each release forces all `3`
external queries of `dhSim` (`8` scheduler steps per release after the `4`-step initial send). -/
@[expose] def dhCorruptReleaseEnv (F : DecodablePrimeOrderGroupFamily) (w : List Bool) (m : ℕ) :
    Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) := fun κ z =>
  queryAdv (.inr (.inr (.inl (0, .send w)))) >>= fun _ =>
    TypedPush.repeatPushProbeEnv (.inr (.inr (.inr (.release 0)))) m κ z

private theorem fkeGroup_backdoor_support (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (b : KeBackdoor) (sP : KeGroupState F)
    {y : KeGroupNetR F × KeGroupState F}
    (hy : y ∈ (Machine.closeProgram (((corruptRouter {0} ((fkeGroup F gen).toProtocol κ {0})).handle
      (.inr (.inr b))).run sP)).eval.support) :
    y = (.inr (KeGroupState.backdoor F b sP).1, (KeGroupState.backdoor F b sP).2) := by
  rw [corruptRouter_handle_inr_inr] at hy
  exact (PMF.mem_support_pure_iff _ _).mp hy

private abbrev DhSched (F : DecodablePrimeOrderGroupFamily) : Type :=
  UCSched 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) DhRealQ (DhRealR F)

private theorem runNone_dhSim_duplex {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {κ f : ℕ} {ts : DhSched F}
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)}
    {d : TypedPush.EnvDelivery (ucEnvSig 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))}
    {sE : Option (UCEnvCont 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))}
    {ox : Option DhExps} {auth auth' : DuplexState} {sP : KeGroupState F}
    {rep : RoutedNetR (List Bool) (Option (List Bool))} {a : RoutedNetQ 2 AuthInput DuplexBackdoor}
    {cont : DhRealR F →
      ProbOracleComp (execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) Bool}
    {qs : DhExps → List KeBackdoor} (hr : Ready ts) (ht : ts.token = .env d)
    (henv : (ucEnvComp Z κ).handle d sE =
      pure (.emit .advQuery (.inr (.inr a)), some ⟨.inr (.inr (.inr a)), cont⟩))
    (hreq1 : sP.ke.req1 = false)
    (hstep : DuplexState.routed (fun _ _ => true) {0} a { auth with secParam := κ } = (rep, auth'))
    (hflush : ∀ e, dhFlushBackdoor F {0} sP.desc e auth' = qs e)
    (hnext : ∀ (e : DhExps) (ts' : DhSched F) x, Ready ts' →
      x ∈ (TypedPush.ucAdvAction (AdvQ := DhRealQ) <$> advance
        (dhCallBackdoors F (qs e) >>= fun _ =>
          pure ((Sum.inr (Sum.inr rep) : DhRealR F),
            ({ exps := some e, auth := auth' } : DhSimState)))).eval.support →
      RunNone (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) f
        (ts'.stepNode (TypedPush.ucWiring _ _ _ _ _ _ _) .adv x.1)
        (ucSysState (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ
          (some ⟨.inr (.inr (.inr a)), cont⟩) x.2 sP)) :
    RunNone (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) (f + 4) ts
      (ucSysState (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ
        sE (.idle { exps := ox, auth := auth }) sP) := by
  rw [show f + 4 = ((f + 1) + 2) + 1 by omega]
  refine runNone_env_adv hr ht henv fun _ hr1 ht1 =>
    runNone_adv_net hr1 ht1 rfl fun y hy ts2 hr2 ht2 => ?_
  obtain rfl := fkeGroup_backdoor_support F gen κ .status sP hy
  dsimp only [RunNone]
  rw [TypedPush.runFrom_succ_node _ f hr2.1 ht2 (by simp [hr2.2]), ProbComp.eval_bind, PMF.map_bind]
  have heq : (TypedPush.ucAdvAction (AdvQ := DhRealQ) <$> advance (ProbOracleComp.sample
      (dhResolveExps F κ sP.desc ox) >>= fun e =>
        let r := DuplexState.routed (fun _ _ => true) {0} a (dhSyncAuth F {0}
          ⟨sP.desc, sP.ke.req0, sP.ke.req1⟩ e { auth with secParam := κ })
        dhCallBackdoors F (dhFlushBackdoor F {0} sP.desc e r.2) >>= fun _ =>
          pure (.inr (.inr r.1), { exps := some e, auth := r.2 }))).eval =
      (dhResolveExps F κ sP.desc ox).eval.bind fun e => (TypedPush.ucAdvAction (AdvQ := DhRealQ) <$>
        advance (dhCallBackdoors F (qs e) >>= fun _ => pure ((Sum.inr (Sum.inr rep) : DhRealR F),
          ({ exps := some e, auth := auth' } : DhSimState)))).eval := by
    rw [advance_sample_bind, map_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun e => ?_)
    have hsync : dhSyncAuth F {0} ⟨sP.desc, sP.ke.req0, sP.ke.req1⟩ e
        { auth with secParam := κ } = { auth with secParam := κ } := by simp [dhSyncAuth, hreq1]
    simp only [hsync, hstep, hflush e]
  refine PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
  obtain ⟨e, -, hx'⟩ := (PMF.mem_support_bind_iff _ _ x).mp
    (Eq.mp (congrArg (fun m => x ∈ m.support) heq) hx)
  exact (congrArg (fun st => ((TypedPush.runFrom (ucTypedPushSystem (fkeGroup F gen).toProtocol
    (dhSim F) {0} Z κ) f (ts2.stepNode (TypedPush.ucWiring _ _ _ _ _ _ _) .adv x.1) st).eval).map
      (fun r => r.1.output)) (TypedPush.ucSysState_updateAdv _ _ _ _ _ _ _ x.2 sP)).trans
    (hnext e ts2 x hr2 hx')

private theorem runNone_dhSim_release_loop (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (w : List Bool) (κ : ℕ) (z : List Bool) :
    ∀ (m : ℕ) (ts : DhSched F) (prevQ : DhRealQ) (prevR : DhRealR F) (e : DhExps) (rel0 : Bool)
      (sP : KeGroupState F), Ready ts → ts.token = .env (.deliver ⟨.advReply, prevR⟩) →
      F.isElem (sP.desc, w) = true → sP.ke.req1 = false →
      RunNone (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) (8 * m) ts
        (ucSysState (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ (some ⟨.inr prevQ, fun _ =>
            TypedPush.repeatPushProbeEnv (.inr (.inr (.inr (.release 0)))) m κ z⟩)
          (.idle { exps := some e,
                   auth := { secParam := κ, slot0 := { msg := some w, released := rel0 } } }) sP)
  | 0, _, _, _, _, _, _, hr, _, _, _ => by simp [RunNone, TypedPush.runFrom_zero, hr.1]
  | m + 1, _, _, _, _, _, sP, hr, ht, hw, hreq1 => by
    rw [show 8 * (m + 1) = (((8 * m + 1) + 2) + 1) + 4 by omega]
    refine runNone_dhSim_duplex (rep := .inr none)
      (auth' := { secParam := κ, slot0 := { msg := some w, released := true } })
      (qs := fun e' => [.setKey (F.smul (sP.desc, e'.exp1, w)), .deliver 1])
      hr ht rfl hreq1 rfl
      (fun e' => by simp [dhFlushBackdoor, deriveKey, hw]) fun e' _ x hr1 hx => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
    refine runNone_proto_net hr1 rfl fun y1 hy1 _ hr2 ht2 => ?_
    obtain rfl := fkeGroup_backdoor_support F gen κ _ sP hy1
    refine runNone_adv_net hr2 ht2 rfl fun y2 hy2 _ hr3 ht3 => ?_
    obtain rfl := fkeGroup_backdoor_support F gen κ _ _ hy2
    exact runNone_adv_done hr3 ht3 rfl fun _ hr4 ht4 =>
      runNone_dhSim_release_loop F gen Z w κ z m _ _ _ e' true _ hr4 ht4 hw (by simp [hreq1])

/-- **Ideal-world timeout on `dhCorruptReleaseEnv`:** at `C = {0}`, whenever `w` is a valid encoded
group element for every supported `d ∈ (gen κ).eval.support`, `fkeGroup F gen` with `dhSim F` times
out with probability `1` for every `fuel ≤ 4 + 8 * m`. -/
theorem eval_run_fkeGroup_dhSim_corruptRelease_timeout (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (w : List Bool) (m κ : ℕ) (z : List Bool)
    (hw : ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true)
    {fuel : ℕ} (hfuel : fuel ≤ 4 + 8 * m) :
    (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0}
      (dhCorruptReleaseEnv F w m) κ) z fuel).eval = PMF.pure none := by
  refine TypedPush.eval_run_eq_pure_none_of_le _ z hfuel ?_
  refine TypedPush.eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP hsP => ?_
  obtain rfl : sA = { auth := { secParam := κ } } := (PMF.mem_support_pure_iff _ _).mp hsA
  have hinit : ((fkeGroup F gen).init κ {0}).eval = (gen κ).eval.bind fun d =>
      PMF.pure { desc := d, ke := { secParam := κ, external := true, key := none } } := by
    simp only [fkeGroup, (Finset.singleton_nonempty (0 : Fin 2)).ne_empty, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
  have hsP' : (sP : KeGroupState F) ∈ ((gen κ).eval.bind fun d =>
      PMF.pure { desc := d, ke := { secParam := κ, external := true, key := none } }).support :=
    Eq.mp (congrArg (fun p : PMF (KeGroupState F) => (sP : KeGroupState F) ∈ p.support) hinit) hsP
  supp_cases hsP' with ⟨d, hd, hsd⟩
  obtain rfl : sP = ({ desc := d, ke := { secParam := κ, external := true, key := none } } :
      KeGroupState F) := (PMF.mem_support_pure_iff _ _).mp hsd
  rw [ProbComp.eval_map, show 4 + 8 * m = 8 * m + 4 by omega]
  refine runNone_dhSim_duplex (rep := .inl none)
    (auth' := { secParam := κ, slot0 := { msg := some w, released := false } })
    (qs := fun _ => []) ⟨rfl, rfl⟩ rfl rfl rfl
    (by simp [DuplexState.routed, routedPure, DuplexState.input, AuthSlot.submit])
    (fun _ => by simp [dhFlushBackdoor]) fun e _ x hr1 hx =>
    (PMF.mem_support_pure_iff _ _).mp hx ▸ runNone_dhSim_release_loop F gen
      (dhCorruptReleaseEnv F w m) w κ z m _ _ _ e false _ hr1 rfl (hw d hd) rfl

/-- **Equal-fuel timeout separation for DHKE (`C = {0}`):** despite pull-model advantage `0`, for
every `m` and `ucPullBridgeFuel (m + 1) 1 ≤ fuel ≤ 4 + 8 * m` (nonempty for `m ≥ 1`),
`dhCorruptReleaseEnv` separates `dhReal` (`dummyAdversary`) from `fkeGroup` (`dhSim F`) with
advantage `1`. At `m = 2`, `fuel = 19 = ucPullBridgeFuel 3 2` shows `isExtQueryBounded_dhSim`'s
`3`-query bound cannot be tightened to `2`. -/
theorem advantage_dh_typedPush_corruptRelease_eq_one (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (w : List Bool) (m κ : ℕ) (z : List Bool)
    (hw : ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true) {fuel : ℕ}
    (hlo : ucPullBridgeFuel (m + 1) 1 ≤ fuel) (hhi : fuel ≤ 4 + 8 * m) :
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhReal F gen)
        (dummyAdversary 2 DhRealQ (DhRealR F)) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval
      (TypedPush.exec (ucTypedPushSystem (fkeGroup F gen).toProtocol
        (dhSim F) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval = 1 := by
  have hZ : OracleComp.IsQueryBounded (dhCorruptReleaseEnv F w m κ z) (m + 1) :=
    ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      TypedPush.repeatPushProbeEnv_isQueryBounded _ m κ z).mono (by omega)
  let M := execMachine (dhReal F gen) (dummyAdversary 2 DhRealQ (DhRealR F)) κ {0}
  have hrep : ∀ k (s : M.State), (Machine.closeEval (M.runFrom
      (TypedPush.repeatPushProbeEnv (.inr (.inr (.inr (.release 0)))) k κ z) s)).map Prod.fst =
      PMF.pure true := by
    intro k
    induction k with
    | zero => exact fun _ => by simp only [TypedPush.repeatPushProbeEnv, Machine.runFrom_pure,
        Machine.closeEval_pure, PMF.pure_map]
    | succ _ ih =>
      intro s
      dsimp only [TypedPush.repeatPushProbeEnv, queryAdv]
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
      exact PMF.bind_eq_pure_of_forall_mem_support fun y _ => ih y.2
  have hreal : (TypedPush.run (ucTypedPushSystem (dhReal F gen)
      (dummyAdversary 2 DhRealQ (DhRealR F)) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval =
      PMF.pure (some true) := by
    rw [TypedPush.eval_run_ucTypedPushSystem _ (dummyAdversary 2 DhRealQ (DhRealR F)) {0} _ κ z
      (extBounded_of_total hZ) (Machine.isExtQueryBounded_id _) hlo, exec,
      Machine.eval_run_eq_bind_closeEval]
    refine (congrArg (PMF.map some) (PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_)).trans
      (PMF.pure_map _ _)
    dsimp only [dhCorruptReleaseEnv, queryAdv]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    exact PMF.bind_eq_pure_of_forall_mem_support fun y _ => hrep m y.2
  exact TypedPush.advantage_typedPushGame_of_eval_run_eq_pure hreal
    (eval_run_fkeGroup_dhSim_corruptRelease_timeout F gen w m κ z hw hhi)

end Sharpness

end Cslib.Crypto.Protocols.UC
