/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete

/-!
# Shared Query Budgets, Outer-Query Forwarding, and `n ≤ 1` Exactness for `AuthGMWWordOfBitOT`

Original library infrastructure (no cited external theorem) factoring the weighted `hetOuterCost`
budget, outer-query forwarding reduction, nonempty subroutine-state witness, and `n ≤ 1`
zero-advantage lemma for `authGMWWordSimOfBitOT` across downstream `UC.TypedPush` lifts.

Every statement holds for all `n : ℕ` (with `hn : n ≤ 1` for
`advantage_authGMWWordProtocolOfBitOT_le_zero_of_le_one`), `cap`, `κ`, static
`Cset : Finset (Fin n)`, and simulator states in the pull-based UC model (not ITM UC
[Canetti2020]); private coins are uncharged.

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWWordSimOfBitOT`: weighted `hetOuterCost`
  preservation and subroutine-query collapse through `authGMWWordSimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.hybridSim_authGMW_handle_outer`: outer-query forwarding through
  `hybridSim (authGMWWordSimOfBitOT n cap)`.
* `Cslib.Crypto.Protocols.UC.exists_authGMWWordSimOfBitOT_sub_states`: nonempty state witness for
  the three nested subroutine simulators inside `authGMWWordSimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfBitOT_le_zero_of_le_one`: exact
  zero-advantage simulation of `authGMWWordProtocolOfBitOT` whenever `n ≤ 1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability AuthGMWSimWordState

/-! ### Weighted `hetOuterCost` preservation and subroutine-query collapse -/

private theorem isCostBounded_authGMWWordSimOfHCom2 {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (B : ℕ) (q : AuthGMWOfHCom2RealQ n)
    (s : (authGMWWordSimOfHCom2 n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost B))
      (((authGMWWordSimOfHCom2 n cap κ Cset).handle q).run s) (hetOuterCost B q) := by
  rcases q with p | nq | ⟨j, sq⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inl p))
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inr (.outer nq)))
  · exact Fin.cases (motive := fun j => ∀ sq', OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (hetOuterCost B))
        (((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.sub j sq'))).run s) 0)
      (fun _ => (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
          (fun _ => rfl) _).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr q₀ => isCostBounded_hetSub_map
            (SubQ := fun i => RoutedNetQ n (AuthGMWSubIn n i) (AuthGMWSubBackQ n i)) B 0 q₀ _)
      (fun e qₑ => isCostBounded_hetSub_map
        (SubQ := fun i => RoutedNetQ n (AuthGMWSubIn n i) (AuthGMWSubBackQ n i)) B e.succ qₑ _)
      j sq

/-- `authGMWWordSimOfBitOT` inherits any `hetOuterCost B` bound on `authGMWSimWord` under an
arbitrary ideal-network cost `cost`. -/
theorem isCostBounded_authGMWWordSimOfBitOT {n B : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) {cost : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ}
    (hAG : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((authGMWSimWord n cap κ Cset).handle q).run s) (hetOuterCost B q))
    (q : AuthGMWOfBitOTRealQ n) (s : (authGMWWordSimOfBitOT n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((authGMWWordSimOfBitOT n cap κ Cset).handle q).run s) (hetOuterCost B q) :=
  isCostBounded_comp_run (M := authGMWWordSimOfHCom2OT n cap κ Cset)
    (fun q' s' => isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset) hAG
      (isCostBounded_comp_run (M := authGMWWordSimOfHCom2 n cap κ Cset)
        (isCostBounded_authGMWWordSimOfHCom2 cap κ Cset B)
        (isCostBounded_hetMulti_outer _ κ Cset B q' s'.1.1) s'.1.2) s'.2)
    (isCostBounded_hetMulti_outer _ κ Cset B q s.1) s.2

/-! ### Outer-query forwarding reduction and nonempty state witness -/

/-- Wrapping `authGMWWordSimOfBitOT` in `hybridSim` forwards `.inr (.inr (.inr (.outer nq)))`
directly to `liftSubNet (simNetWord …)`, leaving all three nested subroutine states unchanged. -/
theorem hybridSim_authGMW_handle_outer {n : ℕ} {In Out NetQ NetR : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)
    (sSlot : (authGMWWordSlotSimOfBitOT n cap κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n cap κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n cap κ Cset).State) (sAG : AuthGMWSimWordState n) :
    ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (authGMWWordSimOfBitOT n cap) κ Cset).handle
        (.inr (.inr (.inr (.outer nq))))).run (sSlot, (sTail, sMH), sAG) =
      (fun res => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl res.1))) :
          RoutedNetR Out (NetR ⊕ AuthGMWOfBitOTRealR n)),
        ((sSlot, (sTail, sMH), res.2) : (authGMWWordSimOfBitOT n cap κ Cset).State))) <$>
        liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (simNetWord κ (cap κ) Cset nq sAG) := by
  let sAG₀ : (authGMWSimWord n cap κ Cset).State := sAG
  let sMid : (authGMWWordSimOfHCom2OT n cap κ Cset).State := ((sTail, sMH), sAG)
  have hS3 : ((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.outer nq))).run sMH =
      (fun r => (outerReply r, sMH)) <$> ProbOracleComp.query (.inr (.outer nq)) := rfl
  have hS4 : ((authGMWSimWord n cap κ Cset).handle (.inr (.outer nq))).run sAG₀ =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> simNetWord κ (cap κ) Cset nq sAG := rfl
  have hmid : ((authGMWWordSimOfHCom2OT n cap κ Cset).handle (.inr (.outer nq))).run sMid =
      (fun res => (Sum.inr (Sum.inl res.1), ((sTail, sMH), res.2))) <$>
        simNetWord κ (cap κ) Cset nq sAG := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> (authGMWSimWord n cap κ Cset).runFrom
      (Equiv.prodAssoc _ _ _ <$> (authGMWWordSimOfHCom2 n cap κ Cset).runFrom p sMH) sAG₀)
      (hetSub_handle_outer _ κ Cset nq sTail)).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hS3, hS4, Functor.map_map]
    exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)
  let mkA (x : AuthGMWSimWordState n) : (authGMWWordSimOfBitOT n cap κ Cset).State :=
    (sSlot, (sTail, sMH), x)
  have hbit : ((authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), mkA res.2)) <$> simNetWord κ (cap κ) Cset nq sAG := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
      (authGMWWordSimOfHCom2OT n cap κ Cset).runFrom p sMid)
      (hetSub_handle_outer _ κ Cset nq sSlot)).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hmid]
    exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)
  change liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (((fun r => Sum.inr (Sum.inr r)) <$>
      (authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG)) = _
  rw [StateT.run_map, hbit]
  exact (congrArg (OracleComp.interpret _) (Functor.map_map _ _ _)).trans
    (OracleComp.interpret_map ..)

/-- The three nested subroutine simulators inside `authGMWWordSimOfBitOT` all have nonempty state
spaces. -/
theorem exists_authGMWWordSimOfBitOT_sub_states {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) :
    Nonempty ((authGMWWordSlotSimOfBitOT n cap κ Cset).State ×
      (authGMWWordTailSimOfHCom2OT n cap κ Cset).State ×
      (authGMWWordSimOfHCom2 n cap κ Cset).State) :=
  ⟨((exists_sub_states (authGMWWordSlotSimOfBitOT n cap κ Cset)).some,
    (exists_sub_states (authGMWWordTailSimOfHCom2OT n cap κ Cset)).some,
    (exists_sub_states (authGMWWordSimOfHCom2 n cap κ Cset)).some)⟩

/-! ### Exact zero-advantage simulation of `authGMWWordProtocolOfBitOT` for `n ≤ 1` -/

/-- Whenever `n ≤ 1`, `authGMWWordProtocolOfBitOT n cap` is simulated with exact zero distinguishing
advantage by `authGMWWordSimOfBitOT n cap` against every environment `Z` and corruption set
`Cset`. -/
theorem advantage_authGMWWordProtocolOfBitOT_le_zero_of_le_one {n : ℕ} (hn : n ≤ 1)
    (cap : ℕ → ℕ) (Cset : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWOfBitOTRealQ n)
      (AuthGMWOfBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n _ _) (authGMWWordSimOfBitOT n cap) Cset Z κ z ≤ 0 := by
  have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
  have hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset := fun i j hij => absurd hij (by omega)
  have hcard : Cset.card * (n - Cset.card) = 0 :=
    Cset.eq_empty_or_nonempty.elim (fun h => by simp [h]) fun ⟨i, hi⟩ => by
      have hu : Cset = Finset.univ :=
        Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi
      simp [hu]
  have hmh : (Finset.univ \ Cset).card ≤ 1 := (Finset.card_le_univ _).trans (by simpa using hn)
  refine (advantage_triangle _ (authGMWWordProtocolOfHCom2OT n cap) _ _
    (authGMWWordSlotSimOfBitOT n cap) _ Cset Z κ z).trans ?_
  dsimp only [authGMWWordSimOfBitOT, authGMWWordSimOfHCom2OT]
  rw [advantage_compSim]
  refine (add_le_add (advantage_authGMWWordProtocolOfBitOT_slotSim_le n cap Cset Z κ z)
    ((advantage_triangle _ (authGMWWordProtocol n cap) _ _
      (compSim (authGMWWordSimOfHCom2 n cap) (authGMWWordTailSimOfHCom2OT n cap)) _
        Cset _ κ z).trans (add_le_add (b := 0) (d := 0) ?_ ?_))).trans_eq
    (by simp [authGMWBitOTComErr, hp])
  · refine (advantage_triangle _ (authGMWWordProtocolOfHCom2 n cap) _ _
      (authGMWWordTailSimOfHCom2OT n cap) _ Cset _ κ z).trans ?_
    rw [advantage_compSim]
    exact (add_le_add
      (advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap hdown _ κ z)
      (advantage_authGMWWordOfHCom2_slot0_le n cap Cset _ κ z)).trans_eq
      (by simp [hp, multiHComErr, hmh])
  · rw [advantage_compSim]
    exact (advantage_authGMWWord_dummy_le n cap Cset _ κ z).trans_eq (by simp [hcard])

end Cslib.Crypto.Protocols.UC

end
