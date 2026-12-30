/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete

/-!
# Concrete `Game.IndistinguishableWithin` security for UC Dolev–Strong broadcast

Original library infrastructure expressing exact `0`-error concrete
`Cslib.Crypto.Game.IndistinguishableWithin` UC realization of `fbc n sender M` by the uncapped
`fsyncSig`-hybrid Dolev–Strong protocol `dsProtocol n sender t M`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Realize.lean`), reusing `UCTest`,
`ucWithinCalls`, `ucGame`, and `ucDummyGame` from
`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`, for both arbitrary thresholds `t`
(`test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ`) and dishonest majority (`t = n - 1`,
all `C : Finset (Fin n)`), as well as `0`-error dynamic multi-session composition (`composeDyn`).

## Model and scope

All theorems live in `cslib-frontier`'s statistical, unbounded-local-computation, call-bounded,
static-corruption, pull-based UC port model, inheriting all scope notes from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Protocol.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Realize.lean` (omitting
[DolevStrong1983] Theorem 3's two-value relay cap and `O(n²)` communication bound; #8377, #6043,
#11047). Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per
**external oracle query and private random sample** on every execution path.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.DSThresholdWithin`: distinguisher predicate enforcing the
  corruption-threshold condition `test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin_dummy_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin_of_card_le`: exact `0`-error
  concrete `Game.IndistinguishableWithin` bounds under arbitrary `t`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin_dummy`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ds_indistinguishableWithin`: exact `0`-error
  dishonest-majority (`t = n - 1`) concrete `Game.IndistinguishableWithin` realization across all
  static corruption sets.
* `Cslib.Crypto.Protocols.UC.DolevStrong.ds_composeDyn_indistinguishableWithin_dummy`: exact
  `0`-error dynamic multi-session (`composeDyn`) concrete `Game.IndistinguishableWithin`
  composition over `[DecidableEq SID]` under `ucWithinCalls`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation and dummy-adversary
  completeness.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC
open scoped NNReal

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- Distinguisher predicate enforcing Dolev–Strong's threshold condition
`test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ`, polymorphic in the party-port types
`In` and `Out`. -/
@[expose] def DSThresholdWithin (t : ℕ) {In Out AdvQ AdvR : Type} {Resource : Type*} :
    ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop :=
  fun _ _ test => test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ

/-- Arbitrary-threshold dummy concrete realization (`0` error) in the uncapped `fsyncSig`-hybrid
port model (#8377, #6043): for any `t : ℕ`, `dsProtocol n sender t M` realizes `fbc n sender M`
with advantage `0` against all distinguishers satisfying `DSThresholdWithin t`. -/
theorem ds_indistinguishableWithin_dummy_of_card_le (sender : Fin n) (t : ℕ) {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucDummyGame (dsProtocol n sender t M))
      (ucGame (fbc n sender M).toProtocol (dsSim n sender t M))
      (DSThresholdWithin (Resource := Resource) t)
      (fun _ _ => 0) := by
  intro κ _ test hC
  simp only [ucDummyGame, ucGame,
    eval_exec_dolevStrong_eq_ideal sender t test.corrupted hC test.env κ test.aux,
    Game.advantage_self, le_rfl]

/-- Arbitrary-threshold general-adversary concrete realization (`0` error) in the uncapped
`fsyncSig`-hybrid port model (#8377, #6043): for any `t : ℕ` and any adversary `A`,
`compSim (dsSim n sender t M) A` simulates `dsProtocol` with advantage `0` under
`DSThresholdWithin t`. -/
theorem ds_indistinguishableWithin_of_card_le (sender : Fin n) (t : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) AdvQ AdvR) {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (dsProtocol n sender t M) A)
      (ucGame (fbc n sender M).toProtocol (compSim (dsSim n sender t M) A))
      (DSThresholdWithin (Resource := Resource) t)
      (fun _ _ => 0) :=
  compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
    (fun _ _ _ hC => hC)
    (ds_indistinguishableWithin_dummy_of_card_le sender t)

/-- Dishonest-majority (`t = n - 1`) dummy concrete realization (`0` error) across all static
corruption sets `C : Finset (Fin n)` and arbitrary `{Resource}` / `{Within}`. -/
theorem ds_indistinguishableWithin_dummy (sender : Fin n) {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (DSFullNetQ n M))
      (RoutedNetR (BroadcastOutput M) (DSFullNetR n M)) → Prop} :
    Game.IndistinguishableWithin
      (ucDummyGame (dsProtocol n sender (n - 1) M))
      (ucGame (fbc n sender M).toProtocol (dsSim n sender (n - 1) M))
      Within (fun _ _ => 0) :=
  fun κ _ test _ =>
    ds_indistinguishableWithin_dummy_of_card_le sender (n - 1) κ () test
      (card_le_pred_or_eq_univ test.corrupted)

/-- Dishonest-majority (`t = n - 1`) general-adversary concrete realization (`0` error) across all
static corruption sets `C : Finset (Fin n)` and arbitrary `{Resource}` / `{Within}`. -/
theorem ds_indistinguishableWithin (sender : Fin n) {AdvQ AdvR : Type}
    (A : ExecAdversary n (BroadcastInput M) (BroadcastOutput M)
      (DSFullNetQ n M) (DSFullNetR n M) AdvQ AdvR) {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (BroadcastInput M) (BroadcastOutput M) AdvQ AdvR → Prop} :
    Game.IndistinguishableWithin
      (ucGame (dsProtocol n sender (n - 1) M) A)
      (ucGame (fbc n sender M).toProtocol (compSim (dsSim n sender (n - 1) M) A))
      Within (fun _ _ => 0) :=
  fun κ _ test _ =>
    ds_indistinguishableWithin_of_card_le sender (n - 1) A κ () test
      (card_le_pred_or_eq_univ test.corrupted)

/-- Dynamic multi-session (`composeDyn`) concrete realization (`0` error) over `[DecidableEq SID]`
under `ucWithinCalls` (`Resource := ℕ`), proved directly from `advantage_composeDyn_le_sum`,
`isQueryBounded_absorbDynHybrid_concrete`, and `eval_exec_dolevStrong_eq_ideal` (requiring only a
call bound `hρ` on the outer dynamic hybrid protocol `ρ`). -/
theorem ds_composeDyn_indistinguishableWithin_dummy {SID In Out NetQ NetR : Type}
    [DecidableEq SID] (sender : Fin n)
    (ρ : DynHybridProtocol SID n In Out NetQ NetR (BroadcastInput M) (BroadcastOutput M))
    {qρ : ℕ → ℕ}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (dsProtocol n sender (n - 1) M)))
      (ucGame (composeDyn ρ (fbc n sender M).toProtocol)
        (dynHybridSim (dsSim n sender (n - 1) M)))
      ucWithinCalls
      (fun _ _ => 0) := by
  intro κ qZ test hZ
  have hb := isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ κ test.corrupted) hZ
  refine (advantage_composeDyn_le_sum ρ _ _ _ test.corrupted test.env κ test.aux hb).trans ?_
  simp only [advantage, eval_exec_dolevStrong_eq_ideal sender (n - 1) _ (card_le_pred_or_eq_univ _),
    Game.advantage_self, Finset.sum_const_zero, le_rfl]

end Cslib.Crypto.Protocols.UC.DolevStrong

end
