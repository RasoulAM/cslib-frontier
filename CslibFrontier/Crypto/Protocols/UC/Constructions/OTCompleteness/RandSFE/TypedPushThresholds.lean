/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Shared Fuel-Timeout Threshold Helpers for `ucTypedPushSystem`

Original library infrastructure (no cited external theorem): protocol- and `n`-generic asymmetric
fuel-timeout threshold lemmas for `ucTypedPushSystem`, shared across `RandSFE.TypedPushOfBitOT` and
`RandSFE.TypedPushPolyTimeTwoParty.Thresholds`.

## Model and scope

Holds for every `n : ℕ` (including `n = 0`), arbitrary message types, and static corruption `Cset`
(no hardness assumptions; separations reflect scheduler fuel exhaustion, not protocol attacks).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_univ_probe_threshold`: full-corruption
  threshold on `repeatPushProbeEnv q bZ` (`2 * bZ + 1` ideal vs. `4 * bZ + 1` real).
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_twoQuery_probe_threshold`: two-query
  threshold on `pushProbeEnv q` (`6` vs. `7` ideal against `5` real).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability

/-- Full-corruption asymmetric fuel threshold on `repeatPushProbeEnv q bZ`: for any `n` (including
`0`) and any simulator `S` making `0` external queries at `Finset.univ`, the ideal run times out
for `fuel < ucPullBridgeFuel bZ 0 = 2 * bZ + 1` and completes from `2 * bZ + 1` on, while the real
dummy-adversary run completes from `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. -/
theorem eval_run_ucTypedPushSystem_univ_probe_threshold {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    (π : Protocol n In Out NQ NR) (φ : Protocol n In Out BackQ BackR)
    (S : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    {κ : ℕ} (hS0 : (S κ Finset.univ).IsExtQueryBounded 0)
    (q : RoutedNetQ n In NQ) (bZ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem φ S Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) := by
  intro real ideal
  obtain ⟨hilo, hihi⟩ := eval_run_repeatPushProbeEnv_of_zero_ext φ S Finset.univ q κ z bZ (hS0 q)
  obtain ⟨hrlo, hrhi⟩ := eval_run_repeatPushProbeEnv_dummy π Finset.univ q κ z bZ
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [← typedPushGame, ← typedPushGame]
  split_ifs with hf₁
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrlo fuel₁ hf₁) (hihi fuel₂ hf₂)]
    simp
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrhi fuel₁ (by omega)) (hihi fuel₂ hf₂)]
    simp

/-- Two-query asymmetric fuel threshold on `pushProbeEnv q`: when `Sym κ Cset = H κ Cset` handles
`q` via two deterministic ideal-protocol queries `q₁`, `q₂`, the ideal run times out for `fuel ≤ 6`
and completes from `7` on, whereas the real dummy-adversary run completes from `5`. -/
theorem eval_run_ucTypedPushSystem_twoQuery_probe_threshold {n : ℕ}
    {In Out NQ NR BackQ BackR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out BackQ BackR)
    (Sym H : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (Cset : Finset (Fin n)) (κ : ℕ) (z : List Bool) (q : RoutedNetQ n In NQ)
    (q₁ q₂ : RoutedNetQ n In BackQ) (rep : RoutedNetR Out NR) (hSym : Sym κ Cset = H κ Cset)
    (hH : ∀ s, ∃ k : RoutedNetR Out BackR → (H κ Cset).State,
      ((H κ Cset).handle q).run s =
        queryNet q₁ >>= fun r => queryNet q₂ >>= fun _ => pure (rep, k r))
    (hφ₁ : ∀ sP, ∃ r₁ sP', (ucProtoComp φ κ Cset).handle ⟨.netQuery, q₁⟩ sP =
      pure (.emit .netReply r₁, sP'))
    (hφ₂ : ∀ sP, ∃ r₂ sP', (ucProtoComp φ κ Cset).handle ⟨.netQuery, q₂⟩ sP =
      pure (.emit .netReply r₂, sP')) :
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem φ Sym Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro real ideal
  have hideal : ideal = ucTypedPushSystem φ H Cset (pushProbeEnv q) κ :=
    ucTypedPushSystem_adv_congr φ Sym H Cset (pushProbeEnv q) κ hSym
  obtain ⟨hlo, hhi, hadv⟩ := eval_run_typedPush_pushProbeEnv_two_ext_threshold π φ H Cset q κ z
    fun sA _ sP _ =>
      let ⟨k, ha⟩ := hH sA
      let ⟨r₁, sP₁, hp₁⟩ := hφ₁ sP
      let ⟨r₂, sP₂, hp₂⟩ := hφ₂ sP₁
      ⟨q₁, r₁, sP₁, fun _ => q₂, r₂, sP₂, fun a₁ _ => (rep, k a₁), ha, hp₁, hp₂⟩
  rw [hideal]
  refine ⟨hlo, hhi, fun fuel₁ fuel₂ hf₁ => ?_⟩
  rw [hadv fuel₁ fuel₂]
  split_ifs <;> first | rfl | omega

end Cslib.Crypto.Protocols.UC
