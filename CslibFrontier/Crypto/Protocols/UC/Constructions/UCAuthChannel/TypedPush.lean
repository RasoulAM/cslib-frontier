/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Certificates
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.HybridCert
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Push-semantics (`UC.TypedPush`) authenticated channel from signatures

This module lifts `authChannelProtocol D`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Defs.lean`) into `UC.TypedPush` via
`ucTypedPushSystem` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`; `#8377`, `#11047`, `#5293`, `#10521`).
All results are original library constructions.

* **Ideal-`fsig` layer:** exact `PMF (Option Bool)` equality, zero timeout, zero-error
  `Game.IndistinguishableWithin`, and `Computational.Close` across all `C : Finset (Fin 2)` at
  `ucPullBridgeFuel bZ tA` (real) and `ucPullBridgeFuel bZ (tA * 3)` (ideal).
* **Composed `sigProtocol S` layer:** `authChannelSigProtocol D S` with `authChannelSigSim D S`
  (`≤ 6` external queries per activation, independent of `S.keyGen`/`S.sign` coins) achieves zero
  timeout and reachable-run sampling budgets at `ucPullBridgeFuel bZ tA` and
  `ucPullBridgeFuel bZ (tA * 6)`, exact `0` error for `(0 : Fin 2) ∈ C`, and concrete
  `Game.advantage` and `CloseTo` (TV distance on `PMF (Option Bool)`) bounds via `ucForger` on
  `Computational.innerTester` (`≤ 2 * (max tA 1 * bZ)` signing queries) for `(0 : Fin 2) ∉ C`.
* **Asymptotic layer:** via
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/HybridCert.lean` and
  `sigExecCutSource`, proves `Computational.Close` from `S.EUFCMA` and assumption-free closed
  `IsPPT encBool` output laws.
* **Separations:** single-step sharpness of `ucPullBridgeFuel bZ 1` for all `bZ : ℕ` and an
  insecure-signature forgery break (`advantage = 1` against every simulator and ideal fuel).

## Model boundary

* **Embedded pull-bridge `UC.TypedPush`, not native push or ITM UC:** quantifies strictly over
  `ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native
  `PushComponent` or `EnvComponent` machines; no equivalence to ITM UC ([Canetti2004],
  [Canetti2020]) is claimed.
* **Two fixed parties, one message, static corruption, no `fcert`:** sender `0` and receiver `1`
  carry one message under static `C : Finset (Fin 2)`. No `fcert` functionality exists in this
  library; `authChannelProtocol D` embeds a non-replaceable `fauth D.key` and replaces only `fsig`.
* **Sealed-key corrupted sender:** in `sigResource S`, a corrupted sender `(0 : Fin 2) ∈ C` neither
  learns `sk` nor chooses `pk`. For `C = {1}`, `(0 : Fin 2) ∉ C` and the adversary can invoke party
  `1`'s `.verify` port on `sigProtocol S` directly, so `C = {1}` stays in the EUF-CMA regime.
* **No monolithic `Adversary.IsPPT` for `authChannelSigSim`:**
  `authChannelSig_typedPush_close_of_eufCma` proves `Computational.Close` (uniform strict-PPT
  auxiliary-input samplers, not non-uniform advice) with explicit query/fuel bounds, not
  `Computational.EmulatesOn`, `Computational.Realizes`, or `Computational.BoundedEmulation`.
  Because `sigSim S` does not clamp off-support `sk` and `.tickSign` can append a signature longer
  than the constant-size tick request, no standalone `Adversary.IsPPT` is proved for
  `authChannelSigSim D S` (`#5293`, `#8377`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthChanSigQ`, `AuthChanSigR`, `authChannelSigProtocol`,
  `authChannelSigSim`, `authChannelSigNetPort`: composed protocol, simulator, and routed port.
* `Cslib.Crypto.Protocols.UC.authRepeatAdvEnv`, `authSigForgeEnv`: separation environments for
  fuel-timeout sharpness and insecure-signature forgery.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_run_authChannel_typedPush`,
  `isQueryBounded_run_authChannelSig_typedPush`, `eval_run_authChannelSig_typedPush_none_eq_zero`,
  `isQueryBounded_ucForger_authChannel`: reachable-run sampling, zero-timeout, and forger
  signing-query bounds (using the pull-model budgets of
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/HybridCert.lean`).
* `Cslib.Crypto.Protocols.UC.eval_run_authChannel_typedPush_eq`,
  `authChannel_typedPush_indistinguishableWithin`, `authChannel_typedPush_close`: ideal-`fsig`
  exact-zero lifts.
* `Cslib.Crypto.Protocols.UC.eval_run_authChannelSig_typedPush_of_mem`,
  `authChannelSig_typedPush_corrupt_indistinguishableWithin`,
  `advantage_authChannelSig_typedPush_le_eufCma`, `closeTo_run_authChannelSig_typedPush_le_eufCma`:
  concrete corrupted-sender exact-zero and honest-sender EUF-CMA bounds.
* `Cslib.Crypto.Protocols.UC.authChannelSig_typedPush_close_of_eufCma`,
  `isPPT_exec_authChannelSig_typedPush`: asymptotic `Computational.Close` from `S.EUFCMA` and
  closed `IsPPT encBool` output laws.
* `Cslib.Crypto.Protocols.UC.eval_run_authChannelSig_typedPush_fuel_sharp`,
  `authSigForgeEnv_withinCalls`, `advantage_authChannelSig_typedPush_forge_eq_one`: sharpness and
  boundary separations.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239, August 15, 2004 revision): background context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: background context only.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 13.1
  (Attack Game 13.1 and Definition 13.2, pp. 529–530): `WordSignatureScheme.EUFCMA` context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open TypedPush (ucTypedPushSystem ucTypedPushGame ucPullBridgeFuel ucEnvComp ucAdvComp ucProtoComp
  ucEnvAction PushRole SchedulerState SystemState EnvDelivery EnvOutcome runFrom)
open scoped NNReal

/-! ### Composed protocol, simulator, and routed word port -/

/-- Routed network queries of `authChannelSigProtocol D S`. -/
abbrev AuthChanSigQ : Type :=
  RoutedNetQ 2 AuthInput (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigNetQ)

/-- Routed network replies of `authChannelSigProtocol D S`. -/
abbrev AuthChanSigR : Type :=
  RoutedNetR (List Bool) (AuthChanNetR ⊕ RoutedNetR SigOutput Unit)

/-- `authChannelProtocol D` with `fsig` replaced by `sigProtocol S` (the embedded key-registration
channel `fauth D.key` stays internal). -/
abbrev authChannelSigProtocol (D : AuthChanDomains) (S : WordSignatureScheme) :
    Protocol 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigNetQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput Unit) :=
  compose (authChannelProtocol D) (sigProtocol S)

/-- Black-box simulator for `authChannelSigProtocol D S` against `fauth D.msg` and
`dummyAdversary`. -/
abbrev authChannelSigSim (D : AuthChanDomains) (S : WordSignatureScheme) :
    ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      AuthChanSigQ AuthChanSigR :=
  compSim (authChannelSim D) (hybridSim (sigSim S))

/-- Routed binary word port of `authChannelSigProtocol D S`. -/
abbrev authChannelSigNetPort : WordPort AuthChanSigQ AuthChanSigR :=
  Computational.outerNetPort authPartyPort authChanRawPort sigPartyPort sigTickPort

/-! ### Call, external-query, and reachable-run sampling budgets -/

section Budgets

private theorem isBounded_fauth_zero (dom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fauth dom).toProtocol κ C).IsBounded 0 :=
  isBounded_toProtocol (fauth dom) κ C (.pure _ 0) (fun _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)

private theorem isBounded_authChannelSim (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    (authChannelSim D κ C).IsBounded 3 := by
  simpa using authChannelSim_polyBounded D κ C

/-- Reachable-run sampling budgets for the ideal-`fsig` `ucTypedPushSystem` runs of
`authChannelProtocol D` (real) and `fauth D.msg` with `compSim (authChannelSim D) A` (ideal). -/
theorem isQueryBounded_run_authChannel_typedPush (D : AuthChanDomains) {Q R : Type}
    {A : Adversary 2 Q R AuthChanRealQ AuthChanRealR} {C : Finset (Fin 2)}
    {Z : Environment 2 AuthInput (List Bool) Q R} {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel₁ fuel₂ : ℕ) :
    (TypedPush.run (ucTypedPushSystem (compose (authChannelProtocol D) fsig.toProtocol) A C Z κ)
      z fuel₁).IsQueryBounded (tA + fuel₁ * max tZ tA) ∧
    (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol (compSim (authChannelSim D) A)
      C Z κ) z fuel₂).IsQueryBounded
      (ucCompSimBound 3 tA + fuel₂ * max tZ (ucCompSimBound 3 tA)) := by
  have hf := isBounded_toProtocol fsig κ C (.pure _ 0) (fun _ _ _ => .pure _ 0)
    (fun _ _ => .pure _ 0)
  have hP := isBounded_compose_authChannel D fsig.toProtocol κ 0 C hf.1
    (fun p s => hf.2 (.inl p) s) (fun q s => hf.2 (.inr q) s)
  have hR := TypedPush.isQueryBounded_run_ucTypedPushSystem hP hA hZ fuel₁
  have hI := TypedPush.isQueryBounded_run_ucTypedPushSystem (A := compSim (authChannelSim D) A)
    (isBounded_fauth_zero D.msg κ C) (hA.comp (isBounded_authChannelSim D κ C)) hZ fuel₂
  simpa only [ucCompSimBound, Nat.add_zero, Nat.max_zero] using And.intro hR hI

/-- Reachable-run sampling budgets for the composed `sigProtocol S` `ucTypedPushSystem` runs of
`authChannelSigProtocol D S` (real) and `fauth D.msg` with `compSim (authChannelSigSim D S) A`
(ideal), given sampling budgets `qKG` and `qSign` on `S.keyGen κ` and `S.sign`. -/
theorem isQueryBounded_run_authChannelSig_typedPush (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} {A : Adversary 2 Q R AuthChanSigQ AuthChanSigR} {C : Finset (Fin 2)}
    {Z : Environment 2 AuthInput (List Bool) Q R} {κ qKG qSign tA tZ : ℕ} {z : List Bool}
    (hKG : (S.keyGen κ).IsQueryBounded qKG)
    (hSign : ∀ sk msg, (S.sign sk msg).IsQueryBounded qSign)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel₁ fuel₂ : ℕ) :
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol D S) A C Z κ) z fuel₁).IsQueryBounded
      (tA + max qKG qSign + fuel₁ * max tZ (max tA (max qKG qSign))) ∧
    (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol
      (compSim (authChannelSigSim D S) A) C Z κ) z fuel₂).IsQueryBounded
      (ucCompSimBound (max qKG (qSign + 6)) tA +
        fuel₂ * max tZ (ucCompSimBound (max qKG (qSign + 6)) tA)) := by
  have hR := TypedPush.isQueryBounded_run_ucTypedPushSystem
    (isBounded_authChannelSigProtocol D S κ C hKG hSign) hA hZ fuel₁
  have hI := TypedPush.isQueryBounded_run_ucTypedPushSystem (A := compSim (authChannelSigSim D S) A)
    (isBounded_fauth_zero D.msg κ C) (hA.comp (isBounded_authChannelSigSim D S κ C hKG hSign))
    hZ fuel₂
  simpa only [ucCompSimBound, Nat.add_zero, Nat.max_zero] using And.intro hR hI

/-- Zero-timeout completion for both real and ideal `ucTypedPushSystem` runs of
`authChannelSigProtocol D S` at `ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * 6)`. -/
theorem eval_run_authChannelSig_typedPush_none_eq_zero (D : AuthChanDomains)
    (S : WordSignatureScheme) {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : (Z κ z).IsQueryBounded bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 6) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol D S) A C Z κ) z fuel₁).eval none = 0 ∧
    (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol
      (compSim (authChannelSigSim D S) A) C Z κ) z fuel₂).eval none = 0 :=
  ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
      (hA.comp (isExtQueryBounded_authChannelSigSim D S κ C)) hfuel₂⟩

/-- Signing-query bound for `ucForger` on `Computational.innerTester (authChannelProtocol D) C A Z`:
at most `2 * (max tA 1 * bZ)` signing queries, ignoring private coin draws. -/
theorem isQueryBounded_ucForger_authChannel (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) (draw : Computational.Sampler)
    (κ : ℕ) (pk : List Bool) {bZ tA : ℕ} (hA : (A κ C).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded bZ) :
    (ucForger S C (Computational.innerTester (authChannelProtocol D) C A Z) draw κ pk
      ).IsQueryBounded (2 * (max tA 1 * bZ)) := by
  have hP := isBounded_authChannelProtocol D κ C
  have hW : (hybridWrap (NQ := RoutedNetQ 2 SigInput SigNetQ) (NR := RoutedNetR SigOutput Unit)
      (authChannelProtocol D κ C)).IsBounded 2 := by
    refine ⟨hP.1, fun q s => ?_⟩
    rcases q with p | oq | sq
    · exact isQueryBounded_liftParty (hP.2 (.inl p) s)
    · refine isQueryBounded_liftParty ?_
      let s' : (authChannelProtocol D κ C).State := s
      change OracleComp.IsQueryBounded
        ((Sum.inl <$> (authChannelProtocol D κ C).handle (.inr oq)).run s') 2
      rw [StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inr oq) s')
    · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr sq)))).bind fun _ => .pure _ 0).mono
        (by omega)
  refine isQueryBounded_ucForger S C _ draw κ _ pk fun z hz => ?_
  have hAZ := Machine.isExtQueryBounded_link
    (Machine.isExtQueryBounded_liftRight (partySpec 2 AuthInput (List Bool)) hA) (hZ z hz)
  exact Machine.isExtQueryBounded_link (isBounded_routeCorrupt C hW).isExtQueryBounded hAZ

end Budgets

/-! ### Ideal-`fsig` `TypedPush` lift (exact zero error, all static corruptions) -/

section IdealSigLift

/-- Exact `PMF (Option Bool)` equality and zero-timeout completion for the ideal-`fsig`
`ucTypedPushSystem` run of `authChannelProtocol D` against `fauth D.msg` with
`compSim (authChannelSim D) A`, for every static corruption set `C : Finset (Fin 2)`. -/
theorem eval_run_authChannel_typedPush_eq (D : AuthChanDomains) {Q R : Type}
    (A : Adversary 2 Q R AuthChanRealQ AuthChanRealR) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : (Z κ z).IsQueryBounded bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 3) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (compose (authChannelProtocol D) fsig.toProtocol) A C Z κ)
      z fuel₁).eval =
      (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol (compSim (authChannelSim D) A)
        C Z κ) z fuel₂).eval ∧
    (TypedPush.run (ucTypedPushSystem (compose (authChannelProtocol D) fsig.toProtocol) A C Z κ)
      z fuel₁).eval none = 0 ∧
    (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol (compSim (authChannelSim D) A)
      C Z κ) z fuel₂).eval none = 0 := by
  have hS := hA.comp (isBounded_authChannelSim D κ C).isExtQueryBounded
  refine ⟨?_, TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ hS hfuel₂⟩
  rw [TypedPush.eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ (compSim (authChannelSim D) A) C Z κ z hZ hS hfuel₂,
    exec_eq_exec_dummy, eval_exec_authChannel_eq, ← exec_compSim]

/-- Zero-error concrete `Game.IndistinguishableWithin` on `ucTypedPushGame` for the ideal-`fsig`
authenticated channel over arbitrary `{Resource : Type*}` and `Within`. -/
theorem authChannel_typedPush_indistinguishableWithin (D : AuthChanDomains)
    {Q R : Type} {Resource : Type*} (A : Adversary 2 Q R AuthChanRealQ AuthChanRealR)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool) Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * 3) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose (authChannelProtocol D) fsig.toProtocol) A fuel₁)
      (ucTypedPushGame (fauth D.msg).toProtocol (compSim (authChannelSim D) A) fuel₂)
      Within (fun _ _ => 0) :=
  TypedPush.ucTypedPushGame_indistinguishableWithin
    (authChannel_indistinguishableWithin D A Within)
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, tA * 3, hZ, hA.comp (isBounded_authChannelSim D κ test.corrupted).isExtQueryBounded,
        hf₂⟩)

/-- Zero-error `Computational.Close` (no `IsPPT` or `D.Efficient` premise) for the ideal-`fsig`
`ucTypedPushSystem` executions, lifted via `TypedPush.typedPush_of_close`. -/
theorem authChannel_typedPush_close (D : AuthChanDomains) {Q R : Type}
    (A : Adversary 2 Q R AuthChanRealQ AuthChanRealR) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 3) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (compose (authChannelProtocol D) fsig.toProtocol) A C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fauth D.msg).toProtocol (compSim (authChannelSim D) A) C Z κ) z (fuel κ z)) :=
  TypedPush.typedPush_of_close (authChannel_close D A C Z) hZ hA
    (fun κ => (hA κ).comp (isBounded_authChannelSim D κ C).isExtQueryBounded)
    (fun κ z => le_trans (by
      dsimp only [ucPullBridgeFuel]
      nlinarith) (hfuel κ z)) hfuel

end IdealSigLift

/-! ### Composed `sigProtocol S` concrete and asymptotic `TypedPush` bounds -/

section Composed

private theorem eval_exec_authChannelSig_real (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    (exec (authChannelSigProtocol D S) A C Z κ z).eval =
      (exec (sigProtocol S) (dummyAdversary 2 _ _) C
        (Computational.innerTester (authChannelProtocol D) C A Z) κ z).eval := by
  rw [authChannelSigProtocol, exec_eq_exec_dummy, exec_compose_dummy]

private theorem eval_exec_authChannelSig_ideal (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    (exec (fauth D.msg).toProtocol (compSim (authChannelSigSim D S) A) C Z κ z).eval =
      (exec fsig.toProtocol (sigSim S) C
        (Computational.innerTester (authChannelProtocol D) C A Z) κ z).eval := by
  rw [exec_compSim, authChannelSigSim, exec_compSim, ← eval_exec_authChannel_eq,
    ← exec_eq_exec_dummy, eval_exec_compose_hybridSim]

private theorem eval_exec_authChannelSig_of_mem (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    (exec (authChannelSigProtocol D S) A C Z κ z).eval =
      (exec (fauth D.msg).toProtocol (compSim (authChannelSigSim D S) A) C Z κ z).eval := by
  rw [eval_exec_authChannelSig_real, eval_exec_sigProtocol_of_mem S _ h0, exec_compSim,
    absorbAdversary_dummy, ← eval_exec_authChannelSig_ideal]

/-- Corrupted-sender exact-zero `PMF (Option Bool)` equality (covering `C = {0}` and `C = {0, 1}`
under `sigResource S`'s sealed-key boundary, where the adversary neither learns `sk` nor chooses
`pk`), with no EUF-CMA assumption. -/
theorem eval_run_authChannelSig_typedPush_of_mem (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : (Z κ z).IsQueryBounded bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 6) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol D S) A C Z κ) z fuel₁).eval =
      (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol
        (compSim (authChannelSigSim D S) A) C Z κ) z fuel₂).eval := by
  rw [TypedPush.eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ (compSim (authChannelSigSim D S) A) C Z κ z hZ
      (hA.comp (isExtQueryBounded_authChannelSigSim D S κ C)) hfuel₂,
    eval_exec_authChannelSig_of_mem D S A h0 Z κ z]

/-- Zero-error concrete `Game.IndistinguishableWithin` on `ucTypedPushGame` for corrupted sender
`(0 : Fin 2) ∈ test.corrupted` (sealed-key boundary of `sigResource S`), over arbitrary
`{Resource : Type*}` and `Within`. -/
theorem authChannelSig_typedPush_corrupt_indistinguishableWithin (D : AuthChanDomains)
    (S : WordSignatureScheme) {Q R : Type} {Resource : Type*}
    (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool) Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test → (0 : Fin 2) ∈ test.corrupted ∧
      ∃ bZ tA, (test.env κ test.aux).IsQueryBounded bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * 6) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (authChannelSigProtocol D S) A fuel₁)
      (ucTypedPushGame (fauth D.msg).toProtocol (compSim (authChannelSigSim D S) A) fuel₂)
      Within (fun _ _ => 0) :=
  TypedPush.ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      change Game.advantage (exec _ A _ _ κ _).eval (exec _ _ _ _ κ _).eval ≤ 0
      rw [eval_exec_authChannelSig_of_mem D S A (hsuff κ r test hw).1, Game.advantage_self])
    (fun κ r test hw =>
      let ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw =>
      let ⟨_, bZ, tA, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, tA * 6, hZ, hA.comp (isExtQueryBounded_authChannelSigSim D S κ test.corrupted), hf₂⟩)

/-- Concrete sampled push-semantics EUF-CMA advantage bound for `authChannelSigProtocol D S` vs
`fauth D.msg` with `compSim (authChannelSigSim D S) A`: `0` when `(0 : Fin 2) ∈ C` (sealed-key
corrupted sender), and at most the EUF-CMA success probability of `ucForger` on
`Computational.innerTester (authChannelProtocol D) C A Z` when `(0 : Fin 2) ∉ C` (`∅` and `{1}`). -/
theorem advantage_authChannelSig_typedPush_le_eufCma (D : AuthChanDomains) (S : WordSignatureScheme)
    {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) (draw : Computational.Sampler) (κ : ℕ)
    {bZ fuel₁ fuel₂ : List Bool → ℕ} {tA : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (tA * 6) ≤ fuel₂ z) :
    Game.advantage
      (Computational.sampled (fun k z => TypedPush.exec
        (ucTypedPushSystem (authChannelSigProtocol D S) A C Z k) z (fuel₁ z)) draw κ)
      (Computational.sampled (fun k z => TypedPush.exec (ucTypedPushSystem (fauth D.msg).toProtocol
        (compSim (authChannelSigSim D S) A) C Z k) z (fuel₂ z)) draw κ) ≤
      if (0 : Fin 2) ∈ C then 0
      else Game.succProbability (S.eufCmaGame
        (ucForger S C (Computational.innerTester (authChannelProtocol D) C A Z) draw) κ).eval := by
  have hR : Computational.sampled (fun k z => TypedPush.exec
      (ucTypedPushSystem (authChannelSigProtocol D S) A C Z k) z (fuel₁ z)) draw κ =
      Computational.sampled (exec (authChannelSigProtocol D S) A C Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      TypedPush.eval_exec_ucTypedPushSystem _ A C Z κ z (hZ z hz) hA (hfuel₁ z hz)
  have hI : Computational.sampled (fun k z => TypedPush.exec (ucTypedPushSystem
      (fauth D.msg).toProtocol (compSim (authChannelSigSim D S) A) C Z k) z (fuel₂ z)) draw κ =
      Computational.sampled
        (exec (fauth D.msg).toProtocol (compSim (authChannelSigSim D S) A) C Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      TypedPush.eval_exec_ucTypedPushSystem _ (compSim (authChannelSigSim D S) A) C Z κ z (hZ z hz)
        (hA.comp (isExtQueryBounded_authChannelSigSim D S κ C)) (hfuel₂ z hz)
  rw [hR, hI]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, Computational.sampled,
      eval_exec_authChannelSig_of_mem D S A h0 Z κ, Game.advantage_self, le_rfl]
  · simp only [h0, ↓reduceIte, Computational.sampled, eval_exec_authChannelSig_real,
      eval_exec_authChannelSig_ideal]
    simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using
      advantage_sigProtocol_le_eufCma S (dummyAdversary 2 _ _) h0
        (Computational.innerTester (authChannelProtocol D) C A Z) draw κ

/-- Pointwise total-variation-distance (`CloseTo`) bound on the `PMF (Option Bool)` output laws of
`TypedPush.run` (including the `none` timeout outcome) for `authChannelSigProtocol D S` vs
`fauth D.msg` with `compSim (authChannelSigSim D S) A`. -/
theorem closeTo_run_authChannelSig_typedPush_le_eufCma (D : AuthChanDomains)
    (S : WordSignatureScheme) {Q R : Type} (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : (Z κ z).IsQueryBounded bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 6) ≤ fuel₂) :
    CloseTo
      (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol D S) A C Z κ) z fuel₁).eval
      (TypedPush.run (ucTypedPushSystem (fauth D.msg).toProtocol
        (compSim (authChannelSigSim D S) A) C Z κ) z fuel₂).eval
      (if (0 : Fin 2) ∈ C then 0
        else Game.succProbability (S.eufCmaGame (ucForger S C
          (Computational.innerTester (authChannelProtocol D) C A Z) (fun _ => pure z)) κ).eval :
          ℝ≥0) := by
  have hS := hA.comp (isExtQueryBounded_authChannelSigSim D S κ C)
  rw [TypedPush.eval_run_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem _ (compSim (authChannelSigSim D S) A) C Z κ z hZ hS hfuel₂]
  refine CloseTo.map (Game.closeTo_iff_advantage_le.mpr ?_) some
  have hadv := advantage_authChannelSig_typedPush_le_eufCma D S A C Z (fun _ => pure z) κ
    (bZ := fun _ => bZ) (fuel₁ := fun _ => fuel₁) (fuel₂ := fun _ => fuel₂)
    (fun z' hz' => by
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz'
      exact hz' ▸ hZ)
    hA (fun _ _ => hfuel₁) (fun _ _ => hfuel₂)
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    TypedPush.eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_exec_ucTypedPushSystem _ (compSim (authChannelSigSim D S) A) C Z κ z hZ hS
      hfuel₂] using hadv

private theorem innerTester_authChannel_tests_sigExecCut {D : AuthChanDomains} (hD : D.Efficient)
    {Q R : Type} {ctl : WordPort Q R} {A : Adversary 2 Q R AuthChanSigQ AuthChanSigR}
    (hA : A.IsPPT authChannelSigNetPort ctl)
    (hACost : AdversaryRequestCostBounded authChannelSigNetPort ctl A)
    (C : Finset (Fin 2)) {Z : Environment 2 AuthInput (List Bool) Q R}
    (hZ : Z.IsPPT authPartyPort ctl) (hZCost : HasPolyRequestCost authPartyPort ctl Z) :
    (sigExecCutSource sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) C (Computational.innerTester (authChannelProtocol D) C A Z) := by
  have hP := isPPT_authChannelProtocol D hD
  have hidx := WordPort.computable_partyIndex (n := 2) authIn
  have hAZCost := hasPolyRequestCost_absorbAdversary authPartyPort authChannelSigNetPort ctl
    hACost C Z hZCost
  have capA := (hA.liftAdversary (party := authPartyPort)).replyCapOn_of_cost C Z hZCost
  have capP := ((hP.hybridWrap (nq := sigRealNetPort)).routeCorrupt hidx).replyCapOn_of_cost
    C (absorbAdversary C A Z) hAZCost
  exact ⟨Computational.innerTester_ppt_of_cuts hP hidx hA hZ capA capP,
    ((isRequestCostBounded_authChannelProtocol
      (hD.dom_length.imp fun _ hℓ _ _ hw => hℓ _ _ (hw.imp_right .inl))).routeCorrupt_hybridWrap
      sigRealNetPort).link C hAZCost⟩

/-- Asymptotic `Computational.Close` (not `Computational.EmulatesOn`, `Computational.Realizes`, or
ITM UC; no standalone monolithic `Adversary.IsPPT` is proved for `authChannelSigSim D S`, `#5293`,
`#8377`) between the embedded `ucTypedPushSystem` executions of `authChannelSigProtocol D S` and
`(fauth D.msg).toProtocol` with `compSim (authChannelSigSim D S) A`, from `S.EUFCMA` via
`TypedPush.typedPush_of_close` and `sig_execCut_dummy_witness`. -/
theorem authChannelSig_typedPush_close_of_eufCma (D : AuthChanDomains) (hD : D.Efficient)
    (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type} (ctl : WordPort Q R)
    (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) (hA : A.IsPPT authChannelSigNetPort ctl)
    (hACost : AdversaryRequestCostBounded authChannelSigNetPort ctl A)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : Z.IsPPT authPartyPort ctl) (hZCost : HasPolyRequestCost authPartyPort ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 6) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (authChannelSigProtocol D S) A C Z κ)
        z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (fauth D.msg).toProtocol
        (compSim (authChannelSigSim D S) A) C Z κ) z (fuel κ z)) := by
  have hinner := (sig_execCut_dummy_witness S hS).close C _
    (innerTester_authChannel_tests_sigExecCut hD hA hACost C hZ hZCost)
  have hpull := Game.Indistinguishable.trans
    (Computational.Close.of_eval_eq (eval_exec_authChannelSig_real D S A C Z))
    (Game.Indistinguishable.trans hinner (Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_authChannelSig_ideal D S A C Z κ z).symm))
  exact TypedPush.typedPush_of_close hpull hZq hAq
    (fun κ => (hAq κ).comp (isExtQueryBounded_authChannelSigSim D S κ C))
    (fun κ z => le_trans (by
      dsimp only [ucPullBridgeFuel]
      nlinarith) (hfuel κ z)) hfuel

/-- Assumption-free closed uniform strict-PPT `IsPPT encBool` output laws for both real and ideal
embedded `ucTypedPushSystem` runs of `authChannelSigProtocol D S` (no `S.EUFCMA` premise; does not
give a standalone monolithic `Adversary.IsPPT` for `authChannelSigSim D S`). -/
theorem isPPT_exec_authChannelSig_typedPush (D : AuthChanDomains) (hD : D.Efficient)
    (S : WordSignatureScheme) {Q R : Type} (ctl : WordPort Q R)
    (A : Adversary 2 Q R AuthChanSigQ AuthChanSigR) (hA : A.IsPPT authChannelSigNetPort ctl)
    (hACost : AdversaryRequestCostBounded authChannelSigNetPort ctl A)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : Z.IsPPT authPartyPort ctl) (hZCost : HasPolyRequestCost authPartyPort ctl Z)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, (Z κ z).IsQueryBounded (bZ κ z)) (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * 6) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (authChannelSigProtocol D S) A C Z κ) z (fuel₁ κ z)) ∧
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (fauth D.msg).toProtocol
      (compSim (authChannelSigSim D S) A) C Z κ) z (fuel₂ κ z)) := by
  have ht := innerTester_authChannel_tests_sigExecCut hD hA hACost C hZ hZCost
  refine ⟨(isPPT_real_exec_sig_execCut S sigRealNetPort
      sigExecCutSource_eligible_dummy C ht).congr fun κ z => ?_,
    (isPPT_ideal_exec_sig_execCut S sigRealNetPort
      sigExecCutSource_eligible_dummy C ht).congr fun κ z => ?_⟩
  · rw [TypedPush.eval_exec_ucTypedPushSystem _ A C Z κ z (hZq κ z) (hAq κ) (hfuel₁ κ z),
      eval_exec_authChannelSig_real]
  · rw [TypedPush.eval_exec_ucTypedPushSystem _ (compSim (authChannelSigSim D S) A) C Z κ z
        (hZq κ z) ((hAq κ).comp (isExtQueryBounded_authChannelSigSim D S κ C)) (hfuel₂ κ z),
      eval_exec_authChannelSig_ideal, exec_compSim, absorbAdversary_dummy]

end Composed

/-! ### Sharpness and boundary separations in `ucTypedPushSystem` -/

section Separations

private abbrev SigExecSpec := execSpec 2 AuthInput (List Bool) AuthChanSigQ AuthChanSigR

/-- Environment issuing `bZ` repeated adversary queries `q` and then deciding `true`. -/
@[expose] def authRepeatAdvEnv (q : AuthChanSigQ) :
    ℕ → Environment 2 AuthInput (List Bool) AuthChanSigQ AuthChanSigR
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => ProbOracleComp.query (.inr q) >>= fun _ => authRepeatAdvEnv q k κ z

/-- Eight-query environment attempting to forge delivery of `m` (with candidate signature `σ`) after
honest sender `0` submits `m₀`, then polling receiver `1` for `some m`. -/
@[expose] def authSigForgeEnv (m₀ m σ : List Bool) :
    Environment 2 AuthInput (List Bool) AuthChanSigQ AuthChanSigR := fun _ _ =>
  ProbOracleComp.query (.inl ((0 : Fin 2), .send m₀)) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr .tickKeyGen)))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickSender)))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inl (.inr .release))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr (.deliver m σ))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr .tickVerify)))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickReceiver)))) >>= fun _ =>
  ProbOracleComp.query (.inl ((1 : Fin 2), .recv)) >>= fun r =>
  pure (r == some m)

private theorem eval_run_eq_pure_none_of_le {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : TypedPush.PortSig} {nSig : Node → TypedPush.PortSig}
    (sys : TypedPush.TypedSystem eSig nSig) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hle : fuel₁ ≤ fuel₂) (h : (TypedPush.run sys z fuel₂).eval = PMF.pure none) :
    (TypedPush.run sys z fuel₁).eval = PMF.pure none := by
  have ha := TypedPush.eval_run_none_antitone sys z hle
  rw [h, PMF.pure_apply, ite_eq_left rfl] at ha
  have hs := (PMF.apply_eq_one_iff _ none).mp (le_antisymm (PMF.coe_le_one _ none) ha)
  rw [← PMF.map_id (TypedPush.run sys z fuel₁).eval, PMF.map_eq_pure_iff]
  exact fun x hx => Set.mem_singleton_iff.mp (hs ▸ hx)

private theorem eval_runFrom_repeat_none (D : AuthChanDomains) (S : WordSignatureScheme)
    (C : Finset (Fin 2)) (q : AuthChanSigQ) (bZ κ : ℕ) (z : List Bool) :
    ∀ (k : ℕ) (ts : SchedulerState _ _)
      (st : SystemState (ucTypedPushSystem (authChannelSigProtocol D S) (dummyAdversary 2 _ _) C
        (authRepeatAdvEnv q bZ) κ)) (d : EnvDelivery _),
      ts.output = none → ts.halted = ∅ → ts.token = .env d → st.node .adv = .idle () →
      (ucEnvComp (authRepeatAdvEnv q bZ) κ).handle d st.env =
        ucEnvAction <$> advance (authRepeatAdvEnv q k κ z) →
      ((runFrom (ucTypedPushSystem (authChannelSigProtocol D S) (dummyAdversary 2 _ _) C
        (authRepeatAdvEnv q bZ) κ) (4 * k) ts st).eval).map (fun x => x.1.output) =
        PMF.pure none := by
  intro k
  induction k with
  | zero =>
    intro ts st _ ho _ _ _ _
    simp [TypedPush.runFrom_zero, ho]
  | succ k ih =>
    intro ts st d ho hh ht hadv hE
    let sys := ucTypedPushSystem (authChannelSigProtocol D S) (dummyAdversary 2 _ _) C
      (authRepeatAdvEnv q bZ) κ
    let ts₁ := ts.stepEnv sys.wiring (.emit .advQuery q)
    let ts₂ := ts₁.stepNode sys.wiring .adv (.emit .netQuery q)
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega,
      TypedPush.runFrom_succ_env_of_pure sys _ ho ht
        (out := .emit .advQuery q) (e' := some ⟨.inr q, fun _ => authRepeatAdvEnv q k κ z⟩) hE,
      TypedPush.runFrom_succ_node_of_pure sys _ (ts := ts₁) (i := .adv) (input := ⟨.advQuery, q⟩)
        ho rfl (by simp [ts₁, hh])
        (out := .emit .netQuery q) (s' := .waiting fun r => pure (r, ())) (by
          change (ucAdvComp (dummyAdversary 2 _ _) κ C).handle ⟨.advQuery, q⟩ (st.node .adv) = _
          rw [hadv]
          rfl),
      TypedPush.runFrom_succ_node sys _ (ts := ts₂) (i := .proto) (input := ⟨.netQuery, q⟩)
        ho rfl (by simp [ts₂, ts₁, hh])]
    dsimp only [sys, ucTypedPushSystem, TypedPush.execSystem, ucProtoComp]
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.map_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
    let ts₃ := ts₂.stepNode sys.wiring .proto (.emit .netReply y.1)
    let st₃ : SystemState sys :=
      (({ env := some ⟨.inr q, fun _ => authRepeatAdvEnv q k κ z⟩,
          node := st.node } : SystemState sys).updateNode .adv
        (.waiting fun r => pure (r, ()))).updateNode .proto y.2
    change ((runFrom sys (4 * k + 1) ts₃ st₃).eval).map (fun x => x.1.output) = PMF.pure none
    rw [TypedPush.runFrom_succ_node_of_pure sys (4 * k) (ts := ts₃) (st := st₃) (i := .adv)
      (input := ⟨.netReply, y.1⟩) ho rfl (by simp [ts₃, ts₂, ts₁, hh])
      (out := .emit .advReply y.1) (s' := .idle ()) rfl]
    exact ih _ _ (.deliver ⟨.advReply, y.1⟩) ho (by simp [ts₃, ts₂, ts₁, hh]) rfl rfl rfl

/-- Exact single-step sharpness of `ucPullBridgeFuel bZ 1` (`= 4 * bZ + 1`) for
`authChannelSigProtocol D S` with `dummyAdversary`: `authRepeatAdvEnv q bZ` makes at most `bZ`
calls, times out (`PMF.pure none`) for every `fuel < ucPullBridgeFuel bZ 1`, and outputs
`PMF.pure (some true)` for every `fuel ≥ ucPullBridgeFuel bZ 1`. -/
theorem eval_run_authChannelSig_typedPush_fuel_sharp (D : AuthChanDomains)
    (S : WordSignatureScheme) (C : Finset (Fin 2)) (q : AuthChanSigQ) (bZ κ : ℕ) (z : List Bool) :
    ucWithinCalls κ bZ ⟨C, authRepeatAdvEnv q bZ, z⟩ ∧
    (∀ fuel < ucPullBridgeFuel bZ 1,
      (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol D S) (dummyAdversary 2 _ _) C
        (authRepeatAdvEnv q bZ) κ) z fuel).eval = PMF.pure none) ∧
    (∀ fuel, ucPullBridgeFuel bZ 1 ≤ fuel →
      (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol D S) (dummyAdversary 2 _ _) C
        (authRepeatAdvEnv q bZ) κ) z fuel).eval = PMF.pure (some true)) := by
  have hcalls : OracleComp.IsQueryBounded (authRepeatAdvEnv q bZ κ z) bZ := by
    induction bZ with
    | zero => exact .pure _ 0
    | succ k ih =>
      exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))).bind fun _ => ih).mono
        (by omega)
  refine ⟨hcalls, fun fuel hlt => ?_, fun fuel hge => ?_⟩
  · refine eval_run_eq_pure_none_of_le _ z (fuel₂ := 4 * bZ) (by
      dsimp only [ucPullBridgeFuel] at hlt
      omega) ?_
    rw [TypedPush.eval_run, TypedPush.eval_init_ucTypedPushSystem]
    simp only [pmf_norm]
    exact PMF.bind_eq_pure_of_forall_mem_support fun ⟨⟩ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        eval_runFrom_repeat_none D S C q bZ κ z bZ _ _ (.start z) rfl rfl rfl rfl rfl
  · rw [TypedPush.eval_run_ucTypedPushSystem _ (dummyAdversary 2 _ _) C _ κ z
      (hcalls.of_le fun u => by cases u <;> simp) (Machine.isExtQueryBounded_id _) hge,
      exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, PMF.map_bind]
    have htrue : ∀ k (s : (corruptRouter C (authChannelSigProtocol D S κ C)).State),
        (Machine.closeEval ((corruptRouter C (authChannelSigProtocol D S κ C)).runFrom
          (authRepeatAdvEnv q k κ z) s)).map Prod.fst = PMF.pure true := by
      intro k
      induction k with
      | zero => exact fun _ => by simp [authRepeatAdvEnv]
      | succ k ih =>
        intro s
        rw [authRepeatAdvEnv, Machine.closeEval_runFrom, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.map_bind]
        exact PMF.bind_eq_pure_of_forall_mem_support fun y _ => by
          simpa only [Machine.closeEval_runFrom] using ih y.2
    exact PMF.bind_eq_pure_of_forall_mem_support fun s _ => by
      rw [htrue bZ s, PMF.pure_map]

/-- `authSigForgeEnv m₀ m σ` makes at most `8` total calls (and zero private coin draws). -/
theorem authSigForgeEnv_withinCalls (m₀ m σ z : List Bool) (C : Finset (Fin 2)) (κ : ℕ) :
    ucWithinCalls κ 8 ⟨C, authSigForgeEnv m₀ m σ, z⟩ := by
  have hq : ∀ {q} {k : SigExecSpec q → ProbOracleComp SigExecSpec Bool} {n : ℕ},
      (∀ r, OracleComp.IsQueryBounded (k r) n) →
      OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (n + 1) :=
    fun hk => ((OracleComp.IsCostBounded.query _).bind hk).mono (by omega)
  exact hq fun _ => hq fun _ => hq fun _ => hq fun _ =>
    hq fun _ => hq fun _ => hq fun _ => hq fun _ => .pure _ 0

private def forgeTail (m : List Bool) :
    Option (List AuthChanSigQ) → ProbOracleComp SigExecSpec Bool
  | none => pure false
  | some [] => ProbOracleComp.query (.inl ((1 : Fin 2), .recv)) >>= fun r => pure (r == some m)
  | some (q :: qs) => ProbOracleComp.query (.inr q) >>= fun _ => forgeTail m (some qs)

private structure ForgeInv (m : List Bool) (ts : SchedulerState
    (TypedPush.ucEnvSig 2 AuthInput (List Bool) AuthChanSigQ AuthChanSigR)
    (TypedPush.ucNodeSig 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      AuthChanSigQ AuthChanSigR)) (sE : Option (TypedPush.UCEnvCont 2 AuthInput
      (List Bool) AuthChanSigQ AuthChanSigR)) (sP : AuthState) : Prop where
  out : ts.output ≠ some true
  msg : sP.slot.msg ≠ some m
  tok : match ts.token with
    | .node .proto ⟨.partyQuery, ((0 : Fin 2), .send w)⟩ => w ≠ m
    | .env (.deliver ⟨.partyReply, o⟩) => o ≠ some m
    | _ => True
  env : match sE with
    | some ⟨.inl _, k⟩ => ∃ qs, ∀ o, o ≠ some m → k o = forgeTail m qs
    | some ⟨.inr _, k⟩ => ∃ qs, ∀ r, k r = forgeTail m (some qs)
    | none => True

private theorem forgeInv_step {D : AuthChanDomains} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    {Sim m₀ m σ} (hne : m₀ ≠ m) {κ ts} {st : SystemState (ucTypedPushSystem
      (fauth D.msg).toProtocol Sim C (authSigForgeEnv m₀ m σ) κ)} {y}
    (h : ForgeInv m ts st.env (st.node .proto)) (hy : y ∈ (TypedPush.step _ ts st).eval.support) :
    ForgeInv m y.1 y.2.env (y.2.node .proto) := by
  let sys := ucTypedPushSystem (fauth D.msg).toProtocol Sim C (authSigForgeEnv m₀ m σ) κ
  rcases ho : ts.output with _ | _
  on_goal 2 =>
    supp_cases hy [TypedPush.step, ho]
    exact h
  rcases ht : ts.token with d | ⟨i, inp⟩
  · supp_cases hy [TypedPush.step, ho, ht, bind_pure_comp] with ⟨⟨o, e'⟩, hs, rfl⟩
    have htail {qs} (he : (o, e') ∈ (ucEnvAction <$> advance (forgeTail m qs)).eval.support) :
        ForgeInv m (ts.stepEnv sys.wiring o) e' (st.node .proto) := by
      rcases qs with _ | (_ | ⟨q, qs⟩) <;>
        rw [forgeTail, show advance _ = pure _ from rfl, map_pure, ProbComp.eval_pure] at he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp he)
      · exact ⟨by simp, h.msg, h.tok, trivial⟩
      · exact ⟨by simp [ho], h.msg, trivial,
          ⟨none, fun _ hr => by simp [forgeTail, beq_false_of_ne hr]⟩⟩
      · exact ⟨by simp [ho], h.msg, trivial, ⟨qs, fun _ => rfl⟩⟩
    rcases d with _ | ⟨⟨_ | _⟩, v⟩ | _ <;> rcases hE : st.env with _ | ⟨_ | _, k⟩ <;>
      simp only [ucTypedPushSystem, TypedPush.execSystem, ucEnvComp, hE] at hs
    on_goal 5 =>
      obtain ⟨qs, hk⟩ : ∃ qs, ∀ r, r ≠ some m → k r = forgeTail m qs := by simpa [hE] using h.env
      exact htail (hk v (by simpa only [ht] using h.tok) ▸ hs)
    on_goal 8 =>
      obtain ⟨qs, hk⟩ : ∃ qs, ∀ r, k r = forgeTail m (some qs) := by simpa [hE] using h.env
      exact htail (hk v ▸ hs)
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs)
    all_goals first
      | exact ⟨by simp [ho], h.msg, hne, ⟨some [.inr (.inr (.inr .tickKeyGen)),
          .inr (.inl (.inr .tickSender)), .inr (.inl (.inl (.inr .release))),
          .inr (.inl (.inr (.deliver m σ))), .inr (.inr (.inr .tickVerify)),
          .inr (.inl (.inr .tickReceiver))], fun _ _ => by simp [forgeTail]⟩⟩
      | exact ⟨by simp, h.msg, h.tok, hE ▸ h.env⟩
  by_cases hhal : i ∈ ts.halted
  · supp_cases hy [TypedPush.step, ho, ht, hhal]
    exact ⟨by simp, h.msg, trivial, h.env⟩
  supp_cases hy [TypedPush.step, ho, ht, hhal, bind_pure_comp] with ⟨⟨o, s'⟩, hs, rfl⟩
  cases i
  · rcases o with (⟨_ | _⟩) | _ | _ <;> exact ⟨h.out, h.msg, trivial, h.env⟩
  rcases inp with ⟨_ | _, val⟩ <;> supp_cases hs [ucTypedPushSystem, TypedPush.execSystem,
      ucProtoComp, bind_pure_comp] with ⟨⟨r, s''⟩, hr, hpair⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  · rcases val with ⟨j, u⟩
    by_cases hj : j ∈ C
    on_goal 1 => rw [corruptRouter_handle_inl_of_mem _ _ hj] at hr
    on_goal 2 => rw [corruptRouter_handle_inl_of_notMem _ _ hj] at hr
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr)
    on_goal 2 => obtain ⟨-, -, -, hnew⟩ := AuthState.input_facts D.msg j u _
    all_goals refine ⟨h.out, ?_, ?_, h.env⟩
    on_goal 1 => exact h.msg
    on_goal 2 => exact fun hm => (hnew m hm).elim h.msg fun ⟨hj0, hu, _⟩ =>
      (show m ≠ m by simpa only [hj0 ▸ hu ▸ ht] using h.tok) rfl
    all_goals cases u <;> dsimp only [AuthState.input, AuthSlot.read] <;> (try split_ifs) <;>
      first | exact h.msg | simp [ucTypedPushSystem, TypedPush.execSystem,
        TypedPush.pushWiring, TypedPush.ActiveToken.ofDest]
  · have hnet := fauth_corruptRouter_handle_inr D.msg κ C val (st.node .proto)
    rw [show _ = pure _ from hnet] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr)
    obtain ⟨-, -, hmsg, -⟩ := authRouted_facts D.msg C val _
    exact ⟨h.out, (hmsg h0).symm ▸ h.msg, trivial, h.env⟩

private theorem eval_exec_fauth_forge_false (D : AuthChanDomains) (Sim) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {m₀ m : List Bool} (hne : m₀ ≠ m) (σ z : List Bool) (κ fuel : ℕ) :
    (TypedPush.exec (ucTypedPushSystem (fauth D.msg).toProtocol Sim C
      (authSigForgeEnv m₀ m σ) κ) z fuel).eval = PMF.pure false := by
  let sys := ucTypedPushSystem (fauth D.msg).toProtocol Sim C (authSigForgeEnv m₀ m σ) κ
  rw [TypedPush.eval_exec, TypedPush.eval_run, TypedPush.eval_init_ucTypedPushSystem]
  simp only [pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sA _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun sP hsP => ?_
  obtain rfl : sP = { secParam := κ } := (PMF.mem_support_pure_iff _ _).mp hsP
  let st₀ : SystemState sys := ⟨none, fun i => PushRole.rec (.idle sA) { secParam := κ } i⟩
  refine PMF.map_eq_pure_iff.mpr fun x hx => ?_
  have hinv := ProbComp.iterate_invariant fuel (fun x => TypedPush.step sys x.1 x.2)
    (SchedulerState.initial z, st₀) (fun _ x => ForgeInv m x.1 x.2.env (x.2.node .proto))
    ⟨by simp [SchedulerState.initial], by simp, trivial, trivial⟩
    (fun _ _ _ h _ hy => forgeInv_step h0 hne h hy) x hx
  rcases ho : x.1.output with _ | (_ | _) <;> first | exact absurd ho hinv.out | simp

/-- Insecure-signature forgery separation in `ucTypedPushSystem`: when `0 ∉ C`, `1 ∉ C`, `m₀ ≠ m`
are in `D.msg κ`, and every key pair in `(S.keyGen κ).eval.support` has `D.key κ pk = true` and
`S.verify pk m σ = true`, `authSigForgeEnv m₀ m σ` outputs `true` in the real run (for
`fuel₁ ≥ ucPullBridgeFuel 8 1`) and `false` in the ideal `fauth D.msg` run against **every**
simulator `Sim` (no query or runtime bound) and **every** `fuel₂ : ℕ`, giving `advantage = 1`. -/
theorem advantage_authChannelSig_typedPush_forge_eq_one (D : AuthChanDomains)
    (S : WordSignatureScheme)
    (Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      AuthChanSigQ AuthChanSigR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    {m₀ m σ : List Bool} (hne : m₀ ≠ m) (κ : ℕ) (z : List Bool) (hm₀ : D.msg κ m₀ = true)
    (hm : D.msg κ m = true) (hforge : ∀ keys ∈ (S.keyGen κ).eval.support,
      D.key κ keys.1 = true ∧ S.verify keys.1 m σ = true)
    {fuel₁ : ℕ} (hfuel₁ : ucPullBridgeFuel 8 1 ≤ fuel₁) (fuel₂ : ℕ) :
    (TypedPush.exec (ucTypedPushSystem (authChannelSigProtocol D S) (dummyAdversary 2 _ _) C
      (authSigForgeEnv m₀ m σ) κ) z fuel₁).eval = PMF.pure true ∧
    (TypedPush.exec (ucTypedPushSystem (fauth D.msg).toProtocol Sim C
      (authSigForgeEnv m₀ m σ) κ) z fuel₂).eval = PMF.pure false ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (authChannelSigProtocol D S)
        (dummyAdversary 2 _ _) C (authSigForgeEnv m₀ m σ) κ) z fuel₁).eval
      (TypedPush.exec (ucTypedPushSystem (fauth D.msg).toProtocol Sim C
        (authSigForgeEnv m₀ m σ) κ) z fuel₂).eval = 1 := by
  have hreal : (TypedPush.exec (ucTypedPushSystem (authChannelSigProtocol D S)
      (dummyAdversary 2 _ _) C (authSigForgeEnv m₀ m σ) κ) z fuel₁).eval = PMF.pure true := by
    rw [TypedPush.eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) C _ κ z
        ((authSigForgeEnv_withinCalls m₀ m σ z C κ).of_le fun u => by cases u <;> simp)
        (Machine.isExtQueryBounded_id _) hfuel₁, exec_dummyAdversary,
      Machine.eval_run_eq_bind_closeEval]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s₀ hs₀ => ?_
    simp only [corruptRouter, authChannelSigProtocol, compose, Machine.comp, hybridWrap,
      hybridWrapWith, authChannelProtocol, sigProtocol, HybridFunctionality.close,
      HybridFunctionality.toMachine, sigHybrid, sigResource, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind] at hs₀
    supp_cases hs₀ with ⟨_, ⟨_, ⟨⟨pk, sk⟩, hkeys, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hpk, hver⟩ : D.key κ pk = true ∧ S.verify pk m σ = true := hforge (pk, sk) hkeys
    have hrel : ∀ s : AuthState, (fauth D.key).routedStep C (.inr .release) s =
        pure (authRouted D.key C (.inr .release) s) := fauth_routedStep_run D.key C _
    have hsm : ∀ {σ ι : Type} {spec : ι → Type} {α β : Type} (g : α → β)
        (f : StateT σ (ProbOracleComp spec) α) (s : σ),
        (g <$> f) s = (fun p => (g p.1, p.2)) <$> f s := StateT.run_map
    have hcomp : ∀ {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
        (A : Machine J E) (P : Machine I J) q s, (A.comp P).handle q s =
          (fun ((a, b), c) => (a, b, c)) <$> P.runFrom (A.handle q s.1) s.2 := fun _ _ _ _ => rfl
    uc_norm! [authSigForgeEnv, corruptRouter, routeNet, authChannelSigProtocol, compose, hcomp,
      hybridWrap, hybridWrapWith, authChannelProtocol, sigProtocol, HybridFunctionality.close,
      HybridFunctionality.toMachine, sigHybrid, sigResource, queryParty, queryAdv, hrel, hsm,
      StateT.run, StateT.lift, SigScript.program, AuthChanState.clean, AuthChanState.onSend,
      AuthChanState.fresh, AuthChanState.onWire, AuthChanState.senderTick, AuthChanState.register,
      AuthChanState.onDeliver, AuthChanState.receiverTick, AuthChanState.output,
      AuthChanState.wireReply, AuthWireQ.party, AuthState.input, AuthState.backdoor,
      AuthSlot.submit, AuthSlot.read, AuthSlot.release, authRouted, routedPure_inr,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, h0, h1, hm₀, hm, hpk, hver,
      ↓reduceIte, one_ne_zero, zero_ne_one, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Bool.and_self, Bool.true_and, Bool.false_and, Option.isNone_none, Option.isNone_some,
      Option.isSome_none, Option.isSome_some, Option.all_none, Option.all_some,
      Option.filter_none, Option.filter_some, Option.map_some, Option.map_none, beq_self_eq_true]
  have hideal := eval_exec_fauth_forge_false D Sim h0 hne σ z κ fuel₂
  exact ⟨hreal, hideal, by simp [hreal, hideal, Game.advantage_pure_false, Game.succProbability]⟩

end Separations

/-! ### Closed inline non-vacuity and sharpness witnesses -/

section Examples

private def lenDom (κ : ℕ) (w : List Bool) : Bool := decide (w.length ≤ κ)
private def lenAuthDomains : AuthChanDomains := ⟨lenDom, lenDom, lenDom⟩

private theorem lenAuthDomains_efficient : lenAuthDomains.Efficient := by
  have h : ComputableInPolyTime (fun x : ℕ × List Bool => lenDom x.1 x.2)
      (encProd encUnary encBits) encBool := by realize_ppt [lenDom]
  exact ⟨h, h, h, Polynomial.X, fun _ _ hw => by
    rcases hw with hw | hw | hw <;> simpa [lenAuthDomains, lenDom] using hw⟩

private theorem isPPT_authSigForgeEnv (m₀ m σ : List Bool) :
    (authSigForgeEnv m₀ m σ).IsPPT authPartyPort authChannelSigNetPort := by
  let I := WordInterface.exec authPartyPort authChannelSigNetPort
  have hign : ∀ (q : (Fin 2 × AuthInput) ⊕ AuthChanSigQ) {k : ProbOracleComp SigExecSpec Bool},
      IsOraclePPTOn encEnvParam encBool (fun e => ProbOracleComp.lowerWith I e.replyBound k) →
      IsOraclePPTOn encEnvParam encBool (fun e => ProbOracleComp.lowerWith I e.replyBound
        (ProbOracleComp.query q >>= fun _ => k)) := fun q {_} hk =>
    I.isOraclePPTOn_lowerWith_queryIgnore (fun _ => q) (.const _) (.const _)
      (by realize_ppt) hk
  refine hign _ (hign _ (hign _ (hign _ (hign _ (hign _ (hign _ ?_))))))
  refine (I.isOraclePPTOn_lowerWith_queryBind (ea := encEnvParam) (ec := encBool)
    (lim := EnvParam.replyBound) (q := fun _ => .inl ((1 : Fin 2), .recv))
    (k := fun _ w => pure (w == authPartyPort.reply (some m)))
    (.const _) (.const _) (by realize_ppt) (by
      simp only [ProbOracleComp.lowerWith_pure]
      realize_ppt)).congr fun _ _ o t' => congrArg (fun p => ProbOracleComp.runWith o p t') ?_
  simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
  exact bind_congr fun r => congrArg pure (by
    simp [I, WordInterface.sum, WordInterface.net, authPartyPort.reply.injective.eq_iff])

private theorem hasPolyRequestCost_authSigForgeEnv (m₀ m σ : List Bool) :
    HasPolyRequestCost authPartyPort authChannelSigNetPort (authSigForgeEnv m₀ m σ) := by
  let I := WordInterface.exec authPartyPort authChannelSigNetPort
  have hq : ∀ (q : (Fin 2 × AuthInput) ⊕ AuthChanSigQ)
      {k : SigExecSpec q → ProbOracleComp SigExecSpec Bool} {n : ℕ},
      (∀ r, OracleComp.IsCostBounded I.requestCost (k r) n) →
      OracleComp.IsCostBounded I.requestCost (ProbOracleComp.query q >>= k)
        (((I.request q).length + 1) + n) :=
    fun q {_ _} hk => (OracleComp.IsCostBounded.query (Sum.inr q)).bind hk
  exact ⟨fun _ => _, .const _, fun _ _ =>
    hq _ fun _ => hq _ fun _ => hq _ fun _ => hq _ fun _ =>
      hq _ fun _ => hq _ fun _ => hq _ fun _ => hq _ fun _ => .pure _ 0⟩

/-- Non-vacuity: ideal-`fsig` honest completeness, composed `C = {0}` exact-zero, `C = {1}` closed
`IsPPT encBool`, and conditional `Computational.Close` from `S.EUFCMA` on `lenAuthDomains`. -/
private example (S : WordSignatureScheme) :
    let d := dummyAdversary 2 AuthChanSigQ AuthChanSigR
    let Z := authSigForgeEnv [false] [true] []
    Game.succProbability (TypedPush.exec (ucTypedPushSystem
      (compose (authChannelProtocol lenAuthDomains) fsig.toProtocol) (dummyAdversary 2 _ _) ∅
      (authHonestDeliverEnv [true] [false] [] true) 1) [] 41).eval = 1 ∧
    (∀ κ, (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol lenAuthDomains S) d {0} Z κ)
      [] 33).eval = (TypedPush.run (ucTypedPushSystem (fauth lenAuthDomains.msg).toProtocol
        (compSim (authChannelSigSim lenAuthDomains S) d) {0} Z κ) [] 113).eval) ∧
    (S.EUFCMA → ∀ C, Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem
        (authChannelSigProtocol lenAuthDomains S) d C Z κ) z 113)
      (fun κ z => TypedPush.exec (ucTypedPushSystem (fauth lenAuthDomains.msg).toProtocol
        (compSim (authChannelSigSim lenAuthDomains S) d) C Z κ) z 113)) ∧
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (authChannelSigProtocol lenAuthDomains S) d {1} Z κ) z 33) := by
  have hZq : ∀ κ z, (authSigForgeEnv [false] [true] [] κ z).IsQueryBounded 8 :=
    fun κ z => (authSigForgeEnv_withinCalls _ _ _ z ∅ κ).of_le fun u => by cases u <;> simp
  have hAq := fun (_ : ℕ) => Machine.isExtQueryBounded_id (netSpec AuthChanSigQ AuthChanSigR)
  have hAp := Adversary.isPPT_dummyAdversary 2 authChannelSigNetPort
  have hAc := adversaryRequestCostBounded_dummyAdversary 2 authChannelSigNetPort
  refine ⟨?_, fun κ => eval_run_authChannelSig_typedPush_of_mem _ S _ (by simp) _ κ []
      (hZq κ []) (hAq κ) (by decide) (by decide),
    fun hS C => authChannelSig_typedPush_close_of_eufCma _ lenAuthDomains_efficient S hS _ _ hAp hAc
      C _ (isPPT_authSigForgeEnv _ _ _) (hasPolyRequestCost_authSigForgeEnv _ _ _) hZq hAq
      (fun _ _ => by decide),
    (isPPT_exec_authChannelSig_typedPush _ lenAuthDomains_efficient S _ _ hAp hAc {1} _
      (isPPT_authSigForgeEnv _ _ _) (hasPolyRequestCost_authSigForgeEnv _ _ _) hZq hAq
      (fun _ _ => by decide) (fuel₂ := fun _ _ => 113) (fun _ _ => by decide)).1⟩
  rw [TypedPush.eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _) ∅ _ 1 []
    ((authHonestDeliverEnv_withinCalls ∅ [true] [false] [] true 1 []).of_le
      fun u => by cases u <;> simp) (Machine.isExtQueryBounded_id _) (by decide)]
  exact succProbability_authChannel_honestDeliver_eq_one lenAuthDomains 1 ∅ (by simp) (by simp)
    [true] [false] [] true (by decide) (by decide) []

/-- Fuel sharpness (timeout at `bZ = 0`, both sides at `bZ = 1, 3`) and timeout `advantage = 1`
vs `0` at `C = {0}` (`4` vs `5` real fuel against `15 = ucPullBridgeFuel 1 6` ideal fuel). -/
private example (S : WordSignatureScheme) :
    let d := dummyAdversary 2 AuthChanSigQ AuthChanSigR
    let q : AuthChanSigQ := .inl (0, .recv)
    let rExec := fun f => (TypedPush.exec (ucTypedPushSystem
      (authChannelSigProtocol lenAuthDomains S) d {0} (authRepeatAdvEnv q 1) 0) [] f).eval
    let iExec := (TypedPush.exec (ucTypedPushSystem (fauth lenAuthDomains.msg).toProtocol
      (compSim (authChannelSigSim lenAuthDomains S) d) {0} (authRepeatAdvEnv q 1) 0) [] 15).eval
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol lenAuthDomains S)
      d ∅ (authRepeatAdvEnv q 0) 0) [] 0).eval = PMF.pure none ∧
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol lenAuthDomains S)
      d ∅ (authRepeatAdvEnv q 3) 0) [] 12).eval = PMF.pure none ∧
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol lenAuthDomains S)
      d ∅ (authRepeatAdvEnv q 3) 0) [] 13).eval = PMF.pure (some true) ∧
    Game.advantage (rExec 4) iExec = 1 ∧ Game.advantage (rExec 5) iExec = 0 := by
  let q : AuthChanSigQ := .inl (0, .recv)
  obtain ⟨-, h0, -⟩ := eval_run_authChannelSig_typedPush_fuel_sharp lenAuthDomains S ∅ q 0 0 []
  obtain ⟨-, h3lo, h3hi⟩ := eval_run_authChannelSig_typedPush_fuel_sharp lenAuthDomains S ∅ q 3 0 []
  obtain ⟨hc1, h1lo, h1hi⟩ :=
    eval_run_authChannelSig_typedPush_fuel_sharp lenAuthDomains S {0} q 1 0 []
  have heq := eval_run_authChannelSig_typedPush_of_mem lenAuthDomains S (dummyAdversary 2 _ _)
    (C := {0}) (by simp) (authRepeatAdvEnv q 1) 0 []
    (hc1.of_le fun u => by cases u <;> simp) (Machine.isExtQueryBounded_id _)
    (fuel₁ := 5) (fuel₂ := 15) (by decide) (by decide)
  refine ⟨h0 0 (by decide), h3lo 12 (by decide), h3hi 13 (by decide), ?_, by
    dsimp only
    rw [TypedPush.eval_exec, TypedPush.eval_exec, heq, Game.advantage_self]⟩
  dsimp only
  rw [TypedPush.eval_exec, TypedPush.eval_exec, h1lo 4 (by decide), ← heq, h1hi 5 (by decide),
    PMF.pure_map, PMF.pure_map, Game.advantage_comm]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- Always-accepting `WordSignatureScheme` refutes `Computational.Close` against every simulator and
ideal fuel schedule, showing `S.EUFCMA` is essential, and exercises the sampling-budget theorem. -/
private example (Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
    AuthChanSigQ AuthChanSigR) (fuel₂ : ℕ → List Bool → ℕ) :
    let badSig : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
        keyGen_ppt := by realize_ppt, sign_ppt := by realize_ppt, verify_polyTime := by realize_ppt
        verify_sign := fun _ _ _ _ _ _ _ => rfl }
    (TypedPush.run (ucTypedPushSystem (authChannelSigProtocol lenAuthDomains badSig)
      (dummyAdversary 2 _ _) ∅ (authSigForgeEnv [false] [true] []) 1) [] 33).IsQueryBounded 265 ∧
    ¬ Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (authChannelSigProtocol lenAuthDomains badSig)
        (dummyAdversary 2 _ _) ∅ (authSigForgeEnv [false] [true] []) κ) z 113)
      (fun κ z => TypedPush.exec (ucTypedPushSystem (fauth lenAuthDomains.msg).toProtocol
        Sim ∅ (authSigForgeEnv [false] [true] []) κ) z (fuel₂ κ z)) := by
  intro badSig
  refine ⟨(isQueryBounded_run_authChannelSig_typedPush lenAuthDomains badSig
    (A := dummyAdversary 2 AuthChanSigQ AuthChanSigR) (tA := 1)
    (qKG := 0) (qSign := 0) (.pure _ 0) (fun _ _ => .pure _ 0) (Machine.isBounded_id _)
    (authSigForgeEnv_withinCalls [false] [true] [] [] ∅ 1) 33 113).1, fun hclose => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hclose (fun _ => pure []) (by realize_ppt) 0).eventually_lt_const zero_lt_one)
  let κ := max N 1
  have hlt := hN κ (le_max_left _ _)
  obtain ⟨-, -, h1⟩ := advantage_authChannelSig_typedPush_forge_eq_one lenAuthDomains badSig Sim
    (C := ∅) (by simp) (by simp) (m₀ := [false]) (m := [true]) (σ := []) (by decide) κ []
    (by simp [lenAuthDomains, lenDom, κ]) (by simp [lenAuthDomains, lenDom, κ])
    (fun keys hk => by
      simp only [badSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
      subst hk
      simp [lenAuthDomains, lenDom, badSig])
    (fuel₁ := 113) (by decide) (fuel₂ κ [])
  simp [Computational.sampled, h1] at hlt

end Examples

end Cslib.Crypto.Protocols.UC
