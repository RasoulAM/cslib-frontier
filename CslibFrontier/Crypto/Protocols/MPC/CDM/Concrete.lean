/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CDM
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete View Privacy, Correctness, and Refutations for CDM Multiplication

This module provides concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` companions for
`CslibFrontier.Crypto.Protocols.MPC.CDM`:

1. **Concrete view-only privacy (`Game.IndistinguishableWithin` with error `0`):**
   - `mulRealViewGame`, `mulSimViewGame`: concrete distinguishing experiments comparing the
     restricted coalition views of `mulProtocol P ρ` with `mulViewSim P ρ I`.
   - `mulProtocol_view_indistinguishableWithin`: lifts `map_restrict_evalWith_mulProtocol` to a
     `0`-error `Game.IndistinguishableWithin` bound for every unauthorized coalition
     `¬ P.Accepts I` over arbitrary `{Within}`.
   - `mulFreshSharingViewGame`, `mulProtocol_freshSharing_indistinguishableWithin`: lifts
     `bind_map_restrict_evalWith_mulProtocol_eq` to `0`-error secret independence on fresh sharings
     of `(a, b)` vs `(a', b')` for unauthorized coalitions `¬ P.Accepts I`.
2. **Concrete multiplication correctness (`Game.SuccWithin` with error `0`):**
   - `mulReconstructErrorGame`, `mulProtocol_reconstruct_succWithin`: lifts
     `linearReconstruct_output_mulProtocol_eq_mul` to a `0`-error `Game.SuccWithin` reconstruction
     guarantee for multiplicative `IsMultiplicative P ρ` and accepted coalitions `P.Accepts s`.
3. **Concrete authorized-coalition secret recovery and sharpness refutations:**
   - `mulSecretRecoveryGame`, `succProbability_mulSecretRecoveryGame_of_not_accepts`,
     `mulProtocol_secretRecovery_succWithin`: samples the first secret `a` uniformly over `F`,
     bounding every unauthorized coalition `¬ P.Accepts I` to exact success probability
     `1 / |F|`.
   - `authorizedSecretRecoverer`, `succProbability_mulSecretRecoveryGame_authorized`,
     `not_mulSecretRecovery_succWithin_of_accepts`:
     any accepted coalition `P.Accepts I` recovers the sampled secret `a` with probability `1`.
   - `authorizedSecretDistinguisher`, `advantage_mulFreshSharingViewGame_ne_of_accepts`,
     `not_mulFreshSharing_indistinguishableWithin_of_accepts`: exact `1`-advantage distinguishing
     refutation between `(a₀, b)` and `(a₁, b)` whenever `P.Accepts I` and `a₀ ≠ a₁`.
   - `mulFreshSharing_privacy_iff_not_accepts`: exact concrete dichotomy characterizing
     unauthorized vs authorized coalitions for `mulProtocol`.
   - `not_mulProtocol_reconstruct_succWithin_zeroRecomb`: exact `1`-probability correctness failure
     when `ρ = 0` and `a * b ≠ 0` against the constant-`true` tester `fun _ => pure true`.

As in `CslibFrontier.Crypto.Protocols.MPC.CDM`, privacy here is view-only rather than joint
view-and-output `PerfectSemiHonestPrivate` and uses an unrestricted `ProbComp` simulator without a
PPT efficiency certificate (tracked in #5293).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CDM.mulRealViewGame`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulSimViewGame`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulFreshSharingViewGame`: concrete view-privacy games for
  `mulProtocol`.
* `Cslib.Crypto.Protocols.MPC.CDM.mulReconstructErrorGame`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulSecretRecoveryGame`: concrete correctness-failure and
  secret-recovery games.
* `Cslib.Crypto.Protocols.MPC.CDM.authorizedSecretRecoverer`,
  `Cslib.Crypto.Protocols.MPC.CDM.authorizedSecretDistinguisher`: `noncomputable`
  authorized-coalition attack witnesses using `Classical.choose` via `linearReconstruct`.

## Main results

* `Cslib.Crypto.Protocols.MPC.CDM.mulProtocol_view_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulProtocol_freshSharing_indistinguishableWithin`: `0`-error
  unauthorized-coalition view privacy bounds.
* `Cslib.Crypto.Protocols.MPC.CDM.mulProtocol_reconstruct_succWithin`: `0`-error concrete
  reconstruction correctness.
* `Cslib.Crypto.Protocols.MPC.CDM.mulProtocol_secretRecovery_succWithin`,
  `Cslib.Crypto.Protocols.MPC.CDM.not_mulSecretRecovery_succWithin_of_accepts`,
  `Cslib.Crypto.Protocols.MPC.CDM.not_mulFreshSharing_indistinguishableWithin_of_accepts`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulFreshSharing_privacy_iff_not_accepts`,
  `Cslib.Crypto.Protocols.MPC.CDM.not_mulProtocol_reconstruct_succWithin_zeroRecomb`:
  unauthorized recovery bound, arbitrary-`{Within}` refutations, and dichotomy.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CDM

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Circuits
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal ENNReal

section Games

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
  (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)

/-- Shorthand for coalition `I`'s party-view tuple type in `mulProtocol P ρ`. -/
abbrev MulViewTuple (I : Finset (Fin m)) : Type :=
  (i : I) → PartyView (MulInput P) (fun _ => LinearKey P)
    (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i.val

/-- Real concrete coalition view game for `mulProtocol P ρ` on input shares `uv`. -/
@[expose] noncomputable def mulRealViewGame (I : Finset (Fin m))
    (uv : (i : Fin m) → MulInput P i) (D : MulViewTuple P I → ProbComp Bool) (_ : ℕ) : Game :=
  (((mulProtocol P ρ).evalWith noOracleWorld uv).map (fun r => I.restrict r.fst)).bind fun v =>
    ProbComp.eval (D v)

/-- Simulated concrete coalition view game for `mulViewSim P ρ I` on `I.restrict uv`. -/
@[expose] noncomputable def mulSimViewGame (I : Finset (Fin m))
    (uv : (i : Fin m) → MulInput P i) (D : MulViewTuple P I → ProbComp Bool) (_ : ℕ) : Game :=
  ProbComp.eval ((mulViewSim P ρ I (I.restrict uv)) >>= D)

/-- Concrete fresh-sharing coalition view game for `mulProtocol P ρ`: samples independent
uniform sharing keys `(k₁, k₂)`, shares `(a, b)`, runs `mulProtocol P ρ`, and feeds `I`'s views
to distinguisher `D`. -/
@[expose] noncomputable def mulFreshSharingViewGame (I : Finset (Fin m)) (a b : F)
    (D : MulViewTuple P I → ProbComp Bool) (_ : ℕ) : Game :=
  ((PMF.uniformOfFintype (LinearKey P × LinearKey P)).bind fun k =>
      ((mulProtocol P ρ).evalWith noOracleWorld
        (fun i => (linearShare P k.fst a i, linearShare P k.snd b i))).map
        (fun r => I.restrict r.fst)).bind fun v => ProbComp.eval (D v)

/-- Concrete multiplication reconstruction failure game: runs `mulProtocol P ρ` on sharings of
`a` and `b` under `(k₁, k₂)`, reconstructs from coalition `s`, and outputs `true` iff the
reconstructed product differs from `a * b` and tester `A` accepts it. -/
@[expose] noncomputable def mulReconstructErrorGame (k₁ k₂ : LinearKey P) (a b : F)
    (s : Finset (Fin m)) (A : F → ProbComp Bool) (_ : ℕ) : Game :=
  ((mulProtocol P ρ).evalWith noOracleWorld
      (fun i => (linearShare P k₁ a i, linearShare P k₂ b i))).bind fun res =>
    let recVal := linearReconstruct P s (fun i => res.snd i.val)
    if recVal = a * b then PMF.pure false else ProbComp.eval (A recVal)

/-- Concrete secret-recovery game for `mulProtocol P ρ`: samples the first secret `a` uniformly
from `F` and sharing keys `(k₁, k₂)` for `(a, b)`, gives coalition `I`'s views to adversary `A`,
and outputs `true` iff `A` recovers `a`. -/
@[expose] noncomputable def mulSecretRecoveryGame (I : Finset (Fin m)) (b : F)
    (A : MulViewTuple P I → ProbComp F) (_ : ℕ) : Game :=
  (PMF.uniformOfFintype F).bind fun a =>
    ((PMF.uniformOfFintype (LinearKey P × LinearKey P)).bind fun k =>
        ((mulProtocol P ρ).evalWith noOracleWorld
          (fun i => (linearShare P k.fst a i, linearShare P k.snd b i))).map
          (fun r => I.restrict r.fst)).bind fun v =>
      (ProbComp.eval (A v)).map fun guess => decide (guess = a)

end Games

/-! ### Concrete unauthorized-coalition view privacy and correctness -/

section Positive

variable {F : Type} [Field F] [Fintype F] {m : ℕ}
  (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)

/-- For any unauthorized coalition `¬ P.Accepts I`, `mulRealViewGame` and `mulSimViewGame` have
distinguishing advantage `0`. -/
theorem mulView_advantage_eq_zero {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (uv : (i : Fin m) → MulInput P i) (D : MulViewTuple P I → ProbComp Bool) (r : ℕ) :
    Game.advantage (mulRealViewGame P ρ I uv D r) (mulSimViewGame P ρ I uv D r) = 0 := by
  simp only [mulRealViewGame, mulSimViewGame, ProbComp.eval_bind,
    map_restrict_evalWith_mulProtocol P ρ hI uv, Game.advantage_self]

/-- **Concrete `0`-error view privacy** (view-only with unrestricted `ProbComp` simulator; #5293):
for every unauthorized coalition `¬ P.Accepts I`, `mulRealViewGame` and `mulSimViewGame` are
`(Within, 0)`-indistinguishable over any `Within`. -/
theorem mulProtocol_view_indistinguishableWithin {Resource : Type*} {I : Finset (Fin m)}
    (hI : ¬ P.Accepts I)
    (Within : ℕ → Resource → (MulViewTuple P I → ProbComp Bool) → Prop)
    (uv : (i : Fin m) → MulInput P i) :
    Game.IndistinguishableWithin (mulRealViewGame P ρ I uv) (mulSimViewGame P ρ I uv)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => le_of_eq (mulView_advantage_eq_zero P ρ hI uv D _)

/-- **Concrete `0`-error secret independence on fresh sharings** (view-only real-view equality;
#5293): for any unauthorized coalition `¬ P.Accepts I` and any pairs `(a, b)` and `(a', b')`,
`mulFreshSharingViewGame` has distinguishing advantage `0` over any `Within`. -/
theorem mulProtocol_freshSharing_indistinguishableWithin {Resource : Type*} {I : Finset (Fin m)}
    (hI : ¬ P.Accepts I)
    (Within : ℕ → Resource → (MulViewTuple P I → ProbComp Bool) → Prop)
    (a b a' b' : F) :
    Game.IndistinguishableWithin (mulFreshSharingViewGame P ρ I a b)
      (mulFreshSharingViewGame P ρ I a' b') Within (fun _ _ => 0) := by
  intro _ _ D _
  simp only [mulFreshSharingViewGame, bind_map_restrict_evalWith_mulProtocol_eq P ρ hI a b a' b',
    Game.advantage_self, le_refl]

/-- **Concrete `0`-error multiplication correctness**: for a multiplicative recombination `ρ` and
an accepted coalition `P.Accepts s`, reconstruction fails with probability `0` over any `Within`. -/
theorem mulProtocol_reconstruct_succWithin [DecidableEq F] {Resource : Type*}
    (hρ : IsMultiplicative P ρ) (k₁ k₂ : LinearKey P) (a b : F)
    {s : Finset (Fin m)} (hs : P.Accepts s)
    (Within : ℕ → Resource → (F → ProbComp Bool) → Prop) :
    Game.SuccWithin (mulReconstructErrorGame P ρ k₁ k₂ a b s) Within (fun _ _ => 0) := by
  intro r _ A _
  refine (Game.succProbability_eq_zero_of_support fun out hout => ?_).le
  supp_cases hout [mulReconstructErrorGame] with ⟨res, hres, hout⟩
  simpa [linearReconstruct_output_mulProtocol_eq_mul P hρ k₁ k₂ a b hres hs] using hout

/-- For an unauthorized coalition `¬ P.Accepts I`, every adversary `A` wins
`mulSecretRecoveryGame` with exact probability `(Fintype.card F : ℝ≥0)⁻¹`. -/
theorem succProbability_mulSecretRecoveryGame_of_not_accepts [DecidableEq F]
    {I : Finset (Fin m)} (hI : ¬ P.Accepts I) (b : F)
    (A : MulViewTuple P I → ProbComp F) (r : ℕ) :
    Game.succProbability (mulSecretRecoveryGame P ρ I b A r) = (Fintype.card F : ℝ≥0)⁻¹ := by
  rw [Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_inv
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  simp only [mulSecretRecoveryGame]
  simp_rw [bind_map_restrict_evalWith_mulProtocol_eq P ρ hI _ b 0 b]
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun v => ?_
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun guess => ?_
  exact Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true guess

/-- **Concrete `|F|⁻¹`-error unauthorized secret-recovery bound**: when `¬ P.Accepts I`, any
adversary `A` recovers the uniformly sampled secret `a` with probability at most
`(Fintype.card F : ℝ≥0)⁻¹` over any `Within`. -/
theorem mulProtocol_secretRecovery_succWithin [DecidableEq F] {Resource : Type*}
    {I : Finset (Fin m)} (hI : ¬ P.Accepts I) (b : F)
    (Within : ℕ → Resource → (MulViewTuple P I → ProbComp F) → Prop) :
    Game.SuccWithin (mulSecretRecoveryGame P ρ I b) Within
      (fun _ _ => (Fintype.card F : ℝ≥0)⁻¹) :=
  fun _ _ A _ => le_of_eq (succProbability_mulSecretRecoveryGame_of_not_accepts P ρ hI b A _)

end Positive

/-! ### Concrete authorized-coalition secret recovery and sharpness refutations -/

section Attacks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
  (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)

/-- Authorized-coalition secret recovery strategy: reconstructs the first input secret from `I`'s
stored input shares via `linearReconstruct P I`. -/
@[expose] noncomputable def authorizedSecretRecoverer (I : Finset (Fin m)) :
    MulViewTuple P I → ProbComp F :=
  fun v => pure (linearReconstruct P I (fun i => (v i).input.fst))

/-- Authorized-coalition secret distinguisher comparing the reconstructed first input secret
against `a₀`. -/
@[expose] noncomputable def authorizedSecretDistinguisher (I : Finset (Fin m)) (a₀ : F) :
    MulViewTuple P I → ProbComp Bool :=
  fun v => pure (decide (linearReconstruct P I (fun i => (v i).input.fst) = a₀))

/-- Every execution of `mulSecretRecoveryGame` on an accepted coalition `P.Accepts I` lets
`authorizedSecretRecoverer P I` reconstruct the sampled secret `a` with probability `1`. -/
theorem succProbability_mulSecretRecoveryGame_authorized {I : Finset (Fin m)} (hI : P.Accepts I)
    (b : F) (r : ℕ) :
    Game.succProbability
      (mulSecretRecoveryGame P ρ I b (authorizedSecretRecoverer P I) r) = 1 := by
  refine Game.succProbability_eq_one_of_support fun out hout => ?_
  supp_cases hout [mulSecretRecoveryGame, authorizedSecretRecoverer, evalWith_mulProtocol]
  exact decide_eq_true (linearReconstruct_linearShare P _ _ hI)

/-- **Concrete authorized-coalition secret-recovery refutation** over arbitrary `{Within}`: when
`P.Accepts I` and `Within` admits `authorizedSecretRecoverer P I`, no recovery bound `ε κ r < 1`
can hold. -/
theorem not_mulSecretRecovery_succWithin_of_accepts {Resource : Type*} {I : Finset (Fin m)}
    (hI : P.Accepts I) (b : F)
    {Within : ℕ → Resource → (MulViewTuple P I → ProbComp F) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (authorizedSecretRecoverer P I)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (mulSecretRecoveryGame P ρ I b) Within ε := by
  intro hsucc
  have hle := hsucc κ r (authorizedSecretRecoverer P I) hA
  rw [succProbability_mulSecretRecoveryGame_authorized P ρ hI b κ] at hle
  exact (hlt.trans_le hle).false

/-- On an accepted coalition `P.Accepts I`, `authorizedSecretDistinguisher P I a₀` achieves
exact distinguishing advantage `1` on `mulFreshSharingViewGame` between any `a₀ ≠ a₁`. -/
theorem advantage_mulFreshSharingViewGame_ne_of_accepts {I : Finset (Fin m)} (hI : P.Accepts I)
    {a₀ a₁ : F} (hne : a₀ ≠ a₁) (b : F) (r : ℕ) :
    Game.advantage
      (mulFreshSharingViewGame P ρ I a₀ b (authorizedSecretDistinguisher P I a₀) r)
      (mulFreshSharingViewGame P ρ I a₁ b (authorizedSecretDistinguisher P I a₀) r) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun out hout => ?_)
    (fun out hout => ?_)
  · supp_cases hout [mulFreshSharingViewGame, authorizedSecretDistinguisher, evalWith_mulProtocol]
    exact decide_eq_true (linearReconstruct_linearShare P _ _ hI)
  · supp_cases hout [mulFreshSharingViewGame, authorizedSecretDistinguisher, evalWith_mulProtocol]
    exact decide_eq_false ((linearReconstruct_linearShare P _ _ hI).trans_ne hne.symm)

/-- **Concrete authorized-coalition view-privacy refutation** over arbitrary `{Within}`: whenever
`P.Accepts I`, `a₀ ≠ a₁`, and `Within` admits `authorizedSecretDistinguisher P I a₀`, no concrete
bound `ε κ r < 1` can hold on `mulFreshSharingViewGame`. -/
theorem not_mulFreshSharing_indistinguishableWithin_of_accepts {Resource : Type*}
    {I : Finset (Fin m)} (hI : P.Accepts I)
    {Within : ℕ → Resource → (MulViewTuple P I → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {a₀ a₁ : F} (hne : a₀ ≠ a₁) (b : F) {κ : ℕ} {r : Resource}
    (hD : Within κ r (authorizedSecretDistinguisher P I a₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (mulFreshSharingViewGame P ρ I a₀ b)
        (mulFreshSharingViewGame P ρ I a₁ b) Within ε := by
  intro h
  have hadv := h κ r (authorizedSecretDistinguisher P I a₀) hD
  rw [advantage_mulFreshSharingViewGame_ne_of_accepts P ρ hI hne b κ] at hadv
  exact (hlt.trans_le hadv).false

/-- **Exact concrete access-structure dichotomy** for `mulFreshSharingViewGame`: over any resource
predicate `Within` admitting `authorizedSecretDistinguisher P I 0` at some `(κ, r)`,
`mulProtocol P ρ` has `(Within, 0)` secret-independent fresh-sharing views iff `¬ P.Accepts I`. -/
theorem mulFreshSharing_privacy_iff_not_accepts {Resource : Type*} {I : Finset (Fin m)}
    (Within : ℕ → Resource → (MulViewTuple P I → ProbComp Bool) → Prop)
    (hD : ∃ κ r, Within κ r (authorizedSecretDistinguisher P I 0)) :
    (∀ a b a' b' : F, Game.IndistinguishableWithin (mulFreshSharingViewGame P ρ I a b)
      (mulFreshSharingViewGame P ρ I a' b') Within (fun _ _ => 0)) ↔ ¬ P.Accepts I := by
  refine ⟨fun h hI => ?_, fun hI a b a' b' =>
    mulProtocol_freshSharing_indistinguishableWithin P ρ hI Within a b a' b'⟩
  obtain ⟨κ, r, hWithin⟩ := hD
  exact not_mulFreshSharing_indistinguishableWithin_of_accepts P ρ hI
    (zero_ne_one : (0 : F) ≠ 1) 0 hWithin zero_lt_one (h 0 0 1 0)

/-- With zero recombination matrices `ρ = 0`, `mulProtocol P 0` always reconstructs `0`, so when
`a * b ≠ 0` and `P.Accepts s` it fails correctness with probability `1` against
`fun _ => pure true`, refuting `Game.SuccWithin` below `1` over arbitrary `{Within}`. -/
theorem not_mulProtocol_reconstruct_succWithin_zeroRecomb {Resource : Type*}
    (k₁ k₂ : LinearKey P) {a b : F} (hab : a * b ≠ 0) {s : Finset (Fin m)} (hs : P.Accepts s)
    {Within : ℕ → Resource → (F → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (fun _ => pure true)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin
        (mulReconstructErrorGame P (0 : ProductRecombination P) k₁ k₂ a b s) Within ε := by
  refine Game.SuccWithin.not_of_lt κ r (fun _ => pure true) hA (lt_of_lt_of_eq hlt ?_)
  refine (Game.succProbability_eq_one_of_support fun out hout => ?_).symm
  supp_cases hout [mulReconstructErrorGame] with ⟨res, hres, hout⟩
  have hzero : (∑ i : Fin m, localProduct P (0 : ProductRecombination P) i
      (linearShare P k₁ a i) (linearShare P k₂ b i)) = 0 :=
    Finset.sum_eq_zero fun i _ => localProduct_eq_zero_of_eq_zero P rfl _ _
  rw [output_mulProtocol P (0 : ProductRecombination P) _ hres, hzero] at hout
  simpa [linearReconstruct_linearShare P _ 0 hs, hab.symm] using hout

end Attacks

end Cslib.Crypto.Protocols.MPC.CDM
