/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Semi-Honest Transcript-Emitting VOLE Realization, `F_sVOLE` Dealers, and Composition

Provides the passive (semi-honest) composable protocol-realization interface for ideal VOLE
(`F_VOLE`) and silent-VOLE (`F_sVOLE`) functionalities ([BoyleCouteauGilboaIshaiKohlScholl2019];
[BoyleCGIKS2019]) over arbitrary finite commutative rings `F`, using
`Cslib.Crypto.Protocols.VOLE.VOLECorrelation` directly with named transcript records:

1. **Semi-honest realization and `F_sVOLE` ideal dealers (`VOLERealizationOut`,
   `SemiHonestVOLERealization`, `SemiHonestVOLESenderSimOut`, `SemiHonestVOLEReceiverSimOut`,
   `voleIdealComp`, `fsVoleSemiHonestCorruptSenderIdeal`, `fsVoleSemiHonestCorruptReceiverIdeal`):**
   packages a closed honest-execution protocol emitting a correlation together with caller-declared
   transcript values `TrS`/`TrR` (the interface does not model deviating malicious inputs and does
   not automatically expose internal `ProbComp` coins unless the realization places them in the
   declared transcript fields), alongside semi-honest ideal `F_VOLE` and `F_sVOLE`
   corrupted-sender and corrupted-receiver dealers and their support-validity invariants.
   **Honest-uniform-`Δ` scope:** unlike [BoyleCGIKS2019] Fig. 3 malicious-receiver `F_sVOLE` (where
   a maliciously corrupted receiver chooses arbitrary `(Δ, w) ∈ F × F^m`),
   `fsVoleSemiHonestCorruptReceiverIdeal` hardcodes `delta ← ProbComp.uniform F` before invoking
   `simR delta`, modeling semi-honest receiver execution where the receiver samples `Δ ←$ F`
   honestly.
2. **Ideal conditional and one-time-pad masking laws (`voleIdealDist_receiver_indep_u`,
   `fsVoleSemiHonestCorruptReceiverIdeal_otp_mask`):** characterizes the joint distribution from
   the receiver's view (complementing `voleIdealDist_eq_bind_senderView` in `VOLE.Basic`) and proves
   exact one-time-pad hiding of `voleCommitWitness P corr.u` under
   `fsVoleSemiHonestCorruptReceiverIdeal` for any simulator `simR`.
3. **Semi-honest hybrid lifts and `k`-session composition (`voleSemiHonestCorruptSenderAdvantage`,
   `voleSemiHonestCorruptReceiverAdvantage`, `fsVoleSemiHonestCorruptSenderAdvantage`,
   `fsVoleSemiHonestCorruptReceiverAdvantage`, `voleSemiHonestHybrid_corruptSender_le`,
   `voleSemiHonestHybrid_corruptReceiver_le`, `fsVoleSemiHonestHybrid_corruptSender_le`,
   `fsVoleSemiHonestHybrid_corruptReceiver_le`,
   `semiHonestVoleRealization_multiSession_corruptSender_le`,
   `semiHonestVoleRealization_multiSession_corruptReceiver_le`,
   `fsVoleSemiHonestRealization_multiSession_corruptSender_le`,
   `fsVoleSemiHonestRealization_multiSession_corruptReceiver_le`):** single-session
   triangle-inequality hybrid lifts and statistical/all-distinguisher `k`-session (`Fin k`)
   parallel hybrid composition via `Game.advantage_pi_le_sum` (computational `k`-session
   composition calls `Game.advantage_pi_le_sum` directly with uniform PPT / finite-control bounds
   on `Game.piSlotDistinguisher`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.VOLERealizationOut`,
  `Cslib.Crypto.Protocols.VOLE.SemiHonestVOLERealization`: transcript-emitting VOLE protocol output
  record and semi-honest (passive honest-execution) realization wrapper.
* `Cslib.Crypto.Protocols.VOLE.SemiHonestVOLESenderSimOut`,
  `Cslib.Crypto.Protocols.VOLE.SemiHonestVOLEReceiverSimOut`: semi-honest corrupted-sender and
  corrupted-receiver simulator output records for `F_sVOLE` (the receiver simulator outputs
  `(w, transcript)` for a dealer-sampled uniform `Δ`).
* `Cslib.Crypto.Protocols.VOLE.voleIdealComp`: `ProbComp` sampler realizing `voleIdealDist`.
* `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestCorruptSenderIdeal`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestCorruptReceiverIdeal`: semi-honest ideal `F_sVOLE`
  dealers for corrupted sender and corrupted receiver (with honest uniform `Δ ←$ F`).
* `Cslib.Crypto.Protocols.VOLE.voleSemiHonestCorruptSenderAdvantage`,
  `Cslib.Crypto.Protocols.VOLE.voleSemiHonestCorruptReceiverAdvantage`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestCorruptSenderAdvantage`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestCorruptReceiverAdvantage`: single-session
  semi-honest distinguishing advantages against `F_VOLE` and `F_sVOLE`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.eval_voleIdealComp`: `voleIdealComp` evaluates to `voleIdealDist`.
* `Cslib.Crypto.Protocols.VOLE.valid_of_mem_support_fsVoleSemiHonestCorruptSenderIdeal`,
  `Cslib.Crypto.Protocols.VOLE.valid_of_mem_support_fsVoleSemiHonestCorruptReceiverIdeal`: every
  sample in the support of the semi-honest `F_sVOLE` ideal dealers satisfies
  `VOLECorrelation.Valid`.
* `Cslib.Crypto.Protocols.VOLE.voleIdealDist_receiver_indep_u`: conditional independence law for
  `voleIdealDist` from the receiver's perspective (complementing
  `Cslib.Crypto.Protocols.VOLE.voleIdealDist_eq_bind_senderView` in `VOLE.Basic`).
* `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestCorruptReceiverIdeal_otp_mask`: exact one-time-pad
  hiding of `voleCommitWitness P corr.u` alongside `(corr.receiverView, trR)` under any
  semi-honest corrupted-receiver simulator `simR`.
* `Cslib.Crypto.Protocols.VOLE.voleSemiHonestHybrid_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.voleSemiHonestHybrid_corruptReceiver_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestHybrid_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestHybrid_corruptReceiver_le`: single-session
  semi-honest hybrid lifts replacing ideal `F_VOLE` or `F_sVOLE` with any
  `SemiHonestVOLERealization`.
* `Cslib.Crypto.Protocols.VOLE.semiHonestVoleRealization_multiSession_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.semiHonestVoleRealization_multiSession_corruptReceiver_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestRealization_multiSession_corruptSender_le`,
  `Cslib.Crypto.Protocols.VOLE.fsVoleSemiHonestRealization_multiSession_corruptReceiver_le`:
  statistical / all-distinguisher `k`-session (`Fin k`) semi-honest additive hybrid composition
  bounds via `Game.advantage_pi_le_sum`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019]
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Transcript-emitting VOLE realization and `F_sVOLE` ideal dealers -/

section RealizationAndDealers

/-- Joint output of a transcript-emitting VOLE realization: the produced `VOLECorrelation` together
with each party's declared transcript (`TrS`, `TrR`). As in `BaseOTScheme`, `TrS` and `TrR` are
caller-chosen types and do not automatically include internal `ProbComp` execution coins unless the
realization explicitly places them in these fields. -/
@[ext]
structure VOLERealizationOut (F : Type) (m : ℕ) (TrS TrR : Type) where
  /-- The produced VOLE correlation `(u, v, Δ, w)`. -/
  corr : VOLECorrelation F m
  /-- The VOLE sender's declared protocol transcript. -/
  senderTranscript : TrS
  /-- The VOLE receiver's declared protocol transcript. -/
  receiverTranscript : TrR

/-- A concrete semi-honest (passive honest-execution) VOLE protocol realization producing a
correlation alongside both parties' declared protocol transcripts, with no deviating adversary
input. -/
structure SemiHonestVOLERealization (F : Type) (m : ℕ) (TrS TrR : Type) where
  /-- The joint randomized honest execution of the VOLE protocol. -/
  exec : ProbComp (VOLERealizationOut F m TrS TrR)

/-- Output of a semi-honest corrupted-sender simulator for `F_sVOLE`: sender vectors `(u, v)`
together with a simulated sender transcript. -/
@[ext]
structure SemiHonestVOLESenderSimOut (F : Type) (m : ℕ) (TrS : Type) where
  /-- The simulated sender vector `u`. -/
  u : Fin m → F
  /-- The simulated sender additive mask vector `v`. -/
  v : Fin m → F
  /-- The simulated sender protocol transcript. -/
  transcript : TrS

/-- Output of a semi-honest corrupted-receiver simulator for `F_sVOLE` given an honestly sampled
uniform key `Δ ←$ F`: receiver MAC tag vector `w` together with a simulated receiver transcript.
Unlike [BoyleCGIKS2019] Fig. 3 malicious-receiver `F_sVOLE`, the simulator does not choose `Δ`. -/
@[ext]
structure SemiHonestVOLEReceiverSimOut (F : Type) (m : ℕ) (TrR : Type) where
  /-- The simulated receiver MAC tag vector `w`. -/
  w : Fin m → F
  /-- The simulated receiver protocol transcript. -/
  transcript : TrR

/-- `ProbComp` sampler realizing the ideal VOLE distribution `voleIdealDist F m`. -/
@[expose] noncomputable def voleIdealComp (F : Type) [CommRing F] [Fintype F] [Nonempty F]
    (m : ℕ) : ProbComp (VOLECorrelation F m) := do
  let u ← ProbComp.uniform (Fin m → F)
  let v ← ProbComp.uniform (Fin m → F)
  let delta ← ProbComp.uniform F
  return voleSample u v delta

/-- Evaluating `voleIdealComp F m` produces `voleIdealDist F m`. -/
@[simp]
theorem eval_voleIdealComp (F : Type) [CommRing F] [Fintype F] [Nonempty F] (m : ℕ) :
    ProbComp.eval (voleIdealComp F m) = voleIdealDist F m := by
  simp only [voleIdealComp, voleIdealDist, pmf_norm, ProbComp.eval_uniform]

/-- Semi-honest ideal `F_sVOLE` corrupted-sender distribution: runs `simS` to obtain `(u, v, trS)`,
draws an independent uniform global key `delta : F`, and returns
`(voleSample u v delta, trS)`. -/
@[expose] noncomputable def fsVoleSemiHonestCorruptSenderIdeal (F : Type) [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS : Type} (simS : ProbComp (SemiHonestVOLESenderSimOut F m TrS)) :
    ProbComp (VOLECorrelation F m × TrS) := do
  let out ← simS
  let delta ← ProbComp.uniform F
  return (voleSample out.u out.v delta, out.transcript)

/-- Semi-honest ideal `F_sVOLE` corrupted-receiver distribution (honest-uniform-`Δ` restriction):
draws a uniform global key `delta ←$ F`, runs `simR delta` to obtain `(w, trR)`, draws an
independent uniform `u : Fin m → F`, and sets `v i = w i - u i * delta`. Unlike [BoyleCGIKS2019]
Fig. 3 malicious-receiver `F_sVOLE`, a corrupted receiver cannot choose `delta` non-uniformly. -/
@[expose] noncomputable def fsVoleSemiHonestCorruptReceiverIdeal (F : Type) [CommRing F]
    [Fintype F] [Nonempty F] {m : ℕ} {TrR : Type}
    (simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m TrR)) :
    ProbComp (VOLECorrelation F m × TrR) := do
  let delta ← ProbComp.uniform F
  let out ← simR delta
  let u ← ProbComp.uniform (Fin m → F)
  return (⟨u, fun i => out.w i - u i * delta, delta, out.w⟩, out.transcript)

/-- Every pair `(corr, trS)` in the support of `fsVoleSemiHonestCorruptSenderIdeal` has a valid
VOLE correlation. -/
theorem valid_of_mem_support_fsVoleSemiHonestCorruptSenderIdeal {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS : Type} {simS : ProbComp (SemiHonestVOLESenderSimOut F m TrS)}
    {p : VOLECorrelation F m × TrS}
    (hp : p ∈ (ProbComp.eval (fsVoleSemiHonestCorruptSenderIdeal F simS)).support) :
    p.1.Valid := by
  supp_cases hp [fsVoleSemiHonestCorruptSenderIdeal] with ⟨out, _, delta, rfl⟩
  exact valid_voleSample out.u out.v delta

/-- Every pair `(corr, trR)` in the support of `fsVoleSemiHonestCorruptReceiverIdeal` has a valid
VOLE correlation. -/
theorem valid_of_mem_support_fsVoleSemiHonestCorruptReceiverIdeal {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m : ℕ} {TrR : Type}
    {simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m TrR)}
    {p : VOLECorrelation F m × TrR}
    (hp : p ∈ (ProbComp.eval (fsVoleSemiHonestCorruptReceiverIdeal F simR)).support) :
    p.1.Valid := by
  supp_cases hp [fsVoleSemiHonestCorruptReceiverIdeal] with ⟨delta, out, _, u, rfl⟩
  intro i
  dsimp only
  ring

end RealizationAndDealers

/-! ### Ideal conditional and one-time-pad masking laws -/

section IdealConditionalLaws

/-- **Receiver-view conditional law of `voleIdealDist`:** `(delta, w)` is uniformly distributed and
`u : Fin m → F` is sampled independently and uniformly, determining `v i = w i - u i * delta`. -/
theorem voleIdealDist_receiver_indep_u (F : Type) [CommRing F] [Fintype F] [Nonempty F] (m : ℕ) :
    voleIdealDist F m =
      (PMF.uniformOfFintype F).bind fun delta =>
        (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
          (PMF.uniformOfFintype (Fin m → F)).map fun u =>
            ⟨u, fun i => w i - u i * delta, delta, w⟩ := by
  have hshift (delta : F) (u : Fin m → F) :
      ((PMF.uniformOfFintype (Fin m → F)).bind fun v => PMF.pure (voleSample u v delta)) =
        (PMF.uniformOfFintype (Fin m → F)).bind fun w =>
          PMF.pure (⟨u, fun i => w i - u i * delta, delta, w⟩ : VOLECorrelation F m) := by
    rw [← PMF.uniformOfFintype_bind_sub_right (fun i => u i * delta)]
    refine congrArg _ (funext fun w => congrArg PMF.pure ?_)
    ext i
    · rfl
    · rfl
    · rfl
    · simp only [voleSample_w, Pi.sub_apply]
      ring
  simp only [voleIdealDist, rhl_inline]
  rhl_swap left delta to_front
  simp_rw [hshift]
  rhl_swap left w before u
  rfl

/-- **Exact one-time-pad hiding under `fsVoleSemiHonestCorruptReceiverIdeal`:** for any
semi-honest corrupted-receiver simulator `simR` and any fixed vector `P : Fin m → F`,
`(corr.receiverView, trR, P - corr.u)` distributes identically to sampling `delta ←$ F`,
`(w, trR) ← simR delta`, and an independent uniform vector `mask ←$ (Fin m → F)`. -/
theorem fsVoleSemiHonestCorruptReceiverIdeal_otp_mask {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrR : Type}
    (simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m TrR)) (P : Fin m → F) :
    (ProbComp.eval (fsVoleSemiHonestCorruptReceiverIdeal F simR)).map
        (fun p => (p.1.receiverView, p.2, voleCommitWitness P p.1.u)) =
      (PMF.uniformOfFintype F).bind fun delta =>
        (ProbComp.eval (simR delta)).bind fun out =>
          (PMF.uniformOfFintype (Fin m → F)).map fun mask =>
            ((delta, out.w), out.transcript, mask) := by
  simp only [fsVoleSemiHonestCorruptReceiverIdeal, VOLECorrelation.receiverView, pmf_norm,
    ProbComp.eval_uniform]
  refine congrArg _ (funext fun delta => congrArg _ (funext fun out => ?_))
  calc
    (PMF.uniformOfFintype (Fin m → F)).bind
        (fun u => PMF.pure ((delta, out.w), out.transcript, voleCommitWitness P u)) =
        ((PMF.uniformOfFintype (Fin m → F)).map (voleCommitWitness P)).map
          (fun mask => ((delta, out.w), out.transcript, mask)) := by
      rw [PMF.map_comp, PMF.map]
      rfl
    _ = (PMF.uniformOfFintype (Fin m → F)).map
          (fun mask => ((delta, out.w), out.transcript, mask)) := by
      rw [voleCommitWitness_uniform (R := F) (n := m) P]

end IdealConditionalLaws

/-! ### Semi-honest `F_VOLE` and `F_sVOLE` advantages, hybrid lifts, and `k`-session composition -/

section AdvantagesAndComposition

/-- Semi-honest distinguishing advantage between a passive VOLE realization `V` and ideal `F_VOLE`
with corrupted-sender transcript simulator `simS` against `exp`. -/
-- game-spelling: exempt[bespoke-advantage-def] (semi-honest rename over canonical Game.advantage)
@[expose] noncomputable def voleSemiHonestCorruptSenderAdvantage {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simS : (Fin m → F) × (Fin m → F) → ProbComp TrS)
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.senderTranscript))
    (ProbComp.eval do
      let corr ← voleIdealComp F m
      let trS ← simS corr.senderView
      exp (corr, trS))

/-- Semi-honest distinguishing advantage between a passive VOLE realization `V` and ideal `F_VOLE`
with corrupted-receiver transcript simulator `simR` against `exp`. -/
-- game-spelling: exempt[bespoke-advantage-def] (semi-honest rename over canonical Game.advantage)
@[expose] noncomputable def voleSemiHonestCorruptReceiverAdvantage {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simR : F × (Fin m → F) → ProbComp TrR)
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.receiverTranscript))
    (ProbComp.eval do
      let corr ← voleIdealComp F m
      let trR ← simR corr.receiverView
      exp (corr, trR))

/-- Semi-honest distinguishing advantage between a passive VOLE realization `V` and ideal `F_sVOLE`
with corrupted-sender simulator `simS` against `exp`. -/
-- game-spelling: exempt[bespoke-advantage-def] (semi-honest rename over canonical Game.advantage)
@[expose] noncomputable def fsVoleSemiHonestCorruptSenderAdvantage {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simS : ProbComp (SemiHonestVOLESenderSimOut F m TrS))
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.senderTranscript))
    (ProbComp.eval (fsVoleSemiHonestCorruptSenderIdeal F simS >>= exp))

/-- Semi-honest distinguishing advantage between a passive VOLE realization `V` and ideal `F_sVOLE`
(with honestly sampled uniform `Δ ←$ F`) with corrupted-receiver simulator `simR` against `exp`. -/
-- game-spelling: exempt[bespoke-advantage-def] (semi-honest rename over canonical Game.advantage)
@[expose] noncomputable def fsVoleSemiHonestCorruptReceiverAdvantage {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m TrR))
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← V.exec
      exp (out.corr, out.receiverTranscript))
    (ProbComp.eval (fsVoleSemiHonestCorruptReceiverIdeal F simR >>= exp))

/-- **Semi-honest corrupted-sender `F_VOLE` hybrid lift:** bounds the distinguishing advantage of a
protocol running over passive VOLE realization `V` against `idealGame` by
`voleSemiHonestCorruptSenderAdvantage` plus the `F_VOLE`-hybrid advantage. -/
theorem voleSemiHonestHybrid_corruptSender_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simS : (Fin m → F) × (Fin m → F) → ProbComp TrS)
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.senderTranscript))
        idealGame ≤
      voleSemiHonestCorruptSenderAdvantage V simS exp +
        Game.advantage
          (ProbComp.eval do
            let corr ← voleIdealComp F m
            let trS ← simS corr.senderView
            exp (corr, trS))
          idealGame :=
  Game.advantage_triangle _ _ _

/-- **Semi-honest corrupted-receiver `F_VOLE` hybrid lift:** bounds the distinguishing advantage of
a protocol running over passive VOLE realization `V` against `idealGame` by
`voleSemiHonestCorruptReceiverAdvantage` plus the `F_VOLE`-hybrid advantage. -/
theorem voleSemiHonestHybrid_corruptReceiver_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simR : F × (Fin m → F) → ProbComp TrR)
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.receiverTranscript))
        idealGame ≤
      voleSemiHonestCorruptReceiverAdvantage V simR exp +
        Game.advantage
          (ProbComp.eval do
            let corr ← voleIdealComp F m
            let trR ← simR corr.receiverView
            exp (corr, trR))
          idealGame :=
  Game.advantage_triangle _ _ _

/-- **Semi-honest corrupted-sender `F_sVOLE` hybrid lift:** bounds the distinguishing advantage of
a protocol running over passive VOLE realization `V` against `idealGame` by
`fsVoleSemiHonestCorruptSenderAdvantage` plus the `F_sVOLE`-hybrid advantage. -/
theorem fsVoleSemiHonestHybrid_corruptSender_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simS : ProbComp (SemiHonestVOLESenderSimOut F m TrS))
    (exp : VOLECorrelation F m × TrS → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.senderTranscript))
        idealGame ≤
      fsVoleSemiHonestCorruptSenderAdvantage V simS exp +
        Game.advantage (ProbComp.eval (fsVoleSemiHonestCorruptSenderIdeal F simS >>= exp))
          idealGame :=
  Game.advantage_triangle _ _ _

/-- **Semi-honest corrupted-receiver `F_sVOLE` hybrid lift:** bounds the distinguishing advantage
of a protocol running over passive VOLE realization `V` against `idealGame` by
`fsVoleSemiHonestCorruptReceiverAdvantage` plus the `F_sVOLE`-hybrid advantage (honest uniform
`Δ ←$ F`). -/
theorem fsVoleSemiHonestHybrid_corruptReceiver_le {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    {m : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m TrR))
    (exp : VOLECorrelation F m × TrR → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← V.exec
          exp (out.corr, out.receiverTranscript))
        idealGame ≤
      fsVoleSemiHonestCorruptReceiverAdvantage V simR exp +
        Game.advantage (ProbComp.eval (fsVoleSemiHonestCorruptReceiverIdeal F simR >>= exp))
          idealGame :=
  Game.advantage_triangle _ _ _

/-- **Statistical semi-honest `k`-session corrupted-sender `F_VOLE` composition:** given an
all-distinguisher single-session bound `hV`, bounds the distinguishing advantage across `k`
independent sessions by `k * ε` via `Game.advantage_pi_le_sum`. Computational callers should
instead apply `Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on
`Game.piSlotDistinguisher`. -/
theorem semiHonestVoleRealization_multiSession_corruptSender_le {F : Type} [CommRing F] [Fintype F]
    [Nonempty F] {m k : ℕ} {TrS TrR : Type} (V : SemiHonestVOLERealization F m TrS TrR)
    (simS : (Fin m → F) × (Fin m → F) → ProbComp TrS) {ε : ℝ≥0}
    (hV : ∀ D', voleSemiHonestCorruptSenderAdvantage V simS D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrS) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.senderTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let corr ← voleIdealComp F m
          let trS ← simS corr.senderView
          return (corr, trS)) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.senderTranscript))
    (fun _ : Fin k => do
      let corr ← voleIdealComp F m
      let trS ← simS corr.senderView
      return (corr, trS)) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [voleSemiHonestCorruptSenderAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

/-- **Statistical semi-honest `k`-session corrupted-receiver `F_VOLE` composition:** given an
all-distinguisher single-session bound `hV`, bounds the distinguishing advantage across `k`
independent sessions by `k * ε` via `Game.advantage_pi_le_sum`. Computational callers should
instead apply `Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on
`Game.piSlotDistinguisher`. -/
theorem semiHonestVoleRealization_multiSession_corruptReceiver_le {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m k : ℕ} {TrS TrR : Type}
    (V : SemiHonestVOLERealization F m TrS TrR)
    (simR : F × (Fin m → F) → ProbComp TrR) {ε : ℝ≥0}
    (hV : ∀ D', voleSemiHonestCorruptReceiverAdvantage V simR D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrR) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.receiverTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let corr ← voleIdealComp F m
          let trR ← simR corr.receiverView
          return (corr, trR)) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.receiverTranscript))
    (fun _ : Fin k => do
      let corr ← voleIdealComp F m
      let trR ← simR corr.receiverView
      return (corr, trR)) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [voleSemiHonestCorruptReceiverAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

/-- **Statistical semi-honest `k`-session corrupted-sender `F_sVOLE` composition:** given an
all-distinguisher single-session bound `hV`, bounds the distinguishing advantage across `k`
independent sessions by `k * ε` via `Game.advantage_pi_le_sum`. Computational callers should
instead apply `Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on
`Game.piSlotDistinguisher`. -/
theorem fsVoleSemiHonestRealization_multiSession_corruptSender_le {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m k : ℕ} {TrS TrR : Type}
    (V : SemiHonestVOLERealization F m TrS TrR)
    (simS : ProbComp (SemiHonestVOLESenderSimOut F m TrS)) {ε : ℝ≥0}
    (hV : ∀ D', fsVoleSemiHonestCorruptSenderAdvantage V simS D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrS) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.senderTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k =>
          fsVoleSemiHonestCorruptSenderIdeal F simS) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.senderTranscript))
    (fun _ : Fin k => fsVoleSemiHonestCorruptSenderIdeal F simS) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [fsVoleSemiHonestCorruptSenderAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

/-- **Statistical semi-honest `k`-session corrupted-receiver `F_sVOLE` composition:** given an
all-distinguisher single-session bound `hV`, bounds the distinguishing advantage across `k`
independent sessions by `k * ε` via `Game.advantage_pi_le_sum`. Computational callers should
instead apply `Game.advantage_pi_le_sum` with uniform PPT / finite-control bounds on
`Game.piSlotDistinguisher`. -/
theorem fsVoleSemiHonestRealization_multiSession_corruptReceiver_le {F : Type} [CommRing F]
    [Fintype F] [Nonempty F] {m k : ℕ} {TrS TrR : Type}
    (V : SemiHonestVOLERealization F m TrS TrR)
    (simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m TrR)) {ε : ℝ≥0}
    (hV : ∀ D', fsVoleSemiHonestCorruptReceiverAdvantage V simR D' ≤ ε)
    (D : (Fin k → VOLECorrelation F m × TrR) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k => do
          let out ← V.exec
          return (out.corr, out.receiverTranscript)) >>= D))
        (ProbComp.eval (OracleComp.pi (fun _ : Fin k =>
          fsVoleSemiHonestCorruptReceiverIdeal F simR) >>= D)) ≤
      (k : ℝ≥0) * ε := by
  refine (Game.advantage_pi_le_sum
    (fun _ : Fin k => do
      let out ← V.exec
      return (out.corr, out.receiverTranscript))
    (fun _ : Fin k => fsVoleSemiHonestCorruptReceiverIdeal F simR) D).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ε := Finset.sum_le_sum fun j _ => by
      simpa only [fsVoleSemiHonestCorruptReceiverAdvantage, bind_assoc, pure_bind] using hV _
    _ = (k : ℝ≥0) * ε := by simp

end AdvantagesAndComposition

/-! ### Concrete positive and negative semi-honest scope witnesses -/

section Witnesses

/-- Positive witness: wrapping `voleIdealComp` in `SemiHonestVOLERealization` achieves exact
advantage `0` against both `fsVoleSemiHonestCorruptSenderIdeal` and
`fsVoleSemiHonestCorruptReceiverIdeal`. -/
private example {F : Type} [CommRing F] [Fintype F] [Nonempty F] (m : ℕ) :
    let V : SemiHonestVOLERealization F m PUnit PUnit :=
      ⟨do let c ← voleIdealComp F m; return ⟨c, PUnit.unit, PUnit.unit⟩⟩
    let simS : ProbComp (SemiHonestVOLESenderSimOut F m PUnit) := do
      let u ← ProbComp.uniform (Fin m → F)
      let v ← ProbComp.uniform (Fin m → F)
      return ⟨u, v, PUnit.unit⟩
    let simR : F → ProbComp (SemiHonestVOLEReceiverSimOut F m PUnit) := fun _ => do
      let w ← ProbComp.uniform (Fin m → F)
      return ⟨w, PUnit.unit⟩
    (∀ exp, fsVoleSemiHonestCorruptSenderAdvantage V simS exp = 0) ∧
    (∀ exp, fsVoleSemiHonestCorruptReceiverAdvantage V simR exp = 0) := by
  intro V simS simR
  refine ⟨fun exp => ?_, fun exp => ?_⟩
  · simp only [fsVoleSemiHonestCorruptSenderAdvantage, V, simS,
      fsVoleSemiHonestCorruptSenderIdeal, eval_voleIdealComp, voleIdealDist,
      ProbComp.eval_uniform, pmf_norm, Game.advantage_self]
  · have heq : ProbComp.eval (do let out ← V.exec; exp (out.corr, out.receiverTranscript)) =
        ProbComp.eval (fsVoleSemiHonestCorruptReceiverIdeal F simR >>= exp) := by
      simp only [V, simR, fsVoleSemiHonestCorruptReceiverIdeal, eval_voleIdealComp,
        voleIdealDist_receiver_indep_u F m, ProbComp.eval_uniform, pmf_norm]
    rw [fsVoleSemiHonestCorruptReceiverAdvantage, heq, Game.advantage_self]

/-- Negative witness for the honest-uniform-`Δ` restriction: over `ZMod 2` (`m = 1`), a valid
[BoyleCGIKS2019] Fig. 3 malicious-receiver `F_sVOLE` execution fixing `Δ = 0` cannot be simulated
under `fsVoleSemiHonestCorruptReceiverIdeal` (every `simR` incurs exact distinguishing advantage
`1 / 2` against `fun p => pure (decide (p.1.delta = 0))`). -/
private example :
    let fixedZeroDeltaV : SemiHonestVOLERealization (ZMod 2) 1 PUnit PUnit :=
      ⟨do
        let u ← ProbComp.uniform (Fin 1 → ZMod 2)
        let w ← ProbComp.uniform (Fin 1 → ZMod 2)
        return ⟨⟨u, w, 0, w⟩, PUnit.unit, PUnit.unit⟩⟩
    (∀ out ∈ (ProbComp.eval fixedZeroDeltaV.exec).support, out.corr.Valid) ∧
    ∀ simR : ZMod 2 → ProbComp (SemiHonestVOLEReceiverSimOut (ZMod 2) 1 PUnit),
      fsVoleSemiHonestCorruptReceiverAdvantage fixedZeroDeltaV simR
        (fun p => pure (decide (p.1.delta = 0))) = 1 / 2 := by
  intro fixedZeroDeltaV
  refine ⟨fun out hout => ?_, fun simR => ?_⟩
  · supp_cases hout [fixedZeroDeltaV] with ⟨u, w, rfl⟩
    intro i
    simp
  · have hreal : ProbComp.eval (do
        let out ← fixedZeroDeltaV.exec
        pure (decide (out.corr.delta = 0))) = PMF.pure true := by
      simp only [fixedZeroDeltaV, pmf_norm, ProbComp.eval_uniform, decide_true, PMF.bind_const]
    have hideal : ProbComp.eval (fsVoleSemiHonestCorruptReceiverIdeal (ZMod 2) simR >>=
        fun p => pure (decide (p.1.delta = 0))) true = (2 : ℝ≥0∞)⁻¹ := by
      simp only [fsVoleSemiHonestCorruptReceiverIdeal, pmf_norm, ProbComp.eval_uniform,
        PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, ZMod.card]
      rw [Fintype.sum_eq_single (0 : ZMod 2) fun x hx => by simp [hx]]
      simp only [decide_true, PMF.pure_apply_self, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), PMF.tsum_coe]
    rw [fsVoleSemiHonestCorruptReceiverAdvantage, hreal, Game.advantage, NNReal.nnDist_eq,
      Game.succProbability, Game.succProbability, hideal]
    have h1 : (PMF.pure true) true = 1 := by simp
    have hle : (2 : ℝ≥0)⁻¹ ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    rw [h1, ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
      tsub_eq_zero_of_le hle, max_eq_left zero_le]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_div]
    norm_num

end Witnesses

end Cslib.Crypto.Protocols.VOLE
