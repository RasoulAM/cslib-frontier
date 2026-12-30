/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime

/-!
# Randomized Polynomial-Time SFE from EUF-CMA Signatures and Bit OT

Library-original synchronous-barrier intermediate step in the static-corruption, uniform strict-PPT
word-port UC model (background context: `#1212`, `#5285`, and `#10521`; no external source endpoint
is claimed). Neither unrestricted `Computational.Realizes`, nor `Computational.BoundedEmulation`,
nor `Computational.ConcreteEmulates`, nor an OT-only or PKI-free realization, nor equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

This module removes the Boolean circuit family from `randSFEProtocolOfEUFCMA`, lifting it directly
to arbitrary one-shot randomized polynomial-time multiparty functions
`fsfeRandPolyTime n wIn wRand wOut F` (and, when `∀ κ, wRand κ = 0`, deterministic
`fsfePolyTime n wIn wOut F`). Given `F : ℕ × List Bool → List Bool` with unary-computable input,
random-tape, and output widths, `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` compiles `F`
once to a uniform circuit family `C` before selecting the control port, adversary, corruption set,
environment, or auxiliary-input sampler. Execution-cut transports reuse
`witness_fsfeRandCircuitFamily_fsfeRandPolyTime`,
`witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero`, and `witness_dummy_fsfeRandPolyTime`
without modifying `randSFESimOfEUFCMA`.

## Model boundary

Every conclusion inherits the model boundary of `randSFEProtocolOfEUFCMA` and `fsfeRandPolyTime`:

* **Hardness assumption.** Both theorems assume `WordSignatureScheme.EUFCMA` (standard
  unrestricted-message EUF-CMA against uniform strict oracle-PPT forgers; `WordSignatureScheme`
  bundles strict-PPT key generation and signing, deterministic polynomial-time verification, and
  perfect completeness). Only the witness and emulation conjuncts use `S.EUFCMA`; the
  assumption-free circuit-family strict-PPT, `Computational.ExecCap`, closed-execution, pointwise
  forger, and full-corruption exactness theorems live in `OfEUFCMA.lean`.
* **Remaining local hybrids (no ideal broadcast, signature, or commitment).** The only ideal
  subroutines are two separate local (non-global, simulator-emulated) instances of `fMultiSyncNet`
  (opaque-packet synchronous network with per-session round-`0` first-write-wins, rogue-key-capable
  key registration, independent honest key tables, no joint-state merging, and 1-bit payload caps
  `multiBCBitMsgCap` and `multiHComBCMsgCap`) and local bidirectional `fot Bool` (nested
  dynamic-SID sessions per unordered pair, no OT reversal, inline authenticated point-to-point
  channels). No `fMultiBCWord`, shared broadcast transcript, `fMultiSyncSigWord`, `fMultiHComWord`,
  `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains.
* **Retained synchronous barriers.** Monolithic synchronous `AuthGMWNetQ.finalizeWire`,
  `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` remain (recorded by `_of_syncBarrier`).
* **Fixed `(n, t)` and one-shot uniform-tape functions.** `n ≥ 1` (`[NeZero n]`) and `t : ℕ` are
  fixed constants, not functions of `κ`, and implicit polynomial degrees and constants may grow
  with `n` and `t`. `F` is evaluated once on `(κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` with a single exact uniform
  `wRand κ`-bit tape.
* **Threshold, adversaries, and environments (`#5293`, `#10521`).** Witnesses, emulation, and the
  pointwise bound restrict static corruption sets to `Cset.card ≤ t ∨ Cset = Finset.univ` (at
  `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every subset). Source profiles require
  strict-PPT `SteadyAdversaryAdmissible` adversaries and strict-PPT `HasPolyRequestCost`
  environments (bounded over all reply sequences), and target `Computational.Profile.execCut`.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice. Full-corruption exactness holds for every `t` and unbounded `A, Z`; the real
  `Computational.ExecCap` and both untruncated closed `IsPPT encBool` output laws hold for every
  `Cset` and drop `SteadyAdversaryAdmissible` (requiring `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on `A`, `HasPolyRequestCost` on `Z`, and `Environment.IsPPT` on `Z`
  for the two output laws).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma`:
  synchronous-barrier, threshold-restricted, execution-capped emulation of `fsfeRandPolyTime` by
  `randSFEProtocolOfEUFCMA` under `WordSignatureScheme.EUFCMA`, together with strict PPT, the
  concrete two-forger bound, exact full-corruption simulation, the direct `dummyAdversary` witness,
  explicit-simulator witnesses, real-side `Computational.ExecCap`, and closed strict-PPT output
  laws.
* `exists_randSFEOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma`: zero-tape
  deterministic specialization emulating `fsfePolyTime` into `Computational.Profile.execCut` when
  `∀ κ, wRand κ = 0`, preserving the explicit straight-line simulator.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal functionality with abort adapted by `fsfeRandPolyTime`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin-share
  reduction background.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

section Protocols

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- Synchronous-barrier intermediate step for `n`-party randomized polynomial-time SFE (background
context: `#1212`, `#5285`, `#10521`; falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, `Computational.ConcreteEmulates`, a PKI-free/OT-only protocol,
and ITM UC [Canetti2020]). Retains `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1`
`MultiHComNetQ.abort` over two separate local `fMultiSyncNet` instances (per-session round-`0`
rogue-key-capable key registration, independent honest keys) and local bidirectional `fot Bool`,
with no `fMultiBCWord`, `fMultiSyncSigWord`, or `fHCom2Word`.

For fixed `n ≥ 1` and `t`, any `S : WordSignatureScheme` with `S.EUFCMA`, and any polynomial-time
`F` with unary-computable widths, compiles `F` once to a uniform circuit family `C` (fixed before
the control port, adversary, corruption set, environment, and auxiliary-input sampler) such that
`randSFEProtocolOfEUFCMA S n t wIn wRand wOut C` is uniform strict PPT, satisfies the concrete
two-forger EUF-CMA bound (at `2 * q` external calls, for `Cset.card ≤ t ∨ Cset = Finset.univ`) and
exact simulation at `Cset = Finset.univ`, admits a direct `dummyAdversary` witness and
explicit-simulator `Computational.Witness` / `Computational.EmulatesOn` into
`Computational.Profile.execCut` of `fsfeRandPolyTime` (for `SteadyAdversaryAdmissible` adversaries
`#5293`, `HasPolyRequestCost` environments `#10521`, and `Cset.card ≤ t ∨ Cset = Finset.univ`), and
satisfies real-side `Computational.ExecCap` and closed strict-PPT untruncated real and ideal output
laws for every `Cset` without steadiness. -/
theorem exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n] (eufCma : S.EUFCMA)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfEUFCMA S n t wIn wRand wOut C
      let D := randSFESimOfEUFCMA S n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfEUFCMARealNetPort n
      let wAug : ℕ → ℕ := fun κ => wIn κ + wRand κ
      let C' := xorRandCircuit n wIn wRand wOut C
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfEUFCMANetPort n) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
        {Cset : Finset (Fin n)}, Cset.card ≤ t ∨ Cset = Finset.univ →
        ∀ (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ q : ℕ) (z : List Bool),
          ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            authGMWEufCmaErr S t (gmwCircuitFamilyCap n wAug wOut C') Cset
                (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wAug wOut C')
                  (absorbHybrid Cset (randSFEHybrid n wRand) (absorbAdversary Cset A Z))) κ z +
              randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * q)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfEUFCMANetQ n) (RandSFEOfEUFCMANetR n) AdvQ AdvR)
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec π A Finset.univ Z κ z).eval = (exec ideal (compSim D A) Finset.univ Z κ z).eval) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfEUFCMAThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfEUFCMAThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            Computational.ExecCap (sfeFamilyPartyPort n) (randSFEOfEUFCMANetPort n) ctl
              π A Cset Z ∧
            (Z.IsPPT (sfeFamilyPartyPort n) ctl →
              IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
              IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z)) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hD := randSFESimOfEUFCMA_isPPT S n t C hwIn hwRand hcode
  have hdummy := randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n t C hwIn hwRand hcode
    (randSFEOfEUFCMARealNetPort n) eufCma
    (maliciousGMWCircuitFamilySteadySource_eligible_dummy n
      (maliciousGMWCircuitFamilyOfEUFCMARealNetPort n))
  refine ⟨C, hcode, hC, randSFEProtocolOfEUFCMA_isPPT S n t C hwIn hwRand hcode,
    fun A _ hCset Z κ q z hq => ?_,
    fun A Z κ z => (eval_exec_randSFEOfEUFCMA_eq_of_univ S n t wIn wRand wOut C A Z κ z).trans
      (hexec _ Finset.univ Z κ z),
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD
      (fun _ _ ⟨_, hcost, _⟩ => hcost) hdummy.close,
    fun ctl => ?_⟩
  · simpa only [advantage, hexec] using
      advantage_randSFEOfEUFCMA_compSim_le_eufCma S t hCset C A Z κ z hq
  · have hwit (A) (hA : (randSFEOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :=
      let w := randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n t C hwIn hwRand hcode
        ctl eufCma hA
      w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
    exact ⟨fun A hA => ⟨_, hwit A hA⟩, hwit, fun A hA hcostA Cset Z hcostZ =>
      ⟨execCap_randSFEProtocolOfEUFCMA_of_cost S n t C hwIn hwRand hcode hA hcostA Cset hcostZ,
        fun hZ =>
          ⟨isPPT_real_exec_randSFEOfEUFCMA_of_cost S n t C hwIn hwRand hcode
              hA hcostA Cset hZ hcostZ,
            (isPPT_ideal_exec_randSFEOfEUFCMA_of_cost S n t C hwIn hwRand hcode
              hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩⟩

/-- Synchronous-barrier intermediate step: zero-tape deterministic specialization of
`exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma` (same model boundary:
retains `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over two
separate local `fMultiSyncNet` instances and local bidirectional `fot Bool`, fixed `n ≥ 1` and `t`,
static corruption `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` adversaries,
and `HasPolyRequestCost` environments; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]). Whenever `∀ κ, wRand κ = 0`,
`randSFEProtocolOfEUFCMA` emulates deterministic `fsfePolyTime` into `Computational.Profile.execCut`
with the explicit straight-line simulator `compSim (randSFESimOfEUFCMA …) A`. -/
theorem exists_randSFEOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n] (eufCma : S.EUFCMA)
    (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfEUFCMA S n t wIn wRand wOut C
      let D := randSFESimOfEUFCMA S n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFEOfEUFCMAThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        ∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A) := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, -, hall⟩ :=
    exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma
      n t eufCma hwIn hwR hwOut hF
  refine ⟨C, hcode, hC, fun ctl => ?_⟩
  obtain ⟨-, hwit, -⟩ := hall ctl
  have hdet (A) (hA : (randSFEOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :=
    let w := hwit A hA
    w.trans (witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero hwRand w.eligible.1)
  exact ⟨fun A hA => ⟨_, hdet A hA⟩, hdet⟩

end Protocols

/-! ### Checked witnesses -/

/-- Three parties, threshold one, and scaling widths `κ` on `F (κ, u) = u.reverse` (so in the
randomized case party `0`'s `κ`-bit output is the reversed uniform random tape): both the
randomized and zero-tape deterministic theorems instantiate with all width and function
computability premises discharged. -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) :
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    let net := randSFEOfEUFCMARealNetPort 3
    let src := randSFEOfEUFCMAThresholdSource 3 1 net
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ + κ) (3 * κ),
      Computational.EmulatesOn (sfeFamilyPartyPort 3) net src
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net
          (fsfeRandPolyTime 3 id id id F).toProtocol)
        (randSFEProtocolOfEUFCMA S 3 1 id id id C)
        (fsfeRandPolyTime 3 id id id F).toProtocol) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ + 0) (3 * κ),
      Computational.EmulatesOn (sfeFamilyPartyPort 3) net src
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net
          (fsfePolyTime 3 id id F).toProtocol)
        (randSFEProtocolOfEUFCMA S 3 1 id (fun _ => 0) id C)
        (fsfePolyTime 3 id id F).toProtocol) := by
  have hF : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.reverse)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits)
  obtain ⟨C₁, -, -, -, -, -, -, hall₁⟩ :=
    exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma
      3 1 eufCma .id' .id' .id' hF
  obtain ⟨C₂, -, -, hall₂⟩ :=
    exists_randSFEOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma
      (wRand := fun _ => 0) 3 1 eufCma (fun _ => rfl) .id' .id' hF
  exact ⟨⟨C₁, (hall₁ (randSFEOfEUFCMARealNetPort 3)).1⟩,
    ⟨C₂, (hall₂ (randSFEOfEUFCMARealNetPort 3)).1⟩⟩

/-- Closed assumption-free witness at `n = 3, t = 1` with scaling widths `κ` on
`F (κ, u) = u.reverse` and an insecure always-accepting `WordSignatureScheme` (no `EUFCMA` assumed):
certifies protocol and simulator strict PPT and exact zero advantage at `Finset.univ` against
`fsfeRandPolyTime`. -/
private example :
    let S : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := .const true, verify_sign := fun _ _ _ _ _ _ _ => rfl }
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ + κ) (3 * κ),
      (randSFEProtocolOfEUFCMA S 3 1 id id id C).IsPPT
        (sfeFamilyPartyPort 3) (randSFEOfEUFCMANetPort 3) ∧
      (randSFESimOfEUFCMA S 3 1 id id id C).IsPPT
        (sfeFamilyIdealNetPort 3) (randSFEOfEUFCMARealNetPort 3) ∧
      ∀ Z κ z, advantage (randSFEProtocolOfEUFCMA S 3 1 id id id C)
        (fsfeRandPolyTime 3 id id id F).toProtocol (dummyAdversary 3 _ _)
        (compSim (randSFESimOfEUFCMA S 3 1 id id id C) (dummyAdversary 3 _ _))
        Finset.univ Z κ z = 0 := by
  have hF : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.reverse)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits)
  obtain ⟨C, hcode, -, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime (wIn := id) (wRand := id) (wOut := id)
      3 .id' .id' .id' hF
  refine ⟨C, randSFEProtocolOfEUFCMA_isPPT _ 3 1 C .id' .id' hcode,
    randSFESimOfEUFCMA_isPPT _ 3 1 C .id' .id' hcode, fun Z κ z => ?_⟩
  rw [advantage, eval_exec_randSFEOfEUFCMA_eq_of_univ, hexec, Game.advantage_self]

end Cslib.Crypto.Protocols.UC

end
