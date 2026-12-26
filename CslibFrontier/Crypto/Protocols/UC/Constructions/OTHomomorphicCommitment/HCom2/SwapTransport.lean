/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.SwapTransport
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.Core

/-!
# Uniform Strict-PPT Party-Swap Transport for `fHComWord`

Specializes the generic two-party `embedPair 1 0` strict-PPT transport of `UC.PPT.SwapTransport`
(and `fHComWord_toProtocol_embedPair_swap` from `HCom2.Core`) to lift directional realizations of
`fHComWord 0 cap` to `fHComWord 1 cap` (#1212).

## Model boundary

Inherits the two-party, static-corruption, pull-based, uniform strict-PPT word-port UC model and
zero-hardness-assumption boundary of `UC.PPT.SwapTransport` and `HCom2.Core` (no equivalence with
interactive Turing machine UC [Canetti2020] is claimed):

* `hCom0_embedPair_dummyWitness` returns a `Computational.Witness` over `Profile.all` for
  `dummyAdversary` paired with `embedDummySim (1 : Fin 2) (0 : Fin 2) _ S₀`, accepting any
  dummy-adversary witness with
  unconstrained testers (`tester := fun _ _ _ => True`) and uncapped `Profile.all` target (#10521),
  including `Cslib.Crypto.Protocols.UC.hComWordDummyWitness` (`HCom.WordRealize`) and `Profile.all`
  witnesses.
* `hCom0_embedPair_fHComWord_emulatesOn` lifts `Computational.EmulatesOn` for any
  `pairSwapAdv`-closed source and target adversary predicates with unconstrained testers over any
  total polynomial-time `control : WordPort Q R`.
* `hCom0_embedPair_fHComWord_emulatesOn_steady` specializes to `SteadyAdversaryAdmissible` source
  profiles targeting uncapped `Profile.all` (`#5293`, `#10521`), directly lifting
  `Cslib.Crypto.Protocols.UC.hComWord_emulatesOn_fHComWord_admissible` (`HCom.WordRealize`);
  two-session composition via `hCom2Hybrid` is left to downstream modules (#1212, #5293).

## Main results

* `Cslib.Crypto.Protocols.UC.hCom0_embedPair_dummyWitness`: dummy-adversary `Computational.Witness`
  transport from `fHComWord 0 cap` to `fHComWord 1 cap`.
* `Cslib.Crypto.Protocols.UC.hCom0_embedPair_fHComWord_emulatesOn`: profile-closed
  `Computational.EmulatesOn` transport from `fHComWord 0 cap` to `fHComWord 1 cap`.
* `Cslib.Crypto.Protocols.UC.hCom0_embedPair_fHComWord_emulatesOn_steady`:
  `SteadyAdversaryAdmissible` `Computational.EmulatesOn` transport from `fHComWord 0 cap` to
  `fHComWord 1 cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC protocol execution,
  UC emulation, and dummy-adversary completeness, instantiated here in this library's
  static-corruption pull-based word-port framework. The `embedPair 1 0` party-swap transport is
  original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto

/-- Transports a dummy-adversary `Computational.Witness` for `fHComWord 0 cap` (over any adversary
predicate `srcAdv` with unconstrained testers and uncapped `Profile.all` target `#10521`) to a
`Computational.Witness` for `fHComWord 1 cap` on `π₀.embedPair 1 0 _` with simulator
`embedDummySim (1 : Fin 2) (0 : Fin 2) _ S₀`. -/
theorem hCom0_embedPair_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR) (cap : ℕ → ℕ)
    {srcAdv : ExecAdversary 2 HComInput HComOutput NQ NR
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) → Prop}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hw : Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      ⟨hcomPartyPort.sum subNet, srcAdv, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      π₀ (fHComWord 0 cap).toProtocol (dummyAdversary 2 _ _) S₀) :
    Computational.Witness hcomPartyPort (hcomPartyPort.sum subNet)
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (fHComWord 1 cap).toProtocol
      (dummyAdversary 2 _ _) (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀) := by
  rw [← fHComWord_toProtocol_embedPair_swap cap]
  exact embedPair_swap_dummyWitness hcomIn subNet hcomBackPort π₀
    (fHComWord 0 cap).toProtocol S₀ hw

/-- Specialized profile-closed party-swap realization for `fHComWord`: lifts any
`Computational.EmulatesOn` of `(fHComWord 0 cap).toProtocol` between `pairSwapAdv`-closed adversary
predicates (with unconstrained testers) to `(fHComWord 1 cap).toProtocol` on
`π₀.embedPair 1 0 _`. -/
theorem hCom0_embedPair_fHComWord_emulatesOn {Q R NQ NR : Type}
    (subNet : WordPort NQ NR) (control : WordPort Q R) (cap : ℕ → ℕ)
    {srcAdv : ExecAdversary 2 HComInput HComOutput NQ NR Q R → Prop}
    {tgtAdv : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R → Prop}
    (hsrc : ∀ A, A.IsPPT (hcomPartyPort.sum subNet) control → srcAdv A → srcAdv (pairSwapAdv A))
    (htgt : ∀ S, S.IsPPT (hcomPartyPort.sum hcomBackPort) control →
      tgtAdv S → tgtAdv (pairSwapAdv S))
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (hEm : Computational.EmulatesOn hcomPartyPort control
      ⟨hcomPartyPort.sum subNet, srcAdv, fun _ _ _ => True⟩
      ⟨hcomPartyPort.sum hcomBackPort, tgtAdv, fun _ _ _ => True⟩
      π₀ (fHComWord 0 cap).toProtocol) :
    Computational.EmulatesOn hcomPartyPort control
      ⟨hcomPartyPort.sum subNet, srcAdv, fun _ _ _ => True⟩
      ⟨hcomPartyPort.sum hcomBackPort, tgtAdv, fun _ _ _ => True⟩
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (fHComWord 1 cap).toProtocol := by
  rw [← fHComWord_toProtocol_embedPair_swap cap]
  exact embedPair_swap_emulatesOn hcomIn subNet hcomBackPort control hsrc htgt π₀
    (fHComWord 0 cap).toProtocol hEm

/-- Specialized `SteadyAdversaryAdmissible` party-swap realization for `fHComWord` targeting
uncapped `Profile.all` (`#5293`, `#10521`), directly lifting
`hComWord_emulatesOn_fHComWord_admissible` to `(fHComWord 1 cap).toProtocol`. -/
theorem hCom0_embedPair_fHComWord_emulatesOn_steady {Q R NQ NR : Type}
    (subNet : WordPort NQ NR) (control : WordPort Q R) (cap : ℕ → ℕ)
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (hEm : Computational.EmulatesOn hcomPartyPort control
      ⟨hcomPartyPort.sum subNet,
        SteadyAdversaryAdmissible (hcomPartyPort.sum subNet) control, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      π₀ (fHComWord 0 cap).toProtocol) :
    Computational.EmulatesOn hcomPartyPort control
      ⟨hcomPartyPort.sum subNet,
        SteadyAdversaryAdmissible (hcomPartyPort.sum subNet) control, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (fHComWord 1 cap).toProtocol := by
  rw [← fHComWord_toProtocol_embedPair_swap cap]
  exact embedPair_swap_emulatesOn_steady hcomIn subNet hcomBackPort control π₀
    (fHComWord 0 cap).toProtocol hEm

end Cslib.Crypto.Protocols.UC

end
