/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.AOSRingSig

/-!
# Game-Level Perfect Anonymity Packaging for CDS and AOS Ring Signatures

This module packages the unconditional finite-`PMF` zero-ROM signer-ambiguity equalities of
`Cslib.Crypto.Protocols.AOSRingSig` (`signDist_eq` and `aosSignDist_eq`) over validated subgroup
rings (`ValidRing`) into guarded chosen-signer-pair experiments (`cdsAnonymityGame` and
`aosAnonymityGame`) and their concrete zero-advantage `Cslib.Crypto.Game.IndistinguishableWithin`
wrappers.

## Scope and limitations

All positive results here are exact `PMF` game equalities (`ε = 0`) lifting `signDist_eq` and
`aosSignDist_eq`, with no dependence on adversary runtime, query count, or concrete `{Resource,
Within}` constraints. Computational EUF-CMA unforgeability, discrete-log extraction, and ROM
rewinding are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.cdsAnonymityGame`: guarded chosen-pair anonymity game for
  validated CDS-style ring signing `signDist`.
* `Cslib.Crypto.Protocols.AOSRingSig.aosAnonymityGame`: guarded chosen-pair anonymity game for
  validated position-indexed homogeneous Schnorr AOS cyclic-chain signing `aosSignDist`.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.cdsAnonymityGame_false_eq_true`: exact `PMF` equality between
  the `false` and `true` challenge branches of `cdsAnonymityGame`, lifting `signDist_eq`.
* `Cslib.Crypto.Protocols.AOSRingSig.aosAnonymityGame_false_eq_true`: exact `PMF` equality between
  the `false` and `true` challenge branches of `aosAnonymityGame`, lifting `aosSignDist_eq`.
* `Cslib.Crypto.Protocols.AOSRingSig.cdsAnonymity_indistinguishableWithin` and
  `Cslib.Crypto.Protocols.AOSRingSig.aosAnonymity_indistinguishableWithin`: game-level packaging of
  those exact equalities into `Game.IndistinguishableWithin … Within (fun _ _ => 0)`.

## References

Follows the zero-ROM finite-`PMF` scope of `CslibFrontier.Crypto.Protocols.AOSRingSig`
(`[CramerDamgardSchoenmakers1994]` and Abe, Ohkubo, and Suzuki, ASIACRYPT 2002; no paper section,
theorem, or page locators are claimed).
-/

public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Cslib.Crypto

section ChosenPair

variable {Adversary Resource : Type*}
variable {G M St : ℕ → Type} {q ringSize : ℕ → ℕ}
variable [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- Two-stage chosen-message / chosen-signer-pair ring-anonymity experiment parameterized by a
validated signing distribution `signFn`, returning `PMF.pure false` unless `ValidRing (q n) (g n)
(ring n)` holds and both chosen signer indices satisfy `ring n π = sk n π • g n`. -/
private noncomputable def chosenSignerGame {Sig : ℕ → Type}
    (g : ∀ n, G n) (ring : ∀ n, Fin (ringSize n) → G n)
    (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (signFn : ∀ n, M n → Fin (ringSize n) → ZMod (q n) → PMF (Option (Sig n)))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → Sig n → PMF Bool)
    (b : Bool) (adversary : Adversary) (n : ℕ) : Game := do
  let ⟨st, m, π₀, π₁⟩ ← choose adversary n
  @ite _ (ValidRing (q n) (g n) (ring n) ∧ ring n π₀ = sk n π₀ • g n ∧ ring n π₁ = sk n π₁ • g n)
    (Classical.propDecidable _)
    (do
      let sigOpt ← signFn n m (if b then π₁ else π₀) (sk n (if b then π₁ else π₀))
      sigOpt.elim (PMF.pure false) (guess adversary n st))
    (PMF.pure false)

private theorem chosenSignerGame_eq_of_signFn_eq {Sig : ℕ → Type}
    (g : ∀ n, G n) (ring : ∀ n, Fin (ringSize n) → G n)
    (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (signFn : ∀ n, M n → Fin (ringSize n) → ZMod (q n) → PMF (Option (Sig n)))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → Sig n → PMF Bool)
    (heq : ∀ n m π₀ π₁,
      ring n π₀ = sk n π₀ • g n → ring n π₁ = sk n π₁ • g n →
      signFn n m π₀ (sk n π₀) = signFn n m π₁ (sk n π₁))
    (adversary : Adversary) (n : ℕ) :
    chosenSignerGame g ring sk signFn choose guess false adversary n =
      chosenSignerGame g ring sk signFn choose guess true adversary n := by
  classical
  simp only [chosenSignerGame, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext ⟨st, m, π₀, π₁⟩
  split_ifs with h
  · rcases h with ⟨_, h₀, h₁⟩
    rw [heq n m π₀ π₁ h₀ h₁]
  · rfl

/-- Guarded CDS-style ring signature anonymity experiment using validated `signDist`. -/
@[expose] noncomputable def cdsAnonymityGame [∀ n, NeZero (q n)]
    (g : ∀ n, G n)
    (H : ∀ n, (Fin (ringSize n) → G n) → M n → (Fin (ringSize n) → G n) → ZMod (q n))
    (ring : ∀ n, Fin (ringSize n) → G n) (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → RingSig (G n) (q n) (ringSize n) → PMF Bool)
    (b : Bool) (adversary : Adversary) (n : ℕ) : Game := do
  let ⟨st, m, π₀, π₁⟩ ← choose adversary n
  @ite _ (ValidRing (q n) (g n) (ring n) ∧ ring n π₀ = sk n π₀ • g n ∧ ring n π₁ = sk n π₁ • g n)
    (Classical.propDecidable _)
    (do
      let sigOpt ← signDist (g n) (H n) (ring n) m (if b then π₁ else π₀)
        (sk n (if b then π₁ else π₀))
      sigOpt.elim (PMF.pure false) (guess adversary n st))
    (PMF.pure false)

/-- Guarded position-indexed homogeneous Schnorr AOS cyclic-chain anonymity experiment using
validated `aosSignDist`. -/
@[expose] noncomputable def aosAnonymityGame [∀ n, NeZero (q n)]
    (g : ∀ n, G n)
    (H : ∀ n, (Fin (ringSize n) → G n) → M n → Fin (ringSize n) → G n → ZMod (q n))
    (ring : ∀ n, Fin (ringSize n) → G n) (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → CyclicSig (q n) (ringSize n) → PMF Bool)
    (b : Bool) (adversary : Adversary) (n : ℕ) : Game := do
  let ⟨st, m, π₀, π₁⟩ ← choose adversary n
  @ite _ (ValidRing (q n) (g n) (ring n) ∧ ring n π₀ = sk n π₀ • g n ∧ ring n π₁ = sk n π₁ • g n)
    (Classical.propDecidable _)
    (do
      let sigOpt ← aosSignDist (g n) (H n) (ring n) m (if b then π₁ else π₀)
        (sk n (if b then π₁ else π₀))
      sigOpt.elim (PMF.pure false) (guess adversary n st))
    (PMF.pure false)

/-- Exact `PMF` game equality for `cdsAnonymityGame`, lifting `signDist_eq`. -/
theorem cdsAnonymityGame_false_eq_true [∀ n, NeZero (q n)]
    (g : ∀ n, G n)
    (H : ∀ n, (Fin (ringSize n) → G n) → M n → (Fin (ringSize n) → G n) → ZMod (q n))
    (ring : ∀ n, Fin (ringSize n) → G n) (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → RingSig (G n) (q n) (ringSize n) → PMF Bool)
    (adversary : Adversary) (n : ℕ) :
    cdsAnonymityGame g H ring sk choose guess false adversary n =
      cdsAnonymityGame g H ring sk choose guess true adversary n :=
  chosenSignerGame_eq_of_signFn_eq g ring sk _ choose guess
    (fun m' m π₀ π₁ h₀ h₁ => signDist_eq (g m') (H m') (ring m') m π₀ π₁ h₀ h₁) adversary n

/-- Game-level packaging of `cdsAnonymityGame_false_eq_true` as exact zero advantage in
`Game.IndistinguishableWithin` over any `{Resource, Within}`. -/
theorem cdsAnonymity_indistinguishableWithin [∀ n, NeZero (q n)]
    (g : ∀ n, G n)
    (H : ∀ n, (Fin (ringSize n) → G n) → M n → (Fin (ringSize n) → G n) → ZMod (q n))
    (ring : ∀ n, Fin (ringSize n) → G n) (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → RingSig (G n) (q n) (ringSize n) → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin (cdsAnonymityGame g H ring sk choose guess false)
      (cdsAnonymityGame g H ring sk choose guess true) Within (fun _ _ => 0) := by
  intro n _ adversary _
  rw [cdsAnonymityGame_false_eq_true]
  exact (Game.advantage_self _).le

/-- Exact `PMF` game equality for `aosAnonymityGame`, lifting `aosSignDist_eq`. -/
theorem aosAnonymityGame_false_eq_true [∀ n, NeZero (q n)]
    (g : ∀ n, G n)
    (H : ∀ n, (Fin (ringSize n) → G n) → M n → Fin (ringSize n) → G n → ZMod (q n))
    (ring : ∀ n, Fin (ringSize n) → G n) (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → CyclicSig (q n) (ringSize n) → PMF Bool)
    (adversary : Adversary) (n : ℕ) :
    aosAnonymityGame g H ring sk choose guess false adversary n =
      aosAnonymityGame g H ring sk choose guess true adversary n :=
  chosenSignerGame_eq_of_signFn_eq g ring sk _ choose guess
    (fun m' m π₀ π₁ h₀ h₁ => aosSignDist_eq (g m') (H m') (ring m') m π₀ π₁ h₀ h₁) adversary n

/-- Game-level packaging of `aosAnonymityGame_false_eq_true` as exact zero advantage in
`Game.IndistinguishableWithin` over any `{Resource, Within}`. -/
theorem aosAnonymity_indistinguishableWithin [∀ n, NeZero (q n)]
    (g : ∀ n, G n)
    (H : ∀ n, (Fin (ringSize n) → G n) → M n → Fin (ringSize n) → G n → ZMod (q n))
    (ring : ∀ n, Fin (ringSize n) → G n) (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → CyclicSig (q n) (ringSize n) → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin (aosAnonymityGame g H ring sk choose guess false)
      (aosAnonymityGame g H ring sk choose guess true) Within (fun _ _ => 0) := by
  intro n _ adversary _
  rw [aosAnonymityGame_false_eq_true]
  exact (Game.advantage_self _).le

end ChosenPair

end Cslib.Crypto.Protocols.AOSRingSig
