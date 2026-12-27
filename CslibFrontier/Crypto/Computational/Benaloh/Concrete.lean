/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Benaloh
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay

/-!
# Concrete Privacy and `r`-th Residuosity Transfer for Benaloh Encryption

This module lifts the exact `PMF` coset-uniformity, re-randomization, and fixed-modulus `r`-th
residuosity bridge of `CslibFrontier/Crypto/Computational/Benaloh.lean` to resource-indexed concrete
games (`Game.IndistinguishableWithin`) and decryption-distinguisher non-vacuity witnesses.

## Model and scope

* `benalohEncryptMod_indistinguishableWithin`, `benalohRerandomize_indistinguishableWithin`, and
  `benalohMul_indistinguishableWithin` are **unconditional information-theoretic** identities
  (`ε = 0` for arbitrary `Within`, even time-unbounded distinguishers).
* `benalohEncAdvantage_le_rthResAdvantage` is an unconditional pointwise distributional step
  helper (not the cited IND-CPA security theorem; see `#4088`, `#5285`, `#5293`): the source games
  take the distinguisher directly, so a single `Game.IndistinguishableWithin` assumption on
  `(benalohRthResGame P, benalohUniformUnitGame P)` bounds both reduced distinguishers. It makes no
  PPT / resource-preservation claim on `benalohShiftDistinguisher`.

## Main definitions

* `Cslib.Crypto.Benaloh.benalohEncGame`: Benaloh encryption experiment sampling uniform unit `u`.
* `Cslib.Crypto.Benaloh.benalohRthResGame`, `Cslib.Crypto.Benaloh.benalohUniformUnitGame`,
  `Cslib.Crypto.Benaloh.benalohShiftDistinguisher`: fixed-modulus `r`-th residue vs. uniform unit
  games (taking the distinguisher directly) and the message-shift reduction to `r`-th residuosity
  distinguishers.

## Main results

* `Cslib.Crypto.Benaloh.benalohEncryptMod_indistinguishableWithin`,
  `Cslib.Crypto.Benaloh.benalohRerandomize_indistinguishableWithin`,
  `Cslib.Crypto.Benaloh.benalohMul_indistinguishableWithin`: game-level exact `0`-error packagings
  of `encryptDist_mod`, `rerandomize_eq_encryptDist`, and `encryptDist_mul_encryptDist`.
* `Cslib.Crypto.Benaloh.benalohEncAdvantage_le_rthResAdvantage`: unconditional pointwise `2`-hop
  `r`-th residuosity advantage bound (`abs_encryptDist_sub_le_rthResiduosity`). Makes no PPT
  claim on `benalohShiftDistinguisher`.
* `Cslib.Crypto.Benaloh.advantage_benalohEncGame_ne_mod`,
  `Cslib.Crypto.Benaloh.advantage_benalohRerandomize_ne_dec`: exact `advantage = 1` non-vacuity
  witnesses via `P.decrypt` when `m₀ % r ≠ m₁ % r` or `P.decrypt c ≠ some m`.
-/

public section

namespace Cslib.Crypto.Benaloh

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Exact `0`-advantage modular and re-randomization privacy -/

section ExactPrivacy

/-- Benaloh encryption experiment sampling a uniform blinding unit in `(ZMod (P n).modulus)ˣ`. -/
@[expose] noncomputable def benalohEncGame (P : ℕ → BenalohParams) (m : ℕ → ℕ)
    {Adversary : Type*} (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game)
    (A : Adversary) (n : ℕ) : Game :=
  ((P n).encryptDist (m n)).bind (D A n)

/-- **Exact `0`-advantage congruence privacy:** plaintexts congruent modulo `(P n).r` induce the
exact same ciphertext distribution (`advantage = 0`), even against unbounded distinguishers. -/
theorem benalohEncryptMod_indistinguishableWithin (P : ℕ → BenalohParams) (m₀ m₁ : ℕ → ℕ)
    (hmod : ∀ n, m₀ n ≡ m₁ n [MOD (P n).r])
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (benalohEncGame P m₀ D) (benalohEncGame P m₁ D) Within (fun _ _ => 0) := by
  intro n _ A _
  rw [benalohEncGame, benalohEncGame, (P n).encryptDist_mod (m₀ n),
    (P n).encryptDist_mod (m₁ n), hmod n, Game.advantage_self]

/-- **Exact `0`-advantage ciphertext re-randomization privacy:** multiplying any valid ciphertext
`c n` (`(P n).decrypt (c n) = some (m n)`) by `v ^ (P n).r` yields the fresh distribution
`(P n).encryptDist (m n)`. -/
theorem benalohRerandomize_indistinguishableWithin (P : ℕ → BenalohParams)
    (c : ∀ n, (ZMod (P n).modulus)ˣ) (m : ℕ → ℕ)
    (hc : ∀ n, (P n).decrypt (c n) = some (m n))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod (P n).modulus)ˣ).map
        fun v => c n * v ^ (P n).r).bind (D A n))
      (benalohEncGame P m D) Within (fun _ _ => 0) := by
  intro n _ A _
  dsimp only
  rw [benalohEncGame, (P n).rerandomize_eq_encryptDist (hc n), Game.advantage_self]

/-- **Exact `0`-advantage homomorphic product privacy:** multiplying fresh encryptions of `m₁ n`
and `m₂ n` is identically distributed to a fresh encryption of `(m₁ n + m₂ n) % (P n).r`. -/
theorem benalohMul_indistinguishableWithin (P : ℕ → BenalohParams) (m₁ m₂ : ℕ → ℕ)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((P n).encryptDist (m₁ n) |>.bind fun c₁ =>
        ((P n).encryptDist (m₂ n)).map fun c₂ => c₁ * c₂).bind (D A n))
      (benalohEncGame P (fun n => (m₁ n + m₂ n) % (P n).r) D) Within (fun _ _ => 0) := by
  intro n _ A _
  dsimp only
  rw [benalohEncGame, (P n).encryptDist_mul_encryptDist, Game.advantage_self]

end ExactPrivacy

/-! ### Pointwise `r`-th residuosity advantage inequality -/

section ResiduosityTransfer

/-- Real `r`-th residuosity experiment: passes a sample of `rthResidueDist (P n).modulus (P n).r` to
the distinguisher `dist n`. -/
@[expose] noncomputable def benalohRthResGame (P : ℕ → BenalohParams)
    (dist : ∀ n, (ZMod (P n).modulus)ˣ → Game) (n : ℕ) : Game :=
  (rthResidueDist (P n).modulus (P n).r).bind (dist n)

/-- Ideal uniform-unit experiment: passes a uniform unit of `(ZMod (P n).modulus)ˣ` to the
distinguisher `dist n`. -/
@[expose] noncomputable def benalohUniformUnitGame (P : ℕ → BenalohParams)
    (dist : ∀ n, (ZMod (P n).modulus)ˣ → Game) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P n).modulus)ˣ).bind (dist n)

/-- Reduction mapping a ciphertext distinguisher `dist` and message `m` to the `r`-th residuosity
distinguisher `z ↦ dist n ((P n).y ^ (m n) * z)`. -/
@[expose] def benalohShiftDistinguisher (P : ℕ → BenalohParams) (m : ℕ → ℕ)
    (dist : ∀ n, (ZMod (P n).modulus)ˣ → Game) (n : ℕ) (z : (ZMod (P n).modulus)ˣ) : Game :=
  dist n ((P n).y ^ m n * z)

/-- **Pointwise Benaloh `r`-th residuosity advantage (`benalohEncAdvantage_le_rthResAdvantage`):**
fixed-parameter algebraic triangle-inequality step helper (not the cited IND-CPA security theorem;
see `#4088`, `#5285`, `#5293`). Bounds `benalohEncGame P m₀` vs. `benalohEncGame P m₁` at `(A, n)`
by the sum of the advantages of the two reduced distinguishers
`benalohShiftDistinguisher P m₀ (D A)` and `benalohShiftDistinguisher P m₁ (D A)` in the single game
pair
`(benalohRthResGame P, benalohUniformUnitGame P)`, so one `Game.IndistinguishableWithin` assumption
on that pair bounds both summands. Makes no PPT claim on `benalohShiftDistinguisher`. -/
theorem benalohEncAdvantage_le_rthResAdvantage (P : ℕ → BenalohParams) (m₀ m₁ : ℕ → ℕ)
    {Adversary : Type*} (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game)
    (A : Adversary) (n : ℕ) :
    Game.advantage (benalohEncGame P m₀ D A n) (benalohEncGame P m₁ D A n) ≤
      Game.advantage
        (benalohRthResGame P (benalohShiftDistinguisher P m₀ (D A)) n)
        (benalohUniformUnitGame P (benalohShiftDistinguisher P m₀ (D A)) n) +
      Game.advantage
        (benalohRthResGame P (benalohShiftDistinguisher P m₁ (D A)) n)
        (benalohUniformUnitGame P (benalohShiftDistinguisher P m₁ (D A)) n) := by
  have hreal := (P n).abs_encryptDist_sub_le_rthResiduosity (m₀ n) (m₁ n) (D A n)
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, NNReal.coe_add, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability]
  exact hreal

end ResiduosityTransfer

/-! ### Non-vacuity boundary refutations (`Game.advantage = 1`) -/

section NonVacuity

/-- **Distinct modular-class witness (`m₀ % r ≠ m₁ % r`):** `P.decrypt` distinguishes
`benalohEncGame P m₀` from `benalohEncGame P m₁` with exact advantage `1`, refuting
`Game.IndistinguishableWithin` for any `(Within, ε)` with `ε n r < 1` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_benalohEncGame_ne_mod (P : ℕ → BenalohParams) (m₀ m₁ : ℕ → ℕ)
    {n : ℕ} (hne : m₀ n % (P n).r ≠ m₁ n % (P n).r) :
    Game.advantage
      (benalohEncGame P m₀
        (fun (_ : Unit) j c => PMF.pure (decide ((P j).decrypt c = some (m₀ j % (P j).r)))) () n)
      (benalohEncGame P m₁
        (fun (_ : Unit) j c => PMF.pure (decide ((P j).decrypt c = some (m₀ j % (P j).r)))) () n) =
      1 := by
  exact Game.advantage_eq_one_of_support Bool.false_ne_true.symm
    (by simp [benalohEncGame, BenalohParams.encryptDist, (P n).decrypt_encrypt_mod])
    (by simp [benalohEncGame, BenalohParams.encryptDist, (P n).decrypt_encrypt_mod, hne.symm])

/-- **Ciphertext-decryption consistency witness (`decrypt c ≠ some m`):** if `(P n).decrypt
(c n) ≠ some (m n)`, re-randomizing `c n` preserves its own decryption class and is distinguished
from `(P n).encryptDist (m n)` with exact advantage `1` when `m n < (P n).r`, refuting
`Game.IndistinguishableWithin` for any `(Within, ε)` with `ε n r < 1` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_benalohRerandomize_ne_dec (P : ℕ → BenalohParams)
    (c : ∀ n, (ZMod (P n).modulus)ˣ) (m : ℕ → ℕ)
    {n : ℕ} (hm : m n < (P n).r) (hne : (P n).decrypt (c n) ≠ some (m n)) :
    Game.advantage
      (((PMF.uniformOfFintype (ZMod (P n).modulus)ˣ).map
        fun v => c n * v ^ (P n).r).bind fun z =>
          PMF.pure (decide ((P n).decrypt z = some (m n))))
      (benalohEncGame P m
        (fun (_ : Unit) j z => PMF.pure (decide ((P j).decrypt z = some (m j)))) () n) = 1 := by
  exact Game.advantage_eq_one_of_support Bool.false_ne_true
    (by simp [(P n).decrypt_rerandomize, hne])
    (by simp [benalohEncGame, BenalohParams.encryptDist, (P n).decrypt_encrypt hm])

end NonVacuity

end Cslib.Crypto.Benaloh
