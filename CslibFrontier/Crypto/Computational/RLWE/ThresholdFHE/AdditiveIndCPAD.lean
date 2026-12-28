/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation

/-!
# Shared Additive Threshold `IND-CPA^D` Simulation and Separation Helpers

Provides scheme-agnostic statistical-simulation and full-coalition-necessity building blocks for
1-round additive `n`-of-`n` threshold RLWE schemes over arbitrary ciphertext moduli `q` (including
power-of-two `q = 2 ^ k`, with no primality or factorial denominator clearing), designed to be
shared across additive `n`-of-`n` threshold RLWE modules such as
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBFVIndCPAD.lean`. Background:
threshold FHE decryption via noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party scaled additive flooding** (`closeTo_additiveFlood_of_eq`): post-composes
   `polySmudging_sum_sub_closeTo_of_ne_univ` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean` to absorb `scale • e`
   into the canonical honest pivot coin `canonicalHonest C hC ∉ C`, yielding `CloseTo` distance
   `d * B_e / (2 * B_sm + 1)` with no `(n!) ^ 2` factor and no primality condition on `q`.
2. **Shared additive RLWE public-key and operation types** (`AdditiveRLWEPublicKey`,
   `AdditiveRLWEOp`): exposes the corrupt additive shares, the 1-round collective public key `pk`,
   and the relinearization key `rlk`, together with `{add, sub, neg, mul}`.
3. **Full-coalition distinguisher** (`additiveCoalitionDistinguisher`,
   `decQueryBounded_additiveCoalitionDistinguisher`, `indCPADAdvantage_additiveCoalition_eq_one`):
   sums the exposed shares directly (with no Lagrange clearing) to recover `s` and distinguish
   challenge plaintexts with exact advantage `1` in `0` decryption queries.

## Scope

* These lemmas factor common statistical-simulation and full-coalition-separation steps across
  additive `n`-of-`n` threshold RLWE modules; they do not by themselves establish end-to-end
  computational `IND-CPA^D` security. For the `Option`-gated simulation reduction wrapper, reuse
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_option_le` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirIndCPAD.lean`.
* `closeTo_additiveFlood_of_eq` uses `Cslib.Probability.PMF.piFintype`, matching
  `polySmudging_sum_sub_closeTo_of_ne_univ` in
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveRLWEPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveRLWEOp`: shared public-key view (corrupt shares,
  collective public key, relinearization key) and leveled `{add, sub, neg, mul}` operation type.
* `Cslib.Crypto.RLWE.ThresholdFHE.additiveCoalitionDistinguisher`: scheme-agnostic `0`-query
  distinguisher summing exposed corrupt additive shares.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_additiveFlood_of_eq`: single-honest-party `scale`-scaled
  additive `n`-of-`n` flooding simulation with distance `d * B_e / (2 * B_sm + 1)`.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_additiveCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_additiveCoalition_eq_one`: `0`-query bound and
  exact advantage `1` whenever exposed corrupt shares sum to the combined secret.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS vol. 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS vol. 10991,
  pp. 565–596, Springer, 2018.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-- Single-honest-party `scale`-scaled additive `n`-of-`n` flooding: for any proper corrupt
coalition `C ≠ Finset.univ`, absorbing `e` into the canonical honest pivot coin
`canonicalHonest C hC ∉ C` via `polySmudging_sum_sub_closeTo_of_ne_univ` yields `CloseTo` distance
`d * B_e / (2 * B_sm + 1)` while leaving corrupt coins on `C` unchanged. -/
theorem closeTo_additiveFlood_of_eq {d n B_e B_sm : ℕ} {α : Type*}
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (scale : ℤ) (m e : Negacyclic ℤ d) (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (f : (Fin n → Negacyclic ℤ d) → α) (embed : Negacyclic ℤ d → α)
    (hreal : ∀ e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support,
      f e_sm = embed (m + scale • e - scale • ∑ i : Fin n, e_sm i)) :
    CloseTo ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (f e_sm, fun i : C => e_sm i.val))
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (embed (m - scale • ∑ i : Fin n, e_sm i), fun i : C => e_sm i.val))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  let post : Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d) →
      α × ((i : C) → Negacyclic ℤ d) := fun p => (embed (m + scale • p.1), p.2)
  have hreal_eq : ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
      (f e_sm, fun i : C => e_sm i.val)) =
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (e - ∑ i : Fin n, e_sm i, fun i : C => e_sm i.val)).map post := by
    rw [_root_.PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun e_sm hsm => Prod.ext ?_ rfl
    dsimp only [Function.comp_def, post]
    rw [hreal e_sm hsm, smul_sub, add_sub_assoc]
  have hideal_eq : ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
      (embed (m - scale • ∑ i : Fin n, e_sm i), fun i : C => e_sm i.val)) =
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (-(∑ i : Fin n, e_sm i), fun i : C => e_sm i.val)).map post := by
    rw [_root_.PMF.map_comp]
    congr 1
    funext e_sm
    simp only [Function.comp_def, post, smul_neg, sub_eq_add_neg]
  rw [hreal_eq, hideal_eq]
  exact (polySmudging_sum_sub_closeTo_of_ne_univ C hC e he).map post

/-- Public key view exposed to corrupt coalition `C` in a 1-round collective-PK additive `n`-of-`n`
RLWE scheme: corrupt secret shares, the collective public key `pk`, and the relinearization key
switching `s ^ 2` to `s`. -/
structure AdditiveRLWEPublicKey (d q ksLen : ℕ) {n : ℕ} (C : Finset (Fin n)) where
  /-- Secret shares of the corrupt coalition `C`. -/
  corruptShares : (i : C) → Negacyclic (ZMod q) d
  /-- Collective 1-round public key encrypting `0` under `∑ i, s_i`. -/
  pk : Ciphertext d q
  /-- Relinearization key switching `(∑ i, s_i) ^ 2` to `∑ i, s_i`. -/
  rlk : KeySwitchKey d q ksLen

/-- Homomorphic operations supported by leveled additive `n`-of-`n` threshold RLWE schemes. -/
inductive AdditiveRLWEOp : Type
  /-- Homomorphic addition of two ciphertexts. -/
  | add
  /-- Homomorphic subtraction of two ciphertexts. -/
  | sub
  /-- Homomorphic negation of a ciphertext. -/
  | neg
  /-- Relinearized homomorphic multiplication. -/
  | mul

/-- Scheme-agnostic `0`-decryption-query distinguisher for an additive corrupt coalition `C`:
sums the exposed corrupt shares directly to form `s`, queries `Enc(x₀, x₁)`, applies `decFn` to
`c.phase s`, and checks equality with `target`. -/
@[expose] def additiveCoalitionDistinguisher {d q n : ℕ} {Msg PK Op Out M : Type} [DecidableEq M]
    (C : Finset (Fin n)) (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (x₀ x₁ : Msg) (target : M) :
    INDCPADAdversary (Option Msg) (Option (ℕ × Ciphertext d q)) PK Op Out :=
  optionEncDistinguisher (fun pk p => decFn (p.2.phase (∑ i : C, getShares pk i))) x₀ x₁ target

/-- `additiveCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_additiveCoalitionDistinguisher {d q n : ℕ} {Msg PK Op Out M : Type}
    [DecidableEq M] (C : Finset (Fin n)) (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (x₀ x₁ : Msg) (target : M) :
    DecQueryBounded (additiveCoalitionDistinguisher C getShares decFn x₀ x₁ target :
      INDCPADAdversary (Option Msg) (Option (ℕ × Ciphertext d q)) PK Op Out) 0 :=
  decQueryBounded_optionEncDistinguisher _ x₀ x₁ target

/-- Full-coalition necessity bound for additive `n`-of-`n` schemes: whenever the exposed corrupt
shares sum to `sOf kp.sk` and `getMsg x₀ ≠ getMsg x₁`, `additiveCoalitionDistinguisher` wins
`IND-CPA^D` with exact advantage `1` in `0` decryption queries (for arbitrary modulus `q`). -/
theorem indCPADAdvantage_additiveCoalition_eq_one {d q n : ℕ}
    {Msg PK SK Op Out M : Type} [DecidableEq Msg] [DecidableEq M]
    (C : Finset (Fin n)) (scheme : ApproxHEScheme (Option Msg) (Option (ℕ × Ciphertext d q))
      PK SK Op Out)
    (getShares : PK → (i : C) → Negacyclic (ZMod q) d) (sOf : SK → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (getMsg : Msg → M)
    (x₀ x₁ : Msg) (hne : getMsg x₀ ≠ getMsg x₁)
    (hsum : ∀ kp ∈ scheme.keyGen.support, ∑ i : C, getShares kp.pk i = sOf kp.sk)
    (henc : ∀ kp ∈ scheme.keyGen.support, ∀ x, (x = x₀ ∨ x = x₁) →
      ∀ ct ∈ (scheme.enc kp.pk kp.sk (some x)).support, ∃ b₀ c, ct = some (b₀, c) ∧
        decFn (c.phase (sOf kp.sk)) = getMsg x) :
    indCPADAdvantage scheme
      (additiveCoalitionDistinguisher C getShares decFn x₀ x₁ (getMsg x₁)) = 1 :=
  indCPADAdvantage_optionEncDistinguisher_eq_one scheme _ getMsg x₀ x₁ hne
    fun kp hkp x hx ct hct => by
      obtain ⟨b₀, c, rfl, hdec⟩ := henc kp hkp x hx ct hct
      exact ⟨(b₀, c), rfl, by dsimp only; rw [hsum kp hkp, hdec]⟩

end Cslib.Crypto.RLWE.ThresholdFHE
