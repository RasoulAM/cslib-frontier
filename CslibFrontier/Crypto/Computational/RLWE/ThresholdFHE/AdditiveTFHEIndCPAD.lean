/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.AdditiveIndCPAD
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Sharing

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Single-Honest-Party Statistical Simulation for Additive Threshold TFHE

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, exact threshold decryption, and
full-coalition necessity for 1-round additive `N`-of-`N` threshold arbitrary-depth full-domain TFHE
over `LWECiphertext n_lwe q` with no `q.Prime`, no `N < q`, no `N!` or `(N!) ^ 2` blowup, and no
`Nat.Coprime N! p` requirement, mirroring
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirTFHEIndCPAD.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBFVIndCPAD.lean`. Background:
threshold FHE decryption via noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], TFHE programmable bootstrapping
[ChillottiGamaGeorgievaIzabachene2016], RGSW external products [GentrySahaiWaters2013], and
`IND-CPA^D` security [LiMicciancio2021].

1. **Scalar 1-round additive LWE decryption and flooding** (`additiveLWEPartial`,
   `additiveLWECombine`, `tfheAdditiveDecPMF`, `tfheAdditiveIdealDecPMF`,
   `tfheAdditiveDecPMF_exact`, `closeTo_tfheAdditiveDec_ideal`): works for **arbitrary positive
   modulus `q`** (including power-of-two `q = 2 ^ k`, with no `Odd q`, no `q.Prime`, and no `N!`).
   Reuses `ThresholdFHE.closeTo_additiveFlood_of_eq` at `d = 1, scale = 1` for `CloseTo` distance
   `B_e / (2 * B_sm + 1)` (independent of `n_lwe` and circuit depth, with no wrap-around guard),
   and `ZMod.modulusSwitch_scale_add_eq` for exact `ZMod.modulusSwitch p` recovery.
2. **Arbitrary-depth full-domain additive TFHE `IND-CPA^D` scheme and bounds**
   (`AdditiveTFHEParams`, `AdditiveTFHEPublicKey`, `AdditiveTFHESecretKey`, `tfheAdditiveScheme`,
   `tfheAdditiveIdealDec`, `tfheAdditiveScheme_dec_exact_and_closeTo_ideal`,
   `indCPADAdvantage_tfheAdditiveScheme_le`): requires `Odd q` (inherited from `fullDomainPBS` /
   `circuitBootstrap`, with no primality or coprimality assumption), `0 < N`, and `0 < p`; reuses
   `Cslib.ProbComp.completeShares` / `sum_completeShares` for share assignment,
   `FullDomainTFHEParams`, `fullTorusLUT`, `TFHEFullDomainOp`, `tfheFullDomainEvalPlain`,
   `fullDomainTFHEEvalCt`, `ValidFullDomainTFHEKeys`, `ValidFullDomainTFHEPair`,
   `validFullDomainTFHEPair_eval`, `modulusSwitch_lweModSwitch_eq_of_budget`, and
   `add_sub_phase_wrap` from `CslibFrontier/Crypto/Computational/RLWE/TFHE/FullDomain.lean`, and
   `exists_isCircuitBootKey_lweKsk_of_mem_support` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrapNoise.lean` (requiring no
   `pfksMaskErrLaw` bound, guarding `pfksBodyErrLaw`'s matrix bound on `n_lwe ≠ 0 →`, and bounding
   fresh noise by `P.maxErrBd`), clamping tracked
   error by `P.maxErrBd = max P.freshErrBd P.pbsNoiseBound` across arbitrary depth and lifting into
   `ThresholdFHE.indCPADAdvantage_option_le`.
3. **Full-coalition necessity bound** (`tfheAdditiveFullCoalitionDistinguisher`,
   `decQueryBounded_tfheAdditiveFullCoalitionDistinguisher`,
   `indCPADAdvantage_tfheAdditive_fullCoalition_eq_one`): reuses
   `CKKSAndTFHE.optionEncDistinguisher` to sum `pk.corruptShares` directly when `C = Finset.univ`
   and achieve exact `indCPADAdvantage = 1` in `0` decryption queries for arbitrary
   `P.smudgeBd : ℕ`.

## Scope

* `indCPADAdvantage_tfheAdditiveScheme_le` is the statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`, not an end-to-end computational `IND-CPA^D` theorem. The
  `Option` tag is exposed in the clear; an end-to-end computational bound further requires an
  `IsOraclePPT` witness and RLWE / circular-security assumptions on `cbk`, `ksk`, and fresh LWE
  ciphertexts given corrupt shares.
* Section 1 (`additiveLWEPartial` through `closeTo_tfheAdditiveDec_ideal`) imposes no `Odd q` or
  `q.Prime` restriction and supports power-of-two moduli `q = 2 ^ k` as well as `N = 0`. Section 2
  (`tfheAdditiveScheme`) inherits `Odd q` from `fullDomainPBS` / `circuitBootstrap` (which divides
  by `2` in `ZMod q`), while still dropping `q.Prime`, `N < q`, and `Nat.Coprime N! p`.
* Each decryption query returns `(comb, corrupt smudging coins on C)` rather than individual honest
  partial decryptions.
* Encryption is symmetric-key under `binarySecret q s_in`; `keyGen` samples uniform binary `s_in`,
  `S ← sRLWELaw`, `N - 1` uniform additive share masks `r` (with the last share fixed to
  `binarySecret q s_in - ∑ j, r j`), `cbk ← circuitBootKeyLaw`, and `ksk ← lweKskLaw`. Static
  semi-honest corruptions only; distributed key generation, active security, and adaptive
  corruptions are out of scope.
* `indCPADAdvantage_tfheAdditive_fullCoalition_eq_one` requires no `hS`, `hbk`, `hpm`, `hpb`,
  `hks`, or `P.smudgeBd` upper bound, since the distinguisher queries only `Enc`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.additiveLWEPartial`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveLWECombine`: 1-round additive `N`-of-`N` LWE partial
  decryption and combination (reusing `Cslib.ProbComp.completeShares` for share assignment).
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveDecPMF`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveIdealDecPMF`: real and plaintext-only flooded
  additive threshold TFHE decryption distributions.
* `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveTFHEParams`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveTFHEPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveTFHESecretKey`: parameters (extending
  `TFHE.FullDomainTFHEParams` from `CslibFrontier/Crypto/Computational/RLWE/TFHE/FullDomain.lean`)
  and public/secret keys, reusing `TFHE.TFHEFullDomainOp`, `TFHE.tfheFullDomainEvalPlain`,
  `TFHE.fullDomainTFHEEvalCt`, `TFHE.ValidFullDomainTFHEKeys`, and `TFHE.ValidFullDomainTFHEPair`.
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveIdealDec`: `ApproxHEScheme` and ideal simulator.
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveFullCoalitionDistinguisher`: `0`-decryption-query
  distinguisher witnessing necessity of `C ≠ Finset.univ`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveDecPMF_exact`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_tfheAdditiveDec_ideal`: exact `ZMod.modulusSwitch p`
  recovery and single-honest-party statistical simulation over arbitrary positive modulus `q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.tfheAdditiveScheme_dec_exact_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_tfheAdditiveScheme_le`: paired exact decryption
  and flooding simulation, and adaptive `IND-CPA^D` statistical-simulation bound (reusing
  `TFHE.validFullDomainTFHEPair_eval` and `TFHE.exists_isCircuitBootKey_lweKsk_of_mem_support`, with
  no `pfksMaskErrLaw` bound, `pfksBodyErrLaw`'s matrix bound guarded on `n_lwe ≠ 0 →`, and fresh
  noise bounded by `P.maxErrBd`).
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_tfheAdditiveFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_tfheAdditive_fullCoalition_eq_one`: exact
  full-coalition `IND-CPA^D` advantage `1` in `0` decryption queries for arbitrary
  `P.smudgeBd : ℕ`.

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
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Scalar 1-Round Additive Threshold LWE Decryption and Flooding -/

/-- Flooded partial decryption of a scalar LWE ciphertext under additive share `share` and integer
smudging noise `e_sm`: `ct.mask ⬝ᵥ share + e_sm` modulo `q`. -/
@[expose] def additiveLWEPartial {n_lwe q : ℕ} (ct : LWECiphertext n_lwe q)
    (share : Fin n_lwe → ZMod q) (e_sm : ℤ) : ZMod q :=
  ct.mask ⬝ᵥ share + (e_sm : ZMod q)

/-- Combination of all `N` additive scalar LWE partial decryptions:
`ct.body - ∑ i : Fin N, partials i` modulo `q`. -/
@[expose] def additiveLWECombine {n_lwe q N : ℕ} (ct : LWECiphertext n_lwe q)
    (partials : Fin N → ZMod q) : ZMod q :=
  ct.body - ∑ i : Fin N, partials i

private theorem additiveLWECombine_eq {n_lwe q N : ℕ} (s : Fin n_lwe → ZMod q)
    (shares : Fin N → Fin n_lwe → ZMod q) (hs : ∀ j, ∑ i : Fin N, shares i j = s j)
    (ct : LWECiphertext n_lwe q) (e_sm : Fin N → ℤ) :
    additiveLWECombine ct (fun i => additiveLWEPartial ct (shares i) (e_sm i)) =
      ct.phase s - ((∑ i : Fin N, e_sm i : ℤ) : ZMod q) := by
  have hdot : ∑ i : Fin N, ct.mask ⬝ᵥ shares i = ct.mask ⬝ᵥ s := by
    simp only [dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hs j]
  simp only [additiveLWECombine, additiveLWEPartial, LWECiphertext.phase,
    Finset.sum_add_distrib, hdot, Int.cast_sum]
  exact sub_add_eq_sub_sub _ _ _

/-- Real flooded additive `N`-of-`N` threshold TFHE decryption: draws independent uniform smudging
noises from `polyUniformPMF 1 B_sm`, combines all `N` shares via `additiveLWECombine` of
`additiveLWEPartial`, and pairs the combined residue modulo `q` with corrupt coins on `C`. -/
@[expose] noncomputable def tfheAdditiveDecPMF {n_lwe q N : ℕ} (C : Finset (Fin N)) (B_sm : ℕ)
    (shares : Fin N → Fin n_lwe → ZMod q) (ct : LWECiphertext n_lwe q) :
    PMF (ZMod q × ((i : C) → ℤ)) :=
  (piFintype fun _ : Fin N => polyUniformPMF 1 B_sm).map fun e_sm =>
    (additiveLWECombine ct fun i => additiveLWEPartial ct (shares i) ((e_sm i).coeffs 0),
      fun i => (e_sm i.val).coeffs 0)

/-- Ideal plaintext-only flooded additive threshold TFHE decryption independent of shares and
ciphertext error. -/
@[expose] noncomputable def tfheAdditiveIdealDecPMF (p q : ℕ) {N : ℕ} (C : Finset (Fin N))
    (B_sm : ℕ) (m : ZMod p) : PMF (ZMod q × ((i : C) → ℤ)) :=
  (piFintype fun _ : Fin N => polyUniformPMF 1 B_sm).map fun e_sm =>
    (((m.val * (q / p) : ℕ) : ZMod q) - ((∑ i : Fin N, (e_sm i).coeffs 0 : ℤ) : ZMod q),
      fun i => (e_sm i.val).coeffs 0)

/-- Exact threshold TFHE plaintext recovery for every output supported by `tfheAdditiveDecPMF` over
arbitrary positive modulus `q` (no `Odd q`, `q.Prime`, or `N!` requirement). -/
theorem tfheAdditiveDecPMF_exact {n_lwe p q N B_e B_sm : ℕ} [NeZero p]
    (s : Fin n_lwe → ZMod q) (shares : Fin N → Fin n_lwe → ZMod q)
    (hs : ∀ j, ∑ i : Fin N, shares i j = s j) (C : Finset (Fin N))
    (ct : LWECiphertext n_lwe q) (m : ZMod p) (e : ℤ)
    (hphase : ct.phase s = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))
    (he : |e| ≤ (B_e : ℤ))
    (hq : 2 * (p * (B_e + N * B_sm) + (q % p) * (p - 1)) < q)
    {comb : ZMod q} {coins : (i : C) → ℤ}
    (hy : (comb, coins) ∈ (tfheAdditiveDecPMF C B_sm shares ct).support) :
    ZMod.modulusSwitch p comb = m := by
  supp_cases hy [tfheAdditiveDecPMF] with ⟨e_sm, hsm, hcomb, _⟩
  rw [← hcomb, additiveLWECombine_eq s shares hs ct (fun i => (e_sm i).coeffs 0), hphase]
  have hsum_bd : |∑ i : Fin N, (e_sm i).coeffs 0| ≤ ((N * B_sm : ℕ) : ℤ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ =>
        (mem_support_polyUniformPMF 1 B_sm (e_sm i)).mp
          ((mem_support_piFintype_iff _ _).mp hsm i) 0).trans_eq (by simp)
  have hcast : (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) -
      ((∑ i : Fin N, (e_sm i).coeffs 0 : ℤ) : ZMod q)) =
      ((((q / p : ℕ) : ℤ) * (m.val : ℕ) + (e - ∑ i : Fin N, (e_sm i).coeffs 0) : ℤ) : ZMod q) := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm,
      add_sub_assoc]
  rw [hcast]
  have hms := ZMod.modulusSwitch_scale_add_eq (Q := q) (q := p)
    (B_M := p - 1) (B_e := B_e + N * B_sm) (M := m.val) (e := e - ∑ i : Fin N, (e_sm i).coeffs 0)
    (by simpa only [Int.abs_natCast] using
      Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt m)))
    (by
      simpa only [Nat.cast_add] using (abs_sub _ _).trans (add_le_add he hsum_bd)) hq
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hms

/-- Single-honest-party additive TFHE flooding: for any proper corrupt coalition `C ≠ Finset.univ`
and arbitrary modulus `q` (no `Odd q`, `q.Prime`, `N!`, or wrap-around guard), shifting the
canonical honest pivot coin absorbs `e` with `CloseTo` distance `B_e / (2 * B_sm + 1)`. -/
theorem closeTo_tfheAdditiveDec_ideal {n_lwe p q N B_e B_sm : ℕ}
    (s : Fin n_lwe → ZMod q) (shares : Fin N → Fin n_lwe → ZMod q)
    (hs : ∀ j, ∑ i : Fin N, shares i j = s j) (C : Finset (Fin N)) (hC : C ≠ Finset.univ)
    (ct : LWECiphertext n_lwe q) (m : ZMod p) (e : ℤ)
    (hphase : ct.phase s = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))
    (he : |e| ≤ (B_e : ℤ)) :
    CloseTo (tfheAdditiveDecPMF C B_sm shares ct) (tfheAdditiveIdealDecPMF p q C B_sm m)
      (((B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0)) := by
  have hbase := closeTo_additiveFlood_of_eq (B_sm := B_sm) C hC 1
    (Negacyclic.ofCoeffs fun _ : Fin 1 => ((m.val * (q / p) : ℕ) : ℤ))
    (Negacyclic.ofCoeffs fun _ : Fin 1 => e)
    (fun l => by
      fin_cases l
      simpa using he)
    (fun e_sm =>
      additiveLWECombine ct fun i => additiveLWEPartial ct (shares i) ((e_sm i).coeffs 0))
    (fun poly => (poly.coeffs 0 : ZMod q))
    fun e_sm _ => by
      rw [additiveLWECombine_eq s shares hs ct (fun i => (e_sm i).coeffs 0), hphase]
      simp only [one_smul, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_sum,
        Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
        Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_natCast]
  have hmapped := hbase.map fun x : ZMod q × ((i : C) → Negacyclic ℤ 1) =>
    (x.1, fun i => (x.2 i).coeffs 0)
  rw [one_mul, ENNReal.coe_div (by positivity : (2 * (B_sm : ℝ≥0) + 1) ≠ 0)] at hmapped
  simpa only [tfheAdditiveDecPMF, tfheAdditiveIdealDecPMF, PMF.map_comp, Function.comp_def,
    one_smul, Negacyclic.coeffs_sub, Negacyclic.coeffs_sum, Pi.sub_apply, Finset.sum_apply,
    Negacyclic.coeffs_ofCoeffs, Int.cast_sub, Int.cast_sum, Int.cast_natCast] using hmapped

/-! ### 2. Arbitrary-Depth Full-Domain Additive TFHE `IND-CPA^D` Scheme -/

/-- Public parameters of the arbitrary-depth additive `N`-of-`N` threshold full-domain TFHE scheme
over `LWECiphertext n_lwe q` with plaintext modulus `p` and bootstrapping ring dimension `d`. No
primality condition on `q` and no coprimality condition on `(N!, p)` are required; `Odd q` is
inherited from `fullDomainPBS` / `circuitBootstrap`. -/
structure AdditiveTFHEParams (d p q N n_lwe : ℕ) extends FullDomainTFHEParams d p q n_lwe where
  /-- At least one party participates in the additive `N`-of-`N` sharing. -/
  hN : 0 < N
  /-- Per-party uniform box smudging radius. -/
  smudgeBd : ℕ

/-- Public key view exposed to corrupt coalition `C`: corrupt additive shares of
`binarySecret q s_in`, the circuit-bootstrapping key `cbk`, and the LWE key-switching key `ksk`. -/
structure AdditiveTFHEPublicKey {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N)) where
  /-- Additive secret shares held by the corrupt coalition `C`. -/
  corruptShares : (i : C) → Fin n_lwe → ZMod q
  /-- Circuit-bootstrapping evaluation key. -/
  cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf
  /-- LWE key-switching key mapping `S.coeffs` back to `binarySecret q s_in`. -/
  ksk : LWEKeySwitchKey d n_lwe q P.ℓKs

/-- Dealer secret key for `tfheAdditiveScheme`: binary LWE secret `sIn` and additive share masks
`r` for the first `N - 1` parties. -/
structure AdditiveTFHESecretKey {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) where
  /-- Binary LWE secret key. -/
  sIn : Fin n_lwe → Bool
  /-- Random additive share masks for the first `N - 1` parties. -/
  r : Fin (N - 1) → Fin n_lwe → ZMod q

/-- Arbitrary-depth additive `N`-of-`N` threshold full-domain TFHE `ApproxHEScheme` for corrupt
coalition `C`. -/
@[expose] noncomputable def tfheAdditiveScheme {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ)) :
    ApproxHEScheme (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (AdditiveTFHEPublicKey P C) (AdditiveTFHESecretKey P) (TFHEFullDomainOp p)
      (Option (ZMod q × ((i : C) → ℤ))) :=
  haveI : NeZero q := ⟨P.hq_odd.pos.ne'⟩
  { keyGen := (PMF.uniformOfFintype (Fin n_lwe → Bool)).bind fun s_in =>
      sRLWELaw.bind fun S =>
      (PMF.uniformOfFintype (Fin (N - 1) → Fin n_lwe → ZMod q)).bind fun r =>
      (circuitBootKeyLaw P.bBr P.bPf (castPoly S) s_in bkErrLaw
        pfksMaskErrLaw pfksBodyErrLaw).bind fun cbk =>
      (lweKskLaw P.bKs (binarySecret q s_in) (castPoly S).coeffs kskErrLaw).map fun ksk =>
        ⟨⟨fun i => Cslib.ProbComp.completeShares N (binarySecret q s_in) r i.val, cbk, ksk⟩,
          ⟨s_in, r⟩⟩
    enc _ sk msg :=
      match msg with
      | none => PMF.pure none
      | some m => (PMF.uniformOfFintype (Fin n_lwe → ZMod q)).bind fun a =>
          encErrLaw.map fun (e : ℤ) =>
            some (lweEncrypt (binarySecret q sk.sIn) a
              (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q)))
    evalPlain := tfheFullDomainEvalPlain p
    evalCt := fun pk => fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk
    dec sk ct :=
      match ct with
      | none => PMF.pure none
      | some lct =>
          (tfheAdditiveDecPMF C P.smudgeBd
            (Cslib.ProbComp.completeShares N (binarySecret q sk.sIn) sk.r) lct).map some }

/-- Plaintext-only ideal decryption simulator for `tfheAdditiveScheme`. -/
@[expose] noncomputable def tfheAdditiveIdealDec {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N))
    (_pk : AdditiveTFHEPublicKey P C) (msg : Option (ZMod p)) :
    PMF (Option (ZMod q × ((i : C) → ℤ))) :=
  match msg with
  | none => PMF.pure none
  | some m => (tfheAdditiveIdealDecPMF p q C P.smudgeBd m).map some

/-! ### 3. Exact Decryption, Simulation, and Full-Coalition Separation -/

/-- Paired exact decryption and single-honest-party statistical simulation for
`tfheAdditiveScheme.dec`: every supported output `(comb, coins)` recovers `m` via
`ZMod.modulusSwitch p comb`, and whenever `C ≠ Finset.univ`, real and ideal decryption
distributions are `CloseTo` within `P.maxErrBd / (2 * P.smudgeBd + 1)`. -/
theorem tfheAdditiveScheme_dec_exact_and_closeTo_ideal {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N))
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (pk : AdditiveTFHEPublicKey P C) (sk : AdditiveTFHESecretKey P)
    (m : ZMod p) (lct : LWECiphertext n_lwe q) (e : ℤ)
    (hph : lct.phase (binarySecret q sk.sIn) = ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))
    (he : |e| ≤ (P.maxErrBd : ℤ))
    (hdec : 2 * (p * (P.maxErrBd + N * P.smudgeBd) + (q % p) * (p - 1)) < q) :
    (∀ out ∈ ((tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
        kskErrLaw).dec sk (some lct)).support,
      ∃ comb coins, out = some (comb, coins) ∧ ZMod.modulusSwitch p comb = m) ∧
    (C ≠ Finset.univ →
      CloseTo ((tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
          kskErrLaw).dec sk (some lct))
        (tfheAdditiveIdealDec P C pk (some m))
        (((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0))) := by
  have : NeZero p := ⟨P.hp.ne'⟩
  have : NeZero N := ⟨P.hN.ne'⟩
  have hsum : ∀ j, ∑ i : Fin N,
      Cslib.ProbComp.completeShares N (binarySecret q sk.sIn) sk.r i j = binarySecret q sk.sIn j :=
    fun j => by
      simpa only [Finset.sum_apply] using
        congrFun (Cslib.ProbComp.sum_completeShares N (binarySecret q sk.sIn) sk.r) j
  refine ⟨fun out hout => ?_, fun hC => ?_⟩
  · dsimp only [tfheAdditiveScheme] at hout
    supp_cases hout with ⟨⟨comb, coins⟩, hy, rfl⟩
    exact ⟨comb, coins, rfl, tfheAdditiveDecPMF_exact
      (binarySecret q sk.sIn) _ hsum C lct m e hph he hdec hy⟩
  · dsimp only [tfheAdditiveScheme, tfheAdditiveIdealDec]
    exact (closeTo_tfheAdditiveDec_ideal (binarySecret q sk.sIn) _ hsum C hC lct m e hph he).map
      some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for additive `N`-of-`N` threshold TFHE for
any proper corrupt coalition `C ≠ Finset.univ`, independent of circuit depth, `d`, and `n_lwe`.
This is a statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_tfheAdditiveScheme_le {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N)) (hC : C ≠ Finset.univ)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (hfresh : ∀ e ∈ encErrLaw.support, |e| ≤ (P.maxErrBd : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpb : ∀ err ∈ pfksBodyErrLaw.support,
      (n_lwe ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ))
    (A : INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (AdditiveTFHEPublicKey P C) (TFHEFullDomainOp p) (Option (ZMod q × ((i : C) → ℤ))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw) A ≤
      indCPADSimAdvantage (tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw) (tfheAdditiveIdealDec P C) A +
        2 * (q_D : ℝ≥0) * (((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  simpa only [one_mul] using indCPADAdvantage_option_le
    (tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw)
    (tfheAdditiveIdealDec P C)
    (fun pk sk => ValidFullDomainTFHEKeys P.toFullDomainTFHEParams pk.cbk pk.ksk sk.sIn)
    (fun sk => ValidFullDomainTFHEPair P.toFullDomainTFHEParams sk.sIn) (fun _ => P.maxErrBd)
    1 P.maxErrBd (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun kp hkp => by
      have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
      dsimp only [tfheAdditiveScheme] at hkp
      supp_cases hkp with ⟨s_in, S, _, r, cbk, hcbkm, ksk, hkskm, rfl⟩
      obtain ⟨e_br0, e_br1, _, em1, _, eb1, e_ksk, hcbk, hbm, _, hpm, hk, hkm⟩ :=
        exists_isCircuitBootKey_lweKsk_of_mem_support s_in S hcbkm hkskm
      have hbr := hbk (e_br0, e_br1) hbm
      have hbd := hpb (em1, eb1) hpm
      exact ⟨S, e_br0, e_br1, em1, eb1, e_ksk, hcbk.1, fun i j r => (hbr i j r).1,
        fun i j r => (hbr i j r).2, hcbk.2.2, hbd.1, hbd.2, hk, hks e_ksk hkm⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ m _ _ hct => by
      simp only [tfheAdditiveScheme, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image, exists_prop] at hct
      obtain ⟨a, -, e, he, rfl⟩ := hct
      exact ⟨e, phase_lweEncrypt _ _ _, hfresh e he⟩)
    (fun _ _ op ms cts hpk h =>
      validFullDomainTFHEPair_eval P.toFullDomainTFHEParams hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk m ct _ hvp => by
      have : NeZero N := ⟨P.hN.ne'⟩
      obtain ⟨e, hph, he⟩ := hvp
      have hsum : ∀ j, ∑ i : Fin N,
          Cslib.ProbComp.completeShares N (binarySecret q sk.sIn) sk.r i j =
          binarySecret q sk.sIn j := fun j => by
        simpa only [Finset.sum_apply] using
          congrFun (Cslib.ProbComp.sum_completeShares N (binarySecret q sk.sIn) sk.r) j
      have hclose := (closeTo_tfheAdditiveDec_ideal (B_sm := P.smudgeBd)
        (binarySecret q sk.sIn) _ hsum C hC ct m e hph he).map some
      dsimp only [tfheAdditiveScheme, tfheAdditiveIdealDec]
      simpa only [one_mul, ENNReal.coe_div (by positivity : (2 * P.smudgeBd + 1 : ℝ≥0) ≠ 0),
        ENNReal.coe_natCast, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat,
        ENNReal.coe_one] using hclose)
    (fun _ => le_rfl) A hq

/-! ### 4. Full-Coalition Necessity Bound -/

/-- `0`-decryption-query distinguisher for the full corrupt coalition `C = Finset.univ`: sums the
exposed additive shares directly, queries `Enc(some m₀, some m₁)`, applies `ZMod.modulusSwitch p`
to `c.phase s_rec`, and checks equality with `m₁`. -/
@[expose] def tfheAdditiveFullCoalitionDistinguisher {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N)) (m₀ m₁ : ZMod p) :
    INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (AdditiveTFHEPublicKey P C) (TFHEFullDomainOp p) (Option (ZMod q × ((i : C) → ℤ))) :=
  optionEncDistinguisher (fun pk c =>
    ZMod.modulusSwitch p (c.phase fun j => ∑ i : C, pk.corruptShares i j)) m₀ m₁ m₁

/-- `tfheAdditiveFullCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_tfheAdditiveFullCoalitionDistinguisher {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N)) (m₀ m₁ : ZMod p) :
    DecQueryBounded (tfheAdditiveFullCoalitionDistinguisher P C m₀ m₁) 0 :=
  decQueryBounded_optionEncDistinguisher _ m₀ m₁ m₁

/-- Full-coalition necessity bound: when `C = Finset.univ` and `m₀ ≠ m₁`,
`tfheAdditiveFullCoalitionDistinguisher` wins `IND-CPA^D` against `tfheAdditiveScheme` with exact
advantage `1` in `0` decryption queries for arbitrary `P.smudgeBd : ℕ` (requiring no `hS`, `hbk`,
`hpm`, `hpb`, or `hks` bounds). -/
theorem indCPADAdvantage_tfheAdditive_fullCoalition_eq_one {d p q N n_lwe : ℕ}
    (P : AdditiveTFHEParams d p q N n_lwe) (C : Finset (Fin N)) (hC : C = Finset.univ)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (hfresh : ∀ e ∈ encErrLaw.support, |e| ≤ (P.freshErrBd : ℤ))
    (m₀ m₁ : ZMod p) (hne : m₀ ≠ m₁) :
    indCPADAdvantage (tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw) (tfheAdditiveFullCoalitionDistinguisher P C m₀ m₁) = 1 := by
  have : NeZero p := ⟨P.hp.ne'⟩
  have : NeZero N := ⟨P.hN.ne'⟩
  have hfresh_dec : 2 * (p * P.freshErrBd + (q % p) * (p - 1)) < q := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 * d) ?_
    have hle1 : P.freshErrBd ≤ 2 * max P.freshErrBd P.pbsNoiseBound + q % p :=
      (le_max_left _ _).trans ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_add_right _ _))
    have hmul : 2 * d * (2 * (p * P.freshErrBd + (q % p) * (p - 1))) =
        4 * d * (p * P.freshErrBd + (p - 1) * (q % p)) := by ring
    rw [hmul]
    exact ((Nat.mul_le_mul_left (4 * d)
      (Nat.add_le_add_right (Nat.mul_le_mul_left p hle1) _)).trans
      (Nat.le_add_left _ _)).trans_lt P.pbsFlatBudget
  refine indCPADAdvantage_optionEncDistinguisher_eq_one
    (tfheAdditiveScheme P C sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw)
    _ id m₀ m₁ hne fun kp hkp m _ ct hct => ?_
  dsimp only [tfheAdditiveScheme] at hkp hct
  supp_cases hkp with ⟨s_in, S, _, r, cbk, _, ksk, _, rfl⟩
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
    exists_prop] at hct
  obtain ⟨a, -, e, he, rfl⟩ := hct
  subst hC
  have hs_rec : (fun j => ∑ i : (Finset.univ : Finset (Fin N)),
      Cslib.ProbComp.completeShares N (binarySecret q s_in) r i.val j) = binarySecret q s_in := by
    funext j
    exact (Finset.sum_coe_sort Finset.univ
      (fun i => Cslib.ProbComp.completeShares N (binarySecret q s_in) r i j)).trans (by
      simpa only [Finset.sum_apply] using
        congrFun (Cslib.ProbComp.sum_completeShares N (binarySecret q s_in) r) j)
  refine ⟨_, rfl, ?_⟩
  dsimp only [id_eq]
  rw [hs_rec, phase_lweEncrypt]
  have hcast : ((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q) =
      ((((q / p : ℕ) : ℤ) * (m.val : ℕ) + e : ℤ) : ZMod q) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm]
  rw [hcast]
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    ZMod.modulusSwitch_scale_add_eq (Q := q) (q := p) (B_M := p - 1) (B_e := P.freshErrBd)
      (M := m.val) (e := e)
      (by simpa only [Int.abs_natCast] using
        Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt m)))
      (hfresh e he) hfresh_dec

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def additiveTFHEWitParams (N B_sm : ℕ) (hN : 0 < N) :
    AdditiveTFHEParams 6 2 (3 ^ 20) N 1 where
  hd := by norm_num
  hp := by norm_num
  hN := hN
  hq_odd := ⟨(3 ^ 20 - 1) / 2, by norm_num⟩
  bBr := 1
  ℓBr := 32
  bKs := 1
  ℓKs := 32
  bPf := 1
  ℓPf := 32
  bOut := 1
  ℓOut := 32
  q_le_br := by norm_num
  q_le_ks := by norm_num
  q_le_pf := by norm_num
  q_le_out := by norm_num
  secretSBd := 1
  brBd := 1
  ksBd := 1
  pfBd := 1
  freshErrBd := 1
  smudgeBd := B_sm
  signMargin := by norm_num [TFHE.pbsNoiseBound]
  pbsFlatBudget := by
    norm_num [fullDomainPBSNoiseBound, circuitBootNoiseBound, TFHE.pbsNoiseBound]

private noncomputable def witAddCoin : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map fun b => if b then 1 else -1

private theorem witAddCoin_supp {e : ℤ} (he : e ∈ witAddCoin.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases b <;> decide

private noncomputable def witAddBkLaw :=
  bkErrLawOfCoeff (n := 1) (d := 6) (ℓ := 32) (fun b : Bool => if b then 1 else -1)
    fun _ _ => PMF.uniformOfFintype Bool

private noncomputable def witAddPfksLaw :=
  pfksErrLawOfCoeff (n := 6) (d := 6) (ℓ := 32) (fun b : Bool => if b then 1 else -1)
    fun _ => PMF.uniformOfFintype Bool

private noncomputable def witAddKskLaw : PMF (Fin 6 → Fin 32 → ℤ) :=
  (PMF.pi fun _ : Fin 6 × Fin 32 => PMF.uniformOfFintype Bool).map
    fun ω j r => if ω (j, r) then 1 else -1

private theorem witAddBk_supp {err} (herr : err ∈ witAddBkLaw.support) :
    ∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  intro i j r
  exact ⟨by cases h : ω i ⟨false, j, r⟩ <;> simp [rgswErrPoly₀, h],
    by cases h : ω i ⟨true, j, r⟩ <;> simp [rgswErrPoly₁, h]⟩

private theorem witAddPfks_supp {err} (herr : err ∈ witAddPfksLaw.support) :
    (∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact ⟨fun i j r => by cases h : ω (i.castSucc, j, r) <;> simp [h],
    fun j r => by
      change |if ω (Fin.last 6, j, r) then (1 : ℤ) else -1| ≤ 1
      cases h : ω (Fin.last 6, j, r) <;> simp⟩

private theorem witAddKsk_supp {err} (herr : err ∈ witAddKskLaw.support) :
    ∀ j r, |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact fun j r => by cases h : ω (j, r) <;> simp [h]

private def witAddCBK : CircuitBootKey 1 6 (3 ^ 20) 32 32 :=
  let S : Negacyclic (ZMod (3 ^ 20)) 6 := 1
  let e : Negacyclic ℤ 6 := 1
  let mkPFKS (out : Negacyclic (ZMod (3 ^ 20)) 6) : PrivFuncKSKey 6 6 (3 ^ 20) 32 :=
    { maskKeys := fun i => ⟨fun j =>
        ⟨0, (2 ^ (j.val * 1) : ZMod (3 ^ 20)) • (S.coeffs i • out) + castPoly e⟩⟩
      bodyKey := ⟨fun j => ⟨0, (2 ^ (j.val * 1) : ZMod (3 ^ 20)) • out + castPoly e⟩⟩ }
  { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0
      (fun _ => e) (fun _ => e)
    pfksMask := mkPFKS (-S)
    pfksBody := mkPFKS 1 }

private def witAddKSK : LWEKeySwitchKey 6 1 (3 ^ 20) 32 :=
  ⟨fun j r => ⟨0, (2 ^ (r.val * 1) : ZMod (3 ^ 20)) * (1 : Negacyclic (ZMod (3 ^ 20)) 6).coeffs j +
    (1 : ℤ)⟩⟩

-- Witness W1a (scheme + multi-depth eval): odd composite `q = 3 ^ 20` (`¬ Nat.Prime`), `N = 2`,
-- `p = 2` (`¬ Nat.Coprime 2! 2`), `d = 6, n_lwe = 1, b = 1, ℓ = 32, B_sm = 10 ^ 7`: evaluates
-- `const 1 → bootUnary (fun x => if x = 0 then 1 else 0) → bootAdd → bootSub`, verifies exact
-- recovery, `CloseTo < 1`, and `1`-query `indCPADAdvantage_tfheAdditiveScheme_le` slack `< 1 / 20`.
private example :
    let P := additiveTFHEWitParams 2 10000000 (by decide)
    let sLaw := polyUniformPMF 6 1
    let sch := tfheAdditiveScheme P {0} sLaw witAddCoin witAddBkLaw witAddPfksLaw witAddPfksLaw
      witAddKskLaw
    let pk : AdditiveTFHEPublicKey P {0} :=
      ⟨fun i =>
          Cslib.ProbComp.completeShares 2 (binarySecret (3 ^ 20) ![true]) (fun _ _ => 7) i.val,
        witAddCBK, witAddKSK⟩
    let sk : AdditiveTFHESecretKey P := ⟨![true], fun _ _ => 7⟩
    let A : INDCPADAdversary (Option (ZMod 2)) (Option (LWECiphertext 1 (3 ^ 20)))
        (AdditiveTFHEPublicKey P {0}) (TFHEFullDomainOp 2)
        (Option (ZMod (3 ^ 20) × ((i : ({0} : Finset (Fin 2))) → ℤ))) :=
      fun _ => ProbOracleComp.query (INDCPADQuery.dec 0) >>= fun _ => pure true
    ¬ Nat.Prime (3 ^ 20) ∧
    ¬ Nat.Coprime (Nat.factorial 2) 2 ∧
    (∃ ct, fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk .bootSub
        [fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk (.const 1) [],
         fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk .bootAdd
           [fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk (.const 1) [],
            fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk
              (.bootUnary fun x => if x = 0 then 1 else 0)
              [fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk (.const 1) []]]] =
        some ct ∧
      (∀ out ∈ (sch.dec sk (some ct)).support,
        ∃ comb coins, out = some (comb, coins) ∧ ZMod.modulusSwitch 2 comb = 0) ∧
      CloseTo (sch.dec sk (some ct)) (tfheAdditiveIdealDec P {0} pk (some 0))
        (((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0))) ∧
    indCPADAdvantage sch A ≤
      indCPADSimAdvantage sch (tfheAdditiveIdealDec P {0}) A +
        2 * ((1 : ℕ) : ℝ≥0) * (((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) ∧
    2 * ((1 : ℕ) : ℝ≥0) * (((P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) < 1 / 20 := by
  intro P sLaw sch pk sk A
  have h1 : ∀ r : Fin 6, |(1 : Negacyclic ℤ 6).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hcbk : IsCircuitBootKey 1 1 ![true] (castPoly (q := 3 ^ 20) (1 : Negacyclic ℤ 6)) witAddCBK
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => 1) (fun _ => 1) := by
    refine ⟨?_, ⟨fun _ _ => ?_, fun _ => ?_⟩, ⟨fun _ _ => ?_, fun _ => ?_⟩⟩
    · intro i
      simpa only [witAddCBK, map_one] using isRGSW_rgswEncrypt 1 (1 : Negacyclic (ZMod (3 ^ 20)) 6)
        (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0 (fun _ => 1) (fun _ => 1)
    all_goals simp [witAddCBK, Ciphertext.phase]
  have hksk : IsLWEKeySwitchKey 1 (binarySecret (3 ^ 20) ![true])
      (castPoly (q := 3 ^ 20) (1 : Negacyclic ℤ 6)).coeffs witAddKSK (fun _ _ => 1) := fun _ _ => by
    simp [witAddKSK, LWECiphertext.phase]
  have hpk : ValidFullDomainTFHEKeys P.toFullDomainTFHEParams pk.cbk pk.ksk ![true] :=
    ⟨1, _, _, _, _, _, hcbk.1, fun _ _ => h1, fun _ _ => h1, hcbk.2.2, fun _ _ _ => h1,
      fun _ => h1, hksk, fun _ _ => by decide⟩
  have h0 := validFullDomainTFHEPair_eval P.toFullDomainTFHEParams hpk (.const 1) [] []
    List.Forall₂.nil
  have h1p := validFullDomainTFHEPair_eval P.toFullDomainTFHEParams hpk
    (.bootUnary fun x => if x = 0 then 1 else 0) _ _ (List.Forall₂.cons h0 List.Forall₂.nil)
  have h2p := validFullDomainTFHEPair_eval P.toFullDomainTFHEParams hpk .bootAdd _ _
    (List.Forall₂.cons h0 (List.Forall₂.cons h1p List.Forall₂.nil))
  have h3p := validFullDomainTFHEPair_eval P.toFullDomainTFHEParams hpk .bootSub _ _
    (List.Forall₂.cons h0 (List.Forall₂.cons h2p List.Forall₂.nil))
  have hq : DecQueryBounded A 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hdec_bd : 2 * (2 * (P.maxErrBd + 2 * P.smudgeBd) + (3 ^ 20 % 2) * (2 - 1)) < 3 ^ 20 := by
    norm_num [P, additiveTFHEWitParams, FullDomainTFHEParams.maxErrBd,
      FullDomainTFHEParams.pbsNoiseBound, fullDomainPBSNoiseBound, circuitBootNoiseBound,
      TFHE.pbsNoiseBound]
  cases hc : fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk .bootSub
      [fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk (.const 1) [],
       fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk .bootAdd
         [fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk (.const 1) [],
          fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk
            (.bootUnary fun x => if x = 0 then 1 else 0)
            [fullDomainTFHEEvalCt P.toFullDomainTFHEParams pk.cbk pk.ksk (.const 1) []]]] with
  | none => simp only [hc, tfheFullDomainEvalPlain, ValidFullDomainTFHEPair] at h3p
  | some ct =>
    have ⟨e_out, hph, he_out⟩ :
        ValidFullDomainTFHEPair P.toFullDomainTFHEParams ![true] (some 0) (some ct) := by
      have hz : (1 - (1 + if (1 : ZMod 2) = 0 then 1 else 0) : ZMod 2) = 0 := by decide
      simpa only [hc, tfheFullDomainEvalPlain, hz] using h3p
    have hdec := tfheAdditiveScheme_dec_exact_and_closeTo_ideal P {0} sLaw witAddCoin
      witAddBkLaw witAddPfksLaw witAddPfksLaw witAddKskLaw pk sk 0 ct e_out hph he_out hdec_bd
    have hnot_p : ¬ Nat.Prime (3 ^ 20) := fun hp => by
      have h3 := hp.eq_one_or_self_of_dvd 3 (dvd_pow_self 3 (by decide))
      norm_num at h3
    refine ⟨hnot_p, by decide, ⟨ct, rfl, hdec.1, hdec.2 (by decide)⟩,
      indCPADAdvantage_tfheAdditiveScheme_le P {0} (by decide) sLaw witAddCoin witAddBkLaw
        witAddPfksLaw witAddPfksLaw witAddKskLaw
        (fun _ he => (witAddCoin_supp he).trans (Int.ofNat_le.mpr (le_max_left _ _)))
        (fun _ => witAddBk_supp)
        (fun _ herr => ⟨fun _ => (witAddPfks_supp herr).1, (witAddPfks_supp herr).2⟩)
        (fun _ => witAddKsk_supp) A hq,
      by norm_num [P, additiveTFHEWitParams, FullDomainTFHEParams.maxErrBd,
          FullDomainTFHEParams.pbsNoiseBound, fullDomainPBSNoiseBound, circuitBootNoiseBound,
          TFHE.pbsNoiseBound]⟩

-- Witness W1b: Closed full-coalition witness (`C = Finset.univ, N = 2, p = 2, q = 3 ^ 20`)
-- proving exact `indCPADAdvantage = 1` in `0` decryption queries for arbitrary `B_sm : ℕ`.
private example :
    ∀ B_sm : ℕ,
      let P := additiveTFHEWitParams 2 B_sm (by decide)
      let sLaw := polyUniformPMF 6 1
      let sch := tfheAdditiveScheme P Finset.univ sLaw witAddCoin witAddBkLaw witAddPfksLaw
        witAddPfksLaw witAddKskLaw
      indCPADAdvantage sch (tfheAdditiveFullCoalitionDistinguisher P Finset.univ 0 1) = 1 := by
  intro B_sm
  exact indCPADAdvantage_tfheAdditive_fullCoalition_eq_one
    (additiveTFHEWitParams 2 B_sm (by decide)) Finset.univ rfl (polyUniformPMF 6 1) witAddCoin
    witAddBkLaw witAddPfksLaw witAddPfksLaw witAddKskLaw (fun _ => witAddCoin_supp) 0 1 (by decide)

-- Witness W2: Scalar power-of-two modulus `q = 2 ^ 32` (`¬ Odd q`, `N = 2` and `N = 0` exact
-- recovery + `CloseTo < 1`), plus scheme boundaries `q_D = 0`, `C = ∅`, and `N = 1`.
private example :
    let shares2 : Fin 2 → Fin 1 → ZMod (2 ^ 32) := ![fun _ => 3, fun _ => -2]
    let shares0 : Fin 0 → Fin 1 → ZMod (2 ^ 32) := Fin.elim0
    let ct1 : LWECiphertext 1 (2 ^ 32) := lweEncrypt (fun _ => 1) (fun _ => 5)
      (((1 * (2 ^ 32 / 2) : ℕ) : ZMod (2 ^ 32)) + (1 : ℤ))
    let ct0 : LWECiphertext 1 (2 ^ 32) := lweEncrypt (fun _ => 0) (fun _ => 5)
      (((1 * (2 ^ 32 / 2) : ℕ) : ZMod (2 ^ 32)) + (1 : ℤ))
    let P1 := additiveTFHEWitParams 1 10000000 (by decide)
    let sLaw := polyUniformPMF 6 1
    let sch := tfheAdditiveScheme P1 ∅ sLaw witAddCoin witAddBkLaw witAddPfksLaw witAddPfksLaw
      witAddKskLaw
    let A : INDCPADAdversary (Option (ZMod 2)) (Option (LWECiphertext 1 (3 ^ 20)))
        (AdditiveTFHEPublicKey P1 ∅) (TFHEFullDomainOp 2)
        (Option (ZMod (3 ^ 20) × ((i : (∅ : Finset (Fin 1))) → ℤ))) :=
      fun _ => pure true
    ¬ Odd (2 ^ 32) ∧
    (∀ comb coins, (comb, coins) ∈ (tfheAdditiveDecPMF {0} 10 shares2 ct1).support →
      ZMod.modulusSwitch 2 comb = (1 : ZMod 2)) ∧
    CloseTo (tfheAdditiveDecPMF {0} 10 shares2 ct1)
      (tfheAdditiveIdealDecPMF 2 (2 ^ 32) {0} 10 1) (((1 : ℕ) : ℝ≥0) / (2 * 10 + 1 : ℝ≥0)) ∧
    (∀ comb coins, (comb, coins) ∈ (tfheAdditiveDecPMF ∅ 10 shares0 ct0).support →
      ZMod.modulusSwitch 2 comb = (1 : ZMod 2)) ∧
    indCPADAdvantage sch A ≤ indCPADSimAdvantage sch (tfheAdditiveIdealDec P1 ∅) A + 0 := by
  intro shares2 shares0 ct1 ct0 P1 sLaw sch A
  have hsum2 : ∀ j : Fin 1, ∑ i : Fin 2, shares2 i j = 1 := fun j => by
    fin_cases j
    simp only [shares2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    decide
  have hsum0 : ∀ j : Fin 1, ∑ i : Fin 0, shares0 i j = 0 := fun _ => by simp
  have hq : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  refine ⟨by decide,
    fun _ _ hy => tfheAdditiveDecPMF_exact (B_e := 1) (fun _ => 1) shares2 hsum2 {0} ct1 1 1
      (phase_lweEncrypt _ _ _) (by decide) (by norm_num) hy,
    closeTo_tfheAdditiveDec_ideal (fun _ => 1) shares2 hsum2 {0} (by decide) ct1 1 1
      (phase_lweEncrypt _ _ _) (by decide),
    fun _ _ hy => tfheAdditiveDecPMF_exact (B_e := 1) (fun _ => 0) shares0 hsum0 ∅ ct0 1 1
      (phase_lweEncrypt _ _ _) (by decide) (by norm_num) hy,
    by
      simpa only [Nat.cast_zero, mul_zero, zero_mul] using
        indCPADAdvantage_tfheAdditiveScheme_le P1 ∅ (by decide) sLaw witAddCoin witAddBkLaw
          witAddPfksLaw witAddPfksLaw witAddKskLaw
          (fun _ he => (witAddCoin_supp he).trans (Int.ofNat_le.mpr (le_max_left _ _)))
          (fun _ => witAddBk_supp)
          (fun _ herr => ⟨fun _ => (witAddPfks_supp herr).1, (witAddPfks_supp herr).2⟩)
          (fun _ => witAddKsk_supp) A hq⟩

end Cslib.Crypto.RLWE.ThresholdFHE
