/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.IndCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noise-Flooded IND-CPA^D Simulation Bound and Attack for Multi-Key BGV

Bridges leveled `n`-party Multi-Key BGV homomorphic evaluation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean`) with multi-query proper-coalition
combined-decryption smudging simulation
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`) inside the `IND-CPA^D`
framework (`CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`). Background:
threshold and multi-key FHE decryption with noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], multi-key relinearization
[ChenChillottiSong2019], leveled BGV homomorphic arithmetic [BrakerskiGentryVaikuntanathan2014],
and `IND-CPA^D` security [LiMicciancio2021].

1. **Parameters, keys, operations, and leveled budget gating** (`MKBGVFloodParams`,
   `MKBGVOp`, `MKBGVMeta`, `MKBGVMsg`, `MKBGVLeveledCt`,
   `mkBGVAdmissibleMeta`, `mkBGVRawStepBudget`, `mkBGVStepBudget`, `mkBGVEvalPlain`,
   `mkBGVEvalOpCt`): reuses `MKLeveledPublicKey` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/IndCPAD.lean` for leveled `n`-party BGV across
   moduli `0, …, L` supporting `add`, `neg`, `mul` (`bgvMul`), and residue-preserving `modSwitch`
   (`mkBGVModSwitch` from `ℓ + 1` to `ℓ`), materializing computable `add`, `neg`, and `modSwitch`
   outputs via `materializeMKCiphertext` and gating admissibility against `P.maxErrBd` and the
   combined `t`-scaled smudging no-wrap condition
   `2 * ((t - 1) + t * (errBd + n * P.smudgeBd)) < P.moduli level`.
2. **Scheme, ideal simulator, and invariants** (`mkBGVScheme`, `mkBGVIdealDec`, `ValidMKBGVKeys`,
   `ValidMKBGVPair`): exposes corrupt coalition `C`'s secret keys and auxiliary randomness alongside
   per-level shared CRS vectors and `MKRelinKey`s in `PK`, decrypts via `mkMultiCombineReal` at
   `Q = 1, η = t`, and simulates via `mkMultiCombineSim` at `Q = 1, η = t`.
3. **Exact decryption, statistical simulation, and unchecked-attack separation**
   (`validMKBGVPair_eval`, `mkBGVScheme_dec_exact_and_closeTo_ideal`,
   `indCPADAdvantage_mkBGVScheme_le`, `mkBGVUncheckedScheme`, `mkBGVAddWrapAttackAdv`,
   `decQueryBounded_mkBGVAddWrapAttackAdv`, `indCPADAdvantage_mkBGVUnchecked_eq_one`):
   for any proper coalition `C ≠ Finset.univ` and `q_D`-decryption-query adversary `A`, every
   supported decryption output recovers the exact BGV plaintext while remaining `CloseTo`
   `mkBGVIdealDec` within `(d * x.info.errBd) / (2 * P.smudgeBd + 1)` (independent of `n`),
   yielding
   `indCPADAdvantage ≤ indCPADSimAdvantage + 2 * q_D * ((d * P.maxErrBd) / (2 * P.smudgeBd + 1))`.
   Removing the budget gate breaks `IND-CPA^D` with exact advantage `1` in `1` legal decryption
   query (`Enc(0, 1)`, `k` self-additions with `1 ≤ k`, `Dec(k)`), including under active
   `t`-scaled smudging and non-degenerate error laws (`polyUniformPMF 2 1`).

## Scope

* Unlike single-key `CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledINDCPAD.lean` (zero
  statistical slack because only the final exact plaintext is revealed), approximate
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean`, and single-modulus
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean`, leveled multi-key BGV uses
  `t`-scaled noise smudging (`η = t`) and exposes the combined noisy phase
  `ct.phase s - castPoly ((t : ℤ) • ∑ i, e_sm i)` paired with `C`'s semi-honest smudging coins;
  smudging hides the circuit-dependent `t`-scaled error quotient while keeping
  `BGV.decrypt t 0 ⟨0, comb⟩` exact.
* This module proves a concrete statistical-simulation step `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`,
  not an end-to-end computational `IND-CPA^D` theorem:
  1. `enc` exposes `x.info` and the `Option` tag in the clear, so turning the inequality into a
     computational bound requires restricting `Enc(m₀, m₁)` queries to equal public metadata.
  2. `INDCPADAdversary` is unbounded; bounding `indCPADSimAdvantage` requires an `IsOraclePPT`
     witness plus RLWE / circular-security assumptions on the CRS, `MKRelinKey`s, and fresh
     ciphertexts under honest parties' keys outside `C`.
* `enc` encrypts under the full secret vector `s` directly (joint symmetric-key model matching
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean`) using the canonical unsigned
  lift `BFV.plainLift` (in `[0, t - 1]`, matching `exists_bgv_quot_real` in
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean`), giving carry `1` on `add`/`neg`
  and exact no-wrap `2 * ((t - 1) + t * (errBd + n * P.smudgeBd)) < P.moduli level`.
* `dec` exposes the combined output `mkCombine` paired with `C`'s semi-honest smudging coins rather
  than individual honest partial shares (which depend on honest secret keys `s i`, `i ∉ C`).
  Active/malicious corruptions and `C = Finset.univ` are outside scope (full corruption breaks
  flooding with advantage `1`, shown in
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Simulation.lean`).
* `MKBGVFloodParams` requires `Nat.Coprime t (P.moduli ℓ)` at every level `ℓ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVNoise.lean`), preventing noiseless mod-`p`
  linear relations on honest secrets `s i` from `IsMKRelinKey t` when `p ∣ gcd(t, P.moduli ℓ)`
  (`p > 1`); both `mkBGVScheme_dec_exact_and_closeTo_ideal` and `indCPADAdvantage_mkBGVScheme_le`
  pair their conclusions with `uniformOfFintype_map_mul_coprime`.
* `mkBGVRawStepBudget` clamps `.mul` and `.modSwitch` error tags below by `max P.freshErrBd (...)`,
  so tags stay at least `P.freshErrBd` (and lower levels satisfying
  `P.moduli ℓ ≤ 2 * ((t - 1) + t * (P.freshErrBd + n * P.smudgeBd))` remain rejected).
* `mkBGVUncheckedScheme` omits only the admissibility gate (keeping identical `keyGen`, `enc`,
  `add`, `neg`, `mul`, `modSwitch`, and `dec` semantics) and admits a `1`-decryption-query `k`-fold
  self-addition (`1 ≤ k`) exact advantage-`1` attack for any coalition `C`, including under active
  `t`-scaled smudging and `polyUniformPMF 2 1` (Witness 1b: `q = 127, k = 6, smudgeBd = 5`,
  threshold `q / 4 = 31`, separating `b = 0` at `≤ 21` from `b = 1` at `≥ 42`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKBGVFloodParams`,
  `Cslib.Crypto.RLWE.MultiKey.MKBGVOp`, `Cslib.Crypto.RLWE.MultiKey.MKBGVMeta`,
  `Cslib.Crypto.RLWE.MultiKey.MKBGVMsg`, `Cslib.Crypto.RLWE.MultiKey.MKBGVLeveledCt`: leveled
  `n`-party BGV parameters, operations, metadata, and ciphertexts (reusing
  `Cslib.Crypto.RLWE.MultiKey.MKLeveledPublicKey`).
* `Cslib.Crypto.RLWE.MultiKey.mkBGVAdmissibleMeta`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRawStepBudget`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVStepBudget`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVStepBudget_some_iff`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalPlain`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalOpCt`: computable budget gating (with `@[simp]`
  characterization `mkBGVStepBudget_some_iff`) and leveled evaluation.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVScheme`, `Cslib.Crypto.RLWE.MultiKey.mkBGVIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.ValidMKBGVKeys`, `Cslib.Crypto.RLWE.MultiKey.ValidMKBGVPair`:
  budget-gated leveled multi-key BGV `ApproxHEScheme`, ideal simulator, and invariants.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVUncheckedScheme`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVAddWrapAttackAdv`: unchecked leveled multi-key BGV scheme and
  `1`-query add-wrap distinguishing adversary.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.validMKBGVKeys_of_mem_support`: extracts `ValidMKBGVKeys` from any
  supported `mkBGVScheme.keyGen` keypair.
* `Cslib.Crypto.RLWE.MultiKey.validMKBGVPair_eval`: preservation of `ValidMKBGVPair` under `add`,
  `neg`, `mul`, and `modSwitch`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVScheme_dec_exact_and_closeTo_ideal`: exact BGV plaintext
  recovery paired with `CloseTo` simulation against `mkBGVIdealDec` for any `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBGVScheme_le`: concrete `n`-independent
  multi-party `IND-CPA^D` statistical-simulation bound for any proper coalition `C ≠ Finset.univ`.
* `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkBGVAddWrapAttackAdv`: `1`-decryption-query bound
  for `mkBGVAddWrapAttackAdv`.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBGVUnchecked_eq_one`: exact advantage-`1` attack
  on `mkBGVUncheckedScheme` in `1` legal decryption query.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], ASIACRYPT 2019, Part II, LNCS 11922, pp. 446–472, Springer, 2019.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Crypto.RLWE.ThresholdFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Parameters, Keys, Operations, and Leveled Budget Gating -/

/-- Parameters for a leveled `n`-party noise-flooded Multi-Key BGV scheme over `L + 1` moduli
`moduli 0, …, moduli L` with plaintext modulus `t`. -/
structure MKBGVFloodParams (n d t L : ℕ) where
  /-- Ciphertext modulus at each level `ℓ ∈ Fin (L + 1)`. -/
  moduli : Fin (L + 1) → ℕ
  /-- Positivity of the plaintext modulus `t`. -/
  ht : 0 < t
  /-- Positivity of every level modulus. -/
  moduli_pos : ∀ ℓ : Fin (L + 1), 0 < moduli ℓ
  /-- Residue preservation `moduli ℓ ≡ moduli (ℓ + 1) [MOD t]` for modulus switching. -/
  moduli_mod : ∀ ℓ : Fin L, moduli ℓ.castSucc ≡ moduli ℓ.succ [MOD t]
  /-- Coprimality `Nat.Coprime t (moduli ℓ)` at every level, matching
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean`. -/
  moduli_coprime : ∀ ℓ : Fin (L + 1), Nat.Coprime t (moduli ℓ)
  /-- Base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Number of gadget digits used for relinearization keys. -/
  ksLen : ℕ
  /-- Gadget completeness `moduli ℓ ≤ 2 ^ (ksLen * b)` at every level. -/
  q_le_gadget : ∀ ℓ : Fin (L + 1), moduli ℓ ≤ 2 ^ (ksLen * b)
  /-- Coefficientwise `ℓ_∞` bound on each party's integer secret key `s i`. -/
  secretBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on each party's relinearization randomness `r i`. -/
  auxBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption error polynomials. -/
  freshErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on relinearization-key error polynomials. -/
  kskBd : ℕ
  /-- Maximum admissible tracked `t`-scaled error quotient bound before evaluation rejects. -/
  maxErrBd : ℕ
  /-- Per-party uniform box smudging radius applied during combined decryption. -/
  smudgeBd : ℕ

/-- Homomorphic operations supported by `mkBGVScheme` and `mkBGVUncheckedScheme`. -/
inductive MKBGVOp : Type
  /-- Homomorphic addition of two multi-key BGV ciphertexts at the same level. -/
  | add
  /-- Homomorphic negation of a multi-key BGV ciphertext at the same level. -/
  | neg
  /-- Relinearized multi-key BGV multiplication (`bgvMul`) at the same level. -/
  | mul
  /-- Residue-preserving multi-key BGV modulus switching (`mkBGVModSwitch`, `ℓ + 1 → ℓ`). -/
  | modSwitch
  deriving DecidableEq

/-- Public modulus level and tracked `t`-scaled error-quotient bound for a leveled BGV value. -/
structure MKBGVMeta (L : ℕ) where
  /-- Current modulus level `ℓ ∈ Fin (L + 1)`. -/
  level : Fin (L + 1)
  /-- Coefficientwise `ℓ_∞` upper bound on the `t`-scaled integer error quotient `e_v`. -/
  errBd : ℕ
  deriving DecidableEq

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and combined `t`-scaled BGV
smudging no-wrap `2 * ((t - 1) + t * (errBd + n * P.smudgeBd)) < P.moduli level`. -/
@[expose] def mkBGVAdmissibleMeta {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (info : MKBGVMeta L) : Bool :=
  decide (P.freshErrBd ≤ info.errBd ∧ info.errBd ≤ P.maxErrBd ∧
    2 * ((t - 1) + t * (info.errBd + n * P.smudgeBd)) < P.moduli info.level)

/-- Plaintext message tagged with an admissible level and tracked `t`-scaled error budget. -/
structure MKBGVMsg {n d t L : ℕ} (P : MKBGVFloodParams n d t L) where
  /-- Public modulus level and tracked `t`-scaled `ℓ_∞` error budget. -/
  info : MKBGVMeta L
  /-- Underlying BGV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and combined `t`-scaled smudging no-wrap admissibility guard. -/
  admissible : mkBGVAdmissibleMeta P info = true

instance {n d t L : ℕ} {P : MKBGVFloodParams n d t L} : DecidableEq (MKBGVMsg P) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.msg = b.msg)
    ⟨fun ⟨hi, hm⟩ => by
        cases a
        cases b
        cases hi
        cases hm
        rfl,
     fun h => ⟨congrArg MKBGVMsg.info h, congrArg MKBGVMsg.msg h⟩⟩

/-- Leveled `n`-party multi-key BGV ciphertext tagged with its public level and error budget. -/
structure MKBGVLeveledCt (n d L : ℕ) (moduli : Fin (L + 1) → ℕ) where
  /-- Public modulus level and tracked `t`-scaled `ℓ_∞` error budget. -/
  info : MKBGVMeta L
  /-- Multi-key ciphertext over `Negacyclic (ZMod (moduli info.level)) d`. -/
  ct : MKCiphertext n d (moduli info.level)

/-- Budget transition before admissibility gating: carry `1` on `add`/`neg`, `bgvMul` quotient
bound on `mul`, and residue-preserving modulus-switching quotient bound on `modSwitch`. -/
@[expose] def mkBGVRawStepBudget {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (op : MKBGVOp) (inputs : List (MKBGVMeta L)) : Option (MKBGVMeta L) :=
  match op, inputs with
  | .add, [u₁, u₂] =>
      if u₁.level = u₂.level then some ⟨u₁.level, u₁.errBd + u₂.errBd + 1⟩ else none
  | .neg, [u] => some ⟨u.level, u.errBd + 1⟩
  | .mul, [u₁, u₂] =>
      if u₁.level = u₂.level then
        let vBd := d * ((t - 1) + t * u₁.errBd) * ((t - 1) + t * u₂.errBd)
        let rBd := mkRelinNoiseBound n d P.b P.ksLen P.secretBd P.auxBd P.kskBd P.kskBd P.kskBd
        some ⟨u₁.level, max P.freshErrBd ((vBd + 2 * (t - 1)) / t + rBd)⟩
      else none
  | .modSwitch, [u] =>
      if h : 0 < u.level.val then
        let ℓ' : Fin (L + 1) := ⟨u.level.val - 1, by omega⟩
        let q := P.moduli u.level
        let q' := P.moduli ℓ'
        let vBd := (2 * q' * ((t - 1) + t * u.errBd) +
          q * t * (1 + n * d * P.secretBd) + (2 * q - 1)) / (2 * q)
        some ⟨ℓ', max P.freshErrBd ((vBd + 2 * (t - 1)) / t)⟩
      else none
  | _, _ => none

/-- Admissibility-gated metadata transition for `MKBGVOp`. -/
@[expose] def mkBGVStepBudget {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (op : MKBGVOp) (inputs : List (MKBGVMeta L)) : Option (MKBGVMeta L) :=
  (mkBGVRawStepBudget P op inputs).filter (mkBGVAdmissibleMeta P)

/-- Semantic characterization of `mkBGVStepBudget P op us = some u`. -/
@[simp] theorem mkBGVStepBudget_some_iff {n d t L : ℕ} {P : MKBGVFloodParams n d t L}
    {op : MKBGVOp} {us : List (MKBGVMeta L)} {u : MKBGVMeta L} :
    mkBGVStepBudget P op us = some u ↔
      mkBGVRawStepBudget P op us = some u ∧ mkBGVAdmissibleMeta P u = true :=
  Option.filter_eq_some_iff

/-- Plaintext semantics of `MKBGVOp` on `Option`-wrapped admissible leveled BGV messages. -/
@[expose] def mkBGVEvalPlain {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (op : MKBGVOp) (inputs : List (Option (MKBGVMsg P))) : Option (MKBGVMsg P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : mkBGVStepBudget P .add [x₁.info, x₂.info] with
      | some u => some ⟨u, x₁.msg + x₂.msg, (mkBGVStepBudget_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : mkBGVStepBudget P .neg [x.info] with
      | some u => some ⟨u, -x.msg, (mkBGVStepBudget_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : mkBGVStepBudget P .mul [x₁.info, x₂.info] with
      | some u => some ⟨u, x₁.msg * x₂.msg, (mkBGVStepBudget_some_iff.mp h).2⟩
      | none => none
  | .modSwitch, [some x] =>
      match h : mkBGVStepBudget P .modSwitch [x.info] with
      | some u => some ⟨u, x.msg, (mkBGVStepBudget_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic leveled ciphertext evaluation under `pk`, applying `mkBGVStepBudget` and
materializing computable `add`, `neg`, and `modSwitch` outputs via `materializeMKCiphertext`. -/
@[expose] def mkBGVEvalOpCt {n d t L : ℕ} {C : Finset (Fin n)} (P : MKBGVFloodParams n d t L)
    (pk : MKLeveledPublicKey n d L P.ksLen P.moduli C)
    (op : MKBGVOp) (inputs : List (Option (MKBGVLeveledCt n d L P.moduli))) :
    Option (MKBGVLeveledCt n d L P.moduli) :=
  match op, inputs with
  | .add, [some l₁, some l₂] =>
      if h : l₁.info.level = l₂.info.level then
        match mkBGVStepBudget P .add [l₁.info, l₂.info] with
        | some u =>
            some ⟨⟨l₁.info.level, u.errBd⟩,
              materializeMKCiphertext (l₁.ct.add (cast (by rw [h]) l₂.ct))⟩
        | none => none
      else none
  | .neg, [some l₁] =>
      match mkBGVStepBudget P .neg [l₁.info] with
      | some u =>
          some ⟨⟨l₁.info.level, u.errBd⟩,
            materializeMKCiphertext (MKCiphertext.mulConst (-1) l₁.ct)⟩
      | none => none
  | .mul, [some l₁, some l₂] =>
      if h : l₁.info.level = l₂.info.level then
        match mkBGVStepBudget P .mul [l₁.info, l₂.info] with
        | some u =>
            some ⟨⟨l₁.info.level, u.errBd⟩,
              bgvMul P.b (pk.crsA' l₁.info.level) (pk.rks l₁.info.level)
                l₁.ct (cast (by rw [h]) l₂.ct)⟩
        | none => none
      else none
  | .modSwitch, [some l₁] =>
      if h : 0 < l₁.info.level.val then
        let ℓ' : Fin (L + 1) := ⟨l₁.info.level.val - 1, by omega⟩
        match mkBGVStepBudget P .modSwitch [l₁.info] with
        | some u =>
            some ⟨⟨ℓ', u.errBd⟩, materializeMKCiphertext
              (mkBGVModSwitch t (P.moduli l₁.info.level) (P.moduli ℓ') l₁.ct)⟩
        | none => none
      else none
  | _, _ => none

/-! ### 2. Scheme Definition, Ideal Simulator, and Invariants -/

/-- Budget-gated leveled `n`-party noise-flooded Multi-Key BGV `ApproxHEScheme` over
`Option (MKBGVMsg P)`. `PK` exposes the corrupt coalition `C`'s secret keys and auxiliary
randomness alongside per-level CRS vectors and `MKRelinKey`s; `Out` pairs the combined noisy phase
`mkCombine` at `η = t` with `C`'s semi-honest smudging coins. -/
@[expose] noncomputable def mkBGVScheme {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (MKBGVMsg P)) (Option (MKBGVLeveledCt n d L P.moduli))
      (MKLeveledPublicKey n d L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ d)
      MKBGVOp
      (Option (Σ ℓ : Fin (L + 1), Negacyclic (ZMod (P.moduli ℓ)) d × ((i : C) → Negacyclic ℤ d)))
  where
  keyGen :=
    let errMat := PMF.iid (PMF.iid errorIntLaw P.ksLen) n
    (PMF.piFin fun _ : Fin n => secretLaw).bind fun s =>
      (PMF.piFin fun _ : Fin n => auxLaw).bind fun r =>
        (PMF.piFin fun ℓ : Fin (L + 1) =>
          letI : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
          PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod (P.moduli ℓ)) d)).bind fun crsA =>
          (PMF.piFin fun ℓ : Fin (L + 1) =>
            letI : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
            PMF.uniformOfFintype (Fin P.ksLen → Negacyclic (ZMod (P.moduli ℓ)) d)).bind fun crsA' =>
            (PMF.piFin fun ℓ : Fin (L + 1) =>
              mkRelinKeysLaw t P.b (crsA ℓ) (crsA' ℓ) s r errMat errMat errMat).map fun rks =>
              ⟨⟨fun i : C => s i.val, fun i : C => r i.val, crsA, crsA', rks⟩, s⟩
  enc _ s msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        let _ : NeZero (P.moduli x.info.level) := ⟨(P.moduli_pos x.info.level).ne'⟩
        (PMF.uniformOfFintype (Fin n → Negacyclic (ZMod (P.moduli x.info.level)) d)).bind
          fun a =>
            errorIntLaw.map fun e =>
              some ⟨x.info, ⟨a, ∑ i : Fin n, a i * castPoly (s i) +
                castPoly (BFV.plainLift x.msg + (t : ℤ) • e)⟩⟩
  evalPlain := mkBGVEvalPlain P
  evalCt := mkBGVEvalOpCt P
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lct =>
        (mkMultiCombineReal t P.smudgeBd (fun _ : Fin 1 => lct.ct)
          (fun i => castPoly (s i)) C).map fun view => some ⟨lct.info.level, view 0⟩

/-- Plaintext-only ideal decryption simulator for `mkBGVScheme`, reusing `mkMultiCombineSim` at
`Q = 1, η = t`. -/
@[expose] noncomputable def mkBGVIdealDec {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (C : Finset (Fin n)) (_pk : MKLeveledPublicKey n d L P.ksLen P.moduli C)
    (msg : Option (MKBGVMsg P)) :
    PMF (Option (Σ ℓ : Fin (L + 1),
      Negacyclic (ZMod (P.moduli ℓ)) d × ((i : C) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (mkMultiCombineSim (n := n) (Q := 1) t P.smudgeBd
        (fun _ => castPoly (BFV.plainLift x.msg)) C).map
        fun view => some ⟨x.info.level, view 0⟩

/-- Well-formedness and `ℓ_∞` error-bound invariant for secret vector `s` and public key `pk`. -/
@[expose] def ValidMKBGVKeys {n d t L : ℕ} {C : Finset (Fin n)} (P : MKBGVFloodParams n d t L)
    (pk : MKLeveledPublicKey n d L P.ksLen P.moduli C) (s : Fin n → Negacyclic ℤ d) : Prop :=
  (∀ i p, |(s i).coeffs p| ≤ (P.secretBd : ℤ)) ∧
  ∃ r : Fin n → Negacyclic ℤ d,
    (∀ i p, |(r i).coeffs p| ≤ (P.auxBd : ℤ)) ∧
    ∀ ℓ : Fin (L + 1), ∀ i, ∃ eb ed ef : Fin P.ksLen → Negacyclic ℤ d,
      IsMKRelinKey t P.b (pk.crsA ℓ) (pk.crsA' ℓ) (castPoly (s i)) (castPoly (r i))
        (pk.rks ℓ i) eb ed ef ∧
      (∀ k p, |(eb k).coeffs p| ≤ (P.kskBd : ℤ)) ∧
      (∀ k p, |(ed k).coeffs p| ≤ (P.kskBd : ℤ)) ∧
      (∀ k p, |(ef k).coeffs p| ≤ (P.kskBd : ℤ))

/-- Phase-error tracking invariant pairing an optional admissible BGV message with an optional
leveled multi-key ciphertext under secret vector `s` (`t`-scaled error quotient `e_v`). -/
@[expose] def ValidMKBGVPair {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (MKBGVMsg P))
    (ct : Option (MKBGVLeveledCt n d L P.moduli)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some lct =>
      lct.info = x.info ∧
      ∃ e_v : Negacyclic ℤ d,
        lct.ct.phase (fun i => castPoly (s i)) =
          castPoly (BFV.plainLift x.msg + (t : ℤ) • e_v) ∧
        ∀ p : Fin d, |e_v.coeffs p| ≤ (x.info.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

/-- Any keypair in the support of `mkBGVScheme.keyGen` satisfies `ValidMKBGVKeys` whenever the
secret, auxiliary, and relinearization-error laws respect `P.secretBd`, `P.auxBd`, and `P.kskBd`.
-/
theorem validMKBGVKeys_of_mem_support {n d t L : ℕ} {C : Finset (Fin n)}
    (P : MKBGVFloodParams n d t L)
    {secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (MKLeveledPublicKey n d L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ d)}
    (hkp : kp ∈ (mkBGVScheme P C secretLaw auxLaw errorIntLaw).keyGen.support) :
    ValidMKBGVKeys P kp.pk kp.sk := by
  dsimp only [mkBGVScheme] at hkp
  supp_cases hkp with ⟨s, hs_mem, r, hr_mem, crsA, _, crsA', _, rks, hrks, rfl⟩
  rw [PMF.mem_support_piFin_iff] at hs_mem hr_mem
  exact ⟨fun i => hs (s i) (hs_mem i), r, fun i => hr (r i) (hr_mem i), fun ℓ i =>
    exists_isMKRelinKey_of_mem_support_piFin t hksk hrks ℓ i⟩

private theorem mkBGVPhase_bound {d t b : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d) (he : ∀ p : Fin d, |e.coeffs p| ≤ (b : ℤ)) :
    (∀ p : Fin d, |(BFV.plainLift m + (t : ℤ) • e).coeffs p| ≤ ((t - 1) + t * b : ℕ)) ∧
    (∀ p : Fin d, |((BFV.plainLift m + (t : ℤ) • e).coeffs p : ℝ)| ≤
      (((t - 1) + t * b : ℕ) : ℝ)) := by
  have hZ (p : Fin d) : |(BFV.plainLift m + (t : ℤ) • e).coeffs p| ≤ ((t - 1) + t * b : ℕ) := by
    rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have htri := abs_add_le ((BFV.plainLift m).coeffs p) ((t : ℤ) * e.coeffs p)
    rw [abs_mul, Int.abs_natCast] at htri
    have hm := BFV.abs_plainLift_le m p
    have hmul := mul_le_mul_of_nonneg_left (he p) (Int.natCast_nonneg t)
    exact_mod_cast (by linarith :
      |(BFV.plainLift m).coeffs p + (t : ℤ) * e.coeffs p| ≤ ((t - 1 : ℕ) : ℤ) + (t : ℤ) * b)
  exact ⟨hZ, fun p => by exact_mod_cast hZ p⟩

private theorem exists_bgv_quot_nat {d t B_v : ℕ} (ht : 0 < t)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (hmod : castPoly (q := t) v = m)
    (hv : ∀ p : Fin d, |(v.coeffs p : ℝ)| ≤ (B_v : ℝ)) :
    ∃ e : Negacyclic ℤ d,
      v = BFV.plainLift m + (t : ℤ) • e ∧
      ∀ p : Fin d, |e.coeffs p| ≤ ((B_v + 2 * (t - 1)) / t : ℕ) := by
  have hB : B_v + (t - 1) ≤ t * ((B_v + 2 * (t - 1)) / t) := by
    rw [show B_v + 2 * (t - 1) = B_v + (t - 1) + t - 1 by omega, ← Nat.ceilDiv_eq_add_pred_div]
    exact Nat.mul_comm t _ ▸ Nat.le_ceilDiv_mul ht
  exact exists_bgv_quot_real (B_v := (B_v : ℝ)) v m hmod hv (by exact_mod_cast hB)

private theorem mkBGVAdd_phase_ok {n d t q b₁ b₂ : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (c₁ c₂ : MKCiphertext n d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (e₁ e₂ : Negacyclic ℤ d)
    (hp₁ : c₁.phase s = castPoly (BFV.plainLift m₁ + (t : ℤ) • e₁))
    (hp₂ : c₂.phase s = castPoly (BFV.plainLift m₂ + (t : ℤ) • e₂))
    (he₁ : ∀ p, |e₁.coeffs p| ≤ (b₁ : ℤ)) (he₂ : ∀ p, |e₂.coeffs p| ≤ (b₂ : ℤ)) :
    ∃ e : Negacyclic ℤ d,
      (materializeMKCiphertext (c₁.add c₂)).phase s =
        castPoly (BFV.plainLift (m₁ + m₂) + (t : ℤ) • e) ∧
      ∀ p, |e.coeffs p| ≤ (b₁ + b₂ + 1 : ℕ) := by
  refine ⟨BFV.addWrap m₁ m₂ + e₁ + e₂, ?_, fun p => ?_⟩
  · rw [materializeMKCiphertext_eq, MKCiphertext.phase_add, hp₁, hp₂, ← map_add, smul_add, smul_add]
    exact congrArg castPoly (by linear_combination BFV.plainLift_add_eq m₁ m₂)
  · simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_one]
    linarith [abs_add_le ((BFV.addWrap m₁ m₂).coeffs p + e₁.coeffs p) (e₂.coeffs p),
      abs_add_le ((BFV.addWrap m₁ m₂).coeffs p) (e₁.coeffs p),
      BFV.abs_addWrap_le_one m₁ m₂ p, he₁ p, he₂ p]

private theorem mkBGVNeg_phase_ok {n d t q b₁ : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (c₁ : MKCiphertext n d q)
    (m₁ : Negacyclic (ZMod t) d) (e₁ : Negacyclic ℤ d)
    (hp₁ : c₁.phase s = castPoly (BFV.plainLift m₁ + (t : ℤ) • e₁))
    (he₁ : ∀ p, |e₁.coeffs p| ≤ (b₁ : ℤ)) :
    ∃ e : Negacyclic ℤ d,
      (materializeMKCiphertext (MKCiphertext.mulConst (-1) c₁)).phase s =
        castPoly (BFV.plainLift (-m₁) + (t : ℤ) • e) ∧
      ∀ p, |e.coeffs p| ≤ (b₁ + 1 : ℕ) := by
  have hw : BFV.plainLift (-m₁) = (t : ℤ) • BFV.addWrap m₁ (-m₁) - BFV.plainLift m₁ :=
    eq_sub_of_add_eq' (by simpa [BFV.plainLift_zero] using BFV.plainLift_add_eq m₁ (-m₁))
  refine ⟨-(BFV.addWrap m₁ (-m₁)) - e₁, ?_, fun p => ?_⟩
  · rw [materializeMKCiphertext_eq, MKCiphertext.phase_mulConst, hp₁, neg_one_mul, ← map_neg,
      hw, smul_sub, smul_neg]
    exact congrArg castPoly (by abel)
  · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_neg, Pi.sub_apply, Pi.neg_apply,
      Nat.cast_add, Nat.cast_one]
    linarith [abs_neg ((BFV.addWrap m₁ (-m₁)).coeffs p) ▸
      abs_sub (-(BFV.addWrap m₁ (-m₁)).coeffs p) (e₁.coeffs p),
      BFV.abs_addWrap_le_one m₁ (-m₁) p, he₁ p]

private theorem mkBGVMul_phase_ok {n d t L : ℕ} {C : Finset (Fin n)} [NeZero t]
    (P : MKBGVFloodParams n d t L) {pk : MKLeveledPublicKey n d L P.ksLen P.moduli C}
    {s : Fin n → Negacyclic ℤ d} (hpk : ValidMKBGVKeys P pk s)
    (ℓ : Fin (L + 1)) (c₁ c₂ : MKCiphertext n d (P.moduli ℓ))
    (m₁ m₂ : Negacyclic (ZMod t) d) (e₁ e₂ : Negacyclic ℤ d) {b₁ b₂ : ℕ}
    (hp₁ : c₁.phase (fun i => castPoly (s i)) = castPoly (BFV.plainLift m₁ + (t : ℤ) • e₁))
    (hp₂ : c₂.phase (fun i => castPoly (s i)) = castPoly (BFV.plainLift m₂ + (t : ℤ) • e₂))
    (he₁ : ∀ p, |e₁.coeffs p| ≤ (b₁ : ℤ)) (he₂ : ∀ p, |e₂.coeffs p| ≤ (b₂ : ℤ)) :
    let vBd := d * ((t - 1) + t * b₁) * ((t - 1) + t * b₂)
    let rBd := mkRelinNoiseBound n d P.b P.ksLen P.secretBd P.auxBd P.kskBd P.kskBd P.kskBd
    ∃ e : Negacyclic ℤ d,
      (bgvMul P.b (pk.crsA' ℓ) (pk.rks ℓ) c₁ c₂).phase
        (fun i => castPoly (s i)) = castPoly (BFV.plainLift (m₁ * m₂) + (t : ℤ) • e) ∧
      ∀ p, |e.coeffs p| ≤ (max P.freshErrBd ((vBd + 2 * (t - 1)) / t + rBd) : ℕ) := by
  intro vBd rBd
  let : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
  obtain ⟨hs_bd, r, hr_bd, hrks⟩ := hpk
  choose eb ed ef hrel heb hed hef using hrks ℓ
  obtain ⟨e_ks, hks_ph, hks_bd⟩ := mkRelin_phase_and_noise_le (P.q_le_gadget ℓ) (pk.crsA ℓ)
    (pk.crsA' ℓ) s r (pk.rks ℓ) eb ed ef hrel hs_bd hr_bd heb hed hef (tensorMul c₁ c₂)
  obtain ⟨e_p, he_p, he_pbd⟩ := exists_bgv_quot_nat (B_v := vBd) P.ht
    ((BFV.plainLift m₁ + (t : ℤ) • e₁) * (BFV.plainLift m₂ + (t : ℤ) • e₂)) (m₁ * m₂)
    (by simp only [map_mul, map_add, castPoly_smul_self, add_zero, BFV.castPoly_plainLift])
    (fun p => by
      simpa only [vBd, Nat.cast_mul] using BGV.abs_negacyclicMul_le_real
        (mkBGVPhase_bound m₁ e₁ he₁).2 (mkBGVPhase_bound m₂ e₂ he₂).2 p)
  exact ⟨e_p + e_ks, by rw [bgvMul, hks_ph, phase_tensorMul,
    hp₁, hp₂, ← map_mul, ← map_add, he_p, add_assoc, smul_add],
    fun p => ((abs_add_le _ _).trans (add_le_add (he_pbd p) (hks_bd p))).trans
      (by exact_mod_cast le_max_right P.freshErrBd ((vBd + 2 * (t - 1)) / t + rBd))⟩

private theorem mkBGVModSwitch_phase_ok {n d t L : ℕ} [NeZero t]
    (P : MKBGVFloodParams n d t L) {s : Fin n → Negacyclic ℤ d}
    (hs_bd : ∀ i p, |(s i).coeffs p| ≤ (P.secretBd : ℤ))
    (ℓ : Fin (L + 1)) (hℓ : 0 < ℓ.val) (c₁ : MKCiphertext n d (P.moduli ℓ))
    (m₁ : Negacyclic (ZMod t) d) (e₁ : Negacyclic ℤ d) {b₁ : ℕ}
    (hp₁ : c₁.phase (fun i => castPoly (s i)) = castPoly (BFV.plainLift m₁ + (t : ℤ) • e₁))
    (he₁ : ∀ p, |e₁.coeffs p| ≤ (b₁ : ℤ)) :
    let ℓ' : Fin (L + 1) := ⟨ℓ.val - 1, by omega⟩
    let q := P.moduli ℓ
    let q' := P.moduli ℓ'
    let vBd := (2 * q' * ((t - 1) + t * b₁) + q * t * (1 + n * d * P.secretBd) + (2 * q - 1)) /
      (2 * q)
    ∃ e : Negacyclic ℤ d,
      (materializeMKCiphertext (mkBGVModSwitch t q q' c₁)).phase
        (fun i => castPoly (s i)) = castPoly (BFV.plainLift m₁ + (t : ℤ) • e) ∧
      ∀ p, |e.coeffs p| ≤ (max P.freshErrBd ((vBd + 2 * (t - 1)) / t) : ℕ) := by
  intro ℓ' q q' vBd
  have h2q : 0 < 2 * q := Nat.mul_pos (by decide) (P.moduli_pos ℓ)
  obtain ⟨v', hsw_ph, hsw_cast, hsw_int⟩ := mkBGVModSwitch_phase_and_noise_int P.ht (P.moduli_pos ℓ)
    ((Fin.ext (Nat.sub_add_cancel hℓ) : (⟨ℓ.val - 1, by omega⟩ : Fin L).succ = ℓ) ▸
      P.moduli_mod ⟨ℓ.val - 1, by omega⟩) s hs_bd c₁ (BFV.plainLift m₁ + (t : ℤ) • e₁) hp₁
  have hceil : 2 * q' * ((t - 1) + t * b₁) + q * t * (1 + n * d * P.secretBd) ≤ 2 * q * vBd := by
    simpa [vBd, Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc h2q, Nat.mul_comm] using
      Nat.le_ceilDiv_mul h2q
  obtain ⟨e_v, he_v, he_vbd⟩ := exists_bgv_quot_nat (B_v := vBd) P.ht v' m₁
    (by simp only [hsw_cast, map_add, castPoly_smul_self, add_zero, BFV.castPoly_plainLift])
    fun p => by exact_mod_cast le_of_mul_le_mul_left ((hsw_int p).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left ((mkBGVPhase_bound m₁ e₁ he₁).1 p) (Int.natCast_nonneg _)) _).trans
        (by exact_mod_cast hceil : _ ≤ (2 * (q : ℤ)) * vBd))) (Int.natCast_pos.mpr h2q)
  exact ⟨e_v, (congrArg _ (materializeMKCiphertext_eq _)).trans (he_v ▸ hsw_ph),
    fun p => (he_vbd p).trans (by exact_mod_cast le_max_right P.freshErrBd _)⟩

/-! ### 3. Preservation, Exact Decryption, Simulation, and Attack Separation -/

/-- Preservation of `ValidMKBGVPair` across all operations in `MKBGVOp`. -/
theorem validMKBGVPair_eval {n d t L : ℕ} {C : Finset (Fin n)} (P : MKBGVFloodParams n d t L)
    {pk : MKLeveledPublicKey n d L P.ksLen P.moduli C} {s : Fin n → Negacyclic ℤ d}
    (hpk : ValidMKBGVKeys P pk s) (op : MKBGVOp)
    (ms : List (Option (MKBGVMsg P)))
    (cts : List (Option (MKBGVLeveledCt n d L P.moduli)))
    (h : List.Forall₂ (ValidMKBGVPair P s) ms cts) :
    ValidMKBGVPair P s (mkBGVEvalPlain P op ms) (mkBGVEvalOpCt P pk op cts) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  have hraw {op us u} (hs : mkBGVStepBudget P op us = some u) := (mkBGVStepBudget_some_iff.mp hs).1
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    rcases a with _ | x <;> rcases b with _ | ⟨_, c₁⟩ <;>
      try first | exact h1.elim | (cases op <;> trivial)
    rcases h1 with ⟨rfl, e₁, hp₁, he₁⟩
    cases op <;> dsimp only [mkBGVEvalPlain, mkBGVEvalOpCt] <;> try trivial
    · split <;> simp_all only [ValidMKBGVPair]
      next u hs =>
        cases Option.some.inj (hraw hs)
        simpa only [hs, ValidMKBGVPair, true_and] using
          mkBGVNeg_phase_ok (fun i => castPoly (s i)) c₁ x.msg e₁ hp₁ he₁
    · by_cases hℓ : 0 < x.info.level.val <;> simp only [hℓ, ↓reduceDIte]
      · split <;> simp_all only [ValidMKBGVPair]
        next u hs =>
          cases Option.some.inj (by simpa [mkBGVRawStepBudget, hℓ] using hraw hs)
          simpa only [hs, ValidMKBGVPair, true_and] using
            mkBGVModSwitch_phase_ok P hpk.1 x.info.level hℓ c₁ x.msg e₁ hp₁ he₁
      · split <;> first | trivial | (next _ hs => simp [mkBGVRawStepBudget, hℓ] at hs)
  · rename_i a₁ b₁ a₂ b₂
    rcases a₁ with _ | ⟨⟨ℓ₁, eb₁⟩, m₁, _⟩ <;> rcases a₂ with _ | ⟨⟨ℓ₂, eb₂⟩, m₂, _⟩ <;>
      rcases b₁ with _ | ⟨_, c₁⟩ <;> rcases b₂ with _ | ⟨_, c₂⟩ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rcases And.intro h1 h2 with ⟨⟨rfl, e₁, hp₁, he₁⟩, ⟨rfl, e₂, hp₂, he₂⟩⟩
    by_cases hlev : ℓ₁ = ℓ₂
    · subst hlev
      cases op <;> simp only [mkBGVEvalPlain, mkBGVEvalOpCt, ↓reduceDIte, cast_eq] <;> try trivial
      · split <;> simp_all only [ValidMKBGVPair]
        next u hs =>
          cases Option.some.inj (by simpa only [mkBGVRawStepBudget, ↓reduceIte] using hraw hs)
          simpa only [hs, ValidMKBGVPair, true_and] using
            mkBGVAdd_phase_ok (fun i => castPoly (s i)) c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ he₁ he₂
      · split <;> simp_all only [ValidMKBGVPair]
        next u hs =>
          cases Option.some.inj (by simpa only [mkBGVRawStepBudget, ↓reduceIte] using hraw hs)
          simpa only [hs, ValidMKBGVPair, true_and] using
            mkBGVMul_phase_ok P hpk ℓ₁ c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ he₁ he₂
    · cases op <;> simp only [mkBGVEvalPlain, mkBGVEvalOpCt, hlev, ↓reduceDIte, ValidMKBGVPair] <;>
        split <;> first | trivial | (split at * <;>
          first | contradiction | exact absurd (hraw ‹_›) (by simp [mkBGVRawStepBudget, hlev]))
  · cases op <;> simp only [mkBGVEvalPlain, mkBGVEvalOpCt, ValidMKBGVPair]

/-- Combined exact BGV decryption and proper-coalition statistical-simulation theorem for
`mkBGVScheme.dec`: every supported output `⟨lct.info.level, comb, coins⟩` decrypts via
`BGV.decrypt t 0 ⟨0, comb⟩` to the exact plaintext `x.msg`, for any proper coalition
`C ≠ Finset.univ` real and ideal decryption distributions are `CloseTo` within
`(d * x.info.errBd) / (2 * P.smudgeBd + 1)` (independent of `n`), and `t`-scaling preserves the
uniform distribution on `ZMod (P.moduli lct.info.level)`. -/
theorem mkBGVScheme_dec_exact_and_closeTo_ideal {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : MKLeveledPublicKey n d L P.ksLen P.moduli C) (s : Fin n → Negacyclic ℤ d)
    (x : MKBGVMsg P) (lct : MKBGVLeveledCt n d L P.moduli) (hlv : lct.info.level = x.info.level)
    (e_v : Negacyclic ℤ d)
    (hph : lct.ct.phase (fun i => castPoly (s i)) =
      castPoly (BFV.plainLift x.msg + (t : ℤ) • e_v))
    (he : ∀ p : Fin d, |e_v.coeffs p| ≤ (x.info.errBd : ℤ)) :
    (∀ y ∈ ((mkBGVScheme P C secretLaw auxLaw errorIntLaw).dec s (some lct)).support,
      ∃ comb coins, y = some ⟨lct.info.level, comb, coins⟩ ∧
        BGV.decrypt t 0 ⟨0, comb⟩ = x.msg) ∧
    (C ≠ Finset.univ →
      CloseTo ((mkBGVScheme P C secretLaw auxLaw errorIntLaw).dec s (some lct))
        (mkBGVIdealDec P C pk (some x))
        ((((d * x.info.errBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) ∧
    (let _ : NeZero (P.moduli lct.info.level) := ⟨(P.moduli_pos lct.info.level).ne'⟩
     (Probability.PMF.uniformOfFintype (ZMod (P.moduli lct.info.level))).map
       ((t : ZMod (P.moduli lct.info.level)) * ·) =
       Probability.PMF.uniformOfFintype (ZMod (P.moduli lct.info.level))) := by
  have : NeZero t := ⟨P.ht.ne'⟩
  refine ⟨fun y hy => ?_, fun hC => ?_, ?_⟩
  · let f : Negacyclic (ZMod (P.moduli lct.info.level)) d × ((i : C) → Negacyclic ℤ d) →
        Option (Σ ℓ : Fin (L + 1),
          Negacyclic (ZMod (P.moduli ℓ)) d × ((i : C) → Negacyclic ℤ d)) :=
      fun p => some ⟨lct.info.level, p⟩
    obtain ⟨e_sm, hsm_i, rfl⟩ := mem_support_mkMultiCombineReal_map lct.ct
      (fun i => castPoly (s i)) C f hy
    have hbd (p : Fin d) : |(BFV.plainLift x.msg + (t : ℤ) • e_v).coeffs p| ≤
        ((t - 1) + t * x.info.errBd : ℕ) := (mkBGVPhase_bound x.msg e_v he).1 p
    have hq_ok : 2 * (((t - 1) + t * x.info.errBd) + t * n * P.smudgeBd) <
        P.moduli lct.info.level := by
      have hadm := (of_decide_eq_true x.admissible).2.2
      rw [hlv]
      linarith
    exact ⟨_, _, rfl, bgvDecrypt_correct (fun i => castPoly (s i)) lct.ct
      (BFV.plainLift x.msg + (t : ℤ) • e_v) x.msg e_sm hph
      (by rw [map_add, castPoly_smul_self, add_zero, BFV.castPoly_plainLift]) hbd hsm_i hq_ok⟩
  · cases lct with
    | mk info ct =>
      cases info with
      | mk ℓ eb =>
        dsimp only at hlv hph
        subst hlv
        let f : Negacyclic (ZMod (P.moduli x.info.level)) d × ((i : C) → Negacyclic ℤ d) →
            Option (Σ ℓ' : Fin (L + 1),
              Negacyclic (ZMod (P.moduli ℓ')) d × ((i : C) → Negacyclic ℤ d)) :=
          fun p => some ⟨x.info.level, p⟩
        exact closeTo_mkMultiCombineReal_map_of_ne_univ (η := t) (B_sm := P.smudgeBd)
          (B_e := x.info.errBd) ct (fun i => castPoly (s i)) (castPoly (BFV.plainLift x.msg)) e_v
          (by simpa only [map_add] using hph) he C hC f
  · let _ : NeZero (P.moduli lct.info.level) := ⟨(P.moduli_pos lct.info.level).ne'⟩
    exact uniformOfFintype_map_mul_coprime (P.moduli_coprime lct.info.level)

/-- Concrete multi-party `IND-CPA^D` statistical-simulation bound for budget-gated leveled
Multi-Key BGV: for any proper corrupt coalition `C ≠ Finset.univ` and any `q_D`-decryption-query
adversary `A`, `indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * ((d * P.maxErrBd) / (2 * P.smudgeBd + 1))` (independent of `n`), and `t`-scaling
preserves the uniform distribution on every level ring `ZMod (P.moduli ℓ)`.
This is a statistical-simulation step, not an end-to-end computational `IND-CPA^D` theorem;
see `## Scope`. -/
theorem indCPADAdvantage_mkBGVScheme_le {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (MKBGVMsg P)) (Option (MKBGVLeveledCt n d L P.moduli))
      (MKLeveledPublicKey n d L P.ksLen P.moduli C) MKBGVOp
      (Option (Σ ℓ : Fin (L + 1),
        Negacyclic (ZMod (P.moduli ℓ)) d × ((i : C) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkBGVScheme P C secretLaw auxLaw errorIntLaw) A ≤
      indCPADSimAdvantage (mkBGVScheme P C secretLaw auxLaw errorIntLaw)
        (mkBGVIdealDec P C) A +
      2 * (q_D : ℝ≥0) * (((d : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)) ∧
    ∀ ℓ : Fin (L + 1),
      let _ : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
      (Probability.PMF.uniformOfFintype (ZMod (P.moduli ℓ))).map
        ((t : ZMod (P.moduli ℓ)) * ·) =
        Probability.PMF.uniformOfFintype (ZMod (P.moduli ℓ)) := by
  refine ⟨indCPADAdvantage_optionGated_le
    (mkBGVScheme P C secretLaw auxLaw errorIntLaw) (mkBGVIdealDec P C)
    (ValidMKBGVKeys P) (ValidMKBGVPair P) (fun x => x.info.errBd) d P.maxErrBd P.smudgeBd
    (fun _ hkp => validMKBGVKeys_of_mem_support P hs hr hksk hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ hct => by
      let : NeZero (P.moduli x.info.level) := ⟨(P.moduli_pos x.info.level).ne'⟩
      dsimp only [mkBGVScheme] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      exact ⟨rfl, e, by simp [MKCiphertext.phase],
        fun p => (hfresh e he p).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h => validMKBGVPair_eval P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk s x lct hvp => by
      obtain ⟨hinfo, e_v, hph, he⟩ := hvp
      exact (mkBGVScheme_dec_exact_and_closeTo_ideal P C secretLaw auxLaw errorIntLaw
        pk s x lct (congrArg MKBGVMeta.level hinfo) e_v hph he).2.1 hC)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq, fun ℓ => ?_⟩
  let _ : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
  exact uniformOfFintype_map_mul_coprime (P.moduli_coprime ℓ)

/-! ### 4. Sharpness: Exact `Adv = 1` Unchecked Multi-Key BGV Attack -/

/-- Unchecked leveled `n`-party Multi-Key BGV `ApproxHEScheme`: shares `keyGen` with `mkBGVScheme`,
uses uniform-mask BGV encryption, raw `add`/`neg`/`mul`/`modSwitch` evaluation omitting only the
admissibility gate, and `mkMultiCombineReal` decryption at `Q = 1, η = t`. -/
@[expose] noncomputable def mkBGVUncheckedScheme {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (Fin (L + 1) × Negacyclic (ZMod t) d))
      (Option (Σ ℓ : Fin (L + 1), MKCiphertext n d (P.moduli ℓ)))
      (MKLeveledPublicKey n d L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ d)
      MKBGVOp
      (Option (Σ ℓ : Fin (L + 1), Negacyclic (ZMod (P.moduli ℓ)) d × ((i : C) → Negacyclic ℤ d)))
  where
  keyGen := (mkBGVScheme P C secretLaw auxLaw errorIntLaw).keyGen
  enc _ s msg :=
    match msg with
    | none => PMF.pure none
    | some (ℓ, m) =>
        let _ : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
        (PMF.uniformOfFintype (Fin n → Negacyclic (ZMod (P.moduli ℓ)) d)).bind fun a =>
          errorIntLaw.map fun e =>
            some ⟨ℓ, ⟨a, ∑ i : Fin n, a i * castPoly (s i) +
              castPoly (BFV.plainLift m + (t : ℤ) • e)⟩⟩
  evalPlain op xs :=
    match op, xs with
    | .add, [some (ℓ₁, m₁), some (ℓ₂, m₂)] => if ℓ₁ = ℓ₂ then some (ℓ₁, m₁ + m₂) else none
    | .neg, [some (ℓ₁, m₁)] => some (ℓ₁, -m₁)
    | .mul, [some (ℓ₁, m₁), some (ℓ₂, m₂)] => if ℓ₁ = ℓ₂ then some (ℓ₁, m₁ * m₂) else none
    | .modSwitch, [some (ℓ₁, m₁)] =>
        if h : 0 < ℓ₁.val then some (⟨ℓ₁.val - 1, by omega⟩, m₁) else none
    | _, _ => none
  evalCt pk op cs :=
    match op, cs with
    | .add, [some ⟨ℓ₁, c₁⟩, some ⟨ℓ₂, c₂⟩] =>
        if h : ℓ₁ = ℓ₂ then
          some ⟨ℓ₁, materializeMKCiphertext (c₁.add (cast (by rw [h]) c₂))⟩
        else none
    | .neg, [some ⟨ℓ₁, c₁⟩] =>
        some ⟨ℓ₁, materializeMKCiphertext (MKCiphertext.mulConst (-1) c₁)⟩
    | .mul, [some ⟨ℓ₁, c₁⟩, some ⟨ℓ₂, c₂⟩] =>
        if h : ℓ₁ = ℓ₂ then
          some ⟨ℓ₁, bgvMul P.b (pk.crsA' ℓ₁) (pk.rks ℓ₁) c₁ (cast (by rw [h]) c₂)⟩
        else none
    | .modSwitch, [some ⟨ℓ₁, c₁⟩] =>
        if h : 0 < ℓ₁.val then
          let ℓ' : Fin (L + 1) := ⟨ℓ₁.val - 1, by omega⟩
          some ⟨ℓ', materializeMKCiphertext (mkBGVModSwitch t (P.moduli ℓ₁) (P.moduli ℓ') c₁)⟩
        else none
    | _, _ => none
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some ⟨ℓ, c⟩ =>
        (mkMultiCombineReal t P.smudgeBd (fun _ : Fin 1 => c)
          (fun i => castPoly (s i)) C).map fun view => some ⟨ℓ, view 0⟩

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `t = 2`: queries `Enc(0, 1)` at
top level `Fin.last L`, performs `k` sequential self-additions (`msg0 = msg1 = 0` for every
`j ≥ 1`), queries `Dec(k)`, and tests `q / 4 < |(comb.coeffs 0).valMinAbs|`. -/
@[expose] def mkBGVAddWrapAttackAdv {n d L ksLen : ℕ} {moduli : Fin (L + 1) → ℕ}
    {C : Finset (Fin n)} (hd : 0 < d) (k : ℕ) :
    INDCPADAdversary (Option (Fin (L + 1) × Negacyclic (ZMod 2) d))
      (Option (Σ ℓ : Fin (L + 1), MKCiphertext n d (moduli ℓ)))
      (MKLeveledPublicKey n d L ksLen moduli C) MKBGVOp
      (Option (Σ ℓ : Fin (L + 1), Negacyclic (ZMod (moduli ℓ)) d × ((i : C) → Negacyclic ℤ d))) :=
  fun _ => do
    let _ ← ProbOracleComp.query
      (INDCPADQuery.enc (some (Fin.last L, (0 : Negacyclic (ZMod 2) d)))
        (some (Fin.last L, 1)))
    let _ ← mkDoubleLoop MKBGVOp.add k
    let y ← ProbOracleComp.query (INDCPADQuery.dec k)
    return match y with
      | some (some ⟨ℓ, comb, _⟩) =>
          decide (moduli ℓ / 4 < (comb.coeffs ⟨0, hd⟩).valMinAbs.natAbs)
      | _ => false

/-- `mkBGVAddWrapAttackAdv` makes at most `1` decryption query for any `k`. -/
theorem decQueryBounded_mkBGVAddWrapAttackAdv {n d L ksLen : ℕ} {moduli : Fin (L + 1) → ℕ}
    {C : Finset (Fin n)} (hd : 0 < d) (k : ℕ) :
    DecQueryBounded
      (mkBGVAddWrapAttackAdv (n := n) (L := L) (ksLen := ksLen) (moduli := moduli) (C := C) hd k)
      1 :=
  decQueryBounded_mkDoubleLoopAdv (some (Fin.last L, (0 : Negacyclic (ZMod 2) d)))
    (some (Fin.last L, 1)) MKBGVOp.add k _

private theorem run_mkBGVDoubleLoop {n d L : ℕ} (P : MKBGVFloodParams n d 2 L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : MKLeveledPublicKey n d L P.ksLen P.moduli C) (sk : Fin n → Negacyclic ℤ d) (b : Bool)
    (ct0 : MKCiphertext n d (P.moduli (Fin.last L))) : ∀ j : ℕ,
    ∃ st : INDCPADState (Option (Fin (L + 1) × Negacyclic (ZMod 2) d))
        (Option (Σ ℓ : Fin (L + 1), MKCiphertext n d (P.moduli ℓ))),
      st.entries.length = j + 1 ∧
      (∀ i ≤ j, st.entries[i]? =
        some ⟨some (Fin.last L, 0),
          some (Fin.last L, if i = 0 then 1 else 0),
          some ⟨Fin.last L, mkDoubleCt ct0 i⟩⟩) ∧
      ProbOracleComp.runWith
        (indCPADOracle (mkBGVUncheckedScheme P C secretLaw auxLaw errorIntLaw) pk sk b)
        (mkDoubleLoop MKBGVOp.add j)
        ⟨[⟨some (Fin.last L, 0), some (Fin.last L, 1),
            some ⟨Fin.last L, ct0⟩⟩]⟩ = PMF.pure ((), st) := fun j => by
  obtain ⟨st, hlen, hget, hrun⟩ := run_mkDoubleLoop_spec
    (mkBGVUncheckedScheme P C secretLaw auxLaw errorIntLaw) pk sk b
    MKBGVOp.add (some (Fin.last L, 0)) (some (Fin.last L, 1))
    (fun i => some ⟨Fin.last L, mkDoubleCt ct0 i⟩)
    (by simp [mkBGVUncheckedScheme])
    (by
      have hm1 : (1 : Negacyclic (ZMod 2) d) + 1 = 0 := by
        ext i
        simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_one, Negacyclic.coeffs_zero,
          Pi.add_apply, Pi.zero_apply]
        split_ifs <;> decide
      simp [mkBGVUncheckedScheme, hm1])
    (fun _ => by simp [mkBGVUncheckedScheme, mkDoubleCt]) j
  exact ⟨st, hlen, fun i hi => by
    simpa only [apply_ite (fun m : Negacyclic (ZMod 2) d => some (Fin.last L, m))] using hget i hi,
    hrun⟩

private theorem indCPADRealGame_mkBGVUnchecked_attack {n d L : ℕ} (hd : 0 < d) (k : ℕ)
    (hk : 1 ≤ k) (P : MKBGVFloodParams n d 2 L) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errorIntLaw.support, ∀ s_sm : ℤ, |s_sm| ≤ (n * P.smudgeBd : ℕ) →
      let q := P.moduli (Fin.last L)
      ((((2 ^ k : ℕ) : ℤ) * (2 * e.coeffs ⟨0, hd⟩) - 2 * s_sm : ℤ) : ZMod q).valMinAbs.natAbs ≤
        q / 4 ∧
      q / 4 < ((((2 ^ k : ℕ) : ℤ) * (1 + 2 * e.coeffs ⟨0, hd⟩) - 2 * s_sm : ℤ) :
        ZMod q).valMinAbs.natAbs)
    (b : Bool) :
    indCPADRealGame (mkBGVUncheckedScheme P C secretLaw auxLaw errorIntLaw) b
      (mkBGVAddWrapAttackAdv hd k) = PMF.pure b := by
  have hsw (s : Fin n → Negacyclic ℤ d) (a : Fin n → Negacyclic (ZMod (P.moduli (Fin.last L))) d)
      (e : Negacyclic ℤ d) (hm : e ∈ errorIntLaw.support)
      (e_sm : Fin n → Negacyclic ℤ d) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ (P.smudgeBd : ℤ)) :
      let mb : Negacyclic (ZMod 2) d := if b then 1 else 0
      let ct0 : MKCiphertext n d (P.moduli (Fin.last L)) :=
        ⟨a, ∑ i : Fin n, a i * castPoly (s i) + castPoly (BFV.plainLift mb + (2 : ℤ) • e)⟩
      let comb := mkCombine (mkDoubleCt ct0 k)
        fun i => mkPartial 2 (mkDoubleCt ct0 k) i (castPoly (s i)) (e_sm i)
      decide (P.moduli (Fin.last L) / 4 < (comb.coeffs ⟨0, hd⟩).valMinAbs.natAbs) = b := by
    intro mb ct0 comb
    have hsum : |(∑ i : Fin n, e_sm i).coeffs ⟨0, hd⟩| ≤ (n * P.smudgeBd : ℕ) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ e_sm ⟨0, hd⟩ fun i _ => hsm i ⟨0, hd⟩
    have hph : comb = castPoly (((2 ^ k : ℕ) : ℤ) • (BFV.plainLift mb + (2 : ℤ) • e) -
        (2 : ℤ) • ∑ i : Fin n, e_sm i) := by
      dsimp only [comb]
      rw [mkCombine_eq, phase_mkDoubleCt,
        show ct0.phase (fun i => castPoly (s i)) = castPoly (BFV.plainLift mb + (2 : ℤ) • e) by
          simp [ct0, MKCiphertext.phase], ← map_nsmul, map_sub]
      simp only [natCast_zsmul, Nat.cast_ofNat]
    have hpair := he e hm _ hsum
    rw [hph]
    cases b <;> simp only [mb, ↓reduceIte, Bool.false_eq_true, BFV.plainLift_zero,
      BFV.plainLift_one (by decide : 1 < 2), zero_add, castPoly, Negacyclic.coeffs_mapPoly,
      Int.coe_castRingHom, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Negacyclic.coeffs_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      decide_eq_false_iff_not, not_lt, hpair.1, hpair.2, decide_true]
  have henc (m : Negacyclic (ZMod 2) d) (kp : KeyPair (MKLeveledPublicKey n d L P.ksLen P.moduli C)
      (Fin n → Negacyclic ℤ d)) :
      (mkBGVUncheckedScheme P C secretLaw auxLaw errorIntLaw).enc kp.pk kp.sk
        (some (Fin.last L, m)) =
      (letI : NeZero (P.moduli (Fin.last L)) := ⟨(P.moduli_pos (Fin.last L)).ne'⟩
       (PMF.uniformOfFintype (Fin n → Negacyclic (ZMod (P.moduli (Fin.last L))) d)).bind fun a =>
         errorIntLaw.map fun e => some ⟨Fin.last L,
           ⟨a, ∑ i : Fin n, a i * castPoly (kp.sk i) + castPoly (BFV.plainLift m + (2 : ℤ) • e)⟩⟩)
      := rfl
  unfold indCPADRealGame mkBGVAddWrapAttackAdv
  cases b <;>
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle, List.nil_append,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, ↓reduceIte, Bool.false_eq_true]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
    rw [henc]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun e hm => ?_).trans (PMF.bind_const _ _)
    obtain ⟨st, _, hget, hrun⟩ :=
      run_mkBGVDoubleLoop P C secretLaw auxLaw errorIntLaw kp.pk kp.sk _ _ k
    have hk_get := hget k le_rfl
    rw [ite_eq_right (by omega : k ≠ 0)] at hk_get
    rw [hrun, PMF.pure_bind]
    simp only [hk_get, ↓reduceIte, mkBGVUncheckedScheme, mkMultiCombineReal, PMF.piFin, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, Fin.cons_zero]
    exact (Probability.PMF.bind_congr_on_support _ _ _ fun e_sm hsm =>
      congrArg PMF.pure (hsw kp.sk a e hm e_sm fun i p =>
        (mem_support_polyUniformPMF _ _ _).mp ((mem_support_piFintype_iff _ _).mp hsm i) p)).trans
      (PMF.bind_const _ _)

/-- Sharpness: removing the budget gate breaks `IND-CPA^D` on `mkBGVUncheckedScheme` with exact
advantage `1` in `1` legal decryption query (`Enc(0, 1)`, `k` self-additions with `1 ≤ k`,
`Dec(k)`), under full uniform masks and arbitrary `C`, `secretLaw`, and `auxLaw`, including active
`t`-scaled smudging when `he` holds. -/
theorem indCPADAdvantage_mkBGVUnchecked_eq_one {n d L : ℕ} (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k)
    (P : MKBGVFloodParams n d 2 L) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errorIntLaw.support, ∀ s_sm : ℤ, |s_sm| ≤ (n * P.smudgeBd : ℕ) →
      let q := P.moduli (Fin.last L)
      ((((2 ^ k : ℕ) : ℤ) * (2 * e.coeffs ⟨0, hd⟩) - 2 * s_sm : ℤ) : ZMod q).valMinAbs.natAbs ≤
        q / 4 ∧
      q / 4 < ((((2 ^ k : ℕ) : ℤ) * (1 + 2 * e.coeffs ⟨0, hd⟩) - 2 * s_sm : ℤ) :
        ZMod q).valMinAbs.natAbs) :
    indCPADAdvantage (mkBGVUncheckedScheme P C secretLaw auxLaw errorIntLaw)
      (mkBGVAddWrapAttackAdv hd k) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_mkBGVUnchecked_attack hd k hk P C secretLaw auxLaw errorIntLaw he false,
    indCPADRealGame_mkBGVUnchecked_attack hd k hk P C secretLaw auxLaw errorIntLaw he true]
  simp [Game.advantage, Game.succProbability]

/-! ### 5. Witnesses -/

private def witBGVParams : MKBGVFloodParams 2 2 3 1 where
  moduli := fun j => if j.val = 0 then 1048576 else 16777216
  ht := by decide
  moduli_pos := fun j => by split_ifs <;> decide
  moduli_mod := fun j => by
    fin_cases j
    decide
  moduli_coprime := fun j => by split_ifs <;> decide
  b := 4
  ksLen := 6
  q_le_gadget := fun j => by split_ifs <;> decide
  secretBd := 1
  auxBd := 1
  freshErrBd := 1
  kskBd := 1
  maxErrBd := 4096
  smudgeBd := 65536

private def witBGVMsg1 : MKBGVMsg witBGVParams :=
  ⟨⟨Fin.last 1, 1⟩, Negacyclic.ofCoeffs ![1, 2], by decide⟩
private def witBGVMsg2 : MKBGVMsg witBGVParams :=
  ⟨⟨Fin.last 1, 1⟩, Negacyclic.ofCoeffs ![2, 1], by decide⟩

private theorem witBGV_mul_modSwitch (C : Finset (Fin 2)) (law : PMF (Negacyclic ℤ 2))
    (hC : C ≠ Finset.univ) (s : Fin 2 → Negacyclic ℤ 2)
    (pk : MKLeveledPublicKey 2 2 1 6 witBGVParams.moduli C)
    (ct₁ ct₂ : MKBGVLeveledCt 2 2 1 witBGVParams.moduli)
    (hpk : ValidMKBGVKeys witBGVParams pk s)
    (hvp₁ : ValidMKBGVPair witBGVParams s (some witBGVMsg1) (some ct₁))
    (hvp₂ : ValidMKBGVPair witBGVParams s (some witBGVMsg2) (some ct₂))
    {xs : MKBGVMsg witBGVParams}
    (hms : mkBGVEvalPlain witBGVParams .modSwitch
      [mkBGVEvalPlain witBGVParams .mul [some witBGVMsg1, some witBGVMsg2]] = some xs)
    (hlev0 : xs.info.level = 0) (hmsg : xs.msg = witBGVMsg1.msg * witBGVMsg2.msg) :
    ∃ xs' ls,
      mkBGVEvalPlain witBGVParams .modSwitch
        [mkBGVEvalPlain witBGVParams .mul [some witBGVMsg1, some witBGVMsg2]] = some xs' ∧
      mkBGVEvalOpCt witBGVParams pk .modSwitch
        [mkBGVEvalOpCt witBGVParams pk .mul [some ct₁, some ct₂]] = some ls ∧
      ls.info.level = 0 ∧
      (∀ y ∈ ((mkBGVScheme witBGVParams C law law law).dec s (some ls)).support,
        ∃ comb coins, y = some ⟨0, comb, coins⟩ ∧
          BGV.decrypt 3 0 ⟨0, comb⟩ = witBGVMsg1.msg * witBGVMsg2.msg) ∧
      CloseTo ((mkBGVScheme witBGVParams C law law law).dec s (some ls))
        (mkBGVIdealDec witBGVParams C pk (some xs'))
        ((((2 * xs'.info.errBd : ℕ) : ℝ≥0) /
          (2 * witBGVParams.smudgeBd + 1 : ℝ≥0) : ℝ≥0)) := by
  have hmul := validMKBGVPair_eval witBGVParams hpk .mul
    [some witBGVMsg1, some witBGVMsg2] [some ct₁, some ct₂] (.cons hvp₁ (.cons hvp₂ .nil))
  have hsw := validMKBGVPair_eval witBGVParams hpk .modSwitch
    [mkBGVEvalPlain witBGVParams .mul [some witBGVMsg1, some witBGVMsg2]]
    [mkBGVEvalOpCt witBGVParams pk .mul [some ct₁, some ct₂]] (.cons hmul .nil)
  cases hc : mkBGVEvalOpCt witBGVParams pk .modSwitch
      [mkBGVEvalOpCt witBGVParams pk .mul [some ct₁, some ct₂]] with
  | none => exact (hms ▸ hc ▸ hsw).elim
  | some ls =>
    obtain ⟨hinfo, e_v, hph, hev⟩ := hms ▸ hc ▸ hsw
    rcases ls with ⟨⟨ℓ, eb⟩, ct⟩
    have hℓ : ℓ = 0 := (congrArg MKBGVMeta.level hinfo).trans hlev0
    subst hℓ
    have hdec := mkBGVScheme_dec_exact_and_closeTo_ideal witBGVParams C
      law law law pk s xs ⟨⟨0, eb⟩, ct⟩ (congrArg MKBGVMeta.level hinfo) e_v hph hev
    exact ⟨xs, ⟨⟨0, eb⟩, ct⟩, hms, rfl, rfl, fun y hy => by
      obtain ⟨comb, coins, rfl, hd⟩ := hdec.1 y hy
      exact ⟨comb, coins, rfl, hmsg ▸ hd⟩, hdec.2.1 hC⟩

-- Witness W1a (Budget-gated leveled Multi-Key BGV): `n = 2, d = 2, t = 3, L = 1`,
-- `q 0 = 2 ^ 20 = 1048576, q 1 = 2 ^ 24 = 16777216` (both `≡ 1 mod 3`), `C = {0}`, `b = 4,
-- ksLen = 6, maxErrBd = 4096, smudgeBd = 65536`; verifies `add` (`3`), `neg` (`2`), `mul`
-- (`3618`), and `modSwitch` (`3618 → 230`), exact BGV decryption + `CloseTo` on `mul` followed by
-- `modSwitch`, and `2`-query `IND-CPA^D` statistical slack `< 1 / 4 < 1`.
private example :
    let C : Finset (Fin 2) := {0}
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![1, 0]]
    let a : Fin 2 → Negacyclic (ZMod (witBGVParams.moduli (Fin.last 1))) 2 :=
      ![Negacyclic.ofCoeffs ![3, 1], Negacyclic.ofCoeffs ![5, 2]]
    let crsA (ℓ : Fin 2) : Fin 6 → Negacyclic (ZMod (witBGVParams.moduli ℓ)) 2 :=
      fun k => Negacyclic.ofCoeffs ![(k.val + 1), 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let rks (ℓ : Fin 2) : Fin 2 → MKRelinKey 2 (witBGVParams.moduli ℓ) 6 := fun i =>
      { bVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) 0 (crsA ℓ) fun _ => (3 : ℤ) • e).entries k).body
        dVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) (castPoly (s i)) (crsA ℓ)
            fun _ => (3 : ℤ) • e).entries k).body
        fVec := fun k =>
          ((kskEncrypt 4 (castPoly (s i)) (castPoly (s i)) (crsA ℓ)
            fun _ => (3 : ℤ) • e).entries k).body }
    let pk : MKLeveledPublicKey 2 2 1 6 witBGVParams.moduli C :=
      ⟨fun i => s i.val, fun i => s i.val, crsA, crsA, rks⟩
    let ct₁ : MKBGVLeveledCt 2 2 1 witBGVParams.moduli :=
      ⟨⟨Fin.last 1, 1⟩, ⟨a, ∑ i : Fin 2, a i * castPoly (s i) +
        castPoly (BFV.plainLift witBGVMsg1.msg + (3 : ℤ) • e)⟩⟩
    let ct₂ : MKBGVLeveledCt 2 2 1 witBGVParams.moduli :=
      ⟨⟨Fin.last 1, 1⟩, ⟨a, ∑ i : Fin 2, a i * castPoly (s i) +
        castPoly (BFV.plainLift witBGVMsg2.msg + (3 : ℤ) • e)⟩⟩
    let A : INDCPADAdversary (Option (MKBGVMsg witBGVParams))
        (Option (MKBGVLeveledCt 2 2 1 witBGVParams.moduli))
        (MKLeveledPublicKey 2 2 1 6 witBGVParams.moduli C) MKBGVOp
        (Option (Σ ℓ : Fin 2,
          Negacyclic (ZMod (witBGVParams.moduli ℓ)) 2 × ((i : C) → Negacyclic ℤ 2))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witBGVMsg1) (some witBGVMsg2))
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witBGVMsg2) (some witBGVMsg1))
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKBGVOp.mul [0, 1])
        let _ ← ProbOracleComp.query (INDCPADQuery.eval MKBGVOp.modSwitch [2])
        let _ ← ProbOracleComp.query (INDCPADQuery.dec 2)
        let d ← ProbOracleComp.query (INDCPADQuery.dec 3)
        return match d with
          | some (some ⟨_, comb, _⟩) => decide (0 < (comb.coeffs 0).val)
          | _ => false
    mkBGVStepBudget witBGVParams .add [⟨Fin.last 1, 1⟩, ⟨Fin.last 1, 1⟩] =
      some ⟨Fin.last 1, 3⟩ ∧
    mkBGVStepBudget witBGVParams .neg [⟨Fin.last 1, 1⟩] = some ⟨Fin.last 1, 2⟩ ∧
    mkBGVStepBudget witBGVParams .mul [⟨Fin.last 1, 1⟩, ⟨Fin.last 1, 1⟩] =
      some ⟨Fin.last 1, 3618⟩ ∧
    mkBGVStepBudget witBGVParams .modSwitch [⟨Fin.last 1, 3618⟩] = some ⟨0, 230⟩ ∧
    (∃ xs ls,
      mkBGVEvalPlain witBGVParams .modSwitch
        [mkBGVEvalPlain witBGVParams .mul [some witBGVMsg1, some witBGVMsg2]] = some xs ∧
      mkBGVEvalOpCt witBGVParams pk .modSwitch
        [mkBGVEvalOpCt witBGVParams pk .mul [some ct₁, some ct₂]] = some ls ∧
      ls.info.level = 0 ∧
      (∀ y ∈ ((mkBGVScheme witBGVParams C law law law).dec s (some ls)).support,
        ∃ comb coins, y = some ⟨0, comb, coins⟩ ∧
          BGV.decrypt 3 0 ⟨0, comb⟩ = witBGVMsg1.msg * witBGVMsg2.msg) ∧
      CloseTo ((mkBGVScheme witBGVParams C law law law).dec s (some ls))
        (mkBGVIdealDec witBGVParams C pk (some xs))
        ((((2 * xs.info.errBd : ℕ) : ℝ≥0) /
          (2 * witBGVParams.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) ∧
    2 * (2 : ℝ≥0) * (((2 : ℝ≥0) * witBGVParams.maxErrBd) /
      (2 * witBGVParams.smudgeBd + 1 : ℝ≥0)) < 1 / 4 ∧
    indCPADAdvantage (mkBGVScheme witBGVParams C law law law) A ≤
      indCPADSimAdvantage (mkBGVScheme witBGVParams C law law law)
        (mkBGVIdealDec witBGVParams C) A +
      2 * (2 : ℝ≥0) * (((2 : ℝ≥0) * witBGVParams.maxErrBd) /
        (2 * witBGVParams.smudgeBd + 1 : ℝ≥0)) := by
  intro C law s a crsA e rks pk ct₁ ct₂ A
  have hC : C ≠ Finset.univ := by decide
  have he : ∀ p : Fin 2, |e.coeffs p| ≤ (1 : ℤ) := fun p => by fin_cases p <;> decide
  have hpk : ValidMKBGVKeys witBGVParams pk s :=
    ⟨fun i p => by fin_cases i <;> fin_cases p <;> decide,
     s, fun i p => by fin_cases i <;> fin_cases p <;> decide,
     fun ℓ i => ⟨fun _ => e, fun _ => e, fun _ => e,
       isMKRelinKey_of_kskEncrypt 3 4 (crsA ℓ) (crsA ℓ) (castPoly (s i)) (castPoly (s i)) _ _ _,
       fun _ => he, fun _ => he, fun _ => he⟩⟩
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 2 := fun _ => by
    have hqt (q : INDCPADQuery (Option (MKBGVMsg witBGVParams)) MKBGVOp) :=
      ProbOracleComp.isCostBounded_query
        (spec := indCPADSpec (Option (MKBGVMsg witBGVParams))
          (Option (MKBGVLeveledCt 2 2 1 witBGVParams.moduli)) MKBGVOp
          (Option (Σ ℓ : Fin 2,
            Negacyclic (ZMod (witBGVParams.moduli ℓ)) 2 × ((i : C) → Negacyclic ℤ 2))))
        decQueryCost q
    simpa only [decQueryCost_enc, decQueryCost_eval, decQueryCost_dec] using
      (hqt (INDCPADQuery.enc (some witBGVMsg1) (some witBGVMsg2))).bind fun _ =>
      (hqt (INDCPADQuery.enc (some witBGVMsg2) (some witBGVMsg1))).bind fun _ =>
      (hqt (INDCPADQuery.eval MKBGVOp.mul [0, 1])).bind fun _ =>
      (hqt (INDCPADQuery.eval MKBGVOp.modSwitch [2])).bind fun _ =>
      (hqt (INDCPADQuery.dec 2)).bind fun _ =>
      (hqt (INDCPADQuery.dec 3)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hmul_step : mkBGVStepBudget witBGVParams .mul [⟨Fin.last 1, 1⟩, ⟨Fin.last 1, 1⟩] =
      some ⟨Fin.last 1, 3618⟩ := by
    simp [mkBGVStepBudget, mkBGVRawStepBudget, mkBGVAdmissibleMeta, mkRelinNoiseBound,
      witBGVParams]
  have hsw_step : mkBGVStepBudget witBGVParams .modSwitch [⟨Fin.last 1, 3618⟩] =
      some ⟨0, 230⟩ := by
    simp [mkBGVStepBudget, mkBGVRawStepBudget, mkBGVAdmissibleMeta, witBGVParams]
  have hmul_p : mkBGVEvalPlain witBGVParams .mul [some witBGVMsg1, some witBGVMsg2] =
      some ⟨⟨Fin.last 1, 3618⟩, witBGVMsg1.msg * witBGVMsg2.msg,
        (mkBGVStepBudget_some_iff.mp hmul_step).2⟩ := by
    dsimp only [mkBGVEvalPlain]
    split
    · next u hs =>
      cases Option.some.inj (hs.symm.trans hmul_step)
      rfl
    · next hs => cases hs.symm.trans hmul_step
  have hms : mkBGVEvalPlain witBGVParams .modSwitch
      [mkBGVEvalPlain witBGVParams .mul [some witBGVMsg1, some witBGVMsg2]] =
      some ⟨⟨0, 230⟩, witBGVMsg1.msg * witBGVMsg2.msg,
        (mkBGVStepBudget_some_iff.mp hsw_step).2⟩ := by
    rw [hmul_p]
    dsimp only [mkBGVEvalPlain]
    split
    · next u hs =>
      cases Option.some.inj (hs.symm.trans hsw_step)
      rfl
    · next hs => cases hs.symm.trans hsw_step
  exact ⟨by decide, by decide, hmul_step, hsw_step,
    witBGV_mul_modSwitch C law hC s pk ct₁ ct₂ hpk
      ⟨rfl, e, by simp [ct₁, MKCiphertext.phase], he⟩
      ⟨rfl, e, by simp [ct₂, MKCiphertext.phase], he⟩ hms rfl rfl,
    by norm_num [witBGVParams],
    by simpa only [Nat.cast_ofNat] using
      (indCPADAdvantage_mkBGVScheme_le witBGVParams C hC law law law hlaw hlaw hlaw hlaw A hq).1⟩

-- Witness W1b (Exact `Adv = 1` unchecked leveled Multi-Key BGV attack under active smudging):
-- `n = 2, d = 2, t = 2, L = 0, q = 127, b = 7, ksLen = 1, freshErrBd = 1, maxErrBd = 1,
-- smudgeBd = 5, C = {0}`, uniform `[-1, 1]` laws, and `k = 6` self-additions (`2 ^ 6 = 64`,
-- `2 ^ 7 = 128 ≡ 1 mod 127`): fresh encryptions are admissible (`mkBGVAdmissibleMeta = true`),
-- `add` is rejected, and `mkBGVAddWrapAttackAdv _ 6` wins with exact `indCPADAdvantage = 1`.
private example :
    let P : MKBGVFloodParams 2 2 2 0 :=
      ⟨fun _ => 127, by decide, fun _ => by decide, fun j => j.elim0, fun _ => by decide, 7, 1,
        fun _ => by decide, 1, 1, 1, 1, 1, 5⟩
    let C : Finset (Fin 2) := {0}
    let law := polyUniformPMF 2 1
    mkBGVAdmissibleMeta P ⟨Fin.last 0, 1⟩ = true ∧
    mkBGVStepBudget P .add [⟨Fin.last 0, 1⟩, ⟨Fin.last 0, 1⟩] = none ∧
    DecQueryBounded (mkBGVAddWrapAttackAdv (n := 2) (d := 2) (L := 0) (ksLen := 1)
      (moduli := P.moduli) (C := C) (by decide) 6) 1 ∧
    indCPADAdvantage (mkBGVUncheckedScheme P C law law law)
      (mkBGVAddWrapAttackAdv (by decide) 6) = 1 := by
  intro P C law
  refine ⟨by decide, by decide, decQueryBounded_mkBGVAddWrapAttackAdv (by decide) 6,
    indCPADAdvantage_mkBGVUnchecked_eq_one (by decide) 6 (by decide) P C law law law
      fun e he s_sm hsm => ?_⟩
  have he0 : |e.coeffs 0| ≤ 1 := by
    simpa using (mem_support_polyUniformPMF 2 1 e).mp he 0
  set y : ℤ := e.coeffs 0 - 2 * s_sm
  have hy : |y| ≤ 21 := by
    have hsm' : |s_sm| ≤ 10 := by simpa [P] using hsm
    have h1 : |y| ≤ |e.coeffs 0| + |2 * s_sm| := abs_sub _ _
    have h2 : |2 * s_sm| = 2 * |s_sm| := by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    linarith
  constructor
  · have hcast : ((((2 ^ 6 : ℕ) : ℤ) * (2 * e.coeffs 0) - 2 * s_sm : ℤ) :
        ZMod 127) = (y : ZMod 127) := by
      dsimp only [y]
      push_cast
      rw [show (64 : ZMod 127) * (2 * (e.coeffs 0 : ZMod 127)) =
          128 * (e.coeffs 0 : ZMod 127) by ring,
        show (128 : ZMod 127) = 1 by decide, one_mul]
    rw [show P.moduli (Fin.last 0) = 127 from rfl,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hcast,
      Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by omega)]
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs, show ((127 / 4 : ℕ) : ℤ) = 31 by decide]
    linarith
  · have hcast : ((((2 ^ 6 : ℕ) : ℤ) * (1 + 2 * e.coeffs 0) - 2 * s_sm : ℤ) :
        ZMod 127) = ((64 + y : ℤ) : ZMod 127) := by
      dsimp only [y]
      push_cast
      rw [show (64 : ZMod 127) * (1 + 2 * (e.coeffs 0 : ZMod 127)) =
          64 + 128 * (e.coeffs 0 : ZMod 127) by ring,
        show (128 : ZMod 127) = 1 by decide, one_mul]
      ring
    rw [show P.moduli (Fin.last 0) = 127 from rfl,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hcast]
    set z : ℤ := ((64 + y : ℤ) : ZMod 127).valMinAbs
    have hz_bd : |z| ≤ 63 := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le ((64 + y : ℤ) : ZMod 127))
    have hdvd : (127 : ℤ) ∣ (64 + y) - z :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub z (64 + y) 127).mp (ZMod.coe_valMinAbs _)
    obtain ⟨m, hm⟩ := hdvd
    rw [abs_le] at hz_bd hy
    have hgt : (31 : ℤ) < |z| := lt_abs.mpr (by omega)
    rwa [Int.abs_eq_natAbs, show (31 : ℤ) = ((31 : ℕ) : ℤ) from rfl, Int.ofNat_lt] at hgt

-- Witness W2 (`q_D = 0`, `maxErrBd = 0`, `C = ∅`, rejection boundary, and `modSwitch` floor):
-- zero decryption queries and zero `maxErrBd` collapse the statistical slack to `0`,
-- `freshErrBd = 0` remains admissible while `errBd = 1` is rejected, and noise-reducing
-- `modSwitch` clamps to `freshErrBd = 10` instead of rejecting.
private example :
    let P : MKBGVFloodParams 2 2 3 0 :=
      ⟨fun _ => 1048576, by decide, fun _ => by decide, fun j => j.elim0, fun _ => by decide, 4, 5,
        fun _ => by decide, 1, 1, 0, 1, 0, 65536⟩
    let P10 : MKBGVFloodParams 2 2 3 1 := { witBGVParams with freshErrBd := 10 }
    let C : Finset (Fin 2) := ∅
    let law := polyUniformPMF 2 1
    let law0 := polyUniformPMF 2 0
    let A : INDCPADAdversary (Option (MKBGVMsg P))
        (Option (MKBGVLeveledCt 2 2 0 P.moduli))
        (MKLeveledPublicKey 2 2 0 5 P.moduli C) MKBGVOp
        (Option (Σ ℓ : Fin 1, Negacyclic (ZMod (P.moduli ℓ)) 2 × ((i : C) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    mkBGVAdmissibleMeta P ⟨Fin.last 0, 0⟩ = true ∧
    mkBGVAdmissibleMeta P ⟨Fin.last 0, 1⟩ = false ∧
    mkBGVStepBudget P10 .modSwitch [⟨1, 10⟩] = some ⟨0, 10⟩ ∧
    indCPADAdvantage (mkBGVScheme P C law law law0) A ≤
      indCPADSimAdvantage (mkBGVScheme P C law law law0) (mkBGVIdealDec P C) A + 0 := by
  intro P P10 C law law0 A
  have hC : C ≠ Finset.univ := by decide
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hlaw0 : ∀ p ∈ law0.support, ∀ i : Fin 2, |p.coeffs i| ≤ (0 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 0 p).mp hp
  have hksk0 : ∀ p ∈ law0.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp i => (hlaw0 p hp i).trans (by decide)
  have hq : DecQueryBounded A 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  refine ⟨by decide, by decide, by decide, ?_⟩
  simpa only [Nat.cast_zero, mul_zero, zero_mul] using
    (indCPADAdvantage_mkBGVScheme_le P C hC law law law0 hlaw hlaw hlaw0 hksk0 A hq).1

end Cslib.Crypto.RLWE.MultiKey
