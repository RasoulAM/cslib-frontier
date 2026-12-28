/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.AdditiveIndCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS

import CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-Honest-Party Statistical Simulation for Collective-PK Additive Threshold CKKS

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, approximate threshold decryption
error bounds, and full-coalition necessity for 1-round collective-public-key additive `n`-of-`n`
threshold leveled CKKS over `Negacyclic (ZMod q) d` for **arbitrary** positive ciphertext modulus
`q` (including power-of-two `q = 2 ^ k`, with no `q.Prime` requirement, no `n!`, and no `(n!) ^ 2`
noise or smudging blowup). Background: threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], CKKS approximate arithmetic
[CheonKimKimSong2017], and `IND-CPA^D` security [LiMicciancio2021].

1. **Reuse of shared additive-RLWE and threshold-CKKS foundations**: reuses `CKKSMeta`,
   `ckksThresholdDecPMF`, `ckksThresholdIdealDecPMF`, `ckksThresholdDecPMF_coeff_error_le`, and
   `closeTo_ckksThresholdDec_ideal` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean`, together with
   `AdditiveRLWEParams`, `AdditiveRLWEParams.freshErrBd`, `AdditiveRLWEPublicKey`,
   `AdditiveRLWEOp`, `additiveRLWEKeyGen 1`, `ValidAdditiveRLWEKeys 1`,
   `validAdditiveRLWEKeys_of_mem_support 1` from
   `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveIndCPAD.lean`, together with
   `optionEncDistinguisher`, `decQueryBounded_optionEncDistinguisher`, and
   `indCPADAdvantage_optionEncDistinguisher_eq_one` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`.
2. **Leveled collective-PK additive CKKS `IND-CPA^D` scheme and bounds**
   (`additiveCKKSAdmissible`, `AdditiveCKKSMsg`, `additiveCKKSRawStep`, `additiveCKKSStep`,
   `additiveCKKSEvalPlain`, `additiveCKKSEvalCt`, `ckksAdditiveScheme`, `ckksAdditiveIdealDec`,
   `ValidAdditiveCKKSPair`, `validAdditiveCKKSPair_eval`,
   `ckksAdditiveScheme_dec_error_and_closeTo_ideal`, `indCPADAdvantage_ckksAdditiveScheme_le`):
   key generation samples bounded additive shares `s`, builds the 1-round `collectivePK`, and
   draws `rlk` from `kskLaw`; encryption uses purely `pk.pk` via `PublicKey.encryptDet 1`
   (never touching `sk`); evaluation supports `add`, `sub`, `neg`, and relinearized `mulRelin`
   (delegating to `CKKS.mulRelin_phase_coeff_error_le` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledINDCPAD.lean`).
3. **Full-coalition necessity bound** (`ckksAdditiveFullCoalitionDistinguisher`,
   `decQueryBounded_ckksAdditiveFullCoalitionDistinguisher`,
   `indCPADAdvantage_ckksAdditive_fullCoalition_eq_one`): when `C = Finset.univ` and some slot `j`
   of the challenge plaintexts is separated by more than `2 * P.freshErrBd`, summing the exposed
   shares recovers `centerLiftPoly (c.phase s)` and distinguishes challenge plaintexts with exact
   advantage `1` in `0` decryption queries (requiring no `hrlkErr` bound and guarding `hs`/`hpkErr`/
   `hu` on `n ≠ 0 →`).

## Scope

* `indCPADAdvantage_ckksAdditiveScheme_le` is the statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBFVIndCPAD.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveBGVIndCPAD.lean`, and
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirCKKSIndCPAD.lean`), not an
  end-to-end computational `IND-CPA^D` theorem. `enc` exposes `x.info` and the `Option` tag in the
  clear; an end-to-end computational bound further requires restricting `Enc(m₀, m₁)` queries to
  equal public metadata, an `IsOraclePPT` witness, and RLWE / circular-security assumptions on
  `collectivePK`, `PublicKey.encryptDet`, and `rlk` given corrupt shares.
* Each decryption query returns `(y, corrupt smudging coins on C)` rather than individual honest
  partial decryptions; for transcript-level simulation including honest partials, see
  `partialDecrypt_multi_closeTo` in
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Simulation.lean`.
* Decryption operates directly on unscaled integer polynomials `m : Negacyclic ℤ d` with
  `CKKS.decode` slot bounds parameterized by any `0 < Δ` (no rescaling operation is included).
* `indCPADAdvantage_ckksAdditive_fullCoalition_eq_one` reuses
  `indCPADAdvantage_optionEncDistinguisher_eq_one` directly rather than
  `indCPADAdvantage_additiveCoalition_eq_one` or `indCPADAdvantage_additiveCollective_eq_one`,
  because those helpers hardcode bare `ℕ` ciphertext metadata rather than `CKKSMeta`.
* Key generation samples bounded integer shares `s : Fin n → Negacyclic ℤ d`, uniform mask `a`,
  bounded key errors `e_pk : Fin n → Negacyclic ℤ d`, and a relinearization key `rlk` from
  `kskLaw` for `(∑ i, s i) ^ 2 → ∑ i, s i`. Static semi-honest corruptions only; distributed
  key-generation transcript simulation, active security, and adaptive corruptions are out of
  scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.additiveCKKSAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.AdditiveCKKSMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveCKKSRawStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveCKKSStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveCKKSEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.additiveCKKSEvalCt`: admissibility predicate, certified message
  bundle, and leveled `{add, sub, neg, mul}` evaluation (reusing `CKKSMeta` from `CKKS.lean` and
  `AdditiveRLWEParams`, `AdditiveRLWEParams.freshErrBd`, `AdditiveRLWEPublicKey`, and
  `AdditiveRLWEOp` from `AdditiveIndCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksAdditiveScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksAdditiveIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidAdditiveCKKSPair`: collective-PK additive threshold CKKS
  `ApproxHEScheme`, ideal simulator, and tracked ciphertext invariant (reusing
  `additiveRLWEKeyGen 1` and `ValidAdditiveRLWEKeys 1` from `AdditiveIndCPAD.lean`).
* `Cslib.Crypto.RLWE.ThresholdFHE.ckksAdditiveFullCoalitionDistinguisher`: `0`-decryption-query
  distinguisher witnessing necessity of `C ≠ Finset.univ`.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.validAdditiveCKKSPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ckksAdditiveScheme_dec_error_and_closeTo_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksAdditiveScheme_le`: invariant preservation,
  paired approximate decryption and flooding simulation, and adaptive `IND-CPA^D`
  statistical-simulation bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_ckksAdditiveFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_ckksAdditive_fullCoalition_eq_one`: `0`-query
  bound and exact advantage `1` when `C = Finset.univ` and challenge plaintexts differ by more
  than `2 * P.freshErrBd` in some slot.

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
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal

/-! ### 1. Leveled Collective-PK Additive Threshold CKKS Scheme -/

/-- Admissibility check enforcing `P.freshErrBd ≤ u.errBd ≤ P.maxErrBd` and the additive CKKS
no-wrap guard `2 * (u.msgBd + u.errBd + n * P.smudgeBd) < q`. -/
@[expose] def additiveCKKSAdmissible {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (u : CKKSMeta) : Bool :=
  decide (P.freshErrBd ≤ u.errBd ∧ u.errBd ≤ P.maxErrBd ∧
    2 * (u.msgBd + u.errBd + n * P.smudgeBd) < q)

/-- Integer CKKS plaintext polynomial certified to match admissible `CKKSMeta` bounds. -/
structure AdditiveCKKSMsg {d q n : ℕ} (P : AdditiveRLWEParams d q n) where
  /-- Public `ℓ_∞` message and error budget metadata. -/
  info : CKKSMeta
  /-- Underlying integer negacyclic plaintext polynomial. -/
  poly : Negacyclic ℤ d
  /-- Coefficientwise bound matching `info.msgBd`. -/
  bound : ∀ i : Fin d, |poly.coeffs i| ≤ (info.msgBd : ℤ)
  /-- Error-budget and no-wrap admissibility guard. -/
  admissible : additiveCKKSAdmissible P info = true

instance {d q n : ℕ} {P : AdditiveRLWEParams d q n} : DecidableEq (AdditiveCKKSMsg P) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.poly = b.poly) <| by
    obtain ⟨ia, pa, _, _⟩ := a
    obtain ⟨ib, pb, _, _⟩ := b
    simp only [AdditiveCKKSMsg.mk.injEq]

/-- Raw metadata transition for `AdditiveRLWEOp` before admissibility gating; clamps `.mul` error
below by `P.freshErrBd` so `d = 0` or zero-error inputs preserve admissibility. -/
@[expose] def additiveCKKSRawStep {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List CKKSMeta) : Option CKKSMeta :=
  match op, inputs with
  | .add, [u₁, u₂] => some ⟨u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
  | .sub, [u₁, u₂] => some ⟨u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
  | .neg, [u] => some u
  | .mul, [u₁, u₂] =>
      some ⟨d * u₁.msgBd * u₂.msgBd,
        max P.freshErrBd (d * (u₁.msgBd * u₂.errBd + u₂.msgBd * u₁.errBd + u₁.errBd * u₂.errBd) +
          P.ksLen * d * (2 ^ P.b - 1) * P.kskBd)⟩
  | _, _ => none

/-- Admissibility-gated metadata transition for `AdditiveRLWEOp`. -/
@[expose] def additiveCKKSStep {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List CKKSMeta) : Option CKKSMeta :=
  (additiveCKKSRawStep P op inputs).filter (additiveCKKSAdmissible P)

/-- Plaintext semantics of `AdditiveRLWEOp` on `Option`-wrapped admissible CKKS messages. -/
@[expose] def additiveCKKSEvalPlain {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List (Option (AdditiveCKKSMsg P))) :
    Option (AdditiveCKKSMsg P) :=
  let mk (op' : AdditiveRLWEOp) (us : List CKKSMeta) (p : Negacyclic ℤ d)
      (hp : ∀ info, additiveCKKSRawStep P op' us = some info →
        ∀ i, |p.coeffs i| ≤ (info.msgBd : ℤ)) :
      Option (AdditiveCKKSMsg P) :=
    match h : additiveCKKSStep P op' us with
    | some info => some ⟨info, p, hp info (Option.filter_eq_some_iff.mp h).1,
        (Option.filter_eq_some_iff.mp h).2⟩
    | none => none
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      mk .add [x₁.info, x₂.info] (x₁.poly + x₂.poly) fun info hr i => by
        cases hr
        rw [Nat.cast_add, Negacyclic.coeffs_add, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
  | .sub, [some x₁, some x₂] =>
      mk .sub [x₁.info, x₂.info] (x₁.poly - x₂.poly) fun info hr i => by
        cases hr
        rw [Nat.cast_add, Negacyclic.coeffs_sub, Pi.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
  | .neg, [some x] =>
      mk .neg [x.info] (-x.poly) fun info hr i => by
        cases hr
        simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using x.bound i
  | .mul, [some x₁, some x₂] =>
      mk .mul [x₁.info, x₂.info] (x₁.poly * x₂.poly) fun info hr i => by
        cases hr
        exact_mod_cast Negacyclic.abs_mul_coeffs_le x₁.bound x₂.bound i
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the same `additiveCKKSStep` gate as
`additiveCKKSEvalPlain` and materializing every output ciphertext. -/
@[expose] def additiveCKKSEvalCt {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) (pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (op : AdditiveRLWEOp) (inputs : List (Option (CKKSMeta × Ciphertext d q))) :
    Option (CKKSMeta × Ciphertext d q) :=
  match op, inputs with
  | .add, [some c₁, some c₂] =>
      (additiveCKKSStep P .add [c₁.1, c₂.1]).map fun info =>
        (info, RLWE.materializeCiphertext (c₁.2 + c₂.2))
  | .sub, [some c₁, some c₂] =>
      (additiveCKKSStep P .sub [c₁.1, c₂.1]).map fun info =>
        (info, RLWE.materializeCiphertext (c₁.2 - c₂.2))
  | .neg, [some c₁] =>
      (additiveCKKSStep P .neg [c₁.1]).map fun info =>
        (info, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁.2))
  | .mul, [some c₁, some c₂] =>
      (additiveCKKSStep P .mul [c₁.1, c₂.1]).map fun info =>
        (info, RLWE.materializeCiphertext (mulRelin P.b P.ksLen pk.rlk c₁.2 c₂.2))
  | _, _ => none

/-- Budget-gated collective-PK additive `n`-of-`n` threshold CKKS `ApproxHEScheme` for corrupt
coalition `C`: reuses `additiveRLWEKeyGen 1`, encrypts purely with `pk.pk` via
`PublicKey.encryptDet 1`, and decrypts via `ckksThresholdDecPMF`. -/
@[expose] noncomputable def ckksAdditiveScheme {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (C : Finset (Fin n)) (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (AdditiveCKKSMsg P)) (Option (CKKSMeta × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      AdditiveRLWEOp (Option (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d))) where
  keyGen := additiveRLWEKeyGen 1 P C secretLaw pkErrLaw rlkErrLaw
  enc pk _sk msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        uLaw.bind fun u =>
          encErrLaw.bind fun e₀ =>
            encErrLaw.map fun e₁ =>
              some (x.info, PublicKey.encryptDet 1 pk.pk (castPoly u) (castPoly e₀) (castPoly e₁)
                (castPoly x.poly))
  evalPlain := additiveCKKSEvalPlain P
  evalCt := additiveCKKSEvalCt P
  dec sk ct :=
    match ct with
    | none => PMF.pure none
    | some (_, lct) => (ckksThresholdDecPMF C P.smudgeBd (fun i => castPoly (sk i)) lct).map some

/-- Plaintext-only ideal decryption simulator for `ckksAdditiveScheme`, reusing
`ckksThresholdIdealDecPMF` directly. -/
@[expose] noncomputable def ckksAdditiveIdealDec {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (C : Finset (Fin n)) (_pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (msg : Option (AdditiveCKKSMsg P)) :
    PMF (Option (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d))) :=
  match msg with
  | none => PMF.pure none
  | some x => (ckksThresholdIdealDecPMF (n := n) C P.smudgeBd ⟨x.poly, x.bound⟩).map some

/-- Tracked phase-error invariant pairing an optional admissible CKKS message with an optional
metadata-tagged ciphertext under the combined secret `∑ i, s i`. -/
@[expose] def ValidAdditiveCKKSPair {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (AdditiveCKKSMsg P))
    (ct : Option (CKKSMeta × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some c =>
      c.1 = x.info ∧ ∃ e : Negacyclic ℤ d,
        c.2.phase (castPoly (∑ i : Fin n, s i)) = castPoly (x.poly + e) ∧
        ∀ l : Fin d, |e.coeffs l| ≤ (x.info.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

/-! ### 2. Preservation, Correctness, Simulation, and Full-Coalition Separation -/

/-- Preservation of `ValidAdditiveCKKSPair` across all operations in `AdditiveRLWEOp`. Only `.mul`
requires a bounded relinearization key `pk.rlk` (no unused `ValidAdditiveRLWEKeys` bundle). -/
theorem validAdditiveCKKSPair_eval {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) {pk : AdditiveRLWEPublicKey d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d} (op : AdditiveRLWEOp)
    (hrlk : op = .mul → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) pk.rlk e_rlk ∧
      ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ))
    (ms : List (Option (AdditiveCKKSMsg P))) (cts : List (Option (CKKSMeta × Ciphertext d q)))
    (h : List.Forall₂ (ValidAdditiveCKKSPair P s) ms cts) :
    ValidAdditiveCKKSPair P s (additiveCKKSEvalPlain P op ms) (additiveCKKSEvalCt P pk op cts) := by
  have : NeZero q := ⟨P.hq.ne'⟩
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x c
    obtain ⟨u, ct⟩ := c
    obtain ⟨hu, e, hph, he⟩ := h1
    dsimp only at hu hph
    subst hu
    cases op <;> dsimp only [additiveCKKSEvalPlain, additiveCKKSEvalCt] <;> try trivial
    split
    · next info hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some, ValidAdditiveCKKSPair]
      refine ⟨trivial, -e, ?_, fun l => by
        simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using he l⟩
      rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_smul, hph]
      simp only [map_add, map_neg, neg_smul, one_smul]
      abel
    · next hs => simp only [hs, Option.map_none, ValidAdditiveCKKSPair]
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ c₁ c₂
    obtain ⟨u₁, ct₁⟩ := c₁
    obtain ⟨u₂, ct₂⟩ := c₂
    obtain ⟨hu₁, e₁, hp₁, he₁⟩ := h1
    obtain ⟨hu₂, e₂, hp₂, he₂⟩ := h2
    dsimp only at hu₁ hu₂ hp₁ hp₂
    subst hu₁ hu₂
    cases op <;> dsimp only [additiveCKKSEvalPlain, additiveCKKSEvalCt] <;> first | trivial | split
    · next info hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some, ValidAdditiveCKKSPair]
      refine ⟨trivial, e₁ + e₂, ?_, fun l => by
        rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
        exact (abs_add_le _ _).trans (add_le_add (he₁ l) (he₂ l))⟩
      rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_add, hp₁, hp₂, ← map_add,
        add_add_add_comm]
    · next hs => simp only [hs, Option.map_none, ValidAdditiveCKKSPair]
    · next info hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some, ValidAdditiveCKKSPair]
      refine ⟨trivial, e₁ - e₂, ?_, fun l => by
        rw [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
        exact (abs_sub _ _).trans (add_le_add (he₁ l) (he₂ l))⟩
      rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_sub, hp₁, hp₂, ← map_sub,
        add_sub_add_comm]
    · next hs => simp only [hs, Option.map_none, ValidAdditiveCKKSPair]
    · next info hs =>
      cases Option.some.inj (Option.filter_eq_some_iff.mp hs).1
      simp only [hs, Option.map_some, ValidAdditiveCKKSPair]
      obtain ⟨e_rlk, hksk, herlk⟩ := hrlk rfl
      obtain ⟨e', hph', he'⟩ := CKKS.mulRelin_phase_coeff_error_le P.q_le_gadget
        (∑ i : Fin n, s i) pk.rlk e_rlk hksk herlk hp₁ hp₂ x₁.bound x₂.bound he₁ he₂
      exact ⟨trivial, e', by simpa only [RLWE.materializeCiphertext_eq] using hph',
        fun l => (he' l).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
    · next hs => simp only [hs, Option.map_none, ValidAdditiveCKKSPair]
  · cases op <;> simp only [additiveCKKSEvalPlain, additiveCKKSEvalCt, ValidAdditiveCKKSPair]

/-- Paired approximate decryption accuracy and single-honest-party statistical simulation for
`ckksAdditiveScheme.dec`: every supported output `(y, coins)` satisfies coefficientwise error
`≤ x.info.errBd + n * P.smudgeBd` and `CKKS.decode` error
`≤ d * (x.info.errBd + n * P.smudgeBd) / Δ` for any `d ≠ 0` and `0 < Δ`, and whenever
`C ≠ Finset.univ`, real and ideal decryption distributions are `CloseTo` within
`d * x.info.errBd / (2 * P.smudgeBd + 1)`. -/
theorem ckksAdditiveScheme_dec_error_and_closeTo_ideal {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (pk : AdditiveRLWEPublicKey d q P.ksLen C) (sk : Fin n → Negacyclic ℤ d)
    (x : AdditiveCKKSMsg P) (c : CKKSMeta × Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : c.2.phase (castPoly (∑ i : Fin n, sk i)) = castPoly (x.poly + e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.info.errBd : ℤ)) :
    (∀ out ∈ ((ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
        (some c)).support,
      ∃ y coins, out = some (y, coins) ∧
        (∀ r : Fin d, |(y - x.poly).coeffs r| ≤ (x.info.errBd : ℤ) + (n : ℤ) * (P.smudgeBd : ℤ)) ∧
        (∀ (hd : d ≠ 0) {Δ : ℝ}, 0 < Δ → ∀ j : Fin (d / 2),
          ‖CKKS.decode hd Δ y j - CKKS.decode hd Δ x.poly j‖ ≤
            (d : ℝ) * ((x.info.errBd : ℝ) + (n : ℝ) * (P.smudgeBd : ℝ)) / Δ)) ∧
    (C ≠ Finset.univ →
      CloseTo ((ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
          (some c))
        (ckksAdditiveIdealDec P C pk (some x))
        ((((d * x.info.errBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0))) := by
  have hsum : ∑ i : Fin n, castPoly (q := q) (sk i) = castPoly (∑ i : Fin n, sk i) :=
    (map_sum _ _ _).symm
  have hnw : 2 * (x.info.msgBd + x.info.errBd + n * P.smudgeBd) < q :=
    (of_decide_eq_true x.admissible).2.2
  refine ⟨fun out hout => ?_, fun hC => ?_⟩
  · dsimp only [ckksAdditiveScheme] at hout
    supp_cases hout with ⟨⟨y, coins⟩, hy, rfl⟩
    exact ⟨y, coins, rfl, ckksThresholdDecPMF_coeff_error_le C _ _ hsum c.2
      ⟨x.poly, x.bound⟩ e hph he hnw hy⟩
  · exact (closeTo_ckksThresholdDec_ideal C hC _ _ hsum c.2 ⟨x.poly, x.bound⟩ e hph he hnw).map some

/-- Adaptive `IND-CPA^D` statistical-simulation bound for collective-PK additive `n`-of-`n`
threshold CKKS for any proper corrupt coalition `C ≠ Finset.univ` and arbitrary positive modulus
`q`: `indCPADAdvantage` is bounded by `indCPADSimAdvantage` plus
`2 * q_D * (d * P.maxErrBd / (2 * P.smudgeBd + 1))`. All law-support bounds are guarded on
`q ≠ 1 →` (since at `q = 1`, `ZMod 1` is a subsingleton and admissibility forces
`x.info.msgBd = x.info.errBd = 0`).
This is a statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_ckksAdditiveScheme_le {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : q ≠ 1 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : q ≠ 1 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : q ≠ 1 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : q ≠ 1 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (hrlkErr : q ≠ 1 → ∀ e ∈ rlkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (AdditiveCKKSMsg P)) (Option (CKKSMeta × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw) A ≤
      indCPADSimAdvantage (ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
        (ckksAdditiveIdealDec P C) A +
        2 * (q_D : ℝ≥0) * (((d * P.maxErrBd : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  have h1ne : q ≠ 1 → ((1 : ℕ) : ZMod q) ≠ 0 := fun hq1 h0 =>
    hq1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp h0))
  have h1q : ((1 : ℕ) : ZMod q) ≠ 0 → q ≠ 1 := fun h1 hq1 =>
    h1 (by
      subst hq1
      exact Subsingleton.elim _ _)
  indCPADAdvantage_option_le
    (ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    (ckksAdditiveIdealDec P C) (ValidAdditiveRLWEKeys 1 P) (ValidAdditiveCKKSPair P)
    (fun x => x.info.errBd) d P.maxErrBd (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun _ hkp => validAdditiveRLWEKeys_of_mem_support 1 P C secretLaw pkErrLaw rlkErrLaw
      (fun _ h1 => hs (h1q h1)) (fun _ h1 => hpkErr (h1q h1))
      (fun _ h1 => hrlkErr (h1q h1)) hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun pk s x _ hkeys hct => by
      dsimp only [ckksAdditiveScheme] at hct
      supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
      by_cases hq1 : q = 1
      · subst hq1
        have herr0 : x.info.errBd = 0 := by
          have := (of_decide_eq_true x.admissible).2.2
          omega
        exact ⟨rfl, 0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _),
          fun _ => by simp [herr0]⟩
      · obtain ⟨hs_bd, ⟨a, e_pk, hpk_eq, he_pk⟩, _⟩ := hkeys
        have hcoll := collectivePK_encrypt_phase_and_noise_le 1 a s e_pk u e₀ e₁
          (castPoly x.poly) _ (fun _ => rfl) (hs_bd (h1ne hq1)) he_pk
          (hu hq1 u hu_mem) (hencErr hq1 e₀ he₀_mem) (hencErr hq1 e₁ he₁_mem)
        rw [← hpk_eq] at hcoll
        refine ⟨rfl, _, ?_,
          fun l => (hcoll.2 l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩
        rw [map_add, add_comm]
        simpa only [Nat.cast_one, one_smul] using hcoll.1)
    (fun _ _ op ms cts hpk h => validAdditiveCKKSPair_eval P op
      (fun _ => by
        obtain ⟨_, _, e_rlk, hksk, herlk⟩ := hpk
        exact ⟨e_rlk, by simpa only [Nat.cast_one, one_smul] using hksk, herlk⟩)
      ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x c _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      exact (ckksAdditiveScheme_dec_error_and_closeTo_ideal P C secretLaw pkErrLaw uLaw encErrLaw
        rlkErrLaw pk sk x c e hph he).2 hC)
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-! ### 3. Full-Coalition Necessity Bound -/

/-- `0`-decryption-query distinguisher for the full corrupt coalition `C = Finset.univ`: sums the
exposed shares directly to form `s`, queries `Enc(x₀, x₁)`, computes the centered phase
coefficient `v` at slot `j`, and outputs whether `v` is strictly closer to `x₁.poly.coeffs j`
than to `x₀.poly.coeffs j`. -/
@[expose] noncomputable def ckksAdditiveFullCoalitionDistinguisher {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (x₀ x₁ : AdditiveCKKSMsg P) (j : Fin d) :
    INDCPADAdversary (Option (AdditiveCKKSMsg P)) (Option (CKKSMeta × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d))) :=
  optionEncDistinguisher (fun pk p =>
      let v := (centerLiftPoly (p.2.phase (∑ i : C, pk.corruptShares i))).coeffs j
      decide (|v - x₁.poly.coeffs j| < |v - x₀.poly.coeffs j|))
    x₀ x₁ true

/-- `ckksAdditiveFullCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_ckksAdditiveFullCoalitionDistinguisher {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (x₀ x₁ : AdditiveCKKSMsg P) (j : Fin d) :
    DecQueryBounded (ckksAdditiveFullCoalitionDistinguisher P C x₀ x₁ j) 0 :=
  decQueryBounded_optionEncDistinguisher _ x₀ x₁ true

/-- Full-coalition necessity bound: when `C = Finset.univ` and slot `j` of the challenge messages
is separated by more than `2 * P.freshErrBd`, `ckksAdditiveFullCoalitionDistinguisher` wins
`IND-CPA^D` against `ckksAdditiveScheme` with exact advantage `1` in `0` decryption queries
(requiring no `hrlkErr` bound, guarding `hs`/`hpkErr`/`hu` on `n ≠ 0 →`, and needing no primality
condition on `q`). -/
theorem indCPADAdvantage_ckksAdditive_fullCoalition_eq_one {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : n ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : n ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (x₀ x₁ : AdditiveCKKSMsg P) (j : Fin d)
    (hsep : 2 * (P.freshErrBd : ℤ) < |x₁.poly.coeffs j - x₀.poly.coeffs j|) :
    indCPADAdvantage (ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
      (ckksAdditiveFullCoalitionDistinguisher P C x₀ x₁ j) = 1 := by
  have hne : decide (x₀.poly.coeffs j = x₁.poly.coeffs j) ≠
      decide (x₁.poly.coeffs j = x₁.poly.coeffs j) := fun h => by
    rw [show x₀.poly.coeffs j = x₁.poly.coeffs j by simpa using h, sub_self, abs_zero] at hsep
    linarith
  simpa only [ckksAdditiveFullCoalitionDistinguisher, decide_true] using
    indCPADAdvantage_optionEncDistinguisher_eq_one
      (ckksAdditiveScheme P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
      (fun pk p =>
        let v := (centerLiftPoly (p.2.phase (∑ i : C, pk.corruptShares i))).coeffs j
        decide (|v - x₁.poly.coeffs j| < |v - x₀.poly.coeffs j|))
      (fun x : AdditiveCKKSMsg P => decide (x.poly.coeffs j = x₁.poly.coeffs j)) x₀ x₁ hne
      fun kp hkp x hx ct hct => by
        dsimp only [ckksAdditiveScheme, additiveRLWEKeyGen] at hkp hct
        supp_cases hkp with ⟨s, hs_mem, a, e_pk, he_mem, rlk, _, rfl⟩
        supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
        have hsum : ∑ i : C, castPoly (q := q) (s i.val) = castPoly (∑ i : Fin n, s i) := by
          subst hC
          exact (Finset.sum_coe_sort Finset.univ fun i => castPoly (q := q) (s i)).trans
            (map_sum (Negacyclic.mapPoly (Int.castRingHom (ZMod q))) s Finset.univ).symm
        have hph_bd : ∃ e : Negacyclic ℤ d,
            (PublicKey.encryptDet 1 (collectivePK a fun i =>
                PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e_pk i)))
              (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly x.poly)).phase
                (castPoly (∑ i : Fin n, s i)) = castPoly (x.poly + e) ∧
            ∀ l, |e.coeffs l| ≤ (P.freshErrBd : ℤ) := by
          by_cases hn : n = 0
          · subst hn
            exact ⟨e₁, by simp [Ciphertext.phase, PublicKey.encryptDet, collectivePK, add_comm],
              fun l => (hencErr e₁ he₁_mem l).trans (by
                simp [AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound])⟩
          · have hc := collectivePK_encrypt_phase_and_noise_le 1 a s e_pk u e₀ e₁
              (castPoly x.poly) _ (fun _ => rfl)
              (fun i => hs hn _ ((PMF.mem_support_piFin_iff _ s).mp hs_mem i))
              (fun i => hpkErr hn _ ((PMF.mem_support_piFin_iff _ e_pk).mp he_mem i))
              (hu hn u hu_mem) (hencErr e₀ he₀_mem) (hencErr e₁ he₁_mem)
            refine ⟨_, ?_, hc.2⟩
            rw [map_add, add_comm]
            simpa only [Nat.cast_one, one_smul] using hc.1
        obtain ⟨e, hph, he_bd⟩ := hph_bd
        have hx_adm := of_decide_eq_true x.admissible
        have hcl : centerLiftPoly ((PublicKey.encryptDet 1 (collectivePK a fun i =>
            PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e_pk i)))
            (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly x.poly)).phase
              (castPoly (∑ i : Fin n, s i))) = x.poly + e := by
          rw [hph]
          refine centerLiftPoly_castPoly_eq fun l => ?_
          have htri := (abs_add_le (x.poly.coeffs l) (e.coeffs l)).trans
            (add_le_add (x.bound l) ((he_bd l).trans (Int.ofNat_le.mpr hx_adm.1)))
          have hq : (2 : ℤ) * ((x.info.msgBd : ℤ) + x.info.errBd + n * P.smudgeBd) < q := by
            exact_mod_cast hx_adm.2.2
          rw [Negacyclic.coeffs_add, Pi.add_apply]
          linarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg P.smudgeBd)]
        refine ⟨(x.info, _), rfl, ?_⟩
        dsimp only
        rw [hsum, hcl, Negacyclic.coeffs_add, Pi.add_apply]
        exact decide_closer_eq hsep (he_bd j)
          (hx.imp (congrArg fun z : AdditiveCKKSMsg P => z.poly.coeffs j)
            (congrArg fun z : AdditiveCKKSMsg P => z.poly.coeffs j))

/-! ### 4. Concrete Non-Degenerate Witnesses -/

private def witAddCKKSParams : AdditiveRLWEParams 2 (2 ^ 20) 3 where
  hq := by norm_num
  b := 5
  ksLen := 4
  q_le_gadget := by norm_num
  secretBd := 1
  pkErrBd := 1
  uBd := 1
  encErrBd := 1
  kskBd := 1
  maxErrBd := 6000
  smudgeBd := 15000

private def witAddCKKSMsg1 : AdditiveCKKSMsg witAddCKKSParams :=
  ⟨⟨100, 13⟩, Negacyclic.ofCoeffs ![100, 20],
    fun i => by fin_cases i <;> decide,
    by norm_num [additiveCKKSAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witAddCKKSParams]⟩

private def witAddCKKSMsg2 : AdditiveCKKSMsg witAddCKKSParams :=
  ⟨⟨100, 13⟩, Negacyclic.ofCoeffs ![-80, 50],
    fun i => by fin_cases i <;> decide,
    by norm_num [additiveCKKSAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witAddCKKSParams]⟩

private theorem witAddCKKS_mul_step :
    additiveCKKSStep witAddCKKSParams .mul [⟨100, 13⟩, ⟨100, 13⟩] = some ⟨20000, 5786⟩ := by
  norm_num [additiveCKKSStep, additiveCKKSRawStep, additiveCKKSAdmissible,
    AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound, witAddCKKSParams]

-- W1a: non-prime power-of-two `q = 2 ^ 20`, `d = 2, n = 3, C = {0, 1}` (1 honest party):
-- verifies `add`, `sub`, `neg`, `mul` (`⟨20000, 5786⟩`), admissibility rejection, and `mul`
-- decryption with coefficientwise error `≤ 50786` and `CKKS.decode` error `< 1` at `Δ = 2 ^ 17`.
private example :
    ¬ Nat.Prime (2 ^ 20) ∧
    additiveCKKSStep witAddCKKSParams .add [⟨100, 13⟩, ⟨100, 13⟩] = some ⟨200, 26⟩ ∧
    additiveCKKSStep witAddCKKSParams .sub [⟨100, 13⟩, ⟨100, 13⟩] = some ⟨200, 26⟩ ∧
    additiveCKKSStep witAddCKKSParams .neg [⟨100, 13⟩] = some ⟨100, 13⟩ ∧
    additiveCKKSStep witAddCKKSParams .mul [⟨100, 13⟩, ⟨100, 13⟩] = some ⟨20000, 5786⟩ ∧
    additiveCKKSStep witAddCKKSParams .add [⟨100, 4000⟩, ⟨100, 4000⟩] = none := by
  have hnp : ¬ Nat.Prime (2 ^ 20) := fun hp => by
    have h2 := hp.eq_one_or_self_of_dvd 2 (by decide : 2 ∣ 2 ^ 20)
    norm_num at h2
  refine ⟨hnp, ?_, ?_, ?_, witAddCKKS_mul_step, ?_⟩ <;>
    norm_num [additiveCKKSStep, additiveCKKSRawStep, additiveCKKSAdmissible,
      AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound, witAddCKKSParams]

private example :
    let s : Fin 3 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]]
    let e_pk : Fin 3 → Negacyclic ℤ 2 :=
      ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1], Negacyclic.ofCoeffs ![1, 1]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Negacyclic (ZMod (2 ^ 20)) 2 := Negacyclic.ofCoeffs ![3, 5]
    let crsA : Fin 4 → Negacyclic (ZMod (2 ^ 20)) 2 := fun j => Negacyclic.ofCoeffs ![j.val + 1, 2]
    let pkCol := collectivePK a fun i =>
      PublicKey.keyGenDet 1 (castPoly (s i)) a (castPoly (e_pk i))
    let pk : AdditiveRLWEPublicKey 2 (2 ^ 20) 4 {0, 1} :=
      ⟨fun i => castPoly (s i.val), pkCol,
        kskEncrypt 5 (castPoly (∑ i : Fin 3, s i)) (castPoly (∑ i : Fin 3, s i) ^ 2) crsA
          fun _ => e⟩
    let c₁ := (witAddCKKSMsg1.info,
      PublicKey.encryptDet 1 pkCol (castPoly e) (castPoly e) (castPoly e)
        (castPoly witAddCKKSMsg1.poly))
    let c₂ := (witAddCKKSMsg2.info,
      PublicKey.encryptDet 1 pkCol (castPoly e) (castPoly e) (castPoly e)
        (castPoly witAddCKKSMsg2.poly))
    let law := polyUniformPMF 2 1
    ∃ xm cm,
      additiveCKKSEvalPlain witAddCKKSParams .mul
        [some witAddCKKSMsg1, some witAddCKKSMsg2] = some xm ∧
      additiveCKKSEvalCt witAddCKKSParams pk .mul [some c₁, some c₂] = some cm ∧
      ∀ out ∈ ((ckksAdditiveScheme witAddCKKSParams {0, 1} law law law law law).dec s
          (some cm)).support,
        ∃ y coins, out = some (y, coins) ∧
          (∀ r, |(y - witAddCKKSMsg1.poly * witAddCKKSMsg2.poly).coeffs r| ≤ 50786) ∧
          ∀ j, ‖CKKS.decode two_ne_zero (2 ^ 17) y j -
            CKKS.decode two_ne_zero (2 ^ 17)
              (witAddCKKSMsg1.poly * witAddCKKSMsg2.poly) j‖ < 1 := by
  intro s e_pk e a crsA pkCol pk c₁ c₂ law
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hs_bd : ∀ i l, |(s i).coeffs l| ≤ (1 : ℤ) := fun i l => by
    fin_cases i <;> fin_cases l <;> decide
  have he_pk : ∀ i l, |(e_pk i).coeffs l| ≤ (1 : ℤ) := fun i l => by
    fin_cases i <;> fin_cases l <;> decide
  have hpair (m : AdditiveCKKSMsg witAddCKKSParams) (hm : m.info = ⟨100, 13⟩) :
      ValidAdditiveCKKSPair witAddCKKSParams s (some m)
        (some (m.info, PublicKey.encryptDet 1 pkCol (castPoly e) (castPoly e) (castPoly e)
          (castPoly m.poly))) := by
    have hc := collectivePK_encrypt_phase_and_noise_le 1 a s e_pk e e e
      (castPoly m.poly) _ (fun _ => rfl) hs_bd he_pk he he he
    refine ⟨rfl, (∑ i, e_pk i) * e + e - e * ∑ i, s i, ?_, fun l => ?_⟩
    · rw [map_add, add_comm]
      simpa only [Nat.cast_one, one_smul] using hc.1
    · rw [hm]
      simpa only [PublicKey.pkNoiseBound] using hc.2 l
  have hrlk : ∀ op : AdditiveRLWEOp, op = .mul →
      ∃ e_rlk : Fin witAddCKKSParams.ksLen → Negacyclic ℤ 2,
        IsKSK witAddCKKSParams.b (castPoly (∑ i : Fin 3, s i))
          (castPoly (∑ i : Fin 3, s i) ^ 2) pk.rlk e_rlk ∧
        ∀ j : Fin witAddCKKSParams.ksLen, ∀ l : Fin 2,
          |(e_rlk j).coeffs l| ≤ (witAddCKKSParams.kskBd : ℤ) :=
    fun _ _ => ⟨fun _ => e, isKSK_kskEncrypt 5 _ _ crsA _, fun _ => he⟩
  have hlist : List.Forall₂ (ValidAdditiveCKKSPair witAddCKKSParams s)
      [some witAddCKKSMsg1, some witAddCKKSMsg2] [some c₁, some c₂] :=
    .cons (hpair witAddCKKSMsg1 rfl) (.cons (hpair witAddCKKSMsg2 rfl) .nil)
  have hc₁ : c₁.1 = ⟨100, 13⟩ := rfl
  have hc₂ : c₂.1 = ⟨100, 13⟩ := rfl
  clear_value s e_pk e a crsA pkCol pk c₁ c₂
  have heval := validAdditiveCKKSPair_eval witAddCKKSParams (C := {0, 1}) (pk := pk) (s := s) .mul
    (hrlk .mul) [some witAddCKKSMsg1, some witAddCKKSMsg2] [some c₁, some c₂] hlist
  have hmul := witAddCKKS_mul_step
  have hms : ∃ xm, additiveCKKSEvalPlain witAddCKKSParams .mul
      [some witAddCKKSMsg1, some witAddCKKSMsg2] = some xm ∧
      xm.info = ⟨20000, 5786⟩ ∧ xm.poly = witAddCKKSMsg1.poly * witAddCKKSMsg2.poly := by
    dsimp only [additiveCKKSEvalPlain]
    split
    · next info hs =>
      cases Option.some.inj (hmul.symm.trans hs)
      exact ⟨_, rfl, rfl, rfl⟩
    · next hs => exact absurd (hmul.symm.trans hs) (Option.some_ne_none _)
  have hct : ∃ cm, additiveCKKSEvalCt witAddCKKSParams pk .mul [some c₁, some c₂] = some cm := by
    dsimp only [additiveCKKSEvalCt]
    rw [hc₁, hc₂, hmul]
    exact ⟨_, rfl⟩
  obtain ⟨xm, hms_eq, hxi, hxp⟩ := hms
  obtain ⟨cm, hct_eq⟩ := hct
  rw [hms_eq, hct_eq] at heval
  obtain ⟨_, em, hphm, hem⟩ := heval
  refine ⟨xm, cm, hms_eq, hct_eq, fun out hout => ?_⟩
  obtain ⟨y, coins, rfl, hc, hd⟩ := (ckksAdditiveScheme_dec_error_and_closeTo_ideal
    witAddCKKSParams {0, 1} law law law law law pk s xm cm em hphm hem).1 out hout
  rw [hxi, hxp] at hc hd
  exact ⟨y, coins, rfl, fun r => (hc r).trans (by norm_num [witAddCKKSParams]),
    fun j => (hd two_ne_zero (by norm_num) j).trans_lt (by norm_num [witAddCKKSParams])⟩

-- W1b: closed `0`-binder `IND-CPA^D` simulation bound (`24000 / 30001 < 1`) at proper coalition
-- `C = {0, 1}`, exact `Adv = 1` in `0` decryption queries at full coalition `C = Finset.univ`
-- (slot `0` separated by `180 > 2 * 13`), and empty-coalition `C = ∅` bound.
private example :
    let law := polyUniformPMF 2 1
    let A₁ : INDCPADAdversary (Option (AdditiveCKKSMsg witAddCKKSParams))
        (Option (CKKSMeta × Ciphertext 2 (2 ^ 20))) (AdditiveRLWEPublicKey 2 (2 ^ 20) 4 {0, 1})
        AdditiveRLWEOp
        (Option (Negacyclic ℤ 2 × ((i : ({0, 1} : Finset (Fin 3))) → Negacyclic ℤ 2))) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witAddCKKSMsg1) (some witAddCKKSMsg1))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A₀ : INDCPADAdversary (Option (AdditiveCKKSMsg witAddCKKSParams))
        (Option (CKKSMeta × Ciphertext 2 (2 ^ 20))) (AdditiveRLWEPublicKey 2 (2 ^ 20) 4 ∅)
        AdditiveRLWEOp (Option (Negacyclic ℤ 2 × ((i : (∅ : Finset (Fin 3))) → Negacyclic ℤ 2))) :=
      fun _ => pure true
    indCPADAdvantage (ckksAdditiveScheme witAddCKKSParams {0, 1} law law law law law) A₁ ≤
      indCPADSimAdvantage (ckksAdditiveScheme witAddCKKSParams {0, 1} law law law law law)
        (ckksAdditiveIdealDec witAddCKKSParams {0, 1}) A₁ +
      2 * (1 : ℝ≥0) * (((2 * witAddCKKSParams.maxErrBd : ℕ) : ℝ≥0) /
        (2 * witAddCKKSParams.smudgeBd + 1 : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * witAddCKKSParams.maxErrBd : ℕ) : ℝ≥0) /
      (2 * witAddCKKSParams.smudgeBd + 1 : ℝ≥0)) < 1 ∧
    DecQueryBounded (ckksAdditiveFullCoalitionDistinguisher witAddCKKSParams Finset.univ
      witAddCKKSMsg1 witAddCKKSMsg2 0) 0 ∧
    indCPADAdvantage (ckksAdditiveScheme witAddCKKSParams Finset.univ law law law law law)
      (ckksAdditiveFullCoalitionDistinguisher witAddCKKSParams Finset.univ
        witAddCKKSMsg1 witAddCKKSMsg2 0) = 1 ∧
    indCPADAdvantage (ckksAdditiveScheme witAddCKKSParams ∅ law law law law law) A₀ ≤
      indCPADSimAdvantage (ckksAdditiveScheme witAddCKKSParams ∅ law law law law law)
        (ckksAdditiveIdealDec witAddCKKSParams ∅) A₀ + 0 := by
  intro law A₁ A₀
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq₁ : DecQueryBounded A₁ 1 := fun _ => by
    simpa only [decQueryCost_enc, decQueryCost_dec, zero_add, add_zero] using
      (ProbOracleComp.isCostBounded_query decQueryCost
        (INDCPADQuery.enc (some witAddCKKSMsg1) (some witAddCKKSMsg1))).bind fun _ =>
        (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
          OracleComp.IsCostBounded.pure true 0
  have hq₀ : DecQueryBounded A₀ 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  have h1 := indCPADAdvantage_ckksAdditiveScheme_le witAddCKKSParams {0, 1} (by decide)
    law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw)
    (fun _ => hlaw) A₁ hq₁
  have h4 := indCPADAdvantage_ckksAdditiveScheme_le witAddCKKSParams ∅ (by decide)
    law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw)
    (fun _ => hlaw) A₀ hq₀
  refine ⟨by simpa only [Nat.cast_one] using h1,
    by norm_num [witAddCKKSParams],
    decQueryBounded_ckksAdditiveFullCoalitionDistinguisher _ _ _ _ _,
    indCPADAdvantage_ckksAdditive_fullCoalition_eq_one witAddCKKSParams Finset.univ rfl
      law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) hlaw
      witAddCKKSMsg1 witAddCKKSMsg2 0 (by decide),
    by simpa only [Nat.cast_zero, mul_zero, zero_mul] using h4⟩

-- W2/W3 boundaries: `d = 0` (zero slack), `n = 0` (`Adv = 1` without `hs`/`hpkErr`/`hu`), and
-- `q = 1` (trivial zero-only `AdditiveCKKSMsg P`, zero law-support bounds on all 5 samplers).
private example :
    let P_d0 : AdditiveRLWEParams 0 (2 ^ 20) 2 :=
      { hq := by norm_num, b := 5, ksLen := 4, q_le_gadget := by norm_num,
        secretBd := 1, pkErrBd := 1, uBd := 1, encErrBd := 1, kskBd := 1,
        maxErrBd := 10, smudgeBd := 1 }
    let P_n0 : AdditiveRLWEParams 2 (2 ^ 20) 0 :=
      { hq := by norm_num, b := 5, ksLen := 4, q_le_gadget := by norm_num,
        secretBd := 0, pkErrBd := 0, uBd := 0, encErrBd := 1, kskBd := 1,
        maxErrBd := 10, smudgeBd := 1 }
    let P_q1 : AdditiveRLWEParams 2 1 2 :=
      { hq := by norm_num, b := 0, ksLen := 0, q_le_gadget := by norm_num,
        secretBd := 0, pkErrBd := 0, uBd := 0, encErrBd := 0, kskBd := 0,
        maxErrBd := 0, smudgeBd := 0 }
    let x₀ : AdditiveCKKSMsg P_n0 :=
      ⟨⟨10, 1⟩, Negacyclic.ofCoeffs ![10, 0], fun i => by fin_cases i <;> decide,
        by norm_num [additiveCKKSAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
          P_n0]⟩
    let x₁ : AdditiveCKKSMsg P_n0 :=
      ⟨⟨10, 1⟩, Negacyclic.ofCoeffs ![-10, 0], fun i => by fin_cases i <;> decide,
        by norm_num [additiveCKKSAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
          P_n0]⟩
    let law0 := polyUniformPMF 0 1
    let law2 := polyUniformPMF 2 1
    (∀ A (q_D : ℕ), DecQueryBounded A q_D →
      indCPADAdvantage (ckksAdditiveScheme P_d0 {0} law0 law0 law0 law0 law0) A ≤
        indCPADSimAdvantage (ckksAdditiveScheme P_d0 {0} law0 law0 law0 law0 law0)
          (ckksAdditiveIdealDec P_d0 {0}) A + 0) ∧
    (∀ (sLaw pkLaw uLaw rlkLaw : PMF (Negacyclic ℤ 2)),
      indCPADAdvantage (ckksAdditiveScheme P_n0 Finset.univ sLaw pkLaw uLaw law2 rlkLaw)
        (ckksAdditiveFullCoalitionDistinguisher P_n0 Finset.univ x₀ x₁ 0) = 1) ∧
    (∀ (sLaw pkLaw uLaw eLaw rlkLaw : PMF (Negacyclic ℤ 2)) A (q_D : ℕ), DecQueryBounded A q_D →
      indCPADAdvantage (ckksAdditiveScheme P_q1 {0} sLaw pkLaw uLaw eLaw rlkLaw) A ≤
        indCPADSimAdvantage (ckksAdditiveScheme P_q1 {0} sLaw pkLaw uLaw eLaw rlkLaw)
          (ckksAdditiveIdealDec P_q1 {0}) A + 0) := by
  intro P_d0 P_n0 P_q1 x₀ x₁ law0 law2
  have hlaw0 : ∀ p ∈ law0.support, ∀ l : Fin 0, |p.coeffs l| ≤ (1 : ℤ) := fun _ _ l => l.elim0
  have hlaw2 : ∀ p ∈ law2.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  refine ⟨fun A q_D hA => by
      simpa only [zero_mul, Nat.cast_zero, zero_div, mul_zero] using
        indCPADAdvantage_ckksAdditiveScheme_le P_d0 {0} (by decide) law0 law0 law0 law0 law0
          (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0)
          A hA,
    fun sLaw pkLaw uLaw rlkLaw =>
      indCPADAdvantage_ckksAdditive_fullCoalition_eq_one P_n0 Finset.univ rfl
        sLaw pkLaw uLaw law2 rlkLaw (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) hlaw2 x₀ x₁ 0 (by decide),
    fun sLaw pkLaw uLaw eLaw rlkLaw A q_D hA => by
      simpa only [P_q1, mul_zero, Nat.cast_zero, zero_div] using
        indCPADAdvantage_ckksAdditiveScheme_le P_q1 {0} (by decide) sLaw pkLaw uLaw eLaw rlkLaw
          (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (fun h => absurd rfl h) A hA⟩

end Cslib.Crypto.RLWE.ThresholdFHE
