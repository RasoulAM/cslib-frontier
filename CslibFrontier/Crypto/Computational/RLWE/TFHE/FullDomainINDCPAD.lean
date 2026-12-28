/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Slack `IND-CPA^D = IND-CPA` Equivalence for Full-Domain TFHE

Formalizes the single-key arbitrary-depth full-domain programmable-bootstrapping TFHE scheme over
`ZMod p` (reusing `FullDomainTFHEParams`, `TFHEFullDomainOp`, `tfheFullDomainEvalPlain`,
`fullDomainTFHEEvalCt`, `ValidFullDomainTFHEKeys`, `ValidFullDomainTFHEPair`, and
`validFullDomainTFHEPair_eval` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/FullDomain.lean`
and `circuitBootKeyLaw` and `lweKskLaw` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrapNoise.lean`), proves exact
zero-slack `IND-CPA^D = IND-CPA` game-law equivalence for arbitrary (even unbounded) adversaries
and arbitrary circuit depth, and proves an exact `Adv = 1` 1-decryption-query necessity attack
when un-bootstrapped LWE addition is permitted without a refresh budget.

1. **Single-key full-domain TFHE scheme** (`FullDomainTFHEPublicKey`, `fullDomainTFHEKeyGen`,
   `fullDomainTFHEScheme`): samples a uniform binary secret `sIn`, RLWE secret `S`, and fresh
   uniform-mask `cbk` and `ksk` via `circuitBootKeyLaw` and `lweKskLaw`, and decodes `some ct` via
   exact `ZMod.modulusSwitch p`.
2. **Zero-slack `IND-CPA^D = IND-CPA` equivalence** (`ValidFullDomainTFHEState`,
   `fullDomainTFHE_indCPADSmudgingContract`, `indCPADRealGame_fullDomainTFHE_eq_indCPAGame`,
   `indCPADAdvantage_fullDomainTFHE_eq_indCPAAdvantage`,
   `indCPADGuessGame_fullDomainTFHE_eq_indCPAGuessGame`): uses the budget implied by
   `P.pbsFlatBudget` (and subsingleton collapse when `p = 1`, guarding the four remaining
   law-support bounds on `p ≠ 1 →`, weakening `encErrLaw` to `P.maxErrBd`, guarding
   `pfksBodyErrLaw`'s mask-key bound on `n_lwe ≠ 0 →`, and omitting `sRLWELaw` and
   `pfksMaskErrLaw` bounds entirely) to prove exact `δ = 0` equality between real `IND-CPA^D` and
   passive `IND-CPA` via `toPassiveAdversary` with no `DecQueryBounded` assumption.
3. **Necessity via unguarded `rawAdd`** (`FullDomainUnguardedOp`,
   `fullDomainUnguardedEvalPlain`, `fullDomainUnguardedEvalCt`, `fullDomainTFHEUnguardedScheme`,
   `fullDomainTFHEAddWrapAttackAdv`, `decQueryBounded_fullDomainTFHEAddWrapAttackAdv`,
   `indCPADAdvantage_fullDomainTFHEUnguarded_eq_one`): adding raw un-bootstrapped LWE addition
   lets a `1`-decryption-query adversary wrap `Enc(0) + Enc(0)` vs `Enc(1) + Enc(1)` across the
   `ZMod 2` rounding boundary and achieve exact advantage `1` even when every fresh ciphertext
   decrypts cleanly.

## Scope

* All game-law equalities reduce adaptive `IND-CPA^D` to passive `IND-CPA` with slack `δ = 0` for
  arbitrary (even unbounded) `ProbOracleComp` adversaries and arbitrary homomorphic circuit depth;
  no `IsOraclePPT` witness for `toPassiveAdversary`, no passive RLWE / circular-security reduction
  for `cbk` and `ksk`, and no runtime cost certificate are proved here.
* `fullDomainTFHEScheme` inherits `Odd q`, `0 < d`, and `0 < p` from `FullDomainTFHEParams`; no
  primality assumption on `q` is required. When `p = 1`, `ZMod 1` collapses to a subsingleton and
  all four remaining law-support hypotheses (`encErrLaw` bounded by `P.maxErrBd`, `bkErrLaw`,
  `pfksBodyErrLaw` with `n_lwe ≠ 0 →` on `maskKeys`, and `kskErrLaw`) are guarded by `p ≠ 1 →`.
  Neither `sRLWELaw` nor `pfksMaskErrLaw` requires any bound because `rgswCMux` on zero-mask test
  polynomials annihilates `c_bit.maskPart` identically.
* `fullDomainTFHEScheme` exposes the `Option` tag in the clear; `none` maps to `PMF.pure none`
  under both encryption and decryption, and mismatched operation arities return `none`.
* `indCPADAdvantage_fullDomainTFHEUnguarded_eq_one` requires no support bounds on the RLWE secret
  or evaluation-key error laws, only the `ZMod 2` doubling wrap predicates on `encErrLaw.support`;
  it demonstrates why bootstrapping / budget-gating every addition is necessary for zero-slack
  `IND-CPA^D = IND-CPA`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.FullDomainTFHEPublicKey`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainTFHEKeyGen`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainTFHEScheme`: public key record, uniform-mask key generator,
  and `ApproxHEScheme` instance.
* `Cslib.Crypto.RLWE.TFHE.ValidFullDomainTFHEState`: `IND-CPA^D` table invariant with `p = 1`
  subsingleton guard and minimal `bk`/`pfksBody`/`ksk` evaluation-key invariant.
* `Cslib.Crypto.RLWE.TFHE.FullDomainUnguardedOp`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainUnguardedEvalPlain`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainUnguardedEvalCt`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainTFHEUnguardedScheme`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainTFHEAddWrapAttackAdv`: extended op set with un-bootstrapped
  `rawAdd`, unguarded scheme, and `1`-decryption-query wrap-around distinguisher.

## Main results

* `Cslib.Crypto.RLWE.TFHE.fullDomainTFHE_indCPADSmudgingContract`: zero-slack
  `INDCPADSmudgingContract` for `fullDomainTFHEScheme`.
* `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_fullDomainTFHE_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_fullDomainTFHE_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessGame_fullDomainTFHE_eq_indCPAGuessGame`: exact zero-slack
  `IND-CPA^D = IND-CPA` game-law and advantage equalities for all adversaries.
* `Cslib.Crypto.RLWE.TFHE.decQueryBounded_fullDomainTFHEAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_fullDomainTFHEUnguarded_eq_one`: `1`-query bound and
  exact `Adv = 1` break on `fullDomainTFHEUnguardedScheme`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, 3–33, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, 75–92, 2013.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Single-Key Arbitrary-Depth Full-Domain TFHE Scheme -/

/-- Public evaluation key of the single-key full-domain TFHE scheme, holding the
circuit-bootstrapping key `cbk` and LWE key-switching key `ksk`. -/
@[ext]
structure FullDomainTFHEPublicKey {d p q n_lwe : ℕ} (P : FullDomainTFHEParams d p q n_lwe) where
  /-- Circuit-bootstrapping evaluation key. -/
  cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf
  /-- LWE key-switching key from `S.coeffs` back to `binarySecret q sIn`. -/
  ksk : LWEKeySwitchKey d n_lwe q P.ℓKs

/-- Key generator sampling a uniform binary LWE secret `sIn`, RLWE secret `S ← sRLWELaw`, and
fresh uniform-mask evaluation keys `(cbk, ksk)` via `circuitBootKeyLaw` and `lweKskLaw`. -/
@[expose] noncomputable def fullDomainTFHEKeyGen {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ)) :
    PMF (KeyPair (FullDomainTFHEPublicKey P) (Fin n_lwe → Bool)) :=
  have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
  do
    let sIn ← PMF.uniformOfFintype (Fin n_lwe → Bool)
    let S ← sRLWELaw
    let cbk ← circuitBootKeyLaw P.bBr P.bPf (castPoly S) sIn bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    let ksk ← lweKskLaw P.bKs (binarySecret q sIn) (castPoly S).coeffs kskErrLaw
    pure ⟨⟨cbk, ksk⟩, sIn⟩

/-- Single-key arbitrary-depth full-domain TFHE scheme over `Option (ZMod p)` with exact
nearest-integer `ZMod.modulusSwitch p` decryption. -/
@[expose] noncomputable def fullDomainTFHEScheme {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ)) :
    ApproxHEScheme (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (FullDomainTFHEPublicKey P) (Fin n_lwe → Bool) (TFHEFullDomainOp p) (Option (ZMod p)) where
  keyGen := fullDomainTFHEKeyGen P sRLWELaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
  enc := fun _ sIn msg =>
    have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
    match msg with
    | none => PMF.pure none
    | some m => do
        let a ← PMF.uniformOfFintype (Fin n_lwe → ZMod q)
        let e ← encErrLaw
        pure (some (lweEncrypt (binarySecret q sIn) a
          (((m.val * (q / p) : ℕ) : ZMod q) + (e : ZMod q))))
  evalPlain := tfheFullDomainEvalPlain p
  evalCt := fun pk op cts => fullDomainTFHEEvalCt P pk.cbk pk.ksk op cts
  dec := fun sIn ct =>
    match ct with
    | none => PMF.pure none
    | some lct => PMF.pure (some (ZMod.modulusSwitch p (lct.phase (binarySecret q sIn))))

/-! ### 2. Zero-Slack `IND-CPA^D = IND-CPA` Equivalence -/

/-- `IND-CPA^D` state invariant for `fullDomainTFHEScheme`: tracks `isSome` agreement when
`p = 1` (subsingleton plaintext ring) and, when `p ≠ 1`, the minimal key invariant (`bk` RGSW,
`pfksBody` PFKS with `n_lwe ≠ 0 →` on `em1`, and `ksk` LWE KSK — no bound on `S` or `pfksMask`)
plus `ValidFullDomainTFHEPair` on every recorded entry. -/
@[expose] def ValidFullDomainTFHEState {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (pk : FullDomainTFHEPublicKey P) (sIn : Fin n_lwe → Bool) (b : Bool)
    (st : INDCPADState (Option (ZMod p)) (Option (LWECiphertext n_lwe q))) : Prop :=
  (p = 1 → ∀ e ∈ st.entries, (if b then e.msg1 else e.msg0).isSome = e.ct.isSome) ∧
  (p ≠ 1 →
    ValidFullDomainTFHEKeys P pk.cbk pk.ksk sIn ∧
    ∀ e ∈ st.entries, ValidFullDomainTFHEPair P sIn (if b then e.msg1 else e.msg0) e.ct)

private theorem isSome_fullDomainTFHEEvalCt {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf) (ksk : LWEKeySwitchKey d n_lwe q P.ℓKs)
    (op : TFHEFullDomainOp p) (ms : List (Option (ZMod p)))
    (cts : List (Option (LWECiphertext n_lwe q)))
    (h : List.Forall₂ (fun m c => m.isSome = c.isSome) ms cts) :
    (tfheFullDomainEvalPlain p op ms).isSome = (fullDomainTFHEEvalCt P cbk ksk op cts).isSome := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> rfl
  · rename_i a b
    cases a <;> cases b <;> cases op <;> simp_all [tfheFullDomainEvalPlain, fullDomainTFHEEvalCt]
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases op <;>
      simp_all [tfheFullDomainEvalPlain, fullDomainTFHEEvalCt]
  · cases op <;> simp [tfheFullDomainEvalPlain, fullDomainTFHEEvalCt]

private theorem dec_budget_of_pbsFlatBudget {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe) :
    2 * p * P.maxErrBd + 2 * (p - 1) * (q % p) < q := by
  have hflat : p * (1 + n_lwe) * q +
      4 * d * (p * (2 * P.maxErrBd + q % p) + (p - 1) * (q % p)) < 2 * d * q := P.pbsFlatBudget
  have hinner : P.maxErrBd ≤ 2 * P.maxErrBd + q % p := by omega
  have hle : 2 * d * (2 * p * P.maxErrBd + 2 * (p - 1) * (q % p)) ≤
      p * (1 + n_lwe) * q + 4 * d * (p * (2 * P.maxErrBd + q % p) + (p - 1) * (q % p)) := by
    calc 2 * d * (2 * p * P.maxErrBd + 2 * (p - 1) * (q % p))
        = 4 * d * (p * P.maxErrBd + (p - 1) * (q % p)) := by ring
      _ ≤ 4 * d * (p * (2 * P.maxErrBd + q % p) + (p - 1) * (q % p)) := by gcongr
      _ ≤ _ := Nat.le_add_left _ _
  exact Nat.lt_of_mul_lt_mul_left (hle.trans_lt hflat)

private theorem validState_eval_pres {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (pk : FullDomainTFHEPublicKey P) (sIn : Fin n_lwe → Bool) (b : Bool)
    (st : INDCPADState (Option (ZMod p)) (Option (LWECiphertext n_lwe q)))
    (op : TFHEFullDomainOp p) (idxs : List ℕ)
    (es : List (INDCPADEntry (Option (ZMod p)) (Option (LWECiphertext n_lwe q))))
    (hst : ValidFullDomainTFHEState P pk sIn b st)
    (hmap : idxs.mapM (fun i => st.entries[i]?) = some es) :
    ValidFullDomainTFHEState P pk sIn b
      ⟨st.entries ++ [⟨tfheFullDomainEvalPlain p op (es.map INDCPADEntry.msg0),
        tfheFullDomainEvalPlain p op (es.map INDCPADEntry.msg1),
        fullDomainTFHEEvalCt P pk.cbk pk.ksk op (es.map INDCPADEntry.ct)⟩]⟩ := by
  have hmem := mem_of_mapM_getElem? hmap
  have hmsg : (if b then tfheFullDomainEvalPlain p op (es.map INDCPADEntry.msg1)
      else tfheFullDomainEvalPlain p op (es.map INDCPADEntry.msg0)) =
      tfheFullDomainEvalPlain p op (es.map fun e => if b then e.msg1 else e.msg0) := by
    cases b <;> rfl
  refine ⟨fun hp1 e he => ?_, fun hp1 => ⟨(hst.2 hp1).1, fun e he => ?_⟩⟩
  · rcases List.mem_append.mp he with h | h
    · exact hst.1 hp1 e h
    · rw [List.mem_singleton.mp h]
      dsimp only
      rw [hmsg]
      refine isSome_fullDomainTFHEEvalCt P pk.cbk pk.ksk op _ _ ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x hx => hst.1 hp1 x (hmem x hx)
  · rcases List.mem_append.mp he with h | h
    · exact (hst.2 hp1).2 e h
    · rw [List.mem_singleton.mp h]
      dsimp only
      rw [hmsg]
      refine validFullDomainTFHEPair_eval P (hst.2 hp1).1 op _ _ ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x hx => (hst.2 hp1).2 x (hmem x hx)

private theorem validState_dec_close {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (pk : FullDomainTFHEPublicKey P) (sIn : Fin n_lwe → Bool) (b : Bool)
    (st : INDCPADState (Option (ZMod p)) (Option (LWECiphertext n_lwe q)))
    (idx : ℕ) (e : INDCPADEntry (Option (ZMod p)) (Option (LWECiphertext n_lwe q)))
    (hst : ValidFullDomainTFHEState P pk sIn b st)
    (hidx : st.entries[idx]? = some e) (heq : e.msg0 = e.msg1) :
    CloseTo (match e.ct with
      | none => PMF.pure none
      | some lct => PMF.pure (some (ZMod.modulusSwitch p (lct.phase (binarySecret q sIn)))))
      (PMF.pure e.msg0) 0 := by
  have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
  have : NeZero p := ⟨P.hp.ne'⟩
  have hmem := List.mem_of_getElem? hidx
  have hmb : (if b then e.msg1 else e.msg0) = e.msg0 := by cases b <;> simp [heq]
  by_cases hp1 : p = 1
  · have his := hst.1 hp1 e hmem
    rw [hmb] at his
    cases hm : e.msg0 <;> cases hct : e.ct <;> simp only [hm, hct] at his
    · exact CloseTo.refl _
    · simp at his
    · simp at his
    · rename_i m lct
      subst hp1
      have hsub : ZMod.modulusSwitch 1 (lct.phase (binarySecret q sIn)) = m := Subsingleton.elim _ _
      dsimp only
      rw [hsub]
      exact CloseTo.refl _
  · have hpair := (hst.2 hp1).2 e hmem
    rw [hmb] at hpair
    cases hm : e.msg0 <;> cases hct : e.ct <;> simp only [hm, hct] at hpair
    · exact CloseTo.refl _
    · exact hpair.elim
    · exact hpair.elim
    · rename_i m lct
      obtain ⟨err, hph, herr⟩ := hpair
      have hms : ZMod.modulusSwitch p (lct.phase (binarySecret q sIn)) = m := by
        rw [hph, Nat.cast_mul, ← Int.cast_natCast m.val, ← Int.cast_natCast (q / p),
          ← Int.cast_mul, ← Int.cast_add, mul_comm (m.val : ℤ)]
        exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq herr
          (dec_budget_of_pbsFlatBudget P)
      dsimp only
      rw [hms]
      exact CloseTo.refl _

/-- Zero-slack `INDCPADSmudgingContract` for `fullDomainTFHEScheme`. All four remaining
law-support hypotheses are guarded on `p ≠ 1 →` (with `encErrLaw` bounded by `P.maxErrBd` and
`pfksBodyErrLaw`'s mask-key bound guarded on `n_lwe ≠ 0 →`); `sRLWELaw` and `pfksMaskErrLaw` need
no bounds because `rgswCMux` on zero-mask test polynomials annihilates `c_bit.maskPart`. -/
theorem fullDomainTFHE_indCPADSmudgingContract {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (henc : p ≠ 1 → ∀ e ∈ encErrLaw.support, |e| ≤ (P.maxErrBd : ℤ))
    (hbk : p ≠ 1 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpb : p ≠ 1 → ∀ err ∈ pfksBodyErrLaw.support,
      (n_lwe ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : p ≠ 1 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ)) :
    INDCPADSmudgingContract
      (fullDomainTFHEScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw)
      (fun _ => PMF.pure) (ValidFullDomainTFHEState P) 0 where
  init := fun _ kp hkp => by
    refine ⟨fun _ _ h => (by cases h), fun hp1 => ⟨?_, fun _ h => (by cases h)⟩⟩
    have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
    supp_cases hkp [fullDomainTFHEScheme, fullDomainTFHEKeyGen, circuitBootKeyLaw, bkLaw,
      rgswVecLaw, pfksKeyLaw, lweKskLaw]
    rename_i sIn S _ a_br0 a_br1 err_br _ _ _ _ _ a_m1 a_b1 err_b hpbm a_ks err_ks hksm
    have hbr_s := hbk hp1 err_br (by assumption)
    have hpb_s := hpb hp1 err_b hpbm
    exact ⟨S, err_br.1, err_br.2, err_b.1, err_b.2, err_ks,
      fun i => isRGSW_rgswEncrypt P.bBr (castPoly S) (if sIn i then 1 else 0)
        (a_br0 i) (a_br1 i) (err_br.1 i) (err_br.2 i),
      fun i j r => (hbr_s i j r).1, fun i j r => (hbr_s i j r).2,
      ⟨fun i => isKSK_kskEncrypt _ _ _ (a_m1 i) (err_b.1 i), isKSK_kskEncrypt _ _ _ a_b1 err_b.2⟩,
      hpb_s.1, hpb_s.2,
      fun j r => by simp [phase_lweEncrypt], hks hp1 err_ks hksm⟩
  enc := fun b kp _ st m₀ m₁ ct hst hct => by
    have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
    have hnew :
        (p = 1 → (if b then m₁ else m₀).isSome = ct.isSome) ∧
        (p ≠ 1 → ValidFullDomainTFHEPair P kp.sk (if b then m₁ else m₀) ct) := by
      cases hmsg : (if b then m₁ else m₀) with
      | none =>
        simp only [fullDomainTFHEScheme, hmsg, PMF.mem_support_pure_iff] at hct
        subst hct
        exact ⟨fun _ => rfl, fun _ => trivial⟩
      | some m =>
        simp only [fullDomainTFHEScheme, hmsg, Bind.bind, Pure.pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
        obtain ⟨a, -, e, hem, rfl⟩ := hct
        exact ⟨fun _ => rfl, fun hp1 => ⟨e, phase_lweEncrypt _ _ _, henc hp1 e hem⟩⟩
    refine ⟨fun hp1 e he => ?_, fun hp1 => ⟨(hst.2 hp1).1, fun e he => ?_⟩⟩
    · rcases List.mem_append.mp he with h | h
      · exact hst.1 hp1 e h
      · exact (List.mem_singleton.mp h) ▸ hnew.1 hp1
    · rcases List.mem_append.mp he with h | h
      · exact (hst.2 hp1).2 e h
      · exact (List.mem_singleton.mp h) ▸ hnew.2 hp1
  eval := fun b kp _ st op idxs es hst hmap =>
    validState_eval_pres P kp.pk kp.sk b st op idxs es hst hmap
  dec := fun b kp _ st idx e hst hidx heq =>
    validState_dec_close P kp.pk kp.sk b st idx e hst hidx heq

/-- Exact zero-slack `IND-CPA^D = IND-CPA` game-law equality for `fullDomainTFHEScheme`, holding
for every (even unbounded) adversary `A` and arbitrary circuit depth. -/
theorem indCPADRealGame_fullDomainTFHE_eq_indCPAGame {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (henc : p ≠ 1 → ∀ e ∈ encErrLaw.support, |e| ≤ (P.maxErrBd : ℤ))
    (hbk : p ≠ 1 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpb : p ≠ 1 → ∀ err ∈ pfksBodyErrLaw.support,
      (n_lwe ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : p ≠ 1 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ))
    (b : Bool)
    (A : INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (FullDomainTFHEPublicKey P) (TFHEFullDomainOp p) (Option (ZMod p))) :
    let sch := fullDomainTFHEScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw
    indCPADRealGame sch b A =
      indCPAGame sch b (toPassiveAdversary sch.evalPlain (fun _ m => pure m) A) := by
  dsimp only
  have hc := fullDomainTFHE_indCPADSmudgingContract P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw henc hbk hpb hks
  exact (indCPADRealGame_eq_indCPADSimGame_of_zero _ _ _ b hc A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary _ (fun _ m => pure m) b A)

/-- Exact zero-slack two-world `IND-CPA^D = IND-CPA` advantage equality for `fullDomainTFHEScheme`
and every (even unbounded) adversary `A`. -/
theorem indCPADAdvantage_fullDomainTFHE_eq_indCPAAdvantage {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (henc : p ≠ 1 → ∀ e ∈ encErrLaw.support, |e| ≤ (P.maxErrBd : ℤ))
    (hbk : p ≠ 1 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpb : p ≠ 1 → ∀ err ∈ pfksBodyErrLaw.support,
      (n_lwe ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : p ≠ 1 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ))
    (A : INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (FullDomainTFHEPublicKey P) (TFHEFullDomainOp p) (Option (ZMod p))) :
    let sch := fullDomainTFHEScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw
    indCPADAdvantage sch A =
      indCPAAdvantage sch (toPassiveAdversary sch.evalPlain (fun _ m => pure m) A) := by
  dsimp only [indCPADAdvantage, indCPAAdvantage]
  rw [indCPADRealGame_fullDomainTFHE_eq_indCPAGame P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw henc hbk hpb hks false A,
    indCPADRealGame_fullDomainTFHE_eq_indCPAGame P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw henc hbk hpb hks true A]

/-- Exact zero-slack single-world random-bit guessing game equality between `IND-CPA^D` and
passive `IND-CPA` for `fullDomainTFHEScheme`. -/
theorem indCPADGuessGame_fullDomainTFHE_eq_indCPAGuessGame {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (henc : p ≠ 1 → ∀ e ∈ encErrLaw.support, |e| ≤ (P.maxErrBd : ℤ))
    (hbk : p ≠ 1 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ P.brBd ∧ |(err.2 i j).coeffs r| ≤ P.brBd)
    (hpb : p ≠ 1 → ∀ err ∈ pfksBodyErrLaw.support,
      (n_lwe ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd)
    (hks : p ≠ 1 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (P.ksBd : ℤ))
    (A : INDCPADAdversary (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (FullDomainTFHEPublicKey P) (TFHEFullDomainOp p) (Option (ZMod p))) :
    let sch := fullDomainTFHEScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
      pfksBodyErrLaw kskErrLaw
    indCPADGuessGame sch A =
      indCPAGuessGame sch (toPassiveAdversary sch.evalPlain (fun _ m => pure m) A) := by
  dsimp only [indCPADGuessGame, indCPAGuessGame]
  refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
  rw [indCPADRealGame_fullDomainTFHE_eq_indCPAGame P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw henc hbk hpb hks b A]

/-! ### 3. Necessity: `1`-Query `Adv = 1` Unguarded Noise-Wrap Attack -/

/-- Extended full-domain TFHE operation set adding an un-bootstrapped LWE addition `rawAdd`. -/
inductive FullDomainUnguardedOp (p : ℕ) : Type
  /-- Any bootstrapped full-domain TFHE operation from `TFHEFullDomainOp p`. -/
  | base (op : TFHEFullDomainOp p)
  /-- Raw un-bootstrapped LWE ciphertext addition. -/
  | rawAdd

/-- Plaintext semantics of `FullDomainUnguardedOp p`. -/
@[expose] def fullDomainUnguardedEvalPlain (p : ℕ) (op : FullDomainUnguardedOp p)
    (inputs : List (Option (ZMod p))) : Option (ZMod p) :=
  match op, inputs with
  | .base op', ms => tfheFullDomainEvalPlain p op' ms
  | .rawAdd, [some m₁, some m₂] => some (m₁ + m₂)
  | .rawAdd, _ => none

/-- Homomorphic ciphertext evaluation for `FullDomainUnguardedOp p`. -/
@[expose] def fullDomainUnguardedEvalCt {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (cbk : CircuitBootKey n_lwe d q P.ℓBr P.ℓPf) (ksk : LWEKeySwitchKey d n_lwe q P.ℓKs)
    (op : FullDomainUnguardedOp p) (inputs : List (Option (LWECiphertext n_lwe q))) :
    Option (LWECiphertext n_lwe q) :=
  match op, inputs with
  | .base op', cts => fullDomainTFHEEvalCt P cbk ksk op' cts
  | .rawAdd, [some ct₁, some ct₂] => some (ct₁ + ct₂)
  | .rawAdd, _ => none

/-- Unguarded variant of `fullDomainTFHEScheme` exposing un-bootstrapped `rawAdd`. -/
@[expose] noncomputable def fullDomainTFHEUnguardedScheme {d p q n_lwe : ℕ}
    (P : FullDomainTFHEParams d p q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ)) :
    ApproxHEScheme (Option (ZMod p)) (Option (LWECiphertext n_lwe q))
      (FullDomainTFHEPublicKey P) (Fin n_lwe → Bool) (FullDomainUnguardedOp p)
      (Option (ZMod p)) :=
  let base := fullDomainTFHEScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  { keyGen := base.keyGen
    enc := base.enc
    evalPlain := fullDomainUnguardedEvalPlain p
    evalCt := fun pk op cts => fullDomainUnguardedEvalCt P pk.cbk pk.ksk op cts
    dec := base.dec }

/-- `1`-decryption-query `IND-CPA^D` distinguisher for `p = 2`: queries `Enc(some 0, some 1)`,
evaluates `rawAdd` on `[0, 0]` (yielding legal decryption query `some (0 + 0) = some (1 + 1)`),
queries `Dec(1)`, and checks equality with `some 0`. -/
@[expose] def fullDomainTFHEAddWrapAttackAdv {d q n_lwe : ℕ}
    (P : FullDomainTFHEParams d 2 q n_lwe) :
    INDCPADAdversary (Option (ZMod 2)) (Option (LWECiphertext n_lwe q))
      (FullDomainTFHEPublicKey P) (FullDomainUnguardedOp 2) (Option (ZMod 2)) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (some (0 : ZMod 2)) (some (1 : ZMod 2)))
    let _ ← ProbOracleComp.query (INDCPADQuery.eval FullDomainUnguardedOp.rawAdd [0, 0])
    let out ← ProbOracleComp.query (INDCPADQuery.dec 1)
    return decide (out = some (some (0 : ZMod 2)))

/-- `fullDomainTFHEAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_fullDomainTFHEAddWrapAttackAdv {d q n_lwe : ℕ}
    (P : FullDomainTFHEParams d 2 q n_lwe) :
    DecQueryBounded (fullDomainTFHEAddWrapAttackAdv P) 1 := fun _ => by
  unfold fullDomainTFHEAddWrapAttackAdv
  have h1 := ProbOracleComp.isCostBounded_query
    (Query := INDCPADQuery (Option (ZMod 2)) (FullDomainUnguardedOp 2))
    (spec := indCPADSpec (Option (ZMod 2)) (Option (LWECiphertext n_lwe q))
      (FullDomainUnguardedOp 2) (Option (ZMod 2)))
    decQueryCost (INDCPADQuery.enc (some 0) (some 1))
  have h2 := ProbOracleComp.isCostBounded_query
    (Query := INDCPADQuery (Option (ZMod 2)) (FullDomainUnguardedOp 2))
    (spec := indCPADSpec (Option (ZMod 2)) (Option (LWECiphertext n_lwe q))
      (FullDomainUnguardedOp 2) (Option (ZMod 2)))
    decQueryCost (INDCPADQuery.eval FullDomainUnguardedOp.rawAdd [0, 0])
  have h3 := ProbOracleComp.isCostBounded_query
    (Query := INDCPADQuery (Option (ZMod 2)) (FullDomainUnguardedOp 2))
    (spec := indCPADSpec (Option (ZMod 2)) (Option (LWECiphertext n_lwe q))
      (FullDomainUnguardedOp 2) (Option (ZMod 2)))
    decQueryCost (INDCPADQuery.dec 1)
  simpa only [decQueryCost_enc, decQueryCost_eval, decQueryCost_dec, zero_add, add_zero] using
    h1.bind fun _ => h2.bind fun _ => h3.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact `indCPADAdvantage = 1` in `1` decryption query on `fullDomainTFHEUnguardedScheme` when
every supported fresh error wraps `2 * e` to `1` and `2 * (q / 2) + 2 * e` to `0` under
`ZMod.modulusSwitch 2`. Requires no support bounds on the secret or evaluation-key error laws. -/
theorem indCPADAdvantage_fullDomainTFHEUnguarded_eq_one {d q n_lwe : ℕ}
    (P : FullDomainTFHEParams d 2 q n_lwe)
    (sRLWELaw : PMF (Negacyclic ℤ d)) (encErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d) ×
      (Fin n_lwe → Fin P.ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw : PMF ((Fin d → Fin P.ℓPf → Negacyclic ℤ d) ×
      (Fin P.ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin P.ℓKs → ℤ))
    (hwrap0 : ∀ e ∈ encErrLaw.support, ZMod.modulusSwitch 2 ((2 * e : ℤ) : ZMod q) = 1)
    (hwrap1 : ∀ e ∈ encErrLaw.support,
      ZMod.modulusSwitch 2 ((2 * ((q / 2 : ℕ) : ℤ) + 2 * e : ℤ) : ZMod q) = 0) :
    indCPADAdvantage
      (fullDomainTFHEUnguardedScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw kskErrLaw)
      (fullDomainTFHEAddWrapAttackAdv P) = 1 := by
  have : NeZero q := ⟨P.hq_odd.pos.ne'⟩
  have hreal (b : Bool) :
      indCPADRealGame
        (fullDomainTFHEUnguardedScheme P sRLWELaw encErrLaw bkErrLaw pfksMaskErrLaw
          pfksBodyErrLaw kskErrLaw)
        b (fullDomainTFHEAddWrapAttackAdv P) = PMF.pure b := by
    unfold indCPADRealGame fullDomainTFHEAddWrapAttackAdv
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle, fullDomainTFHEUnguardedScheme,
      fullDomainTFHEScheme, fullDomainUnguardedEvalPlain, fullDomainUnguardedEvalCt,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
    have hcase : ∀ (s : Bool) (ct : LWECiphertext n_lwe q) (e : ℤ), e ∈ encErrLaw.support →
        ct.phase (binarySecret q kp.sk) =
          (if s then ((q / 2 : ℕ) : ZMod q) else 0) + (e : ZMod q) →
        decide (ZMod.modulusSwitch 2 ((ct + ct).phase (binarySecret q kp.sk)) = 0) = s := by
      intro s ct e he hph
      rw [LWECiphertext.phase_add, hph]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [show (e : ZMod q) + (e : ZMod q) = ((2 * e : ℤ) : ZMod q) by push_cast; ring,
          hwrap0 e he]
        decide
      · simp only [↓reduceIte]
        rw [show ((q / 2 : ℕ) : ZMod q) + (e : ZMod q) + (((q / 2 : ℕ) : ZMod q) + (e : ZMod q)) =
          ((2 * ((q / 2 : ℕ) : ℤ) + 2 * e : ℤ) : ZMod q) by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
          ring, hwrap1 e he]
        decide
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mapM_cons, List.mapM_nil,
        List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        PMF.pure_bind, ZMod.val_zero, ZMod.val_one, zero_mul, one_mul, Nat.cast_zero, zero_add,
        List.cons_append, List.getElem?_cons_succ] <;>
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans
        (PMF.bind_const _ _)
    · supp_cases hct with ⟨mask, e, he, rfl⟩
      simp only [List.map_cons, List.map_nil, PMF.pure_bind,
        show some ((0 : ZMod 2) + 0) = some ((1 : ZMod 2) + 1) by decide, ↓reduceIte]
      have h := hcase false (lweEncrypt (binarySecret q kp.sk) mask (e : ZMod q)) e he
        (by simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using
          phase_lweEncrypt (binarySecret q kp.sk) mask (e : ZMod q))
      exact congrArg PMF.pure (by simpa only [Option.some.injEq, decide_eq_false_iff_not] using h)
    · supp_cases hct with ⟨mask, e, he, rfl⟩
      simp only [List.map_cons, List.map_nil, PMF.pure_bind,
        show some ((0 : ZMod 2) + 0) = some ((1 : ZMod 2) + 1) by decide, ↓reduceIte]
      have h := hcase true
        (lweEncrypt (binarySecret q kp.sk) mask (((q / 2 : ℕ) : ZMod q) + (e : ZMod q))) e he
        (by simpa only [↓reduceIte] using
          phase_lweEncrypt (binarySecret q kp.sk) mask (((q / 2 : ℕ) : ZMod q) + (e : ZMod q)))
      exact congrArg PMF.pure (by simpa only [Option.some.injEq, decide_eq_true_eq] using h)
  rw [indCPADAdvantage, hreal false, hreal true]
  simp [Game.advantage, Game.succProbability]

/-! ### 4. Closed Non-Vacuity and Boundary Witnesses -/

private def witFDParams (n_lwe : ℕ) (hn : n_lwe ≤ 1) : FullDomainTFHEParams 6 2 (5 ^ 15) n_lwe where
  hd := by decide
  hp := by decide
  hq_odd := Odd.pow (by decide)
  bBr := 1
  ℓBr := 35
  bKs := 1
  ℓKs := 35
  bPf := 1
  ℓPf := 35
  bOut := 1
  ℓOut := 35
  q_le_br := by norm_num
  q_le_ks := by norm_num
  q_le_pf := by norm_num
  q_le_out := by norm_num
  secretSBd := 1
  brBd := 1
  ksBd := 1
  pfBd := 1
  freshErrBd := 1
  signMargin := by
    have : 6 * (4 * pbsNoiseBound 1 6 1 35 1 1 35 1 + 5 ^ 15 % 4) +
        5 ^ 15 * (1 + 1) < 6 * 5 ^ 15 := by norm_num [TFHE.pbsNoiseBound]
    have hmono : pbsNoiseBound n_lwe 6 1 35 1 1 35 1 ≤ pbsNoiseBound 1 6 1 35 1 1 35 1 := by
      simp only [TFHE.pbsNoiseBound]
      gcongr
    nlinarith
  pbsFlatBudget := by
    have htop : 2 * (1 + 1) * 5 ^ 15 +
        4 * 6 * (2 * (2 * max 1 (fullDomainPBSNoiseBound 1 6 1 35 1 1 1 35 1 1 35 1 1 35) +
          5 ^ 15 % 2) + (2 - 1) * (5 ^ 15 % 2)) < 2 * 6 * 5 ^ 15 := by
      norm_num [fullDomainPBSNoiseBound, circuitBootNoiseBound, TFHE.pbsNoiseBound]
    have hmono : fullDomainPBSNoiseBound n_lwe 6 1 35 1 1 1 35 1 1 35 1 1 35 ≤
        fullDomainPBSNoiseBound 1 6 1 35 1 1 1 35 1 1 35 1 1 35 := by
      simp only [fullDomainPBSNoiseBound, circuitBootNoiseBound, TFHE.pbsNoiseBound]
      gcongr
    nlinarith [le_max_left 1 (fullDomainPBSNoiseBound n_lwe 6 1 35 1 1 1 35 1 1 35 1 1 35),
      le_max_right 1 (fullDomainPBSNoiseBound n_lwe 6 1 35 1 1 1 35 1 1 35 1 1 35),
      max_le (le_max_left 1 (fullDomainPBSNoiseBound 1 6 1 35 1 1 1 35 1 1 35 1 1 35))
        (hmono.trans (le_max_right 1 (fullDomainPBSNoiseBound 1 6 1 35 1 1 1 35 1 1 35 1 1 35)))]

private noncomputable def witFDCoin : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map fun b => if b then 1 else -1

private theorem witFDCoin_supp {e : ℤ} (he : e ∈ witFDCoin.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  cases b <;> decide

private noncomputable def witFDSLaw : PMF (Negacyclic ℤ 6) :=
  ThresholdFHE.polyUniformPMF 6 1

private noncomputable def witFDBkLaw (n_lwe : ℕ) :=
  bkErrLawOfCoeff (n := n_lwe) (d := 6) (ℓ := 35) (fun b : Bool => if b then 1 else -1)
    fun _ _ => PMF.uniformOfFintype Bool

private noncomputable def witFDPfksLaw :=
  pfksErrLawOfCoeff (n := 6) (d := 6) (ℓ := 35) (fun b : Bool => if b then 1 else -1)
    fun _ => PMF.uniformOfFintype Bool

private noncomputable def witFDKskLaw : PMF (Fin 6 → Fin 35 → ℤ) :=
  (PMF.pi fun _ : Fin 6 × Fin 35 => PMF.uniformOfFintype Bool).map
    fun ω j r => if ω (j, r) then 1 else -1

private theorem witFDBk_supp {n_lwe : ℕ} {err} (herr : err ∈ (witFDBkLaw n_lwe).support) :
    ∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  intro i j r
  exact ⟨by cases h : ω i ⟨false, j, r⟩ <;> simp [rgswErrPoly₀, h],
    by cases h : ω i ⟨true, j, r⟩ <;> simp [rgswErrPoly₁, h]⟩

private theorem witFDPfks_supp {err} (herr : err ∈ witFDPfksLaw.support) :
    (∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact ⟨fun i j r => by cases h : ω (i.castSucc, j, r) <;> simp [h],
    fun j r => by
      change |if ω (Fin.last 6, j, r) then (1 : ℤ) else -1| ≤ 1
      cases h : ω (Fin.last 6, j, r) <;> simp⟩

private theorem witFDKsk_supp {err} (herr : err ∈ witFDKskLaw.support) :
    ∀ j r, |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact fun j r => by cases h : ω (j, r) <;> simp [h]

-- Witness W1a: Non-prime odd composite `q = 5 ^ 15`, `p = 2, d = 6, n_lwe = 1, b = 1, ℓ = 35`
-- with nonzero `±1` errors: multi-gate `const 1 → bootUnary → bootAdd → bootSub` recovers `0`
-- and yields exact zero-slack `indCPADAdvantage` and `indCPADGuessGame` equalities for every
-- adversary `A` (no query bound).
private example :
    let P := witFDParams 1 (by decide)
    let sch := fullDomainTFHEScheme P witFDSLaw witFDCoin (witFDBkLaw 1)
      witFDPfksLaw witFDPfksLaw witFDKskLaw
    ¬ Nat.Prime (5 ^ 15) ∧
    (∀ kp ∈ sch.keyGen.support,
      ∃ ct, fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk .bootSub
          [fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk (.const 1) [],
           fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk .bootAdd
             [fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk (.const 1) [],
              fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk
                (.bootUnary fun x => if x = 0 then 1 else 0)
                [fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk (.const 1) []]]] = some ct ∧
        sch.dec kp.sk (some ct) = PMF.pure (some 0)) ∧
    (∀ A, indCPADAdvantage sch A =
      indCPAAdvantage sch (toPassiveAdversary sch.evalPlain (fun _ m => pure m) A)) ∧
    (∀ A, indCPADGuessGame sch A =
      indCPAGuessGame sch (toPassiveAdversary sch.evalPlain (fun _ m => pure m) A)) := by
  intro P sch
  have hnot_p : ¬ Nat.Prime (5 ^ 15) := fun hp => by
    have h5 := hp.eq_one_or_self_of_dvd 5 (dvd_pow_self 5 (by decide))
    norm_num at h5
  have henc_w : ∀ e ∈ witFDCoin.support, |e| ≤ (P.maxErrBd : ℤ) := fun _ he =>
    (witFDCoin_supp he).trans (Int.ofNat_le.mpr (le_max_left _ _))
  have hpb_w : ∀ err ∈ witFDPfksLaw.support,
      (1 ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P.pfBd) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ P.pfBd :=
    fun _ herr => ⟨fun _ => (witFDPfks_supp herr).1, (witFDPfks_supp herr).2⟩
  refine ⟨hnot_p, fun kp hkp => ?_,
    indCPADAdvantage_fullDomainTFHE_eq_indCPAAdvantage P witFDSLaw witFDCoin
      (witFDBkLaw 1) witFDPfksLaw witFDPfksLaw witFDKskLaw (fun _ => henc_w)
      (fun _ _ => witFDBk_supp) (fun _ => hpb_w) (fun _ _ => witFDKsk_supp),
    indCPADGuessGame_fullDomainTFHE_eq_indCPAGuessGame P witFDSLaw witFDCoin
      (witFDBkLaw 1) witFDPfksLaw witFDPfksLaw witFDKskLaw (fun _ => henc_w)
      (fun _ _ => witFDBk_supp) (fun _ => hpb_w) (fun _ _ => witFDKsk_supp)⟩
  have hc := fullDomainTFHE_indCPADSmudgingContract P witFDSLaw witFDCoin
    (witFDBkLaw 1) witFDPfksLaw witFDPfksLaw witFDKskLaw (fun _ => henc_w)
    (fun _ _ => witFDBk_supp) (fun _ => hpb_w) (fun _ _ => witFDKsk_supp)
  have hkeys := ((hc.init false kp hkp).2 (by decide)).1
  have h0 := validFullDomainTFHEPair_eval P hkeys (.const 1) [] [] List.Forall₂.nil
  have h1 := validFullDomainTFHEPair_eval P hkeys
    (.bootUnary fun x => if x = 0 then 1 else 0) _ _ (List.Forall₂.cons h0 List.Forall₂.nil)
  have h2 := validFullDomainTFHEPair_eval P hkeys .bootAdd _ _
    (List.Forall₂.cons h0 (List.Forall₂.cons h1 List.Forall₂.nil))
  have h3 := validFullDomainTFHEPair_eval P hkeys .bootSub _ _
    (List.Forall₂.cons h0 (List.Forall₂.cons h2 List.Forall₂.nil))
  cases hc : fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk .bootSub
      [fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk (.const 1) [],
       fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk .bootAdd
         [fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk (.const 1) [],
          fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk
            (.bootUnary fun x => if x = 0 then 1 else 0)
            [fullDomainTFHEEvalCt P kp.pk.cbk kp.pk.ksk (.const 1) []]]] with
  | none => simp only [hc, tfheFullDomainEvalPlain, ValidFullDomainTFHEPair] at h3
  | some ct =>
    have hp : ValidFullDomainTFHEPair P kp.sk (some 0) (some ct) := by
      have hz : (1 - (1 + if (1 : ZMod 2) = 0 then 1 else 0) : ZMod 2) = 0 := by decide
      rw [hc] at h3
      dsimp only [tfheFullDomainEvalPlain] at h3
      rwa [hz] at h3
    refine ⟨ct, rfl, ?_⟩
    have hclose := validState_dec_close P kp.pk kp.sk false ⟨[⟨some 0, some 0, some ct⟩]⟩ 0
      ⟨some 0, some 0, some ct⟩ ⟨fun h => absurd h (by decide), fun _ => ⟨hkeys, fun e he => by
        rw [List.mem_singleton.mp he]
        exact hp⟩⟩ rfl rfl
    exact eq_of_closeTo_zero hclose

-- Witness W2: Exact `Adv = 1` 1-decryption-query unguarded `rawAdd` wrap-around attack at
-- `q = 5 ^ 15` (`5 ^ 15 % 8 = 5`), `p = 2`, `e = (5 ^ 15 + 3) / 8`, verifying clean fresh
-- decryption on every supported draw and `DecQueryBounded ... 1`.
private example :
    let P := witFDParams 1 (by decide)
    let e₀ : ℤ := (5 ^ 15 + 3) / 8
    let encLaw : PMF ℤ := PMF.pure e₀
    let sch := fullDomainTFHEUnguardedScheme P witFDSLaw encLaw (witFDBkLaw 1)
      witFDPfksLaw witFDPfksLaw witFDKskLaw
    (∀ kp ∈ sch.keyGen.support, ∀ m : ZMod 2, ∀ ct ∈ (sch.enc kp.pk kp.sk (some m)).support,
      sch.dec kp.sk ct = PMF.pure (some m)) ∧
    DecQueryBounded (fullDomainTFHEAddWrapAttackAdv P) 1 ∧
    indCPADAdvantage sch (fullDomainTFHEAddWrapAttackAdv P) = 1 := by
  intro P e₀ encLaw sch
  have hwrap0 : ∀ e ∈ encLaw.support, ZMod.modulusSwitch 2 ((2 * e : ℤ) : ZMod (5 ^ 15)) = 1 := by
    intro e he
    rw [(PMF.mem_support_pure_iff _ _).mp he, ZMod.modulusSwitch_intCast (by decide),
      show round (((2 : ℕ) : ℚ) / (5 ^ 15 : ℕ) * (2 * e₀ : ℤ)) = 1 by
        rw [round_eq]
        norm_num [e₀]]
    decide
  have hwrap1 : ∀ e ∈ encLaw.support,
      ZMod.modulusSwitch 2 ((2 * ((5 ^ 15 / 2 : ℕ) : ℤ) + 2 * e : ℤ) : ZMod (5 ^ 15)) = 0 := by
    intro e he
    rw [(PMF.mem_support_pure_iff _ _).mp he, ZMod.modulusSwitch_intCast (by decide),
      show round (((2 : ℕ) : ℚ) / (5 ^ 15 : ℕ) * (2 * ((5 ^ 15 / 2 : ℕ) : ℤ) + 2 * e₀ : ℤ)) = 2 by
        rw [round_eq]
        norm_num [e₀]]
    decide
  refine ⟨fun kp _ m ct hct => ?_, decQueryBounded_fullDomainTFHEAddWrapAttackAdv P,
    indCPADAdvantage_fullDomainTFHEUnguarded_eq_one P witFDSLaw encLaw (witFDBkLaw 1)
      witFDPfksLaw witFDPfksLaw witFDKskLaw hwrap0 hwrap1⟩
  simp only [sch, fullDomainTFHEUnguardedScheme, fullDomainTFHEScheme, encLaw, Bind.bind, Pure.pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨a, -, e, rfl, rfl⟩ := hct
  have hms : ZMod.modulusSwitch 2
      ((lweEncrypt (binarySecret (5 ^ 15) kp.sk) a
        (((m.val * (5 ^ 15 / 2) : ℕ) : ZMod (5 ^ 15)) + (e₀ : ZMod (5 ^ 15)))).phase
        (binarySecret (5 ^ 15) kp.sk)) = m := by
    rw [phase_lweEncrypt, Nat.cast_mul, ← Int.cast_natCast m.val,
      ← Int.cast_natCast (5 ^ 15 / 2), ← Int.cast_mul, ← Int.cast_add, mul_comm (m.val : ℤ)]
    exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq
      (B_e := e₀.toNat) (by norm_num [e₀]) (by norm_num [e₀])
  simp only [sch, fullDomainTFHEUnguardedScheme, fullDomainTFHEScheme, hms]

-- Witness W3: Degenerate boundaries — `p = 1` subsingleton collapse with unbounded error law
-- `PMF.pure 99999999`, `n_lwe = 0` with unbounded `sRLWELaw`, `pfksMaskErrLaw`, and
-- `pfksBodyErrLaw.1`, `freshErrBd = 0` with `±1` `encErrLaw` (covered by `P.maxErrBd`), and
-- `none` arity-mismatch propagation.
private example :
    let P1 : FullDomainTFHEParams 6 1 (5 ^ 15) 1 :=
      { hd := by decide, hp := by decide, hq_odd := Odd.pow (by decide),
        bBr := 1, ℓBr := 35, bKs := 1, ℓKs := 35, bPf := 1, ℓPf := 35, bOut := 1, ℓOut := 35,
        q_le_br := by norm_num, q_le_ks := by norm_num,
        q_le_pf := by norm_num, q_le_out := by norm_num,
        secretSBd := 0, brBd := 0, ksBd := 0, pfBd := 0, freshErrBd := 0,
        signMargin := by norm_num [TFHE.pbsNoiseBound],
        pbsFlatBudget := by
          norm_num [fullDomainPBSNoiseBound, circuitBootNoiseBound, TFHE.pbsNoiseBound] }
    let bigS := PMF.pure (Negacyclic.ofCoeffs (fun _ : Fin 6 => (99999999 : ℤ)))
    let bigPf := PMF.pure ((fun _ _ => Negacyclic.ofCoeffs (fun _ : Fin 6 => (99999999 : ℤ))),
      (fun _ : Fin 35 => (1 : Negacyclic ℤ 6)))
    let sch1 := fullDomainTFHEScheme P1 bigS (PMF.pure 99999999) (witFDBkLaw 1)
      bigPf bigPf witFDKskLaw
    let P0 := witFDParams 0 (by decide)
    let sch0 := fullDomainTFHEScheme P0 bigS witFDCoin (witFDBkLaw 0) bigPf bigPf witFDKskLaw
    let P0f := { P0 with
      freshErrBd := 0
      pbsFlatBudget := by
        have h := P0.pbsFlatBudget
        have hm : max 0 (fullDomainPBSNoiseBound 0 6 P0.bBr P0.ℓBr P0.brBd P0.secretSBd
            P0.bKs P0.ℓKs P0.ksBd P0.bPf P0.ℓPf P0.pfBd P0.bOut P0.ℓOut) ≤
            max P0.freshErrBd (fullDomainPBSNoiseBound 0 6 P0.bBr P0.ℓBr P0.brBd P0.secretSBd
            P0.bKs P0.ℓKs P0.ksBd P0.bPf P0.ℓPf P0.pfBd P0.bOut P0.ℓOut) :=
          max_le_max (Nat.zero_le _) le_rfl
        nlinarith }
    let sch0f := fullDomainTFHEScheme P0f bigS witFDCoin (witFDBkLaw 0) bigPf bigPf witFDKskLaw
    (∀ A, indCPADAdvantage sch1 A =
      indCPAAdvantage sch1 (toPassiveAdversary sch1.evalPlain (fun _ m => pure m) A)) ∧
    (∀ A, indCPADAdvantage sch0f A =
      indCPAAdvantage sch0f (toPassiveAdversary sch0f.evalPlain (fun _ m => pure m) A)) ∧
    (∀ kp ∈ sch0.keyGen.support,
      fullDomainTFHEEvalCt P0 kp.pk.cbk kp.pk.ksk .bootAdd [] = none) := by
  intro P1 bigS bigPf sch1 P0 sch0 P0f sch0f
  have hpb0 : ∀ err ∈ bigPf.support,
      (0 ≠ 0 → ∀ i j r, |(err.1 i j).coeffs r| ≤ P0f.pfBd) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ P0f.pfBd := fun err herr => by
    rw [(PMF.mem_support_pure_iff _ _).mp herr]
    exact ⟨fun h => absurd rfl h, fun j r => by by_cases hr : r.val = 0 <;> simp [P0f, P0,
      witFDParams, Negacyclic.coeffs_one, hr]⟩
  refine ⟨indCPADAdvantage_fullDomainTFHE_eq_indCPAAdvantage P1 bigS
      (PMF.pure 99999999) (witFDBkLaw 1) bigPf bigPf witFDKskLaw
      (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h),
    indCPADAdvantage_fullDomainTFHE_eq_indCPAAdvantage P0f bigS witFDCoin
      (witFDBkLaw 0) bigPf bigPf witFDKskLaw
      (fun _ _ he => (witFDCoin_supp he).trans (Int.ofNat_le.mpr (le_max_of_le_right
        (by norm_num [FullDomainTFHEParams.pbsNoiseBound, P0f, P0, witFDParams,
          fullDomainPBSNoiseBound, circuitBootNoiseBound, TFHE.pbsNoiseBound]))))
      (fun _ _ => witFDBk_supp) (fun _ => hpb0) (fun _ _ => witFDKsk_supp),
    fun _ _ => rfl⟩

end Cslib.Crypto.RLWE.TFHE
