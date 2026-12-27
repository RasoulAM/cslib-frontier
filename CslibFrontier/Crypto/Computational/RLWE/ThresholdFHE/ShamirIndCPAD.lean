/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Shared Shamir Threshold `IND-CPA^D` Simulation and Separation Helpers

Provides scheme-agnostic statistical-simulation and threshold-necessity building blocks shared by
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBGVIndCPAD.lean`,
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirBFVIndCPAD.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirCKKSIndCPAD.lean`. Background: Shamir
secret sharing [Shamir1979], integer Lagrange denominator clearing [Shoup2000Threshold],
threshold FHE decryption via noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
and `IND-CPA^D` security [LiMicciancio2021].

1. **Single-honest-party scaled Shamir flooding** (`closeTo_shamirFlood_of_eq`,
   `lagrangeQuot_coeff_bound_le`): shifts a single honest pivot coin `e_sm h` (`h ∈ S \ C`) by
   `lagrangeQuot n S h • e` to absorb `(n!) ^ 2 • (scale • e)` for any integer scaling factor
   `scale : ℤ` and post-processing map `embed`, yielding `CloseTo` distance
   `d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)` and its pivot-free `(n!) ^ 2` bound.
2. **Shared RLWE key/op types and option-gated `IND-CPA^D` simulation adapter**
   (`ShamirRLWEPublicKey`, `ShamirRLWEOp`, `indCPADAdvantage_option_le`): factors the shared
   corrupt-shares-plus-relinearization-key view and `{add, neg, mul}` operation type for BFV/BGV,
   and lifts per-key, per-encryption, per-evaluation, and per-decryption invariants directly into
   `indCPADAdvantage_le_sim_add_two_mul`.
3. **Qualified-coalition threshold-necessity distinguisher** (`shamirCoalitionDistinguisher`,
   `decQueryBounded_shamirCoalitionDistinguisher`, `indCPADAdvantage_shamirCoalition_eq_one`):
   reconstructs `n! • s` from exposed shares when `k + 1 ≤ C.card` and distinguishes distinct
   challenge plaintexts with exact advantage `1` in `0` decryption queries.

## Scope

* These lemmas factor common statistical-simulation and coalition-separation steps across the
  Shamir threshold BGV, BFV, and CKKS modules; they do not by themselves establish end-to-end
  computational `IND-CPA^D` security.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.ShamirRLWEPublicKey`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ShamirRLWEOp`: shared public key view and leveled `{add, neg,
  mul}` operation type for Shamir threshold BFV and BGV.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirCoalitionDistinguisher`: scheme-agnostic `0`-query
  distinguisher reconstructing `n! • s` from exposed corrupt Shamir shares.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_shamirFlood_of_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.lagrangeQuot_coeff_bound_le`: single-honest-party
  `scale`-scaled Shamir flooding simulation and its `(n!) ^ 2` numerator bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_option_le`: `Option`-gated `IND-CPA^D`
  statistical-simulation reduction wrapper.
* `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_shamirCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_shamirCoalition_eq_one`: `0`-query bound and
  exact advantage `1` for qualified corrupt coalitions.

## References

Background references only.

* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-- Single-honest-party `scale`-scaled Shamir flooding: for any honest participant `h ∈ S \ C`,
shifting `e_sm h` by `lagrangeQuot n S h • e` absorbs `(n!) ^ 2 • (scale • e)` while leaving all
other coins (including corrupt coins on `C ∩ S`) unchanged, yielding `CloseTo` distance
`d * |lagrangeQuot n S h| * B_e / (2 * B_sm + 1)`. -/
theorem closeTo_shamirFlood_of_eq {d n B_e B_sm : ℕ} {α : Type*}
    (S C : Finset (Fin n)) (h : Fin n) (hhS : h ∈ S) (hhC : h ∉ C)
    (scale : ℤ) (m e : Negacyclic ℤ d) (he : ∀ l : Fin d, |e.coeffs l| ≤ (B_e : ℤ))
    (f : (Fin n → Negacyclic ℤ d) → α) (embed : Negacyclic ℤ d → α)
    (hreal : ∀ e_sm ∈ (piFintype fun _ : Fin n => polyUniformPMF d B_sm).support,
      f e_sm = embed (((Nat.factorial n ^ 2 : ℕ) : ℤ) • (m + scale • e) -
        scale • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i)) :
    CloseTo ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (f e_sm, fun i : ↥(C ∩ S) => e_sm i.val))
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (embed (((Nat.factorial n ^ 2 : ℕ) : ℤ) • m -
          scale • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i),
          fun i : ↥(C ∩ S) => e_sm i.val))
      ((((d * (lagrangeQuot n S h).natAbs * B_e : ℕ) : ℝ≥0) /
        (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  set X : Negacyclic ℤ d := lagrangeQuot n S h • e
  have hX : ∀ l, |X.coeffs l| ≤ (((lagrangeQuot n S h).natAbs * B_e : ℕ) : ℤ) := fun l => by
    simpa only [X, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs,
      Nat.cast_mul] using mul_le_mul_of_nonneg_left (he l) (Nat.cast_nonneg _)
  let I : (Fin n → Negacyclic ℤ d) → α × ((i : ↥(C ∩ S)) → Negacyclic ℤ d) :=
    fun e_sm => (embed (((Nat.factorial n ^ 2 : ℕ) : ℤ) • m -
      scale • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i), fun i => e_sm i.val)
  have hmap : ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
      (f e_sm, fun i : ↥(C ∩ S) => e_sm i.val)) =
      (piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        I (Function.update e_sm h (e_sm h - X)) := by
    refine PMF.map_congr_on_support _ _ _ fun e_sm hsm => Prod.ext ?_ (funext fun i => ?_)
    · rw [hreal e_sm hsm]
      refine congrArg embed ?_
      rw [← Finset.add_sum_erase S _ hhS, ← Finset.add_sum_erase S _ hhS]
      have herase : ∑ x ∈ S.erase h, ThresholdRSA.lagrangeInt n S x •
          Function.update e_sm h (e_sm h - X) x =
          ∑ x ∈ S.erase h, ThresholdRSA.lagrangeInt n S x • e_sm x :=
        Finset.sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
      dsimp only [X]
      rw [Function.update_self, smul_sub, smul_smul (ThresholdRSA.lagrangeInt n S h),
        lagrangeInt_mul_lagrangeQuot, herase]
      simp only [smul_add, smul_sub, smul_comm scale ((Nat.factorial n : ℤ) ^ 2)]
      push_cast
      abel_nf
    · have hne : i.val ≠ h := fun heq => hhC (heq ▸ (Finset.mem_inter.mp i.property).1)
      change e_sm i.val = Function.update e_sm h (e_sm h - X) i.val
      rw [Function.update_of_ne hne]
  rw [hmap]
  simpa only [_root_.PMF.map_comp, Function.comp_def, mul_assoc] using
    (piFintype_polyUniformPMF_update_sub_closeTo h X hX).map I

/-- Pivot-free `(n!) ^ 2` bound for the numerator of `closeTo_shamirFlood_of_eq`. -/
theorem lagrangeQuot_coeff_bound_le {d n B : ℕ} (S : Finset (Fin n)) (h : Fin n) :
    d * (lagrangeQuot n S h).natAbs * B ≤ d * Nat.factorial n ^ 2 * B := by
  have hq_le : (lagrangeQuot n S h).natAbs ≤ Nat.factorial n ^ 2 := by
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
    exact_mod_cast abs_lagrangeQuot_le n S h
  exact Nat.mul_le_mul_right B (Nat.mul_le_mul_left d hq_le)

/-- Public key view exposed to corrupt coalition `C`: corrupt Shamir shares and the
relinearization key for `s ^ 2 → s`. -/
structure ShamirRLWEPublicKey (d q ksLen : ℕ) {n : ℕ} (C : Finset (Fin n)) where
  /-- Secret shares of the corrupt coalition `C`. -/
  corruptShares : (i : C) → Negacyclic (ZMod q) d
  /-- Relinearization key switching `s ^ 2` to `s`. -/
  rlk : KeySwitchKey d q ksLen

/-- Homomorphic operations supported by the leveled Shamir threshold BFV and BGV schemes. -/
inductive ShamirRLWEOp : Type
  /-- Homomorphic addition of two ciphertexts. -/
  | add
  /-- Homomorphic negation of a ciphertext. -/
  | neg
  /-- Relinearized homomorphic multiplication. -/
  | mul

/-- `Option`-gated `IND-CPA^D` statistical-simulation reduction wrapper lifting scheme-specific
key, encryption, evaluation, and decryption invariants directly into
`indCPADAdvantage_le_sim_add_two_mul`. -/
theorem indCPADAdvantage_option_le {Msg Ct PK SK Op Out : Type} [DecidableEq Msg]
    (scheme : ApproxHEScheme (Option Msg) (Option Ct) PK SK Op Out)
    (idealDec : PK → Option Msg → PMF Out)
    (ValidKeys : PK → SK → Prop)
    (ValidPair : SK → Option Msg → Option Ct → Prop)
    (errBd : Msg → ℕ) (K B_max : ℕ) (D : ℝ≥0)
    (hkeyGen : ∀ kp ∈ scheme.keyGen.support, ValidKeys kp.pk kp.sk)
    (hnone_pair : ∀ sk, ValidPair sk none none)
    (hsome_none : ∀ sk x, ¬ ValidPair sk (some x) none)
    (hnone_some : ∀ sk c, ¬ ValidPair sk none (some c))
    (henc_none : ∀ pk sk, scheme.enc pk sk none = PMF.pure none)
    (henc_some : ∀ pk sk x ct, ValidKeys pk sk → ct ∈ (scheme.enc pk sk (some x)).support →
      ValidPair sk (some x) ct)
    (heval : ∀ pk sk op ms cts, ValidKeys pk sk → List.Forall₂ (ValidPair sk) ms cts →
      ValidPair sk (scheme.evalPlain op ms) (scheme.evalCt pk op cts))
    (hdec_none : ∀ pk sk, CloseTo (scheme.dec sk none) (idealDec pk none) 0)
    (hdec_some : ∀ pk sk x c, ValidKeys pk sk → ValidPair sk (some x) (some c) →
      CloseTo (scheme.dec sk (some c)) (idealDec pk (some x))
        ((((K * errBd x : ℕ) : ℝ≥0) / D : ℝ≥0)))
    (hmax : ∀ x : Msg, errBd x ≤ B_max)
    (A : INDCPADAdversary (Option Msg) (Option Ct) PK Op Out)
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage scheme A ≤
      indCPADSimAdvantage scheme idealDec A +
        2 * (q_D : ℝ≥0) * ((((K * B_max : ℕ) : ℝ≥0) / D : ℝ≥0)) := by
  let Inv : PK → SK → Bool → INDCPADState (Option Msg) (Option Ct) → Prop :=
    fun pk sk b st => ValidKeys pk sk ∧
      ∀ entry ∈ st.entries, ValidPair sk (if b then entry.msg1 else entry.msg0) entry.ct
  refine indCPADAdvantage_le_sim_add_two_mul scheme idealDec Inv _ ?_ A hq
  refine ⟨fun _ kp hkp => ⟨hkeyGen kp hkp, fun _ hm => by simp at hm⟩,
    fun b kp _ st m₀ m₁ ct hst hct => ?_,
    fun b kp _ st op idxs es hst hmap => ?_,
    fun b kp _ st idx entry hst hidx heq => ?_⟩
  · refine ⟨hst.1, fun entry hmem => (List.mem_append.mp hmem).elim (hst.2 entry) fun hm => ?_⟩
    rw [List.mem_singleton.mp hm]
    match h0 : (if b then m₁ else m₀) with
    | none =>
      rw [h0, henc_none] at hct
      exact (PMF.mem_support_pure_iff _ _).mp hct ▸ hnone_pair kp.sk
    | some x =>
      rw [h0] at hct
      exact henc_some kp.pk kp.sk x ct hst.1 hct
  · refine ⟨hst.1, fun entry hmem => (List.mem_append.mp hmem).elim (hst.2 entry) fun hm => ?_⟩
    rw [List.mem_singleton.mp hm]
    rw [show (if b then scheme.evalPlain op (es.map INDCPADEntry.msg1)
        else scheme.evalPlain op (es.map INDCPADEntry.msg0)) =
        scheme.evalPlain op (es.map fun e => if b then e.msg1 else e.msg0) by cases b <;> rfl]
    exact heval kp.pk kp.sk op _ _ hst.1 (List.forall₂_map_left_iff.mpr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he =>
        hst.2 e (mem_of_mapM_getElem? hmap e he))))
  · have hvp := hst.2 entry (List.mem_of_getElem? hidx)
    rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]] at hvp
    match hm : entry.msg0, hc : entry.ct with
    | none, none => exact (hdec_none kp.pk kp.sk).mono zero_le
    | some x, none => exact absurd (hm ▸ hc ▸ hvp) (hsome_none kp.sk x)
    | none, some c => exact absurd (hm ▸ hc ▸ hvp) (hnone_some kp.sk c)
    | some x, some c =>
      refine (hdec_some kp.pk kp.sk x c hst.1 (hm ▸ hc ▸ hvp)).mono
        (ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right ?_ zero_le))
      exact_mod_cast Nat.mul_le_mul_left K (hmax x)

/-- Scheme-agnostic `0`-decryption-query distinguisher for a qualified corrupt coalition `C`:
reconstructs `n! • s` from the exposed corrupt shares, queries `Enc(x₀, x₁)`, applies `decFn` to
the `n!`-scaled phase, and checks equality with `target`. -/
@[expose] def shamirCoalitionDistinguisher {d q n : ℕ} {Msg PK Op Out M : Type} [DecidableEq M]
    (C : Finset (Fin n)) (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (x₀ x₁ : Msg) (target : M) :
    INDCPADAdversary (Option Msg) (Option (ℕ × Ciphertext d q)) PK Op Out :=
  fun pk => do
    let ct ← ProbOracleComp.query (INDCPADQuery.enc (some x₀) (some x₁))
    return match ct with
      | some (_, c) =>
          let ph := (Nat.factorial n : ZMod q) • c.body - c.mask *
            ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) • getShares pk i
          decide (decFn ph = target)
      | none => false

/-- `shamirCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_shamirCoalitionDistinguisher {d q n : ℕ} {Msg PK Op Out M : Type}
    [DecidableEq M] (C : Finset (Fin n)) (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (x₀ x₁ : Msg) (target : M) :
    DecQueryBounded (shamirCoalitionDistinguisher C getShares decFn x₀ x₁ target :
      INDCPADAdversary (Option Msg) (Option (ℕ × Ciphertext d q)) PK Op Out) 0 := fun _ => by
  unfold shamirCoalitionDistinguisher
  simpa only [decQueryCost_enc, add_zero] using
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Qualified-coalition threshold-necessity bound: when `k + 1 ≤ C.card` and `getMsg x₀ ≠
getMsg x₁`, `shamirCoalitionDistinguisher` wins `IND-CPA^D` with exact advantage `1` in `0`
decryption queries. -/
theorem indCPADAdvantage_shamirCoalition_eq_one {d q k n : ℕ} [Fact q.Prime]
    {Msg PK Op Out M : Type} [DecidableEq Msg] [DecidableEq M]
    (hkn : k < n) (hnq : n < q) (C : Finset (Fin n)) (hC : k + 1 ≤ C.card)
    (scheme : ApproxHEScheme (Option Msg) (Option (ℕ × Ciphertext d q)) PK
      (Negacyclic ℤ d × (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))) Op Out)
    (getShares : PK → (i : C) → Negacyclic (ZMod q) d)
    (decFn : Negacyclic (ZMod q) d → M) (getMsg : Msg → M)
    (x₀ x₁ : Msg) (hne : getMsg x₀ ≠ getMsg x₁)
    (hshares : ∀ kp ∈ scheme.keyGen.support,
      getShares kp.pk = fun i : C => shamirShare hkn hnq kp.sk.2 (castPoly kp.sk.1) i.val)
    (henc : ∀ kp ∈ scheme.keyGen.support, ∀ x, (x = x₀ ∨ x = x₁) →
      ∀ ct ∈ (scheme.enc kp.pk kp.sk (some x)).support, ∃ b₀ c, ct = some (b₀, c) ∧
        decFn ((Nat.factorial n : ZMod q) • c.body -
          c.mask * ((Nat.factorial n : ZMod q) • castPoly kp.sk.1)) = getMsg x) :
    indCPADAdvantage scheme
      (shamirCoalitionDistinguisher C getShares decFn x₀ x₁ (getMsg x₁)) = 1 := by
  have hreal (b : Bool) :
      indCPADRealGame scheme b
        (shamirCoalitionDistinguisher C getShares decFn x₀ x₁ (getMsg x₁)) = PMF.pure b := by
    let x := if b then x₁ else x₀
    have hsome : (if b then some x₁ else some x₀) = some x := by cases b <;> rfl
    have hxmem : x = x₀ ∨ x = x₁ := by cases b <;> simp [x]
    unfold indCPADRealGame shamirCoalitionDistinguisher
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle, hsome, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_).trans (PMF.bind_const _ _)
    obtain ⟨b₀, c, rfl, hdec⟩ := henc kp hkp x hxmem ct hct
    have hrec : ∑ i : C, (ThresholdRSA.lagrangeInt n C i.val : ZMod q) • getShares kp.pk i =
        (Nat.factorial n : ZMod q) • castPoly kp.sk.1 := by
      rw [hshares kp hkp]
      exact (Finset.sum_coe_sort C fun i => (ThresholdRSA.lagrangeInt n C i : ZMod q) •
        shamirShare hkn hnq kp.sk.2 (castPoly kp.sk.1) i).trans
        (sum_lagrangeInt_smul_shamirShare hkn hnq kp.sk.2 (castPoly kp.sk.1) C hC)
    refine congrArg PMF.pure ?_
    rw [hrec]
    dsimp only
    rw [hdec]
    cases b <;> simp [x, hne]
  rw [indCPADAdvantage, hreal false, hreal true]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
