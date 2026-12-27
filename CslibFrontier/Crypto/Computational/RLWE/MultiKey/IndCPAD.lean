/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Simulation
public import CslibFrontier.Init

import CslibFrontier.Tactic.SuppCases

/-!
# Shared Multi-Key RLWE IND-CPA^D Helpers

Scheme-agnostic helpers shared across noise-flooded Multi-Key RLWE `IND-CPA^D` modules
(`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVIndCPAD.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean`). Background: threshold and
multi-key FHE decryption with noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], multi-key relinearization
[ChenChillottiSong2019], and `IND-CPA^D` security [LiMicciancio2021].

1. **Shared public key and ciphertext materialization** (`MKLeveledPublicKey`,
   `materializeMKCiphertext`, `materializeMKCiphertext_eq`): leveled multi-key public/corrupt key
   view shared across
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVIndCPAD.lean`, plus
   `Vector.ofFn`-backed eager materialization of all mask polynomials and the body of an
   `MKCiphertext`.
2. **Support extraction and mapped combined-decryption simulation**
   (`exists_isMKRelinKey_of_mem_support`, `exists_isMKRelinKey_of_mem_support_piFin`,
   `mem_support_mkMultiCombineReal_map`, `closeTo_mkMultiCombineReal_map_of_ne_univ`): extracts
   `IsMKRelinKey` error bounds from `PMF.iid`-backed `mkRelinKeysLaw` supports, unpacks mapped
   `Q = 1` `mkMultiCombineReal` outputs, and lifts `mkMultiCombine_closeTo_of_ne_univ` along any
   output projection.
3. **Generic `Option`-gated `IND-CPA^D` adapter and doubling-loop oracle helpers**
   (`indCPADAdvantage_optionGated_le`, `mkDoubleCt`, `phase_mkDoubleCt`, `mkDoubleLoop`,
   `decQueryBounded_mkDoubleLoopAdv`, `run_mkDoubleLoop_spec`): wraps
   `indCPADAdvantage_le_sim_add_two_mul` for `Option`-gated noise-flooded schemes and factors the
   `k`-fold ciphertext doubling and `eval addOp [i, i]` oracle helpers used by unchecked add-wrap
   attacks.

## Scope

* All definitions and theorems are scheme-agnostic and reuse `MultiKey.Noise`,
  `MultiKey.Simulation`, and `CKKSAndTFHE.INDCPAD` directly without referencing BFV, BGV, or CKKS
  plaintext encodings.
* `indCPADAdvantage_optionGated_le` wraps the concrete statistical-simulation inequality
  `indCPADAdvantage_le_sim_add_two_mul`; it does not prove computational `IND-CPA` security of the
  underlying ideal game.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKLeveledPublicKey`: leveled multi-key public/corrupt key view
  shared by `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVIndCPAD.lean`.
* `Cslib.Crypto.RLWE.MultiKey.materializeMKCiphertext`: `Vector`-backed eager materialization of
  an `MKCiphertext`.
* `Cslib.Crypto.RLWE.MultiKey.mkDoubleCt`: `j`-fold self-addition of an `MKCiphertext`.
* `Cslib.Crypto.RLWE.MultiKey.mkDoubleLoop`: `k`-fold sequential self-addition oracle loop
  querying `eval addOp [i, i]` for `i = 0, …, k - 1`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.materializeMKCiphertext_eq`: extensional identity of
  `materializeMKCiphertext`.
* `Cslib.Crypto.RLWE.MultiKey.exists_isMKRelinKey_of_mem_support`,
  `Cslib.Crypto.RLWE.MultiKey.exists_isMKRelinKey_of_mem_support_piFin`: `IsMKRelinKey` error-bound
  extraction from `mkRelinKeysLaw` supports (single-level and `PMF.piFin` leveled forms).
* `Cslib.Crypto.RLWE.MultiKey.mem_support_mkMultiCombineReal_map`,
  `Cslib.Crypto.RLWE.MultiKey.closeTo_mkMultiCombineReal_map_of_ne_univ`: support unpacking and
  proper-coalition `CloseTo` simulation for mapped `Q = 1` `mkMultiCombineReal`.
* `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_optionGated_le`: generic `Option`-gated `IND-CPA^D`
  statistical-simulation bound.
* `Cslib.Crypto.RLWE.MultiKey.phase_mkDoubleCt`: `2 ^ j` phase scaling for `mkDoubleCt`.
* `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkDoubleLoopAdv`,
  `Cslib.Crypto.RLWE.MultiKey.run_mkDoubleLoop_spec`: `1`-decryption-query bound and `runWith`
  state characterization for `mkDoubleLoop`-based attacks.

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

/-! ### 1. Shared Public Key and Ciphertext Materialization -/

/-- Public key view of a leveled multi-key scheme for corrupt coalition `C`: exposes `C`'s secret
keys and auxiliary randomness alongside per-level CRS vectors and `MKRelinKey`s. -/
structure MKLeveledPublicKey (n d L ksLen : ℕ) (moduli : Fin (L + 1) → ℕ)
    (C : Finset (Fin n)) where
  /-- Secret keys of the corrupt coalition `C`. -/
  corruptKeys : (i : C) → Negacyclic ℤ d
  /-- Relinearization auxiliary randomness of the corrupt coalition `C`. -/
  corruptAux : (i : C) → Negacyclic ℤ d
  /-- First shared CRS vector per level. -/
  crsA : ∀ ℓ : Fin (L + 1), Fin ksLen → Negacyclic (ZMod (moduli ℓ)) d
  /-- Second shared CRS vector per level. -/
  crsA' : ∀ ℓ : Fin (L + 1), Fin ksLen → Negacyclic (ZMod (moduli ℓ)) d
  /-- Per-party non-interactive relinearization keys per level. -/
  rks : ∀ ℓ : Fin (L + 1), Fin n → MKRelinKey d (moduli ℓ) ksLen

/-- Materialize every mask polynomial and the body of an `MKCiphertext` via `Vector.ofFn` and
`materializePoly` so compiled homomorphic evaluation never stacks unmemoized closures. -/
@[expose] def materializeMKCiphertext {n d q : ℕ} (ct : MKCiphertext n d q) :
    MKCiphertext n d q :=
  let ms := Vector.ofFn fun i => materializePoly (ct.masks i)
  ⟨fun i => ms[i], materializePoly ct.body⟩

/-- `materializeMKCiphertext` is extensionally equal to the identity on `MKCiphertext n d q`. -/
theorem materializeMKCiphertext_eq {n d q : ℕ} (ct : MKCiphertext n d q) :
    materializeMKCiphertext ct = ct := by
  cases ct
  simp only [materializeMKCiphertext, materializePoly_eq]
  congr
  funext i
  exact Vector.getElem_ofFn i.isLt

/-! ### 2. Support Extraction and Mapped Combined-Decryption Simulation -/

/-- Any relinearization-key vector in the support of `mkRelinKeysLaw` with `PMF.iid` error laws
bounded by `kskBd` admits error witnesses certifying `IsMKRelinKey η` with all coefficients
bounded by `kskBd`. -/
theorem exists_isMKRelinKey_of_mem_support {n d q b ksLen kskBd : ℕ} (η : ℕ)
    {crsA crsA' : Fin ksLen → Negacyclic (ZMod q) d}
    {s r : Fin n → Negacyclic ℤ d} {errorIntLaw : PMF (Negacyclic ℤ d)}
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (kskBd : ℤ))
    {rks : Fin n → MKRelinKey d q ksLen}
    (hrks : rks ∈ (mkRelinKeysLaw η b crsA crsA' s r
      (PMF.iid (PMF.iid errorIntLaw ksLen) n) (PMF.iid (PMF.iid errorIntLaw ksLen) n)
      (PMF.iid (PMF.iid errorIntLaw ksLen) n)).support) (i : Fin n) :
    ∃ eb ed ef : Fin ksLen → Negacyclic ℤ d,
      IsMKRelinKey η b crsA crsA' (castPoly (s i)) (castPoly (r i)) (rks i) eb ed ef ∧
      (∀ k p, |(eb k).coeffs p| ≤ (kskBd : ℤ)) ∧
      (∀ k p, |(ed k).coeffs p| ≤ (kskBd : ℤ)) ∧
      (∀ k p, |(ef k).coeffs p| ≤ (kskBd : ℤ)) := by
  dsimp only [mkRelinKeysLaw] at hrks
  supp_cases hrks with ⟨eb, heb, ed, hed, ef, hef, heq⟩
  have hbd {M : Fin n → Fin ksLen → Negacyclic ℤ d}
      (hM : M ∈ (PMF.iid (PMF.iid errorIntLaw ksLen) n).support) (k : Fin ksLen) :
      ∀ p, |(M i k).coeffs p| ≤ (kskBd : ℤ) :=
    hksk _ ((PMF.mem_support_iid_iff _ _).mp ((PMF.mem_support_iid_iff _ _).mp hM i) k)
  exact ⟨eb i, ed i, ef i, by
    simpa only [heq] using isMKRelinKey_of_kskEncrypt η b crsA crsA'
      (castPoly (s i)) (castPoly (r i)) (eb i) (ed i) (ef i),
    hbd heb, hbd hed, hbd hef⟩

/-- Leveled variant of `exists_isMKRelinKey_of_mem_support` for a `PMF.piFin` family of
relinearization-key vectors indexed by `ℓ : Fin (L + 1)`. -/
theorem exists_isMKRelinKey_of_mem_support_piFin {n d L b ksLen kskBd : ℕ} (η : ℕ)
    {moduli : Fin (L + 1) → ℕ}
    {crsA crsA' : ∀ ℓ : Fin (L + 1), Fin ksLen → Negacyclic (ZMod (moduli ℓ)) d}
    {s r : Fin n → Negacyclic ℤ d} {errorIntLaw : PMF (Negacyclic ℤ d)}
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (kskBd : ℤ))
    {rks : ∀ ℓ : Fin (L + 1), Fin n → MKRelinKey d (moduli ℓ) ksLen}
    (hrks : rks ∈ (PMF.piFin fun ℓ : Fin (L + 1) =>
      mkRelinKeysLaw η b (crsA ℓ) (crsA' ℓ) s r
        (PMF.iid (PMF.iid errorIntLaw ksLen) n) (PMF.iid (PMF.iid errorIntLaw ksLen) n)
        (PMF.iid (PMF.iid errorIntLaw ksLen) n)).support)
    (ℓ : Fin (L + 1)) (i : Fin n) :
    ∃ eb ed ef : Fin ksLen → Negacyclic ℤ d,
      IsMKRelinKey η b (crsA ℓ) (crsA' ℓ) (castPoly (s i)) (castPoly (r i)) (rks ℓ i) eb ed ef ∧
      (∀ k p, |(eb k).coeffs p| ≤ (kskBd : ℤ)) ∧
      (∀ k p, |(ed k).coeffs p| ≤ (kskBd : ℤ)) ∧
      (∀ k p, |(ef k).coeffs p| ≤ (kskBd : ℤ)) := by
  have hℓ := (PMF.mem_support_map_iff (fun v => v ℓ) _ (rks ℓ)).mpr ⟨rks, hrks, rfl⟩
  rw [PMF.piFin_map_eval] at hℓ
  exact exists_isMKRelinKey_of_mem_support η hksk hℓ i

/-- Any output in the support of a mapped `Q = 1` `mkMultiCombineReal` distribution arises from
a smudging-noise tuple `e_sm` bounded coefficientwise by `B_sm`. -/
theorem mem_support_mkMultiCombineReal_map {n d q η B_sm : ℕ} {Out : Type*}
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d) (C : Finset (Fin n))
    (f : Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d) → Out) {y : Out}
    (hy : y ∈ ((mkMultiCombineReal η B_sm (fun _ : Fin 1 => ct) s C).map
      fun view => f (view 0)).support) :
    ∃ e_sm : Fin n → Negacyclic ℤ d,
      (∀ i p, |(e_sm i).coeffs p| ≤ (B_sm : ℤ)) ∧
      y = f (mkCombine ct fun i => mkPartial η ct i (s i) (e_sm i), fun i => e_sm i.val) := by
  dsimp only [mkMultiCombineReal, PMF.piFin] at hy
  supp_cases hy with ⟨view, hview, rfl⟩
  obtain ⟨_, ⟨e_sm, hsm, rfl⟩, rfl⟩ := hview
  exact ⟨e_sm, fun i p =>
    (mem_support_polyUniformPMF _ _ _).mp ((mem_support_piFintype_iff _ _).mp hsm i) p, rfl⟩

/-- Mapped `Q = 1` proper-coalition `CloseTo` simulation bound for `mkMultiCombineReal` against
`mkMultiCombineSim`. -/
theorem closeTo_mkMultiCombineReal_map_of_ne_univ {n d q η B_sm B_e : ℕ} {Out : Type*}
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hph : ct.phase s = m + castPoly ((η : ℤ) • e))
    (he : ∀ p : Fin d, |e.coeffs p| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (f : Negacyclic (ZMod q) d × ((i : C) → Negacyclic ℤ d) → Out) :
    CloseTo
      ((mkMultiCombineReal η B_sm (fun _ : Fin 1 => ct) s C).map fun view => f (view 0))
      ((mkMultiCombineSim (n := n) (Q := 1) η B_sm (fun _ => m) C).map fun view => f (view 0))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  have hclose := (mkMultiCombine_closeTo_of_ne_univ (n := n) (Q := 1)
    (B_sm := B_sm) η (fun _ => ct) s (fun _ => m) (fun _ => e) (fun _ => B_e)
    (fun _ => hph) (fun _ => he) C hC).map fun view => f (view 0)
  simpa only [_root_.PMF.map_comp, Function.comp_def, Fin.sum_univ_one] using hclose

/-! ### 3. Generic Option-Gated IND-CPA^D Adapter and Doubling-Loop Helpers -/

/-- Generic `Option`-gated `IND-CPA^D` statistical-simulation adapter wrapping
`indCPADAdvantage_le_sim_add_two_mul`. -/
theorem indCPADAdvantage_optionGated_le {Msg Ct PK SK Op Out : Type} [DecidableEq Msg]
    (scheme : ApproxHEScheme (Option Msg) (Option Ct) PK SK Op Out)
    (idealDec : PK → Option Msg → PMF Out)
    (ValidKeys : PK → SK → Prop) (ValidPair : SK → Option Msg → Option Ct → Prop)
    (errBd : Msg → ℕ) (d maxErrBd smudgeBd : ℕ)
    (hkey : ∀ kp ∈ scheme.keyGen.support, ValidKeys kp.pk kp.sk)
    (hnone : ∀ s, ValidPair s none none)
    (hbad_l : ∀ s x, ValidPair s (some x) none → False)
    (hbad_r : ∀ s c, ValidPair s none (some c) → False)
    (henc_none : ∀ pk s, scheme.enc pk s none = PMF.pure none)
    (henc_some : ∀ pk s x ct, ct ∈ (scheme.enc pk s (some x)).support →
      ValidPair s (some x) ct)
    (heval : ∀ pk s op ms cts, ValidKeys pk s → List.Forall₂ (ValidPair s) ms cts →
      ValidPair s (scheme.evalPlain op ms) (scheme.evalCt pk op cts))
    (hdec_none : ∀ pk s, CloseTo (scheme.dec s none) (idealDec pk none) 0)
    (hdec_some : ∀ pk s x c, ValidPair s (some x) (some c) →
      CloseTo (scheme.dec s (some c)) (idealDec pk (some x))
        ((((d * errBd x : ℕ) : ℝ≥0) / (2 * smudgeBd + 1 : ℝ≥0) : ℝ≥0)))
    (herr_le : ∀ x : Msg, errBd x ≤ maxErrBd)
    (A : INDCPADAdversary (Option Msg) (Option Ct) PK Op Out)
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage scheme A ≤
      indCPADSimAdvantage scheme idealDec A +
      2 * (q_D : ℝ≥0) * (((d : ℝ≥0) * maxErrBd) / (2 * smudgeBd + 1 : ℝ≥0)) := by
  let δ : ℝ≥0 := ((d : ℝ≥0) * maxErrBd) / (2 * smudgeBd + 1 : ℝ≥0)
  exact indCPADAdvantage_le_sim_add_two_mul scheme idealDec
    (fun pk s b st => ValidKeys pk s ∧
      ∀ entry ∈ st.entries, ValidPair s (if b then entry.msg1 else entry.msg0) entry.ct) δ
    ⟨fun _ kp hkp => ⟨hkey kp hkp, fun _ hm => by simp at hm⟩,
     fun b kp _ st m₀ m₁ ct hst hct => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         cases hm : (if b then m₁ else m₀) with
         | none =>
           rw [hm, henc_none] at hct
           exact (PMF.mem_support_pure_iff _ _).mp hct ▸ hnone kp.sk
         | some x =>
           rw [hm] at hct
           exact henc_some kp.pk kp.sk x ct hct⟩,
     fun b kp _ st op idxs es hst hmap => ⟨hst.1, fun entry hmem =>
       (List.mem_append.mp hmem).elim (hst.2 entry) fun h => by
         rw [List.mem_singleton.mp h]
         rw [show (if b then scheme.evalPlain op (es.map INDCPADEntry.msg1)
             else scheme.evalPlain op (es.map INDCPADEntry.msg0)) =
             scheme.evalPlain op (es.map fun e => if b then e.msg1 else e.msg0) by
               cases b <;> rfl]
         exact heval kp.pk kp.sk op _ _ hst.1 (List.forall₂_map_left_iff.mpr
           (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he =>
             hst.2 e (mem_of_mapM_getElem? hmap e he))))⟩,
     fun b kp _ st idx entry hst hidx heq => by
       have hvp := hst.2 entry (List.mem_of_getElem? hidx)
       rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]]
         at hvp
       cases hm : entry.msg0 with
       | none =>
         cases hc : entry.ct with
         | none => exact (hdec_none kp.pk kp.sk).mono zero_le
         | some c => exact (hbad_r kp.sk c (hm ▸ hc ▸ hvp)).elim
       | some x =>
         cases hc : entry.ct with
         | none => exact (hbad_l kp.sk x (hm ▸ hc ▸ hvp)).elim
         | some c =>
           exact (hdec_some kp.pk kp.sk x c (hm ▸ hc ▸ hvp)).mono <| ENNReal.coe_le_coe.mpr <| by
             simpa only [δ, Nat.cast_mul] using
               div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ≥0).mpr
                 (Nat.mul_le_mul_left d (herr_le x))) zero_le⟩ A hq

/-- `j`-fold self-addition of a multi-key ciphertext (`ct_0 = ct`, `ct_{j+1} = ct_j + ct_j`). -/
@[expose] def mkDoubleCt {n d q : ℕ} (ct : MKCiphertext n d q) : ℕ → MKCiphertext n d q
  | 0 => ct
  | j + 1 =>
      let prev := mkDoubleCt ct j
      materializeMKCiphertext (prev.add prev)

/-- Phase scaling of `mkDoubleCt`: `(mkDoubleCt ct j).phase s = (2 ^ j : ℕ) • ct.phase s`. -/
theorem phase_mkDoubleCt {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (ct : MKCiphertext n d q) : ∀ j : ℕ, (mkDoubleCt ct j).phase s = (2 ^ j : ℕ) • ct.phase s
  | 0 => by simp [mkDoubleCt]
  | j + 1 => by
    rw [mkDoubleCt, materializeMKCiphertext_eq, MKCiphertext.phase_add, phase_mkDoubleCt s ct j,
      pow_succ, mul_two, add_smul]

/-- `k`-fold sequential self-addition oracle loop querying `eval addOp [i, i]` for
`i = 0, …, k - 1`. -/
@[expose] def mkDoubleLoop {Msg Ct Op Out : Type} (addOp : Op) (k : ℕ) :
    ProbOracleComp (indCPADSpec Msg Ct Op Out) Unit :=
  Nat.rec (motive := fun _ => ProbOracleComp (indCPADSpec Msg Ct Op Out) Unit)
    (pure ())
    (fun i acc => acc.bind fun _ =>
      (ProbOracleComp.query (INDCPADQuery.eval addOp [i, i])).bind fun _ => pure ())
    k

private theorem isCostBounded_mkDoubleLoop {Msg Ct Op Out : Type} (addOp : Op) (k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (mkDoubleLoop (Msg := Msg) (Ct := Ct) (Out := Out) addOp k) 0 := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure () 0
  | succ j ih =>
    exact ih.bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval _ _)).bind fun _ =>
        OracleComp.IsCostBounded.pure () 0

/-- Any adversary querying `Enc(m₀, m₁)`, executing `mkDoubleLoop addOp k`, querying `Dec(k)`,
and applying `decideOut` makes at most `1` decryption query. -/
theorem decQueryBounded_mkDoubleLoopAdv {Msg Ct PK Op Out : Type}
    (m0 m1 : Msg) (addOp : Op) (k : ℕ) (decideOut : Option Out → Bool) :
    DecQueryBounded (fun _ : PK => do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m0 m1)
      let _ ← mkDoubleLoop (Msg := Msg) (Ct := Ct) (Out := Out) addOp k
      let y ← ProbOracleComp.query (INDCPADQuery.dec k)
      return decideOut y) 1 := fun _ => by
  simpa only [decQueryCost_enc, decQueryCost_dec, add_zero, zero_add] using
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc m0 m1)).bind fun _ =>
    (isCostBounded_mkDoubleLoop addOp k).bind fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec k)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Oracle-execution invariant for `mkDoubleLoop`: starting from `[⟨m0, m1, ctSeq 0⟩]`, after `j`
self-additions the state holds `j + 1` entries with entry `i` equal to
`⟨m0, if i = 0 then m1 else m0, ctSeq i⟩`. -/
theorem run_mkDoubleLoop_spec {Msg Ct PK SK Op Out : Type} [DecidableEq Msg]
    (scheme : ApproxHEScheme Msg Ct PK SK Op Out)
    (pk : PK) (sk : SK) (b : Bool) (addOp : Op) (m0 m1 : Msg) (ctSeq : ℕ → Ct)
    (hplain0 : scheme.evalPlain addOp [m0, m0] = m0)
    (hplain1 : scheme.evalPlain addOp [m1, m1] = m0)
    (hct : ∀ j, scheme.evalCt pk addOp [ctSeq j, ctSeq j] = ctSeq (j + 1)) :
    ∀ j : ℕ,
      ∃ st : INDCPADState Msg Ct,
        st.entries.length = j + 1 ∧
        (∀ i ≤ j, st.entries[i]? = some ⟨m0, if i = 0 then m1 else m0, ctSeq i⟩) ∧
        ProbOracleComp.runWith (indCPADOracle scheme pk sk b)
          (mkDoubleLoop (Msg := Msg) (Ct := Ct) (Out := Out) addOp j)
          ⟨[⟨m0, m1, ctSeq 0⟩]⟩ = PMF.pure ((), st)
  | 0 => ⟨⟨[⟨m0, m1, ctSeq 0⟩]⟩, rfl, fun i hi => by
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl, ProbOracleComp.runWith_pure _ _ _⟩
  | j + 1 => by
    obtain ⟨st, hlen, hget, hrun⟩ :=
      run_mkDoubleLoop_spec scheme pk sk b addOp m0 m1 ctSeq hplain0 hplain1 hct j
    have hj := hget j le_rfl
    have hm1 : scheme.evalPlain addOp
        [if j = 0 then m1 else m0, if j = 0 then m1 else m0] = m0 := by
      split_ifs <;> assumption
    refine ⟨⟨st.entries ++ [⟨m0, m0, ctSeq (j + 1)⟩]⟩, by simp [hlen], fun i hi => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · simp [hlen]
      · rw [List.getElem?_append_left (by omega : i < st.entries.length)]
        exact hget i (Nat.lt_succ_iff.mp hlt)
    · change ProbOracleComp.runWith _ (Bind.bind (mkDoubleLoop addOp j) fun _ =>
          Bind.bind (ProbOracleComp.query _) fun _ => pure ()) _ = _
      rw [ProbOracleComp.runWith_bind, hrun]
      simp only [PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, indCPADOracle, List.mapM_cons, List.mapM_nil,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, hj, List.map_cons, List.map_nil,
        hplain0, hm1, hct j]

end Cslib.Crypto.RLWE.MultiKey
