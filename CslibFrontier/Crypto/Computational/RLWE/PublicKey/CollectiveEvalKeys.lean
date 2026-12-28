/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ThresholdFHE
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-Level Collective Evaluation-Key Helpers, 1-Round `AutKey`, and Security Necessity

Provides shared word-level helpers for additive `n`-of-`n` collective key generation, lifts the
algebraic 1-round collective Galois automorphism key generation (`RTG`) of
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean` to a uniform polynomial-time
word-level protocol on top of `CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean`
and `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`, and proves exact `Adv = 1`
necessity breaks (2-round collective relinearization key generation `RKG` lives in
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/CollectiveRKG.lean`; background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [GentryHaleviSmart2012], [LyubashevskyPeikertRegev2010]):

1. **Shared collective word helpers** (`kskEquivPairs`, `sampleUniformKSKWord`,
   `pk_eq_collectivePK`, `sum_sShares_eq`, `ct_add_body_uniform_relabel`,
   `collectivePK_ct_phase_bd`): key-switching key equivalence, approximate uniform key-switching
   key sampler within statistical distance `1 / 2 ^ κ` of
   `(uniformKSK d q ℓ).map (encKeySwitchKeyResidues ∘ kskResidues)`, uniform ciphertext body-shift
   relabeling, and collective public-key phase/noise bounds reused by `CollectiveRKG.lean` (while
   reusing `corruptBodySum`, `combinePKWord`, and `sampleCorruptShares` from
   `CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean`).
2. **1-round collective automorphism key generation (`RTG`)** (`collectiveAutKeyWord`,
   `honestAutAndPK`, `encCorruptAutView`, `passiveCollectiveKeyGenWithAut`,
   `passiveCollectiveWithAut_indCPAOf_of_keyIndistinguishable`, `collective_aut_bgv_decrypt_eq`):
   fail-closed word-level combiner matching `ThresholdFHE.collectiveAutKey`, static-passive
   `(m κ + 1)`-party key generator exposing all `m κ` honestly sampled corrupt parties' secrets,
   public-key errors, and automorphism-key errors alongside `(autk_agg, pk_agg)`, reduction of
   unrestricted `Encryption.INDCPAOf` to single-party `(autk_h, pk_h)` pseudorandomness (via
   `Equiv.prodShear` on `pk` and body-shift relabeling on `autk`, independent of `m κ`) plus
   rank-1 two-sample `DecisionModuleLWEWith`, and collective BGV automorphism with 1-round
   threshold decryption.
3. **Full-coalition and rushing rogue-key necessity (`Adv = 1`)** (`fullCoalitionKeyGen`,
   `fullCoalitionAdv`, `advantage_fullCoalition_eq_one`, `not_indCPAOf_fullCoalition`,
   `rogueKey_collective_evalKeys`, `rogueKey_advantage_eq_one`): proves that both hypotheses of
   the static-passive model are necessary. When zero honest parties remain, an explicit uniform
   strict PPT adversary recovers the aggregate secret from the exposed corrupt view and achieves
   exact `Encryption.advantage = 1` (refuting `Encryption.INDCPAOf`). Under rushing malicious share
   generation, a single corrupt party cancels the honest public-key, automorphism-key, and both
   RKG-round share bodies to install an adversary-chosen secret `s_adv`. Setting `s_adv = 0` yields
   exact `Encryption.advantage = 1` independent of the honest secret, public-key error, and
   encryption mask coins.

## Scope

This module closes the 1-round evaluation-key and security-necessity gap left open in
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean` for additive `n`-of-`n`
sharing (`n = m κ + 1` with `1` honest party and `m κ` static-passive corruptions, covering
`m κ = 0`). Word-level evaluation keys reuse
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`'s
`encKeySwitchKeyResidues` / `kskResidues` representation so they pass directly into
`automorphKeySwitchResidues`.

`passiveCollectiveWithAut_indCPAOf_of_keyIndistinguishable` states an explicit
key-indistinguishability hypothesis for the single-party pair `(autk_h, pk_h)` from
`honestAutAndPK` (independent of `m κ` and all corrupt shares) rather than deriving
automorphism-key pseudorandomness from plain `DecisionModuleLWEWith`. Active malicious
zero-knowledge proofs, adaptive corruption, `t`-of-`n` Shamir evaluation keys,
BFV/CKKS collective evaluation-key decryption wrappers, and `IND-CPA^D` partial-decryption oracles
are outside scope. The BGV decryption theorem weakens `[NeZero t]` to `d ≠ 0 → t ≠ 0`, `hcop` to
`d ≠ 0 → t ≠ 1 → Nat.Coprime k d`, and the gadget bound `hq` to
`d ≠ 0 → t ≠ 1 → n * B_s ≠ 0 → q ≤ 2 ^ (ℓ * b)`, and guards `hu` on `n * B_e ≠ 0 →` and `he₀` on
`n * B_s ≠ 0 →`. The full-coalition and rogue-key breaks guard noise-support bounds on
`(F.η κ : ZMod (F.q κ)) ≠ 0 →` (and zero-factor guards), restrict `hE1_bd` to coordinate `⟨0, hd⟩`,
and `not_indCPAOf_fullCoalition` accepts `κ`-indexed bounds occurring frequently (`∃ᶠ κ in
Filter.atTop`). Word combiner `*_eq` theorems guard `[NeZero q]` as `d ≠ 0 → ℓ ≠ 0 → q ≠ 0`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.kskEquivPairs`,
  `Cslib.Crypto.RLWE.PublicKey.sampleUniformKSKWord`: key-switching key pair-vector equivalence
  and approximate uniform `kskResidues` word sampler.
* `Cslib.Crypto.RLWE.PublicKey.collectiveAutKeyWord`,
  `Cslib.Crypto.RLWE.PublicKey.encCorruptAutView`,
  `Cslib.Crypto.RLWE.PublicKey.honestAutAndPK`,
  `Cslib.Crypto.RLWE.PublicKey.passiveCollectiveKeyGenWithAut`: 1-round collective automorphism
  key combiner, corrupt-view encoding, single-party honest pair, and collective key generator.
* `Cslib.Crypto.RLWE.PublicKey.fullCoalitionKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.fullCoalitionAdv`: zero-honest-party key generator and explicit
  chosen-message distinguishing adversary.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.kskEquivPairs_apply`,
  `Cslib.Crypto.RLWE.PublicKey.kskEquivPairs_symm_apply`,
  `Cslib.Crypto.RLWE.PublicKey.closeTo_sampleUniformKSKWord`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_sampleUniformKSKWord`,
  `Cslib.Crypto.RLWE.PublicKey.pk_eq_collectivePK`,
  `Cslib.Crypto.RLWE.PublicKey.sum_sShares_eq`,
  `Cslib.Crypto.RLWE.PublicKey.ct_add_body_uniform_relabel`,
  `Cslib.Crypto.RLWE.PublicKey.abs_sum_fin_poly_coeffs_le`,
  `Cslib.Crypto.RLWE.PublicKey.sum_fin_eq_zero_of_zero_bound`,
  `Cslib.Crypto.RLWE.PublicKey.keySwitch_zero_secret_phase_bd`,
  `Cslib.Crypto.RLWE.PublicKey.collectivePK_ct_phase_bd`: equivalence interface lemmas, statistical
  closeness, uniform strict PPT realizability, uniform ciphertext body-shift relabeling,
  finite-sum coefficient bounds, zero-secret key-switching phase bound, and collective public-key
  phase/noise bound.
* `Cslib.Crypto.RLWE.PublicKey.collectiveAutKeyWord_nil`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveAutKeyWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_collectiveAutKeyWord`,
  `Cslib.Crypto.RLWE.PublicKey.eval_honestAutAndPK`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_honestAutAndPK`,
  `Cslib.Crypto.RLWE.PublicKey.eval_passiveCollectiveKeyGenWithAut`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_passiveCollectiveKeyGenWithAut`,
  `Cslib.Crypto.RLWE.PublicKey.passiveCollectiveWithAut_indCPAOf_of_keyIndistinguishable`,
  `Cslib.Crypto.RLWE.PublicKey.collective_aut_bgv_decrypt_eq`: correctness, PPT realizability,
  conditional `IND-CPA`, and 1-round threshold BGV decryption for 1-round `AutKey`.
* `Cslib.Crypto.RLWE.PublicKey.eval_fullCoalitionKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_fullCoalitionKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.isPPT_fullCoalitionAdv`,
  `Cslib.Crypto.RLWE.PublicKey.advantage_fullCoalition_eq_one`,
  `Cslib.Crypto.RLWE.PublicKey.not_indCPAOf_fullCoalition`,
  `Cslib.Crypto.RLWE.PublicKey.rogueKey_collective_evalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.rogueKey_advantage_eq_one`: exact `Adv = 1` full-coalition and
  rushing rogue-key breaks.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237, pp. 483–501.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014,
  pp. 1–36.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010, LNCS 6110, pp. 1–23.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Equivalence between `KeySwitchKey d q ℓ` and functions returning `(mask, body)` pairs. -/
@[expose] def kskEquivPairs (d q ℓ : ℕ) :
    KeySwitchKey d q ℓ ≃ (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) where
  toFun ksk j := ((ksk.entries j).mask, (ksk.entries j).body)
  invFun f := ⟨fun j => ⟨(f j).1, (f j).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `kskEquivPairs` extracts `(mask, body)` at each gadget entry. -/
@[simp] theorem kskEquivPairs_apply {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) (j : Fin ℓ) :
    kskEquivPairs d q ℓ ksk j = ((ksk.entries j).mask, (ksk.entries j).body) := rfl

/-- Applying `(kskEquivPairs d q ℓ).symm` constructs a `KeySwitchKey` from `(mask, body)` pairs. -/
@[simp] theorem kskEquivPairs_symm_apply {d q ℓ : ℕ}
    (f : Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) (j : Fin ℓ) :
    ((kskEquivPairs d q ℓ).symm f).entries j = ⟨(f j).1, (f j).2⟩ := rfl

/-! ### Private Helpers -/

private def flatToKSKEquiv (ℓ d q : ℕ) :
    (Fin (2 * ℓ * d) → ZMod q) ≃ KeySwitchKey d q ℓ :=
  let flatPolys : (Fin ((ℓ * 2) * d) → ZMod q) ≃ (Fin (ℓ * 2) → Negacyclic (ZMod q) d) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) Negacyclic.coeffsEquiv.symm))
  ((Equiv.arrowCongr (Fin.castOrderIso (by ring)).toEquiv (Equiv.refl _)).trans
    (flatPolys.trans
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.curry _ _ _).trans
          (Equiv.arrowCongr (Equiv.refl _) (piFinTwoEquiv fun _ => Negacyclic (ZMod q) d)))))).trans
    (kskEquivPairs d q ℓ).symm

private def formatUniformKSKRes (d ℓ : ℕ) (raw : List ℕ) : List (List ℕ × List ℕ) :=
  (List.range ℓ).map fun j =>
    ((raw.drop (2 * j * d)).take d, (raw.drop ((2 * j + 1) * d)).take d)

private def autKeyShareRes (d q η b ℓ k : ℕ) (aVec : List (List ℕ)) (s : List ℕ)
    (eVec : List (List ℕ)) : List (List ℕ × List ℕ) :=
  let k' := (1 - min 1 d) + min (2 * d) (k % (2 * d))
  let sAut := galoisAutomorphResidues d q k' (padResidues d q s)
  (List.range ℓ).map fun j =>
    let aj := padResidues d q (aVec.getD j [])
    (aj, addResidues q (mulAddRes d q η aj s (eVec.getD j []))
      (scaleResidues q (powMod q 2 (j * b)) sAut))

private theorem galoisAutomorphResidues_k' {d q : ℕ} [NeZero q] (k : ℕ) (hk : Odd k)
    (p : Negacyclic (ZMod q) d) :
    galoisAutomorphResidues d q ((1 - min 1 d) + min (2 * d) (k % (2 * d)))
      (polyResidues p.coeffs) = polyResidues (galoisAutomorph k hk p).coeffs := by
  cases d with
  | zero =>
    have h1 := galoisAutomorphResidues_polyResidues 1 odd_one p
    have hz : galoisAutomorph 1 odd_one p = galoisAutomorph k hk p :=
      Negacyclic.ext (funext fun i => i.elim0)
    rw [show (1 - min 1 0) + min (2 * 0) (k % (2 * 0)) = 1 by simp, ← hz]
    exact h1
  | succ d =>
    have hpos : 0 < 2 * (d + 1) := Nat.mul_pos (by decide) (Nat.succ_pos d)
    have hmin1 : min 1 (d + 1) = 1 := Nat.min_eq_left (Nat.succ_pos d)
    have hmin2 : min (2 * (d + 1)) (k % (2 * (d + 1))) = k % (2 * (d + 1)) :=
      Nat.min_eq_right (Nat.mod_lt k hpos).le
    have hk' : Odd (k % (2 * (d + 1))) := by
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (d + 1))]
      exact Nat.odd_iff.mp hk
    rw [hmin1, Nat.sub_self, Nat.zero_add, hmin2,
      galoisAutomorphResidues_polyResidues _ hk',
      galoisAutomorph_congr hk' hk (Nat.mod_mod k (2 * (d + 1)))]

private theorem autKeyShareRes_eq {d q ℓ : ℕ} [NeZero q] (η b k : ℕ) (hk : Odd k)
    (aVec : List (List ℕ)) (s : List ℕ) (eVec : List (List ℕ)) :
    autKeyShareRes d q η b ℓ k aVec s eVec =
      kskResidues (ThresholdFHE.collectiveAutKeyShare (ℓ := ℓ) η b k hk
        (fun j => decodePolyResidues d q (aVec.getD j.val []))
        (decodePolyResidues d q s)
        (fun j => decodePolyResidues d q (eVec.getD j.val []))) := by
  unfold autKeyShareRes kskResidues
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ctResidues,
    ThresholdFHE.collectiveAutKeyShare, Ciphertext.mask_add, Ciphertext.body_add,
    add_zero, keyGenDet, padResidues_eq_polyResidues, galoisAutomorphResidues_k' k hk,
    mulAddRes_eq, scaleResidues_polyResidues, powMod_of_ne_zero (NeZero.ne q),
    ZMod.natCast_mod, addResidues_polyResidues, Nat.cast_pow, Nat.cast_ofNat]
  refine Prod.ext rfl (congrArg polyResidues (funext fun i => ?_))
  simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem sum_list_poly_coeffs_le {α : Type*} {d m B : ℕ} (l : List α)
    (hlen : l.length = m) (f : α → Negacyclic ℤ d)
    (hf : ∀ x ∈ l, ∀ r : Fin d, |(f x).coeffs r| ≤ (B : ℤ)) (r : Fin d) :
    |(l.map f).sum.coeffs r| ≤ ((m * B : ℕ) : ℤ) := by
  subst hlen
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, coeffs_add, Pi.add_apply, List.length_cons,
      Nat.succ_mul, Nat.cast_add]
    exact (abs_add_le _ _).trans ((add_le_add (hf p List.mem_cons_self r)
      (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))).trans_eq (add_comm _ _))

/-! ### 1. Shared Approximate Uniform Key-Switching Key Sampler -/

/-- Sample an approximate uniform key-switching key word encoded by `encKeySwitchKeyResidues`,
drawing `2 * ℓ * d` independent `κ + 2 * ℓ * d + q.size`-bit residues modulo `q`. -/
noncomputable def sampleUniformKSKWord (κ d q ℓ : ℕ) : ProbComp (List Bool) := do
  let raw ← OracleComp.replicate (2 * ℓ * d) (ProbComp.sampleModNat (κ + 2 * ℓ * d + q.size) q)
  return encKeySwitchKeyResidues (formatUniformKSKRes d ℓ raw)

/-- `sampleUniformKSKWord` is within statistical distance `1 / 2 ^ κ` of
`(uniformKSK d q ℓ).map (encKeySwitchKeyResidues ∘ kskResidues)`. -/
theorem closeTo_sampleUniformKSKWord (κ d q ℓ : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (sampleUniformKSKWord κ d q ℓ))
      ((uniformKSK d q ℓ).map (encKeySwitchKeyResidues ∘ kskResidues)) (1 / 2 ^ κ) := by
  have h1 := ((ProbComp.closeTo_replicate_sampleModNat_add_size (2 * ℓ * d) κ q).symm).map
    (encKeySwitchKeyResidues ∘ formatUniformKSKRes d ℓ)
  convert h1 using 1
  · simp [sampleUniformKSKWord, pmf_norm, Function.comp_def]
  · unfold uniformKSK
    simp only [PMF.map_comp, Function.comp_def]
    symm
    relabel_uniform ((flatToKSKEquiv ℓ d q).trans (kskEquivPairs d q ℓ))
    congr 1
    refine List.ext_getElem (by simp [formatUniformKSKRes, kskResidues]) fun j hj _ => ?_
    have hjℓ : j < ℓ := by simpa [formatUniformKSKRes] using hj
    simp only [formatUniformKSKRes, kskResidues, ctResidues, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, polyResidues]
    rw [Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [Nat.succ_le_of_lt hjℓ]),
      Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [Nat.succ_le_of_lt hjℓ])]
    congr 1
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp [Nat.add_comm, Nat.mul_comm]
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp only [show (2 * j + 1) * d + i.val = i.val + d * (1 + 2 * j) by ring]
      simp

/-- `sampleUniformKSKWord` is uniform strict PPT for unary `d, ℓ` and binary `q`. -/
theorem isPPTOn_sampleUniformKSKWord {d q ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary encBits (fun κ => sampleUniformKSKWord κ (d κ) (q κ) (ℓ κ)) := by
  have _ : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + 2 * ℓ κ * d κ + (q κ).size) (q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [sampleUniformKSKWord, formatUniformKSKRes]

/-- Adding the decoded corrupt RLWE body sum onto `keyGenDet η s_h aP e_h` agrees with
`ThresholdFHE.collectivePK` on `Fin.cons`. -/
theorem pk_eq_collectivePK {d q m : ℕ} (η : ℕ) (aP s_h e_h : Negacyclic (ZMod q) d)
    (corr : List (List ℕ × List ℕ)) (hlen : corr.length = m) :
    (⟨aP, (keyGenDet η s_h aP e_h).body + (corr.map fun p =>
        aP * decodePolyResidues d q p.1 + (η : ZMod q) • decodePolyResidues d q p.2).sum⟩ :
        Ciphertext d q) =
      ThresholdFHE.collectivePK aP (Fin.cons (keyGenDet η s_h aP e_h) fun i : Fin m =>
        let p := corr.getD i.val ([], [])
        keyGenDet η (decodePolyResidues d q p.1) aP (decodePolyResidues d q p.2)) := by
  refine Ciphertext.ext rfl ?_
  dsimp only [ThresholdFHE.collectivePK]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, keyGenDet]
  refine congrArg _ ?_
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
  have hlt : i < corr.length := by simpa [hlen] using hi
  simp [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hlt]

/-- `sumResidues` over `s_h :: corrPK.map Prod.fst` matches `polyResidues` of the `Fin (m + 1)`
aggregate secret key sum. -/
theorem sum_sShares_eq {d q m : ℕ} (s_h : List ℕ) (corrPK : List (List ℕ × List ℕ))
    (hlen : corrPK.length = m) :
    sumResidues d q (s_h :: corrPK.map Prod.fst) =
      polyResidues (∑ i : Fin (m + 1),
        Fin.cons (decodePolyResidues d q s_h)
          (fun j : Fin m => decodePolyResidues d q (corrPK.getD j.val ([], [])).1) i).coeffs := by
  rw [sumResidues_eq, Fin.sum_univ_succ]
  simp only [List.map_cons, List.sum_cons, Fin.cons_zero, Fin.cons_succ]
  refine congrArg (fun p : Negacyclic (ZMod q) d => polyResidues p.coeffs)
    (congrArg (decodePolyResidues d q s_h + ·) ?_)
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
  have hlt : i < corrPK.length := by simpa [hlen] using hi
  simp [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hlt]

/-- Adding a mask-dependent body shift preserves the uniform distribution over ciphertext pairs
`(a, b)`. -/
theorem ct_add_body_uniform_relabel {d q : ℕ} [NeZero q]
    (δ : Negacyclic (ZMod q) d → Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map
      (fun p => (p.1, p.2 + δ p.1)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) := by
  relabel_uniform (Equiv.prodShear (Equiv.refl _) fun a => Equiv.addRight (δ a))

/-- Coefficientwise `ℓ_∞` bound on a finite sum of integer negacyclic polynomials. -/
theorem abs_sum_fin_poly_coeffs_le {d n B : ℕ} (p : Fin n → Negacyclic ℤ d)
    (hp : ∀ i : Fin n, ∀ r : Fin d, |(p i).coeffs r| ≤ (B : ℤ)) (r : Fin d) :
    |(∑ i : Fin n, p i).coeffs r| ≤ ((n * B : ℕ) : ℤ) := by
  rw [coeffs_sum, Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hp i r).trans_eq (by simp))

/-- A finite sum of integer negacyclic polynomials with zero `ℓ_∞` bound vanishes identically. -/
theorem sum_fin_eq_zero_of_zero_bound {d n B : ℕ} (p : Fin n → Negacyclic ℤ d)
    (hp : ∀ i : Fin n, ∀ r : Fin d, |(p i).coeffs r| ≤ (B : ℤ)) (h0 : n * B = 0) :
    ∑ i : Fin n, p i = 0 :=
  Negacyclic.ext (funext fun r =>
    abs_nonpos_iff.mp (by simpa [h0] using abs_sum_fin_poly_coeffs_le p hp r))

/-- Phase representation and `ℓ_∞` noise bound for an encryption of `centerLiftPoly m` under an
honest `n`-party `ThresholdFHE.collectivePK` (`η = t`). -/
theorem collectivePK_ct_phase_bd {d t q n B_s B_e B_u B_e' : ℕ} (ht : d ≠ 0 → t ≠ 0)
    (a : Negacyclic (ZMod q) d) (s e : Fin n → Negacyclic ℤ d)
    (u e₀ e₁ : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (pkShares : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pkShares i = keyGenDet t (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : n * B_e ≠ 0 → ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : n * B_s ≠ 0 → ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ)) :
    ∃ v : Negacyclic ℤ d,
      (encryptDet t (ThresholdFHE.collectivePK a pkShares) (castPoly u) (castPoly e₀)
        (castPoly e₁) (castPoly (centerLiftPoly m))).phase (castPoly (∑ i : Fin n, s i)) =
        castPoly v ∧
      castPoly (q := t) v = m ∧
      ∀ r : Fin d, |v.coeffs r| ≤
        ((t / 2 + t * pkNoiseBound d (n * B_s) (n * B_e) B_u B_e' : ℕ) : ℤ) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, Negacyclic.ext (funext fun r => r.elim0),
      Negacyclic.ext (funext fun r => r.elim0), fun r => r.elim0⟩
  have : NeZero t := ⟨ht hd⟩
  have hpk_det : ThresholdFHE.collectivePK a pkShares =
      keyGenDet t (castPoly (∑ i : Fin n, s i)) a (castPoly (∑ i : Fin n, e i)) := by
    rw [ThresholdFHE.collectivePK_eq_keyGenDet t a (fun i => castPoly (s i))
      (fun i => castPoly (e i)) pkShares hpk, ← map_sum, ← map_sum]
  let u' := if n * B_e = 0 then 0 else u
  let e₀' := if n * B_s = 0 then 0 else e₀
  have h1 : (∑ i : Fin n, e i) * u = (∑ i : Fin n, e i) * u' := by
    by_cases h : n * B_e = 0
    · simp [sum_fin_eq_zero_of_zero_bound e he h, u', h]
    · simp [u', h]
  have h2 : e₀ * (∑ i : Fin n, s i) = e₀' * (∑ i : Fin n, s i) := by
    by_cases h : n * B_s = 0
    · simp [sum_fin_eq_zero_of_zero_bound s hs h, e₀', h]
    · simp [e₀', h]
  refine ⟨centerLiftPoly m + (t : ℤ) • ((∑ i : Fin n, e i) * u' + e₁ - e₀' * (∑ i : Fin n, s i)),
    by
      rw [hpk_det, phase_encryptDet_keyGenDet]
      simp only [← map_mul, ← map_add, ← map_sub, h1, h2]
      rw [← BGV.castPoly_smul_nat, ← map_add, add_comm],
    by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero], fun r => ?_⟩
  have hbd := abs_pkNoise_le (u := u') (e₀ := e₀') (abs_sum_fin_poly_coeffs_le s hs)
    (abs_sum_fin_poly_coeffs_le e he)
    (fun r' => if h : n * B_e = 0 then by
        simp [u', h]
      else by
        simpa [u', h] using hu h r')
    (fun r' => if h : n * B_s = 0 then by
        simp [e₀', h]
      else by
        simpa [e₀', h] using he₀ h r')
    he₁ r
  have htri := abs_add_le ((centerLiftPoly m).coeffs r)
    ((t : ℤ) * ((∑ i : Fin n, e i) * u' + e₁ - e₀' * (∑ i : Fin n, s i)).coeffs r)
  rw [abs_mul, Int.abs_natCast] at htri
  simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul]
  linarith [abs_centerLiftPoly_le m r, mul_le_mul_of_nonneg_left hbd (Int.natCast_nonneg t)]

/-! ### 2. 1-Round Collective Automorphism Key Generation (`RTG`) -/

/-- Fail-closed word-level 1-round collective Galois automorphism key combiner: returns `none` on
an empty share list, otherwise replaces each gadget entry's mask by `aVec.getD j []` (padded mod
`q`) and sums the corresponding share bodies modulo `q`. -/
@[expose] def collectiveAutKeyWord (d q ℓ : ℕ) (aVec : List (List ℕ))
    (shares : List (List (List ℕ × List ℕ))) : Option (List (List ℕ × List ℕ)) :=
  if shares.isEmpty then none
  else some ((List.range ℓ).map fun j =>
    (padResidues d q (aVec.getD j []),
      sumResidues d q (shares.map fun sh => (sh.getD j ([], [])).2)))

/-- `collectiveAutKeyWord` rejects an empty share list with `none`. -/
theorem collectiveAutKeyWord_nil (d q ℓ : ℕ) (aVec : List (List ℕ)) :
    collectiveAutKeyWord d q ℓ aVec [] = none := by
  simp [collectiveAutKeyWord]

/-- `collectiveAutKeyWord` agrees with `some ∘ kskResidues ∘ ThresholdFHE.collectiveAutKey` on
non-empty canonical `kskResidues` share vectors (`[NeZero n]`, `d ≠ 0 → ℓ ≠ 0 → q ≠ 0`). -/
theorem collectiveAutKeyWord_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → q ≠ 0) [NeZero n]
    (a : Fin ℓ → Negacyclic (ZMod q) d) (shares : Fin n → KeySwitchKey d q ℓ) :
    collectiveAutKeyWord d q ℓ (List.ofFn fun j => polyResidues (a j).coeffs)
        (List.ofFn fun i => kskResidues (shares i)) =
      some (kskResidues (ThresholdFHE.collectiveAutKey a shares)) := by
  have hne : (List.ofFn fun i => kskResidues (shares i)).isEmpty = false := by
    simp [NeZero.ne n]
  rw [collectiveAutKeyWord, hne]
  refine congrArg some (List.ext_getElem (by simp [kskResidues]) fun j hj _ => ?_)
  have hjℓ : j < ℓ := by simpa using hj
  cases d with
  | zero =>
    simp [ctResidues, kskResidues, padResidues, sumResidues, polyResidues]
  | succ d =>
    have : NeZero q := ⟨hq (Nat.succ_ne_zero d) (by omega)⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ctResidues,
      kskResidues, ThresholdFHE.collectiveAutKey, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hjℓ, ↓reduceDIte, Option.getD_some,
      padResidues_eq_polyResidues, decodePolyResidues_polyResidues, sumResidues_eq,
      List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- `collectiveAutKeyWord` is computable in uniform polynomial time for unary `d, ℓ` and binary
`q`. -/
@[fun_prop]
theorem computableInPolyTime_collectiveAutKeyWord {α : Type} {enc : α ↪ List Bool}
    {d q ℓ : α → ℕ} {aVec : α → List (List ℕ)}
    {shares : α → List (List (List ℕ × List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (ha : ComputableInPolyTime aVec enc encPolyVecResidues)
    (hsh : ComputableInPolyTime shares enc (encList encKeySwitchKeyResidues)) :
    ComputableInPolyTime
      (fun x => collectiveAutKeyWord (d x) (q x) (ℓ x) (aVec x) (shares x))
      enc (encOption encKeySwitchKeyResidues) := by
  realize_ppt [collectiveAutKeyWord, sumResidues]

/-- Encoding of `m` static-passive corrupt parties' view for 1-round collective automorphism key
generation: `(corrPK, corrAutErr)` where `corrPK` holds `(s_i, e_i)` pairs and `corrAutErr` holds
each corrupt party's `ℓ`-vector of automorphism-key error polynomials. -/
abbrev encCorruptAutView : (List (List ℕ × List ℕ) × List (List (List ℕ))) ↪ List Bool :=
  encProd encCorruptShares (encList encPolyVecResidues)

/-- Single-party honest `(autk_h, pk_h)` key generator paired with `sk_h`: samples `sk_h` and
`pk_h` via `F.keyGen κ`, draws a fresh automorphism-key mask vector `a_aut` and error vector
`e_aut`, and emits `(encProd encBits encBits (encKeySwitchKeyResidues autk_h, pk_h), sk_h)`. -/
noncomputable def honestAutAndPK (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk_h, sk_h) ← F.keyGen κ
  let s_h := (Decoder.list Decoder.nat).decode sk_h
  let rawA ← OracleComp.replicate (ℓ κ * F.d κ)
    (ProbComp.sampleModNat (κ + ℓ κ * F.d κ + (F.q κ).size) (F.q κ))
  let e_h ← OracleComp.replicate (ℓ κ) (F.sampleEPk κ)
  let aVec := (List.range (ℓ κ)).map fun j => (rawA.drop (j * F.d κ)).take (F.d κ)
  let autk_h := autKeyShareRes (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (k κ) aVec s_h e_h
  return (encProd encBits encBits (encKeySwitchKeyResidues autk_h, pk_h), sk_h)

/-- Joint `(epk, sk_h)` semantics of `honestAutAndPK` for odd `k κ`. -/
theorem eval_honestAutAndPK (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) (hk : Odd (k κ)) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (honestAutAndPK F b ℓ k κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let s_h ← ProbComp.eval (F.sampleS κ)
      let e_h ← ProbComp.eval (F.sampleEPk κ)
      let rawA ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eAut ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let sP := decodePolyResidues d q s_h
      let pk := encodeCiphertext (keyGenDet η sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e_h))
      let autk := encKeySwitchKeyResidues (kskResidues (d := d) (q := q) (ℓ := ℓ κ)
        (ThresholdFHE.collectiveAutKeyShare η (b κ) (k κ) hk
          (fun j => decodePolyResidues d q ((rawA.drop (j.val * d)).take d)) sP
          (fun j => decodePolyResidues d q (eAut.getD j.val []))))
      return (encProd encBits encBits (autk, pk), encList encNat s_h) := by
  unfold honestAutAndPK
  simp only [pmf_norm, Family.eval_keyGen, Decoder.decode_enc]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun s_h =>
    congrArg _ (funext fun e_h => congrArg _ (funext fun rawA =>
      congrArg _ (funext fun eAut => ?_)))))
  rw [autKeyShareRes_eq (ℓ := ℓ κ) (F.η κ) (b κ) (k κ) hk]
  have ha : (fun j : Fin (ℓ κ) => decodePolyResidues (F.d κ) (F.q κ)
      (((List.range (ℓ κ)).map fun i => (rawA.drop (i * F.d κ)).take (F.d κ)).getD j.val [])) =
      fun j => decodePolyResidues (F.d κ) (F.q κ) ((rawA.drop (j.val * F.d κ)).take (F.d κ)) := by
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [ha]

private theorem computableInPolyTime_autKeyShareRes {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ k : α → ℕ} {aVec eVec : α → List (List ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hk : ComputableInPolyTime k enc encNat)
    (ha : ComputableInPolyTime aVec enc encPolyVecResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (he : ComputableInPolyTime eVec enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => autKeyShareRes (d x) (q x) (η x) (b x) (ℓ x) (k x) (aVec x) (s x) (eVec x))
      enc encKeySwitchKeyResidues := by
  have hk' : ComputableInPolyTime
      (fun x => (1 - min 1 (d x)) + min (2 * d x) (k x % (2 * d x))) enc encUnary := by
    realize_ppt
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he => computableInPolyTime_powMod hM (ComputableInPolyTime.const 2) he
  unfold autKeyShareRes
  dsimp only
  realize_ppt [mulAddRes]

attribute [local fun_prop] computableInPolyTime_autKeyShareRes

/-- `honestAutAndPK` is uniform strict PPT for unary `d, ℓ`, binary `q, η, b, k`, and PPT
`sampleS, sampleEPk`. -/
theorem isPPTOn_honestAutAndPK {F : Family} {b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (honestAutAndPK F b ℓ k) := by
  have _ := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have _ : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + ℓ κ * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [honestAutAndPK]

private def combineAutViewWord (d q η b ℓ k : ℕ) (pair : List Bool)
    (corr : List (List ℕ × List ℕ) × List (List (List ℕ))) : List Bool :=
  let (autkW, pk_h) := (Decoder.pair Decoder.bits Decoder.bits).decode pair
  let autk_h := (Decoder.list (Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.list Decoder.nat))).decode autkW
  let aVec := autk_h.map Prod.fst
  let corrAut := (List.range corr.1.length).map fun i =>
    autKeyShareRes d q η b ℓ k aVec (corr.1.getD i ([], [])).1 (corr.2.getD i [])
  let autkAgg := (collectiveAutKeyWord d q ℓ aVec (autk_h :: corrAut)).getD []
  let pkAgg := combinePKWord d q η pk_h corr.1
  encProd encBits encBits
    (encProd encBits encBits (encCorruptAutView corr, encKeySwitchKeyResidues autkAgg), pkAgg)

private noncomputable def sampleCorruptAutView (F : Family) (m ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List (List ℕ × List ℕ) × List (List (List ℕ))) := do
  let corrPK ← sampleCorruptShares F m κ
  let corrAut ← OracleComp.replicate (m κ) (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
  return (corrPK, corrAut)

/-- Static-passive `(m κ + 1)`-party collective key generation with a 1-round collective Galois
automorphism key: combines `honestAutAndPK` with `m κ` honestly sampled corrupt parties via
`combinePKWord` and `collectiveAutKeyWord`, exposes `(corrView, autk_agg)` in the auxiliary
slot alongside `pk_agg`, and returns the matching aggregate secret key `sk_agg`. -/
noncomputable def passiveCollectiveKeyGenWithAut (F : Family) (m b ℓ k : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pair, sk_h) ← honestAutAndPK F b ℓ k κ
  let corr ← sampleCorruptAutView F m ℓ κ
  let pkView := combineAutViewWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (k κ) pair corr
  let sk_agg := encList encNat
    (sumResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode sk_h :: corr.1.map Prod.fst))
  return (pkView, sk_agg)

private theorem combineAutViewWord_enc {d q ℓ m : ℕ} [NeZero q] (η b k : ℕ) (hk : Odd k)
    (autk_h : KeySwitchKey d q ℓ) (pk_h : Ciphertext d q)
    (corrPK : List (List ℕ × List ℕ)) (corrAutE : List (List (List ℕ)))
    (hlenPK : corrPK.length = m) :
    let aAut : Fin ℓ → Negacyclic (ZMod q) d := fun j => (autk_h.entries j).mask
    let corrAutShares : Fin m → KeySwitchKey d q ℓ := fun i =>
      ThresholdFHE.collectiveAutKeyShare η b k hk aAut
        (decodePolyResidues d q (corrPK.getD i.val ([], [])).1)
        (fun j => decodePolyResidues d q ((corrAutE.getD i.val []).getD j.val []))
    let pkAgg : Ciphertext d q := ⟨pk_h.mask, pk_h.body + corruptBodySum d q η pk_h.mask corrPK⟩
    let autkAgg := ThresholdFHE.collectiveAutKey aAut (Fin.cons autk_h corrAutShares)
    combineAutViewWord d q η b ℓ k
      (encProd encBits encBits
        (encKeySwitchKeyResidues (kskResidues autk_h), encodeCiphertext pk_h))
      (corrPK, corrAutE) =
      encProd encBits encBits
        (encProd encBits encBits
          (encCorruptAutView (corrPK, corrAutE), encKeySwitchKeyResidues (kskResidues autkAgg)),
          encodeCiphertext pkAgg) := by
  intro aAut corrAutShares pkAgg autkAgg
  have haVec : (kskResidues autk_h).map Prod.fst =
      List.ofFn fun j => polyResidues (aAut j).coeffs := by
    simp [kskResidues, ctResidues, aAut, List.map_ofFn, Function.comp_def]
  have hdecA : (fun j : Fin ℓ => decodePolyResidues d q
      ((List.ofFn fun j' => polyResidues (aAut j').coeffs).getD j.val [])) = aAut := by
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt, decodePolyResidues_polyResidues]
  have hlist : kskResidues autk_h ::
      ((List.range corrPK.length).map fun i =>
        autKeyShareRes d q η b ℓ k (List.ofFn fun j => polyResidues (aAut j).coeffs)
          (corrPK.getD i ([], [])).1 (corrAutE.getD i [])) =
      List.ofFn fun i : Fin (m + 1) =>
        kskResidues (Fin.cons (α := fun _ => KeySwitchKey d q ℓ) autk_h corrAutShares i) := by
    rw [List.ofFn_succ, hlenPK]
    refine congrArg (kskResidues autk_h :: ·) (List.ext_getElem (by simp) fun i hi _ => ?_)
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Fin.cons_succ,
      corrAutShares]
    rw [autKeyShareRes_eq (ℓ := ℓ) η b k hk, hdecA]
  simp only [combineAutViewWord, Decoder.decode_enc, haVec, hlist,
    collectiveAutKeyWord_eq (fun _ _ => NeZero.ne q), Option.getD_some,
    combinePKWord_encodeCiphertext (fun _ => NeZero.ne q), autkAgg, pkAgg]

/-- Joint `(epk, sk_agg)` semantics of `passiveCollectiveKeyGenWithAut` for odd `k κ`: directly
links both the aggregated public key and the aggregated automorphism key to
`ThresholdFHE.collectivePK` and `ThresholdFHE.collectiveAutKey`. -/
theorem eval_passiveCollectiveKeyGenWithAut (F : Family) (m b ℓ k : ℕ → ℕ) (κ : ℕ)
    (hk : Odd (k κ)) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (passiveCollectiveKeyGenWithAut F m b ℓ k κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let s_h ← ProbComp.eval (F.sampleS κ)
      let e_h ← ProbComp.eval (F.sampleEPk κ)
      let rawA ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eAutH ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let corrPK ← ProbComp.eval (OracleComp.replicate (m κ) do
        let s ← F.sampleS κ
        let e ← F.sampleEPk κ
        return (s, e))
      let corrAutE ← ProbComp.eval (OracleComp.replicate (m κ)
        (OracleComp.replicate (ℓ κ) (F.sampleEPk κ)))
      let aP := decodePolyResidues d q aL
      let aAut : Fin (ℓ κ) → Negacyclic (ZMod q) d :=
        fun j => decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
      let sShares : Fin (m κ + 1) → Negacyclic (ZMod q) d := Fin.cons
        (decodePolyResidues d q s_h)
        (fun i => decodePolyResidues d q (corrPK.getD i.val ([], [])).1)
      let pkShares : Fin (m κ + 1) → Ciphertext d q := Fin.cons
        (keyGenDet η (decodePolyResidues d q s_h) aP (decodePolyResidues d q e_h))
        (fun i =>
          let p := corrPK.getD i.val ([], [])
          keyGenDet η (decodePolyResidues d q p.1) aP (decodePolyResidues d q p.2))
      let autShares : Fin (m κ + 1) → KeySwitchKey d q (ℓ κ) := Fin.cons
        (ThresholdFHE.collectiveAutKeyShare η (b κ) (k κ) hk aAut
          (decodePolyResidues d q s_h) (fun j => decodePolyResidues d q (eAutH.getD j.val [])))
        (fun i => ThresholdFHE.collectiveAutKeyShare η (b κ) (k κ) hk aAut
          (decodePolyResidues d q (corrPK.getD i.val ([], [])).1)
          (fun j => decodePolyResidues d q ((corrAutE.getD i.val []).getD j.val [])))
      let aux := encProd encBits encBits
        (encCorruptAutView (corrPK, corrAutE),
          encKeySwitchKeyResidues (kskResidues (ThresholdFHE.collectiveAutKey aAut autShares)))
      return (encProd encBits encBits
        (aux, encodeCiphertext (ThresholdFHE.collectivePK aP pkShares)),
        encList encNat (polyResidues (∑ i : Fin (m κ + 1), sShares i).coeffs)) := by
  unfold passiveCollectiveKeyGenWithAut sampleCorruptAutView
  simp only [pmf_norm, eval_sampleCorruptShares, eval_honestAutAndPK F b ℓ k κ hk]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun s_h =>
    congrArg _ (funext fun e_h => congrArg _ (funext fun rawA =>
      congrArg _ (funext fun eAutH => PMF.ext fun y => ?_)))))
  simp only [PMF.bind_apply]
  refine tsum_congr fun corrPK => ?_
  by_cases hcorr : corrPK ∈ (ProbComp.eval (OracleComp.replicate (m κ) do
      let s ← F.sampleS κ
      Prod.mk s <$> F.sampleEPk κ)).support
  · have hlen : corrPK.length = m κ := ((ProbComp.mem_support_replicate_iff _ _ _).mp hcorr).1
    refine congrArg _ (tsum_congr fun corrAutE =>
      congrArg _ (congrFun (congrArg DFunLike.coe ?_) y))
    refine congrArg PMF.pure (Prod.ext ?_ ?_)
    · rw [combineAutViewWord_enc (F.η κ) (b κ) (k κ) hk _ _ corrPK corrAutE hlen]
      have hmask : (fun j : Fin (ℓ κ) =>
          ((ThresholdFHE.collectiveAutKeyShare (ℓ := ℓ κ) (F.η κ) (b κ) (k κ) hk
            (fun j' => decodePolyResidues (F.d κ) (F.q κ)
              ((rawA.drop (j'.val * F.d κ)).take (F.d κ)))
            (decodePolyResidues (F.d κ) (F.q κ) s_h)
            (fun j' => decodePolyResidues (F.d κ) (F.q κ)
              (eAutH.getD j'.val []))).entries j).mask) =
          fun j => decodePolyResidues (F.d κ) (F.q κ)
            ((rawA.drop (j.val * F.d κ)).take (F.d κ)) :=
        funext fun j => by simp [ThresholdFHE.collectiveAutKeyShare, keyGenDet]
      have hpk_eq := pk_eq_collectivePK (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) aL)
        (decodePolyResidues (F.d κ) (F.q κ) s_h) (decodePolyResidues (F.d κ) (F.q κ) e_h)
        corrPK hlen
      simp only [hmask, show (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s_h)
        (decodePolyResidues (F.d κ) (F.q κ) aL)
        (decodePolyResidues (F.d κ) (F.q κ) e_h)).mask =
        decodePolyResidues (F.d κ) (F.q κ) aL from rfl, corruptBodySum, hpk_eq]
    · rw [Decoder.decode_enc, sum_sShares_eq s_h corrPK hlen]
  · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcorr)]

private theorem isPPTOn_sampleCorruptAutView {F : Family} {m ℓ : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary encCorruptAutView (sampleCorruptAutView F m ℓ) := by
  have _ := isPPTOn_sampleCorruptShares hm hS hEPk
  have _ := (hEPk.replicate hℓ).replicate hm
  realize_ppt [sampleCorruptAutView]

private theorem computableInPolyTime_combineAutViewWord {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ k : α → ℕ} {pair : α → List Bool}
    {corr : α → List (List ℕ × List ℕ) × List (List (List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hk : ComputableInPolyTime k enc encNat)
    (hp : ComputableInPolyTime pair enc encBits)
    (hc : ComputableInPolyTime corr enc encCorruptAutView) :
    ComputableInPolyTime
      (fun x => combineAutViewWord (d x) (q x) (η x) (b x) (ℓ x) (k x) (pair x) (corr x))
      enc encBits := by
  realize_ppt [combineAutViewWord, combinePKWord, sumResidues, ctWord, mulAddRes]

attribute [local fun_prop] computableInPolyTime_combineAutViewWord

/-- `passiveCollectiveKeyGenWithAut` is uniform strict PPT for unary `d, m, ℓ`, binary `q, η, b,
k`, and PPT `sampleS, sampleEPk`. -/
theorem isPPTOn_passiveCollectiveKeyGenWithAut {F : Family} {m b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hk : ComputableInPolyTime k encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (passiveCollectiveKeyGenWithAut F m b ℓ k) := by
  have _ := isPPTOn_honestAutAndPK hd hq hη hb hℓ hk hS hEPk
  have _ := isPPTOn_sampleCorruptAutView hm hℓ hS hEPk
  realize_ppt [passiveCollectiveKeyGenWithAut, sumResidues]

private def autBodyShiftEquiv {d q ℓ m : ℕ} (η b k : ℕ) (hk : Odd k)
    (corrPK : List (List ℕ × List ℕ)) (corrAutE : List (List (List ℕ))) :
    KeySwitchKey d q ℓ ≃ KeySwitchKey d q ℓ :=
  let δ (aAut : Fin ℓ → Negacyclic (ZMod q) d) (j : Fin ℓ) : Negacyclic (ZMod q) d :=
    ∑ i : Fin m, ((ThresholdFHE.collectiveAutKeyShare η b k hk aAut
      (decodePolyResidues d q (corrPK.getD i.val ([], [])).1)
      (fun j' => decodePolyResidues d q ((corrAutE.getD i.val []).getD j'.val []))).entries j).body
  { toFun := fun ksk => ⟨fun j =>
      ⟨(ksk.entries j).mask, (ksk.entries j).body + δ (fun j' => (ksk.entries j').mask) j⟩⟩
    invFun := fun ksk => ⟨fun j =>
      ⟨(ksk.entries j).mask, (ksk.entries j).body - δ (fun j' => (ksk.entries j').mask) j⟩⟩
    left_inv := fun ksk => congrArg KeySwitchKey.mk (funext fun j =>
      Ciphertext.ext rfl (add_sub_cancel_right (ksk.entries j).body _))
    right_inv := fun ksk => congrArg KeySwitchKey.mk (funext fun j =>
      Ciphertext.ext rfl (sub_add_cancel (ksk.entries j).body _)) }

private theorem idealAut_inner_eq {d q ℓ m : ℕ} [NeZero q] (η b k : ℕ) (hk : Odd k)
    (corr : List (List ℕ × List ℕ) × List (List (List ℕ))) (hlen : corr.1.length = m) :
    (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind (fun f =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind fun p =>
        PMF.pure (combineAutViewWord d q η b ℓ k
          (encProd encBits encBits
            (encKeySwitchKeyResidues (kskResidues ((kskEquivPairs d q ℓ).symm f)),
              encodeCiphertext ⟨p.1, p.2⟩)) corr)) =
    (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind fun f =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind fun p =>
        PMF.pure (encProd encBits encBits
          (encProd encBits encBits
            (encCorruptAutView corr,
              encKeySwitchKeyResidues (kskResidues ((kskEquivPairs d q ℓ).symm f))),
            encodeCiphertext ⟨p.1, p.2⟩)) := by
  let : Fintype (KeySwitchKey d q ℓ) := Fintype.ofEquiv _ (kskEquivPairs d q ℓ).symm
  let : Nonempty (KeySwitchKey d q ℓ) := ⟨⟨fun _ => 0⟩⟩
  let eShift := autBodyShiftEquiv (d := d) (q := q) (ℓ := ℓ) (m := m) η b k hk corr.1 corr.2
  have hL : (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind (fun autk_u =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind fun p =>
        PMF.pure (combineAutViewWord d q η b ℓ k
          (encProd encBits encBits (encKeySwitchKeyResidues (kskResidues autk_u),
            encodeCiphertext ⟨p.1, p.2⟩)) corr)) =
      (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun autk_u =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind fun p =>
          PMF.pure (encProd encBits encBits (encProd encBits encBits
            (encCorruptAutView corr, encKeySwitchKeyResidues (kskResidues autk_u)),
            encodeCiphertext ⟨p.1, p.2⟩)) := by
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv eShift, PMF.bind_map]
    refine congrArg _ (funext fun autk_u => ?_)
    have hinner := congrArg (PMF.map fun p => encProd encBits encBits
      (encProd encBits encBits (encCorruptAutView corr,
        encKeySwitchKeyResidues (kskResidues (eShift autk_u))), encodeCiphertext ⟨p.1, p.2⟩))
      (ct_add_body_uniform_relabel fun a => corruptBodySum d q η a corr.1)
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hinner
    refine (congrArg _ (funext fun p => ?_)).trans hinner
    have hc := combineAutViewWord_enc η b k hk autk_u ⟨p.1, p.2⟩ corr.1 corr.2 hlen
    refine congrArg PMF.pure (hc.trans ?_)
    congr 5
    exact congrArg kskResidues (congrArg KeySwitchKey.mk (funext fun j =>
      Ciphertext.ext rfl (by simp [Fin.sum_univ_succ])))
  simpa only [← PMF.uniformOfFintype_map_equiv (kskEquivPairs d q ℓ).symm,
    PMF.bind_map, Function.comp_def] using hL

private theorem idealAutView_eq_lift (F : Family) (m b ℓ k : ℕ → ℕ) (κ : ℕ) (hk : Odd (k κ)) :
    ((uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun autk_u =>
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk_u =>
        (ProbComp.eval (sampleCorruptAutView F m ℓ κ)).map fun corr =>
          combineAutViewWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (k κ)
            (encProd encBits encBits (encKeySwitchKeyResidues (kskResidues autk_u), pk_u)) corr) =
    (ProbComp.eval (sampleCorruptAutView F m ℓ κ)).bind fun corr =>
      (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun autk_u =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
          encProd encBits encBits (encProd encBits encBits
            (encCorruptAutView corr, encKeySwitchKeyResidues (kskResidues autk_u)), pk_u) := by
  rw [uniformEnsemble_one]
  unfold uniformKSK
  simp only [pmf_norm, Function.comp_def, PMF.map]
  pmf_hoist (ProbComp.eval (sampleCorruptAutView F m ℓ κ))
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun corr hcorr => ?_
  supp_cases hcorr [sampleCorruptAutView]
  rename_i corrPK hpk corrAut _
  rw [eval_sampleCorruptShares] at hpk
  exact idealAut_inner_eq (F.η κ) (b κ) (k κ) hk (corrPK, corrAut)
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hpk).1

/-- **Static-passive `IND-CPA` for additive `n`-of-`n` collective public-key encryption with a
1-round collective Galois automorphism key** (`n = m κ + 1`, one honest party): reduces
unrestricted `Encryption.INDCPAOf` (even with all `m κ` corrupt secrets, PK errors, and aut-key
errors exposed alongside `(autk_agg, pk_agg)`) to single-party `(autk_h, pk_h)` pseudorandomness
(`hkey_ind`, independent of `m κ`) and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem passiveCollectiveWithAut_indCPAOf_of_keyIndistinguishable {F : Family}
    {m b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hk : ComputableInPolyTime k encUnary encNat)
    (hk_odd : ∀ κ, Odd (k κ))
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (honestAutAndPK F b ℓ k κ)).map Prod.fst)
      (fun κ => (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun autk_u =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
          encProd encBits encBits (encKeySwitchKeyResidues (kskResidues autk_u), pk_u)))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (passiveCollectiveKeyGenWithAut F m b ℓ k)
      (encryptWithAuxKey F) := by
  let sampleAux (κ : ℕ) : ProbComp (List Bool) := do
    let corr ← sampleCorruptAutView F m ℓ κ
    let autk_u ← sampleUniformKSKWord κ (F.d κ) (F.q κ) (ℓ κ)
    return encProd encBits encBits (encCorruptAutView corr, autk_u)
  let post (κ : ℕ) (pair : List Bool) : ProbComp (List Bool) := do
    let corr ← sampleCorruptAutView F m ℓ κ
    return combineAutViewWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (k κ) pair corr
  have _ := isPPTOn_sampleCorruptAutView hm hℓ hS hEPk
  have _ := isPPTOn_sampleUniformKSKWord hd hq hℓ
  have _ := @computableInPolyTime_combineAutViewWord
  have haux_ppt : IsPPTOn encUnary encBits sampleAux := by realize_ppt [sampleAux]
  have hpost_ppt : IsPPT encBits post := by realize_ppt [post]
  have hbound := hkey_ind.bind hpost_ppt
  have hreal : (fun κ => ((ProbComp.eval (honestAutAndPK F b ℓ k κ)).map Prod.fst).bind
      fun pair => ProbComp.eval (post κ pair)) =
      fun κ => (ProbComp.eval (passiveCollectiveKeyGenWithAut F m b ℓ k κ)).map Prod.fst :=
    funext fun κ => by
      unfold passiveCollectiveKeyGenWithAut
      simp only [post, pmf_norm, PMF.map]
  have hideal := funext fun κ => by
    simpa only [post, pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using idealAutView_eq_lift F m b ℓ k κ (hk_odd κ)
  simp only [post, pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    at hreal hbound
  rw [hreal, hideal] at hbound
  have hstat : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (sampleAux κ)).bind fun aux =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (aux, pk))
      (fun κ => (ProbComp.eval (sampleCorruptAutView F m ℓ κ)).bind fun corr =>
        (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun autk_u =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
            encProd encBits encBits (encProd encBits encBits
              (encCorruptAutView corr, encKeySwitchKeyResidues (kskResidues autk_u)), pk_u)) :=
    ⟨fun κ => 1 / 2 ^ κ, negligible_one_div_two_pow, fun κ => by
      simp only [sampleAux, pmf_norm]
      refine (CloseTo.bind_right (ε := 1 / 2 ^ κ) _ fun corr _ => ?_).mono (by simp)
      have h1 := (closeTo_sampleUniformKSKWord κ (F.d κ) (F.q κ) (ℓ κ)).bind_left
        fun autk_u => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map
          fun pk_u => encProd encBits encBits
            (encProd encBits encBits (encCorruptAutView corr, autk_u), pk_u)
      rwa [PMF.bind_map] at h1⟩
  exact indCPAOf_withAuxKey_of_keyIndistinguishable (passiveCollectiveKeyGenWithAut F m b ℓ k)
    sampleAux haux_ppt (hbound.trans hstat.computationallyIndistinguishable.symm)
    hd hq hη hU hE0 hE1 hcop henc

/-- Zero-secret key-switching phase representation and `ℓ_∞` noise bound (no `q ≤ 2 ^ (ℓ * b)`
needed because the recomposition residual multiplies `0`). -/
theorem keySwitch_zero_secret_phase_bd {d t q ℓ B_err : ℕ}
    (b : ℕ) (ksk : KeySwitchKey d q ℓ) (err : Fin ℓ → Negacyclic ℤ d)
    (hksk : IsKSK b 0 0 ksk (fun j => (t : ℤ) • err j))
    (herr : ∀ j : Fin ℓ, ∀ r : Fin d, |(err j).coeffs r| ≤ (B_err : ℤ))
    (ct : Ciphertext d q) (v_in : Negacyclic ℤ d) (m_in : Negacyclic (ZMod t) d)
    (hph : ct.phase 0 = castPoly v_in) (hmod : castPoly (q := t) v_in = m_in)
    {B_in : ℕ} (hv_in : ∀ r : Fin d, |v_in.coeffs r| ≤ (B_in : ℤ)) :
    ∃ v_out : Negacyclic ℤ d,
      (keySwitch b ℓ ksk ct).phase 0 = castPoly v_out ∧
      castPoly (q := t) v_out = m_in ∧
      ∀ r : Fin d, |v_out.coeffs r| ≤ ((B_in + t * ℓ * d * (2 ^ b - 1) * B_err : ℕ) : ℤ) := by
  let v_out := v_in - (t : ℤ) • (polyDecomp b ℓ ct.mask ⬝ᵥ err)
  have hks := phase_keySwitchWith (fun j : Fin ℓ => (2 ^ (j.val * b) : ZMod q)) 0 0 ksk
    (polyDecomp b ℓ ct.mask) (fun j => castPoly ((t : ℤ) • err j)) hksk ct
  have hdot : (∑ j : Fin ℓ, castPoly (q := q) (polyDecomp b ℓ ct.mask j) *
      castPoly ((t : ℤ) • err j)) = castPoly ((t : ℤ) • (polyDecomp b ℓ ct.mask ⬝ᵥ err)) := by
    simp only [dotProduct, map_sum, map_mul, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨v_out, ?_, by
    dsimp only [v_out]
    rw [map_sub, hmod, castPoly_smul_self, sub_zero], fun r => ?_⟩
  · rw [keySwitch, hks, hph, hdot, mul_zero, add_zero, ← map_sub]
  · have hbd := abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.mask) herr r
    have htri := abs_sub (v_in.coeffs r) ((t : ℤ) * (polyDecomp b ℓ ct.mask ⬝ᵥ err).coeffs r)
    rw [abs_mul, Int.abs_natCast] at htri
    simp only [v_out, coeffs_sub, coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ b)] at hbd ⊢
    nlinarith [hv_in r, mul_le_mul_of_nonneg_left hbd (Int.natCast_nonneg t)]

/-- **Collective BGV Galois automorphism and 1-round threshold decryption correctness** (`η = t`):
encrypting `centerLiftPoly m` under an honest `n`-party `collectivePK`, applying
`automorphKeySwitch` with an honest `n`-party `collectiveAutKey`, and running 1-round additive
`ThresholdFHE.bgvDecrypt` recovers `galoisAutomorph k hk m`. -/
theorem collective_aut_bgv_decrypt_eq {d t q ℓ n b k B_s B_e B_u B_e' B_aut B_sm : ℕ}
    (ht : d ≠ 0 → t ≠ 0) (hk : Odd k) (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime k d)
    (hq : d ≠ 0 → t ≠ 1 → n * B_s ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) (aAut : Fin ℓ → Negacyclic (ZMod q) d)
    (s e e_sm : Fin n → Negacyclic ℤ d) (eAut : Fin n → Fin ℓ → Negacyclic ℤ d)
    (u e₀ e₁ : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (pkShares : Fin n → Ciphertext d q) (autShares : Fin n → KeySwitchKey d q ℓ)
    (hpk : ∀ i : Fin n, pkShares i = keyGenDet t (castPoly (s i)) a (castPoly (e i)))
    (haut : ∀ i : Fin n, autShares i = ThresholdFHE.collectiveAutKeyShare t b k hk aAut
      (castPoly (s i)) (fun j => castPoly (eAut i j)))
    (hs : ∀ i : Fin n, ∀ r : Fin d, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ r : Fin d, |(e i).coeffs r| ≤ (B_e : ℤ))
    (hu : n * B_e ≠ 0 → ∀ r : Fin d, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : n * B_s ≠ 0 → ∀ r : Fin d, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r : Fin d, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (heAut : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ r : Fin d, |(eAut i j).coeffs r| ≤ (B_aut : ℤ))
    (hsm : ∀ i : Fin n, ∀ r : Fin d, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → t ≠ 1 →
      let B_in := t / 2 + t * pkNoiseBound d (n * B_s) (n * B_e) B_u B_e'
      let B_out := B_in + t * ℓ * d * (2 ^ b - 1) * (n * B_aut)
      2 * (B_out + n * t * B_sm) < q) :
    let ct := encryptDet t (ThresholdFHE.collectivePK a pkShares)
      (castPoly u) (castPoly e₀) (castPoly e₁) (castPoly (centerLiftPoly m))
    let autk := ThresholdFHE.collectiveAutKey aAut autShares
    let ct' := automorphKeySwitch b ℓ k hk autk ct
    ThresholdFHE.bgvDecrypt t Finset.univ ct'
      (fun i => ThresholdFHE.bgvPartial t ct' (castPoly (s i)) (e_sm i)) =
      galoisAutomorph k hk m := by
  by_cases hd : d = 0
  · subst hd
    exact Negacyclic.ext (funext fun r => r.elim0)
  by_cases ht1 : t = 1
  · subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  have hdec' := hdec hd ht1
  have : NeZero t := ⟨ht hd⟩
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v_in, hph_in, hmod_in, hv_in⟩ :=
    collectivePK_ct_phase_bd ht a s e u e₀ e₁ m pkShares hpk hs he hu he₀ he₁
  by_cases hn : n = 0
  · subst hn
    refine ThresholdFHE.bgv_decrypt_correct (castPoly (∑ i : Fin 0, s i))
      (fun i => castPoly (s i)) (by simp) _ (galoisAutomorph k hk v_in) (galoisAutomorph k hk m)
      e_sm ?_ (by rw [mapPoly_galoisAutomorph, hmod_in])
      (fun r => by exact_mod_cast abs_galoisAutomorph_le hk (hcop hd ht1) hv_in r) hsm
      (by simpa using hdec')
    have h1 := congrArg (galoisAutomorph k hk) hph_in
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero, Ciphertext.phase, mul_zero,
      sub_zero, ← mapPoly_galoisAutomorph] at h1
    simpa [automorphKeySwitch, keySwitch, keySwitchWith, ThresholdFHE.collectiveAutKey,
      Ciphertext.phase, Ciphertext.mapAut] using h1
  · obtain ⟨hksk, he_sum⟩ := ThresholdFHE.isKSK_collectiveAutKey t b k hk aAut
      (fun i => castPoly (s i)) eAut autShares haut heAut
    have hksk' : IsKSK b (castPoly (∑ i : Fin n, s i))
        (galoisAutomorph k hk (castPoly (∑ i : Fin n, s i)))
        (ThresholdFHE.collectiveAutKey aAut autShares) (fun j => (t : ℤ) • ∑ i : Fin n, eAut i j) :=
      by simpa only [map_sum] using hksk
    by_cases hBs : B_s = 0
    · have hS0 : ∑ i : Fin n, s i = 0 := sum_fin_eq_zero_of_zero_bound s hs (by simp [hBs])
      have hph_a : ((encryptDet t (ThresholdFHE.collectivePK a pkShares)
          (castPoly u) (castPoly e₀) (castPoly e₁)
          (castPoly (centerLiftPoly m))).mapAut k hk).phase 0 =
          castPoly (galoisAutomorph k hk v_in) := by
        rw [hS0, map_zero] at hph_in
        have := Ciphertext.phase_mapAut k hk (0 : Negacyclic (ZMod q) d)
          (encryptDet t (ThresholdFHE.collectivePK a pkShares) (castPoly u) (castPoly e₀)
            (castPoly e₁) (castPoly (centerLiftPoly m)))
        rw [map_zero, hph_in, ← mapPoly_galoisAutomorph] at this
        exact this
      obtain ⟨v_out, hph', hmod', hbd'⟩ := keySwitch_zero_secret_phase_bd b _ _
        (by simpa [hS0] using hksk') he_sum _ (galoisAutomorph k hk v_in) (galoisAutomorph k hk m)
        hph_a (by rw [mapPoly_galoisAutomorph, hmod_in])
        (fun r => by exact_mod_cast abs_galoisAutomorph_le hk (hcop hd ht1) hv_in r)
      exact ThresholdFHE.bgv_decrypt_correct 0 (fun i => castPoly (s i))
        (by rw [← map_sum, hS0, map_zero]) _ v_out _ e_sm hph' hmod' hbd' hsm hdec'
    · obtain ⟨hph', hmod', hbd'⟩ := BGV.automorphKeySwitch_phase_and_noise_le b ℓ (n * B_aut)
        (t / 2 + t * pkNoiseBound d (n * B_s) (n * B_e) B_u B_e')
        (hq hd ht1 (Nat.mul_ne_zero hn hBs)) k hk (hcop hd ht1)
        (castPoly (∑ i : Fin n, s i)) (ThresholdFHE.collectiveAutKey aAut autShares)
        (fun j => ∑ i : Fin n, eAut i j) hksk' he_sum _ v_in m hph_in hmod_in hv_in
      exact ThresholdFHE.bgv_decrypt_correct (castPoly (∑ i : Fin n, s i))
        (fun i => castPoly (s i)) (by simp only [map_sum]) _ _ _ e_sm hph' hmod' hbd' hsm hdec'

/-! ### 3. Full-Coalition and Rushing Rogue-Key Necessity (`Adv = 1`) -/

/-- Zero-honest-party collective key generator: all `m κ` parties are corrupt and exposed in
`encCorruptShares`, aggregated under a fresh mask `a` (yielding `⟨a, 0⟩` when `m κ = 0`). -/
noncomputable def fullCoalitionKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let aL ← OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ))
  let corr ← sampleCorruptShares F m κ
  let a := padResidues (F.d κ) (F.q κ) aL
  let pkAgg := ctWord (F.d κ) (F.q κ) a
    (sumResidues (F.d κ) (F.q κ) (corr.map fun p => mulAddRes (F.d κ) (F.q κ) (F.η κ) a p.1 p.2))
  let skAgg := encList encNat (sumResidues (F.d κ) (F.q κ) (corr.map Prod.fst))
  return (encProd encBits encBits (encCorruptShares corr, pkAgg), skAgg)

/-- Exact semantics of `fullCoalitionKeyGen`. -/
theorem eval_fullCoalitionKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (fullCoalitionKeyGen F m κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let corr ← ProbComp.eval (OracleComp.replicate (m κ) do
        let s ← F.sampleS κ
        let e ← F.sampleEPk κ
        return (s, e))
      let aP := decodePolyResidues d q aL
      let sAgg := (corr.map fun p => decodePolyResidues d q p.1).sum
      let pkAgg : Ciphertext d q :=
        ⟨aP, (corr.map fun p =>
          aP * decodePolyResidues d q p.1 + (η : ZMod q) • decodePolyResidues d q p.2).sum⟩
      return (encProd encBits encBits (encCorruptShares corr, encodeCiphertext pkAgg),
        encList encNat (polyResidues sAgg.coeffs)) := by
  unfold fullCoalitionKeyGen
  simp only [pmf_norm, eval_sampleCorruptShares]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun corr => ?_))
  rw [padResidues_eq_polyResidues, sumResidues_eq, sumResidues_eq]
  have hb : ((corr.map fun p => mulAddRes (F.d κ) (F.q κ) (F.η κ)
      (polyResidues (decodePolyResidues (F.d κ) (F.q κ) aL).coeffs) p.1 p.2).map
      (decodePolyResidues (F.d κ) (F.q κ))).sum =
      (corr.map fun p =>
        decodePolyResidues (F.d κ) (F.q κ) aL * decodePolyResidues (F.d κ) (F.q κ) p.1 +
          (F.η κ : ZMod (F.q κ)) • decodePolyResidues (F.d κ) (F.q κ) p.2).sum := by
    simp only [List.map_map, Function.comp_def, mulAddRes_eq, decodePolyResidues_polyResidues]
  have hs : ((corr.map Prod.fst).map (decodePolyResidues (F.d κ) (F.q κ))).sum =
      (corr.map fun p => decodePolyResidues (F.d κ) (F.q κ) p.1).sum := by
    simp [List.map_map, Function.comp_def]
  rw [hb, hs]
  exact congrArg PMF.pure (Prod.ext (congrArg (fun x => encProd encBits encBits
    (encCorruptShares corr, x)) (ctWord_eq (⟨decodePolyResidues (F.d κ) (F.q κ) aL, _⟩ :
      Ciphertext (F.d κ) (F.q κ)))) rfl)

/-- `fullCoalitionKeyGen` is uniform strict PPT for unary `d, m`, binary `q, η`, and PPT
`sampleS, sampleEPk`. -/
theorem isPPTOn_fullCoalitionKeyGen {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (fullCoalitionKeyGen F m) := by
  have _ : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have _ := isPPTOn_sampleCorruptShares hm hS hEPk
  realize_ppt [fullCoalitionKeyGen, sumResidues, ctWord, mulAddRes]

/-- Explicit 0-query distinguishing adversary for full-coalition / zero-key breaks: chooses
`m₀ = encList encNat []` and `m₁ = encList encNat [F.q κ / 2]`, saves the public key view, sums
all exposed corrupt secret shares to form `sk`, evaluates `phaseWordResidues`, and outputs `true`
iff twice the centered magnitude of coordinate `0` is at least `F.q κ / 2`. -/
def fullCoalitionAdv (F : Family) : Encryption.AdversaryOf (List Bool) where
  choose κ pkView := pure ⟨⟨encList encNat [], encList encNat [F.q κ / 2]⟩, pkView⟩
  guess κ pkView ct :=
    let aux := ((Decoder.pair Decoder.bits Decoder.bits).decode pkView).1
    let corr := (Decoder.list (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.list Decoder.nat))).decode aux
    let sk := encList encNat (sumResidues (F.d κ) (F.q κ) (corr.map Prod.fst))
    let ph := phaseWordResidues (F.d κ) (F.q κ) sk ct
    let v := ph.headD 0 % F.q κ
    let c := min v (F.q κ - v)
    pure (decide (F.q κ / 2 ≤ 2 * c))

private theorem computableInPolyTime_halfBitDecision {F : Family}
    (hq : ComputableInPolyTime F.q encUnary encNat)
    {ph : ℕ × List Bool × List Bool → List ℕ}
    (hph : ComputableInPolyTime ph Encryption.encGuessInput (encList encNat)) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        decide (F.q x.1 / 2 ≤ 2 * min ((ph x).headD 0 % F.q x.1)
          (F.q x.1 - (ph x).headD 0 % F.q x.1)))
      Encryption.encGuessInput encBool := by
  have hqG : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => F.q x.1)
      Encryption.encGuessInput encNat := hq.comp' (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => (ph x).headD 0 % F.q x.1)
      Encryption.encGuessInput encNat := by realize_ppt
  have hw := ComputableInPolyTime.binary_sub' hqG hv
  have hc : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        min ((ph x).headD 0 % F.q x.1) (F.q x.1 - (ph x).headD 0 % F.q x.1))
      Encryption.encGuessInput encNat := by
    simp only [Nat.min_def]
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite (ComputableInPolyTime.binary_le' hv hw) hv hw
  exact ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_div' hqG (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hc)

open scoped Cslib.Crypto Cslib.Crypto.Encryption in
/-- `fullCoalitionAdv` is uniform strict PPT whenever `F.d` (unary) and `F.q` (binary) are
polynomial-time. -/
theorem isPPT_fullCoalitionAdv {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) :
    (fullCoalitionAdv F).IsPPT encBits := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime
        (fun x : ℕ × List Bool =>
          (⟨⟨encList encNat [], encList encNat [F.q x.1 / 2]⟩, x.2⟩ :
            Encryption.ChoiceOut (List Bool)))
        (encProd encUnary encBits) (Encryption.encChoiceOut encBits) := by
      have hm₀ : ComputableInPolyTime (fun _ : ℕ × List Bool => encList encNat [])
          (encProd encUnary encBits) encBits := ComputableInPolyTime.const _
      have hm₁ : ComputableInPolyTime (fun x : ℕ × List Bool => encList encNat [F.q x.1 / 2])
          (encProd encUnary encBits) encBits := by realize_ppt
      realize_ppt [Encryption.encChoiceOut]
    exact hch.isPPTOn
  · have hsk : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          sumResidues (F.d x.1) (F.q x.1)
            (((Decoder.list (Decoder.pair (Decoder.list Decoder.nat)
              (Decoder.list Decoder.nat))).decode
              ((Decoder.pair Decoder.bits Decoder.bits).decode x.2.1).1).map Prod.fst))
        Encryption.encGuessInput (encList encNat) := by realize_ppt [sumResidues]
    have hph : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          let aux := ((Decoder.pair Decoder.bits Decoder.bits).decode x.2.1).1
          let corr := (Decoder.list (Decoder.pair (Decoder.list Decoder.nat)
            (Decoder.list Decoder.nat))).decode aux
          let sk := encList encNat (sumResidues (F.d x.1) (F.q x.1) (corr.map Prod.fst))
          phaseWordResidues (F.d x.1) (F.q x.1) sk x.2.2)
        Encryption.encGuessInput (encList encNat) := by
      simp only [phaseWordResidues, Decoder.decode_enc]
      have h_sub : ∀ (s : ℕ × List Bool × List Bool → List ℕ),
          ComputableInPolyTime s Encryption.encGuessInput (encList encNat) →
          ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
            subResidues (F.q x.1)
              (padResidues (F.d x.1) (F.q x.1)
                ((decodeRLWEBatchResidues 1 (F.d x.1) x.2.2).2.headD []))
              (negacyclicMulResidues (F.d x.1) (F.q x.1)
                (padResidues (F.d x.1) (F.q x.1)
                  ((decodeRLWEBatchResidues 1 (F.d x.1) x.2.2).1.headD []))
                (padResidues (F.d x.1) (F.q x.1) (s x))))
            Encryption.encGuessInput (encList encNat) := fun s hs => by realize_ppt
      exact h_sub _ hsk
    exact (computableInPolyTime_halfBitDecision hq hph).isPPTOn

private theorem valMinAbs_half_add_ge {q B : ℕ} [NeZero q] (hB : B ≤ q / 2) (x : ℤ)
    (hx : |x| ≤ (B : ℤ)) :
    q / 2 - B ≤ (((x : ZMod q) + ((q / 2 : ℕ) : ZMod q)).valMinAbs).natAbs := by
  set z : ZMod q := (x : ZMod q) + ((q / 2 : ℕ) : ZMod q)
  have hvb := abs_le.mp hx
  have hmod : ((q / 2 : ℕ) : ℤ) + x ≡ z.valMinAbs [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff, ZMod.coe_valMinAbs z]
    simp only [z, Int.cast_add, Int.cast_natCast, add_comm]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hmb : z.valMinAbs.natAbs ≤ q / 2 := ZMod.natAbs_valMinAbs_le z
  by_cases hk0 : k = 0
  · subst hk0
    have hz_eq : z.valMinAbs = ((q / 2 : ℕ) : ℤ) + x := by linarith
    omega
  · have hqabs : (q : ℤ) ≤ |(q : ℤ) * k| := by
      rw [abs_mul, Int.abs_natCast]
      exact le_mul_of_one_le_right (Int.natCast_nonneg q) (Int.one_le_abs hk0)
    have hdiff : |(q : ℤ) * k| ≤ |z.valMinAbs| + |((q / 2 : ℕ) : ℤ)| + |x| := by
      have hk' : (q : ℤ) * k = z.valMinAbs - (((q / 2 : ℕ) : ℤ) + x) := by linarith
      rw [hk']
      linarith [abs_sub z.valMinAbs (((q / 2 : ℕ) : ℤ) + x),
        abs_add_le ((q / 2 : ℕ) : ℤ) x]
    have hq2_abs : |((q / 2 : ℕ) : ℤ)| = ((q / 2 : ℕ) : ℤ) :=
      abs_of_nonneg (Int.natCast_nonneg _)
    have hq_div : 2 * ((q / 2 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.mul_div_le q 2
    have hnat : ((q / 2 - B : ℕ) : ℤ) ≤ (z.valMinAbs.natAbs : ℤ) := by
      have h1 : ((q / 2 - B : ℕ) : ℤ) = ((q / 2 : ℕ) : ℤ) - (B : ℤ) := by omega
      rw [h1, Int.natCast_natAbs]
      linarith
    exact_mod_cast hnat

private theorem fullCoalitionAdv_guess_of_noise {d q : ℕ} [NeZero q] (hd : 1 ≤ d)
    {B : ℕ} (hB : 2 * B < q / 2) (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d)
    (corr : List (List ℕ × List ℕ))
    (hs_eq : (corr.map fun p => decodePolyResidues d q p.1).sum = s)
    (v : Negacyclic ℤ d) (hv : |v.coeffs ⟨0, hd⟩| ≤ (B : ℤ))
    (m0 : ℕ) (hm0 : m0 = 0 ∨ m0 = q / 2)
    (hph : ct.phase s =
      castPoly v + Negacyclic.ofCoeffs (fun i => if i.val = 0 then (m0 : ZMod q) else 0)) :
    let ph := phaseWordResidues d q
      (encList encNat (sumResidues d q (corr.map Prod.fst))) (encodeCiphertext ct)
    decide (q / 2 ≤ 2 * min (ph.headD 0 % q) (q - ph.headD 0 % q)) = decide (m0 = q / 2) := by
  intro ph
  have hsk_eq : decodePolyResidues d q (sumResidues d q (corr.map Prod.fst)) = s := by
    rw [sumResidues_eq, decodePolyResidues_polyResidues]
    simpa [List.map_map, Function.comp_def] using hs_eq
  have hhead : ph.headD 0 % q = ((v.coeffs ⟨0, hd⟩ : ZMod q) + (m0 : ZMod q)).val := by
    have hphw : ph = polyResidues (ct.phase s).coeffs := by
      simp [ph, phaseWordResidues_eq, hsk_eq]
    have hhd : (polyResidues (ct.phase s).coeffs).headD 0 = ((ct.phase s).coeffs ⟨0, hd⟩).val := by
      cases d with
      | zero => omega
      | succ d => simp [polyResidues]
    rw [hphw, hhd, Nat.mod_eq_of_lt (ZMod.val_lt _), hph]
    simp [coeffs_add, castPoly]
  rw [hhead, ← ZMod.valMinAbs_natAbs_eq_min]
  have hvb := abs_le.mp hv
  rcases hm0 with rfl | rfl
  · simp only [Nat.cast_zero, add_zero, show (0 : ℕ) ≠ q / 2 by omega, decide_false]
    have hspec := (ZMod.valMinAbs_spec (v.coeffs ⟨0, hd⟩ : ZMod q) (v.coeffs ⟨0, hd⟩)).mpr
      ⟨rfl, by omega, by omega⟩
    exact decide_eq_false (by omega)
  · simp only [decide_true]
    have hq_half_le := valMinAbs_half_add_ge (by omega : B ≤ q / 2) (v.coeffs ⟨0, hd⟩) hv
    exact decide_eq_true (by omega)

private theorem decode_half_bit_msg {d q : ℕ} (bit : Bool) :
    decodePolyResidues d q ((Decoder.list Decoder.nat).decode
      (if bit then encList encNat [q / 2] else encList encNat [])) =
      Negacyclic.ofCoeffs (fun i =>
        if i.val = 0 then ((if bit then q / 2 else 0 : ℕ) : ZMod q) else 0) := by
  cases bit with
  | false =>
    ext i
    rw [ite_eq_right Bool.false_ne_true, Decoder.decode_enc]
    simp [decodePolyResidues]
  | true =>
    ext i
    simp only [↓reduceIte, Decoder.decode_enc, decodePolyResidues, coeffs_ofCoeffs]
    cases i.val <;> simp

private theorem fullCoalition_pk_and_noise {F : Family} {m : ℕ → ℕ}
    {B_s B_e B_u B_e' : ℕ} (κ : ℕ) (hd : 1 ≤ F.d κ)
    (hS_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ ≠ 0 →
      ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      ∀ r : Fin (F.d κ), |((decodePolyResidues (F.d κ) (F.q κ) s).coeffs r).valMinAbs| ≤ (B_s : ℤ))
    (hE_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleEPk κ)).support,
      ∀ r : Fin (F.d κ), |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs r).valMinAbs| ≤ (B_e : ℤ))
    (hU_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ * B_e ≠ 0 →
      ∀ u ∈ (ProbComp.eval (F.sampleU κ)).support,
      ∀ r : Fin (F.d κ), |((decodePolyResidues (F.d κ) (F.q κ) u).coeffs r).valMinAbs| ≤ (B_u : ℤ))
    (hE0_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ * B_s ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleE0 κ)).support,
      ∀ r : Fin (F.d κ),
        |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs r).valMinAbs| ≤ (B_e' : ℤ))
    (hE1_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleE1 κ)).support,
        |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs ⟨0, hd⟩).valMinAbs| ≤ (B_e' : ℤ))
    (aL u e₀ e₁ : List ℕ) (corr : List (List ℕ × List ℕ)) (m0 : ℕ)
    (hcorr : corr ∈ (ProbComp.eval (OracleComp.replicate (m κ) do
      let s ← F.sampleS κ
      let e ← F.sampleEPk κ
      return (s, e))).support)
    (hu : u ∈ (ProbComp.eval (F.sampleU κ)).support)
    (he₀ : e₀ ∈ (ProbComp.eval (F.sampleE0 κ)).support)
    (he₁ : e₁ ∈ (ProbComp.eval (F.sampleE1 κ)).support) :
    ∃ (sZ : Negacyclic ℤ (F.d κ)) (pk : Ciphertext (F.d κ) (F.q κ)) (v : Negacyclic ℤ (F.d κ)),
      pk = ⟨decodePolyResidues (F.d κ) (F.q κ) aL,
        (corr.map fun p => decodePolyResidues (F.d κ) (F.q κ) aL *
          decodePolyResidues (F.d κ) (F.q κ) p.1 +
          (F.η κ : ZMod (F.q κ)) • decodePolyResidues (F.d κ) (F.q κ) p.2).sum⟩ ∧
      (corr.map fun p => decodePolyResidues (F.d κ) (F.q κ) p.1).sum = castPoly sZ ∧
      |v.coeffs ⟨0, hd⟩| ≤
        ((F.η κ * pkNoiseBound (F.d κ) (m κ * B_s) (m κ * B_e) B_u B_e' : ℕ) : ℤ) ∧
      (encryptDet (F.η κ) pk
        (decodePolyResidues (F.d κ) (F.q κ) u) (decodePolyResidues (F.d κ) (F.q κ) e₀)
        (decodePolyResidues (F.d κ) (F.q κ) e₁)
        (Negacyclic.ofCoeffs (fun i => if i.val = 0 then (m0 : ZMod (F.q κ)) else 0))).phase
        (castPoly sZ) =
        castPoly v +
          Negacyclic.ofCoeffs (fun i => if i.val = 0 then (m0 : ZMod (F.q κ)) else 0) := by
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hcorr
  let liftP (p : Negacyclic (ZMod (F.q κ)) (F.d κ)) : Negacyclic ℤ (F.d κ) :=
    Negacyclic.ofCoeffs fun r => (p.coeffs r).valMinAbs
  have hcast (p : Negacyclic (ZMod (F.q κ)) (F.d κ)) : castPoly (liftP p) = p :=
    Negacyclic.ext (funext fun r => by simp [liftP, castPoly, ZMod.coe_valMinAbs])
  let dec (l : List ℕ) := decodePolyResidues (F.d κ) (F.q κ) l
  let sZ := (corr.map fun p => liftP (dec p.1)).sum
  let eZ := (corr.map fun p => liftP (dec p.2)).sum
  have hsum (f : List ℕ × List ℕ → List ℕ) :
      castPoly (corr.map fun p => liftP (dec (f p))).sum = (corr.map fun p => dec (f p)).sum := by
    simp [map_list_sum, List.map_map, Function.comp_def, hcast]
  have hpk_eq : keyGenDet (F.η κ) (castPoly sZ) (dec aL) (castPoly eZ) =
      ⟨dec aL, (corr.map fun p => dec aL * dec p.1 + (F.η κ : ZMod (F.q κ)) • dec p.2).sum⟩ :=
    Ciphertext.ext rfl (by
      change _ = corruptBodySum (F.d κ) (F.q κ) (F.η κ) _ corr
      rw [corruptBodySum_eq, ← hsum Prod.fst, ← hsum Prod.snd]
      rfl)
  by_cases hη0 : (F.η κ : ZMod (F.q κ)) = 0
  · refine ⟨sZ, _, 0, hpk_eq, (hsum Prod.fst).symm, by positivity, ?_⟩
    simp [encryptDet, keyGenDet, Ciphertext.phase, hη0]
    ring
  have hpair (p : List ℕ × List ℕ) (hp : p ∈ corr) :
      p.1 ∈ (ProbComp.eval (F.sampleS κ)).support ∧ p.2 ∈ (ProbComp.eval (F.sampleEPk κ)).support :=
    by obtain ⟨s, hs, e, he, hpe⟩ : ∃ s ∈ (ProbComp.eval (F.sampleS κ)).support,
          ∃ e ∈ (ProbComp.eval (F.sampleEPk κ)).support, (s, e) = p := by
            simpa [pmf_norm, PMF.mem_support_bind_iff] using hmem p hp
       exact hpe ▸ ⟨hs, he⟩
  have hmul_bd {A B : ℕ} (x y : Negacyclic ℤ (F.d κ)) (hx : ∀ r, |x.coeffs r| ≤ (A : ℤ))
      (hy : A ≠ 0 → ∀ r, |y.coeffs r| ≤ (B : ℤ)) :
      |(x * y).coeffs ⟨0, hd⟩| ≤ ((F.d κ * A * B : ℕ) : ℤ) :=
    if h : A = 0 then by simp [show x = 0 from Negacyclic.ext (funext fun r =>
      abs_nonpos_iff.mp (by simpa [h] using hx r)), h]
    else by simpa only [coeffs_mul, Nat.cast_mul, mul_assoc] using
      abs_negacyclicMul_le hx (hy h) ⟨0, hd⟩
  have hbd (f : List ℕ × List ℕ → List ℕ) (B : ℕ)
      (h : m κ ≠ 0 → ∀ p ∈ corr, ∀ r, |(liftP (dec (f p))).coeffs r| ≤ (B : ℤ)) (r) :
      |((corr.map fun p => liftP (dec (f p))).sum).coeffs r| ≤ ((m κ * B : ℕ) : ℤ) :=
    if hm : m κ = 0 then by simp [List.eq_nil_of_length_eq_zero (hlen.trans hm), hm]
    else sum_list_poly_coeffs_le corr hlen _ (h hm) r
  have hs_bd := hbd Prod.fst B_s (fun hm p hp => hS_bd hη0 hm p.1 (hpair p hp).1)
  have he_bd := hbd Prod.snd B_e (fun hm p hp => hE_bd hη0 hm p.2 (hpair p hp).2)
  refine ⟨sZ, _, (F.η κ : ℤ) • (eZ * liftP (dec u) + liftP (dec e₁) - liftP (dec e₀) * sZ),
    hpk_eq, (hsum Prod.fst).symm, ?_, ?_⟩
  · have hme := hmul_bd eZ (liftP (dec u)) he_bd (fun h => hU_bd hη0 h u hu)
    have hms := hmul_bd sZ (liftP (dec e₀)) hs_bd (fun h => hE0_bd hη0 h e₀ he₀)
    simp only [coeffs_smul, coeffs_sub, coeffs_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul, abs_mul, Int.abs_natCast, mul_comm (liftP (dec e₀)) sZ, pkNoiseBound,
      Nat.cast_add, Nat.cast_mul] at hme hms ⊢
    refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
    linarith [abs_sub ((eZ * liftP (dec u)).coeffs ⟨0, hd⟩ + (liftP (dec e₁)).coeffs ⟨0, hd⟩)
        ((sZ * liftP (dec e₀)).coeffs ⟨0, hd⟩),
      abs_add_le ((eZ * liftP (dec u)).coeffs ⟨0, hd⟩) ((liftP (dec e₁)).coeffs ⟨0, hd⟩),
      hE1_bd hη0 e₁ he₁]
  · rw [← hcast (dec u), ← hcast (dec e₀), ← hcast (dec e₁), phase_encryptDet_keyGenDet,
      BGV.castPoly_smul_nat]
    simp only [hcast, map_sub, map_add, map_mul, Algebra.smul_def, add_comm, dec]

/-- **Exact `Adv = 1` full-coalition break**: when no honest party remains (`fullCoalitionKeyGen`),
`fullCoalitionAdv` achieves exact `Encryption.advantage = 1` whenever `1 ≤ F.d κ`,
`2 * (F.η κ * pkNoiseBound) < F.q κ / 2` (which forces `2 ≤ F.q κ`), and (when
`(F.η κ : ZMod (F.q κ)) ≠ 0`) all sampled values satisfy the corresponding support bounds
(with zero-factor guards and `hE1_bd` only on coordinate `⟨0, hd⟩`). -/
theorem advantage_fullCoalition_eq_one {F : Family} {m : ℕ → ℕ}
    {B_s B_e B_u B_e' : ℕ} (κ : ℕ) (hd : 1 ≤ F.d κ)
    (hS_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ ≠ 0 →
      ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      ∀ r : Fin (F.d κ), |((decodePolyResidues (F.d κ) (F.q κ) s).coeffs r).valMinAbs| ≤ (B_s : ℤ))
    (hE_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleEPk κ)).support,
      ∀ r : Fin (F.d κ), |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs r).valMinAbs| ≤ (B_e : ℤ))
    (hU_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ * B_e ≠ 0 →
      ∀ u ∈ (ProbComp.eval (F.sampleU κ)).support,
      ∀ r : Fin (F.d κ), |((decodePolyResidues (F.d κ) (F.q κ) u).coeffs r).valMinAbs| ≤ (B_u : ℤ))
    (hE0_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 → m κ * B_s ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleE0 κ)).support,
      ∀ r : Fin (F.d κ),
        |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs r).valMinAbs| ≤ (B_e' : ℤ))
    (hE1_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleE1 κ)).support,
        |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs ⟨0, hd⟩).valMinAbs| ≤ (B_e' : ℤ))
    (hB : 2 * (F.η κ * pkNoiseBound (F.d κ) (m κ * B_s) (m κ * B_e) B_u B_e') < F.q κ / 2) :
    Encryption.advantage
      (Encryption.game (fullCoalitionKeyGen F m) (encryptWithAuxKey F) (fullCoalitionAdv F))
      κ = 1 := by
  have hbit (bit : Bool) :
      ProbComp.eval (Encryption.game (fullCoalitionKeyGen F m) (encryptWithAuxKey F)
        (fullCoalitionAdv F) bit κ) = PMF.pure bit := by
    rw [Encryption.eval_gameOn, eval_fullCoalitionKeyGen]
    simp only [pmf_norm, fullCoalitionAdv, encryptWithAuxKey_encProd, Family.eval_encrypt,
      Decoder.decode_enc, ↓reduceIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun aL _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun corr hcorr =>
      PMF.bind_eq_pure_of_forall_mem_support fun u hu =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₀ he₀ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => ?_
    let m0 := if bit then F.q κ / 2 else 0
    obtain ⟨sZ, pk, v, hpk, hs_eq, hv_bd, hph⟩ := fullCoalition_pk_and_noise κ hd
      hS_bd hE_bd hU_bd hE0_bd hE1_bd aL u e₀ e₁ corr m0 hcorr hu he₀ he₁
    rw [← hpk, decode_half_bit_msg (d := F.d κ) (q := F.q κ) bit]
    refine congrArg PMF.pure ?_
    have hg := fullCoalitionAdv_guess_of_noise hd hB _ (castPoly sZ) corr hs_eq v hv_bd
      m0 (by cases bit <;> simp [m0]) hph
    have hdec_eq : decide (m0 = F.q κ / 2) = bit := by
      cases bit <;> simp [m0]
      omega
    exact hg.trans hdec_eq
  rw [Encryption.advantage, hbit false, hbit true, Game.advantage_pure_of_ne Bool.false_ne_true]

/-- **Necessity of at least one honest party**: when zero honest parties remain and the
full-coalition break hypotheses (with `κ`-indexed bounds) hold frequently as `κ → ∞`,
`fullCoalitionKeyGen` is NOT `Encryption.INDCPAOf` (against `encryptWithAuxKey F`). -/
theorem not_indCPAOf_fullCoalition {F : Family} {m : ℕ → ℕ}
    {B_s B_e B_u B_e' : ℕ → ℕ}
    (hd_ppt : ComputableInPolyTime F.d encUnary encUnary)
    (hq_ppt : ComputableInPolyTime F.q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop, ∃ hd : 1 ≤ F.d κ,
      ((F.η κ : ZMod (F.q κ)) ≠ 0 → m κ ≠ 0 → ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
        ∀ r : Fin (F.d κ),
          |((decodePolyResidues (F.d κ) (F.q κ) s).coeffs r).valMinAbs| ≤ (B_s κ : ℤ)) ∧
      ((F.η κ : ZMod (F.q κ)) ≠ 0 → m κ ≠ 0 → ∀ e ∈ (ProbComp.eval (F.sampleEPk κ)).support,
        ∀ r : Fin (F.d κ),
          |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs r).valMinAbs| ≤ (B_e κ : ℤ)) ∧
      ((F.η κ : ZMod (F.q κ)) ≠ 0 → m κ * B_e κ ≠ 0 → ∀ u ∈ (ProbComp.eval (F.sampleU κ)).support,
        ∀ r : Fin (F.d κ),
          |((decodePolyResidues (F.d κ) (F.q κ) u).coeffs r).valMinAbs| ≤ (B_u κ : ℤ)) ∧
      ((F.η κ : ZMod (F.q κ)) ≠ 0 → m κ * B_s κ ≠ 0 → ∀ e ∈ (ProbComp.eval (F.sampleE0 κ)).support,
        ∀ r : Fin (F.d κ),
          |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs r).valMinAbs| ≤ (B_e' κ : ℤ)) ∧
      ((F.η κ : ZMod (F.q κ)) ≠ 0 → ∀ e ∈ (ProbComp.eval (F.sampleE1 κ)).support,
        |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs ⟨0, hd⟩).valMinAbs| ≤ (B_e' κ : ℤ)) ∧
      2 * (F.η κ * pkNoiseBound (F.d κ) (m κ * B_s κ) (m κ * B_e κ) (B_u κ) (B_e' κ)) <
        F.q κ / 2) :
    ¬ Encryption.INDCPAOf encBits (fullCoalitionKeyGen F m) (encryptWithAuxKey F) :=
  fun hind => not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun κ ⟨hd, hS, hE, hU, hE0, hE1, hB⟩ =>
      (advantage_fullCoalition_eq_one κ hd hS hE hU hE0 hE1 hB).ge)
    (hind (fullCoalitionAdv F) (isPPT_fullCoalitionAdv hd_ppt hq_ppt))

/-- **Rushing rogue-key cancellation for collective `PK`, `AutKey`, and 2-round `RKG`**: given
arbitrary honest shares `(pk_h, autk_h, r1_h, r2_h)` under an unknown secret `s_h`, a single
rushing corrupt party cancels each share body/ciphertext to install an arbitrary adversary-chosen
key `(s_adv, e_adv, eAut_adv)` and target `RKG` keys `(h0_adv, rlk_adv)`. -/
theorem rogueKey_collective_evalKeys {d q ℓ : ℕ} (η b k : ℕ) (hk : Odd k)
    (a : Negacyclic (ZMod q) d) (aAut : Fin ℓ → Negacyclic (ZMod q) d)
    (pk_h : Ciphertext d q) (autk_h r1_h r2_h : KeySwitchKey d q ℓ)
    (s_adv e_adv : Negacyclic (ZMod q) d) (eAut_adv : Fin ℓ → Negacyclic (ZMod q) d)
    (h0_adv rlk_adv : KeySwitchKey d q ℓ) :
    let pk_r : Ciphertext d q := ⟨a, (keyGenDet η s_adv a e_adv).body - pk_h.body⟩
    let autk_t := ThresholdFHE.collectiveAutKeyShare η b k hk aAut s_adv eAut_adv
    let autk_r : KeySwitchKey d q ℓ :=
      ⟨fun j => ⟨aAut j, (autk_t.entries j).body - (autk_h.entries j).body⟩⟩
    let r1_r : KeySwitchKey d q ℓ := ⟨fun j => h0_adv.entries j - r1_h.entries j⟩
    let r2_r : KeySwitchKey d q ℓ := ⟨fun j => rlk_adv.entries j - r2_h.entries j⟩
    ThresholdFHE.collectivePK a ![pk_h, pk_r] = keyGenDet η s_adv a e_adv ∧
      ThresholdFHE.collectiveAutKey aAut ![autk_h, autk_r] = autk_t ∧
      ThresholdFHE.sumKeySwitchKeys ![r1_h, r1_r] = h0_adv ∧
      ThresholdFHE.sumKeySwitchKeys ![r2_h, r2_r] = rlk_adv := by
  refine ⟨Ciphertext.ext rfl (by simp [ThresholdFHE.collectivePK, Fin.sum_univ_two]),
    congrArg KeySwitchKey.mk (funext fun j => Ciphertext.ext
      (by simp [keyGenDet])
      (by simp [Fin.sum_univ_two, ThresholdFHE.collectiveAutKeyShare])),
    congrArg KeySwitchKey.mk (funext fun j => Ciphertext.ext
      (by simp [Fin.sum_univ_two])
      (by simp [Fin.sum_univ_two])),
    congrArg KeySwitchKey.mk (funext fun j => Ciphertext.ext
      (by simp [Fin.sum_univ_two])
      (by simp [Fin.sum_univ_two]))⟩

private theorem ctWord_zero_body_eq {d q : ℕ} [NeZero q] (a : Negacyclic (ZMod q) d) :
    ctWord d q (polyResidues (decodePolyResidues d q (polyResidues a.coeffs)).coeffs)
      (List.replicate d 0) = encodeCiphertext (⟨a, 0⟩ : Ciphertext d q) := by
  have hz : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [decodePolyResidues_polyResidues, hz]
  exact ctWord_eq (⟨a, 0⟩ : Ciphertext d q)

/-- **Exact `Adv = 1` rushing rogue-key break**: if a rushing party cancels the honest public-key
share body (`⟨a, -pk_h.body⟩`, installing `s_adv = 0, e_adv = 0` via
`rogueKey_collective_evalKeys`), then `fullCoalitionAdv` achieves exact `Encryption.advantage = 1`
whenever `1 ≤ F.d κ`, `2 * (F.η κ * B_e') < F.q κ / 2` (which forces `2 ≤ F.q κ`), and (when
`(F.η κ : ZMod (F.q κ)) ≠ 0`) coordinate `⟨0, hd⟩` of `sampleE1` is bounded by `B_e'` (with no
norm bounds required on the honest secret, public-key error, `u`, or `e₀`). -/
theorem rogueKey_advantage_eq_one {F : Family} {B_e' : ℕ} (κ : ℕ)
    (hd : 1 ≤ F.d κ)
    (hE1_bd : (F.η κ : ZMod (F.q κ)) ≠ 0 →
      ∀ e ∈ (ProbComp.eval (F.sampleE1 κ)).support,
        |((decodePolyResidues (F.d κ) (F.q κ) e).coeffs ⟨0, hd⟩).valMinAbs| ≤ (B_e' : ℤ))
    (hB : 2 * (F.η κ * B_e') < F.q κ / 2) :
    let rogueKeyGen (κ' : ℕ) : ProbComp (List Bool × List Bool) := do
      let (pk_h, sk_h) ← F.keyGen κ'
      let key := decodeRLWEBatchResidues 1 (F.d κ') pk_h
      let a := padResidues (F.d κ') (F.q κ') (key.1.headD [])
      let pk_agg := ctWord (F.d κ') (F.q κ') a (List.replicate (F.d κ') 0)
      return (encProd encBits encBits (encCorruptShares [], pk_agg), sk_h)
    Encryption.advantage
      (Encryption.game rogueKeyGen (encryptWithAuxKey F) (fullCoalitionAdv F)) κ = 1 := by
  intro rogueKeyGen
  have hbit (bit : Bool) :
      ProbComp.eval (Encryption.game rogueKeyGen (encryptWithAuxKey F)
        (fullCoalitionAdv F) bit κ) = PMF.pure bit := by
    rw [Encryption.eval_gameOn]
    simp only [rogueKeyGen, pmf_norm, Family.eval_keyGen, decode_encodeCiphertext,
      List.headD_cons, padResidues_eq_polyResidues, fullCoalitionAdv, encryptWithAuxKey_encProd,
      Decoder.decode_enc, ↓reduceIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun aL _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun s_h _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e_h _ => ?_
    dsimp only [keyGenDet]
    rw [ctWord_zero_body_eq (decodePolyResidues (F.d κ) (F.q κ) aL), Family.eval_encrypt]
    simp only [pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun u _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₀ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ => congrArg PMF.pure ?_
    let e₁Z : Negacyclic ℤ (F.d κ) :=
      Negacyclic.ofCoeffs fun r => ((decodePolyResidues (F.d κ) (F.q κ) e₁).coeffs r).valMinAbs
    let v : Negacyclic ℤ (F.d κ) :=
      if (F.η κ : ZMod (F.q κ)) = 0 then 0 else (F.η κ : ℤ) • e₁Z
    let m0 := if bit then F.q κ / 2 else 0
    have hph : (encryptDet (F.η κ) ⟨decodePolyResidues (F.d κ) (F.q κ) aL, 0⟩
        (decodePolyResidues (F.d κ) (F.q κ) u) (decodePolyResidues (F.d κ) (F.q κ) e₀)
        (decodePolyResidues (F.d κ) (F.q κ) e₁)
        (Negacyclic.ofCoeffs (fun i => if i.val = 0 then (m0 : ZMod (F.q κ)) else 0))).phase 0 =
        castPoly v +
          Negacyclic.ofCoeffs (fun i => if i.val = 0 then (m0 : ZMod (F.q κ)) else 0) := by
      have he₁c : castPoly e₁Z = decodePolyResidues (F.d κ) (F.q κ) e₁ :=
        Negacyclic.ext (funext fun r => by simp [e₁Z, castPoly, ZMod.coe_valMinAbs])
      rw [phase_encryptDet]
      by_cases hη0 : (F.η κ : ZMod (F.q κ)) = 0 <;> simp [v, hη0, Ciphertext.phase, he₁c,
        Algebra.smul_def]
    have hv_bd : |v.coeffs ⟨0, hd⟩| ≤ ((F.η κ * B_e' : ℕ) : ℤ) := by
      by_cases hη0 : (F.η κ : ZMod (F.q κ)) = 0
      · simp only [v, hη0, ↓reduceIte, coeffs_zero, Pi.zero_apply, abs_zero]
        positivity
      · simp only [v, hη0, ↓reduceIte, e₁Z, coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          Int.abs_natCast, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (hE1_bd hη0 e₁ he₁) (Int.natCast_nonneg _)
    rw [decode_half_bit_msg (d := F.d κ) (q := F.q κ) bit]
    have hg := fullCoalitionAdv_guess_of_noise hd hB _ 0 [] (by simp) v hv_bd m0
      (by cases bit <;> simp [m0]) hph
    have hdec_eq : decide (m0 = F.q κ / 2) = bit := by
      cases bit <;> simp [m0]
      omega
    exact hg.trans hdec_eq
  rw [Encryption.advantage, hbit false, hbit true, Game.advantage_pure_of_ne Bool.false_ne_true]

/-! ### 4. Inline Witnesses -/

-- W1a: Nonzero `m = 1` (`n = 2`), `d = 2, q = 257, t = 2, b = 1, ℓ = 9` collective AutKey
-- correctness and decryption witness clearing `collective_aut_bgv_decrypt_eq` (`170 < 257`) and
-- matching word-level `collectiveAutKeyWord` and `automorphKeySwitchResidues`.
private example :
    let a257 : Negacyclic (ZMod 257) 2 := ofCoeffs ![5, 7]
    let aAut : Fin 9 → Negacyclic (ZMod 257) 2 := fun j => ofCoeffs ![(j.val : ZMod 257) + 3, 2]
    let s : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let eAut : Fin 2 → Fin 9 → Negacyclic ℤ 2 := fun i _ =>
      ofCoeffs ![if i = 0 then 1 else -1, 0]
    let eSm : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![1, 0]]
    let u : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
    let m : Negacyclic (ZMod 2) 2 := ofCoeffs ![1, 1]
    let pkShares : Fin 2 → Ciphertext 2 257 := fun i =>
      keyGenDet 2 (castPoly (s i)) a257 (castPoly (e i))
    let autShares : Fin 2 → KeySwitchKey 2 257 9 := fun i =>
      ThresholdFHE.collectiveAutKeyShare 2 1 3 (by decide) aAut (castPoly (s i))
        (fun j => castPoly (eAut i j))
    let pk := ThresholdFHE.collectivePK a257 pkShares
    let ct := encryptDet 2 pk (castPoly u) 0 0 (castPoly (centerLiftPoly m))
    let autk := ThresholdFHE.collectiveAutKey aAut autShares
    let ctAut := automorphKeySwitch 1 9 3 (by decide) autk ct
    s 0 ≠ s 1 ∧
      collectiveAutKeyWord 2 257 9 (List.ofFn fun j => polyResidues (aAut j).coeffs)
        (List.ofFn fun i => kskResidues (autShares i)) = some (kskResidues autk) ∧
      automorphKeySwitchResidues 2 257 1 9 3 (kskResidues autk) (ctResidues ct) = ctResidues ctAut ∧
      ThresholdFHE.bgvDecrypt 2 Finset.univ ctAut
        (fun i => ThresholdFHE.bgvPartial 2 ctAut (castPoly (s i)) (eSm i)) =
          galoisAutomorph 3 (by decide) m := by
  intro a257 aAut s e eAut eSm u m pkShares autShares pk ct autk ctAut
  have hs_ne : s 0 ≠ s 1 := fun h => by
    have := congrArg (fun p => p.coeffs 0) h
    simp [s] at this
  have haut_ok := collective_aut_bgv_decrypt_eq (d := 2) (t := 2) (q := 257) (ℓ := 9) (n := 2)
    (b := 1) (k := 3) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 0) (B_aut := 1) (B_sm := 1)
    (fun _ => by decide) (by decide) (fun _ _ => by decide) (fun _ _ _ => by decide) a257 aAut
    s e eSm eAut u 0 0 m pkShares autShares
    (fun _ => rfl) (fun _ => rfl)
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [s])
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [e])
    (fun _ r => by fin_cases r <;> simp [u])
    (fun _ _ => by simp) (fun _ => by simp)
    (fun i _ r => by fin_cases i <;> fin_cases r <;> simp [eAut])
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [eSm])
    (fun _ _ => by norm_num [pkNoiseBound])
  exact ⟨hs_ne, collectiveAutKeyWord_eq (fun hd _ => by omega) aAut autShares,
    automorphKeySwitchResidues_eq 1 3 (by decide) autk ct, haut_ok⟩

-- W2a: Boundary witness covering `m = 0`, `d = 0`, `ℓ = 0`, `q = 0` on `collectiveAutKeyWord_eq`,
-- empty-share `none` rejection, and `collective_aut_bgv_decrypt_eq` at `(d = 0, t = 0, k = 3,
-- q = 0)`, `(t = 1, q = 0)`, `n = 0`, and `B_s = 0` without `hq`.
private example :
    let F0 : Family :=
      { d := fun _ => 0, q := fun _ => 17, η := fun _ => 1
        sampleS := fun _ => pure [], sampleEPk := fun _ => pure []
        sampleU := fun _ => pure [], sampleE0 := fun _ => pure []
        sampleE1 := fun _ => pure [] }
    collectiveAutKeyWord 0 17 0 [] [] = none ∧
      collectiveAutKeyWord 0 17 0 [] [[]] = some [] ∧
      collectiveAutKeyWord 0 0 0
        (List.ofFn fun _ : Fin 0 => polyResidues ((0 : Negacyclic (ZMod 0) 0).coeffs))
        (List.ofFn fun _ : Fin 1 => kskResidues (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0)) =
        some (kskResidues (ThresholdFHE.collectiveAutKey (fun _ : Fin 0 => 0)
          (fun _ : Fin 1 => (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0)))) ∧
      (∀ (m : Negacyclic (ZMod 0) 0),
        let ct := encryptDet 0 (ThresholdFHE.collectivePK (0 : Negacyclic (ZMod 0) 0)
          (Fin.elim0 : Fin 0 → Ciphertext 0 0)) 0 0 0 (castPoly (centerLiftPoly m))
        let autk := ThresholdFHE.collectiveAutKey (fun _ : Fin 0 => 0)
          (Fin.elim0 : Fin 0 → KeySwitchKey 0 0 0)
        ThresholdFHE.bgvDecrypt 0 Finset.univ (automorphKeySwitch 1 0 3 (by decide) autk ct)
          (fun i => Fin.elim0 i) = galoisAutomorph 3 (by decide) m) ∧
      (∀ (m : Negacyclic (ZMod 1) 2),
        let ct := encryptDet 1 (ThresholdFHE.collectivePK (0 : Negacyclic (ZMod 0) 2)
          (fun _ : Fin 1 => keyGenDet 1 0 0 0)) 0 0 0 (castPoly (centerLiftPoly m))
        let autk := ThresholdFHE.collectiveAutKey (fun _ : Fin 0 => 0)
          (fun _ : Fin 1 => ThresholdFHE.collectiveAutKeyShare 1 1 3 (by decide)
            (fun _ => 0) 0 (fun _ => 0))
        let ct' := automorphKeySwitch 1 0 3 (by decide) autk ct
        ThresholdFHE.bgvDecrypt 1 Finset.univ ct'
          (fun _ : Fin 1 => ThresholdFHE.bgvPartial 1 ct' 0 0) = galoisAutomorph 3 (by decide) m) ∧
      (∀ (a : Negacyclic (ZMod 17) 2) (m : Negacyclic (ZMod 2) 2),
        let ct := encryptDet 2 (ThresholdFHE.collectivePK a
          (fun _ : Fin 1 => keyGenDet 2 0 a 0)) 0 0 0 (castPoly (centerLiftPoly m))
        let autk := ThresholdFHE.collectiveAutKey (fun _ : Fin 1 => 0)
          (fun _ : Fin 1 => ThresholdFHE.collectiveAutKeyShare 2 1 3 (by decide)
            (fun _ => 0) 0 (fun _ => 0))
        let ct' := automorphKeySwitch 1 1 3 (by decide) autk ct
        ThresholdFHE.bgvDecrypt 2 Finset.univ ct'
          (fun _ : Fin 1 => ThresholdFHE.bgvPartial 2 ct' 0 0) = galoisAutomorph 3 (by decide) m) ∧
      (∀ (a : Negacyclic (ZMod 17) 2) (m : Negacyclic (ZMod 2) 2),
        let ct := encryptDet 2 (ThresholdFHE.collectivePK a
          (Fin.elim0 : Fin 0 → Ciphertext 2 17)) 0 0 0 (castPoly (centerLiftPoly m))
        let autk := ThresholdFHE.collectiveAutKey (fun _ : Fin 0 => 0)
          (Fin.elim0 : Fin 0 → KeySwitchKey 2 17 0)
        ThresholdFHE.bgvDecrypt 2 Finset.univ (automorphKeySwitch 1 0 3 (by decide) autk ct)
          (fun i => Fin.elim0 i) = galoisAutomorph 3 (by decide) m) ∧
      (encProd encBits encBits
          (encProd encBits encBits
            (encCorruptAutView ([], []), encKeySwitchKeyResidues []),
            encodeCiphertext (⟨0, 0⟩ : Ciphertext 0 17)),
        encList encNat []) ∈
        (ProbComp.eval (passiveCollectiveKeyGenWithAut F0 (fun _ => 0) (fun _ => 1) (fun _ => 0)
          (fun _ => 3) 0)).support := by
  intro F0
  refine ⟨collectiveAutKeyWord_nil 0 17 0 [], rfl,
    collectiveAutKeyWord_eq (fun h _ => (h rfl).elim) _ _,
    fun m => collective_aut_bgv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_aut := 0) (B_sm := 0) (fun h => (h rfl).elim) (by decide) (fun h _ => (h rfl).elim)
      (fun h _ _ => (h rfl).elim) 0 (fun _ => 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      0 0 0 m _ _ (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ => by simp) (fun i => i.elim0)
      (fun i => i.elim0) (fun h _ => (h rfl).elim),
    fun m => collective_aut_bgv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_aut := 0) (B_sm := 0) (fun _ => by decide) (by decide) (fun _ h => (h rfl).elim)
      (fun _ h _ => (h rfl).elim) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ => 0) 0 0 0 m _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp)
      (fun _ _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ => by simp) (fun _ h => (h rfl).elim),
    fun a m => collective_aut_bgv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_aut := 0) (B_sm := 0) (fun _ => by decide) (by decide) (fun _ _ => by decide)
      (fun _ _ h => (h rfl).elim) a (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ => 0) 0 0 0 m _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp)
      (fun _ _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by norm_num [pkNoiseBound]),
    fun a m => collective_aut_bgv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_aut := 0) (B_sm := 0) (fun _ => by decide) (by decide) (fun _ _ => by decide)
      (fun _ _ h => (h rfl).elim) a (fun _ => 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      0 0 0 m _ _ (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ => by simp) (fun i => i.elim0)
      (fun i => i.elim0) (fun _ _ => by norm_num [pkNoiseBound]),
    ?_⟩
  rw [eval_passiveCollectiveKeyGenWithAut F0 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 3)
    0 (by decide)]
  have hz : ∀ p : Negacyclic (ZMod 17) 0, p = 0 := fun p =>
    Negacyclic.ext (funext fun i => i.elim0)
  simp only [F0, pmf_norm, kskResidues, List.ofFn_zero, ThresholdFHE.collectivePK,
    ThresholdFHE.collectiveAutKey, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    ProbComp.mem_support_replicate_iff, List.length_eq_zero_iff]
  refine ⟨[], ⟨rfl, fun _ h => nomatch h⟩, [], ⟨rfl, fun _ h => nomatch h⟩,
    [], ⟨rfl, fun _ h => nomatch h⟩, [], ⟨rfl, fun _ h => nomatch h⟩,
    [], ⟨rfl, fun _ h => nomatch h⟩, ?_⟩
  rw [Fin.sum_univ_one, Fin.cons_zero, Fin.sum_univ_one, Fin.cons_zero,
    hz (decodePolyResidues 0 17 []), hz (keyGenDet 1 0 0 0).body]
  rfl

-- W3: Closed `Adv = 1` negative witnesses at `d = 2, q = 257, η = 1` (with unbounded coord-1
-- `e₁ = [1, 200]`) and modular-zero `η = 4, q = 4`, instantiating `advantage_fullCoalition_eq_one`,
-- `not_indCPAOf_fullCoalition`, `rogueKey_collective_evalKeys`, and `rogueKey_advantage_eq_one`.
private example :
    let F : Family :=
      { d := fun _ => 2, q := fun _ => 257, η := fun _ => 1
        sampleS := fun _ => pure [1, 0], sampleEPk := fun _ => pure [1, 0]
        sampleU := fun _ => pure [1, 0], sampleE0 := fun _ => pure [1, 0]
        sampleE1 := fun _ => pure [1, 200] }
    let F0η : Family :=
      { d := fun _ => 2, q := fun _ => 4, η := fun _ => 4
        sampleS := fun _ => pure [10, 20], sampleEPk := fun _ => pure [10, 20]
        sampleU := fun _ => pure [10, 20], sampleE0 := fun _ => pure [10, 20]
        sampleE1 := fun _ => pure [10, 20] }
    Encryption.advantage
        (Encryption.game (fullCoalitionKeyGen F (fun _ => 2)) (encryptWithAuxKey F)
          (fullCoalitionAdv F)) 0 = 1 ∧
      Encryption.advantage
        (Encryption.game (fullCoalitionKeyGen F0η (fun _ => 2)) (encryptWithAuxKey F0η)
          (fullCoalitionAdv F0η)) 0 = 1 ∧
      ¬ Encryption.INDCPAOf encBits (fullCoalitionKeyGen F (fun _ => 2)) (encryptWithAuxKey F) ∧
      (∀ (a : Negacyclic (ZMod 257) 2) (aAut : Fin 2 → Negacyclic (ZMod 257) 2)
          (pk_h : Ciphertext 2 257) (autk_h r1_h r2_h : KeySwitchKey 2 257 2),
        let pk_r : Ciphertext 2 257 := ⟨a, (keyGenDet 1 0 a 0).body - pk_h.body⟩
        let autk_t := ThresholdFHE.collectiveAutKeyShare 1 4 3 (by decide) aAut 0 (fun _ => 0)
        let autk_r : KeySwitchKey 2 257 2 :=
          ⟨fun j => ⟨aAut j, (autk_t.entries j).body - (autk_h.entries j).body⟩⟩
        let r1_r : KeySwitchKey 2 257 2 := ⟨fun j => 0 - r1_h.entries j⟩
        let r2_r : KeySwitchKey 2 257 2 := ⟨fun j => 0 - r2_h.entries j⟩
        ThresholdFHE.collectivePK a ![pk_h, pk_r] = keyGenDet 1 0 a 0 ∧
          ThresholdFHE.collectiveAutKey aAut ![autk_h, autk_r] = autk_t ∧
          ThresholdFHE.sumKeySwitchKeys ![r1_h, r1_r] = ⟨fun _ => 0⟩ ∧
          ThresholdFHE.sumKeySwitchKeys ![r2_h, r2_r] = ⟨fun _ => 0⟩) ∧
      Encryption.advantage
        (Encryption.game (fun κ' => do
          let (pk_h, sk_h) ← F.keyGen κ'
          let key := decodeRLWEBatchResidues 1 (F.d κ') pk_h
          let a := padResidues (F.d κ') (F.q κ') (key.1.headD [])
          let pk_agg := ctWord (F.d κ') (F.q κ') a (List.replicate (F.d κ') 0)
          return (encProd encBits encBits (encCorruptShares [], pk_agg), sk_h))
          (encryptWithAuxKey F) (fullCoalitionAdv F)) 0 = 1 := by
  intro F F0η
  have h1 : ∀ s ∈ (ProbComp.eval (pure [1, 0] : ProbComp (List ℕ))).support,
      ∀ r : Fin 2, |((decodePolyResidues 2 257 s).coeffs r).valMinAbs| ≤ (1 : ℤ) := by
    intro s hs r
    have : s = [1, 0] := by simpa [pmf_norm] using hs
    subst this
    fin_cases r <;> decide
  have he1 : ∀ e ∈ (ProbComp.eval (pure [1, 200] : ProbComp (List ℕ))).support,
      |((decodePolyResidues 2 257 e).coeffs ⟨0, by decide⟩).valMinAbs| ≤ (1 : ℤ) := by
    intro e he
    have : e = [1, 200] := by simpa [pmf_norm] using he
    subst this
    decide
  have hη0 : ((4 : ℕ) : ZMod 4) = 0 := by decide
  exact ⟨advantage_fullCoalition_eq_one 0 (by decide)
      (fun _ _ => h1) (fun _ _ => h1) (fun _ _ => h1) (fun _ _ => h1) (fun _ => he1)
      (by norm_num [F, pkNoiseBound]),
    advantage_fullCoalition_eq_one (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) 0 (by decide)
      (fun h => (h hη0).elim) (fun h => (h hη0).elim) (fun h => (h hη0).elim)
      (fun h => (h hη0).elim) (fun h => (h hη0).elim) (by norm_num [F0η, pkNoiseBound]),
    not_indCPAOf_fullCoalition (B_s := fun _ => 1) (B_e := fun _ => 1) (B_u := fun _ => 1)
      (B_e' := fun _ => 1) (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 257)
      (Filter.Frequently.of_forall fun _ =>
        ⟨Nat.le_succ 1, fun _ _ => h1, fun _ _ => h1, fun _ _ => h1, fun _ _ => h1,
          fun _ => he1, by norm_num [F, pkNoiseBound]⟩),
    fun a aAut pk_h autk_h r1_h r2_h =>
      rogueKey_collective_evalKeys 1 4 3 (by decide) a aAut pk_h autk_h r1_h r2_h 0 0
        (fun _ => 0) ⟨fun _ => 0⟩ ⟨fun _ => 0⟩,
    rogueKey_advantage_eq_one 0 (by decide) (fun _ => he1) (by norm_num [F])⟩

end Cslib.Crypto.RLWE.PublicKey
