/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ThresholdFHE
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.EvalKeys
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-Level 2-Round Collective Relinearization Key Generation (`RKG`)

Lifts the algebraic 2-round collective relinearization key generation (`RKG`) of
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Collective.lean` to a uniform
polynomial-time word-level protocol using shared helpers from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch.lean`,
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012], [LyubashevskyPeikertRegev2010]):

1. **Word-level 2-round `RKG` combiners and named-field record encodings** (`sumKSKWord`,
   `rkgRound1ShareWord`, `rkgRound2ShareWord`, `RKGPartyInput`, `encRKGParty`,
   `collectiveRKGWord`, `RKGRoundCoins`, `encRKGRoundCoins`, `RKGCoins`, `encRKGCoins`,
   `CorruptRKGView`, `encCorruptRKGView`): fail-closed combiners for both RKG rounds matching
   `ThresholdFHE.sumKeySwitchKeys`, `ThresholdFHE.rkgRound1Share`, and
   `ThresholdFHE.rkgRound2Share`, with exact `*_eq` and uniform `@[fun_prop]`
   `ComputableInPolyTime` certificates.
2. **Collective key generation, conditional `IND-CPA` step, and BGV multiplication decryption**
   (`passiveCollectiveKeyGenWithRKG`, `idealRKGView`,
   `passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable`,
   `collective_rkg_bgv_mul_decrypt_eq`): static-passive `(m κ + 1)`-party key generator exposing
   corrupt shares/randomness, Round-1 broadcast `h0`, Round-2 relinearization key `rlk`, and
   `pk_agg`, conditional composition step deriving unrestricted `Encryption.INDCPAOf` from an
   open indistinguishability hypothesis against `idealRKGView` (already uniform
   `(h0_u, rlk_u, pk_u)` plus corrupt view via three-layer shift relabeling) and rank-1 two-sample
   `DecisionModuleLWEWith`, and collective BGV `mulRelin` with 1-round threshold decryption.

## Scope

This module complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean` with
2-round relinearization key generation for additive `n`-of-`n` sharing (`n = m κ + 1` with `1`
honest party and `m κ` static-passive corruptions, covering `m κ = 0`). Word-level evaluation keys
reuse `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`'s
`encKeySwitchKeyResidues` / `kskResidues` representation so they pass directly into
`mulRelinResidues`, and reuse shared helpers from `KeySwitch.lean` (`kskEquivPairs`,
`keySwitch_zero_secret_phase_bd`),
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` (`sampleUniformKSKRes`,
`closeTo_sampleUniformKSKRes`, `isPPTOn_sampleUniformKSKRes`), and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean`
(`corruptBodySum`, `combinePKWord`, `sampleCorruptShares`, `pk_eq_collectivePK`, `sum_sShares_eq`,
`collectivePK_ct_phase_bd`), with zero dependency on
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/CollectiveEvalKeys.lean`.

`passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable` is a conditional composition step,
not a standalone security proof from plain `DecisionModuleLWEWith`: because the honest shares
`r1_h` and `r2_h` depend on `pk_agg` and `h0`, its hypothesis `hkey_ind` assumes
indistinguishability directly on the full `(m κ + 1)`-party `passiveCollectiveKeyGenWithRKG`
against `idealRKGView` (already uniform `(h0_u, rlk_u, pk_u)` paired with corrupt views via
`idealRKGView_eq_lift`, leaving the reduction from a circular/KDM or LWE assumption open). Active
malicious zero-knowledge proofs, adaptive corruption, `t`-of-`n` Shamir evaluation keys, BFV/CKKS
collective evaluation-key decryption wrappers, and `IND-CPA^D` partial-decryption oracles are
outside scope. The BGV multiplication decryption theorem weakens `[NeZero t]` to `d ≠ 0 → t ≠ 0`,
the gadget bound `hq` to `d ≠ 0 → t ≠ 1 → n * B_s ≠ 0 → q ≤ 2 ^ (ℓ * b)`, and `hdec` to
`d ≠ 0 → t ≠ 1 →`, and guards `hu₁, hu₂` on `n * B_e ≠ 0 →`, `he₀₁, he₀₂` on `n * B_s ≠ 0 →`,
`huK, he₀K, he₁K, he₂K` on `B_s ≠ 0 →`, and `hrK` on `B_e ≠ 0 →`. Word combiner `*_eq` theorems
guard `[NeZero q]` as `d ≠ 0 → ℓ ≠ 0 → q ≠ 0`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.sumKSKWord`,
  `Cslib.Crypto.RLWE.PublicKey.rkgRound1ShareWord`,
  `Cslib.Crypto.RLWE.PublicKey.rkgRound2ShareWord`,
  `Cslib.Crypto.RLWE.PublicKey.RKGPartyInput`,
  `Cslib.Crypto.RLWE.PublicKey.encRKGParty`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveRKGWord`,
  `Cslib.Crypto.RLWE.PublicKey.RKGRoundCoins`,
  `Cslib.Crypto.RLWE.PublicKey.encRKGRoundCoins`,
  `Cslib.Crypto.RLWE.PublicKey.RKGCoins`,
  `Cslib.Crypto.RLWE.PublicKey.encRKGCoins`,
  `Cslib.Crypto.RLWE.PublicKey.CorruptRKGView`,
  `Cslib.Crypto.RLWE.PublicKey.encCorruptRKGView`,
  `Cslib.Crypto.RLWE.PublicKey.passiveCollectiveKeyGenWithRKG`,
  `Cslib.Crypto.RLWE.PublicKey.idealRKGView`: 2-round collective relinearization key combiners,
  named-field input/coin/view records and `enc_structure` encodings, real collective key
  generator, and uniform-honest-share view.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.sumKSKWord_nil`,
  `Cslib.Crypto.RLWE.PublicKey.sumKSKWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_sumKSKWord`,
  `Cslib.Crypto.RLWE.PublicKey.rkgRound1ShareWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rkgRound1ShareWord`,
  `Cslib.Crypto.RLWE.PublicKey.rkgRound2ShareWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rkgRound2ShareWord`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveRKGWord_nil_left`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveRKGWord_nil_right`,
  `Cslib.Crypto.RLWE.PublicKey.collectiveRKGWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_collectiveRKGWord`,
  `Cslib.Crypto.RLWE.PublicKey.eval_passiveCollectiveKeyGenWithRKG`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_passiveCollectiveKeyGenWithRKG`,
  `Cslib.Crypto.RLWE.PublicKey.idealRKGView_eq`,
  `Cslib.Crypto.RLWE.PublicKey.idealRKGView_eq_lift`,
  `Cslib.Crypto.RLWE.PublicKey.passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable`,
  `Cslib.Crypto.RLWE.PublicKey.collective_rkg_bgv_mul_decrypt_eq`: correctness, PPT realizability,
  public `idealRKGView` characterizations, conditional `IND-CPA` composition step, and 1-round
  threshold BGV multiplication decryption for 2-round `RKG`.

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
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010, LNCS 6110, pp. 1–23.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Private Helpers -/

private def kskAdd {d q ℓ : ℕ} (k₁ k₂ : KeySwitchKey d q ℓ) : KeySwitchKey d q ℓ :=
  ⟨fun j => k₁.entries j + k₂.entries j⟩

private def kskAddEquiv {d q ℓ : ℕ} (δ : KeySwitchKey d q ℓ) :
    KeySwitchKey d q ℓ ≃ KeySwitchKey d q ℓ where
  toFun ksk := kskAdd ksk δ
  invFun ksk := ⟨fun j => ksk.entries j - δ.entries j⟩
  left_inv ksk := congrArg KeySwitchKey.mk (funext fun j =>
    Ciphertext.ext (add_sub_cancel_right (ksk.entries j).mask (δ.entries j).mask)
      (add_sub_cancel_right (ksk.entries j).body (δ.entries j).body))
  right_inv ksk := congrArg KeySwitchKey.mk (funext fun j =>
    Ciphertext.ext (sub_add_cancel (ksk.entries j).mask (δ.entries j).mask)
      (sub_add_cancel (ksk.entries j).body (δ.entries j).body))

private def encryptDetRes (d q η : ℕ) (pk : List ℕ × List ℕ) (u e₀ e₁ m : List ℕ) :
    List ℕ × List ℕ :=
  (mulAddRes d q η (padResidues d q pk.1) u e₀,
    addResidues q (mulAddRes d q η (padResidues d q pk.2) u e₁) (padResidues d q m))

private theorem encryptDetRes_eq {d q : ℕ} [NeZero q] (η : ℕ) (pk : Ciphertext d q)
    (u e₀ e₁ m : List ℕ) :
    encryptDetRes d q η (ctResidues pk) u e₀ e₁ m =
      ctResidues (encryptDet η pk (decodePolyResidues d q u) (decodePolyResidues d q e₀)
        (decodePolyResidues d q e₁) (decodePolyResidues d q m)) := by
  simp only [encryptDetRes, ctResidues, padResidues_eq_polyResidues,
    decodePolyResidues_polyResidues, mulAddRes_eq, addResidues_polyResidues, encryptDet,
    coeffs_add]

private theorem ksk_add_uniform_relabel {d q ℓ : ℕ}
    [Fintype (KeySwitchKey d q ℓ)] [Nonempty (KeySwitchKey d q ℓ)] (δ : KeySwitchKey d q ℓ) :
    (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).map (fun ksk => kskAdd ksk δ) =
      PMF.uniformOfFintype (KeySwitchKey d q ℓ) := by
  relabel_uniform (kskAddEquiv δ)

private theorem decode_pk_ctResidues {d q : ℕ} [NeZero q] (pk : Ciphertext d q) :
    (padResidues d q ((decodeRLWEBatchResidues 1 d (encodeCiphertext pk)).1.headD []),
      padResidues d q ((decodeRLWEBatchResidues 1 d (encodeCiphertext pk)).2.headD [])) =
      ctResidues pk := by
  simp [decode_encodeCiphertext, padResidues_eq_polyResidues,
    decodePolyResidues_polyResidues, ctResidues]

private theorem sum_ksk_fin_cons {d q ℓ m : ℕ} (k_h : KeySwitchKey d q ℓ)
    (f : Fin m → KeySwitchKey d q ℓ) :
    ThresholdFHE.sumKeySwitchKeys (Fin.cons k_h f) =
      kskAdd k_h (ThresholdFHE.sumKeySwitchKeys f) := by
  refine congrArg KeySwitchKey.mk (funext fun j => ?_)
  simp only [ThresholdFHE.sumKeySwitchKeys, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

/-! ### 1. 2-Round Collective Relinearization Key Generation (`RKG`) -/

/-- Fail-closed word-level componentwise aggregation of key-switching key shares modulo `q`,
returning `none` when `shares` is empty. -/
@[expose] def sumKSKWord (d q ℓ : ℕ)
    (shares : List (List (List ℕ × List ℕ))) : Option (List (List ℕ × List ℕ)) :=
  if shares.isEmpty then none
  else some ((List.range ℓ).map fun j =>
    (sumResidues d q (shares.map fun sh => (sh.getD j ([], [])).1),
      sumResidues d q (shares.map fun sh => (sh.getD j ([], [])).2)))

/-- `sumKSKWord` rejects an empty share list with `none`. -/
theorem sumKSKWord_nil (d q ℓ : ℕ) :
    sumKSKWord d q ℓ [] = none := by
  simp [sumKSKWord]

/-- `sumKSKWord` agrees with `some ∘ kskResidues ∘ ThresholdFHE.sumKeySwitchKeys` on non-empty
canonical `kskResidues` share vectors (`[NeZero n]`, `d ≠ 0 → ℓ ≠ 0 → q ≠ 0`). -/
theorem sumKSKWord_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → q ≠ 0) [NeZero n]
    (shares : Fin n → KeySwitchKey d q ℓ) :
    sumKSKWord d q ℓ (List.ofFn fun i => kskResidues (shares i)) =
      some (kskResidues (ThresholdFHE.sumKeySwitchKeys shares)) := by
  have hne : (List.ofFn fun i => kskResidues (shares i)).isEmpty = false := by
    simp [NeZero.ne n]
  rw [sumKSKWord, hne]
  refine congrArg some (List.ext_getElem (by simp [kskResidues]) fun j hj _ => ?_)
  have hjℓ : j < ℓ := by simpa using hj
  cases d with
  | zero =>
    simp [ctResidues, kskResidues, sumResidues, polyResidues]
  | succ d =>
    have : NeZero q := ⟨hq (Nat.succ_ne_zero d) (by omega)⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ctResidues,
      kskResidues, ThresholdFHE.sumKeySwitchKeys, sumResidues_eq, List.map_ofFn, Function.comp_def,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjℓ, ↓reduceDIte, Option.getD_some,
      decodePolyResidues_polyResidues, List.sum_ofFn]

/-- `sumKSKWord` is computable in uniform polynomial time for unary `d, ℓ` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_sumKSKWord {α : Type} {enc : α ↪ List Bool}
    {d q ℓ : α → ℕ} {shares : α → List (List (List ℕ × List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hsh : ComputableInPolyTime shares enc (encList encKeySwitchKeyResidues)) :
    ComputableInPolyTime (fun x => sumKSKWord (d x) (q x) (ℓ x) (shares x))
      enc (encOption encKeySwitchKeyResidues) := by
  realize_ppt [sumKSKWord, sumResidues]

/-- Word-level Round-1 share of 2-round collective relinearization key generation: encrypts
`2^(j * b) • s` under `pk` for each gadget position `j < ℓ`. -/
@[expose] def rkgRound1ShareWord (d q η b ℓ : ℕ) (pk : List ℕ × List ℕ) (s : List ℕ)
    (u e₀ e₁ : List (List ℕ)) : List (List ℕ × List ℕ) :=
  let sPad := padResidues d q s
  let a := padResidues d q pk.1
  let bPk := padResidues d q pk.2
  (List.range ℓ).map fun j =>
    (mulAddRes d q η a (u.getD j []) (e₀.getD j []),
      addResidues q (mulAddRes d q η bPk (u.getD j []) (e₁.getD j []))
        (padResidues d q (scaleResidues q (powMod q 2 (j * b)) sPad)))

/-- `rkgRound1ShareWord` agrees with `kskResidues ∘ ThresholdFHE.rkgRound1Share`
(`d ≠ 0 → ℓ ≠ 0 → q ≠ 0`). -/
theorem rkgRound1ShareWord_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → q ≠ 0) (η b : ℕ)
    (pk : Ciphertext d q) (s : List ℕ) (u e₀ e₁ : List (List ℕ)) :
    rkgRound1ShareWord d q η b ℓ (ctResidues pk) s u e₀ e₁ =
      kskResidues (ThresholdFHE.rkgRound1Share (ℓ := ℓ) η b pk (decodePolyResidues d q s)
        (fun j => decodePolyResidues d q (u.getD j.val []))
        (fun j => decodePolyResidues d q (e₀.getD j.val []))
        (fun j => decodePolyResidues d q (e₁.getD j.val []))) := by
  unfold rkgRound1ShareWord kskResidues
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa using hj
  cases d with
  | zero =>
    simp [ctResidues, mulAddRes, padResidues, addResidues, scaleResidues, polyResidues]
  | succ d =>
    have : NeZero q := ⟨hq (Nat.succ_ne_zero d) (by omega)⟩
    have heq := encryptDetRes_eq η pk (u.getD j []) (e₀.getD j []) (e₁.getD j [])
      (scaleResidues q (powMod q 2 (j * b)) (padResidues (d + 1) q s))
    simp only [encryptDetRes, ctResidues, padResidues_eq_polyResidues, scaleResidues_polyResidues,
      powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod, decodePolyResidues_polyResidues,
      Nat.cast_pow, Nat.cast_ofNat] at heq
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      ThresholdFHE.rkgRound1Share, ctResidues, padResidues_eq_polyResidues,
      scaleResidues_polyResidues, powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod,
      decodePolyResidues_polyResidues, Nat.cast_pow, Nat.cast_ofNat, ← coeffs_smul]
    exact heq

/-- `rkgRound1ShareWord` is computable in uniform polynomial time for unary `d, ℓ` and binary
`q, η, b`. -/
@[fun_prop]
theorem computableInPolyTime_rkgRound1ShareWord {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {pk : α → List ℕ × List ℕ} {s : α → List ℕ}
    {u e₀ e₁ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hpk : ComputableInPolyTime pk enc encCtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hu : ComputableInPolyTime u enc encPolyVecResidues)
    (he₀ : ComputableInPolyTime e₀ enc encPolyVecResidues)
    (he₁ : ComputableInPolyTime e₁ enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rkgRound1ShareWord (d x) (q x) (η x) (b x) (ℓ x) (pk x) (s x) (u x) (e₀ x) (e₁ x))
      enc encKeySwitchKeyResidues := by
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he => computableInPolyTime_powMod hM (ComputableInPolyTime.const 2) he
  realize_ppt [rkgRound1ShareWord, mulAddRes]

/-- Word-level Round-2 share of 2-round collective relinearization key generation: multiplies the
aggregated Round-1 key `h0` by `s` and adds a fresh encryption of `0` under `pk`. -/
@[expose] def rkgRound2ShareWord (d q η ℓ : ℕ) (pk : List ℕ × List ℕ)
    (h0 : List (List ℕ × List ℕ)) (s : List ℕ) (r e₂ e₃ : List (List ℕ)) :
    List (List ℕ × List ℕ) :=
  let sPad := padResidues d q s
  let a := padResidues d q pk.1
  let bPk := padResidues d q pk.2
  (List.range ℓ).map fun j =>
    ctAddResidues q (ctMulConstResidues d q sPad (h0.getD j ([], [])))
      (mulAddRes d q η a (r.getD j []) (e₂.getD j []),
        addResidues q (mulAddRes d q η bPk (r.getD j []) (e₃.getD j []))
          (padResidues d q (List.replicate d 0)))

/-- `rkgRound2ShareWord` agrees with `kskResidues ∘ ThresholdFHE.rkgRound2Share`
(`d ≠ 0 → ℓ ≠ 0 → q ≠ 0`). -/
theorem rkgRound2ShareWord_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → q ≠ 0) (η : ℕ)
    (pk : Ciphertext d q) (h0 : KeySwitchKey d q ℓ) (s : List ℕ) (r e₂ e₃ : List (List ℕ)) :
    rkgRound2ShareWord d q η ℓ (ctResidues pk) (kskResidues h0) s r e₂ e₃ =
      kskResidues (ThresholdFHE.rkgRound2Share η pk h0 (decodePolyResidues d q s)
        (fun j => decodePolyResidues d q (r.getD j.val []))
        (fun j => decodePolyResidues d q (e₂.getD j.val []))
        (fun j => decodePolyResidues d q (e₃.getD j.val []))) := by
  unfold rkgRound2ShareWord kskResidues
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa using hj
  cases d with
  | zero =>
    simp [ctResidues, ctAddResidues, ctMulConstResidues, mulAddRes, padResidues, addResidues,
      negacyclicMulResidues, polyResidues]
  | succ d =>
    have : NeZero q := ⟨hq (Nat.succ_ne_zero d) (by omega)⟩
    have hzero : decodePolyResidues (d + 1) q (List.replicate (d + 1) 0) = 0 := by
      ext i
      simp [decodePolyResidues, i.isLt]
    have heq := encryptDetRes_eq η pk (r.getD j []) (e₂.getD j []) (e₃.getD j [])
      (List.replicate (d + 1) 0)
    rw [hzero] at heq
    unfold encryptDetRes at heq
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hjℓ, Option.getD_some]
    dsimp only [ThresholdFHE.rkgRound2Share]
    rw [← ctAddResidues_eq]
    refine congrArg₂ (ctAddResidues q) ?_ heq
    rw [padResidues_eq_polyResidues, ctMulConstResidues_eq]

/-- `rkgRound2ShareWord` is computable in uniform polynomial time for unary `d, ℓ` and binary
`q, η`. -/
@[fun_prop]
theorem computableInPolyTime_rkgRound2ShareWord {α : Type} {enc : α ↪ List Bool}
    {d q η ℓ : α → ℕ} {pk : α → List ℕ × List ℕ}
    {h0 : α → List (List ℕ × List ℕ)} {s : α → List ℕ} {r e₂ e₃ : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hpk : ComputableInPolyTime pk enc encCtResidues)
    (hh0 : ComputableInPolyTime h0 enc encKeySwitchKeyResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hr : ComputableInPolyTime r enc encPolyVecResidues)
    (he₂ : ComputableInPolyTime e₂ enc encPolyVecResidues)
    (he₃ : ComputableInPolyTime e₃ enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rkgRound2ShareWord (d x) (q x) (η x) (ℓ x) (pk x) (h0 x) (s x) (r x) (e₂ x) (e₃ x))
      enc encKeySwitchKeyResidues := by
  realize_ppt [rkgRound2ShareWord, mulAddRes]

/-- One party's Round-2 RKG inputs as named-field residue lists. -/
@[ext]
structure RKGPartyInput where
  /-- Party secret-key share residue list. -/
  s : List ℕ
  /-- Round-2 ephemeral mask polynomial vector. -/
  r : List (List ℕ)
  /-- Round-2 `e₂` error polynomial vector. -/
  e₂ : List (List ℕ)
  /-- Round-2 `e₃` error polynomial vector. -/
  e₃ : List (List ℕ)

/-- Multi-tape encoding of `RKGPartyInput` (`encNat` residues). -/
enc_structure encRKGParty : RKGPartyInput where
  s : (encList encNat), r : encPolyVecResidues, e₂ : encPolyVecResidues, e₃ : encPolyVecResidues

/-- Fail-closed word-level 2-round collective relinearization key combiner: aggregates Round-1
shares via `sumKSKWord` to obtain `h0`, evaluates `rkgRound2ShareWord` for every Round-2 party
against `(pk, h0)`, and aggregates the Round-2 shares via `sumKSKWord` (returning `none` if either
share list is empty). -/
@[expose] def collectiveRKGWord (d q η ℓ : ℕ) (pk : List ℕ × List ℕ)
    (r1Shares : List (List (List ℕ × List ℕ))) (r2Parties : List RKGPartyInput) :
    Option (List (List ℕ × List ℕ)) :=
  (sumKSKWord d q ℓ r1Shares).bind fun h0 =>
    sumKSKWord d q ℓ (r2Parties.map fun p =>
      rkgRound2ShareWord d q η ℓ pk h0 p.s p.r p.e₂ p.e₃)

/-- `collectiveRKGWord` rejects an empty Round-1 share list with `none`. -/
theorem collectiveRKGWord_nil_left (d q η ℓ : ℕ) (pk : List ℕ × List ℕ)
    (r2Parties : List RKGPartyInput) :
    collectiveRKGWord d q η ℓ pk [] r2Parties = none := by
  simp [collectiveRKGWord, sumKSKWord]

/-- `collectiveRKGWord` rejects an empty Round-2 party list with `none`. -/
theorem collectiveRKGWord_nil_right (d q η ℓ : ℕ) (pk : List ℕ × List ℕ)
    (r1Shares : List (List (List ℕ × List ℕ))) :
    collectiveRKGWord d q η ℓ pk r1Shares [] = none := by
  cases sumKSKWord d q ℓ r1Shares <;> simp [collectiveRKGWord, sumKSKWord]

/-- `collectiveRKGWord` agrees with the exact two-round `ThresholdFHE.sumKeySwitchKeys` /
`ThresholdFHE.rkgRound2Share` composition on non-empty canonical share vectors (`[NeZero n₁]`,
`[NeZero n₂]`, `d ≠ 0 → ℓ ≠ 0 → q ≠ 0`). -/
theorem collectiveRKGWord_eq {d q ℓ n₁ n₂ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → q ≠ 0) [NeZero n₁]
    [NeZero n₂] (η : ℕ) (pk : Ciphertext d q) (r1Shares : Fin n₁ → KeySwitchKey d q ℓ)
    (s : Fin n₂ → List ℕ) (r e₂ e₃ : Fin n₂ → List (List ℕ)) :
    collectiveRKGWord d q η ℓ (ctResidues pk) (List.ofFn fun i => kskResidues (r1Shares i))
        (List.ofFn fun i => ⟨s i, r i, e₂ i, e₃ i⟩) =
      some (kskResidues (ThresholdFHE.sumKeySwitchKeys fun i =>
        ThresholdFHE.rkgRound2Share η pk (ThresholdFHE.sumKeySwitchKeys r1Shares)
          (decodePolyResidues d q (s i))
          (fun j => decodePolyResidues d q ((r i).getD j.val []))
          (fun j => decodePolyResidues d q ((e₂ i).getD j.val []))
          (fun j => decodePolyResidues d q ((e₃ i).getD j.val [])))) := by
  rw [collectiveRKGWord, sumKSKWord_eq hq, Option.bind_some, List.map_ofFn]
  have hcomp : ((fun p : RKGPartyInput => rkgRound2ShareWord d q η ℓ (ctResidues pk)
        (kskResidues (ThresholdFHE.sumKeySwitchKeys r1Shares)) p.s p.r p.e₂ p.e₃) ∘
        fun i => ⟨s i, r i, e₂ i, e₃ i⟩) =
      fun i => kskResidues (ThresholdFHE.rkgRound2Share η pk
        (ThresholdFHE.sumKeySwitchKeys r1Shares) (decodePolyResidues d q (s i))
        (fun j => decodePolyResidues d q ((r i).getD j.val []))
        (fun j => decodePolyResidues d q ((e₂ i).getD j.val []))
        (fun j => decodePolyResidues d q ((e₃ i).getD j.val []))) :=
    funext fun i => rkgRound2ShareWord_eq hq η pk _ (s i) (r i) (e₂ i) (e₃ i)
  rw [hcomp, sumKSKWord_eq hq]

/-- `collectiveRKGWord` is computable in uniform polynomial time for unary `d, ℓ` and binary
`q, η`. -/
@[fun_prop]
theorem computableInPolyTime_collectiveRKGWord {α : Type} {enc : α ↪ List Bool}
    {d q η ℓ : α → ℕ} {pk : α → List ℕ × List ℕ}
    {r1Shares : α → List (List (List ℕ × List ℕ))}
    {r2Parties : α → List RKGPartyInput}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hpk : ComputableInPolyTime pk enc encCtResidues)
    (hr1 : ComputableInPolyTime r1Shares enc (encList encKeySwitchKeyResidues))
    (hr2 : ComputableInPolyTime r2Parties enc (encList encRKGParty)) :
    ComputableInPolyTime
      (fun x => collectiveRKGWord (d x) (q x) (η x) (ℓ x) (pk x) (r1Shares x) (r2Parties x))
      enc (encOption encKeySwitchKeyResidues) := by
  have _ := @computableInPolyTime_sumKSKWord
  have _ := @computableInPolyTime_rkgRound2ShareWord
  realize_ppt [collectiveRKGWord]

/-- Length-`ℓ` randomness and error polynomial vectors for one round of collective `RKG`. -/
@[ext]
structure RKGRoundCoins where
  /-- Ephemeral mask polynomial vector (`u` in Round 1, `r` in Round 2). -/
  u : List (List ℕ)
  /-- First error polynomial vector (`e₀` in Round 1, `e₂` in Round 2). -/
  e₀ : List (List ℕ)
  /-- Second error polynomial vector (`e₁` in Round 1, `e₃` in Round 2). -/
  e₁ : List (List ℕ)

/-- Multi-tape encoding of `RKGRoundCoins` (`encNat` residues). -/
enc_structure encRKGRoundCoins : RKGRoundCoins where
  u : encPolyVecResidues, e₀ : encPolyVecResidues, e₁ : encPolyVecResidues

/-- Both rounds' randomness and error polynomial vectors sampled by one party in 2-round
collective `RKG`. -/
@[ext]
structure RKGCoins where
  /-- Round-1 coins `(u, e₀, e₁)`. -/
  round1 : RKGRoundCoins
  /-- Round-2 coins `(r, e₂, e₃)`. -/
  round2 : RKGRoundCoins

/-- Multi-tape encoding of `RKGCoins`. -/
enc_structure encRKGCoins : RKGCoins where
  round1 : encRKGRoundCoins, round2 : encRKGRoundCoins

/-- Static-passive corrupt parties' view for 2-round collective `RKG`: public-key share pairs
`(s_i, e_i)` and per-party 2-round RKG coins. -/
@[ext]
structure CorruptRKGView where
  /-- Corrupt parties' `(s_i, e_i)` public-key share residue pairs. -/
  pkShares : List (List ℕ × List ℕ)
  /-- Corrupt parties' 2-round RKG coin records. -/
  coins : List RKGCoins

/-- Multi-tape encoding of `CorruptRKGView`. -/
enc_structure encCorruptRKGView : CorruptRKGView where
  pkShares : encCorruptShares, coins : (encList encRKGCoins)

private def emptyRKGCoins : RKGCoins := ⟨⟨[], [], []⟩, ⟨[], [], []⟩⟩

private noncomputable def sampleRKGCoins (F : Family) (ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp RKGCoins := do
  let u ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
  let e₀ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
  let e₁ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
  let r ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
  let e₂ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
  let e₃ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
  return ⟨⟨u, e₀, e₁⟩, ⟨r, e₂, e₃⟩⟩

private noncomputable def sampleCorruptRKGView (F : Family) (m ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp CorruptRKGView := do
  let corrPK ← sampleCorruptShares F m κ
  let corrCoins ← OracleComp.replicate (m κ) (sampleRKGCoins F ℓ κ)
  return ⟨corrPK, corrCoins⟩

private def corrR1ShareF {d q ℓ : ℕ} (η b : ℕ) (pkAgg : Ciphertext d q)
    (corrPK : List (List ℕ × List ℕ)) (corrCoins : List RKGCoins) (i : ℕ) :
    KeySwitchKey d q ℓ :=
  let c := (corrCoins.getD i emptyRKGCoins).round1
  ThresholdFHE.rkgRound1Share η b pkAgg (decodePolyResidues d q (corrPK.getD i ([], [])).1)
    (fun j => decodePolyResidues d q (c.u.getD j.val []))
    (fun j => decodePolyResidues d q (c.e₀.getD j.val []))
    (fun j => decodePolyResidues d q (c.e₁.getD j.val []))

private def corrR2ShareF {d q ℓ : ℕ} (η : ℕ) (pkAgg : Ciphertext d q) (h0 : KeySwitchKey d q ℓ)
    (corrPK : List (List ℕ × List ℕ)) (corrCoins : List RKGCoins) (i : ℕ) :
    KeySwitchKey d q ℓ :=
  let c := (corrCoins.getD i emptyRKGCoins).round2
  ThresholdFHE.rkgRound2Share η pkAgg h0 (decodePolyResidues d q (corrPK.getD i ([], [])).1)
    (fun j => decodePolyResidues d q (c.u.getD j.val []))
    (fun j => decodePolyResidues d q (c.e₀.getD j.val []))
    (fun j => decodePolyResidues d q (c.e₁.getD j.val []))

private theorem sumKSKWord_cons_map_eq {d q ℓ m : ℕ} [NeZero q]
    (k_h : KeySwitchKey d q ℓ) (wF : ℕ → List (List ℕ × List ℕ))
    (kF : ℕ → KeySwitchKey d q ℓ) (hw : ∀ i, wF i = kskResidues (kF i)) :
    (sumKSKWord d q ℓ (kskResidues k_h :: (List.range m).map wF)).getD [] =
      kskResidues (kskAdd k_h (ThresholdFHE.sumKeySwitchKeys fun i : Fin m => kF i.val)) := by
  have hlist : kskResidues k_h :: (List.range m).map wF =
      List.ofFn fun i : Fin (m + 1) =>
        kskResidues (Fin.cons (α := fun _ => KeySwitchKey d q ℓ) k_h (fun j => kF j.val) i) := by
    rw [List.ofFn_succ]
    refine congrArg (kskResidues k_h :: ·) (List.ext_getElem (by simp) fun i _ _ => ?_)
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Fin.cons_succ, hw]
  rw [hlist, sumKSKWord_eq (fun _ _ => NeZero.ne q), Option.getD_some, sum_ksk_fin_cons]

private theorem rkg1_word_agg_eq {d q ℓ m : ℕ} [NeZero q] (η b : ℕ) (pkAgg : Ciphertext d q)
    (r1_h : KeySwitchKey d q ℓ) (corrPK : List (List ℕ × List ℕ)) (corrCoins : List RKGCoins)
    (hlen : corrPK.length = m) :
    (sumKSKWord d q ℓ (kskResidues r1_h :: (List.range corrPK.length).map fun i =>
        let c := (corrCoins.getD i emptyRKGCoins).round1
        rkgRound1ShareWord d q η b ℓ (ctResidues pkAgg) (corrPK.getD i ([], [])).1
          c.u c.e₀ c.e₁)).getD []
      = kskResidues (kskAdd r1_h (ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
        corrR1ShareF (ℓ := ℓ) η b pkAgg corrPK corrCoins i.val)) := by
  rw [hlen]
  exact sumKSKWord_cons_map_eq r1_h _ _ fun i =>
    rkgRound1ShareWord_eq (fun _ _ => NeZero.ne q) η b pkAgg _ _ _ _

private theorem rkg2_word_agg_eq {d q ℓ m : ℕ} [NeZero q] (η : ℕ) (pkAgg : Ciphertext d q)
    (h0 r2_h : KeySwitchKey d q ℓ) (corrPK : List (List ℕ × List ℕ)) (corrCoins : List RKGCoins)
    (hlen : corrPK.length = m) :
    (sumKSKWord d q ℓ (kskResidues r2_h :: (List.range corrPK.length).map fun i =>
        let c := (corrCoins.getD i emptyRKGCoins).round2
        rkgRound2ShareWord d q η ℓ (ctResidues pkAgg) (kskResidues h0) (corrPK.getD i ([], [])).1
          c.u c.e₀ c.e₁)).getD [] =
      kskResidues (kskAdd r2_h (ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
        corrR2ShareF (ℓ := ℓ) η pkAgg h0 corrPK corrCoins i.val)) := by
  rw [hlen]
  exact sumKSKWord_cons_map_eq r2_h _ _ fun i =>
    rkgRound2ShareWord_eq (fun _ _ => NeZero.ne q) η pkAgg h0 _ _ _ _

private def combineRKGViewWord (d q η b ℓ : ℕ) (pk_h : List Bool)
    (r1_h r2_h : List (List ℕ × List ℕ)) (corr : CorruptRKGView) : List Bool :=
  let pkAggW := combinePKWord d q η pk_h corr.pkShares
  let (aRaw, bRaw) := decodeRLWEBatchResidues 1 d pkAggW
  let pkAgg : List ℕ × List ℕ := (padResidues d q (aRaw.headD []), padResidues d q (bRaw.headD []))
  let corrR1 := (List.range corr.pkShares.length).map fun i =>
    let c := (corr.coins.getD i emptyRKGCoins).round1
    rkgRound1ShareWord d q η b ℓ pkAgg (corr.pkShares.getD i ([], [])).1 c.u c.e₀ c.e₁
  let h0 := (sumKSKWord d q ℓ (r1_h :: corrR1)).getD []
  let corrR2 := (List.range corr.pkShares.length).map fun i =>
    let c := (corr.coins.getD i emptyRKGCoins).round2
    rkgRound2ShareWord d q η ℓ pkAgg h0 (corr.pkShares.getD i ([], [])).1 c.u c.e₀ c.e₁
  let rlk := (sumKSKWord d q ℓ (r2_h :: corrR2)).getD []
  let aux := encProd encBits encBits
    (encProd encBits encBits (encCorruptRKGView corr, encKeySwitchKeyResidues h0),
      encKeySwitchKeyResidues rlk)
  encProd encBits encBits (aux, pkAggW)

private theorem combineRKGViewWord_enc {d q ℓ m : ℕ} [NeZero q] (η b : ℕ)
    (pk_h : Ciphertext d q) (r1_h r2_h : KeySwitchKey d q ℓ)
    (corrPK : List (List ℕ × List ℕ)) (corrCoins : List RKGCoins) (hlen : corrPK.length = m) :
    let pkAgg : Ciphertext d q := ⟨pk_h.mask, pk_h.body + corruptBodySum d q η pk_h.mask corrPK⟩
    let h0 := kskAdd r1_h (ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
      corrR1ShareF (ℓ := ℓ) η b pkAgg corrPK corrCoins i.val)
    let rlk := kskAdd r2_h (ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
      corrR2ShareF (ℓ := ℓ) η pkAgg h0 corrPK corrCoins i.val)
    combineRKGViewWord d q η b ℓ (encodeCiphertext pk_h) (kskResidues r1_h) (kskResidues r2_h)
      ⟨corrPK, corrCoins⟩ =
      encProd encBits encBits
        (encProd encBits encBits
          (encProd encBits encBits
            (encCorruptRKGView ⟨corrPK, corrCoins⟩, encKeySwitchKeyResidues (kskResidues h0)),
            encKeySwitchKeyResidues (kskResidues rlk)),
          encodeCiphertext pkAgg) := by
  unfold combineRKGViewWord
  dsimp only
  rw [combinePKWord_encodeCiphertext (fun _ => NeZero.ne q), decode_pk_ctResidues,
    rkg1_word_agg_eq η b _ r1_h corrPK corrCoins hlen,
    rkg2_word_agg_eq η _ _ r2_h corrPK corrCoins hlen]

/-- Static-passive `(m κ + 1)`-party collective key generation with 2-round collective
relinearization key generation (`RKG`): samples honest `(pk_h, sk_h)`, `m κ` corrupt parties'
`(s_i, e_i)` and RKG coins, and honest party's RKG coins. It executes both RKG rounds under
`pk_agg`, exposes `(corr, h0, rlk)` alongside `pk_agg`, and returns the matching aggregate secret
key `sk_agg`. -/
noncomputable def passiveCollectiveKeyGenWithRKG (F : Family) (m b ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk_h, sk_h) ← F.keyGen κ
  let corr ← sampleCorruptRKGView F m ℓ κ
  let cH ← sampleRKGCoins F ℓ κ
  let s_h := (Decoder.list Decoder.nat).decode sk_h
  let pkAggW := combinePKWord (F.d κ) (F.q κ) (F.η κ) pk_h corr.pkShares
  let (aRaw, bRaw) := decodeRLWEBatchResidues 1 (F.d κ) pkAggW
  let pkAgg : List ℕ × List ℕ :=
    (padResidues (F.d κ) (F.q κ) (aRaw.headD []), padResidues (F.d κ) (F.q κ) (bRaw.headD []))
  let r1_h := rkgRound1ShareWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) pkAgg s_h
    cH.round1.u cH.round1.e₀ cH.round1.e₁
  let corrR1 := (List.range corr.pkShares.length).map fun i =>
    let c := (corr.coins.getD i emptyRKGCoins).round1
    rkgRound1ShareWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) pkAgg
      (corr.pkShares.getD i ([], [])).1 c.u c.e₀ c.e₁
  let h0 := (sumKSKWord (F.d κ) (F.q κ) (ℓ κ) (r1_h :: corrR1)).getD []
  let r2_h := rkgRound2ShareWord (F.d κ) (F.q κ) (F.η κ) (ℓ κ) pkAgg h0 s_h
    cH.round2.u cH.round2.e₀ cH.round2.e₁
  let pkView := combineRKGViewWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) pk_h r1_h r2_h corr
  let sk_agg := encList encNat (sumResidues (F.d κ) (F.q κ) (s_h :: corr.pkShares.map Prod.fst))
  return (pkView, sk_agg)

private theorem rkg1_kskAdd_eq {d q ℓ m : ℕ} (η b : ℕ) (pkAgg : Ciphertext d q)
    (s_h : List ℕ) (corrPK : List (List ℕ × List ℕ)) (corrCoins : List RKGCoins) (cH : RKGCoins) :
    kskAdd (ThresholdFHE.rkgRound1Share (ℓ := ℓ) η b pkAgg (decodePolyResidues d q s_h)
      (fun j => decodePolyResidues d q (cH.round1.u.getD j.val []))
      (fun j => decodePolyResidues d q (cH.round1.e₀.getD j.val []))
      (fun j => decodePolyResidues d q (cH.round1.e₁.getD j.val [])))
      (ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
        corrR1ShareF (ℓ := ℓ) η b pkAgg corrPK corrCoins i.val) =
    ThresholdFHE.sumKeySwitchKeys fun i : Fin (m + 1) =>
      let c := (Fin.cons (α := fun _ => RKGCoins) cH
        (fun i' : Fin m => corrCoins.getD i'.val emptyRKGCoins) i).round1
      ThresholdFHE.rkgRound1Share (ℓ := ℓ) η b pkAgg
        (Fin.cons (α := fun _ => Negacyclic (ZMod q) d) (decodePolyResidues d q s_h)
          (fun i' : Fin m => decodePolyResidues d q (corrPK.getD i'.val ([], [])).1) i)
        (fun j => decodePolyResidues d q (c.u.getD j.val []))
        (fun j => decodePolyResidues d q (c.e₀.getD j.val []))
        (fun j => decodePolyResidues d q (c.e₁.getD j.val [])) := by
  rw [← sum_ksk_fin_cons]
  refine congrArg ThresholdFHE.sumKeySwitchKeys (funext fun i => ?_)
  cases i using Fin.cases <;> rfl

private theorem rkg2_kskAdd_eq {d q ℓ m : ℕ} (η : ℕ) (pkAgg : Ciphertext d q)
    (h0 : KeySwitchKey d q ℓ) (s_h : List ℕ) (corrPK : List (List ℕ × List ℕ))
    (corrCoins : List RKGCoins) (cH : RKGCoins) :
    kskAdd (ThresholdFHE.rkgRound2Share (ℓ := ℓ) η pkAgg h0 (decodePolyResidues d q s_h)
      (fun j => decodePolyResidues d q (cH.round2.u.getD j.val []))
      (fun j => decodePolyResidues d q (cH.round2.e₀.getD j.val []))
      (fun j => decodePolyResidues d q (cH.round2.e₁.getD j.val [])))
      (ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
        corrR2ShareF (ℓ := ℓ) η pkAgg h0 corrPK corrCoins i.val) =
    ThresholdFHE.sumKeySwitchKeys fun i : Fin (m + 1) =>
      let c := (Fin.cons (α := fun _ => RKGCoins) cH
        (fun i' : Fin m => corrCoins.getD i'.val emptyRKGCoins) i).round2
      ThresholdFHE.rkgRound2Share (ℓ := ℓ) η pkAgg h0
        (Fin.cons (α := fun _ => Negacyclic (ZMod q) d) (decodePolyResidues d q s_h)
          (fun i' : Fin m => decodePolyResidues d q (corrPK.getD i'.val ([], [])).1) i)
        (fun j => decodePolyResidues d q (c.u.getD j.val []))
        (fun j => decodePolyResidues d q (c.e₀.getD j.val []))
        (fun j => decodePolyResidues d q (c.e₁.getD j.val [])) := by
  rw [← sum_ksk_fin_cons]
  refine congrArg ThresholdFHE.sumKeySwitchKeys (funext fun i => ?_)
  cases i using Fin.cases <;> rfl

/-- Joint `(epk, sk_agg)` semantics of `passiveCollectiveKeyGenWithRKG`: directly links `pk_agg`,
Round-1 key `h0`, Round-2 relinearization key `rlk`, and `sk_agg` to `ThresholdFHE.collectivePK`,
`ThresholdFHE.sumKeySwitchKeys`, `ThresholdFHE.rkgRound1Share`, and `ThresholdFHE.rkgRound2Share`.
-/
theorem eval_passiveCollectiveKeyGenWithRKG (F : Family) (m b ℓ : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    let emptyC : RKGCoins := ⟨⟨[], [], []⟩, ⟨[], [], []⟩⟩
    ProbComp.eval (passiveCollectiveKeyGenWithRKG F m b ℓ κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let s_h ← ProbComp.eval (F.sampleS κ)
      let e_h ← ProbComp.eval (F.sampleEPk κ)
      let corrPK ← ProbComp.eval (OracleComp.replicate (m κ) do
        let s ← F.sampleS κ
        let e ← F.sampleEPk κ
        return (s, e))
      let sampleC : ProbComp RKGCoins := do
        let u ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
        let e₀ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
        let e₁ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
        let r ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
        let e₂ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
        let e₃ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
        return ⟨⟨u, e₀, e₁⟩, ⟨r, e₂, e₃⟩⟩
      let corrCoins ← ProbComp.eval (OracleComp.replicate (m κ) sampleC)
      let cH ← ProbComp.eval sampleC
      let aP := decodePolyResidues d q aL
      let sShares : Fin (m κ + 1) → Negacyclic (ZMod q) d := Fin.cons
        (decodePolyResidues d q s_h)
        (fun i => decodePolyResidues d q (corrPK.getD i.val ([], [])).1)
      let pkShares : Fin (m κ + 1) → Ciphertext d q := Fin.cons
        (keyGenDet η (decodePolyResidues d q s_h) aP (decodePolyResidues d q e_h))
        (fun i =>
          let p := corrPK.getD i.val ([], [])
          keyGenDet η (decodePolyResidues d q p.1) aP (decodePolyResidues d q p.2))
      let pkAgg := ThresholdFHE.collectivePK aP pkShares
      let coins : Fin (m κ + 1) → RKGCoins :=
        Fin.cons cH fun i : Fin (m κ) => corrCoins.getD i.val emptyC
      let h0 := ThresholdFHE.sumKeySwitchKeys fun i : Fin (m κ + 1) =>
        let c := (coins i).round1
        ThresholdFHE.rkgRound1Share (ℓ := ℓ κ) η (b κ) pkAgg (sShares i)
          (fun j => decodePolyResidues d q (c.u.getD j.val []))
          (fun j => decodePolyResidues d q (c.e₀.getD j.val []))
          (fun j => decodePolyResidues d q (c.e₁.getD j.val []))
      let rlk := ThresholdFHE.sumKeySwitchKeys fun i : Fin (m κ + 1) =>
        let c := (coins i).round2
        ThresholdFHE.rkgRound2Share (ℓ := ℓ κ) η pkAgg h0 (sShares i)
          (fun j => decodePolyResidues d q (c.u.getD j.val []))
          (fun j => decodePolyResidues d q (c.e₀.getD j.val []))
          (fun j => decodePolyResidues d q (c.e₁.getD j.val []))
      let aux := encProd encBits encBits
        (encProd encBits encBits
          (encCorruptRKGView ⟨corrPK, corrCoins⟩, encKeySwitchKeyResidues (kskResidues h0)),
          encKeySwitchKeyResidues (kskResidues rlk))
      return (encProd encBits encBits (aux, encodeCiphertext pkAgg),
        encList encNat (polyResidues (∑ i : Fin (m κ + 1), sShares i).coeffs)) := by
  have hrhs_c : (do
      let u ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
      let e₀ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
      let e₁ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
      let r ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
      let e₂ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
      let e₃ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
      return (⟨⟨u, e₀, e₁⟩, ⟨r, e₂, e₃⟩⟩ : RKGCoins)) = sampleRKGCoins F ℓ κ := rfl
  dsimp only
  rw [hrhs_c]
  unfold passiveCollectiveKeyGenWithRKG sampleCorruptRKGView
  simp only [pmf_norm, eval_sampleCorruptShares, Family.eval_keyGen, Decoder.decode_enc]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun s_h =>
    congrArg _ (funext fun e_h => PMF.ext fun y => ?_)))
  simp only [PMF.bind_apply]
  refine tsum_congr fun corrPK => ?_
  by_cases hcorr : corrPK ∈ (ProbComp.eval (OracleComp.replicate (m κ) do
      let s ← F.sampleS κ
      Prod.mk s <$> F.sampleEPk κ)).support
  · have hlen : corrPK.length = m κ := ((ProbComp.mem_support_replicate_iff _ _ _).mp hcorr).1
    refine congrArg _ (tsum_congr fun corrCoins => congrArg _ (tsum_congr fun cH =>
      congrArg _ (congrFun (congrArg DFunLike.coe ?_) y)))
    refine congrArg PMF.pure (Prod.ext ?_ (congrArg (encList encNat)
      (sum_sShares_eq s_h corrPK hlen)))
    rw [combinePKWord_encodeCiphertext (fun _ => NeZero.ne (F.q κ)), decode_pk_ctResidues,
      rkgRound1ShareWord_eq (fun _ _ => NeZero.ne (F.q κ)),
      rkg1_word_agg_eq (F.η κ) (b κ) _ _ corrPK corrCoins hlen,
      rkgRound2ShareWord_eq (fun _ _ => NeZero.ne (F.q κ)),
      combineRKGViewWord_enc (F.η κ) (b κ) _ _ _ corrPK corrCoins hlen,
      show (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s_h)
        (decodePolyResidues (F.d κ) (F.q κ) aL)
        (decodePolyResidues (F.d κ) (F.q κ) e_h)).mask =
        decodePolyResidues (F.d κ) (F.q κ) aL from rfl,
      pk_eq_collectivePK (F.η κ) _ _ _ corrPK hlen]
    dsimp only
    rw [rkg2_kskAdd_eq, rkg1_kskAdd_eq]
    rfl
  · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcorr)]

private theorem isPPTOn_sampleRKGCoins {F : Family} {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn encUnary encRKGCoins (sampleRKGCoins F ℓ) := by
  have _ := hU.replicate hℓ
  have _ := hE0.replicate hℓ
  have _ := hE1.replicate hℓ
  realize_ppt [sampleRKGCoins]

private theorem isPPTOn_sampleCorruptRKGView {F : Family} {m ℓ : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn encUnary encCorruptRKGView (sampleCorruptRKGView F m ℓ) := by
  have _ := isPPTOn_sampleCorruptShares hm hS hEPk
  have _ := (isPPTOn_sampleRKGCoins hℓ hU hE0 hE1).replicate hm
  realize_ppt [sampleCorruptRKGView]

/-- `passiveCollectiveKeyGenWithRKG` is uniform strict PPT for unary `d, m, ℓ`, binary `q, η, b`,
and PPT key/encryption samplers. -/
theorem isPPTOn_passiveCollectiveKeyGenWithRKG {F : Family} {m b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn encUnary (encProd encBits encBits) (passiveCollectiveKeyGenWithRKG F m b ℓ) := by
  have _ := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have _ := isPPTOn_sampleCorruptRKGView hm hℓ hS hEPk hU hE0 hE1
  have _ := isPPTOn_sampleRKGCoins hℓ hU hE0 hE1
  have _ := @computableInPolyTime_rkgRound1ShareWord
  have _ := @computableInPolyTime_rkgRound2ShareWord
  have _ := @computableInPolyTime_sumKSKWord
  realize_ppt [passiveCollectiveKeyGenWithRKG, combineRKGViewWord, combinePKWord,
    sumResidues, ctWord, mulAddRes]

/-- Idealized-honest-share view for 2-round collective `RKG`: replaces the honest party's shares
`(pk_h, r1_h, r2_h)` by independent uniform `(pk_u, r1_u, r2_u)` and runs the exact same
deterministic combiner `combineRKGViewWord` with honestly sampled corrupt parties' shares. -/
noncomputable def idealRKGView (F : Family) (m b ℓ : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (sampleCorruptRKGView F m ℓ κ)).bind fun corr =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk_u =>
      (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun r1_u =>
        (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map fun r2_u =>
          combineRKGViewWord (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) pk_u
            (kskResidues r1_u) (kskResidues r2_u) corr

/-- Uniform-honest-share characterization of `idealRKGView` strictly over public symbols: expands
`sampleCorruptRKGView` into `sampleCorruptShares` plus `OracleComp.replicate` and runs
`combinePKWord`, `rkgRound1ShareWord`, `rkgRound2ShareWord`, and `sumKSKWord` on independent
uniform honest shares `(pk_u, r1_u, r2_u)`. -/
theorem idealRKGView_eq (F : Family) (m b ℓ : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    let emptyC : RKGCoins := ⟨⟨[], [], []⟩, ⟨[], [], []⟩⟩
    idealRKGView F m b ℓ κ =
      (ProbComp.eval (sampleCorruptShares F m κ)).bind fun corrPK =>
        (ProbComp.eval (OracleComp.replicate (m κ) do
          let u ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
          let e₀ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
          let e₁ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
          let r ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
          let e₂ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
          let e₃ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
          return (⟨⟨u, e₀, e₁⟩, ⟨r, e₂, e₃⟩⟩ : RKGCoins))).bind fun corrCoins =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk_u =>
            (uniformKSK d q (ℓ κ)).bind fun r1_u =>
              (uniformKSK d q (ℓ κ)).map fun r2_u =>
                let pkAggW := combinePKWord d q η pk_u corrPK
                let (aRaw, bRaw) := decodeRLWEBatchResidues 1 d pkAggW
                let pkAgg : List ℕ × List ℕ :=
                  (padResidues d q (aRaw.headD []), padResidues d q (bRaw.headD []))
                let corrR1 := (List.range corrPK.length).map fun i =>
                  let c := (corrCoins.getD i emptyC).round1
                  rkgRound1ShareWord d q η (b κ) (ℓ κ) pkAgg (corrPK.getD i ([], [])).1
                    c.u c.e₀ c.e₁
                let h0 := (sumKSKWord d q (ℓ κ) (kskResidues r1_u :: corrR1)).getD []
                let corrR2 := (List.range corrPK.length).map fun i =>
                  let c := (corrCoins.getD i emptyC).round2
                  rkgRound2ShareWord d q η (ℓ κ) pkAgg h0 (corrPK.getD i ([], [])).1
                    c.u c.e₀ c.e₁
                let rlk := (sumKSKWord d q (ℓ κ) (kskResidues r2_u :: corrR2)).getD []
                let aux := encProd encBits encBits
                  (encProd encBits encBits
                    (encCorruptRKGView ⟨corrPK, corrCoins⟩, encKeySwitchKeyResidues h0),
                    encKeySwitchKeyResidues rlk)
                encProd encBits encBits (aux, pkAggW) := by
  unfold idealRKGView sampleCorruptRKGView sampleRKGCoins combineRKGViewWord emptyRKGCoins
  simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind]

private theorem idealRKG_inner_eq {d q ℓ m : ℕ} [NeZero q]
    [Fintype (KeySwitchKey d q ℓ)] [Nonempty (KeySwitchKey d q ℓ)] (η b : ℕ)
    (corr : CorruptRKGView) (hlen : corr.pkShares.length = m) :
    let mk (pk : Ciphertext d q) (h0 rlk : KeySwitchKey d q ℓ) :=
      encProd encBits encBits
        (encProd encBits encBits
          (encProd encBits encBits
            (encCorruptRKGView corr, encKeySwitchKeyResidues (kskResidues h0)),
            encKeySwitchKeyResidues (kskResidues rlk)),
          encodeCiphertext pk)
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).bind (fun p =>
      (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun r1 =>
        (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun r2 =>
          PMF.pure (combineRKGViewWord d q η b ℓ (encodeCiphertext ⟨p.1, p.2⟩)
            (kskResidues r1) (kskResidues r2) corr)) =
    (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun h0 =>
      (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun p =>
          mk ⟨p.1, p.2⟩ h0 rlk := by
  intro mk
  let pkF (p : Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) : Ciphertext d q :=
    ⟨p.1, p.2 + corruptBodySum d q η p.1 corr.pkShares⟩
  have hstep (p : Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) :
      (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind (fun r1 =>
        (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun r2 =>
          PMF.pure (combineRKGViewWord d q η b ℓ (encodeCiphertext ⟨p.1, p.2⟩)
            (kskResidues r1) (kskResidues r2) corr)) =
      (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind fun h0 =>
        (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).map (mk (pkF p) h0) := by
    let δ1 := ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
      corrR1ShareF (ℓ := ℓ) η b (pkF p) corr.pkShares corr.coins i.val
    have h2 (r1 : KeySwitchKey d q ℓ) :
        (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).bind (fun r2 =>
          PMF.pure (combineRKGViewWord d q η b ℓ (encodeCiphertext ⟨p.1, p.2⟩)
            (kskResidues r1) (kskResidues r2) corr)) =
        (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).map (mk (pkF p) (kskAdd r1 δ1)) := by
      let δ2 := ThresholdFHE.sumKeySwitchKeys fun i : Fin m =>
        corrR2ShareF (ℓ := ℓ) η (pkF p) (kskAdd r1 δ1) corr.pkShares corr.coins i.val
      have heq := congrArg (PMF.map (mk (pkF p) (kskAdd r1 δ1))) (ksk_add_uniform_relabel δ2)
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at heq
      exact (congrArg _ (funext fun r2 => congrArg PMF.pure
        (combineRKGViewWord_enc η b ⟨p.1, p.2⟩ r1 r2 corr.pkShares corr.coins hlen))).trans heq
    simp_rw [h2]
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      congrArg (fun μ => μ.bind fun h0 =>
        (PMF.uniformOfFintype (KeySwitchKey d q ℓ)).map (mk (pkF p) h0))
        (ksk_add_uniform_relabel δ1)
  simp_rw [hstep]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun h0 => ?_)
  simp only [PMF.map]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun rlk => ?_)
  have hct : (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map
      (fun p => (p.1, p.2 + corruptBodySum d q η p.1 corr.pkShares)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) := by
    relabel_uniform (Equiv.prodShear (Equiv.refl _) fun a =>
      Equiv.addRight (corruptBodySum d q η a corr.pkShares))
  simpa only [PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, pkF] using
    congrArg (PMF.map fun p => mk ⟨p.1, p.2⟩ h0 rlk) hct

/-- Three-layer shift-relabeling characterization of `idealRKGView` strictly over public symbols:
replaces the combiner output on uniform honest shares by independent uniform `(h0_u, rlk_u, pk_u)`
paired with honestly sampled corrupt views. -/
theorem idealRKGView_eq_lift (F : Family) (m b ℓ : ℕ → ℕ) (κ : ℕ) :
    idealRKGView F m b ℓ κ =
      (ProbComp.eval (sampleCorruptShares F m κ)).bind fun corrPK =>
        (ProbComp.eval (OracleComp.replicate (m κ) do
          let u ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
          let e₀ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
          let e₁ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
          let r ← OracleComp.replicate (ℓ κ) (F.sampleU κ)
          let e₂ ← OracleComp.replicate (ℓ κ) (F.sampleE0 κ)
          let e₃ ← OracleComp.replicate (ℓ κ) (F.sampleE1 κ)
          return (⟨⟨u, e₀, e₁⟩, ⟨r, e₂, e₃⟩⟩ : RKGCoins))).bind fun corrCoins =>
          (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun h0_u =>
            (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).bind fun rlk_u =>
              (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
                encProd encBits encBits (encProd encBits encBits (encProd encBits encBits
                  (encCorruptRKGView ⟨corrPK, corrCoins⟩,
                    encKeySwitchKeyResidues (kskResidues h0_u)),
                  encKeySwitchKeyResidues (kskResidues rlk_u)), pk_u) := by
  let : Fintype (KeySwitchKey (F.d κ) (F.q κ) (ℓ κ)) :=
    Fintype.ofEquiv _ (kskEquivPairs (F.d κ) (F.q κ) (ℓ κ)).symm
  let : Nonempty (KeySwitchKey (F.d κ) (F.q κ) (ℓ κ)) := ⟨⟨fun _ => 0⟩⟩
  unfold idealRKGView sampleCorruptRKGView sampleRKGCoins uniformKSK
  rw [uniformEnsemble_one]
  simp only [pmf_norm, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun corrPK hpk => ?_
  have hlen : corrPK.length = m κ := by
    rw [eval_sampleCorruptShares] at hpk
    exact ((ProbComp.mem_support_replicate_iff _ _ _).mp hpk).1
  refine congrArg _ (funext fun corrCoins => ?_)
  have hL := idealRKG_inner_eq (d := F.d κ) (q := F.q κ) (ℓ := ℓ κ) (m := m κ)
    (F.η κ) (b κ) ⟨corrPK, corrCoins⟩ hlen
  simp_rw [← PMF.uniformOfFintype_map_equiv (kskEquivPairs (F.d κ) (F.q κ) (ℓ κ)).symm,
    PMF.bind_map] at hL
  simpa only [PMF.map, Function.comp_def, kskEquivPairs, Equiv.symm_mk, Equiv.coe_fn_mk] using hL

/-- Conditional composition step for additive `n`-of-`n` collective public-key encryption with
2-round collective relinearization key generation (`RKG`, `n = m κ + 1`, one honest party):
assumes indistinguishability directly between the full `(m κ + 1)`-party
`passiveCollectiveKeyGenWithRKG` and `idealRKGView` (already uniform `(h0_u, rlk_u, pk_u)` paired
with corrupt views via `idealRKGView_eq_lift`, leaving the reduction from a circular/KDM or LWE
assumption open) together with rank-1 two-sample `DecisionModuleLWEWith` to obtain unrestricted
`Encryption.INDCPAOf` (with corrupt shares/randomness, `h0`, `rlk`, and `pk_agg` all exposed). -/
theorem passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable {F : Family}
    {m b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (passiveCollectiveKeyGenWithRKG F m b ℓ κ)).map Prod.fst)
      (idealRKGView F m b ℓ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (passiveCollectiveKeyGenWithRKG F m b ℓ)
      (encryptWithAuxKey F) := by
  let sampleAux (κ : ℕ) : ProbComp (List Bool) := do
    let corr ← sampleCorruptRKGView F m ℓ κ
    let h0Res ← sampleUniformKSKRes κ (F.d κ) (F.q κ) (ℓ κ)
    let rlkRes ← sampleUniformKSKRes κ (F.d κ) (F.q κ) (ℓ κ)
    return encProd encBits encBits
      (encProd encBits encBits (encCorruptRKGView corr, encKeySwitchKeyResidues h0Res),
        encKeySwitchKeyResidues rlkRes)
  have _ := isPPTOn_sampleCorruptRKGView hm hℓ hS hEPk hU hE0 hE1
  have _ := isPPTOn_sampleUniformKSKRes hd hq hℓ
  have haux_ppt : IsPPTOn encUnary encBits sampleAux := by realize_ppt [sampleAux]
  have hstat : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (sampleAux κ)).bind fun aux =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (aux, pk))
      (idealRKGView F m b ℓ) :=
    ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
      have := negligible_one_div_two_pow
      negligible, fun κ => by
      rw [idealRKGView_eq_lift]
      simp only [sampleAux, sampleCorruptRKGView, sampleRKGCoins, pmf_norm, PMF.bind_bind,
        PMF.pure_bind]
      refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + 1 / 2 ^ κ) _ fun corrPK _ =>
        CloseTo.bind_right (ε := 1 / 2 ^ κ + 1 / 2 ^ κ) _ fun corrCoins _ => ?_).mono
        (by
          push_cast
          simp)
      have h2 := ((closeTo_sampleUniformKSKRes κ (F.d κ) (F.q κ) (ℓ κ)).map
        encKeySwitchKeyResidues).bind (δ := 1 / 2 ^ κ) (fun h0 _ =>
          ((closeTo_sampleUniformKSKRes κ (F.d κ) (F.q κ) (ℓ κ)).map
            encKeySwitchKeyResidues).bind_left fun rlk =>
              (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
                encProd encBits encBits
                  (encProd encBits encBits (encProd encBits encBits
                    (encCorruptRKGView ⟨corrPK, corrCoins⟩, h0), rlk), pk))
      simpa only [PMF.bind_map, Function.comp_def, kskResidues, ctResidues] using h2⟩
  exact indCPAOf_withAuxKey_of_keyIndistinguishable (passiveCollectiveKeyGenWithRKG F m b ℓ)
    sampleAux haux_ppt (hkey_ind.trans hstat.computationallyIndistinguishable.symm)
    hd hq hη hU hE0 hE1 hcop henc

private theorem isKSK_rkg_of_guards {d t q ℓ n b B_s B_e B_u1 B_e1 B_r B_e2 : ℕ}
    (pk : Ciphertext d q) (a : Negacyclic (ZMod q) d)
    (s : Fin n → Negacyclic ℤ d) (e_pk : Negacyclic ℤ d)
    (uK e₀K e₁K rK e₂K e₃K : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpk : pk = keyGenDet t (castPoly (∑ i : Fin n, s i)) a (castPoly e_pk))
    (hs : ∀ i : Fin n, ∀ k : Fin d, |(s i).coeffs k| ≤ (B_s : ℤ))
    (hepk : ∀ k : Fin d, |e_pk.coeffs k| ≤ ((n * B_e : ℕ) : ℤ))
    (huK : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(uK i j).coeffs k| ≤ (B_u1 : ℤ))
    (he₀K : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₀K i j).coeffs k| ≤ (B_e1 : ℤ))
    (he₁K : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₁K i j).coeffs k| ≤ (B_e1 : ℤ))
    (hrK : B_e ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(rK i j).coeffs k| ≤ (B_r : ℤ))
    (he₂K : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₂K i j).coeffs k| ≤ (B_e2 : ℤ))
    (he₃K : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₃K i j).coeffs k| ≤ (B_e2 : ℤ)) :
    let h0 := ThresholdFHE.sumKeySwitchKeys fun i : Fin n =>
      ThresholdFHE.rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (uK i j)) (fun j => castPoly (e₀K i j)) (fun j => castPoly (e₁K i j))
    let rlk := ThresholdFHE.sumKeySwitchKeys fun i : Fin n =>
      ThresholdFHE.rkgRound2Share t pk h0 (castPoly (s i))
        (fun j => castPoly (rK i j)) (fun j => castPoly (e₂K i j)) (fun j => castPoly (e₃K i j))
    ∃ err : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) rlk
        (fun j => (t : ℤ) • err j) ∧
      ∀ j : Fin ℓ, ∀ k : Fin d,
        |(err j).coeffs k| ≤ (ThresholdFHE.rkgNoiseBound n d B_s (n * B_e) B_u1 B_e1 B_r B_e2 : ℤ)
    := by
  let rK' := if B_e = 0 then fun _ _ => (0 : Negacyclic ℤ d) else rK
  have he0 (h : B_e = 0) : e_pk = 0 :=
    Negacyclic.ext (funext fun k => abs_nonpos_iff.mp (by simpa [h] using hepk k))
  have hrK' i j k : |(rK' i j).coeffs k| ≤ (B_r : ℤ) :=
    if h : B_e = 0 then by simp [rK', h] else by simpa [rK', h] using hrK h i j k
  have hp := ThresholdFHE.isKSK_rkg_phase t b pk a s e_pk uK e₀K e₁K rK e₂K e₃K hpk
  have hEq j : (∑ i : Fin n, (e_pk * rK i j + e₃K i j - e₂K i j * ∑ i', s i')) =
      ∑ i : Fin n, (e_pk * rK' i j + e₃K i j - e₂K i j * ∑ i', s i') :=
    Finset.sum_congr rfl fun i _ =>
      if h : B_e = 0 then by simp [he0 h, rK', h] else by simp [rK', h]
  have hsum_bd {B : ℕ} (p : Fin n → Negacyclic ℤ d)
      (hp : ∀ i k, |(p i).coeffs k| ≤ (B : ℤ)) k :
      |(∑ i : Fin n, p i).coeffs k| ≤ ((n * B : ℕ) : ℤ) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ p k fun i _ => hp i k
  by_cases hBs : B_s = 0
  · have hS0 : ∑ i : Fin n, s i = 0 := Finset.sum_eq_zero fun i _ =>
      Negacyclic.ext (funext fun k => abs_nonpos_iff.mp (by simpa [hBs] using hs i k))
    refine ⟨fun j => ∑ i : Fin n, (e_pk * rK' i j + e₃K i j), fun j => by
      simpa only [hS0, map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_add,
        sub_zero, show ∑ i, (e_pk * rK i j + e₃K i j) = ∑ i, (e_pk * rK' i j + e₃K i j) by
          simpa only [hS0, mul_zero, sub_zero] using hEq j] using hp j, fun j k => by
      simpa [hBs, ThresholdFHE.rkgNoiseBound, pkNoiseBound] using
        hsum_bd (fun i => e_pk * rK' i j + e₃K i j) (fun i k' =>
          (abs_add_le ((e_pk * rK' i j).coeffs k') ((e₃K i j).coeffs k')).trans
            (add_le_add (abs_negacyclicMul_le hepk (hrK' i j) k') (he₃K i j k'))) k⟩
  · let S := ∑ i : Fin n, s i
    let v₀ j := ∑ i : Fin n, (e_pk * uK i j + e₁K i j - e₀K i j * S)
    let v₂ j := ∑ i : Fin n, (e_pk * rK' i j + e₃K i j - e₂K i j * S)
    refine ⟨fun j => S * v₀ j + v₂ j, fun j => by simpa only [S, v₀, v₂, ← hEq j] using hp j,
      fun j k => ?_⟩
    have hS := hsum_bd s hs
    have hv₀ := hsum_bd (fun i => e_pk * uK i j + e₁K i j - e₀K i j * S)
      (fun i => abs_pkNoise_le hS hepk (huK hBs i j) (he₀K hBs i j) (he₁K hBs i j))
    have hv₂ := hsum_bd (fun i => e_pk * rK' i j + e₃K i j - e₂K i j * S)
      (fun i => abs_pkNoise_le hS hepk (hrK' i j) (he₂K hBs i j) (he₃K i j)) k
    have hmul := abs_negacyclicMul_le hS hv₀ k
    have hadd := abs_add_le ((S * v₀ j).coeffs k) ((v₂ j).coeffs k)
    simp only [coeffs_add, coeffs_mul, Pi.add_apply, ThresholdFHE.rkgNoiseBound, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow] at hmul hadd hv₂ ⊢
    nlinarith

/-- **Collective BGV multiplication (`mulRelin`) and 1-round threshold decryption correctness**
(`η = t`): encrypting `centerLiftPoly m₁` and `centerLiftPoly m₂` under an honest `n`-party
`collectivePK`, relinearizing their product with the 2-round collective `rlk`, and running 1-round
additive `ThresholdFHE.bgvDecrypt` recovers `m₁ * m₂`. -/
theorem collective_rkg_bgv_mul_decrypt_eq
    {d t q ℓ n b B_s B_e B_u B_e' B_u1 B_e1 B_r B_e2 B_sm : ℕ}
    (ht : d ≠ 0 → t ≠ 0) (hq : d ≠ 0 → t ≠ 1 → n * B_s ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) (s e e_sm : Fin n → Negacyclic ℤ d)
    (u₁ e₀₁ e₁₁ u₂ e₀₂ e₁₂ : Negacyclic ℤ d)
    (uK e₀K e₁K rK e₂K e₃K : Fin n → Fin ℓ → Negacyclic ℤ d)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (pkShares : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pkShares i = keyGenDet t (castPoly (s i)) a (castPoly (e i)))
    (hs : ∀ i : Fin n, ∀ k : Fin d, |(s i).coeffs k| ≤ (B_s : ℤ))
    (he : ∀ i : Fin n, ∀ k : Fin d, |(e i).coeffs k| ≤ (B_e : ℤ))
    (hu₁ : n * B_e ≠ 0 → ∀ k : Fin d, |u₁.coeffs k| ≤ (B_u : ℤ))
    (he₀₁ : n * B_s ≠ 0 → ∀ k : Fin d, |e₀₁.coeffs k| ≤ (B_e' : ℤ))
    (he₁₁ : ∀ k : Fin d, |e₁₁.coeffs k| ≤ (B_e' : ℤ))
    (hu₂ : n * B_e ≠ 0 → ∀ k : Fin d, |u₂.coeffs k| ≤ (B_u : ℤ))
    (he₀₂ : n * B_s ≠ 0 → ∀ k : Fin d, |e₀₂.coeffs k| ≤ (B_e' : ℤ))
    (he₁₂ : ∀ k : Fin d, |e₁₂.coeffs k| ≤ (B_e' : ℤ))
    (huK : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(uK i j).coeffs k| ≤ (B_u1 : ℤ))
    (he₀K : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₀K i j).coeffs k| ≤ (B_e1 : ℤ))
    (he₁K : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₁K i j).coeffs k| ≤ (B_e1 : ℤ))
    (hrK : B_e ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(rK i j).coeffs k| ≤ (B_r : ℤ))
    (he₂K : B_s ≠ 0 → ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₂K i j).coeffs k| ≤ (B_e2 : ℤ))
    (he₃K : ∀ i : Fin n, ∀ j : Fin ℓ, ∀ k : Fin d, |(e₃K i j).coeffs k| ≤ (B_e2 : ℤ))
    (hsm : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hdec : d ≠ 0 → t ≠ 1 →
      let B_pk := n * B_e
      let B_in := t / 2 + t * pkNoiseBound d (n * B_s) B_pk B_u B_e'
      let B_rlk := ThresholdFHE.rkgNoiseBound n d B_s B_pk B_u1 B_e1 B_r B_e2
      2 * ((d * B_in * B_in + t * ℓ * d * (2 ^ b - 1) * B_rlk) + n * t * B_sm) < q) :
    let pk := ThresholdFHE.collectivePK a pkShares
    let ct₁ := encryptDet t pk (castPoly u₁) (castPoly e₀₁) (castPoly e₁₁)
      (castPoly (centerLiftPoly m₁))
    let ct₂ := encryptDet t pk (castPoly u₂) (castPoly e₀₂) (castPoly e₁₂)
      (castPoly (centerLiftPoly m₂))
    let h0 := ThresholdFHE.sumKeySwitchKeys fun i : Fin n =>
      ThresholdFHE.rkgRound1Share t b pk (castPoly (s i))
        (fun j => castPoly (uK i j)) (fun j => castPoly (e₀K i j)) (fun j => castPoly (e₁K i j))
    let rlk := ThresholdFHE.sumKeySwitchKeys fun i : Fin n =>
      ThresholdFHE.rkgRound2Share t pk h0 (castPoly (s i))
        (fun j => castPoly (rK i j)) (fun j => castPoly (e₂K i j)) (fun j => castPoly (e₃K i j))
    let ct' := mulRelin b ℓ rlk ct₁ ct₂
    ThresholdFHE.bgvDecrypt t Finset.univ ct'
      (fun i => ThresholdFHE.bgvPartial t ct' (castPoly (s i)) (e_sm i)) = m₁ * m₂ := by
  by_cases hd : d = 0
  · subst hd
    exact Negacyclic.ext (funext fun r => r.elim0)
  by_cases ht1 : t = 1
  · subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  intro pk ct₁ ct₂ h0 rlk ct'
  have hdec' := hdec hd ht1
  have : NeZero t := ⟨ht hd⟩
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v₁, hph₁, hm₁, hv₁⟩ :=
    collectivePK_ct_phase_bd ht a s e u₁ e₀₁ e₁₁ m₁ pkShares hpk hs he hu₁ he₀₁ he₁₁
  obtain ⟨v₂, hph₂, hm₂, hv₂⟩ :=
    collectivePK_ct_phase_bd ht a s e u₂ e₀₂ e₁₂ m₂ pkShares hpk hs he hu₂ he₀₂ he₁₂
  by_cases hn : n = 0
  · subst hn
    let B_in0 := t / 2 + t * pkNoiseBound d (0 * B_s) (0 * B_e) B_u B_e'
    refine ThresholdFHE.bgv_decrypt_correct (B_v := d * B_in0 * B_in0) 0 (fun i => castPoly (s i))
      (by simp) _ (v₁ * v₂) (m₁ * m₂) e_sm ?_ (by rw [map_mul, hm₁, hm₂])
      (fun k => by simpa only [coeffs_mul, Nat.cast_mul, mul_assoc, B_in0] using
        abs_negacyclicMul_le hv₁ hv₂ k)
      hsm (by simpa [B_in0, ThresholdFHE.rkgNoiseBound, mul_assoc] using hdec')
    simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero, Ciphertext.phase, mul_zero,
      sub_zero] at hph₁ hph₂ ⊢
    simp [ct', ct₁, ct₂, pk, rlk, mulRelin, relin, keySwitch, keySwitchWith,
      ThresholdFHE.sumKeySwitchKeys, tensorMul, hph₁, hph₂, ← map_mul]
  obtain ⟨err, hrlk, herr⟩ := isKSK_rkg_of_guards (t := t) (b := b) pk a s (∑ i : Fin n, e i)
    uK e₀K e₁K rK e₂K e₃K (by
      dsimp only [pk]
      rw [ThresholdFHE.collectivePK_eq_keyGenDet t a (fun i => castPoly (s i))
        (fun i => castPoly (e i)) pkShares hpk, ← map_sum, ← map_sum])
    hs
    (fun k => by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ e k fun i _ => he i k)
    huK he₀K he₁K hrK he₂K he₃K
  by_cases hBs : B_s = 0
  · have hS0 : ∑ i : Fin n, s i = 0 := Finset.sum_eq_zero fun i _ =>
      Negacyclic.ext (funext fun k => abs_nonpos_iff.mp (by simpa [hBs] using hs i k))
    obtain ⟨e_ks, hks_ph, hks_mod, he_ks⟩ := keySwitch_zero_secret_phase_bd (B_in := 0) b rlk err
      (by simpa [hS0] using hrlk) herr ⟨(tensorMul ct₁ ct₂).c2, 0⟩ 0 0 (by simp [Ciphertext.phase])
      (by simp) (fun _ => by simp)
    refine ThresholdFHE.bgv_decrypt_correct 0 (fun i => castPoly (s i))
      (by rw [← map_sum, hS0, map_zero]) _ (v₁ * v₂ - e_ks) (m₁ * m₂) e_sm
      (by simp only [ct', mulRelin, relin, map_sub, Ciphertext.phase, Ciphertext.body_sub,
            mul_zero, sub_zero, tensorMul, map_mul,
            show ct₁.body = castPoly v₁ by simpa [ct₁, pk, hS0, Ciphertext.phase] using hph₁,
            show ct₂.body = castPoly v₂ by simpa [ct₂, pk, hS0, Ciphertext.phase] using hph₂,
            show (keySwitch b ℓ rlk { mask := ct₁.mask * ct₂.mask, body := 0 }).body =
              castPoly e_ks by simpa [Ciphertext.phase, tensorMul] using hks_ph])
      (by rw [map_sub, map_mul, hm₁, hm₂, hks_mod, sub_zero])
      (fun k => by
        have h1 := abs_negacyclicMul_le hv₁ hv₂ k
        have htri := abs_sub (negacyclicMul v₁.coeffs v₂.coeffs k) (e_ks.coeffs k)
        simp only [coeffs_sub, coeffs_mul, Pi.sub_apply, Nat.cast_add, Nat.cast_mul, zero_add]
          at h1 he_ks ⊢
        linarith [he_ks k]) hsm hdec'
  obtain ⟨hph', hmod', hbd'⟩ := BGV.mul_phase_and_noise_le b ℓ _ _ _
    (hq hd ht1 (Nat.mul_ne_zero hn hBs)) _ _ err hrlk herr ct₁ ct₂ v₁ v₂ m₁ m₂
    hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  exact ThresholdFHE.bgv_decrypt_correct (castPoly (∑ i : Fin n, s i)) (fun i => castPoly (s i))
    (by simp only [map_sum]) _ _ _ e_sm hph' hmod' hbd' hsm hdec'

/-! ### 2. Inline Witnesses -/

-- W1b: Nonzero `m = 1` (`n = 2`), `d = 2` collective RKG witness: (a) `q = 257, t = 2, b = 1,
-- ℓ = 9` checks word-level `collectiveRKGWord` and `mulRelinResidues`; (b) `q = 32767, t = 3,
-- b = 1, ℓ = 15` clears the full `collective_rkg_bgv_mul_decrypt_eq` margin (`19348 < 32767`).
private example :
    let a257 : Negacyclic (ZMod 257) 2 := ofCoeffs ![5, 7]
    let s : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let u : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
    let m : Negacyclic (ZMod 2) 2 := ofCoeffs ![1, 1]
    let m1 : Negacyclic (ZMod 2) 2 := ofCoeffs ![0, 1]
    let pk := ThresholdFHE.collectivePK a257 fun i =>
      keyGenDet 2 (castPoly (s i)) a257 (castPoly (e i))
    let ct := encryptDet 2 pk (castPoly u) 0 0 (castPoly (centerLiftPoly m))
    let ct1 := encryptDet 2 pk (castPoly u) 0 0 (castPoly (centerLiftPoly m1))
    let uK : Fin 2 → Fin 9 → Negacyclic ℤ 2 := fun i _ => ofCoeffs ![if i = 0 then 1 else 0, 0]
    let rK : Fin 2 → Fin 9 → Negacyclic ℤ 2 := fun i _ => ofCoeffs ![0, if i = 1 then 1 else 0]
    let r1Shares : Fin 2 → KeySwitchKey 2 257 9 := fun i =>
      ThresholdFHE.rkgRound1Share 2 1 pk (castPoly (s i))
        (fun j => castPoly (uK i j)) (fun _ => 0) (fun _ => 0)
    let h0 := ThresholdFHE.sumKeySwitchKeys r1Shares
    let rlk := ThresholdFHE.sumKeySwitchKeys fun i =>
      ThresholdFHE.rkgRound2Share 2 pk h0 (castPoly (s i))
        (fun j => castPoly (rK i j)) (fun _ => 0) (fun _ => 0)
    let a32 : Negacyclic (ZMod 32767) 2 := ofCoeffs ![11, 13]
    let m3a : Negacyclic (ZMod 3) 2 := ofCoeffs ![1, 2]
    let m3b : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let pk32 := ThresholdFHE.collectivePK a32 fun i =>
      keyGenDet 3 (castPoly (s i)) a32 (castPoly (e i))
    let c3a := encryptDet 3 pk32 (castPoly u) (castPoly u) (castPoly u)
      (castPoly (centerLiftPoly m3a))
    let c3b := encryptDet 3 pk32 (castPoly u) (castPoly u) (castPoly u)
      (castPoly (centerLiftPoly m3b))
    let uK32 : Fin 2 → Fin 15 → Negacyclic ℤ 2 := fun _ _ => ofCoeffs ![1, 0]
    let h0_32 := ThresholdFHE.sumKeySwitchKeys fun i : Fin 2 =>
      ThresholdFHE.rkgRound1Share 3 1 pk32 (castPoly (s i))
        (fun j => castPoly (uK32 i j)) (fun j => castPoly (uK32 i j)) (fun j => castPoly (uK32 i j))
    let rlk32 := ThresholdFHE.sumKeySwitchKeys fun i : Fin 2 =>
      ThresholdFHE.rkgRound2Share 3 pk32 h0_32 (castPoly (s i))
        (fun j => castPoly (uK32 i j)) (fun j => castPoly (uK32 i j)) (fun j => castPoly (uK32 i j))
    collectiveRKGWord 2 257 2 9 (ctResidues pk) (List.ofFn fun i => kskResidues (r1Shares i))
        (List.ofFn fun i =>
          ⟨polyResidues (castPoly (q := 257) (s i)).coeffs,
            List.ofFn fun j => polyResidues (castPoly (q := 257) (rK i j)).coeffs,
            List.replicate 9 [0, 0], List.replicate 9 [0, 0]⟩) = some (kskResidues rlk) ∧
      mulRelinResidues 2 257 1 9 (kskResidues rlk) (ctResidues ct) (ctResidues ct1) =
        ctResidues (mulRelin 1 9 rlk ct ct1) ∧
      ThresholdFHE.bgvDecrypt 3 Finset.univ (mulRelin 1 15 rlk32 c3a c3b)
        (fun i => ThresholdFHE.bgvPartial 3 (mulRelin 1 15 rlk32 c3a c3b)
          (castPoly (s i)) (e i)) = m3a * m3b := by
  intro a257 s e u m m1 pk ct ct1 uK rK r1Shares h0 rlk a32 m3a m3b pk32 c3a c3b uK32 h0_32 rlk32
  have hmul_ok := collective_rkg_bgv_mul_decrypt_eq (d := 2) (t := 3) (q := 32767) (ℓ := 15)
    (n := 2) (b := 1) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_u1 := 1) (B_e1 := 1)
    (B_r := 1) (B_e2 := 1) (B_sm := 1) (fun _ => by decide) (fun _ _ _ => by decide) a32 s e e
    u u u u u u uK32 uK32 uK32 uK32 uK32 uK32 m3a m3b _ (fun _ => rfl)
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [s])
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [e])
    (fun _ r => by fin_cases r <;> simp [u]) (fun _ r => by fin_cases r <;> simp [u])
    (fun r => by fin_cases r <;> simp [u]) (fun _ r => by fin_cases r <;> simp [u])
    (fun _ r => by fin_cases r <;> simp [u]) (fun r => by fin_cases r <;> simp [u])
    (fun _ _ _ r => by fin_cases r <;> simp [uK32]) (fun _ _ _ r => by fin_cases r <;> simp [uK32])
    (fun _ _ _ r => by fin_cases r <;> simp [uK32]) (fun _ _ _ r => by fin_cases r <;> simp [uK32])
    (fun _ _ _ r => by fin_cases r <;> simp [uK32]) (fun _ _ r => by fin_cases r <;> simp [uK32])
    (fun i r => by fin_cases i <;> fin_cases r <;> simp [e])
    (fun _ _ => by norm_num [pkNoiseBound, ThresholdFHE.rkgNoiseBound])
  have hrkg_w : collectiveRKGWord 2 257 2 9 (ctResidues pk)
      (List.ofFn fun i => kskResidues (r1Shares i))
      (List.ofFn fun i =>
        ⟨polyResidues (castPoly (q := 257) (s i)).coeffs,
          List.ofFn fun j => polyResidues (castPoly (q := 257) (rK i j)).coeffs,
          List.replicate 9 [0, 0], List.replicate 9 [0, 0]⟩) = some (kskResidues rlk) := by
    rw [collectiveRKGWord_eq (fun _ _ => by decide)]
    refine congrArg (some ∘ kskResidues ∘ ThresholdFHE.sumKeySwitchKeys) (funext fun i => ?_)
    have hr_eq : (fun j : Fin 9 => decodePolyResidues 2 257
        ((List.ofFn fun j' => polyResidues (castPoly (q := 257) (rK i j')).coeffs).getD j.val [])) =
        fun j => castPoly (rK i j) := funext fun j => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some,
        decodePolyResidues_polyResidues]
    have hz_eq : (fun j : Fin 9 => decodePolyResidues 2 257
        ((List.replicate 9 [0, 0]).getD j.val [])) = fun _ => 0 :=
      funext fun j => Negacyclic.ext (funext fun r => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left j.isLt,
          Option.getD_some]
        fin_cases r <;> simp [decodePolyResidues])
    rw [decodePolyResidues_polyResidues, hr_eq, hz_eq]
  exact ⟨hrkg_w, mulRelinResidues_eq 1 rlk ct ct1, hmul_ok⟩

-- W2b: Boundary witness covering `m = 0`, `d = 0`, `ℓ = 0`, `q = 0` on RKG word combiners,
-- empty-share `none` rejection, and `collective_rkg_bgv_mul_decrypt_eq` at `(d = 0, t = 0,
-- q = 0)`, `(t = 1, q = 0)`, `n = 0`, and `(B_s = 0, B_e = 0)` without `hq` or `hrK`.
private example :
    let F0 : Family :=
      { d := fun _ => 0, q := fun _ => 17, η := fun _ => 1
        sampleS := fun _ => pure [], sampleEPk := fun _ => pure []
        sampleU := fun _ => pure [], sampleE0 := fun _ => pure []
        sampleE1 := fun _ => pure [] }
    sumKSKWord 0 17 0 [] = none ∧
      collectiveRKGWord 0 17 1 0 ([], []) [] [] = none ∧
      sumKSKWord 0 17 0 [[]] = some [] ∧
      collectiveRKGWord 0 17 1 0 ([], []) [[]] [⟨[], [], [], []⟩] = some [] ∧
      sumKSKWord 0 0 0 (List.ofFn fun _ : Fin 1 => kskResidues (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0))
        = some (kskResidues (ThresholdFHE.sumKeySwitchKeys
          (fun _ : Fin 1 => (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0)))) ∧
      rkgRound1ShareWord 0 0 1 1 0 (ctResidues (0 : Ciphertext 0 0)) [] [] [] [] =
        kskResidues (ThresholdFHE.rkgRound1Share (ℓ := 0) 1 1 (0 : Ciphertext 0 0) 0
          (fun _ => 0) (fun _ => 0) (fun _ => 0)) ∧
      rkgRound2ShareWord 0 0 1 0 (ctResidues (0 : Ciphertext 0 0))
        (kskResidues (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0)) [] [] [] [] =
        kskResidues (ThresholdFHE.rkgRound2Share 1 (0 : Ciphertext 0 0)
          (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)) ∧
      collectiveRKGWord 0 0 1 0 (ctResidues (0 : Ciphertext 0 0))
        (List.ofFn fun _ : Fin 1 => kskResidues (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0))
        (List.ofFn fun _ : Fin 1 => ⟨[], [], [], []⟩) =
        some (kskResidues (ThresholdFHE.sumKeySwitchKeys fun _ : Fin 1 =>
          ThresholdFHE.rkgRound2Share 1 (0 : Ciphertext 0 0)
            (ThresholdFHE.sumKeySwitchKeys fun _ : Fin 1 => (⟨fun _ => 0⟩ : KeySwitchKey 0 0 0))
            0 (fun _ => 0) (fun _ => 0) (fun _ => 0))) ∧
      (∀ (m₁ m₂ : Negacyclic (ZMod 0) 0),
        let pk := ThresholdFHE.collectivePK (0 : Negacyclic (ZMod 0) 0)
          (Fin.elim0 : Fin 0 → Ciphertext 0 0)
        let ct₁ := encryptDet 0 pk 0 0 0 (castPoly (centerLiftPoly m₁))
        let ct₂ := encryptDet 0 pk 0 0 0 (castPoly (centerLiftPoly m₂))
        let rlk := ThresholdFHE.sumKeySwitchKeys (Fin.elim0 : Fin 0 → KeySwitchKey 0 0 0)
        ThresholdFHE.bgvDecrypt 0 Finset.univ (mulRelin 1 0 rlk ct₁ ct₂)
          (fun i => Fin.elim0 i) = m₁ * m₂) ∧
      (∀ (m₁ m₂ : Negacyclic (ZMod 1) 2),
        let pk := ThresholdFHE.collectivePK (0 : Negacyclic (ZMod 0) 2)
          (fun _ : Fin 1 => keyGenDet 1 0 0 0)
        let ct₁ := encryptDet 1 pk 0 0 0 (castPoly (centerLiftPoly m₁))
        let ct₂ := encryptDet 1 pk 0 0 0 (castPoly (centerLiftPoly m₂))
        let h0 := ThresholdFHE.sumKeySwitchKeys fun _ : Fin 1 =>
          ThresholdFHE.rkgRound1Share (ℓ := 0) 1 1 pk 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
        let rlk := ThresholdFHE.sumKeySwitchKeys fun _ : Fin 1 =>
          ThresholdFHE.rkgRound2Share 1 pk h0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
        let ct' := mulRelin 1 0 rlk ct₁ ct₂
        ThresholdFHE.bgvDecrypt 1 Finset.univ ct'
          (fun _ : Fin 1 => ThresholdFHE.bgvPartial 1 ct' 0 0) = m₁ * m₂) ∧
      (∀ (a : Negacyclic (ZMod 17) 2) (m₁ m₂ : Negacyclic (ZMod 2) 2),
        let pk := ThresholdFHE.collectivePK a (Fin.elim0 : Fin 0 → Ciphertext 2 17)
        let ct₁ := encryptDet 2 pk 0 0 0 (castPoly (centerLiftPoly m₁))
        let ct₂ := encryptDet 2 pk 0 0 0 (castPoly (centerLiftPoly m₂))
        let rlk := ThresholdFHE.sumKeySwitchKeys (Fin.elim0 : Fin 0 → KeySwitchKey 2 17 0)
        ThresholdFHE.bgvDecrypt 2 Finset.univ (mulRelin 1 0 rlk ct₁ ct₂)
          (fun i => Fin.elim0 i) = m₁ * m₂) ∧
      (∀ (a : Negacyclic (ZMod 17) 2) (m₁ m₂ : Negacyclic (ZMod 2) 2),
        let pk := ThresholdFHE.collectivePK a (fun _ : Fin 1 => keyGenDet 2 0 a 0)
        let ct₁ := encryptDet 2 pk 0 0 0 (castPoly (centerLiftPoly m₁))
        let ct₂ := encryptDet 2 pk 0 0 0 (castPoly (centerLiftPoly m₂))
        let h0 := ThresholdFHE.sumKeySwitchKeys fun _ : Fin 1 =>
          ThresholdFHE.rkgRound1Share (ℓ := 1) 2 1 pk 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
        let rlk := ThresholdFHE.sumKeySwitchKeys fun _ : Fin 1 =>
          ThresholdFHE.rkgRound2Share 2 pk h0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
        let ct' := mulRelin 1 1 rlk ct₁ ct₂
        ThresholdFHE.bgvDecrypt 2 Finset.univ ct'
          (fun _ : Fin 1 => ThresholdFHE.bgvPartial 2 ct' 0 0) = m₁ * m₂) ∧
      (encProd encBits encBits
          (encProd encBits encBits
            (encProd encBits encBits
              (encCorruptRKGView ⟨[], []⟩, encKeySwitchKeyResidues []),
              encKeySwitchKeyResidues []),
            encodeCiphertext (⟨0, 0⟩ : Ciphertext 0 17)),
        encList encNat []) ∈
        (ProbComp.eval (passiveCollectiveKeyGenWithRKG F0 (fun _ => 0) (fun _ => 1) (fun _ => 0)
          0)).support := by
  intro F0
  refine ⟨sumKSKWord_nil 0 17 0, collectiveRKGWord_nil_left 0 17 1 0 ([], []) [], rfl, rfl,
    sumKSKWord_eq (fun h _ => (h rfl).elim) _,
    rkgRound1ShareWord_eq (fun h _ => (h rfl).elim) 1 1 0 [] [] [] [],
    rkgRound2ShareWord_eq (fun h _ => (h rfl).elim) 1 0 ⟨fun _ => 0⟩ [] [] [] [],
    collectiveRKGWord_eq (fun h _ => (h rfl).elim) 1 0 _ _ _ _ _,
    fun m₁ m₂ => collective_rkg_bgv_mul_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_u1 := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_sm := 0)
      (fun h => (h rfl).elim) (fun h _ _ => (h rfl).elim) 0 Fin.elim0 Fin.elim0 Fin.elim0
      0 0 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 m₁ m₂ _
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun i => i.elim0) (fun i => i.elim0)
      (fun h _ => (h rfl).elim),
    fun m₁ m₂ => collective_rkg_bgv_mul_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_u1 := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_sm := 0)
      (fun _ => by decide) (fun _ h _ => (h rfl).elim) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
      0 0 0 0 0 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) m₁ m₂ _ (fun _ => rfl) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ => by simp) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ _ _ => by simp)
      (fun _ _ => by simp) (fun _ h => (h rfl).elim),
    fun a m₁ m₂ => collective_rkg_bgv_mul_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_u1 := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_sm := 0)
      (fun _ => by decide) (fun _ _ h => (h rfl).elim) a Fin.elim0 Fin.elim0 Fin.elim0
      0 0 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 m₁ m₂ _
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun i => i.elim0) (fun i => i.elim0)
      (fun _ _ => by norm_num [pkNoiseBound, ThresholdFHE.rkgNoiseBound]),
    fun a m₁ m₂ => collective_rkg_bgv_mul_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0)
      (B_u1 := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_sm := 0)
      (fun _ => by decide) (fun _ _ h => (h rfl).elim) a (fun _ => 0) (fun _ => 0) (fun _ => 0)
      0 0 0 0 0 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) m₁ m₂ _ (fun _ => rfl) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ => by simp) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun _ => by simp) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun _ _ _ => by simp)
      (fun _ _ => by simp) (fun _ _ => by norm_num [pkNoiseBound, ThresholdFHE.rkgNoiseBound]),
    ?_⟩
  rw [eval_passiveCollectiveKeyGenWithRKG]
  have hz : ∀ p : Negacyclic (ZMod 17) 0, p = 0 := fun p =>
    Negacyclic.ext (funext fun i => i.elim0)
  simp only [F0, pmf_norm, kskResidues, List.ofFn_zero, ThresholdFHE.collectivePK,
    ThresholdFHE.sumKeySwitchKeys, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    ProbComp.mem_support_replicate_iff, List.length_eq_zero_iff]
  refine ⟨[], ⟨rfl, fun _ h => nomatch h⟩, [], ⟨rfl, fun _ h => nomatch h⟩,
    [], ⟨rfl, fun _ h => nomatch h⟩, [], ⟨rfl, fun _ h => nomatch h⟩,
    [], ⟨rfl, fun _ h => nomatch h⟩, [], ⟨rfl, fun _ h => nomatch h⟩,
    [], ⟨rfl, fun _ h => nomatch h⟩, [], ⟨rfl, fun _ h => nomatch h⟩,
    [], ⟨rfl, fun _ h => nomatch h⟩, ?_⟩
  rw [Fin.sum_univ_one, Fin.cons_zero, Fin.sum_univ_one, Fin.cons_zero,
    hz (decodePolyResidues 0 17 []), hz (keyGenDet 1 0 0 0).body]
  rfl

-- W3b: Non-degenerate growing-family protocol witness (`d κ = 2 ^ Nat.size (κ + 1) ≥ 2`,
-- `q κ = 288 * (d κ) ^ 3 + 1`, `η = 3`, `m κ = κ + 1 ≥ 1`, `ℓ = 1`, `b = 1`), instantiating
-- `isPPTOn_passiveCollectiveKeyGenWithRKG`, `idealRKGView`, and the conditional step
-- `passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable` (`hkey_ind` and `henc` remain
-- assumed open hypotheses, not discharged here).
private example :
    let F : Family :=
      { d := fun κ => 2 ^ Nat.size (κ + 1)
        q := fun κ => 288 * (2 ^ Nat.size (κ + 1)) ^ 3 + 1
        η := fun _ => 3
        sampleS := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleEPk := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleU := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE0 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE1 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2) }
    (∀ κ, 2 ≤ F.d κ ∧ 1 ≤ κ + 1) ∧
      IsPPTOn encUnary (encProd encBits encBits)
        (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1)) ∧
      (∀ κ, (ProbComp.eval
        (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1) κ)).support
        |>.Nonempty) ∧
      (∀ κ, (idealRKGView F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1) κ).support.Nonempty) ∧
      (ComputationallyIndistinguishable
          (fun κ => (ProbComp.eval
            (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1) κ)).map
            Prod.fst)
          (idealRKGView F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1)) →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw →
        Encryption.INDCPAOf encBits
          (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1))
          (encryptWithAuxKey F)) := by
  intro F
  have hdeg (κ : ℕ) : 2 ≤ F.d κ ∧ F.d κ ≤ 2 * (κ + 1) := by
    have hpos : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
    have hhalf := Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
    exact ⟨by dsimp only [F]; have := Nat.lt_size_self (κ + 1); omega, by
      dsimp only [F]
      rw [show 2 ^ Nat.size (κ + 1) = 2 * 2 ^ (Nat.size (κ + 1) - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hpos]]
      exact Nat.mul_le_mul_left 2 hhalf⟩
  have hd_bin : ComputableInPolyTime F.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt)))
  have hd : ComputableInPolyTime F.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (hdeg κ).2).symm
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288)
        ((ComputableInPolyTime.binary_mul' hd_bin
          (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
          fun κ => congrArg encNat (by ring)))
      (ComputableInPolyTime.const 1)
  have hm : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary := by realize_ppt
  have _ : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have _ : ComputableInPolyTime (fun κ : ℕ => 2 ^ Nat.size (κ + 1)) encUnary encUnary := hd
  have hS : IsPPTOn encUnary (encList encNat) F.sampleS := by realize_ppt [F]
  have hcop3 : ∀ κ, Nat.Coprime (F.η κ) (F.q κ) := fun κ =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (by dsimp only [F]; omega)
  exact ⟨fun κ => ⟨(hdeg κ).1, Nat.succ_pos κ⟩,
    isPPTOn_passiveCollectiveKeyGenWithRKG hd hq (ComputableInPolyTime.const 3) hm
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) hS hS hS hS hS,
    fun κ => PMF.support_nonempty _,
    fun κ => PMF.support_nonempty _,
    fun hkey henc => passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable
      hd hq (ComputableInPolyTime.const 3) hm (ComputableInPolyTime.const 1)
      hS hS hS hS hS hcop3 hkey henc⟩

end Cslib.Crypto.RLWE.PublicKey
