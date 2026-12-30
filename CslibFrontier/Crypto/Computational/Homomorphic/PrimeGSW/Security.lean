/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Hiding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Size
import CslibFrontier.Probability.IID.List
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap

/-!
# Sub-exponential and uniform IND-CPA security for leveled prime-modulus GSW FHE

This module proves security and asymptotic bootstrappability of acyclic leveled `PrimeGSW`
(`Leveled.scheme (decryptionCircuits k p noise) budget`):

1. **Sub-exponential IND-CPA for leveled `PrimeGSW`:** via a `(2 * budget κ + 1)`-step top-down
   acyclic hybrid argument (`leveledIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE`),
   peeling one public key at a time from the top of the key chain (`LWE` computational hop
   followed by unconditional multi-bit uniform-matrix statistical hiding via
   `closeTo_uniformEncryptList_ideal` and `closeTo_uniformEncryptSingle_ideal`), with no
   circular-security assumption. When `noise.tvErr` also decays sub-exponentially
   (`SubExpTVErr noise.tvErr`), `leveledEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE` lifts
   this to the actual strict-PPT leveled encryption ensemble.
2. **Uniform `Encryption.INDCPA`:** `leveledScheme_indCPA` establishes standard adaptive two-stage
   IND-CPA for the actual PPT leveled scheme from standard `PrimeLWE.PrimeDecisionLWE`.
3. **Asymptotic non-vacuity of bootstrappability:** `eventually_bootstrappable_of_quasiPoly_le`
   proves that every modulus family with `2 ^ (Nat.clog 2 (κ + 2) ^ 3) ≤ p κ` and polynomially
   bounded `k`, `B` (with no upper growth assumption on `bitWidth (p κ)`) eventually satisfies the
   exact bootstrappability margin while remaining compatible with `SubExpPrimeDecisionLWE`'s ratio
   `p κ ≤ B κ * 2 ^ ((k κ) ^ ε)`.
4. **Leveled FHE assembly:** `exists_leveled_of_subExpPrimeDecisionLWE` combines exact
   correctness, fixed budget-independent widths, strict-PPT algorithms, budget-independent `NC^1`
   decryption circuits (depth `O(log(k * log p))` with uniform polynomial-time synthesis), uniform
   `Encryption.INDCPA`, and sub-exponential circuit IND-CPA under `SubExpPrimeDecisionLWE`.

## Main definitions

* `Cslib.Crypto.Homomorphic.PrimeGSW.leveledIdealKeyGen`, `.leveledIdealEncEnsemble`,
  `.leveledEncEnsemble`, `.leveledEncWidth`: leveled encryption challenge ensembles and width bound.

## Main results

* `Cslib.Crypto.Homomorphic.PrimeGSW.leveledScheme_indCPA`: standard uniform adaptive two-stage
  `Encryption.INDCPA` for leveled `PrimeGSW` from standard `PrimeLWE.PrimeDecisionLWE`.
* `PrimeGSW.leveledIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE`,
  `.leveledEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE`: sub-exponential IND-CPA for leveled
  `PrimeGSW` from `SubExpPrimeDecisionLWE`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.eventually_bootstrappable_of_quasiPoly_le`: asymptotic
  satisfiability of the bootstrappability margin.
* `Cslib.Crypto.Homomorphic.PrimeGSW.exists_leveled_of_subExpPrimeDecisionLWE`: combined leveled
  FHE assembly step from `SubExpPrimeDecisionLWE`.

## References

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
-/

public section

namespace Cslib.Crypto.Homomorphic.PrimeGSW

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.SubExp
open Turing.MultiTapeTM Filter
open scoped _root_.Matrix NNReal ENNReal

private theorem eval_encryptKeyLinks_append_singleton (E : Scheme) (n : ℕ)
    (ks : List (List Bool × List Bool)) (hne : ks ≠ []) (kv : List Bool × List Bool) :
    ProbComp.eval (E.encryptKeyLinks n (ks ++ [kv])) =
      (ProbComp.eval (E.encryptKeyLinks n ks)).bind fun linksPref =>
        (ProbComp.eval (E.encryptBits n kv.1 (ks.getLast hne).2)).map fun newLink =>
          linksPref ++ [newLink] := by
  have hks : ks = ks.dropLast ++ [ks.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hcat : ks ++ [kv] = ks.dropLast ++ ks.getLast hne :: [kv] := by
    conv_lhs => rw [hks]
    simp
  rw [hcat, E.encryptKeyLinks_append_cons n ks.dropLast (ks.getLast hne) [kv], ← hks]
  have hpair : ProbComp.eval (E.encryptKeyLinks n [ks.getLast hne, kv]) =
      (ProbComp.eval (E.encryptBits n kv.1 (ks.getLast hne).2)).map fun l => [l] := by
    simp only [Scheme.encryptKeyLinks, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
      Function.comp_def]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, hpair, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]

private theorem eval_encryptBits_eq_zipWith (k m p : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp.eval (bits.mapM fun μ => encryptSerialized k m p pk μ) =
      ((PMF.iid (ProbComp.eval (GSW.sampleCoinsSerialized k m (bitWidth p))) bits.length).map
        List.ofFn).map fun cs =>
        List.zipWith (fun μ c => encryptWithCoinsSerialized k m p pk μ c) bits cs := by
  induction bits with
  | nil => simp [PMF.iid]
  | cons b bs ih =>
    simp only [List.mapM_cons, List.length_cons, iid_map_ofFn_succ, ProbComp.eval_bind,
      ProbComp.eval_pure, ih]
    simp only [encryptSerialized, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, List.zipWith_cons_cons]

/-! ### Leveled ensembles and acyclic top-down hybrid definitions -/

/-- Exact-law leveled key-pair distribution (`2 * budget κ` encrypted links), matching
`Leveled.scheme (decryptionCircuits k p noise) budget` with `idealKeyGen` in place of
`keyGenSerialized`. -/
@[expose] noncomputable def leveledIdealKeyGen (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (κ : ℕ) :
    PMF (List Bool × List Bool) :=
  ((PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ))
    (2 * budget κ + 1)).map List.ofFn).bind fun keys =>
    (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ keys)).map fun links =>
      Leveled.keyPair (2 * budget κ) keys links

/-- Exact-law leveled `(leveledPk, Leveled.encrypt false/true)` challenge word ensemble. -/
@[expose] noncomputable def leveledIdealEncEnsemble (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ : ℕ) :
    PMF (List Bool) :=
  (leveledIdealKeyGen k p noise budget κ).bind fun pair =>
    (ProbComp.eval ((Leveled.scheme (decryptionCircuits k p noise) budget).encrypt κ pair.1 μ)).map
      fun ct => encProd encBits encBits (pair.1, ct)

/-- Strict-PPT leveled `(leveledPk, Leveled.encrypt false/true)` challenge word ensemble. -/
@[expose] noncomputable def leveledEncEnsemble (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ : ℕ) :
    PMF (List Bool) :=
  (ProbComp.eval ((Leveled.scheme (decryptionCircuits k p noise) budget).keyGen κ)).bind fun pair =>
    (ProbComp.eval ((Leveled.scheme (decryptionCircuits k p noise) budget).encrypt κ pair.1 μ)).map
      fun ct => encProd encBits encBits (pair.1, ct)

/-- Word-length upper bound for leveled `(leveledPk, taggedCt)` challenge words. -/
@[expose] def leveledEncWidth (k p budget : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * Leveled.publicKeyLengthBound (2 * budget κ) (secretWidth (k κ) (p κ))
        (samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)) (ciphertextWidth (k κ) (p κ)) +
    1 + (ciphertextWidth (k κ) (p κ) + 1)

private noncomputable def idealUniformLink (k p : ℕ) [NeZero p] : PMF (List (List Bool)) :=
  (PMF.iid (idealUniformCt k p) (secretWidth k p)).map List.ofFn

private noncomputable def leveledHybrid (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ) :
    PMF (List Bool) :=
  let D := 2 * budget κ
  let split := D + 1 - j
  ((PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)) split).map
    List.ofFn).bind fun keysLo =>
    ((PMF.iid (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)) (D + 1 - split)).map
      List.ofFn).bind fun pksHi =>
      (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ keysLo)).bind fun linksLo =>
        ((PMF.iid (idealUniformLink (k κ) (p κ)) (D - (split - 1))).map List.ofFn).bind
          fun linksHi =>
          (match keysLo with
            | k0 :: _ =>
                ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) k0.1 μ)
            | [] => idealUniformCt (k κ) (p κ)).map fun ct =>
            encProd encBits encBits
              (Leveled.encPublicKey (keysLo.map Prod.fst ++ pksHi, linksLo ++ linksHi),
                false :: ct)

private noncomputable def leveledHybridWithPkLaw (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (pkLaw : PMF (Matrix (Fin (samples (k κ) (p κ) κ)) (Fin (k κ + 1)) (ZMod (p κ)))) :
    PMF (List Bool) :=
  let D := 2 * budget κ
  match D - j with
  | 0 =>
    (pkLaw.map serializePublicMatrix).bind fun pk0 =>
      ((PMF.iid (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)) D).map List.ofFn).bind
        fun pksHi =>
        ((PMF.iid (idealUniformLink (k κ) (p κ)) D).map List.ofFn).bind fun linksHi =>
          (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) pk0 μ)).map
            fun ct =>
              encProd encBits encBits (Leveled.encPublicKey (pk0 :: pksHi, linksHi), false :: ct)
  | idx' + 1 =>
    ((PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)) (idx' + 1)).map
      List.ofFn).bind fun kPref =>
      (pkLaw.map serializePublicMatrix).bind fun pk =>
        ((PMF.iid (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)) j).map List.ofFn).bind
          fun pksHi =>
          (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ kPref)).bind fun linksPref =>
            (ProbComp.eval ((baseScheme k p noise).encryptBits κ pk
                (kPref.getLastD ([], [])).2)).bind fun newLink =>
              ((PMF.iid (idealUniformLink (k κ) (p κ)) j).map List.ofFn).bind fun linksHi =>
                (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ)
                    (kPref.headD ([], [])).1 μ)).map fun ct =>
                  encProd encBits encBits
                    (Leveled.encPublicKey (kPref.map Prod.fst ++ pk :: pksHi,
                      linksPref ++ newLink :: linksHi), false :: ct)

private noncomputable def leveledMidHybrid (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ) :
    PMF (List Bool) :=
  leveledHybridWithPkLaw k p noise budget μ κ j (PMF.uniformOfFintype _)

private theorem leveledHybrid_eq_split {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j a b c : ℕ)
    (ha : 2 * budget κ + 1 - j = a) (hb : 2 * budget κ + 1 - a = b)
    (hc : 2 * budget κ - (a - 1) = c) :
    leveledHybrid k p noise budget μ κ j =
      ((PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)) a).map
        List.ofFn).bind fun keysLo =>
        ((PMF.iid (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)) b).map List.ofFn).bind
          fun pksHi =>
          (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ keysLo)).bind fun linksLo =>
            ((PMF.iid (idealUniformLink (k κ) (p κ)) c).map List.ofFn).bind fun linksHi =>
              (match keysLo with
                | k0 :: _ =>
                    ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) k0.1 μ)
                | [] => idealUniformCt (k κ) (p κ)).map fun ct =>
                encProd encBits encBits
                  (Leveled.encPublicKey (keysLo.map Prod.fst ++ pksHi, linksLo ++ linksHi),
                    false :: ct) := by
  subst ha; subst hb; subst hc; rfl

private theorem leveledHybrid_zero {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ : ℕ) :
    leveledHybrid k p noise budget μ κ 0 = leveledIdealEncEnsemble k p noise budget μ κ := by
  rw [leveledHybrid_eq_split noise budget μ κ 0 (2 * budget κ + 1) 0 0
      (by omega) (by omega) (by omega),
    iid_map_ofFn_zero, iid_map_ofFn_zero, iid_map_ofFn_succ]
  unfold leveledIdealEncEnsemble leveledIdealKeyGen
  rw [iid_map_ofFn_succ]
  simp only [PMF.pure_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp, Function.comp_def,
    List.append_nil, List.map_cons, List.getD_cons_zero, Leveled.scheme, Leveled.keyPair,
    Leveled.encrypt, Leveled.publicKeyDecoder_decode_enc, ProbComp.eval_map, baseScheme]

private theorem leveledHybrid_end_eq {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (κ : ℕ) :
    leveledHybrid k p noise budget false κ (2 * budget κ + 1) =
      leveledHybrid k p noise budget true κ (2 * budget κ + 1) := by
  rw [leveledHybrid_eq_split noise budget false κ (2 * budget κ + 1) 0 (2 * budget κ + 1)
      (2 * budget κ) (by omega) (by omega) (by omega),
    leveledHybrid_eq_split noise budget true κ (2 * budget κ + 1) 0 (2 * budget κ + 1)
      (2 * budget κ) (by omega) (by omega) (by omega),
    iid_map_ofFn_zero]
  simp only [PMF.pure_bind]

/-! ### Auxiliary record and polynomial-time hybrid reduction transform -/

private structure LeveledHybridAux where
  k : ℕ
  m : ℕ
  p : ℕ
  isChallenge : Bool
  pksBefore : List (List Bool)
  pksAfter : List (List Bool)
  linksBefore : List (List (List Bool))
  linksAfter : List (List (List Bool))
  targetBits : List Bool
  coins : List GSW.SerializedCoins
  fixedCt : List Bool

private enc_structure encLeveledHybridAux : LeveledHybridAux where
  k : encUnary,
  m : encUnary,
  p : encNat,
  isChallenge : encBool,
  pksBefore : (encList encBits),
  pksAfter : (encList encBits),
  linksBefore : (encList (encList encBits)),
  linksAfter : (encList (encList encBits)),
  targetBits : encBits,
  coins : (encList GSW.encSerializedCoins),
  fixedCt : encBits

private def leveledHybridTransform (x : LeveledHybridAux × List Bool) : List Bool :=
  let a := x.1
  let pk := encMatrixToPublicWord a.k a.m a.p x.2
  if a.isChallenge then
    let ct := encryptWithCoinsSerialized a.k a.m a.p pk (a.targetBits.getD 0 false)
      (a.coins.getD 0 [])
    encProd encBits encBits (Leveled.encPublicKey (pk :: a.pksAfter, a.linksAfter), false :: ct)
  else
    let newLink := List.zipWith (fun μ c => encryptWithCoinsSerialized a.k a.m a.p pk μ c)
      a.targetBits a.coins
    let pks := a.pksBefore ++ pk :: a.pksAfter
    let links := a.linksBefore ++ newLink :: a.linksAfter
    encProd encBits encBits (Leveled.encPublicKey (pks, links), false :: a.fixedCt)

@[local fun_prop]
private theorem computableInPolyTime_zipEncryptWithCoins {α : Type} {encIn : α ↪ List Bool}
    {k m p : α → ℕ} {pk targetBits : α → List Bool} {coins : α → List GSW.SerializedCoins}
    (hk : ComputableInPolyTime k encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encNat) (hpk : ComputableInPolyTime pk encIn encBits)
    (htbits : ComputableInPolyTime targetBits encIn encBits)
    (hcoins : ComputableInPolyTime coins encIn (encList GSW.encSerializedCoins)) :
    ComputableInPolyTime (fun x =>
        List.zipWith (fun μ c => encryptWithCoinsSerialized (k x) (m x) (p x) (pk x) μ c)
          (targetBits x) (coins x))
      encIn (encList encBits) := by
  open ComputableInPolyTime in
  have hx := fst encIn encUnary
  have hi := snd encIn encUnary
  have hbody := computableInPolyTime_encryptWithCoinsSerialized (hk.comp' hx) (hm.comp' hx)
    (hp.comp' hx) (hpk.comp' hx) (bitsGetDWithInput (htbits.comp' hx) hi false)
    (listGetDWithInput (hcoins.comp' hx) hi [])
  refine (mapWithInput (f := fun (x : α) (i : ℕ) =>
      encryptWithCoinsSerialized (k x) (m x) (p x) (pk x) ((targetBits x).getD i false)
        ((coins x).getD i []))
    (range.comp (unary_min.comp
      (((length encBool).comp htbits).prod ((length GSW.encSerializedCoins).comp hcoins))))
    hbody).of_enc_eq fun x => by
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.length_zipWith, List.length_map] at hi1 hi2
      simp [List.getD_eq_getElem?_getD, show i < (targetBits x).length by omega,
        show i < (coins x).length by omega]

private theorem computableInPolyTime_leveledHybridTransform :
    ComputableInPolyTime leveledHybridTransform
      (encProd encLeveledHybridAux encBits) encBits := by
  open ComputableInPolyTime in
  have haux := fst encLeveledHybridAux encBits
  have hk := encLeveledHybridAux_k_polyTime haux
  have hm := encLeveledHybridAux_m_polyTime haux
  have hp := encLeveledHybridAux_p_polyTime haux
  have hpk := computableInPolyTime_encMatrixToPublicWord hk hm hp (snd encLeveledHybridAux encBits)
  have hchal := (((cons encBits).comp (hpk.prod (encLeveledHybridAux_pksAfter_polyTime haux))).prod
    (encLeveledHybridAux_linksAfter_polyTime haux)).prod
    (bitsCons (const false) (computableInPolyTime_encryptWithCoinsSerialized hk hm hp hpk
      (bitsGetDWithInput (encLeveledHybridAux_targetBits_polyTime haux) (const 0) false)
      (listGetDWithInput (encLeveledHybridAux_coins_polyTime haux) (const 0) [])))
  have hlink := (((listAppend encBits).comp ((encLeveledHybridAux_pksBefore_polyTime haux).prod
      ((cons encBits).comp (hpk.prod (encLeveledHybridAux_pksAfter_polyTime haux))))).prod
    ((listAppend (encList encBits)).comp ((encLeveledHybridAux_linksBefore_polyTime haux).prod
      ((cons (encList encBits)).comp ((computableInPolyTime_zipEncryptWithCoins hk hm hp hpk
        (encLeveledHybridAux_targetBits_polyTime haux)
        (encLeveledHybridAux_coins_polyTime haux)).prod
        (encLeveledHybridAux_linksAfter_polyTime haux)))))).prod
    (bitsCons (const false) (encLeveledHybridAux_fixedCt_polyTime haux))
  exact ((encLeveledHybridAux_isChallenge_polyTime haux).ite hchal hlink).of_enc_eq fun x => by
    cases h : x.1.isChallenge <;> simp [leveledHybridTransform, Leveled.encPublicKey, h]

private noncomputable def leveledHybridAuxLaw (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ) :
    PMF LeveledHybridAux :=
  let D := 2 * budget κ
  match D - j with
  | 0 =>
    ((PMF.iid (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)) D).map List.ofFn).bind
      fun pksHi =>
      ((PMF.iid (idealUniformLink (k κ) (p κ)) D).map List.ofFn).bind fun linksHi =>
        (ProbComp.eval (GSW.sampleCoinsSerialized (k κ) (samples (k κ) (p κ) κ)
            (bitWidth (p κ)))).map fun c0 =>
          ⟨k κ, samples (k κ) (p κ) κ, p κ, true, [], pksHi, [], linksHi, [μ], [c0], []⟩
  | idx' + 1 =>
    ((PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)) (idx' + 1)).map
      List.ofFn).bind fun kPref =>
      ((PMF.iid (uniformPkLaw (k κ) (samples (k κ) (p κ) κ) (p κ)) j).map List.ofFn).bind
        fun pksHi =>
        (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ kPref)).bind fun linksPref =>
          ((PMF.iid (idealUniformLink (k κ) (p κ)) j).map List.ofFn).bind fun linksHi =>
            (ProbComp.eval (encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ)
                (kPref.headD ([], [])).1 μ)).bind fun ct =>
              ((PMF.iid (ProbComp.eval (GSW.sampleCoinsSerialized (k κ) (samples (k κ) (p κ) κ)
                    (bitWidth (p κ)))) (kPref.getLastD ([], [])).2.length).map List.ofFn).map
                fun cs =>
                ⟨k κ, samples (k κ) (p κ) κ, p κ, false, kPref.map Prod.fst, pksHi, linksPref,
                  linksHi, (kPref.getLastD ([], [])).2, cs, ct⟩

/-! ### Computational and statistical hop lemmas for leveled `PrimeGSW` -/

private theorem leveledHybridWithPkLaw_eq_auxBind {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (pkLaw : PMF (Matrix (Fin (samples (k κ) (p κ) κ)) (Fin (k κ + 1)) (ZMod (p κ)))) :
    leveledHybridWithPkLaw k p noise budget μ κ j pkLaw =
      (leveledHybridAuxLaw k p noise budget μ κ j).bind fun a =>
        (pkLaw.map (PrimeLWE.encMatrix (samples (k κ) (p κ) κ) (k κ + 1) (p κ))).map
          fun bs => leveledHybridTransform (a, bs) := by
  unfold leveledHybridWithPkLaw leveledHybridAuxLaw
  dsimp only
  cases hsub : 2 * budget κ - j with
  | zero =>
    simp only [leveledHybridTransform, ↓reduceIte, List.getD_cons_zero, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind, PMF.map_comp, Function.comp_def, encMatrixToPublicWord_encMatrix,
      encryptSerialized, ProbComp.eval_bind, ProbComp.eval_pure]
    simp only [PMF.map, Function.comp_def]
    pmf_swap
  | succ idx' =>
    simp only [PMF.bind_map, PMF.bind_bind, PMF.map_comp, Function.comp_def, leveledHybridTransform,
      Bool.false_eq_true, ↓reduceIte, encMatrixToPublicWord_encMatrix, baseScheme,
      Scheme.encryptBits, eval_encryptBits_eq_zipWith]
    congr 1 with kPref : 1
    simp only [PMF.map]
    pmf_swap

private theorem leveledHybrid_eq_withPkLaw {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (hj : j < 2 * budget κ + 1) :
    leveledHybrid k p noise budget μ κ j =
      leveledHybridWithPkLaw k p noise budget μ κ j
        (LWE.publicMatrixLaw (k κ) (samples (k κ) (p κ) κ) (noise.law κ)) := by
  dsimp only [leveledHybridWithPkLaw]
  cases hsub : 2 * budget κ - j with
  | zero =>
    rw [leveledHybrid_eq_split noise budget μ κ j 1 (2 * budget κ) (2 * budget κ)
        (by omega) (by omega) (by omega),
      iid_map_ofFn_succ, iid_map_ofFn_zero,
      ← idealKeyGen_map_fst (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)]
    simp only [PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Scheme.encryptKeyLinks,
      List.tail_cons, List.zip_nil_right, List.mapM_nil, ProbComp.eval_pure, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, Function.comp_def]
  | succ idx' =>
    rw [leveledHybrid_eq_split noise budget μ κ j (idx' + 2) j j (by omega) (by omega) (by omega),
      iid_map_ofFn_succ_right _ (idx' + 1),
      ← idealKeyGen_map_fst (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ)]
    simp only [iid_map_ofFn_succ _ idx', PMF.bind_bind, PMF.bind_map, Function.comp_def,
      List.headD_cons]
    congr 1 with k0 : 1
    congr 1 with rest : 1
    have hne : k0 :: List.ofFn rest ≠ [] := List.cons_ne_nil _ _
    simp_rw [eval_encryptKeyLinks_append_singleton (baseScheme k p noise) κ
      (k0 :: List.ofFn rest) hne]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, List.cons_append, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast hne, Option.getD_some]

private theorem closeTo_leveledMidHybrid_chal {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ : ℕ) :
    CloseTo (leveledMidHybrid k p noise budget μ κ (2 * budget κ))
      (leveledHybrid k p noise budget μ κ (2 * budget κ + 1))
      ((((max 1 (secretWidth (k κ) (p κ)) * rows (k κ) (p κ) : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ κ : ℝ≥0)) := by
  set m := samples (k κ) (p κ) κ
  let wrap (step : PMF (List Bool × List Bool)) :=
    ((PMF.iid (uniformPkLaw (k κ) m (p κ)) (2 * budget κ)).map List.ofFn).bind fun pksHi =>
      ((PMF.iid (idealUniformLink (k κ) (p κ)) (2 * budget κ)).map List.ofFn).bind fun linksHi =>
        step.map fun q =>
          encProd encBits encBits (Leveled.encPublicKey (q.1 :: pksHi, linksHi), false :: q.2)
  have hmid : leveledMidHybrid k p noise budget μ κ (2 * budget κ) = wrap
      ((uniformPkLaw (k κ) m (p κ)).bind fun pk0 =>
        (ProbComp.eval (encryptSerialized (k κ) m (p κ) pk0 μ)).map (pk0, ·)) := by
    unfold leveledMidHybrid leveledHybridWithPkLaw
    simp only [wrap, uniformPkLaw, Nat.sub_self, m, PMF.map_bind, PMF.map_comp, Function.comp_def]
    pmf_swap
  have hnext : leveledHybrid k p noise budget μ κ (2 * budget κ + 1) = wrap
      ((uniformPkLaw (k κ) m (p κ)).bind fun pk0 => (idealUniformCt (k κ) (p κ)).map (pk0, ·)) := by
    rw [leveledHybrid_eq_split noise budget μ κ (2 * budget κ + 1) 0 (2 * budget κ + 1)
        (2 * budget κ) (by omega) (by omega) (by omega),
      iid_map_ofFn_zero, iid_map_ofFn_succ]
    simp only [wrap, m, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      Scheme.encryptKeyLinks, List.tail_nil, List.zip_nil_left, List.mapM_nil, ProbComp.eval_pure,
      List.map_nil, List.nil_append]
    pmf_swap
  rw [hmid, hnext]
  refine (CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ =>
    (closeTo_uniformEncryptSingle_ideal (k κ) (p κ) κ μ).map _).mono ?_
  gcongr
  exact Nat.le_mul_of_pos_left _ (by omega : 0 < max 1 (secretWidth (k κ) (p κ)))

private theorem closeTo_leveledMidHybrid_link {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j idx' : ℕ)
    (hsub : 2 * budget κ - j = idx' + 1) :
    CloseTo (leveledMidHybrid k p noise budget μ κ j)
      (leveledHybrid k p noise budget μ κ (j + 1))
      ((((max 1 (secretWidth (k κ) (p κ)) * rows (k κ) (p κ) : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ κ : ℝ≥0)) := by
  set m := samples (k κ) (p κ) κ
  let wrap (step : List (List Bool × List Bool) → PMF (List Bool × List (List Bool))) :=
    ((PMF.iid (idealKeyGen (k κ) m (p κ) (noise.law κ)) (idx' + 1)).map List.ofFn).bind
      fun kPref =>
      ((PMF.iid (uniformPkLaw (k κ) m (p κ)) j).map List.ofFn).bind fun pksHi =>
        (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ kPref)).bind fun linksPref =>
          ((PMF.iid (idealUniformLink (k κ) (p κ)) j).map List.ofFn).bind fun linksHi =>
            (ProbComp.eval (encryptSerialized (k κ) m (p κ) (kPref.headD ([], [])).1 μ)).bind
              fun ct => (step kPref).map fun q => encProd encBits encBits
                (Leveled.encPublicKey (kPref.map Prod.fst ++ q.1 :: pksHi,
                  linksPref ++ q.2 :: linksHi), false :: ct)
  have hmid : leveledMidHybrid k p noise budget μ κ j = wrap fun kPref =>
      (uniformPkLaw (k κ) m (p κ)).bind fun pk =>
        (ProbComp.eval ((baseScheme k p noise).encryptBits κ pk
          (kPref.getLastD ([], [])).2)).map (pk, ·) := by
    unfold leveledMidHybrid leveledHybridWithPkLaw
    simp only [wrap, uniformPkLaw, m, hsub, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1 with kPref : 1
    pmf_swap
  have hnext : leveledHybrid k p noise budget μ κ (j + 1) = wrap fun _ =>
      (uniformPkLaw (k κ) m (p κ)).bind fun pk => (idealUniformLink (k κ) (p κ)).map (pk, ·) := by
    rw [leveledHybrid_eq_split noise budget μ κ (j + 1) (idx' + 1) (j + 1) (j + 1)
        (by omega) (by omega) (by omega),
      iid_map_ofFn_succ _ idx', iid_map_ofFn_succ _ j, iid_map_ofFn_succ _ j]
    simp only [wrap, m, iid_map_ofFn_succ _ idx', PMF.bind_map, PMF.map_bind, PMF.bind_bind,
      PMF.map_comp, Function.comp_def, List.headD_cons]
    congr 1 with k0 : 1
    congr 1 with rest : 1
    simp only [PMF.map, Function.comp_def]
    pmf_swap
  rw [hmid, hnext]
  refine (CloseTo.bind_right
    (ε := (((secretWidth (k κ) (p κ) * rows (k κ) (p κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)) _
    fun kPref hkPref => CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ =>
      CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ => ?_).mono ?_
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hkPref
    have hskLen : ((List.ofFn v).getLastD ([], [])).2.length = secretWidth (k κ) (p κ) := by
      have hne : List.ofFn v ≠ [] := by simp
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.getLast_mem hne)
      exact hi ▸ (lengths_of_mem_support_idealKeyGen ((PMF.mem_support_iid_iff _ _).mp hv i)).2
    have hpairR : (uniformPkLaw (k κ) m (p κ)).bind (fun pk =>
        (idealUniformLink (k κ) (p κ)).map (pk, ·)) =
        idealUniformBits (k κ) m (p κ) ((List.ofFn v).getLastD ([], [])).2.length := by
      rw [hskLen]
      simp only [uniformPkLaw, idealUniformLink, idealUniformCt, idealUniformBits, PMF.iid_map,
        PMF.iid_eq_pi, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      simp only [PMF.map, Function.comp_def]
    rw [hpairR]
    exact ((closeTo_uniformEncryptList_ideal (k κ) (p κ) κ
      ((List.ofFn v).getLastD ([], [])).2).map _).mono (by rw [hskLen])
  · gcongr
    exact le_max_right 1 _

private theorem closeTo_leveledMidHybrid_next {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (hj : j < 2 * budget κ + 1) :
    CloseTo (leveledMidHybrid k p noise budget μ κ j)
      (leveledHybrid k p noise budget μ κ (j + 1))
      ((((max 1 (secretWidth (k κ) (p κ)) * rows (k κ) (p κ) : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ κ : ℝ≥0)) := by
  cases hsub : 2 * budget κ - j with
  | zero =>
    have hjD : j = 2 * budget κ := by omega
    subst hjD
    exact closeTo_leveledMidHybrid_chal noise budget μ κ
  | succ idx' =>
    exact closeTo_leveledMidHybrid_link noise budget μ κ j idx' hsub

/-! ### Support length bounds for leveled hybrids and auxiliary states -/

private theorem length_leveledPublicWord_le {k p budget : ℕ → ℕ} (κ : ℕ)
    (pks : List (List Bool)) (links : List (List (List Bool))) (ct : List Bool)
    (hpksLen : pks.length = 2 * budget κ + 1)
    (hpksW : ∀ pk ∈ pks, pk.length ≤ samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ))
    (hlinksLen : links.length = 2 * budget κ)
    (hlinksW : ∀ l ∈ links, l.length ≤ secretWidth (k κ) (p κ) ∧
      ∀ c ∈ l, c.length ≤ ciphertextWidth (k κ) (p κ))
    (hctW : ct.length ≤ ciphertextWidth (k κ) (p κ)) :
    (encProd encBits encBits (Leveled.encPublicKey (pks, links), false :: ct)).length ≤
      leveledEncWidth k p budget κ := by
  have hlpk := Leveled.length_encPublicKey_le (2 * budget κ) (secretWidth (k κ) (p κ))
    (samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)) (ciphertextWidth (k κ) (p κ))
    pks links hpksLen.le hpksW hlinksLen.le hlinksW
  simp only [leveledEncWidth, length_encProd, Turing.MultiTapeTM.encBits_apply, List.length_cons]
  omega

private theorem length_of_mem_support_encryptSerialized {k m p : ℕ} {pk : List Bool} {b : Bool}
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encryptSerialized k m p pk b)).support) :
    ct.length ≤ ciphertextWidth k p := by
  simp only [encryptSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨_, _, rfl⟩ := hct
  exact (length_encryptWithCoinsSerialized ..).le

private theorem mem_support_idealUniformLink_widths {k p : ℕ} [NeZero p]
    {l : List (List Bool)} (hl : l ∈ (idealUniformLink k p).support) :
    l.length = secretWidth k p ∧ ∀ c ∈ l, c.length = ciphertextWidth k p := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hl
  refine ⟨List.length_ofFn, fun c hc => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  obtain ⟨U, _, heq⟩ := (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iid_iff _ _).mp hv i)
  rw [← heq]
  simp [GSW.length_serializeCiphertext, ciphertextWidth, rows, sq]

private theorem pk_len_of_mem_iid_uniformPkLaw {k m p n : ℕ} [NeZero p] {v : Fin n → List Bool}
    (hv : v ∈ (PMF.iid (uniformPkLaw k m p) n).support) :
    ∀ pk ∈ List.ofFn v, pk.length ≤ m * (k + 1) * bitWidth p := by
  intro pk hpk
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpk
  obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff ..).mp ((PMF.mem_support_iid_iff _ _).mp hv i)
  exact heq ▸ (length_serializePublicMatrix ..).le

private theorem link_len_of_mem_iid_idealUniformLink {k p n : ℕ} [NeZero p]
    {v : Fin n → List (List Bool)} (hv : v ∈ (PMF.iid (idealUniformLink k p) n).support) :
    ∀ l ∈ List.ofFn v, l.length ≤ secretWidth k p ∧ ∀ c ∈ l, c.length ≤ ciphertextWidth k p := by
  intro l hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  have ⟨h1, h2⟩ := mem_support_idealUniformLink_widths ((PMF.mem_support_iid_iff _ _).mp hv i)
  exact ⟨h1.le, fun c hc => (h2 c hc).le⟩

private theorem length_leveledHybrid_end {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ : ℕ) :
    ∀ bs ∈ (leveledHybrid k p noise budget μ κ (2 * budget κ + 1)).support,
      bs.length ≤ leveledEncWidth k p budget κ := by
  intro bs hbs
  rw [leveledHybrid_eq_split noise budget μ κ (2 * budget κ + 1) 0 (2 * budget κ + 1) (2 * budget κ)
    (by omega) (by omega) (by omega), iid_map_ofFn_zero] at hbs
  simp only [PMF.pure_bind, Scheme.encryptKeyLinks, List.tail_nil, List.zip_nil_left,
    List.mapM_nil, ProbComp.eval_pure, List.map_nil, List.nil_append, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hbs
  obtain ⟨_, ⟨vP, hvP, rfl⟩, _, ⟨vL, hvL, rfl⟩, ct, hct, rfl⟩ := hbs
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hct
  exact length_leveledPublicWord_le κ _ _ _ List.length_ofFn (pk_len_of_mem_iid_uniformPkLaw hvP)
    List.length_ofFn (link_len_of_mem_iid_idealUniformLink hvL)
    (by simp [GSW.length_serializeCiphertext, ciphertextWidth, rows, sq])

private def leveledAuxMaxLen (k p budget : ℕ → ℕ) (κ : ℕ) : ℕ :=
  let pkW := samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)
  let ctW := ciphertextWidth (k κ) (p κ)
  let sW := secretWidth (k κ) (p κ)
  let D := 2 * budget κ
  let pksMax := (D + 1) * (2 * pkW + 1)
  let linksMax := D * (2 * (sW * (2 * ctW + 1)) + 1)
  let coinsMax :=
    (sW + 1) * (2 * ((k κ + 1) * (2 * (bitWidth (p κ) * (2 * samples (k κ) (p κ) κ + 1)) + 1)) + 1)
  2 * k κ + 1 + (2 * samples (k κ) (p κ) κ + 1 + (2 * bitWidth (p κ) + 1 + (2 * 1 + 1 +
    (2 * pksMax + 1 + (2 * pksMax + 1 + (2 * linksMax + 1 + (2 * linksMax + 1 +
      (2 * (sW + 1) + 1 + (2 * coinsMax + 1 + ctW)))))))))

private theorem polynomiallyBounded_leveledAuxMaxLen {k p budget : ℕ → ℕ}
    (hk : PolynomiallyBounded k) (hpsize : PolynomiallyBounded fun κ => bitWidth (p κ))
    (hm : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ)
    (hbudget : PolynomiallyBounded budget) :
    PolynomiallyBounded (leveledAuxMaxLen k p budget) := by
  have hsW : PolynomiallyBounded fun κ => secretWidth (k κ) (p κ) := by unfold secretWidth; fun_prop
  have hctW : PolynomiallyBounded fun κ => ciphertextWidth (k κ) (p κ) := by
    unfold ciphertextWidth rows; fun_prop
  unfold leveledAuxMaxLen
  dsimp only
  fun_prop

private structure LeveledAuxValid (k p budget : ℕ → ℕ) (κ : ℕ) (a : LeveledHybridAux) : Prop where
  hk : a.k = k κ
  hm : a.m = samples (k κ) (p κ) κ
  hp : a.p = p κ
  hpksSum : a.pksBefore.length + a.pksAfter.length = 2 * budget κ
  hpksB : ∀ pk ∈ a.pksBefore, pk.length ≤ samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)
  hpksA : ∀ pk ∈ a.pksAfter, pk.length ≤ samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ)
  hlinksSum : a.linksBefore.length + a.linksAfter.length + (if a.isChallenge then 0 else 1) =
    2 * budget κ
  hlinksB : ∀ l ∈ a.linksBefore, l.length ≤ secretWidth (k κ) (p κ) ∧
    ∀ c ∈ l, c.length ≤ ciphertextWidth (k κ) (p κ)
  hlinksA : ∀ l ∈ a.linksAfter, l.length ≤ secretWidth (k κ) (p κ) ∧
    ∀ c ∈ l, c.length ≤ ciphertextWidth (k κ) (p κ)
  hchalEmpty : a.isChallenge = true → a.pksBefore = [] ∧ a.linksBefore = []
  htb : a.targetBits.length ≤ secretWidth (k κ) (p κ) + 1
  htbLink : a.isChallenge = false → a.targetBits.length = secretWidth (k κ) (p κ)
  hcsLen : a.coins.length = a.targetBits.length
  hcsMem : ∀ c ∈ a.coins, c ∈ (ProbComp.eval (GSW.sampleCoinsSerialized (k κ)
    (samples (k κ) (p κ) κ) (bitWidth (p κ)))).support
  hct : a.fixedCt.length ≤ ciphertextWidth (k κ) (p κ)

private theorem leveledAuxValid_of_mem {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (hj : j < 2 * budget κ + 1) {a : LeveledHybridAux}
    (ha : a ∈ (leveledHybridAuxLaw k p noise budget μ κ j).support) :
    LeveledAuxValid k p budget κ a := by
  unfold leveledHybridAuxLaw at ha
  cases hsub : 2 * budget κ - j with
  | zero =>
    simp only [hsub, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
    obtain ⟨_, ⟨vP, hvP, rfl⟩, _, ⟨vL, hvL, rfl⟩, c0, hc0, rfl⟩ := ha
    exact ⟨rfl, rfl, rfl, by simp, by simp, pk_len_of_mem_iid_uniformPkLaw hvP, by simp, by simp,
      link_len_of_mem_iid_idealUniformLink hvL, fun _ => ⟨rfl, rfl⟩, by simp, by simp, rfl,
      fun c hc => by simpa [List.mem_singleton.mp hc] using hc0, by simp⟩
  | succ idx' =>
    simp only [hsub, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
    obtain ⟨_, ⟨vK, hvK, rfl⟩, _, ⟨vP, hvP, rfl⟩, linksPref, hlP, _, ⟨vL, hvL, rfl⟩, ct, hct,
      _, ⟨vC, hvC, rfl⟩, rfl⟩ := ha
    have hkMem (i : Fin (idx' + 1)) :=
      lengths_of_mem_support_idealKeyGen ((PMF.mem_support_iid_iff _ _).mp hvK i)
    have hne : List.ofFn vK ≠ [] := by simp
    have hskL : ((List.ofFn vK).getLastD ([], [])).2.length = secretWidth (k κ) (p κ) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.getLast_mem hne)
      exact hi ▸ (hkMem i).2
    obtain ⟨hlPL, hlPM⟩ := Scheme.length_and_mem_of_mem_support_encryptKeyLinks
      (width := secretWidth (k κ) (p κ)) (ctBound := ciphertextWidth (k κ) (p κ))
      (fun kv hkv => ⟨by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hkv; exact (hkMem i).2.le,
        fun _ _ hct => length_of_mem_support_encryptSerialized hct⟩) hlP
    refine ⟨rfl, rfl, rfl, by simp; omega, fun pk hpk => ?_, pk_len_of_mem_iid_uniformPkLaw hvP,
      by simp at hlPL ⊢; omega, hlPM, link_len_of_mem_iid_idealUniformLink hvL, by simp,
      by dsimp; omega, fun _ => hskL, by simp, fun c hc => ?_,
      length_of_mem_support_encryptSerialized hct⟩
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hpk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hkv
      exact (hkMem i).1.le
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact (PMF.mem_support_iid_iff _ _).mp hvC i

private theorem length_leveledHybridAux_le {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (hj : j < 2 * budget κ + 1) {a : LeveledHybridAux}
    (ha : a ∈ (leveledHybridAuxLaw k p noise budget μ κ j).support) :
    (encLeveledHybridAux a).length ≤ leveledAuxMaxLen k p budget κ := by
  have hv := leveledAuxValid_of_mem noise budget μ κ j hj ha
  have e1 := length_encList_le_mul encBits
    (((Nat.le_add_right ..).trans hv.hpksSum.le).trans (Nat.le_add_right _ 1)) hv.hpksB
  have e2 := length_encList_le_mul encBits
    (((Nat.le_add_left ..).trans hv.hpksSum.le).trans (Nat.le_add_right _ 1)) hv.hpksA
  have e3 := length_encList_le_mul (encList encBits)
    (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans hv.hlinksSum.le)
    fun l h => length_encList_le_mul encBits (hv.hlinksB l h).1 (hv.hlinksB l h).2
  have e4 := length_encList_le_mul (encList encBits)
    (((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans hv.hlinksSum.le)
    fun l h => length_encList_le_mul encBits (hv.hlinksA l h).1 (hv.hlinksA l h).2
  have e6 := length_encList_le_mul GSW.encSerializedCoins (hv.hcsLen.le.trans hv.htb)
    fun c hc => length_encSerializedCoins_of_mem (hv.hcsMem c hc)
  simp only [encLeveledHybridAux_apply, encLeveledHybridAuxFields, length_encProd, encUnary_apply,
    List.length_replicate, Turing.MultiTapeTM.encBool_apply, Turing.MultiTapeTM.encBits_apply,
    List.length_singleton, Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len, hv.hk, hv.hm,
    hv.hp, leveledAuxMaxLen, bitWidth] at e1 e2 e3 e4 e6 ⊢
  linarith [hv.htb, hv.hct]

private theorem length_leveledHybridTransform_of_mem {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (μ : Bool) (κ j : ℕ)
    (hj : j < 2 * budget κ + 1) {a : LeveledHybridAux}
    (ha : a ∈ (leveledHybridAuxLaw k p noise budget μ κ j).support) (word : List Bool) :
    (leveledHybridTransform (a, word)).length ≤ leveledEncWidth k p budget κ := by
  have hv := leveledAuxValid_of_mem noise budget μ κ j hj ha
  unfold leveledHybridTransform
  dsimp only
  cases hflag : a.isChallenge with
  | true =>
    obtain ⟨hb0, hlb0⟩ := hv.hchalEmpty hflag
    simp only [↓reduceIte, hv.hk, hv.hm, hv.hp]
    refine length_leveledPublicWord_le κ _ _ _
      (by have := hv.hpksSum; simp [hb0] at this ⊢; omega)
      (fun pk hpk => (List.mem_cons.mp hpk).elim (· ▸ (length_encMatrixToPublicWord ..).le)
        (hv.hpksA pk))
      (by have := hv.hlinksSum; simp [hflag, hlb0] at this ⊢; omega) hv.hlinksA
      (length_encryptWithCoinsSerialized ..).le
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hv.hk, hv.hm, hv.hp]
    refine length_leveledPublicWord_le κ _ _ _ (by have := hv.hpksSum; simp; omega)
      (fun pk hpk => by
        rcases List.mem_append.mp hpk with h1 | h2
        · exact hv.hpksB pk h1
        · exact (List.mem_cons.mp h2).elim (· ▸ (length_encMatrixToPublicWord ..).le) (hv.hpksA pk))
      (by have := hv.hlinksSum; simp [hflag] at this ⊢; omega) (fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · exact hv.hlinksB l h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · refine ⟨by rw [List.length_zipWith, hv.hcsLen, min_self, hv.htbLink hflag],
              fun c hc => ?_⟩
            obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.mp hc
            simp only [List.getElem_zipWith]
            exact (length_encryptWithCoinsSerialized ..).le
          · exact hv.hlinksA l h3) hv.hct

/-! ### Sub-exponential and uniform IND-CPA theorems for leveled `PrimeGSW` -/

/-- Exact-law leveled `PrimeGSW` achieves sub-exponential IND-CPA directly from
`SubExpPrimeDecisionLWE` for any polynomially bounded depth budget `budget`, without any
circular-security assumption. -/
theorem leveledIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE {k p budget : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : PrimeLWE.BoundedPrimeNoise p} {ε : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE p k noise ε)
    (hbudget : PolynomiallyBounded budget) :
    SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
      (leveledIdealEncEnsemble k p noise budget false)
      (leveledIdealEncEnsemble k p noise budget true) := by
  obtain ⟨_, _, hkPoly, hratio, _, _, hsec⟩ := hLWE
  have hpsize : PolynomiallyBounded fun κ => bitWidth (p κ) :=
    PrimeLWE.polynomiallyBounded_size_of_subExpRatio hkPoly noise.bound_poly hratio
  have hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ := by
    unfold samples rows; fun_prop
  obtain ⟨wIn, hwInPoly, hLWEind⟩ := hsec _ hmPoly
  have hside (μ : Bool) :=
    (show (fun κ => leveledHybrid k p noise budget μ κ 0) =
        leveledIdealEncEnsemble k p noise budget μ from
      funext (leveledHybrid_zero noise budget μ)) ▸
    subExp_of_polyHybrid_stat (leveledHybrid k p noise budget μ)
      (leveledMidHybrid k p noise budget μ) (leveledHybridAuxLaw k p noise budget μ)
      leveledHybridTransform computableInPolyTime_leveledHybridTransform hLWEind hwInPoly
      (by unfold leveledEncWidth Leveled.publicKeyLengthBound secretWidth ciphertextWidth rows
          fun_prop)
      (by fun_prop) (polynomiallyBounded_leveledAuxMaxLen hkPoly hpsize hmPoly hbudget)
      (((by unfold secretWidth; fun_prop :
          PolynomiallyBounded fun κ => 1 + secretWidth (k κ) (p κ)).mono
        (Eventually.of_forall fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))).mul
        (by unfold rows; fun_prop))
      (length_leveledHybrid_end noise budget μ)
      (fun κ j hj _ ha => length_leveledHybridAux_le noise budget μ κ j hj ha)
      (fun κ j hj =>
        ⟨(leveledHybrid_eq_withPkLaw noise budget μ κ j hj).trans
            (leveledHybridWithPkLaw_eq_auxBind noise budget μ κ j _),
         leveledHybridWithPkLaw_eq_auxBind noise budget μ κ j _⟩)
      (fun κ j hj _ ha =>
        ⟨fun w _ => length_leveledHybridTransform_of_mem noise budget μ κ j hj ha w,
         fun w _ => length_leveledHybridTransform_of_mem noise budget μ κ j hj ha w⟩)
      (closeTo_leveledMidHybrid_next noise budget μ)
  have h1 := (show (fun κ => leveledHybrid k p noise budget false κ (2 * budget κ + 1)) =
      fun κ => leveledHybrid k p noise budget true κ (2 * budget κ + 1) from
    funext (leveledHybrid_end_eq noise budget)) ▸ hside false
  exact (h1.trans (hside true).symm).subExp

private theorem length_leveledWrap_le {k p budget : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (μ : Bool) (κ : ℕ)
    (keysLaw : PMF (Fin (2 * budget κ + 1) → List Bool × List Bool))
    (hkeys : ∀ keys ∈ keysLaw.support, ∀ i,
      (keys i).1.length = samples (k κ) (p κ) κ * (k κ + 1) * bitWidth (p κ) ∧
        (keys i).2.length = secretWidth (k κ) (p κ)) :
    ∀ bs ∈ ((keysLaw.map List.ofFn).bind fun keys =>
      (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ keys)).bind fun links =>
        let pk := Leveled.encPublicKey (keys.map Prod.fst, links)
        (ProbComp.eval
            ((Leveled.scheme (decryptionCircuits k p noise) budget).encrypt κ pk μ)).map
          fun ct => encProd encBits encBits (pk, ct)).support,
      bs.length ≤ leveledEncWidth k p budget κ := by
  intro bs hbs
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Leveled.scheme, Leveled.encrypt,
    Leveled.publicKeyDecoder_decode_enc, ProbComp.eval_map] at hbs
  obtain ⟨_, ⟨keys, hks, rfl⟩, links, hls, _, ⟨ct, hct, rfl⟩, rfl⟩ := hbs
  obtain ⟨hlinksLen, hlinksSpec⟩ := Scheme.length_and_mem_of_mem_support_encryptKeyLinks
    (width := secretWidth (k κ) (p κ)) (ctBound := ciphertextWidth (k κ) (p κ))
    (fun kv hkv => ⟨by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hkv; exact (hkeys keys hks i).2.le,
      fun _ _ hct => length_of_mem_support_encryptSerialized hct⟩) hls
  refine length_leveledPublicWord_le κ ((List.ofFn keys).map Prod.fst) links ct (by simp)
    (fun pk hpk => by
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hpk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hkv
      exact (hkeys keys hks i).1.le)
    (by simp at hlinksLen; omega) hlinksSpec (length_of_mem_support_encryptSerialized hct)

private theorem leveledEncEnsemble_close_ideal {k p budget : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] (noise : PrimeLWE.BoundedPrimeNoise p)
    (hkPoly : PolynomiallyBounded k) (hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ)
    (hbudget : PolynomiallyBounded budget) (htv : SubExpTVErr noise.tvErr) (μ : Bool) :
    SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
      (leveledEncEnsemble k p noise budget μ) (leveledIdealEncEnsemble k p noise budget μ) := by
  let wrap (κ : ℕ) (keysLaw : PMF (Fin (2 * budget κ + 1) → List Bool × List Bool)) :=
    (keysLaw.map List.ofFn).bind fun keys =>
      (ProbComp.eval ((baseScheme k p noise).encryptKeyLinks κ keys)).bind fun links =>
        let pk := Leveled.encPublicKey (keys.map Prod.fst, links)
        (ProbComp.eval ((Leveled.scheme (decryptionCircuits k p noise) budget).encrypt κ pk μ)).map
          fun ct => encProd encBits encBits (pk, ct)
  let midKeys (κ : ℕ) := PMF.iid
    (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (ProbComp.eval (noise.sample κ)))
    (2 * budget κ + 1)
  have heqPPT (κ : ℕ) : leveledEncEnsemble k p noise budget μ κ =
      wrap κ (PMF.iid (ProbComp.eval ((baseScheme k p noise).keyGen κ)) (2 * budget κ + 1)) := by
    simp only [leveledEncEnsemble, wrap, Leveled.scheme, Leveled.keyGen, Scheme.generateKeyChain,
      Scheme.generateKeys, ProbComp.eval_replicate_iid, Leveled.keyPair, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
  have heqIdeal (κ : ℕ) : leveledIdealEncEnsemble k p noise budget μ κ =
      wrap κ (PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) (noise.law κ))
        (2 * budget κ + 1)) := by
    simp only [leveledIdealEncEnsemble, leveledIdealKeyGen, wrap, Leveled.keyPair, PMF.bind_map,
      PMF.bind_bind, Function.comp_def]
  have hIdealLen (κ : ℕ) (law : PMF (ZMod (p κ))) :
      ∀ bs ∈ (wrap κ (PMF.iid (idealKeyGen (k κ) (samples (k κ) (p κ) κ) (p κ) law)
        (2 * budget κ + 1))).support, bs.length ≤ leveledEncWidth k p budget κ :=
    length_leveledWrap_le noise μ κ _ fun _ h i =>
      lengths_of_mem_support_idealKeyGen ((PMF.mem_support_iid_iff _ _).mp h i)
  have h1 : SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
      (leveledEncEnsemble k p noise budget μ) (fun κ => wrap κ (midKeys κ)) :=
    (subExp_of_closeTo_exp
      (by fun_prop : PolynomiallyBounded fun κ =>
        (2 * budget κ + 1) * (k κ + samples (k κ) (p κ) κ * k κ))
      (fun κ => heqPPT κ ▸ length_leveledWrap_le noise μ κ _ fun _ h i =>
        lengths_of_mem_support_keyGenSerialized ((PMF.mem_support_iid_iff _ _).mp h i))
      (fun κ => hIdealLen κ _) (Eventually.of_forall fun κ => by
        rw [heqPPT]
        refine ((((closeTo_keyGenSerialized_eval (noise.sample κ)).iid
          (2 * budget κ + 1)).map List.ofFn).bind_left _).mono ?_
        simp only [ENNReal.coe_mul, ENNReal.coe_natCast, Nat.cast_mul, div_eq_mul_inv, mul_assoc,
          le_refl])).subExp
  have h2 : SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
      (fun κ => wrap κ (midKeys κ)) (leveledIdealEncEnsemble k p noise budget μ) :=
    subExp_of_closeTo_poly_mul
      (by fun_prop : PolynomiallyBounded fun κ => (2 * budget κ + 1) * samples (k κ) (p κ) κ) htv
      (fun κ => hIdealLen κ _) (fun κ => heqIdeal κ ▸ hIdealLen κ _)
      (Eventually.of_forall fun κ => by
        rw [heqIdeal]
        refine ((((closeTo_idealKeyGen_noise (noise.sample_closeTo κ)).iid
          (2 * budget κ + 1)).map List.ofFn).bind_left _).mono ?_
        simp only [ENNReal.coe_mul, ENNReal.coe_natCast, Nat.cast_mul, mul_assoc, le_refl])
  exact h1.trans h2

/-- Strict-PPT leveled `PrimeGSW` achieves sub-exponential IND-CPA from `SubExpPrimeDecisionLWE`
whenever `noise.tvErr` decays sub-exponentially. -/
theorem leveledEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE {k p budget : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : PrimeLWE.BoundedPrimeNoise p} {ε : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE p k noise ε)
    (hbudget : PolynomiallyBounded budget) (htv : SubExpTVErr noise.tvErr) :
    SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
      (leveledEncEnsemble k p noise budget false)
      (leveledEncEnsemble k p noise budget true) := by
  have ⟨_, _, hkPoly, hratio, _, _, _⟩ := hLWE
  have hpsize : PolynomiallyBounded fun κ => bitWidth (p κ) :=
    PrimeLWE.polynomiallyBounded_size_of_subExpRatio hkPoly noise.bound_poly hratio
  have hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ := by
    unfold samples rows; fun_prop
  have h0 := leveledEncEnsemble_close_ideal noise hkPoly hmPoly hbudget htv false
  have h1 := leveledEncEnsemble_close_ideal noise hkPoly hmPoly hbudget htv true
  exact (h0.trans
    (leveledIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE hLWE hbudget)).trans h1.symm

/-- Standard uniform adaptive two-stage `Encryption.INDCPA` for leveled `PrimeGSW` from
standard `PrimeLWE.PrimeDecisionLWE`. -/
theorem leveledScheme_indCPA {k p budget : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    {noise : PrimeLWE.BoundedPrimeNoise p}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hLWE : PrimeLWE.PrimeDecisionLWE k (fun κ => samples (k κ) (p κ) κ) p noise.law) :
    Encryption.INDCPA
      (Leveled.scheme (decryptionCircuits k p noise) budget).keyGen
      (Leveled.scheme (decryptionCircuits k p noise) budget).encrypt :=
  Leveled.indCPA_scheme (baseScheme_indCPA hk hp hLWE)
    (isPPTOn_baseScheme_keyGen noise hk hp) (isPPTOn_baseScheme_encrypt noise hk hp)
    (baseScheme_fixedWidth k p noise).secret_length hbudget (decryptionCircuits k p noise)

/-! ### Asymptotic non-vacuity of the bootstrappability margin and headline leveled FHE -/

private theorem poly_lt_two_pow_clog {κ A c d : ℕ} (hA : A < Nat.clog 2 (κ + 2))
    (hc : c ≤ A) (hd : d ≤ A) :
    c * (κ + 1) ^ d < 2 ^ ((A + 1) * Nat.clog 2 (κ + 2)) := by
  set t := Nat.clog 2 (κ + 2)
  have hpowt : κ + 1 < 2 ^ t :=
    lt_of_lt_of_le (by omega : κ + 1 < κ + 2) (Nat.le_pow_clog (b := 2) (by decide) _)
  have hcLt : c < 2 ^ t :=
    lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by decide)).le
  calc c * (κ + 1) ^ d
      < 2 ^ t * (2 ^ t) ^ d :=
        Nat.mul_lt_mul_of_lt_of_le' hcLt (Nat.pow_le_pow_left hpowt.le d) (by positivity)
    _ = 2 ^ ((d + 1) * t) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((A + 1) * t) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t (by omega))

private theorem sq_clog_le_of_le_pow {w : ℕ} (hw : 2 ^ 20 ≤ w + 2) :
    284 * Nat.clog 2 (w + 2) * Nat.clog 2 (w + 2) + 4 ≤ w + 1 := by
  set u := Nat.clog 2 (w + 2)
  have hu20 : 20 ≤ u := (Nat.clog_pow 2 20 (by decide)).symm.trans_le (Nat.clog_mono_right 2 hw)
  have hsq : ∀ n, 20 ≤ n → 284 * n * n + 4 ≤ 2 ^ (n - 1) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ m hm ih =>
      calc 284 * (m + 1) * (m + 1) + 4 ≤ 2 * (284 * m * m + 4) := by nlinarith
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hpow : 2 ^ (u - 1) < w + 2 := by
    by_contra h
    have : u ≤ u - 1 := Nat.clog_le_of_le_pow (Nat.le_of_not_lt h)
    omega
  exact (hsq u hu20).trans (Nat.lt_succ_iff.mp hpow)

/-- Any modulus parameter family with polynomially bounded `k` and `B` whose modulus grows at least
quasi-polynomially as `2 ^ (Nat.clog 2 (κ + 2) ^ 3) ≤ p κ` eventually satisfies the exact
`PrimeGSW` bootstrappability margin (with no upper growth assumption on `bitWidth (p κ)`, while
remaining strictly compatible with `SubExpPrimeDecisionLWE`'s ratio
`p κ ≤ B κ * 2 ^ ((k κ) ^ ε)` for any `0 < ε < 1`). -/
theorem eventually_bootstrappable_of_quasiPoly_le {k p B : ℕ → ℕ}
    (hk : PolynomiallyBounded k) (hB : PolynomiallyBounded B)
    (hpLower : ∀ᶠ κ in atTop, 2 ^ (Nat.clog 2 (κ + 2) ^ 3) ≤ p κ) :
    ∀ᶠ κ in atTop,
      8 * samples (k κ) (p κ) κ * B κ *
        (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) <
        p κ := by
  obtain ⟨c, d, hQ⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun κ => 8 * (k κ + 2 * κ + 2) * (B κ + 1) + 2)
  let A : ℕ := c + d + 2
  have hA2 : 2 ≤ A := Nat.le_add_left 2 _
  filter_upwards [hpLower,
    eventually_atTop.mpr ⟨2 ^ (1000 * A * A), fun κ hκ => hκ⟩] with κ hpl hκ
  set t := Nat.clog 2 (κ + 2)
  set w := bitWidth (p κ)
  set u := Nat.clog 2 (w + 2)
  set E := (A + 1) * t + u with hE
  have htA : 1000 * A * A ≤ t :=
    (Nat.clog_pow 2 _ (by decide)).symm.trans_le
      (Nat.clog_mono_right 2 (hκ.trans (Nat.le_add_right κ 2)))
  have htw : t ^ 3 < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpl (lt_pow_bitWidth _))
  have hQlt : (8 * (k κ + 2 * κ + 2) * (B κ + 1) + 2) * (w + 1) < 2 ^ E := by
    rw [hE, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le'
      (lt_of_le_of_lt (hQ κ) (poly_lt_two_pow_clog (by nlinarith) (by omega) (by omega)))
      ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)) (by positivity)
  have hb1 : 8 * samples (k κ) (p κ) κ * B κ < 2 ^ E := by
    have hsamp : samples (k κ) (p κ) κ ≤ (k κ + 2 * κ + 2) * (w + 1) :=
      show (k κ + 1) * w + 2 * κ ≤ _ from by nlinarith
    exact lt_of_le_of_lt
      (((Nat.mul_le_mul (Nat.mul_le_mul_left 8 hsamp) (Nat.le_add_right _ 1)).trans_eq
        (by ring)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2))) hQlt
  have hb2 : Nat.clog 2 ((k κ + 1) * (w + 1)) ≤ E :=
    Nat.clog_le_of_le_pow (lt_of_le_of_lt (Nat.mul_le_mul_right (w + 1) (by nlinarith)) hQlt).le
  have hb3 : rows (k κ) (p κ) + 1 < 2 ^ E :=
    lt_of_le_of_lt ((show (k κ + 1) * w + 1 ≤ (k κ + 2) * (w + 1) from by nlinarith).trans
      (Nat.mul_le_mul_right (w + 1) (by nlinarith))) hQlt
  have hdepth : 2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2) ≤ 70 * E := by
    nlinarith [(DecryptionCircuit.depth_circuit_le (k κ) (p κ) :
      _ ≤ 25 + 34 * Nat.clog 2 ((k κ + 1) * (w + 1)))]
  have hexp : E + E * (70 * E) ≤ w - 1 := by
    have hE1 : 1 ≤ E := by nlinarith
    have hcs : E * E ≤ 2 * ((A + 1) * (A + 1) * (t * t)) + 2 * (u * u) := by
      rcases le_total ((A + 1) * t) u with h | h <;> nlinarith
    have h1 : 284 * (A + 1) * (A + 1) * (t * t) ≤ t ^ 3 :=
      (Nat.mul_le_mul_right (t * t) (by nlinarith : 284 * (A + 1) * (A + 1) ≤ t)).trans_eq
        (by ring)
    have h2 : 284 * u * u + 4 ≤ w + 1 := sq_clog_le_of_le_pow
      ((by decide : 2 ^ 20 ≤ 128 ^ 3).trans
        ((Nat.pow_le_pow_left (by nlinarith : 128 ≤ t) 3).trans (by omega)))
    have : 2 * (E + E * (70 * E) + 1) < 2 * w := by nlinarith
    omega
  calc _ < 2 ^ E * (2 ^ E) ^ (70 * E) :=
        Nat.mul_lt_mul_of_lt_of_le' hb1
          ((Nat.pow_le_pow_left hb3.le _).trans (Nat.pow_le_pow_right (by positivity) hdepth))
          (by positivity)
    _ = 2 ^ (E + E * (70 * E)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ p κ := pow_bitWidth_sub_one_le (lt_of_lt_of_le (by positivity) hpl)

/-- Assembly step for leveled prime-modulus GSW FHE under `SubExpPrimeDecisionLWE`: for any
poly-time prime-modulus family `(k, p, noise)` satisfying `SubExpPrimeDecisionLWE` and the
bootstrappability margin, there is one budget-independent `NC^1` leveled decryption circuit family
(`DecryptionCircuit.leveledCircuit`, depth `O(log(k * log p))`, uniformly generated in polynomial
time), and every polynomially bounded depth family `depth` is covered by an actual strict-PPT
leveled scheme `Leveled.scheme (decryptionCircuits k p noise) budget` that is perfectly correct,
compact (fixed budget-independent widths), uniformly IND-CPA, and sub-exponentially IND-CPA
(with exact-law keys unconditionally, and with PPT keys whenever `SubExpTVErr noise.tvErr`). -/
theorem exists_leveled_of_subExpPrimeDecisionLWE {k p : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : PrimeLWE.BoundedPrimeNoise p} {ε : ℝ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat)
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE p k noise ε)
    (hmargin : ∀ κ,
      8 * samples (k κ) (p κ) κ * noise.bound κ *
        (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) <
        p κ) :
    ComputableInPolyTime
      (fun κ => (⟨_, DecryptionCircuit.leveledCircuit (k κ) (p κ)⟩ :
        Σ m, Circuit signature m 1))
      encUnary (encCircuit 1) ∧
    (∀ κ, (DecryptionCircuit.leveledCircuit (k κ) (p κ)).depth ≤
      28 + 34 * Nat.clog 2 ((k κ + 1) * (bitWidth (p κ) + 1))) ∧
    (∀ (budget : ℕ → ℕ) κ (first last payload : List Bool) (tag : Bool),
      first.length = secretWidth (k κ) (p κ) →
      last.length = secretWidth (k κ) (p κ) →
      payload.length = ciphertextWidth (k κ) (p κ) →
      (DecryptionCircuit.leveledCircuit (k κ) (p κ)).eval interpretation
          (BitString.ofList (DecryptionCircuit.leveledInputWidth (k κ) (p κ))
            (Leveled.encSecretKey (first, last) ++ (tag :: payload))) 0 =
        (Leveled.scheme (decryptionCircuits k p noise) budget).decrypt κ
          (Leveled.encSecretKey (first, last)) (tag :: payload)) ∧
    ∀ depth : ℕ → ℕ, PolynomiallyBounded depth →
      ∃ budget : ℕ → ℕ,
        ComputableInPolyTime budget encUnary encUnary ∧
        (∀ κ, depth κ ≤ budget κ) ∧
        (Leveled.scheme (decryptionCircuits k p noise) budget).Correct ∧
        (∀ κ c, c.2.depth ≤ depth κ →
          (Leveled.scheme (decryptionCircuits k p noise) budget).permitted κ c) ∧
        (Leveled.scheme (decryptionCircuits k p noise) budget).FixedWidth
          (fun κ => 3 * secretWidth (k κ) (p κ) + 1)
          (fun κ => ciphertextWidth (k κ) (p κ) + 1) ∧
        IsPPTOn encUnary (encProd encBits encBits)
          (Leveled.scheme (decryptionCircuits k p noise) budget).keyGen ∧
        IsPPTOn (encKeyedInput encBool) encBits
          (fun (κ, pk, μ) =>
            (Leveled.scheme (decryptionCircuits k p noise) budget).encrypt κ pk μ) ∧
        ComputableInPolyTime
          (fun ((κ, sk, ct) : ℕ × List Bool × List Bool) =>
            (Leveled.scheme (decryptionCircuits k p noise) budget).decrypt κ sk ct)
          (encKeyedInput encBits) encBool ∧
        IsPPTOn Leveled.encEvaluateInput encBits
          (fun (κ, pk, C, cts) =>
            (Leveled.scheme (decryptionCircuits k p noise) budget).evaluate κ pk C cts) ∧
        Encryption.INDCPA
          (Leveled.scheme (decryptionCircuits k p noise) budget).keyGen
          (Leveled.scheme (decryptionCircuits k p noise) budget).encrypt ∧
        SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
          (leveledIdealEncEnsemble k p noise budget false)
          (leveledIdealEncEnsemble k p noise budget true) ∧
        (SubExpTVErr noise.tvErr →
          SubExpCircuitIndistinguishable (leveledEncWidth k p budget)
            (leveledEncEnsemble k p noise budget false)
            (leveledEncEnsemble k p noise budget true)) := by
  have hD := computableInPolyTime_decryptionCircuits noise hk hp
  have hcorr := baseScheme_correct k p noise
    (fresh_margin_of_bootstrappable_margin k p noise.bound hmargin)
  have hfw := baseScheme_fixedWidth k p noise
  have hboot := bootstrappable_of_margin k p noise hmargin
  have hmPoly : PolynomiallyBounded fun κ => samples (k κ) (p κ) κ :=
    (computableInPolyTime_samples hk hp ComputableInPolyTime.id').polynomiallyBounded
  have hLWE' := hLWE.toPrimeDecisionLWE hmPoly
  have hind := baseScheme_indCPA hk hp hLWE'
  refine ⟨DecryptionCircuit.computableInPolyTime_leveledCircuit.comp (hk.prod hp),
    fun κ => DecryptionCircuit.depth_leveledCircuit_le_log (k κ) (p κ),
    fun budget κ first last payload tag hf hl hc =>
      leveledCircuit_eq_leveled_decrypt k p noise budget κ first last payload tag hf hl hc,
    fun depth hdepth => ?_⟩
  obtain ⟨budget, hbudget, hle, hLcorr, hLperm, hLfw, -, -, hLkg, hLenc, hLdec, hLeval, -⟩ :=
    Leveled.exists_scheme_of_polynomiallyBounded (decryptionCircuits k p noise)
      hcorr hfw hboot hind
      (isPPTOn_baseScheme_keyGen noise hk hp) (isPPTOn_baseScheme_encrypt noise hk hp)
      (isPPTOn_baseScheme_evaluate noise hk hp) hD hdepth
  have hbudgetPoly : PolynomiallyBounded budget := hbudget.polynomiallyBounded
  exact ⟨budget, hbudget, hle, hLcorr, hLperm, hLfw, hLkg, hLenc, hLdec, hLeval,
    leveledScheme_indCPA hk hp hbudget hLWE',
    leveledIdealEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE hLWE hbudgetPoly,
    fun htv => leveledEncEnsemble_subExpINDCPA_of_subExpPrimeDecisionLWE hLWE hbudgetPoly htv⟩

end Cslib.Crypto.Homomorphic.PrimeGSW
