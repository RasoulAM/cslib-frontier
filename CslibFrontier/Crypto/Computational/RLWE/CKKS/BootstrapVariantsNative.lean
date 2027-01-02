/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapVariantsNative.Core
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Native CKKS Sparse, META-BTS, and Arcsin-`EvalMod` Bootstrapping

Re-exports the residue bundles, native operators, exact semantic equivalences, `CKKS.decode`
bridges, and approximate-decryption error-bound bridges from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative/Core.lean`, and proves
12 unconditional `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for
sparse-secret encapsulation
bootstrapping (background: [BossuatMouchetTroncosoPastorizaHubaux2021]), iterative META-BTS
bootstrapping (background: [BaeCheonChoKimKim2022]), and composite degree-`3`/`5` arcsin-`EvalMod`
bootstrapping (background: [LeeLeeLeeKimNo2021]).

## Scope

All 12 `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in unary
(`encUnary`). Parameters `b`, `s`, `r`, `ℓ_out`, `q₀`, `K`, `M`, key-switching parameters,
key bundles (`ek : CKKSSparseEncapKeysResidues`, `keys : CKKSBootstrapKeysResidues`), diagonal
tables, Chebyshev leaf tables, META-BTS step descriptor lists
(`steps : List CKKSMetaStepResidues`, folded linearly via `List.foldl`), rounded arcsin Taylor
constants (`c1_6`, `c3_40`), signed secret key `s_key` (reduced modulo both `q₀` and `q_{ℓ_out}`),
masks, messages, errors, and ciphertexts all use binary encodings (`encNat`, `encIntBin`, `encList`,
`encCtResidues`, `encIntPolyList`, `encCKKSLeveledKeysResidues`, `encCKKSBootstrapKeysResidues`,
`encCKKSBootstrapDiagsResidues`, `encCKKSSparseEncapKeysResidues`, `encCKKSMetaStepResidues`).

`sparseEncapKeysResidues`, `metaStepResidues`, `bootstrapKeysResidues`, and `chebBSGSLeafCoeffs`
are `noncomputable` representation maps passed as precomputed binary inputs (and the arcsin Taylor
constants `c1_6 := round (P.Δ (ℓ_out + 2) * (1 / 6))` and
`c3_40 := round (P.Δ (ℓ_out + 3) * (3 / 40))` are passed as binary integers), so the PPT bounds are
polynomial in their encoded sizes rather than in binary `b`, `s`, `r`, or real coefficients. The
PPT theorems cover native residue evaluation and centered integer decryption only; complex-slot
`CKKS.decode` (`Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ`) is `noncomputable` and lies outside
the PPT theorems (bridged solely in the exactness and error-bound theorems).

All 32 headline theorems (20 from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative/Core.lean` plus the 12
`@[fun_prop]` PPT certificates below) are registered across six entries in
`CslibFrontierResults.Entries.CKKSBootstrapVariantsNative`:
`ckks-sparse-bootstrap-native-exactness` (5), `ckks-sparse-bootstrap-native-ppt` (3),
`ckks-meta-bootstrap-native-exactness` (5), `ckks-meta-bootstrap-native-ppt` (3),
`ckks-arcsin-bootstrap-native-exactness` (10), and `ckks-arcsin-bootstrap-native-ppt` (6).
Concrete active, boundary, and guard-separation witnesses live in
`CslibFrontierTests.Crypto.CKKSBootstrapping`. Noise bounds, key generation, minimax synthesis,
RNS execution, and computational security reductions are out of scope.

## Main results

* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_sparseEncapsulateResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSparseBootstrapResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSparseBootstrapDecryptResidues`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMetaBootstrapStepResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMetaBootstrapResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMetaBootstrapDecryptResidues`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksArcsinPoly3Residues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksArcsinPoly5Residues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksArcsinBootstrap3Residues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksArcsinBootstrap5Residues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksArcsinBootstrap3DecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksArcsinBootstrap5DecryptResidues`.

## References

Background references only.

* [Y. Bae, J. H. Cheon, W. Cho, J. Kim, and T. Kim, *META-BTS: Bootstrapping Precision Beyond the
  Limit*][BaeCheonChoKimKim2022], ACM CCS 2022, pp. 223–234, ACM, 2022.
* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping
  for Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], EUROCRYPT 2021, LNCS 12696, pp. 587–617,
  Springer, 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021, pp. 618–647, Springer International Publishing,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Turing.MultiTapeTM

/-! ### 1. `@[fun_prop]` Polynomial-Time Certificates -/

/-- `sparseEncapsulateResidues` is computable in uniform polynomial time with unary `d` and binary
`q₀`, `Q`, `ek`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_sparseEncapsulateResidues {α : Type} {enc : α ↪ List Bool}
    {d q₀ Q : α → ℕ} {ek : α → CKKSSparseEncapKeysResidues} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq₀ : ComputableInPolyTime q₀ enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hek : ComputableInPolyTime ek enc encCKKSSparseEncapKeysResidues)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) : ComputableInPolyTime
      (fun x => sparseEncapsulateResidues (d x) (q₀ x) (Q x) (ek x) (ct_in x))
      enc encCtResidues := by
  have hsp := computableInPolyTime_keySwitchResidues hd hq₀
    (by polytime : ComputableInPolyTime (fun x => (ek x).bD2s) enc encNat)
    (by polytime : ComputableInPolyTime (fun x => (ek x).ℓD2s) enc encNat)
    (by polytime : ComputableInPolyTime (fun x => (ek x).d2s) enc encKeySwitchKeyResidues) hct
  have hmr := computableInPolyTime_modRaiseResidues hd hq₀ hQ hsp
  exact computableInPolyTime_keySwitchResidues hd hQ
    (by polytime : ComputableInPolyTime (fun x => (ek x).bS2d) enc encNat)
    (by polytime : ComputableInPolyTime (fun x => (ek x).ℓS2d) enc encNat)
    (by polytime : ComputableInPolyTime (fun x => (ek x).s2d) enc encKeySwitchKeyResidues) hmr

/-- `ckksSparseBootstrapResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `r`, `ℓ_out`, `q₀`, `ek`, `keys`, `diags`, `leaves`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_ckksSparseBootstrapResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {ek : α → CKKSSparseEncapKeysResidues}
    {keys : α → CKKSBootstrapKeysResidues} {diags : α → CKKSBootstrapDiagsResidues}
    {leaves : α → List (List ℤ)} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hek : ComputableInPolyTime ek enc encCKKSSparseEncapKeysResidues)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) : ComputableInPolyTime
      (fun x => ckksSparseBootstrapResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (ek x) (keys x) (diags x) (leaves x) (ct_in x)) enc encCtResidues := by
  have hqTop := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ_out x + r x + b x + s x + 1) enc encNat)
  exact computableInPolyTime_ckksBootstrapFromRaisedResidues hd hb hs hr hℓ hkeys hdiags hleaves
    (computableInPolyTime_sparseEncapsulateResidues hd hq₀ hqTop hek hct)

/-- `ckksSparseBootstrapDecryptResidues` is computable in uniform polynomial time (centered integer
decryption only) with unary `d` and all remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksSparseBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {ek : α → CKKSSparseEncapKeysResidues}
    {keys : α → CKKSBootstrapKeysResidues} {diags : α → CKKSBootstrapDiagsResidues}
    {leaves : α → List (List ℤ)} {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hek : ComputableInPolyTime ek enc encCKKSSparseEncapKeysResidues)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) : ComputableInPolyTime
      (fun x => ckksSparseBootstrapDecryptResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (ek x) (keys x) (diags x) (leaves x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDecQ0 hd hℓ hq₀ hkeys hskey ha hm he fun _ hct =>
    computableInPolyTime_ckksSparseBootstrapResidues hd hb hs hr hℓ hq₀ hek hkeys hdiags hleaves
      hct

/-- `ckksMetaBootstrapStepResidues` is computable in uniform polynomial time with unary `d` and all
remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksMetaBootstrapStepResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ K M : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diagsStep : α → CKKSBootstrapDiagsResidues} {leavesStep : α → List (List ℤ)}
    {ct_in ct_cur : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hK : ComputableInPolyTime K enc encNat) (hM : ComputableInPolyTime M enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diagsStep enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leavesStep enc encIntPolyList)
    (hctIn : ComputableInPolyTime ct_in enc encCtResidues)
    (hctCur : ComputableInPolyTime ct_cur enc encCtResidues) : ComputableInPolyTime
      (fun x => ckksMetaBootstrapStepResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (K x) (M x) (keys x) (diagsStep x) (leavesStep x) (ct_in x) (ct_cur x))
      enc encCtResidues := by
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat)) hℓ
  have hKz : ComputableInPolyTime (fun x => (K x : ℤ)) enc encIntBin := by realize_ppt
  have hMz : ComputableInPolyTime (fun x => (M x : ℤ)) enc encIntBin := by realize_ppt
  have hres := computableInPolyTime_ctSubResidues hq₀
    (computableInPolyTime_modRaiseResidues hd hqOut hq₀ hctCur)
    (computableInPolyTime_ctScalarMulResidues hq₀ hKz hctIn)
  have hamp := computableInPolyTime_ctScalarMulResidues hq₀ hMz hres
  have hcorr := computableInPolyTime_ckksBootstrapResidues hd hb hs hr hℓ hq₀ hkeys hdiags hleaves
    hamp
  exact computableInPolyTime_ctSubResidues hqOut hctCur hcorr

/-- `ckksMetaBootstrapResidues` is computable in uniform polynomial time with unary `d` and all
remaining inputs (including the step descriptor list `steps : List CKKSMetaStepResidues`) binary,
folding linearly via `ComputableInPolyTime.foldlWith_inv`. -/
@[fun_prop]
theorem computableInPolyTime_ckksMetaBootstrapResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ K : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags0 : α → CKKSBootstrapDiagsResidues} {leaves0 : α → List (List ℤ)}
    {steps : α → List CKKSMetaStepResidues} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hK : ComputableInPolyTime K enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags0 : ComputableInPolyTime diags0 enc encCKKSBootstrapDiagsResidues)
    (hleaves0 : ComputableInPolyTime leaves0 enc encIntPolyList)
    (hsteps : ComputableInPolyTime steps enc (encList encCKKSMetaStepResidues))
    (hctIn : ComputableInPolyTime ct_in enc encCtResidues) : ComputableInPolyTime
      (fun x => ckksMetaBootstrapResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (K x) (keys x) (diags0 x) (leaves0 x) (steps x) (ct_in x)) enc encCtResidues := by
  let ct0 (x : α) := ckksBootstrapResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
    (keys x) (diags0 x) (leaves0 x) (ct_in x)
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat)) hℓ
  have hct0 := computableInPolyTime_ckksBootstrapResidues hd hb hs hr hℓ hq₀ hkeys hdiags0
    hleaves0 hctIn
  let encS := encProd (encProd enc encCtResidues) encCKKSMetaStepResidues
  have hfst := (ComputableInPolyTime.fst enc encCtResidues).comp
    (ComputableInPolyTime.fst (encProd enc encCtResidues) encCKKSMetaStepResidues)
  have hstep := computableInPolyTime_ckksMetaBootstrapStepResidues
    (hd.comp hfst) (hb.comp hfst) (hs.comp hfst) (hr.comp hfst) (hℓ.comp hfst)
    (hq₀.comp hfst) (hK.comp hfst) (by polytime : ComputableInPolyTime (fun p => p.2.amp) encS
      encNat) (hkeys.comp hfst) (by polytime : ComputableInPolyTime (fun p => p.2.diags) encS
      encCKKSBootstrapDiagsResidues) (by polytime : ComputableInPolyTime (fun p => p.2.leaves)
      encS encIntPolyList) (hctIn.comp hfst) ((ComputableInPolyTime.snd enc encCtResidues).comp
      (ComputableInPolyTime.fst (encProd enc encCtResidues) encCKKSMetaStepResidues))
  have _ := hqOut.polyBounded_length
  have _ := hct0.polyBounded_length
  exact ComputableInPolyTime.foldlWith_inv (encP := enc) (par := id) (list := steps) (init := ct0)
    (step := fun x acc st => ckksMetaBootstrapStepResidues (d x) (b x) (s x) (r x) (ℓ_out x)
      (q₀ x) (K x) st.amp (keys x) st.diags st.leaves (ct_in x) acc)
    ComputableInPolyTime.id' hsteps hct0 hstep
    (fun x acc => ctBounded (d x + (encCtResidues (ct0 x)).length)
      ((encNat 0).length + (encNat ((keys x).leveled.qs.getD (ℓ_out x) 0)).length +
        (encCtResidues (ct0 x)).length) acc)
    (fun x => ctBounded_input_le (d := d x) (ct0 x) (by omega))
    (fun x acc st _ hinv =>
      ctSubResidues_ctBounded_of_lhs _ _ _ _ _ hinv (by
        dsimp only [id_eq]
        omega))
    (by growth_poly) (fun _ _ hinv => ctBounded_enc_le hinv)

/-- `ckksMetaBootstrapDecryptResidues` is computable in uniform polynomial time (centered integer
decryption only) with unary `d` and all remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksMetaBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ K : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags0 : α → CKKSBootstrapDiagsResidues} {leaves0 : α → List (List ℤ)}
    {steps : α → List CKKSMetaStepResidues} {s_key : α → List ℤ} {a : α → List ℕ}
    {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hK : ComputableInPolyTime K enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags0 : ComputableInPolyTime diags0 enc encCKKSBootstrapDiagsResidues)
    (hleaves0 : ComputableInPolyTime leaves0 enc encIntPolyList)
    (hsteps : ComputableInPolyTime steps enc (encList encCKKSMetaStepResidues))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) : ComputableInPolyTime
      (fun x => ckksMetaBootstrapDecryptResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (K x) (keys x) (diags0 x) (leaves0 x) (steps x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDecQ0 hd hℓ hq₀ hkeys hskey ha hm he fun _ hct =>
    computableInPolyTime_ckksMetaBootstrapResidues hd hb hs hr hℓ hq₀ hK hkeys hdiags0 hleaves0
      hsteps hct

private theorem arcsinPoly_lookups_ppt {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues) :
    (∀ k : ℕ, ComputableInPolyTime (fun x => (keys x).qs.getD (ℓ x + k) 0) enc encNat) ∧
    (∀ k : ℕ, ComputableInPolyTime (fun x => (keys x).deltas.getD (ℓ x + k) 0) enc encIntBin) ∧
    (∀ k : ℕ, ComputableInPolyTime (fun x => (keys x).ksLens.getD (ℓ x + k) 0) enc encNat) ∧
    (∀ k : ℕ, ComputableInPolyTime (fun x => (keys x).rlks.getD (ℓ x + k) []) enc
      encKeySwitchKeyResidues) ∧ ComputableInPolyTime (fun x => (keys x).b) enc encNat := by
  have hlk (k : ℕ) :=
    let hℓk : ComputableInPolyTime (fun x => ℓ x + k) enc encNat := by realize_ppt
    computableInPolyTime_keysLookup hkeys hℓk hℓ
  exact ⟨fun k => (hlk k).1, fun k =>
    let ⟨_, _, hd_, _, _, _, _⟩ := hlk k
    hd_, fun k =>
    let ⟨_, _, _, _, _, hk, _⟩ := hlk k
    hk, fun k =>
    let ⟨_, _, _, _, _, _, hr⟩ := hlk k
    hr,
    let ⟨_, _, _, _, hb, _, _⟩ := hlk 0
    hb⟩

private theorem arcsinPoly_sqLin_ppt {α : Type} {enc : α ↪ List Bool}
    {d qh ql b ksL : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {c : α → ℤ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hqh : ComputableInPolyTime qh enc encNat)
    (hql : ComputableInPolyTime ql enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hk : ComputableInPolyTime ksL enc encNat)
    (hr : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hc : ComputableInPolyTime c enc encIntBin) (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksMulRescaleResidues (d x) (qh x) (ql x) (b x) (ksL x)
      (rlk x) (ct x) (ct x)) enc encCtResidues ∧
    ComputableInPolyTime (fun x => ckksLinCombRescaleResidues (d x) (qh x) (ql x) [c x] [ct x])
      enc encCtResidues :=
  ⟨computableInPolyTime_ckksMulRescaleResidues hd hqh hql hb hk hr hct hct,
    computableInPolyTime_ckksLinCombSingleton hd hqh hql hc hct⟩

/-- `ckksArcsinPoly3Residues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `c1_6`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksArcsinPoly3Residues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {c1_6 : α → ℤ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hc1 : ComputableInPolyTime c1_6 enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksArcsinPoly3Residues (d x) (ℓ x) (keys x) (c1_6 x) (ct x))
      enc encCtResidues := by
  obtain ⟨hq, hd_, hk_, hr_, hb⟩ := arcsinPoly_lookups_ppt hℓ hkeys
  obtain ⟨hct2, hctu6⟩ := arcsinPoly_sqLin_ppt hd (hq 2) (hq 1) hb (hk_ 2) (hr_ 2) hc1 hct
  have hct3 := computableInPolyTime_ckksMulRescaleResidues hd (hq 1) (hq 0) hb (hk_ 1) (hr_ 1)
    hctu6 hct2
  have hctu := computableInPolyTime_ckksDropLevelResidues hd (hq 1) (hq 0) (hd_ 1)
    (computableInPolyTime_ckksDropLevelResidues hd (hq 2) (hq 1) (hd_ 2) hct)
  exact computableInPolyTime_ctAddResidues (hq 0) hctu hct3

/-- `ckksArcsinPoly5Residues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `c1_6`, `c3_40`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksArcsinPoly5Residues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {c1_6 c3_40 : α → ℤ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hc1 : ComputableInPolyTime c1_6 enc encIntBin) (hc3 : ComputableInPolyTime c3_40 enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) : ComputableInPolyTime
      (fun x => ckksArcsinPoly5Residues (d x) (ℓ x) (keys x) (c1_6 x) (c3_40 x) (ct x))
      enc encCtResidues := by
  obtain ⟨hq, hd_, hk_, hr_, hb⟩ := arcsinPoly_lookups_ppt hℓ hkeys
  obtain ⟨hct2, hctu340⟩ := arcsinPoly_sqLin_ppt hd (hq 3) (hq 2) hb (hk_ 3) (hr_ 3) hc3 hct
  have hctu1 := computableInPolyTime_ckksDropLevelResidues hd (hq 3) (hq 2) (hd_ 3) hct
  have hct3_340 := computableInPolyTime_ckksMulRescaleResidues hd (hq 2) (hq 1) hb (hk_ 2) (hr_ 2)
    hctu340 hct2
  have hctu6 := computableInPolyTime_ckksLinCombSingleton hd (hq 2) (hq 1) hc1 hctu1
  have hct2_1 := computableInPolyTime_ckksDropLevelResidues hd (hq 2) (hq 1) (hd_ 2) hct2
  have hctu2 := computableInPolyTime_ckksDropLevelResidues hd (hq 2) (hq 1) (hd_ 2) hctu1
  have hrest := computableInPolyTime_ckksMulRescaleResidues hd (hq 1) (hq 0) hb (hk_ 1) (hr_ 1)
    hct2_1 (computableInPolyTime_ctAddResidues (hq 1) hctu6 hct3_340)
  exact computableInPolyTime_ctAddResidues (hq 0)
    (computableInPolyTime_ckksDropLevelResidues hd (hq 1) (hq 0) (hd_ 1) hctu2) hrest

private theorem arcsinBoot_ppt {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {k : ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {ct_in : α → List ℕ × List ℕ} {f : α → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hct : ComputableInPolyTime ct_in enc encCtResidues)
    (hf : ComputableInPolyTime (fun x => (keys x).leveled) enc encCKKSLeveledKeysResidues →
      ∀ ct, ComputableInPolyTime ct enc encCtResidues →
        ComputableInPolyTime (fun x => f x (ct x)) enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksBootstrapFromRaisedWithResidues (d x) (b x) (s x) (r x)
      (ℓ_out x) k (keys x) (diags x) (leaves x) (f x) (modRaiseResidues (d x) (q₀ x)
        ((keys x).leveled.qs.getD (ℓ_out x + k + r x + b x + s x + 1) 0) (ct_in x)))
      enc encCtResidues :=
  computableInPolyTime_ckksBootstrapFromRaisedWithResidues (k := k) hd hb hs hr hℓ hkeys hdiags
    hleaves (computableInPolyTime_modRaiseResidues hd hq₀
      (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
        (by polytime : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat))
        (by realize_ppt)) hct) (hf (by polytime))

/-- `ckksArcsinBootstrap3Residues` is computable in uniform polynomial time with unary `d` and all
remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksArcsinBootstrap3Residues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {c1_6 : α → ℤ} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hc1 : ComputableInPolyTime c1_6 enc encIntBin)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) : ComputableInPolyTime
      (fun x => ckksArcsinBootstrap3Residues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (keys x) (diags x) (leaves x) (c1_6 x) (ct_in x)) enc encCtResidues :=
  arcsinBoot_ppt (k := 2) hd hb hs hr hℓ hq₀ hkeys hdiags hleaves hct
    fun hl _ h => computableInPolyTime_ckksArcsinPoly3Residues hd hℓ hl hc1 h

/-- `ckksArcsinBootstrap5Residues` is computable in uniform polynomial time with unary `d` and all
remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksArcsinBootstrap5Residues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {c1_6 c3_40 : α → ℤ} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hc1 : ComputableInPolyTime c1_6 enc encIntBin) (hc3 : ComputableInPolyTime c3_40 enc encIntBin)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) : ComputableInPolyTime
      (fun x => ckksArcsinBootstrap5Residues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (keys x) (diags x) (leaves x) (c1_6 x) (c3_40 x) (ct_in x)) enc encCtResidues :=
  arcsinBoot_ppt (k := 3) hd hb hs hr hℓ hq₀ hkeys hdiags hleaves hct
    fun hl _ h => computableInPolyTime_ckksArcsinPoly5Residues hd hℓ hl hc1 hc3 h

/-- `ckksArcsinBootstrap3DecryptResidues` is computable in uniform polynomial time (centered integer
decryption only) with unary `d` and all remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksArcsinBootstrap3DecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {c1_6 : α → ℤ} {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hc1 : ComputableInPolyTime c1_6 enc encIntBin)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) : ComputableInPolyTime
      (fun x => ckksArcsinBootstrap3DecryptResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (keys x) (diags x) (leaves x) (c1_6 x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDecQ0 hd hℓ hq₀ hkeys hskey ha hm he fun _ hct =>
    computableInPolyTime_ckksArcsinBootstrap3Residues hd hb hs hr hℓ hq₀ hkeys hdiags hleaves
      hc1 hct

/-- `ckksArcsinBootstrap5DecryptResidues` is computable in uniform polynomial time (centered integer
decryption only) with unary `d` and all remaining inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksArcsinBootstrap5DecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {c1_6 c3_40 : α → ℤ} {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ_out enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hc1 : ComputableInPolyTime c1_6 enc encIntBin) (hc3 : ComputableInPolyTime c3_40 enc encIntBin)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) : ComputableInPolyTime
      (fun x => ckksArcsinBootstrap5DecryptResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x)
        (keys x) (diags x) (leaves x) (c1_6 x) (c3_40 x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDecQ0 hd hℓ hq₀ hkeys hskey ha hm he fun _ hct =>
    computableInPolyTime_ckksArcsinBootstrap5Residues hd hb hs hr hℓ hq₀ hkeys hdiags hleaves
      hc1 hc3 hct

end Cslib.Crypto.RLWE.CKKS
