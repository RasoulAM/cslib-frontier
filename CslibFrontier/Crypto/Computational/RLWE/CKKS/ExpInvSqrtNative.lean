/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpInvSqrtNative.Core

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Exp, Inv, Div, Sqrt, and InvSqrt

Re-exports the definitions, `q ≤ 1` collapse lemmas, exact semantic equivalences, `CKKS.decode`
bridges, and error bounds from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative/Core.lean`, and proves uniform
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates plus concrete active,
boundary, and input-separation witnesses (background:
[CheonHanKimKimSong2018, CheonKimKimSong2017]).

## Scope

All 11 registered `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in
unary (`encUnary`). Iteration count `r`, level `ℓ`, leveled keys `keys`, `invTwoPow`,
`wilkesConsts`, signed secret key `s_key`, masks, messages, errors, and ciphertexts use binary
encodings (`encNat`, `encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`,
`encWilkesStepConsts`). `ckksRepeatSquareResidues` and `ckksInvResidues` clamp `r` against
`keys.qs.length` (folding over linear `drop`/`take`/`zip`/`reverse` key slices), while
`ckksSqrtResidues` and `ckksInvSqrtResidues` derive
`r = wilkesConsts.length`. `leveledKeysResidues`, `invTwoPow`, and `ckksWilkesConsts` are
`noncomputable` / precomputed binary inputs, so the PPT bounds are polynomial in their encoded
sizes rather than in binary `r` or real coefficients. Complex-slot `CKKS.decode` is `noncomputable`
and lies outside the PPT theorems (which cover residue evaluation and centered integer decryption
only).

All 32 headline theorems (21 in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative/Core.lean` and 11 PPT theorems here)
are registered in `CslibFrontierResults.Entries.CKKSExpInvSqrtNative`. Noise and real/complex
approximation bounds are chained from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SqrtApprox.lean`. Range reduction and IND-CPA
security reductions are out of scope.

## Main results

* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRepeatSquareResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksExpResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDivResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSqrtResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvSqrtResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates for native evaluators (only `d` is unary).
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksExpDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDivDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSqrtDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvSqrtDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates for encrypt–evaluate–centered integer decrypt
  pipelines (only `d` is unary).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Local Encoding-Bound and Key-Slice Helpers -/

private theorem mem_encNat_le_of_keys_qs {maxBits : ℕ} {keys : CKKSLeveledKeysResidues} {q : ℕ}
    (hm : q ∈ keys.qs) (hk : (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (encNat q).length ≤ maxBits := by
  have h1 := length_two_encElem_le_encList encNat hm
  have h2 := (keys_enc_le keys).1
  omega

private theorem ctBounded_input_mono {d maxLen maxBits : ℕ} (ct : List ℕ × List ℕ)
    (hm : d + (encCtResidues ct).length ≤ maxLen)
    (hb : (encNat 0).length + (encCtResidues ct).length ≤ maxBits) :
    ctBounded maxLen maxBits ct :=
  let ⟨hl1, hl2, hb1, hb2⟩ := ctBounded_input_le (d := d) ct hb
  ⟨hl1.trans hm, hl2.trans hm, hb1, hb2⟩

private theorem sub_ctBounded_of_lhs (q maxLen maxBits : ℕ) (a b : List ℕ × List ℕ)
    (ha : ctBounded maxLen maxBits a) (hqB : (encNat q).length ≤ maxBits) :
    ctBounded maxLen maxBits (ctSubResidues q a b) :=
  have h1 xs ys (hb : ∀ r ∈ xs, (encNat r).length ≤ maxBits) :
      ∀ r ∈ subResidues q xs ys, (encNat r).length ≤ maxBits := fun _ hr => by
    obtain ⟨⟨x, y⟩, hz, rfl⟩ := List.mem_map.mp hr
    cases q with
    | zero => exact (length_encNat_mono (by omega)).trans (hb x (List.of_mem_zip hz).1)
    | succ _ => exact (length_encNat_mono ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
        (Int.emod_lt_of_pos _ (by omega))).le).trans hqB
  let ⟨ha1, ha2, hb1, hb2⟩ := ha
  have hl {xs ys : List ℕ} (h : xs.length ≤ maxLen) : (subResidues q xs ys).length ≤ maxLen := by
    simp [subResidues, h]
  ⟨hl ha1, hl ha2, h1 a.1 b.1 hb1, h1 a.2 b.2 hb2⟩

private theorem ppt_min_bin_unary {α : Type} {enc : α ↪ List Bool} {a cap : α → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun x => min (a x) (cap x)) enc encUnary :=
  (show (fun x => min (a x) (cap x)) = fun x => min (cap x) (a x) from
    funext fun _ => Nat.min_comm _ _) ▸ ComputableInPolyTime.binary_min_unary' hcap ha

private theorem ppt_levelSlice {α β : Type} {enc : α ↪ List Bool} (encB : β ↪ List Bool)
    {xs : α → List β} {start len : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encB))
    (hstart : ComputableInPolyTime start enc encNat)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x => ((xs x).drop (start x)).take (len x)) enc (encList encB) := by
  have hst := ppt_min_bin_unary hstart ((ComputableInPolyTime.length_list encB).comp hxs)
  have h := ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.listDropWithInput hxs hst) hlen
  have heq : (fun x => ((xs x).drop (min (start x) (xs x).length)).take (len x)) =
      fun x => ((xs x).drop (start x)).take (len x) :=
    funext fun x => by
      by_cases hk : start x ≤ (xs x).length
      · rw [min_eq_left hk]
      · rw [min_eq_right (Nat.le_of_not_ge hk), List.drop_eq_nil_of_le (Nat.le_of_not_ge hk),
          List.drop_eq_nil_of_le le_rfl]
  exact heq ▸ h

private theorem ppt_levelSlicePair {α β γ : Type} {enc : α ↪ List Bool}
    (e₁ : β ↪ List Bool) (e₂ : γ ↪ List Bool) {xs : α → List β} {ys : α → List γ}
    {s₁ s₂ len : α → ℕ} (hxs : ComputableInPolyTime xs enc (encList e₁))
    (hys : ComputableInPolyTime ys enc (encList e₂))
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (hs₂ : ComputableInPolyTime s₂ enc encNat)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x => (((xs x).drop (s₁ x)).take (len x)).zip
      (((ys x).drop (s₂ x)).take (len x))) enc (encList (encProd e₁ e₂)) :=
  (ComputableInPolyTime.zip e₁ e₂).comp
    ((ppt_levelSlice e₁ hxs hs₁ hlen).prod (ppt_levelSlice e₂ hys hs₂ hlen))

private theorem ppt_keyFields {α : Type} {enc : α ↪ List Bool}
    {keys : α → CKKSLeveledKeysResidues}
    (hk : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues) :
    ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) ∧
    ComputableInPolyTime (fun x => (keys x).deltas) enc (encList encIntBin) ∧
    ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat) ∧
    ComputableInPolyTime (fun x => (keys x).rlks) enc (encList encKeySwitchKeyResidues) :=
  ⟨by polytime, by polytime, by polytime, by polytime⟩

private theorem ppt_linComb_singleton {α : Type} {enc : α ↪ List Bool}
    {d qh ql : α → ℕ} {c : α → ℤ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hqh : ComputableInPolyTime qh enc encNat)
    (hql : ComputableInPolyTime ql enc encNat) (hc : ComputableInPolyTime c enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksLinCombRescaleResidues (d x) (qh x) (ql x) [c x] [ct x])
      enc encCtResidues :=
  computableInPolyTime_ckksLinCombRescaleResidues hd hqh hql
    (hc.cons' (.const [])) (hct.cons' (.const []))

private theorem ppt_pair_ct_enc_le {c₁ c₂ : List ℕ × List ℕ} {maxLen maxBits : ℕ}
    (h₁ : ctBounded maxLen maxBits c₁) (h₂ : ctBounded maxLen maxBits c₂) :
    (encProd encCtResidues encCtResidues (c₁, c₂)).length ≤
      3 * (3 * (maxLen * (2 * maxBits + 1)) + 1) + 1 := by
  have hb1 := ctBounded_enc_le h₁
  have hb2 := ctBounded_enc_le h₂
  rw [encProd_apply, List.length_append, length_delimit]
  dsimp only
  omega

/-! ### 2. `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksRepeatSquareResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksRepeatSquareResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksRepeatSquareResidues (d x) (r x) (ℓ x) (keys x) (ct x))
      enc encCtResidues := by
  let maxLen x := d x + (encCtResidues (ct x)).length
  let maxBits x := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct x)).length
  have ⟨hqs, _, hks, hrk⟩ := ppt_keyFields hkeys
  have hst := ppt_min_bin_unary hr ((ComputableInPolyTime.length_list encNat).comp hqs)
  have hℓ1 : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat := by realize_ppt
  have hsched := (ComputableInPolyTime.listReverse _).comp
    ((ComputableInPolyTime.zip (encProd encNat encNat)
      (encProd encNat encKeySwitchKeyResidues)).comp
      ((ppt_levelSlicePair encNat encNat hqs hqs hℓ1 hℓ hst).prod
       (ppt_levelSlicePair encNat encKeySwitchKeyResidues hks hrk hℓ1 hℓ1 hst)))
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (maxLen x * (2 * maxBits x + 1)) + 1) := by
    have := (⟨hd.polyBounded_length, hkeys.polyBounded_length, hct.polyBounded_length⟩ :
      _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encA := encProd (encProd encNat encNat) (encProd encNat encKeySwitchKeyResidues))
    (step := fun (par : ℕ × ℕ) acc (e : (ℕ × ℕ) × (ℕ × List (List ℕ × List ℕ))) =>
      ckksMulRescaleResidues par.1 e.1.1 e.1.2 par.2 e.2.1 e.2.2 acc acc)
    (hd.prod (by polytime : ComputableInPolyTime (fun x => (keys x).b) enc encNat))
    hsched hct
    (computableInPolyTime_ckksMulRescaleResidues (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
    (fun x acc => ctBounded (maxLen x) (maxBits x) acc)
    (fun x => ctBounded_input_mono (ct x) le_rfl (Nat.add_le_add_right (Nat.le_add_right _ _) _))
    (fun x _ e hm _ =>
      have hqmem : e.1.2 ∈ (keys x).qs :=
        List.mem_of_mem_drop (List.mem_of_mem_take
          (List.of_mem_zip (List.of_mem_zip (List.mem_reverse.mp hm)).1).2)
      ckksMulRescaleResidues_ctBounded _ _ _ _ _ (maxLen x) (maxBits x) _ _ _
        (Nat.le_add_right _ _)
        (mem_encNat_le_of_keys_qs hqmem (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    hsize (fun _ _ h => ctBounded_enc_le h)
  have ⟨_, hqℓ, _⟩ := computableInPolyTime_keysLookup hkeys hℓ1 hℓ
  have hz := (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)).prod
    (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0))
  have hcond : ComputableInPolyTime
      (fun x => decide (r x ≠ 0 ∧ (keys x).qs.getD (ℓ x) 0 ≤ 1)) enc encBool := by realize_ppt
  simpa only [ckksRepeatSquareResidues, decide_eq_true_eq, Function.comp_apply] using
    ComputableInPolyTime.ite' hcond hz hfold

/-- `ckksExpResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `ℓ`,
`keys`, `invTwoPow`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksExpResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {invTwoPow : α → ℤ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hinv : ComputableInPolyTime invTwoPow enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksExpResidues (d x) (r x) (ℓ x) (keys x) (invTwoPow x) (ct x))
      enc encCtResidues := by
  have ⟨hqh, hqm, _, hdm, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + r x + 1) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + r x) enc encNat)
  have hsc := ppt_linComb_singleton hd hqh hqm hinv hct
  have hbase := computableInPolyTime_ctAddResidues hqm hsc
    (computableInPolyTime_ckksScalarResidues hd hqm hdm)
  exact computableInPolyTime_ckksRepeatSquareResidues hd hr hℓ hkeys hbase

private abbrev invStep (par : ℕ × ℕ) (st : (List ℕ × List ℕ) × (List ℕ × List ℕ))
    (e : (ℕ × ℕ) × (ℤ × (ℕ × List (List ℕ × List ℕ)))) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let ((qh, ql), (dh, (kl, rk))) := e
  let (acc, y) := st
  let one := ckksScalarResidues par.1 qh dh
  (ckksMulRescaleResidues par.1 qh ql par.2 kl rk acc (ctAddResidues qh one y),
   ckksMulRescaleResidues par.1 qh ql par.2 kl rk y y)

private theorem ppt_invStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
        ((ℕ × ℕ) × (ℤ × (ℕ × List (List ℕ × List ℕ)))) => invStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encNat) (encProd encCtResidues encCtResidues))
        (encProd (encProd encNat encNat)
          (encProd encIntBin (encProd encNat encKeySwitchKeyResidues))))
      (encProd encCtResidues encCtResidues) :=
  (computableInPolyTime_ckksMulRescaleResidues (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime) (computableInPolyTime_ctAddResidues
      (by polytime) (computableInPolyTime_ckksScalarResidues (by polytime) (by polytime)
        (by polytime)) (by polytime))).prod (computableInPolyTime_ckksMulRescaleResidues
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime))

/-- `ckksInvResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `ℓ`,
`keys`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksInvResidues (d x) (r x) (ℓ x) (keys x) (ct_x x)) enc encCtResidues := by
  let maxBits x := (encNat 0).length + (encIntBin 0).length +
    (encCKKSLeveledKeysResidues (keys x)).length
  have ⟨hqs, hds, hks, hrk⟩ := ppt_keyFields hkeys
  have hst := ppt_min_bin_unary (ComputableInPolyTime.binary_sub' hr (.const 1))
    ((ComputableInPolyTime.length_list encNat).comp hqs)
  have hℓ1 : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat := by realize_ppt
  have hℓ2 : ComputableInPolyTime (fun x => ℓ x + 2) enc encNat := by realize_ppt
  have hsched := (ComputableInPolyTime.listReverse _).comp ((ComputableInPolyTime.zip _ _).comp
    ((ppt_levelSlicePair encNat encNat hqs hqs hℓ2 hℓ1 hst).prod
     ((ComputableInPolyTime.zip _ _).comp ((ppt_levelSlice encIntBin hds hℓ2 hst).prod
       (ppt_levelSlicePair encNat encKeySwitchKeyResidues hks hrk hℓ2 hℓ2 hst)))))
  have ⟨hqt, _, hdt, _⟩ := computableInPolyTime_keysLookup hkeys (by realize_ppt :
    ComputableInPolyTime (fun x => ℓ x + min (r x - 1) (keys x).qs.length + 1) enc encNat) hℓ
  have hacc0 := computableInPolyTime_ckksScalarResidues hd hqt hdt
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (3 * (d x * (2 * maxBits x + 1)) + 1) + 1) := by
    dsimp only [maxBits]
    growth_poly
  have hfold := ComputableInPolyTime.foldlWith_inv (step := invStep)
    (hd.prod (by polytime : ComputableInPolyTime (fun x => (keys x).b) enc encNat)) hsched
    (hacc0.prod (computableInPolyTime_ctSubResidues hqt hacc0 hct)) ppt_invStep
    (fun x st => ctBounded (d x) (maxBits x) st.1 ∧ ctBounded (d x) (maxBits x) st.2)
    (fun x => let ha := ckksScalarResidues_ctBounded (d x) _ _ _ (keys x) le_rfl le_rfl
      ⟨ha, sub_ctBounded_of_lhs _ _ _ _ _ ha
        (keys_qs_getD_le _ _ (Nat.add_le_add_right (Nat.le_add_right _ _) _))⟩)
    (fun x _ e hm _ => let r := Nat.le_add_right
      let hq := mem_encNat_le_of_keys_qs (List.mem_of_mem_drop (List.mem_of_mem_take
        (List.of_mem_zip (List.of_mem_zip (List.mem_reverse.mp hm)).1).2)) (Nat.le_add_left _ _)
      let mr c₁ c₂ := ckksMulRescaleResidues_ctBounded _ _ _ _ _ (d x) _ _ c₁ c₂ le_rfl hq
        ((r _ _).trans (r _ _))
      ⟨mr _ _, mr _ _⟩)
    hsize (fun _ _ ⟨h1, h2⟩ => ppt_pair_ct_enc_le h1 h2)
  have ⟨hq1, hq0, hd1, hd0, hbk1, hks1, hrlk1⟩ := computableInPolyTime_keysLookup hkeys hℓ1 hℓ
  simpa only [ckksInvResidues, invStep, decide_eq_true_eq, Nat.le_zero, Function.comp_apply] using
    ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hr (.const 0))
      (computableInPolyTime_ckksScalarResidues hd hq0 hd0)
      (computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 hbk1 hks1 hrlk1 hfold.fst'
        (computableInPolyTime_ctAddResidues hq1
          (computableInPolyTime_ckksScalarResidues hd hq1 hd1) hfold.snd'))

/-- `ckksDivResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `ℓ`,
`keys`, `ct_a`, and `ct_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDivResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct_a ct_b : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (ha : ComputableInPolyTime ct_a enc encCtResidues)
    (hb : ComputableInPolyTime ct_b enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksDivResidues (d x) (r x) (ℓ x) (keys x) (ct_a x) (ct_b x))
      enc encCtResidues := by
  have ⟨hq1, hq0, _, _, hbk, hks, hrlk⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hℓ
  have hinv := computableInPolyTime_ckksInvResidues hd hr
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hkeys hb
  exact computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 hbk hks hrlk ha hinv

private abbrev wilkesIter (par : ℕ × (ℕ × CKKSLeveledKeysResidues)) :
    (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ) → WilkesStepConsts →
    ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ
  | ((curA, curB), rem), c =>
    let next := par.2.1 + 2 * (rem - 1)
    let mid := next + 1
    let a' := ckksWilkesStepAResidues par.1 next par.2.2 c.cHalf curA curB
    if rem ≤ 1 then ((a', curB), rem - 1)
    else
      let q_top := par.2.2.qs.getD (mid + 1) 0
      let q_mid := par.2.2.qs.getD mid 0
      let q_next := par.2.2.qs.getD next 0
      let b2 := ckksMulRescaleResidues par.1 q_top q_mid par.2.2.b
        (par.2.2.ksLens.getD (mid + 1) 0) (par.2.2.rlks.getD (mid + 1) []) curB curB
      let b3 := ctSubResidues q_mid
        (ckksLinCombRescaleResidues par.1 q_top q_mid [c.cQuarter] [curB])
        (ckksScalarResidues par.1 q_mid c.cThreeQuarter)
      ((a', ckksMulRescaleResidues par.1 q_mid q_next par.2.2.b
        (par.2.2.ksLens.getD mid 0) (par.2.2.rlks.getD mid []) b2 b3), rem - 1)

private theorem ppt_wilkesIter :
    ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × CKKSLeveledKeysResidues)) ×
        (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ)) × WilkesStepConsts =>
        wilkesIter p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encNat encCKKSLeveledKeysResidues))
        (encProd (encProd encCtResidues encCtResidues) encNat)) encWilkesStepConsts)
      (encProd (encProd encCtResidues encCtResidues) encNat) := by
  let e1 := encProd (encProd encUnary (encProd encNat encCKKSLeveledKeysResidues))
    (encProd (encProd encCtResidues encCtResidues) encNat)
  let hp := ComputableInPolyTime.fst e1 encWilkesStepConsts
  let hc := ComputableInPolyTime.snd e1 encWilkesStepConsts
  let hrem1 := ComputableInPolyTime.binary_sub' hp.snd'.snd' (.const 1)
  let hnext := hp.fst'.snd'.fst'.binary_add' (ComputableInPolyTime.binary_mul' (.const 2) hrem1)
  let hmid := ComputableInPolyTime.binary_add' hnext (.const 1)
  let hd := hp.fst'.fst'
  let hb := hp.snd'.fst'.snd'
  have ⟨hqt, hqm, hdt, hdm, hbk, hkt, hrkt⟩ := computableInPolyTime_keysLookup hp.fst'.snd'.snd'
    (ComputableInPolyTime.binary_add' hmid (.const 1)) hmid
  have ⟨_, hqn, _, _, _, hkm, hrkm⟩ := computableInPolyTime_keysLookup hp.fst'.snd'.snd' hmid hnext
  have hh := (by polytime : ComputableInPolyTime WilkesStepConsts.cHalf _ encIntBin).comp hc
  have hq := (by polytime : ComputableInPolyTime WilkesStepConsts.cQuarter _ encIntBin).comp hc
  have h3 := (by polytime : ComputableInPolyTime WilkesStepConsts.cThreeQuarter _ encIntBin).comp hc
  have hA := computableInPolyTime_ckksMulRescaleResidues hd hqm hqn hbk hkm hrkm
    (computableInPolyTime_ckksDropLevelResidues hd hqt hqm hdt hp.snd'.fst'.fst')
    (computableInPolyTime_ctAddResidues hqm (computableInPolyTime_ckksScalarResidues hd hqm hdm)
      (ppt_linComb_singleton hd hqt hqm hh hb))
  have hb' := computableInPolyTime_ckksMulRescaleResidues hd hqm hqn hbk hkm hrkm
    (computableInPolyTime_ckksMulRescaleResidues hd hqt hqm hbk hkt hrkt hb hb)
    (computableInPolyTime_ctSubResidues hqm (ppt_linComb_singleton hd hqt hqm hq hb)
      (computableInPolyTime_ckksScalarResidues hd hqm h3))
  simpa only [wilkesIter, ckksWilkesStepAResidues, decide_eq_true_eq, Function.comp_apply] using
    ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hp.snd'.snd' (.const 1))
      ((hA.prod hb).prod hrem1) ((hA.prod hb').prod hrem1)

private theorem ppt_wilkesLoop {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {ws : α → List WilkesStepConsts} {ct_a ct_b : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime ws enc (encList encWilkesStepConsts))
    (ha : ComputableInPolyTime ct_a enc encCtResidues)
    (hb : ComputableInPolyTime ct_b enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksWilkesLoopResidues (d x) (ℓ x) (keys x) (ws x) (ct_a x) (ct_b x))
      enc encCtResidues := by
  let maxLen x := d x + (encCtResidues (ct_a x)).length + (encCtResidues (ct_b x)).length
  let maxBits x := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct_a x)).length + (encCtResidues (ct_b x)).length
  have hlen : ComputableInPolyTime (fun x => (ws x).length) enc encNat := by realize_ppt
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => 2 * (3 * (3 * (maxLen x *
      (2 * maxBits x + 1)) + 1) + 1) + 1 + (encNat (ws x).length).length) := by
    dsimp only [maxLen, maxBits]
    growth_poly
  have hm x q k kl rk c₁ c₂ := ckksMulRescaleResidues_ctBounded (d x) q ((keys x).qs.getD k 0)
    (keys x).b kl (maxLen x) (maxBits x) rk c₁ c₂ (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)) (keys_qs_getD_le _ _ (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _))) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
  exact (ComputableInPolyTime.foldlWith_inv (step := wilkesIter) (hd.prod (hℓ.prod hkeys)) hws
    ((ha.prod hb).prod hlen) ppt_wilkesIter (fun x st => ctBounded (maxLen x) (maxBits x) st.1.1 ∧
      ctBounded (maxLen x) (maxBits x) st.1.2 ∧ st.2 ≤ (ws x).length)
    (fun x => ⟨ctBounded_input_mono (d := d x) (ct_a x) (Nat.le_add_right _ _)
      ((Nat.add_le_add_right (Nat.le_add_right _ _) _).trans (Nat.le_add_right _ _)),
      ctBounded_input_mono (d := d x) (ct_b x) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _), le_rfl⟩)
    (fun x _ _ _ hinv => by
      dsimp only [wilkesIter]
      split_ifs
      · exact ⟨hm x _ _ _ _ _ _, hinv.2.1, (Nat.sub_le _ _).trans hinv.2.2⟩
      · exact ⟨hm x _ _ _ _ _ _, hm x _ _ _ _ _ _, (Nat.sub_le _ _).trans hinv.2.2⟩)
    hsize (fun _ _ ⟨h1, h2, hl⟩ => by
      simpa only [encProd_apply, List.length_append, length_delimit] using Nat.add_le_add
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (ppt_pair_ct_enc_le h1 h2)) 1)
        (length_encNat_mono hl))).fst'.fst'

/-- `ckksSqrtResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `wilkesConsts`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksSqrtResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x))
      enc encCtResidues := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  have ⟨hqt, _, hdt, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 2 * (wilkesConsts x).length) enc encNat)
    hℓ
  have hcond : ComputableInPolyTime (fun x => decide ((wilkesConsts x).length = 0)) enc encBool :=
    by realize_ppt
  have hb0 := computableInPolyTime_ctSubResidues hqt hct
    (computableInPolyTime_ckksScalarResidues hd hqt hdt)
  have hloop := ppt_wilkesLoop hd hℓ hkeys hws hct hb0
  have heq : (fun x => if decide ((wilkesConsts x).length = 0) = true then ct_x x
      else ckksWilkesLoopResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x)
        (ctSubResidues ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0) (ct_x x)
          (ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0)
            ((keys x).deltas.getD (ℓ x + 2 * (wilkesConsts x).length) 0)))) =
      fun x => ckksSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x) :=
    funext fun x => by cases wilkesConsts x <;> rfl
  exact heq ▸ ComputableInPolyTime.ite' hcond hct hloop

/-- `ckksInvSqrtResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `wilkesConsts`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvSqrtResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksInvSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x))
      enc encCtResidues := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  have ⟨hqt, hq0, hdt, hd0, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 2 * (wilkesConsts x).length) enc encNat)
    hℓ
  have hcond : ComputableInPolyTime (fun x => decide ((wilkesConsts x).length = 0)) enc encBool :=
    by realize_ppt
  have hc1 := computableInPolyTime_ckksScalarResidues hd hqt hdt
  have hb0 := computableInPolyTime_ctSubResidues hqt hct hc1
  have hloop := ppt_wilkesLoop hd hℓ hkeys hws hc1 hb0
  have heq : (fun x => if decide ((wilkesConsts x).length = 0) = true then
        ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x) 0) ((keys x).deltas.getD (ℓ x) 0)
      else ckksWilkesLoopResidues (d x) (ℓ x) (keys x) (wilkesConsts x)
        (ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0)
          ((keys x).deltas.getD (ℓ x + 2 * (wilkesConsts x).length) 0))
        (ctSubResidues ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0) (ct_x x)
          (ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0)
            ((keys x).deltas.getD (ℓ x + 2 * (wilkesConsts x).length) 0)))) =
      fun x => ckksInvSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x) :=
    funext fun x => by cases wilkesConsts x <;> rfl
  exact heq ▸ ComputableInPolyTime.ite' hcond
    (computableInPolyTime_ckksScalarResidues hd hq0 hd0) hloop

/-- `ckksExpDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, `invTwoPow`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksExpDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {invTwoPow : α → ℤ}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hinv : ComputableInPolyTime invTwoPow enc encIntBin)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksExpDecryptResidues (d x) (r x) (ℓ x) (keys x) (invTwoPow x)
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksExpResidues hd hr hℓ hkeys hinv hct

/-- `ckksInvDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksInvDecryptResidues (d x) (r x) (ℓ x) (keys x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksInvResidues hd hr hℓ hkeys hct

/-- `ckksDivDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, `s_key`, `a_a`, `a_b`, `msg_a`, `e_a`, `msg_b`, and `e_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDivDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {s_key : α → List ℤ} {a_a a_b : α → List ℕ} {msg_a e_a msg_b e_b : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (haa : ComputableInPolyTime a_a enc (encList encNat))
    (hab : ComputableInPolyTime a_b enc (encList encNat))
    (hma : ComputableInPolyTime msg_a enc (encList encIntBin))
    (hea : ComputableInPolyTime e_a enc (encList encIntBin))
    (hmb : ComputableInPolyTime msg_b enc (encList encIntBin))
    (heb : ComputableInPolyTime e_b enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksDivDecryptResidues (d x) (r x) (ℓ x) (keys x) (s_key x) (a_a x) (a_b x)
        (msg_a x) (e_a x) (msg_b x) (e_b x)) enc (encList encIntBin) := by
  have ⟨hqb, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1 + r x) enc encNat) hℓ
  have hsb := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqb.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  have hctb := computableInPolyTime_ckksEncryptResidues hd hqb hsb hab hmb heb
  exact computableInPolyTime_ckksEncDec
    (f := fun x cta => ckksDivResidues (d x) (r x) (ℓ x) (keys x) cta
      (ckksEncryptResidues (d x) ((keys x).qs.getD (ℓ x + 1 + r x) 0)
        ((s_key x).map fun c => (c % (((keys x).qs.getD (ℓ x + 1 + r x) 0) : ℤ)).toNat)
        (a_b x) (msg_b x) (e_b x)))
    hd hℓ (by realize_ppt) hkeys hskey haa hma hea
    fun _ hcta => computableInPolyTime_ckksDivResidues hd hr hℓ hkeys hcta hctb

/-- `ckksSqrtDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `wilkesConsts`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksSqrtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksSqrtDecryptResidues (d x) (ℓ x) (keys x) (wilkesConsts x)
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksSqrtResidues hd hℓ hkeys hws hct

/-- `ckksInvSqrtDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `wilkesConsts`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvSqrtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksInvSqrtDecryptResidues (d x) (ℓ x) (keys x) (wilkesConsts x)
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksInvSqrtResidues hd hℓ hkeys hws hct

/-! ### 3. Concrete Active, Boundary, and Input-Separation Witnesses -/

private def eisRlk (k : ℕ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j : Fin (2 * k + 3) =>
    ([(2 * k + 3 * j.val + 5) % 2 ^ (5 + 4 * k), (3 * k + 5 * j.val + 7) % 2 ^ (5 + 4 * k)],
     [(5 * k + 7 * j.val + 11) % 2 ^ (5 + 4 * k), (7 * k + 11 * j.val + 13) % 2 ^ (5 + 4 * k)])

private def eisKeys : CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin 6 => 2 ^ (5 + 4 * k.val)
  deltas := List.replicate 6 16
  b := 2
  ksLens := List.ofFn fun k : Fin 6 => 2 * k.val + 3
  rlks := List.ofFn fun k : Fin 6 => eisRlk k.val

private def eisW : WilkesStepConsts := ⟨-8, 4, 12⟩
private def eisSKey : List ℤ := [-1, 1]
private def eisMaskA : List ℕ := [17, 29]
private def eisMaskB : List ℕ := [11, 23]
private def eisMsgA : List ℤ := [20, 12]
private def eisMsgB : List ℤ := [16, 4]
private def eisErrA : List ℤ := [1, -1]
private def eisErrB : List ℤ := [-1, 2]

private def eisCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) : List ℕ × List ℕ :=
  let q := 2 ^ (5 + 4 * lvl)
  ckksEncryptResidues 2 q (eisSKey.map fun c => (c % (q : ℤ)).toNat) aL mL eL

private def eisKeyPoly : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => eisSKey.getD i.val 0

-- Active evaluations for `r = 0, 2` across all six evaluators and five decrypt pipelines.
private example :
    ckksRepeatSquareResidues 2 0 0 eisKeys (eisCt 0 eisMsgA eisErrA eisMaskA) =
      ([17, 29], [7, 31]) ∧
    ckksRepeatSquareResidues 2 2 0 eisKeys (eisCt 2 eisMsgA eisErrA eisMaskA) =
      ([10, 2], [25, 9]) ∧
    ckksExpResidues 2 0 0 eisKeys 16 (eisCt 1 eisMsgA eisErrA eisMaskA) = ([17, 29], [23, 31]) ∧
    ckksExpResidues 2 2 0 eisKeys 4 (eisCt 3 eisMsgA eisErrA eisMaskA) = ([19, 26], [13, 16]) ∧
    ckksInvResidues 2 0 0 eisKeys (eisCt 0 eisMsgA eisErrA eisMaskA) = ([0, 0], [16, 0]) ∧
    ckksInvResidues 2 2 0 eisKeys (eisCt 2 eisMsgA eisErrA eisMaskA) = ([25, 26], [15, 7]) ∧
    ckksDivResidues 2 0 0 eisKeys (eisCt 1 eisMsgA eisErrA eisMaskA)
      (eisCt 1 eisMsgB eisErrB eisMaskB) = ([17, 29], [7, 31]) ∧
    ckksDivResidues 2 2 0 eisKeys (eisCt 1 eisMsgA eisErrA eisMaskA)
      (eisCt 3 eisMsgB eisErrB eisMaskB) = ([15, 21], [13, 22]) ∧
    ckksSqrtResidues 2 0 eisKeys [] (eisCt 0 eisMsgA eisErrA eisMaskA) = ([17, 29], [7, 31]) ∧
    ckksSqrtResidues 2 0 eisKeys [eisW, eisW] (eisCt 4 eisMsgA eisErrA eisMaskA) =
      ([25, 14], [27, 19]) ∧
    ckksInvSqrtResidues 2 0 eisKeys [] (eisCt 0 eisMsgA eisErrA eisMaskA) = ([0, 0], [16, 0]) ∧
    ckksInvSqrtResidues 2 0 eisKeys [eisW, eisW] (eisCt 4 eisMsgA eisErrA eisMaskA) =
      ([17, 26], [28, 12]) := by
  decide +kernel

private example :
    ckksExpDecryptResidues 2 0 0 eisKeys 16 eisSKey eisMaskA eisMsgA eisErrA = [5, 11] ∧
    ckksExpDecryptResidues 2 2 0 eisKeys 4 eisSKey eisMaskA eisMsgA eisErrA = [-6, -9] ∧
    ckksInvDecryptResidues 2 0 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA = [16, 0] ∧
    ckksInvDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA = [2, 8] ∧
    ckksDivDecryptResidues 2 0 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB = [-11, 11] ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB = [-15, -4] ∧
    ckksSqrtDecryptResidues 2 0 eisKeys [] eisSKey eisMaskA eisMsgA eisErrA = [-11, 11] ∧
    ckksSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA = [2, 8] ∧
    ckksInvSqrtDecryptResidues 2 0 eisKeys [] eisSKey eisMaskA eisMsgA eisErrA = [16, 0] ∧
    ckksInvSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA =
      [7, -11] := by
  decide +kernel

-- Boundary witnesses: `d = 0`, `q ℓ = 1` collapse, `r > qs.length` clamping, linked
-- `top = 0 < ℓ = 1` (`P.q 1 = 1`) collapses across all six evaluators, and
-- `ckksSqrtDecryptResidues` failure at `r = 0, P.q 1 = 1, top = 0 < ℓ = 1`.
private example :
    let q1 : CKKSLeveledKeysResidues := { eisKeys with qs := List.replicate 6 1 }
    let ct := eisCt 4 eisMsgA eisErrA eisMaskA
    ckksRepeatSquareResidues 0 2 0 eisKeys ([], []) = ([], []) ∧
    ckksExpResidues 0 2 0 eisKeys 4 ([], []) = ([], []) ∧
    ckksInvResidues 0 2 0 eisKeys ([], []) = ([], []) ∧
    ckksDivResidues 0 2 0 eisKeys ([], []) ([], []) = ([], []) ∧
    ckksSqrtResidues 0 0 eisKeys [eisW] ([], []) = ([], []) ∧
    ckksInvSqrtResidues 0 0 eisKeys [eisW] ([], []) = ([], []) ∧
    ckksRepeatSquareResidues 2 10 0 q1 ct = ([0, 0], [0, 0]) ∧
    ckksExpResidues 2 10 0 q1 4 ct = ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 10 0 q1 ct = ([0, 0], [0, 0]) ∧
    ckksDivResidues 2 10 0 q1 ct ct = ([0, 0], [0, 0]) ∧
    ckksSqrtResidues 2 0 q1 [eisW, eisW] ct = ([0, 0], [0, 0]) ∧
    ckksInvSqrtResidues 2 0 q1 [eisW, eisW] ct = ([0, 0], [0, 0]) := by
  decide +kernel

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let K := leveledKeysResidues P rlk1 0
    ckksRepeatSquareResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksExpResidues 2 1 1 K 0 (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksDivResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1))))
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1 + 1)))) = ([0, 0], [0, 0]) ∧
    ckksSqrtResidues 2 1 K (ckksWilkesConsts P 1 1)
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 2 * 1)))) = ([0, 0], [0, 0]) ∧
    ckksInvSqrtResidues 2 1 K (ckksWilkesConsts P 1 1)
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 2 * 1)))) = ([0, 0], [0, 0]) := by
  intro P rlk1 K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ckksRepeatSquareResidues_eq P rlk1 (fun _ h => absurd rfl h) 0).trans
      (ctResidues_q1 P rfl _)
  · exact (ckksExpResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksInvResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksDivResidues_eq P rlk1 (fun h => absurd rfl h) 0 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksSqrtResidues_eq P rlk1 (fun _ h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksInvSqrtResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let m5 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [5, 0].getD i.val 0
    ckksSqrtDecryptResidues 2 1 (leveledKeysResidues P rlk1 0) (ckksWilkesConsts P 0 1)
        (List.ofFn s0.coeffs) (polyResidues (0 : Negacyclic (ZMod (P.q 1)) (2 ^ 1)).coeffs)
        (List.ofFn m5.coeffs) (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) ≠
      List.ofFn (centerLiftPoly ((ckksSqrt P rlk1 0 1
        (encrypt (castPoly s0) 0 m5 0)).phase (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 s0 m5
  have : Subsingleton (ZMod (P.q 1)) := inferInstance
  have hp : (ckksSqrt P rlk1 0 1 (encrypt (castPoly s0) 0 m5 0)).phase
      (castPoly (q := P.q 1) s0) = 0 := by
    ext i
    exact Subsingleton.elim _ 0
  rw [hp]
  simp only [ckksSqrtDecryptResidues, ckksWilkesConsts, List.length_nil, mul_zero, add_zero,
    leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero, List.getD_cons_succ, List.getD_nil,
    centerLiftPoly, Negacyclic.coeffs_ofCoeffs, ckksSqrtResidues, ckksEncryptResidues,
    ckksDecryptIntResidues, polyResidues, subResidues, padResidues, negacyclicMulResidues, s0, m5]
  decide +kernel

-- Isolated `≠` separations for `invTwoPow`, all three `WilkesStepConsts` fields, `rlks`,
-- exact `top - 1` (`take k`) guards, and all `ckksDivDecryptResidues` inputs.
private example :
    let ct2 := eisCt 2 eisMsgA eisErrA eisMaskA
    let ct3 := eisCt 3 eisMsgA eisErrA eisMaskA
    let ct4 := eisCt 4 eisMsgA eisErrA eisMaskA
    let ct1 := eisCt 1 eisMsgA eisErrA eisMaskA
    let ct3b := eisCt 3 eisMsgB eisErrB eisMaskB
    let badRlk := { eisKeys with rlks := eisKeys.rlks.set 1 [([1, 2], [3, 4])] }
    ckksExpResidues 2 2 0 eisKeys 5 ct3 ≠ ckksExpResidues 2 2 0 eisKeys 4 ct3 ∧
    ckksSqrtResidues 2 0 eisKeys [⟨-7, 4, 12⟩, eisW] ct4 ≠
      ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksSqrtResidues 2 0 eisKeys [⟨-8, 5, 12⟩, eisW] ct4 ≠
      ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksSqrtResidues 2 0 eisKeys [⟨-8, 4, 13⟩, eisW] ct4 ≠
      ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksRepeatSquareResidues 2 2 0 badRlk ct2 ≠ ckksRepeatSquareResidues 2 2 0 eisKeys ct2 ∧
    ckksExpResidues 2 2 0 badRlk 4 ct3 ≠ ckksExpResidues 2 2 0 eisKeys 4 ct3 ∧
    ckksInvResidues 2 2 0 badRlk ct2 ≠ ckksInvResidues 2 2 0 eisKeys ct2 ∧
    ckksDivResidues 2 2 0 badRlk ct1 ct3b ≠ ckksDivResidues 2 2 0 eisKeys ct1 ct3b ∧
    ckksSqrtResidues 2 0 badRlk [eisW, eisW] ct4 ≠ ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksInvSqrtResidues 2 0 badRlk [eisW, eisW] ct4 ≠
      ckksInvSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 := by
  decide +kernel

private example :
    let ct1 := eisCt 1 eisMsgA eisErrA eisMaskA
    let ct2 := eisCt 2 eisMsgA eisErrA eisMaskA
    let ct3 := eisCt 3 eisMsgA eisErrA eisMaskA
    let ct4 := eisCt 4 eisMsgA eisErrA eisMaskA
    let ct3b := eisCt 3 eisMsgB eisErrB eisMaskB
    let q (k : ℕ) := { eisKeys with qs := eisKeys.qs.take k }
    ckksRepeatSquareResidues 2 2 0 (q 2) ct2 ≠ ckksRepeatSquareResidues 2 2 0 eisKeys ct2 ∧
    ckksExpResidues 2 2 0 (q 3) 4 ct3 ≠ ckksExpResidues 2 2 0 eisKeys 4 ct3 ∧
    ckksInvResidues 2 2 0 (q 2) ct2 ≠ ckksInvResidues 2 2 0 eisKeys ct2 ∧
    ckksDivResidues 2 2 0 (q 3) ct1 ct3b ≠ ckksDivResidues 2 2 0 eisKeys ct1 ct3b ∧
    ckksSqrtResidues 2 0 (q 4) [eisW, eisW] ct4 ≠ ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksInvSqrtResidues 2 0 (q 4) [eisW, eisW] ct4 ≠
      ckksInvSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksExpDecryptResidues 2 2 0 (q 3) 4 eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksExpDecryptResidues 2 2 0 eisKeys 4 eisSKey eisMaskA eisMsgA eisErrA ∧
    ckksInvDecryptResidues 2 2 0 (q 2) eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksInvDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA ∧
    ckksDivDecryptResidues 2 2 0 (q 3) eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB ≠ ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA
      eisMsgB eisErrB ∧
    ckksSqrtDecryptResidues 2 0 (q 4) [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA ∧
    ckksInvSqrtDecryptResidues 2 0 (q 4) [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksInvSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA := by
  decide +kernel

private example :
    let ref := ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA
      eisMsgB eisErrB
    ckksDivDecryptResidues 2 2 0 eisKeys [1, 1] eisMaskA eisMaskB eisMsgA eisErrA eisMsgB eisErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey [18, 29] eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA [12, 23] eisMsgA eisErrA eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB [21, 12] eisErrA eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA [2, -1] eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA [17, 4]
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      [0, 2] ≠ ref := by
  decide +kernel

-- Genuine `LeveledParams 1` link witnesses tying `*_eq`, `*DecryptResidues_eq`, and
-- `decode_*DecryptResidues_eq_decrypt` at `r = 2` to the concrete outputs above.
private theorem eis_params_exists :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      (∀ j, P.q j = 2 ^ (5 + 4 * j)) ∧ (∀ j, P.Δ j = 16) ∧ P.b = 2 ∧
      (∀ j, P.ksLen j = 2 * j + 3) ∧ (∀ k, kskResidues (rlk k) = eisRlk k) := by
  let P : LeveledParams 1 := {
    q := fun ℓ => 2 ^ (5 + 4 * ℓ)
    q_pos := fun _ => Nat.pow_pos (by decide)
    Δ := fun _ => 16
    Δ_pos := fun _ => by norm_num
    scale_step := fun ℓ => by
      rw [show 5 + 4 * (ℓ + 1) = (5 + 4 * ℓ) + 4 by omega, Nat.cast_pow, Nat.cast_pow,
        pow_add, Nat.cast_ofNat]
      have hpos : (2 : ℝ) ^ (5 + 4 * ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      rw [pow_add]
      ring
    b := 2
    ksLen := fun ℓ => 2 * ℓ + 3
    q_le_gadget := fun _ => Nat.pow_le_pow_right (by decide) (by omega)
    kskBound := 1
    secretBound := 1
    freshBound := 1
  }
  refine ⟨P, fun k => ⟨fun j =>
      ⟨Negacyclic.ofCoeffs fun i => (((eisRlk k).getD j.val ([], [])).1.getD i.val 0),
       Negacyclic.ofCoeffs fun i => (((eisRlk k).getD j.val ([], [])).2.getD i.val 0)⟩⟩,
    fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun k => ?_⟩
  have hlen : (eisRlk k).length = P.ksLen k := by simp only [eisRlk, P, List.length_ofFn]
  refine List.ext_getElem (by
    rw [show (kskResidues _).length = P.ksLen k from List.length_ofFn]
    exact hlen.symm) fun j hj _ => ?_
  have hj' : j < (eisRlk k).length := by
    have : j < P.ksLen k := by simpa only [kskResidues, List.length_ofFn] using hj
    omega
  have hval (n : ℕ) : (n : ZMod (P.q k)).val = n % 2 ^ (5 + 4 * k) :=
    ZMod.val_natCast (2 ^ (5 + 4 * k)) n
  simp only [kskResidues, List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  simp only [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, hval, List.getD_eq_getElem?_getD]
  simp only [eisRlk, List.getElem_ofFn]
  simp

private theorem eisKeys_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (hΔ : ∀ j, P.Δ j = 16) (hb : P.b = 2) (hks : ∀ j, P.ksLen j = 2 * j + 3)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k))
    (hrlk : ∀ k, kskResidues (rlk k) = eisRlk k) :
    leveledKeysResidues P rlk 5 = eisKeys := by
  simp only [leveledKeysResidues, eisKeys, hQ, hΔ, hb, hks, hrlk,
    show round (16 : ℝ) = 16 by norm_num, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, List.replicate_succ, List.replicate_zero]

private theorem eisOfFn2 {α : Type} (l : List α) (d : α) (hl : l.length = 2) :
    List.ofFn (fun i : Fin (2 ^ 1) => l.getD i.val d) = l := by
  match l, hl with
  | [x, y], _ => simp [List.ofFn_succ, List.ofFn_zero]

private theorem eisPoly2 (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (aL : List ℕ) (ha : aL.length = 2) (hbd : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    polyResidues
        (Negacyclic.ofCoeffs fun i : Fin (2 ^ 1) => (aL.getD i.val 0 : ZMod (P.q lvl))).coeffs =
      aL := by
  match aL, ha with
  | [x, y], _ =>
    have hx : x < 2 ^ (5 + 4 * lvl) := hbd x List.mem_cons_self
    have hy : y < 2 ^ (5 + 4 * lvl) := hbd y (.tail _ List.mem_cons_self)
    simp [polyResidues, hQ, List.ofFn_succ, List.ofFn_zero,
      ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem eisWilkesEq (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) :
    ckksWilkesConsts P 2 0 = [eisW, eisW] := by
  simp only [ckksWilkesConsts, eisW, hΔ]
  norm_num

private theorem eisMkCt_eq (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ)
    (hm : mL.length = 2) (he : eL.length = 2) (ha : aL.length = 2)
    (hbd : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    ctResidues (encrypt (castPoly (q := P.q lvl) eisKeyPoly)
      (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)) = eisCt lvl mL eL aL := by
  have : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
  dsimp only [eisCt]
  rw [← ckksEncryptResidues_eq (fun _ => (P.q_pos lvl).ne'),
    ← intResidues_castPoly (fun _ => P.q_pos lvl), eisPoly2 P hQ lvl aL ha hbd]
  simp only [eisKeyPoly, Negacyclic.coeffs_ofCoeffs, hQ, eisOfFn2 _ _ hm, eisOfFn2 _ _ he,
    eisOfFn2 _ _ (show eisSKey.length = 2 by rfl)]
  rfl

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) eisKeyPoly) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      ctResidues (ckksRepeatSquare P rlk 2 0 (mkCt 2 eisMsgA eisErrA eisMaskA)) =
        ([10, 2], [25, 9]) ∧
      ctResidues (ckksExp P rlk 2 0 (mkCt 3 eisMsgA eisErrA eisMaskA)) = ([19, 26], [13, 16]) ∧
      ctResidues (ckksInv P rlk 2 0 (mkCt 2 eisMsgA eisErrA eisMaskA)) = ([25, 26], [15, 7]) ∧
      ctResidues (ckksDiv P rlk 2 0 (mkCt 1 eisMsgA eisErrA eisMaskA)
        (mkCt 3 eisMsgB eisErrB eisMaskB)) = ([15, 21], [13, 22]) ∧
      ctResidues (ckksSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)) = ([25, 14], [27, 19]) ∧
      ctResidues (ckksInvSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)) =
        ([17, 26], [28, 12]) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := eis_params_exists
  have hk := eisKeys_eq_of P hQ hΔ hb hks rlk hrlk
  have hinv : round (P.Δ (0 + 2 + 1) * ((1 : ℝ) / 2 ^ 2)) = 4 := by
    rw [hΔ]
    norm_num
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksRepeatSquareResidues_eq (top := 5) P rlk (fun _ _ => by omega), hk,
      eisMkCt_eq P hQ 2 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksExpResidues_eq (top := 5) P rlk (fun _ => by omega), hk, hinv,
      eisMkCt_eq P hQ 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksInvResidues_eq (top := 5) P rlk (fun _ => by omega), hk,
      eisMkCt_eq P hQ 2 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksDivResidues_eq (top := 5) P rlk (fun _ => by omega), hk,
      eisMkCt_eq P hQ 1 _ _ _ rfl rfl rfl (by decide),
      eisMkCt_eq P hQ 3 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksSqrtResidues_eq (top := 5) P rlk (fun _ _ => by omega), hk, eisWilkesEq P hΔ,
      eisMkCt_eq P hQ 4 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel
  · rw [← ckksInvSqrtResidues_eq (top := 5) P rlk (fun _ => by omega), hk, eisWilkesEq P hΔ,
      eisMkCt_eq P hQ 4 _ _ _ rfl rfl rfl (by decide)]
    decide +kernel

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) eisKeyPoly) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) eisKeyPoly) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) eisKeyPoly))).coeffs
      let cE := ckksExp P rlk 2 0 (mkCt 3 eisMsgA eisErrA eisMaskA)
      let cI := ckksInv P rlk 2 0 (mkCt 2 eisMsgA eisErrA eisMaskA)
      let cD := ckksDiv P rlk 2 0 (mkCt 1 eisMsgA eisErrA eisMaskA)
        (mkCt 3 eisMsgB eisErrB eisMaskB)
      (pC cE = [-6, -9] ∧ dec [-6, -9] = dC cE) ∧ (pC cI = [2, 8] ∧ dec [2, 8] = dC cI) ∧
      (pC cD = [-15, -4] ∧ dec [-15, -4] = dC cD) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := eis_params_exists
  have hk := eisKeys_eq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn eisKeyPoly.coeffs = eisSKey := eisOfFn2 eisSKey 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := eisOfFn2 l 0 hl
  have hp := fun lvl aL ha hbd => eisPoly2 P hQ lvl aL ha hbd
  have hinv : round (P.Δ (0 + 2 + 1) * ((1 : ℝ) / 2 ^ 2)) = 4 := by
    rw [hΔ]
    norm_num
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_, ?_⟩
  · have e := ckksExpDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 3 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksExpDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 3 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hinv, hs, hp 3 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksExpDecryptResidues 2 2 0 eisKeys 4 eisSKey eisMaskA eisMsgA eisErrA =
        [-6, -9] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksInvDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 2 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksInvDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 2 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hs, hp 2 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksInvDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA = [2, 8] := by
      decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksDivDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 1 eisMaskA) (aN 3 eisMaskB) (mZ eisMsgA) (mZ eisErrA) (mZ eisMsgB) (mZ eisErrB)
    have h := decode_ckksDivDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 1 eisMaskA) (aN 3 eisMaskB)
      (mZ eisMsgA) (mZ eisErrA) (mZ eisMsgB) (mZ eisErrB)
    rw [hk, hs, hp 1 _ rfl (by decide), hp 3 _ rfl (by decide), hz _ rfl, hz _ rfl, hz _ rfl,
      hz _ rfl] at e h
    have r : ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA
        eisMsgB eisErrB = [-15, -4] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) eisKeyPoly) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) eisKeyPoly) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) eisKeyPoly))).coeffs
      let cS := ckksSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)
      let cIS := ckksInvSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)
      (pC cS = [2, 8] ∧ dec [2, 8] = dC cS) ∧ (pC cIS = [7, -11] ∧ dec [7, -11] = dC cIS) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := eis_params_exists
  have hk := eisKeys_eq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn eisKeyPoly.coeffs = eisSKey := eisOfFn2 eisSKey 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := eisOfFn2 l 0 hl
  have hp := fun lvl aL ha hbd => eisPoly2 P hQ lvl aL ha hbd
  have hws := eisWilkesEq P hΔ
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksSqrtDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksSqrtDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hws, hs, hp 4 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA =
        [2, 8] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksInvSqrtDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksInvSqrtDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hws, hs, hp 4 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksInvSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA
        eisErrA = [7, -11] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

end Cslib.Crypto.RLWE.CKKS
