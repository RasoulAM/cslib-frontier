/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulDivNative.Core

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.TFHE.NativeParams
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native TFHE Radix Select, Equality, Multiplication, and Division: Polynomial-Time Witnesses

Supplies uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses and supporting
mask-length / `encLWECtResidues` size bounds for the native operations defined in
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulDivNative.Core`. Unary `encUnary` is used
only for `d`, `ℓ_out`, `n` (only where empty operand lists do not determine mask length:
`tfheRadixEqResidues` and `tfheRadixMulModResidues`), and `m` (on `tfheRadixMulModResidues`); `q`,
`B`, `w`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, and ciphertexts are binary (`encNat`).

## Main results

* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheMaskLimbResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixSelectResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixMaxResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixMinResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixEqResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixMulLimbResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixMulModResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixMulResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixDivModRemResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixDivModStepResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixDivModResidues`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem tfheRadixAddResidues_fold_bounds
    (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ Bnd)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (fMod fDiv : List ℕ)
    (l : List ((List ℕ × ℕ) × (List ℕ × ℕ))) (acc : List (List ℕ × ℕ)) (c : List ℕ × ℕ) :
    let r := l.foldl (fun (a, ct) ab =>
      let s := lweAddResidues q (lweAddResidues q ab.1 ab.2) ct
      (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk fMod s :: a,
       fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk fDiv s))
      (acc, c)
    r.1.length = acc.length + l.length ∧
      (c.1.length ≤ n →
        (∀ z ∈ acc, z.1.length ≤ n ∧ (encLWECtResidues z).length ≤ Bnd) →
        (∀ z ∈ r.1, z.1.length ≤ n ∧ (encLWECtResidues z).length ≤ Bnd) ∧
        ((encLWECtResidues c).length ≤ Bnd →
          r.2.1.length ≤ n ∧ (encLWECtResidues r.2).length ≤ Bnd)) := by
  induction l generalizing acc c with
  | nil => exact ⟨by simp, fun hc hacc => ⟨hacc, fun he => ⟨hc, he⟩⟩⟩
  | cons ab rest ih =>
    let s := lweAddResidues q (lweAddResidues q ab.1 ab.2) c
    have hrest := ih
      (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk fMod s :: acc)
      (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk fDiv s)
    refine ⟨by
      have hlen := hrest.1
      dsimp only [s] at hlen ⊢
      simp only [List.foldl_cons, hlen, List.length_cons]
      omega, fun hc hacc => ?_⟩
    have hs : s.1.length ≤ n := by
      simpa only [s, lweAddResidues, addResidues, List.length_map, List.length_zip] using
        (Nat.min_le_right _ _).trans hc
    have hm := fullDomainPBSResidues_enc_le d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd
      hB cbk ksk fMod s hs
    have hd' := fullDomainPBSResidues_enc_le d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd
      hB cbk ksk fDiv s hs
    have hres := hrest.2 hd'.1 fun z hz => (List.mem_cons.mp hz).elim (· ▸ hm) (hacc z)
    exact ⟨hres.1, fun _ => hres.2 hd'.2⟩

private theorem tfheRadixAddResidues_bounds
    (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ Bnd)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (X Y : List (List ℕ × ℕ)) (cin : List ℕ × ℕ) (hcin : cin.1.length ≤ n) :
    let out := (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk X Y cin).1
    out.length = min X.length Y.length ∧
      ∀ c ∈ out, c.1.length ≤ n ∧ (encLWECtResidues c).length ≤ Bnd := by
  have h := tfheRadixAddResidues_fold_bounds d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd
    hB cbk ksk (radixLUTResidues (2 * B) d q (· % B)) (radixLUTResidues (2 * B) d q (· / B))
    (X.zip Y) [] cin
  exact ⟨by simpa [tfheRadixAddResidues] using h.1,
    fun z hz => (h.2 hcin (by simp)).1 z (by simpa [tfheRadixAddResidues] using hz)⟩

private theorem tfheRadixAddResidues_carry_bounds
    (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ Bnd)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (X Y : List (List ℕ × ℕ)) (cin : List ℕ × ℕ) (hcin : cin.1.length ≤ n)
    (hcinE : (encLWECtResidues cin).length ≤ Bnd) :
    let (_, c) := tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk X Y cin
    c.1.length ≤ n ∧ (encLWECtResidues c).length ≤ Bnd :=
  ((tfheRadixAddResidues_fold_bounds d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n Bnd
    hB cbk ksk (radixLUTResidues (2 * B) d q (· % B)) (radixLUTResidues (2 * B) d q (· / B))
    (X.zip Y) [] cin).2 hcin (by simp)).2 hcinE

private theorem lweConstResidues_enc_le (n M q v Bnd : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ Bnd) :
    let z := lweConstResidues n M q v
    z.1.length ≤ n ∧ (encLWECtResidues z).length ≤ Bnd := by
  have hmem : ∀ x ∈ (lweConstResidues n M q v).1, x ≤ q := fun x hx => by
    have : x = 0 := List.eq_of_mem_replicate hx
    omega
  have hbody : (lweConstResidues n M q v).2 ≤ q := by
    cases q with
    | zero => simp [lweConstResidues]
    | succ q => exact (Nat.mod_lt _ (Nat.succ_pos q)).le
  have h1 := Nat.mul_le_mul_left 2
    (length_encList_le_mul encNat
      (by simp [lweConstResidues] : (lweConstResidues n M q v).1.length ≤ n)
      fun x hx => length_encNat_mono (hmem x hx))
  have h2 := length_encNat_mono hbody
  have h3 : (encLWECtResidues (lweConstResidues n M q v)).length ≤
      2 * (encList encNat (lweConstResidues n M q v).1).length + 1 +
        (encNat (lweConstResidues n M q v).2).length := by enc_len [encLWECtResidues]
  exact ⟨by simp [lweConstResidues],
    (h3.trans (Nat.add_le_add (Nat.add_le_add_right h1 1) h2)).trans hB⟩

/-- `tfheMaskLimbResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out` and
all other arguments binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheMaskLimbResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {ct_mask ct_x : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hm : ComputableInPolyTime ct_mask enc encLWECtResidues)
    (hx : ComputableInPolyTime ct_x enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheMaskLimbResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (ct_mask x) (ct_x x))
      enc encLWECtResidues := by
  have hf : ComputableInPolyTime
      (fun x => radixLUTResidues (2 * B x) (d x) (q x) (fun u => if u < B x then 0 else u - B x))
      enc (encList encNat) :=
    computableInPolyTime_radixLUTResidues (by realize_ppt) hd hq (by realize_ppt)
  exact computableInPolyTime_fullDomainPBSResidues hd hq hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hf (computableInPolyTime_lweAddResidues hq hx hm)

/-- `tfheRadixSelectResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`
and all other arguments binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixSelectResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {ct_b : α → List ℕ × ℕ} {A C : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hb : ComputableInPolyTime ct_b enc encLWECtResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hC : ComputableInPolyTime C enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixSelectResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (ct_b x) (A x) (C x))
      enc (encList encLWECtResidues) := by
  have hfA := computableInPolyTime_radixLUTResidues (M := fun x => 2 * B x)
    (g := fun x u => if u % 2 = 1 then B x else 0) (by realize_ppt) hd hq (by realize_ppt)
  have hfC := computableInPolyTime_radixLUTResidues (M := fun x => 2 * B x)
    (g := fun x u => if u % 2 = 1 then 0 else B x) (by realize_ppt) hd hq (by realize_ppt)
  have hfId := computableInPolyTime_radixLUTResidues (M := fun x => 2 * B x) (g := fun _ u => u)
    (by realize_ppt) hd hq (by realize_ppt)
  have hmA := computableInPolyTime_fullDomainPBSResidues hd hq hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hfA hb
  have hmC := computableInPolyTime_fullDomainPBSResidues hd hq hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hfC hb
  have hzip := (ComputableInPolyTime.zip encLWECtResidues encLWECtResidues).comp (hA.prod hC)
  have hfst := ComputableInPolyTime.fst enc (encProd encLWECtResidues encLWECtResidues)
  have hsnd := ComputableInPolyTime.snd enc (encProd encLWECtResidues encLWECtResidues)
  have hitem : ComputableInPolyTime
      (fun p : α × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        let x := p.1
        let mA' := fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
          (radixLUTResidues (2 * B x) (d x) (q x) (fun u => if u % 2 = 1 then B x else 0)) (ct_b x)
        let mC' := fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
          (radixLUTResidues (2 * B x) (d x) (q x) (fun u => if u % 2 = 1 then 0 else B x)) (ct_b x)
        let sA := tfheMaskLimbResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) mA' p.2.1
        let sC := tfheMaskLimbResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) mC' p.2.2
        fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
          (radixLUTResidues (2 * B x) (d x) (q x) id) (lweAddResidues (q x) sA sC))
      (encProd enc (encProd encLWECtResidues encLWECtResidues)) encLWECtResidues := by
    have hsA := computableInPolyTime_tfheMaskLimbResidues (hd.comp hfst) (hq.comp hfst)
      (hB.comp hfst) (hb_br.comp hfst) (hb_ks.comp hfst) (hb_pf.comp hfst) (hb_out.comp hfst)
      (hℓ_br.comp hfst) (hℓ_ks.comp hfst) (hℓ_pf.comp hfst) (hℓ_out.comp hfst)
      (hcbk.comp hfst) (hksk.comp hfst) (hmA.comp hfst) hsnd.fst'
    have hsC := computableInPolyTime_tfheMaskLimbResidues (hd.comp hfst) (hq.comp hfst)
      (hB.comp hfst) (hb_br.comp hfst) (hb_ks.comp hfst) (hb_pf.comp hfst) (hb_out.comp hfst)
      (hℓ_br.comp hfst) (hℓ_ks.comp hfst) (hℓ_pf.comp hfst) (hℓ_out.comp hfst)
      (hcbk.comp hfst) (hksk.comp hfst) (hmC.comp hfst) hsnd.snd'
    exact computableInPolyTime_fullDomainPBSResidues (hd.comp hfst) (hq.comp hfst)
      (hb_br.comp hfst) (hb_ks.comp hfst) (hb_pf.comp hfst) (hb_out.comp hfst)
      (hℓ_br.comp hfst) (hℓ_ks.comp hfst) (hℓ_pf.comp hfst) (hℓ_out.comp hfst)
      (hcbk.comp hfst) (hksk.comp hfst) (hfId.comp hfst)
      (computableInPolyTime_lweAddResidues (hq.comp hfst) hsA hsC)
  exact ComputableInPolyTime.mapWith hitem ComputableInPolyTime.id' hzip

/-- `tfheRadixMaxResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out` and
all other arguments binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixMaxResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A C : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hC : ComputableInPolyTime C enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixMaxResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (C x))
      enc (encList encLWECtResidues) := by
  have hn : ComputableInPolyTime (fun x => ((A x).headD ([], 0)).1.length) enc encUnary := by
    realize_ppt
  have hlt := computableInPolyTime_tfheRadixLtResidues hn hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hC
  exact computableInPolyTime_tfheRadixSelectResidues hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hlt hC hA

/-- `tfheRadixMinResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out` and
all other arguments binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixMinResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A C : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hC : ComputableInPolyTime C enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixMinResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (C x))
      enc (encList encLWECtResidues) := by
  have hn : ComputableInPolyTime (fun x => ((A x).headD ([], 0)).1.length) enc encUnary := by
    realize_ppt
  have hlt := computableInPolyTime_tfheRadixLtResidues hn hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hC
  exact computableInPolyTime_tfheRadixSelectResidues hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hlt hA hC

/-- `tfheRadixEqResidues` is computable in uniform polynomial time with unary `n`, `d`, and
`ℓ_out`, and all other arguments binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixEqResidues {α : Type} {enc : α ↪ List Bool}
    {n d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A C : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hC : ComputableInPolyTime C enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixEqResidues (n x) (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (C x))
      enc encLWECtResidues := by
  let fEq x := radixLUTResidues (2 * B x) (d x) (q x) (fun u => if u = B x - 1 then 1 else 0)
  let fAnd x := radixLUTResidues (2 * B x) (d x) (q x) (fun u => if u = 2 then 1 else 0)
  let Bnd x := 2 * (n x * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length
  have hfEq : ComputableInPolyTime fEq enc (encList encNat) :=
    computableInPolyTime_radixLUTResidues (by realize_ppt) hd hq (by realize_ppt)
  have hfAnd : ComputableInPolyTime fAnd enc (encList encNat) :=
    computableInPolyTime_radixLUTResidues (by realize_ppt) hd hq (by realize_ppt)
  have hzip := (ComputableInPolyTime.zip encLWECtResidues encLWECtResidues).comp (hA.prod hC)
  have h2B : ComputableInPolyTime (fun x => 2 * B x) enc encNat := by realize_ppt
  have hc1 : ComputableInPolyTime (fun _ : α => 1) enc encNat := by realize_ppt
  have hinit := computableInPolyTime_lweConstResidues hn h2B hq hc1
  have hqB := hq.polyBounded_length
  have hnB : PolyBounded (fun x => (enc x).length) n := by
    simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
  let encItem := encProd encLWECtResidues encLWECtResidues
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encProd (encProd encNat encNat) (encProd (encProd encNat encNat)
      (encProd (encProd encNat encUnary) (encProd encNat (encProd encCircuitBootKeyResidues
        (encProd encLWEKSKResidues (encProd (encList encNat) (encList encNat))))))))
  exact (ComputableInPolyTime.foldlWith_spec (encP := encP) (encA := encItem)
    (encL := encList encItem) (encB := encLWECtResidues)
    (par := fun x => (((d x, q x), (b_br x, b_ks x)), ((b_pf x, b_out x),
      ((ℓ_br x, ℓ_ks x), ((ℓ_pf x, ℓ_out x), (B x, (cbk x, (ksk x, (fEq x, fAnd x)))))))))
    (list := fun x => (A x).zip (C x)) (init := fun x => lweConstResidues (n x) (2 * B x) (q x) 1)
    (step := fun (((d', q'), (b_br', b_ks')), ((b_pf', b_out'),
        ((ℓ_br', ℓ_ks'), ((ℓ_pf', ℓ_out'), (B', (cbk', (ksk', (fe, fa)))))))) acc ac =>
      let diff := lweAddResidues q' ac.1 (negateLimbResidues B' q' ac.2)
      let eq_i := fullDomainPBSResidues d' q' b_br' b_ks' b_pf' b_out' ℓ_br' ℓ_ks' ℓ_pf' ℓ_out'
        cbk' ksk' fe diff
      fullDomainPBSResidues d' q' b_br' b_ks' b_pf' b_out' ℓ_br' ℓ_ks' ℓ_pf' ℓ_out'
        cbk' ksk' fa (lweAddResidues q' acc eq_i))
    (by realize_ppt) hzip hinit (by realize_ppt)
    (fun x _ acc => acc.1.length ≤ n x ∧ (encLWECtResidues acc).length ≤ Bnd x)
    (fun x => lweConstResidues_enc_le (n x) (2 * B x) (q x) 1 (Bnd x) le_rfl)
    (fun x _ acc _ _ ⟨hlen, _⟩ => by
      dsimp only
      have hs : ∀ ct₂, (lweAddResidues (q x) acc ct₂).1.length ≤ n x := fun _ => by
        simpa only [lweAddResidues, addResidues, List.length_map, List.length_zip] using
          (Nat.min_le_left _ _).trans hlen
      exact fullDomainPBSResidues_enc_le (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (n x) (Bnd x) le_rfl (cbk x) (ksk x) (fAnd x) _
        (hs _))
    (size := Bnd) (by growth_poly) (fun _ _ _ _ h => h.2)).1

private theorem tfheRadixAddResidues_len (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) (ct_cin : List ℕ × ℕ) :
    (tfheRadixAddResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk A B_ct ct_cin).1.length = min A.length B_ct.length := by
  have h := (tfheRadixAddResidues_fold_bounds d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out 0
    (1 + (encNat q).length) (by omega) cbk ksk (radixLUTResidues (2 * B) d q (· % B))
    (radixLUTResidues (2 * B) d q (· / B)) (A.zip B_ct) [] ct_cin).1
  simpa [tfheRadixAddResidues] using h

private theorem foldl_range_len_eq {α : Type*} (s m : ℕ) (f : List α → ℕ → List α)
    (init : List α) (h0 : init.length = m)
    (hf : ∀ acc r, acc.length = m → (f acc r).length = m) :
    ((List.range s).foldl f init).length = m := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hf _ _ ih

private structure MulLimbP where
  d : ℕ
  q : ℕ
  B : ℕ
  cp : TFHECircuitBootParams
  cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))
  ksk : List (List (List ℕ × ℕ))
  A : List (List ℕ × ℕ)
  y : List ℕ × ℕ
  z : List ℕ × ℕ

private enc_structure encMulLimbP : MulLimbP where
  d : encUnary, q : encNat, B : encNat, cp : encTFHECircuitBootParams,
  cbk : encCircuitBootKeyResidues, ksk : encLWEKSKResidues,
  A : (encList encLWECtResidues), y : encLWECtResidues, z : encLWECtResidues

private def mulLimbMask (p : MulLimbP) (r : ℕ) : List ℕ × ℕ :=
  fullDomainPBSResidues p.d p.q p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk
    (radixLUTResidues (2 * p.B) p.d p.q
      (fun u => if (u >>> ((p.B - 1).size - 1 - r)) % 2 = 1 then p.B else 0)) p.y

private def mulLimbFoldStep (p : MulLimbP) (acc : List (List ℕ × ℕ)) (r : ℕ) :
    List (List ℕ × ℕ) :=
  let dbl := (tfheRadixAddResidues p.d p.q p.B p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk acc acc p.z).1
  let term := p.A.map (tfheMaskLimbResidues p.d p.q p.B p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk (mulLimbMask p r))
  (tfheRadixAddResidues p.d p.q p.B p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk dbl term p.z).1

@[local fun_prop]
private theorem computableInPolyTime_mulLimb_bit :
    ComputableInPolyTime
      (fun x : (MulLimbP × List (List ℕ × ℕ)) × ℕ =>
        radixLUTResidues (2 * x.1.1.B) x.1.1.d x.1.1.q
          (fun u => if (u >>> ((x.1.1.B - 1).size - 1 - x.2)) % 2 = 1 then x.1.1.B else 0))
      (encProd (encProd encMulLimbP (encList encLWECtResidues)) encUnary) (encList encNat) := by
  refine computableInPolyTime_radixLUTResidues
    (M := fun x : (MulLimbP × List (List ℕ × ℕ)) × ℕ => 2 * x.1.1.B)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_
  have hw' : ComputableInPolyTime (fun x : (MulLimbP × List (List ℕ × ℕ)) × ℕ =>
      (x.1.1.B - 1).size)
      (encProd (encProd encMulLimbP (encList encLWECtResidues)) encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_sub' (by realize_ppt)
      (by realize_ppt))
  have hsh : ComputableInPolyTime
      (fun p : ((MulLimbP × List (List ℕ × ℕ)) × ℕ) × ℕ =>
        p.2 >>> ((p.1.1.1.B - 1).size - 1 - p.1.2))
      (encProd (encProd (encProd encMulLimbP (encList encLWECtResidues)) encUnary) encNat)
      encNat :=
    ComputableInPolyTime.binary_shiftRight' (by realize_ppt) (by
      have := hw'.comp (ComputableInPolyTime.fst _ encNat)
      realize_ppt)
  realize_ppt

private theorem computableInPolyTime_mulLimb_step :
    ComputableInPolyTime
      (fun x : (MulLimbP × List (List ℕ × ℕ)) × ℕ => mulLimbFoldStep x.1.1 x.1.2 x.2)
      (encProd (encProd encMulLimbP (encList encLWECtResidues)) encUnary)
      (encList encLWECtResidues) := by
  have hitem : ComputableInPolyTime
      (fun q : ((MulLimbP × List (List ℕ × ℕ)) × ℕ) × (List ℕ × ℕ) =>
        let p := q.1.1.1
        tfheMaskLimbResidues p.d p.q p.B p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
          p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk (mulLimbMask p q.1.2) q.2)
      (encProd (encProd (encProd encMulLimbP (encList encLWECtResidues)) encUnary) encLWECtResidues)
      encLWECtResidues := by
    unfold mulLimbMask
    realize_ppt
  have hterm := ComputableInPolyTime.mapWith hitem ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun x => x.1.1.A) _ (encList encLWECtResidues))
  unfold mulLimbFoldStep
  realize_ppt

/-- `tfheRadixMulLimbResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`
and all other arguments (including `B`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixMulLimbResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A : α → List (List ℕ × ℕ)} {ct_y : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hy : ComputableInPolyTime ct_y enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheRadixMulLimbResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (ct_y x))
      enc (encList encLWECtResidues) := by
  let nFn x := (ct_y x).1.length
  let Bnd x := 2 * (nFn x * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length
  have hw : ComputableInPolyTime (fun x => (B x - 1).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_sub' hB (by realize_ppt))
  have hn : ComputableInPolyTime nFn enc encUnary := by realize_ppt
  have hzero : ComputableInPolyTime (fun x => lweConstResidues (nFn x) (2 * B x) (q x) 0)
      enc encLWECtResidues := by realize_ppt
  have hqB := hq.polyBounded_length
  have hnB : PolyBounded (fun x => (enc x).length) nFn := by
    simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
  have hmB : PolyBounded (fun x => (enc x).length) (fun x => (A x).length) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => (A x).length) enc encUnary
        ).polyBounded_length
  exact (ComputableInPolyTime.foldlWith_spec (encP := encMulLimbP) (encA := encUnary)
    (encL := encList encUnary) (encB := encList encLWECtResidues)
    (par := fun x => ⟨d x, q x, B x, ⟨b_br x, b_ks x, b_pf x, b_out x,
      ℓ_br x, ℓ_ks x, ℓ_pf x, ℓ_out x⟩, cbk x, ksk x, A x, ct_y x,
      lweConstResidues (nFn x) (2 * B x) (q x) 0⟩)
    (step := mulLimbFoldStep) (list := fun x => List.range (B x - 1).size)
    (init := fun x => List.replicate (A x).length (lweConstResidues (nFn x) (2 * B x) (q x) 0))
    (by realize_ppt) (ComputableInPolyTime.range.comp hw) (by realize_ppt)
    computableInPolyTime_mulLimb_step
    (fun x _ acc => acc.length = (A x).length ∧
      ∀ c ∈ acc, c.1.length ≤ nFn x ∧ (encLWECtResidues c).length ≤ Bnd x)
    (fun x => ⟨by simp, fun c hc => by
      rw [List.eq_of_mem_replicate hc]
      exact lweConstResidues_enc_le (nFn x) (2 * B x) (q x) 0 (Bnd x) le_rfl⟩)
    (fun x _ acc r _ ⟨hlen, _⟩ => by
      dsimp only [mulLimbFoldStep]
      have hzc := lweConstResidues_enc_le (nFn x) (2 * B x) (q x) 0 (Bnd x) le_rfl
      have hadd_len := tfheRadixAddResidues_len (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
      exact ⟨by rw [hadd_len, hadd_len, List.length_map, Nat.min_self, hlen, Nat.min_self],
        (tfheRadixAddResidues_bounds (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
          (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (nFn x) (Bnd x) le_rfl (cbk x) (ksk x)
          _ _ _ hzc.1).2⟩)
    (size := fun x => (A x).length * (2 * Bnd x + 1)) (by growth_poly)
    (fun x _ acc _ ⟨hlen, hall⟩ =>
      length_encList_le_mul encLWECtResidues hlen.le fun c hc => (hall c hc).2)).1

private structure MulModP where
  m : ℕ
  d : ℕ
  q : ℕ
  B : ℕ
  cp : TFHECircuitBootParams
  cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))
  ksk : List (List (List ℕ × ℕ))
  A : List (List ℕ × ℕ)
  z : List ℕ × ℕ
  pad : List (List ℕ × ℕ)

private enc_structure encMulModP : MulModP where
  m : encUnary, d : encUnary, q : encNat, B : encNat, cp : encTFHECircuitBootParams,
  cbk : encCircuitBootKeyResidues, ksk : encLWEKSKResidues,
  A : (encList encLWECtResidues), z : encLWECtResidues, pad : (encList encLWECtResidues)

private def mulModFoldStep (p : MulModP) (st : List (List ℕ × ℕ) × ℕ) (bj : List ℕ × ℕ) :
    List (List ℕ × ℕ) × ℕ :=
  let shifted := (List.replicate st.2 p.z ++ p.A ++ p.pad).take p.m
  let prod := tfheRadixMulLimbResidues p.d p.q p.B p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk shifted bj
  ((tfheRadixAddResidues p.d p.q p.B p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk st.1 prod p.z).1, st.2 + 1)

private abbrev encMulModSt := encProd (encList encLWECtResidues) encUnary

private theorem computableInPolyTime_mulMod_step :
    ComputableInPolyTime
      (fun x : (MulModP × (List (List ℕ × ℕ) × ℕ)) × (List ℕ × ℕ) =>
        mulModFoldStep x.1.1 x.1.2 x.2)
      (encProd (encProd encMulModP encMulModSt) encLWECtResidues) encMulModSt := by
  unfold mulModFoldStep
  have hsh : ComputableInPolyTime
      (fun x : (MulModP × (List (List ℕ × ℕ) × ℕ)) × (List ℕ × ℕ) =>
        (List.replicate x.1.2.2 x.1.1.z ++ x.1.1.A ++ x.1.1.pad).take x.1.1.m)
      (encProd (encProd encMulModP encMulModSt) encLWECtResidues)
      (encList encLWECtResidues) :=
    ComputableInPolyTime.listTakeWithInput (by realize_ppt) (by realize_ppt)
  realize_ppt

private theorem tfheRadixMulLimbResidues_len (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A : List (List ℕ × ℕ)) (ct_y : List ℕ × ℕ) (m : ℕ) (hA : A.length = m) :
    (tfheRadixMulLimbResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk A ct_y).length = m := by
  have hadd_len := tfheRadixAddResidues_len d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk
  unfold tfheRadixMulLimbResidues
  exact foldl_range_len_eq _ m _ _ (by simp [hA]) fun acc _ hacc => by
    rw [hadd_len, hadd_len, List.length_map, Nat.min_self, hA, hacc, Nat.min_self]

/-- `tfheRadixMulModResidues` is computable in uniform polynomial time with unary `n`, `m`, `d`,
and `ℓ_out`, and all other arguments (including `B`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixMulModResidues {α : Type} {enc : α ↪ List Bool}
    {n m d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixMulModResidues (n x) (m x) (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encList encLWECtResidues) := by
  let z x := lweConstResidues (n x) (2 * B x) (q x) 0
  let Bnd x := 2 * (n x * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length
  have hzero : ComputableInPolyTime z enc encLWECtResidues := by realize_ppt
  have hqB := hq.polyBounded_length
  have hnB : PolyBounded (fun x => (enc x).length) n := by
    simpa only [encUnary_apply, List.length_replicate] using hn.polyBounded_length
  have hmB : PolyBounded (fun x => (enc x).length) m := by
    simpa only [encUnary_apply, List.length_replicate] using hm.polyBounded_length
  have hlenB : PolyBounded (fun x => (enc x).length) (fun x => (B_ct x).length) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => (B_ct x).length) enc encUnary
        ).polyBounded_length
  have hfold := (ComputableInPolyTime.foldlWith_spec (encP := encMulModP) (encA := encLWECtResidues)
    (encL := encList encLWECtResidues) (encB := encMulModSt)
    (par := fun x => ⟨m x, d x, q x, B x, ⟨b_br x, b_ks x, b_pf x, b_out x,
      ℓ_br x, ℓ_ks x, ℓ_pf x, ℓ_out x⟩, cbk x, ksk x, A x, z x, List.replicate (m x) (z x)⟩)
    (step := mulModFoldStep) (list := B_ct) (init := fun x => (List.replicate (m x) (z x), 0))
    (by realize_ppt) hB_ct (by realize_ppt) computableInPolyTime_mulMod_step
    (fun x pre st => st.1.length = m x ∧ st.2 = pre.length ∧
      ∀ c ∈ st.1, c.1.length ≤ n x ∧ (encLWECtResidues c).length ≤ Bnd x)
    (fun x => ⟨by simp, rfl, fun c hc => List.eq_of_mem_replicate hc ▸
      lweConstResidues_enc_le (n x) (2 * B x) (q x) 0 (Bnd x) le_rfl⟩)
    (fun x pre st bj _ ⟨hlen, hj, _⟩ => by
      dsimp only [mulModFoldStep]
      have hzc := lweConstResidues_enc_le (n x) (2 * B x) (q x) 0 (Bnd x) le_rfl
      have hshL : ((List.replicate st.2 (z x) ++ A x ++ List.replicate (m x) (z x)).take
          (m x)).length = m x := by
        simp only [List.length_take, List.length_append, List.length_replicate]
        omega
      have hprodL := tfheRadixMulLimbResidues_len (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) _ bj (m x) hshL
      let prod := tfheRadixMulLimbResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
        ((List.replicate st.2 (z x) ++ A x ++ List.replicate (m x) (z x)).take (m x)) bj
      have hadd := tfheRadixAddResidues_bounds (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (n x) (Bnd x) le_rfl (cbk x) (ksk x)
        st.1 prod (z x) hzc.1
      exact ⟨by rw [hadd.1, hlen, hprodL, Nat.min_self], by simp [hj], hadd.2⟩)
    (size := fun x => 2 * (m x * (2 * Bnd x + 1)) + 1 + (B_ct x).length) (by growth_poly)
    (fun x pre st hpre ⟨hlen, hj, hall⟩ => by
      have hl := length_encList_le_mul encLWECtResidues hlen.le fun c hc => (hall c hc).2
      have hpl := hpre.length_le
      have hp : (encMulModSt st).length ≤ 2 * (encList encLWECtResidues st.1).length + 1 +
          (encUnary st.2).length := by enc_len [encMulModSt]
      simp only [encUnary_apply, List.length_replicate] at hp
      omega)).1
  exact (ComputableInPolyTime.fst _ _).comp hfold

/-- `tfheRadixMulResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out` and
all other arguments (including `B`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixMulResidues (d x) (q x) (B x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encList encLWECtResidues) := by
  have hn : ComputableInPolyTime (fun x => ((A x).headD ([], 0)).1.length) enc encUnary := by
    realize_ppt
  have hm : ComputableInPolyTime (fun x => 2 * (A x).length) enc encUnary := by realize_ppt
  exact computableInPolyTime_tfheRadixMulModResidues hn hm hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hB_ct

private theorem computableInPolyTime_divMod_scale {α : Type} {enc : α ↪ List Bool}
    {q w : α → ℕ} {A : α → List (List ℕ × ℕ)}
    (hq : ComputableInPolyTime q enc encNat) (hw : ComputableInPolyTime w enc encNat)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues)) :
    let w' x := min ((q x).size - 1) (w x)
    let B x := 2 ^ w' x
    ComputableInPolyTime w' enc encUnary ∧
    ComputableInPolyTime B enc encNat ∧
    ComputableInPolyTime (fun x => lweConstResidues ((A x).headD ([], 0)).1.length
      (2 * B x) (q x) 0) enc encLWECtResidues := by
  have hwU : ComputableInPolyTime (fun x => min ((q x).size - 1) (w x)) enc encUnary :=
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.binary_size.comp hq)
      (by realize_ppt)).binary_min_unary' hw
  have hB : ComputableInPolyTime (fun x => 2 ^ min ((q x).size - 1) (w x)) enc encNat :=
    ComputableInPolyTime.binary_pow' (by realize_ppt) hwU
  exact ⟨hwU, hB, by realize_ppt⟩

private theorem computableInPolyTime_divMod_bit {α : Type} {enc : α ↪ List Bool}
    {d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {aVec : α → List (List ℕ × ℕ)} {step : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (ha : ComputableInPolyTime aVec enc (encList encLWECtResidues))
    (hstep : ComputableInPolyTime step enc encNat) :
    let w' x := min ((q x).size - 1) (w x)
    let B x := 2 ^ w' x
    let z x := lweConstResidues ((aVec x).headD ([], 0)).1.length (2 * B x) (q x) 0
    let idx x := w' x * (aVec x).length - 1 - step x
    ComputableInPolyTime
      (fun x => fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
        (radixLUTResidues (2 * B x) (d x) (q x) (fun u => (u >>> (idx x % w' x)) % 2))
        ((aVec x).getD (idx x / w' x) (z x))) enc encLWECtResidues := by
  let w' x := min ((q x).size - 1) (w x)
  let qIdx x := (w' x * (aVec x).length - 1 - step x) / w' x
  obtain ⟨hwU, hB, hz⟩ := computableInPolyTime_divMod_scale hq hw ha
  have hfBit := computableInPolyTime_radixLUTResidues (M := fun x => 2 * 2 ^ w' x)
    (g := fun x u => (u >>> ((w' x * (aVec x).length - 1 - step x) % w' x)) % 2)
    (by realize_ppt) hd hq (by
      have hrem : ComputableInPolyTime (fun x => (w' x * (aVec x).length - 1 - step x) % w' x)
          enc encNat := by realize_ppt
      have := ComputableInPolyTime.binary_shiftRight' (ComputableInPolyTime.snd enc encNat)
        (hrem.comp (ComputableInPolyTime.fst enc encNat))
      realize_ppt)
  have hqIdx : ComputableInPolyTime qIdx enc encNat := by
    dsimp [qIdx]
    realize_ppt
  have hlook := ComputableInPolyTime.listGetD_binary (encA := encLWECtResidues) ([], 0) ha hqIdx
  have hltA : ComputableInPolyTime (fun x => decide (qIdx x < (aVec x).length)) enc encBool := by
    dsimp [qIdx]
    realize_ppt
  have hctA : ComputableInPolyTime
      (fun x => (aVec x).getD (qIdx x)
        (lweConstResidues ((aVec x).headD ([], 0)).1.length (2 * 2 ^ w' x) (q x) 0))
      enc encLWECtResidues := by
    convert hltA.ite' hlook hz using 1
    exact funext fun x => by by_cases hi : qIdx x < (aVec x).length <;>
      simp [hi, List.getD_eq_getElem?_getD, w']
  realize_ppt

/-- `tfheRadixDivModRemResidues` is computable in uniform polynomial time with unary `d` and
`ℓ_out` and all other arguments (including `w`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixDivModRemResidues {α : Type} {enc : α ↪ List Bool}
    {d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {aVec bExt rem : α → List (List ℕ × ℕ)} {step : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (ha : ComputableInPolyTime aVec enc (encList encLWECtResidues))
    (hb : ComputableInPolyTime bExt enc (encList encLWECtResidues))
    (hrem : ComputableInPolyTime rem enc (encList encLWECtResidues))
    (hstep : ComputableInPolyTime step enc encNat) :
    ComputableInPolyTime
      (fun x => tfheRadixDivModRemResidues (d x) (q x) (w x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (aVec x) (bExt x) (rem x) (step x))
      enc (encProd encLWECtResidues (encList encLWECtResidues)) := by
  let w' x := min ((q x).size - 1) (w x)
  obtain ⟨hwU, hB, hz⟩ := computableInPolyTime_divMod_scale hq hw ha
  have hk : ComputableInPolyTime (fun x => (aVec x).length) enc encUnary := by realize_ppt
  have hbit := computableInPolyTime_divMod_bit hd hq hw hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk ha hstep
  have hrem2 : ComputableInPolyTime (fun x =>
      let z := lweConstResidues ((aVec x).headD ([], 0)).1.length (2 * 2 ^ w' x) (q x) 0
      let idx := w' x * (aVec x).length - 1 - step x
      let bit := fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
        (radixLUTResidues (2 * 2 ^ w' x) (d x) (q x) (fun u => (u >>> (idx % w' x)) % 2))
        ((aVec x).getD (idx / w' x) z)
      (tfheRadixAddResidues (d x) (q x) (2 ^ w' x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
        (rem x ++ [z]) (rem x ++ [z]) bit).1)
      enc (encList encLWECtResidues) := by realize_ppt
  have hsub : ComputableInPolyTime _ enc _ :=
    computableInPolyTime_tfheRadixSubResidues (n := fun x => ((aVec x).headD ([], 0)).1.length)
      (by realize_ppt) hd hq hB hb_br hb_ks hb_pf hb_out
      hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hrem2 hb
  have hsel := computableInPolyTime_tfheRadixSelectResidues hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk ((ComputableInPolyTime.snd _ _).comp hsub)
    (ComputableInPolyTime.listTakeWithInput ((ComputableInPolyTime.fst _ _).comp hsub) hk)
    (ComputableInPolyTime.listTakeWithInput hrem2 hk)
  convert (by realize_ppt : ComputableInPolyTime
      (fun x => decide (w x = 0 ∨ (q x).size ≤ w x + 1 ∨ (d x).size ≤ w x)) enc encBool).ite'
    (by realize_ppt : ComputableInPolyTime
      (fun x => ((List.replicate ((aVec x).headD ([], 0)).1.length 0, 0),
        List.replicate (aVec x).length (List.replicate ((aVec x).headD ([], 0)).1.length 0, 0)))
      enc (encProd encLWECtResidues (encList encLWECtResidues)))
    (((ComputableInPolyTime.snd _ _).comp hsub).prod hsel) using 1
  exact funext fun x => by simp [tfheRadixDivModRemResidues, w']

/-- `tfheRadixDivModStepResidues` is computable in uniform polynomial time with unary `d` and
`ℓ_out` and all other arguments (including `w`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixDivModStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {aVec bExt quot rem : α → List (List ℕ × ℕ)} {step : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (ha : ComputableInPolyTime aVec enc (encList encLWECtResidues))
    (hb : ComputableInPolyTime bExt enc (encList encLWECtResidues))
    (hqct : ComputableInPolyTime quot enc (encList encLWECtResidues))
    (hrem : ComputableInPolyTime rem enc (encList encLWECtResidues))
    (hstep : ComputableInPolyTime step enc encNat) :
    ComputableInPolyTime
      (fun x => tfheRadixDivModStepResidues (d x) (q x) (w x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x)
        (aVec x) (bExt x) (quot x) (rem x) (step x))
      enc (encProd (encList encLWECtResidues) (encList encLWECtResidues)) := by
  obtain ⟨hwU, hB, _⟩ := computableInPolyTime_divMod_scale hq hw ha
  have hw' : ComputableInPolyTime (fun x => min ((q x).size - 1) (w x)) enc encNat := by
    realize_ppt
  have hrm := computableInPolyTime_tfheRadixDivModRemResidues hd hq hw'
    hb_br hb_ks hb_pf hb_out hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk ha hb hrem hstep
  convert (by realize_ppt : ComputableInPolyTime
      (fun x => decide (w x = 0 ∨ (q x).size ≤ w x + 1 ∨ (d x).size ≤ w x)) enc encBool).ite'
    (by realize_ppt : ComputableInPolyTime
      (fun x =>
        (List.replicate (aVec x).length (List.replicate ((aVec x).headD ([], 0)).1.length 0, 0),
         List.replicate (aVec x).length (List.replicate ((aVec x).headD ([], 0)).1.length 0, 0)))
      enc (encProd (encList encLWECtResidues) (encList encLWECtResidues)))
    (((ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_tfheRadixAddResidues hd hq hB hb_br hb_ks hb_pf hb_out
        hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hqct hqct ((ComputableInPolyTime.fst _ _).comp hrm)))
      |>.prod ((ComputableInPolyTime.snd _ _).comp hrm)) using 1
  exact funext fun x => by simp [tfheRadixDivModStepResidues]

private theorem tfheRadixSelectResidues_item_bounds
    (d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out nMax Bnd : ℕ)
    (hB : 2 * (nMax * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ Bnd)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ct_b : List ℕ × ℕ) (X Y : List (List ℕ × ℕ)) (hX : ∀ c ∈ X, c.1.length ≤ nMax) :
    ∀ c ∈ tfheRadixSelectResidues d q B b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk ct_b X Y, c.1.length ≤ nMax ∧ (encLWECtResidues c).length ≤ Bnd := by
  intro c hm
  obtain ⟨⟨ai, ci⟩, hmem, rfl⟩ := List.mem_map.mp hm
  have hadd (u v : List ℕ × ℕ) : (lweAddResidues q u v).1.length ≤ u.1.length := by
    simp [lweAddResidues, addResidues]
  have hfp (f ct) (hc : ct.1.length ≤ nMax) := fullDomainPBSResidues_enc_le d q b_br b_ks b_pf
    b_out ℓ_br ℓ_ks ℓ_pf ℓ_out nMax Bnd hB cbk ksk f ct hc
  exact hfp _ _ ((hadd _ _).trans (hfp _ _ ((hadd _ _).trans (hX ai (List.of_mem_zip hmem).1))).1)

private theorem tfheRadixDivModStepResidues_bounds
    (d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out nMax Bnd : ℕ)
    (hB : 2 * (nMax * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ Bnd)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (aVec bExt quot rem : List (List ℕ × ℕ)) (step : ℕ)
    (hnA : (aVec.headD ([], 0)).1.length ≤ nMax) (hqL : quot.length ≤ aVec.length)
    (hz0 : (lweConstResidues (aVec.headD ([], 0)).1.length 2 q 0).1.length ≤ nMax ∧
      (encLWECtResidues (lweConstResidues (aVec.headD ([], 0)).1.length 2 q 0)).length ≤ Bnd) :
    let out := tfheRadixDivModStepResidues d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk aVec bExt quot rem step
    out.1.length ≤ aVec.length ∧ out.2.length ≤ aVec.length ∧
      (∀ c ∈ out.1, c.1.length ≤ nMax ∧ (encLWECtResidues c).length ≤ Bnd) ∧
      (∀ c ∈ out.2, c.1.length ≤ nMax ∧ (encLWECtResidues c).length ≤ Bnd) := by
  dsimp only [tfheRadixDivModStepResidues, tfheRadixDivModRemResidues]
  by_cases hc : w = 0 ∨ q.size ≤ w + 1 ∨ d.size ≤ w
  · simp only [hc, ↓reduceIte, List.length_replicate, le_refl, true_and, and_self]
    exact fun c hm => by simpa [List.eq_of_mem_replicate hm, lweConstResidues] using hz0
  · simp only [Nat.min_eq_right (by omega : w ≤ q.size - 1), ite_eq_right hc]
    have hc1 := lweConstResidues_enc_le (aVec.headD ([], 0)).1.length (2 * 2 ^ w) q 1 Bnd
      (le_trans (by gcongr) hB)
    let hadd := tfheRadixAddResidues_bounds d q (2 ^ w) b_br b_ks b_pf b_out
      ℓ_br ℓ_ks ℓ_pf ℓ_out nMax Bnd hB cbk ksk
    refine ⟨(hadd quot quot _ ?_).1.le.trans ((Nat.min_le_left _ _).trans hqL),
      by simp [tfheRadixSelectResidues], (hadd quot quot _ ?_).2,
      tfheRadixSelectResidues_item_bounds d q _ b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out nMax
        Bnd hB cbk ksk _ _ _ fun c hc => ((hadd _ _ _ (hc1.1.trans hnA)).2 c
          (List.mem_of_mem_take hc)).1⟩
    all_goals exact (tfheRadixAddResidues_carry_bounds d q _ b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf
      ℓ_out nMax Bnd hB cbk ksk _ _ _ (hc1.1.trans hnA) hc1.2).1

private theorem headD_mask_len_le_encList (l : List (List ℕ × ℕ)) :
    (l.headD ([], 0)).1.length ≤ (encList encLWECtResidues l).length := by
  cases l with
  | nil => simp
  | cons c _ =>
    exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) c.1).trans
      ((show (encList encNat c.1).length ≤ (encLWECtResidues c).length by
        enc_len [encLWECtResidues]).trans
        (length_le_encList_of_mem encLWECtResidues List.mem_cons_self))

private structure DivModP where
  d : ℕ
  q : ℕ
  w : ℕ
  cp : TFHECircuitBootParams
  cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))
  ksk : List (List (List ℕ × ℕ))
  A : List (List ℕ × ℕ)
  bExt : List (List ℕ × ℕ)

private enc_structure encDivModP : DivModP where
  d : encUnary, q : encNat, w : encUnary, cp : encTFHECircuitBootParams,
  cbk : encCircuitBootKeyResidues, ksk : encLWEKSKResidues,
  A : (encList encLWECtResidues), bExt : (encList encLWECtResidues)

private abbrev encDivModSt := encProd (encList encLWECtResidues) (encList encLWECtResidues)

private def divModFoldStep (p : DivModP) (st : List (List ℕ × ℕ) × List (List ℕ × ℕ)) (s : ℕ) :
    List (List ℕ × ℕ) × List (List ℕ × ℕ) :=
  tfheRadixDivModStepResidues p.d p.q p.w p.cp.bBr p.cp.bKs p.cp.bPf p.cp.bOut
    p.cp.ellBr p.cp.ellKs p.cp.ellPf p.cp.ellOut p.cbk p.ksk p.A p.bExt st.1 st.2 s

private theorem computableInPolyTime_divMod_foldStep :
    ComputableInPolyTime
      (fun x : (DivModP × (List (List ℕ × ℕ) × List (List ℕ × ℕ))) × ℕ =>
        divModFoldStep x.1.1 x.1.2 x.2)
      (encProd (encProd encDivModP encDivModSt) encUnary) encDivModSt := by
  unfold divModFoldStep
  realize_ppt

/-- `tfheRadixDivModResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`,
and all other arguments (including `w`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixDivModResidues {α : Type} {enc : α ↪ List Bool}
    {d q w b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {A B_ct : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheRadixDivModResidues (d x) (q x) (w x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (A x) (B_ct x))
      enc (encProd (encList encLWECtResidues) (encList encLWECtResidues)) := by
  let n x := ((A x).headD ([], 0)).1.length
  let nMax x := (encList encLWECtResidues (A x)).length
  let Bnd x := 2 * (nMax x * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length
  let z x := lweConstResidues (n x) (2 * 2 ^ min ((q x).size - 1) (w x)) (q x) 0
  obtain ⟨hwU, _, hz⟩ := computableInPolyTime_divMod_scale hq hw hA
  have hk : ComputableInPolyTime (fun x => (A x).length) enc encUnary := by realize_ppt
  have hqB := hq.polyBounded_length
  have hnB := hA.polyBounded_length
  have hkB : PolyBounded (fun a => (enc a).length) (fun x => (A x).length) := by
    simpa only [encUnary_apply, List.length_replicate] using hk.polyBounded_length
  let hhd x := headD_mask_len_le_encList (A x)
  have hzc x M v := And.imp_left (·.trans (hhd x)) (lweConstResidues_enc_le (n x) M (q x) v (Bnd x)
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hhd x))) 1) _))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encP := encDivModP) (encB := encDivModSt)
    (par := fun x => ⟨d x, q x, min ((q x).size - 1) (w x), ⟨b_br x, b_ks x, b_pf x, b_out x,
      ℓ_br x, ℓ_ks x, ℓ_pf x, ℓ_out x⟩, cbk x, ksk x, A x, B_ct x ++ [z x]⟩)
    (list := fun x => List.range (min ((q x).size - 1) (w x) * (A x).length))
    (init := fun x => (List.replicate (A x).length (z x), List.replicate (A x).length (z x)))
    (step := divModFoldStep)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) computableInPolyTime_divMod_foldStep
    (fun x _ st => st.1.length ≤ (A x).length ∧ st.2.length ≤ (A x).length ∧
      (∀ c ∈ st.1, c.1.length ≤ nMax x ∧ (encLWECtResidues c).length ≤ Bnd x) ∧
      (∀ c ∈ st.2, c.1.length ≤ nMax x ∧ (encLWECtResidues c).length ≤ Bnd x))
    (fun x => let h _ hc := List.eq_of_mem_replicate hc ▸ hzc x _ 0
      ⟨by simp, by simp, h, h⟩)
    (fun x _ st s _ ⟨hqL, _, _, _⟩ => tfheRadixDivModStepResidues_bounds (d x) (q x) _
      (b_br x) (b_ks x) (b_pf x) (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (nMax x) (Bnd x)
      le_rfl (cbk x) (ksk x) (A x) _ st.1 st.2 s (hhd x) hqL (hzc x 2 0))
    (size := fun x => 3 * ((A x).length * (2 * Bnd x + 1)) + 1) (by growth_poly)
    fun _ _ st _ ⟨hl1, hl2, hb1, hb2⟩ => by
      have := length_encList_le_mul encLWECtResidues hl1 fun c hc => (hb1 c hc).2
      have := length_encList_le_mul encLWECtResidues hl2 fun c hc => (hb2 c hc).2
      have : (encDivModSt st).length ≤ 2 * (encList encLWECtResidues st.1).length + 1 +
        (encList encLWECtResidues st.2).length := by enc_len [encDivModSt]
      omega).1
  have h1 := ComputableInPolyTime.replicate hk (by realize_ppt : ComputableInPolyTime
    (fun x => lweConstResidues ((A x).headD ([], 0)).1.length 2 (q x) 0) enc encLWECtResidues)
  convert (by realize_ppt : ComputableInPolyTime
      (fun x => decide (w x = 0 ∨ (A x).length = 0 ∨ (q x).size ≤ w x + 1 ∨ (d x).size ≤ w x))
      enc encBool).ite' (h1.prod h1) hfold using 1
  exact funext fun x => by
    simp only [tfheRadixDivModResidues, z, n, decide_eq_true_eq, List.length_eq_zero_iff]
    rfl

end Cslib.Crypto.RLWE.TFHE
