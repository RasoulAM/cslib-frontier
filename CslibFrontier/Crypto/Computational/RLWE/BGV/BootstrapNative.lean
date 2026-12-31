/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapNative.Core

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Exact BGV Bootstrapping

Re-exports the native residue-list algorithms and semantic equivalences from
`CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative/Core.lean`, and supplies
unconditional uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses plus
closed nonzero, boundary, and guard-separation witnesses for coefficient-level and packed SIMD
Brakerski–Gentry–Vaikuntanathan (BGV) bootstrapping in
`CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean`.

## Scope

Only polynomial degree `d` uses unary `encUnary` (where present). Digit-extraction step count `r`
is derived from `steps.length`, BSGS counts `n₁` and `n₂` are derived from key list lengths, and
`p`, `Q`, `T`, `T_e` (instantiated at `p ^ e`), `q_in`, `q₀`, `b`, `ℓ`, index `i`, lifting
polynomial steps, diagonal tables, keys, secrets, and ciphertexts use binary encodings (`encNat` /
`encIntBin`). All ten `computableInPolyTime_*` witnesses are unconditional. Lifting-polynomial
step lists (`RLWE.digitExtractLiftSteps`) and C2S/S2C diagonal tables are precomputed inputs. Their
computation from `(p, e, r, ζ₀)` is not realized or proved polynomial-time here, and the PPT bounds
are polynomial in their encoded size rather than in binary `(p, e, r)`.

Agreement guards (re-exported from
`CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative/Core.lean`; each retained guard has a
closed `≠` separation witness below): `bgvDivPlainResidues_eq` is unconditional.
`bgvHornerCtResidues_eq` assumes `d ≠ 0 → cs ≠ [] → Q ≠ 1 → 0 < T` and
`d ≠ 0 → cs ≠ [] → T ≠ 1 → 0 < Q`. `bgvHomLinearPhaseResidues_eq` assumes `Q ≠ 1 → 0 < T` and
`T ≠ 1 → 0 < Q`. `bgvPackedHomPhaseResidues_eq` assumes `d ≠ 0 → Q ≠ 1 → 0 < T` and
`d ≠ 0 → T ≠ 1 → 0 < Q`. `bgvDigitExtractWithResidues_eq` assumes `d ≠ 0 → r ≠ 0 → 1 < p → 0 < Q`.
`bgvBootstrapCoeffWithResidues_eq` assumes `Q ≠ 1 → p ^ e ≠ 1 → 0 < p` and `p ^ e ≠ 1 → 0 < Q`.
`bgvBootstrapWithResidues_eq` and `bgvBootstrapDecryptResidues_eq` assume
`d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → q₀ ≠ 1 → 0 < p`,
`d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in`,
`d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀`, and
`d ≠ 0 → p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ 0 < p ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q`.
`bgvPackedBootstrapWithResidues_eq` and `bgvPackedBootstrapDecryptResidues_eq` assume `1 ≤ m`,
`Odd p`, `ζ₀ ^ (2 ^ m) = -1`, `Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in`,
`Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀`, and
`p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q`.
Noise bounds, CRT root lifting, probabilistic tails, and security reductions are out of scope.

## Main definitions

Re-exported from `CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative/Core.lean`
(reusing `RLWE.digitExtractLiftSteps`, `RLWE.PackedBootstrapKeysResidues`,
`RLWE.PackedBootstrapDiagsResidues`, and `RLWE.encLiftStepsResidues`):
`Cslib.Crypto.RLWE.BGV.bgvDivPlainResidues`,
`bgvHornerCtResidues`, `bgvDigitExtractWithResidues`, `bgvHomLinearPhaseResidues`,
`bgvPackedHomPhaseResidues`, `bgvBootstrapCoeffWithResidues`, `bgvBootstrapWithResidues`,
`bgvPackedBootstrapWithResidues`, `bgvBootstrapDecryptResidues`, and
`bgvPackedBootstrapDecryptResidues`.

## Main results

* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvDivPlainResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvHornerCtResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvDigitExtractWithResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvHomLinearPhaseResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvPackedHomPhaseResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvBootstrapCoeffWithResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvPackedBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvBootstrapDecryptResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvPackedBootstrapDecryptResidues`: unconditional
  uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in Computer
  Science, vol. 10820, pp. 315–337, Springer, 2018.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, Lecture Notes in
  Computer Science, vol. 7417, pp. 850–867, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, Lecture Notes in Computer Science, vol. 8616, pp. 554–571, Springer, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Cslib.Negacyclic Turing.MultiTapeTM

/-! ### 1. Unconditional Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem bgvConstBody_mem_lt {Q : ℕ} {c : ℤ} {d r : ℕ} (hQ : 0 < Q)
    (hr : r ∈ (c % (Q : ℤ)).toNat :: List.replicate (d - 1) 0) : r < Q := by
  have hqZ : (0 : ℤ) < Q := Int.natCast_pos.mpr hQ
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (Int.toNat_lt (Int.emod_nonneg _ hqZ.ne')).mpr (Int.emod_lt_of_pos _ hqZ)
  · simp [List.eq_of_mem_replicate hr, hQ]

/-- `bgvDivPlainResidues` is unconditionally computable in uniform polynomial time with binary `p`,
`Q`, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvDivPlainResidues {α : Type} {enc : α ↪ List Bool}
    {p Q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => bgvDivPlainResidues (p x) (Q x) (ct x))
      enc encCtResidues := by
  realize_ppt [bgvDivPlainResidues]

/-- `bgvHornerCtResidues` is unconditionally computable in uniform polynomial time with unary `d`
and binary `Q`, `T`, `b`, `ℓ`, relinearization key, ciphertext, and coefficient list. -/
@[fun_prop]
theorem computableInPolyTime_bgvHornerCtResidues {α : Type} {enc : α ↪ List Bool}
    {d Q T b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ} {cs : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hQ : ComputableInPolyTime Q enc encNat)
    (hT : ComputableInPolyTime T enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hcs : ComputableInPolyTime cs enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => bgvHornerCtResidues (d x) (Q x) (T x) (b x) (ℓ x) (rlk x) (ct x) (cs x))
      enc encCtResidues := by
  let par (x : α) := (d x, Q x, T x, b x, ℓ x, rlk x, ct x)
  let encP := encProd encUnary (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat (encProd encKeySwitchKeyResidues encCtResidues)))))
  let step (q : ℕ × ℕ × ℕ × ℕ × ℕ × List (List ℕ × List ℕ) × (List ℕ × List ℕ))
      (acc : List ℕ × List ℕ) (a : ℤ) :=
    let (d', Q', T', b', ℓ', rlk', ct') := q
    ctAddResidues Q' (List.replicate d' 0,
      (valMinAbsResidue T' (a % (T' : ℤ)).toNat % (Q' : ℤ)).toNat :: List.replicate (d' - 1) 0)
      (mulRelinResidues d' Q' b' ℓ' rlk' ct' acc)
  have hfold := ComputableInPolyTime.foldlWith_inv (encP := encP) (encA := encIntBin)
    (encB := encCtResidues) (par := par)
    (list := fun x => if d x = 0 ∨ Q x = 0 then [] else (cs x).reverse.tail)
    (init := fun x => if d x = 0 ∨ Q x = 0 then ([], [])
      else (List.replicate (d x) 0,
        (valMinAbsResidue (T x) ((cs x).reverse.headD 0 % (T x : ℤ)).toNat % (Q x : ℤ)).toNat ::
          List.replicate (d x - 1) 0))
    (step := step) (by realize_ppt [par]) (by realize_ppt) (by realize_ppt) (by realize_ppt [step])
    (fun x acc => if d x = 0 ∨ Q x = 0 then acc = ([], []) else acc.1.length ≤ d x ∧
      acc.2.length ≤ d x ∧ (∀ r ∈ acc.1, r < Q x) ∧ (∀ r ∈ acc.2, r < Q x))
    (fun x => by
      by_cases h0 : d x = 0 ∨ Q x = 0
      · simp [h0]
      · obtain ⟨hd0, hQ0⟩ := not_or.mp h0
        simp only [h0, ↓reduceIte]
        exact ⟨by simp, by simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)],
          by simp [Nat.pos_of_ne_zero hQ0],
          fun _ hr => bgvConstBody_mem_lt (Nat.pos_of_ne_zero hQ0) hr⟩)
    (fun x _ _ ha hinv => by
      by_cases h0 : d x = 0 ∨ Q x = 0
      · simp [h0] at ha
      · simp only [h0, ↓reduceIte] at hinv ⊢
        exact ctAddResidues_bounds (d x) (Q x) (fun _ h => absurd h (not_or.mp h0).2) _ _
          ⟨by simp, by simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero (not_or.mp h0).1)]⟩)
    (size := fun x => 3 * (d x * (2 * (encNat (Q x)).length + 1)) + 1)
    (by growth_poly [(show PolyBounded (fun x => (enc x).length) d from by
      simpa [encUnary_apply] using hd.polyBounded_length), hQ.polyBounded_length])
    (fun x acc hinv => by
      split_ifs at hinv with h0
      · subst hinv
        simp [encCtResidues, encProd_apply]
      · exact encCtResidues_length_le_of_bounds (d x) (Q x) acc hinv)
  have heq : (fun x => bgvHornerCtResidues (d x) (Q x) (T x) (b x) (ℓ x) (rlk x) (ct x) (cs x)) =
      fun x => if d x = 0 ∨ Q x = 0 ∨ (cs x).reverse = []
        then (List.replicate (d x) 0, List.replicate (d x) 0)
        else (if d x = 0 ∨ Q x = 0 then [] else (cs x).reverse.tail).foldl (step (par x))
          (if d x = 0 ∨ Q x = 0 then ([], [])
            else (List.replicate (d x) 0,
              (valMinAbsResidue (T x) ((cs x).reverse.headD 0 % (T x : ℤ)).toNat %
                (Q x : ℤ)).toNat :: List.replicate (d x - 1) 0)) := funext fun x => by
    dsimp only [bgvHornerCtResidues]
    cases (cs x).reverse <;> by_cases h0 : d x = 0 ∨ Q x = 0 <;> simp [h0, step, par]
  rw [heq]
  realize_ppt

/-- `bgvDigitExtractWithResidues` is unconditionally computable in uniform polynomial time with
unary `d` and binary `p`, `Q`, `b`, `ℓ`, relinearization key, step list, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bgvDigitExtractWithResidues {α : Type} {enc : α ↪ List Bool}
    {d p Q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvDigitExtractWithResidues (d x) (p x) (Q x) (b x) (ℓ x) (rlk x)
        (steps x) (ct x))
      enc encCtResidues := by
  let ok0 (t l : List ℕ) := l.length ≤ t.length ∧ ∀ r ∈ l, r ∈ t ∨ r = 0
  let okQ (d' Q' : ℕ) (l : List ℕ) := l.length ≤ d' ∧ ∀ r ∈ l, r < Q'
  have hs0 (p' d' : ℕ) (l t : List ℕ) (ht : ok0 t l) : ok0 t (scaleResidues 0
      (if p' = 0 then 0 else 1) (subResidues 0 l (List.replicate d' 0))) :=
    ⟨by simpa [scaleResidues, subResidues] using (Nat.min_le_left _ _).trans ht.1, fun _ hr => by
      rcases List.mem_map.mp hr with ⟨_, hw, rfl⟩
      rcases List.mem_map.mp hw with ⟨⟨u, v⟩, h, rfl⟩
      by_cases hp0 : p' = 0 <;>
        simp [List.eq_of_mem_replicate (List.of_mem_zip h).2, hp0, ht.2 u (List.of_mem_zip h).1]⟩
  exact ComputableInPolyTime.foldlWith_inv (encA := encProd encNat (encList encIntBin))
    (encP := encProd encUnary (encProd encNat (encProd encNat (encProd encNat
      (encProd encNat encKeySwitchKeyResidues))))) (encB := encCtResidues)
    (par := fun x => (d x, p x, Q x, b x, ℓ x, rlk x)) (list := steps) (init := ct)
    (step := fun (d', p', Q', b', ℓ', rlk') acc (T', cs') =>
      bgvDivPlainResidues p' Q' (ctSubResidues Q' acc
        (bgvHornerCtResidues d' Q' T' b' ℓ' rlk' acc cs')))
    (by realize_ppt) hsteps hct (by realize_ppt)
    (fun x acc => if Q x = 0 then ok0 (ct x).1 acc.1 ∧ ok0 (ct x).2 acc.2
      else acc = ct x ∨ (okQ (d x) (Q x) acc.1 ∧ okQ (d x) (Q x) acc.2))
    (fun x => if h : Q x = 0 then (ite_eq_left h).symm ▸ ⟨⟨le_rfl, fun _ => Or.inl⟩,
      ⟨le_rfl, fun _ => Or.inl⟩⟩ else (ite_eq_right h).symm ▸ Or.inl rfl)
    (fun x acc s _ hinv => by
      have hdl := bgvHornerCtResidues_len (d := d x) (Q := Q x) (T := s.1) (b := b x) (ℓ := ℓ x)
        (rlk x) acc s.2
      by_cases h0 : Q x = 0
      · simp only [h0, ite_true, bgvDivPlainResidues, bgvHornerCtResidues, ctSubResidues] at hinv ⊢
        exact ⟨by simpa using hs0 (p x) (d x) acc.1 (ct x).1 hinv.1,
          by simpa using hs0 (p x) (d x) acc.2 (ct x).2 hinv.2⟩
      · have hb0 (l₁ l₂ : List ℕ) (hl₂ : l₂.length = d x) (c : ℕ) :
            okQ (d x) (Q x) (scaleResidues (Q x) c (subResidues (Q x) l₁ l₂)) :=
          ⟨by simp [scaleResidues, subResidues, hl₂], fun _ hr =>
            (List.mem_map.mp hr).choose_spec.2 ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero h0)⟩
        simpa [h0] using Or.inr ⟨hb0 _ _ hdl.1 _, hb0 _ _ hdl.2 _⟩)
    (size := fun x => 3 * ((encCtResidues (ct x)).length * (2 * ((encCtResidues (ct x)).length +
      1) + 1)) + 3 * (d x * (2 * (encNat (Q x)).length + 1)) + (encCtResidues (ct x)).length + 2)
    (by growth_poly [show PolyBounded (fun x => (enc x).length) d from by simpa [encUnary_apply]
      using hd.polyBounded_length, hQ.polyBounded_length, hct.polyBounded_length])
    (fun x acc hinv => by
      split_ifs at hinv
      · have hE (l t : List ℕ) (ht : (encList encNat t).length ≤ (encCtResidues (ct x)).length)
            (hl : l.length ≤ (encCtResidues (ct x)).length) (h : ok0 t l) :=
          length_encList_le_mul encNat hl fun r hr => (h.2 r hr).elim
            (fun hm => ((length_le_encList_of_mem encNat hm).trans ht).trans (Nat.le_succ _))
            fun h0 => by simp [h0]
        have hsum := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (hE _ _ (by enc_len [encCtResidues]) (hinv.1.1.trans
            ((length_le_length_encList encNat _).trans (by enc_len [encCtResidues]))) hinv.1)) 1)
          (hE _ _ (by enc_len [encCtResidues]) (hinv.2.1.trans
            ((length_le_length_encList encNat _).trans (by enc_len [encCtResidues]))) hinv.2)
        rw [Nat.succ_eq_add_one] at hsum
        set M := (encCtResidues (ct x)).length * (2 * ((encCtResidues (ct x)).length + 1) + 1)
        exact (show (encCtResidues acc).length ≤ 2 * (encList encNat acc.1).length + 1 +
          (encList encNat acc.2).length by simp [encCtResidues, encProd_apply,
            List.length_append, length_delimit]).trans (hsum.trans (by omega))
      · exact hinv.elim (fun h => h ▸ by omega) fun h => (encCtResidues_length_le_of_bounds
          (d x) (Q x) acc ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩).trans (by omega))

/-- `bgvHomLinearPhaseResidues` is unconditionally computable in uniform polynomial time with unary
`d` and binary `Q`, `T`, `i`, bootstrapping keys, `a`, and `bVal`. -/
@[fun_prop]
theorem computableInPolyTime_bgvHomLinearPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d Q T i : α → ℕ} {bk : α → List (List ℕ × List ℕ)}
    {a : α → List ℤ} {bVal : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hQ : ComputableInPolyTime Q enc encNat)
    (hT : ComputableInPolyTime T enc encNat) (hi : ComputableInPolyTime i enc encNat)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encIntBin))
    (hbVal : ComputableInPolyTime bVal enc encNat) :
    ComputableInPolyTime
      (fun x => bgvHomLinearPhaseResidues (d x) (Q x) (T x) (i x) (bk x) (a x) (bVal x))
      enc encCtResidues := by
  have hadd (ls : α → List (List ℕ)) (init : α → List ℕ)
      (hls : ComputableInPolyTime ls enc (encList (encList encNat)))
      (hi0 : ComputableInPolyTime init enc (encList encNat))
      (hlen : ∀ x, (init x).length = d x) (hbd : ∀ x r, r ∈ init x → Q x ≠ 0 → r < Q x) :
      ComputableInPolyTime (fun x => (ls x).foldl (addResidues (Q x)) (init x))
        enc (encList encNat) :=
    (computableInPolyTime_foldl_addResidues hd hQ (by realize_ppt :
        ComputableInPolyTime (fun x => init x :: ls x) enc (encList (encList encNat)))).of_enc_eq
      fun x => congrArg (encList encNat) <| by
        rw [List.foldl_cons]
        refine congrArg (fun z => (ls x).foldl (addResidues (Q x)) z)
          (List.ext_getElem (by simp [addResidues, hlen x]) fun k hk' _ => ?_)
        have hkd : k < d x := by simpa [addResidues, hlen x] using hk'
        simp only [addResidues, List.getElem_map, List.getElem_zip, List.getElem_replicate,
          zero_add]
        by_cases hqz : Q x = 0
        · simp [hqz]
        · exact (Nat.mod_eq_of_lt (hbd x _ (List.getElem_mem (hlen x ▸ hkd)) hqz)).symm
  let rowFn (x : α) := ((a x).take (min (i x + 1) (a x).length)).reverse ++
    (((a x).drop (min (i x + 1) (a x).length)).reverse.map (-·))
  let termsFn (x : α) := ((rowFn x).zip (bk x)).map fun (aInt, bkj) =>
    ctScalarMulResidues (Q x) (-(valMinAbsResidue (T x) (aInt % (T x : ℤ)).toNat)) bkj
  have hmin : ComputableInPolyTime (fun x => min (i x + 1) (a x).length) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' (by realize_ppt) (by realize_ppt)).of_enc_eq
      fun x => congrArg encUnary (Nat.min_comm _ _)
  have hrow : ComputableInPolyTime rowFn enc (encList encIntBin) :=
    (ComputableInPolyTime.listAppend encIntBin).comp
      ((by realize_ppt : ComputableInPolyTime (fun x =>
          ((a x).take (min (i x + 1) (a x).length)).reverse) enc (encList encIntBin)).prod
        (ComputableInPolyTime.mapWith (ComputableInPolyTime.intBin_neg.comp
          (ComputableInPolyTime.snd enc encIntBin)) ComputableInPolyTime.id' (by realize_ppt)))
  have hterms : ComputableInPolyTime termsFn enc (encList encCtResidues) := by
    have hf := ComputableInPolyTime.fst enc (encProd encIntBin encCtResidues)
    have hp := ComputableInPolyTime.snd enc (encProd encIntBin encCtResidues)
    exact ComputableInPolyTime.mapWith (computableInPolyTime_ctScalarMulResidues (hQ.comp hf)
      (ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.valMinAbsResidue (hT.comp hf)
        (ComputableInPolyTime.intBin_emodNat' ((ComputableInPolyTime.fst _ _).comp hp)
          (hT.comp hf)))) ((ComputableInPolyTime.snd _ _).comp hp))
      ComputableInPolyTime.id' (by realize_ppt)
  have hinitB : ComputableInPolyTime (fun x => if d x = 0 then []
      else (valMinAbsResidue (T x) (bVal x) % (Q x : ℤ)).toNat :: List.replicate (d x - 1) 0)
      enc (encList encNat) :=
    ((by realize_ppt : ComputableInPolyTime (fun x => decide (d x = 0)) enc encBool).ite'
      (ComputableInPolyTime.const []) ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.valMinAbsResidue hT hbVal)
          hQ).prod (by realize_ppt : ComputableInPolyTime (fun x => List.replicate (d x - 1) 0)
            enc (encList encNat))))).of_enc_eq fun x => by by_cases h : d x = 0 <;> simp [h]
  exact (hadd _ _ ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hterms)
      (by realize_ppt) (fun _ => by simp)
      (fun x _ hr hqz => by simp [List.eq_of_mem_replicate hr, Nat.pos_of_ne_zero hqz])).prod
    (hadd _ _ ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hterms) hinitB
      (fun x => if h : d x = 0 then by simp [h]
        else by simp [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)])
      (fun x _ hr hqz => by
        by_cases h : d x = 0
        · simp [h] at hr
        · exact bgvConstBody_mem_lt (Nat.pos_of_ne_zero hqz) (by simpa [h] using hr)))

/-- `bgvPackedHomPhaseResidues` is unconditionally computable in uniform polynomial time with unary
`d` and binary `Q`, `T`, bootstrapping ciphertext, and integer polynomials `a`, `bPoly`. -/
@[fun_prop]
theorem computableInPolyTime_bgvPackedHomPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d Q T : α → ℕ} {bkS : α → List ℕ × List ℕ} {a bPoly : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hQ : ComputableInPolyTime Q enc encNat)
    (hT : ComputableInPolyTime T enc encNat) (hbkS : ComputableInPolyTime bkS enc encCtResidues)
    (ha : ComputableInPolyTime a enc (encList encIntBin))
    (hbPoly : ComputableInPolyTime bPoly enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => bgvPackedHomPhaseResidues (d x) (Q x) (T x) (bkS x) (a x) (bPoly x))
      enc encCtResidues := by
  realize_ppt [bgvPackedHomPhaseResidues]

/-- `bgvBootstrapCoeffWithResidues` is unconditionally computable in uniform polynomial time with
unary `d` and binary `p`, `Q`, `T_e`, `b`, `ℓ`, `q₀`, `i`, keys, step list, and integer
polynomials. -/
@[fun_prop]
theorem computableInPolyTime_bgvBootstrapCoeffWithResidues {α : Type} {enc : α ↪ List Bool}
    {d p Q T_e b ℓ q₀ i : α → ℕ} {rlk bk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {aMs bMs aSc bSc : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hTe : ComputableInPolyTime T_e enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hq₀ : ComputableInPolyTime q₀ enc encNat) (hi : ComputableInPolyTime i enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (haMs : ComputableInPolyTime aMs enc (encList encIntBin))
    (hbMs : ComputableInPolyTime bMs enc (encList encIntBin))
    (haSc : ComputableInPolyTime aSc enc (encList encIntBin))
    (hbSc : ComputableInPolyTime bSc enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => bgvBootstrapCoeffWithResidues (d x) (p x) (Q x) (T_e x) (b x) (ℓ x) (q₀ x)
        (i x) (rlk x) (bk x) (steps x) (aMs x) (bMs x) (aSc x) (bSc x))
      enc encCtResidues := by
  have hbMsI := ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0 hbMs hi
  have hbScI := ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0 hbSc hi
  realize_ppt [bgvBootstrapCoeffWithResidues]

/-- `bgvBootstrapWithResidues` is unconditionally computable in uniform polynomial time with unary
`d` and binary `p`, `Q`, `T_e`, `b`, `ℓ`, `q_in`, `q₀`, keys, step list, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bgvBootstrapWithResidues {α : Type} {enc : α ↪ List Bool}
    {d p Q T_e b ℓ q_in q₀ : α → ℕ} {rlk bk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {ctIn : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hTe : ComputableInPolyTime T_e enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hqIn : ComputableInPolyTime q_in enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hctIn : ComputableInPolyTime ctIn enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvBootstrapWithResidues (d x) (p x) (Q x) (T_e x) (b x) (ℓ x) (q_in x) (q₀ x)
        (rlk x) (bk x) (steps x) (ctIn x))
      enc encCtResidues := by
  let pR (x : α) := p x ^ (steps x).length
  let rs (x : α) (xs : List ℤ) :=
    xs.map fun z => (2 * (pR x : ℤ) * z + (q₀ x : ℤ)) / (2 * (q₀ x : ℤ))
  let ctMs (x : α) := bgvModSwitchResidues (T_e x) (q_in x) (q₀ x) (ctIn x)
  let aMs (x : α) := (ctMs x).1.map (valMinAbsResidue (q₀ x))
  let bMs (x : α) := (ctMs x).2.map (valMinAbsResidue (q₀ x))
  let terms (x : α) := (List.range (d x)).map fun i =>
    ctMonomialMulResidues (d x) (Q x) i
      (bgvBootstrapCoeffWithResidues (d x) (p x) (Q x) (T_e x) (b x) (ℓ x) (q₀ x) i
        (rlk x) (bk x) (steps x) (aMs x) (bMs x) (rs x (aMs x)) (rs x (bMs x)))
  have hctMs : ComputableInPolyTime ctMs enc encCtResidues := by realize_ppt [ctMs]
  have hms {f : α → List ℕ} (hf : ComputableInPolyTime f enc (encList encNat)) :
      ComputableInPolyTime (fun x => (f x).map (valMinAbsResidue (q₀ x))) enc
        (encList encIntBin) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.valMinAbsResidue (hq₀.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat))
      ComputableInPolyTime.id' hf
  have haMs : ComputableInPolyTime aMs enc (encList encIntBin) := hms (by realize_ppt)
  have hbMs : ComputableInPolyTime bMs enc (encList encIntBin) := hms (by realize_ppt)
  have hrs {xs : α → List ℤ} (hxs : ComputableInPolyTime xs enc (encList encIntBin)) :
      ComputableInPolyTime (fun x => rs x (xs x)) enc (encList encIntBin) := by
    have hpR : ComputableInPolyTime pR enc encNat := by realize_ppt [pR]
    exact ComputableInPolyTime.mapWith
      (by realize_ppt : ComputableInPolyTime
        (fun p : α × ℤ => (2 * (pR p.1 : ℤ) * p.2 + (q₀ p.1 : ℤ)) / (2 * (q₀ p.1 : ℤ)))
        (encProd enc encIntBin) encIntBin)
      ComputableInPolyTime.id' hxs
  have hterms : ComputableInPolyTime terms enc (encList encCtResidues) := by
    have hfst := ComputableInPolyTime.fst enc encUnary
    have hiI : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
    have hcoeff := computableInPolyTime_bgvBootstrapCoeffWithResidues
      (hd.comp hfst) (hp.comp hfst) (hQ.comp hfst) (hTe.comp hfst) (hb.comp hfst)
      (hℓ.comp hfst) (hq₀.comp hfst) hiI (hrlk.comp hfst) (hbk.comp hfst)
      (hsteps.comp hfst) (haMs.comp hfst) (hbMs.comp hfst)
      ((hrs haMs).comp hfst) ((hrs hbMs).comp hfst)
    exact ComputableInPolyTime.mapWith
      (computableInPolyTime_ctMonomialMulResidues (hd.comp hfst) (hQ.comp hfst) hiI hcoeff)
      ComputableInPolyTime.id' (by realize_ppt)
  exact (computableInPolyTime_foldl_addResidues hd hQ
      ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hterms)).prod
    (computableInPolyTime_foldl_addResidues hd hQ
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hterms))

/-- `bgvPackedBootstrapWithResidues` is unconditionally computable in uniform polynomial time with
unary `d` and binary `p`, `Q`, `T_e`, `b`, `ℓ`, `q_in`, `q₀`, keys, diagonals, step list, and
ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bgvPackedBootstrapWithResidues {α : Type} {enc : α ↪ List Bool}
    {d p Q T_e b ℓ q_in q₀ : α → ℕ}
    {keys : α → PackedBootstrapKeysResidues} {diags : α → PackedBootstrapDiagsResidues}
    {steps : α → List (ℕ × List ℤ)} {ctIn : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hTe : ComputableInPolyTime T_e enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hqIn : ComputableInPolyTime q_in enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encPackedBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encPackedBootstrapDiagsResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hctIn : ComputableInPolyTime ctIn enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvPackedBootstrapWithResidues (d x) (p x) (Q x) (T_e x) (b x) (ℓ x)
        (q_in x) (q₀ x) (keys x) (diags x) (steps x) (ctIn x))
      enc encCtResidues := by
  realize_ppt [bgvPackedBootstrapWithResidues]

/-- `bgvBootstrapDecryptResidues` is unconditionally computable in uniform polynomial time with
unary `d` and binary `p`, `Q`, `T_e`, `b`, `ℓ`, `q_in`, `q₀`, keys, step list, secret, and
ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bgvBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d p Q T_e b ℓ q_in q₀ : α → ℕ} {rlk bk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {sOut : α → List ℕ} {ctIn : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hTe : ComputableInPolyTime T_e enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hqIn : ComputableInPolyTime q_in enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (hctIn : ComputableInPolyTime ctIn enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvBootstrapDecryptResidues (d x) (p x) (Q x) (T_e x) (b x) (ℓ x) (q_in x) (q₀ x)
        (rlk x) (bk x) (steps x) (sOut x) (ctIn x))
      enc (encList encNat) := by
  realize_ppt [bgvBootstrapDecryptResidues]

/-- `bgvPackedBootstrapDecryptResidues` is unconditionally computable in uniform polynomial time
with unary `d` and binary `p`, `Q`, `T_e`, `b`, `ℓ`, `q_in`, `q₀`, keys, diagonals, step list,
secret, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bgvPackedBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d p Q T_e b ℓ q_in q₀ : α → ℕ}
    {keys : α → PackedBootstrapKeysResidues} {diags : α → PackedBootstrapDiagsResidues}
    {steps : α → List (ℕ × List ℤ)} {sOut : α → List ℕ} {ctIn : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hTe : ComputableInPolyTime T_e enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hqIn : ComputableInPolyTime q_in enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encPackedBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encPackedBootstrapDiagsResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hsOut : ComputableInPolyTime sOut enc (encList encNat))
    (hctIn : ComputableInPolyTime ctIn enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvPackedBootstrapDecryptResidues (d x) (p x) (Q x) (T_e x) (b x) (ℓ x)
        (q_in x) (q₀ x) (keys x) (diags x) (steps x) (sOut x) (ctIn x))
      enc (encList encNat) := by
  realize_ppt [bgvPackedBootstrapDecryptResidues]

/-! ### 2. Closed Nonzero, Boundary, and Guard-Separation Witnesses -/

private theorem witStep_eq :
    digitExtractLiftSteps (fun _ => (2 - Polynomial.X : Polynomial ℤ)) 3 1 1 =
      [(9, [2, -1])] := by
  have hdeg : (2 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by
    simp [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
  rw [digitExtractLiftSteps, digitExtractLiftSteps]
  simp only [hdeg, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.reduceAdd, Nat.reducePow]
  change [(9, [(2 - Polynomial.X : Polynomial ℤ).coeff 0,
    (2 - Polynomial.X : Polynomial ℤ).coeff 1])] = [(9, [2, -1])]
  rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl]
  norm_num [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]

private abbrev witZ17 (a b : ℕ) : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![a, b]
private abbrev witRlk17 : KeySwitchKey 2 17 2 :=
  ⟨![⟨witZ17 1 2, witZ17 4 3⟩, ⟨witZ17 2 1, witZ17 5 6⟩]⟩
private abbrev witBk17 : Fin 2 → Ciphertext 2 17 :=
  ![⟨witZ17 1 0, witZ17 2 3⟩, ⟨witZ17 0 1, witZ17 4 5⟩]
private abbrev witCt17 : Ciphertext 2 17 := ⟨witZ17 3 5, witZ17 7 11⟩
private abbrev witCt10 : Ciphertext 2 10 :=
  ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![5, 1]⟩
private abbrev witSOut17 : Negacyclic (ZMod 17) 2 := witZ17 1 16
private theorem witDiags_m1_eq {h1 : 1 ≤ 1} {hodd : Odd 5} {hζ : (2 : ZMod 5) ^ (2 ^ 1) = -1}
    (r : ℕ) (hr : r = 0 ∨ r = 1) :
    packedBootstrapDiagsOfParams h1 hodd (2 : ZMod 5) hζ 1 r 1 1 =
      ⟨[[[2, -2]]], [[[if r = 0 then 1 else 11, if r = 0 then 1 else 11]]],
       [[[2, 2]]], [[[-1, -1]]]⟩ := by
  have hf : ∀ p : Fin 2 × Fin (2 ^ 1 / 2),
      SlotBatching.slotIndexEquiv h1 p = if p.1 = 0 then 0 else 1 :=
    fun ⟨a, c⟩ => Fin.ext <| by
      rw [SlotBatching.slotIndexEquiv_apply, SlotBatching.slotIndex_val]
      fin_cases a <;> fin_cases c <;> decide
  have hsi : ∀ j : Fin 2, (SlotBatching.slotIndexEquiv h1).symm j =
      if j = 0 then (0, ⟨0, by omega⟩) else (1, ⟨0, by omega⟩) :=
    fun j => (Equiv.symm_apply_eq _).mpr <| by fin_cases j <;> simp [hf]
  rcases hr with rfl | rfl <;>
    (simp only [packedBootstrapDiagsOfParams, packedBootstrapDiagsResidues, primePowerDiagPoly,
      primePowerBatchEquiv_symm_apply, slotBlockMat, Matrix.of_apply, hf, hsi, List.ofFn_succ,
      List.ofFn_zero, List.cons.injEq, and_true, henselLiftRoot, twoPowInvMod,
      PackedBootstrapDiagsResidues.mk.injEq, negacyclicInvEvalRing, negacyclicInvEvalMat,
      negacyclicEvalMat, centerLiftPoly, materializePoly, pow_one, ↓reduceIte, one_ne_zero]
     decide +kernel)

private abbrev witDiags (e r n₁ n₂ : ℕ) : PackedBootstrapDiagsResidues :=
  packedBootstrapDiagsOfParams (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5) (by decide)
    e r n₁ n₂

-- W1: `bgvDivPlainResidues` is pinned to exact numerical literals; the remaining seven active
-- unpacked operations are linked via `*_eq` and witnessed nonzero via `decide +kernel`.
private example :
    let zi (a b : ℤ) : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![a, b]
    let a := zi 2 (-1)
    let b := zi 3 4
    let lp : ℕ → Polynomial ℤ := fun _ => 2 - Polynomial.X
    let rL := kskResidues witRlk17
    let bL := List.ofFn fun j => ctResidues (witBk17 j)
    let cL := ctResidues witCt17
    let sL := polyResidues witSOut17.coeffs
    let c10L := ctResidues witCt10
    bgvDivPlainResidues 3 17 cL = ctResidues (bgvDivPlain 3 17 witCt17) ∧
    bgvHornerCtResidues 2 17 9 2 2 rL cL [2, -1] =
      ctResidues (bgvHornerCt 9 2 2 witRlk17 witCt17 [2, -1]) ∧
    bgvDigitExtractWithResidues 2 3 17 2 2 rL [(9, [2, -1])] cL =
      ctResidues (bgvDigitExtractWith lp 3 1 2 2 witRlk17 1 witCt17) ∧
    bgvHomLinearPhaseResidues 2 17 9 1 bL (List.ofFn a.coeffs) (4 : ZMod 9).val =
      ctResidues (bgvHomLinearPhase 9 witBk17 a (4 : ZMod 9) 1) ∧
    bgvPackedHomPhaseResidues 2 17 9 cL (List.ofFn a.coeffs) (List.ofFn b.coeffs) =
      ctResidues (bgvPackedHomPhase 9 witCt17 a b) ∧
    bgvBootstrapCoeffWithResidues 2 3 17 3 2 2 7 0 rL bL [(9, [2, -1])]
      (List.ofFn (zi 1 2).coeffs) (List.ofFn (zi 3 4).coeffs)
      (List.ofFn (zi 2 1).coeffs) (List.ofFn (zi 4 3).coeffs) =
      ctResidues (bgvBootstrapCoeffWith lp 3 1 1 2 2 7 witRlk17 witBk17
        (zi 1 2) (zi 3 4) (zi 2 1) (zi 4 3) 0) ∧
    bgvBootstrapWithResidues 2 3 17 3 2 2 10 7 rL bL [(9, [2, -1])] c10L =
      ctResidues (bgvBootstrapWith lp (q₀ := 7) 3 1 1 2 2 witRlk17 witBk17 witCt10) ∧
    bgvBootstrapDecryptResidues 2 3 17 3 2 2 10 7 rL bL [(9, [2, -1])] sL c10L =
      polyResidues (decrypt (3 ^ 1) witSOut17
        (bgvBootstrapWith lp (q₀ := 7) 3 1 1 2 2 witRlk17 witBk17 witCt10)).coeffs ∧
    bgvDivPlainResidues 3 17 ([3, 5], [7, 11]) = ([1, 13], [8, 15]) ∧
    bgvHornerCtResidues 2 17 9 2 2 rL cL [2, -1] ≠ ([0, 0], [0, 0]) ∧
    bgvDigitExtractWithResidues 2 3 17 2 2 rL [(9, [2, -1])] cL ≠ ([0, 0], [0, 0]) ∧
    bgvHomLinearPhaseResidues 2 17 9 1 bL [2, -1] 4 ≠ ([0, 0], [0, 0]) ∧
    bgvPackedHomPhaseResidues 2 17 9 cL [2, -1] [3, 4] ≠ ([0, 0], [0, 0]) ∧
    bgvBootstrapCoeffWithResidues 2 3 17 3 2 2 7 0 rL bL [(9, [2, -1])]
      [1, 2] [3, 4] [2, 1] [4, 3] ≠ ([0, 0], [0, 0]) ∧
    bgvBootstrapWithResidues 2 3 17 3 2 2 10 7 rL bL [(9, [2, -1])] c10L ≠ ([0, 0], [0, 0]) ∧
    bgvBootstrapDecryptResidues 2 3 17 3 2 2 10 7 rL bL [(9, [2, -1])] sL c10L ≠ [0, 0] := by
  intro zi a b lp rL bL cL sL c10L
  refine ⟨bgvDivPlainResidues_eq witCt17,
    bgvHornerCtResidues_eq witRlk17 witCt17 [2, -1] (fun _ _ _ => by decide)
      (fun _ _ _ => by decide),
    by simpa [lp, rL, cL, witStep_eq] using (bgvDigitExtractWithResidues_eq lp witRlk17 1 witCt17
      (e := 1) (p := 3) (b := 2) (fun _ _ _ => by decide)),
    bgvHomLinearPhaseResidues_eq witBk17 a (4 : ZMod 9) 1 (fun _ => by decide) (fun _ => by decide),
    bgvPackedHomPhaseResidues_eq witCt17 a b (fun _ _ => by decide) (fun _ _ => by decide),
    by simpa [lp, rL, bL, witStep_eq] using (bgvBootstrapCoeffWithResidues_eq lp (p := 3) (e := 1)
      (r := 1) (b := 2) (q₀ := 7) witRlk17 witBk17 (zi 1 2) (zi 3 4) (zi 2 1) (zi 4 3) 0
      (fun _ _ => by decide) (fun _ => by decide)),
    by simpa [lp, rL, bL, c10L, witStep_eq] using (bgvBootstrapWithResidues_eq lp (p := 3) (e := 1)
      (r := 1) (b := 2) (q₀ := 7) witRlk17 witBk17 witCt10 (fun _ _ _ _ _ => by decide)
      (fun _ _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ _ _ => by decide)),
    by simpa [lp, rL, bL, sL, c10L, witStep_eq] using (bgvBootstrapDecryptResidues_eq lp (p := 3)
      (e := 1) (r := 1) (b := 2) (q₀ := 7) witRlk17 witBk17 witSOut17 witCt10
      (fun _ _ _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ _ _ _ => by decide)
      (fun _ _ _ => by decide)),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

-- W2: active packed SIMD bootstrap + decrypt (`m = 1, p = 5, ζ₀ = 2, ζ₀^2 = -1`, genuine
-- `primePowerDiagPoly`) linked via `*_eq` and nonzero-pinned via `decide +kernel`, plus a nonempty
-- `steps = [(9, [2, -1])]` packed evaluation witness.
private example :
    let keys := packedBootstrapKeysResidues (n₁ := 1) (n₂ := 1) witRlk17 (fun _ => witRlk17)
      (fun _ => witRlk17) witRlk17 (witBk17 0)
    let diags := witDiags 1 0 1 1
    let sL := polyResidues (witZ17 1 1).coeffs
    let c10L := ctResidues witCt10
    let lp : ℕ → Polynomial ℤ := fun _ => 2 - Polynomial.X
    let synD : PackedBootstrapDiagsResidues := ⟨[[[1, 0]]], [[[0, 1]]], [[[1, 0]]], [[[0, 1]]]⟩
    bgvPackedBootstrapWithResidues 2 5 17 5 2 2 10 7 keys diags [] c10L =
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 7) (by omega : 1 ≤ 1) (by decide : Odd 5)
        (2 : ZMod 5) (by decide) 1 0 1 1 2 2 witRlk17 (fun _ => witRlk17) (fun _ => witRlk17)
        witRlk17 (witBk17 0) witCt10) ∧
    bgvPackedBootstrapDecryptResidues 2 5 17 5 2 2 10 7 keys diags [] sL c10L =
      polyResidues (decrypt (5 ^ 1) (witZ17 1 1) (bgvPackedBootstrapWith lp (q₀ := 7)
        (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5) (by decide) 1 0 1 1 2 2
        witRlk17 (fun _ => witRlk17) (fun _ => witRlk17) witRlk17 (witBk17 0) witCt10)).coeffs ∧
    bgvPackedBootstrapWithResidues 2 5 17 5 2 2 10 7 keys diags [] c10L ≠ ([0, 0], [0, 0]) ∧
    bgvPackedBootstrapDecryptResidues 2 5 17 5 2 2 10 7 keys diags [] sL c10L ≠ [0, 0] ∧
    bgvPackedBootstrapWithResidues 2 3 17 3 2 2 10 7 keys synD [(9, [2, -1])] c10L ≠
      ([0, 0], [0, 0]) := by
  intro keys diags sL c10L lp synD
  have hdiags : diags = ⟨[[[2, -2]]], [[[1, 1]]], [[[2, 2]]], [[[-1, -1]]]⟩ :=
    witDiags_m1_eq 0 (Or.inl rfl)
  have hkeys : keys = ⟨[([1, 2], [4, 3]), ([2, 1], [5, 6])],
      [[([1, 2], [4, 3]), ([2, 1], [5, 6])]], [[([1, 2], [4, 3]), ([2, 1], [5, 6])]],
      [([1, 2], [4, 3]), ([2, 1], [5, 6])], ([1, 0], [2, 3])⟩ := by
    simp only [keys, packedBootstrapKeysResidues, kskFamilyResidues, kskResidues, ctResidues,
      polyResidues, witBk17, List.ofFn_succ, List.ofFn_zero,
      PackedBootstrapKeysResidues.mk.injEq]
    decide +kernel
  have hc10 : c10L = ([2, 3], [5, 1]) := by decide +kernel
  have hs : sL = [1, 1] := by decide +kernel
  have hst0 : digitExtractLiftSteps lp 5 1 0 = [] := rfl
  refine ⟨by rw [← hst0]
             exact bgvPackedBootstrapWithResidues_eq lp (q₀ := 7)
               (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5) (by decide) 1 0 1 1 2 2
               witRlk17 (fun _ => witRlk17) (fun _ => witRlk17) witRlk17 (witBk17 0) witCt10
               (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ => by decide),
    by rw [← hst0]
       exact bgvPackedBootstrapDecryptResidues_eq lp (q₀ := 7)
         (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5) (by decide) 1 0 1 1 2 2
         witRlk17 (fun _ => witRlk17) (fun _ => witRlk17) witRlk17 (witBk17 0) (witZ17 1 1)
         witCt10 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ => by decide),
    by rw [hdiags, hkeys, hc10]
       decide +kernel,
    by rw [hdiags, hkeys, hc10, hs]
       decide +kernel,
    by rw [hkeys, hc10]
       decide +kernel⟩

-- W3: boundary witnesses (`d = 0`, `Q = 0`, `Q = 1`, `p = 0`, `p = 1`, `T = 1`, `q_in = 1`,
-- `q₀ = 1`, `steps = []`, `cs = []`, non-coprime `bgvDivPlain 2 6`).
private example :
    let ct1 : Ciphertext 1 6 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let rlk1 : KeySwitchKey 1 1 0 := ⟨Fin.elim0⟩
    let bk1 : Fin 1 → Ciphertext 1 1 := fun _ => 0
    let lp : ℕ → Polynomial ℤ := fun _ => 1
    let e0 : KeySwitchKey 1 0 0 := ⟨Fin.elim0⟩
    let e17 : KeySwitchKey 1 17 0 := ⟨Fin.elim0⟩
    bgvDivPlainResidues 2 0 ([], []) = ([], []) ∧
    bgvDivPlainResidues 1 0 ([3], [5]) = ([3], [5]) ∧
    bgvDivPlainResidues 2 0 ([3], [5]) = ([3], [5]) ∧
    bgvDivPlainResidues 3 1 ([0], [0]) = ([0], [0]) ∧
    bgvDivPlainResidues 2 6 (ctResidues ct1) = ctResidues (bgvDivPlain 2 6 ct1) ∧
    bgvHornerCtResidues 0 0 0 0 0 [] ([], []) [] = ([], []) ∧
    bgvHornerCtResidues 1 0 1 0 0 [] ([0], [0]) [3, 5] = ([0], [0]) ∧
    bgvHornerCtResidues 1 1 0 0 0 (kskResidues rlk1) ([0], [0]) [-1] =
      ctResidues (bgvHornerCt 0 0 0 rlk1 0 [-1]) ∧
    bgvDigitExtractWithResidues 1 2 0 0 0 [] [] ([1], [2]) = ([1], [2]) ∧
    bgvDigitExtractWithResidues 1 1 0 0 0 (kskResidues e0)
      (digitExtractLiftSteps lp 1 1 1) (ctResidues (⟨0, 0⟩ : Ciphertext 1 0)) =
      ctResidues (bgvDigitExtractWith lp 1 1 0 0 e0 1 (⟨0, 0⟩ : Ciphertext 1 0)) ∧
    bgvDigitExtractWithResidues 1 0 17 0 0 (kskResidues e17)
      (digitExtractLiftSteps lp 0 1 1) (ctResidues (⟨0, 0⟩ : Ciphertext 1 17)) =
      ctResidues (bgvDigitExtractWith lp 0 1 0 0 e17 1 (⟨0, 0⟩ : Ciphertext 1 17)) ∧
    bgvHomLinearPhaseResidues 0 0 0 0 [] [] 0 = ([], []) ∧
    bgvPackedHomPhaseResidues 0 0 0 ([], []) [] [] = ([], []) ∧
    bgvBootstrapWithResidues 1 3 1 3 0 0 0 0 (kskResidues rlk1) [ctResidues (bk1 0)]
      (digitExtractLiftSteps lp 3 1 0) ([0], [0]) =
      ctResidues (bgvBootstrapWith lp (q₀ := 0) 3 1 0 0 0 rlk1 bk1 (0 : Ciphertext 1 0)) ∧
    bgvBootstrapWithResidues 1 3 0 3 0 0 1 7 [] [([0], [0])] [] ([0], [0]) = ([0], [0]) ∧
    bgvBootstrapWithResidues 1 3 17 3 0 0 10 1 (kskResidues e17)
      [ctResidues (0 : Ciphertext 1 17)] (digitExtractLiftSteps lp 3 1 0)
      (ctResidues (0 : Ciphertext 1 10)) =
      ctResidues (bgvBootstrapWith lp (q₀ := 1) 3 1 0 0 0 e17 (fun _ => 0)
        (0 : Ciphertext 1 10)) := by
  intro ct1 rlk1 bk1 lp e0 e17
  refine ⟨by decide, by decide, by decide, by decide, bgvDivPlainResidues_eq ct1, by decide,
    by decide, bgvHornerCtResidues_eq rlk1 0 [-1] (fun _ _ h => absurd rfl h)
      (fun _ _ _ => by omega),
    by decide, bgvDigitExtractWithResidues_eq lp e0 1 0 (fun _ _ h => absurd h (by omega)),
    bgvDigitExtractWithResidues_eq lp e17 1 0 (fun _ _ _ => by omega),
    by decide, by decide,
    by
      have h := bgvBootstrapWithResidues_eq lp (p := 3) (e := 1) (r := 0) (b := 0) (q₀ := 0)
        rlk1 bk1 (0 : Ciphertext 1 0) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ _ _ => by omega)
      rw [show digitExtractLiftSteps lp 3 1 0 = [] from rfl,
        show (List.ofFn fun j => ctResidues (bk1 j)) = [ctResidues (bk1 0)] by
          simp [List.ofFn_succ],
        show ctResidues (0 : Ciphertext 1 0) = ([0], [0]) by decide] at h
      exact h,
    by decide,
    by
      have h := bgvBootstrapWithResidues_eq lp (p := 3) (e := 1) (r := 0) (b := 0) (q₀ := 1)
        e17 (fun _ => 0) (0 : Ciphertext 1 10) (fun _ _ _ _ h => absurd rfl h)
        (fun _ _ _ h => absurd rfl h) (fun _ _ _ _ => by omega) (fun _ _ _ => by omega)
      rw [show (List.ofFn fun _ : Fin 1 => ctResidues (0 : Ciphertext 1 17)) =
        [ctResidues (0 : Ciphertext 1 17)] by simp [List.ofFn_succ]] at h
      exact h⟩

-- W3b: packed `n₁ = 0` and `n₂ = 0` boundary witnesses at `Q = 0, q_in = 1, r = 1`.
private example :
    let lp : ℕ → Polynomial ℤ := fun _ => 1
    let e0 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let kf0 : Fin 0 → KeySwitchKey 2 0 0 := Fin.elim0
    let kf1 : Fin 1 → KeySwitchKey 2 0 0 := fun _ => e0
    let ks01 := packedBootstrapKeysResidues e0 kf0 kf1 e0 (0 : Ciphertext 2 0)
    let ks10 := packedBootstrapKeysResidues e0 kf1 kf0 e0 (0 : Ciphertext 2 0)
    bgvPackedBootstrapWithResidues 2 5 0 5 0 0 1 7 ks01 (witDiags 1 1 0 1)
      (digitExtractLiftSteps lp 5 1 1) (ctResidues (0 : Ciphertext 2 1)) =
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 7) (by omega : 1 ≤ 1) (by decide : Odd 5)
        (2 : ZMod 5) (by decide) 1 1 0 1 0 0 e0 kf0 kf1 e0 0 (0 : Ciphertext 2 1)) ∧
    bgvPackedBootstrapWithResidues 2 5 0 5 0 0 1 7 ks10 (witDiags 1 1 1 0)
      (digitExtractLiftSteps lp 5 1 1) (ctResidues (0 : Ciphertext 2 1)) =
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 7) (by omega : 1 ≤ 1) (by decide : Odd 5)
        (2 : ZMod 5) (by decide) 1 1 1 0 0 0 e0 kf1 kf0 e0 0 (0 : Ciphertext 2 1)) :=
  ⟨bgvPackedBootstrapWithResidues_eq _ (q₀ := 7) (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) (by decide) 1 1 0 1 0 0 _ _ _ _ 0 (0 : Ciphertext 2 1)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ h => by simp at h),
    bgvPackedBootstrapWithResidues_eq _ (q₀ := 7) (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) (by decide) 1 1 1 0 0 0 _ _ _ _ 0 (0 : Ciphertext 2 1)
      (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ h => by simp at h)⟩

-- W4: isolated `≠` separation witnesses for every retained guard in `bgvHornerCtResidues_eq`,
-- `bgvDigitExtractWithResidues_eq`, `bgvHomLinearPhaseResidues_eq`, and
-- `bgvPackedHomPhaseResidues_eq`.
private example :
    let ct0 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct17 : Ciphertext 1 17 := 0
    let e0 : KeySwitchKey 1 0 0 := ⟨Fin.elim0⟩
    let e17 : KeySwitchKey 1 17 0 := ⟨Fin.elim0⟩
    let bk17 : Fin 1 → Ciphertext 1 17 := fun _ => ⟨Negacyclic.ofCoeffs ![1], 0⟩
    let lp1 : ℕ → Polynomial ℤ := fun _ => 1
    bgvHornerCtResidues 1 17 0 0 0 (kskResidues e17) (ctResidues ct17) [-1] ≠
      ctResidues (bgvHornerCt 0 0 0 e17 ct17 [-1]) ∧
    bgvHornerCtResidues 1 0 5 0 0 (kskResidues e0) (ctResidues ct0) [1] ≠
      ctResidues (bgvHornerCt 5 0 0 e0 ct0 [1]) ∧
    bgvDigitExtractWithResidues 1 2 0 0 0 (kskResidues e0)
      (digitExtractLiftSteps lp1 2 0 1) (ctResidues (0 : Ciphertext 1 0)) ≠
      ctResidues (bgvDigitExtractWith lp1 2 0 0 0 e0 1 (0 : Ciphertext 1 0)) ∧
    bgvHomLinearPhaseResidues 1 17 0 0 (List.ofFn fun j => ctResidues (bk17 j))
      (List.ofFn (Negacyclic.ofCoeffs ![-2] : Negacyclic ℤ 1).coeffs) (0 : ZMod 0).val ≠
      ctResidues (bgvHomLinearPhase 0 bk17 (Negacyclic.ofCoeffs ![-2]) (0 : ZMod 0) 0) ∧
    bgvHomLinearPhaseResidues 1 0 5 0 (List.ofFn fun _ : Fin 1 => ctResidues (0 : Ciphertext 1 0))
      (List.ofFn (0 : Negacyclic ℤ 1).coeffs) (4 : ZMod 5).val ≠
      ctResidues (bgvHomLinearPhase 5 (fun _ : Fin 1 => (0 : Ciphertext 1 0)) 0 (4 : ZMod 5) 0) ∧
    bgvPackedHomPhaseResidues 1 17 0 (ctResidues ct17) [0] [-1] ≠
      ctResidues (bgvPackedHomPhase 0 ct17 0 (Negacyclic.ofCoeffs ![-1])) ∧
    bgvPackedHomPhaseResidues 1 0 5 (ctResidues ct0) [0] [-1] ≠
      ctResidues (bgvPackedHomPhase 5 ct0 0 (Negacyclic.ofCoeffs ![-1])) := by
  intro ct0 ct17 e0 e17 bk17 lp1
  have hne {p q : List ℕ × List ℕ} (f : List ℕ × List ℕ → List ℕ)
      (a b : List ℕ) (h1 : f p = a) (h2 : f q = b) (hab : a ≠ b) : p ≠ q :=
    fun h => hab (by rw [← h1, h, h2])
  have hst : digitExtractLiftSteps lp1 2 0 1 = [(2, [1])] := by
    rw [digitExtractLiftSteps, digitExtractLiftSteps]
    simp [lp1, List.range_succ]
  refine ⟨hne Prod.snd [0] [16] (by decide) (by decide) (by decide),
    hne Prod.snd [0] [1] (by decide) (by decide) (by decide),
    fun h => absurd (by
      have hb := congrArg Prod.snd h
      rw [hst] at hb
      have hl : (bgvDigitExtractWithResidues 1 2 0 0 0 (kskResidues e0) [(2, [1])]
          (ctResidues (0 : Ciphertext 1 0))).2 = [0] := by decide
      have hr : (ctResidues (bgvDigitExtractWith lp1 2 0 0 0 e0 1 (0 : Ciphertext 1 0))).2 =
          [1] := by
        rw [bgvDigitExtractWith_succ, bgvDigitExtractWith_zero]
        have hcs : List.map (⇑(1 : Polynomial ℤ).coeff)
            (List.range ((1 : Polynomial ℤ).natDegree + 1)) = [1] := by simp
        have hstep : bgvHornerCt 2 0 0 e0 0 [1] = ⟨0, Negacyclic.ofCoeffs ![1]⟩ := by
          ext k <;> fin_cases k <;> simp [bgvHornerCt, show (1 : ZMod 2).valMinAbs = 1 by decide]
        have hinv : ((2 : ZMod 0)⁻¹ : ZMod 0) = 1 := by
          change Int.sign (2 : ℤ) = 1
          decide
        simp [bgvDivPlain, lp1, hstep, hinv, ctResidues, polyResidues]
      rw [hl, hr] at hb
      exact hb) (by decide),
    hne Prod.fst [0] [2] (by decide) (by decide) (by decide),
    hne Prod.snd [0] [1] (by decide) (by decide) (by decide),
    hne Prod.snd [0] [16] (by decide) (by decide) (by decide),
    hne Prod.snd [0] [1] (by decide) (by decide) (by decide)⟩

-- W5a: isolated `≠` separation witnesses for `bgvBootstrapCoeffWith` (`hp`, `hQ`) and the
-- `hp`/`hqIn` guards of `bgvBootstrapWith` and `bgvBootstrapDecrypt`.
private example :
    let e0 : KeySwitchKey 1 0 0 := ⟨Fin.elim0⟩
    let e17 : KeySwitchKey 1 17 0 := ⟨Fin.elim0⟩
    let bk0 : Fin 1 → Ciphertext 1 0 := fun _ => 0
    let bk17 : Fin 1 → Ciphertext 1 17 := fun _ => 0
    let lp : ℕ → Polynomial ℤ := fun _ => 0
    let ct3 : Ciphertext 1 3 := ⟨0, Negacyclic.ofCoeffs ![2]⟩
    let ct0 : Ciphertext 1 0 := ⟨0, Negacyclic.ofCoeffs ![-1]⟩
    let z0 : Negacyclic ℤ 1 := 0
    let zm1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![-1]
    let z2 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![2]
    let bL {Q : ℕ} (bk : Fin 1 → Ciphertext 1 Q) := List.ofFn fun j => ctResidues (bk j)
    let s0 := polyResidues (0 : Negacyclic (ZMod 17) 1).coeffs
    bgvBootstrapCoeffWithResidues 1 0 17 0 0 0 0 0 (kskResidues e17) (bL bk17) []
      [0] [-1] [0] [0] ≠
      ctResidues (bgvBootstrapCoeffWith lp 0 1 0 0 0 0 e17 bk17 z0 zm1 z0 z0 0) ∧
    bgvBootstrapCoeffWithResidues 1 3 0 3 0 0 0 0 (kskResidues e0) (bL bk0) []
      [0] [2] [0] [0] ≠
      ctResidues (bgvBootstrapCoeffWith lp 3 1 0 0 0 0 e0 bk0 z0 z2 z0 z0 0) ∧
    bgvBootstrapWithResidues 1 0 17 0 0 0 3 3 (kskResidues e17) (bL bk17) [] (ctResidues ct3) ≠
      ctResidues (bgvBootstrapWith lp (q₀ := 3) 0 1 0 0 0 e17 bk17 ct3) ∧
    bgvBootstrapWithResidues 1 3 17 3 0 0 0 3 (kskResidues e17) (bL bk17) [] (ctResidues ct0) ≠
      ctResidues (bgvBootstrapWith lp (q₀ := 3) 3 1 0 0 0 e17 bk17 ct0) ∧
    bgvBootstrapDecryptResidues 1 0 17 0 0 0 3 3 (kskResidues e17) (bL bk17) [] s0
      (ctResidues ct3) ≠ polyResidues (decrypt 0 0
        (bgvBootstrapWith lp (q₀ := 3) 0 1 0 0 0 e17 bk17 ct3)).coeffs ∧
    bgvBootstrapDecryptResidues 1 3 17 3 0 0 0 3 (kskResidues e17) (bL bk17) [] s0
      (ctResidues ct0) ≠ polyResidues (decrypt 3 0
        (bgvBootstrapWith lp (q₀ := 3) 3 1 0 0 0 e17 bk17 ct0)).coeffs := by
  intro e0 e17 bk0 bk17 lp ct3 ct0 z0 zm1 z2 bL s0
  have hne {p q : List ℕ × List ℕ} (a b : List ℕ) (h1 : p.2 = a) (h2 : q.2 = b)
      (hab : a ≠ b) : p ≠ q := fun h => hab (by rw [← h1, h, h2])
  have hdec {l₁ l₂ a b : List ℕ} (h1 : l₁ = a) (h2 : l₂ = b) (hab : a ≠ b) : l₁ ≠ l₂ :=
    fun h => hab (h1 ▸ h2 ▸ h)
  have hmon : negacyclicMonomial (R := ZMod 17) (d := 1) 0 = 1 := by
    ext k
    fin_cases k
    simp [negacyclicMonomial]
  have h1 : @HSMul.hSMul ℤ (Negacyclic ℤ 1) (Negacyclic ℤ 1) _ (-1 : ZMod 0) 1 = -1 :=
    neg_one_smul ℤ (1 : Negacyclic ℤ 1)
  have h2 : @HSMul.hSMul ℤ (Negacyclic ℤ 1) (Negacyclic ℤ 1) _ (0 : ZMod 0) 1 = 0 :=
    zero_smul ℤ (1 : Negacyclic ℤ 1)
  have hv17 : (-1 : ZMod 17) = 16 := by decide
  have hr1 : bgvBootstrapWith lp (q₀ := 3) 0 1 0 0 0 e17 bk17 ct3 =
      ⟨0, Negacyclic.ofCoeffs ![16]⟩ := by
    have h0 : round (-(3 : ℚ)⁻¹) = 0 := by norm_num
    ext k <;> fin_cases k <;> simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst,
      bgvHomLinearPhase, ct3, bk17, modSwitch, roundCongruentPoly, roundCongruent,
      coeffs_centerLiftPoly, hmon, show (2 : ZMod 3).valMinAbs = -1 by decide,
      show (-1 : ZMod 3).valMinAbs = -1 by decide, h0, h1, h2, hv17]
  have hr2 : bgvBootstrapWith lp (q₀ := 3) 3 1 0 0 0 e17 bk17 ct0 =
      ⟨0, Negacyclic.ofCoeffs ![16]⟩ := by
    have hv3 : @ZMod.valMinAbs 3 (@Int.cast (ZMod 3) (ZMod.commRing 3).toIntCast (-1 : ZMod 0)) =
        -1 := by
      rw [show (-1 : ZMod 0) = (-1 : ℤ) from rfl, Int.cast_neg, Int.cast_one]
      convert (by decide : ZMod.valMinAbs (-1 : ZMod 3) = -1)
    ext k <;> fin_cases k <;> simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst,
      bgvHomLinearPhase, ct0, bk17, modSwitch, roundCongruentPoly, roundCongruent,
      coeffs_centerLiftPoly, hmon, show (3 : ZMod 3).valMinAbs = 0 by decide,
      show (-1 : ZMod 3).valMinAbs = -1 by decide, hv3, hv17]
  refine ⟨hne [0] [16] (by decide) (by
      have hs : (ctResidues (bgvBootstrapCoeffWith lp 0 1 0 0 0 0 e17 bk17 z0 zm1 z0 z0 0)).2 =
          [((-1 : ZMod 17)).val] := by
        simp [bgvBootstrapCoeffWith, bgvHomLinearPhase, zm1, z0, bk17, ctResidues, polyResidues,
          h1, h2]
      rw [hs]
      decide) (by decide),
    hne [0] [1] (by decide) (by
      have hs : (ctResidues (bgvBootstrapCoeffWith lp 3 1 0 0 0 0 e0 bk0 z0 z2 z0 z0 0)).2 =
          [((-1 : ZMod 0)).val] := by
        simp [bgvBootstrapCoeffWith, bgvHomLinearPhase, z2, z0, bk0, ctResidues, polyResidues,
          show (2 : ZMod 3).valMinAbs = -1 by decide]
      rw [hs]
      decide) (by decide),
    hne [0] [16] (by decide) (hr1 ▸ by decide) (by decide),
    hne [1] [16] (by decide) (hr2 ▸ by decide) (by decide),
    hdec (a := [0]) (b := [1]) (by decide) (hr1 ▸ by decide) (by decide),
    hdec (a := [1]) (b := [2]) (by decide) (hr2 ▸ by decide) (by decide)⟩

-- W5b: isolated `≠` separation witnesses for `hq₀` and `hQ` in `bgvBootstrapWith` and
-- `bgvBootstrapDecrypt`.
private example :
    let e0 : KeySwitchKey 1 0 0 := ⟨Fin.elim0⟩
    let e17 : KeySwitchKey 1 17 0 := ⟨Fin.elim0⟩
    let bk0 : Fin 1 → Ciphertext 1 0 := fun _ => 0
    let bk17 : Fin 1 → Ciphertext 1 17 := fun _ => 0
    let lp : ℕ → Polynomial ℤ := fun _ => 0
    let ct3 : Ciphertext 1 3 := ⟨0, Negacyclic.ofCoeffs ![2]⟩
    let bL {Q : ℕ} (bk : Fin 1 → Ciphertext 1 Q) := List.ofFn fun j => ctResidues (bk j)
    let s0 (Q : ℕ) := polyResidues (0 : Negacyclic (ZMod Q) 1).coeffs
    bgvBootstrapWithResidues 1 3 17 3 0 0 3 0 (kskResidues e17) (bL bk17) [] (ctResidues ct3) ≠
      ctResidues (bgvBootstrapWith lp (q₀ := 0) 3 1 0 0 0 e17 bk17 ct3) ∧
    bgvBootstrapWithResidues 1 3 0 3 0 0 3 3 (kskResidues e0) (bL bk0) [] (ctResidues ct3) ≠
      ctResidues (bgvBootstrapWith lp (q₀ := 3) 3 1 0 0 0 e0 bk0 ct3) ∧
    bgvBootstrapDecryptResidues 1 3 17 3 0 0 3 0 (kskResidues e17) (bL bk17) [] (s0 17)
      (ctResidues ct3) ≠ polyResidues (decrypt 3 0
        (bgvBootstrapWith lp (q₀ := 0) 3 1 0 0 0 e17 bk17 ct3)).coeffs ∧
    bgvBootstrapDecryptResidues 1 3 0 3 0 0 3 3 (kskResidues e0) (bL bk0) [] (s0 0)
      (ctResidues ct3) ≠ polyResidues (decrypt 3 0
        (bgvBootstrapWith lp (q₀ := 3) 3 1 0 0 0 e0 bk0 ct3)).coeffs := by
  intro e0 e17 bk0 bk17 lp ct3 bL s0
  have hrc (t q q' : ℕ) (x : ℤ) (h : q' = q ∨ t = 0 ∨ q = 0) : roundCongruent t q q' x = x := by
    unfold roundCongruent
    rcases h with rfl | rfl | rfl
    · by_cases hq : q' = 0
      · simp [hq]
      · by_cases ht : t = 0
        · simp [ht]
        · simp only [sub_self, zero_mul, mul_zero, zero_add, ite_eq_left_iff, not_or, add_eq_left,
            mul_eq_zero, Int.natCast_eq_zero, and_imp]
          exact fun _ _ => Or.inr (Int.ediv_eq_zero_of_lt (by positivity) (by
            have hpos : (0 : ℤ) < (q' : ℤ) * (t : ℤ) := by positivity
            linarith))
    · simp
    · simp
  have hmon {Q : ℕ} : negacyclicMonomial (R := ZMod Q) (d := 1) 0 = 1 := by
    ext k
    fin_cases k
    simp [negacyclicMonomial]
  have hr3 : bgvBootstrapWith lp (q₀ := 0) 3 1 0 0 0 e17 bk17 ct3 =
      ⟨0, Negacyclic.ofCoeffs ![16]⟩ := by
    ext k <;> fin_cases k
    · simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst, bgvHomLinearPhase,
        ct3, bk17, modSwitch, roundCongruentPoly, roundCongruent, coeffs_centerLiftPoly, hmon]
    · have hv3 : @ZMod.valMinAbs 3 (@Int.cast (ZMod 3) (ZMod.commRing 3).toIntCast
          (-1 : ZMod 0)) = -1 := by
        rw [show (-1 : ZMod 0) = (-1 : ℤ) from rfl, Int.cast_neg, Int.cast_one]
        convert (by decide : ZMod.valMinAbs (-1 : ZMod 3) = -1)
      have hv17 : (-1 : ZMod 17) = 16 := by decide
      simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst, bgvHomLinearPhase,
        ct3, bk17, modSwitch, roundCongruentPoly, roundCongruent, coeffs_centerLiftPoly,
        hmon, show (2 : ZMod 3).valMinAbs = -1 by decide, hv3, hv17]
  have hr4 : bgvBootstrapWith lp (q₀ := 3) 3 1 0 0 0 e0 bk0 ct3 =
      ⟨0, Negacyclic.ofCoeffs ![-1]⟩ := by
    ext k <;> fin_cases k
    · simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst, hrc,
        bgvHomLinearPhase, ct3, bk0, modSwitch, roundCongruentPoly, coeffs_centerLiftPoly, hmon]
    · simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst, hrc,
        bgvHomLinearPhase, ct3, bk0, modSwitch, roundCongruentPoly, coeffs_centerLiftPoly, hmon,
        show ((3 : ZMod 3).valMinAbs : ZMod 0) = 0 by decide,
        show (2 : ZMod 3).valMinAbs = -1 by decide,
        show (-1 : ZMod 3).valMinAbs = -1 by decide]
  exact ⟨fun h => absurd (by
      have := congrArg Prod.snd h
      rw [hr3] at this
      exact this) (by decide),
    fun h => absurd (by
      have := congrArg Prod.snd h
      rw [hr4] at this
      exact this) (by decide),
    fun h => absurd (hr3 ▸ h) (by decide),
    fun h => absurd (hr4 ▸ h) (by decide)⟩

-- W5c: 1st-disjunct `hQ` separation witnesses (`q_in = 1, q₀ = 2, p = 3, e = 1, r = 1, Q = 0`,
-- `¬ 3 ∣ 2 ∧ 1 ≠ 0 ∧ 0 < 3`) for `bgvBootstrapWith` and `bgvBootstrapDecrypt`.
private example :
    let e0 : KeySwitchKey 1 0 0 := ⟨Fin.elim0⟩
    let bk0 : Fin 1 → Ciphertext 1 0 := fun _ => 0
    let lp : ℕ → Polynomial ℤ := fun _ => 0
    let ct1 : Ciphertext 1 1 := 0
    let bL := List.ofFn fun j => ctResidues (bk0 j)
    let s0 := polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs
    bgvBootstrapWithResidues 1 3 0 3 0 0 1 2 (kskResidues e0) bL [(9, [0])] (ctResidues ct1) ≠
      ctResidues (bgvBootstrapWith lp (q₀ := 2) 3 1 1 0 0 e0 bk0 ct1) ∧
    bgvBootstrapDecryptResidues 1 3 0 3 0 0 1 2 (kskResidues e0) bL [(9, [0])] s0
      (ctResidues ct1) ≠ polyResidues (decrypt 3 0
        (bgvBootstrapWith lp (q₀ := 2) 3 1 1 0 0 e0 bk0 ct1)).coeffs := by
  intro e0 bk0 lp ct1 bL s0
  have hst : digitExtractLiftSteps lp 3 1 1 = [(9, [0])] := by
    rw [digitExtractLiftSteps, digitExtractLiftSteps]
    simp [lp, List.range_succ]
  have hde : bgvDigitExtractWith lp 3 1 0 0 e0 1 ⟨0, Negacyclic.ofCoeffs ![1]⟩ =
      ⟨0, Negacyclic.ofCoeffs ![1]⟩ := by
    rw [bgvDigitExtractWith_succ, bgvDigitExtractWith_zero]
    have hstep : bgvHornerCt 9 0 0 e0 ⟨0, Negacyclic.ofCoeffs ![1]⟩ [0] = 0 := by
      ext k <;> fin_cases k <;> simp [bgvHornerCt]
    have hinv : ((3 : ZMod 0)⁻¹ : ZMod 0) = 1 := by
      change Int.sign (3 : ℤ) = 1
      decide
    ext k <;> fin_cases k <;> simp [lp, hstep, bgvDivPlain, hinv]
  have hmon : negacyclicMonomial (R := ZMod 0) (d := 1) 0 = 1 := by
    ext k
    fin_cases k
    simp [negacyclicMonomial]
  have hr : bgvBootstrapWith lp (q₀ := 2) 3 1 1 0 0 e0 bk0 ct1 =
      ⟨0, Negacyclic.ofCoeffs ![1]⟩ := by
    have hph : bgvHomLinearPhase 9 bk0 0 (1 : ZMod 9) 0 = ⟨0, Negacyclic.ofCoeffs ![1]⟩ := by
      ext k <;> fin_cases k <;> simp [bgvHomLinearPhase, bk0,
        show (1 : ZMod 9).valMinAbs = 1 by decide]
    have hph0 : bgvHomLinearPhase 3 bk0 0 (0 : ZMod 3) 0 = 0 := by
      ext k <;> fin_cases k <;> simp [bgvHomLinearPhase, bk0]
    have hz1 : (⟨fun _ => 0⟩ : Negacyclic ℤ 1) = 0 := rfl
    ext k <;> fin_cases k <;> simp [bgvBootstrapWith, bgvBootstrapCoeffWith, Ciphertext.mulConst,
      ct1, modSwitch, roundCongruentPoly, roundCongruent, roundScalePoly, hz1,
      centerLiftPoly_zero, hmon, hph, hph0, hde, show (2 : ZMod 3).valMinAbs = -1 by decide]
  have hl : bgvBootstrapWithResidues 1 3 0 3 0 0 1 2 (kskResidues e0) bL [(9, [0])]
      (ctResidues ct1) = ([0], [0]) := by decide
  refine ⟨fun h => absurd (congrArg Prod.snd (hl.symm.trans (hst ▸ hr ▸ h))) (by decide),
    fun h => absurd (by
      rw [bgvBootstrapDecryptResidues, bgvDecryptResidues, hl, hr] at h
      exact h) (by decide)⟩

-- W6a: isolated `≠` separation witnesses for `hqIn` and `hq₀` in `bgvPackedBootstrapWith`
-- and `bgvPackedBootstrapDecrypt`.
private example :
    let e17 : KeySwitchKey 2 17 0 := ⟨Fin.elim0⟩
    let lp : ℕ → Polynomial ℤ := fun _ => 0
    let ct5 : Ciphertext 2 5 := ⟨0, Negacyclic.ofCoeffs ![4, 0]⟩
    let ct0 : Ciphertext 2 0 := ⟨0, Negacyclic.ofCoeffs ![-1, 0]⟩
    let kf : Fin 1 → KeySwitchKey 2 17 0 := fun _ => ⟨Fin.elim0⟩
    let keys17 := packedBootstrapKeysResidues e17 kf kf e17 (0 : Ciphertext 2 17)
    let diags := witDiags 1 0 1 1
    let s0 := polyResidues (0 : Negacyclic (ZMod 17) 2).coeffs
    bgvPackedBootstrapWithResidues 2 5 17 5 0 0 0 5 keys17 diags [] (ctResidues ct0) ≠
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 5) (by omega : 1 ≤ 1) (by decide : Odd 5)
        (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e17 kf kf e17 0 ct0) ∧
    bgvPackedBootstrapWithResidues 2 5 17 5 0 0 5 0 keys17 diags [] (ctResidues ct5) ≠
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 0) (by omega : 1 ≤ 1) (by decide : Odd 5)
        (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e17 kf kf e17 0 ct5) ∧
    bgvPackedBootstrapDecryptResidues 2 5 17 5 0 0 0 5 keys17 diags [] s0 (ctResidues ct0) ≠
      polyResidues (decrypt 5 0 (bgvPackedBootstrapWith lp (q₀ := 5) (by omega : 1 ≤ 1)
        (by decide : Odd 5) (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e17 kf kf e17 0 ct0)).coeffs ∧
    bgvPackedBootstrapDecryptResidues 2 5 17 5 0 0 5 0 keys17 diags [] s0 (ctResidues ct5) ≠
      polyResidues (decrypt 5 0 (bgvPackedBootstrapWith lp (q₀ := 0) (by omega : 1 ≤ 1)
        (by decide : Odd 5) (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e17 kf kf e17 0 ct5)).coeffs := by
  intro e17 lp ct5 ct0 kf keys17 diags s0
  have hv5 : @ZMod.valMinAbs 5 (@Int.cast (ZMod 5) (ZMod.commRing 5).toIntCast (-1 : ZMod 0)) =
      -1 := by
    rw [show (-1 : ZMod 0) = (-1 : ℤ) from rfl, Int.cast_neg, Int.cast_one]
    convert (by decide : ZMod.valMinAbs (-1 : ZMod 5) = -1)
  have hv0 : @ZMod.valMinAbs 5 (@Int.cast (ZMod 5) (ZMod.commRing 5).toIntCast (0 : ZMod 0)) = 0 :=
    by rw [show (0 : ZMod 0) = (0 : ℤ) from rfl, Int.cast_zero, ZMod.valMinAbs_zero]
  have hv17 : ((-1 : ℤ) : ZMod 17) = 16 := by decide
  have hr1 : bgvPackedBootstrapWith lp (q₀ := 5) (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e17 kf kf e17 0 ct0 =
      ⟨0, Negacyclic.ofCoeffs ![16, 0]⟩ := by
    ext k <;> fin_cases k <;> simp [bgvPackedBootstrapWith, bgvPackedHomPhase,
      Ciphertext.mulConst, materializeCiphertext_eq, modSwitch, roundCongruentPoly, roundCongruent,
      ct0, coeffs_centerLiftPoly, show (5 : ZMod 5).valMinAbs = 0 by decide, hv5, hv0, hv17]
  have hr2 : bgvPackedBootstrapWith lp (q₀ := 0) (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e17 kf kf e17 0 ct5 =
      ⟨0, Negacyclic.ofCoeffs ![16, 0]⟩ := by
    ext k <;> fin_cases k <;> simp [bgvPackedBootstrapWith, bgvPackedHomPhase,
      Ciphertext.mulConst, materializeCiphertext_eq, modSwitch, roundCongruentPoly, roundCongruent,
      ct5, coeffs_centerLiftPoly, show (0 : ZMod 5).valMinAbs = 0 by decide,
      show (4 : ZMod 5).valMinAbs = -1 by decide, hv5, hv0, hv17]
  have hl1 : bgvPackedBootstrapWithResidues 2 5 17 5 0 0 0 5 keys17 diags []
      (ctResidues ct0) = ([0, 0], [1, 0]) := by
    dsimp only [bgvPackedBootstrapWithResidues, bgvModSwitchResidues, bgvModSwitchPolyResidues,
      bgvModSwitchResidue, bgvPackedHomPhaseResidues, ctSubResidues, ctScalarMulResidues,
      ctMulConstResidues, valMinAbsResidue, subResidues, negacyclicMulResidues,
      roundCongruent, ct0, ctResidues, polyResidues]
    decide
  have hl2 : bgvPackedBootstrapWithResidues 2 5 17 5 0 0 5 0 keys17 diags []
      (ctResidues ct5) = ([0, 0], [0, 0]) := by
    dsimp only [bgvPackedBootstrapWithResidues, bgvModSwitchResidues, bgvModSwitchPolyResidues,
      bgvModSwitchResidue, bgvPackedHomPhaseResidues, ctSubResidues, ctScalarMulResidues,
      ctMulConstResidues, valMinAbsResidue, subResidues, negacyclicMulResidues,
      roundCongruent, ct5, ctResidues, polyResidues]
    decide
  refine ⟨fun h => absurd (congrArg Prod.snd (hl1.symm.trans h)) (hr1 ▸ by decide),
    fun h => absurd (congrArg Prod.snd (hl2.symm.trans h)) (hr2 ▸ by decide),
    fun h => absurd (by
      rw [bgvPackedBootstrapDecryptResidues, bgvDecryptResidues, hl1, hr1] at h
      exact h) (by decide),
    fun h => absurd (by
      rw [bgvPackedBootstrapDecryptResidues, bgvDecryptResidues, hl2, hr2] at h
      exact h) (by decide)⟩

-- W6b: isolated `≠` separation witnesses for `hQ` in `bgvPackedBootstrapWith` and
-- `bgvPackedBootstrapDecrypt`.
private example :
    let e0 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let lp : ℕ → Polynomial ℤ := fun _ => 0
    let ct5 : Ciphertext 2 5 := ⟨0, Negacyclic.ofCoeffs ![4, 0]⟩
    let kf : Fin 1 → KeySwitchKey 2 0 0 := fun _ => ⟨Fin.elim0⟩
    let keys0 := packedBootstrapKeysResidues e0 kf kf e0 (0 : Ciphertext 2 0)
    let diags := witDiags 1 0 1 1
    let s0 := polyResidues (0 : Negacyclic (ZMod 0) 2).coeffs
    bgvPackedBootstrapWithResidues 2 5 0 5 0 0 5 5 keys0 diags [] (ctResidues ct5) ≠
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 5) (by omega : 1 ≤ 1) (by decide : Odd 5)
        (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e0 kf kf e0 0 ct5) ∧
    bgvPackedBootstrapDecryptResidues 2 5 0 5 0 0 5 5 keys0 diags [] s0 (ctResidues ct5) ≠
      polyResidues (decrypt 5 0 (bgvPackedBootstrapWith lp (q₀ := 5) (by omega : 1 ≤ 1)
        (by decide : Odd 5) (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e0 kf kf e0 0 ct5)).coeffs := by
  intro e0 lp ct5 kf keys0 diags s0
  have hr3 : bgvPackedBootstrapWith lp (q₀ := 5) (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) (by decide) 1 0 1 1 0 0 e0 kf kf e0 0 ct5 =
      ⟨0, Negacyclic.ofCoeffs ![-1, 0]⟩ := by
    ext k <;> fin_cases k
    · simp [bgvPackedBootstrapWith, bgvPackedHomPhase, Ciphertext.mulConst,
        materializeCiphertext_eq, modSwitch, roundCongruentPoly, ct5, coeffs_centerLiftPoly,
        show (5 : ZMod 5).valMinAbs = 0 by decide]
    · simp [bgvPackedBootstrapWith, bgvPackedHomPhase, Ciphertext.mulConst,
        materializeCiphertext_eq, modSwitch, roundCongruentPoly, ct5, coeffs_centerLiftPoly,
        show (5 : ZMod 5).valMinAbs = 0 by decide]
    · simp [bgvPackedBootstrapWith, bgvPackedHomPhase, Ciphertext.mulConst,
        materializeCiphertext_eq, modSwitch, roundCongruentPoly, roundCongruent, ct5,
        coeffs_centerLiftPoly, show (5 : ZMod 5).valMinAbs = 0 by decide,
        show (4 : ZMod 5).valMinAbs = -1 by decide,
        show (-1 : ZMod 5).valMinAbs = -1 by decide]
    · simp [bgvPackedBootstrapWith, bgvPackedHomPhase, Ciphertext.mulConst,
        materializeCiphertext_eq, modSwitch, roundCongruentPoly, roundCongruent, ct5,
        coeffs_centerLiftPoly, show (5 : ZMod 5).valMinAbs = 0 by decide]
  have hl3 : bgvPackedBootstrapWithResidues 2 5 0 5 0 0 5 5 keys0 diags []
      (ctResidues ct5) = ([0, 0], [0, 0]) := by
    dsimp only [bgvPackedBootstrapWithResidues, bgvModSwitchResidues, bgvModSwitchPolyResidues,
      bgvModSwitchResidue, bgvPackedHomPhaseResidues, ctSubResidues, ctScalarMulResidues,
      ctMulConstResidues, valMinAbsResidue, subResidues, negacyclicMulResidues,
      roundCongruent, ct5, ctResidues, polyResidues]
    decide
  refine ⟨fun h => absurd (congrArg Prod.snd (hl3.symm.trans h)) (hr3 ▸ by decide),
    fun h => absurd (by
      rw [bgvPackedBootstrapDecryptResidues, bgvDecryptResidues, hl3, hr3] at h
      exact h) (by decide)⟩

private theorem witFullLinear11 {Q : ℕ} (d1 d2 : Negacyclic ℤ 2) (x y : ZMod Q) :
    let e0 : KeySwitchKey 2 Q 0 := ⟨Fin.elim0⟩
    let kf : Fin 1 → KeySwitchKey 2 Q 0 := fun _ => ⟨Fin.elim0⟩
    fullLinear (m := 1) (q := Q) 0 0 1 1 kf kf e0 (fun _ _ => d1) (fun _ _ => d2)
        ⟨0, Negacyclic.ofCoeffs ![x, y]⟩ =
      ⟨0, Negacyclic.ofCoeffs
        ![d1.coeffs 0 * x - d1.coeffs 1 * y + d2.coeffs 0 * x + d2.coeffs 1 * y,
          d1.coeffs 0 * y + d1.coeffs 1 * x - d2.coeffs 0 * y + d2.coeffs 1 * x]⟩ :=
  Ciphertext.ext (Negacyclic.ext <| funext fun _ => by simp [fullLinear, bsgsDiag,
      automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst])
    (Negacyclic.ext <| funext fun k => by fin_cases k <;> simp [fullLinear, bsgsDiag,
      automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst,
      castPoly, galoisAutomorph, negacyclicMonomial, negacyclicMul, rotMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring)

-- W6c: 1st-disjunct `hQ` separation witnesses (`q_in = 1, q₀ = 3, p = 5, e = 1, r = 1, n₁ = 1,
-- n₂ = 1, Q = 0`, `¬ 5 ∣ 3 ∧ 1 ≠ 0 ∧ 1 ≠ 0 ∧ 1 ≠ 0`) for `bgvPackedBootstrapWith` and
-- `bgvPackedBootstrapDecrypt`.
private example :
    let e0 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let lp : ℕ → Polynomial ℤ := fun _ => 0
    let ct1 : Ciphertext 2 1 := 0
    let kf : Fin 1 → KeySwitchKey 2 0 0 := fun _ => ⟨Fin.elim0⟩
    let keys0 := packedBootstrapKeysResidues e0 kf kf e0 (0 : Ciphertext 2 0)
    let h1 : 1 ≤ 1 := by omega
    let hodd : Odd 5 := by decide
    let hζ : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let diags := packedBootstrapDiagsOfParams h1 hodd (2 : ZMod 5) hζ 1 1 1 1
    let s0 := polyResidues (0 : Negacyclic (ZMod 0) 2).coeffs
    bgvPackedBootstrapWithResidues 2 5 0 5 0 0 1 3 keys0 diags [(25, [0])] (ctResidues ct1) ≠
      ctResidues (bgvPackedBootstrapWith lp (q₀ := 3) h1 hodd (2 : ZMod 5) hζ 1 1 1 1 0 0
        e0 kf kf e0 0 ct1) ∧
    bgvPackedBootstrapDecryptResidues 2 5 0 5 0 0 1 3 keys0 diags [(25, [0])] s0
      (ctResidues ct1) ≠ polyResidues (decrypt 5 0 (bgvPackedBootstrapWith lp (q₀ := 3) h1 hodd
        (2 : ZMod 5) hζ 1 1 1 1 0 0 e0 kf kf e0 0 ct1)).coeffs := by
  intro e0 lp ct1 kf keys0 h1 hodd hζ diags s0
  have hst : digitExtractLiftSteps lp 5 1 1 = [(25, [0])] := by
    simp [digitExtractLiftSteps, lp, List.range_succ]
  have hd := witDiags_m1_eq (h1 := h1) (hodd := hodd) (hζ := hζ) 1 (Or.inr rfl)
  have hl : bgvPackedBootstrapWithResidues 2 5 0 5 0 0 1 3 keys0 diags [(25, [0])]
      (ctResidues ct1) = ([0, 0], [0, 0]) := by
    rw [show diags = _ from hd, show keys0 = ⟨[], [[]], [[]], [], ([0, 0], [0, 0])⟩ by
      simp only [keys0, packedBootstrapKeysResidues, kskFamilyResidues, kskResidues, ctResidues,
        polyResidues, List.ofFn_succ, List.ofFn_zero, PackedBootstrapKeysResidues.mk.injEq]
      decide +kernel]
    decide +kernel
  have hr : (bgvPackedBootstrapWith lp (q₀ := 3) h1 hodd (2 : ZMod 5) hζ 1 1 1 1 0 0
      e0 kf kf e0 0 ct1).body.coeffs 0 = 104 := by
    obtain ⟨⟨d10, d11⟩, ⟨d20, d21⟩, ⟨d30, d31⟩, ⟨d40, d41⟩⟩ := by
      simpa only [packedBootstrapDiagsOfParams, packedBootstrapDiagsResidues,
        PackedBootstrapDiagsResidues.mk.injEq, List.ofFn_succ, List.ofFn_zero, List.cons.injEq,
        and_true, Fin.succ_zero_eq_one, Fin.val_zero, Nat.reduceAdd, one_ne_zero, ↓reduceIte]
        using hd
    have hde (ct : Ciphertext 2 0) : bgvDigitExtractWith lp 5 1 0 0 e0 1 ct = ct := by
      rw [bgvDigitExtractWith_succ, bgvDigitExtractWith_zero]
      ext k <;> fin_cases k <;> simp [lp, bgvHornerCt, bgvDivPlain,
        show ((5 : ZMod 0)⁻¹ : ZMod 0) = 1 from (by decide : Int.sign (5 : ℤ) = 1)]
    have hph {Q : ℕ} (T : ℕ) (a : ℤ) : bgvPackedHomPhase (d := 2) (Q := Q) T 0 0 ⟨fun _ => a⟩ =
        ⟨0, Negacyclic.ofCoeffs ![(a : ZMod T).valMinAbs, (a : ZMod T).valMinAbs]⟩ := by
      ext k <;> fin_cases k <;> simp [bgvPackedHomPhase, Ciphertext.mulConst,
        materializeCiphertext_eq, castPoly, centerLiftPoly_zero, coeffs_centerLiftPoly]
    have hph0 : bgvPackedHomPhase (d := 2) (Q := 0) 5 0 0 0 = 0 := by
      ext k <;> fin_cases k <;> simp [bgvPackedHomPhase, Ciphertext.mulConst,
        materializeCiphertext_eq, centerLiftPoly_zero, castPoly]
    simp only [bgvPackedBootstrapWith, ct1, modSwitch, roundCongruentPoly, roundCongruent,
      roundScalePoly, Ciphertext.mask_zero, Ciphertext.body_zero, centerLiftPoly_zero,
      Negacyclic.coeffs_zero, Pi.zero_apply, hde, Ciphertext.body_sub, Ciphertext.body_smul,
      coeffs_sub, coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.val_eq_zero, pow_one,
      mul_zero, zero_add, add_zero, one_mul, Nat.cast_ofNat, Nat.cast_one, Int.reduceSub,
      Int.reduceMul, Int.reduceDiv, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
      OfNat.ofNat_ne_zero, one_ne_zero, or_self, ↓reduceIte, Int.cast_zero, round_zero, hph0,
      show (⟨fun _ => (0 : ℤ)⟩ : Negacyclic ℤ 2) = 0 from rfl,
      show (castPoly (0 : Negacyclic ℤ 2) : Negacyclic (ZMod 3) 2) = 0 from
        Negacyclic.ext (funext fun _ => by simp [castPoly])]
    rw [hph 25 2, witFullLinear11, witFullLinear11, d10, d11, d20, d21, d30, d31, d40, d41,
      show ((2 : ℤ) : ZMod 25).valMinAbs = 2 by decide, show (3 : ZMod 5).valMinAbs = -2 by decide]
    norm_num
  exact ⟨fun h => absurd (congrArg (fun p => p.2.headD 0) (hl.symm.trans (hst ▸ h))) (by
      simp only [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, List.headD_cons, hr]
      decide), fun h => absurd (congrArg (fun l : List ℕ => l.headD 0) (h.symm.trans <| by
      rw [bgvPackedBootstrapDecryptResidues, hl])) (by
      simp only [polyResidues, decrypt, Ciphertext.phase, mul_zero, sub_zero, List.ofFn_succ,
        List.ofFn_zero, List.headD_cons, hr, castPoly, coeffs_mapPoly, coeffs_centerLiftPoly,
        show bgvDecryptResidues 2 5 0 s0 ([0, 0], [0, 0]) = [0, 0] by decide]
      decide)⟩

end Cslib.Crypto.RLWE.BGV
