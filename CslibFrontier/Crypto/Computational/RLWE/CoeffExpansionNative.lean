/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Oblivious RLWE Coefficient Expansion

Provides full-input polynomial-time native `List ℕ` realizations, exact algebraic agreement
theorems, and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the
SealPIR oblivious coefficient-expansion algorithm in
`CslibFrontier/Crypto/Computational/RLWE/CoeffExpansion.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` directly:

1. **Key projection and single-level butterfly step** (`expandKeyResidues`, `expandStepResidues`):
   projects `ExpandKey` to `List (List (List ℕ × List ℕ))`, clamps the level index `r` to
   `d'.size - 1`, computes `τ_{d' >>> r' + 1}` once via `automorphKeySwitchResidues`, forms
   `(ct + ct_rot, X^{2 * d' - 2 ^ r'} * (ct - ct_rot))` via `ctAddResidues`, `ctSubResidues`, and
   `ctMonomialMulResidues`, and fails closed to `(([], []), ([], []))` when `Q = 0`.
2. **Breadth-first expansion layer and full tree evaluation** (`expandLayerResidues`,
   `expandResidues`): maps `expandStepResidues` across the current ciphertext list and concatenates
   all even branches before all odd branches. Folding over `r = 0, …, min ksks.length (d'.size - 1)`
   `- 1` from `[ct]` yields `List.ofFn fun j => ctResidues (expand hm b ksks ct j)` in exact
   natural order with zero bit-reversal, while clamping `m` to `d'.size - 1` keeps the output length
   `2 ^ m ≤ d' + 1` polynomial in unary `d'`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
certificates for `expandStep` and `expand` in
`CslibFrontier/Crypto/Computational/RLWE/CoeffExpansion.lean`.
All moduli `Q`, gadget parameters `b` and `ℓ`, level index `r`, expansion keys `ksks`, and
ciphertexts use binary `encNat` (with `encCtResidues`, `encList encCtResidues`,
`encKeySwitchKeyResidues`, and `encList encKeySwitchKeyResidues`); only the ring degree `d'` uses
unary `encUnary`. Noise bounds, BFV decryption correctness, and security reductions live in
`CoeffExpansion.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CoeffExpansion.expandKeyResidues`: canonical residue-table projection of an
  `ExpandKey` as a list of `m` key-switching keys.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandStepResidues`: native single-level butterfly step
  `(even, odd)` failing closed to `(([], []), ([], []))` at `Q = 0`.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandLayerResidues`: native breadth-first expansion layer
  putting all even branches before all odd branches.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandResidues`: native full `m`-level coefficient expansion
  in exact natural leaf order with `m := min ksks.length (d'.size - 1)`.

## Main results

* `Cslib.Crypto.RLWE.CoeffExpansion.expandStepResidues_eq`: exact agreement with `expandStep`
  under `0 < Q`.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandLayerResidues_eq`: exact agreement on canonical residue
  lists under `p ≠ 0 → 0 < Q`.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandResidues_eq`: exact agreement with `expand` in natural
  index order under `m ≠ 0 → 0 < Q`.
* `Cslib.Crypto.RLWE.CoeffExpansion.computableInPolyTime_expandStepResidues`,
  `Cslib.Crypto.RLWE.CoeffExpansion.computableInPolyTime_expandLayerResidues`,
  `Cslib.Crypto.RLWE.CoeffExpansion.computableInPolyTime_expandResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates with unary `d'` only.

## References

Background references only.

* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], IEEE Symposium on Security and Privacy (SP) 2018,
  pp. 962–979.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology – EUROCRYPT 2010, LNCS 6110,
  Springer, 2010, pp. 1–23.
-/

public section

namespace Cslib.Crypto.RLWE.CoeffExpansion

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Coefficient Expansion Definitions -/

/-- Canonical residue-table projection of an `ExpandKey` as a list of `m` key-switching keys. -/
@[expose] def expandKeyResidues {m m' Q ℓ : ℕ} (ksks : ExpandKey m m' Q ℓ) :
    List (List (List ℕ × List ℕ)) :=
  List.ofFn fun r => kskResidues (ksks.keys r)

/-- Native single-level butterfly step `(even, odd)` at level `r` modulo `Q`, clamping `r` to
`d'.size - 1` so `2 ^ r'` remains bounded by `d'`, and failing closed to `(([], []), ([], []))`
when `Q = 0`. -/
@[expose] def expandStepResidues (d' Q b ℓ r : ℕ)
    (ksk_r : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  if Q == 0 then
    (([], []), ([], []))
  else
    let r' := min r (d'.size - 1)
    let ct_rot := automorphKeySwitchResidues d' Q b ℓ (d' >>> r' + 1) ksk_r ct
    (ctAddResidues Q ct ct_rot,
     ctMonomialMulResidues d' Q (2 * d' - 2 ^ r') (ctSubResidues Q ct ct_rot))

/-- Native breadth-first expansion layer applying `expandStepResidues` once to each ciphertext in
`cts` and concatenating all even branches before all odd branches, matching `ExpandTree.eval`
LSB-first indexing with zero bit-reversal. -/
@[expose] def expandLayerResidues (d' Q b ℓ r : ℕ)
    (ksk_r : List (List ℕ × List ℕ)) (cts : List (List ℕ × List ℕ)) :
    List (List ℕ × List ℕ) :=
  let steps := cts.map (expandStepResidues d' Q b ℓ r ksk_r)
  steps.map Prod.fst ++ steps.map Prod.snd

/-- Native full coefficient expansion over `m := min ksks.length (d'.size - 1)` levels, folding
`expandLayerResidues` over `r = 0, …, m - 1` from `[ct]`. Clamping `m` to `d'.size - 1` keeps the
output length `2 ^ m ≤ d' + 1` polynomial in unary `d'`. -/
@[expose] def expandResidues (d' Q b ℓ : ℕ)
    (ksks : List (List (List ℕ × List ℕ))) (ct : List ℕ × List ℕ) :
    List (List ℕ × List ℕ) :=
  let m := min ksks.length (d'.size - 1)
  (List.range m).foldl
    (fun cts r => expandLayerResidues d' Q b ℓ r (ksks.getD r []) cts) [ct]

/-! ### 2. Exact Semantic Equivalences -/

/-- `expandStepResidues` agrees with `expandStep` on canonical residue lists whenever `0 < Q`. -/
theorem expandStepResidues_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m') Q ℓ) (ct : Ciphertext (2 ^ m') Q) (hQ : 0 < Q) :
    expandStepResidues (2 ^ m') Q b ℓ r.val (kskResidues ksk_r) (ctResidues ct) =
      (ctResidues (expandStep hm b r ksk_r ct).even,
       ctResidues (expandStep hm b r ksk_r ct).odd) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hQ0 : (Q == 0) = false := beq_false_of_ne hQ.ne'
  have hr_min : min r.val ((2 ^ m').size - 1) = r.val := by
    rw [Nat.size_pow]
    exact Nat.min_eq_left (by omega)
  have hshr : 2 ^ m' >>> r.val + 1 = 2 ^ m' / 2 ^ r.val + 1 := by
    rw [Nat.shiftRight_eq_div_pow]
  have hodd : Odd (2 ^ m' / 2 ^ r.val + 1) :=
    odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
  dsimp only [expandStepResidues, expandStep]
  rw [hQ0]
  simp only [Bool.false_eq_true, ↓reduceIte, hr_min, hshr]
  rw [automorphKeySwitchResidues_eq b _ hodd ksk_r ct, ctAddResidues_eq, ctSubResidues_eq,
    ctMonomialMulResidues_eq]

/-- `expandLayerResidues` agrees with mapping `expandStep` across a canonical residue list and
placing all even branches before all odd branches whenever `p ≠ 0 → 0 < Q`. -/
theorem expandLayerResidues_eq {m m' Q ℓ p : ℕ} (hm : m ≤ m') (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m') Q ℓ) (cts : Fin p → Ciphertext (2 ^ m') Q)
    (hQ : p ≠ 0 → 0 < Q) :
    expandLayerResidues (2 ^ m') Q b ℓ r.val (kskResidues ksk_r)
        (List.ofFn fun i => ctResidues (cts i)) =
      List.ofFn (fun i => ctResidues (expandStep hm b r ksk_r (cts i)).even) ++
        List.ofFn (fun i => ctResidues (expandStep hm b r ksk_r (cts i)).odd) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp [expandLayerResidues]
  have hsteps :
      (List.ofFn fun i => ctResidues (cts i)).map
          (expandStepResidues (2 ^ m') Q b ℓ r.val (kskResidues ksk_r)) =
        List.ofFn fun i =>
          (ctResidues (expandStep hm b r ksk_r (cts i)).even,
           ctResidues (expandStep hm b r ksk_r (cts i)).odd) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i =>
      expandStepResidues_eq hm b r ksk_r (cts i) (hQ hp0)
  rw [expandLayerResidues, hsteps]
  dsimp only
  rw [List.map_ofFn, List.map_ofFn]
  rfl

private theorem foldl_expandLayer_ofFn {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (hQ : 0 < Q) :
    ∀ (k : ℕ) (hk : k ≤ m) (p : ℕ) (f : Fin (2 ^ p) → Ciphertext (2 ^ m') Q),
      ((List.range k).map (m - k + ·)).foldl
          (fun cts r =>
            expandLayerResidues (2 ^ m') Q b ℓ r ((expandKeyResidues ksks).getD r []) cts)
          (List.ofFn fun i => ctResidues (f i)) =
        List.ofFn fun t : Fin (2 ^ (p + k)) =>
          ctResidues ((expandBuild hm b ksks k hk
            (f ⟨t.val % 2 ^ p, Nat.mod_lt _ (Nat.two_pow_pos p)⟩)).eval
            ⟨t.val / 2 ^ p, Nat.div_lt_of_lt_mul (pow_add 2 p k ▸ t.isLt)⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk p f
    simp only [List.range_zero, List.map_nil, List.foldl_nil, expandBuild, ExpandTree.eval]
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    simp only [List.length_ofFn] at ht
    simp only [List.getElem_ofFn, Nat.add_zero]
    exact congrArg (fun i => ctResidues (f i)) (Fin.ext (Nat.mod_eq_of_lt ht).symm)
  | succ k ih =>
    intro hk p f
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let g : Fin (2 ^ (p + 1)) → Ciphertext (2 ^ m') Q := fun i =>
      if h : i.val < 2 ^ p then (expandStep hm b r (ksks.keys r) (f ⟨i.val, h⟩)).even
      else (expandStep hm b r (ksks.keys r)
        (f ⟨i.val - 2 ^ p, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h)
          ((pow_succ 2 p).trans (mul_two _) ▸ i.isLt)⟩)).odd
    have hsplit : (List.range (k + 1)).map (m - (k + 1) + ·) =
        r.val :: (List.range k).map (m - k + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg₂ List.cons rfl (List.map_congr_left fun x _ => by
        dsimp only [Function.comp_apply]
        omega)
    have hlayer : expandLayerResidues (2 ^ m') Q b ℓ r.val ((expandKeyResidues ksks).getD r.val [])
        (List.ofFn fun i => ctResidues (f i)) = List.ofFn fun i => ctResidues (g i) := by
      rw [expandKeyResidues, List.getD_ofFn_of_lt (fun s => kskResidues (ksks.keys s)) r.isLt [],
        expandLayerResidues_eq hm b r (ksks.keys r) f (fun _ => hQ)]
      refine List.ext_getElem (by simp [pow_succ, mul_two]) fun idx _ _ => ?_
      rw [List.getElem_append, List.getElem_ofFn]
      by_cases hlt : idx < 2 ^ p <;> simp [g, hlt]
    rw [hsplit, List.foldl_cons, hlayer, ih (by omega) (p + 1) g]
    refine List.ext_getElem
      (by simp only [List.length_ofFn, show p + 1 + k = p + (k + 1) by omega]) fun t _ _ => ?_
    simp only [List.getElem_ofFn, expandBuild, ExpandTree.eval]
    have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hdiv_mod : (t % 2 ^ (p + 1)) / 2 ^ p = (t / 2 ^ p) % 2 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have hmod_mod : (t % 2 ^ (p + 1)) % 2 ^ p = t % 2 ^ p :=
      Nat.mod_mod_of_dvd t ⟨2, by rw [pow_succ]⟩
    have hdiv_div : t / 2 ^ (p + 1) = (t / 2 ^ p) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    by_cases hpar : (t / 2 ^ p) % 2 = 0
    · have hlt : t % 2 ^ (p + 1) < 2 ^ p := (Nat.div_eq_zero_iff_lt hpos).mp (hdiv_mod.trans hpar)
      simp only [g, hlt, ↓reduceDIte, hpar, ↓reduceIte]
      have hidx : (⟨t % 2 ^ (p + 1), hlt⟩ : Fin (2 ^ p)) = ⟨t % 2 ^ p, Nat.mod_lt _ hpos⟩ :=
        Fin.ext ((Nat.mod_eq_of_lt hlt).symm.trans hmod_mod)
      rw [hidx]
      exact congrArg (fun j => ctResidues ((expandBuild hm b ksks k (by omega) _).eval j))
        (Fin.ext hdiv_div)
    · have hge : ¬ t % 2 ^ (p + 1) < 2 ^ p := fun h => hpar (by rw [← hdiv_mod, Nat.div_eq_of_lt h])
      have hdm := Nat.div_add_mod (t % 2 ^ (p + 1)) (2 ^ p)
      rw [show (t % 2 ^ (p + 1)) / 2 ^ p = 1 by omega, mul_one, hmod_mod] at hdm
      simp only [g, hge, ↓reduceDIte, hpar, ↓reduceIte]
      have hidx : (⟨t % 2 ^ (p + 1) - 2 ^ p,
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge)
            ((pow_succ 2 p).trans (mul_two _) ▸ Nat.mod_lt t (Nat.two_pow_pos (p + 1)))⟩ :
          Fin (2 ^ p)) = ⟨t % 2 ^ p, Nat.mod_lt _ hpos⟩ :=
        Fin.ext (Nat.sub_eq_of_eq_add' hdm.symm)
      rw [hidx]
      exact congrArg (fun j => ctResidues ((expandBuild hm b ksks k (by omega) _).eval j))
        (Fin.ext hdiv_div)

/-- `expandResidues` agrees with `expand` in exact natural leaf order (with zero bit-reversal)
whenever `m ≠ 0 → 0 < Q`. -/
theorem expandResidues_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ExpandKey m m' Q ℓ) (ct : Ciphertext (2 ^ m') Q) (hQ : m ≠ 0 → 0 < Q) :
    expandResidues (2 ^ m') Q b ℓ (expandKeyResidues ksks) (ctResidues ct) =
      List.ofFn fun j => ctResidues (expand hm b ksks ct j) := by
  have hm_min : min (expandKeyResidues ksks).length ((2 ^ m').size - 1) = m := by
    rw [expandKeyResidues, List.length_ofFn, Nat.size_pow]
    exact Nat.min_eq_left (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    simp [expandResidues, hm_min, expand, expandBuild, ExpandTree.eval]
  have h := foldl_expandLayer_ofFn hm b ksks (hQ hm0) m le_rfl 0 (fun _ => ct)
  rw [show (List.range m).map (m - m + ·) = List.range m by simp] at h
  rw [expandResidues, hm_min]
  refine (Eq.trans (by simp [List.ofFn_succ]) h).trans ?_
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_ofFn, expand, pow_zero, Nat.div_one]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem expandStepResidues_bounds (d' Q b ℓ r : ℕ)
    (ksk_r : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) :
    ((expandStepResidues d' Q b ℓ r ksk_r ct).1.1.length ≤ d' ∧
      (expandStepResidues d' Q b ℓ r ksk_r ct).1.2.length ≤ d' ∧
      (∀ v ∈ (expandStepResidues d' Q b ℓ r ksk_r ct).1.1, v < Q) ∧
      (∀ v ∈ (expandStepResidues d' Q b ℓ r ksk_r ct).1.2, v < Q)) ∧
    ((expandStepResidues d' Q b ℓ r ksk_r ct).2.1.length ≤ d' ∧
      (expandStepResidues d' Q b ℓ r ksk_r ct).2.2.length ≤ d' ∧
      (∀ v ∈ (expandStepResidues d' Q b ℓ r ksk_r ct).2.1, v < Q) ∧
      (∀ v ∈ (expandStepResidues d' Q b ℓ r ksk_r ct).2.2, v < Q)) := by
  by_cases hQ : Q = 0
  · subst hQ
    simp [expandStepResidues]
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
  have hQne : (Q == 0) = false := beq_false_of_ne hQ
  have hak := automorphKeySwitchResidues_bounds d' Q b ℓ (d' >>> min r (d'.size - 1) + 1)
    (fun _ => hQ) ksk_r ct
  have hadd_len {u v : List ℕ} (hv : v.length ≤ d') : (addResidues Q u v).length ≤ d' := by
    simp only [addResidues, List.length_map, List.length_zip]
    exact (Nat.min_le_right _ _).trans hv
  have hadd_lt {u v : List ℕ} : ∀ w ∈ addResidues Q u v, w < Q := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨_, _, rfl⟩
    exact Nat.mod_lt _ hQpos
  have hmon1 := monomialMulResidues_bounds d' Q (2 * d' - 2 ^ min r (d'.size - 1)) (fun _ => hQ)
    (ctSubResidues Q ct (automorphKeySwitchResidues d' Q b ℓ
      (d' >>> min r (d'.size - 1) + 1) ksk_r ct)).1
  have hmon2 := monomialMulResidues_bounds d' Q (2 * d' - 2 ^ min r (d'.size - 1)) (fun _ => hQ)
    (ctSubResidues Q ct (automorphKeySwitchResidues d' Q b ℓ
      (d' >>> min r (d'.size - 1) + 1) ksk_r ct)).2
  dsimp only [expandStepResidues]
  rw [hQne]
  exact ⟨⟨hadd_len hak.1, hadd_len hak.2.1, hadd_lt, hadd_lt⟩,
    ⟨hmon1.1, hmon2.1, hmon1.2, hmon2.2⟩⟩

/-- `expandStepResidues` is computable in uniform polynomial time with unary `d'` and binary
`Q`, `b`, `ℓ`, `r`, `ksk_r`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_expandStepResidues {α : Type} {enc : α ↪ List Bool}
    {d' Q b ℓ r : α → ℕ} {ksk_r : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd' : ComputableInPolyTime d' enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hksk : ComputableInPolyTime ksk_r enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => expandStepResidues (d' x) (Q x) (b x) (ℓ x) (r x) (ksk_r x) (ct x))
      enc (encProd encCtResidues encCtResidues) := by
  have hd'_bin : ComputableInPolyTime d' enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hd'
  have hr' : ComputableInPolyTime (fun x => min (r x) ((d' x).size - 1)) enc encUnary := by
    have hcomm : (fun x => min (r x) ((d' x).size - 1)) = fun x => min ((d' x).size - 1) (r x) :=
      funext fun _ => Nat.min_comm _ _
    rw [hcomm]
    exact ComputableInPolyTime.binary_min_unary'
      (by
        have hsz : ComputableInPolyTime (fun x => (d' x).size) enc encUnary :=
          ComputableInPolyTime.binary_size.comp hd'_bin
        realize_ppt) hr
  have hr'_bin : ComputableInPolyTime (fun x => min (r x) ((d' x).size - 1)) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hr'
  have hpow : ComputableInPolyTime (fun x => 2 ^ min (r x) ((d' x).size - 1)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hr'
  have hrot : ComputableInPolyTime
      (fun x => automorphKeySwitchResidues (d' x) (Q x) (b x) (ℓ x)
        (d' x >>> min (r x) ((d' x).size - 1) + 1) (ksk_r x) (ct x))
      enc encCtResidues := by
    have hk : ComputableInPolyTime
        (fun x => d' x >>> min (r x) ((d' x).size - 1) + 1) enc encNat := by
      have _ := ComputableInPolyTime.binary_shiftRight' hd'_bin hr'_bin
      realize_ppt
    realize_ppt
  have hzero : ComputableInPolyTime (fun x => Q x == 0) enc encBool := by realize_ppt
  unfold expandStepResidues
  dsimp only
  refine ComputableInPolyTime.ite hzero ?_ ?_
  · realize_ppt
  · realize_ppt

/-- `expandLayerResidues` is computable in uniform polynomial time with unary `d'` and binary
`Q`, `b`, `ℓ`, `r`, `ksk_r`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_expandLayerResidues {α : Type} {enc : α ↪ List Bool}
    {d' Q b ℓ r : α → ℕ} {ksk_r : α → List (List ℕ × List ℕ)}
    {cts : α → List (List ℕ × List ℕ)}
    (hd' : ComputableInPolyTime d' enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hksk : ComputableInPolyTime ksk_r enc encKeySwitchKeyResidues)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => expandLayerResidues (d' x) (Q x) (b x) (ℓ x) (r x) (ksk_r x) (cts x))
      enc (encList encCtResidues) := by
  have hsteps : ComputableInPolyTime
      (fun x => (cts x).map (expandStepResidues (d' x) (Q x) (b x) (ℓ x) (r x) (ksk_r x)))
      enc (encList (encProd encCtResidues encCtResidues)) :=
    ComputableInPolyTime.mapWithInput hcts (by fun_prop)
  unfold expandLayerResidues
  realize_ppt

/-- `expandResidues` is computable in uniform polynomial time with unary `d'` and binary `Q`, `b`,
`ℓ`, `ksks`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_expandResidues {α : Type} {enc : α ↪ List Bool}
    {d' Q b ℓ : α → ℕ} {ksks : α → List (List (List ℕ × List ℕ))} {ct : α → List ℕ × List ℕ}
    (hd' : ComputableInPolyTime d' enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksks : ComputableInPolyTime ksks enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => expandResidues (d' x) (Q x) (b x) (ℓ x) (ksks x) (ct x))
      enc (encList encCtResidues) := by
  let encPar := encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) (encList encKeySwitchKeyResidues))
  let par x := ((d' x, Q x), ((b x, ℓ x), ksks x))
  let step (p : (ℕ × ℕ) × ((ℕ × ℕ) × List (List (List ℕ × List ℕ))))
      (acc : List (List ℕ × List ℕ)) (r : ℕ) :=
    expandLayerResidues p.1.1 p.1.2 p.2.1.1 p.2.1.2 r (p.2.2.getD r []) acc
  have hm : ComputableInPolyTime (fun x => min (ksks x).length ((d' x).size - 1)) enc encUnary := by
    have _ := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hd')
    rw [show (fun x => min (ksks x).length ((d' x).size - 1)) =
      fun x => min ((d' x).size - 1) (ksks x).length from funext fun _ => Nat.min_comm _ _]
    exact ComputableInPolyTime.binary_min_unary' (by realize_ppt) (by realize_ppt)
  have _ : PolyBounded (fun x => (enc x).length) d' := by
    simpa only [encUnary_apply, List.length_replicate] using hd'.polyBounded_length
  have _ := hQ.polyBounded_length
  have _ := hct.polyBounded_length
  exact (ComputableInPolyTime.foldlWith_spec
    (encA := encUnary) (encB := encList encCtResidues) (encP := encPar) (par := par)
    (list := fun x => List.range (min (ksks x).length ((d' x).size - 1)))
    (init := fun x => [ct x]) (step := step) (by realize_ppt) (by fun_prop) (by realize_ppt)
    (by
      let encS := encProd (encProd encPar (encList encCtResidues)) encUnary
      have hr : ComputableInPolyTime (fun t : ((_ × _) × _) => t.2) encS encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ encUnary)
      have _ : ComputableInPolyTime (fun t => t.1.1.2.2.getD t.2 []) encS
          encKeySwitchKeyResidues := by realize_ppt
      exact computableInPolyTime_expandLayerResidues (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) hr (by realize_ppt) (by realize_ppt))
    (fun x pre acc => acc.length ≤ 2 ^ pre.length ∧ ∀ c ∈ acc, c = ct x ∨
      (c.1.length ≤ d' x ∧ c.2.length ≤ d' x ∧ (∀ v ∈ c.1, v < Q x) ∧ (∀ v ∈ c.2, v < Q x)))
    (fun _ => ⟨by simp, fun _ hc => Or.inl (List.mem_singleton.mp hc)⟩)
    (fun _ _ acc _ _ hinv => ⟨by
        rw [show (step _ acc _).length = 2 * acc.length by
          simp [step, expandLayerResidues, two_mul], List.length_append, List.length_singleton,
          pow_succ']
        exact Nat.mul_le_mul_left 2 hinv.1,
      fun _ hc => Or.inr <| by
        simp only [step, expandLayerResidues, List.mem_append, List.mem_map] at hc
        rcases hc with ⟨_, ⟨_, _, rfl⟩, rfl⟩ | ⟨_, ⟨_, _, rfl⟩, rfl⟩
        · exact (expandStepResidues_bounds _ _ _ _ _ _ _).1
        · exact (expandStepResidues_bounds _ _ _ _ _ _ _).2⟩)
    (size := fun x => (d' x + 1) * (2 * ((encCtResidues (ct x)).length +
      (3 * (d' x * (2 * (encNat (Q x)).length + 1)) + 1)) + 1)) (by growth_poly)
    (fun x pre acc hpre hinv =>
      length_encList_le_mul encCtResidues
        (hinv.1.trans ((Nat.pow_le_pow_right two_pos
          ((hpre.length_le.trans_eq List.length_range).trans (Nat.min_le_right _ _))).trans
          (by cases d' x with
            | zero => decide
            | succ k =>
              have h := Nat.sub_lt (Nat.size_pos.mpr (Nat.succ_pos k)) one_pos
              exact Nat.le_succ_of_le (Nat.le_of_not_lt (Nat.size_le.not.mp (not_le_of_gt h))))))
        fun c hc => (hinv.2 c hc).elim (· ▸ Nat.le_add_right _ _)
          fun hbd => (encCtResidues_length_le_of_bounds (d' x) (Q x) c hbd).trans
            (Nat.le_add_left _ _))).1

/-! ### 4. Concrete Non-Degenerate, Boundary, and Separation Witnesses -/

private noncomputable def witExpCt : Ciphertext 4 17 :=
  ⟨Negacyclic.ofCoeffs ![1, 2, 3, 4], Negacyclic.ofCoeffs ![5, 6, 7, 8]⟩

private noncomputable def witExpKey : ExpandKey 2 2 17 2 where
  keys
    | 0 => ⟨fun
      | 0 => ⟨Negacyclic.ofCoeffs ![1, 0, 2, 0], Negacyclic.ofCoeffs ![0, 3, 0, 1]⟩
      | 1 => ⟨Negacyclic.ofCoeffs ![2, 1, 0, 3], Negacyclic.ofCoeffs ![1, 0, 4, 0]⟩⟩
    | 1 => ⟨fun
      | 0 => ⟨Negacyclic.ofCoeffs ![3, 0, 1, 2], Negacyclic.ofCoeffs ![2, 1, 0, 0]⟩
      | 1 => ⟨Negacyclic.ofCoeffs ![0, 2, 3, 1], Negacyclic.ofCoeffs ![1, 3, 0, 2]⟩⟩

-- Active non-degenerate `m = 2, m' = 2, d' = 4, Q = 17, b = 2, ℓ = 2` witnesses with pinned
-- outputs and exact `*_eq` agreements for `expandStepResidues`, `expandLayerResidues`, and
-- `expandResidues`.
private example :
    let ksksR := expandKeyResidues witExpKey
    let ctR := ctResidues witExpCt
    let step0 := expandStepResidues 4 17 2 2 0 (ksksR.getD 0 []) ctR
    let lay0 := expandLayerResidues 4 17 2 2 0 (ksksR.getD 0 []) [ctR]
    let out := expandResidues 4 17 2 2 ksksR ctR
    step0 =
        (([1, 12, 4, 8], [16, 9, 6, 9]), ([9, 2, 0, 16], [3, 8, 7, 6])) ∧
      lay0 =
        [([1, 12, 4, 8], [16, 9, 6, 9]), ([9, 2, 0, 16], [3, 8, 7, 6])] ∧
      out =
        [([16, 9, 16, 11], [9, 4, 12, 5]), ([6, 0, 14, 6], [4, 7, 0, 6]),
         ([9, 5, 14, 2], [0, 13, 11, 3]), ([3, 9, 5, 13], [14, 6, 15, 8])] ∧
      step0 =
        (ctResidues (expandStep le_rfl 2 (0 : Fin 2) (witExpKey.keys 0) witExpCt).even,
         ctResidues (expandStep le_rfl 2 (0 : Fin 2) (witExpKey.keys 0) witExpCt).odd) ∧
      lay0 =
        List.ofFn (fun _ : Fin 1 =>
          ctResidues (expandStep le_rfl 2 (0 : Fin 2) (witExpKey.keys 0) witExpCt).even) ++
        List.ofFn (fun _ : Fin 1 =>
          ctResidues (expandStep le_rfl 2 (0 : Fin 2) (witExpKey.keys 0) witExpCt).odd) ∧
      out = List.ofFn fun j => ctResidues (expand le_rfl 2 witExpKey witExpCt j) := by
  intro ksksR ctR step0 lay0 out
  have hct : ctR = ([1, 2, 3, 4], [5, 6, 7, 8]) := by decide
  have hk0 : ksksR.getD 0 [] =
      [([1, 0, 2, 0], [0, 3, 0, 1]), ([2, 1, 0, 3], [1, 0, 4, 0])] := by decide
  have hk : ksksR =
      [[([1, 0, 2, 0], [0, 3, 0, 1]), ([2, 1, 0, 3], [1, 0, 4, 0])],
       [([3, 0, 1, 2], [2, 1, 0, 0]), ([0, 2, 3, 1], [1, 3, 0, 2])]] := by decide
  refine ⟨?_, ?_, ?_,
    expandStepResidues_eq le_rfl 2 (0 : Fin 2) (witExpKey.keys 0) witExpCt (by decide),
    ?_,
    expandResidues_eq le_rfl 2 witExpKey witExpCt (fun _ => by decide)⟩
  · change expandStepResidues 4 17 2 2 0 (ksksR.getD 0 []) ctR = _
    rw [hk0, hct]
    decide +kernel
  · change expandLayerResidues 4 17 2 2 0 (ksksR.getD 0 []) [ctR] = _
    rw [hk0, hct]
    decide +kernel
  · change expandResidues 4 17 2 2 ksksR ctR = _
    rw [hk, hct]
    decide +kernel
  · change expandLayerResidues 4 17 2 2 0 (ksksR.getD 0 []) [ctR] = _
    rw [show ksksR.getD 0 [] = kskResidues (witExpKey.keys 0) from
      List.getD_ofFn_of_lt (fun r => kskResidues (witExpKey.keys r)) (by decide : 0 < 2) []]
    simpa [List.ofFn_succ] using
      expandLayerResidues_eq (p := 1) le_rfl 2 (0 : Fin 2) (witExpKey.keys 0) (fun _ => witExpCt)
        (fun _ => by decide)

-- Boundary witnesses (`m = 0, Q = 0`; `p = 0, Q = 0`; `Q = 1`; `m < m'`; `b = 0, ℓ = 0`) and
-- concrete `≠` separations for `0 < Q` / `p ≠ 0 → 0 < Q` / `m ≠ 0 → 0 < Q`.
private example :
    let ct0 : Ciphertext 1 0 := 0
    let k0 : ExpandKey 0 0 0 0 := ⟨Fin.elim0⟩
    let ct1 : Ciphertext 2 1 := 0
    let k1 : ExpandKey 1 1 1 1 := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let k12 : ExpandKey 1 2 17 2 := ⟨fun _ => witExpKey.keys 0⟩
    let k00 : ExpandKey 1 1 17 0 := ⟨fun _ => ⟨Fin.elim0⟩⟩
    let ctQ0 : Ciphertext 2 0 := 0
    let kQ0 : ExpandKey 1 1 0 1 := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    expandResidues 1 0 0 0 (expandKeyResidues k0) (ctResidues ct0) =
        List.ofFn (fun j => ctResidues (expand le_rfl 0 k0 ct0 j)) ∧
      expandLayerResidues 2 0 0 1 0 (kskResidues (kQ0.keys 0)) [] = [] ∧
      expandStepResidues 2 1 0 1 0 (kskResidues (k1.keys 0)) (ctResidues ct1) =
        (ctResidues (expandStep le_rfl 0 (0 : Fin 1) (k1.keys 0) ct1).even,
         ctResidues (expandStep le_rfl 0 (0 : Fin 1) (k1.keys 0) ct1).odd) ∧
      expandResidues 4 17 2 2 (expandKeyResidues k12) (ctResidues witExpCt) =
        List.ofFn (fun j => ctResidues (expand (by decide : 1 ≤ 2) 2 k12 witExpCt j)) ∧
      expandResidues 2 17 0 0 (expandKeyResidues k00) (ctResidues (0 : Ciphertext 2 17)) =
        List.ofFn (fun j => ctResidues (expand le_rfl 0 k00 (0 : Ciphertext 2 17) j)) ∧
      expandStepResidues 2 0 0 1 0 (kskResidues (kQ0.keys 0)) (ctResidues ctQ0) ≠
        (ctResidues (expandStep le_rfl 0 (0 : Fin 1) (kQ0.keys 0) ctQ0).even,
         ctResidues (expandStep le_rfl 0 (0 : Fin 1) (kQ0.keys 0) ctQ0).odd) ∧
      expandLayerResidues 2 0 0 1 0 (kskResidues (kQ0.keys 0)) [ctResidues ctQ0] ≠
        List.ofFn (fun _ : Fin 1 =>
          ctResidues (expandStep le_rfl 0 (0 : Fin 1) (kQ0.keys 0) ctQ0).even) ++
        List.ofFn (fun _ : Fin 1 =>
          ctResidues (expandStep le_rfl 0 (0 : Fin 1) (kQ0.keys 0) ctQ0).odd) ∧
      expandResidues 2 0 0 1 (expandKeyResidues kQ0) (ctResidues ctQ0) ≠
        List.ofFn (fun j => ctResidues (expand le_rfl 0 kQ0 ctQ0 j)) := by
  intro ct0 k0 ct1 k1 k12 k00 ctQ0 kQ0
  refine ⟨expandResidues_eq le_rfl 0 k0 ct0 (fun h => absurd rfl h),
    by simp [expandLayerResidues],
    expandStepResidues_eq le_rfl 0 (0 : Fin 1) (k1.keys 0) ct1 (by decide),
    expandResidues_eq (by decide : 1 ≤ 2) 2 k12 witExpCt (fun _ => by decide),
    expandResidues_eq le_rfl 0 k00 0 (fun _ => by decide), ?_, ?_, ?_⟩
  · intro h
    have hlen := congrArg (fun p => p.1.1.length) h
    simp [expandStepResidues, ctResidues, polyResidues] at hlen
  · intro h
    have hlen := congrArg (fun l => (l.getD 0 ([], [])).1.length) h
    simp [expandLayerResidues, expandStepResidues, ctResidues, polyResidues] at hlen
  · intro h
    have hlen := congrArg (fun l => (l.getD 0 ([], [])).1.length) h
    have hmin : min 1 ((2 : ℕ).size - 1) = 1 := by decide
    simp only [expandResidues, expandKeyResidues, List.length_ofFn, hmin, List.range_one,
      List.foldl_cons, List.foldl_nil, expandLayerResidues, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getD_cons_zero, expandStepResidues,
      beq_self_eq_true, ↓reduceIte, List.length_nil] at hlen
    simp [ctResidues, polyResidues] at hlen

end Cslib.Crypto.RLWE.CoeffExpansion
