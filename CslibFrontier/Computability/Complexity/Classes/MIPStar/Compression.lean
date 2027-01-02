/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIPStar.SuccinctDesc
public import Mathlib.Data.ENat.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Kleene
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Foundations.Analysis.Asymptotics.SizeDominance
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Recursive compression and the value-form compressibility criterion

This module proves the abstract measure-growth recursive compression lemma (following the
recursive-compression pattern of [JNVWY2020], §12, Theorem 12.1) and the value-form
(complement-semidecider) compressibility criterion (inspired by `vidick/MIPRE-formalization` and
[JNVWY2020], §12) in `cslib-frontier`'s native `Turing.MultiTapeTM.Universal` model, using the
polynomial-time Kleene self-reference theorem
(`CslibFrontier/Computability/Machines/Turing/MultiTape/Halting/Kleene.lean`) and succinct
bit-query descriptions
(`CslibFrontier/Computability/Complexity/Classes/MIPStar/SuccinctDesc.lean`):

* `Cslib.Complexity.MIPStar.recursive_compression`: abstract measure-growth recursive compression
  criterion turning a polynomial-time compressor on succinct descriptions into a polynomial-time
  halting reduction.
* `Cslib.Complexity.MIPStar.compressibility_criterion_nested`,
  `Cslib.Complexity.MIPStar.compressibility_criterion`: value-form compressibility criteria in
  nested-class (`B₀ n ⊆ B₁ n` for `n₀ ≤ n`) and level-free (`A, B`) forms, replacing entanglement
  lower bounds with a semidecider for the complement of `B₁ n` and producing a polynomial target
  level `lam = C * (Universal.descLen e + 1) ^ K`.

## Main results

* `Cslib.Complexity.MIPStar.recursive_compression`: measure-growth recursive compression lemma.
* `Cslib.Complexity.MIPStar.compressibility_criterion_nested`,
  `Cslib.Complexity.MIPStar.compressibility_criterion`: value-form compressibility criteria with
  polynomial level parameter `lam = C * (Universal.descLen e + 1) ^ K`.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §12 (Theorem 12.1) for the measure-growth recursive compression
  pattern.
* Value-form (complement-semidecider) nested and level-free compressibility criterion informed by
  Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner (`Halting/RE`,
  `Tactic/EncLen`), Clément Trecourt (`Halting/UnboundedSearch`), Edward Lockhart
  (`Halting/UnboundedSearch`), and Karn Seth (`Complexity/PolyTime/Nat/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Turing.MultiTapeTM

/-! ### Private doubling level schedule and induction helpers -/

private def levels (R : ℕ) : ℕ → ℕ
  | 0 => R
  | k + 1 => 2 * levels R k + 1

private theorem levels_zero (R : ℕ) : levels R 0 = R := rfl

private theorem levels_succ (R k : ℕ) : levels R (k + 1) = 2 * levels R k + 1 := rfl

private theorem le_levels (R : ℕ) : ∀ k, R ≤ levels R k
  | 0 => le_rfl
  | k + 1 => by
    have ih := le_levels R k
    rw [levels_succ]
    omega

private theorem two_pow_le_levels {R : ℕ} (hR : 1 ≤ R) : ∀ k, 2 ^ k ≤ levels R k
  | 0 => hR
  | k + 1 => by
    have ih := two_pow_le_levels hR k
    rw [pow_succ', levels_succ]
    omega

private theorem two_pow_le_levels_succ (R : ℕ) : ∀ k, 2 ^ k ≤ levels R (k + 1)
  | 0 => by
    rw [pow_zero, levels_succ, levels_zero]
    omega
  | k + 1 => by
    have ih := two_pow_le_levels_succ R k
    rw [pow_succ', levels_succ]
    omega

private theorem le_size_levels (R : ℕ) : ∀ k, k ≤ (levels R k).size
  | 0 => Nat.zero_le _
  | k + 1 => Nat.succ_le_of_lt (Nat.lt_size.mpr (two_pow_le_levels_succ R k))

private abbrev LevelArg := Universal.Desc × (ℕ × ℕ)

private abbrev encLevelArg : LevelArg ↪ List Bool :=
  encProd Universal.eDesc (encProd encNat encNat)

private theorem length_encLevelArg_next_le (e : Universal.Desc) {m n : ℕ} (hmn : m ≤ n) :
    (encLevelArg (e, (m, 2 * n + 1))).length + 1 ≤
      4 * (Universal.descLen e + n.size + 1) := by
  have hms : m.size ≤ n.size := Nat.size_le_size hmn
  have hns : (2 * n + 1).size ≤ n.size + 1 := by
    refine Nat.size_le.mpr ?_
    have hlt := Nat.lt_size_self n
    rw [pow_succ']
    omega
  enc_len [encLevelArg, Universal.descLen, encNat_apply, Nat.size_eq_bits_len]

private theorem computableInPolyTime_poly_descLen (C K : ℕ) :
    ComputableInPolyTime (fun e : Universal.Desc => C * (Universal.descLen e + 1) ^ K)
      Universal.eDesc encNat := by
  have hid : ComputableInPolyTime (fun e : Universal.Desc => e)
      Universal.eDesc Universal.eDesc := by polytime
  have hlen : ComputableInPolyTime (fun e : Universal.Desc => Universal.descLen e + 1)
      Universal.eDesc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hid)))
      (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const C)
    (ComputableInPolyTime.binary_pow' hlen (ComputableInPolyTime.const K))

private theorem computableInPolyTime_levelEHalts :
    ComputableInPolyTime
      (fun q : Universal.Desc × LevelArg => (Universal.runWord q.2.1 [] q.2.2.2.size).isSome)
      (encProd Universal.eDesc encLevelArg) encBool := by
  let encQ := encProd Universal.eDesc encLevelArg
  have he : ComputableInPolyTime (fun q : Universal.Desc × LevelArg => q.2.1)
      encQ Universal.eDesc := by polytime
  have hsz : ComputableInPolyTime (fun q : Universal.Desc × LevelArg => q.2.2.2.size)
      encQ encUnary := ComputableInPolyTime.binary_size.comp (by polytime)
  exact ComputableInPolyTime.optionIsSome
    (Universal.computableInPolyTime_runWord he (ComputableInPolyTime.const []) hsz)

private theorem computableInPolyTime_nextLevelBitQuery :
    ComputableInPolyTime
      (fun q : Universal.Desc × LevelArg =>
        bitQueryDesc q.1 (encLevelArg (q.2.1, (q.2.2.1, 2 * q.2.2.2 + 1))))
      (encProd Universal.eDesc encLevelArg) Universal.eDesc := by
  let encQ := encProd Universal.eDesc encLevelArg
  have hnext : ComputableInPolyTime (fun q : Universal.Desc × LevelArg => 2 * q.2.2.2 + 1)
      encQ encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) (by polytime))
      (ComputableInPolyTime.const 1)
  have hm : ComputableInPolyTime (fun q : Universal.Desc × LevelArg => q.2.2.1) encQ encNat :=
    by polytime
  have he : ComputableInPolyTime (fun q : Universal.Desc × LevelArg => q.2.1)
      encQ Universal.eDesc := by polytime
  have hc : ComputableInPolyTime (fun q : Universal.Desc × LevelArg => q.1)
      encQ Universal.eDesc := by polytime
  exact computableInPolyTime_bitQueryDesc.comp
    (hc.prod (ComputableInPolyTime.encoding_comp (he.prod (hm.prod hnext))))

private theorem computableInPolyTime_eval_at_poly
    {body : Universal.Desc × LevelArg → List Bool}
    (hbody : ComputableInPolyTime body (encProd Universal.eDesc encLevelArg) encBits)
    (c : Universal.Desc) (C K : ℕ) :
    ComputableInPolyTime (fun e : Universal.Desc =>
        body (c, (e, (C * (Universal.descLen e + 1) ^ K, C * (Universal.descLen e + 1) ^ K))))
      Universal.eDesc encBits := by
  have hR := computableInPolyTime_poly_descLen C K
  have harg : ComputableInPolyTime
      (fun e : Universal.Desc => (c, (e, (C * (Universal.descLen e + 1) ^ K,
        C * (Universal.descLen e + 1) ^ K))))
      Universal.eDesc (encProd Universal.eDesc encLevelArg) :=
    (by polytime : ComputableInPolyTime (fun _ : Universal.Desc => c) _ _).prod
      ((by polytime : ComputableInPolyTime (fun e : Universal.Desc => e) _ _).prod (hR.prod hR))
  exact hbody.comp harg

private theorem level_backward_induction {R k : ℕ} {P : ℕ → Prop}
    (hbase : P (levels R k))
    (hstep : ∀ j < k, P (2 * levels R j + 1) → P (levels R j)) :
    P R := by
  suffices ∀ d ≤ k, P (levels R (k - d)) by simpa [levels_zero] using this k le_rfl
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hbase
  | succ d ih =>
    intro hd
    have hih := ih (by omega)
    rw [show k - d = k - (d + 1) + 1 by omega, levels_succ] at hih
    exact hstep (k - (d + 1)) (by omega) hih

private theorem exists_halting_level (R : ℕ) {d : Universal.Desc} {w : List Bool}
    (h : ∃ t, (Universal.runWord d w t).isSome = true) :
    ∃ k, (Universal.runWord d w (levels R k).size).isSome = true := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ht
  refine ⟨t, ?_⟩
  rw [Universal.runWord_mono (le_size_levels R t) ho]
  rfl

private theorem exists_succinct_level_threshold {c : Universal.Desc} {Cc Kc : ℕ}
    {body : Universal.Desc → ℕ → ℕ → List Bool}
    (hc : ∀ e m n, Universal.runWord c (encLevelArg (e, (m, n)))
      (Cc * ((encLevelArg (e, (m, n))).length + 1) ^ Kc) = some (body e m n))
    (n₀ C_s d_s : ℕ) :
    ∃ C_thr K_thr : ℕ, 1 ≤ C_thr ∧ n₀ ≤ C_thr ∧
      ∀ (e : Universal.Desc) {m n : ℕ}, m ≤ n →
        C_thr * (Universal.descLen e + 1) ^ K_thr ≤ n →
        let q := bitQueryDesc c (encLevelArg (e, (m, 2 * n + 1)))
        let y := body e m (2 * n + 1)
        n₀ ≤ n ∧ C_s * (Universal.descLen q + n.size + 1) ^ d_s ≤ n ∧
        IsSuccinctDesc bitQueryDeg q n y ∧ y.length ≤ n + 1 := by
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  obtain ⟨Cbl, hbl⟩ := descLen_bitQueryDesc_le
  let Ct := Cc * 4 ^ Kc
  let C_bq := Cbq * (Ct + Universal.descLen c + 5) ^ bitQueryDeg
  let C_sl := C_s * (Cbl * (Universal.descLen c + 5) ^ 2 + 2) ^ d_s
  let C_all := max (max Ct C_bq) C_sl
  let K_all := max (max Kc (max 1 Kc * bitQueryDeg)) (2 * d_s)
  obtain ⟨C₀, hC₀1, hC₀⟩ := Cslib.ForMathlib.Nat.exists_poly_add_size_le C_all K_all
  let C_thr := max C₀ n₀
  refine ⟨C_thr, K_all, hC₀1.trans (le_max_left _ _), le_max_right _ _, fun e m n hmn hn => ?_⟩
  set S := Universal.descLen e + n.size + 1
  have hS : 1 ≤ S := Nat.succ_pos _
  have hAll : C_all * S ^ K_all ≤ n := hC₀ (Universal.descLen e) n
    ((Nat.mul_le_mul_right _ (le_max_left C₀ n₀)).trans hn)
  have hlenArg : (encLevelArg (e, (m, 2 * n + 1))).length + 1 ≤ 4 * S :=
    length_encLevelArg_next_le e hmn
  have hrun := hc e m (2 * n + 1)
  have ht_le : Cc * ((encLevelArg (e, (m, 2 * n + 1))).length + 1) ^ Kc ≤ Ct * S ^ Kc :=
    (Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left hlenArg Kc)).trans_eq
      (by rw [Nat.mul_pow, Nat.mul_assoc])
  have hylen : (body e m (2 * n + 1)).length ≤ n + 1 :=
    (Universal.length_le_of_runWord_eq_some hrun).trans (ht_le.trans
      (((Nat.mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
        (Nat.pow_le_pow_right hS ((le_max_left _ _).trans (le_max_left _ _)))).trans hAll).trans
          (Nat.le_succ n)))
  have hbq_bd : Cbq * (Cc * ((encLevelArg (e, (m, 2 * n + 1))).length + 1) ^ Kc +
      Universal.descLen c + (encLevelArg (e, (m, 2 * n + 1))).length + 1) ^ bitQueryDeg ≤
      n + 1 := by
    have h1 : S ≤ S ^ max 1 Kc :=
      by simpa only [pow_one] using Nat.pow_le_pow_right hS (le_max_left 1 Kc)
    exact (((Nat.mul_le_mul_left Cbq (Nat.pow_le_pow_left
      (by nlinarith [ht_le, hlenArg, h1, Nat.pow_le_pow_right hS (le_max_right 1 Kc),
            Nat.one_le_pow (max 1 Kc) S hS] :
        Cc * ((encLevelArg (e, (m, 2 * n + 1))).length + 1) ^ Kc + Universal.descLen c +
          (encLevelArg (e, (m, 2 * n + 1))).length + 1 ≤
          (Ct + Universal.descLen c + 5) * S ^ max 1 Kc) _)).trans_eq
      (by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc])).trans
      ((Nat.mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (Nat.pow_le_pow_right hS ((le_max_right _ _).trans (le_max_left _ _)))).trans hAll)).trans
      (Nat.le_succ n)
  have hsl_bd : C_s * (Universal.descLen (bitQueryDesc c (encLevelArg (e, (m, 2 * n + 1)))) +
      n.size + 1) ^ d_s ≤ n := by
    have hsq := (Nat.pow_le_pow_left (by nlinarith [hlenArg, hS] :
      Universal.descLen c + (encLevelArg (e, (m, 2 * n + 1))).length + 1 ≤
        (Universal.descLen c + 5) * S) 2).trans_eq (Nat.mul_pow _ _ 2)
    have hdl : Universal.descLen (bitQueryDesc c (encLevelArg (e, (m, 2 * n + 1)))) +
        n.size + 1 ≤ (Cbl * (Universal.descLen c + 5) ^ 2 + 2) * S ^ 2 := by
      nlinarith [hbl c (encLevelArg (e, (m, 2 * n + 1))), hsq, (by nlinarith [hS] : S ≤ S ^ 2),
        (by omega : n.size + 1 ≤ S)]
    exact ((Nat.mul_le_mul_left C_s (Nat.pow_le_pow_left hdl d_s)).trans_eq
      (by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc])).trans
      ((Nat.mul_le_mul (le_max_right _ _ : C_sl ≤ C_all)
        (Nat.pow_le_pow_right hS (le_max_right _ _ : 2 * d_s ≤ K_all))).trans hAll)
  have hn0 : n₀ ≤ n := (le_max_right C₀ n₀).trans
    ((Nat.le_mul_of_pos_right C_thr (Nat.one_le_pow _ _ (Nat.succ_pos _))).trans hn)
  exact ⟨hn0, hsl_bd,
    hbq c _ _ _ n hrun (hylen.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) hbq_bd, hylen⟩

/-! ### Abstract measure-growth recursive compression lemma -/

/-- **Recursive compression lemma** in native `MultiTapeTM`:
given a measure `f : List Bool → ℕ∞`, a language `A` with distinguished witness `y₀ ∈ A`, and a
polynomial-time compressor `Compr` that increases `f` to at least `max (f x) n` and preserves `A`
on succinct descriptions above threshold `n₀`, there is a polynomial-time reduction `g` from empty-
input halting (`e.Halts []`) sending halting descriptions into `A` and non-halting descriptions to
`f (g e) = ⊤`. -/
theorem recursive_compression
    (f : List Bool → ℕ∞) (A : Set (List Bool)) (n₀ : ℕ)
    (y₀ : List Bool) (hy₀ : y₀ ∈ A)
    (C_s d_s : ℕ)
    (Compr : Universal.Desc × ℕ → List Bool)
    (hCompr_pt : ComputableInPolyTime Compr (encProd Universal.eDesc encNat) encBits)
    (hCompr : ∀ (c : Universal.Desc) (x : List Bool) (n : ℕ),
      n₀ ≤ n → C_s * (Universal.descLen c + n.size + 1) ^ d_s ≤ n →
      IsSuccinctDesc bitQueryDeg c n x → x.length ≤ n + 1 →
        max (f x) (n : ℕ∞) ≤ f (Compr (c, n)) ∧ (x ∈ A → Compr (c, n) ∈ A)) :
    ∃ g : Universal.Desc → List Bool,
      ComputableInPolyTime g Universal.eDesc encBits ∧
      ∀ e : Universal.Desc,
        (e.Halts [] → g e ∈ A) ∧ (¬ e.Halts [] → f (g e) = ⊤) := by
  classical
  let encQ := encProd Universal.eDesc encLevelArg
  let decBody : Universal.Desc × LevelArg → List Bool := fun q =>
    if (Universal.runWord q.2.1 [] q.2.2.2.size).isSome then y₀
    else Compr (bitQueryDesc q.1 (encLevelArg (q.2.1, (q.2.2.1, 2 * q.2.2.2 + 1))), q.2.2.2)
  have hdec_pt : ComputableInPolyTime decBody encQ encBits :=
    ComputableInPolyTime.ite' computableInPolyTime_levelEHalts (ComputableInPolyTime.const y₀)
      (hCompr_pt.comp (computableInPolyTime_nextLevelBitQuery.prod (by polytime)))
  obtain ⟨c, Cc, Kc, hc⟩ := Universal.exists_polyTime_selfRef hdec_pt
  obtain ⟨C_thr, K_thr, hC1, _, hstep⟩ := exists_succinct_level_threshold
    (body := fun e m n => decBody (c, (e, (m, n)))) (fun e m n => hc (e, (m, n))) n₀ C_s d_s
  let R (e : Universal.Desc) : ℕ := C_thr * (Universal.descLen e + 1) ^ K_thr
  let g (e : Universal.Desc) : List Bool := decBody (c, (e, (R e, R e)))
  refine ⟨g, computableInPolyTime_eval_at_poly hdec_pt c C_thr K_thr, fun e => ?_⟩
  have hR1 : 1 ≤ R e := Nat.mul_pos hC1 (Nat.one_le_pow _ _ (Nat.succ_pos _))
  refine ⟨fun hHalts => ?_, fun hNoHalt => ?_⟩
  · have hex := exists_halting_level (R e)
      ((Universal.exists_runWord_isSome_iff_halts (w := [])).mpr hHalts)
    refine level_backward_induction (R := R e) (k := Nat.find hex)
      (P := fun n => decBody (c, (e, (R e, n))) ∈ A) ?_ fun j hj hnext => ?_
    · simp only [decBody, Nat.find_spec hex, ↓reduceIte]
      exact hy₀
    · have hno : (Universal.runWord e [] (levels (R e) j).size).isSome = false :=
        Bool.eq_false_iff.mpr (Nat.find_min hex hj)
      obtain ⟨hn0, hsl, hsucc, hyl⟩ := hstep e (le_levels (R e) j) (le_levels (R e) j)
      simp only [decBody, hno, Bool.false_eq_true, ↓reduceIte]
      exact (hCompr _ _ _ hn0 hsl hsucc hyl).2 hnext
  · have hno (j : ℕ) : (Universal.runWord e [] (levels (R e) j).size).isSome = false :=
      Bool.eq_false_iff.mpr fun h =>
        hNoHalt ((Universal.exists_runWord_isSome_iff_halts (w := [])).mp ⟨_, h⟩)
    have hge (k : ℕ) : (k : ℕ∞) ≤ f (g e) := by
      have hlev : (levels (R e) k : ℕ∞) ≤ f (g e) :=
        level_backward_induction (R := R e) (k := k)
          (P := fun n => (levels (R e) k : ℕ∞) ≤ f (decBody (c, (e, (R e, n)))))
          (by
            obtain ⟨hn0, hsl, hsucc, hyl⟩ := hstep e (le_levels (R e) k) (le_levels (R e) k)
            simp only [decBody, hno k, Bool.false_eq_true, ↓reduceIte]
            exact le_trans (le_max_right _ _) (hCompr _ _ _ hn0 hsl hsucc hyl).1)
          (fun j _ hnext => by
            obtain ⟨hn0, hsl, hsucc, hyl⟩ := hstep e (le_levels (R e) j) (le_levels (R e) j)
            simp only [decBody, hno j, Bool.false_eq_true, ↓reduceIte]
            exact hnext.trans ((le_max_left _ _).trans (hCompr _ _ _ hn0 hsl hsucc hyl).1))
      exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self.le.trans (two_pow_le_levels hR1 k)))
        hlev
    cases hfg : f (g e) with
    | top => rfl
    | coe m =>
      have hm := hge (m + 1)
      rw [hfg] at hm
      exact absurd (ENat.natCast_le_natCast.mp hm) (by omega)

/-! ### Value-form compressibility criterion (nested and level-free) -/

private abbrev SearchQuery := (Universal.Desc × Universal.Desc) × ℕ

private abbrev encSearchQuery : SearchQuery ↪ List Bool :=
  encProd (encProd Universal.eDesc Universal.eDesc) encNat

private theorem exists_searchDesc (S : Universal.Desc) :
    ∃ uS : Universal.Desc,
      ∀ (c' e : Universal.Desc) (m : ℕ),
        (∃ t, (Universal.runWord uS (encSearchQuery ((c', e), m)) t).isSome = true) ↔
          ∃ x t, Universal.runWord c' (encLevelArg (e, (m, m))) t = some x ∧
            S.Halts ((encProd encBits encNat (x, m)).map Universal.eBit) := by
  let encA := encProd encSearchQuery encUnary
  let bodyFn : (SearchQuery × ℕ) → List Bool → Option (List Bool) :=
    fun r x => Universal.runWord S (encProd encBits encNat (x, r.1.2)) r.2
  let step : SearchQuery → ℕ → Option (List Bool) := fun q s =>
    (Universal.runWord q.1.1 (encLevelArg (q.1.2, (q.2, q.2))) s).elim none (bodyFn (q, s))
  have hstep : ComputableInPolyTime (fun r : SearchQuery × ℕ => step r.1 r.2)
      encA (encSilentOption encBits) := by
    have harg : ComputableInPolyTime
        (fun r : SearchQuery × ℕ => encLevelArg (r.1.1.2, (r.1.2, r.1.2))) encA encBits :=
      ComputableInPolyTime.encoding_comp (by polytime)
    have hrunC := Universal.computableInPolyTime_runWord
      (by polytime : ComputableInPolyTime (fun r : SearchQuery × ℕ => r.1.1.1) encA Universal.eDesc)
      harg (by polytime : ComputableInPolyTime (fun r : SearchQuery × ℕ => r.2) encA encUnary)
    have hrunS : ComputableInPolyTime (fun p : (SearchQuery × ℕ) × List Bool => bodyFn p.1 p.2)
        (encProd encA encBits) (encSilentOption encBits) :=
      Universal.computableInPolyTime_runWord (ComputableInPolyTime.const S)
        (ComputableInPolyTime.encoding_comp (by polytime)) (by polytime)
    exact (hrunC.optionElimWithInput (ComputableInPolyTime.const none) hrunS).of_enc_eq fun _ => rfl
  obtain ⟨k, State, _, tm, _, _, -, hhalts⟩ := exists_unboundedSearch hstep
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨Universal.desc eS Universal.eBit tm, fun c' e m => ?_⟩
  rw [Universal.exists_runWord_isSome_iff_halts, Universal.Desc.halts_desc, hhalts]
  refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨x, t₁, hC, hSH⟩ => ?_⟩
  · cases hC : Universal.runWord c' (encLevelArg (e, (m, m))) t with
    | none =>
      simp only [step, hC, Option.elim_none] at ht
      cases ht
    | some x =>
      simp only [step, bodyFn, hC, Option.elim_some] at ht
      exact ⟨x, t, hC, Universal.exists_runWord_isSome_iff_halts.mp ⟨t, ht⟩⟩
  · obtain ⟨t₂, ht₂⟩ := Universal.exists_runWord_isSome_iff_halts.mpr hSH
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ht₂
    refine ⟨max t₁ t₂, ?_⟩
    simp only [step, bodyFn, Universal.runWord_mono (le_max_left t₁ t₂) hC, Option.elim_some,
      Universal.runWord_mono (le_max_right t₁ t₂) ho, Option.isSome_some]

/-- **Value-form compressibility criterion (nested-class form)** in native `Turing.MultiTapeTM`:
given per-level classes `A, B₀, B₁ : ℕ → Set (List Bool)` with `B₀ n ⊆ B₁ n` for `n₀ ≤ n`, base
witnesses `yYes ∈ A n` and `yNo ∈ B₀ n` above `n₀`, a universal semidecider `S` for `x ∉ B₁ n` on
levels `n₀ ≤ n`, and a polynomial-time compressor `Compr` preserving `A` and `B₀` from level
`2 n + 1` down to `n` on succinct descriptions of length `≤ n + 1`, there is a polynomial-time
reduction `g` from empty-input halting (`e.Halts []`) and polynomial level parameters `C, K` with
`lam = C * (Universal.descLen e + 1) ^ K ≥ n₀`, `g e ∈ A lam` on halting `e`, and `g e ∈ B₁ lam`
on non-halting `e`. -/
theorem compressibility_criterion_nested
    (A B₀ B₁ : ℕ → Set (List Bool)) (n₀ : ℕ) (hsub : ∀ n, n₀ ≤ n → B₀ n ⊆ B₁ n)
    (yYes : List Bool) (hyes : ∀ n, n₀ ≤ n → yYes ∈ A n)
    (yNo : List Bool) (hno : ∀ n, n₀ ≤ n → yNo ∈ B₀ n)
    (S : Universal.Desc)
    (hS : ∀ (x : List Bool) (n : ℕ), n₀ ≤ n →
      (S.Halts ((encProd encBits encNat (x, n)).map Universal.eBit) ↔ x ∉ B₁ n))
    (C_s d_s : ℕ)
    (Compr : Universal.Desc × ℕ → List Bool)
    (hCompr_pt : ComputableInPolyTime Compr (encProd Universal.eDesc encNat) encBits)
    (hCompr : ∀ (c : Universal.Desc) (x : List Bool) (n : ℕ),
      n₀ ≤ n → C_s * (Universal.descLen c + n.size + 1) ^ d_s ≤ n →
      IsSuccinctDesc bitQueryDeg c n x → x.length ≤ n + 1 →
        (x ∈ A (2 * n + 1) → Compr (c, n) ∈ A n) ∧ (x ∈ B₀ (2 * n + 1) → Compr (c, n) ∈ B₀ n)) :
    ∃ (g : Universal.Desc → List Bool) (C K : ℕ),
      ComputableInPolyTime g Universal.eDesc encBits ∧
      ∀ e : Universal.Desc,
        let lam := C * (Universal.descLen e + 1) ^ K
        n₀ ≤ lam ∧
        (e.Halts [] → g e ∈ A lam) ∧
        (¬ e.Halts [] → g e ∈ B₁ lam) := by
  classical
  obtain ⟨uS, huS⟩ := exists_searchDesc S
  let decBody : Universal.Desc × LevelArg → List Bool := fun q =>
    if (Universal.runWord q.2.1 [] q.2.2.2.size).isSome then yYes
    else if (Universal.runWord uS (encSearchQuery ((q.1, q.2.1), q.2.2.1))
        q.2.2.2.size).isSome then yNo
    else Compr (bitQueryDesc q.1 (encLevelArg (q.2.1, (q.2.2.1, 2 * q.2.2.2 + 1))), q.2.2.2)
  have hdec_pt : ComputableInPolyTime decBody (encProd Universal.eDesc encLevelArg) encBits :=
    ComputableInPolyTime.ite' computableInPolyTime_levelEHalts (ComputableInPolyTime.const yYes)
      (ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome
        (Universal.computableInPolyTime_runWord (ComputableInPolyTime.const uS)
          (ComputableInPolyTime.encoding_comp (by polytime : ComputableInPolyTime
            (fun q : Universal.Desc × LevelArg => ((q.1, q.2.1), q.2.2.1)) _ encSearchQuery))
          (ComputableInPolyTime.binary_size.comp (by polytime : ComputableInPolyTime
            (fun q : Universal.Desc × LevelArg => q.2.2.2) _ encNat))))
        (ComputableInPolyTime.const yNo)
        (hCompr_pt.comp (computableInPolyTime_nextLevelBitQuery.prod (by polytime))))
  obtain ⟨c, Cc, Kc, hc⟩ := Universal.exists_polyTime_selfRef hdec_pt
  obtain ⟨C_thr, K_thr, _, hCn₀, hstep⟩ := exists_succinct_level_threshold
    (body := fun e m n => decBody (c, (e, (m, n)))) (fun e m n => hc (e, (m, n))) n₀ C_s d_s
  let R (e : Universal.Desc) : ℕ := C_thr * (Universal.descLen e + 1) ^ K_thr
  have hR_ge (e : Universal.Desc) : n₀ ≤ R e :=
    hCn₀.trans (Nat.le_mul_of_pos_right C_thr (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hnoSearch (e : Universal.Desc)
      (hexS : ∃ m, (Universal.runWord uS (encSearchQuery ((c, e), R e))
        (levels (R e) m).size).isSome = true)
      (hnoE : ∀ j ≤ Nat.find hexS, (Universal.runWord e [] (levels (R e) j).size).isSome = false) :
      False :=
    (hS (decBody (c, (e, (R e, R e)))) (R e) (hR_ge e)).mp
      (let ⟨x, _, hcx, hSH⟩ := (huS c e (R e)).mp ⟨_, Nat.find_spec hexS⟩
       Universal.runWord_eq_of_eq_some hcx (hc (e, (R e, R e))) ▸ hSH)
      (hsub (R e) (hR_ge e) (level_backward_induction (R := R e) (k := Nat.find hexS)
        (P := fun n => decBody (c, (e, (R e, n))) ∈ B₀ n)
        (by simpa only [decBody, hnoE _ le_rfl, Nat.find_spec hexS, Bool.false_eq_true, ↓reduceIte]
          using hno _ (hstep e (le_levels (R e) _) (le_levels (R e) _)).1)
        fun j hj hih => by
          obtain ⟨hn0, hsl, hsucc, hyl⟩ := hstep e (le_levels (R e) j) (le_levels (R e) j)
          simpa only [decBody, hnoE j (le_of_lt hj), Bool.eq_false_iff.mpr (Nat.find_min hexS hj),
            Bool.false_eq_true, ↓reduceIte] using (hCompr _ _ _ hn0 hsl hsucc hyl).2 hih))
  refine ⟨fun e => decBody (c, (e, (R e, R e))), C_thr, K_thr,
    computableInPolyTime_eval_at_poly hdec_pt c C_thr K_thr, fun e =>
    ⟨hR_ge e, fun hHalts => ?_, fun hNoHalt => Classical.byContradiction fun hnotB => hnoSearch e
      (exists_halting_level (R e)
        ((huS c e (R e)).mpr ⟨_, _, hc (e, (R e, R e)), (hS _ (R e) (hR_ge e)).mpr hnotB⟩))
      fun j _ => Bool.eq_false_iff.mpr fun h =>
        hNoHalt ((Universal.exists_runWord_isSome_iff_halts (w := [])).mp ⟨_, h⟩)⟩⟩
  have hex := exists_halting_level (R e)
    ((Universal.exists_runWord_isSome_iff_halts (w := [])).mpr hHalts)
  refine level_backward_induction (R := R e) (k := Nat.find hex)
    (P := fun n => decBody (c, (e, (R e, n))) ∈ A n)
    (by simpa only [decBody, Nat.find_spec hex, ↓reduceIte] using
      hyes _ (hstep e (le_levels (R e) _) (le_levels (R e) _)).1)
    fun j hj hih => by
      obtain ⟨hn0, hsl, hsucc, hyl⟩ := hstep e (le_levels (R e) j) (le_levels (R e) j)
      simpa only [decBody, Bool.eq_false_iff.mpr (Nat.find_min hex hj),
        Bool.eq_false_iff.mpr fun hT => hnoSearch e ⟨j, hT⟩ fun i hi =>
          Bool.eq_false_iff.mpr (Nat.find_min hex
            (lt_of_le_of_lt (hi.trans (Nat.find_min' ⟨j, hT⟩ hT)) hj)),
        Bool.false_eq_true, ↓reduceIte] using (hCompr _ _ _ hn0 hsl hsucc hyl).1 hih

/-- **Level-free value-form compressibility criterion** in native `Turing.MultiTapeTM`:
for fixed languages `A, B : Set (List Bool)` with witnesses `yYes ∈ A`, `yNo ∈ B`, a universal
semidecider `S` for `x ∉ B`, and a polynomial-time compressor `Compr` preserving `A` and `B` on
succinct descriptions of length `≤ n + 1`, empty-input halting reduces in polynomial time to
`(A, B)`. -/
theorem compressibility_criterion
    (A B : Set (List Bool))
    (yYes : List Bool) (hyes : yYes ∈ A)
    (yNo : List Bool) (hno : yNo ∈ B)
    (S : Universal.Desc)
    (hS : ∀ x : List Bool, S.Halts (x.map Universal.eBit) ↔ x ∉ B)
    (Compr : Universal.Desc × ℕ → List Bool)
    (hCompr_pt : ComputableInPolyTime Compr (encProd Universal.eDesc encNat) encBits)
    (hCompr : ∀ (c : Universal.Desc) (x : List Bool) (n : ℕ),
      IsSuccinctDesc bitQueryDeg c n x → x.length ≤ n + 1 →
        (x ∈ A → Compr (c, n) ∈ A) ∧ (x ∈ B → Compr (c, n) ∈ B)) :
    ∃ g : Universal.Desc → List Bool,
      ComputableInPolyTime g Universal.eDesc encBits ∧
      ∀ e : Universal.Desc, (e.Halts [] → g e ∈ A) ∧ (¬ e.Halts [] → g e ∈ B) := by
  have hRE : IsRE {p : List Bool × ℕ | p.1 ∉ B} (encProd encBits encNat) := by
    have hEq : {p : List Bool × ℕ | p.1 ∉ B} =
        {p : List Bool × ℕ | ∃ t, (Universal.runWord S p.1 t).isSome = true} := by
      ext ⟨x, n⟩
      simp only [Set.mem_ofPred_eq, ← hS x, Universal.exists_runWord_isSome_iff_halts]
    rw [hEq]
    exact isRE_setOf_exists (ComputableInPolyTime.optionIsSome
      (Universal.computableInPolyTime_runWord (ComputableInPolyTime.const S)
        (by polytime) (by polytime)))
  obtain ⟨S', hS'⟩ := exists_desc_of_isRE hRE
  obtain ⟨g, _, _, hg_pt, hg⟩ := compressibility_criterion_nested (fun _ => A) (fun _ => B)
    (fun _ => B) 0 (fun _ _ => subset_rfl) yYes (fun _ _ => hyes) yNo (fun _ _ => hno) S'
    (fun x n _ => by
      rw [← Universal.exists_runWord_isSome_iff_halts, ← hS' (x, n)]
      rfl)
    0 0 Compr hCompr_pt (fun c x n _ _ hsucc hlen => hCompr c x n hsucc hlen)
  exact ⟨g, hg_pt, fun e => ⟨(hg e).2.1, (hg e).2.2⟩⟩

/-! ### Non-vacuity and boundary witnesses -/

-- Doubling levels work down to `R = 0` (`levels 0 3 = 7`, `3 ≤ 7.size`) as well as `R ≥ 1`.
private example :
    levels 0 3 = 7 ∧ 3 ≤ (levels 0 3).size ∧
    levels 3 2 = 15 ∧ 2 ^ 2 ≤ levels 3 2 ∧ 2 ≤ (levels 3 2).size :=
  ⟨rfl, le_size_levels 0 3, rfl, two_pow_le_levels (by omega : 1 ≤ 3) 2, le_size_levels 3 2⟩

-- Concrete trivial-measure instantiation of `recursive_compression`.
private example :
    ∃ g : Universal.Desc → List Bool,
      ComputableInPolyTime g Universal.eDesc encBits ∧
      ∀ e : Universal.Desc,
        (e.Halts [] → g e ∈ (Set.univ : Set (List Bool))) ∧
        (¬ e.Halts [] → (⊤ : ℕ∞) = ⊤) :=
  recursive_compression (fun _ => (⊤ : ℕ∞)) Set.univ 0 [] trivial 0 0 (fun _ => [])
    (ComputableInPolyTime.const []) (fun _ _ _ _ _ _ _ => ⟨le_top, fun _ => trivial⟩)

-- Concrete instantiation of `compressibility_criterion` with a non-halting semidecider for `∅`.
private example :
    ∃ g : Universal.Desc → List Bool,
      ComputableInPolyTime g Universal.eDesc encBits ∧
      ∀ e : Universal.Desc,
        (e.Halts [] → g e ∈ (Set.univ : Set (List Bool))) ∧
        (¬ e.Halts [] → g e ∈ (Set.univ : Set (List Bool))) := by
  have hRE : IsRE (∅ : Set (List Bool)) encBits := by
    have hEq : (∅ : Set (List Bool)) = {x : List Bool | ∃ _t : ℕ, false = true} := by
      ext x
      simp
    rw [hEq]
    exact isRE_setOf_exists (ComputableInPolyTime.const false)
  obtain ⟨S, hS⟩ := exists_desc_of_isRE hRE
  refine compressibility_criterion Set.univ Set.univ [] trivial [] trivial S (fun x => ?_)
    (fun _ => []) (ComputableInPolyTime.const [])
    (fun _ _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
  rw [← Universal.exists_runWord_isSome_iff_halts]
  simpa only [encBits_apply, Set.mem_empty_iff_false, Set.mem_univ, not_true_eq_false] using
    (hS x).symm

end Cslib.Complexity.MIPStar
