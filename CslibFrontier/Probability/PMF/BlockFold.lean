/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.IID

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Data.List.GetD

/-!
# Block-Sliced Uniform Coin Folds and Unit-Interval Expectation Helpers

Generic `PMF` lemmas for adaptive `Fin.foldlM` loops consuming disjoint fixed-length slices of a
uniform coin tape via `Cslib.BitString.listBlock`, together with unit-interval real expectation
comparison and iterated-sum identities over `PMF.bind`.

## Main results

* `Cslib.Probability.PMF.bind_uniformList_mul_foldlM`: averaging a `k`-round adaptive
  `Fin.foldlM` loop over `BitString.uniformList (k * r)` into independent per-round marginals.
* `Cslib.Probability.PMF.tsum_toReal_mul_le_bind_toOuterMeasure`,
  `Cslib.Probability.PMF.tsum_bind_uniform_unit_eq`: real-valued expectation comparison and
  dependent `(pool, coins)` iterated-sum splitting for `[0, 1]`-valued integrands.
* `Cslib.Probability.PMF.foldlM_append_map_indexed`,
  `Cslib.Probability.PMF.piFin_succ_last`,
  `Cslib.Probability.PMF.foldlM_append_eq_map_piFin`,
  `Cslib.Probability.PMF.piFin_prod_map_flatten`: append-only `Fin.foldlM` indexing, last-coordinate
  peeling for `PMF.piFin`, `PMF.piFin` equivalence, and 2D table flattening identities.

## References

* Builds natively on `CslibFrontier/Probability/BitString.lean`,
  `CslibFrontier/Probability/IID.lean`, and `CslibFrontier/Probability/PMF/RealExpect.lean`
  (Samuel Schlesinger), `CslibFrontier/Probability/PMF/Bind.lean`
  (Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Samuel Schlesinger),
  `CslibFrontier/Probability/PMF/Event.lean`
  (Josha Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger, Renfei Zhou), and
  `CslibFrontier/Probability/PMF/Expect.lean` (Samuel Schlesinger, Renfei Zhou) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0, commit
  `f2029186ac5cd2e15adf7808db57d4a43da22c89`).
-/

public section

namespace Cslib.Probability.PMF

open Cslib Cslib.BitString Cslib.Probability
open scoped ENNReal

/-- The `0`-th `r`-bit block of `c0 ++ rest` is `c0` when `c0.length = r`. -/
private theorem listBlock_append_zero {α : Type*} {r : ℕ} {c0 rest : List α} (hc0 : c0.length = r) :
    BitString.listBlock r (c0 ++ rest) 0 = c0 := by
  simp [BitString.listBlock, List.take_left' hc0]

/-- The `(i + 1)`-th `r`-bit block of `c0 ++ rest` is the `i`-th block of `rest` when
`c0.length = r`. -/
private theorem listBlock_append_succ {α : Type*} {r : ℕ} {c0 rest : List α} (hc0 : c0.length = r)
    (i : ℕ) : BitString.listBlock r (c0 ++ rest) (i + 1) = BitString.listBlock r rest i := by
  simp only [BitString.listBlock, Nat.succ_mul, Nat.add_comm (i * r), ← List.drop_drop,
    List.drop_left' hc0]

private theorem bind_uniformList_add_foldlM_step {S : Type} (m r base : ℕ) (st0 : S)
    (step : ℕ → S → List Bool → PMF S) :
    (BitString.uniformList r).bind (fun c0 =>
        ((BitString.uniformList (m * r)).map (c0 ++ ·)).bind fun coins =>
          Fin.foldlM (m + 1) (fun st i =>
            step (base + i.val) st (BitString.listBlock r coins i.val)) st0) =
      (BitString.uniformList r).bind fun c0 =>
        (step base st0 c0).bind fun st1 =>
          (BitString.uniformList (m * r)).bind fun rest =>
            Fin.foldlM m (fun st i =>
              step (base + 1 + i.val) st (BitString.listBlock r rest i.val)) st1 := by
  refine bind_congr_on_support _ _ _ fun c0 hc0 => ?_
  have hc0_len : c0.length = r := BitString.length_of_mem_support_uniformList hc0
  rw [PMF.bind_map, PMF.bind_comm]
  refine congrArg _ (funext fun rest => ?_)
  dsimp only [Function.comp_apply]
  rw [Fin.foldlM_succ]
  dsimp only
  rw [PMF.monad_bind_eq_bind]
  simp only [Fin.val_zero, Nat.add_zero, listBlock_append_zero hc0_len,
    show ∀ i : Fin m, BitString.listBlock r (c0 ++ rest) i.succ.val =
      BitString.listBlock r rest i.val from fun i => listBlock_append_succ hc0_len i.val,
    show ∀ i : Fin m, base + i.succ.val = base + 1 + i.val from fun i => by
      simp only [Fin.val_succ]
      omega]

/-- Averaging a `k`-round adaptive `Fin.foldlM` loop that consumes disjoint `r`-bit coin blocks
`BitString.listBlock r coins i.val` against `BitString.uniformList (k * r)` equals marginalizing
each round over `BitString.uniformList r` independently along any preserved invariant `Inv`. -/
theorem bind_uniformList_mul_foldlM {S : Type} (k r : ℕ) (init : S)
    (Inv : ℕ → S → Prop) (hInit : Inv 0 init)
    (step : ℕ → S → List Bool → PMF S) (stepMarg : ℕ → S → PMF S)
    (hInv : ∀ i < k, ∀ st, Inv i st → ∀ c, c.length = r →
      ∀ st' ∈ (step i st c).support, Inv (i + 1) st')
    (hstep : ∀ i < k, ∀ st, Inv i st → (BitString.uniformList r).bind (step i st) = stepMarg i st) :
    (BitString.uniformList (k * r)).bind (fun coins =>
        Fin.foldlM k (fun st i => step i.val st (BitString.listBlock r coins i.val)) init) =
      Fin.foldlM k (fun st i => stepMarg i.val st) init := by
  have haux : ∀ m : ℕ, ∀ (base : ℕ) (st0 : S), Inv base st0 →
      (∀ i < m, ∀ st, Inv (base + i) st → ∀ c, c.length = r →
        ∀ st' ∈ (step (base + i) st c).support, Inv (base + i + 1) st') →
      (∀ i < m, ∀ st, Inv (base + i) st →
        (BitString.uniformList r).bind (step (base + i) st) = stepMarg (base + i) st) →
      (BitString.uniformList (m * r)).bind (fun coins =>
          Fin.foldlM m (fun st i => step (base + i.val) st (BitString.listBlock r coins i.val))
            st0) =
        Fin.foldlM m (fun st i => stepMarg (base + i.val) st) st0 := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _
      simp [Fin.foldlM_zero]
    | succ m ih =>
      intro base st0 hst0 hInv' hmarg
      rw [Nat.succ_mul, Nat.add_comm (m * r), BitString.uniformList_add, PMF.bind_bind,
        bind_uniformList_add_foldlM_step]
      have hm0 : (BitString.uniformList r).bind (step base st0) = stepMarg base st0 := by
        simpa only [Nat.add_zero] using hmarg 0 (Nat.succ_pos m) st0 hst0
      rw [← PMF.bind_bind, hm0, Fin.foldlM_succ]
      dsimp only
      rw [PMF.monad_bind_eq_bind]
      simp only [Fin.val_zero, Nat.add_zero]
      refine bind_congr_on_support _ _ _ fun st1 hst1 => ?_
      obtain ⟨c0, hc0, hs0⟩ := (PMF.mem_support_bind_iff _ _ _).mp (hm0.symm ▸ hst1)
      have hst1_inv := hInv' 0 (Nat.succ_pos m) st0 hst0 c0
        (BitString.length_of_mem_support_uniformList hc0) st1 hs0
      have hsub := ih (base + 1) st1 hst1_inv
        (fun i hi st hst c hc st' hst' => by
          have heq : base + 1 + i = base + (i + 1) := by omega
          exact heq ▸ hInv' (i + 1) (Nat.succ_lt_succ hi) st (heq ▸ hst) c hc st' (heq ▸ hst'))
        (fun i hi st hst => by
          have heq : base + 1 + i = base + (i + 1) := by omega
          exact heq ▸ hmarg (i + 1) (Nat.succ_lt_succ hi) st (heq ▸ hst))
      simpa only [show ∀ (x : S) (j : Fin m), stepMarg (base + 1 + j.val) x =
        stepMarg (base + j.succ.val) x from fun _ j => congrArg (stepMarg · _) (by
          simp only [Fin.val_succ]
          omega)] using hsub
  simpa only [Nat.zero_add] using haux k 0 init hInit (by simpa using hInv) (by simpa using hstep)

/-- Pointwise expectation comparison against a `PMF.bind` outer-measure probability: if
`0 ≤ f x` and `f x ≤ ((ν x).toOuterMeasure E).toReal` for all `x`, then
`∑' x, (μ x).toReal * f x ≤ ((μ.bind ν).toOuterMeasure E).toReal`. -/
theorem tsum_toReal_mul_le_bind_toOuterMeasure {α β : Type} (μ : PMF α) (ν : α → PMF β)
    (E : Set β) (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ ((ν x).toOuterMeasure E).toReal) :
    (∑' x, (μ x).toReal * f x) ≤ ((μ.bind ν).toOuterMeasure E).toReal := by
  have hν1 (x : α) : ((ν x).toOuterMeasure E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.toOuterMeasure_le_one _ _)
  have hf_sum : Summable fun x => (μ x).toReal * f x :=
    PMF.summable_toReal_mul_of_abs_le μ f (C := 1) fun x _ =>
      (abs_of_nonneg (hf0 x)).trans_le ((hle x).trans (hν1 x))
  have hg_sum : Summable fun x => (μ x).toReal * ((ν x).toOuterMeasure E).toReal :=
    PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun x _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact hν1 x
  have hsum : (∑' x, (μ x).toReal * f x) ≤
      ∑' x, (μ x).toReal * ((ν x).toOuterMeasure E).toReal :=
    hf_sum.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg) hg_sum
  refine hsum.trans_eq ?_
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
  exact tsum_congr fun _ => ENNReal.toReal_mul.symm

/-- Iterated-sum identity splitting the expectation of any `[0, 1]`-valued function over the
dependent `(pool, coins)` distribution `μ.bind (fun b => (uniformList (coinLen b)).map (b, ·))`.
-/
theorem tsum_bind_uniform_unit_eq {β : Type*} (μ : PMF β) (coinLen : β → ℕ)
    (f : β → List Bool → ℝ) (h0 : ∀ b c, 0 ≤ f b c) (h1 : ∀ b c, f b c ≤ 1) :
    let joint := μ.bind fun b => (BitString.uniformList (coinLen b)).map (b, ·)
    (∑' q : β × List Bool, (joint q).toReal * f q.1 q.2) =
      ∑' b : β, (μ b).toReal *
        ∑' c : List Bool, (BitString.uniformList (coinLen b) c).toReal * f b c := by
  intro joint
  have hE : (∑' q : β × List Bool, joint q * ENNReal.ofReal (f q.1 q.2)) =
      ∑' b, μ b * ∑' c, BitString.uniformList (coinLen b) c * ENNReal.ofReal (f b c) := by
    rw [PMF.tsum_bind_mul]
    simp_rw [PMF.tsum_map_mul]
  have hto := congrArg ENNReal.toReal hE
  rw [ENNReal.tsum_toReal_eq (fun q =>
      ENNReal.mul_ne_top (joint.apply_ne_top q) ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun b => ENNReal.mul_ne_top (μ.apply_ne_top b)
      ((tsum_le_tsum fun c => mul_le_of_le_one_right zero_le
        (ENNReal.ofReal_le_one.mpr (h1 b c))).trans_lt
        (by rw [PMF.tsum_coe]; exact ENNReal.one_lt_top)).ne)] at hto
  refine (tsum_congr fun q => ?_).trans (hto.trans (tsum_congr fun b => ?_))
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _ _)]
  · rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq (fun c =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top)]
    exact congrArg _ (tsum_congr fun c => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _ _)])

/-- Mapping an index-dependent transformation over the accumulated list of an append-only
`Fin.foldlM` equals applying the transformation inside each step. -/
theorem foldlM_append_map_indexed {α β : Type} (k : ℕ) (step : ℕ → PMF α)
    (f : ℕ → α → β) (dflt : α) :
    (Fin.foldlM k (fun acc i => (step i.val).map (fun x => acc ++ [x])) []).map
        (fun xs => (List.range k).map fun i => f i (xs.getD i dflt)) =
      Fin.foldlM k (fun acc i => (step i.val).map (fun x => acc ++ [f i.val x])) [] := by
  have hlen : ∀ m (xs : List α),
      xs ∈ (Fin.foldlM m (fun acc (i : Fin m) => (step i.val).map (fun x => acc ++ [x])) []).support
      → xs.length = m := by
    intro m
    induction m with
    | zero =>
      intro xs hxs
      rw [Fin.foldlM_zero] at hxs
      rw [(PMF.mem_support_pure_iff _ _).mp hxs]
      rfl
    | succ m ih =>
      intro xs hxs
      rw [Fin.foldlM_succ_last] at hxs
      dsimp only at hxs
      simp_rw [Fin.val_castSucc, Fin.val_last, PMF.monad_bind_eq_bind] at hxs
      obtain ⟨prev, hprev, hxs'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hxs
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxs'
      simp [ih prev hprev]
  induction k with
  | zero => simp [Fin.foldlM_zero]
  | succ k ih =>
    rw [Fin.foldlM_succ_last, Fin.foldlM_succ_last]
    dsimp only
    simp_rw [Fin.val_castSucc, Fin.val_last, PMF.monad_bind_eq_bind]
    rw [PMF.map_bind, ← ih, PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun xs hxs => ?_
    have hxl := hlen k xs hxs
    simp only [PMF.map_comp, Function.comp_def, List.range_succ, List.map_append,
      List.map_singleton]
    refine congrArg (PMF.map · _) (funext fun x => congrArg₂ (· ++ ·) ?_ ?_)
    · refine List.map_congr_left fun i hi => ?_
      have hik : i < k := List.mem_range.mp hi
      rw [List.getD_eq_getElem (xs ++ [x]) dflt (by simp [hxl]; omega),
        List.getElem_append_left (by omega), List.getD_eq_getElem xs dflt (by omega)]
    · rw [List.getD_eq_getElem (xs ++ [x]) dflt (by simp [hxl]),
        List.getElem_append_right (by omega)]
      simp [hxl]

/-- Peeling the last coordinate `Fin.last k` out of `PMF.piFin f` draws the prefix `v : Fin k → β`
from `PMF.piFin (fun i => f i.castSucc)`, independently draws `a ← f (Fin.last k)`, and appends it
via `Fin.snoc v a`. -/
theorem piFin_succ_last {β : Type*} (k : ℕ) (f : Fin (k + 1) → PMF β) :
    PMF.piFin f = (PMF.piFin fun i : Fin k => f i.castSucc).bind fun v =>
      (f (Fin.last k)).map (Fin.snoc v) := by
  ext w
  rw [PMF.piFin_apply, Fin.prod_univ_castSucc, PMF.bind_apply,
    tsum_eq_single (Fin.init w) fun u hu => by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x =>
        ite_eq_right fun h => (hu (by rw [h, Fin.init_snoc])).elim, mul_zero],
    PMF.piFin_apply, PMF.map_apply, tsum_eq_single (w (Fin.last k)) fun x hx =>
      ite_eq_right fun h => (hx (by rw [h, Fin.snoc_last])).elim]
  simp [Fin.snoc_init_self, Fin.init]

/-- An append-only `Fin.foldlM` over `k` independent `PMF` steps equals the `List.ofFn` pushforward
of `PMF.piFin`. -/
theorem foldlM_append_eq_map_piFin {β : Type} (k : ℕ) (f : Fin k → PMF β) :
    Fin.foldlM k (fun acc i => (f i).map (fun x => acc ++ [x])) [] =
      (PMF.piFin f).map List.ofFn := by
  induction k with
  | zero =>
    rw [Fin.foldlM_zero]
    exact (PMF.map_const _ []).symm
  | succ k ih =>
    rw [Fin.foldlM_succ_last, piFin_succ_last, PMF.map_bind]
    dsimp only
    simp_rw [PMF.monad_bind_eq_bind]
    rw [ih (fun i => f i.castSucc), PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x => ?_)
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [Function.comp_apply, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases hlt : i < k
    · rw [dite_eq_left hlt]
      exact (Fin.snoc_castSucc (α := fun _ => β) x v ⟨i, hlt⟩).symm
    · obtain rfl : i = k := by
        simp at hi
        omega
      rw [dite_eq_right (lt_irrefl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      change x = Fin.snoc (α := fun _ => β) v x (Fin.last i)
      exact (Fin.snoc_last (α := fun _ => β) x v).symm

/-- Flattening a `G × T` nested `PMF.piFin` table equals the `List.ofFn` pushforward of the
`finProdFinEquiv`-indexed product `PMF.piFin`. -/
theorem piFin_prod_map_flatten {β : Type} (G T : ℕ) (f : Fin G → Fin T → PMF β) :
    (PMF.piFin fun idx : Fin (G * T) =>
        f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).map List.ofFn =
      (PMF.piFin fun j : Fin G => PMF.piFin fun r : Fin T => f j r).map
        fun C => (List.ofFn fun j => List.ofFn (C j)).flatten := by
  have hlaw :
      (PMF.piFin fun j : Fin G => PMF.piFin fun r : Fin T => f j r).map
          (fun C (idx : Fin (G * T)) =>
            C (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
        PMF.piFin fun idx : Fin (G * T) =>
          f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
    ext v
    rw [PMF.map_apply, PMF.piFin_apply,
      tsum_eq_single (fun j r => v (finProdFinEquiv (j, r))) fun C hC =>
        ite_eq_right fun h => (hC (funext fun j => funext fun r => by
          have := congrFun h (finProdFinEquiv (j, r))
          simpa using this.symm)).elim]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, ↓reduceIte, PMF.piFin_apply]
    rw [← Fintype.prod_prod_type']
    simpa [Equiv.symm_apply_apply] using
      Equiv.prod_comp finProdFinEquiv (fun i : Fin (G * T) =>
        (f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) (v i))
  rw [← hlaw, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun C => ?_)
  dsimp only [Function.comp_apply]
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => congrArg List.ofFn
    (funext fun r => ?_)))
  have hidx : (finProdFinEquiv (m := G) (n := T)).symm
      ⟨j.val * T + r.val, by nlinarith [j.isLt, r.isLt]⟩ = (j, r) :=
    finProdFinEquiv.symm_apply_eq.mpr
      (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]))
  simp [hidx]

end Cslib.Probability.PMF

end
