/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.FoldConst
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Pigeonhole
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.OfFnGetD
import Mathlib.Data.List.GetD

/-!
# Powerset-propagation reachability for fixed-domain cycle-consistency

For fixed domain size `d : ℕ`, this module implements exact powerset-propagation reachability over
the `n × 2 ^ d` state space `Fin n × Fin (2 ^ d)` (represented as a `List (List Bool)` table of
`n` rows of fixed length `2 ^ d`). Starting from the singleton state `(x, {a})`, `n * 2 ^ d`
breadth-first expansion rounds compute all reachable subset states `(y, S)` obtainable as
`pathImage d p {a}` along valid constraint paths `p` from `x` to `y`.

Checking that every reachable subset state `(x, mask)` at `x` has bit `a` set is unconditionally
equivalent to `∀ p, I.IsPath x x p → (a, a) ∈ pathRel d p`, and runs in native multi-tape
polynomial time for every fixed `d : ℕ` without computing `2 ^ a` on unbounded dynamic `a`.

## Main definitions

* `Cslib.Complexity.FinCSP.singletonMask`, `Cslib.Complexity.FinCSP.stepMaskImage`: fixed-domain
  bitmask subset primitives.
* `Cslib.Complexity.FinCSP.reachStep`, `Cslib.Complexity.FinCSP.cycleConsistentAt`: single-step
  `n × 2 ^ d` powerset reachability expansion and executable cycle-consistency test at `(x, a)`.

## Main results

* `Cslib.Complexity.FinCSP.cycleConsistentAt_eq_true_iff`: exact equivalence between
  `cycleConsistentAt d I x a.val = true` and `∀ p, I.IsPath x x p → (a, a) ∈ pathRel d p`.
* `Cslib.Complexity.FinCSP.computableInPolyTime_cycleConsistentAt`: native multi-tape
  `ComputableInPolyTime` certificate for `cycleConsistentAt d` at any fixed domain size `d : ℕ`.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs).
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026] (background reference on
  polymorphisms and CSP tractability).
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP] (background reference on
  finite-domain CSPs).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Bitmask of the singleton `{a}` for `a < d` (and `0` for `a ≥ d`), computed over the fixed
constant list `List.range d` so `2 ^ b` is never evaluated on unbounded dynamic inputs. -/
@[expose] def singletonMask (d a : ℕ) : ℕ :=
  (List.range d).foldl (fun acc b => if decide (b = a) then 2 ^ b else acc) 0

/-- Bitmask of the relational image of subset `prevMask` under atomic constraint step `(c, i, j)`
for fixed domain size `d`. -/
@[expose] def stepMaskImage (d : ℕ) (c : MultiConstraint) (i j prevMask : ℕ) : ℕ :=
  (List.range d).foldl (fun acc b =>
    if c.tuples.any (fun t =>
        decide (t.getD j d = b) &&
        (List.range d).any (fun a => prevMask.testBit a && decide (t.getD i d = a)))
    then acc + 2 ^ b else acc) 0

/-- One breadth-first expansion step of the `n × 2 ^ d` powerset-reachability table along all
atomic constraint steps `(c, i, j)` of `cs`. -/
@[expose] def reachStep (d n : ℕ) (cs : List MultiConstraint)
    (reach : List (List Bool)) : List (List Bool) :=
  (List.range n).map fun y =>
    (List.range (2 ^ d)).map fun mask =>
      (reach.getD y []).getD mask false ||
      cs.any fun c =>
        (List.range c.scope.length).any fun i =>
          (List.range c.scope.length).any fun j =>
            decide (c.scope.getD j 0 = y) &&
            (List.range (2 ^ d)).any fun prevMask =>
              (reach.getD (c.scope.getD i 0) []).getD prevMask false &&
              decide (stepMaskImage d c i j prevMask = mask)

/-- Executable cycle-consistency test for assigning value `a` to variable `x` in `I` at fixed
domain size `d`: propagates powerset reachability from `(x, {a})` for `I.numVars * 2 ^ d` rounds
and checks that every reachable state `(x, mask)` at `x` retains bit `a`. -/
@[expose] def cycleConsistentAt (d : ℕ) (I : MultiSortedCSP) (x a : ℕ) : Bool :=
  let sMask := singletonMask d a
  let init : List (List Bool) :=
    (List.range I.numVars).map fun y =>
      (List.range (2 ^ d)).map fun mask => decide (y = x ∧ mask = sMask)
  let reach := (reachStep d I.numVars I.constraints)^[I.numVars * 2 ^ d] init
  (List.range (2 ^ d)).all fun mask =>
    !((reach.getD x []).getD mask false) ||
    (List.range d).any (fun b => decide (b = a) && mask.testBit b)

end Cslib.Complexity.FinCSP

end

namespace Cslib.Complexity.FinCSP

open Turing.MultiTapeTM

def maskToSet (d mask : ℕ) : Set (Fin d) :=
  {a | mask.testBit a.val = true}

def stepImage (d : ℕ) (s : PathStep) (S : Set (Fin d)) : Set (Fin d) :=
  {b | ∃ a ∈ S, (a, b) ∈ stepRel d s}

def pathImage (d : ℕ) : List PathStep → Set (Fin d) → Set (Fin d)
  | [], S => S
  | s :: ps, S => pathImage d ps (stepImage d s S)

def initReach (d n x a : ℕ) : List (List Bool) :=
  let sMask := singletonMask d a
  (List.range n).map fun y =>
    (List.range (2 ^ d)).map fun mask => decide (y = x ∧ mask = sMask)

theorem singletonMask_eq_two_pow {d a : ℕ} (ha : a < d) :
    singletonMask d a = 2 ^ a := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [singletonMask, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : d = a
    · subst h
      simp only [decide_true, ite_true]
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
      exact ih (by omega)

theorem maskToSet_singletonMask {d : ℕ} (a : Fin d) :
    maskToSet d (singletonMask d a.val) = {a} := by
  ext b
  rw [singletonMask_eq_two_pow a.isLt]
  simp only [maskToSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.testBit_two_pow,
    decide_eq_true_eq, Fin.ext_iff]
  exact eq_comm

theorem exists_mask_eq_set {d : ℕ} (S : Set (Fin d)) :
    ∃ mask < 2 ^ d, maskToSet d mask = S := by
  classical
  let m := Cslib.BitString.equivFin d (fun a => decide (a ∈ S))
  refine ⟨m.val, m.isLt, ?_⟩
  ext a
  simp only [maskToSet, Set.mem_ofPred_eq, m, Cslib.BitString.testBit_equivFin, decide_eq_true_eq]

theorem maskToSet_injective {d m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ d) (hm₂ : m₂ < 2 ^ d)
    (heq : maskToSet d m₁ = maskToSet d m₂) : m₁ = m₂ :=
  congrArg Fin.val <|
    (Cslib.BitString.equivFin d).symm.injective (a₁ := ⟨m₁, hm₁⟩) (a₂ := ⟨m₂, hm₂⟩) <|
      funext fun a => by
        rw [Cslib.BitString.equivFin_symm_apply, Cslib.BitString.equivFin_symm_apply]
        exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp heq a)

theorem stepMaskImage_spec {d n : ℕ} {c : MultiConstraint} (hc : c.WellFormed d n)
    {i j : ℕ} (hi : i < c.scope.length) (hj : j < c.scope.length) (prevMask : ℕ) :
    stepMaskImage d c i j prevMask < 2 ^ d ∧
      maskToSet d (stepMaskImage d c i j prevMask) =
        stepImage d ⟨c, i, j⟩ (maskToSet d prevMask) := by
  let p (b : ℕ) : Bool :=
    c.tuples.any fun t =>
      decide (t.getD j d = b) &&
      (List.range d).any fun a => prevMask.testBit a && decide (t.getD i d = a)
  have hfold (k : ℕ) :
      (List.range k).foldl (fun acc b => if p b then acc + 2 ^ b else acc) 0 < 2 ^ k ∧
        ∀ m, ((List.range k).foldl (fun acc b => if p b then acc + 2 ^ b else acc) 0).testBit m =
          (decide (m < k) && p m) := by
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.zero_lt_one, Nat.zero_testBit,
        Nat.not_lt_zero, decide_false, Bool.false_and, implies_true, and_self]
    | succ k ih =>
      obtain ⟨hlt, hbit⟩ := ih
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl (fun acc b => if p b then acc + 2 ^ b else acc) 0
      set bit := (p k).toNat
      have hstep : (if p k then acc + 2 ^ k else acc) = 2 ^ k * bit + acc := by
        cases hpk : p k <;> simp [bit, hpk, Nat.add_comm]
      have hlt_step : 2 ^ k * bit + acc < 2 ^ (k + 1) := by
        have hle : 2 ^ k * bit ≤ 2 ^ k := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ k) (Bool.toNat_le (p k))
        rw [pow_succ]
        omega
      rw [hstep]
      refine ⟨hlt_step, fun m => ?_⟩
      rw [Nat.testBit_two_pow_mul_add bit hlt m]
      by_cases hmk : m < k
      · rw [ite_eq_left hmk, hbit m]
        simp only [decide_eq_true hmk, decide_eq_true (Nat.lt_succ_of_lt hmk), Bool.true_and]
      · rw [ite_eq_right hmk]
        by_cases heq : m = k
        · subst heq
          simp only [bit, Nat.sub_self, Nat.testBit_zero, Nat.lt_succ_self, decide_true,
            Bool.true_and]
          cases p m <;> rfl
        · have hkm : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hmk) (Ne.symm heq)
          have hpow : 2 ≤ 2 ^ (m - k) := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (Nat.sub_pos_of_lt hkm)
          simp only [bit, Nat.not_lt_of_ge (Nat.succ_le_of_lt hkm), decide_false, Bool.false_and]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Bool.toNat_lt (p k)) hpow)
  obtain ⟨hlt, hbit⟩ := hfold d
  refine ⟨hlt, ?_⟩
  ext b
  have hbm : (stepMaskImage d c i j prevMask).testBit b.val = p b.val := by
    rw [stepMaskImage, hbit b.val, decide_eq_true b.isLt, Bool.true_and]
  simp only [maskToSet, stepImage, stepRel, MultiConstraint.relSet, Set.mem_ofPred_eq,
    hbm, p, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨t, ht, htj, a, ha, hbitA, hti⟩
    obtain ⟨tf, htf, rfl⟩ := MultiConstraint.exists_relSet_of_mem_tuples hc ht
    rw [List.getD_ofFn_eq_dite, dite_eq_left hi] at hti
    rw [List.getD_ofFn_eq_dite, dite_eq_left hj] at htj
    exact ⟨⟨a, ha⟩, hbitA, hi, hj, tf, htf, Fin.ext hti, Fin.ext htj⟩
  · rintro ⟨a, hbitA, _, _, t, ht, rfl, rfl⟩
    exact ⟨List.ofFn (fun k => (t k).val), ht, by rw [List.getD_ofFn_eq_dite, dite_eq_left hj],
      (t ⟨i, hi⟩).val, (t ⟨i, hi⟩).isLt, hbitA, by rw [List.getD_ofFn_eq_dite, dite_eq_left hi]⟩

theorem mem_pathImage_iff {d : ℕ} {p : List PathStep} {S : Set (Fin d)} {b : Fin d} :
    b ∈ pathImage d p S ↔ ∃ a ∈ S, (a, b) ∈ pathRel d p := by
  induction p generalizing S with
  | nil =>
    simp only [pathImage, pathRel, Set.mem_ofPred_eq, exists_eq_right]
  | cons s ps ih =>
    simp only [pathImage, pathRel, ih, stepImage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, ⟨a, ha, hstep⟩, hrest⟩
      exact ⟨a, ha, c, hstep, hrest⟩
    · rintro ⟨a, ha, c, hstep, hrest⟩
      exact ⟨c, ⟨a, ha, hstep⟩, hrest⟩

theorem pathImage_append {d : ℕ} (p₁ p₂ : List PathStep) (S : Set (Fin d)) :
    pathImage d (p₁ ++ p₂) S = pathImage d p₂ (pathImage d p₁ S) := by
  induction p₁ generalizing S with
  | nil => rfl
  | cons s ps ih => exact ih (stepImage d s S)

theorem reachStep_shape (d n : ℕ) (cs : List MultiConstraint) (reach : List (List Bool)) :
    (reachStep d n cs reach).length = n ∧
      ∀ row ∈ reachStep d n cs reach, row.length = 2 ^ d := by
  refine ⟨by rw [reachStep, List.length_map, List.length_range], ?_⟩
  intro row hrow
  rw [reachStep, List.mem_map] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  rw [List.length_map, List.length_range]

theorem reachStep_iter_iff {d : ℕ} {I : MultiSortedCSP}
    (hcwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars)
    (x : ℕ) (a : Fin d) (k : ℕ) {y mask : ℕ} (hy : y < I.numVars) (hmask : mask < 2 ^ d) :
    (((reachStep d I.numVars I.constraints)^[k]
        (initReach d I.numVars x a.val)).getD y []).getD mask false = true ↔
      ∃ p, I.IsPath x y p ∧ p.length ≤ k ∧ maskToSet d mask = pathImage d p {a} := by
  have hget {n m : ℕ} (f : ℕ → ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < m) :
      (((List.range n).map fun y => (List.range m).map fun k => f y k).getD i []).getD j false =
        f i j := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
  induction k generalizing y mask with
  | zero =>
    rw [Function.iterate_zero_apply, initReach, hget _ hy hmask, decide_eq_true_eq]
    refine ⟨fun ⟨hx, hm⟩ => ⟨[], hx.symm, le_rfl, hm ▸ maskToSet_singletonMask a⟩, ?_⟩
    rintro ⟨p, hp, hlen, hset⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨hp.symm, maskToSet_injective hmask
      (singletonMask_eq_two_pow a.isLt ▸ Nat.pow_lt_pow_right (by omega) a.isLt)
      (hset.trans (maskToSet_singletonMask a).symm)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', reachStep, hget _ hy hmask]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_range]
    constructor
    · rintro (hprev | ⟨c, hc, i, hi, j, hj, hcj, prevMask, hpm, hreach, hstep⟩)
      · obtain ⟨p, hp, hlen, hset⟩ := (ih hy hmask).mp hprev
        exact ⟨p, hp, Nat.le_succ_of_le hlen, hset⟩
      · rw [List.getD_eq_getElem _ _ hi] at hreach
        rw [List.getD_eq_getElem _ _ hj] at hcj
        obtain ⟨p, hp, hlen, hset⟩ := (ih ((hcwf c hc).1 _ (List.getElem_mem hi)) hpm).mp hreach
        exact ⟨p ++ [⟨c, i, j⟩],
          MultiSortedCSP.isPath_append_iff.mpr
            ⟨c.scope[i], hp, y, ⟨hc, ⟨hi, rfl⟩, ⟨hj, hcj⟩⟩, rfl⟩,
          by simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ hlen,
          by
            rw [pathImage_append, ← hset, ← hstep]
            exact (stepMaskImage_spec (hcwf c hc) hi hj prevMask).2⟩
    · rintro ⟨p, hp, hlen, hset⟩
      by_cases hle : p.length ≤ k
      · exact Or.inl ((ih hy hmask).mpr ⟨p, hp, hle, hset⟩)
      · rcases List.eq_nil_or_concat p with rfl | ⟨p₁, s, rfl⟩
        · exact absurd (Nat.zero_le k) hle
        rw [List.concat_eq_append] at hp hlen hset
        obtain ⟨z, hp₁, _, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, rfl⟩ :=
          MultiSortedCSP.isPath_append_iff.mp hp
        obtain ⟨prevMask, hpm, hpm_eq⟩ := exists_mask_eq_set (pathImage d p₁ {a})
        have hspec := stepMaskImage_spec (hcwf s.constraint hc) hi hj prevMask
        refine Or.inr ⟨s.constraint, hc, s.srcPos, hi, s.dstPos, hj,
          by rwa [List.getD_eq_getElem _ _ hj], prevMask, hpm, ?_,
          maskToSet_injective hspec.1 hmask <| by
            rw [hspec.2, hpm_eq, hset, pathImage_append]
            rfl⟩
        rw [List.getD_eq_getElem _ _ hi, hsrc]
        exact (ih (hsrc ▸ (hcwf s.constraint hc).1 _ (List.getElem_mem hi)) hpm).mpr
          ⟨p₁, hp₁, by simp only [List.length_append, List.length_singleton] at hlen; omega, hpm_eq⟩

theorem exists_short_path_same_pathImage {d : ℕ} {I : MultiSortedCSP}
    (hcwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars)
    {x y : ℕ} {p : List PathStep} (hp : I.IsPath x y p) (S : Set (Fin d)) :
    ∃ q, I.IsPath x y q ∧ q.length ≤ I.numVars * 2 ^ d ∧
      pathImage d q S = pathImage d p S := by
  classical
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hle : p.length ≤ I.numVars * 2 ^ d
    · exact ⟨p, hp, hle, rfl⟩
    · have hne : p ≠ [] := fun h => by simp only [h, List.length_nil] at hle; omega
      have hscope : ∀ c ∈ I.constraints, ∀ v ∈ c.scope, v < I.numVars := fun c hc => (hcwf c hc).1
      have hsplit : ∀ i : Fin (p.length + 1),
          ∃ v : Fin I.numVars, I.IsPath x v.val (p.take i.val) ∧
            I.IsPath v.val y (p.drop i.val) := by
        intro i
        obtain ⟨v, hv₁, hv₂⟩ := MultiSortedCSP.isPath_append_iff.mp
          ((List.take_append_drop i.val p).symm ▸ hp)
        have hv : v < I.numVars := by
          by_cases h0 : i.val = 0
          · simp only [h0, List.take_zero, MultiSortedCSP.IsPath] at hv₁
            exact hv₁ ▸ (MultiSortedCSP.isPath_endpoints_lt hscope hp hne).1
          · refine (MultiSortedCSP.isPath_endpoints_lt hscope hv₁ fun h => ?_).2
            have := congrArg List.length h
            simp only [List.length_take, List.length_nil] at this
            omega
        exact ⟨⟨v, hv⟩, hv₁, hv₂⟩
      choose v hv₁ hv₂ using hsplit
      let m (i : Fin (p.length + 1)) : Fin (2 ^ d) :=
        Cslib.BitString.equivFin d fun a => decide (a ∈ pathImage d (p.take i.val) S)
      have hcard : Fintype.card (Fin I.numVars × Fin (2 ^ d)) <
          Fintype.card (Fin (p.length + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k => (v k, m k)) hcard
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (Fin.val_ne_of_ne hij).symm)
      have himg_eq : pathImage d (p.take i.val) S = pathImage d (p.take j.val) S := by
        ext a
        simpa only [m, Cslib.BitString.testBit_equivFin, decide_eq_decide] using
          congrArg (fun k : Fin (2 ^ d) => k.val.testBit a.val) (congrArg Prod.snd heq)
      have hv_eq : v i = v j := congrArg Prod.fst heq
      have hq_path : I.IsPath x y (p.take i.val ++ p.drop j.val) :=
        MultiSortedCSP.isPath_append_iff.mpr ⟨(v i).val, hv₁ i, hv_eq ▸ hv₂ j⟩
      have hq_img : pathImage d (p.take i.val ++ p.drop j.val) S = pathImage d p S := by
        rw [pathImage_append, himg_eq, ← pathImage_append, List.take_append_drop]
      have hq_len : (p.take i.val ++ p.drop j.val).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      obtain ⟨q, hqp, hqle, hqimg⟩ := ih _ hq_len hq_path rfl
      exact ⟨q, hqp, hqle, hqimg.trans hq_img⟩

theorem computableInPolyTime_singletonMask (d : ℕ) :
    ComputableInPolyTime (singletonMask d) encUnary encUnary := by
  exact ComputableInPolyTime.foldlConst (List.range d) (.const 0) fun b _ =>
    .ite' (.decide_eq' (.const b) (.fst encUnary encUnary)) (.const (2 ^ b))
      (.snd encUnary encUnary)

theorem computableInPolyTime_stepMaskImage (d prevMask : ℕ) :
    ComputableInPolyTime
      (fun p : MultiConstraint × ℕ × ℕ => stepMaskImage d p.1 p.2.1 p.2.2 prevMask)
      (encProd encMultiConstraint (encProd encUnary encUnary)) encUnary := by
  unfold stepMaskImage
  refine ComputableInPolyTime.foldlConst (List.range d) (.const 0) fun b _ => ?_
  exact ComputableInPolyTime.ite (by polytime) (by polytime) (by polytime)

theorem computableInPolyTime_initReach (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => initReach d p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList (encList encBool)) := by
  have hsm := computableInPolyTime_singletonMask d
  unfold initReach
  polytime

theorem computableInPolyTime_reachStep (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List MultiConstraint) × List (List Bool) => reachStep d p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encMultiConstraint)) (encList (encList encBool)))
      (encList (encList encBool)) := by
  have := computableInPolyTime_stepMaskImage d
  polytime [reachStep]

theorem length_encReachTable_le (d n : ℕ) (reach : List (List Bool))
    (hlen : reach.length = n) (hrow : ∀ row ∈ reach, row.length = 2 ^ d) :
    (encList (encList encBool) reach).length ≤ n * (2 * (2 ^ d * 3) + 1) := by
  rw [← hlen]
  refine length_encList_le (encList encBool) reach fun row hmem => ?_
  calc (encList encBool row).length
      ≤ row.length * (2 * 1 + 1) :=
        length_encList_le encBool row fun _ _ => by
          simp only [encBool_apply, List.length_singleton, le_refl]
    _ = 2 ^ d * 3 := by rw [hrow row hmem]

theorem initReach_eq (d : ℕ) (I : MultiSortedCSP) (x a : ℕ) :
    ((List.range I.numVars).map fun y =>
      (List.range (2 ^ d)).map fun mask => decide (y = x ∧ mask = singletonMask d a)) =
    initReach d I.numVars x a :=
  rfl

end Cslib.Complexity.FinCSP

public section

namespace Cslib.Complexity.FinCSP

open Turing.MultiTapeTM

/-- Exact characterization of `cycleConsistentAt`: for any constraint-well-formed instance `I`,
`cycleConsistentAt d I x a.val = true` iff every closed constraint path `p` from `x` to `x`
satisfies `(a, a) ∈ pathRel d p`. -/
theorem cycleConsistentAt_eq_true_iff (d : ℕ) (I : MultiSortedCSP)
    (hcwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars) (x : ℕ) (a : Fin d) :
    cycleConsistentAt d I x a.val = true ↔
      ∀ p : List PathStep, I.IsPath x x p → (a, a) ∈ pathRel d p := by
  simp only [cycleConsistentAt, initReach_eq]
  set reach := (reachStep d I.numVars I.constraints)^[I.numVars * 2 ^ d]
    (initReach d I.numVars x a.val)
  by_cases hx : x < I.numVars
  · have hsimp : ((List.range (2 ^ d)).all fun mask =>
        !((reach.getD x []).getD mask false) ||
        (List.range d).any (fun b => decide (b = a.val) && mask.testBit b)) = true ↔
        ∀ mask < 2 ^ d,
          (reach.getD x []).getD mask false = true → a ∈ maskToSet d mask := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, maskToSet, Set.mem_ofPred_eq]
      refine forall₂_congr fun mask _ => ?_
      rw [imp_iff_not_or]
      exact or_congr Bool.eq_false_iff
        ⟨fun ⟨b, _, hba, hbit⟩ => hba ▸ hbit, fun hbit => ⟨a.val, a.isLt, rfl, hbit⟩⟩
    rw [hsimp]
    constructor
    · intro h p hp
      obtain ⟨q, hq, hqlen, hqimg⟩ := exists_short_path_same_pathImage hcwf hp {a}
      obtain ⟨mask, hmask, hmeq⟩ := exists_mask_eq_set (pathImage d q {a})
      have hreach := (reachStep_iter_iff hcwf x a (I.numVars * 2 ^ d) hx hmask).mpr
        ⟨q, hq, hqlen, hmeq⟩
      have ha : a ∈ pathImage d p {a} := by
        rw [← hqimg, ← hmeq]
        exact h mask hmask hreach
      obtain ⟨b, hb, hba⟩ := mem_pathImage_iff.mp ha
      exact Set.mem_singleton_iff.mp hb ▸ hba
    · intro h mask hmask hreach
      obtain ⟨p, hp, _, hmeq⟩ :=
        (reachStep_iter_iff hcwf x a (I.numVars * 2 ^ d) hx hmask).mp hreach
      rw [hmeq]
      exact mem_pathImage_iff.mpr ⟨a, Set.mem_singleton_self a, h p hp⟩
  · have hlen : reach.length = I.numVars := by
      dsimp only [reach]
      cases hk : I.numVars * 2 ^ d with
      | zero =>
        rw [Function.iterate_zero_apply, initReach, List.length_map, List.length_range]
      | succ k =>
        rw [Function.iterate_succ_apply']
        exact (reachStep_shape d I.numVars I.constraints _).1
    have hget : reach.getD x [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    constructor
    · intro _ p hp
      cases p with
      | nil => rfl
      | cons s ps =>
        exact (hx (MultiSortedCSP.isPath_endpoints_lt (fun c hc => (hcwf c hc).1) hp
          (List.cons_ne_nil s ps)).1).elim
    · intro _
      simp only [hget, List.getD_nil, Bool.not_false, Bool.true_or, List.all_eq_true,
        implies_true]

/-- For every fixed domain size `d : ℕ`, the powerset-propagation cycle-consistency test
`cycleConsistentAt d` is computable in native multi-tape polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cycleConsistentAt (d : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {fI : α → MultiSortedCSP} {fx fa : α → ℕ}
    (hI : ComputableInPolyTime fI encIn encMultiSortedCSP)
    (hx : ComputableInPolyTime fx encIn encUnary)
    (ha : ComputableInPolyTime fa encIn encUnary) :
    ComputableInPolyTime
      (fun z => cycleConsistentAt d (fI z) (fx z) (fa z)) encIn encBool := by
  have hreach :
      ComputableInPolyTime
        (fun z =>
          (reachStep d (fI z).numVars (fI z).constraints)^[(fI z).numVars * 2 ^ d]
            (initReach d (fI z).numVars (fx z) (fa z)))
        encIn (encList (encList encBool)) := by
    have hinit := computableInPolyTime_initReach d
    refine ComputableInPolyTime.iterateWith
      (par := fun z => ((fI z).numVars, (fI z).constraints))
      (count := fun z => (fI z).numVars * 2 ^ d)
      (init := fun z => initReach d (fI z).numVars (fx z) (fa z))
      (step := fun p reach => reachStep d p.1 p.2 reach)
      (bound := fun z => (fI z).numVars * (2 * (2 ^ d * 3) + 1))
      (by polytime) (by polytime) (by polytime) (computableInPolyTime_reachStep d)
      (ComputableInPolyTime.polyBounded (by polytime)) fun z i _ => ?_
    refine length_encReachTable_le d (fI z).numVars _ ?_ ?_
    · cases i with
      | zero =>
        simp only [Function.iterate_zero_apply, initReach, List.length_map, List.length_range]
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact (reachStep_shape ..).1
    · intro row hrow
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply, initReach, List.mem_map] at hrow
        rcases hrow with ⟨_, _, rfl⟩
        rw [List.length_map, List.length_range]
      | succ i =>
        rw [Function.iterate_succ_apply'] at hrow
        exact (reachStep_shape ..).2 row hrow
  simp only [cycleConsistentAt, initReach_eq]
  refine ComputableInPolyTime.allConst (List.range (2 ^ d)) fun mask _ => ?_
  polytime

end Cslib.Complexity.FinCSP

end
