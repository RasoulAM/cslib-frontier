/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (unfolds non-exposed Nat.Partrec.Code.evaln)
-- upstream: local-only (tests)

import CslibFrontier.Computability.BlumComplexity.BestPrograms
import CslibFrontier.Computability.BlumComplexity.BoundedEval
import CslibFrontier.Computability.BlumComplexity.Compression
import CslibFrontier.Computability.BlumComplexity.Fuel
import CslibFrontier.Computability.BlumComplexity.Gap
import CslibFrontier.Computability.BlumComplexity.HonestEnumeration
import CslibFrontier.Computability.BlumComplexity.NativeFirstHalt
import CslibFrontier.Computability.BlumComplexity.RecursiveRelatedness
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt

/-!
# Blum complexity measure boundary and non-vacuity tests

The honest graph test distinguishes undefined inputs on both sides of the cutoff, a zero below
the cutoff that exceeds the budget, and a successful zero at the cutoff.

Checks for `Cslib.BlumComplexity`:
* partial-recursive recovery from a computable graph with Boolean outputs and an undefined input;
* one honesty bound with memberwise cutoffs for two Boolean-indexed partial functions: each
  returns its inputs of one parity and diverges on the other (including zero for the odd member);
* a best program preserves both the zero output and divergence of the even member of that family,
  and the cost comparison with a program for that member applies at arbitrarily large inputs;
* a uniformly decidable graph under one everywhere bound for a zero program and a diverging one;
* the same fixed native interpreter returns the empty word at a positive cost for zero and gives
  no cost to a diverging program;
* `fuelMeasure.complexityClass id = ∅` while `(· + 1)` and an almost-everywhere bound admit
  `fun _ => 0`;
* `fuelPlusInput : BlumMeasure` provides a second concrete `BlumMeasure` instance for recursive
  relatedness;
* the compression theorem at the running time `n + 1` of `fuelMeasure`, where both classes are
  nonempty, and a computable bound that is not a running time;
* the zero-bound honesty enumeration includes a function defined only at zero, but not the
  total constant-zero function; with the bound `n + 1` after ten exceptions, the total
  constant-zero function does appear.
-/

namespace CslibFrontierTests.BlumComplexity

open Cslib.BlumComplexity Cslib.BlumComplexity.BlumMeasure Nat.Partrec Filter

/-- The constant-zero program needs fuel exactly `n + 1` on input `n`. -/
private theorem evalnFuel_zero (n : ℕ) : evalnFuel Code.zero n = Part.some (n + 1) := by
  rw [Part.eq_some_iff, mem_evalnFuel_iff]
  refine ⟨by simp [Code.evaln], fun j hj => ?_⟩
  cases j with
  | zero => simp [Code.evaln]
  | succ j =>
    have hnj : ¬ n ≤ j := by omega
    simp [Code.evaln, hnj]

private theorem mem_eval_zero (n : ℕ) : 0 ∈ Code.zero.eval n := by
  rw [Code.eval]
  exact Part.mem_some 0

open Turing Turing.MultiTapeTM in
example :
    ∃ (k : ℕ) (State : Type) (tm : MultiTapeTM k Bool State) (Φ : BlumMeasure) (loop : Code),
      (∀ n, loop.eval n = Part.none) ∧
      tm.Computes (encNat (Encodable.encode (Code.zero, (0 : ℕ)))) [] ∧
      (∃ t > 0, t ∈ Φ.cost Code.zero 0) ∧
      ¬tm.Halts (encNat (Encodable.encode (loop, (0 : ℕ)))) ∧ ¬(Φ.cost loop 0).Dom := by
  obtain ⟨k, State, _, tm, Φ, h⟩ := exists_nativeFirstHaltMeasure
  have hnone : Partrec (fun _ : ℕ => (Part.none : Part ℕ)) := Partrec.none
  obtain ⟨loop, hloop⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hnone)
  have hzero := h Code.zero 0
  have hout : tm.Computes (encNat (Encodable.encode (Code.zero, (0 : ℕ)))) [] :=
    (hzero.1 []).mpr (by
      simpa only [show encNat 0 = [] from rfl] using Part.mem_map encNat (mem_eval_zero 0))
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.1
    ((hzero.2.2).mpr ((halts_iff_exists_computes).mpr ⟨[], hout⟩))
  have htpos : 0 < t := haltsAt_pos ((hzero.2.1 t).mp ht)
  have hdiv : ¬(Φ.cost loop 0).Dom := by simp [Φ.dom_cost_iff, hloop]
  exact ⟨k, State, tm, Φ, loop, congrFun hloop, hout, ⟨t, htpos, ht⟩,
    fun hh => hdiv ((h loop 0).2.2.mpr hh), hdiv⟩

-- The bound `id` is below the fuel at every input, so its class is empty.
example : fuelMeasure.complexityClass id = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨c, hc, hev⟩ := mem_complexityClass.1 hf
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨k, hk⟩ :=
    Part.dom_iff_mem.1 ((dom_evalnFuel_iff c n).2 (Part.dom_iff_mem.2 ⟨_, hc n⟩))
  exact absurd (hn k hk) (not_le.2 (lt_of_mem_evalnFuel hk))

private def tenExceptionBound (n : ℕ) : ℕ := if n < 10 then 0 else n + 1

private theorem eventually_fuelMeasure_cost_zero_le :
    ∀ᶠ n in atTop, ∀ m ∈ fuelMeasure.cost Code.zero n, m ≤ tenExceptionBound n := by
  filter_upwards [eventually_ge_atTop 10] with n hn m hm
  rw [fuelMeasure_cost, evalnFuel_zero, Part.mem_some_iff] at hm
  simpa only [tenExceptionBound, ite_eq_right (not_lt_of_ge hn)] using hm.le

-- Almost-everywhere convention: a bound that fails at the first ten inputs still admits `0`.
example : (fun _ => 0) ∈ fuelMeasure.complexityClass tenExceptionBound :=
  mem_complexityClass.2 ⟨Code.zero, mem_eval_zero, eventually_fuelMeasure_cost_zero_le⟩

/-- A second concrete Blum measure: the fuel plus the input. -/
private def fuelPlusInput : BlumMeasure where
  cost c n := (evalnFuel c n).map (· + n)
  dom_cost_iff c n := dom_evalnFuel_iff c n
  computablePred_mem_cost := by
    refine (Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.nat_le (Computable.snd.comp Computable.fst) Computable.snd)
      (fuelMeasure.computablePred_mem_cost_comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst)
        (Primrec.nat_sub.to_comp.comp Computable.snd
          (Computable.snd.comp Computable.fst)))).of_eq ?_
    rintro ⟨⟨c, n⟩, m⟩
    simp only [fuelMeasure_cost, Part.mem_map_iff]
    constructor
    · rintro ⟨hnm, h⟩
      exact ⟨m - n, h, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, by simpa using hk⟩

example : ∃ r : ℕ → ℕ → ℕ, Computable₂ r ∧ ∀ c : Code, ∀ n, Encodable.encode c ≤ n →
    ∀ m ∈ evalnFuel c n, m + n ≤ r n m ∧ m ≤ r n (m + n) := by
  obtain ⟨r, hr, hrel⟩ := recursively_related_of_encode_le fuelMeasure fuelPlusInput
  exact ⟨r, hr, fun c n hn m hm => hrel c n hn m hm (m + n) (Part.mem_map _ hm)⟩

-- One `h` compresses the running time of every total program. The constant-zero program has running
-- time `n + 1`, and the smaller of its two classes is nonempty.
example : ∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧
    (∀ i : Code, (∀ n, (i.eval n).Dom) → ∃ t : ℕ → ℕ, (∀ n, t n ∈ evalnFuel i n) ∧
      fuelMeasure.complexityClass t ⊂ fuelMeasure.complexityClass fun n => h n (t n)) ∧
    (fuelMeasure.complexityClass (· + 1)).Nonempty ∧
    fuelMeasure.complexityClass (· + 1) ⊂ fuelMeasure.complexityClass fun n => h n (n + 1) := by
  obtain ⟨h, hh, H⟩ := fuelMeasure.compression_theorem
  refine ⟨h, hh, fun i hi => ?_, ⟨fun _ => 0, mem_complexityClass.2 ⟨Code.zero, mem_eval_zero,
    Eventually.of_forall fun n m hm => ?_⟩⟩, H Code.zero _ fun n => ?_⟩
  · choose t ht using fun n => Part.dom_iff_mem.1 ((dom_evalnFuel_iff i n).2 (hi n))
    exact ⟨t, ht, H i t ht⟩
  · rw [fuelMeasure_cost, evalnFuel_zero, Part.mem_some_iff] at hm
    exact hm.le
  · rw [fuelMeasure_cost, evalnFuel_zero]
    exact Part.mem_some _

-- The hypothesis on `t` in the compression theorem restricts it: a bound with a gap for the `h` of
-- that theorem is computable, but it is not the running time of any program.
example : ∃ t : ℕ → ℕ, Computable t ∧ ∀ i : Code, ¬∀ n, t n ∈ evalnFuel i n := by
  obtain ⟨h, hh, H⟩ := fuelMeasure.compression_theorem
  obtain ⟨t, ht, -, -, heq⟩ := fuelMeasure.gap_theorem₂ (g := fun n y => max y (h n y))
    (Primrec.nat_max.to_comp.comp Computable.snd hh).to₂ (fun n y => le_max_left _ _)
    (Computable.const 0)
  exact ⟨t, ht, fun i hi => (H i t hi).not_subset (heq ▸ complexityClass_mono
    (Eventually.of_forall fun n => le_max_right _ _))⟩

example : Partrec (fun n : ℕ => if n = 0 then Part.none else Part.some n.bodd) := by
  refine Cslib.ForMathlib.Partrec.of_computablePred_mem
    ((Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.eq Computable.fst (Computable.const 0)).not
      (ComputablePred.eq Computable.snd (Computable.nat_bodd.comp Computable.fst))).of_eq ?_)
  rintro ⟨n, b⟩
  by_cases h : n = 0 <;> simp [h, Part.mem_some_iff]

private def parityId (odd : Bool) (n : ℕ) : Part ℕ :=
  if n.bodd = odd then Part.some n else Part.none

private theorem computablePred_graph_parityId :
    ComputablePred (fun (odd, n, z) => z ∈ parityId odd n) := by
  refine (Cslib.ForMathlib.ComputablePred.and
    (ComputablePred.eq (Computable.nat_bodd.comp (Computable.fst.comp Computable.snd))
      Computable.fst)
    (ComputablePred.eq (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))).of_eq ?_
  rintro ⟨odd, n, z⟩
  by_cases h : n.bodd = odd <;> simp [parityId, h, Part.mem_some_iff]

example : ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∀ odd : Bool, ∃ (w : Code) (N : ℕ),
    (∀ n ≥ N, ∀ z ∈ w.eval n, ∀ m ∈ fuelMeasure.cost w n, m ≤ g n z) ∧
    ∀ n : ℕ, ((w.eval n).Dom ↔ n.bodd = odd) ∧ (n.bodd = odd → n ∈ w.eval n) := by
  obtain ⟨g, hg, hhon⟩ := fuelMeasure.exists_isHonest_of_measured computablePred_graph_parityId
  refine ⟨g, hg, fun odd => ?_⟩
  obtain ⟨w, hw, hcost⟩ := isHonest_iff.1 (hhon odd)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hcost
  refine ⟨w, N, ?_, fun n => ?_⟩
  · simpa only [hw] using hN
  · rw [hw]
    by_cases h : n.bodd = odd <;> simp [parityId, h]

-- At cutoff 2, input 1 must get its zero from the table, not from bounded evaluation.
example : ∃ (c : Code) (g : ℕ → ℕ → ℕ),
    ComputablePred (fun q : ℕ × ℕ => q.2 ∈ c.eval q.1) ∧
    ¬(c.eval 0).Dom ∧ 0 ∈ c.eval 1 ∧ fuelMeasure.evalWithin c 1 (g 1 0) ≠ some 0 ∧
    fuelMeasure.evalWithin c 2 (g 2 0) = some 0 ∧
    ¬(c.eval 3).Dom ∧ fuelMeasure.evalWithin c 3 (g 3 0) ≠ some 0 := by
  let f : ℕ →. ℕ := fun n => if n = 1 ∨ n = 2 then Part.some 0 else Part.none
  have hp : ComputablePred (fun n : ℕ => n = 1 ∨ n = 2) :=
    (ComputablePred.eq Computable.id (Computable.const 1)).or
      (ComputablePred.eq Computable.id (Computable.const 2))
  have hf : Partrec f :=
    (Partrec.cond hp.decide (Partrec.const' (Part.some 0)) Partrec.none).of_eq fun n => by
      simp only [f, Bool.cond_decide]
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  have h₁ : 0 ∈ c.eval 1 := by simp [hc, f]
  have h₂ : 0 ∈ c.eval 2 := by simp [hc, f]
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 ((fuelMeasure.dom_cost_iff c 2).2
    (Part.dom_iff_mem.2 ⟨0, h₂⟩))
  let g : ℕ → ℕ → ℕ := fun n _ => if n = 2 then k else 0
  have hg : Computable₂ g :=
    (ComputablePred.ite (Computable.const k) (Computable.const 0)
      (ComputablePred.eq Computable.id (Computable.const 2))).comp Computable.fst
  have hhon : fuelMeasure.IsHonest g c.eval := by
    refine ⟨c, rfl, eventually_atTop.2 ⟨2, fun n hn z hz m hm => ?_⟩⟩
    have hn' : n = 1 ∨ n = 2 := by
      by_contra h
      simp [hc, f, h] at hz
    have h : n = 2 := by omega
    subst n
    change m ≤ k
    exact (Part.mem_unique hm hk).le
  refine ⟨c, g, fuelMeasure.computablePred_graph_of_isHonest hg hhon, ?_, h₁, ?_, ?_, ?_, ?_⟩
  · simp [hc, f]
  · intro h
    obtain ⟨m, hm, hle⟩ := (evalWithin_eq_some_iff.1 h).1
    rw [fuelMeasure_cost] at hm
    have hlt : 1 < m := lt_of_mem_evalnFuel hm
    change m ≤ 0 at hle
    omega
  · exact evalWithin_eq_some_iff.2 ⟨⟨k, hk, le_rfl⟩, h₂⟩
  · simp [hc, f]
  · intro h
    simpa [hc, f] using (evalWithin_eq_some_iff.1 h).2

example : ∃ h : ℕ → Code,
    ComputablePred (fun (e, x, z) => z ∈ (h e).eval x) ∧
      0 ∈ (h 0).eval 0 ∧ ¬((h 1).eval 0).Dom := by
  have hnone : Partrec (fun _ : ℕ => (Part.none : Part ℕ)) := Partrec.none
  obtain ⟨loop, hloop⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hnone)
  let h (e : ℕ) : Code := if e = 0 then Code.zero else loop
  have hh : Computable h := by
    have htest : Computable fun e : ℕ => decide (e = 0) :=
      (ComputablePred.eq Computable.id (Computable.const 0)).decide
    simpa only [h, Bool.cond_decide] using
      Computable.cond htest (Computable.const Code.zero) (Computable.const loop)
  have hg : Computable₂ (fun x (_ : ℕ) => x + 1) :=
    Computable.succ.comp Computable.fst
  have hcost (e x z : ℕ) (hz : z ∈ (h e).eval x) (m : ℕ)
      (hm : m ∈ fuelMeasure.cost (h e) x) : m ≤ x + 1 := by
    by_cases he : e = 0
    · have hcode : h e = Code.zero := ite_eq_left he
      rw [hcode, fuelMeasure_cost, evalnFuel_zero, Part.mem_some_iff] at hm
      exact hm.le
    · simp [h, he, hloop] at hz
  refine ⟨h, fuelMeasure.computablePred_graph_of_cost_le hh hg hcost, ?_, ?_⟩
  · simpa [h] using mem_eval_zero 0
  · simp [h, hloop]

example : ∃ h : ℕ → Code, Computable h ∧
    (∃ e : ℕ, (h e).eval = fun n => if n = 0 then Part.some 0 else Part.none) ∧
    ¬∃ e : ℕ, (h e).eval = Code.zero.eval := by
  let f : ℕ →. ℕ := fun n => if n = 0 then Part.some 0 else Part.none
  obtain ⟨h, hh, henum⟩ := fuelMeasure.exists_computable_enumeration_isHonest
    (g := fun _ _ => 0) (Computable.const 0)
  refine ⟨h, hh, (henum f).2 ?_, fun hzero => ?_⟩
  · have htest : Computable fun n : ℕ => decide (n = 0) :=
      Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0)
    have hf : Partrec f :=
      (Partrec.cond htest (Partrec.const' (Part.some 0)) Partrec.none).of_eq fun n => by
        by_cases hn : n = 0 <;> simp [f, hn]
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
    refine isHonest_iff.2 ⟨c, hc, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn z hz
    have hn' : n ≠ 0 := by omega
    simp [f, hn'] at hz
  · obtain ⟨c, hc, hcost⟩ := isHonest_iff.1 ((henum Code.zero.eval).1 hzero)
    obtain ⟨n, hn⟩ := hcost.exists
    have hz := mem_eval_zero n
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.1
      (fuelMeasure.dom_cost_of_total (f := fun _ => 0) (hc ▸ mem_eval_zero) n)
    have hk' : k ∈ evalnFuel c n := by simpa only [fuelMeasure_cost] using hk
    exact ((Nat.zero_le n).trans_lt (lt_of_mem_evalnFuel hk')).not_ge (hn 0 hz k hk)

example : ∃ h : ℕ → Code, Computable h ∧
    (∀ f : ℕ →. ℕ, (∃ e : ℕ, (h e).eval = f) ↔
      fuelMeasure.IsHonest (fun n _ => tenExceptionBound n) f) ∧
    ∃ e : ℕ, (h e).eval = Code.zero.eval := by
  have hg : Primrec tenExceptionBound :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 10)) (Primrec.const 0) Primrec.succ
  obtain ⟨h, hh, henum⟩ := fuelMeasure.exists_computable_enumeration_isHonest
    (g := fun n _ => tenExceptionBound n) (hg.to_comp.comp Computable.fst).to₂
  refine ⟨h, hh, henum, (henum Code.zero.eval).2 (isHonest_iff.2 ⟨Code.zero, rfl, ?_⟩)⟩
  filter_upwards [eventually_fuelMeasure_cost_zero_le] with n hn _ _
  exact hn

example : ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ ∃ b e : Code,
    0 ∈ b.eval 0 ∧ ¬(b.eval 1).Dom ∧ e.eval = parityId false ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ k ∈ fuelMeasure.cost e n, ∃ m ∈ fuelMeasure.cost b n, m ≤ g n k := by
  have hpart : Partrec (parityId false) :=
    Cslib.ForMathlib.Partrec.of_computablePred_mem
      (computablePred_graph_parityId.comp ((Computable.const false).pair Computable.id))
  obtain ⟨e, he⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hpart)
  obtain ⟨g, hg, hbest⟩ := fuelMeasure.exists_best_program_of_measured computablePred_graph_parityId
  obtain ⟨b, hb, hcomp⟩ := hbest false
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hcomp e he)
  refine ⟨g, hg, b, e, by simp [hb, parityId], by simp [hb, parityId], he, fun N => ?_⟩
  let n := 2 * max N K
  have hn : max N K ≤ n := by dsimp only [n]; omega
  have heven : n.bodd = false := by simp only [n, Nat.bodd_mul, Nat.bodd_two, Bool.false_and]
  have hd : (parityId false n).Dom := Part.dom_iff_mem.2
    ⟨n, by simpa only [parityId, ite_eq_left heven] using Part.mem_some n⟩
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 ((fuelMeasure.dom_cost_iff e n).2 (by rwa [he]))
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 ((fuelMeasure.dom_cost_iff b n).2 (by rwa [hb]))
  exact ⟨n, (le_max_left _ _).trans hn, k, hk, m, hm,
    hK n ((le_max_right _ _).trans hn) k hk m hm⟩

end CslibFrontierTests.BlumComplexity
