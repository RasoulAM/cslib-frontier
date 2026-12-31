/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Immune
public import CslibFrontier.Computability.Complexity.Classes.Selective
import CslibFrontier.Computability.Complexity.Classes.Advice.OneBit
import CslibFrontier.Computability.Complexity.Classes.Immune.PriorityDiagonal
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.SqrtLog
import Mathlib.Data.Set.Finite.List

/-!
# An associatively P-selective, EXP-immune language in P/1

At stage `k`, a requirement for machine `i` can act only if `2 * (i + 1) ≤ k`, it has not acted
before, and `i` accepts a word at the marked length of stage `k` within the clock. If a requirement
acts, drop the whole slice; otherwise keep it. There are arbitrarily late kept slices: the `N + 1`
stages from `N` to `2 * N` cannot all be used by the first `N` requirements.

Every infinite EXP subset would meet marked slices arbitrarily late. For its decider the clock
`2 ^ (2 ^ n)` suffices beyond a finite initial segment; placing the decider at an index beyond
that segment also keeps its requirement inactive there. Acting excludes an accepted word;
never acting makes the requirement eligible at a late kept slice, a contradiction. Since
membership depends only on length, the language has exactly one bit of advice per length.

This is the EXP consequence of Hemaspaandra and Torenvliet, §3, pp. 6–9
[HemaspaandraTorenvliet2005OneBit]. The paper drops a slice and discharges all ready requirements
at once; here only the least eligible requirement acts. The selector picks the minimum in one
order: kept marked lengths first, in increasing order; then dropped marked lengths; then
unmarked lengths, both in decreasing order. Equal lengths use the ordinary lexicographic word
order without checking either slice. The gap between marked lengths lets a comparison of two
distinct marked lengths replay only the shorter slice and its history. The executable comparison
caps the clock and word search at the longer length; the replay table is bounded in the unary
stage index.

## Main results

* `Cslib.Complexity.exists_associatively_PSelective_mem_PWithAdvice_one_isImmune_EXP`:
  an infinite associatively P-selective binary language in `P/1` with no infinite EXP subset.

## References

* [L. A. Hemaspaandra and L. Torenvliet, *P-Selectivity, Immunity, and the Power of One Bit*,
  §3, pp. 6–9][HemaspaandraTorenvliet2005OneBit]
-/

public section

namespace Cslib.Complexity

open Filter Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace SelectiveEXPImmune

private def sliceClock (m : ℕ) : ℕ := 2 ^ (2 ^ m)

private def markedLength : ℕ → ℕ
  | 0 => 2
  | k + 1 => sliceClock (markedLength k)

private theorem markedLength_strictMono : StrictMono markedLength :=
  strictMono_nat_of_lt_succ fun k => by
    change markedLength k < 2 ^ (2 ^ markedLength k)
    exact Nat.lt_two_pow_self.trans Nat.lt_two_pow_self

private theorem le_markedLength (k : ℕ) : k ≤ markedLength k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (markedLength_strictMono (Nat.lt_succ_self k)))

private def ready (e k : ℕ) : Bool :=
  decide (2 * (e + 1) ≤ k) && (BitString.enumList (markedLength k)).any fun x =>
    decide (Ladner.runIndexed e x (sliceClock (markedLength k)) = ([eBit true], true))

private theorem ready_eq_true_iff {e k : ℕ} :
    ready e k = true ↔ 2 * (e + 1) ≤ k ∧ ∃ x : List Bool, x.length = markedLength k ∧
      Ladner.runIndexed e x (sliceClock (markedLength k)) = ([eBit true], true) := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, BitString.mem_enumList]

private example : PriorityDiagonal.act ready 1 = 0 := by
  by_contra h
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hcap := (ready_eq_true_iff.mp (PriorityDiagonal.ready_of_act_eq_succ he)).1
  omega

private def language : Set (List Bool) :=
  List.length ⁻¹' {m | ∃ k, m = markedLength k ∧ PriorityDiagonal.act ready k = 0}

private theorem mem_language_at_stage {x : List Bool} {k : ℕ} (h : x.length = markedLength k) :
    x ∈ language ↔ PriorityDiagonal.act ready k = 0 := by
  change (∃ j, x.length = markedLength j ∧ PriorityDiagonal.act ready j = 0) ↔ _
  refine ⟨?_, fun hk => ⟨k, h, hk⟩⟩
  rintro ⟨j, hj, hact⟩
  rwa [markedLength_strictMono.injective (h.symm.trans hj)]

private example : [false, false] ∈ language :=
  (mem_language_at_stage (x := [false, false]) (k := 0) rfl).2
    (Nat.eq_zero_of_le_zero (PriorityDiagonal.act_le ready 0))

private theorem exists_retained_stage_ge (N : ℕ) :
    ∃ k ≥ N, PriorityDiagonal.act ready k = 0 := by
  classical
  by_contra h
  have hstrike (j : Fin (N + 1)) :
      ∃ e < N, PriorityDiagonal.act ready (N + (j : ℕ)) = e + 1 := by
    have hne : PriorityDiagonal.act ready (N + (j : ℕ)) ≠ 0 :=
      fun hj => h ⟨_, Nat.le_add_right _ _, hj⟩
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hcap := (ready_eq_true_iff.mp (PriorityDiagonal.ready_of_act_eq_succ he)).1
    have hj := j.isLt
    exact ⟨e, by omega, he⟩
  choose e heBound heAct using hstrike
  let slot (j : Fin (N + 1)) : Fin N := ⟨e j, heBound j⟩
  have hslot : Function.Injective slot := by
    intro j j' hEq
    have he : e j = e j' := congrArg Fin.val hEq
    have he' : PriorityDiagonal.act ready (N + (j' : ℕ)) = e j + 1 := by
      rw [he, heAct j']
    exact Fin.ext (Nat.add_left_cancel (PriorityDiagonal.eq_of_act_eq_succ (heAct j) he'))
  have hcard : N + 1 ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective slot hslot
  omega

private theorem language_infinite : language.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image List.length).bddAbove
  obtain ⟨k, hk, hretain⟩ := exists_retained_stage_ge (M + 1)
  let x := List.replicate (markedLength k) false
  have hlen : x.length = markedLength k := List.length_replicate ..
  have hx : x ∈ language := (mem_language_at_stage hlen).2 hretain
  have hle : x.length ≤ M := hM ⟨x, hx, rfl⟩
  have := le_markedLength k
  omega

private theorem eventually_time_le_sliceClock (a b d : ℕ) :
    ∀ᶠ n in atTop, a * 2 ^ n ^ d + b ≤ sliceClock n := by
  filter_upwards [PolynomiallyBounded.eventually_lt_two_pow
    (f := fun n => (a + b + 1) * n ^ d) (by fun_prop), eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hpow : 1 ≤ n ^ d := Nat.one_le_pow _ _ hpos
  calc
    a * 2 ^ n ^ d + b ≤ 2 ^ ((a + b + 1) * n ^ d) := by
      simpa only [one_mul] using
        Nat.mul_two_pow_add_le_two_pow (a := a) (b := b) (c := 1) hpow
    _ ≤ sliceClock n := Nat.pow_le_pow_right (by decide) hn.le

private theorem isImmune_EXP_language : IsImmune (EXP encBits) language := by
  refine isImmune_iff.mpr ⟨language_infinite, ?_⟩
  intro B hB hsub
  by_contra hinf
  change B.Infinite at hinf
  obtain ⟨d, a, b, hdec⟩ := mem_EXP_iff.mp hB
  obtain ⟨f, ⟨_, State, hState, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  let : Finite State := hState
  have hrun (x : List Bool) :
      (tm.runFrom (tm.initCfg x) (a * 2 ^ x.length ^ d + b)).Halted ∧
      (tm.runFrom (tm.initCfg x) (a * 2 ^ x.length ^ d + b)).output = [f x] := by
    simpa only [encBits_apply, encBool_apply] using (htm x).runFrom_of_le le_rfl
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_time_le_sliceClock a b d)
  -- Delaying activation past `L` makes the clock sound at any acting stage.
  obtain ⟨i, hi, hindexed⟩ := Ladner.exists_index_runIndexed_eq tm hrun L
  have hcorrect {x : List Bool} (hx : L ≤ x.length) :
      Ladner.runIndexed i x (sliceClock x.length) = ([eBit (f x)], true) :=
    hindexed _ _ (hL _ hx)
  have hnever (k : ℕ) (hact : PriorityDiagonal.act ready k = i + 1) : False := by
    obtain ⟨hiCap, x, hlen, haccept⟩ := ready_eq_true_iff.mp
      (PriorityDiagonal.ready_of_act_eq_succ hact)
    have hk := le_markedLength k
    rw [← hlen, hcorrect (x := x) (by omega)] at haccept
    have hxB := (hf x).mpr (eBit.injective (List.singleton_inj.mp (Prod.mk.inj haccept).1))
    exact Nat.succ_ne_zero i (hact.symm.trans ((mem_language_at_stage hlen).mp (hsub hxB)))
  obtain ⟨x, hxB, hxlong⟩ :=
    (hinf.sdiff (List.finite_length_le Bool (markedLength (2 * (i + 1))))).nonempty
  obtain ⟨k, hlen, hretain⟩ := hsub hxB
  have hcap : 2 * (i + 1) < k := lt_of_not_ge fun hk =>
    hxlong (hlen.le.trans (markedLength_strictMono.monotone hk))
  have hk := le_markedLength k
  refine PriorityDiagonal.act_eq_zero_iff.mp hretain i
    (PriorityDiagonal.Eligible.intro (by omega) (fun j _ => hnever j)
      (ready_eq_true_iff.mpr ⟨hcap.le, x, hlen, ?_⟩))
  rw [← hlen, hcorrect (x := x) (by omega), (hf x).mp hxB]

/-! ### Capped length lookup and replay -/

private def cappedTwoPow (cap e : ℕ) : ℕ :=
  Ladner.capPow 2 (min e (cap.log2 + 1)) cap

private theorem cappedTwoPow_eq (cap e : ℕ) :
    cappedTwoPow cap e = min (2 ^ e) cap := by
  by_cases he : e ≤ cap.log2 + 1
  · simp only [cappedTwoPow, Ladner.capPow, min_eq_left he]
  · have hlo : cap ≤ 2 ^ (cap.log2 + 1) := Nat.lt_log2_self.le
    have hhi : cap ≤ 2 ^ e :=
      hlo.trans (Nat.pow_le_pow_right (by decide) (le_of_not_ge he))
    simp only [cappedTwoPow, Ladner.capPow, min_eq_right (le_of_not_ge he),
      min_eq_right hlo, min_eq_right hhi]

private def cappedClock (cap m : ℕ) : ℕ := cappedTwoPow cap (cappedTwoPow cap m)

private theorem cappedClock_eq (cap m : ℕ) :
    cappedClock cap m = min (sliceClock m) cap := by
  rw [cappedClock, cappedTwoPow_eq, cappedTwoPow_eq, sliceClock]
  by_cases h : 2 ^ m ≤ cap
  · rw [min_eq_left h]
  · have hc : cap ≤ 2 ^ m := le_of_not_ge h
    have hcap : cap ≤ 2 ^ cap := Nat.lt_two_pow_self.le
    have hpow : cap ≤ 2 ^ (2 ^ m) := hcap.trans (Nat.pow_le_pow_right (by decide) hc)
    rw [min_eq_right hc, min_eq_right hcap, min_eq_right hpow]

private def cappedLength (cap k : ℕ) : ℕ := (cappedClock cap)^[k] (min 2 cap)

private theorem cappedLength_eq (cap k : ℕ) :
    cappedLength cap k = min (markedLength k) cap := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold cappedLength
    rw [Function.iterate_succ_apply']
    change cappedClock cap (cappedLength cap k) = min (sliceClock (markedLength k)) cap
    rw [ih, cappedClock_eq]
    by_cases h : markedLength k ≤ cap
    · rw [min_eq_left h]
    · have hcap : cap ≤ sliceClock cap := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
      have hlen : cap ≤ markedLength k := le_of_not_ge h
      have hnext : cap ≤ sliceClock (markedLength k) :=
        hlen.trans (markedLength_strictMono (Nat.lt_succ_self k)).le
      rw [min_eq_right hlen, min_eq_right hcap, min_eq_right hnext]

private def markedStage (m : ℕ) : Option ℕ :=
  (List.range (m + 1)).find? fun k => decide (cappedLength (m + 1) k = m)

private theorem markedStage_eq_some_iff {m k : ℕ} :
    markedStage m = some k ↔ markedLength k = m := by
  let test (j : ℕ) := decide (cappedLength (m + 1) j = m)
  have check (j : ℕ) : test j = true ↔ markedLength j = m := by
    change decide (cappedLength (m + 1) j = m) = true ↔ _
    rw [decide_eq_true_iff, cappedLength_eq]
    omega
  change (List.range (m + 1)).find? test = some k ↔ _
  refine ⟨fun h => (check k).mp (List.find?_some h), fun hk => ?_⟩
  cases h : (List.range (m + 1)).find? test with
  | none =>
    have hkm : k ≤ m := (le_markedLength k).trans hk.le
    have hr : k ∈ List.range (m + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hkm)
    exact (List.find?_eq_none.mp h k hr ((check k).mpr hk)).elim
  | some j =>
    have hj := (check j).mp (List.find?_some h)
    exact congrArg some (markedLength_strictMono.injective (hj.trans hk.symm))

private theorem not_marked_of_stage_none {m : ℕ} (h : markedStage m = none) :
    m ∉ Set.range markedLength := by
  rintro ⟨k, hk⟩
  have he := markedStage_eq_some_iff.mpr hk
  rw [h] at he
  contradiction

private def cappedReady (N e k : ℕ) : Bool :=
  let m := cappedLength N k
  let steps := cappedClock N m
  decide (2 * (e + 1) ≤ k) && (List.range (cappedTwoPow N (m + 1))).any fun j =>
    let x := Ladner.word j
    decide (x.length = m) && decide (Ladner.runIndexed e x steps = ([eBit true], true))

private theorem cappedReady_eq {N k : ℕ} (h : markedLength (k + 1) ≤ N) (e : ℕ) :
    cappedReady N e k = ready e k := by
  have hm : markedLength k ≤ N :=
    (markedLength_strictMono (Nat.lt_succ_self k)).le.trans h
  have hexp : markedLength k + 1 ≤ 2 ^ markedLength k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hwords : 2 ^ (markedLength k + 1) ≤ N :=
    (Nat.pow_le_pow_right (by decide) hexp).trans h
  change sliceClock (markedLength k) ≤ N at h
  rw [Bool.eq_iff_iff, ready_eq_true_iff]
  simp only [cappedReady, cappedLength_eq, min_eq_left hm, cappedClock_eq, min_eq_left h,
    cappedTwoPow_eq, min_eq_left hwords, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hcap, j, _, hlen, hrun⟩
    exact ⟨hcap, Ladner.word j, hlen, hrun⟩
  · rintro ⟨hcap, x, hlen, hrun⟩
    have hindex := Ladner.index_add_two_le x
    rw [hlen] at hindex
    exact ⟨hcap, Ladner.index x, by omega, by rwa [Ladner.word_index],
      by rwa [Ladner.word_index]⟩

private def replayKeeps (N k : ℕ) : Bool :=
  decide (PriorityDiagonal.act (cappedReady N) k = 0)

private theorem replayKeeps_eq_true_iff {N k : ℕ} (h : markedLength (k + 1) ≤ N) :
    replayKeeps N k = true ↔ PriorityDiagonal.act ready k = 0 := by
  have hact : PriorityDiagonal.act (cappedReady N) k = PriorityDiagonal.act ready k :=
    PriorityDiagonal.act_congr fun j hj e _ =>
      cappedReady_eq ((markedLength_strictMono.monotone (Nat.succ_le_succ hj)).trans h) e
  simp only [replayKeeps, decide_eq_true_eq, hact]

/-! ### Native cost of the lookup and replay -/

open ComputableInPolyTime in
private theorem computableInPolyTime_cappedTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedTwoPow p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have hcap := fst encUnary encUnary
  have hexp := snd encUnary encUnary
  have hlog : ComputableInPolyTime Nat.log2 encUnary encUnary :=
    unary_log_two.of_enc_eq fun n =>
      congrArg encUnary (show Nat.log2 n = Nat.log 2 n from Nat.log2_eq_log_two)
  unfold cappedTwoPow
  exact Ladner.computableInPolyTime_capPow (const 2)
    (unary_min' hexp (unary_add' (hlog.comp hcap) (const 1))) hcap

open ComputableInPolyTime in
private theorem computableInPolyTime_cappedClock :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedClock p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
  computableInPolyTime_cappedTwoPow.comp
    ((fst encUnary encUnary).prod computableInPolyTime_cappedTwoPow)

open ComputableInPolyTime in
private theorem computableInPolyTime_cappedLength :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedLength p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have hcap := fst encUnary encUnary
  unfold cappedLength
  exact iterateWith (step := cappedClock) hcap (snd encUnary encUnary) (unary_min' (const 2) hcap)
    computableInPolyTime_cappedClock hcap.polyBounded fun p i _ => by
      change (encUnary (cappedLength p.1 i)).length ≤ p.1
      simpa only [cappedLength_eq, encUnary_apply, List.length_replicate] using
        min_le_right (markedLength i) p.1

open ComputableInPolyTime in
private theorem computableInPolyTime_markedStage :
    ComputableInPolyTime markedStage encUnary (encSilentOption encUnary) := by
  have hlen := fst encUnary encUnary
  have hactual := computableInPolyTime_cappedLength.comp
    ((unary_add' hlen (const 1)).prod (snd encUnary encUnary))
  exact findWithInput (test := fun m k => decide (cappedLength (m + 1) k = m))
    (range.comp (unary_add' id' (const 1))) (decide_eq' hactual hlen)

-- Unlike exact replay, these size bounds do not require a gap between marked lengths.
private example (N k : ℕ) :
    let m := cappedLength N k
    let candidates := List.range (cappedTwoPow N (m + 1))
    cappedClock N m ≤ N ∧ candidates.length ≤ N ∧
      (∀ j ∈ candidates, (Ladner.word j).length ≤ N) ∧
      (encList encUnary candidates).length ≤ N * (2 * N + 1) := by
  let m := cappedLength N k
  let candidates := List.range (cappedTwoPow N (m + 1))
  have hclock : cappedClock N m ≤ N := by
    rw [cappedClock_eq]
    exact min_le_right _ _
  have hsize : cappedTwoPow N (m + 1) ≤ N := by
    rw [cappedTwoPow_eq]
    exact min_le_right _ _
  have hcount : candidates.length ≤ N := by
    simpa only [candidates, List.length_range] using hsize
  have hj (j : ℕ) (h : j ∈ candidates) : j + 1 ≤ N :=
    (Nat.succ_le_of_lt (List.mem_range.mp h)).trans hsize
  refine ⟨hclock, hcount,
    fun j h => (Ladner.length_word_lt j).le.trans (hj j h), ?_⟩
  exact (length_encList_le encUnary candidates (b := N) fun j h => by
    simpa only [encUnary_apply, List.length_replicate] using (Nat.le_succ j).trans (hj j h)).trans
    (Nat.mul_le_mul_right _ hcount)

open ComputableInPolyTime in
private theorem computableInPolyTime_cappedReady :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => cappedReady p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encBool := by
  let encInput := encProd encUnary (encProd encUnary encUnary)
  have hcap := fst encUnary (encProd encUnary encUnary)
  have he := (snd encUnary (encProd encUnary encUnary)).fst'
  have hk := (snd encUnary (encProd encUnary encUnary)).snd'
  have hm := computableInPolyTime_cappedLength.comp (hcap.prod hk)
  have hsteps := computableInPolyTime_cappedClock.comp (hcap.prod hm)
  have hlist := range.comp
    (computableInPolyTime_cappedTwoPow.comp (hcap.prod (unary_add' hm (const 1))))
  have hctx := fst encInput encUnary
  have hw := Ladner.computableInPolyTime_word.comp (snd encInput encUnary)
  have hrun := Ladner.computableInPolyTime_runIndexed (he.comp hctx) hw (hsteps.comp hctx)
  have hsearch := anyWithInput
    (test := fun (p : ℕ × (ℕ × ℕ)) j =>
      let m := cappedLength p.1 p.2.2
      let x := Ladner.word j
      decide (x.length = m) &&
        decide (Ladner.runIndexed p.2.1 x (cappedClock p.1 m) = ([eBit true], true)))
    hlist (bool_and' (decide_eq' (length_bits.comp hw) (hm.comp hctx))
      (decide_eq' hrun (const ([eBit true], true))))
  exact bool_and' (unary_le' (unary_mul' (const 2) (unary_add' he (const 1))) hk) hsearch

open ComputableInPolyTime in
private theorem computableInPolyTime_replayKeeps :
    ComputableInPolyTime (fun p : ℕ × ℕ => replayKeeps p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  let encInput := encProd encUnary encUnary
  have hready : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => cappedReady p.1.1 p.2.1 p.2.2)
      (encProd encInput encInput) encBool := by
    have hproj := ((fst encInput encInput).fst').prod (snd encInput encInput)
    simpa only [Function.comp_def] using computableInPolyTime_cappedReady.comp hproj
  exact decide_eq'
    (PriorityDiagonal.computableInPolyTime_actWithInput (ready := fun p : ℕ × ℕ => cappedReady p.1)
      (snd encUnary encUnary) hready) (const 0)

/-! ### The comparison implements one total order -/

open scoped Classical in
private noncomputable def orderKey (x : List Bool) : ℕ ×ₗ (ℤ ×ₗ List Bool) :=
  toLex
    (if x ∈ language then 0 else if x.length ∈ Set.range markedLength then 1 else 2,
      toLex (if x ∈ language then (x.length : ℤ) else -(x.length : ℤ), x))

private theorem orderKey_injective : Function.Injective orderKey := by
  intro x y he
  unfold orderKey at he
  exact congrArg Prod.snd (toLex.injective (congrArg Prod.snd (toLex.injective he)))

private theorem marked_of_mem_language {x : List Bool} (hx : x ∈ language) :
    x.length ∈ Set.range markedLength := by
  obtain ⟨k, h, _⟩ := hx
  exact ⟨k, h.symm⟩

private theorem key_le_same_length {x y : List Bool} (hlen : x.length = y.length) :
    orderKey x ≤ orderKey y ↔ x ≤ y := by
  classical
  have hmem : x ∈ language ↔ y ∈ language := by
    change (∃ k, x.length = markedLength k ∧ PriorityDiagonal.act ready k = 0) ↔
      ∃ k, y.length = markedLength k ∧ PriorityDiagonal.act ready k = 0
    rw [hlen]
  by_cases hx : x ∈ language
  · simp [orderKey, hx, hmem.mp hx, hlen, Prod.Lex.toLex_le_toLex]
  · have hy := mt hmem.mpr hx
    by_cases hm : y.length ∈ Set.range markedLength <;>
      simp [orderKey, hx, hy, hlen, hm, Prod.Lex.toLex_le_toLex]

private theorem key_le_shorter_marked {x y : List Bool} (hlen : x.length < y.length)
    (hx : x.length ∈ Set.range markedLength) (hy : y.length ∈ Set.range markedLength) :
    orderKey x ≤ orderKey y ↔ x ∈ language := by
  classical
  by_cases hxm : x ∈ language <;> by_cases hym : y ∈ language <;>
    simp [orderKey, hx, hy, hxm, hym, Prod.Lex.toLex_le_toLex] <;> omega

private theorem key_le_unmarked {x y : List Bool}
    (hx : x.length ∈ Set.range markedLength) (hy : y.length ∉ Set.range markedLength) :
    orderKey x ≤ orderKey y := by
  classical
  have hym := mt (marked_of_mem_language (x := y)) hy
  by_cases hxm : x ∈ language <;>
    simp [orderKey, hx, hy, hxm, hym, Prod.Lex.toLex_le_toLex]

private theorem key_le_longer_unmarked {x y : List Bool} (hlen : x.length < y.length)
    (hx : x.length ∉ Set.range markedLength) (hy : y.length ∉ Set.range markedLength) :
    orderKey y ≤ orderKey x := by
  classical
  have hxm := mt (marked_of_mem_language (x := x)) hx
  have hym := mt (marked_of_mem_language (x := y)) hy
  simp [orderKey, hx, hy, hxm, hym, Prod.Lex.toLex_le_toLex]; omega

private theorem mem_of_key_le {x y : List Bool} (h : orderKey x ≤ orderKey y)
    (hy : y ∈ language) : x ∈ language := by
  classical
  by_contra hx
  by_cases hm : x.length ∈ Set.range markedLength <;>
    simp [orderKey, hx, hy, hm, Prod.Lex.toLex_le_toLex] at h

private def pickOrdered (x y : List Bool) : List Bool :=
  (markedStage x.length).elim y fun k =>
    (markedStage y.length).elim x fun _ => if replayKeeps y.length k then x else y

private def pick (x y : List Bool) : List Bool :=
  if x.length = y.length then min x y else
    if x.length < y.length then pickOrdered x y else pickOrdered y x

private theorem pick_same_length {x y : List Bool} (h : x.length = y.length) :
    pick x y = min x y := by
  rw [pick, ite_eq_left h]

private theorem orderKey_pickOrdered {x y : List Bool} (hlt : x.length < y.length) :
    orderKey (pickOrdered x y) = min (orderKey x) (orderKey y) := by
  unfold pickOrdered
  cases hx : markedStage x.length with
  | none =>
    have hnx := not_marked_of_stage_none hx
    cases hy : markedStage y.length with
    | none =>
      exact (min_eq_right (key_le_longer_unmarked hlt hnx (not_marked_of_stage_none hy))).symm
    | some j =>
      exact (min_eq_right (key_le_unmarked ⟨j, markedStage_eq_some_iff.mp hy⟩ hnx)).symm
  | some i =>
    have hix := markedStage_eq_some_iff.mp hx
    cases hy : markedStage y.length with
    | none =>
      exact (min_eq_left (key_le_unmarked ⟨i, hix⟩ (not_marked_of_stage_none hy))).symm
    | some j =>
      have hjy := markedStage_eq_some_iff.mp hy
      have hij : i < j := lt_of_not_ge fun hji => by
        apply (not_le_of_gt hlt)
        rw [← hjy, ← hix]
        exact markedLength_strictMono.monotone hji
      have hgap : markedLength (i + 1) ≤ y.length :=
        (markedLength_strictMono.monotone (Nat.succ_le_of_lt hij)).trans hjy.le
      have hkeep : replayKeeps y.length i = true ↔ x ∈ language :=
        (replayKeeps_eq_true_iff hgap).trans (mem_language_at_stage hix.symm).symm
      have hkey := key_le_shorter_marked hlt ⟨i, hix⟩ ⟨j, hjy⟩
      change orderKey (if replayKeeps y.length i then x else y) = _
      rw [min_def]
      by_cases hm : x ∈ language
      · rw [ite_eq_left (hkeep.mpr hm), ite_eq_left (hkey.mpr hm)]
      · rw [ite_eq_right (mt hkeep.mp hm), ite_eq_right (mt hkey.mp hm)]

private theorem orderKey_pick (x y : List Bool) :
    orderKey (pick x y) = min (orderKey x) (orderKey y) := by
  by_cases he : x.length = y.length
  · rw [pick_same_length he]
    simp only [min_def, key_le_same_length he]
    split_ifs <;> rfl
  rw [pick, ite_eq_right he]
  by_cases h : x.length < y.length
  · rw [ite_eq_left h, orderKey_pickOrdered h]
  · have hlt : y.length < x.length := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
    rw [ite_eq_right h, orderKey_pickOrdered hlt, min_comm]

private theorem pick_spec : IsSelector language pick ∧ Std.Associative pick := by
  refine ⟨?_, ⟨fun x y z => orderKey_injective (by simp only [orderKey_pick, min_assoc])⟩⟩
  intro x y
  have hk := orderKey_pick x y
  refine ⟨(min_choice (orderKey x) (orderKey y)).imp
    (fun hx => orderKey_injective (hk.trans hx)) (fun hy => orderKey_injective (hk.trans hy)), ?_⟩
  exact fun h => h.elim
    (mem_of_key_le (hk.trans_le (min_le_left _ _)))
    (mem_of_key_le (hk.trans_le (min_le_right _ _)))

open ComputableInPolyTime in
private theorem computableInPolyTime_pickOrdered :
    ComputableInPolyTime (fun p : List Bool × List Bool => pickOrdered p.1 p.2)
      (encProd encBits encBits) encBits := by
  let encInput := encProd encBits encBits
  have hx := fst encBits encBits
  have hy := snd encBits encBits
  have hleft := computableInPolyTime_markedStage.comp (length_bits.comp hx)
  have hright := computableInPolyTime_markedStage.comp (length_bits.comp hy)
  have hctx := fst encInput encUnary
  have hkeep := computableInPolyTime_replayKeeps.comp
    ((length_bits.comp (hy.comp hctx)).prod (snd encInput encUnary))
  have hbranch := hkeep.ite' (hx.comp hctx) (hy.comp hctx)
  have hinner := optionElimWithInput
    (body := fun (q : (List Bool × List Bool) × ℕ) (_ : ℕ) =>
      if replayKeeps q.1.2.length q.2 then q.1.1 else q.1.2)
    (hright.comp hctx) (hx.comp hctx) (hbranch.comp (fst (encProd encInput encUnary) encUnary))
  exact optionElimWithInput
    (body := fun (p : List Bool × List Bool) k =>
      (markedStage p.2.length).elim p.1 fun _ => if replayKeeps p.2.length k then p.1 else p.2)
    hleft hy hinner

open ComputableInPolyTime in
private theorem computableInPolyTime_pick :
    ComputableInPolyTime (fun p : List Bool × List Bool => pick p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hx := fst encBits encBits
  have hy := snd encBits encBits
  have hlx := length_bits.comp hx
  have hly := length_bits.comp hy
  have hmin : ComputableInPolyTime (fun p : List Bool × List Bool => min p.1 p.2)
      (encProd encBits encBits) encBits := by
    simpa only [min_def, decide_eq_true_eq] using bits_lex_le.ite' hx hy
  have hordered := (unary_lt' hlx hly).ite' computableInPolyTime_pickOrdered
    (computableInPolyTime_pickOrdered.comp (hy.prod hx))
  simpa only [pick, decide_eq_true_eq, Function.comp_apply] using
    (decide_eq' hlx hly).ite' hmin hordered

end SelectiveEXPImmune

/-- There is an infinite associatively P-selective binary language in exact `P/1` with no infinite
EXP subset. This is the EXP consequence of [HemaspaandraTorenvliet2005OneBit, §3, p. 9]. -/
theorem exists_associatively_PSelective_mem_PWithAdvice_one_isImmune_EXP :
    ∃ A ∈ PWithAdvice (fun _ => 1), IsImmune (EXP encBits) A ∧
      ∃ s : List Bool → List Bool → List Bool, IsSelector A s ∧ Std.Associative s ∧
        ComputableInPolyTime (fun p : List Bool × List Bool => s p.1 p.2)
          (encProd encBits encBits) encBits :=
  ⟨SelectiveEXPImmune.language, length_preimage_mem_PWithAdvice_one _,
    SelectiveEXPImmune.isImmune_EXP_language, SelectiveEXPImmune.pick,
    SelectiveEXPImmune.pick_spec.1, SelectiveEXPImmune.pick_spec.2,
    SelectiveEXPImmune.computableInPolyTime_pick⟩

end Cslib.Complexity
