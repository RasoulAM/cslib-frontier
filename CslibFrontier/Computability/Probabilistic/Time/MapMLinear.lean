/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Languages.Probabilistic.BitString

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamChunks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Languages.Probabilistic.Traverse.CoinTape
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Linear-in-count explicit-time probabilistic traversals (`ComputesInTimeOn`)

Provides generic explicit-time halting multi-tape PTM realizations (`ComputesInTimeOn`) for
ranged probabilistic `mapM` traversals whose running time is **strictly linear (degree 1)** in the
iteration count `count a` times a polynomial in the compact input encoding `(e a).length`, when
`count a` is supplied in unary alongside `e a` via `encWithUnary e count`.

Avoiding super-linear copies of the `count a`-long coin tape proceeds in three modular layers atop
`Turing.MultiTapeTM.exists_computableInO_streamChunks`:
1. `computesInTimeOn_sampleBlocks`: linear-in-`count` explicit-time halting sampler for
   `count a * budget a` fair bits via `ComputableInTimeAndSpace.streamFold_pair_list`,
   `ComputableInDegree.listToBits`, and `Turing.MultiTapePTM.uniformListMachine`,
2. `computesInTimeOn_mapM_range_linear`: linear-in-`count` explicit-time halting realization of
   `(List.range (count a)).mapM (step a)` via `ProbComp.eval_mapM_of_uniformList`,
   `Turing.MultiTapeTM.exists_computableInO_streamChunks`, and `ComputesInTimeOn.map_with`, and
3. `computesInTimeOn_bind_mapM_range_linear`: two-stage sequential composition sampling shared state
   `b ← base a` in strict PPT on compact input `e` followed by `(List.range (count a)).mapM
   (step a b)` returning `(b, cs)` in time strictly degree 1 in `count a`.

## Main definitions

* `Cslib.Probability.encWithUnary`: sealed framing encoding pairing `e a` with unary
  `encUnary (n a)` (with characteristic interface equation `encWithUnary_apply` and
  `@[simp, scoped grind =]` length equation `length_encWithUnary`).

## Main results

* `Cslib.Probability.computesInTimeOn_sampleBlocks`: linear-in-`count` explicit-time halting
  sampler for `count a * budget a` fair bits.
* `Cslib.Probability.computesInTimeOn_mapM_range_linear`: linear-in-`count` explicit-time halting
  realization of `(List.range (count a)).mapM (step a)` for strict-PPT `step` with binary index.
* `Cslib.Probability.computesInTimeOn_bind_mapM_range_linear`: linear-in-`count` explicit-time
  halting realization of `do let b ← base a; let cs ← (List.range (count a)).mapM (step a b);
  return (b, cs)`.

## References

* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, `origin/main` commit `d8e1b9646722c695b0553cf994ee4f2d92a22c52`):
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinarySizeFacts.lean`
  (Christian Reitwiessner),
  `CslibFrontier/Computability/Probabilistic/Time.lean` (Karn Seth, Samuel Schlesinger),
  `CslibFrontier/Computability/Probabilistic/Time/Capture.lean` (Phillipp Schoppmann),
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/Nat/BinarySize.lean`
  (Samuel Schlesinger, Karn Seth, Anton Kovsharov), and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/StreamFoldFinal.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/BitString.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/StreamFold.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Sampling.lean`,
  `CslibFrontier/Computability/Probabilistic/CoinTape.lean`,
  `CslibFrontier/Languages/Probabilistic/BitString.lean`,
  `CslibFrontier/Languages/Probabilistic/Traverse/CoinTape.lean`, and
  `CslibFrontier/Tactic/PolyTime.lean` (Samuel Schlesinger), alongside
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/StreamChunks.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Probability

open Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encode `a : α` paired with a unary natural number `n a`: `e a` is framed, followed by
`encUnary (n a)`, of total length `2 * (e a).length + 1 + n a`. -/
def encWithUnary {α : Type} (e : α ↪ List Bool) (n : α → ℕ) : α ↪ List Bool :=
  ⟨fun a => encProd e encUnary (a, n a),
    fun _ _ h => (Prod.mk.inj ((encProd e encUnary).injective h)).1⟩

/-- `encWithUnary` encodes `a` as the framed pair `(a, n a)` with `n a` in unary. -/
theorem encWithUnary_apply {α : Type} (e : α ↪ List Bool) (n : α → ℕ) (a : α) :
    encWithUnary e n a = encProd e encUnary (a, n a) := by
  rfl

/-- Exact encoded bit length of `encWithUnary e n a`. -/
@[simp, scoped grind =]
theorem length_encWithUnary {α : Type} (e : α ↪ List Bool) (n : α → ℕ) (a : α) :
    (encWithUnary e n a).length = 2 * (e a).length + 1 + n a := by
  simp [encWithUnary_apply, encUnary_apply]

/-! ### 1. Generic linear-in-`count` block sampling and probabilistic traversal -/

private theorem computesInTimeOn_uniformList_bits :
    ComputesInTimeOn encBits encBits (fun bs => bs.length + 1)
      (fun bs => BitString.sampleList bs.length) := by
  refine ⟨0, Unit, inferInstance, Turing.MultiTapePTM.uniformListMachine, fun bs => ?_⟩
  refine ⟨?_, Turing.MultiTapePTM.uniformListMachine_halted bs⟩
  simp [Turing.MultiTapePTM.eval_uniformListMachine, BitString.eval_sampleList, encBits_apply,
    PMF.map_id]

private theorem streamState_fst {σ α : Type*} (s : σ) (xs : List α) (j : ℕ) :
    streamState s (fun p : σ × α => p.1) xs j = s := by
  unfold streamState
  induction xs.take j with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem streamRun_const_replicate (m : ℕ) (xs : List Bool) :
    streamRun (fun p : List Bool × Bool => p.1) (fun p => p.1) (List.replicate m true) xs =
      List.replicate (xs.length * m) true := by
  induction xs with
  | nil => simp [streamRun]
  | cons _ t ih => simp [streamRun, ih, Nat.succ_mul, Nat.add_comm]

private theorem sampleBlocks_time_le {cm csf cb db dsf lenE O B encB encO encOut : ℕ}
    (hB : B ≤ 2 * cb * (lenE + 1) ^ db)
    (hencB : encB ≤ 3 * B) (hencO : encO ≤ 3 * O) (hencOut : encOut ≤ 3 * (O * B)) :
    let L := lenE + 1
    let dTot := max (db * dsf) db + 1
    let lin := 2 * lenE + 1 + O
    let Ksf := 12 * cb + 5 + (6 * cb + 2) ^ dsf
    2 * (cm * (lin + L ^ db + lin +
        csf * (2 * encB + 1 + encO + (O + 1) * (encB + 1 + 1) ^ dsf + 1) + encOut + 1)) +
      (O * B + 1) + 4 ≤
      (2 * cm * (csf * Ksf + 6 * cb + 8) + 2 * cb + 5) * L ^ dTot * (O + 1) := by
  intro L dTot lin Ksf
  rw [Nat.mul_assoc _ (L ^ dTot)]
  set M := L ^ dTot * (O + 1)
  change B ≤ 2 * cb * L ^ db at hB
  have hL1 : 1 ≤ L ^ db := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hdb : L ^ db ≤ L ^ dTot :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ_of_le (le_max_right _ _))
  have hOB : O * B ≤ 2 * cb * M :=
    (Nat.mul_le_mul_left O hB).trans
      ((show O * (2 * cb * L ^ db) = 2 * cb * (L ^ db * O) by ring).le.trans
        (Nat.mul_le_mul_left (2 * cb) (Nat.mul_le_mul hdb (Nat.le_succ O))))
  have hpow : (encB + 1 + 1) ^ dsf ≤ (6 * cb + 2) ^ dsf * L ^ dTot :=
    (pow_scale_le_of_pos (by omega : 1 ≤ 6 * cb + 2) hL1 le_rfl (by nlinarith)).trans
      (Nat.mul_le_mul_left _ ((Nat.pow_mul L db dsf).symm.le.trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ_of_le (le_max_left _ _)))))
  have hsfP : (O + 1) * (encB + 1 + 1) ^ dsf ≤ (6 * cb + 2) ^ dsf * M :=
    (Nat.mul_le_mul_left (O + 1) hpow).trans_eq (by ring)
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.succ_pos _)
  have hdbM : L ^ db ≤ M := hdb.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos O))
  have hOM : O ≤ M :=
    (Nat.le_succ O).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hencBM : 2 * encB ≤ 12 * cb * M :=
    (by nlinarith : 2 * encB ≤ 12 * cb * L ^ db).trans (Nat.mul_le_mul_left _ hdbM)
  have hlinM : lin ≤ 3 * M := by
    dsimp only [L, M, lin]
    nlinarith [Nat.le_self_pow (by omega : dTot ≠ 0) (lenE + 1),
      Nat.one_le_pow dTot (lenE + 1) (Nat.succ_pos _)]
  have hsfM := (Nat.mul_le_mul_left csf
    (show 2 * encB + 1 + encO + (O + 1) * (encB + 1 + 1) ^ dsf + 1 ≤ Ksf * M by
      dsimp only [Ksf]
      nlinarith)).trans_eq (Nat.mul_assoc csf Ksf M).symm
  have hcmM := (Nat.mul_le_mul_left cm (show lin + L ^ db + lin +
      csf * (2 * encB + 1 + encO + (O + 1) * (encB + 1 + 1) ^ dsf + 1) + encOut + 1 ≤
      (csf * Ksf + 6 * cb + 8) * M by nlinarith)).trans_eq
    (Nat.mul_assoc cm (csf * Ksf + 6 * cb + 8) M).symm
  nlinarith

/-- Sampling `count a * budget a` fair bits runs in explicit halting time linear in `count a` times
a polynomial in `(e a).length` for any function `count : α → ℕ` supplied in unary alongside `e a`
via `encWithUnary e count`, whenever `budget` is unary-polytime. -/
theorem computesInTimeOn_sampleBlocks {α : Type} {e : α ↪ List Bool}
    {count budget : α → ℕ}
    (hbudget : ComputableInPolyTime budget e encUnary) :
    ∃ c d : ℕ, ComputesInTimeOn (encWithUnary e count) encBits
      (fun a => c * ((e a).length + 1) ^ d * (count a + 1))
      (fun a => BitString.sampleList (count a * budget a)) := by
  obtain ⟨db, _, hbudgetD⟩ := hbudget.exists_degree
  have hbudO := hbudgetD.inO.of_enc_eq (encC := encBits)
    (g := fun a => List.replicate (budget a) true) fun _ => rfl
  obtain ⟨cb, hcb⟩ := hbudO.length_le
  have hpair := ComputableInOWithOutput.of_eq (encIn := encWithUnary e count)
    (encMid := encProd e encUnary) (f := fun a => (a, count a)) (encWithUnary_apply e count)
  have hblk := (ComputableInDegree.bitsToList.inO_one.comp_linear hbudO).comp
    ((ComputableInOWithOutput.fst e encUnary).comp_linear hpair)
  have hcnt := ComputableInDegree.bitsToList.inO_one.comp_linear
    (((ComputableInOWithOutput.snd e encUnary).comp_linear hpair).of_enc_eq (encC := encBits)
      (g := fun a => List.replicate (count a) true) fun _ => rfl)
  obtain ⟨csf, dsf, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := encProd (encList encBool) (encList encBool))
    (encS := encList encBool) (encA := encBool) (encB := encBool)
    Prod.fst Prod.snd (fun _ => rfl)
    (fst (encList encBool) encBool) (fst (encList encBool) encBool)
    (g := fun p => streamRun Prod.fst Prod.fst p.1 p.2)
    (fun p => streamRun_streamEmit encBool Prod.fst Prod.fst p.1 p.2)
    (lMax := fun p => (encList encBool p.1).length + 1)
    (fun p j _ => (streamState_fst ..).symm ▸ Nat.le_succ _)
    (fun p j _ => by simp [encBool_apply])
  obtain ⟨cm, kM, QM, _, tmM, htmM⟩ := ComputableInDegree.listToBits.inO_one.computableInO.comp
    ((ComputableInO.of_bounds hsf (.refl _) (.refl _)).comp (hblk.prod hcnt).computableInO)
  have hmask : ComputableInTimeAndSpace (fun a => List.replicate (count a * budget a) true)
      (encWithUnary e count) encBits _ _ :=
    ⟨kM, QM, inferInstance, tmM, fun a => by
      simpa only [Function.comp_apply, streamRun_const_replicate, List.length_replicate] using
        htmM a⟩
  have hsample := computesInTimeOn_uniformList_bits.preprocess hmask
  let dTot := max (db * dsf) db + 1
  let Ksf := 12 * cb + 5 + (6 * cb + 2) ^ dsf
  refine ⟨2 * cm * (csf * Ksf + 6 * cb + 8) + 2 * cb + 5, dTot,
    (hsample.mono fun a => ?_).congr fun a => by simp⟩
  have hencList (l : List Bool) : (encList encBool l).length ≤ 3 * l.length := by
    simpa [Nat.mul_comm] using length_encList_le encBool l (b := 1) fun b _ => by
      simp [encBool_apply]
  have hbu : budget a ≤ 2 * cb * ((e a).length + 1) ^ db := by
    have h := hcb a
    simp only [encBits_apply, List.length_replicate] at h
    nlinarith [Nat.one_le_pow db ((e a).length + 1) (Nat.succ_pos _)]
  simpa only [Function.comp_apply, streamRun_const_replicate, List.length_replicate,
    length_encWithUnary, length_encProd] using
    sampleBlocks_time_le (cm := cm) (csf := csf) (cb := cb) (db := db) (dsf := dsf)
      (lenE := (e a).length) (O := count a) (B := budget a) hbu
      (by simpa only [List.length_replicate] using hencList (List.replicate (budget a) true))
      (by simpa only [List.length_replicate] using hencList (List.replicate (count a) true))
      (by simpa only [List.length_replicate] using
        hencList (List.replicate (count a * budget a) true))

private theorem mapM_range_time_le {cw cS ca cb B dS d1 dr db lenE O : ℕ} :
    let L := lenE + 1
    let dTot := max dS (d1 * dr + db + 1) + 1
    let lin := 2 * lenE + 1 + O
    cw * (lin + 1) + 2 * (cS * L ^ dS * (O + 1)) +
      ca * ((3 * (2 * lin + 1 + O * (cb * L ^ db)) +
        (O * (cb * L ^ db) + 1) * (B * L ^ d1) ^ dr) + 1) + 4 ≤
      (3 * cw + 2 * cS + ca * (B ^ dr * (cb + 1) + 3 * cb + 20) + 10) *
        L ^ dTot * (O + 1) := by
  intro L dTot lin
  rw [Nat.mul_assoc _ (L ^ dTot), Nat.mul_assoc cS]
  set M := L ^ dTot * (O + 1)
  have hlinM : lin + 1 ≤ 3 * M := by
    dsimp only [M, lin, L]
    nlinarith [Nat.le_self_pow (by omega : dTot ≠ 0) (lenE + 1),
      Nat.one_le_pow dTot (lenE + 1) (Nat.succ_pos _)]
  have hdS : L ^ dS * (O + 1) ≤ M :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hOcb : O * (cb * L ^ db) ≤ cb * M :=
    (show O * (cb * L ^ db) = cb * (L ^ db * O) by ring).le.trans
      (Nat.mul_le_mul_left cb (Nat.mul_le_mul
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)) (Nat.le_succ O)))
  have hrunP : (O * (cb * L ^ db) + 1) * (B * L ^ d1) ^ dr ≤ B ^ dr * (cb + 1) * M := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    have hle : (O * (cb * L ^ db) + 1) * L ^ (d1 * dr) ≤ (cb + 1) * M := by
      have h1 : L ^ db * L ^ (d1 * dr) ≤ L ^ dTot :=
        (pow_add L db (d1 * dr)).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      have h2 : L ^ (d1 * dr) ≤ M :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos O))
      have h3 : O * (cb * L ^ db) * L ^ (d1 * dr) ≤ cb * M :=
        (show O * (cb * L ^ db) * L ^ (d1 * dr) = cb * (L ^ db * L ^ (d1 * dr) * O) by ring
          ).le.trans (Nat.mul_le_mul_left cb (Nat.mul_le_mul h1 (Nat.le_succ O)))
      nlinarith
    calc (O * (cb * L ^ db) + 1) * (B ^ dr * L ^ (d1 * dr))
        = B ^ dr * ((O * (cb * L ^ db) + 1) * L ^ (d1 * dr)) := by ring
      _ ≤ B ^ dr * ((cb + 1) * M) := Nat.mul_le_mul_left _ hle
      _ = B ^ dr * (cb + 1) * M := by ring
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.succ_pos _)
  nlinarith

/-- Linear-in-`count` explicit-time halting realization of `(List.range (count a)).mapM (step a)`
for any strict-PPT per-index program `step` whose index `o` is encoded in binary (`encNat`), when
`Nat.size (count a)` is polynomially bounded in `(e a).length` and `count a` is supplied in unary
alongside `e a` via `encWithUnary`. -/
theorem computesInTimeOn_mapM_range_linear {α β : Type} {e : α ↪ List Bool}
    {encB : β ↪ List Bool} {count : α → ℕ}
    (hcount : PolyBounded (fun a => (e a).length) (fun a => Nat.size (count a)))
    {step : α → ℕ → ProbComp β}
    (hstep : IsPPTOn (encProd e encNat) encB fun p => step p.1 p.2) :
    ∃ c d : ℕ, ComputesInTimeOn (encWithUnary e count) (encList encB)
      (fun a => c * ((e a).length + 1) ^ d * (count a + 1))
      (fun a => (List.range (count a)).mapM (step a)) := by
  let encLin := encWithUnary e count
  obtain ⟨cs, ds, evalOne, hevalPoly, -, hlaw⟩ := hstep.exists_total_seeded_evaluator
  obtain ⟨co, do_, hco⟩ := hcount.exists_le
  let budget (a : α) : ℕ := cs * (2 * (e a).length + 2 + co * ((e a).length + 1) ^ do_) ^ ds + 1
  have hBPoly : ComputableInPolyTime budget e encUnary := by
    have hlen := encoding_length e
    dsimp only [budget]
    polytime
  obtain ⟨cb, db, hcb⟩ := hBPoly.polyBounded_length.exists_le
  obtain ⟨cS, dS, hsample⟩ := computesInTimeOn_sampleBlocks (count := count) hBPoly
  obtain ⟨run, dr, hrunO, hrunEq⟩ := exists_computableInO_streamChunks
    (encS := e) (encB := encB) (fun _ => Nat.le_add_left 1 _) hBPoly hevalPoly
  have ha := (ComputableInOWithOutput.fst e encUnary).comp_linear
    (ComputableInOWithOutput.of_eq (encIn := encLin) (f := fun a => (a, count a))
      (encWithUnary_apply e count))
  obtain ⟨ca, hrunLin⟩ := hrunO.comp
    ((ha.comp_linear (ComputableInOWithOutput.fst encLin encBits)).prod
      (ComputableInOWithOutput.snd encLin encBits)).computableInO
  obtain ⟨cw, hmapW⟩ := ComputesInTimeOn.map_with (input := encLin)
  let d1 := max do_ db + 1
  let B := co + cb + 2
  have hstage := hmapW (f := fun a coins => run (a, coins)) hsample hrunLin
    (tf' := fun a => ca * ((3 * (2 * (encLin a).length + 1 + count a * (cb * ((e a).length + 1) ^
      db)) + (count a * (cb * ((e a).length + 1) ^ db) + 1) *
        (B * ((e a).length + 1) ^ d1) ^ dr) + 1)) fun a coins hcoins => by
    have hcl : coins.length = count a * budget a := BitString.length_of_mem_support_uniformList
      (by simpa [BitString.eval_sampleList] using hcoins)
    have hbu : budget a ≤ cb * ((e a).length + 1) ^ db := by simpa [encUnary_apply] using hcb a
    have hclLe := hcl ▸ Nat.mul_le_mul_left (count a) hbu
    have hsz : (e a).length + Nat.size coins.length + 1 ≤ B * ((e a).length + 1) ^ d1 := by
      have hmul := (hcl ▸ Nat.size_mul_le (count a) (budget a)).trans
        (Nat.add_le_add (hco a) ((Nat.size_le_self _).trans hbu))
      nlinarith [show B = co + cb + 2 from rfl,
        Nat.le_self_pow (by omega : d1 ≠ 0) ((e a).length + 1),
        Nat.pow_le_pow_right (Nat.succ_pos (e a).length) (by omega : do_ ≤ d1),
        Nat.pow_le_pow_right (Nat.succ_pos (e a).length) (by omega : db ≤ d1)]
    have hlenP : (encProd encLin encBits (a, coins)).length ≤
        2 * (encLin a).length + 1 + count a * (cb * ((e a).length + 1) ^ db) := by enc_len
    have := Nat.mul_le_mul (Nat.add_le_add_right hclLe 1) (Nat.pow_le_pow_left hsz dr)
    exact Nat.mul_le_mul_left ca (by
      dsimp only [Function.comp_def]
      omega)
  refine ⟨3 * cw + 2 * cS + ca * (B ^ dr * (cb + 1) + 3 * cb + 20) + 10,
    max dS (d1 * dr + db + 1) + 1, (hstage.mono fun a => ?_).congr fun a => ?_⟩
  · simpa only [encLin, length_encWithUnary] using mapM_range_time_le (cw := cw) (cS := cS)
      (ca := ca) (cb := cb) (B := B) (dS := dS) (d1 := d1) (dr := dr) (db := db)
      (lenE := (e a).length) (O := count a)
  · simp only [ProbComp.eval_map, BitString.eval_sampleList]
    rw [ProbComp.eval_mapM_of_uniformList _ (fun o row => evalOne (a, o) row) (budget a)
      (List.range (count a)) fun o ho => hlaw (a, o) (budget a) (by
        have h1 := ((length_encNat_eq_size o).trans_le (Nat.size_le_size
          (List.mem_range.mp ho).le)).trans (hco a)
        have h2 : (encProd e encNat (a, o)).length + 1 ≤
            2 * (e a).length + 2 + co * ((e a).length + 1) ^ do_ := by enc_len
        exact (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left h2 ds)).trans (Nat.le_succ _)),
      List.length_range]
    exact PMF.map_congr_on_support _ _ _ fun coins hcoins =>
      hrunEq a (count a) coins (BitString.length_of_mem_support_uniformList hcoins)

/-! ### 2. Two-stage shared-state `bind` + linear-in-`count` ranged `mapM` -/

private theorem bind_mapM_time_le {c0 cf c1 c2 d1 d2 lenE O : ℕ} :
    let L := lenE + 1
    let dTot := max d1 (max (d1 * d2) d2) + 1
    let lin := 2 * lenE + 1 + O
    c0 * (lin + 1) + 2 * (2 * (cf * (lin + 1)) + c1 * L ^ d1 + 4) +
      c2 * ((2 * lenE + 2 + c1 * L ^ d1) ^ d2 * (O + 1)) + 4 ≤
      (3 * c0 + 12 * cf + 2 * c1 + c2 * (c1 + 2) ^ d2 + 20) * (L ^ dTot * (O + 1)) := by
  intro L dTot lin
  set M := L ^ dTot * (O + 1)
  have hlin : lin + 1 ≤ 3 * M := by
    dsimp only [M, lin, L]
    nlinarith [Nat.le_self_pow (by omega : dTot ≠ 0) (lenE + 1),
      Nat.one_le_pow dTot (lenE + 1) (Nat.succ_pos _)]
  have h1 : L ^ d1 ≤ M := (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos O))
  have hbasePow : (2 * lenE + 2 + c1 * L ^ d1) ^ d2 ≤ (c1 + 2) ^ d2 * L ^ dTot :=
    (pow_scale_le_of_pos (by omega : 1 ≤ c1 + 2) (Nat.one_le_pow _ _ (Nat.succ_pos _)) le_rfl (by
      have hL1 : L ≤ L ^ max d1 1 := Nat.le_self_pow (by omega) _
      have hL2 : L ^ d1 ≤ L ^ max d1 1 := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      dsimp only [L] at hL1 hL2 ⊢
      nlinarith)).trans (Nat.mul_le_mul_left _ ((Nat.pow_mul L (max d1 1) d2).symm.le.trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by
          rcases max_cases d1 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega))))
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.succ_pos _)
  nlinarith [show c2 * ((2 * lenE + 2 + c1 * L ^ d1) ^ d2 * (O + 1)) ≤ c2 * (c1 + 2) ^ d2 * M from
      (Nat.mul_le_mul_left c2 (Nat.mul_le_mul_right (O + 1) hbasePow)).trans_eq (by ring),
    (Nat.mul_le_mul_left c0 hlin).trans_eq (by ring : c0 * (3 * M) = 3 * c0 * M),
    (Nat.mul_le_mul_left (4 * cf) hlin).trans_eq (by ring : 4 * cf * (3 * M) = 12 * cf * M),
    (Nat.mul_le_mul_left (2 * c1) h1).trans_eq (by ring : 2 * c1 * M = 2 * c1 * M)]

private theorem pair_mapM_time_le {cw cr ca c1 d1 lenQ L O : ℕ}
    (hqLen : lenQ ≤ 2 * L + 2 * O + 3) (hLpos : 1 ≤ L) :
    cw * (lenQ + 1) + 2 * (2 * (cr * (lenQ + 1)) + c1 * L ^ d1 * (O + 1) + 4) +
      ca * (2 * lenQ + 1 + (2 * (cr * (lenQ + 1)) + c1 * L ^ d1 * (O + 1) + 4) + 1) + 4 ≤
      (6 * cw + 12 * (2 + ca) * cr + (2 + ca) * c1 + 18 * ca + 30) * (L ^ max d1 1 * (O + 1)) := by
  set M := L ^ max d1 1 * (O + 1)
  have hqM : lenQ + 1 ≤ 6 * M := by
    nlinarith [show M = L ^ max d1 1 * (O + 1) from rfl,
      Nat.le_self_pow (by omega : max d1 1 ≠ 0) L, Nat.one_le_pow (max d1 1) L hLpos]
  have hd1M : L ^ d1 * (O + 1) ≤ M :=
    Nat.mul_le_mul_right (O + 1) (Nat.pow_le_pow_right hLpos (le_max_left ..))
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.one_le_pow (max d1 1) L hLpos) (Nat.succ_pos O)
  have hca : ca * (2 * lenQ + 1 + (2 * (cr * (lenQ + 1)) + c1 * L ^ d1 * (O + 1) + 4) + 1) ≤
      (12 * ca * cr + ca * c1 + 18 * ca) * M := by
    rw [Nat.mul_assoc c1]
    exact (Nat.mul_le_mul_left ca (show _ ≤ (12 * cr + c1 + 18) * M by
      nlinarith [Nat.mul_le_mul_left cr hqM, Nat.mul_le_mul_left c1 hd1M])).trans_eq (by ring)
  rw [Nat.mul_assoc c1] at hca ⊢
  nlinarith [Nat.mul_le_mul_left cw hqM, Nat.mul_le_mul_left cr hqM, Nat.mul_le_mul_left c1 hd1M]

/-- Two-stage linear-in-`count` explicit-time halting realization: first samples shared state
`b ← base a` in strict PPT on compact input `e`, then executes `(List.range (count a)).mapM
(step a b)` for strict-PPT `step` with binary index when `Nat.size (count a)` is polynomially
bounded in `(e a).length`, and returns `(b, cs)` in time
`c * ((e a).length + 1) ^ d * (count a + 1)`. -/
theorem computesInTimeOn_bind_mapM_range_linear {α β γ : Type} {e : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {count : α → ℕ}
    (hcount : PolyBounded (fun a => (e a).length) (fun a => Nat.size (count a)))
    {base : α → ProbComp β} (hbase : IsPPTOn e encB base)
    {step : α → β → ℕ → ProbComp γ}
    (hstep : IsPPTOn (encProd (encProd e encB) encNat) encC fun q => step q.1.1 q.1.2 q.2) :
    ∃ c d : ℕ, ComputesInTimeOn (encWithUnary e count) (encProd encB (encList encC))
      (fun a => c * ((e a).length + 1) ^ d * (count a + 1))
      (fun a => do
        let b ← base a
        let cs ← (List.range (count a)).mapM (step a b)
        return (b, cs)) := by
  let encLin := encWithUnary e count
  let encQ := encProd encLin encB
  obtain ⟨cM, dM, hmapM⟩ := computesInTimeOn_mapM_range_linear (e := encProd e encB)
    (count := fun p => count p.1) (step := fun p o => step p.1 p.2 o)
    (hcount.comp (PolyBounded.self.mono fun p => by
      rw [length_encProd]
      omega)) hstep
  have hpair := ComputableInOWithOutput.of_eq (encIn := encLin) (encMid := encProd e encUnary)
    (f := fun a => (a, count a)) (encWithUnary_apply e count)
  have hpairQ := hpair.comp_linear (ComputableInOWithOutput.fst encLin encB)
  obtain ⟨cr, hrTS⟩ := ((((((ComputableInOWithOutput.fst e encUnary).comp_linear hpairQ).prod
      (ComputableInOWithOutput.snd encLin encB)).prod
    ((ComputableInOWithOutput.snd e encUnary).comp_linear hpairQ)).mono
    (T' := fun q => (encProd encLin encB q).length) (S' := fun q => (encProd encLin encB q).length)
    3 (fun _ => by omega) (fun _ => by omega)).of_enc_eq
    (encC := encWithUnary (encProd e encB) (fun p => count p.1)) (g := id)
    (fun q => (encWithUnary_apply (encProd e encB) (fun p => count p.1) q).symm)).computableInO
  have hmapQ := hmapM.preprocess hrTS
  obtain ⟨ca, haTS⟩ := (((((ComputableInOWithOutput.snd encLin encB).comp_linear
      (ComputableInOWithOutput.fst encQ (encList encC))).prod
    (ComputableInOWithOutput.snd encQ (encList encC))).mono
    (T' := fun p => (encProd encQ (encList encC) p).length)
    (S' := fun p => (encProd encQ (encList encC) p).length) 2 (fun _ => by omega)
    (fun _ => by omega)).of_enc_eq (g := fun p : (α × β) × List γ => (p.1.2, p.2))
    fun _ => rfl).computableInO
  obtain ⟨cw, hmapW⟩ := ComputesInTimeOn.map_with (input := encQ)
  let c2 := 6 * cw + 12 * (2 + ca) * cr + (2 + ca) * cM + 18 * ca + 30
  let d2 := max dM 1
  have htail := (hmapW (f := fun q cs => (q.2, cs)) hmapQ haTS
    (tf' := fun q => ca * (2 * (encQ q).length + 1 + (2 * (cr * ((encQ q).length + 1)) +
      cM * ((encProd e encB q).length + 1) ^ dM * (count q.1 + 1) + 4) + 1))
    fun q cs hcs => Nat.mul_le_mul_left ca (Nat.add_le_add_right
      ((length_encProd ..).trans_le (Nat.add_le_add_left (hmapQ.length_le q hcs) _)) 1)).mono
    (t₂ := fun q => c2 * (((encProd e encB q).length + 1) ^ d2 * (count q.1 + 1)))
    fun ⟨a, b⟩ => pair_mapM_time_le (cw := cw) (cr := cr) (ca := ca) (c1 := cM) (d1 := dM) (by
        simp only [encQ, encLin, id_eq, length_encProd, length_encWithUnary]
        omega) (Nat.succ_pos _)
  obtain ⟨_, htP, hbaseT⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hbase
  obtain ⟨c1, d1, hc1⟩ := htP.exists_le
  have hbase1 := hbaseT.mono hc1
  obtain ⟨cf, hfstTS⟩ := (((ComputableInOWithOutput.fst e encUnary).comp_linear hpair).of_enc_eq
    (encC := e) (g := id) fun _ => rfl).computableInO
  obtain ⟨c0, hbind⟩ := ComputesInTimeOn.bind_with (input := encLin)
  have hfull := hbind (hbase1.preprocess hfstTS)
    (second := fun a b => (fun cs => (b, cs)) <$> (List.range (count a)).mapM (step a b)) htail
    (t₂' := fun a => c2 * ((2 * (e a).length + 2 + c1 * ((e a).length + 1) ^ d1) ^ d2 *
      (count a + 1))) fun a b hb => Nat.mul_le_mul_left c2 (Nat.mul_le_mul_right (count a + 1)
    (Nat.pow_le_pow_left (show (encProd e encB (a, b)).length + 1 ≤
        2 * (e a).length + 2 + c1 * ((e a).length + 1) ^ d1 by
      have := hbase1.length_le a hb
      simp only [length_encProd]
      omega) d2))
  refine ⟨3 * c0 + 12 * cf + 2 * c1 + c2 * (c1 + 2) ^ d2 + 20, max d1 (max (d1 * d2) d2) + 1,
    (hfull.mono fun a => by
      simpa only [encLin, length_encWithUnary, id_eq, Nat.mul_assoc] using
        bind_mapM_time_le (c0 := c0) (cf := cf) (c1 := c1) (c2 := c2) (d1 := d1) (d2 := d2)
          (lenE := (e a).length) (O := count a)).congr fun a => by
      simp [ProbComp.eval_bind, ProbComp.eval_map]⟩

private example (count : Unit → ℕ) :
    ∃ c d : ℕ, ComputesInTimeOn (encWithUnary encUnit count) encBits
      (fun a => c * ((encUnit a).length + 1) ^ d * (count a + 1))
      (fun a => BitString.sampleList (count a * 0)) :=
  computesInTimeOn_sampleBlocks (const 0)

private example :
    ∃ c d : ℕ, ComputesInTimeOn (encWithUnary (encProd encUnary encNat) Prod.snd) (encList encNat)
      (fun p => c * ((encProd encUnary encNat p).length + 1) ^ d * (p.2 + 1))
      (fun p => (List.range p.2).mapM fun i => pure i) :=
  computesInTimeOn_mapM_range_linear
    (PolyBounded.self.mono fun p => by
      rw [length_encProd, length_encNat_eq_size]
      omega)
    (snd (encProd encUnary encNat) encNat).isPPTOn

end Cslib.Probability
