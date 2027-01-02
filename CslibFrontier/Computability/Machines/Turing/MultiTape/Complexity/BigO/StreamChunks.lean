/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Foundations.Data.BitString.List

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.EncLen

/-!
# Fixed-width chunk streaming evaluation (`ComputableInO`)

Provides a single-pass deterministic multi-tape TM evaluator
`Turing.MultiTapeTM.exists_computableInO_streamChunks` that partitions a flat bit tape `coins`
into fixed-width chunks of size `budget s ≥ 1` and evaluates a polynomial-time seeded function
`evalOne (s, o) chunk` on each chunk without copying the full tape. The running time and space are
linear in `coins.length` times a polynomial in `(encS s).length + Nat.size coins.length + 1`, built
via `ComputableInTimeAndSpace.streamFold_pair_list`.

## Main results

* `Turing.MultiTapeTM.exists_computableInO_streamChunks`: single-pass deterministic fixed-width
  chunk streaming evaluator agreeing with
  `List.zipWith (fun o row => evalOne (s, o) row) (List.range m) (BitString.listRows m (budget s)
  coins)` whenever `coins.length = m * budget s`.

## References

* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, `origin/main` commit `d8e1b9646722c695b0553cf994ee4f2d92a22c52`):
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO.lean` and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinarySizeFacts.lean`
  (Christian Reitwiessner),
  `CslibFrontier/Foundations/Data/BitString/List.lean` (Bolton Bailey, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat.lean` and
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Binary.lean`
  (Samuel Schlesinger, Karn Seth), and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/StreamFoldFinal.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/BitString.lean`, and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/StreamFold.lean`
  (Samuel Schlesinger).
-/

public section

namespace Turing.MultiTapeTM

open Cslib ComputableInPolyTime

private def chunkStep {σ : Type} (budget : σ → ℕ) (st : σ × ℕ × List Bool) (b : Bool) :
    σ × ℕ × List Bool :=
  if st.2.2.length + 1 < budget st.1 then (st.1, st.2.1, st.2.2 ++ [b])
  else (st.1, st.2.1 + 1, [])

private def chunkEmit {σ β : Type} (budget : σ → ℕ) (evalOne : σ × ℕ → List Bool → β)
    (st : σ × ℕ × List Bool) (b : Bool) : List β :=
  if st.2.2.length + 1 < budget st.1 then []
  else [evalOne (st.1, st.2.1) (st.2.2 ++ [b])]

private theorem streamRun_append {σ α β : Type*} (next : σ × α → σ) (emit : σ × α → List β)
    (st : σ) (l₁ l₂ : List α) :
    streamRun next emit st (l₁ ++ l₂) =
      streamRun next emit st l₁ ++
        streamRun next emit (streamState st next l₁ l₁.length) l₂ := by
  induction l₁ generalizing st with
  | nil => simp [streamRun, streamState]
  | cons a t ih => simp [streamRun, streamState, ih, List.append_assoc]

private theorem streamRun_chunk_block {σ β : Type} (budget : σ → ℕ)
    (evalOne : σ × ℕ → List Bool → β) (s : σ) (o : ℕ) (buf rem : List Bool)
    (hsum : buf.length + rem.length = budget s) (hpos : 0 < rem.length) :
    streamState (s, o, buf) (fun p => chunkStep budget p.1 p.2) rem rem.length = (s, o + 1, []) ∧
    streamRun (fun p => chunkStep budget p.1 p.2) (fun p => chunkEmit budget evalOne p.1 p.2)
      (s, o, buf) rem = [evalOne (s, o) (buf ++ rem)] := by
  induction rem generalizing buf with
  | nil => simp at hpos
  | cons b t ih => cases t with
    | nil => simp [streamState, streamRun, chunkStep, chunkEmit,
        show ¬ (buf.length + 1 < budget s) by grind]
    | cons b' t' => simpa [streamState, streamRun, chunkStep, chunkEmit,
        show buf.length + 1 < budget s by grind, List.append_assoc] using
                      ih (buf ++ [b]) (by grind) (Nat.succ_pos _)

private theorem streamRun_chunk_blocks {σ β : Type} (budget : σ → ℕ)
    (evalOne : σ × ℕ → List Bool → β) (hB : ∀ s, 1 ≤ budget s) (s : σ) (m o : ℕ)
    (coins : List Bool) (hlen : coins.length = m * budget s) :
    streamRun (fun p => chunkStep budget p.1 p.2) (fun p => chunkEmit budget evalOne p.1 p.2)
      (s, o, []) coins =
    List.zipWith (fun i row => evalOne (s, i) row) (List.range' o m)
      (BitString.listRows m (budget s) coins) := by
  induction m generalizing o coins with
  | zero => simp [show coins = [] by grind, streamRun, BitString.listRows]
  | succ m ih =>
    have hfront := List.length_take_of_le (l := coins) (by nlinarith [hB s])
    have hblk := streamRun_chunk_block budget evalOne s o [] (coins.take (budget s))
      (by simpa using hfront) (hfront.symm ▸ hB s)
    rw [← List.take_append_drop (budget s) coins, streamRun_append, hblk.1, hblk.2,
      ih (o + 1) _ (by grind), BitString.listRows_succ_append m (budget s) hfront, List.range'_succ]
    rfl

private theorem chunkState_le {σ : Type} {encS : σ ↪ List Bool} {budget : σ → ℕ}
    {cb db : ℕ} (hB : ∀ s, 1 ≤ budget s)
    (hcb : ∀ s, (encUnary (budget s)).length ≤ cb * ((encS s).length + 1) ^ db)
    (p : σ × List Bool) (j : ℕ) :
    (encProd encS (encProd encNat encBits)
      (streamState (p.1, 0, []) (fun q => chunkStep budget q.1 q.2) p.2 j)).length ≤
      (2 * cb + 14) * ((encS p.1).length + Nat.size p.2.length + 1) ^ max db 1 := by
  set W := (encS p.1).length + Nat.size p.2.length + 1
  obtain ⟨h1', h2', h2⟩ := streamState_inv_exact (P := fun (st : σ × ℕ × List Bool) (k : ℕ) =>
      st.1 = p.1 ∧ st.2.1 ≤ k ∧ st.2.2.length < budget p.1) (Q := fun _ => True)
    (next := fun q => chunkStep budget q.1 q.2) (s := (p.1, 0, [])) (xs := p.2)
    ⟨rfl, Nat.zero_le 0, hB p.1⟩ (fun _ _ => trivial) (fun s b _ hs _ => by
      rw [chunkStep, hs.1]
      split_ifs <;> grind) j
  set st := streamState (p.1, 0, []) (fun q => chunkStep budget q.1 q.2) p.2 j
  have hcb' : budget p.1 ≤ cb * W ^ max db 1 := (by simpa [encUnary_apply] using hcb p.1 :
    budget p.1 ≤ _).trans (Nat.mul_le_mul_left cb ((Nat.pow_le_pow_left (by omega) db).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))))
  have hsz : (encNat st.2.1).length ≤ Nat.size p.2.length :=
    (length_encNat_eq_size _).trans_le (Nat.size_le_size (h2'.trans (Nat.min_le_right _ _)))
  have h1 : (encS st.1).length = (encS p.1).length := congrArg (fun x => (encS x).length) h1'
  have h3 : (encProd encS (encProd encNat encBits) st).length ≤ 4 * W + 2 * budget p.1 + 6 := by
    enc_len [W]
  nlinarith [Nat.le_self_pow (by omega : max db 1 ≠ 0) W,
    Nat.one_le_pow (max db 1) W (Nat.succ_pos _)]

/-- Single-pass fixed-width coin-chunk streaming evaluator: given a polytime block budget
`budget s ≥ 1` and a polytime seeded evaluator `evalOne`, there exists a deterministic streaming
function `run (s, coins)` computable in time linear in `coins.length` times a polynomial in
`(encS s).length + Nat.size coins.length + 1` that agrees with
`List.zipWith (fun o row => evalOne (s, o) row) (List.range m) (BitString.listRows m (budget s)
coins)` whenever `coins.length = m * budget s`. -/
theorem exists_computableInO_streamChunks {σ β : Type} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {budget : σ → ℕ} {evalOne : σ × ℕ → List Bool → β}
    (hB : ∀ s, 1 ≤ budget s)
    (hBPoly : ComputableInPolyTime budget encS encUnary)
    (hevalPoly : ComputableInPolyTime (fun q : (σ × ℕ) × List Bool => evalOne q.1 q.2)
      (encProd (encProd encS encNat) encBits) encB) :
    ∃ (run : σ × List Bool → List β) (d : ℕ),
      ComputableInO run (encProd encS encBits) (encList encB)
        (fun p => (p.2.length + 1) * ((encS p.1).length + Nat.size p.2.length + 1) ^ d)
        (fun p => (p.2.length + 1) * ((encS p.1).length + Nat.size p.2.length + 1) ^ d) ∧
      ∀ s m coins, coins.length = m * budget s →
        run (s, coins) =
          List.zipWith (fun o row => evalOne (s, o) row) (List.range m)
            (BitString.listRows m (budget s) coins) := by
  let encSt := encProd encS (encProd encNat encBits)
  let step : (σ × ℕ × List Bool) × Bool → σ × ℕ × List Bool := fun p => chunkStep budget p.1 p.2
  let emit : (σ × ℕ × List Bool) × Bool → List β := fun p => chunkEmit budget evalOne p.1 p.2
  let encWrap : σ × List Bool ↪ List Bool := ⟨fun p => encProd encSt (encList encBool)
    ((p.1, 0, []), p.2), fun _ _ h => by simpa [Prod.ext_iff] using (encProd ..).injective h⟩
  have hwrap := (((ComputableInOWithOutput.fst encS encBits).prod (ComputableInOWithOutput.const
    (0, []))).prod (ComputableInDegree.bitsToList.inO_one.comp_linear (ComputableInOWithOutput.snd
    encS encBits))).of_enc_eq (encC := encWrap) (g := id) fun _ => rfl
  have hsS := (fst encS (encProd encNat encBits)).comp (fst encSt encBool)
  have hst2 := (snd encS (encProd encNat encBits)).comp (fst encSt encBool)
  have hcnt := (fst encNat encBits).comp hst2
  have hbuf := (snd encNat encBits).comp hst2
  have hbuf1 := bitsAppend hbuf
    ((snd encSt encBool).of_enc_eq (g := fun p => [p.2]) fun _ => by simp [encBool_apply])
  have hcond := unary_lt' (unary_add' (length_bits.comp hbuf) (const 1)) (hBPoly.comp hsS)
  obtain ⟨cb, db, hcb⟩ := hBPoly.polyBounded_length.exists_le
  let W (p : σ × List Bool) : ℕ := (encS p.1).length + Nat.size p.2.length + 1
  obtain ⟨csf, dsf, hsf⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := encWrap) (fun p => (p.1, 0, [])) Prod.snd (fun _ => rfl)
    ((hcond.ite (hsS.prod (hcnt.prod hbuf1)) (hsS.prod ((binary_add' hcnt (const 1)).prod
      (const [])))).of_enc_eq (g := step) fun _ => by
        simp only [step, chunkStep, encSt, Function.comp_def, decide_eq_true_eq])
    ((hcond.ite (const []) ((hevalPoly.comp ((hsS.prod hcnt).prod hbuf1)).cons' (const []))
      ).of_enc_eq (g := emit) fun _ => by
        simp only [emit, chunkEmit, Function.comp_def, decide_eq_true_eq])
    (fun p => streamRun_streamEmit encB step emit (p.1, 0, []) p.2)
    (lMax := fun p => (2 * cb + 14) * W p ^ max db 1) (fun p j _ => chunkState_le hB hcb p j)
    (fun p j _ => (show (encBool p.2[j]).length = 1 by simp [encBool_apply]).trans_le
      (Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.one_le_pow _ (W p) (Nat.succ_pos _)))))
  let C := (2 * cb + 15) ^ dsf + 15
  refine ⟨fun p => streamRun step emit (p.1, 0, []) p.2, max db 1 * dsf + 1,
    ((ComputableInO.of_bounds hsf (.refl _) (.refl _)).comp hwrap.computableInO).weaken
      ⟨csf * C + 24, fun p => ?_⟩ ⟨csf * C + 24, fun p => ?_⟩, fun s m coins hlen =>
    List.range_eq_range'.symm ▸ streamRun_chunk_blocks budget evalOne hB s m 0 coins hlen⟩
  all_goals
    have hb := length_encList_le encBool p.2 (b := 1) fun b _ => by simp [encBool_apply]
    have hwl : (encWrap p).length ≤ 4 * (encS p.1).length + 3 * p.2.length + 10 := by
      change (encProd encSt (encList encBool) ((p.1, 0, []), p.2)).length ≤ _
      enc_len [encSt, length_encNat_eq_size, Nat.size_zero]
    set P := W p ^ (max db 1 * dsf + 1)
    have hpow : ((2 * cb + 14) * W p ^ max db 1 + 1) ^ dsf ≤ (2 * cb + 15) ^ dsf * P :=
      (pow_scale_le_of_pos (by omega) (Nat.one_le_pow (max db 1) (W p) (Nat.succ_pos _)) le_rfl
        (by nlinarith [Nat.one_le_pow (max db 1) (W p) (Nat.succ_pos _)])).trans
        (Nat.mul_le_mul_left _ ((Nat.pow_mul ..).symm.le.trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))))
    have hW : W p ≤ P := Nat.le_self_pow (by omega) _
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hin := length_encProd encS encBits p
    dsimp only [W, id, encBits_apply] at hin hpow hW hP1 ⊢
    set X := ((2 * cb + 14) * ((encS p.1).length + p.2.length.size + 1) ^ max db 1 + 1) ^ dsf
    set M := (p.2.length + 1) * P
    have hM : (encWrap p).length + (p.2.length + 1) * X + 1 ≤ C * M := by
      have hX : (p.2.length + 1) * X ≤ (2 * cb + 15) ^ dsf * M :=
        (Nat.mul_le_mul_left (p.2.length + 1) hpow).trans_eq (Nat.mul_left_comm ..)
      nlinarith [show C = (2 * cb + 15) ^ dsf + 15 from rfl, show M = (p.2.length + 1) * P from rfl]
    nlinarith [show M = (p.2.length + 1) * P from rfl,
      (Nat.mul_assoc csf _ _).symm ▸ Nat.mul_le_mul_left csf hM,
      Nat.mul_le_mul_left csf (show X + 1 ≤ (encWrap p).length + (p.2.length + 1) * X + 1 by
        nlinarith [Nat.le_mul_of_pos_left X (Nat.succ_pos p.2.length)]),
      show (csf * C + 24) * (M + 1) = csf * C * M + 24 * M + (csf * C + 24) by ring]

private example :
    ∃ (run : Unit × List Bool → List (List Bool)) (d : ℕ),
      ComputableInO run (encProd encUnit encBits) (encList encBits)
        (fun p => (p.2.length + 1) * ((encUnit p.1).length + Nat.size p.2.length + 1) ^ d)
        (fun p => (p.2.length + 1) * ((encUnit p.1).length + Nat.size p.2.length + 1) ^ d) ∧
      ∀ s m coins, coins.length = m * 1 →
        run (s, coins) =
          List.zipWith (fun _ row => row) (List.range m) (BitString.listRows m 1 coins) :=
  exists_computableInO_streamChunks (encS := encUnit) (encB := encBits)
    (budget := fun _ => 1) (evalOne := fun _ bs => bs)
    (fun _ => le_rfl) (const 1) (snd (encProd encUnit encNat) encBits)

end Turing.MultiTapeTM
