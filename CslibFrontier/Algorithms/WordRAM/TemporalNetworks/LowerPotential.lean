/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.RoundSearch
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Lowering the potential after the second search

The second search of a round finds how far the potential must decrease. `lowerPotentialProg` takes
the minimum of the potential and the distances in the table.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.lowerPotentialProg_spec`: the new potential is the one
  in `STNU.repair`, with at most `3 * n` memory operations.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_lowerPotentialProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed

private def lowerPotentialBody (x : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((dist, pot, c), p) := x
  let d ← Memory.read (dist + p)
  if d = 0 then pure () else
  let a ← signedAddProg ((d - 1) + (d - 1), c)
  if a % 2 = 0 then pure () else
  let h ← Memory.read (pot + p)
  let v ← signedAddProg (h, a)
  Memory.write (pot + p) v

private def lowerPotentialBodySafe (w : ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((dist, pot, c), p) := x
  dist + p < s.frontier ∧ pot + p < s.frontier ∧
    Fits w (2 * s.mem (dist + p) + s.mem (pot + p) + c + 4)

private theorem realizes_lowerPotentialBody :
    Realizes .exact lowerPotentialBody WordEncoding.encode WordEncoding.encode
      lowerPotentialBodySafe (fun _ _ => 0) := by
  unfold lowerPotentialBody
  realize [signedAddProg_realizes]
  all_goals
    rcases d with ⟨⟨dist, pot, c⟩, p⟩
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hfr := hmem.frontier_fits
    have ha := clientResult_signedAddProg_le s (s.mem (dist + p) - 1 + (s.mem (dist + p) - 1)) c
    simp only [clientState_signedAddProg, client_simps] at *
    first | omega | exact hfr.of_le (by omega) | exact h₃.of_le (by omega)

/-- Lower each of `n` entries of the potential by the entry of the distance table plus the number
with code `c`, if the sum is negative. -/
def lowerPotentialProg : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog Unit
  | (x, n) => forRangeProg lowerPotentialBody x n

/-- What the machine code of `lowerPotentialProg` needs. -/
def lowerPotentialSafe (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | (x, n), s => forRangeSafe lowerPotentialBody lowerPotentialBodySafe w x n s

/-- Uniform `Realizes .exact` certificate for `lowerPotentialProg`. -/
theorem realizes_lowerPotentialProg :
    Realizes .exact lowerPotentialProg WordEncoding.encode WordEncoding.encode lowerPotentialSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_lowerPotentialBody fun x t => by
    unfold lowerPotentialBody
    simp only [client_simps]
    omega

variable {n : ℕ}

private theorem lowerPotentialBody_spec {w potB : ℕ} {D : Block} {pot : Fin n → ℤ} {C : ℤ}
    {t : Memory.State} {p : Fin n} (hpot : t.mem (potB + p) = Signed.encode (pot p))
    (hdist : D.base + p < t.frontier) (hpotf : potB + p < t.frontier)
    (hsmall : Fits w (2 * t.mem (D.base + p) + Signed.encode (pot p) + Signed.encode C + 4)) :
    Memory.FramedTriple w t (lowerPotentialBody ((D.base, potB, Signed.encode C), p)) 3 {potB + p}
      fun _ t' => t'.frontier = t.frontier ∧ t'.mem (potB + p) = Signed.encode
        ((min (pot p : WithTop ℤ) (tableDist D (fun v => -pot v) C t p)).untopD 0) := by
  dsimp only [lowerPotentialBody, tableDist]
  cases hx : t.mem (D.base + p) with
  | zero =>
    framed_triple [hx]
  | succ x =>
  have hx2 : x + 1 - 1 + (x + 1 - 1) = Signed.encode x := by
    rw [Signed.encode_natCast_eq_add_self, Nat.add_sub_cancel]
  have hd : (Dictionary.Memory.decode (x + 1)).elim ⊤
      (fun d => ((d + C - -pot p : ℤ) : WithTop ℤ)) = ((x + C + pot p : ℤ) : WithTop ℤ) := by
    simp [sub_neg_eq_add]
  rw [hx] at hsmall
  have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
    (clientState_signedAddProg t _) (clientResult_signedAddProg t x C)
    (memoryCost_signedAddProg _ t).le
  have hadd₂ := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
    (clientState_signedAddProg t _) (clientResult_signedAddProg t (pot p) (x + C))
    (memoryCost_signedAddProg _ t).le
  have hfit : Fits w (Signed.encode (pot p + (x + C))) := hsmall.of_le (by
    unfold Signed.encode
    split_ifs <;> omega)
  rw [hd, ← WithTop.coe_min, WithTop.untopD_coe]
  by_cases hneg : (x + C : ℤ) < 0
  · have hodd : Signed.encode (x + C) % 2 ≠ 0 := by simp [Signed.encode_mod_two, hneg]
    framed_triple [hx, hx2, hodd, hpot]
    refine ⟨rfl, ?_⟩
    rw [min_eq_right (by omega), add_comm (x + C : ℤ)]
    exact Function.update_self ..
  · have heven : Signed.encode (x + C) % 2 = 0 := by simp [Signed.encode_mod_two, hneg]
    framed_triple [hx, hx2, heven]
    exact ⟨rfl, by rw [min_eq_left (by omega), hpot]⟩

/-- **The repaired potential.** Each entry becomes the minimum of the old one and the distance that
the table holds. -/
theorem lowerPotentialProg_spec {w potB : ℕ} {D : Block} {pot : Fin n → ℤ} {C : ℤ}
    {s : Memory.State} (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode (pot p))
    (hdist : D.base + n ≤ s.frontier) (hpotf : potB + n ≤ s.frontier)
    (hdisj : D.base + n ≤ potB ∨ potB + n ≤ D.base)
    (hsmall : ∀ p : Fin n,
      Fits w (2 * s.mem (D.base + p) + Signed.encode (pot p) + Signed.encode C + 4)) :
    let x := ((D.base, potB, Signed.encode C), n)
    lowerPotentialSafe w x s ∧
      Memory.FramedTriple w s (lowerPotentialProg x) (3 * n) (Set.Ico potB (potB + n)) fun _ t =>
        t.frontier = s.frontier ∧ ∀ p : Fin n, t.mem (potB + p) = Signed.encode
          ((min (pot p : WithTop ℤ) (tableDist D (fun v => -pot v) C s p)).untopD 0) := by
  intro x
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧ ∀ p : Fin n,
      (p < k → t.mem (potB + p) = Signed.encode
        ((min (pot p : WithTop ℤ) (tableDist D (fun v => -pot v) C s p)).untopD 0)) ∧
      (k ≤ p → t.mem (potB + p) = Signed.encode (pot p)))
    ⟨rfl, fun p => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => hpot p⟩⟩
    (fun k hk t ⟨hfr, ht⟩ hmod => ?_) fun t h _ => ⟨h.1, fun p => (h.2 p).1 p.isLt⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin n, q.val = k := ⟨⟨k, hk⟩, rfl⟩
  have hd : t.mem (D.base + q) = s.mem (D.base + q) :=
    hmod.2 _ (by omega) fun h => by rw [Set.mem_Ico] at h; omega
  have hh := (ht q).2 le_rfl
  have hf := hsmall q
  rw [← hd] at hf
  refine ⟨⟨by omega, by omega, by rw [hh]; exact hf⟩,
    (lowerPotentialBody_spec hh (by omega) (by omega) hf).weaken
      (Set.singleton_subset_iff.mpr ⟨by omega, by omega⟩)
      fun _ t' ⟨hfr', h⟩ hm => ⟨hfr'.trans hfr, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | hp
    · exact (hm.2 _ (by omega) (by rw [Set.mem_singleton_iff]; omega)).trans ((ht p).1 hp)
    · obtain rfl : p = q := Fin.ext hp
      rw [h]
      simp only [tableDist, hd]
  · exact (hm.2 _ (by omega) (by rw [Set.mem_singleton_iff]; omega)).trans ((ht p).2 (by omega))

end Cslib.Algorithms.WordRAM.TemporalNetworks
