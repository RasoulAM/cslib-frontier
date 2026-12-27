/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Reduce
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Repair
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# One round for a link

`roundProg` does the work of a round of `STNU.rounds` for one link: it shortens the edges into the
end and the activation of the link, and then repairs the potential.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.roundProg_spec`: the records and the potential become
  those after the round, or the answer is `0` if there is a negative loop.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_roundProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

/-- One round for a link. The answer is `0` if there is a negative loop, and `1` if not. -/
def roundProg : ReduceArgs → Memory.Prog ℕ
  | ⟨mem, edges, pot, single, ends, n, out, l⟩ => do
    reduceProg ⟨mem, edges, pot, single, ends, n, out, l⟩
    Memory.write (single + l.act) 1
    let r ← repairProg ⟨mem, edges, pot, single, n, l.act, out⟩
    Memory.write (single + l.act) 0
    pure r

/-- What the machine code of `roundProg` needs. -/
def roundSafe (w : ℕ) : ReduceArgs → Memory.State → Prop
  | ⟨mem, edges, pot, single, ends, n, out, l⟩, s =>
    let y : ReduceArgs := ⟨mem, edges, pot, single, ends, n, out, l⟩
    let s₁ := (Memory.spec 0).clientState s (reduceProg y)
    reduceSafe w y s ∧ Fits w 1 ∧ Fits w (single + l.act) ∧
      repairSafe w ⟨mem, edges, pot, single, n, l.act, out⟩
        ⟨Function.update s₁.mem (single + l.act) 1, s₁.frontier⟩

/-- Uniform `Realizes .exact` certificate for `roundProg`. -/
theorem realizes_roundProg :
    Realizes .exact roundProg reduceArgsWords WordEncoding.encode roundSafe (fun _ _ => 0) := by
  unfold roundProg
  realize [realizes_reduceProg, realizes_repairProg]
  all_goals
    obtain ⟨mem, edges, pot, single, ends, n, out, l⟩ := d
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄

/-- **One round.** The records become those of the edges after the round. If `STNU.repair` finds a
potential, the answer is `1` and it is in memory, and if not, the answer is `0`. The marks are clear
and the heap is empty before and after, and its potential pays for the two searches. -/
theorem roundProg_spec {w B recs lowers potB single ends out : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {k : Fin m} {s : Memory.State}
    (hlay : RoundLayout n m (T.records N).length e D recs lowers potB single ends out)
    (hka : N.act k ≠ N.tgt k) (htgt : Function.Injective N.tgt)
    (hT : T.Represents N r.edge) (hh : N.IsLowerPotential r.edge (r.pot[·]))
    (hB : Bounded B T N (r.pot[·]))
    (hB' : Bounded B (T.shorten N k ((N.close r k)[·])) N (r.pot[·]))
    (hU : (N.upper k).natAbs ≤ B) (hL : (N.lower k).natAbs ≤ B) (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode r.pot[p])
    (hsingle : ∀ q : Fin n, s.mem (single + q) = 0)
    (hends : ∀ q : Fin n, s.mem (ends + q) = 0 ↔ ∀ j, N.tgt j ≠ q)
    (hout : out + 3 * (n + 2 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (14 * n + 15 * (T.records N).length + 10 * m + 21)))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let y : ReduceArgs := ⟨⟨e, D⟩, ⟨recs, R, lowers, m⟩, potB, single, ends, n, out,
      linkData N recs T.req.length k⟩
    ∃ c, roundSafe w y s ∧
      Memory.FramedTriple w s (roundProg y) c
        {x | x < lowers ∨ out ≤ x ∨ potB ≤ x ∧ x < single + n} fun b s' =>
          HoldsRecords 3 recs
            (((T.shorten N k ((N.close r k)[·])).records N).map recordWords) s'.mem ∧
          (match N.repair (fun p q => fetch finProdFinEquiv (N.reduce r k) (p, q)) r.pot
              (N.act k) with
            | none => b = 0
            | some h' => b = 1 ∧ ∀ p : Fin n, s'.mem (potB + p) = Signed.encode h'[p]) ∧
          (∀ q : Fin n, s'.mem (single + q) = 0) ∧ EmptyHeap hV s' ∧
          s'.frontier ≤ s.frontier + (14 * n + 15 * R + 10 * m + 21) ∧
          c + heapPotential (n + 1) e s' ≤ 518 * R + 340 * m + 338 * n + 499 +
            322 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro R y
  obtain ⟨c₁, hsafe₁, hreduce⟩ := reduceProg_spec (k := k) hV hD hlay htgt hT hh hB hU hL hwf hrecs
    hlow hpot hsingle hends (by omega) (hfit.of_le (by omega)) hBw hheap
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩ := hlay
  have ha := (N.act k).isLt
  obtain ⟨_, s₁, -, hs₁, hfirst, hmod₁, ⟨hrecs₁, hsingle₁, hheap₁, hfr₁, hcost₁⟩, hwf₁⟩ :=
    (hreduce.wellFormed hwf).exists_eq
  have hfr₁' := hmod₁.1
  have hkeep {x : ℕ} (hx : lowers ≤ x) (hx' : x < out) (hne : x < single ∨ single + n ≤ x) :
      s₁.mem x = s.mem x :=
    hmod₁.2 x (by omega) (by simp only [Set.mem_ofPred_eq]; omega)
  have hlen : ((T.shorten N k ((N.close r k)[·])).records N).length = R := by
    simp [R, STNU.Tables.records, STNU.Tables.shorten]
  -- The state with the mark of the activation.
  let s₂ : Memory.State := ⟨Function.update s₁.mem (single + N.act k) 1, s₁.frontier⟩
  obtain ⟨h₂, hsingle₂, hheap₂, hp₂⟩ := emptyHeap_mark hheap₁ (t := s₂) (N.act k) rfl
    (by omega) (hfit.of_le (by omega))
  have hf₂ : s₂.frontier = s₁.frontier := rfl
  obtain ⟨c₂, hsafe₂, hrepair⟩ := repairProg_spec (k := k) (s := s₂) (lo := recs) (h := r.pot)
    (single := single) (out := out) (recs := recs) (lowers := lowers) (potB := potB)
    hV hD (hT.reduce hka).1 (fun p q hq => STNU.le_add_min_reduce hh k p q hq) hB'
    (hwf₁.write _ (hBw.of_le (by omega)))
    (hrecs₁.congr fun x _ hx => h₂ (by rw [List.length_map, hlen] at hx; omega))
    (hlow.congr fun x hx hx' => by
      simp only [STNU.lowerRecords, List.length_map, List.length_finRange] at hx'
      exact (h₂ (by omega)).trans (hkeep hx (by omega) (by omega)))
    (fun p => ((h₂ (by omega)).trans (hkeep (by omega) (by omega) (by omega))).trans (hpot p))
    (fun q => (hsingle₂ q).trans (by rw [hsingle₁]))
    l₁ l₂ le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) l₃
    (by omega) (hfit.of_le (by omega)) hBw hheap₂
  rw [hlen] at hsafe₂ hrepair
  refine ⟨c₁ + (c₂ + 1 + 1), ⟨hsafe₁, hBw.of_le (by omega),
    hfit.of_le (by dsimp only [linkData]; omega), ?_⟩, ?_⟩
  · rw [hs₁]
    exact hsafe₂
  unfold roundProg
  dsimp only [y, linkData]
  refine .bind_same ((hfirst.frame_mono fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢; omega).mono le_rfl fun _ u ⟨_, hu⟩ => ?_)
  subst hu
  refine .write_bind_of_mem (by omega) (hBw.of_le (by omega)) (.inr (.inr (by omega))) ?_
  change Memory.FramedTriple w s₂ _ _ _ _
  obtain ⟨b, s₃, -, -, hsecond, hmod₃, hres, hheap₃, hfr₃, hcost₃⟩ := hrepair.exists_eq
  have hfr₃' := hmod₃.1
  have hkeep₃ {x : ℕ} (hx : recs ≤ x) (hx' : x < out) (hne : x < potB ∨ potB + n ≤ x) :
      s₃.mem x = s₂.mem x :=
    hmod₃.2 x (by omega) (by simp only [Set.mem_ofPred_eq]; omega)
  refine .bind_same ((hsecond.frame_mono fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢; omega).mono le_rfl fun b' u ⟨hb', hu⟩ => ?_)
  subst hb' hu
  refine .write_bind_of_mem (c := 0) (by omega) (hBw.of_le (by omega)) (.inr (.inr (by omega))) ?_
  let s₄ : Memory.State := ⟨Function.update u.mem (single + N.act k) 0, u.frontier⟩
  obtain ⟨h₄, hsingle₄, hheap₄, hp₄⟩ := emptyHeap_mark hheap₃ (t := s₄) (N.act k) rfl
    (by omega) (hfit.of_le (by omega))
  have hf₄ : s₄.frontier = u.frontier := rfl
  change Memory.FramedTriple w s₄ _ _ _ _
  refine .pure ⟨hrecs₁.congr fun x hx hx' => ?_, ?_, fun q => ?_, hheap₄, by omega, by omega⟩
  · rw [List.length_map, hlen] at hx'
    exact (h₄ (by omega)).trans ((hkeep₃ hx (by omega) (by omega)).trans (h₂ (by omega)))
  · split at hres <;> rename_i e'
    · rw [e']
      exact hres
    · rw [e']
      exact ⟨hres.1, fun p => (h₄ (by omega)).trans (hres.2 p)⟩
  · rw [hsingle₄, hkeep₃ (by omega) (by omega) (by omega), hsingle₂, hsingle₁]
    split_ifs <;> rfl

end Cslib.Algorithms.WordRAM.TemporalNetworks
