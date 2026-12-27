/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ReducedArcs
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# The least potential that the edges into a time-point allow

`leastIntoProg` goes through the ordinary edges and finds the least `pot p + w` over the edges
`(p, w)` into a time-point. The checker needs it twice in a round: before the potential is repaired
it is where the repair starts, and after the repair it shows whether there is a negative loop.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.leastIntoProg_spec`: the program finds the least value,
  with at most `4` memory operations for each edge, and writes nothing.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_leastIntoProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra

private def leastIntoBody (x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((recs, pot, a), i), acc) := x
  let q ← Memory.read (recs + 3 * i + 1)
  if q ≠ a then pure acc else
  let c ← Memory.read (recs + 3 * i + 2)
  if c = 1 then pure acc else
  let p ← Memory.read (recs + 3 * i)
  let h ← Memory.read (pot + p)
  let v ← signedAddProg (h, c)
  if acc = 1 then pure v else if SignedLtWord v acc then pure v else pure acc

private def leastIntoBodySafe (w : ℕ) (x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((recs, pot, _), i), _) := x
  let p := s.mem (recs + 3 * i)
  recs + 3 * i + 2 < s.frontier ∧ pot + p < s.frontier ∧
    Fits w (s.mem (pot + p) + s.mem (recs + 3 * i + 2) + 2)

private theorem realizes_leastIntoBody :
    Realizes .exact leastIntoBody WordEncoding.encode WordEncoding.encode leastIntoBodySafe
      (fun _ _ => 0) := by
  unfold leastIntoBody
  realize [signedAddProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨recs, pot, a⟩, i⟩, acc⟩
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hfr := hmem.frontier_fits
    try dsimp only
    first | omega | exact hfr.of_le (by omega) | exact h₃.of_le (by omega)

/-- The least sum of the potential and the length over the edges into `a`, among `count` records:
`1` if there is none. -/
def leastIntoProg : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | (env, count) => forRangeFoldProg leastIntoBody env count 1

/-- What the machine code of `leastIntoProg` needs. -/
def leastIntoSafe (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | (env, count), s => Fits w 1 ∧ forRangeFoldSafe leastIntoBody leastIntoBodySafe w env count 1 s

/-- Uniform `Realizes .exact` certificate for `leastIntoProg`. -/
theorem realizes_leastIntoProg :
    Realizes .exact leastIntoProg WordEncoding.encode WordEncoding.encode leastIntoSafe
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_leastIntoBody fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ _ => by
    rw [leastIntoBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold leastIntoProg
  realize [hloop]
  · exact h.1
  · exact h.2

variable {n m : ℕ}

/-- What a record contributes. -/
private def value (pot : Fin n → ℤ) (a : Fin n) : Fin n × Fin n × WithTop ℤ → WithTop ℤ
  | (p, q, c) => if q = a then (pot p : WithTop ℤ) + c else ⊤

private theorem leastIntoBody_spec {w recs potB i : ℕ} {t : Memory.State} {pot : Fin n → ℤ}
    {p q a : Fin n} {c acc : WithTop ℤ}
    (hr : ∀ j : Fin 3, t.mem (recs + 3 * i + j) = recordWords (p, q, c) j)
    (hpot : ∀ p : Fin n, t.mem (potB + p) = Signed.encode (pot p))
    (hrecs : recs + 3 * i + 2 < t.frontier) (hpotf : potB + n ≤ t.frontier)
    (hsmall : Fits w (Signed.encode (pot p) + Signed.encodeDist c + 2)) :
    leastIntoBodySafe w (((recs, potB, a), i), Signed.encodeDist acc) t ∧
      Memory.FramedTriple w t (leastIntoBody (((recs, potB, a), i), Signed.encodeDist acc)) 4 ∅
        fun r t' => r = Signed.encodeDist (min acc (value pot a (p, q, c))) ∧ t' = t := by
  have hp : t.mem (recs + 3 * i) = p := hr 0
  have hq : t.mem (recs + 3 * i + 1) = q := hr 1
  have hc : t.mem (recs + 3 * i + 2) = Signed.encodeDist c := hr 2
  have hpl := p.isLt
  refine ⟨⟨hrecs, by rw [hp]; omega, by rw [hp, hc, hpot]; exact hsmall⟩, ?_⟩
  dsimp only [leastIntoBody]
  by_cases hqa : q = a
  · subst hqa
    cases c with
    | top =>
      framed_triple [hq, hc, Signed.encodeDist_top]
      simp [value]
    | coe c =>
      have hc1 := Signed.encode_ne_one c
      rw [Signed.encodeDist_coe] at hc
      have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
        (clientState_signedAddProg t _) (clientResult_signedAddProg t (pot p) c)
        (memoryCost_signedAddProg _ t).le
      have hv : value pot q (p, q, (c : WithTop ℤ)) = ((pot p + c : ℤ) : WithTop ℤ) := by
        simp [value]
      rw [hv]
      framed_triple [hq, hc, hc1, hp, hpot]
      · rename_i h
        rw [Signed.encodeDist_eq_one_iff] at h
        rw [h, min_top_left]
        exact ⟨rfl, rfl⟩
      · rename_i h₁ h₂
        lift acc to ℤ using fun h => h₁ (by simp [h])
        have hlt := (signedLtWord_iff _ _).mp h₂
        rw [min_eq_right (by exact_mod_cast hlt.le)]
        exact ⟨rfl, rfl⟩
      · rename_i h₁ h₂
        lift acc to ℤ using fun h => h₁ (by simp [h])
        have hle := not_lt.mp ((signedLtWord_iff _ _).not.mp h₂)
        rw [min_eq_left (by exact_mod_cast hle)]
        exact ⟨rfl, rfl⟩
  · have hqa' : q.val ≠ a := Fin.val_ne_of_ne hqa
    framed_triple [hq, hqa']
    simp [value, hqa]

/-- **The least value over the edges into a time-point.** -/
theorem leastIntoProg_spec {w recs potB : ℕ} {T : STNU.Tables n m} {N : STNU (Fin n) (Fin m) ℤ}
    {O : Fin n → Fin n → WithTop ℤ} {pot : Fin n → ℤ} {s : Memory.State} (hT : T.Represents N O)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode (pot p))
    (hrecsf : recs + 3 * (T.records N).length ≤ s.frontier) (hpotf : potB + n ≤ s.frontier)
    (hw : Fits w 1) (hsmall : ∀ p q c, (p, q, c) ∈ T.records N →
      Fits w (Signed.encode (pot p) + Signed.encodeDist c + 2)) (a : Fin n) :
    let x := ((recs, potB, (a : ℕ)), (T.records N).length)
    leastIntoSafe w x s ∧
      Memory.FramedTriple w s (leastIntoProg x) (4 * (T.records N).length) ∅ fun r t =>
        r = Signed.encodeDist (Finset.univ.inf fun p => (pot p : WithTop ℤ) + O p a) ∧
          t = s := by
  intro x
  have hL := STNU.Tables.lists_edgesInto hT a
  have hfold (l : List (Fin n × Fin n × WithTop ℤ)) (b : WithTop ℤ) :
      b ≤ (l.map (value pot a)).foldl min ⊤ ↔ ∀ r ∈ l, b ≤ value pot a r := by
    induction l using List.reverseRecOn <;> simp_all [or_imp, forall_and]
  have hinf : (Finset.univ.inf fun p => (pot p : WithTop ℤ) + O p a) =
      ((T.records N).map (value pot a)).foldl min ⊤ := by
    refine eq_of_forall_le_iff fun b => ?_
    rw [hfold, Finset.le_inf_iff]
    constructor
    · rintro h ⟨p, q, c⟩ hr
      by_cases hq : q = a
      · subst hq
        cases c with
        | top => simp [value]
        | coe c =>
          simpa [value] using (h p (Finset.mem_univ p)).trans
            (add_le_add_right (hL.le (STNU.Tables.mem_edgesInto.mpr hr)) _)
      · simp [value, hq]
    · intro h p _
      cases e : O p a with
      | top => simp
      | coe c => simpa [value] using h _ (STNU.Tables.mem_edgesInto.mp (hL.mem e))
  rw [hinf]
  refine (forRangeFoldProg_framed (fun k acc t => t = s ∧ acc = Signed.encodeDist
      ((((T.records N).take k).map (value pot a)).foldl min ⊤))
    ⟨rfl, by simp⟩ (fun k hk acc t ⟨ht, hacc⟩ _ => ?_)
    fun acc t ⟨ht, hacc⟩ _ => ⟨by simpa using hacc, ht⟩).imp_left (⟨hw, ·⟩)
  subst ht hacc
  have hr (j : Fin 3) : t.mem (recs + 3 * k + j) = recordWords (T.records N)[k] j := by
    rw [hrecs k (by simpa using hk) j, List.getElem_map]
  have hmem := List.getElem_mem hk
  have hnext : (((T.records N).take (k + 1)).map (value pot a)).foldl min ⊤ =
      min ((((T.records N).take k).map (value pot a)).foldl min ⊤)
        (value pot a (T.records N)[k]) := by
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.foldl_append]
    rfl
  rw [hnext]
  generalize (T.records N)[k] = r at hr hmem ⊢
  obtain ⟨p, q, c⟩ := r
  obtain ⟨h₁, h₂⟩ := leastIntoBody_spec (a := a) hr hpot (by omega) hpotf (hsmall p q c hmem)
  exact ⟨h₁, h₂.weaken subset_rfl fun _ _ h _ => ⟨h.2, h.1⟩⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks
