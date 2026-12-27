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
# Storing the distances of the first search

After the first search of a round, the distances become the row of edges into the end of the link,
and they shorten the row of edges into its activation.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.storeRowsProg_spec`: the records become those of
  `STNU.Tables.shorten`, with at most `5 * n` memory operations.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_storeRowsProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.TemporalNetworks

variable {n m : ℕ}

private theorem mul_add_lt (j : Fin m) (p : Fin n) : j * n + p < m * n := by
  have := Nat.mul_le_mul_right n j.isLt
  have := p.isLt
  rw [Nat.succ_mul] at *
  omega

theorem holdsRecords_rows_iff {b : ℕ} {f : Fin m → Fin n → Fin n × Fin n × WithTop ℤ}
    {mem : ℕ → ℕ} :
    HoldsRecords 3 b (((List.finRange m).flatMap fun j => (List.finRange n).map (f j)).map
        recordWords) mem ↔
      ∀ (j : Fin m) (p : Fin n) (i : Fin 3),
        mem (b + 3 * (j * n + p) + i) = recordWords (f j p) i := by
  have h : ((List.finRange m).flatMap fun j => (List.finRange n).map (f j)).map recordWords =
      List.ofFn fun x : Fin (m * n) =>
        recordWords (f (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) := by
    rw [List.ofFn_mul, List.flatMap_def, List.map_flatten, ← List.ofFn_eq_map, List.map_ofFn]
    congr 2
    funext j
    rw [Function.comp_apply, ← List.ofFn_eq_map, List.map_ofFn]
    congr 1
    funext p
    have : (⟨j * n + p, mul_add_lt j p⟩ : Fin (m * n)) = finProdFinEquiv (j, p) :=
      Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
    simp only [Function.comp_apply, this, Equiv.symm_apply_apply]
  rw [h]
  constructor
  · intro h j p i
    have := h (finProdFinEquiv (j, p)) (by rw [List.length_ofFn]; exact Fin.isLt _) i
    simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply] at this
    rw [← this]
    simp [finProdFinEquiv, Nat.mul_comm n, Nat.add_comm p.val]
  · intro h x hx i
    rw [List.length_ofFn] at hx
    obtain ⟨⟨j, p⟩, hjp⟩ := finProdFinEquiv.surjective ⟨x, hx⟩
    have hx' : x = j * n + p := by
      simpa [finProdFinEquiv, Nat.mul_comm n, Nat.add_comm p.val] using
        (congrArg Fin.val hjp).symm
    rw [List.getElem_ofFn, ← hjp, Equiv.symm_apply_apply, ← h j p i, hx']

/-- The lengths in the row for the end of a link. -/
theorem mem_into {recs : ℕ} {T : STNU.Tables n m} {N : STNU (Fin n) (Fin m) ℤ} {mem : ℕ → ℕ}
    (h : HoldsRecords 3 recs ((T.records N).map recordWords) mem) (k : Fin m) (p : Fin n) :
    mem (recs + 3 * (T.req.length + k * n) + 3 * p + 2) = Signed.encodeDist (T.into k p) := by
  unfold STNU.Tables.records at h
  rw [List.map_append, List.map_append, HoldsRecords.append_iff, HoldsRecords.append_iff,
    holdsRecords_rows_iff] at h
  have := h.1.2 k p 2
  simp only [List.length_map, Fin.val_two] at this
  rw [show recs + 3 * (T.req.length + k * n) + 3 * p + 2 =
    recs + 3 * T.req.length + 3 * (k * n + p) + 2 by omega, this]
  rfl

private theorem rows_update {b : ℕ} {v : Fin m → Fin n} {W : Fin m → Fin n → WithTop ℤ} {k : Fin m}
    {row : Fin n → WithTop ℤ} {mem mem' : ℕ → ℕ}
    (h : ∀ (j : Fin m) (p : Fin n) (i : Fin 3),
      mem (b + 3 * (j * n + p) + i) = recordWords (p, v j, W j p) i)
    (hrow : ∀ p : Fin n, mem' (b + 3 * (k * n + p) + 2) = Signed.encodeDist (row p))
    (hne : ∀ (j : Fin m) (p : Fin n) (i : Fin 3), (∀ q < n, i.val = 2 → j * n + p ≠ k * n + q) →
      mem' (b + 3 * (j * n + p) + i) = mem (b + 3 * (j * n + p) + i))
    (j : Fin m) (p : Fin n) (i : Fin 3) :
    mem' (b + 3 * (j * n + p) + i) = recordWords (p, v j, Function.update W k row j p) i := by
  have hp := p.isLt
  by_cases hjk : j = k
  · subst hjk
    by_cases hi : i.val = 2
    · obtain rfl : i = 2 := Fin.ext hi
      simpa [recordWords] using hrow p
    · rw [hne j p i fun _ _ h => absurd h hi, h]
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, hi => exact absurd rfl hi
  · rw [hne j p i fun q hq _ => ?_, h, Function.update_of_ne hjk]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h <;>
    · have := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at this
      omega

/-- What the loop that stores the distances of the first search reads and writes. -/
structure RowArgs where
  /-- The address of the distance table. -/
  dist : ℕ
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the row for the end of the link. -/
  into : ℕ
  /-- The address of the row for its activation. -/
  start : ℕ
  /-- The code of the potential of the end. -/
  c : ℕ
  /-- The code of the longest duration. -/
  upper : ℕ
  /-- The code of minus the shortest duration. -/
  negLower : ℕ

/-- The seven words of `RowArgs`. -/
word_enc_structure rowArgsWords : RowArgs where
  dist : wordWords,
  pot : wordWords,
  into : wordWords,
  start : wordWords,
  c : wordWords,
  upper : wordWords,
  negLower : wordWords

instance : WordEncoding RowArgs := ⟨7, rowArgsWords⟩

private def signedMaxProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  if SignedLtWord d.1 d.2 then pure d.2 else pure d.1

private theorem realizes_signedMaxProg :
    Realizes .exact signedMaxProg WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 2)
      (fun _ _ => 0) := by
  unfold signedMaxProg
  realize
  all_goals first | omega | exact h.of_le (by omega)

private theorem clientState_signedMaxProg (s : Memory.State) (d : ℕ × ℕ) :
    (Memory.spec 0).clientState s (signedMaxProg d) = s := by
  unfold signedMaxProg
  split_ifs <;> rfl

private theorem signedMaxProg_spec (w : ℕ) (s : Memory.State) (a b : ℤ) :
    Memory.FramedTriple w s (signedMaxProg (Signed.encode a, Signed.encode b)) 0 ∅ fun r t =>
      r = Signed.encode (max a b) ∧ t = s := by
  unfold signedMaxProg
  simp only [signedLtWord_iff]
  split_ifs with h
  · framed_triple
    exact ⟨by rw [max_eq_right h.le], rfl⟩
  · framed_triple
    exact ⟨by rw [max_eq_left (not_lt.mp h)], rfl⟩

/-- Replace the length in a cell by a shorter one. -/
@[irreducible] private def shortenProg (d : ℕ × ℕ) : Memory.Prog Unit := do
  let old ← Memory.read d.1
  if old = 1 then Memory.write d.1 d.2 else
  if SignedLtWord d.2 old then Memory.write d.1 d.2 else pure ()

private theorem realizes_shortenProg :
    Realizes .exact shortenProg WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w 2 ∧ d.1 < s.frontier) (fun _ _ => 0) := by
  unfold shortenProg
  realize
  all_goals first | omega | exact h.1 | exact h.1.of_le (by omega)

private theorem shortenProg_spec {w a : ℕ} {t : Memory.State} {r : ℤ} {old : WithTop ℤ}
    (hold : t.mem a = Signed.encodeDist old) (ha : a < t.frontier)
    (hr : Fits w (Signed.encode r)) :
    Memory.FramedTriple w t (shortenProg (a, Signed.encode r)) 2 {a} fun _ t' =>
      t'.frontier = t.frontier ∧ t'.mem a = Signed.encodeDist (min old r) := by
  unfold shortenProg
  framed_triple
  · rename_i h₁
    rw [hold, Signed.encodeDist_eq_one_iff] at h₁
    subst h₁
    rw [min_top_left]
    exact ⟨rfl, Function.update_self ..⟩
  · rename_i h₁ h₂
    rw [hold] at h₁ h₂
    lift old to ℤ using fun h => h₁ (by simp [h])
    have hlt := (signedLtWord_iff _ _).mp h₂
    rw [min_eq_right (by exact_mod_cast hlt.le)]
    exact ⟨rfl, Function.update_self ..⟩
  · rename_i h₁ h₂
    rw [hold] at h₁ h₂
    lift old to ℤ using fun h => h₁ (by simp [h])
    have hle := not_lt.mp ((signedLtWord_iff _ _).not.mp h₂)
    rw [min_eq_left (by exact_mod_cast hle), hold]
    exact ⟨rfl, rfl⟩

private def storeRowBody (x : RowArgs × ℕ) : Memory.Prog Unit := do
  let (⟨dist, pot, into, start, c, u, l⟩, p) := x
  let d ← Memory.read (dist + p)
  if d = 0 then Memory.write (into + 3 * p + 2) 1 else
  let h ← Memory.read (pot + p)
  let a ← signedAddProg ((d - 1) + (d - 1), c)
  let v ← signedSubProg (a, h)
  Memory.write (into + 3 * p + 2) v
  let r ← signedSubProg (v, u)
  let r ← signedMaxProg (r, l)
  shortenProg (start + 3 * p + 2, r)

private theorem storeRowBody_spec {w dist potB into start p : ℕ} {t : Memory.State} {h C U L : ℤ}
    {old : WithTop ℤ} (hh : t.mem (potB + p) = Signed.encode h)
    (hold : t.mem (start + 3 * p + 2) = Signed.encodeDist old)
    (hdist : dist + p < t.frontier) (hpot : potB + p < t.frontier)
    (hinto : into + 3 * p + 2 < start) (hstart : start + 3 * p + 2 < t.frontier)
    (hsmall : Fits w (2 * t.mem (dist + p) + Signed.encode C + Signed.encode h + Signed.encode U +
      Signed.encode L + 8)) :
    let d : WithTop ℤ := (Dictionary.Memory.decode (t.mem (dist + p))).elim ⊤
      fun d => ((d + C - h : ℤ) : WithTop ℤ)
    Memory.FramedTriple w t (storeRowBody (⟨dist, potB, into, start, Signed.encode C,
      Signed.encode U, Signed.encode L⟩, p)) 5 {into + 3 * p + 2, start + 3 * p + 2} fun _ t' =>
        t'.frontier = t.frontier ∧
        t'.mem (into + 3 * p + 2) = Signed.encodeDist d ∧
        t'.mem (start + 3 * p + 2) =
          Signed.encodeDist (min old (d.map fun v => max (v - U) L)) := by
  intro d
  have hne : start + 3 * p + 2 ≠ into + 3 * p + 2 := by omega
  dsimp only [storeRowBody]
  cases hx : t.mem (dist + p) with
  | zero =>
    have hd : d = ⊤ := by simp [d, hx]
    rw [hd]
    framed_triple [hx]
    refine ⟨rfl, by simp, ?_⟩
    simpa [Function.update_of_ne hne] using hold
  | succ x =>
  have hd : d = ((x + C - h : ℤ) : WithTop ℤ) := by simp [d, hx]
  have hx2 : x + 1 - 1 + (x + 1 - 1) = Signed.encode x := by
    rw [Signed.encode_natCast_eq_add_self, Nat.add_sub_cancel]
  rw [hx] at hsmall
  have henc (z : ℤ) : 2 * z.natAbs ≤ Signed.encode z ∧ Signed.encode z ≤ 2 * z.natAbs + 1 := by
    unfold Signed.encode
    split_ifs <;> omega
  have hC := henc C
  have hH := henc h
  have hU := henc U
  have hL := henc L
  have hadd := Memory.FramedTriple.of_readOnly (validHistory_signedAddProg w t _)
    (clientState_signedAddProg t _) (clientResult_signedAddProg t x C)
    (memoryCost_signedAddProg _ t).le
  have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w t _)
    (clientState_signedSubProg t _) (clientResult_signedSubProg t (x + C) h)
    (memoryCost_signedSubProg _ t).le
  let v : ℤ := x + C - h
  let t₁ : Memory.State :=
    ⟨Function.update t.mem (into + 3 * p + 2) (Signed.encode v), t.frontier⟩
  have hsub₂ := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w t₁ _)
    (clientState_signedSubProg t₁ _) (clientResult_signedSubProg t₁ v U)
    (memoryCost_signedSubProg _ t₁).le
  have hvf : Fits w (Signed.encode v) := hsmall.of_le (by have := henc v; omega)
  have hrf : Fits w (Signed.encode (max (v - U) L)) :=
    hsmall.of_le (by have := henc (max (v - U) L); have := henc v; omega)
  have hold₁ : t₁.mem (start + 3 * p + 2) = Signed.encodeDist old := by
    simp only [t₁, Function.update_of_ne hne, hold]
  have hshorten := shortenProg_spec (w := w) hold₁ hstart hrf
  have hmax := signedMaxProg_spec w t₁ (v - U) L
  rw [hd]
  framed_triple [hx, hx2, hh]
  · exact hshorten.weaken (by simp) fun _ t' ⟨hfr, h⟩ hm =>
      ⟨hfr, (hm.2 _ (by dsimp only [t₁]; omega) (by simpa using hne.symm)).trans
        (Function.update_self ..), h⟩
  · omega

private def storeRowSafe (w : ℕ) (x : RowArgs × ℕ) (s : Memory.State) : Prop :=
  let (⟨dist, pot, into, start, c, u, l⟩, p) := x
  dist + p < s.frontier ∧ pot + p < s.frontier ∧ into + 3 * p + 2 < start ∧
    start + 3 * p + 2 < s.frontier ∧
    Fits w (2 * s.mem (dist + p) + c + s.mem (pot + p) + u + l + 8)

/-- Store the distances of the first search in the row for the end of a link, and shorten the row
for its activation with them. The second number is the length of the rows. -/
def storeRowsProg : RowArgs × ℕ → Memory.Prog Unit
  | (x, n) => forRangeProg storeRowBody x n

/-- What the machine code of `storeRowsProg` needs. -/
def storeRowsSafe (w : ℕ) : RowArgs × ℕ → Memory.State → Prop
  | (x, n), s => forRangeSafe storeRowBody storeRowSafe w x n s

/-- The lengths in the records of a row. -/
private def rowCells (n into start : ℕ) : Set ℕ :=
  {a | ∃ p < n, a = into + 3 * p + 2 ∨ a = start + 3 * p + 2}

private theorem storeRowsProg_rows {w potB into start : ℕ} {D : Block} {pot : Fin n → ℤ}
    {C U L : ℤ} {old : Fin n → WithTop ℤ} {s : Memory.State}
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode (pot p))
    (hold : ∀ p : Fin n, s.mem (start + 3 * p + 2) = Signed.encodeDist (old p))
    (hdist : D.base + n ≤ s.frontier) (hpotf : potB + n ≤ s.frontier)
    (hinto : into + 3 * n ≤ start) (hstart : start + 3 * n ≤ s.frontier)
    (hdist' : D.base + n ≤ into ∨ start + 3 * n ≤ D.base)
    (hpot' : potB + n ≤ into ∨ start + 3 * n ≤ potB)
    (hsmall : ∀ p : Fin n, Fits w (2 * s.mem (D.base + p) + Signed.encode C +
      Signed.encode (pot p) + Signed.encode U + Signed.encode L + 8)) :
    let x : RowArgs × ℕ :=
      (⟨D.base, potB, into, start, Signed.encode C, Signed.encode U, Signed.encode L⟩, n)
    storeRowsSafe w x s ∧
      Memory.FramedTriple w s (storeRowsProg x) (5 * n) (rowCells n into start) fun _ t =>
        t.frontier = s.frontier ∧ ∀ p : Fin n,
          t.mem (into + 3 * p + 2) = Signed.encodeDist (tableDist D pot C s p) ∧
          t.mem (start + 3 * p + 2) = Signed.encodeDist
            (min (old p) ((tableDist D pot C s p).map fun v => max (v - U) L)) := by
  intro x
  refine forRangeProg_framed (fun k t => t.frontier = s.frontier ∧ ∀ p : Fin n,
      (p < k → t.mem (into + 3 * p + 2) = Signed.encodeDist (tableDist D pot C s p) ∧
        t.mem (start + 3 * p + 2) = Signed.encodeDist
          (min (old p) ((tableDist D pot C s p).map fun v => max (v - U) L))) ∧
      (k ≤ p → t.mem (start + 3 * p + 2) = Signed.encodeDist (old p)))
    ⟨rfl, fun p => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => hold p⟩⟩
    (fun k hk t ⟨hfr, ht⟩ hmod => ?_) fun t h _ => ⟨h.1, fun p => (h.2 p).1 p.isLt⟩
  have hd : t.mem (D.base + k) = s.mem (D.base + k) :=
    hmod.2 _ (by omega) fun ⟨p, hp, h⟩ => by omega
  have hh : t.mem (potB + k) = Signed.encode (pot ⟨k, hk⟩) :=
    (hmod.2 _ (by omega) fun ⟨p, hp, h⟩ => by omega).trans (hpot ⟨k, hk⟩)
  have hf := hsmall ⟨k, hk⟩
  refine ⟨⟨by omega, by omega, by omega, by omega, by rw [hd, hh]; exact hf⟩,
    (storeRowBody_spec (C := C) (U := U) (L := L) hh ((ht ⟨k, hk⟩).2 le_rfl) (by omega) (by omega)
      (by omega) (by omega) (by rw [hd]; exact hf)).weaken ?_
      fun _ t' ⟨hfr', h₁, h₂⟩ hm => ⟨hfr'.trans hfr, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩⟩
  · rintro a (rfl | rfl)
    exacts [⟨k, hk, .inl rfl⟩, ⟨k, hk, .inr rfl⟩]
  · have hne {a : ℕ} (h₁ : a ≠ into + 3 * k + 2) (h₂ : a ≠ start + 3 * k + 2) :
        a ∉ ({into + 3 * k + 2, start + 3 * k + 2} : Set ℕ) := by simp [h₁, h₂]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | hp
    · obtain ⟨h₃, h₄⟩ := (ht p).1 hp
      exact ⟨(hm.2 _ (by omega) (hne (by omega) (by omega))).trans h₃,
        (hm.2 _ (by omega) (hne (by omega) (by omega))).trans h₄⟩
    · obtain rfl : p = ⟨k, hk⟩ := Fin.ext hp
      rw [hd] at h₁ h₂
      exact ⟨h₁, h₂⟩
  · refine (hm.2 _ (by omega) ?_).trans ((ht p).2 (by omega))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- **The rows after the first search.** The records become those of `STNU.Tables.shorten` for the
distances in the table. -/
theorem storeRowsProg_spec {w recs potB : ℕ} {D : Block} {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {pot : Fin n → ℤ} {k : Fin m} {C : ℤ} {s : Memory.State}
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode (pot p))
    (hdist : D.base + n ≤ s.frontier) (hpotf : potB + n ≤ s.frontier)
    (hrecsf : recs + 3 * (T.records N).length ≤ s.frontier)
    (hdist' : D.base + n ≤ recs ∨ recs + 3 * (T.records N).length ≤ D.base)
    (hpot' : potB + n ≤ recs ∨ recs + 3 * (T.records N).length ≤ potB)
    (hsmall : ∀ p : Fin n, Fits w (2 * s.mem (D.base + p) + Signed.encode C +
      Signed.encode (pot p) + Signed.encode (N.upper k) + Signed.encode (-N.lower k) + 8)) :
    let x : RowArgs × ℕ := (⟨D.base, potB, recs + 3 * (T.req.length + k * n),
      recs + 3 * (T.req.length + m * n + k * n), Signed.encode C, Signed.encode (N.upper k),
      Signed.encode (-N.lower k)⟩, n)
    storeRowsSafe w x s ∧
      Memory.FramedTriple w s (storeRowsProg x) (5 * n)
        (Set.Ico recs (recs + 3 * (T.records N).length)) fun _ t =>
          t.frontier = s.frontier ∧ HoldsRecords 3 recs
            (((T.shorten N k (tableDist D pot C s)).records N).map recordWords) t.mem := by
  intro x
  have hlen : (T.records N).length = T.req.length + m * n + m * n := by
    simp [STNU.Tables.records, Nat.add_assoc]
  have hk : k * n + n ≤ m * n := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right n k.isLt
  have hsplit (T' : STNU.Tables n m) (hT' : T'.req = T.req) (mem : ℕ → ℕ) :
      HoldsRecords 3 recs ((T'.records N).map recordWords) mem ↔
        HoldsRecords 3 recs ((T.req.map fun (p, q, w) => (p, q, (w : WithTop ℤ))).map recordWords)
          mem ∧
        (∀ (j : Fin m) (p : Fin n) (i : Fin 3),
          mem (recs + 3 * T.req.length + 3 * (j * n + p) + i) =
            recordWords (p, N.tgt j, T'.into j p) i) ∧
        ∀ (j : Fin m) (p : Fin n) (i : Fin 3),
          mem (recs + 3 * (T.req.length + m * n) + 3 * (j * n + p) + i) =
            recordWords (p, N.act j, T'.start j p) i := by
    unfold STNU.Tables.records
    rw [List.map_append, List.map_append, HoldsRecords.append_iff, HoldsRecords.append_iff,
      holdsRecords_rows_iff, holdsRecords_rows_iff, hT']
    simp [and_assoc]
  obtain ⟨hreq, hinto, hstart⟩ := (hsplit T rfl _).mp hrecs
  obtain ⟨hsafe, h⟩ := storeRowsProg_rows (into := recs + 3 * (T.req.length + k * n))
    (start := recs + 3 * (T.req.length + m * n + k * n)) (old := T.start k) (C := C) hpot
    (fun p => by
      have := hstart k p 2
      rw [show recs + 3 * (T.req.length + m * n + k * n) + 3 * p + 2 =
        recs + 3 * (T.req.length + m * n) + 3 * (k * n + p) + (2 : Fin 3).val by
          simp only [Fin.val_two]; omega]
      exact this) hdist hpotf (by omega) (by omega) (by omega) (by omega) hsmall
  refine ⟨hsafe, h.weaken (fun a ⟨p, hp, ha⟩ => by rw [Set.mem_Ico]; omega)
    fun _ t ⟨hfr, ht⟩ hm => ⟨hfr, (hsplit (T.shorten N k _) rfl _).mpr ⟨hreq.congr fun a _ ha => ?_,
      rows_update (k := k) hinto (fun p => ?_) fun j p i h => ?_,
      rows_update (k := k) hstart (fun p => ?_) fun j p i h => ?_⟩⟩⟩
  · rw [List.length_map, List.length_map] at ha
    exact hm.2 a (by omega) fun ⟨p, hp, h⟩ => by omega
  · rw [← (ht p).1]
    congr 1
    omega
  · have := mul_add_lt j p
    exact hm.2 _ (by omega) fun ⟨q, hq, ha⟩ => by have := h q hq; omega
  · rw [← (ht p).2]
    congr 1
    omega
  · have := mul_add_lt j p
    exact hm.2 _ (by omega) fun ⟨q, hq, ha⟩ => by have := h q hq; omega

private theorem realizes_storeRowBody :
    Realizes .exact storeRowBody WordEncoding.encode WordEncoding.encode storeRowSafe
      (fun _ _ => 0) := by
  unfold storeRowBody
  realize [signedAddProg_realizes, signedSubProg_realizes, realizes_signedMaxProg,
    realizes_shortenProg]
  all_goals
    rcases d with ⟨⟨dist, pot, into, start, c, u, l⟩, p⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    have hfr := hmem.frontier_fits
    have ha := clientResult_signedAddProg_le s (s.mem (dist + p) - 1 + (s.mem (dist + p) - 1)) c
    have hv := clientResult_signedSubProg_le s ((Memory.spec 0).clientResult s (signedAddProg
      (s.mem (dist + p) - 1 + (s.mem (dist + p) - 1), c))) (s.mem (pot + p))
    simp only [clientState_signedAddProg, clientState_signedSubProg, clientState_signedMaxProg,
      client_simps] at *
    first | omega | exact hfr.of_le (by omega) | exact h₅.of_le (by omega)

/-- Uniform `Realizes .exact` certificate for `storeRowsProg`. -/
theorem realizes_storeRowsProg :
    Realizes .exact storeRowsProg WordEncoding.encode WordEncoding.encode storeRowsSafe
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_storeRowBody fun x t => by
    unfold storeRowBody
    simp only [client_simps]
    omega

end Cslib.Algorithms.WordRAM.TemporalNetworks
