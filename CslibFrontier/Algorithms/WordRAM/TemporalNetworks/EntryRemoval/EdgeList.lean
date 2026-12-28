/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.SearchDistances
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Layout
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# The edge list of the entry-removal program

One scan of a matrix of nonnegative distances writes the edges of `searchEdges`: a loop at each
vertex, then a record for each finite entry (`edgesProg_spec`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.WordRAM.Signed (encode encodeDist encodeDist_coe)
variable {n : ℕ}

/-- Where the matrix and the edges are. -/
structure EdgeLay where
  /-- The number of vertices. -/
  n : ℕ
  /-- The first cell of the matrix. -/
  mat : ℕ
  /-- The first cell of the edges. -/
  out : ℕ

/-- The words of `EdgeLay`. -/
word_enc_structure edgeLayWords : EdgeLay where
  n : wordWords,
  mat : wordWords,
  out : wordWords

instance : WordEncoding EdgeLay := ⟨3, edgeLayWords⟩

/-- Writes the loop at `u` with length `B`. -/
def loopEdge (q : (EdgeLay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, B), u) := q
  Memory.write (l.out + 3 * u) u
  Memory.write (l.out + 3 * u + 1) u
  Memory.write (l.out + 3 * u + 2) B

/-- Appends the edge from `i` to `j` to the `c` edges so far, if the entry is finite. -/
def cellEdge (q : ((EdgeLay × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((l, i), j), c) := q
  let a ← Memory.read (l.mat + i * l.n + j)
  if a = 1 then pure c else do
    Memory.write (l.out + 3 * c) i
    Memory.write (l.out + 3 * c + 1) j
    Memory.write (l.out + 3 * c + 2) (a / 2)
    pure (c + 1)

/-- Appends the edges from `i`. -/
def rowEdges (q : (EdgeLay × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((l, i), c) := q
  let _ ← Memory.read 0
  forRangeFoldProg cellEdge (l, i) l.n c

/-- Writes all edges. The answer is their number. -/
def edgesProg (q : EdgeLay × ℕ) : Memory.Prog ℕ := do
  let (l, B) := q
  forRangeProg loopEdge (l, B) l.n
  forRangeFoldProg rowEdges l l.n l.n

/-! ### The list, step by step -/

/-- The arcs of a row to the first `k` columns. -/
private def rowArcsTo (f : Fin n → WithTop ℤ) (k : ℕ) : List (Fin n × ℕ) :=
  (((List.finRange n).take k).filter fun j => f j ≠ ⊤).map fun j => (j, (f j).untopD 0 |>.toNat)

private theorem rowArcsTo_self (f : Fin n → WithTop ℤ) : rowArcsTo f n = rowArcs f := by
  unfold rowArcsTo rowArcs; rw [List.take_of_length_le (by simp)]

private theorem rowArcsTo_succ (f : Fin n → WithTop ℤ) (j : Fin n) :
    rowArcsTo f (j + 1) = rowArcsTo f j ++
      if f j = ⊤ then [] else [(j, (f j).untopD 0 |>.toNat)] := by
  unfold rowArcsTo
  rw [List.take_succ_finRange j.isLt, List.filter_append, List.map_append]
  by_cases h : f j = ⊤ <;> simp [h]

/-- The edges before row `i`. -/
private def edgesTo (E : Fin n → Fin n → WithTop ℤ) (B i : ℕ) : List (Fin n × Fin n × ℕ) :=
  (List.finRange n).map (fun u => (u, u, B)) ++
    ((List.finRange n).take i).flatMap fun i => (rowArcs (E i)).map fun a => (i, a)

private theorem edgesTo_self (E : Fin n → Fin n → WithTop ℤ) (B : ℕ) :
    edgesTo E B n = searchEdges E B := by
  unfold edgesTo searchEdges; rw [List.take_of_length_le (by simp)]

private theorem edgesTo_succ (E : Fin n → Fin n → WithTop ℤ) (B : ℕ) (i : Fin n) :
    edgesTo E B (i + 1) = edgesTo E B i ++ (rowArcs (E i)).map fun a => (i, a) := by
  unfold edgesTo
  rw [List.take_succ_finRange i.isLt, List.flatMap_append]
  simp

private theorem length_rowArcs (f : Fin n → WithTop ℤ) : (rowArcs f).length = count f := by
  unfold rowArcs count countOn
  rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext; simp

theorem length_searchEdges (E : Fin n → Fin n → WithTop ℤ) (B : ℕ) :
    (searchEdges E B).length = n + ∑ i, count (E i) := by
  unfold searchEdges
  simp [List.length_flatMap, length_rowArcs, Fin.sum_univ_def]

private theorem length_rowArcsTo_le (f : Fin n → WithTop ℤ) (k : ℕ) : (rowArcsTo f k).length ≤
    k := by
  unfold rowArcsTo
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

private theorem length_edgesTo_le (E : Fin n → Fin n → WithTop ℤ) (B : ℕ) {i : ℕ} (hi : i ≤ n) :
    (edgesTo E B i).length ≤ n + i * n := by
  induction i with
  | zero => simp [edgesTo]
  | succ i ih =>
    have := ih (by omega)
    have h := length_rowArcsTo_le (E ⟨i, hi⟩) n
    rw [rowArcsTo_self] at h
    rw [show i + 1 = (⟨i, hi⟩ : Fin n).val + 1 from rfl, edgesTo_succ, List.length_append,
      List.length_map]
    dsimp only
    rw [Nat.succ_mul]
    omega

/-! ### Correctness -/

/-- The memory `t` has the edges `es` at `out` and is else as `s` outside the space for them. -/
structure Wrote (s : Memory.State) (out cap : ℕ) (es : List (Fin n × Fin n × ℕ))
    (t : Memory.State) : Prop where
  fr : t.frontier = s.frontier
  same : ∀ a, a < out ∨ out + 3 * cap ≤ a → t.mem a = s.mem a
  holds : HoldsRecords 3 out (es.map edgeRecord) t.mem

private theorem Wrote.snoc {s t : Memory.State} {out cap c : ℕ} {es : List (Fin n × Fin n × ℕ)}
    (h : Wrote s out cap es t) (i j : Fin n) (hcap : es.length + 1 ≤ cap) :
    Wrote s out cap (es ++ [(i, j, c)]) ⟨Function.update (Function.update (Function.update t.mem
      (out + 3 * es.length) i) (out + 3 * es.length + 1) j) (out + 3 * es.length + 2) c,
      t.frontier⟩ := by
  refine ⟨h.fr, fun a ha => ?_, ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), h.same a ha]
  · rw [List.map_append, HoldsRecords.append_iff, List.length_map]
    refine ⟨h.holds.congr fun a h₁ h₂ => ?_, .singleton fun k => ?_⟩
    · rw [List.length_map] at h₂
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · fin_cases k <;> simp [edgeRecord]

section Spec
variable {w mat out B : ℕ} {E : Fin n → Fin n → WithTop ℤ} {s : Memory.State}

/-- Three writes append an edge. -/
private theorem snoc_triple {t : Memory.State} {es : List (Fin n × Fin n × ℕ)} {α : Type}
    {k : Memory.Prog α} {Q : α → Memory.State → Prop} {c d : ℕ}
    (h : Wrote s out (n + n * n) es t) (i j : Fin n) (hcap : es.length + 1 ≤ n + n * n)
    (hout : out + 3 * (n + n * n) ≤ s.frontier) (hw : Fits w s.frontier) (hc : Fits w c)
    (hk : ∀ t', Wrote s out (n + n * n) (es ++ [(i, j, c)]) t' → HT w t' k d Q) :
    HT w t (do
      Memory.write (out + 3 * es.length) i
      Memory.write (out + 3 * es.length + 1) j
      Memory.write (out + 3 * es.length + 2) c
      k) (3 + d) Q := by
  have := h.fr
  have := i.isLt
  have := j.isLt
  refine wr (by omega) (hw.of_le (by omega)) (wr ?_ (hw.of_le (by omega)) (wr ?_ hc
    ((hk _ (h.snoc i j hcap)).mono (by omega) fun _ _ => id)))
  all_goals dsimp only; omega

variable (hE : ∀ i j : Fin n, s.mem (mat + i * n + j) = encodeDist (E i j)) (h₀ : ∀ i j, 0 ≤ E i j)
  (hmat : mat + n * n ≤ out) (hout : out + 3 * (n + n * n) ≤ s.frontier) (hw : Fits w s.frontier)
  (hB : Fits w B) (hf : ∀ i j, Fits w (encodeDist (E i j)))
include hout hw

include hB in
private theorem loopEdge_loop :
    HT w s (forRangeProg loopEdge (⟨n, mat, out⟩, B) n) (3 * n) fun _ t =>
      Wrote s out (n + n * n) (edgesTo E B 0) t := by
  have hl (k : ℕ) (hk : k ≤ n) :
      (((List.finRange n).take k).map fun u => (u, u, B)).length = k := by simp [hk]
  refine loop (fun k t => Wrote s out (n + n * n)
    (((List.finRange n).take k).map fun u => (u, u, B)) t)
    ⟨rfl, fun _ _ => rfl, .nil _ _ _⟩ (fun u t ht => ?_) fun t ht => ?_
  · have h := snoc_triple (k := pure ()) (d := 0) (Q := fun _ t' => Wrote s out (n + n * n)
      (((List.finRange n).take (u + 1)).map fun u => (u, u, B)) t') ht u u
      (by rw [hl u u.isLt.le]; have := u.isLt; omega) hout hw hB fun t' h' => .pure (by
        rwa [List.take_succ_finRange u.isLt, List.map_append])
    rw [hl u u.isLt.le] at h
    simpa [loopEdge] using h
  · rw [List.take_of_length_le (by simp)] at ht
    simpa [edgesTo] using ht

include hE h₀ hmat hf

private theorem rowEdges_triple (i : Fin n) {t : Memory.State}
    (h : Wrote s out (n + n * n) (edgesTo E B i) t) :
    HT w t (rowEdges ((⟨n, mat, out⟩, i), (edgesTo E B i).length)) (4 * n + 1) fun c t' =>
      c = (edgesTo E B (i + 1)).length ∧ Wrote s out (n + n * n) (edgesTo E B (i + 1)) t' := by
  have hi := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at hi
  have hlen := length_edgesTo_le E B i.isLt.le
  let L (k : ℕ) := edgesTo E B i ++ (rowArcsTo (E i) k).map fun a => (i, a)
  have hL (k : ℕ) : (L k).length = (edgesTo E B i).length + (rowArcsTo (E i) k).length := by
    simp [L]
  unfold rowEdges
  refine rd (v := t.mem 0) (by have := h.fr; have := i.isLt; omega) rfl ?_
  refine foldLoop (fun k c t => c = (L k).length ∧ Wrote s out (n + n * n) (L k) t)
    (by simpa [L, rowArcsTo] using h) (fun j c t ⟨hc, ht⟩ => ?_) fun c t ⟨hc, ht⟩ => ?_
  · subst hc
    have hj := length_rowArcsTo_le (E i) j
    have hjn : j.val < n := j.isLt
    have hcell : mat + i * n + j < out := by omega
    unfold cellEdge
    refine rd (by have := ht.fr; dsimp only; omega) ((ht.same _ (.inl hcell)).trans (hE i j)) ?_
    have hs : L (j + 1) = L j ++ if E i j = ⊤ then [] else [(i, j, (E i j).untopD 0 |>.toNat)] := by
      simp only [L, rowArcsTo_succ, List.map_append, List.append_assoc]
      split_ifs <;> rfl
    by_cases hx : E i j = ⊤
    · rw [hx, ite_eq_left (by rfl)]
      refine (Memory.FramedTriple.pure (c := 0) ?_).mono (by omega) fun _ _ => id
      rw [hs, ite_eq_left hx, List.append_nil]; exact ⟨rfl, ht⟩
    · rw [ite_eq_right ((Cslib.WordRAM.Signed.encodeDist_eq_one_iff _).not.mpr hx)]
      have hv := Cslib.WordRAM.Signed.encodeDist_div_two (h₀ i j) hx
      rw [hv]
      refine (snoc_triple (d := 0) ht i j (by rw [hL]; omega) hout hw
        (hv ▸ (hf i j).of_le (Nat.div_le_self _ _)) fun t' h' => .pure ?_).mono (by omega)
        fun _ _ => id
      rw [hs, ite_eq_right hx]; exact ⟨by simp, h'⟩
  · have e : L n = edgesTo E B (i + 1) := by rw [edgesTo_succ, ← rowArcsTo_self]
    rw [← e]; exact ⟨hc, ht⟩

include hB in
/-- **The scan writes the edges of `searchEdges`** and changes nothing else. -/
theorem edgesProg_spec :
    HT w s (edgesProg (⟨n, mat, out⟩, B)) (3 * n + (4 * n + 1) * n) fun c t =>
      c = (searchEdges E B).length ∧ Wrote s out (n + n * n) (searchEdges E B) t := by
  unfold edgesProg
  refine cl (loopEdge_loop (mat := mat) (E := E) hout hw hB) fun _ t h => ?_
  rw [Nat.add_sub_cancel_left]
  refine foldLoop (fun k c t => c = (edgesTo E B k).length ∧ Wrote s out (n + n * n)
    (edgesTo E B k) t) ⟨by simp [edgesTo], h⟩ (fun i c t ⟨hc, ht⟩ => ?_) fun c t h => ?_
  · subst hc; exact rowEdges_triple hE h₀ hmat hout hw hf i ht
  · rwa [edgesTo_self] at h
end Spec

/-! ### The certificate -/

private theorem realizes_loopEdge : Realizes .exact loopEdge
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold loopEdge
  realize with hv
  all_goals cert_close

private theorem realizes_cellEdge : Realizes .exact cellEdge
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold cellEdge
  realize with hv
  all_goals cert_close

private theorem realizes_loopEdge_loop : Realizes .exact
    (fun ((env, n) : (EdgeLay × ℕ) × ℕ) => forRangeProg loopEdge env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_loopEdge
    (fun x _ => by unfold loopEdge; exact one_le_memoryCost_bind_left le_rfl)
    fun _ _ _ _ _ h _ _ _ => h

private theorem realizes_cellEdge_loop :
    Realizes .exact (fun (((env, n), init) : ((EdgeLay × ℕ) × ℕ) × ℕ) =>
      forRangeFoldProg cellEdge env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_cellEdge fun x _ => by
    unfold cellEdge; exact one_le_memoryCost_bind_left le_rfl).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_rowEdges : Realizes .exact rowEdges
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold rowEdges
  realize [realizes_cellEdge_loop]
  exact h

private theorem realizes_rowEdges_loop :
    Realizes .exact (fun (((env, n), init) : (EdgeLay × ℕ) × ℕ) =>
      forRangeFoldProg rowEdges env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_rowEdges fun x _ => by
    unfold rowEdges; exact one_le_memoryCost_bind_left le_rfl).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

/-- The scan compiles to a fixed word-RAM program. -/
theorem realizes_edgesProg : Realizes .exact edgesProg
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold edgesProg
  realize [realizes_loopEdge_loop, realizes_rowEdges_loop]
  exact h
end Cslib.Algorithms.WordRAM.EntryRemoval
