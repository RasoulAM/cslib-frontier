/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.EdgeList
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# One search from each time-point

The searches use the edges of `edgesProg` and overwrite the matrix row by row with the distances
along nonnegative entries.
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.TemporalNetworks Cslib.DataStructure.PriorityQueue
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci
open Cslib.WordRAM.Signed (encode encodeDist encodeDist_coe)
variable {n m : ℕ}

/-- Where the matrix, the heap, the distance table and the edges are. -/
structure SearchLay where
  /-- The number of vertices. -/
  n : ℕ
  /-- The first cell of the matrix. -/
  mat : ℕ
  /-- The first cell of the heap. -/
  heap : ℕ
  /-- The first cell of the distance table. -/
  tab : ℕ
  /-- The first cell of the edges. -/
  out : ℕ
  /-- The number of edges. -/
  count : ℕ

/-- The words of `SearchLay`. -/
word_enc_structure searchLayWords : SearchLay where
  n : wordWords,
  mat : wordWords,
  heap : wordWords,
  tab : wordWords,
  out : wordWords,
  count : wordWords

instance : WordEncoding SearchLay := ⟨6, searchLayWords⟩

/-- The arguments of the search from `x`. -/
def SearchLay.args (l : SearchLay) (x : ℕ) : HeapLayout × EdgeListSearchArgs :=
  (⟨l.n, l.heap⟩, ⟨⟨l.tab, l.n⟩, l.n, l.count, l.out, x⟩)

/-- Copies one distance from the table to the matrix. -/
def copyDist (q : (SearchLay × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((l, x), y) := q
  let d ← Memory.read (l.tab + y)
  Memory.write (l.mat + x * l.n + y) (if d = 0 then 1 else 2 * (d - 1))

/-- The search from `x`. -/
def pairRow (q : SearchLay × ℕ) : Memory.Prog Unit := do
  let (l, x) := q
  let _ ← Memory.read 0
  edgeListSearchProg (l.args x)
  forRangeProg copyDist (l, x) l.n

/-- The parts of memory lie in this order. -/
structure SearchLay.Ordered (l : SearchLay) (n : ℕ) (s : Memory.State) : Prop where
  n_eq : l.n = n
  mat : l.mat + n * n ≤ l.heap
  heap : l.heap + (9 * n + 5) ≤ l.tab
  tab : l.tab + n ≤ l.out
  out : l.out + 3 * l.count ≤ s.frontier

/-- The code of a cell of the table. -/
private theorem code_eq (d : ℕ) : (if d = 0 then 1 else 2 * (d - 1)) =
    encodeDist ((Dictionary.Memory.decode d).elim ⊤ fun d => ((d : ℤ) : WithTop ℤ)) := by
  cases d with
  | zero => rfl
  | succ d =>
    change 2 * d = encode (d : ℤ)
    unfold encode
    split_ifs <;> omega

/-- What holds between two searches, for the edges `es`. The first `k` rows of the matrix are those
of `D`, the others are those of `E`. -/
structure Between (w B : ℕ) (l : SearchLay) (es : List (Fin n × Fin n × ℕ))
    (E D : Fin n → Fin n → WithTop ℤ) (hV : ValidHeap w n (2 * B) ⟨l.n, l.heap⟩)
    (s : Memory.State) (k : ℕ) (t : Memory.State) : Prop where
  wf : Memory.WellFormed w t
  heap : EmptyHeap hV t
  holds : HoldsRecords 3 l.out (es.map edgeRecord) t.mem
  fr : t.frontier = s.frontier + k * (2 * n + 5 * es.length + 1)
  mat (i j : Fin n) : t.mem (l.mat + i * n + j) = encodeDist (if i.val < k then D i j else E i j)
  same : ∀ a, a < l.mat ∨ l.mat + n * n ≤ a → a < l.heap → t.mem a = s.mem a

/-- **One search.** It takes the state from row `x` to row `x + 1`. -/
private theorem search_spec {w B : ℕ} {l : SearchLay} {N : ExtendedSTNU (Fin n) (Fin m) ℤ}
    {E : Fin n → Fin n → WithTop ℤ} {hV : ValidHeap w n (2 * B) ⟨l.n, l.heap⟩}
    {s t : Memory.State} (x : Fin n)
    (hl : l.Ordered n s) (hc : l.count = (searchEdges N.nonnegPart B).length)
    (hE : ∀ i j (c : ℤ), N.nonnegPart i j = c → c ≤ B)
    (hB : ∀ x y (d : ℤ), N.nonnegDist (List.finRange n) x y = d → d < B)
    (hfit : Fits w (t.frontier + (2 * n + 5 * l.count + 1))) (hB2 : Fits w (4 * B + 2))
    (h : Between w B l (searchEdges N.nonnegPart B) E (N.nonnegDist (List.finRange n)) hV s x t) :
    let p := edgeListSearchProg (l.args x)
    let t' := (Memory.spec w).clientState t p
    edgeListSearchSafe w (l.args x) t ∧
      Memory.FramedTriple w t p (memoryCost p t) Set.univ (fun _ u => u = t') ∧
      EmptyHeap hV t' ∧
      (∀ y : Fin n, (Dictionary.Memory.decode (t'.mem (l.tab + y))).elim ⊤
        (fun d => ((d : ℤ) : WithTop ℤ)) = N.nonnegDist (List.finRange n) x y) ∧
      t'.frontier = t.frontier + (2 * n + 5 * l.count + 1) ∧
      (∀ b < t.frontier, b < l.heap ∨ l.out ≤ b → t'.mem b = t.mem b) ∧
      memoryCost p t + heapPotential n ⟨l.n, l.heap⟩ t' ≤
        161 * (l.count + n * (Nat.log 2 n + 1)) + heapPotential n ⟨l.n, l.heap⟩ t := by
  obtain ⟨n', mat, heap, tab, out, count⟩ := l
  obtain ⟨rfl, h₁, h₂, h₃, h₄⟩ := hl
  dsimp only at *
  have hfr := h.fr
  have hE₀ := ExtendedSTNU.zero_le_nonnegPart (N := N)
  have hT : Dictionary.Memory.Valid ⟨tab, n'⟩ w n' (2 * B + 1) := ⟨rfl, hB2.of_le (by omega)⟩
  have hfoot {a : ℕ} : a ∈ (⟨tab, n'⟩ : Block).footprint ↔ tab ≤ a ∧ a < tab + n' := by
    rw [Block.mem_footprint, Block.Owns]
  have hheap {a : ℕ} : a ∈ FibonacciHeap.footprint n' heap ↔ heap ≤ a ∧ a < heap + 9 * n' + 5 := by
    rw [FibonacciHeap.footprint, Finset.mem_Ico]
  have H := edgeListSearchProg_spec hV hT
    (es := searchEdges N.nonnegPart B) (β := fun _ => B) (base := out) x h.wf h.holds (by omega)
    (hc ▸ hfit) (fun u => by rw [edgeAdjacency_searchEdges]; rfl)
    (fun u v c hc => by
      rw [edgeAdjacency_searchEdges, List.mem_cons] at hc
      rcases hc with hc | hc
      · obtain ⟨-, rfl⟩ := Prod.mk.inj hc
        omega
      · have := hE _ _ _ ((mem_rowArcs (hE₀ u _)).mp hc)
        omega)
    (Nat.lt_succ_self _) (hB2.of_le (by omega)) h.heap (show tab + n' ≤ t.frontier by omega)
    (Finset.disjoint_left.mpr fun a ha hb => by
      rw [hheap] at ha
      rw [hfoot] at hb
      omega)
  rw [← hc] at H
  obtain ⟨dist, hsafe, hv, hh, hd, h₀, hp, hr, hf, hm, hcost⟩ := H
  refine ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, le_rfl, ⟨?_, fun _ _ h => absurd trivial h⟩,
    (clientState_width w _ _).symm⟩, hh, fun y => ?_, hf, fun b hb hb' => hm b hb ?_ ?_, hcost⟩
  · exact ((Nat.le_add_right _ _).trans hf.ge).trans
      (congrArg Memory.State.frontier (clientState_width w _ _)).le
  · exact (congrArg (fun o : Option ℕ => o.elim ⊤ fun d => ((d : ℤ) : WithTop ℤ)) (hd y)).trans
      (elim_eq_nonnegDist (hB x) h₀ hp hr y)
  · rw [hheap]
    omega
  · rw [hfoot]
    omega

/-! ### The certificate -/

private theorem realizes_copyDist : Realizes .exact copyDist
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold copyDist
  realize with hv
  all_goals cert_close

private theorem realizes_copyDist_loop : Realizes .exact
    (fun ((env, n) : (SearchLay × ℕ) × ℕ) => forRangeProg copyDist env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless realizes_copyDist
    (fun x _ => by unfold copyDist; exact one_le_memoryCost_bind_left le_rfl)
    fun _ _ _ _ _ h _ _ _ => h

/-- What the machine code of `pairRow` needs. -/
def pairRowSafe (w : ℕ) (q : SearchLay × ℕ) (s : Memory.State) : Prop :=
  Fits w 4 ∧ edgeListSearchSafe w (q.1.args q.2) s

/-- One round compiles to a fixed word-RAM program. -/
private theorem realizes_pairRow : Realizes .exact pairRow
    WordEncoding.encode WordEncoding.encode pairRowSafe (fun _ _ => 0) := by
  unfold pairRow SearchLay.args
  realize [realizes_edgeListSearchProg, realizes_copyDist_loop]
  all_goals first | exact h.1 | exact h.2

/-- The searches from all time-points compile to a fixed word-RAM program. -/
theorem realizes_pairRow_loop : Realizes .exact
    (fun ((env, n) : SearchLay × ℕ) => forRangeProg pairRow env n)
    WordEncoding.encode WordEncoding.encode
    (fun w (env, n) s => forRangeSafe pairRow pairRowSafe w env n s) (fun _ _ => 0) :=
  realizes_forRangeProg realizes_pairRow fun x _ => by
    unfold pairRow; exact one_le_memoryCost_bind_left le_rfl

/-! ### The rounds -/

/-- Row `a` ends before each later row starts. -/
private theorem row_end_le {a b : ℕ} (h : a < b) : a * n + n ≤ b * n := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right n h

/-- A cell of another row is outside row `x`. -/
private theorem cell_outside_row {i x : Fin n} (h : i ≠ x) (j : Fin n) :
    i * n + j < x * n ∨ x * n + n ≤ i * n + j := by
  have hj := j.isLt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h | h
  · have := row_end_le (n := n) h
    omega
  · have := row_end_le (n := n) h
    omega

/-- **The copy of one row.** It writes the distances `D` of the table to row `x`, and nothing
else. -/
private theorem copyDist_loop {w : ℕ} {l : SearchLay} {D : Fin n → WithTop ℤ} {t : Memory.State}
    (x : Fin n) (hn : l.n = n) (hwf : Memory.WellFormed w t) (hmat : l.mat + n * n ≤ l.tab)
    (htab : l.tab + n ≤ t.frontier)
    (hd : ∀ y : Fin n, (Dictionary.Memory.decode (t.mem (l.tab + y))).elim ⊤
      (fun d => ((d : ℤ) : WithTop ℤ)) = D y)
    (hD : ∀ y, Fits w (encodeDist (D y))) :
    HT w t (forRangeProg copyDist (l, x) l.n) (2 * n) fun _ t' =>
      Memory.WellFormed w t' ∧ t'.frontier = t.frontier ∧
      (∀ y : Fin n, t'.mem (l.mat + x * n + y) = encodeDist (D y)) ∧
      ∀ a, a < l.mat + x * n ∨ l.mat + x * n + n ≤ a → t'.mem a = t.mem a := by
  rw [hn]
  have hxn := row_end_le (n := n) x.isLt
  refine loop (fun k t' => Memory.WellFormed w t' ∧ t'.frontier = t.frontier ∧
    (∀ y : Fin n, y.val < k → t'.mem (l.mat + x * n + y) = encodeDist (D y)) ∧
    ∀ a, a < l.mat + x * n ∨ l.mat + x * n + n ≤ a → t'.mem a = t.mem a)
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun y u ⟨u₁, u₂, u₃, u₄⟩ => ?_)
    fun u ⟨u₁, u₂, u₃, u₄⟩ => ⟨u₁, u₂, fun y => u₃ y y.isLt, u₄⟩
  have hy := y.isLt
  unfold copyDist
  have hr : u.mem (l.tab + y) = t.mem (l.tab + y) := u₄ _ (by omega)
  refine rd (by omega) hr ?_
  rw [code_eq, hd y, hn]
  refine Memory.FramedTriple.write (by omega) (hD y) trivial
    ⟨u₁.write _ (hD y), u₂, fun z hz => ?_, fun a ha => ?_⟩
  · dsimp only
    by_cases hzy : z = y
    · subst hzy
      exact Function.update_self ..
    · have : z.val ≠ y.val := Fin.val_ne_of_ne hzy
      rw [Function.update_of_ne (by omega)]
      exact u₃ z (by omega)
  · dsimp only
    rw [Function.update_of_ne (by omega)]
    exact u₄ a ha

/-- **One round**: the search from `x` and the copy of its distances. -/
private theorem pairRow_triple {w B : ℕ} {l : SearchLay} {N : ExtendedSTNU (Fin n) (Fin m) ℤ}
    {E : Fin n → Fin n → WithTop ℤ} {hV : ValidHeap w n (2 * B) ⟨l.n, l.heap⟩}
    {s t : Memory.State} (x : Fin n)
    (hl : l.Ordered n s) (hc : l.count = (searchEdges N.nonnegPart B).length)
    (hE : ∀ i j (c : ℤ), N.nonnegPart i j = c → c ≤ B)
    (hB : ∀ x y (d : ℤ), N.nonnegDist (List.finRange n) x y = d → d < B)
    (hfit : Fits w (t.frontier + (2 * n + 5 * l.count + 1))) (hB2 : Fits w (4 * B + 2))
    (h : Between w B l (searchEdges N.nonnegPart B) E (N.nonnegDist (List.finRange n)) hV s x t) :
    pairRowSafe w (l, x) t ∧ ∃ c, HT w t (pairRow (l, x)) c fun _ t' =>
      c + heapPotential n ⟨l.n, l.heap⟩ t' ≤ heapPotential n ⟨l.n, l.heap⟩ t +
        (161 * (l.count + n * (Nat.log 2 n + 1)) + 2 * n + 1) ∧
      Between w B l (searchEdges N.nonnegPart B) E (N.nonnegDist (List.finRange n)) hV s
        (x + 1) t' := by
  obtain ⟨hsafe, h₁, hh, hd, hf, hm, hcost⟩ := search_spec x hl hc hE hB hfit hB2 h
  set t₁ := (Memory.spec w).clientState t (edgeListSearchProg (l.args x))
  obtain ⟨hn, o₁, o₂, o₃, o₄⟩ := hl
  have hfr := h.fr
  have hwf₁ : Memory.WellFormed w t₁ := by
    obtain ⟨_, _, -, -, -, -, e, hu⟩ :=
      Memory.FramedTriple.exists_eq (Memory.FramedTriple.wellFormed h.wf h₁)
    exact e ▸ hu
  have hxn := row_end_le (n := n) x.isLt
  have hcopy := copyDist_loop x hn hwf₁ (by omega) (by omega) hd fun y => by
    refine hB2.of_le ((Bd.encode_le (b := B) fun d e => ?_).trans (by omega))
    have h₀ : (0 : WithTop ℤ) ≤ d := e ▸ ExtendedSTNU.nonnegDist_nonneg
    have := WithTop.coe_nonneg.mp h₀
    have := hB x y d e
    omega
  refine ⟨⟨hfit.of_le (by omega), hsafe⟩,
    memoryCost (edgeListSearchProg (l.args x)) t + 2 * n + 1, ?_⟩
  unfold pairRow
  refine rd (by omega) rfl ?_
  rw [Nat.add_sub_cancel]
  refine cl h₁ fun _ _ e => ?_
  subst e
  rw [Nat.add_sub_cancel_left]
  refine hcopy.mono le_rfl fun _ u ⟨u₁, u₂, u₃, u₄⟩ => ?_
  obtain ⟨hh', hp'⟩ := hh.congr (t := u) (fun a ha => u₄ a (by
    simp only [FibonacciHeap.footprint, Finset.mem_Ico] at ha
    omega)) u₂.ge u₁.frontier_fits
  rw [hp']
  refine ⟨by omega, u₁, hh', h.holds.congr fun a ha ha' => ?_, ?_, fun i j => ?_,
    fun a ha ha' => ?_⟩
  · rw [List.length_map, ← hc] at ha'
    rw [u₄ a (by omega), hm a (by omega) (.inr ha)]
  · rw [u₂, hf, hfr, ← hc, Nat.succ_mul x.val]
    omega
  · by_cases hi : i = x
    · subst hi
      rw [ite_eq_left (Nat.lt_succ_self _)]
      exact u₃ j
    · have hne : i.val ≠ x.val := Fin.val_ne_of_ne hi
      have hin := row_end_le (n := n) i.isLt
      have hj := j.isLt
      have hout := cell_outside_row hi j
      rw [u₄ _ (by omega), hm _ (by omega) (.inl (by omega)), h.mat i j]
      congr 1
      simp only [show i.val < x.val + 1 ↔ i.val < x.val by omega]
  · rw [u₄ a (by omega), hm a (by omega) (.inl ha'), h.same a ha ha']

/-- **The searches from all time-points.** The heap pays for one search with what the last one left,
so the total is linear in the number of edges for each time-point, plus `n log n`. -/
theorem pairs_triple {w B : ℕ} {l : SearchLay} {N : ExtendedSTNU (Fin n) (Fin m) ℤ}
    {E : Fin n → Fin n → WithTop ℤ} {hV : ValidHeap w n (2 * B) ⟨l.n, l.heap⟩} {s : Memory.State}
    (hl : l.Ordered n s) (hc : l.count = (searchEdges N.nonnegPart B).length)
    (hE : ∀ i j (c : ℤ), N.nonnegPart i j = c → c ≤ B)
    (hB : ∀ x y (d : ℤ), N.nonnegDist (List.finRange n) x y = d → d < B)
    (hfit : Fits w (s.frontier + n * (2 * n + 5 * l.count + 1))) (hB2 : Fits w (4 * B + 2))
    (h : Between w B l (searchEdges N.nonnegPart B) E (N.nonnegDist (List.finRange n)) hV s 0 s) :
    forRangeSafe pairRow pairRowSafe w l n s ∧
      HT w s (forRangeProg pairRow l n) (heapPotential n ⟨l.n, l.heap⟩ s +
        (161 * (l.count + n * (Nat.log 2 n + 1)) + 2 * n + 1) * n) fun _ t =>
      Between w B l (searchEdges N.nonnegPart B) E (N.nonnegDist (List.finRange n)) hV s n t := by
  refine forRangeProg_framed_budget (fun k β t => heapPotential n ⟨l.n, l.heap⟩ t ≤ β ∧
    Between w B l (searchEdges N.nonnegPart B) E (N.nonnegDist (List.finRange n)) hV s k t)
    ⟨le_rfl, h⟩ (fun k hk β t ⟨hβ, ht⟩ _ => ?_) fun _ _ h _ => h.2
  have hk' := Nat.mul_le_mul_right (2 * n + 5 * l.count + 1) hk
  rw [Nat.succ_mul k] at hk'
  obtain ⟨hs, c, hrow⟩ := pairRow_triple ⟨k, hk⟩ hl hc hE hB
    (hfit.of_le (by rw [ht.fr, ← hc]; omega)) hB2 ht
  exact ⟨hs, c, hrow.mono le_rfl fun _ _ ⟨h₁, h₂⟩ => ⟨_, by omega, le_rfl, h₂⟩⟩

end Cslib.Algorithms.WordRAM.EntryRemoval
