/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.AllPairs
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# The distance matrix of the entry-removal program

The program allocates a heap, a distance table and a list of edges after everything else, writes
the edges of the matrix, and runs one search from each time-point. The matrix then has the
distances along nonnegative entries (`allPairs_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.TemporalNetworks Cslib.DataStructure.PriorityQueue
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci
open Cslib.WordRAM.Signed (encode encodeDist encodeDist_coe)
variable {n m : ℕ}

/-- Raises `b` to the finite entry in cell `c` of the matrix. -/
def maxStep (q : (Lay × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((l, c), b) := q
  let a ← Memory.read (l.P + c)
  if a = 1 then pure b else if b < a / 2 then pure (a / 2) else pure b

/-- Finds a bound for the distances, allocates the memory for the searches and writes the edges. -/
def setupPairs (l : Lay) : Memory.Prog SearchLay := do
  let b ← forRangeFoldProg maxStep l (l.n * l.n) 0
  let h ← Memory.allocBlock (10 * l.n + 5)
  let e ← Memory.allocBlockDirty (3 * (l.n + l.n * l.n))
  let c ← edgesProg (⟨l.n, l.P, e.base⟩, l.n * b + 1)
  pure ⟨l.n, l.P, h.base, h.base + (9 * l.n + 5), e.base, c⟩

/-- Replaces the nonnegative entries in the matrix by the distances along them. -/
def allPairs (l : Lay) : Memory.Prog Unit := do
  let y ← setupPairs l
  forRangeProg pairRow y l.n

section Spec
variable {w ws M : ℕ} {σ : St n m} {s : Memory.State}

/-- The scan finds a bound for the finite entries that is not above `M`. -/
private theorem maxStep_loop (h : Holds w ws σ s) (h₀ : ∀ i j, 0 ≤ σ.P i j)
    (hM : ∀ i j, Bd M (σ.P i j)) :
    HT w s (forRangeFoldProg maxStep ⟨n, m, ws⟩ (n * n) 0) (1 * (n * n)) fun b t =>
      t = s ∧ b ≤ M ∧ ∀ i j, Bd b (σ.P i j) := by
  refine foldLoop (fun k b t => t = s ∧ b ≤ M ∧ ∀ i j : Fin n, i * n + j < k → Bd b (σ.P i j))
    ⟨rfl, Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun c b t ⟨ht, hb, hP⟩ => ?_)
    fun b t ⟨ht, hb, hP⟩ => ⟨ht, hb, fun i j => hP i j (cell_lt i.isLt j.isLt)⟩
  subst ht
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by have := c.isLt; simp [h] at this
  let i : Fin n := ⟨c / n, Nat.div_lt_of_lt_mul c.isLt⟩
  let j : Fin n := ⟨c % n, Nat.mod_lt _ hn⟩
  have hc : i.val * n + j = c := by
    change c.val / n * n + c.val % n = c; rw [mul_comm]; exact Nat.div_add_mod _ _
  have hcell : t.mem (ws + c) = encodeDist (σ.P i j) := by rw [← hc, ← Nat.add_assoc]; exact h.P i j
  -- Every cell so far is an old one or the new one.
  have hnew {b' : ℕ} (hb' : b ≤ b') (hx : Bd b' (σ.P i j)) (i' j' : Fin n)
      (hlt : i'.val * n + j' < c + 1) : Bd b' (σ.P i' j') := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact (hP i' j' h).mono hb'
    · have e₁ : i' = i := Fin.ext (by
        change i'.val = c / n
        rw [← h, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j'.isLt, Nat.add_zero])
      have e₂ : j' = j := Fin.ext (by
        change j'.val = c % n
        rw [← h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt])
      rwa [e₁, e₂]
  have hlt : ws + c.val < t.frontier := by
    have := h.lt_P i j; rw [Nat.add_assoc, hc] at this; exact this
  unfold maxStep
  refine rd hlt hcell ?_
  have h₀ := h₀ i j
  have hM := hM i j
  cases hx : σ.P i j with
  | top =>
    rw [ite_eq_left (by rfl)]
    exact .pure ⟨rfl, hb, hnew le_rfl (hx ▸ bd_top)⟩
  | coe z =>
    rw [hx] at h₀ hM hnew
    have h₀ := WithTop.coe_nonneg.mp h₀
    have := (bd_coe.mp hM).2
    rw [ite_eq_right ((Signed.encodeDist_eq_one_iff _).not.mpr WithTop.coe_ne_top),
      Signed.encodeDist_div_two (WithTop.coe_nonneg.mpr h₀) WithTop.coe_ne_top, WithTop.untopD_coe]
    split_ifs with hlt
    · exact .pure ⟨rfl, by omega, hnew hlt.le (bd_coe.mpr (by omega))⟩
    · exact .pure ⟨rfl, hb, hnew le_rfl (bd_coe.mpr (by omega))⟩

/-- The first cell after the memory for the searches. -/
def pairsEnd (n fr : ℕ) : ℕ := fr + (10 * n + 5) + 3 * (n + n * n)

/-- **The setup.** Afterwards everything is ready for the first search, and the heap has no
potential. -/
private theorem setupPairs_triple {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (h : Holds w ws σ s)
    (hP : σ.P = N.nonnegPart) (hM : ∀ i j, Bd M (N.nonnegPart i j))
    (hf : Fits w (pairsEnd n s.frontier)) (hw : Fits w (4 * (n * M + 1) + 2)) :
    HT w s (setupPairs ⟨n, m, ws⟩) (5 * (n * n) + 14 * n + 7) fun y t =>
      ∃ (B : ℕ) (hV : ValidHeap w n (2 * B) ⟨y.n, y.heap⟩), B ≤ n * M + 1 ∧
        y.mat = ws ∧ y.heap = s.frontier ∧ y.Ordered n t ∧
        y.count = n + ∑ i, count (N.nonnegPart i) ∧
        y.count = (searchEdges N.nonnegPart B).length ∧
        (∀ i j (c : ℤ), N.nonnegPart i j = c → c ≤ B) ∧
        (∀ x y (d : ℤ), N.nonnegDist (List.finRange n) x y = d → d < B) ∧
        t.frontier = pairsEnd n s.frontier ∧
        (∀ a < s.frontier, t.mem a = s.mem a) ∧
        Between w B y (searchEdges N.nonnegPart B) N.nonnegPart (N.nonnegDist (List.finRange n))
          hV t 0 t ∧ heapPotential n ⟨y.n, y.heap⟩ t = 0 := by
  have h₀ := ExtendedSTNU.zero_le_nonnegPart (N := N)
  have hfr := h.fr
  have hle : wsSize n m = 3 * (n * n) + 2 * (n * m) + 5 * n + 1 := rfl
  unfold pairsEnd at hf ⊢
  unfold setupPairs
  refine cl (maxStep_loop h (hP ▸ h₀) (hP ▸ hM)) fun b t ⟨ht, hb, hbd⟩ => ?_
  subst ht
  rw [hP] at hbd
  have hbM : n * b + 1 ≤ n * M + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left n hb)
  refine (Memory.FramedTriple.allocBlock_bind (k := 10 * n + 5)
    (c := 1 + (3 * n + (4 * n + 1) * n)) (hf.of_le (by omega)) ?_).mono
    (by rw [Nat.add_mul, Nat.mul_assoc]; omega) fun _ _ h => h
  rw [Nat.add_comm 1]
  refine Memory.FramedTriple.allocBlockDirty_bind hf ?_
  have lo {a : ℕ} (ha : a < t.frontier) : clear t.mem t.frontier (10 * n + 5) a = t.mem a :=
    clear_of_not_owns fun h => absurd h.1 (by dsimp only; omega)
  have hi {a : ℕ} (ha : t.frontier ≤ a) (ha' : a < t.frontier + (10 * n + 5)) :
      clear t.mem t.frontier (10 * n + 5) a = 0 := clear_of_owns ⟨ha, ha'⟩
  dsimp only
  set s₂ : Memory.State :=
    ⟨clear t.mem t.frontier (10 * n + 5), t.frontier + (10 * n + 5) + 3 * (n + n * n)⟩ with hs₂
  have wf₂ : Memory.WellFormed w s₂ := ⟨hf, fun a => by
    change Fits w (clear _ _ _ _); unfold clear; split_ifs
    exacts [Nat.two_pow_pos w, h.fit a]⟩
  have he := edgesProg_spec (w := w) (s := s₂) (mat := ws) (out := t.frontier + (10 * n + 5))
    (B := n * b + 1) (E := N.nonnegPart)
    (fun i j => (lo (h.lt_P i j)).trans (hP ▸ h.P i j)) h₀ (by omega) le_rfl hf
    (hw.of_le (by omega)) fun i j => hP ▸ h.P i j ▸ h.fit _
  refine (cl (c := 3 * n + (4 * n + 1) * n) (Memory.FramedTriple.wellFormed wf₂ he)
    fun c u ⟨⟨hc, hu⟩, hwf⟩ => .pure ?_)
  have hun : u.frontier = t.frontier + (10 * n + 5) + 3 * (n + n * n) := hu.fr
  have hV : ValidHeap w n (2 * (n * b + 1)) ⟨n, t.frontier⟩ :=
    ⟨rfl, hf.of_le (by omega), hw.of_le (by omega), hf.of_le (by dsimp only; omega)⟩
  have hcell {a : ℕ} (ha : a < t.frontier + (10 * n + 5)) :
      u.mem a = clear t.mem t.frontier (10 * n + 5) a := hu.same a (.inl ha)
  have hzero (a : ℕ) (ha : a ∈ FibonacciHeap.footprint n t.frontier) : u.mem a = 0 := by
    simp only [FibonacciHeap.footprint, Finset.mem_Ico] at ha
    exact (hcell (by omega)).trans (hi ha.1 (by omega))
  have hlen : c = n + ∑ i, count (N.nonnegPart i) := hc.trans (length_searchEdges _ _)
  have hcap : c ≤ n + n * n := by
    rw [hlen]
    exact Nat.add_le_add_left (sum_count_le _) n
  -- A heap in cells that are `0` is empty: compare with a memory that is `0` from here on.
  have hheap : EmptyHeap hV u := by
    let z : Memory.State := ⟨fun a => if a < t.frontier then t.mem a else 0, t.frontier⟩
    have hz : Memory.ZeroAbove z := fun a ha => ite_eq_right (not_lt.mpr ha)
    have := EmptyHeap.of_zeroAbove (hV := hV) (s := z) (t := ⟨z.mem, u.frontier⟩) hz rfl rfl
      (by dsimp only [z]; omega) hwf.frontier_fits
    refine (this.congr (t := u) (fun a ha => ?_) le_rfl hwf.frontier_fits).1
    rw [hzero a ha]
    simp only [FibonacciHeap.footprint, Finset.mem_Ico] at ha
    exact (hz a ha.1).symm
  refine ⟨n * b + 1, hV, hbM, rfl, rfl, ⟨rfl, show ws + n * n ≤ t.frontier by omega, le_rfl,
    by dsimp only; omega, by dsimp only; omega⟩, hlen, hc, fun i j z hz => ?_,
    fun x y d hd => ?_, hun,
    fun a ha => (hcell (by omega)).trans (lo ha), ⟨hwf, hheap, hu.holds, by simp, fun i j => ?_,
    fun _ _ _ => rfl⟩, heapPotential_eq_zero hzero⟩
  · have h₁ := (hbd i j z hz).2
    have h₂ := Nat.mul_le_mul_right b (show 1 ≤ n from i.pos)
    omega
  · have := (bd_nonnegDist hbd x y d hd).2
    omega
  · have := h.lt_P i j
    exact (hcell (show ws + i * n + j < _ by omega)).trans ((lo this).trans (hP ▸ h.P i j))

/-- Memory that differs from `s` in the matrix `P` and after `s` only. -/
private theorem Holds.setMatrix (h : Holds w ws σ s) {u : Memory.State}
    {D : Fin n → Fin n → WithTop ℤ} (hu : ∀ a, Fits w (u.mem a)) (hfr : s.frontier ≤ u.frontier)
    (hs : ∀ a < s.frontier, a < ws ∨ ws + n * n ≤ a → u.mem a = s.mem a)
    (hD : ∀ i j : Fin n, u.mem (ws + i * n + j) = encodeDist (D i j)) :
    Holds w ws { σ with P := D, top := u.frontier } u := by
  have hb := h.base
  exact
  { fit := hu
    fr := h.fr.trans hfr
    top := rfl
    base := hb
    req i j := by
      have := cell_lt i.isLt j.isLt; exact (hs _ (h.lt_req i j) (by omega)).trans (h.req i j)
    act k := by have := k.isLt; exact (hs _ (h.lt_act k) (by omega)).trans (h.act k)
    tgt k := by have := k.isLt; exact (hs _ (h.lt_tgt k) (by omega)).trans (h.tgt k)
    low k := by have := k.isLt; exact (hs _ (h.lt_low k) (by omega)).trans (h.low k)
    upp k := by have := k.isLt; exact (hs _ (h.lt_upp k) (by omega)).trans (h.upp k)
    wait i k := by
      have := cell_lt i.isLt k.isLt; exact (hs _ (h.lt_wait i k) (by omega)).trans (h.wait i k)
    P := hD
    T i j := (hs _ (h.lt_T i j) (by omega)).trans (h.T i j)
    Q i k := (hs _ (h.lt_Q i k) (by omega)).trans (h.Q i k)
    done i := (hs _ (h.lt_done i) (by omega)).trans (h.done i)
    rN i := (hs _ (h.lt_rN i) (by omega)).trans (h.rN i)
    rP i := (hs _ (h.lt_rP i) (by omega)).trans (h.rP i)
    root i := (hs _ (h.lt_root i) (by omega)).trans (h.root i)
    off i := (hs _ (h.lt_off i) (by omega)).trans (h.off i) }

/-- What the machine code of `setupPairs` needs. -/
def setupPairsSafe (w : ℕ) (l : Lay) (s : Memory.State) : Prop :=
  let p := forRangeFoldProg maxStep l (l.n * l.n) 0
  Fits w 4 ∧ Fits w (pairsEnd l.n ((Memory.spec 0).clientState s p).frontier) ∧
    Fits w (l.n * (Memory.spec 0).clientResult s p + 1)

/-- What the machine code of `allPairs` needs. -/
def allPairsSafe (w : ℕ) (l : Lay) (s : Memory.State) : Prop :=
  setupPairsSafe w l s ∧ forRangeSafe pairRow pairRowSafe w
    ((Memory.spec 0).clientResult s (setupPairs l)) l.n
    ((Memory.spec 0).clientState s (setupPairs l))

/-- An address after all memory of `allPairs`, if that memory starts at `fr`. -/
def allPairsEnd (n fr : ℕ) : ℕ := pairsEnd n fr + n * (2 * n + 5 * (n + n * n) + 1)

/-- The memory operations of `allPairs`, if there are `c` finite entries. -/
def allPairsCost (n c : ℕ) : ℕ :=
  5 * (n * n) + 14 * n + 7 + (161 * (n + c + n * (Nat.log 2 n + 1)) + 2 * n + 1) * n

/-- **The distances along nonnegative entries**, in time `O(n c + n² log n)` for `c` finite
entries. -/
theorem allPairs_triple {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (h : Holds w ws σ s)
    (hP : σ.P = N.nonnegPart) (hM : ∀ i j, Bd M (N.nonnegPart i j))
    (hf : Fits w (allPairsEnd n s.frontier)) (hw : Fits w (4 * (n * M + 1) + 2)) :
    allPairsSafe w ⟨n, m, ws⟩ s ∧
      HT w s (allPairs ⟨n, m, ws⟩) (allPairsCost n (∑ i, count (N.nonnegPart i))) fun _ t =>
        Holds w ws { σ with P := N.nonnegDist (List.finRange n), top := t.frontier } t := by
  unfold allPairsEnd at hf
  have hf₁ : Fits w (pairsEnd n s.frontier) := hf.of_le (Nat.le_add_right _ _)
  obtain ⟨b, _, hb, hs, -, -, rfl, hbM, -⟩ :=
    Memory.FramedTriple.exists_eq (maxStep_loop h (hP ▸ ExtendedSTNU.zero_le_nonnegPart) (hP ▸ hM))
  obtain ⟨y, t, hy, ht, hsetup, -, B, hV, hB, hmat, hheap, hord, hc₁, hc, hE, hD, hfr, hsame,
    hbet, hpot⟩ := Memory.FramedTriple.exists_eq (setupPairs_triple h hP hM hf₁ hw)
  have hcount : y.count ≤ n + n * n := by
    rw [hc₁]
    exact Nat.add_le_add_left (sum_count_le _) n
  obtain ⟨hsafe, hloop⟩ := pairs_triple hord hc hE hD
    (hf.of_le (by rw [hfr]; gcongr)) (hw.of_le (by omega)) hbet
  refine ⟨⟨⟨hw.of_le (by omega), by rw [hs]; exact hf₁, ?_⟩, by rw [hy, ht]; exact hsafe⟩, ?_⟩
  · rw [hb]; exact hw.of_le (by have := Nat.mul_le_mul_left n hbM; dsimp only; omega)
  unfold allPairs allPairsCost
  refine cl hsetup fun _ _ ⟨e₁, e₂⟩ => ?_
  subst e₁ e₂
  rw [Nat.add_sub_cancel_left]
  refine hloop.mono (by rw [hpot, hc₁, Nat.zero_add]) fun _ u hu => ?_
  refine h.setMatrix hu.wf.mem_fits (by rw [hu.fr, hfr]; unfold pairsEnd; omega)
    (fun a ha ha' => ?_) fun i j => ?_
  · rw [hu.same a (by rwa [hmat]) (by rwa [hheap]), hsame a ha]
  · have := hu.mat i j
    rwa [hmat, ite_eq_left i.isLt] at this
end Spec

/-! ### The certificate -/

private theorem realizes_maxStep : Realizes .exact maxStep
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) := by
  unfold maxStep
  realize with hv
  all_goals cert_close

private theorem realizes_maxStep_loop :
    Realizes .exact (fun (((env, n), init) : (Lay × ℕ) × ℕ) => forRangeFoldProg maxStep env n init)
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 4) (fun _ _ => 0) :=
  (realizes_forRangeFoldProg realizes_maxStep fun x _ => by
    unfold maxStep; exact one_le_memoryCost_bind_left le_rfl).consequence
    (fun _ _ _ _ _ h => forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial
      fun _ _ _ _ _ => ⟨h, trivial⟩) fun _ _ => le_rfl

private theorem realizes_setupPairs : Realizes .exact setupPairs
    WordEncoding.encode WordEncoding.encode setupPairsSafe (fun _ _ => 0) := by
  unfold setupPairs
  realize [realizes_maxStep_loop, realizes_allocBlock, realizes_allocBlockDirty,
    realizes_edgesProg] with hv
  all_goals
    obtain ⟨h₁, h₂, h₃⟩ := h
    unfold pairsEnd at h₂
    first
    | exact h₁
    | exact h₃
    | exact h₂.of_le (by omega)
    | exact h₂.of_le (by change Memory.State.frontier _ + _ ≤ _; omega)

/-- The searches with their setup compile to a fixed word-RAM program. -/
theorem realizes_allPairs : Realizes .exact allPairs
    WordEncoding.encode WordEncoding.encode allPairsSafe (fun _ _ => 0) := by
  unfold allPairs
  realize [realizes_setupPairs, realizes_pairRow_loop]
  all_goals first | exact h.1 | exact h.2
end Cslib.Algorithms.WordRAM.EntryRemoval
