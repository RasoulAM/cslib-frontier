/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Flatten
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Counts
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.ShrinkProgram
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Distances
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Tables
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Tests
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Correctness and cost of the entry-removal program

On a network in memory, `shrinkProg` writes the entries of `ExtendedSTNU.shrink` for the flattened
network within `900 (n E + n² (log n + 1) + 1)` memory operations, for `E` finite requirements and
waits (`shrinkProg_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}
variable {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {r : Fin n → Fin n} {o : Fin n → ℤ}
  {T : Fin n → Fin n → WithTop ℤ} {Q : Fin n → Fin m → WithTop ℤ}

/-! ### The tests of all entries -/

/-- The network after the tests of the entries `e j`. -/
private def testAll {p : ℕ} (r : Fin n → Fin n) (o : Fin n → ℤ)
    (T : Fin n → Fin n → WithTop ℤ) (Q : Fin n → Fin m → WithTop ℤ)
    (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (e : Fin p → Entry (Fin n) (Fin m)) :
    ExtendedSTNU (Fin n) (Fin m) ℤ :=
  (List.finRange p).foldl (fun N j => step r o T Q N (e j)) N

private theorem Fine.testAll {p : ℕ} (h : Fine N o T Q M b) (e : Fin p → Entry (Fin n) (Fin m)) :
    Fine (testAll r o T Q N e) o T Q M b :=
  List.foldlRecOn (motive := fun N => Fine N o T Q M b) _ _ h fun _ h _ _ => h.step _

private theorem Fine.testRows {p : ℕ} (h : Fine N o T Q M b)
    (e : Fin n → Fin p → Entry (Fin n) (Fin m)) (l : List (Fin n)) :
    Fine (l.foldl (fun N i => EntryRemoval.testAll r o T Q N (e i)) N) o T Q M b :=
  List.foldlRecOn (motive := fun N => Fine N o T Q M b) _ _ h fun _ h _ _ => h.testAll _

private theorem Has.pos (h : Has w ws N r o T Q s) : 0 < s.frontier := by
  obtain ⟨σ, -, -, -, -, -, h⟩ := h; exact h.pos

/-- An entry that `N₀` does not have is not in `N` either. -/
private def Sub (N N₀ : ExtendedSTNU (Fin n) (Fin m) ℤ) : Prop := ∀ e, Absent N₀ e → Absent N e

private theorem Sub.testAll {N₀ : ExtendedSTNU (Fin n) (Fin m) ℤ} {p : ℕ} (h : Sub N N₀)
    (e : Fin p → Entry (Fin n) (Fin m)) : Sub (testAll r o T Q N e) N₀ :=
  List.foldlRecOn (motive := fun N => Sub N N₀) _ _ h fun _ h _ _ _ ha => (h _ ha).step _

private theorem Sub.testRows {N₀ : ExtendedSTNU (Fin n) (Fin m) ℤ} {p : ℕ} (h : Sub N N₀)
    (e : Fin n → Fin p → Entry (Fin n) (Fin m)) (l : List (Fin n)) :
    Sub (l.foldl (fun N i => EntryRemoval.testAll r o T Q N (e i)) N) N₀ :=
  List.foldlRecOn (motive := fun N => Sub N N₀) _ _ h fun _ h _ _ => h.testAll _

/-- The tests of a matrix of entries, row by row, from the test of one entry. The rows of `N₀` are
`f`, and only its finite entries cost more than one operation. -/
private theorem testRows_loop {p c : ℕ} {row : Lay × ℕ → Memory.Prog Unit}
    {test : (Lay × ℕ) × ℕ → Memory.Prog Unit} {e : Fin n → Fin p → Entry (Fin n) (Fin m)}
    {N₀ : ExtendedSTNU (Fin n) (Fin m) ℤ} {f : Fin n → Fin p → WithTop ℤ}
    (hf : ∀ i j, f i j = ⊤ → Absent N₀ (e i j))
    (hrow : ∀ i, row (⟨n, m, ws⟩, i) =
      Memory.read 0 >>= fun _ => forRangeProg test (⟨n, m, ws⟩, i) p)
    (htest : ∀ {N s}, Has w ws N r o T Q s → Fine N o T Q M b → ∀ (i : Fin n) (j : Fin p),
      HT w s (test ((⟨n, m, ws⟩, i), j)) (1 + if Absent N (e i j) then 0 else c) fun _ t =>
        Has w ws (step r o T Q N (e i j)) r o T Q t)
    (h : Has w ws N r o T Q s) (hF : Fine N o T Q M b) (hS : Sub N N₀) :
    HT w s (forRangeProg row ⟨n, m, ws⟩ n) ((p + 1) * n + c * ∑ i, count (f i)) fun _ t =>
      Has w ws ((List.finRange n).foldl (fun N i => testAll r o T Q N (e i)) N) r o T Q t := by
  refine (loopSum (fun i => p + 1 + c * count (f i)) (fun i t => Has w ws
      (((List.finRange n).take i).foldl (fun N i => testAll r o T Q N (e i)) N) r o T Q t)
    (by simpa using h) (fun i t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht).mono
      (by simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]) fun _ _ h => h
  have hF₁ := hF.testRows (r := r) e ((List.finRange n).take i)
  have hS₁ := hS.testRows (r := r) (o := o) (T := T) (Q := Q) e ((List.finRange n).take i)
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  generalize ((List.finRange n).take i).foldl _ N = N₁ at *
  rw [hrow]
  refine rd ht.pos rfl ?_
  refine (loopSum (fun j => 1 + if f i j = ⊤ then 0 else c) (fun j t => Has w ws
    (((List.finRange p).take j).foldl (fun N j => step r o T Q N (e i j)) N₁) r o T Q t)
    (by simpa using ht) (fun j t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht).mono
      (by rw [sum_count]; omega) fun _ _ h => h
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  refine (htest ht (List.foldlRecOn (motive := fun N => Fine N o T Q M b) _ _ hF₁
    fun _ h _ _ => h.step _) i j).mono ?_ fun _ _ h => h
  have hA := fun h => List.foldlRecOn (motive := fun N => Sub N N₀) ((List.finRange p).take j)
    (fun N j => step r o T Q N (e i j)) hS₁ (fun _ h _ _ _ ha => (h _ ha).step _) _ (hf i j h)
  split_ifs with h₁ h₂ h₂
  exacts [le_rfl, by omega, absurd (hA h₂) h₁, le_rfl]

/-- The order of the tests: the requirements row by row, then the waits row by row. -/
def entries (n m : ℕ) : List (Entry (Fin n) (Fin m)) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => .inl (i, j)) ++
    (List.finRange n).flatMap fun x => (List.finRange m).map fun k => .inr (x, k)

theorem mem_entries (e : Entry (Fin n) (Fin m)) : e ∈ entries n m := by
  rcases e with ⟨i, j⟩ | ⟨x, k⟩ <;> simp [entries]

private theorem foldl_rows (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    (List.finRange n).foldl (fun N x => testAll r o T Q N fun k => .inr (x, k))
      ((List.finRange n).foldl (fun N i => testAll r o T Q N fun j => .inl (i, j)) N) =
        ExtendedSTNU.quickShrink r o T Q (entries n m) N := by
  rw [quickShrink_eq_foldl, entries, List.foldl_append, List.foldl_flatMap, List.foldl_flatMap]
  simp only [List.foldl_map]
  rfl

/-! ### The whole computation -/

/-- The conditions under which the program removes the right entries. -/
structure Good (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : Prop where
  dispatchable : N.IsDispatchable
  wellFormed : N.WellFormed
  onlyLinksFix : N.OnlyLinksFix

/-- The state after the workspace has been cleared. -/
private def cleared (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (top : ℕ) : St n m :=
  ⟨N, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun i => ⟨0, i.pos⟩, 0, top⟩

/-- A bound for the memory operations of `solve`, for the flattened network `N`. -/
private def solveCost (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : ℕ :=
  flattenCost n m + (13 * n + 21 * m + 2) * n + allPairsCost n (∑ x, count (N.nonnegPart x)) +
    (∑ x, weight N x + (15 * n + 27 * m + 5) * n) +
    ((n + 1) * n + (13 * n + 33 * m + 4) * ∑ i, count (N.req i)) +
    ((m + 1) * n + (11 * n + 21 * m + 9) * ∑ i, count (N.wait i))

private theorem solve_triple (h : Holds w ws (cleared N s.frontier) s)
    (hf : Fits w (allPairsEnd n s.frontier))
    (hw : Room w (2 * (n * (n * M)) + n * M)) (hbd : NetBd N M) (hN : Good N) :
    solveSafe w ⟨n, m, ws⟩ s ∧ HT w s (solve ⟨n, m, ws⟩) (solveCost (flat N)) fun _ t =>
      ∃ σ : St n m, σ.net = ExtendedSTNU.shrink (List.finRange n) (entries n m) (flat N) ∧
        Holds w ws σ t := by
  have hw₁ : Fits w (4 * (n * (n * M) + 1) + 2) := hw.fits.of_le (by omega)
  have hr := groupRoots_isRooting hN.dispatchable hN.wellFormed
  obtain ⟨he, hD⟩ := hN.dispatchable.flatten hN.wellFormed hr
  have hF : (flat N).WellFormed := hN.wellFormed.flatten
  have hbd' := hbd.flat hN.dispatchable hN.wellFormed
  have hbo := bd_groupRoots hN.dispatchable hN.wellFormed hbd
  have hfr := h.fr
  have hle : wsSize n m = 3 * (n * n) + 2 * (n * m) + 5 * n + 1 := rfl
  have hend : s.frontier ≤ allPairsEnd n s.frontier := by unfold allPairsEnd pairsEnd; omega
  have hfo : Fits w (Lay.out ⟨n, m, ws⟩) := hf.of_le (by
    dsimp only [Lay.T, Lay.Q, Lay.done, Lay.rowN, Lay.rowP, Lay.root, Lay.off, Lay.out]
    omega)
  have H₁ := flattenProg_triple h (hw.mono (by omega)) (hf.of_le (by omega)) hbd
    hN.dispatchable hN.wellFormed rfl
  replace H₁ := Memory.FramedTriple.exists_eq H₁
  obtain ⟨_, _, -, e₁, T₁, -, _, h₁⟩ := H₁
  have H₂ := Memory.FramedTriple.exists_eq
    (initP_loop (M := n * M) h₁ (hw.mono (by omega))
      (hf.of_le (show n + 1 ≤ _ by omega)) hbd')
  obtain ⟨_, _, -, e₂, T₂, -, _, _, h₂⟩ := H₂
  obtain ⟨hsafe, T₃⟩ := allPairs_triple (N := flat N) h₂ rfl (fun _ _ => bd_nonnegPart hbd')
    (by rw [h₂.top]; exact hf) hw₁
  refine ⟨⟨hw₁.of_le (by omega), by rw [e₁, e₂]; exact hsafe⟩, ?_⟩
  unfold solve solveCost
  refine cl T₁ fun _ _ ⟨_, e⟩ => ?_
  subst e
  refine cl T₂ fun _ _ ⟨_, e⟩ => ?_
  subst e
  refine cl T₃ fun _ _ h₃ => ?_
  refine cl (rounds_loop h₃ hfo hw hbd' hD hF rfl rfl
    rfl (fun _ => rfl) fun _ _ => bd_zero)
    fun _ _ ⟨σ, hnet, hroot, hoff, hT, hQ, hbT, hbQ, h₄⟩ => ?_
  have hM : n * M ≤ n * (n * M) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.le_mul_of_pos_left _ hn
  have hF₀ : Fine (flat N) (groupRoots N).2 σ.T σ.Q (n * M) (2 * (n * (n * M)) + n * M) :=
    ⟨hbd', by omega, hbo, fun i j => (hbT i j).mono (by omega),
      fun i k => (hbQ i k).mono (by omega)⟩
  refine cl (testRows_loop (r := (groupRoots N).1) (c := 13 * n + 33 * m + 4) (row := testReqRow)
    (e := fun i j => .inl (i, j)) (N₀ := flat N) (f := (flat N).req) (fun _ _ h => h)
    (fun _ => rfl) (fun h hF => testReq_triple h hw hF) ⟨σ, hnet, hroot, hoff, rfl, rfl, h₄⟩ hF₀
    fun _ h => h)
    fun _ _ h₅ => ?_
  refine (testRows_loop (c := 11 * n + 21 * m + 9) (row := testWaitRow)
    (e := fun x k => .inr (x, k)) (N₀ := flat N) (f := (flat N).wait) (fun _ _ h => h)
    (fun _ => rfl) (fun h hF => testWait_triple h hw hF) h₅ (hF₀.testRows _ _)
    (Sub.testRows (fun _ h => h) _ _)).mono (by omega)
    fun _ _ ⟨σ', h₆, _, _, _, _, h₇⟩ => ⟨σ', ?_, h₇⟩
  rw [h₆, foldl_rows, hT, hQ]
  exact hD.quickShrink_eq hF (List.mem_finRange ·) (he.onlyLinksFix hN.onlyLinksFix)
    (hr.isFlat hN.wellFormed) (hr.congr rfl rfl rfl rfl) _

/-! ### Writing the output -/

/-- A matrix row by row. -/
def grid {p q : ℕ} (f : Fin p → Fin q → ℕ) : List ℕ :=
  (List.finRange p).flatMap fun i => (List.finRange q).map fun j => f i j

theorem length_grid {p q : ℕ} (f : Fin p → Fin q → ℕ) : (grid f).length = p * q := by
  simp [grid, List.length_flatMap]

/-- An array that agrees with a matrix holds it row by row. -/
private theorem holds_grid {p q : ℕ} {f : Fin p → Fin q → ℕ} {g : ℕ → ℕ} {a : ℕ}
    (h : ∀ (i : Fin p) (j : Fin q), g (a + (i * q + j)) = f i j) :
    Block.HoldsList a (grid f) g := by
  rintro ⟨c, hc⟩
  rw [length_grid] at hc
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have e : c / q * q + c % q = c := by rw [mul_comm]; exact Nat.div_add_mod c q
  have h₁ := h ⟨c / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨c % q, Nat.mod_lt _ hq⟩
  have h₂ := List.getD_flatMap_ofFn f 0 ⟨c / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    ⟨c % q, Nat.mod_lt _ hq⟩
  simp only [e] at h₁ h₂
  change g (a + c) = (grid f)[c]
  rw [h₁, ← h₂, List.getElem_eq_getD 0]
  simp only [grid, List.ofFn_eq_map]

/-- The entries of a network as words: the requirements row by row, then the waits. -/
def netWords (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : List ℕ :=
  grid (fun i j => encodeDist (N.req i j)) ++ grid fun i k => encodeDist (N.wait i k)

private theorem length_netWords (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    (netWords N).length = n * n + n * m := by
  simp [netWords, length_grid]

private theorem writeOut_triple (h : Holds w ws σ s) (hf : Fits w (ws + wsSize n m)) :
    HT w s (writeOut ⟨n, m, ws⟩) (1 + 2 * (n * n) + 2 * (n * m)) fun r t =>
      outputList t.mem r = netWords σ.net ∧ r + (netWords σ.net).length < ws + wsSize n m := by
  have hfr := h.fr
  have hb := h.base
  have ho : Lay.out ⟨n, m, ws⟩ = ws + n * n + n * n + n * m + n + n + n + n + n := rfl
  have hl : n * n + n * m < wsSize n m := by unfold wsSize; omega
  set o := Lay.out ⟨n, m, ws⟩
  have hsz : o + 1 + n * n + n * m = ws + wsSize n m := by unfold wsSize; omega
  have h₁ := h.setOut (v := n * n + n * m) (hf.of_le (by omega))
  unfold writeOut
  refine Memory.FramedTriple.mono (c := (1 + 2 * (n * n) + 2 * (n * m) - 1) + 1)
    (Memory.FramedTriple.write_bind_of_mem h.lt_out (hf.of_le (show n * n + n * m ≤ _ by omega))
      trivial ?_) (by omega) fun _ _ h => h
  refine cl ((Memory.FramedTriple.copy (src := 3) (dst := o + 1) (n := n * n)
    (Q := fun _ t => t = _) (.inl (by omega)) (by dsimp only; omega) (by dsimp only; omega)
    (fun _ _ => h₁.fit _) rfl).frame_mono (Set.subset_univ _)) fun _ t ht => ?_
  subst ht
  refine cl ((Memory.FramedTriple.copy (src := 3 + n * n + m + m + m + m) (dst := o + 1 + n * n)
    (n := n * m) (Q := fun _ t => t = _) (.inl (by omega)) (by dsimp only; omega)
    (by dsimp only; omega) (fun i hi => ?_) rfl).frame_mono (Set.subset_univ _)) fun _ t ht => ?_
  · dsimp only
    rw [ArrayCopy.copyPrefix_outside (by omega)]; exact h₁.fit _
  subst ht
  refine .pure ⟨outputList_eq_iff.mpr ⟨?_, Block.HoldsList.append (holds_grid fun i j => ?_)
    (holds_grid fun i k => ?_)⟩, by rw [length_netWords]; omega⟩
  · rw [length_netWords]
    dsimp only
    rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      Function.update_self]
  · have := cell_lt i.isLt j.isLt
    dsimp only
    rw [ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_read (by omega),
      Function.update_of_ne (by omega), ← h.req]
    congr 1; omega
  · have := cell_lt i.isLt k.isLt
    rw [length_grid]
    dsimp only
    rw [ArrayCopy.copyPrefix_read (by omega), ArrayCopy.copyPrefix_outside (by omega),
      Function.update_of_ne (by omega), ← h.wait]
    congr 1; omega

/-- The memory holds the network `N` as the input, and nothing else is allocated. -/
structure Input (w : ℕ) (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (s : Memory.State) : Prop where
  fit a : Fits w (s.mem a)
  fr : s.frontier = 3 + n * n + 4 * m + n * m
  req (i j : Fin n) : s.mem (3 + i * n + j) = encodeDist (N.req i j)
  act (k : Fin m) : s.mem (3 + n * n + k) = N.act k
  tgt (k : Fin m) : s.mem (3 + n * n + m + k) = N.tgt k
  low (k : Fin m) : s.mem (3 + n * n + m + m + k) = encodeDist (N.lower k)
  upp (k : Fin m) : s.mem (3 + n * n + m + m + m + k) = encodeDist (N.upper k)
  wait (i : Fin n) (k : Fin m) :
    s.mem (3 + n * n + m + m + m + m + i * m + k) = encodeDist (N.wait i k)

private theorem Input.holds (h : Input w N s) :
    Holds w s.frontier (cleared N (s.frontier + wsSize n m))
      ⟨clear s.mem s.frontier (wsSize n m), s.frontier + wsSize n m⟩ := by
  have hfr := h.fr
  have lo {a : ℕ} (ha : a < s.frontier) : clear s.mem s.frontier (wsSize n m) a = s.mem a :=
    clear_of_not_owns fun h => absurd h.1 (by dsimp only; omega)
  have hi {a : ℕ} (ha : s.frontier ≤ a) (ha' : a < s.frontier + wsSize n m) :
      clear s.mem s.frontier (wsSize n m) a = 0 := clear_of_owns ⟨ha, ha'⟩
  have hsz : wsSize n m = 3 * (n * n) + 2 * (n * m) + 5 * n + 1 := rfl
  exact
  { fit a := by
      unfold clear; dsimp only; split_ifs
      exacts [Nat.two_pow_pos w, h.fit a]
    fr := le_rfl
    top := rfl
    base := by omega
    req i j := by have := cell_lt i.isLt j.isLt; exact (lo (by omega)).trans (h.req i j)
    act k := by have := k.isLt; exact (lo (by omega)).trans (h.act k)
    tgt k := by have := k.isLt; exact (lo (by omega)).trans (h.tgt k)
    low k := by have := k.isLt; exact (lo (by omega)).trans (h.low k)
    upp k := by have := k.isLt; exact (lo (by omega)).trans (h.upp k)
    wait i j := by have := cell_lt i.isLt j.isLt; exact (lo (by omega)).trans (h.wait i j)
    P i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    T i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    Q i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    done k := by have := k.isLt; exact hi (by omega) (by omega)
    rN k := by have := k.isLt; exact hi (by omega) (by omega)
    rP k := by have := k.isLt; exact hi (by omega) (by omega)
    root k := by have := k.isLt; exact hi (by omega) (by omega)
    off k := by have := k.isLt; exact hi (by omega) (by omega) }

/-- A bound for the memory operations of the program. -/
def shrinkCost (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : ℕ :=
  n * numEntries N + n ^ 2 * (Nat.log 2 n + 1) + 1

private theorem cost_le (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (hmn : m ≤ n) :
    solveCost (flat N) + (1 + 2 * (n * n) + 2 * (n * m)) + (wsSize n m + 1) ≤
      900 * shrinkCost N := by
  have h₀ := numEntries_flatten_le N (groupRoots N).1 (groupRoots N).2
  have h₁ := (sum_count_nonnegPart_le (flat N)).trans (Nat.add_le_add_right h₀ _)
  have h₂ := (sum_count_negPart_le (flat N)).trans (Nat.add_le_add_right h₀ _)
  have h₃ : ∑ x, count ((flat N).req x) + ∑ x, count ((flat N).wait x) ≤ numEntries N := h₀
  clear h₀
  have hW : ∑ x, weight (flat N) x = (4 * n + 4 * m) * ∑ x, count ((flat N).negPart x) +
      (5 * n + 2) * ∑ x, count ((flat N).wait x) := by
    unfold weight; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hE : numEntries N ≤ n * numEntries N := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [numEntries]
    · exact Nat.le_mul_of_pos_left _ hn
  unfold wsSize solveCost flattenCost allPairsCost shrinkCost
  rw [hW]
  set E := numEntries N
  set L := Nat.log 2 n
  generalize ∑ x, count ((flat N).negPart x) = a at *
  generalize ∑ x, count ((flat N).nonnegPart x) = b at *
  generalize ∑ x, count ((flat N).wait x) = c at *
  generalize ∑ x, count ((flat N).req x) = d at *
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hnm : n * m ≤ n * n := Nat.mul_le_mul_left n hmn
  have k₁ : (4 * n + 4 * m) * a ≤ (8 * n) * (E + 2 * n) := Nat.mul_le_mul (by omega) (by omega)
  have k₂ : (5 * n + 2) * c ≤ (5 * n + 2) * E := Nat.mul_le_mul_left _ (by omega)
  have k₃ : (13 * n + 33 * m + 4) * d ≤ (46 * n + 4) * E := Nat.mul_le_mul (by omega) (by omega)
  have k₄ : (11 * n + 21 * m + 9) * c ≤ (32 * n + 9) * E := Nat.mul_le_mul (by omega) (by omega)
  have k₅ : b * n ≤ (E + 2 * n) * n := Nat.mul_le_mul_right n (by omega)
  nlinarith only [k₁, k₂, k₃, k₄, k₅, hnn, hnm, hE, Nat.zero_le (n * n * L)]

/-- **The whole program** finds the smallest network and writes it, in time
`O(n E + n² log n)` for `E` finite entries. -/
theorem shrinkProg_triple (h : Input w N s) (hw : Room w (2 * (n * (n * M)) + n * M))
    (hf : Fits w (allPairsEnd n (s.frontier + wsSize n m))) (hbd : NetBd N M) (hN : Good N) :
    shrinkSafe w (n, m) s ∧ HT w s (shrinkProg (n, m)) (900 * shrinkCost N) fun r t =>
      let out := netWords (ExtendedSTNU.shrink (List.finRange n) (entries n m) (flat N))
      outputList t.mem r = out ∧ Fits w (r + out.length) := by
  have hmn : m ≤ n := by
    simpa using Fintype.card_le_of_injective _ hN.wellFormed.tgt_injective
  have hf₀ : Fits w (s.frontier + wsSize n m) := hf.of_le (by
    unfold allPairsEnd pairsEnd; omega)
  obtain ⟨hsafe, hsolve⟩ := solve_triple
    (s := ⟨clear s.mem s.frontier (wsSize n m), s.frontier + wsSize n m⟩) h.holds hf hw hbd hN
  refine ⟨⟨hw.fits.of_le (by omega), hf₀, h.fr.ge, hsafe⟩, ?_⟩
  refine Memory.FramedTriple.mono ?_ (cost_le N hmn) fun _ _ h => h
  unfold shrinkProg
  refine Memory.FramedTriple.allocBlock_bind hf₀ ?_
  refine cl (c₁ := solveCost (flat N)) hsolve fun _ t ⟨σ, hσ, h₁⟩ => ?_
  refine (writeOut_triple h₁ hf₀).mono (by omega) fun r t ⟨h₂, h₃⟩ => ?_
  rw [hσ] at h₂ h₃
  exact ⟨h₂, hf₀.of_le h₃.le⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
