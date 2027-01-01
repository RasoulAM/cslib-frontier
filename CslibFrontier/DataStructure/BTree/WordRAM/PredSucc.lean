/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.DataStructure.BTree.PredSucc
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.NatFarkas

/-!
# Word-RAM B-Tree Predecessor and Successor

`predCode` and `succCode` find the strict predecessor and the strict successor of the key in
`rKey`, in the arena-allocated B-tree of `CslibFrontier.DataStructure.BTree.WordRAM.Rep` over
`Cslib.WordRAM.Basis.standard`. Each walks one root-to-leaf path. At every node it scans the keys
with the loop of `lookupCode`, records the neighboring entry of that node as the candidate, and
descends; a candidate found lower in the tree replaces one found above it. Memory is unchanged.
The result is returned in `rFound`, `rKey` and `rVal`, so the query key is overwritten.

Both programs are instances of one descent, so their specifications share one proof.

## Main definitions

* `Cslib.DataStructure.BTree.WordRAM.predCode`, `Cslib.DataStructure.BTree.WordRAM.succCode`:
  structured code for `BTree.pred?` and `BTree.succ?`.
* `Cslib.DataStructure.BTree.WordRAM.predProgram`,
  `Cslib.DataStructure.BTree.WordRAM.succProgram`: halting flat programs, which halt with
  `rFound`.

## Main results

* `Cslib.DataStructure.BTree.WordRAM.predCode_spec`: `predCode` computes `BTree.pred? k tr` in at
  most `(16 * t + 27) * tr.height + 17` instructions.
* `Cslib.DataStructure.BTree.WordRAM.succCode_spec`: `succCode` computes `BTree.succ? k tr` in at
  most `(16 * t + 31) * tr.height + 17` instructions.
* `Cslib.DataStructure.BTree.WordRAM.predCode_log_spec`,
  `Cslib.DataStructure.BTree.WordRAM.succCode_log_spec`: the same bounds with
  `Nat.log t ((tr.size + 1) / 2) + 1` in place of the height.
* `Cslib.DataStructure.BTree.WordRAM.predProgram_spec`,
  `Cslib.DataStructure.BTree.WordRAM.succProgram_spec`: halting specifications of the flat
  programs.
* `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_predCode`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_predCode`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_succCode`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_succCode`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_predProgram`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_predProgram`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_succProgram`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_succProgram`:
  width-independence and determinism (`rand`-freedom) certificates.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 18.2, Exercise 18.2-3][CLRS2009]
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

/-! ## Predecessor and successor at a node -/

/-- At a sorted leaf whose first `slot` keys are below `k` and whose other keys are at least `k`,
the strict predecessor of `k` is the entry before `slot`, if there is one. -/
private theorem pred?_readTree_zero {base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode 0 base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hge : ∀ i, slot ≤ i → i < numKeys base t mem u → k ≤ keyAt base t mem u i) :
    BTree.pred? k (readTree 0 base t mem u) =
      if 0 < slot then some (keyAt base t mem u (slot - 1), valAt base t mem u (slot - 1))
      else none := by
  have hsort := hs.isSortedAssoc
  split_ifs with h0
  · rw [BTree.pred?_eq_some_iff_of_isSortedAssoc hsort]
    refine ⟨(mem_toList_readTree_zero ..).mpr ⟨slot - 1, by omega, rfl⟩,
      hlt (slot - 1) (by omega), fun q hq hqk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    have his : i < slot := not_le.mp fun h => absurd (hge i h hi) (not_le.mpr hqk)
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt his) with h | h
    · exact (hs.keys_strict h (by omega)).le
    · exact h ▸ le_rfl
  · simp only [BTree.pred?_eq_none_iff_of_isSortedAssoc hsort, BTree.mem_def]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    exact hge i (by omega) hi

/-- At a sorted interior node whose first `slot` keys are below `k` and whose other keys are at
least `k`, the strict predecessor of `k` is that of child `slot`, and otherwise the entry before
`slot`, if there is one. -/
private theorem pred?_readTree_succ {l base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hge : ∀ i, slot ≤ i → i < numKeys base t mem u → k ≤ keyAt base t mem u i) :
    BTree.pred? k (readTree (l + 1) base t mem u) =
      (BTree.pred? k (readTree l base t mem (childAt base t mem u slot))).or
        (if 0 < slot then some (keyAt base t mem u (slot - 1), valAt base t mem u (slot - 1))
        else none) := by
  have hsort_u := hs.isSortedAssoc
  have hslot1 : slot < numKeys base t mem u + 1 := Nat.lt_succ_of_le hslot
  have hsort_c := (hs.child_sorted hslot1).isSortedAssoc
  have hbeyond {j : ℕ} {q : ℕ × ℕ} (hjs : slot < j) (hj : j < numKeys base t mem u + 1)
      (hqj : q ∈ (readTree l base t mem (childAt base t mem u j)).toList) : k < q.1 :=
    (hge slot le_rfl (by omega)).trans_lt (hs.key_lt_child (i := slot) (by omega) hjs hj hqj)
  cases hres : BTree.pred? k (readTree l base t mem (childAt base t mem u slot)) with
  | some p =>
    rw [Option.some_or]
    obtain ⟨hp, hpk, hmax⟩ := (BTree.pred?_eq_some_iff_of_isSortedAssoc hsort_c k).mp hres
    rw [BTree.pred?_eq_some_iff_of_isSortedAssoc hsort_u]
    refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inr ⟨slot, hslot1, hp⟩), hpk,
      fun q hq hqk => ?_⟩
    rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
    · have his : i < slot := not_le.mp fun h => absurd (hge i h hi) (not_le.mpr hqk)
      exact (hs.key_lt_child hi his hslot1 hp).le
    · rcases lt_trichotomy j slot with hjs | rfl | hjs
      · exact ((hs.child_lt_key (Nat.le_sub_one_of_lt hjs) (by omega) hqj).trans
          (hs.key_lt_child (i := slot - 1) (by omega) (by omega) hslot1 hp)).le
      · exact hmax q hqj hqk
      · exact absurd (hbeyond hjs hj hqj) (not_lt.mpr hqk.le)
  | none =>
    rw [Option.none_or]
    have hnone : ∀ q ∈ (readTree l base t mem (childAt base t mem u slot)).toList, k ≤ q.1 := by
      simpa only [BTree.pred?_eq_none_iff_of_isSortedAssoc hsort_c, BTree.mem_def] using hres
    split_ifs with h0
    · rw [BTree.pred?_eq_some_iff_of_isSortedAssoc hsort_u]
      refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inl ⟨slot - 1, by omega, rfl⟩),
        hlt (slot - 1) (by omega), fun q hq hqk => ?_⟩
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · have his : i < slot := not_le.mp fun h => absurd (hge i h hi) (not_le.mpr hqk)
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt his) with h | h
        · exact (hs.keys_strict h (by omega)).le
        · exact h ▸ le_rfl
      · rcases lt_trichotomy j slot with hjs | rfl | hjs
        · exact (hs.child_lt_key (Nat.le_sub_one_of_lt hjs) (by omega) hqj).le
        · exact absurd (hnone q hqj) (not_le.mpr hqk)
        · exact absurd (hbeyond hjs hj hqj) (not_lt.mpr hqk.le)
    · simp only [BTree.pred?_eq_none_iff_of_isSortedAssoc hsort_u, BTree.mem_def]
      obtain rfl : slot = 0 := by omega
      intro q hq
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · exact hge i (Nat.zero_le _) hi
      · rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact hnone q hqj
        · exact (hbeyond hjpos hj hqj).le

/-- At a sorted leaf whose first `slot` keys are at most `k` and whose other keys are above `k`,
the strict successor of `k` is the entry at `slot`, if there is one. -/
private theorem succ?_readTree_zero {base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode 0 base t mem u)
    (hle : ∀ i < slot, keyAt base t mem u i ≤ k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i) :
    BTree.succ? k (readTree 0 base t mem u) =
      if slot < numKeys base t mem u then
        some (keyAt base t mem u slot, valAt base t mem u slot)
      else none := by
  have hsort := hs.isSortedAssoc
  split_ifs with hm
  · rw [BTree.succ?_eq_some_iff_of_isSortedAssoc hsort]
    refine ⟨(mem_toList_readTree_zero ..).mpr ⟨slot, hm, rfl⟩, hgt slot le_rfl hm,
      fun q hq hqk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    have his : slot ≤ i := not_lt.mp fun h => absurd (hle i h) (not_le.mpr hqk)
    rcases Nat.lt_or_eq_of_le his with h | h
    · exact (hs.keys_strict h hi).le
    · exact h ▸ le_rfl
  · simp only [BTree.succ?_eq_none_iff_of_isSortedAssoc hsort, BTree.mem_def]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (mem_toList_readTree_zero ..).mp hq
    exact hle i (by omega)

/-- At a sorted interior node whose first `slot` keys are at most `k` and whose other keys are
above `k`, the strict successor of `k` is that of child `slot`, and otherwise the entry at
`slot`, if there is one. -/
private theorem succ?_readTree_succ {l base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (hslot : slot ≤ numKeys base t mem u)
    (hle : ∀ i < slot, keyAt base t mem u i ≤ k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i) :
    BTree.succ? k (readTree (l + 1) base t mem u) =
      (BTree.succ? k (readTree l base t mem (childAt base t mem u slot))).or
        (if slot < numKeys base t mem u then
          some (keyAt base t mem u slot, valAt base t mem u slot)
        else none) := by
  have hsort_u := hs.isSortedAssoc
  have hslot1 : slot < numKeys base t mem u + 1 := Nat.lt_succ_of_le hslot
  have hsort_c := (hs.child_sorted hslot1).isSortedAssoc
  have hbefore {j : ℕ} {q : ℕ × ℕ} (hjs : j < slot)
      (hqj : q ∈ (readTree l base t mem (childAt base t mem u j)).toList) : q.1 < k :=
    (hs.child_lt_key le_rfl (by omega) hqj).trans_le (hle j hjs)
  cases hres : BTree.succ? k (readTree l base t mem (childAt base t mem u slot)) with
  | some p =>
    rw [Option.some_or]
    obtain ⟨hp, hpk, hmin⟩ := (BTree.succ?_eq_some_iff_of_isSortedAssoc hsort_c k).mp hres
    rw [BTree.succ?_eq_some_iff_of_isSortedAssoc hsort_u]
    refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inr ⟨slot, hslot1, hp⟩), hpk,
      fun q hq hqk => ?_⟩
    rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
    · have his : slot ≤ i := not_lt.mp fun h => absurd (hle i h) (not_le.mpr hqk)
      exact (hs.child_lt_key his hi hp).le
    · rcases lt_trichotomy j slot with hjs | rfl | hjs
      · exact absurd (hbefore hjs hqj) (not_lt.mpr hqk.le)
      · exact hmin q hqj hqk
      · exact ((hs.child_lt_key le_rfl (by omega) hp).trans
          (hs.key_lt_child (i := slot) (by omega) hjs hj hqj)).le
  | none =>
    rw [Option.none_or]
    have hnone : ∀ q ∈ (readTree l base t mem (childAt base t mem u slot)).toList, q.1 ≤ k := by
      simpa only [BTree.succ?_eq_none_iff_of_isSortedAssoc hsort_c, BTree.mem_def] using hres
    split_ifs with hm
    · rw [BTree.succ?_eq_some_iff_of_isSortedAssoc hsort_u]
      refine ⟨(mem_toList_readTree_succ ..).mpr (Or.inl ⟨slot, hm, rfl⟩), hgt slot le_rfl hm,
        fun q hq hqk => ?_⟩
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · have his : slot ≤ i := not_lt.mp fun h => absurd (hle i h) (not_le.mpr hqk)
        rcases Nat.lt_or_eq_of_le his with h | h
        · exact (hs.keys_strict h hi).le
        · exact h ▸ le_rfl
      · rcases lt_trichotomy j slot with hjs | rfl | hjs
        · exact absurd (hbefore hjs hqj) (not_lt.mpr hqk.le)
        · exact absurd (hnone q hqj) (not_le.mpr hqk)
        · exact (hs.key_lt_child hm hjs hj hqj).le
    · simp only [BTree.succ?_eq_none_iff_of_isSortedAssoc hsort_u, BTree.mem_def]
      intro q hq
      rcases (mem_toList_readTree_succ ..).mp hq with ⟨i, hi, rfl⟩ | ⟨j, hj, hqj⟩
      · exact hle i (by omega)
      · rcases Nat.lt_or_eq_of_le (show j ≤ slot by omega) with hjs | rfl
        · exact (hbefore hjs hqj).le
        · exact hnone q hqj

/-! ## Candidate registers -/

/-- The registers `rFound`, `rChild` and `rVal` hold the optional entry `c`. -/
private def Cand (c : Option (ℕ × ℕ)) (x : Data 20) : Prop :=
  x.regs rFound = (if c.isSome then 1 else 0) ∧
    x.regs rChild = (c.map Prod.fst).getD 0 ∧ x.regs rVal = (c.map Prod.snd).getD 0

/-- Recording entry `e` when `p` holds, and leaving the candidate registers alone otherwise,
replaces the candidate by `e` exactly when `p` holds. -/
private theorem Cand.update {c : Option (ℕ × ℕ)} {x y : Data 20} {p : Prop} [Decidable p]
    {e : ℕ × ℕ} (hc : Cand c x)
    (h : if p then y.regs rFound = 1 ∧ y.regs rChild = e.1 ∧ y.regs rVal = e.2
      else y.regs rFound = x.regs rFound ∧ y.regs rChild = x.regs rChild ∧
        y.regs rVal = x.regs rVal) :
    Cand ((if p then some e else none).or c) y := by
  split_ifs at h ⊢ with hp
  · exact ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2]⟩
  · exact ⟨h.1.trans hc.1, h.2.1.trans hc.2.1, h.2.2.trans hc.2.2⟩

/-! ## Descent with a candidate

Both queries walk from the root to a leaf. At each node `stp` records the neighboring entry of
that node as the candidate and descends to child `slot`. -/

/-- `stp` handles one node in `T t` instructions: it replaces the candidate by `cand` when that
is an entry, and descends to child `slot` or stops at a leaf. The query `q` at a node is `q` at
child `slot`, and otherwise `cand`. -/
private structure CandSpec (stp : Code .standard 20) (T : ℕ → ℕ)
    (q : ℕ → BTree ℕ ℕ → Option (ℕ × ℕ)) (slot : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (cand : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → Option (ℕ × ℕ)) : Prop where
  q_leaf : ∀ k, q k .leaf = none
  slot_le : ∀ base t k mem u, slot base t k mem u ≤ numKeys base t mem u
  q_zero : ∀ {base t k : ℕ} {mem : ℕ → ℕ} {u : ℕ}, SortedNode 0 base t mem u →
    q k (readTree 0 base t mem u) = cand base t k mem u
  q_succ : ∀ {l base t k : ℕ} {mem : ℕ → ℕ} {u : ℕ}, SortedNode (l + 1) base t mem u →
    q k (readTree (l + 1) base t mem u) =
      (q k (readTree l base t mem (childAt base t mem u (slot base t k mem u)))).or
        (cand base t k mem u)
  exec : ∀ {w base capNodes t u k : ℕ} {x : Data 20}, 2 ≤ t → u < capNodes →
    numKeys base t x.mem u ≤ 2 * t - 1 → x.Bounded w → Fits w (base + arenaWords t capNodes) →
    x.regs rZero = 0 → x.regs rOne = 1 → x.regs rBase = base → x.regs rDeg = t →
    x.regs rStride = 6 * t → x.regs rKey = k → x.regs rCur = u →
    ∃ y, ExecWithin w stp x y (T t) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧
      (∀ c, Cand c x → Cand ((cand base t k x.mem u).or c) y) ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u (slot base t k x.mem u) ∧
          y.regs rActive = x.regs rActive
      else y.regs rActive = 0)

private def candCode (stp : Code .standard 20) : Code .standard 20 := ram[
  ⟪loadRoot⟫;
  rFound ← #0;
  rChild ← #0;
  rVal ← #0;
  ⟪descendLoop stp⟫;
  rKey ← rChild ]

variable {stp : Code .standard 20} {T : ℕ → ℕ} {q : ℕ → BTree ℕ ℕ → Option (ℕ × ℕ)}
  {slot : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ} {cand : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → Option (ℕ × ℕ)}

private theorem candLoop_spec (h : CandSpec stp T q slot cand)
    {l w base capNodes t u k : ℕ} {x : Data 20} {c : Option (ℕ × ℕ)}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u) (hs : SortedNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k)
    (hcur : x.regs rCur = u) (hact : x.regs rActive = 1) (hc : Cand c x) :
    ∃ y, ExecWithin w (descendLoop stp) x y ((T t + 2) * (l + 1) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      Cand ((q k (readTree l base t x.mem u)).or c) y := by
  induction l using Nat.strongRecOn generalizing u x c with
  | ind l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet l base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, hk₁, hcand, hbr⟩ :=
      h.exec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    have hc₁ := hcand c hc
    rcases l with _ | l
    · simp only [hv.leafFlag_eq, Nat.one_ne_zero, ↓reduceIte] at hbr
      refine ⟨x₁, (descendLoop_iter hz hact hstep (descendLoop_exit hbr)).mono (by omega),
        hb₁, hmem₁, hbase₁, hd₁, ?_⟩
      rw [h.q_zero hs]
      exact hc₁
    · simp only [hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
      obtain ⟨hcur₁, hact₁⟩ := hbr
      have hlt := Nat.lt_succ_of_le (h.slot_le base t k x.mem u)
      obtain ⟨y, hy, hby, hmemy, hbasey, hdy, hcy⟩ :=
        ih l (Nat.lt_succ_self l) hb₁ (hmem₁ ▸ hv.child_valid hlt) (hmem₁ ▸ hs.child_sorted hlt)
          (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u _ hlt).trans hcap)
          hz₁ ho₁ hbase₁ hd₁ hst₁ hk₁ hcur₁ (hact₁.trans hact) hc₁
      rw [hmem₁] at hcy
      refine ⟨y, (descendLoop_iter hz hact hstep hy).mono
        (by rw [Nat.mul_succ _ (l + 1)]; nat_farkas), hby, hmemy.trans hmem₁, hbasey, hdy, ?_⟩
      rw [h.q_succ hs, Option.or_assoc]
      exact hcy

private theorem candCode_spec (h : CandSpec stp T q slot cand)
    {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w (candCode stp) x y ((T t + 2) * tr.height + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (q k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((q k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q k tr).map Prod.snd).getD 0 := by
  have hbdd := hr.bounded
  have ht := hr.two_le
  have hfit := hr.fits_arena
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold candCode
  wram_call (loadRoot_spec hr) with x₁ ⟨hb₁, hmem₁, hz₁, ho₁, hcase, hreg₁⟩
  have hbase₁ := hreg₁ rBase (by decide)
  have hdeg₁ := hreg₁ rDeg (by decide)
  have hkey₁ := (hreg₁ rKey (by decide)).trans hkey
  rcases hcase with ⟨rfl, hact₁⟩ | ⟨hst₁, hcur₁, hact₁, l, rfl, hv, hs, hcap⟩
  · wram_exec * (disch := nat_farkas_disch) []
    wram_call (descendLoop_exit (stp := stp))
    wram_exec * (disch := nat_farkas_disch) []
    exact fun hb => ⟨by nat_farkas, hr.query_none (h.q_leaf k) hb
      (by simp only [Data.set_mem, hmem₁])
      (by wram_simp (disch := nat_farkas_disch) [hbase₁])
      (by wram_simp (disch := nat_farkas_disch) [hdeg₁]) rfl rfl rfl⟩
  · have hbase₁' := hbase₁.trans hr.base_eq
    have hdeg₁' := hdeg₁.trans hr.deg_eq
    wram_exec * (disch := nat_farkas_disch) []
    have hv₁ : ValidNode l base t (((x₁.set rFound 0).set rChild 0).set rVal 0).mem
        (x.mem base) := hmem₁ ▸ hv
    have hs₁ : SortedNode l base t (((x₁.set rFound 0).set rChild 0).set rVal 0).mem
        (x.mem base) := hmem₁ ▸ hs
    have hcap₁ : readNodeSet l base t (((x₁.set rFound 0).set rChild 0).set rVal 0).mem
        (x.mem base) ⊆ Finset.range capNodes := hmem₁ ▸ hcap
    wram_call (candLoop_spec h (capNodes := capNodes) (k := k) (c := none) ht (hv := hv₁)
        (hs := hs₁) (hcap := hcap₁)) with x₂ ⟨hb₂, hmem₂, hbase₂, hd₂, hc₂⟩
    case hbdd => wram_bounded <;> nat_farkas
    case hc =>
      unfold Cand
      refine ⟨?_, ?_, ?_⟩ <;> wram_simp (disch := nat_farkas_disch) <;> rfl
    simp only [Data.set_mem, hmem₁] at hmem₂ hc₂
    rw [Option.or_none] at hc₂
    obtain ⟨hf, hch, hvl⟩ := hc₂
    rw [hv.balanced_and_height.2]
    wram_exec * (disch := nat_farkas_disch) []
    exact fun hb => ⟨by nat_farkas,
      hr.of_frame hb (by simp only [Data.set_mem, hmem₂])
        (by wram_simp (disch := nat_farkas_disch) [hbase₂, hr.base_eq])
        (by wram_simp (disch := nat_farkas_disch) [hd₂, hr.deg_eq]),
      by simp only [Data.set_mem, hmem₂], by wram_simp (disch := nat_farkas_disch) [hf],
      by wram_simp (disch := nat_farkas_disch), by wram_simp (disch := nat_farkas_disch) [hvl]⟩

private theorem candCode_log_spec (h : CandSpec stp T q slot cand)
    {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w (candCode stp) x y
        ((T t + 2) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (q k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((q k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q k tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrest⟩ := candCode_spec h hr hkey
  have hle := Nat.mul_le_mul_left (T t + 2) hr.height_le_log
  exact ⟨y, he.mono (by nat_farkas), hrest⟩

private theorem candProgram_spec (h : CandSpec stp T q slot cand)
    {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y steps,
      Runs w ((candCode stp).program rFound) ⟨0, x⟩ ⟨(candCode stp).size, y⟩ steps ∧
      step w ((candCode stp).program rFound) ⟨(candCode stp).size, y⟩ =
        .halt (if (q k tr).isSome then 1 else 0) ∧
      steps + 1 ≤ (T t + 2) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (q k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((q k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q k tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hk, hval⟩ := candCode_log_spec h hr hkey
  obtain ⟨steps, hle, hruns, -⟩ := he.to_program rFound
  exact ⟨y, steps, hruns, hfnd ▸ (candCode stp).step_program_size rFound y,
    Nat.succ_le_succ hle, hrep, hmem, hfnd, hk, hval⟩

private theorem not_readsWidth_candCode (hstp : ¬stp.ReadsWidth) :
    ¬(candCode stp).ReadsWidth := by
  simp [candCode, descendLoop, Code.ReadsWidth, Op.ReadsWidth, not_readsWidth_loadRoot, hstp]

private theorem isRandFree_candCode (hstp : stp.IsRandFree) : (candCode stp).IsRandFree := by
  simp [candCode, descendLoop, Code.IsRandFree, isRandFree_loadRoot, hstp]

/-! ## Predecessor -/

/-- With `rSrc = nodeAddr u + 2` and `rSlot = slot`, record entry `slot - 1` of node `u` as the
candidate when `0 < slot`. -/
private def predCandidate : Code .standard 20 := ram[
  if rZero < rSlot then [
    rTmp1 ← rSrc - rOne;
    rTmp1 ← rTmp1 + rSlot;
    rChild ← *rTmp1;
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rTmp1 + rSlot;
    rVal ← *rTmp1;
    rFound ← #1
  ] else [
    rZero ← #0
  ] ]

private def predStep : Code .standard 20 := ram[
  ⟪loadAndScan⟫;
  ⟪predCandidate⟫;
  ⟪lookupDescendOrStop⟫ ]

private theorem predStep_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k) (hcur : x.regs rCur = u) :
    let m := numKeys base t x.mem u
    let slot := slotCount base t x.mem u k m
    ∃ y, ExecWithin w predStep x y (16 * t + 25) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧
      (∀ c, Cand c x → Cand ((if 0 < slot then
        some (keyAt base t x.mem u (slot - 1), valAt base t x.mem u (slot - 1))
        else none).or c) y) ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u slot ∧ y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  set m := numKeys base t x.mem u
  set slot := slotCount base t x.mem u k m
  have hslot_le := slotCount_le base t x.mem u k m
  have hslot_le2 : slot ≤ 2 * t - 1 := by nat_farkas
  have hslot_le3 : slotCount base t x.mem u k (numKeys base t x.mem u) ≤ 2 * t - 1 := hslot_le2
  have hfk := hbdd.2 (nodeAddr base t u + 1 + slotCount base t x.mem u k (numKeys base t x.mem u))
  have hfv :=
    hbdd.2 (nodeAddr base t u + 2 * t + slotCount base t x.mem u k (numKeys base t x.mem u))
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold predStep
  wram_call (loadAndScan_spec (capNodes := capNodes) ht hu_cap hm_le)
    with x₂ ⟨hb₂, hmem₂, hz₂, ho₂, hb₂_reg, hd₂, hst₂, hk₂, -, hsrc₂, hnk₂, hslot₂, hreg₂⟩
  wram_exec * (disch := nat_farkas_disch) [predCandidate,
    id (by nat_farkas : nodeAddr base t u + 2 - 1 = nodeAddr base t u + 1),
    id (by nat_farkas : nodeAddr base t u + 2 + t + t - 1 = nodeAddr base t u + (2 * t + 1)),
    id (by nat_farkas : nodeAddr base t u + (2 * t + 1) - 1 = nodeAddr base t u + 2 * t)]
  all_goals
    wram_call (lookupDescendOrStop_spec (capNodes := capNodes) (u := u) (slot := slot) ht hu_cap
        hslot_le2) with y ⟨hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky, hfndy, hvaly, hdesc⟩
  all_goals try (wram_bounded <;> nat_farkas)
  all_goals
    have hchild := (by assumption : ExecWithin w lookupDescendOrStop _ y _).regs_eq
      (lookupDescendOrStop_preserves rChild (by decide))
    simp only [Data.set_mem, hmem₂] at hmemy hdesc
    wram_simp (disch := nat_farkas_disch)
      [hb₂_reg, hst₂, hk₂, hreg₂] at hby_r hsty hky hfndy hvaly hchild hdesc
  · have hc' : 0 < slot := hc
    have hk1 : keyAt base t x.mem u (slot - 1) = x.mem (nodeAddr base t u + 1 + slot) := by
      unfold keyAt
      congr 1
      omega
    have hv1 : valAt base t x.mem u (slot - 1) = x.mem (nodeAddr base t u + 2 * t + slot) := by
      unfold valAt
      congr 1
      omega
    exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      fun c hcx => hcx.update (by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact ⟨hfndy, hchild.trans hk1.symm, hvaly.trans hv1.symm⟩), hdesc⟩
  · exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      fun c hcx => hcx.update (by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact ⟨hfndy, hchild, hvaly⟩), hdesc⟩

private theorem predSpec :
    CandSpec predStep (fun t => 16 * t + 25) BTree.pred?
      (fun base t k mem u => slotCount base t mem u k (numKeys base t mem u))
      (fun base t k mem u =>
        if 0 < slotCount base t mem u k (numKeys base t mem u) then
          some (keyAt base t mem u (slotCount base t mem u k (numKeys base t mem u) - 1),
            valAt base t mem u (slotCount base t mem u k (numKeys base t mem u) - 1))
        else none) where
  q_leaf k := BTree.pred?_leaf k
  slot_le base t k mem u := slotCount_le base t mem u k _
  q_zero hs :=
    have hsc := slotCount_spec (fun _ _ => hs.keys_strict) _ le_rfl
    pred?_readTree_zero hs hsc.1 hsc.2.1 hsc.2.2
  q_succ hs :=
    have hsc := slotCount_spec (fun _ _ => hs.keys_strict) _ le_rfl
    pred?_readTree_succ hs hsc.1 hsc.2.1 hsc.2.2
  exec := predStep_spec

/-- Find the greatest entry with key strictly below `rKey` in the arena at `rBase` of minimum
degree `rDeg`, setting `rFound` (`1`, or `0` when there is none), `rKey` and `rVal` (the entry,
or `0`) without modifying memory. -/
def predCode : Code .standard 20 := candCode predStep

/-- `predCode` evaluates `BTree.pred? k tr` in at most `(16 * t + 27) * tr.height + 17` standard
Word-RAM instructions without modifying memory, preserving `Rep`. -/
theorem predCode_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w predCode x y ((16 * t + 27) * tr.height + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.pred? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.pred? k tr).map Prod.snd).getD 0 :=
  candCode_spec predSpec hr hkey

/-- Logarithmic Word-RAM instruction bound for `predCode`. -/
theorem predCode_log_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w predCode x y
        ((16 * t + 27) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.pred? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.pred? k tr).map Prod.snd).getD 0 :=
  candCode_log_spec predSpec hr hkey

/-- Complete flat Word-RAM program for the strict predecessor (`predCode` followed by
`halt rFound`). -/
def predProgram : Program .standard 20 := predCode.program rFound

/-- `predCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_predCode : ¬predCode.ReadsWidth :=
  not_readsWidth_candCode (by
    simp [predStep, predCandidate, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
      not_readsWidth_loadAndScan, not_readsWidth_lookupDescendOrStop])

/-- `predCode` is deterministic (`rand`-free). -/
theorem isRandFree_predCode : predCode.IsRandFree :=
  isRandFree_candCode (by
    simp [predStep, predCandidate, Code.IsRandFree, isRandFree_loadAndScan,
      isRandFree_lookupDescendOrStop])

/-- `predProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_predProgram : ¬predProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_predCode rFound

/-- `predProgram` is deterministic (`rand`-free). -/
theorem isRandFree_predProgram : predProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_predCode

/-- Halting flat-program specification of `predProgram`: at most
`(16 * t + 27) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18` Word-RAM instructions, charging the
final `halt`. It halts with `1` if `k` has a strict predecessor and `0` otherwise, with that entry
in `rKey` and `rVal`, memory unchanged and `Rep` preserved. -/
theorem predProgram_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y steps,
      Runs w predProgram ⟨0, x⟩ ⟨predCode.size, y⟩ steps ∧
      step w predProgram ⟨predCode.size, y⟩ =
        .halt (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      steps + 1 ≤ (16 * t + 27) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.pred? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.pred? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.pred? k tr).map Prod.snd).getD 0 :=
  candProgram_spec predSpec hr hkey

/-! ## Successor -/

/-- Number of keys of node `u` that are at most `k`. -/
private def succSlot (base t : ℕ) (mem : ℕ → ℕ) (u k : ℕ) : ℕ :=
  if slotCount base t mem u k (numKeys base t mem u) < numKeys base t mem u ∧
      keyAt base t mem u (slotCount base t mem u k (numKeys base t mem u)) = k then
    slotCount base t mem u k (numKeys base t mem u) + 1
  else slotCount base t mem u k (numKeys base t mem u)

private theorem succSlot_spec {base t : ℕ} {mem : ℕ → ℕ} {u k : ℕ}
    (hkeys : ∀ i₁ i₂, i₁ < i₂ → i₂ < numKeys base t mem u →
      keyAt base t mem u i₁ < keyAt base t mem u i₂) :
    succSlot base t mem u k ≤ numKeys base t mem u ∧
      (∀ i < succSlot base t mem u k, keyAt base t mem u i ≤ k) ∧
      (∀ i, succSlot base t mem u k ≤ i → i < numKeys base t mem u →
        k < keyAt base t mem u i) := by
  obtain ⟨hle, hlt, hge⟩ := slotCount_spec (k := k) hkeys _ le_rfl
  unfold succSlot
  split_ifs with h
  · refine ⟨h.1, fun i hi => ?_, fun i hi him => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | h'
      · exact (hlt i h').le
      · exact h' ▸ h.2.le
    · exact h.2 ▸ hkeys _ i hi him
  · exact ⟨hle, fun i hi => (hlt i hi).le,
      keyAt_gt_of_slotCount_not_hit (fun i j h₁ h₂ => hkeys i j h₁ h₂) h⟩

/-- With `rSrc = nodeAddr u + 2`, `rNumK = numKeys u` and `rSlot` the number of keys below
`rKey`, step `rSlot` past a key equal to `rKey`. -/
private def succAdjust : Code .standard 20 := ram[
  if rSlot < rNumK then [
    rTmp1 ← rSrc + rSlot;
    rTmp2 ← *rTmp1;
    if rTmp2 = rKey then [
      rSlot ← rSlot + rOne
    ] else [
      rZero ← #0
    ]
  ] else [
    rZero ← #0
  ] ]

private theorem succAdjust_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hkey : x.regs rKey = k)
    (hsrc : x.regs rSrc = nodeAddr base t u + 2)
    (hnk : x.regs rNumK = numKeys base t x.mem u)
    (hslot : x.regs rSlot = slotCount base t x.mem u k (numKeys base t x.mem u)) :
    ∃ y, ExecWithin w succAdjust x y 6 ∧
      y.Bounded w ∧ y.mem = x.mem ∧ y.regs rZero = 0 ∧
      y.regs rSlot = succSlot base t x.mem u k ∧
      ∀ reg : Fin 20, reg ∉ ([rTmp1, rTmp2, rSlot, rZero] : List (Fin 20)) →
        y.regs reg = x.regs reg := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hslot_le := slotCount_le base t x.mem u k (numKeys base t x.mem u)
  apply WP.exists_execWithin_preserves
    (P := fun reg => reg ∉ ([rTmp1, rTmp2, rSlot, rZero] : List (Fin 20))) (by decide)
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [succAdjust]
  all_goals refine fun hb => ⟨by nat_farkas, fun hkeep =>
    ⟨hb, rfl, by wram_simp (disch := nat_farkas_disch) [hz], ?_, hkeep⟩⟩
  all_goals
    unfold succSlot keyAt
    wram_simp (disch := nat_farkas_disch) [hslot]
    split_ifs <;> first | rfl | tauto

private theorem succSlot_le (base t : ℕ) (mem : ℕ → ℕ) (u k : ℕ) :
    succSlot base t mem u k ≤ numKeys base t mem u := by
  have := slotCount_le base t mem u k (numKeys base t mem u)
  unfold succSlot
  split_ifs with h
  exacts [h.1, this]

/-- With `rSrc = nodeAddr u + 2`, `rNumK = numKeys u` and `rSlot = slot`, record entry `slot` of
node `u` as the candidate when `slot < numKeys u`. -/
private def succCandidate : Code .standard 20 := ram[
  if rSlot < rNumK then [
    rTmp1 ← rSrc + rSlot;
    rChild ← *rTmp1;
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rTmp1 + rSlot;
    rVal ← *rTmp1;
    rFound ← #1
  ] else [
    rZero ← #0
  ] ]

private def succStep : Code .standard 20 := ram[
  ⟪loadAndScan⟫;
  ⟪succAdjust⟫;
  ⟪succCandidate⟫;
  ⟪lookupDescendOrStop⟫ ]

private theorem succStep_spec {w base capNodes t u k : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : numKeys base t x.mem u ≤ 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hkey : x.regs rKey = k) (hcur : x.regs rCur = u) :
    ∃ y, ExecWithin w succStep x y (16 * t + 29) ∧
      y.Bounded w ∧
      y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rStride = 6 * t ∧ y.regs rKey = k ∧
      (∀ c, Cand c x → Cand ((if succSlot base t x.mem u k < numKeys base t x.mem u then
        some (keyAt base t x.mem u (succSlot base t x.mem u k),
          valAt base t x.mem u (succSlot base t x.mem u k))
        else none).or c) y) ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u (succSlot base t x.mem u k) ∧
          y.regs rActive = x.regs rActive
      else y.regs rActive = 0) := by
  have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hslot_le := succSlot_le base t x.mem u k
  have hslot_le2 : succSlot base t x.mem u k ≤ 2 * t - 1 := by nat_farkas
  have hfk := hbdd.2 (nodeAddr base t u + 2 + succSlot base t x.mem u k)
  have hfv := hbdd.2 (nodeAddr base t u + (2 * t + 1) + succSlot base t x.mem u k)
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold succStep
  wram_call (loadAndScan_spec (capNodes := capNodes) ht hu_cap hm_le)
    with x₂ ⟨hb₂, hmem₂, hz₂, ho₂, hb₂_reg, hd₂, hst₂, hk₂, -, hsrc₂, hnk₂, hslot₂, hreg₂⟩
  wram_call (succAdjust_spec (capNodes := capNodes) (u := u) (k := k) ht hu_cap
      (by rw [hmem₂]; exact hm_le) hb₂ hfit hz₂ ho₂ hk₂ hsrc₂ (by rw [hmem₂]; exact hnk₂)
      (by rw [hmem₂]; exact hslot₂)) with x₃ ⟨hb₃, hmem₃, hz₃, hslot₃, hreg₃⟩
  simp only [hmem₂] at hmem₃ hslot₃
  have hsrc₃ := (hreg₃ rSrc (by decide)).trans hsrc₂
  have hnk₃ := (hreg₃ rNumK (by decide)).trans hnk₂
  have ho₃ := (hreg₃ rOne (by decide)).trans ho₂
  have hd₃ := (hreg₃ rDeg (by decide)).trans hd₂
  wram_exec * (disch := nat_farkas_disch) [succCandidate,
    id (by nat_farkas : nodeAddr base t u + 2 + t + t - 1 = nodeAddr base t u + (2 * t + 1))]
  all_goals
    wram_call (lookupDescendOrStop_spec (capNodes := capNodes) (u := u)
        (slot := succSlot base t x.mem u k) ht hu_cap hslot_le2)
      with y ⟨hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky, hfndy, hvaly, hdesc⟩
  all_goals try (wram_bounded <;> nat_farkas)
  all_goals
    have hchild := (by assumption : ExecWithin w lookupDescendOrStop _ y _).regs_eq
      (lookupDescendOrStop_preserves rChild (by decide))
    simp only [Data.set_mem, hmem₃] at hmemy hdesc
    wram_simp (disch := nat_farkas_disch)
      [hreg₃, hb₂_reg, hst₂, hk₂, hreg₂] at hby_r hsty hky hfndy hvaly hchild hdesc
  · exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      fun c hcx => hcx.update (by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact ⟨hfndy, hchild, hvaly⟩), hdesc⟩
  · exact fun _ => ⟨by nat_farkas, hby, hmemy, hzy, hoy, hby_r, hdy, hsty, hky,
      fun c hcx => hcx.update (by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact ⟨hfndy, hchild, hvaly⟩), hdesc⟩

private theorem succSpec :
    CandSpec succStep (fun t => 16 * t + 29) BTree.succ?
      (fun base t k mem u => succSlot base t mem u k)
      (fun base t k mem u =>
        if succSlot base t mem u k < numKeys base t mem u then
          some (keyAt base t mem u (succSlot base t mem u k),
            valAt base t mem u (succSlot base t mem u k))
        else none) where
  q_leaf k := BTree.succ?_leaf k
  slot_le base t k mem u := succSlot_le base t mem u k
  q_zero hs :=
    have hsc := succSlot_spec (fun _ _ => hs.keys_strict)
    succ?_readTree_zero hs hsc.2.1 hsc.2.2
  q_succ hs :=
    have hsc := succSlot_spec (fun _ _ => hs.keys_strict)
    succ?_readTree_succ hs hsc.1 hsc.2.1 hsc.2.2
  exec := succStep_spec

/-- Find the least entry with key strictly above `rKey` in the arena at `rBase` of minimum
degree `rDeg`, setting `rFound` (`1`, or `0` when there is none), `rKey` and `rVal` (the entry,
or `0`) without modifying memory. -/
def succCode : Code .standard 20 := candCode succStep

/-- `succCode` evaluates `BTree.succ? k tr` in at most `(16 * t + 31) * tr.height + 17` standard
Word-RAM instructions without modifying memory, preserving `Rep`. -/
theorem succCode_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w succCode x y ((16 * t + 31) * tr.height + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.succ? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.succ? k tr).map Prod.snd).getD 0 :=
  candCode_spec succSpec hr hkey

/-- Logarithmic Word-RAM instruction bound for `succCode`. -/
theorem succCode_log_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y, ExecWithin w succCode x y
        ((16 * t + 31) * (Nat.log t ((tr.size + 1) / 2) + 1) + 17) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.succ? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.succ? k tr).map Prod.snd).getD 0 :=
  candCode_log_spec succSpec hr hkey

/-- Complete flat Word-RAM program for the strict successor (`succCode` followed by
`halt rFound`). -/
def succProgram : Program .standard 20 := succCode.program rFound

/-- `succCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_succCode : ¬succCode.ReadsWidth :=
  not_readsWidth_candCode (by
    simp [succStep, succAdjust, succCandidate, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
      not_readsWidth_loadAndScan, not_readsWidth_lookupDescendOrStop])

/-- `succCode` is deterministic (`rand`-free). -/
theorem isRandFree_succCode : succCode.IsRandFree :=
  isRandFree_candCode (by
    simp [succStep, succAdjust, succCandidate, Code.IsRandFree, isRandFree_loadAndScan,
      isRandFree_lookupDescendOrStop])

/-- `succProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_succProgram : ¬succProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_succCode rFound

/-- `succProgram` is deterministic (`rand`-free). -/
theorem isRandFree_succProgram : succProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_succCode

/-- Halting flat-program specification of `succProgram`: at most
`(16 * t + 31) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18` Word-RAM instructions, charging the
final `halt`. It halts with `1` if `k` has a strict successor and `0` otherwise, with that entry
in `rKey` and `rVal`, memory unchanged and `Rep` preserved. -/
theorem succProgram_spec {w base capNodes t k : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) (hkey : x.regs rKey = k) :
    ∃ y steps,
      Runs w succProgram ⟨0, x⟩ ⟨succCode.size, y⟩ steps ∧
      step w succProgram ⟨succCode.size, y⟩ =
        .halt (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      steps + 1 ≤ (16 * t + 31) * (Nat.log t ((tr.size + 1) / 2) + 1) + 18 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.succ? k tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.succ? k tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.succ? k tr).map Prod.snd).getD 0 :=
  candProgram_spec succSpec hr hkey

end Cslib.DataStructure.BTree.WordRAM
